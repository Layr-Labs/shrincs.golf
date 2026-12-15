import ShrincsGolfCandidate.Match.Machine.HybridSafe
import ShrincsGolfCandidate.Match.Machine.Dig
import ShrincsGolfCandidate.Match.Machine.WotsDp
import ShrincsGolfCandidate.Match.Machine.FoldImg
import ShrincsGolfCandidate.Match.Machine.TreeLeafPos
import ShrincsGolfCandidate.S2795.Machine.LeafMathSpecs

/-!
# Cold-VM Library of Shared Signer Routines (`SgColdLib.lean`)

Lifts all shared cold guest routines into `ColdSteps := PSteps sgGuestImage ColdPC`
without modifying any existing module:
- `divmod128_64_cold` (`SG_PC_divmod_128_64`)
- `foldOk_cold` (`SG_PC_fold_ok`)
- `leafPos_cold` (`SG_PC_leaf_pos`)
- `foldBuf_cold` (`SG_PC_fold_buf`)
- `unrankHalf_cold` (`SG_PC_unrank_half`) & `unrankWots_cold` (`SG_PC_unrank_wots`)
- `decodeHmsgFields_cold` (`SG_PC_decode_hmsg_fields`)
- `unrankCw_cold` (`SG_PC_unrank_cw`)
- `buildDp_cold` (`SG_PC_build_dp0_only`)
-/

namespace ShrincsGolfCandidate.S2769.Machine.SgColdLib

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2795.Machine.FieldRun ShrincsGolfCandidate.S2795.Machine.LeafMathSpecs
open ShrincsGolfCandidate.S2769.Machine ShrincsGolfCandidate.S2769.Machine.VmSafe
open ShrincsGolfCandidate.S2769.Machine.SgVm ShrincsGolfCandidate.S2769.Machine.HybridSafe

set_option maxRecDepth 16000
set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! ### Shared `PSteps` & Cold-PC Helpers -/

private theorem hP_sub {P : Word → Prop} {p : Word} {n k m : Nat}
    (hP : ∀ i < n, P (p + BitVec.ofNat 64 (4 * i))) (hkm : k + m ≤ n) :
    ∀ j < m, P ((p + BitVec.ofNat 64 (4 * k)) + BitVec.ofNat 64 (4 * j)) := fun j hj => by
  have heq : (p + BitVec.ofNat 64 (4 * k)) + BitVec.ofNat 64 (4 * j) = p + BitVec.ofNat 64 (4 * (k + j)) := by
    rw [BitVec.add_assoc, bv_ofNat_add]; congr 2; omega
  rw [heq]; exact hP (k + j) (by omega)

private theorem safeAv {n : Nat} (h8 : n % 8 = 0) (hn : n + 8 ≤ 2 ^ 24) (hs : n < VM_LO ∨ VM_HI ≤ n) :
    safeAccessValid (BitVec.ofNat 64 n) 8 = true :=
  safeAccessValid_of_align8 h8 (by unfold MEMORY_BYTES; omega) hs

private theorem read_block_psteps {image : Image} {P : Word → Prop} {p : Word} {code sub : List (BitVec 32)} {res : Result} {fuel : Nat}
    (hc : CodeAt image p code) (idx len : Nat) (hs : (code.drop idx).take len = sub)
    (hlen : idx + len ≤ code.length) (hrun : symRun {} sub 0x1000#64 fuel = some res) (hind : allPcIndep sub = true) (hmem : res.st.mem = [])
    (hP : ∀ j < sub.length, P ((p + BitVec.ofNat 64 (4 * idx)) + BitVec.ofNat 64 (4 * j)))
    (s : MachineState) (hpc : s.pc = p + BitVec.ofNat 64 (4 * idx)) (hobl : res.obligsSafe s)
    (hcs : symRunConstSafe {} sub 0x1000#64 fuel SymState.init = true := by decide) :
    ∃ t, PSteps image P s res.steps res.cycles t ∧ (∀ r, t.getReg r = (res.st.regs.get r).eval s) ∧
      t.pc = res.pc.eval s + (p + BitVec.ofNat 64 (4 * idx) - 0x1000#64) ∧
      (∀ clob, regFilePreserved clob res.st.regs = true → RegsPreserved clob s t) ∧ ∀ m, t.getMem m = s.getMem m :=
  ⟨_, symRun_psteps_reloc hrun hind (hs ▸ CodeAt.sub hc idx len hlen) hP s hpc hobl hcs,
    fun r => SymState.toState_getReg .., rfl, fun _ h => SymState.regsPreserved h s _, SymState.memEq_of_nil hmem s _⟩

private theorem plain_block_psteps {image : Image} {P : Word → Prop} {p : Word} {code sub : List (BitVec 32)} {res : Result} {fuel : Nat}
    (hc : CodeAt image p code) (idx len : Nat) (hs : (code.drop idx).take len = sub)
    (hlen : idx + len ≤ code.length) (hrun : symRun {} sub 0x1000#64 fuel = some res) (hind : allPcIndep sub = true)
    (hobl : res.st.obl = []) (hmem : res.st.mem = [])
    (hP : ∀ j < sub.length, P ((p + BitVec.ofNat 64 (4 * idx)) + BitVec.ofNat 64 (4 * j)))
    (s : MachineState) (hpc : s.pc = p + BitVec.ofNat 64 (4 * idx))
    (hcs : symRunConstSafe {} sub 0x1000#64 fuel SymState.init = true := by decide) :
    ∃ t, PSteps image P s res.steps res.cycles t ∧ (∀ r, t.getReg r = (res.st.regs.get r).eval s) ∧
      t.pc = res.pc.eval s + (p + BitVec.ofNat 64 (4 * idx) - 0x1000#64) ∧
      (∀ clob, regFilePreserved clob res.st.regs = true → RegsPreserved clob s t) ∧ ∀ m, t.getMem m = s.getMem m :=
  ⟨_, symRun_psteps_reloc hrun hind (hs ▸ CodeAt.sub hc idx len hlen) hP s hpc (by rw [Result.obligsSafe, hobl]; trivial) hcs,
    fun r => SymState.toState_getReg .., rfl, fun _ h => SymState.regsPreserved h s _, SymState.memEq_of_nil hmem s _⟩

private theorem psteps_of_lbu {image : Image} {P : Word → Prop} {s : MachineState} {rd rs1 : Reg} {off : BitVec 12}
    (hf : fetch image s = some (.base (.LBU rd rs1 off)))
    (hv : accessValid (s.getReg rs1 + signExtend12 off) 1 = true)
    (hsafe : SafeWord (s.getReg rs1 + signExtend12 off))
    (hp : P s.pc) :
    PSteps image P s 1 1 ((s.setReg rd ((s.getByte (s.getReg rs1 + signExtend12 off)).zeroExtend 64)).setPC (s.pc + 4#64)) := by
  have hs : ordinaryStep s (.base (.LBU rd rs1 off)) =
      some ((s.setReg rd ((s.getByte (s.getReg rs1 + signExtend12 off)).zeroExtend 64)).setPC (s.pc + 4#64)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, hv, execInstrBr]
  exact PSteps.step hf hs (by simpa [SafeInstr, memAccess] using hsafe) hp (PSteps.refl _)

private theorem lbu_ro_psteps {image : Image} {P : Word → Prop} {p : Word} {code : List (BitVec 32)}
    (hc : CodeAt image p code) (idx : Nat) {w : BitVec 32} (hw : code[idx]? = some w)
    {rd rs : Reg} {off : BitVec 12} (hd : decodeInstruction w = some (.base (.LBU rd rs off))) (hrd : rd ≠ .x0)
    (s : MachineState) (hpc : s.pc = p + BitVec.ofNat 64 (4 * idx)) (hp : P (p + BitVec.ofNat 64 (4 * idx)))
    (hro : RodataAt s) {a : Nat} (ha : a < 1424) (hA : s.getReg rs + signExtend12 off = BitVec.ofNat 64 (RODATA_LO + a)) :
    ∃ t, PSteps image P s 1 1 t ∧ t.pc = p + BitVec.ofNat 64 (4 * (idx + 1)) ∧ RegsPreserved [rd] s t ∧
      t.getReg rd = BitVec.ofNat 64 (Dig.rob a) ∧ ∀ m, t.getMem m = s.getMem m := by
  have hk : RODATA_LO = 0xfffa70 := rfl
  have hMB : MEMORY_BYTES = 2 ^ 24 := rfl
  have st := psteps_of_lbu (P := P) ((CodeAt.fetch_at hc idx w hw s hpc).trans hd)
    (accessValid_of_nat _ _ (by rw [hA, wof]; omega) (by omega))
    (Or.inr (by rw [hA, wof]; unfold VM_HI; omega))
    (hpc ▸ hp)
  rw [hA, Dig.ro_byte hro ha] at st
  refine ⟨_, st, ?_, fun r hr => ?_, ?_, fun m => ?_⟩
  · change s.pc + 4#64 = _
    rw [hpc, BitVec.add_assoc]; congr 1; exact bv_ofNat_add _ 4
  · rw [MachineState.getReg_setPC]
    exact MachineState.getReg_setReg_ne s rd r _ (fun h => hr (by simp [h]))
  · rw [MachineState.getReg_setPC]; exact MachineState.getReg_setReg_eq hrd
  · simp

private def isNoMemInstr : Instruction → Bool
  | .base j => (memAccess ({ pc := 0#64, regs := fun _ => 0#64, mem := fun _ => 0#64 } : MachineState) j).isNone
  | _ => true

private def isNoMemWord (w : BitVec 32) : Bool :=
  match decodeInstruction w with
  | some i => isNoMemInstr i
  | none => false

private theorem isNoMem_safe {s : MachineState} {i : Instruction} (h : isNoMemInstr i = true) : SafeInstr s i := by
  cases i with
  | base j => cases j <;> simp [isNoMemInstr, SafeInstr, memAccess] at h ⊢
  | word _ _ _ _ => trivial
  | sraiw _ _ _ => trivial

/-! ### 1. Cold `divmod_128_64` (`SG_PC_divmod_128_64`, 18 words, zero memory accesses) -/

private def dmColdImg : Image :=
  { code := List.replicate 1343 0#32 ++ CODE_divmod_128_64, data := [] }

private theorem codeAt_dmColdImg : CodeAt dmColdImg SG_PC_divmod_128_64 CODE_divmod_128_64 := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  rw [show (SG_PC_divmod_128_64.toNat - 4096) / 4 = 1343 from by decide]
  simp only [dmColdImg, List.drop_append, List.length_replicate, Nat.sub_self, List.drop_zero,
    List.drop_eq_nil_of_le le_rfl, List.nil_append]
  exact List.prefix_rfl

private theorem dm_all_nomem_cold :
    (List.range 18).all (fun j =>
      match CODE_divmod_128_64[j]? with
      | some w => isNoMemWord w && coldPCBool (SG_PC_divmod_128_64 + BitVec.ofNat 64 (4 * j))
      | none => false) = true := by decide

private theorem steps_dmCold_to_cold {s t : MachineState} {k c : Nat}
    (h : Steps dmColdImg s k c t) : ColdSteps s k c t := by
  induction h with
  | refl s => exact .refl s
  | @step s m u i k c hf hs _ ih =>
    unfold fetch at hf
    by_cases hpc : 0x1000 ≤ s.pc.toNat ∧ s.pc.toNat % 4 = 0
    case neg => simp [hpc] at hf
    simp only [hpc, and_self, ↓reduceIte] at hf
    set idx := (s.pc.toNat - 0x1000) / 4
    have hidx : 1343 ≤ idx ∧ idx < 1361 := by
      by_cases hlt : idx < 1343
      · have h0 : dmColdImg.code[idx]? = some 0#32 := by
          change (List.replicate 1343 0#32 ++ CODE_divmod_128_64)[idx]? = some 0#32
          rw [List.getElem?_append_left (by simp [hlt]), List.getElem?_replicate, if_pos hlt]
        rw [h0] at hf; simp [show decodeInstruction 0#32 = none from by decide] at hf
      · by_cases hge : idx < 1361
        · omega
        · have hnone : dmColdImg.code[idx]? = none := by
            rw [List.getElem?_eq_none_iff]; simp only [dmColdImg, List.length_append, List.length_replicate]
            show 1343 + CODE_divmod_128_64.length ≤ idx
            have : CODE_divmod_128_64.length = 18 := rfl; omega
          rw [hnone] at hf; cases hf
    set j := idx - 1343
    have hj : j < 18 := by omega
    have hdm_eq : dmColdImg.code[idx]? = CODE_divmod_128_64[j]? := by
      change (List.replicate 1343 0#32 ++ CODE_divmod_128_64)[idx]? = CODE_divmod_128_64[j]?
      rw [List.getElem?_append_right (by simp; omega), List.length_replicate]
    have hsg_eq : signImage.code[idx]? = CODE_divmod_128_64[j]? := by
      obtain ⟨r, hr⟩ := codeAt_SG_divmod_128_64.2.2.2
      rw [show (SG_PC_divmod_128_64.toNat - 4096) / 4 = 1343 from by decide] at hr
      have hlen : CODE_divmod_128_64.length = 18 := rfl
      have hdrop : (signImage.code.drop 1343)[j]? = CODE_divmod_128_64[j]? := by
        rw [← hr, List.getElem?_append_left (by omega)]
      rw [← hdrop, List.getElem?_drop, show 1343 + j = idx by omega]
    rw [hdm_eq] at hf
    have hok := List.all_eq_true.mp dm_all_nomem_cold j (List.mem_range.mpr hj)
    cases hcw : CODE_divmod_128_64[j]? with
    | none => simp [hcw] at hf
    | some w =>
      rw [hcw] at hf hok
      simp only [Bool.and_eq_true] at hok
      have hdec : decodeInstruction w = some i := hf
      have hnm : isNoMemInstr i = true := by unfold isNoMemWord at hok; rw [hdec] at hok; exact hok.1
      have hpc_eq : s.pc = SG_PC_divmod_128_64 + BitVec.ofNat 64 (4 * j) := by
        apply BitVec.eq_of_toNat_eq; simp only [SG_PC_divmod_128_64, BitVec.toNat_add, BitVec.toNat_ofNat]
        have hlt := s.pc.isLt; omega
      have hfs : fetch signImage s = some i := by
        unfold fetch; simp only [hpc, and_self, ↓reduceIte]
        change (match signImage.code[idx]? with | some word => decodeInstruction word | none => none) = some i
        rw [hsg_eq, hcw]; exact hdec
      exact PSteps.step (fetch_sgGuestImage_of_signImage hfs) hs (isNoMem_safe hnm) (hpc_eq ▸ hok.2) ih

theorem divmod128_64_cold (s : MachineState) (hpc : s.pc = SG_PC_divmod_128_64)
    (lo hi : Word) (d : Nat) (hd0 : 0 < d) (hd63 : d < 2 ^ 63)
    (ha0 : s.getReg .x10 = lo) (ha1 : s.getReg .x11 = hi) (ha2 : s.getReg .x12 = BitVec.ofNat 64 d) :
    let V : Nat := lo.toNat + hi.toNat * 2 ^ 64
    ∃ t : MachineState, ∃ k cyc : Nat,
      k ≤ 648 ∧ cyc ≤ 654 ∧
      ColdSteps s k cyc t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10 = BitVec.ofNat 64 ((V / d) % 2 ^ 64) ∧
      t.getReg .x11 = BitVec.ofNat 64 ((V / d) / 2 ^ 64) ∧
      t.getReg .x12 = BitVec.ofNat 64 (V % d) ∧
      RegsPreserved divmod128Clob s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  obtain ⟨t, k, cyc, hk, hc, st, rest⟩ :=
    S2795.Machine.LeafMathSpecs.divmod128_64_spec codeAt_dmColdImg s hpc lo hi d hd0 hd63 ha0 ha1 ha2
  exact ⟨t, k, cyc, hk, hc, steps_dmCold_to_cold st, rest⟩

/-! ### 2. Cold `fold_ok` (`SG_PC_fold_ok`, 27 words) -/

private abbrev foP (i : Nat) : Word := SG_PC_fold_ok + BitVec.ofNat 64 (4 * i)
private abbrev foC (i n : Nat) : List (BitVec 32) := (CODE_fold_ok.drop i).take n
shrincs_block foHeadC := symRun {} (foC 0 8) (foP 0) 30

private def foldColdImg : Image :=
  { code := List.replicate 3095 0#32 ++ CODE_fold_ok, data := [] }

private theorem codeAt_foldColdImg : CodeAt foldColdImg SG_PC_fold_ok CODE_fold_ok := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  rw [show (SG_PC_fold_ok.toNat - 4096) / 4 = 3095 from by decide]
  simp only [foldColdImg, List.drop_append, List.length_replicate, Nat.sub_self, List.drop_zero,
    List.drop_eq_nil_of_le le_rfl, List.nil_append]
  exact List.prefix_rfl

private theorem steps_drop_prefix {image : Image} {s u t : MachineState} {k1 c1 k2 c2 : Nat}
    (h1 : Steps image s k1 c1 u) (h2 : Steps image s k2 c2 t) (hle : k1 ≤ k2) :
    Steps image u (k2 - k1) (c2 - c1) t ∧ c1 ≤ c2 := by
  induction h1 generalizing k2 c2 with
  | refl s => exact ⟨by simpa using h2, Nat.zero_le _⟩
  | @step s m u i k c hf hs _ ih =>
    cases h2 with
    | refl => omega
    | @step _ m' _ i' k' c' hf' hs' tail =>
      rw [hf] at hf'; cases hf'
      rw [hs] at hs'; cases hs'
      obtain ⟨hrem, hcle⟩ := ih tail (by omega)
      refine ⟨?_, by omega⟩
      have heq1 : k' + 1 - (k + 1) = k' - k := by omega
      have heq2 : instructionCycles i + c' - (instructionCycles i + c) = c' - c := by omega
      rw [heq1, heq2]; exact hrem

private theorem fold_tail_ok :
    (List.range 19).all (fun d =>
      match CODE_fold_ok[8 + d]? with
      | some w => isNoMemWord w && coldPCBool (foP (8 + d))
      | none => false) = true := by decide

private def foldTailInstrOK (j : Nat) : Instruction → Bool
  | .base (.BGEU _ _ off) | .base (.BLTU _ _ off) =>
      let tgt := (foP j + signExtend13 off).toNat
      decide (SG_PC_fold_ok.toNat + 32 ≤ tgt ∧ tgt < SG_PC_fold_ok.toNat + 108 ∧ tgt % 4 = 0)
  | .base (.ADDI rd _ _) => rd != .x1
  | _ => false

private theorem fold_tail_instrs_ok :
    (List.range 19).all (fun d =>
      if 8 + d = 24 || 8 + d = 26 then true
      else match CODE_fold_ok[8 + d]? with
      | some w => match decodeInstruction w with | some i => foldTailInstrOK (8 + d) i | none => false
      | none => false) = true := by decide

private theorem fold_tail_step_in_range (s m : MachineState) (j : Nat) (hj1 : 8 ≤ j) (hj2 : j < 27) (hjr1 : j ≠ 24) (hjr2 : j ≠ 26)
    (hpc : s.pc = foP j) (i : Instruction) (hok : foldTailInstrOK j i = true)
    (hs : ordinaryStep s i = some m) :
    (SG_PC_fold_ok.toNat + 32 ≤ m.pc.toNat ∧ m.pc.toNat < SG_PC_fold_ok.toNat + 108 ∧ m.pc.toNat % 4 = 0) ∧
    m.getReg .x1 = s.getReg .x1 := by
  have hnext : SG_PC_fold_ok.toNat + 32 ≤ (foP j + 4#64).toNat ∧ (foP j + 4#64).toNat < SG_PC_fold_ok.toNat + 108 ∧ (foP j + 4#64).toNat % 4 = 0 := by
    have hfo : SG_PC_fold_ok.toNat = 16476 := by decide
    have h4 : (foP j + 4#64).toNat = 16476 + 4 * j + 4 := by
      unfold foP SG_PC_fold_ok; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    omega
  cases i with
  | word _ _ _ _ => simp [foldTailInstrOK] at hok
  | sraiw _ _ _ => simp [foldTailInstrOK] at hok
  | base b =>
    cases b <;> simp only [foldTailInstrOK, Bool.false_eq_true, decide_eq_true_eq] at hok
    · rename_i rd rs1 imm
      have hne : rd ≠ .x1 := by simpa using hok
      simp only [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, ↓reduceIte, Option.some.injEq] at hs
      subst hs
      exact ⟨by simp only [MachineState.setPC, hpc]; exact hnext,
        by simp only [MachineState.getReg_setPC]; exact MachineState.getReg_setReg_ne _ _ _ _ hne⟩
    · rename_i rs1 rs2 off
      simp only [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, ↓reduceIte, Option.some.injEq] at hs
      split at hs <;> (subst hs; refine ⟨by simp only [MachineState.setPC, hpc]; first | exact hok | exact hnext,
        by simp only [MachineState.getReg_setPC]⟩)
    · rename_i rs1 rs2 off
      simp only [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, ↓reduceIte, Option.some.injEq] at hs
      split at hs <;> (subst hs; refine ⟨by simp only [MachineState.setPC, hpc]; first | exact hok | exact hnext,
        by simp only [MachineState.getReg_setPC]⟩)

private theorem steps_foldTail_to_cold {s t : MachineState} {k c : Nat}
    (h : Steps foldColdImg s k c t)
    (hpc : SG_PC_fold_ok.toNat + 32 ≤ s.pc.toNat ∧ s.pc.toNat < SG_PC_fold_ok.toNat + 108 ∧ s.pc.toNat % 4 = 0)
    (hret_out : (s.getReg .x1 &&& ~~~1#64).toNat < SG_PC_fold_ok.toNat ∨ SG_PC_fold_ok.toNat + 108 ≤ (s.getReg .x1 &&& ~~~1#64).toNat) :
    ColdSteps s k c t := by
  induction h with
  | refl s => exact .refl s
  | @step s m u i k c hf hs tail ih =>
    have hfo : SG_PC_fold_ok.toNat = 16476 := by decide
    have hpc0 : 0x1000 ≤ s.pc.toNat ∧ s.pc.toNat % 4 = 0 := ⟨by omega, hpc.2.2⟩
    set idx := (s.pc.toNat - 0x1000) / 4
    have hidx_rng : 3095 + 8 ≤ idx ∧ idx < 3095 + 27 := by omega
    set j := idx - 3095
    have hj : 8 ≤ j ∧ j < 27 := by omega
    have hpc_eq : s.pc = foP j := by
      apply BitVec.eq_of_toNat_eq; simp only [foP, SG_PC_fold_ok, BitVec.toNat_add, BitVec.toNat_ofNat] at hpc ⊢; omega
    have hw_fc : foldColdImg.code[idx]? = CODE_fold_ok[j]? := by
      change (List.replicate 3095 0#32 ++ CODE_fold_ok)[idx]? = CODE_fold_ok[j]?
      rw [List.getElem?_append_right (by simp; omega), List.length_replicate]
    have hw_sg : signImage.code[idx]? = CODE_fold_ok[j]? := by
      obtain ⟨r, hr⟩ := codeAt_SG_fold_ok.2.2.2
      rw [show (SG_PC_fold_ok.toNat - 4096) / 4 = 3095 from by decide] at hr
      have hlen : CODE_fold_ok.length = 27 := rfl
      have hdrop : (signImage.code.drop 3095)[j]? = CODE_fold_ok[j]? := by rw [← hr, List.getElem?_append_left (by omega)]
      rw [← hdrop, List.getElem?_drop, show 3095 + j = idx by omega]
    unfold fetch at hf; simp only [hpc0, and_self, ↓reduceIte] at hf
    change (match foldColdImg.code[idx]? with | some word => decodeInstruction word | none => none) = some i at hf
    rw [hw_fc] at hf
    have hok := List.all_eq_true.mp fold_tail_ok (j - 8) (List.mem_range.mpr (by omega))
    rw [show 8 + (j - 8) = j by omega] at hok
    cases hcw : CODE_fold_ok[j]? with
    | none => rw [hcw] at hf; cases hf
    | some w =>
      rw [hcw] at hf hok
      simp only [Bool.and_eq_true] at hok
      have hdec : decodeInstruction w = some i := hf
      have hnm : isNoMemInstr i = true := by unfold isNoMemWord at hok; rw [hdec] at hok; exact hok.1
      have hfs : fetch signImage s = some i := by
        unfold fetch; simp only [hpc0, and_self, ↓reduceIte]
        change (match signImage.code[idx]? with | some word => decodeInstruction word | none => none) = some i
        rw [hw_sg, hcw]; exact hdec
      by_cases hjret : j = 24 ∨ j = 26
      · have hw_ret : w = 0x00008067#32 := by
          rcases hjret with h24 | h26
          · rw [h24, show CODE_fold_ok[24]? = some 0x00008067#32 from rfl] at hcw; exact (Option.some.inj hcw).symm
          · rw [h26, show CODE_fold_ok[26]? = some 0x00008067#32 from rfl] at hcw; exact (Option.some.inj hcw).symm
        rw [hw_ret, decode_ret] at hdec; cases hdec
        have hz12 : BitVec.signExtend 64 0#12 = 0#64 := rfl
        simp only [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, MachineState.setReg, signExtend12,
          hz12, BitVec.add_zero, ↓reduceIte, Option.some.injEq] at hs
        subst hs
        cases tail with
        | refl =>
          exact PSteps.step (fetch_sgGuestImage_of_signImage hfs)
            (by simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, MachineState.setReg, signExtend12])
            trivial (hpc_eq ▸ hok.2) (PSteps.refl _)
        | @step _ _ _ _ _ _ hf2 _ _ =>
          exfalso; unfold fetch at hf2
          by_cases hm : 0x1000 ≤ (s.getReg .x1 &&& ~~~1#64).toNat ∧ (s.getReg .x1 &&& ~~~1#64).toNat % 4 = 0
          case neg => simp only [MachineState.setPC, hm, ↓reduceIte] at hf2; cases hf2
          simp only [hm, and_self, ↓reduceIte, MachineState.setPC] at hf2
          set idx2 := ((s.getReg .x1 &&& ~~~1#64).toNat - 0x1000) / 4
          have hout2 : idx2 < 3095 ∨ 3122 ≤ idx2 := by omega
          rcases hout2 with hlt2 | hge2
          · have h0 : foldColdImg.code[idx2]? = some 0#32 := by
              change (List.replicate 3095 0#32 ++ CODE_fold_ok)[idx2]? = some 0#32
              rw [List.getElem?_append_left (by simp [hlt2]), List.getElem?_replicate, if_pos hlt2]
            rw [h0] at hf2; simp [show decodeInstruction 0#32 = none from by decide] at hf2
          · have hnone : foldColdImg.code[idx2]? = none := by
              rw [List.getElem?_eq_none_iff]; simp only [foldColdImg, List.length_append, List.length_replicate]
              have : CODE_fold_ok.length = 27 := rfl; omega
            rw [hnone] at hf2; cases hf2
      · have hjr1 : j ≠ 24 := fun h => hjret (Or.inl h)
        have hjr2 : j ≠ 26 := fun h => hjret (Or.inr h)
        have hti : foldTailInstrOK j i = true := by
          have h1 := List.all_eq_true.mp fold_tail_instrs_ok (j - 8) (List.mem_range.mpr (by omega))
          rw [show 8 + (j - 8) = j by omega] at h1
          have hif : (decide (j = 24) || decide (j = 26)) = false := by simp [hjr1, hjr2]
          simp only [hif, Bool.false_eq_true, ↓reduceIte, hcw, hdec] at h1; exact h1
        obtain ⟨hmpc, hmx1⟩ := fold_tail_step_in_range s m j hj.1 (by omega) hjr1 hjr2 hpc_eq i hti hs
        exact PSteps.step (fetch_sgGuestImage_of_signImage hfs) hs (isNoMem_safe hnm) (hpc_eq ▸ hok.2)
          (ih hmpc (by rw [hmx1]; exact hret_out))

theorem foldOk_cold (s : MachineState) (l : Nat) (ds : List Nat)
    (hpc : s.pc = SG_PC_fold_ok) (hl : l < 4)
    (h10 : s.getReg .x10 = BitVec.ofNat 64 (htL l))
    (hw : WDigs s ds (htL l)) (hds : ∀ i < htL l, ds.getD i 0 < 2 ^ 64)
    (hret_out : (s.getReg .x1 &&& ~~~1#64).toNat < SG_PC_fold_ok.toNat ∨ SG_PC_fold_ok.toNat + 108 ≤ (s.getReg .x1 &&& ~~~1#64).toNat) :
    ∃ t k, k ≤ 37 ∧ ColdSteps s k k t ∧
      t.getReg .x10 = (if Fold.FoldOK l ds then 3#64 else 0#64) ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      RegsPreserved [.x5, .x6, .x7, .x10, .x28] s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  obtain ⟨t, k, hk, st_all, h10', htpc, hreg, hmem⟩ :=
    foldOk_of codeAt_foldColdImg s l ds hpc hl h10 hw hds
  have hobl : foHeadC.res.obligsSafe s := by
    simp only [Result.obligsSafe, foHeadC.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BinOp.eval, h10]
    clear * - hl; interval_cases l <;> decide
  have hobl0 : foHeadC.res.obligs s := by
    simp only [Result.obligs, foHeadC.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, h10]
    clear * - hl; interval_cases l <;> decide
  have st_hd_cold : ColdSteps s 8 8 (foHeadC.res.toState s) :=
    symRun_cold_sound foHeadC (CodeAt.sub codeAt_SG_fold_ok 0 8 (by decide)) s (hpc.trans (by decide)) hobl
  have st_hd_fi : Steps foldColdImg s 8 8 (foHeadC.res.toState s) :=
    symRun_sound foHeadC (CodeAt.sub codeAt_foldColdImg 0 8 (by decide)) s (hpc.trans (by decide)) hobl0
  set u := foHeadC.res.toState s
  have hu_pc : u.pc = SG_PC_fold_ok + 32#64 := by simp only [u, Result.toState_pc, foHeadC.res, E.eval]; decide
  have hu_x1 : u.getReg .x1 = s.getReg .x1 := by simp only [u, Result.toState_getReg, foHeadC.res, RegFile.get, E.eval]
  have hk8 : 8 ≤ k := by
    by_contra hlt
    have hfo : SG_PC_fold_ok.toNat = 16476 := by decide
    have hrem : ∃ d c', 0 < d ∧ Steps foldColdImg t d c' u :=
      ⟨8 - k, 8 - k, by omega, (steps_drop_prefix st_all st_hd_fi (by omega)).1⟩
    obtain ⟨d, c', hd0, hrem⟩ := hrem
    generalize hu' : u = u0 at hrem
    cases hrem with
    | refl => omega
    | @step _ _ _ _ _ _ hf' _ _ =>
      unfold fetch at hf'
      by_cases hm : 0x1000 ≤ t.pc.toNat ∧ t.pc.toNat % 4 = 0
      case neg => simp [hm] at hf'
      simp only [hm, and_self, ↓reduceIte] at hf'
      rw [htpc] at hm hf'
      set idx2 := ((s.getReg .x1 &&& ~~~1#64).toNat - 0x1000) / 4
      have hout2 : idx2 < 3095 ∨ 3122 ≤ idx2 := by omega
      rcases hout2 with hlt2 | hge2
      · have h0 : foldColdImg.code[idx2]? = some 0#32 := by
          change (List.replicate 3095 0#32 ++ CODE_fold_ok)[idx2]? = some 0#32
          rw [List.getElem?_append_left (by simp [hlt2]), List.getElem?_replicate, if_pos hlt2]
        rw [h0] at hf'; simp [show decodeInstruction 0#32 = none from by decide] at hf'
      · have hnone : foldColdImg.code[idx2]? = none := by
          rw [List.getElem?_eq_none_iff]; simp only [foldColdImg, List.length_append, List.length_replicate]
          have : CODE_fold_ok.length = 27 := rfl; omega
        rw [hnone] at hf'; cases hf'
  obtain ⟨st_tail_fi, _⟩ := steps_drop_prefix st_hd_fi st_all hk8
  have st_tail_cold := steps_foldTail_to_cold st_tail_fi (by rw [hu_pc]; unfold SG_PC_fold_ok; decide) (by rw [hu_x1]; exact hret_out)
  exact ⟨t, k, hk, (st_hd_cold.trans st_tail_cold).of_eq (by omega) (by omega), h10', htpc, hreg, hmem⟩

/-! ### 3. Cold `leaf_pos` (`SG_PC_leaf_pos`, 7w) and `fold_buf` (`SG_PC_fold_buf`, 7w) -/

theorem leafPos_cold (s : MachineState) (hpc : s.pc = SG_PC_leaf_pos) (l lf : Nat)
    (hl : l < 4) (hlf : lf < htN l) (ha0 : s.getReg .x10 = BitVec.ofNat 64 lf)
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 (htDeep l)) :
    ∃ t, ColdSteps s 7 7 t ∧ t.getReg .x10 = BitVec.ofNat 64 (leafIdx l lf) ∧
      t.getReg .x11 = BitVec.ofNat 64 (shallow l lf) ∧ Ret s t [.x5, .x10, .x11] [] := by
  have hN : htN l ≤ 992 := by interval_cases l <;> decide
  have hD : htDeep l ≤ 960 ∧ htDeep l % 2 = 0 := by interval_cases l <;> decide
  have hcode6 : CodeAt signImage SG_PC_leaf_pos lpA := by
    have h := CodeAt.sub codeAt_SG_leaf_pos 0 6 (by decide)
    rwa [show SG_PC_leaf_pos + BitVec.ofNat 64 (4 * 0) = SG_PC_leaf_pos from BitVec.add_zero _] at h
  have st1 := symRun_cold_reloc lpASym rfl hcode6 s hpc
    (by simp [Result.obligsSafe, lpASym.res, Oblig.allSafe])
  have pc1 : lpASym.res.pc.eval s + (SG_PC_leaf_pos - 0x1000#64) = SG_PC_leaf_pos + BitVec.ofNat 64 (4 * 6) :=
    bv_reloc_eq SG_PC_leaf_pos _ _ (by simp [lpASym.res, E.eval])
  have st2 := PSteps.of_ret (P := ColdPC) (codeAt_sgGuest_of_sign codeAt_SG_leaf_pos) 6 rfl
    (lpASym.res.st.toState s (lpASym.res.pc.eval s + (SG_PC_leaf_pos - 0x1000#64))) pc1
    (by rw [pc1]; exact coldRangeBool_spec (pc := SG_PC_leaf_pos) (n := 7) (by decide) 6 (by decide))
  have hult : (BitVec.ofNat 64 lf).ult (BitVec.ofNat 64 (htDeep l)) = decide (lf < htDeep l) := by
    rw [S2795.Machine.VfCommonHelpers.bv_ult_eq, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  refine ⟨_, st1.trans st2, ?_, ?_, rfl, fun r hr => ?_, fun a _ => ?_⟩
  · rw [MachineState.getReg_setPC]
    simp only [SymState.toState_getReg, lpASym.res, RegFile.get, E.eval, BinOp.eval, ha0, ha1, hult]
    by_cases h : lf < htDeep l
    · rw [show leafIdx l lf = lf from if_neg (by omega)]; simp [h]
    · rw [show leafIdx l lf = htDeep l / 2 + (lf - htDeep l) from if_pos (by omega)]
      have e : (BitVec.ofNat 64 (htDeep l) >>> ((1#64 : Word).toNat % 64) : Word) = BitVec.ofNat 64 (htDeep l / 2) := by
        apply BitVec.eq_of_toNat_eq
        rw [show (1#64 : Word).toNat % 64 = 1 from rfl, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
            BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
      simp only [h, decide_false, Bool.false_eq_true, if_false]
      rw [e, show ((0 : Word) + 18446744073709551615#64) = BitVec.allOnes 64 from by decide,
          BitVec.and_allOnes, bv_ofNat_sub (by omega) (by omega)]
      congr 1; omega
  · rw [MachineState.getReg_setPC]
    simp only [SymState.toState_getReg, lpASym.res, RegFile.get, E.eval, BinOp.eval, ha0, ha1, hult]
    by_cases h : lf < htDeep l
    · rw [show shallow l lf = 0 from if_neg (by omega)]; simp only [h, decide_true, if_true]; decide
    · rw [show shallow l lf = 1 from if_pos (by omega)]; simp only [h, decide_false, Bool.false_eq_true, if_false]; decide
  · rw [MachineState.getReg_setPC]; exact SymState.regsPreserved (clob := [.x5, .x10, .x11]) rfl s _ r hr
  · rw [MachineState.getMem_setPC]; exact SymState.memEq_of_nil rfl s _ a

private def fbBodyC : List (BitVec 32) := CODE_fold_buf.take 6
shrincs_block fbBodyCSym := symRun {} fbBodyC 0x1000#64 30

theorem foldBuf_cold (s : MachineState) (L : Nat) (hpc : s.pc = SG_PC_fold_buf)
    (h3 : 3 ≤ L) (h22 : L ≤ 22) (h10 : s.getReg .x10 = BitVec.ofNat 64 L) :
    ∃ t, ColdSteps s 7 7 t ∧
      t.getReg .x10 = BitVec.ofNat 64 (0x15d0 + 16 * L) ∧
      t.getReg .x24 = s.getReg .x24 >>> (L - 3) ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      RegsPreserved [.x5, .x6, .x10, .x24] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have hcode6 : CodeAt signImage SG_PC_fold_buf fbBodyC := by
    have h := CodeAt.sub codeAt_SG_fold_buf 0 6 (by decide)
    rwa [show SG_PC_fold_buf + BitVec.ofNat 64 (4 * 0) = SG_PC_fold_buf from BitVec.add_zero _] at h
  have st1 := symRun_cold_reloc fbBodyCSym rfl hcode6 s hpc
    (by simp [Result.obligsSafe, fbBodyCSym.res, Oblig.allSafe])
  set u := fbBodyCSym.res.st.toState s (fbBodyCSym.res.pc.eval s + (SG_PC_fold_buf - 0x1000#64)) with hu
  have hupc : u.pc = SG_PC_fold_buf + BitVec.ofNat 64 (4 * 6) := by
    simp only [hu, SymState.toState_pc, fbBodyCSym.res, E.eval]; exact bv_reloc_eq SG_PC_fold_buf _ _ rfl
  have hreg : RegsPreserved [.x5, .x6, .x10, .x24] s u := SymState.regsPreserved rfl s _
  have st2 := PSteps.of_ret (P := ColdPC) (codeAt_sgGuest_of_sign codeAt_SG_fold_buf) 6 rfl u hupc
    (by rw [hupc]; exact coldRangeBool_spec (pc := SG_PC_fold_buf) (n := 7) (by decide) 6 (by decide))
  refine ⟨_, st1.trans st2, ?_, ?_, ?_, fun r hr => ?_, fun a => ?_⟩
  · rw [MachineState.getReg_setPC]
    simp only [hu, SymState.toState_getReg, fbBodyCSym.res, RegFile.get, E.eval, BinOp.eval, h10]
    interval_cases L <;> decide
  · rw [MachineState.getReg_setPC]
    simp only [hu, SymState.toState_getReg, fbBodyCSym.res, RegFile.get, E.eval, BinOp.eval, h10]
    interval_cases L <;> rfl
  · change u.getReg .x1 &&& ~~~1#64 = _; rw [hreg .x1 (by decide)]
  · rw [MachineState.getReg_setPC]; exact hreg r hr
  · rw [MachineState.getMem_setPC]; exact SymState.memEq_of_nil rfl s _ a

/-! ### 4. Cold `unrank_half` (`SG_PC_unrank_half`, 15w) and `unrank_wots` (`SG_PC_unrank_wots`, 53w) -/

section WotsCold
open ShrincsGolfCandidate.S2795.WotsCode ShrincsGolfCandidate.S2769.Machine.WDp

private def cuhI : List (BitVec 32) := CODE_unrank_half.take 1
private def cuhA : List (BitVec 32) := (CODE_unrank_half.drop 1).take 2
private def cuhB : List (BitVec 32) := (CODE_unrank_half.drop 3).take 2
private def cuhC : List (BitVec 32) := (CODE_unrank_half.drop 5).take 3
private def cuhD : List (BitVec 32) := (CODE_unrank_half.drop 8).take 6
shrincs_block cuhIs := symRun {} cuhI 0x1000#64 30
shrincs_block cuhAs := symRun {} cuhA 0x1000#64 30
shrincs_block cuhBs := symRun {} cuhB 0x1000#64 30
shrincs_block cuhCs := symRun {} cuhC 0x1000#64 30
shrincs_block cuhDs := symRun {} cuhD 0x1000#64 30
private theorem cuhIi : allPcIndep cuhI = true := rfl
private theorem cuhAi : allPcIndep cuhA = true := rfl
private theorem cuhBi : allPcIndep cuhB = true := rfl
private theorem cuhCi : allPcIndep cuhC = true := rfl
private theorem cuhDi : allPcIndep cuhD = true := rfl

section
variable (s : MachineState)

private theorem cuhI_run (hpc : s.pc = SG_PC_unrank_half) :
    ∃ t, ColdSteps s 1 1 t ∧ t.pc = SG_PC_unrank_half + BitVec.ofNat 64 (4 * 1) ∧ t.getReg .x7 = 8192#64 ∧
      RegsPreserved [.x7] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have h := symRun_cold_reloc cuhIs cuhIi
    (by have h := CodeAt.sub codeAt_SG_unrank_half 0 1 (by decide)
        rwa [show SG_PC_unrank_half + BitVec.ofNat 64 (4 * 0) = SG_PC_unrank_half from BitVec.add_zero SG_PC_unrank_half] at h)
    s hpc (by simp [Result.obligsSafe, cuhIs.res, Oblig.allSafe])
  exact ⟨_, h, bv_reloc_eq SG_PC_unrank_half _ _ rfl, rfl, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩

private theorem cuhA_run (hpc : s.pc = SG_PC_unrank_half + BitVec.ofNat 64 (4 * 1)) :
    ∃ t, ColdSteps s 2 2 t ∧ t.pc = SG_PC_unrank_half + BitVec.ofNat 64 (4 * 3) ∧
      t.getReg .x11 = s.getReg .x11 - s.getReg .x7 ∧ t.getReg .x28 = s.getReg .x11 - s.getReg .x7 ∧
      RegsPreserved [.x11, .x28] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have h := symRun_cold_reloc cuhAs cuhAi (CodeAt.sub codeAt_SG_unrank_half 1 2 (by decide)) s hpc
    (by simp [Result.obligsSafe, cuhAs.res, Oblig.allSafe])
  exact ⟨_, h, bv_reloc_off SG_PC_unrank_half _ _ _ (by simp [cuhAs.res, E.eval]), rfl, rfl,
    SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩

private theorem cuhB_run (hpc : s.pc = SG_PC_unrank_half + BitVec.ofNat 64 (4 * 3)) (hv : safeAccessValid (s.getReg .x11) 8 = true) :
    ∃ t, ColdSteps s 2 2 t ∧
      t.pc = (if (s.getReg .x10).ult (s.getMem (s.getReg .x11)) = true
              then SG_PC_unrank_half + BitVec.ofNat 64 (4 * 8)
              else SG_PC_unrank_half + BitVec.ofNat 64 (4 * 5)) ∧
      t.getReg .x5 = s.getMem (s.getReg .x11) ∧ RegsPreserved [.x5] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have h := symRun_cold_reloc cuhBs cuhBi (CodeAt.sub codeAt_SG_unrank_half 3 2 (by decide)) s hpc
    (by simpa [Result.obligsSafe, cuhBs.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval] using hv)
  refine ⟨_, h, ?_, rfl, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
  exact br_pc (x := 4116#64) (y := 4104#64) rfl (by decide) (by decide)

private theorem cuhC_run (hpc : s.pc = SG_PC_unrank_half + BitVec.ofNat 64 (4 * 5)) :
    ∃ t, ColdSteps s 3 3 t ∧ t.pc = SG_PC_unrank_half + BitVec.ofNat 64 (4 * 3) ∧
      t.getReg .x10 = s.getReg .x10 - s.getReg .x5 ∧ t.getReg .x11 = s.getReg .x11 - 8#64 ∧
      RegsPreserved [.x10, .x11] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have h := symRun_cold_reloc cuhCs cuhCi (CodeAt.sub codeAt_SG_unrank_half 5 3 (by decide)) s hpc
    (by simp [Result.obligsSafe, cuhCs.res, Oblig.allSafe])
  refine ⟨_, h, bv_reloc_off SG_PC_unrank_half _ _ _ (by simp [cuhCs.res, E.eval]), rfl,
    sub_imm _ _ 18446744073709551608#64 (by decide), SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩

private theorem cuhD_run (hpc : s.pc = SG_PC_unrank_half + BitVec.ofNat 64 (4 * 8)) (hv : safeAccessValid (s.getReg .x13) 8 = true) :
    ∃ t, ColdSteps s 6 6 t ∧
      t.pc = (if (s.getReg .x14 - 1#64 != 0#64) = true
              then SG_PC_unrank_half + BitVec.ofNat 64 (4 * 1)
              else SG_PC_unrank_half + BitVec.ofNat 64 (4 * 14)) ∧
      t.getReg .x13 = s.getReg .x13 + 8#64 ∧ t.getReg .x14 = s.getReg .x14 - 1#64 ∧
      RegsPreserved [.x6, .x13, .x14] s t ∧
      ∀ a, t.getMem a = if a = s.getReg .x13 then (s.getReg .x28 - s.getReg .x11) >>> 3 else s.getMem a := by
  have h := symRun_cold_reloc cuhDs cuhDi (CodeAt.sub codeAt_SG_unrank_half 8 6 (by decide)) s hpc
    (by simpa [Result.obligsSafe, cuhDs.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval] using hv)
  refine ⟨_, h, ?_, rfl, ?_, SymState.regsPreserved rfl s _, fun a => ?_⟩
  · exact br_pc (x := 4068#64) (y := 4120#64)
      (congrArg (· != 0#64) (sub_imm (s.getReg .x14) 1#64 18446744073709551615#64 (by decide))) (by decide) (by decide)
  · exact sub_imm _ _ 18446744073709551615#64 (by decide)
  · simp only [SymState.toState_getMem, cuhDs.res, memEval, Addr.eval, E.eval, BinOp.eval, BitVec.add_zero]
    rfl
end

private theorem scan_run_c {tbl w V k sm : Nat} (hw : w ≤ 54) (hk : k ≤ 10) (hsm : sm ≤ V)
    (hV : V ≤ 445) (ht8 : tbl % 8 = 0) (htb : tbl ≤ 0x28000) : ∀ (fuel d r : Nat) (s : MachineState),
    s.pc = SG_PC_unrank_half + BitVec.ofNat 64 (4 * 3) →
    DpInMem s tbl w V → r < ∑ j ∈ Finset.range fuel, dc w k sm (d + j) → r < 2 ^ 64 →
    s.getReg .x10 = BitVec.ofNat 64 r → s.getReg .x11 = BitVec.ofNat 64 (ent tbl k (sm - d)) →
    ∃ t, ColdSteps s (5 * ((find (dc w k sm) fuel d r).1 - d) + 2) (5 * ((find (dc w k sm) fuel d r).1 - d) + 2) t ∧
      t.pc = SG_PC_unrank_half + BitVec.ofNat 64 (4 * 8) ∧ t.getReg .x10 = BitVec.ofNat 64 (find (dc w k sm) fuel d r).2 ∧
      t.getReg .x11 = BitVec.ofNat 64 (ent tbl k (sm - (find (dc w k sm) fuel d r).1)) ∧
      RegsPreserved [.x5, .x10, .x11] s t ∧ ∀ a, t.getMem a = s.getMem a
  | 0, _, _, _, _, _, hr, _, _, _ => by simp at hr
  | fuel + 1, d, r, s, hpc, hdp, hr, hr64, h10, h11 => by
    have hd := dc_le hr
    have he : 8 ≤ ent tbl k (sm - d) ∧ ent tbl k (sm - d) < 0x100000 ∧ ent tbl k (sm - d) % 8 = 0 := by unfold ent; omega
    obtain ⟨t1, s1, p1, v1, r1, m1⟩ := cuhB_run s hpc (by
      rw [h11]; exact safeAccessValid_of_nat _ 8 (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega)
        (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega) (Or.inl (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold VM_LO; omega)))
    have hmem : s.getMem (s.getReg .x11) = BitVec.ofNat 64 (dc w k sm d) := by
      rw [h11, dc, if_pos hd]; exact hdp k (by omega) (sm - d) (by omega)
    have hlt : dc w k sm d < 2 ^ 64 := by rw [dc, if_pos hd]; exact cnt_lt64 hw (by omega) _
    rw [hmem, h10, BitVec.ult, bv_ofNat_toNat_of_lt hr64, bv_ofNat_toNat_of_lt hlt] at p1
    simp only [decide_eq_true_eq] at p1
    rw [find]
    by_cases hlt' : r < dc w k sm d
    · rw [if_pos hlt'] at p1 ⊢
      exact ⟨t1, s1.of_eq (by simp) (by simp), p1, (r1 _ (by decide)).trans h10, (r1 _ (by decide)).trans h11, r1.mono (by decide), m1⟩
    · rw [if_neg hlt'] at p1 ⊢
      have hr' := sum_shift hr hlt'
      have hd' := dc_le hr'
      obtain ⟨t2, s2, p2, v10, v11, r2, m2⟩ := cuhC_run t1 p1
      have hf := find_spec (dc w k sm) fuel (d + 1) _ hr'
      obtain ⟨t3, s3, p3, w10, w11, r3, m3⟩ := scan_run_c hw hk hsm hV ht8 htb fuel (d + 1) (r - dc w k sm d) t2 p2
        (fun i hi x hx => by rw [m2, m1]; exact hdp i hi x hx) hr' (by omega)
        (by rw [v10, r1 .x10 (by decide), h10, v1, hmem, bv_ofNat_sub (by omega) hr64])
        (by rw [v11, r1 .x11 (by decide), h11, show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_sub (by omega) (by omega)]
            congr 1; unfold ent; omega)
      refine ⟨t3, ((s1.trans s2).trans s3).of_eq (by omega) (by omega), p3, w10, w11, ?_, fun a => by rw [m3, m2, m1]⟩
      exact ((r1.trans r2 (c := [.x5, .x10, .x11]) (by decide) (by decide)).trans r3 (by decide) (by decide))

private theorem digits_run_c {tbl w V : Nat} (hw : w ≤ 54)
    (hV : V ≤ 445) (ht8 : tbl % 8 = 0) (htb : tbl ≤ 0x28000) (htl : 0x10000 ≤ tbl) : ∀ (k sm r p : Nat) (s : MachineState),
    s.pc = SG_PC_unrank_half + BitVec.ofNat 64 (4 * 1) →
    k ≤ 10 → sm ≤ V → DpInMem s tbl w V → r < cntW w (k + 1) sm → p % 8 = 0 → p + 8 * (k + 1) ≤ 0x10000 → s.getReg .x7 = 8192#64 →
    s.getReg .x10 = BitVec.ofNat 64 r → s.getReg .x11 = BitVec.ofNat 64 (ent tbl (k + 1) sm) → s.getReg .x13 = BitVec.ofNat 64 p →
    s.getReg .x14 = BitVec.ofNat 64 (k + 1) →
    ∃ t, ColdSteps s (10 * (k + 1) + 5 * sm) (10 * (k + 1) + 5 * sm) t ∧ t.pc = SG_PC_unrank_half + BitVec.ofNat 64 (4 * 14) ∧
      t.getReg .x13 = BitVec.ofNat 64 (p + 8 * (k + 1)) ∧ RegsPreserved WDp.halfClob s t ∧ MemEqOutside [(p, p + 8 * (k + 1))] s t ∧
      ∀ i < k + 1, t.getMem (BitVec.ofNat 64 (p + 8 * i)) = BitVec.ofNat 64 ((unrankHalf w (k + 1) sm r).getD i 0) := by
  intro k
  have key : ∀ (k sm r p : Nat) (s : MachineState), s.pc = SG_PC_unrank_half + BitVec.ofNat 64 (4 * 1) →
      k ≤ 10 → sm ≤ V → DpInMem s tbl w V → r < cntW w (k + 1) sm → p % 8 = 0 → p + 8 * (k + 1) ≤ 0x10000 → s.getReg .x7 = 8192#64 →
      s.getReg .x10 = BitVec.ofNat 64 r → s.getReg .x11 = BitVec.ofNat 64 (ent tbl (k + 1) sm) → s.getReg .x13 = BitVec.ofNat 64 p →
      s.getReg .x14 = BitVec.ofNat 64 (k + 1) →
      let x := digFind w k sm w 0 r
      x.1 ≤ sm ∧ x.2 < cntW w k (sm - x.1) ∧ ∃ t, ColdSteps s (10 + 5 * x.1) (10 + 5 * x.1) t ∧
        t.pc = (if k = 0 then SG_PC_unrank_half + BitVec.ofNat 64 (4 * 14) else SG_PC_unrank_half + BitVec.ofNat 64 (4 * 1)) ∧
        t.getReg .x10 = BitVec.ofNat 64 x.2 ∧ t.getReg .x11 = BitVec.ofNat 64 (ent tbl k (sm - x.1)) ∧
        t.getReg .x13 = BitVec.ofNat 64 (p + 8) ∧ t.getReg .x14 = BitVec.ofNat 64 k ∧
        RegsPreserved WDp.halfClob s t ∧ ∀ a, t.getMem a = if a = BitVec.ofNat 64 p then BitVec.ofNat 64 x.1 else s.getMem a := by
    intro k sm r p s hpc hk hsm hdp hr hp hpe h7 h10 h11 h13 h14 x
    have hxe : x = find (dc w k sm) w 0 r := digFind_eq ..
    have hr' : r < ∑ j ∈ Finset.range w, dc w k sm (0 + j) := by simp only [Nat.zero_add]; exact hr
    obtain ⟨-, -, f3, -⟩ := find_spec _ _ _ _ hr'
    rw [← hxe] at f3
    have hx1 : x.1 ≤ sm := by by_contra h; rw [dc, if_neg h] at f3; omega
    rw [dc, if_pos hx1] at f3
    obtain ⟨t1, s1, p1, a11, a28, r1, m1⟩ := cuhA_run s hpc
    have e1 : s.getReg .x11 - s.getReg .x7 = BitVec.ofNat 64 (ent tbl k sm) := by
      rw [h11, h7, show (8192#64 : Word) = BitVec.ofNat 64 8192 from rfl, bv_ofNat_sub (by unfold ent; omega) (by unfold ent; omega)]
      exact congrArg (BitVec.ofNat 64) (by unfold ent; omega)
    rw [e1] at a11 a28
    obtain ⟨t2, s2, p2, b10, b11, r2, m2⟩ := scan_run_c hw hk hsm hV ht8 htb w 0 r t1 p1
      (fun i hi x hx => by rw [m1]; exact hdp i hi x hx) hr'
      (hr.trans (cnt_lt64 hw (by omega) _)) ((r1 _ (by decide)).trans h10) a11
    rw [← hxe] at s2 b10 b11
    obtain ⟨t3, s3, p3, c13, c14, r3, m3⟩ := cuhD_run t2 p2 (by
      rw [r2 .x13 (by decide), r1 .x13 (by decide), h13]; exact safeAv hp (by omega) (Or.inl (by unfold VM_LO; omega)))
    rw [r2 .x14 (by decide), r1 .x14 (by decide), h14, show (1#64 : Word) = BitVec.ofNat 64 1 from rfl,
      bv_ofNat_sub (by omega) (by omega), Nat.add_sub_cancel] at c14 p3
    rw [r2 .x13 (by decide), r1 .x13 (by decide), h13] at c13 m3
    refine ⟨hx1, f3, t3, ((s1.trans s2).trans s3).of_eq (by omega) (by omega), ?_, (r3 _ (by decide)).trans b10, (r3 _ (by decide)).trans b11,
      c13.trans (ofNat_add p 8), c14, (r1.trans r2 (c := WDp.halfClob) (by decide) (by decide)).trans r3 (by decide) (by decide), fun a => ?_⟩
    · rw [p3]
      by_cases h0 : k = 0
      · subst h0; rfl
      · rw [if_neg h0, if_pos (bne_iff_ne.2 (ofNat_ne (b := 0) (by omega) (by omega) h0))]
    · rw [m3, m2, m1]
      congr 1
      rw [r2 .x28 (by decide), a28, b11, bv_ofNat_sub (by unfold ent; omega) (by unfold ent; omega)]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, bv_ofNat_toNat_of_lt (by unfold ent; omega), bv_ofNat_toNat_of_lt (by omega)]
      unfold ent; omega
  induction k with
  | zero =>
    intro sm r p s hpc hk hsm hdp hr hp hpe h7 h10 h11 h13 h14
    obtain ⟨h1, h2, t, s1, p1, -, -, c13, -, r1, m1⟩ := key 0 sm r p s hpc hk hsm hdp hr hp hpe h7 h10 h11 h13 h14
    generalize hx : digFind w 0 sm w 0 r = x at *
    have hsx : sm = x.1 := by
      simp only [cntW] at h2
      split_ifs at h2 <;> omega
    refine ⟨t, s1.of_eq (by omega) (by omega), p1, c13, r1, fun a ha => ?_, fun i hi => ?_⟩
    · rw [m1, if_neg]
      rintro rfl
      have := ha _ List.mem_cons_self
      rw [bv_ofNat_toNat_of_lt (by omega)] at this; omega
    · obtain rfl : i = 0 := by omega
      rw [Nat.mul_zero, Nat.add_zero, m1, if_pos rfl, unrankHalf, hx]; rfl
  | succ k ih =>
    intro sm r p s hpc hk hsm hdp hr hp hpe h7 h10 h11 h13 h14
    obtain ⟨h1, h2, t, s1, p1, c10, c11, c13, c14, r1, m1⟩ := key (k + 1) sm r p s hpc hk hsm hdp hr hp hpe h7 h10 h11 h13 h14
    generalize hx : digFind w (k + 1) sm w 0 r = x at *
    obtain ⟨u, s2, p2, d13, r2, m2, dg⟩ := ih (sm - x.1) x.2 (p + 8) t p1 (by omega) (by omega)
      (fun i hi y hy => by
        rw [m1, if_neg (ofNat_ne (by omega) (by omega) (by omega))]; exact hdp i hi y hy) h2 (by omega) (by omega)
      ((r1 _ (by decide)).trans h7) c10 c11 c13 c14
    refine ⟨u, (s1.trans s2).of_eq (by omega) (by omega), p2, d13.trans (by congr 1; omega), r1.trans r2 (fun _ h => h) (fun _ h => h), fun a ha => ?_, fun i hi => ?_⟩
    · have := ha _ List.mem_cons_self
      simp only at this
      rw [m2 a (fun q hq => by rw [List.mem_singleton.1 hq]; simp only; omega), m1, if_neg]
      rintro rfl
      rw [bv_ofNat_toNat_of_lt (by omega)] at this; omega
    · rw [unrankHalf, hx]
      rcases i with _ | i
      · rw [Nat.mul_zero, Nat.add_zero, m2 _ (fun q hq => by rw [List.mem_singleton.1 hq, bv_ofNat_toNat_of_lt (by omega)]; simp only; omega), m1, if_pos rfl]; rfl
      · rw [show p + 8 * (i + 1) = p + 8 + 8 * i by omega, dg i (by omega)]; rfl

theorem unrankHalf_cold {tbl w V : Nat} (hw : w ≤ 54)
    (hV : V ≤ 445) (ht8 : tbl % 8 = 0) (htb : tbl ≤ 0x28000) (htl : 0x10000 ≤ tbl) (k sm r p : Nat) (s : MachineState) (hpc : s.pc = SG_PC_unrank_half)
    (hk : 0 < k) (hk' : k ≤ 11) (hsm : sm ≤ V) (hdp : DpInMem s tbl w V) (hr : r < cntW w k sm) (hp : p % 8 = 0) (hpe : p + 8 * k ≤ 0x10000)
    (h10 : s.getReg .x10 = BitVec.ofNat 64 r) (h11 : s.getReg .x11 = BitVec.ofNat 64 (ent tbl k sm)) (h13 : s.getReg .x13 = BitVec.ofNat 64 p)
    (h14 : s.getReg .x14 = BitVec.ofNat 64 k) :
    ∃ t, ColdSteps s (10 * k + 5 * sm + 2) (10 * k + 5 * sm + 2) t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x13 = BitVec.ofNat 64 (p + 8 * k) ∧ RegsPreserved (.x7 :: WDp.halfClob) s t ∧ MemEqOutside [(p, p + 8 * k)] s t ∧
      ∀ i < k, t.getMem (BitVec.ofNat 64 (p + 8 * i)) = BitVec.ofNat 64 ((unrankHalf w k sm r).getD i 0) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  obtain ⟨t1, s1, p1, a7, r1, m1⟩ := cuhI_run s hpc
  obtain ⟨t2, s2, p2, b13, r2, m2, dg⟩ := digits_run_c hw hV ht8 htb htl k sm r p t1 p1 (by omega) hsm
    (fun i hi x hx => by rw [m1]; exact hdp i hi x hx) hr hp hpe a7
    ((r1 _ (by decide)).trans h10) ((r1 _ (by decide)).trans h11) ((r1 _ (by decide)).trans h13) ((r1 _ (by decide)).trans h14)
  have hret_c : ColdPC (SG_PC_unrank_half + BitVec.ofNat 64 (4 * 14)) :=
    coldRangeBool_spec (pc := SG_PC_unrank_half) (n := CODE_unrank_half.length) (by decide) 14 (by decide)
  have s3 := PSteps.of_ret (P := ColdPC) (codeAt_sgGuest_of_sign codeAt_SG_unrank_half) 14 rfl t2 p2 (by rw [p2]; exact hret_c)
  have hr := r1.trans r2 (c := .x7 :: WDp.halfClob) (by decide) (by decide)
  refine ⟨_, ((s1.trans s2).trans s3).of_eq (by omega) (by omega), ?_, MachineState.getReg_setPC.trans b13,
    fun r h => MachineState.getReg_setPC.trans (hr r h), fun a ha => (m2 a ha).trans (m1 a), dg⟩
  change t2.getReg .x1 &&& ~~~1#64 = _
  rw [hr .x1 (by decide)]

private def cuwP : List (BitVec 32) := CODE_unrank_wots.take 6
private def cuwQ : List (BitVec 32) := (CODE_unrank_wots.drop 6).take 12
private def cuwA : List (BitVec 32) := (CODE_unrank_wots.drop 18).take 5
private def cuwB : List (BitVec 32) := (CODE_unrank_wots.drop 23).take 1
private def cuwC : List (BitVec 32) := (CODE_unrank_wots.drop 24).take 1
private def cuwD : List (BitVec 32) := (CODE_unrank_wots.drop 25).take 7
private def cuwF : List (BitVec 32) := (CODE_unrank_wots.drop 32).take 3
private def cuwG : List (BitVec 32) := (CODE_unrank_wots.drop 36).take 5
private def cuwH : List (BitVec 32) := (CODE_unrank_wots.drop 42).take 3
private def cuwR : List (BitVec 32) := (CODE_unrank_wots.drop 46).take 6
shrincs_block cuwPs := symRun {} cuwP 0x1000#64 30
shrincs_block cuwQs := symRun {} cuwQ 0x1000#64 30
shrincs_block cuwAs := symRun {} cuwA 0x1000#64 30
shrincs_block cuwBs := symRun {} cuwB 0x1000#64 30
shrincs_block cuwCs := symRun {} cuwC 0x1000#64 30
shrincs_block cuwDs := symRun {} cuwD 0x1000#64 30
shrincs_block cuwFs := symRun {} cuwF 0x1000#64 30
shrincs_block cuwGs := symRun {} cuwG 0x1000#64 30
shrincs_block cuwHs := symRun {} cuwH 0x1000#64 30
shrincs_block cuwRs := symRun {} cuwR 0x1000#64 30
private theorem cuwPi : allPcIndep cuwP = true := rfl
private theorem cuwQi : allPcIndep cuwQ = true := rfl
private theorem cuwAi : allPcIndep cuwA = true := rfl
private theorem cuwBi : allPcIndep cuwB = true := rfl
private theorem cuwCi : allPcIndep cuwC = true := rfl
private theorem cuwDi : allPcIndep cuwD = true := rfl
private theorem cuwFi : allPcIndep cuwF = true := rfl
private theorem cuwGi : allPcIndep cuwG = true := rfl
private theorem cuwHi : allPcIndep cuwH = true := rfl
private theorem cuwRi : allPcIndep cuwR = true := rfl

private theorem call_run_c {b : Word} {code : List (BitVec 32)} (hc : CodeAt signImage b code) (idx : Nat) {w : BitVec 32} {off : BitVec 21}
    (hw : code[idx]? = some w) (hd : decodeInstruction w = some (.base (.JAL .x1 off))) (s : MachineState) (hpc : s.pc = b + BitVec.ofNat 64 (4 * idx)) (hcold : ColdPC s.pc) :
    ∃ t, ColdSteps s 1 1 t ∧ t.pc = b + BitVec.ofNat 64 (4 * idx) + signExtend21 off ∧ t.getReg .x1 = b + BitVec.ofNat 64 (4 * (idx + 1)) ∧
      RegsPreserved [.x1] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have hs := PSteps.of_jal (P := ColdPC) ((CodeAt.fetch_at (codeAt_sgGuest_of_sign hc) idx w hw s hpc).trans hd) hcold
  refine ⟨_, hs, by rw [← hpc]; rfl, ?_, fun r hr => jal_getReg_ne _ _ _ (fun h => hr (by simp [h])), jal_getMem _ _ _⟩
  rw [jal_getReg_x1, hpc, BitVec.add_assoc, Nat.mul_succ]
  exact congrArg (b + ·) (ofNat_add _ 4)

section
variable (s : MachineState)

private theorem cuwP_run (hpc : s.pc = SG_PC_unrank_wots) (hsp : StackOK s 48) (hsp_hi : VM_HI + 48 ≤ (s.getReg .x2).toNat) :
    ∃ t S, (s.getReg .x2).toNat = S + 48 ∧ ColdSteps s 6 6 t ∧ t.pc = SG_PC_unrank_wots + BitVec.ofNat 64 (4 * 6) ∧
      t.getReg .x2 = BitVec.ofNat 64 S ∧ RegsPreserved [.x2] s t ∧ MemEqOutside [(S, S + 48)] s t ∧
      t.getMem (BitVec.ofNat 64 S) = s.getReg .x1 ∧ t.getMem (BitVec.ofNat 64 (S + 8)) = s.getReg .x8 ∧
      t.getMem (BitVec.ofNat 64 (S + 16)) = s.getReg .x9 ∧ t.getMem (BitVec.ofNat 64 (S + 24)) = s.getReg .x18 ∧
      t.getMem (BitVec.ofNat 64 (S + 32)) = s.getReg .x19 := by
  obtain ⟨h1, h2, h3⟩ := hsp
  obtain ⟨S, hS⟩ : ∃ S, (s.getReg .x2).toNat = S + 48 := ⟨(s.getReg .x2).toNat - 48, by omega⟩
  have hM : S + 48 ≤ 2 ^ 24 := by unfold MEMORY_BYTES at h3; omega
  have e : ∀ j ≤ 48, s.getReg .x2 + BitVec.ofNat 64 (2 ^ 64 - j) = BitVec.ofNat 64 (S + 48 - j) := fun j hj => by rw [bv_add_neg_imm (by omega), hS]
  have e0 : s.getReg .x2 + 18446744073709551568#64 = BitVec.ofNat 64 S := e 48 (by omega)
  have e1 : s.getReg .x2 + 18446744073709551576#64 = BitVec.ofNat 64 (S + 8) := e 40 (by omega)
  have e2 : s.getReg .x2 + 18446744073709551584#64 = BitVec.ofNat 64 (S + 16) := e 32 (by omega)
  have e3 : s.getReg .x2 + 18446744073709551592#64 = BitVec.ofNat 64 (S + 24) := e 24 (by omega)
  have e4 : s.getReg .x2 + 18446744073709551600#64 = BitVec.ofNat 64 (S + 32) := e 16 (by omega)
  have h := symRun_cold_reloc cuwPs cuwPi
    (by have h := CodeAt.sub codeAt_SG_unrank_wots 0 6 (by decide)
        rwa [show SG_PC_unrank_wots + BitVec.ofNat 64 (4 * 0) = SG_PC_unrank_wots from BitVec.add_zero SG_PC_unrank_wots] at h)
    s hpc (by
      simp only [Result.obligsSafe, cuwPs.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, e0, e1, e2, e3, e4]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> exact safeAv (by omega) (by omega) (Or.inr (by unfold VM_HI at hsp_hi ⊢; omega)))
  have hm : ∀ a, (cuwPs.res.st.toState s (cuwPs.res.pc.eval s + (SG_PC_unrank_wots - 0x1000#64))).getMem a =
      if a = BitVec.ofNat 64 (S + 32) then s.getReg .x19 else
      if a = BitVec.ofNat 64 (S + 24) then s.getReg .x18 else
      if a = BitVec.ofNat 64 (S + 16) then s.getReg .x9 else
      if a = BitVec.ofNat 64 (S + 8) then s.getReg .x8 else
      if a = BitVec.ofNat 64 S then s.getReg .x1 else s.getMem a := fun a => by
    simp only [SymState.toState_getMem, cuwPs.res, memEval, Addr.eval, E.eval, e0, e1, e2, e3, e4]
  refine ⟨_, S, hS, h, bv_reloc_eq SG_PC_unrank_wots _ _ rfl, e0, SymState.regsPreserved rfl s _, fun a ha => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := ha _ List.mem_cons_self
    simp only at this
    have n : ∀ j < 48, a ≠ BitVec.ofNat 64 (S + j) := fun j hj hq => by rw [hq, bv_ofNat_toNat_of_lt (by omega)] at this; omega
    rw [hm, if_neg (n 32 (by omega)), if_neg (n 24 (by omega)), if_neg (n 16 (by omega)), if_neg (n 8 (by omega)), if_neg (show a ≠ BitVec.ofNat 64 S from n 0 (by omega))]
  all_goals
    have n : ∀ i < 48, ∀ j < 48, i ≠ j → BitVec.ofNat 64 (S + i) ≠ BitVec.ofNat 64 (S + j) := fun i hi j hj hq => ofNat_ne (by omega) (by omega) (by omega)
    rw [hm]
  · have n0 : ∀ j < 48, 0 ≠ j → BitVec.ofNat 64 S ≠ BitVec.ofNat 64 (S + j) := n 0 (by omega)
    rw [if_neg (n0 32 (by omega) (by omega)), if_neg (n0 24 (by omega) (by omega)), if_neg (n0 16 (by omega) (by omega)), if_neg (n0 8 (by omega) (by omega)), if_pos rfl]
  · rw [if_neg (n 8 (by omega) 32 (by omega) (by omega)), if_neg (n 8 (by omega) 24 (by omega) (by omega)), if_neg (n 8 (by omega) 16 (by omega) (by omega)), if_pos rfl]
  · rw [if_neg (n 16 (by omega) 32 (by omega) (by omega)), if_neg (n 16 (by omega) 24 (by omega) (by omega)), if_pos rfl]
  · rw [if_neg (n 24 (by omega) 32 (by omega) (by omega)), if_pos rfl]
  · rw [if_pos rfl]

private theorem cuwQ_run (hpc : s.pc = SG_PC_unrank_wots + BitVec.ofNat 64 (4 * 6)) {l : Nat} (hl : l < 4) {m : Word} (hm : MetaAt s m l) (hm8 : m.toNat % 8 = 0)
    (hmlo : 0xfe0000 ≤ m.toNat) (hmhi : m.toNat + 128 ≤ MEMORY_BYTES) (h10 : s.getReg .x10 = m) :
    ∃ t, ColdSteps s 12 12 t ∧ t.pc = SG_PC_unrank_wots + BitVec.ofNat 64 (4 * 18) ∧
      t.getReg .x8 = BitVec.ofNat 64 (ent (dpA l) 11 0) ∧ t.getReg .x9 = BitVec.ofNat 64 (ent (dpA l) (htRight l) (htV l)) ∧
      t.getReg .x18 = BitVec.ofNat 64 (htRight l) ∧ RegsPreserved [.x5, .x6, .x8, .x9, .x18] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have g1 : s.getMem (m + 96#64) = BitVec.ofNat 64 (dpA l) := hm.get (i := 12) hl (by decide)
  have g2 : s.getMem (m + 24#64) = BitVec.ofNat 64 (htL l) := hm.get (i := 3) hl (by decide)
  have g3 : s.getMem (m + 40#64) = BitVec.ofNat 64 (htV l) := hm.get (i := 5) hl (by decide)
  have v : ∀ j, j % 8 = 0 → j < 128 → safeAccessValid (m + BitVec.ofNat 64 j) 8 = true := fun j hj hj' => by
    unfold MEMORY_BYTES at hmhi
    have : (m + BitVec.ofNat 64 j).toNat = m.toNat + j := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    exact safeAccessValid_of_nat _ 8 (by rw [this]; unfold MEMORY_BYTES; omega) (by rw [this]; omega) (Or.inr (by rw [this]; unfold VM_HI; omega))
  have h := symRun_cold_reloc cuwQs cuwQi (CodeAt.sub codeAt_SG_unrank_wots 6 12 (by decide)) s hpc (by
    simp only [Result.obligsSafe, cuwQs.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, h10]
    exact ⟨v 40 (by decide) (by decide), v 24 (by decide) (by decide), v 96 (by decide) (by decide)⟩)
  refine ⟨_, h, bv_reloc_off SG_PC_unrank_wots _ _ _ (by simp [cuwQs.res, E.eval]), ?_, ?_, ?_, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩ <;>
    simp only [SymState.toState_getReg, cuwQs.res, RegFile.get, E.eval, BinOp.eval, h10, g1, g2, g3] <;> clear h g1 g2 g3 hm <;>
    interval_cases l <;> decide

private theorem cmp_run_c (hpc : s.pc = SG_PC_unrank_wots + BitVec.ofNat 64 (4 * 18)) {r x y : Nat} (hr : r < 2 ^ 128) (hx : x < 2 ^ 64) (hy : y < 2 ^ 64)
    (v8 : safeAccessValid (s.getReg .x8) 8 = true) (v9 : safeAccessValid (s.getReg .x9) 8 = true)
    (h8 : s.getMem (s.getReg .x8) = BitVec.ofNat 64 x) (h9 : s.getMem (s.getReg .x9) = BitVec.ofNat 64 y)
    (h11 : s.getReg .x11 = BitVec.ofNat 64 r) (h12 : s.getReg .x12 = BitVec.ofNat 64 (r / 2 ^ 64)) :
    ∃ t k c, k ≤ 7 ∧ c ≤ 13 ∧ ColdSteps s k c t ∧ t.pc = (if r < x * y then SG_PC_unrank_wots + BitVec.ofNat 64 (4 * 32) else SG_PC_unrank_wots + BitVec.ofNat 64 (4 * 25)) ∧
      t.getReg .x7 = BitVec.ofNat 64 (x * y) ∧ t.getReg .x28 = BitVec.ofNat 64 (x * y / 2 ^ 64) ∧ t.getReg .x15 = BitVec.ofNat 64 y ∧
      RegsPreserved [.x5, .x7, .x15, .x28] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have hP : x * y < 2 ^ 128 := by
    rw [show (2 : Nat) ^ 128 = 2 ^ 64 * 2 ^ 64 from rfl]; exact Nat.mul_lt_mul_of_lt_of_lt hx hy
  have e7 : BitVec.ofNat 64 x * BitVec.ofNat 64 y = BitVec.ofNat 64 (x * y) := bv_ofNat_mul x y
  have e28 : rv64_mulhu (BitVec.ofNat 64 x) (BitVec.ofNat 64 y) = BitVec.ofNat 64 (x * y / 2 ^ 64) := by
    apply BitVec.eq_of_toNat_eq
    rw [rv64_mulhu_toNat, bv_ofNat_toNat_of_lt hx, bv_ofNat_toNat_of_lt hy, bv_ofNat_toNat_of_lt (by omega)]
  have h := symRun_cold_reloc cuwAs cuwAi (CodeAt.sub codeAt_SG_unrank_wots 18 5 (by decide)) s hpc
    (by simpa [Result.obligsSafe, cuwAs.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval] using ⟨v9, v8⟩)
  have p : (cuwAs.res.st.toState s (cuwAs.res.pc.eval s + (SG_PC_unrank_wots + BitVec.ofNat 64 (4 * 18) - 0x1000#64))).pc =
      if ((s.getReg .x12).ult (rv64_mulhu (s.getMem (s.getReg .x8)) (s.getMem (s.getReg .x9)))) = true
      then SG_PC_unrank_wots + BitVec.ofNat 64 (4 * 32) else SG_PC_unrank_wots + BitVec.ofNat 64 (4 * 23) :=
    br_pc (x := 4152#64) (y := 4116#64) rfl (by decide) (by decide)
  have g7 : (cuwAs.res.st.toState s (cuwAs.res.pc.eval s + (SG_PC_unrank_wots + BitVec.ofNat 64 (4 * 18) - 0x1000#64))).getReg .x7 = s.getMem (s.getReg .x8) * s.getMem (s.getReg .x9) := rfl
  have g28 : (cuwAs.res.st.toState s (cuwAs.res.pc.eval s + (SG_PC_unrank_wots + BitVec.ofNat 64 (4 * 18) - 0x1000#64))).getReg .x28 =
    rv64_mulhu (s.getMem (s.getReg .x8)) (s.getMem (s.getReg .x9)) := rfl
  have g15 : (cuwAs.res.st.toState s (cuwAs.res.pc.eval s + (SG_PC_unrank_wots + BitVec.ofNat 64 (4 * 18) - 0x1000#64))).getReg .x15 = s.getMem (s.getReg .x9) := rfl
  have rp : RegsPreserved [.x5, .x7, .x15, .x28] s _ := SymState.regsPreserved (st := cuwAs.res.st) rfl s (cuwAs.res.pc.eval s + (SG_PC_unrank_wots + BitVec.ofNat 64 (4 * 18) - 0x1000#64))
  have mp := SymState.memEq_of_nil (st := cuwAs.res.st) rfl s (cuwAs.res.pc.eval s + (SG_PC_unrank_wots + BitVec.ofNat 64 (4 * 18) - 0x1000#64))
  have hst : cuwAs.res.steps = 5 ∧ cuwAs.res.cycles = 11 := ⟨rfl, rfl⟩
  rw [hst.1, hst.2] at h
  generalize cuwAs.res.st.toState s (cuwAs.res.pc.eval s + (SG_PC_unrank_wots + BitVec.ofNat 64 (4 * 18) - 0x1000#64)) = t at *
  rw [h8, h9, e7] at g7
  rw [h8, h9, e28] at g28
  rw [h9] at g15
  rw [h8, h9, e28, h12, ofNat_ult (by omega) (by omega)] at p
  simp only [decide_eq_true_eq] at p
  by_cases c1 : r / 2 ^ 64 < x * y / 2 ^ 64
  · rw [if_pos c1] at p
    exact ⟨t, 5, 11, by omega, by omega, h, by rw [p, if_pos (by omega)], g7, g28, g15, rp, mp⟩
  rw [if_neg c1] at p
  have h' := symRun_cold_reloc cuwBs cuwBi (CodeAt.sub codeAt_SG_unrank_wots 23 1 (by decide)) t p (by simp [Result.obligsSafe, cuwBs.res, Oblig.allSafe])
  have p' : (cuwBs.res.st.toState t (cuwBs.res.pc.eval t + (SG_PC_unrank_wots + BitVec.ofNat 64 (4 * 23) - 0x1000#64))).pc =
      if (t.getReg .x12 != t.getReg .x28) = true then SG_PC_unrank_wots + BitVec.ofNat 64 (4 * 25) else SG_PC_unrank_wots + BitVec.ofNat 64 (4 * 24) :=
    br_pc (x := 4104#64) (y := 4100#64) rfl (by decide) (by decide)
  have rp' : RegsPreserved [] t _ := SymState.regsPreserved (st := cuwBs.res.st) rfl t (cuwBs.res.pc.eval t + (SG_PC_unrank_wots + BitVec.ofNat 64 (4 * 23) - 0x1000#64))
  have mp' := SymState.memEq_of_nil (st := cuwBs.res.st) rfl t (cuwBs.res.pc.eval t + (SG_PC_unrank_wots + BitVec.ofNat 64 (4 * 23) - 0x1000#64))
  have hst : cuwBs.res.steps = 1 ∧ cuwBs.res.cycles = 1 := ⟨rfl, rfl⟩
  rw [hst.1, hst.2] at h'
  generalize cuwBs.res.st.toState t (cuwBs.res.pc.eval t + (SG_PC_unrank_wots + BitVec.ofNat 64 (4 * 23) - 0x1000#64)) = u at *
  have R : ∀ q, u.getReg q = t.getReg q := fun q => rp' q (by simp)
  rw [g28, rp .x12 (by decide), h12] at p'
  by_cases c2 : r / 2 ^ 64 = x * y / 2 ^ 64
  · rw [c2, if_neg (by simp)] at p'
    have h2 := symRun_cold_reloc cuwCs cuwCi (CodeAt.sub codeAt_SG_unrank_wots 24 1 (by decide)) u p' (by simp [Result.obligsSafe, cuwCs.res, Oblig.allSafe])
    have p2 : (cuwCs.res.st.toState u (cuwCs.res.pc.eval u + (SG_PC_unrank_wots + BitVec.ofNat 64 (4 * 24) - 0x1000#64))).pc =
        if (u.getReg .x11).ult (u.getReg .x7) = true then SG_PC_unrank_wots + BitVec.ofNat 64 (4 * 32) else SG_PC_unrank_wots + BitVec.ofNat 64 (4 * 25) :=
      br_pc (x := 4128#64) (y := 4100#64) rfl (by decide) (by decide)
    have rp2 : RegsPreserved [] u _ := SymState.regsPreserved (st := cuwCs.res.st) rfl u (cuwCs.res.pc.eval u + (SG_PC_unrank_wots + BitVec.ofNat 64 (4 * 24) - 0x1000#64))
    have mp2 := SymState.memEq_of_nil (st := cuwCs.res.st) rfl u (cuwCs.res.pc.eval u + (SG_PC_unrank_wots + BitVec.ofNat 64 (4 * 24) - 0x1000#64))
    have hst : cuwCs.res.steps = 1 ∧ cuwCs.res.cycles = 1 := ⟨rfl, rfl⟩
    rw [hst.1, hst.2] at h2
    generalize cuwCs.res.st.toState u (cuwCs.res.pc.eval u + (SG_PC_unrank_wots + BitVec.ofNat 64 (4 * 24) - 0x1000#64)) = v at *
    have R2 : ∀ q, v.getReg q = t.getReg q := fun q => (rp2 q (by simp)).trans (R q)
    rw [R, R, g7, rp .x11 (by decide), h11, BitVec.ult, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at p2
    simp only [decide_eq_true_eq] at p2
    refine ⟨v, _, _, by omega, by omega, (h.trans h').trans h2, ?_, (R2 _).trans g7, (R2 _).trans g28, (R2 _).trans g15,
      fun q hq => (R2 q).trans (rp q hq), fun a => (mp2 a).trans ((mp' a).trans (mp a))⟩
    rw [p2]
    by_cases c3 : r % 2 ^ 64 < x * y % 2 ^ 64
    · rw [if_pos c3, if_pos (by omega)]
    · rw [if_neg c3, if_neg (by omega)]
  · rw [if_pos (bne_iff_ne.2 (ofNat_ne (by omega) (by omega) c2))] at p'
    exact ⟨u, _, _, by omega, by omega, h.trans h', by rw [p', if_neg (by omega)], (R _).trans g7, (R _).trans g28, (R _).trans g15,
      fun q hq => (R q).trans (rp q hq), fun a => (mp' a).trans (mp a)⟩

private theorem cuwD_run (hpc : s.pc = SG_PC_unrank_wots + BitVec.ofNat 64 (4 * 25)) {r P : Nat} (hP : P ≤ r) (hr : r < 2 ^ 128)
    (h11 : s.getReg .x11 = BitVec.ofNat 64 r) (h12 : s.getReg .x12 = BitVec.ofNat 64 (r / 2 ^ 64))
    (h7 : s.getReg .x7 = BitVec.ofNat 64 P) (h28 : s.getReg .x28 = BitVec.ofNat 64 (P / 2 ^ 64)) :
    ∃ t, ColdSteps s 7 7 t ∧ t.pc = SG_PC_unrank_wots + BitVec.ofNat 64 (4 * 18) ∧ t.getReg .x8 = s.getReg .x8 + 8#64 ∧ t.getReg .x9 = s.getReg .x9 - 8#64 ∧
      t.getReg .x11 = BitVec.ofNat 64 (r - P) ∧ t.getReg .x12 = BitVec.ofNat 64 ((r - P) / 2 ^ 64) ∧
      RegsPreserved [.x8, .x9, .x11, .x12, .x29] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have h := symRun_cold_reloc cuwDs cuwDi (CodeAt.sub codeAt_SG_unrank_wots 25 7 (by decide)) s hpc (by simp [Result.obligsSafe, cuwDs.res, Oblig.allSafe])
  have hs := u128_sub_eq hP hr
  simp only [show ∀ n, BitVec.ofNat 64 (n % 2 ^ 64) = BitVec.ofNat 64 n from fun n => BitVec.eq_of_toNat_eq (by simp)] at hs
  refine ⟨_, h, bv_reloc_off SG_PC_unrank_wots _ _ _ (by simp [cuwDs.res, E.eval]), rfl, sub_imm _ _ 18446744073709551608#64 (by decide), ?_, ?_,
    SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
  · simp only [SymState.toState_getReg, cuwDs.res, RegFile.get, E.eval, BinOp.eval, h11, h7]
    exact hs.1
  · simp only [SymState.toState_getReg, cuwDs.res, RegFile.get, E.eval, BinOp.eval, h11, h7, h12, h28]
    exact hs.2

private theorem cuwF_run (hpc : s.pc = SG_PC_unrank_wots + BitVec.ofNat 64 (4 * 32)) :
    ∃ t, ColdSteps s 3 3 t ∧ t.pc = SG_PC_unrank_wots + BitVec.ofNat 64 (4 * 35) ∧
      t.getReg .x10 = s.getReg .x11 ∧ t.getReg .x11 = s.getReg .x12 ∧ t.getReg .x12 = s.getReg .x15 ∧
      RegsPreserved [.x10, .x11, .x12] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have h := symRun_cold_reloc cuwFs cuwFi (CodeAt.sub codeAt_SG_unrank_wots 32 3 (by decide)) s hpc (by simp [Result.obligsSafe, cuwFs.res, Oblig.allSafe])
  exact ⟨_, h, bv_reloc_off SG_PC_unrank_wots _ _ _ (by simp [cuwFs.res, E.eval]), rfl, rfl, rfl, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩

private theorem cuwG_run (hpc : s.pc = SG_PC_unrank_wots + BitVec.ofNat 64 (4 * 36)) :
    ∃ t, ColdSteps s 5 5 t ∧ t.pc = SG_PC_unrank_wots + BitVec.ofNat 64 (4 * 41) ∧
      t.getReg .x19 = s.getReg .x12 ∧ t.getReg .x11 = s.getReg .x8 ∧ t.getReg .x13 = BitVec.ofNat 64 0x1260 ∧ t.getReg .x14 = BitVec.ofNat 64 11 ∧
      RegsPreserved [.x11, .x13, .x14, .x19] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have h := symRun_cold_reloc cuwGs cuwGi (CodeAt.sub codeAt_SG_unrank_wots 36 5 (by decide)) s hpc (by simp [Result.obligsSafe, cuwGs.res, Oblig.allSafe])
  exact ⟨_, h, bv_reloc_off SG_PC_unrank_wots _ _ _ (by simp [cuwGs.res, E.eval]), rfl, rfl, rfl, rfl, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩

private theorem cuwH_run (hpc : s.pc = SG_PC_unrank_wots + BitVec.ofNat 64 (4 * 42)) :
    ∃ t, ColdSteps s 3 3 t ∧ t.pc = SG_PC_unrank_wots + BitVec.ofNat 64 (4 * 45) ∧
      t.getReg .x10 = s.getReg .x19 ∧ t.getReg .x11 = s.getReg .x9 ∧ t.getReg .x14 = s.getReg .x18 ∧
      RegsPreserved [.x10, .x11, .x14] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have h := symRun_cold_reloc cuwHs cuwHi (CodeAt.sub codeAt_SG_unrank_wots 42 3 (by decide)) s hpc (by simp [Result.obligsSafe, cuwHs.res, Oblig.allSafe])
  exact ⟨_, h, bv_reloc_off SG_PC_unrank_wots _ _ _ (by simp [cuwHs.res, E.eval]), rfl, rfl, rfl, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩

private theorem cuwR_run (hpc : s.pc = SG_PC_unrank_wots + BitVec.ofNat 64 (4 * 46)) {S : Nat}
    (hS : S % 8 = 0) (hSlo : 0xfe0000 ≤ S) (hS' : S + 48 ≤ MEMORY_BYTES) (h2 : s.getReg .x2 = BitVec.ofNat 64 S) :
    ∃ t, ColdSteps s 7 7 t ∧ t.pc = s.getMem (BitVec.ofNat 64 S) &&& ~~~1#64 ∧ t.getReg .x2 = BitVec.ofNat 64 (S + 48) ∧
      t.getReg .x8 = s.getMem (BitVec.ofNat 64 (S + 8)) ∧ t.getReg .x9 = s.getMem (BitVec.ofNat 64 (S + 16)) ∧
      t.getReg .x18 = s.getMem (BitVec.ofNat 64 (S + 24)) ∧ t.getReg .x19 = s.getMem (BitVec.ofNat 64 (S + 32)) ∧
      RegsPreserved [.x1, .x2, .x8, .x9, .x18, .x19] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have e : ∀ j, s.getReg .x2 + BitVec.ofNat 64 j = BitVec.ofNat 64 (S + j) := fun j => by rw [h2, ofNat_add]
  have h := symRun_cold_reloc cuwRs cuwRi (CodeAt.sub codeAt_SG_unrank_wots 46 6 (by decide)) s hpc (by
    simp only [Result.obligsSafe, cuwRs.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval]
    exact ⟨by rw [e]; exact safeAv (by omega) (by unfold MEMORY_BYTES at hS'; omega) (Or.inr (by unfold VM_HI; omega)),
      by rw [e]; exact safeAv (by omega) (by unfold MEMORY_BYTES at hS'; omega) (Or.inr (by unfold VM_HI; omega)),
      by rw [e]; exact safeAv (by omega) (by unfold MEMORY_BYTES at hS'; omega) (Or.inr (by unfold VM_HI; omega)),
      by rw [e]; exact safeAv (by omega) (by unfold MEMORY_BYTES at hS'; omega) (Or.inr (by unfold VM_HI; omega)),
      by rw [e]; exact safeAv (by omega) (by unfold MEMORY_BYTES at hS'; omega) (Or.inr (by unfold VM_HI; omega))⟩)
  have hret_c : ColdPC (SG_PC_unrank_wots + BitVec.ofNat 64 (4 * 52)) :=
    coldRangeBool_spec (pc := SG_PC_unrank_wots) (n := CODE_unrank_wots.length) (by decide) 52 (by decide)
  have hpc52 : (cuwRs.res.st.toState s (cuwRs.res.pc.eval s + (SG_PC_unrank_wots + BitVec.ofNat 64 (4 * 46) - 0x1000#64))).pc = SG_PC_unrank_wots + BitVec.ofNat 64 (4 * 52) :=
    bv_reloc_off SG_PC_unrank_wots _ _ _ (by simp [cuwRs.res, E.eval])
  have h' := PSteps.of_ret (P := ColdPC) (codeAt_sgGuest_of_sign codeAt_SG_unrank_wots) 52 rfl
    (cuwRs.res.st.toState s (cuwRs.res.pc.eval s + (SG_PC_unrank_wots + BitVec.ofNat 64 (4 * 46) - 0x1000#64)))
    hpc52 (by rw [hpc52]; exact hret_c)
  refine ⟨_, h.trans h', ?_, (MachineState.getReg_setPC).trans (e 48), (MachineState.getReg_setPC).trans (congrArg s.getMem (e 8)),
    (MachineState.getReg_setPC).trans (congrArg s.getMem (e 16)), (MachineState.getReg_setPC).trans (congrArg s.getMem (e 24)),
    (MachineState.getReg_setPC).trans (congrArg s.getMem (e 32)),
    fun r hr => (MachineState.getReg_setPC).trans (SymState.regsPreserved (clob := [.x1, .x2, .x8, .x9, .x18, .x19]) rfl s _ r hr),
    SymState.memEq_of_nil rfl s _⟩
  rw [← h2]; rfl
end

private theorem split_run_c {tbl w g V : Nat} (hw : w ≤ 54) (hg : g ≤ 11)
    (hV : V ≤ 445) (ht8 : tbl % 8 = 0) (htb : tbl ≤ 0x28000) : ∀ (fuel d r : Nat) (s : MachineState),
    s.pc = SG_PC_unrank_wots + BitVec.ofNat 64 (4 * 18) →
    DpInMem s tbl w V → r < ∑ j ∈ Finset.range fuel, WDp.sc w g V (d + j) → r < 2 ^ 128 → d + fuel = V + 1 →
    s.getReg .x11 = BitVec.ofNat 64 r → s.getReg .x12 = BitVec.ofNat 64 (r / 2 ^ 64) →
    s.getReg .x8 = BitVec.ofNat 64 (ent tbl 11 d) → s.getReg .x9 = BitVec.ofNat 64 (ent tbl g (V - d)) →
    let x := find (WDp.sc w g V) fuel d r
    ∃ t k c, k ≤ 14 * (x.1 - d) + 7 ∧ c ≤ 20 * (x.1 - d) + 13 ∧ ColdSteps s k c t ∧
      t.pc = SG_PC_unrank_wots + BitVec.ofNat 64 (4 * 32) ∧ t.getReg .x11 = BitVec.ofNat 64 x.2 ∧ t.getReg .x12 = BitVec.ofNat 64 (x.2 / 2 ^ 64) ∧
      t.getReg .x8 = BitVec.ofNat 64 (ent tbl 11 x.1) ∧ t.getReg .x9 = BitVec.ofNat 64 (ent tbl g (V - x.1)) ∧
      t.getReg .x15 = BitVec.ofNat 64 (cntW w g (V - x.1)) ∧
      RegsPreserved [.x5, .x7, .x8, .x9, .x11, .x12, .x15, .x28, .x29] s t ∧ ∀ a, t.getMem a = s.getMem a
  | 0, _, _, _, _, _, hr, _, _, _, _, _, _ => by simp at hr
  | fuel + 1, d, r, s, hpc, hdp, hr, hr128, hf, h11, h12, h8, h9 => by
    intro x
    have he : ent tbl 11 d + 16 < 0x100000 ∧ ent tbl 11 d % 8 = 0 ∧ ent tbl g (V - d) + 16 < 0x100000 ∧ ent tbl g (V - d) % 8 = 0 ∧ 8 ≤ ent tbl g (V - d) := by
      unfold ent; omega
    obtain ⟨t1, k1, c1, hk1, hc1, s1, p1, a7, a28, a15, r1, m1⟩ := cmp_run_c s hpc (x := cntW w 11 d) (y := cntW w g (V - d)) hr128
      (cnt_lt64 hw (by omega) _) (cnt_lt64 hw hg _) (by rw [h8]; exact safeAv (by omega) (by omega) (Or.inl (by unfold VM_LO; omega)))
      (by rw [h9]; exact safeAv (by omega) (by omega) (Or.inl (by unfold VM_LO; omega))) (by rw [h8]; exact hdp 11 (by omega) d (by omega))
      (by rw [h9]; exact hdp g hg (V - d) (by omega)) h11 h12
    change t1.pc = if r < WDp.sc w g V d then _ else _ at p1
    by_cases hlt : r < WDp.sc w g V d
    · have hx : x = (d, r) := by simp only [x]; rw [find, if_pos hlt]
      rw [if_pos hlt] at p1
      rw [hx]
      exact ⟨t1, k1, c1, by omega, by omega, s1, p1, (r1 _ (by decide)).trans h11, (r1 _ (by decide)).trans h12, (r1 _ (by decide)).trans h8,
        (r1 _ (by decide)).trans h9, a15, r1.mono (by decide), m1⟩
    · have hx : x = find (WDp.sc w g V) fuel (d + 1) (r - WDp.sc w g V d) := by simp only [x]; rw [find, if_neg hlt]
      rw [if_neg hlt] at p1
      have hr' := sum_shift hr hlt
      have hfu : fuel ≠ 0 := by rintro rfl; simp at hr'
      have hsp := find_spec _ _ _ _ hr'
      rw [← hx] at hsp
      obtain ⟨t2, s2, p2, b8, b9, b11, b12, r2, m2⟩ := cuwD_run t1 p1 (P := WDp.sc w g V d) (by omega) hr128 ((r1 _ (by decide)).trans h11)
        ((r1 _ (by decide)).trans h12) a7 a28
      rw [r1 .x8 (by decide), h8] at b8
      rw [r1 .x9 (by decide), h9, show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_sub (by omega) (by omega)] at b9
      have H := split_run_c hw hg hV ht8 htb fuel (d + 1) (r - WDp.sc w g V d) t2 p2
        (fun i hi y hy => by rw [m2, m1]; exact hdp i hi y hy) hr' (by omega) (by omega)
        b11 b12 (b8.trans ((ofNat_add _ 8).trans (congrArg (BitVec.ofNat 64) (by unfold ent; omega))))
        (b9.trans (congrArg (BitVec.ofNat 64) (by unfold ent; omega)))
      rw [← hx] at H
      obtain ⟨t3, k3, c3, hk3, hc3, s3, p3, w11, w12, w8, w9, w15, r3, m3⟩ := H
      exact ⟨t3, _, _, by omega, by omega, (s1.trans s2).trans s3, p3, w11, w12, w8, w9, w15,
        (r1.trans r2 (c := [.x5, .x7, .x8, .x9, .x11, .x12, .x15, .x28, .x29]) (by decide) (by decide)).trans r3 (by decide) (by decide),
        fun a => by rw [m3, m2, m1]⟩

private def midClob_c : List Reg := callerClob ++ [.x8, .x9, .x18, .x19]

theorem unrankWots_cold (s : MachineState) (hpc : s.pc = SG_PC_unrank_wots) (l rk : Nat) (m : Word)
    (hl : l < 4) (hrk : rk < N_HTX l) (hm : MetaAt s m l) (hm8 : m.toNat % 8 = 0)
    (hmlo : (s.getReg .x2).toNat ≤ m.toNat) (hmhi : m.toNat + 128 ≤ MEMORY_BYTES)
    (hdp : DpInMem s (dpA l) (htW l) (htV l)) (hsp : StackOK s 48)
    (hsp_hi : VM_HI + 48 ≤ (s.getReg .x2).toNat)
    (ha0 : s.getReg .x10 = m) (ha1 : s.getReg .x11 = BitVec.ofNat 64 rk) (ha2 : s.getReg .x12 = BitVec.ofNat 64 (rk / 2 ^ 64)) :
    ∃ t k cyc, k ≤ 9700 ∧ cyc ≤ 12350 ∧ ColdSteps s k cyc t ∧
      Ret s t callerClob [(0x1260, 0x1260 + 8 * htL l), stk s 48] ∧
      WDigs t (unrankWots l rk) (htL l) := by
  have F : htW l ≤ 54 ∧ htV l ≤ 441 ∧ 10 ≤ htRight l ∧ htRight l ≤ 11 ∧ htL l = 11 + htRight l ∧ dpA l % 8 = 0 ∧ dpA l ≤ 0x28000 ∧ 0x10000 ≤ dpA l := by
    interval_cases l <;> decide
  obtain ⟨fw, fV, fg, fg', fL, f8, fb, flo⟩ := F
  obtain ⟨mr, ms, mx, mxr, mR, mq, mm, mU⟩ := WDp.split_math hl hrk
  have hRlt := WDp.cnt_right_lt hl (htV l - (WotsCode.find (WDp.sc (htW l) (htRight l) (htV l)) (htV l + 1) 0 rk).1)
  have hsp' := hsp
  obtain ⟨hs1, hs2, hs3⟩ := hsp'
  obtain ⟨t0, S, hS, s0, p0, a2, r0, m0, q1, q8, q9, q18, q19⟩ := cuwP_run s hpc hsp hsp_hi
  have hM : S + 48 ≤ 2 ^ 24 := by unfold MEMORY_BYTES at hs3; omega
  have d0 : DpInMem t0 (dpA l) (htW l) (htV l) := fun k hk x hx => by
    rw [m0 _ (fun q hq => by rw [List.mem_singleton.1 hq, bv_ofNat_toNat_of_lt (by omega)]; simp only; omega)]; exact hdp k hk x hx
  have hmt : MetaAt t0 m l := fun i hi => by
    rw [m0 _ (fun q hq => by
      rw [List.mem_singleton.1 hq, BitVec.toNat_add, BitVec.toNat_ofNat]; unfold MEMORY_BYTES at hmhi; simp only; omega)]; exact hm i hi
  obtain ⟨t1, s1, p1, b8, b9, b18, r1, m1⟩ := cuwQ_run t0 p0 hl hmt hm8 (by unfold VM_HI at hsp_hi; omega) hmhi ((r0 _ (by decide)).trans ha0)
  obtain ⟨t2, k2, c2, hk2, hc2, s2, p2, c11, c12, c8, c9, c15, r2, m2⟩ := split_run_c fw fg' (by omega) f8 fb (htV l + 1) 0 rk t1 p1
    (fun k hk x hx => by rw [m1]; exact d0 k hk x hx) ms mr (by omega) ((r1 _ (by decide)).trans ((r0 _ (by decide)).trans ha1))
    ((r1 _ (by decide)).trans ((r0 _ (by decide)).trans ha2)) b8 b9
  generalize WotsCode.find (WDp.sc (htW l) (htRight l) (htV l)) (htV l + 1) 0 rk = x at *
  generalize hRd : cntW (htW l) (htRight l) (htV l - x.1) = R at *
  obtain ⟨t3, s3, p3, e10, e11, e12, r3, m3⟩ := cuwF_run t2 p2
  obtain ⟨t4, s4, p4, g1, r4, m4⟩ := call_run_c codeAt_SG_unrank_wots 35 (w := 0xb49ff0ef#32) rfl rfl t3 p3
    (by rw [p3]; exact coldRangeBool_spec (pc := SG_PC_unrank_wots) (n := CODE_unrank_wots.length) (by decide) 35 (by decide))
  obtain ⟨t5, k5, c5, hk5, hc5, s5, p5, i10, -, i12, r5, m5⟩ := divmod128_64_cold t4 (p4.trans (by decide))
    (BitVec.ofNat 64 x.2) (BitVec.ofNat 64 (x.2 / 2 ^ 64)) R mR hRlt
    ((r4 _ (by decide)).trans (e10.trans c11)) ((r4 _ (by decide)).trans (e11.trans c12)) ((r4 _ (by decide)).trans (e12.trans c15))
  have hV2 : (BitVec.ofNat 64 x.2).toNat + (BitVec.ofNat 64 (x.2 / 2 ^ 64)).toNat * 2 ^ 64 = x.2 := by
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  rw [hV2] at i10 i12
  rw [Nat.mod_eq_of_lt (mq.trans (WDp.cnt_lt64 fw (by omega) _))] at i10
  rw [g1, bv_ret_align codeAt_SG_unrank_wots] at p5
  obtain ⟨t6, s6, p6, j19, j11, j13, j14, r6, m6⟩ := cuwG_run t5 p5
  obtain ⟨t7, s7, p7, n1, r7, m7⟩ := call_run_c codeAt_SG_unrank_wots 41 (w := 0x030000ef#32) rfl rfl t6 p6
    (by rw [p6]; exact coldRangeBool_spec (pc := SG_PC_unrank_wots) (n := CODE_unrank_wots.length) (by decide) 41 (by decide))
  have M7 : ∀ a, t7.getMem a = t0.getMem a := fun a => by rw [m7, m6, m5, m4, m3, m2, m1]
  obtain ⟨t8, s8, p8, o13, r8, m8, dg8⟩ := unrankHalf_cold (V := htV l) fw (by omega) f8 fb flo 11 x.1 (x.2 / R) 0x1260 t7 (p7.trans (by decide))
    (by omega) (by omega) mx (fun k hk y hy => by rw [M7]; exact d0 k hk y hy) mq (by omega) (by omega)
    ((r7 _ (by decide)).trans ((r6 _ (by decide)).trans i10))
    ((r7 _ (by decide)).trans (j11.trans ((r5 _ (by decide)).trans ((r4 _ (by decide)).trans ((r3 _ (by decide)).trans c8)))))
    ((r7 _ (by decide)).trans j13) ((r7 _ (by decide)).trans j14)
  rw [n1, bv_ret_align codeAt_SG_unrank_wots] at p8
  obtain ⟨t9, s9, p9, u10, u11, u14, r9, m9⟩ := cuwH_run t8 p8
  obtain ⟨t10, s10, p10, v1, r10, m10⟩ := call_run_c codeAt_SG_unrank_wots 45 (w := 0x020000ef#32) rfl rfl t9 p9
    (by rw [p9]; exact coldRangeBool_spec (pc := SG_PC_unrank_wots) (n := CODE_unrank_wots.length) (by decide) 45 (by decide))
  have M10 : ∀ a : Word, a.toNat < 0x1260 ∨ 0x1260 + 88 ≤ a.toNat → t10.getMem a = t0.getMem a := fun a ha => by
    rw [m10, m9, m8 a (fun q hq => by rw [List.mem_singleton.1 hq]; exact ha), M7]
  have R68 : RegsPreserved midClob_c t2 t8 :=
    (((((r3.trans r4 (c := midClob_c) (by decide) (by decide)).trans r5 (c := midClob_c) (by decide) (by decide)).trans r6 (c := midClob_c) (by decide) (by decide)).trans r7
      (c := midClob_c) (by decide) (by decide)).trans r8 (c := midClob_c) (by decide) (by decide))
  have k9 : t8.getReg .x9 = t2.getReg .x9 := by
    rw [r8 .x9 (by decide), r7 .x9 (by decide), r6 .x9 (by decide), r5 .x9 (by decide), r4 .x9 (by decide), r3 .x9 (by decide)]
  have k18 : t8.getReg .x18 = BitVec.ofNat 64 (htRight l) := by
    rw [r8 .x18 (by decide), r7 .x18 (by decide), r6 .x18 (by decide), r5 .x18 (by decide), r4 .x18 (by decide), r3 .x18 (by decide), r2 .x18 (by decide), b18]
  have k19 : t8.getReg .x19 = BitVec.ofNat 64 (x.2 % R) := by rw [r8 .x19 (by decide), r7 .x19 (by decide), j19, i12]
  obtain ⟨t11, s11, p11, -, r11, m11, dg11⟩ := unrankHalf_cold (V := htV l) fw (by omega) f8 fb flo (htRight l) (htV l - x.1) (x.2 % R) (0x1260 + 8 * 11) t10
    (p10.trans (by decide)) (by omega) fg' (by omega)
    (fun k hk y hy => by rw [M10 _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)]; exact d0 k hk y hy) (by rw [hRd]; exact mm) (by omega) (by omega)
    ((r10 _ (by decide)).trans (u10.trans k19)) ((r10 _ (by decide)).trans (u11.trans (k9.trans c9)))
    ((r10 _ (by decide)).trans ((r9 _ (by decide)).trans o13)) ((r10 _ (by decide)).trans (u14.trans k18))
  rw [v1, bv_ret_align codeAt_SG_unrank_wots] at p11
  have M11 : ∀ a : Word, a.toNat < 0x1260 ∨ 0x1260 + 8 * htL l ≤ a.toNat → t11.getMem a = t0.getMem a := fun a ha => by
    rw [m11 a (fun q hq => by rw [List.mem_singleton.1 hq]; simp only; omega), M10 a (by omega)]
  have R11 : RegsPreserved midClob_c t0 t11 :=
    ((((r1.trans r2 (c := midClob_c) (by decide) (by decide)).trans R68 (fun _ h => h) (fun _ h => h)).trans r9 (c := midClob_c) (fun _ h => h) (by decide)).trans r10
      (c := midClob_c) (fun _ h => h) (by decide)).trans r11 (fun _ h => h) (by decide)
  obtain ⟨t12, s12, p12, w2, w8, w9, w18, w19, r12, m12⟩ := cuwR_run t11 p11 (S := S) (by omega) (by unfold VM_HI at hsp_hi; omega) (by omega) ((R11 _ (by decide)).trans a2)
  have B : ∀ j < 48, (BitVec.ofNat 64 (S + j)).toNat < 0x1260 ∨ 0x1260 + 8 * htL l ≤ (BitVec.ofNat 64 (S + j)).toNat := fun j hj => by
    rw [bv_ofNat_toNat_of_lt (by omega)]; omega
  refine ⟨t12, _, _, ?_, ?_, (((((((((((s0.trans s1).trans s2).trans s3).trans s4).trans s5).trans s6).trans s7).trans s8).trans s9).trans s10).trans s11).trans s12,
    ⟨?_, fun r hr => ?_, fun a ha => ?_⟩, fun c hc' => ?_⟩
  · omega
  · omega
  · rw [p12, M11 (BitVec.ofNat 64 S) (B 0 (by omega)), q1]
  · by_cases e2 : r = .x2
    · rw [e2, w2, ← hS]; exact BitVec.eq_of_toNat_eq (bv_ofNat_toNat_of_lt (s.getReg .x2).isLt)
    by_cases e8 : r = .x8
    · rw [e8, w8, M11 _ (B 8 (by omega)), q8]
    by_cases e9 : r = .x9
    · rw [e9, w9, M11 _ (B 16 (by omega)), q9]
    by_cases e18 : r = .x18
    · rw [e18, w18, M11 _ (B 24 (by omega)), q18]
    by_cases e19 : r = .x19
    · rw [e19, w19, M11 _ (B 32 (by omega)), q19]
    have e1 : r ≠ .x1 := by rintro rfl; exact hr (by decide)
    rw [r12 r (by simp [e1, e2, e8, e9, e18, e19]), R11 r (by simp [midClob_c, hr, e8, e9, e18, e19]), r0 r (by simp [e2])]
  · have h1 := ha _ List.mem_cons_self
    have h2 := ha (stk s 48) (by simp)
    simp only [stk, hS, Nat.add_sub_cancel] at h2
    rw [m12, M11 a h1, m0 a (fun q hq => by rw [List.mem_singleton.1 hq]; exact h2)]
  · have hlen : (unrankHalf (htW l) 11 x.1 (x.2 / R)).length = 11 := (Scheme.Counts.unrankHalf_spec _ _ _ _ mq).1
    rw [m12, mU, show (ADDR_WOTS_DIGS + BitVec.ofNat 64 (8 * c) : Word) = BitVec.ofNat 64 (0x1260 + 8 * c) from ofNat_add _ _]
    by_cases h11 : c < 11
    · rw [List.getD_append _ _ _ _ (by omega), m11 _ (fun q hq => by rw [List.mem_singleton.1 hq, bv_ofNat_toNat_of_lt (by omega)]; simp only; omega),
        m10, m9, dg8 c h11]
    · obtain ⟨j, rfl⟩ : ∃ j, c = 11 + j := ⟨c - 11, by omega⟩
      rw [List.getD_append_right _ _ _ _ (by omega), hlen, Nat.add_sub_cancel_left, ← dg11 j (by omega)]
      congr 2; omega

end WotsCold

end ShrincsGolfCandidate.S2769.Machine.SgColdLib

/-! ### 5. Cold `decode_hmsg_fields` (`SG_PC_decode_hmsg_fields`, 119 words) -/

namespace ShrincsGolfCandidate.CodeW.Dig.M
section DecodeHmsgCold

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers ShrincsGolfCandidate.S2795.Machine.FieldRun
open ShrincsGolfCandidate.S2769.Machine.Dig (bv_ult_nat)
open ShrincsGolfCandidate.S2769.Machine.VmSafe
open ShrincsGolfCandidate.S2769.Machine.SgColdLib (hP_sub read_block_psteps plain_block_psteps psteps_of_lbu)

set_option maxRecDepth 16000
set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

private theorem dh_lf1_psteps {image : Image} {P : Word → Prop} {p : Word} (hc : CodeAt image p CODE_decode_hmsg_fields)
    (hP : ∀ i < 119, P (p + BitVec.ofNat 64 (4 * i))) (s : MachineState) (hpc : s.pc = p) (a : BitVec 256) (hout : HoutAt s a) :
    ∃ t k cyc, k ≤ 22 ∧ cyc ≤ 28 ∧ PSteps image P s k cyc t ∧ t.pc = p + BitVec.ofNat 64 (4 * 22) ∧
      RegsPreserved [.x5, .x6, .x7, .x14, .x15, .x16, .x28, .x29, .x31] s t ∧
      (∀ m, t.getMem m = s.getMem m) ∧ t.getReg .x5 = 0x1040#64 ∧ t.getReg .x31 = 0x10e0#64 ∧
      t.getReg .x14 = BitVec.ofNat 64 (dw a 0) ∧ t.getReg .x15 = BitVec.ofNat 64 (dw a 1) ∧
      t.getReg .x16 = BitVec.ofNat 64 (pick 960 (dgV1 a)) := by
  obtain ⟨f1, -, -, fr⟩ := dg_fields a
  have l0 := dw_lt a 0
  have l1 := dw_lt a 1
  have w0 := hout_dw hout 0 (by decide)
  have w1 := hout_dw hout 1 (by decide)
  obtain ⟨t1, s1, v1, p1, r1, m1⟩ := read_block_psteps hc 0 17 rfl (by decide) dhSymA (by decide) rfl
    (hP_sub (k := 0) (m := 17) hP (by decide)) s (hpc.trans (BitVec.add_zero p).symm)
    (by simp [Result.obligsSafe, dhSymA.res, Oblig.allSafe])
  replace r1 : RegsPreserved [.x5, .x6, .x7, .x14, .x15, .x16, .x28, .x29, .x31] s t1 := r1 _ rfl
  have hV : dgV1 a = dgF1 a % 39 * 2 ^ 7 + dw a 0 / 2 ^ 18 % 2 ^ 7 := by unfold dgV1; omega
  have hV1 := dgV1_lt a
  have e28 : t1.getReg .x28 = BitVec.ofNat 64 (dgV1 a) := by
    have e : t1.getReg .x28 = rv64_remu (s.getMem 0x1048#64 >>> 14) 39#64 <<< 7 + (s.getMem 0x1040#64 >>> 18 &&& 127#64) := v1 _
    rw [e, show s.getMem 0x1048#64 = _ from w1, show s.getMem 0x1040#64 = _ from w0, shr_nat 14 l1, ← f1, shr_nat 18 l0,
      rv64_remu_ofNat _ 39 (by omega) (by decide) (by decide), shl_nat 7 (by decide) (by omega),
      show (127#64 : Word) = BitVec.ofNat 64 (2 ^ 7 - 1) from rfl, and_nat 7 (by decide) (by omega), bv_ofNat_add, hV]
  have e29 : t1.getReg .x29 = 4800#64 := v1 _
  have p1' : t1.pc = p + BitVec.ofNat 64 (4 * if dgV1 a < 4800 then 20 else 17) := by
    have e : (t1.getReg .x28).ult (t1.getReg .x29) = decide (dgV1 a < 4800) := by rw [e28, e29]; exact bv_ult_nat (by omega) (by decide)
    have e' : t1.pc = (if (t1.getReg .x28).ult (t1.getReg .x29) = true then 0x1050#64 else 0x1044#64) + (p + BitVec.ofNat 64 (4 * 0) - 0x1000#64) := by
      rw [p1, v1, v1]; rfl
    rw [e', e]
    simp only [decide_eq_true_eq]
    split_ifs <;> exact bv_reloc_off p _ _ _ (by decide)
  obtain ⟨t2, n2, hn2, s2, p2, r2, m2, A, B, e7, e16, e28', hB0, hB, hval⟩ :
      ∃ t2 n2, n2 ≤ 3 ∧ PSteps image P t1 n2 n2 t2 ∧ t2.pc = p + BitVec.ofNat 64 (4 * 20) ∧ RegsPreserved [.x7, .x16, .x28] t1 t2 ∧
        (∀ m, t2.getMem m = t1.getMem m) ∧ ∃ A B, t2.getReg .x7 = BitVec.ofNat 64 B ∧ t2.getReg .x16 = BitVec.ofNat 64 A ∧
        t2.getReg .x28 = BitVec.ofNat 64 (dgV1 a - if dgV1 a < 4800 then 0 else 4800) ∧ 0 < B ∧ B < 7 ∧
        pick 960 (dgV1 a) = A + (dgV1 a - if dgV1 a < 4800 then 0 else 4800) / B := by
    have hpk : pick 960 (dgV1 a) = if dgV1 a < 4800 then dgV1 a / 5 else 960 + (dgV1 a - 4800) / 6 := rfl
    rw [hpk]
    by_cases h : dgV1 a < 4800
    · rw [if_pos h] at p1'
      simp only [if_pos h]
      exact ⟨t1, 0, by omega, PSteps.refl _, p1', fun _ _ => rfl, fun _ => rfl, 0, 5, v1 _, v1 _, e28, by decide, by decide, by omega⟩
    · rw [if_neg h] at p1'
      simp only [if_neg h]
      obtain ⟨t2, s2, v2, p2, r2, m2⟩ := plain_block_psteps hc 17 3 rfl (by decide) dhSymA2 (by decide) rfl rfl
        (hP_sub (k := 17) (m := 3) hP (by decide)) t1 p1'
      refine ⟨t2, 3, le_rfl, s2, p2.trans (bv_reloc_off p _ _ _ (by simp [dhSymA2.res, E.eval])), r2 _ rfl, m2, 960, 6, v2 _, v2 _, ?_, by decide, by decide, rfl⟩
      have e : t2.getReg .x28 = t1.getReg .x28 - t1.getReg .x29 := v2 _
      rw [e, e28, e29]; exact bv_ofNat_sub (by omega) (by omega)
  obtain ⟨t3, s3, v3, p3, r3, m3⟩ := plain_block_psteps hc 20 2 rfl (by decide) dhSymA3 (by decide) rfl rfl
    (hP_sub (k := 20) (m := 2) hP (by decide)) t2 p2
  replace r3 : RegsPreserved [.x16, .x28] t2 t3 := r3 _ rfl
  refine ⟨t3, _, _, ?_, ?_, (s1.trans s2).trans s3, p3.trans (bv_reloc_off p _ _ _ (by simp [dhSymA3.res, E.eval])),
    (r1.trans r2 (fun _ h => h) (by decide)).trans r3 (fun _ h => h) (by decide), fun m => (m3 m).trans ((m2 m).trans (m1 m)), ?_, ?_, ?_, ?_, ?_⟩
  · simp only [dhSymA.res, dhSymA3.res]; omega
  · simp only [dhSymA.res, dhSymA3.res]; omega
  · rw [r3 _ (by decide), r2 _ (by decide)]; exact v1 _
  · rw [r3 _ (by decide), r2 _ (by decide)]; exact v1 _
  · rw [r3 _ (by decide), r2 _ (by decide)]; exact (v1 _).trans w0
  · rw [r3 _ (by decide), r2 _ (by decide)]; exact (v1 _).trans w1
  · have e : t3.getReg .x16 = t2.getReg .x16 + rv64_divu (t2.getReg .x28) (t2.getReg .x7) := v3 _
    rw [e, e7, e16, e28', rv64_divu_ofNat _ _ (by omega) hB0 (by omega), bv_ofNat_add, hval]

private theorem dh_store_psteps {image : Image} {P : Word → Prop} {p : Word} (hc : CodeAt image p CODE_decode_hmsg_fields)
    (hP : ∀ i < 119, P (p + BitVec.ofNat 64 (4 * i))) (s : MachineState) (hpc : s.pc = p + BitVec.ofNat 64 (4 * 22))
    (a : BitVec 256) (hout : HoutAt s a)
    (h5 : s.getReg .x5 = 0x1040#64) (h31 : s.getReg .x31 = 0x10e0#64) (h14 : s.getReg .x14 = BitVec.ofNat 64 (dw a 0))
    (h15 : s.getReg .x15 = BitVec.ofNat 64 (dw a 1)) (h16 : s.getReg .x16 = BitVec.ofNat 64 (pick 960 (dgV1 a)))
    (h13 : s.getReg .x13 = BitVec.ofNat 64 (dgPos a).lf2.val) (h12 : s.getReg .x12 = BitVec.ofNat 64 (dgPos a).lf3.val) :
    ∃ t, PSteps image P s 39 39 t ∧ t.pc = p + BitVec.ofNat 64 (4 * 61) ∧ RegsPreserved [.x6, .x7, .x16, .x17, .x28, .x29, .x30] s t ∧
      MemEqOutside [(0x10e0, 0x1120)] s t ∧ HeadAt t (dgPos a) (dw a 0 / 2 ^ 29 % 2 ^ (dgPos a).uLog) ∧
      t.getReg .x6 = BitVec.ofNat 64 (dgRaw a / 2 ^ 35) ∧ t.getReg .x28 = BitVec.ofNat 64 (dw a 0 / 2 ^ 29 % 2 ^ (dgPos a).uLog) ∧
      t.getReg .x16 = 0x1400#64 ∧ t.getReg .x17 = 0x1470#64 ∧ t.getReg .x30 = 0x1410#64 := by
  obtain ⟨-, -, -, fr⟩ := dg_fields a
  have l0 := dw_lt a 0
  have l1 := dw_lt a 1
  have l2 := dw_lt a 2
  have l3 := dw_lt a 3
  have hL := pos_lt (dgPos a)
  have hu : 4 ≤ (dgPos a).uLog ∧ (dgPos a).uLog ≤ 6 := by
    simp only [Pos.uLog, Pos.sh, CodeW.Dig.shallow]; split_ifs <;> omega
  have h16' : s.getReg .x16 = BitVec.ofNat 64 (dgPos a).lf1.val := h16
  have s1 := symRun_psteps_reloc dhSymB (by decide) (CodeAt.sub hc 22 28 (by decide)) (hP_sub (k := 22) (m := 28) hP (by decide)) s hpc (by
    simp only [Result.obligsSafe, dhSymB.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, h31]; decide)
  generalize hq1 : dhSymB.res.pc.eval s + (p + BitVec.ofNat 64 (4 * 22) - 0x1000#64) = q1 at *
  have eU := uLog_val _ _ hL.2.1 hL.2.2.2
  rw [← h16', ← h12] at eU
  have e511 : s.getReg .x14 &&& 511#64 = BitVec.ofNat 64 (dgPos a).lf0.val := by
    rw [h14]; refine (and_nat 9 (by decide) l0).trans (congrArg _ ?_)
    change _ = dgRaw a % 512; omega
  have e7 : (dhSymB.res.st.toState s q1).getReg .x7 = BitVec.ofNat 64 (dgPos a).uLog := eU
  have e28 : (dhSymB.res.st.toState s q1).getReg .x28 = BitVec.ofNat 64 (dw a 0 / 2 ^ 29 % 2 ^ (dgPos a).uLog) := by
    rw [← own0_val _ _ l0 hu.1 hu.2, ← h14, ← e7]; rfl
  have e6 : (dhSymB.res.st.toState s q1).getReg .x6 = BitVec.ofNat 64 (dw a 0 / 2 ^ 35 + dw a 1 % 2 ^ 14 * 2 ^ 29) := by
    rw [← or_nat 29 (by decide) (by omega) (by omega), ← shr_nat 35 l0, ← and_nat 14 (by decide) l1, ← h14, ← h15, ← hi_bits]; rfl
  have rd : ∀ (off : Nat) {v : E}, readMem {} ⟨some (.reg .x31), BitVec.ofNat 64 off⟩ dhSymB.res.st.mem = some (v, []) →
      (dhSymB.res.st.toState s q1).getMem (BitVec.ofNat 64 (0x10e0 + off)) = v.eval s := fun off v h => by
    rw [← read_reg _ s q1 .x31 _ h, h31, ← bv_ofNat_add]
  have H : HeadAt (dhSymB.res.st.toState s q1) (dgPos a) (dw a 0 / 2 ^ 29 % 2 ^ (dgPos a).uLog) := by
    refine ⟨(rd 0 rfl).trans ?_, fun l hl => ?_, (rd 48 rfl).trans e28, (rd 56 rfl).trans e7⟩
    · have e := pos_val _ _ _ _ hL.1 hL.2.1 hL.2.2.1 hL.2.2.2
      rw [← e511, ← h16', ← h13, ← h12] at e
      rw [Pos.nat, ← e]
      simp only [E.eval, BinOp.eval, BitVec.reduceToNat, Nat.reduceMod]
    · interval_cases l
      · rw [show 0x10e8 + 8 * 0 = 0x10e0 + 8 from rfl, rd 8 rfl, (leafAt_eq _).1]; exact e511
      · rw [show 0x10e8 + 8 * 1 = 0x10e0 + 16 from rfl, rd 16 rfl, (leafAt_eq _).2.1]; exact h16'
      · rw [show 0x10e8 + 8 * 2 = 0x10e0 + 24 from rfl, rd 24 rfl, (leafAt_eq _).2.2.1]; exact h13
      · rw [show 0x10e8 + 8 * 3 = 0x10e0 + 32 from rfl, rd 32 rfl, (leafAt_eq _).2.2.2]; exact h12
  have m1 : MemEqOutside [(0x10e0, 0x1120)] s (dhSymB.res.st.toState s q1) := by
    refine SymState.memEqOutside s _ fun kv hkv m hm => ?_
    have h1 := hm _ (List.mem_cons_self ..)
    simp only at h1
    simp only [dhSymB.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Addr.eval, E.eval, h31] <;> lane_ne
  have r1 : RegsPreserved [.x6, .x7, .x28, .x29] s (dhSymB.res.st.toState s q1) := SymState.regsPreserved rfl s _
  have p1 : (dhSymB.res.st.toState s q1).pc = p + BitVec.ofNat 64 (4 * 50) := hq1.symm.trans (bv_reloc_off p _ _ _ (by simp [dhSymB.res, E.eval]))
  generalize dhSymB.res.st.toState s q1 = t1 at *
  have g5 := (r1 .x5 (by decide)).trans h5
  obtain ⟨t2, s2, v2, p2, r2, m2⟩ := read_block_psteps hc 50 11 rfl (by decide) dhSymC (by decide) rfl
    (hP_sub (k := 50) (m := 11) hP (by decide)) t1 p1 (by
      simp only [Result.obligsSafe, dhSymC.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, g5]; decide)
  replace r2 : RegsPreserved [.x6, .x16, .x17, .x29, .x30] t1 t2 := r2 _ rfl
  have w2 : t1.getMem 0x1050#64 = BitVec.ofNat 64 (dw a 2) := (m1 _ (by decide)).trans (hout_dw hout 2 (by decide))
  have w3 : t1.getMem 0x1058#64 = BitVec.ofNat 64 (dw a 3) := (m1 _ (by decide)).trans (hout_dw hout 3 (by decide))
  refine ⟨t2, s1.trans s2, p2.trans (bv_reloc_off p _ _ _ (by simp [dhSymC.res, E.eval])), r1.trans r2 (by decide) (by decide),
    fun m hm => (m2 m).trans (m1 m hm),
    ⟨(m2 _).trans H.pos, fun l hl => (m2 _).trans (H.leaf l hl), (m2 _).trans H.own0, (m2 _).trans H.uLog⟩,
    ?_, (r2 _ (by decide)).trans e28, ?_, ?_, ?_⟩
  · have e : t2.getReg .x6 = t1.getReg .x6 ||| (t1.getMem (t1.getReg .x5 + 16#64) &&& 3#64) <<< 43 ||| (t1.getMem (t1.getReg .x5 + 24#64) &&& 1#64) <<< 45 := v2 _
    rw [e, g5, show t1.getMem (0x1040#64 + 24#64) = _ from w3, show t1.getMem (0x1040#64 + 16#64) = _ from w2, e6,
      show (3#64 : Word) = BitVec.ofNat 64 (2 ^ 2 - 1) from rfl, and_nat 2 (by decide) l2, or_nat 43 (by decide) (by omega) (by omega),
      show (1#64 : Word) = BitVec.ofNat 64 (2 ^ 1 - 1) from rfl, and_nat 1 (by decide) l3, or_nat 45 (by decide) (by omega) (by omega)]
    congr 1; omega
  · rw [v2]; simp [dhSymC.res, RegFile.get, E.eval, BinOp.eval, g5]
  · rw [v2]; simp [dhSymC.res, RegFile.get, E.eval, BinOp.eval, g5]
  · rw [v2]; simp [dhSymC.res, RegFile.get, E.eval, BinOp.eval, g5]

private theorem leaf_turn4_psteps {image : Image} {P : Word → Prop} {p : Word} (hc : CodeAt image p CODE_decode_hmsg_fields)
    (hP : ∀ i < 119, P (p + BitVec.ofNat 64 (4 * i))) (r T o : Nat) (hr : r < 2) (hT : T < 2 ^ 64) (ho : o < 512)
    (s : MachineState) (hpc : s.pc = p + BitVec.ofNat 64 (4 * 61)) (h16 : s.getReg .x16 = BitVec.ofNat 64 (0x1400 + 8 * r))
    (hB : s.getReg .x30 = BitVec.ofNat 64 (0x1400 + 8 * 2)) (h6 : s.getReg .x6 = BitVec.ofNat 64 T) (h28 : s.getReg .x28 = BitVec.ofNat 64 o) :
    ∃ t, PSteps image P s 9 9 t ∧ t.pc = p + BitVec.ofNat 64 (4 * if r + 1 < 2 then 61 else 70) ∧ RegsPreserved [.x6, .x16, .x28, .x29] s t ∧
      t.getReg .x16 = BitVec.ofNat 64 (0x1400 + 8 * (r + 1)) ∧ t.getReg .x6 = BitVec.ofNat 64 (T / 2 ^ 4) ∧
      t.getReg .x28 = BitVec.ofNat 64 ((o * 2 ^ 4 + T % 2 ^ 4) % 512) ∧
      t.getMem (BitVec.ofNat 64 (0x1400 + 8 * r)) = BitVec.ofNat 64 (T % 2 ^ 4) ∧
      t.getMem (BitVec.ofNat 64 (0x1480 + 8 * r)) = BitVec.ofNat 64 o ∧
      ∀ m, m ≠ BitVec.ofNat 64 (0x1400 + 8 * r) → m ≠ BitVec.ofNat 64 (0x1480 + 8 * r) → t.getMem m = s.getMem m := by
  have hMB : MEMORY_BYTES = 2 ^ 24 := rfl
  have e128 : BitVec.ofNat 64 (0x1400 + 8 * r) + 128#64 = BitVec.ofNat 64 (0x1480 + 8 * r) := (bv_ofNat_add _ 128).trans (congrArg _ (by omega))
  have s1 := symRun_psteps_reloc dlSym4 (by decide) (CodeAt.sub hc 61 9 (by decide)) (hP_sub (k := 61) (m := 9) hP (by decide)) s hpc (by
    simp only [Result.obligsSafe, dlSym4.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, h16, e128, BitVec.add_zero]
    exact ⟨safeAccessValid_of_align8 (by omega) (by omega) (Or.inl (by unfold VM_LO; omega)),
           safeAccessValid_of_align8 (by omega) (by omega) (Or.inl (by unfold VM_LO; omega))⟩)
  generalize hq1 : dlSym4.res.pc.eval s + (p + BitVec.ofNat 64 (4 * 61) - 0x1000#64) = q1 at *
  have eT : s.getReg .x6 &&& 15#64 = BitVec.ofNat 64 (T % 2 ^ 4) := by rw [h6]; exact and_nat 4 (by decide) hT
  have hm : ∀ m, m ≠ BitVec.ofNat 64 (0x1400 + 8 * r) → m ≠ BitVec.ofNat 64 (0x1480 + 8 * r) → (dlSym4.res.st.toState s q1).getMem m = s.getMem m := fun m h1 h2 => by
    rw [SymState.toState_getMem, memEval_eq_of_ne]
    intro kv hkv
    simp only [dlSym4.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl <;> simp only [Addr.eval, E.eval, h16, e128, BitVec.add_zero]
    · exact h2
    · exact h1
  have e16 : s.getReg .x16 + 8#64 = BitVec.ofNat 64 (0x1400 + 8 * (r + 1)) := by rw [h16]; exact bv_ofNat_add _ 8
  refine ⟨_, s1, ?_, SymState.regsPreserved rfl s _, e16, ?_, ?_, ?_, ?_, hm⟩
  · rw [SymState.toState_pc, ← hq1]
    simp only [dlSym4.res, E.eval, BinOp.eval, CmpOp.eval, e16, hB,
      bv_ult_nat (by omega : 0x1400 + 8 * (r + 1) < 2 ^ 64) (by omega : 0x1400 + 8 * 2 < 2 ^ 64), decide_eq_true_eq]
    by_cases h : r + 1 < 2
    · rw [if_pos h, if_pos (by omega)]; exact bv_reloc_off p _ _ _ (by decide)
    · rw [if_neg h, if_neg (by omega)]; exact bv_reloc_off p _ _ _ (by decide)
  · rw [← shr_nat 4 hT, ← h6]; rfl
  · rw [show 512 = 2 ^ 9 from rfl, ← and_nat 9 (by decide) (by omega), Nat.add_comm,
      ← or_nat 4 (by decide) (Nat.mod_lt _ (by decide)) (by omega), BitVec.or_comm, ← eT, ← h28]; rfl
  · have h := read_reg dlSym4.res.st s q1 .x16 0#64 rfl
    rw [BitVec.add_zero, h16] at h; exact h.trans eT
  · have h := read_reg dlSym4.res.st s q1 .x16 128#64 rfl
    rw [h16, e128] at h; exact h.trans h28

private theorem leaf_turn3_psteps {image : Image} {P : Word → Prop} {p : Word} (hc : CodeAt image p CODE_decode_hmsg_fields)
    (hP : ∀ i < 119, P (p + BitVec.ofNat 64 (4 * i))) (r T o : Nat) (hr : r < 14) (hT : T < 2 ^ 64) (ho : o < 512)
    (s : MachineState) (hpc : s.pc = p + BitVec.ofNat 64 (4 * 70)) (h16 : s.getReg .x16 = BitVec.ofNat 64 (0x1400 + 8 * r))
    (hB : s.getReg .x17 = BitVec.ofNat 64 (0x1400 + 8 * 14)) (h6 : s.getReg .x6 = BitVec.ofNat 64 T) (h28 : s.getReg .x28 = BitVec.ofNat 64 o) :
    ∃ t, PSteps image P s 9 9 t ∧ t.pc = p + BitVec.ofNat 64 (4 * if r + 1 < 14 then 70 else 79) ∧ RegsPreserved [.x6, .x16, .x28, .x29] s t ∧
      t.getReg .x16 = BitVec.ofNat 64 (0x1400 + 8 * (r + 1)) ∧ t.getReg .x6 = BitVec.ofNat 64 (T / 2 ^ 3) ∧
      t.getReg .x28 = BitVec.ofNat 64 ((o * 2 ^ 3 + T % 2 ^ 3) % 512) ∧
      t.getMem (BitVec.ofNat 64 (0x1400 + 8 * r)) = BitVec.ofNat 64 (T % 2 ^ 3) ∧
      t.getMem (BitVec.ofNat 64 (0x1480 + 8 * r)) = BitVec.ofNat 64 o ∧
      ∀ m, m ≠ BitVec.ofNat 64 (0x1400 + 8 * r) → m ≠ BitVec.ofNat 64 (0x1480 + 8 * r) → t.getMem m = s.getMem m := by
  have hMB : MEMORY_BYTES = 2 ^ 24 := rfl
  have e128 : BitVec.ofNat 64 (0x1400 + 8 * r) + 128#64 = BitVec.ofNat 64 (0x1480 + 8 * r) := (bv_ofNat_add _ 128).trans (congrArg _ (by omega))
  have s1 := symRun_psteps_reloc dlSym3 (by decide) (CodeAt.sub hc 70 9 (by decide)) (hP_sub (k := 70) (m := 9) hP (by decide)) s hpc (by
    simp only [Result.obligsSafe, dlSym3.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, h16, e128, BitVec.add_zero]
    exact ⟨safeAccessValid_of_align8 (by omega) (by omega) (Or.inl (by unfold VM_LO; omega)),
           safeAccessValid_of_align8 (by omega) (by omega) (Or.inl (by unfold VM_LO; omega))⟩)
  generalize hq1 : dlSym3.res.pc.eval s + (p + BitVec.ofNat 64 (4 * 70) - 0x1000#64) = q1 at *
  have eT : s.getReg .x6 &&& 7#64 = BitVec.ofNat 64 (T % 2 ^ 3) := by rw [h6]; exact and_nat 3 (by decide) hT
  have hm : ∀ m, m ≠ BitVec.ofNat 64 (0x1400 + 8 * r) → m ≠ BitVec.ofNat 64 (0x1480 + 8 * r) → (dlSym3.res.st.toState s q1).getMem m = s.getMem m := fun m h1 h2 => by
    rw [SymState.toState_getMem, memEval_eq_of_ne]
    intro kv hkv
    simp only [dlSym3.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl <;> simp only [Addr.eval, E.eval, h16, e128, BitVec.add_zero]
    · exact h2
    · exact h1
  have e16 : s.getReg .x16 + 8#64 = BitVec.ofNat 64 (0x1400 + 8 * (r + 1)) := by rw [h16]; exact bv_ofNat_add _ 8
  refine ⟨_, s1, ?_, SymState.regsPreserved rfl s _, e16, ?_, ?_, ?_, ?_, hm⟩
  · rw [SymState.toState_pc, ← hq1]
    simp only [dlSym3.res, E.eval, BinOp.eval, CmpOp.eval, e16, hB,
      bv_ult_nat (by omega : 0x1400 + 8 * (r + 1) < 2 ^ 64) (by omega : 0x1400 + 8 * 14 < 2 ^ 64), decide_eq_true_eq]
    by_cases h : r + 1 < 14
    · rw [if_pos h, if_pos (by omega)]; exact bv_reloc_off p _ _ _ (by decide)
    · rw [if_neg h, if_neg (by omega)]; exact bv_reloc_off p _ _ _ (by decide)
  · rw [← shr_nat 3 hT, ← h6]; rfl
  · rw [show 512 = 2 ^ 9 from rfl, ← and_nat 9 (by decide) (by omega), Nat.add_comm,
      ← or_nat 3 (by decide) (Nat.mod_lt _ (by decide)) (by omega), BitVec.or_comm, ← eT, ← h28]; rfl
  · have h := read_reg dlSym3.res.st s q1 .x16 0#64 rfl
    rw [BitVec.add_zero, h16] at h; exact h.trans eT
  · have h := read_reg dlSym3.res.st s q1 .x16 128#64 rfl
    rw [h16, e128] at h; exact h.trans h28

private theorem leaf_step_psteps {image : Image} {P : Word → Prop} {p : Word} (hc : CodeAt image p CODE_decode_hmsg_fields)
    (hP : ∀ i < 119, P (p + BitVec.ofNat 64 (4 * i))) (X : Nat) (hX : X < 2 ^ 81) (O : Nat → Nat) (hO : ∀ r, O r < 512)
    (hOs : ∀ r < 14, O (r + 1) = (O r * 2 ^ roundL r + X / 2 ^ leafBit r % 2 ^ roundL r) % 512) (r : Nat) (hr : r < 14) (s : MachineState)
    (hpc : s.pc = p + BitVec.ofNat 64 (4 * leafPc r)) (hI : LeafInv s X O r) :
    ∃ t, PSteps image P s 9 9 t ∧ t.pc = p + BitVec.ofNat 64 (4 * leafPc (r + 1)) ∧ RegsPreserved [.x6, .x16, .x28, .x29] s t ∧
      LeafInv t X O (r + 1) ∧ MemEqOutside [(0x1400, 0x1500)] s t := by
  have hB : 35 ≤ leafBit r := by unfold leafBit; split_ifs <;> omega
  have hT : X / 2 ^ leafBit r < 2 ^ 64 := by
    refine lt_of_le_of_lt (Nat.div_le_div_left (Nat.pow_le_pow_right (by decide) hB) (by decide)) ?_; omega
  have hbs : leafBit (r + 1) = leafBit r + roundL r := by unfold leafBit roundL; split_ifs <;> omega
  have key : ∃ t, PSteps image P s 9 9 t ∧ t.pc = p + BitVec.ofNat 64 (4 * leafPc (r + 1)) ∧ RegsPreserved [.x6, .x16, .x28, .x29] s t ∧
      t.getReg .x16 = BitVec.ofNat 64 (0x1400 + 8 * (r + 1)) ∧ t.getReg .x6 = BitVec.ofNat 64 (X / 2 ^ leafBit r / 2 ^ roundL r) ∧
      t.getReg .x28 = BitVec.ofNat 64 ((O r * 2 ^ roundL r + X / 2 ^ leafBit r % 2 ^ roundL r) % 512) ∧
      t.getMem (BitVec.ofNat 64 (0x1400 + 8 * r)) = BitVec.ofNat 64 (X / 2 ^ leafBit r % 2 ^ roundL r) ∧
      t.getMem (BitVec.ofNat 64 (0x1480 + 8 * r)) = BitVec.ofNat 64 (O r) ∧
      ∀ m, m ≠ BitVec.ofNat 64 (0x1400 + 8 * r) → m ≠ BitVec.ofNat 64 (0x1480 + 8 * r) → t.getMem m = s.getMem m := by
    by_cases h2 : r < 2
    · rw [leafPc, if_pos h2] at hpc
      have hl : roundL r = 4 := if_pos h2
      obtain ⟨t, st, pt, h⟩ := leaf_turn4_psteps hc hP r _ (O r) h2 hT (hO r) s hpc hI.x16 (hI.x30 h2) hI.x6 hI.x28
      rw [← hl] at h
      refine ⟨t, st, ?_, h⟩
      rw [pt, leafPc, if_pos (by omega : r + 1 < 14)]
    · rw [leafPc, if_neg h2, if_pos hr] at hpc
      have hl : roundL r = 3 := (if_neg h2).trans (if_pos hr)
      obtain ⟨t, st, pt, h⟩ := leaf_turn3_psteps hc hP r _ (O r) hr hT (hO r) s hpc hI.x16 hI.x17 hI.x6 hI.x28
      rw [← hl] at h
      refine ⟨t, st, ?_, h⟩
      rw [pt, leafPc, if_neg (by omega : ¬ r + 1 < 2)]
  obtain ⟨t, st, pt, rt, e16, e6, e28, w1, w2, mt⟩ := key
  refine ⟨t, st, pt, rt, ⟨e16, ?_, by rw [e28, hOs r hr], (rt _ (by decide)).trans hI.x17,
    fun h => (rt _ (by decide)).trans (hI.x30 (by omega)), fun j hj => ?_, fun j hj => ?_⟩, fun m hm => ?_⟩
  · rw [e6, Nat.div_div_eq_div_mul, ← pow_add, hbs]
  · by_cases h : j = r
    · rw [h, w1]
    · rw [mt _ (adr_ne (by omega) (by omega) (by omega)) (adr_ne (by omega) (by omega) (by omega)), hI.leaf j (by omega)]
  · by_cases h : j = r
    · rw [h, w2]
    · rw [mt _ (adr_ne (by omega) (by omega) (by omega)) (adr_ne (by omega) (by omega) (by omega)), hI.own j (by omega)]
  · have h0 := hm _ (List.mem_singleton_self _)
    simp only at h0
    apply mt
    · rintro rfl; rw [bv_ofNat_toNat_of_lt (by omega)] at h0; omega
    · rintro rfl; rw [bv_ofNat_toNat_of_lt (by omega)] at h0; omega

private theorem leaf_loop_psteps {image : Image} {P : Word → Prop} {p : Word} (hc : CodeAt image p CODE_decode_hmsg_fields)
    (hP : ∀ i < 119, P (p + BitVec.ofNat 64 (4 * i))) (X : Nat) (hX : X < 2 ^ 81) (O : Nat → Nat) (hO : ∀ r, O r < 512)
    (hOs : ∀ r < 14, O (r + 1) = (O r * 2 ^ roundL r + X / 2 ^ leafBit r % 2 ^ roundL r) % 512) :
    ∀ n r, r + n = 14 → ∀ s : MachineState, s.pc = p + BitVec.ofNat 64 (4 * leafPc r) → LeafInv s X O r →
      ∃ t, PSteps image P s (9 * n) (9 * n) t ∧ t.pc = p + BitVec.ofNat 64 (4 * 79) ∧ RegsPreserved [.x6, .x16, .x28, .x29] s t ∧
        LeafInv t X O 14 ∧ MemEqOutside [(0x1400, 0x1500)] s t := by
  intro n
  induction n with
  | zero =>
    rintro r hr s hpc hI
    obtain rfl : r = 14 := hr
    exact ⟨s, PSteps.refl _, hpc, fun _ _ => rfl, hI, fun _ _ => rfl⟩
  | succ n ih =>
    intro r hr s hpc hI
    obtain ⟨t, st, pt, rt, It, mt⟩ := leaf_step_psteps hc hP X hX O hO hOs r (by omega) s hpc hI
    obtain ⟨u, su, pu, ru, Iu, mu⟩ := ih (r + 1) (by omega) t pt It
    exact ⟨u, (st.trans su).of_eq (by ring) (by ring), pu, rt.trans ru (fun _ h => h) (fun _ h => h), Iu, mt.trans mu⟩

private theorem lbu_mt_psteps {image : Image} {P : Word → Prop} {p : Word} (hc : CodeAt image p CODE_decode_hmsg_fields)
    (hP : ∀ i < 119, P (p + BitVec.ofNat 64 (4 * i))) (s : MachineState) (hpc : s.pc = p + BitVec.ofNat 64 (4 * 110))
    (hro : MidTabAt s) {k : Nat} (hk : k < 255) (h28 : s.getReg .x28 = BitVec.ofNat 64 (k + 0x1000000)) :
    ∃ t, PSteps image P s 1 1 t ∧ t.pc = p + BitVec.ofNat 64 (4 * 111) ∧ RegsPreserved [.x28] s t ∧
      t.getReg .x28 = BitVec.ofNat 64 (midTab.getD k 0) ∧ ∀ m, t.getMem m = s.getMem m := by
  have hMB : MEMORY_BYTES = 2 ^ 24 := rfl
  have hA : s.getReg .x28 + signExtend12 0x970#12 = BitVec.ofNat 64 (0xfff970 + k) := by
    rw [h28, show signExtend12 0x970#12 = BitVec.ofNat 64 (2 ^ 64 - 1680) from by decide, bv_ofNat_add]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  have st := psteps_of_lbu (P := P) (rd := .x28) (rs1 := .x28) (off := 0x970#12)
    ((CodeAt.fetch_at hc 110 _ rfl s hpc).trans rfl)
    (accessValid_of_nat _ _ (by rw [hA, wof]; omega) (by omega))
    (Or.inr (by rw [hA, wof]; unfold VM_HI; omega))
    (hpc ▸ hP 110 (by decide))
  rw [hA, mt_byte hro hk] at st
  refine ⟨_, st, ?_, fun r hr => ?_, ?_, fun m => ?_⟩
  · change s.pc + 4#64 = _; rw [hpc, BitVec.add_assoc]; congr 1
  · rw [MachineState.getReg_setPC]; exact MachineState.getReg_setReg_ne s .x28 r _ (fun h => hr (by simp [h]))
  · rw [MachineState.getReg_setPC]; exact MachineState.getReg_setReg_eq (by decide)
  · simp

private theorem rk_turn_psteps {image : Image} {P : Word → Prop} {p : Word} (hc : CodeAt image p CODE_decode_hmsg_fields)
    (hP : ∀ i < 119, P (p + BitVec.ofNat 64 (4 * i))) (A Q T : Nat) (hA8 : A % 8 = 0) (hA : A < 0x2000) (hE : Q < 0x2000) (hT : T < 2 ^ 64)
    (s : MachineState) (hpc : s.pc = p + BitVec.ofNat 64 (4 * 107)) (hro : MidTabAt s)
    (h16 : s.getReg .x16 = BitVec.ofNat 64 A) (h30 : s.getReg .x30 = BitVec.ofNat 64 Q) (h7 : s.getReg .x7 = 255#64)
    (h29 : s.getReg .x29 = 0x1000000#64) (h6 : s.getReg .x6 = BitVec.ofNat 64 T) :
    ∃ t, PSteps image P s 7 13 t ∧ t.pc = p + BitVec.ofNat 64 (4 * if A + 8 < Q then 107 else 114) ∧
      RegsPreserved [.x6, .x16, .x28] s t ∧ t.getReg .x16 = BitVec.ofNat 64 (A + 8) ∧
      t.getReg .x6 = BitVec.ofNat 64 (T / 255) ∧ t.getMem (BitVec.ofNat 64 A) = BitVec.ofNat 64 (midTab.getD (T % 255) 0) ∧
      ∀ m, m ≠ BitVec.ofNat 64 A → t.getMem m = s.getMem m := by
  have hMB : MEMORY_BYTES = 2 ^ 24 := rfl
  obtain ⟨t1, s1, v1, p1, r1, m1⟩ := plain_block_psteps hc 107 3 rfl (by decide) dlSymK1 (by decide) rfl rfl
    (hP_sub (k := 107) (m := 3) hP (by decide)) s hpc
  replace r1 : RegsPreserved [.x6, .x28] s t1 := r1 _ rfl
  have e6 : t1.getReg .x6 = BitVec.ofNat 64 (T / 255) := by
    rw [← rv64_divu_ofNat T 255 hT (by decide) (by decide), ← h6, ← h7]; exact v1 _
  have e28 : t1.getReg .x28 = BitVec.ofNat 64 (T % 255 + 0x1000000) := by
    rw [← bv_ofNat_add, ← rv64_remu_ofNat T 255 hT (by decide) (by decide), ← h6, ← h7, ← h29]; exact v1 _
  obtain ⟨t2, s2, p2, r2, f28, m2⟩ := lbu_mt_psteps hc hP t1 (p1.trans (bv_reloc_off p _ _ _ (by simp [dlSymK1.res, E.eval])))
    (hro.keep fun n _ _ => m1 _) (Nat.mod_lt _ (by decide)) e28
  have r02 : RegsPreserved [.x6, .x28] s t2 := r1.trans r2 (fun _ h => h) (by decide)
  have g16 := (r02 .x16 (by decide)).trans h16
  have g30 := (r02 .x30 (by decide)).trans h30
  have s3 := symRun_psteps_reloc dlSymK2 (by decide) (CodeAt.sub hc 111 3 (by decide)) (hP_sub (k := 111) (m := 3) hP (by decide)) t2 p2 (by
    simp only [Result.obligsSafe, dlSymK2.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, g16, BitVec.add_zero]
    exact safeAccessValid_of_align8 hA8 (by omega) (Or.inl (by unfold VM_LO; omega)))
  generalize hq1 : dlSymK2.res.pc.eval t2 + (p + BitVec.ofNat 64 (4 * 111) - 0x1000#64) = q1 at *
  have e16 : t2.getReg .x16 + 8#64 = BitVec.ofNat 64 (A + 8) := by rw [g16]; exact bv_ofNat_add _ 8
  have r3 : RegsPreserved [.x16] t2 (dlSymK2.res.st.toState t2 q1) := SymState.regsPreserved rfl t2 _
  refine ⟨_, ((s1.trans s2).trans s3).of_eq rfl rfl, ?_,
    (r02.mono (by decide)).trans r3 (c := [.x6, .x16, .x28]) (fun _ h => h) (by decide),
    e16, (r3 _ (by decide)).trans ((r2 _ (by decide)).trans e6), ?_, fun m h => ?_⟩
  · rw [SymState.toState_pc, ← hq1]
    simp only [dlSymK2.res, E.eval, BinOp.eval, CmpOp.eval, e16, g30,
      bv_ult_nat (by omega : A + 8 < 2 ^ 64) (by omega : Q < 2 ^ 64), decide_eq_true_eq]
    split_ifs <;> exact bv_reloc_off p _ _ _ (by decide)
  · have h := read_reg dlSymK2.res.st t2 q1 .x16 0#64 rfl
    rw [BitVec.add_zero, g16] at h
    exact h.trans f28
  · rw [SymState.toState_getMem, memEval_eq_of_ne, m2, m1]
    intro kv hkv
    simp only [dlSymK2.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    subst hkv
    simpa only [Addr.eval, E.eval, g16, BitVec.add_zero] using h

private theorem rk_loop_psteps {image : Image} {P : Word → Prop} {p : Word} (hc : CodeAt image p CODE_decode_hmsg_fields)
    (hP : ∀ i < 119, P (p + BitVec.ofNat 64 (4 * i))) (Q : Nat) (hE : Q < 0x2000) :
    ∀ n A T, A + 8 * (n + 1) = Q → A % 8 = 0 → T < 2 ^ 64 → ∀ s : MachineState, s.pc = p + BitVec.ofNat 64 (4 * 107) →
      MidTabAt s → s.getReg .x16 = BitVec.ofNat 64 A → s.getReg .x30 = BitVec.ofNat 64 Q →
      s.getReg .x7 = 255#64 → s.getReg .x29 = 0x1000000#64 → s.getReg .x6 = BitVec.ofNat 64 T →
      ∃ t, PSteps image P s (7 * (n + 1)) (13 * (n + 1)) t ∧ t.pc = p + BitVec.ofNat 64 (4 * 114) ∧
        RegsPreserved [.x6, .x16, .x28] s t ∧ t.getReg .x16 = BitVec.ofNat 64 Q ∧
        (∀ j ≤ n, t.getMem (BitVec.ofNat 64 (A + 8 * j)) = BitVec.ofNat 64 (midTab.getD (T / 255 ^ j % 255) 0)) ∧
        MemEqOutside [(A, Q)] s t := by
  intro n
  induction n with
  | zero =>
    intro A T hA h8 hT s hpc hro h16 h30 h7 h29 h6
    obtain ⟨t, st, pt, rt, e16, e6, w, mt⟩ := rk_turn_psteps hc hP A Q T h8 (by omega) hE hT s hpc hro h16 h30 h7 h29 h6
    rw [if_neg (by omega)] at pt
    refine ⟨t, st, pt, rt, by rw [e16, ← hA], fun j hj => ?_, fun m hm => mt m ?_⟩
    · obtain rfl : j = 0 := by omega
      rw [Nat.mul_zero, Nat.add_zero, w, pow_zero, Nat.div_one]
    · rintro rfl
      have h0 := hm _ (List.mem_singleton_self _)
      rw [bv_ofNat_toNat_of_lt (by omega)] at h0; simp only at h0; omega
  | succ n ih =>
    intro A T hA h8 hT s hpc hro h16 h30 h7 h29 h6
    obtain ⟨t, st, pt, rt, e16, e6, w, mt⟩ := rk_turn_psteps hc hP A Q T h8 (by omega) hE hT s hpc hro h16 h30 h7 h29 h6
    rw [if_pos (by omega)] at pt
    obtain ⟨u, su, pu, ru, f16, wu, mu⟩ := ih (A + 8) (T / 255) (by omega) (by omega) (lt_of_le_of_lt (Nat.div_le_self _ _) hT) t pt
      (hro.keep fun n h1 h2 => mt _ (adr_ne (by omega) (by omega) (by omega))) e16
      ((rt _ (by decide)).trans h30) ((rt _ (by decide)).trans h7) ((rt _ (by decide)).trans h29) e6
    refine ⟨u, (st.trans su).of_eq (by ring) (by ring), pu, rt.trans ru (fun _ h => h) (fun _ h => h), f16, fun j hj => ?_, fun m hm => ?_⟩
    · cases j with
      | zero =>
        rw [mu, Nat.mul_zero, Nat.add_zero, w, pow_zero, Nat.div_one]
        intro r hr; rw [List.mem_singleton.1 hr, bv_ofNat_toNat_of_lt (by omega)]; left; simp only; omega
      | succ j =>
        have h := wu j (by omega)
        rw [Nat.div_div_eq_div_mul, ← pow_succ', show A + 8 + 8 * j = A + 8 * (j + 1) by omega] at h
        exact h
    · have h0 := hm _ (List.mem_singleton_self _)
      simp only at h0
      rw [mu, mt]
      · rintro rfl
        rw [bv_ofNat_toNat_of_lt (by omega)] at h0; omega
      · intro r hr; rw [List.mem_singleton.1 hr]; simp only; omega

private theorem lbu_r0_psteps {image : Image} {P : Word → Prop} {p : Word} (hc : CodeAt image p CODE_decode_hmsg_fields)
    (hP : ∀ i < 119, P (p + BitVec.ofNat 64 (4 * i))) (s : MachineState) (hpc : s.pc = p + BitVec.ofNat 64 (4 * 90))
    (hro : MidTabAt s) {k : Nat} (hk : k < 255) (h28 : s.getReg .x28 = BitVec.ofNat 64 (k + 0xffe000)) :
    ∃ t, PSteps image P s 1 1 t ∧ t.pc = p + BitVec.ofNat 64 (4 * 91) ∧ RegsPreserved [.x28] s t ∧
      t.getReg .x28 = BitVec.ofNat 64 (r0Tab.getD k 0) ∧ ∀ m, t.getMem m = s.getMem m := by
  have hMB : MEMORY_BYTES = 2 ^ 24 := rfl
  have hA : s.getReg .x28 + signExtend12 0x4f0#12 = BitVec.ofNat 64 (0xffe4f0 + k) := by
    rw [h28, show signExtend12 0x4f0#12 = BitVec.ofNat 64 0x4f0 from by decide, bv_ofNat_add]; congr 1; omega
  have st := psteps_of_lbu (P := P) (rd := .x28) (rs1 := .x28) (off := 0x4f0#12)
    ((CodeAt.fetch_at hc 90 _ rfl s hpc).trans rfl) (accessValid_of_nat _ _ (by rw [hA, wof]; omega) (by omega))
    (Or.inr (by rw [hA, wof]; unfold VM_HI; omega)) (hpc ▸ hP 90 (by decide))
  rw [hA, r0_byte hro hk] at st
  refine ⟨_, st, ?_, fun r hr => ?_, ?_, fun m => ?_⟩
  · change s.pc + 4#64 = _; rw [hpc, BitVec.add_assoc]; congr 1
  · rw [MachineState.getReg_setPC]; exact MachineState.getReg_setReg_ne s .x28 r _ (fun h => hr (by simp [h]))
  · rw [MachineState.getReg_setPC]; exact MachineState.getReg_setReg_eq (by decide)
  · simp

private theorem lbu_r1_psteps {image : Image} {P : Word → Prop} {p : Word} (hc : CodeAt image p CODE_decode_hmsg_fields)
    (hP : ∀ i < 119, P (p + BitVec.ofNat 64 (4 * i))) (s : MachineState) (hpc : s.pc = p + BitVec.ofNat 64 (4 * 95))
    (hro : MidTabAt s) {k : Nat} (hk : k < 255) (h28 : s.getReg .x28 = BitVec.ofNat 64 (k + 0xffe000)) :
    ∃ t, PSteps image P s 1 1 t ∧ t.pc = p + BitVec.ofNat 64 (4 * 96) ∧ RegsPreserved [.x28] s t ∧
      t.getReg .x28 = BitVec.ofNat 64 (r1Tab.getD k 0) ∧ ∀ m, t.getMem m = s.getMem m := by
  have hMB : MEMORY_BYTES = 2 ^ 24 := rfl
  have hA : s.getReg .x28 + signExtend12 0x5f0#12 = BitVec.ofNat 64 (0xffe5f0 + k) := by
    rw [h28, show signExtend12 0x5f0#12 = BitVec.ofNat 64 0x5f0 from by decide, bv_ofNat_add]; congr 1; omega
  have st := psteps_of_lbu (P := P) (rd := .x28) (rs1 := .x28) (off := 0x5f0#12)
    ((CodeAt.fetch_at hc 95 _ rfl s hpc).trans rfl) (accessValid_of_nat _ _ (by rw [hA, wof]; omega) (by omega))
    (Or.inr (by rw [hA, wof]; unfold VM_HI; omega)) (hpc ▸ hP 95 (by decide))
  rw [hA, r1_byte hro hk] at st
  refine ⟨_, st, ?_, fun r hr => ?_, ?_, fun m => ?_⟩
  · change s.pc + 4#64 = _; rw [hpc, BitVec.add_assoc]; congr 1
  · rw [MachineState.getReg_setPC]; exact MachineState.getReg_setReg_ne s .x28 r _ (fun h => hr (by simp [h]))
  · rw [MachineState.getReg_setPC]; exact MachineState.getReg_setReg_eq (by decide)
  · simp

private theorem lbu_r14_psteps {image : Image} {P : Word → Prop} {p : Word} (hc : CodeAt image p CODE_decode_hmsg_fields)
    (hP : ∀ i < 119, P (p + BitVec.ofNat 64 (4 * i))) (s : MachineState) (hpc : s.pc = p + BitVec.ofNat 64 (4 * 99))
    (hro : MidTabAt s) {k : Nat} (hk : k < 255) (h28 : s.getReg .x28 = BitVec.ofNat 64 (k + 0xffe000)) :
    ∃ t, PSteps image P s 1 1 t ∧ t.pc = p + BitVec.ofNat 64 (4 * 100) ∧ RegsPreserved [.x28] s t ∧
      t.getReg .x28 = BitVec.ofNat 64 (r14Tab.getD k 0) ∧ ∀ m, t.getMem m = s.getMem m := by
  have hMB : MEMORY_BYTES = 2 ^ 24 := rfl
  have hA : s.getReg .x28 + signExtend12 0x6f0#12 = BitVec.ofNat 64 (0xffe6f0 + k) := by
    rw [h28, show signExtend12 0x6f0#12 = BitVec.ofNat 64 0x6f0 from by decide, bv_ofNat_add]; congr 1; omega
  have st := psteps_of_lbu (P := P) (rd := .x28) (rs1 := .x28) (off := 0x6f0#12)
    ((CodeAt.fetch_at hc 99 _ rfl s hpc).trans rfl) (accessValid_of_nat _ _ (by rw [hA, wof]; omega) (by omega))
    (Or.inr (by rw [hA, wof]; unfold VM_HI; omega)) (hpc ▸ hP 99 (by decide))
  rw [hA, r14_byte hro hk] at st
  refine ⟨_, st, ?_, fun r hr => ?_, ?_, fun m => ?_⟩
  · change s.pc + 4#64 = _; rw [hpc, BitVec.add_assoc]; congr 1
  · rw [MachineState.getReg_setPC]; exact MachineState.getReg_setReg_ne s .x28 r _ (fun h => hr (by simp [h]))
  · rw [MachineState.getReg_setPC]; exact MachineState.getReg_setReg_eq (by decide)
  · simp

private theorem df_mid_psteps {image : Image} {P : Word → Prop} {p : Word} (hc : CodeAt image p CODE_decode_hmsg_fields)
    (hP : ∀ i < 119, P (p + BitVec.ofNat 64 (4 * i))) (s : MachineState) (hpc : s.pc = p + BitVec.ofNat 64 (4 * 79))
    (hro : MidTabAt s) (W F : Nat) (hW : W < 2 ^ 64) (hF : F = W / 2 ^ 14)
    (h16 : s.getReg .x16 = 0x1470#64) (h15 : s.getReg .x15 = BitVec.ofNat 64 W) :
    ∃ t, PSteps image P s 22 40 t ∧ t.pc = p + BitVec.ofNat 64 (4 * 101) ∧ RegsPreserved [.x6, .x7, .x28, .x29] s t ∧
      t.getReg .x7 = 255#64 ∧ t.getMem 0x1470#64 = s.getReg .x6 ∧ t.getMem 0x14f0#64 = s.getReg .x28 ∧
      t.getMem 0x1500#64 = BitVec.ofNat 64 (r0Tab.getD (F / 5265 % 255) 0) ∧
      t.getMem 0x1508#64 = BitVec.ofNat 64 (r1Tab.getD (F / 5265 / 255 % 255) 0) ∧
      t.getMem 0x1570#64 = BitVec.ofNat 64 (r14Tab.getD (F / 5265 / 255 / 255 % 255) 0) ∧
      MemEqOutside [(0x1470, 0x1478), (0x14f0, 0x1510), (0x1570, 0x1578)] s t := by
  have s1 := symRun_psteps_reloc dfSymA0 (by decide) (CodeAt.sub hc 79 11 (by decide)) (hP_sub (k := 79) (m := 11) hP (by decide)) s hpc (by
    simp only [Result.obligsSafe, dfSymA0.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, h16]; decide)
  generalize hq1 : dfSymA0.res.pc.eval s + (p + BitVec.ofNat 64 (4 * 79) - 0x1000#64) = q1 at *
  have p1 : (dfSymA0.res.st.toState s q1).pc = p + BitVec.ofNat 64 (4 * 90) := hq1.symm.trans (bv_reloc_off p _ _ _ (by simp [dfSymA0.res, E.eval]))
  have r1 : RegsPreserved [.x6, .x7, .x28, .x29] s (dfSymA0.res.st.toState s q1) := SymState.regsPreserved rfl s _
  have m1 : MemEqOutside [(0x1470, 0x1478), (0x14f0, 0x1510), (0x1570, 0x1578)] s (dfSymA0.res.st.toState s q1) := by
    refine SymState.memEqOutside s _ fun kv hkv m hm => ?_
    have h1 := hm _ (List.mem_cons_self ..)
    have h2 := hm _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    simp only at h1 h2
    simp only [dfSymA0.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl <;> simp only [Addr.eval, E.eval, h16] <;> lane_ne
  have w14 : (dfSymA0.res.st.toState s q1).getMem 0x1470#64 = s.getReg .x6 := by
    have h := read_reg dfSymA0.res.st s q1 .x16 0#64 rfl; rw [h16, BitVec.add_zero] at h; exact h
  have o14 : (dfSymA0.res.st.toState s q1).getMem 0x14f0#64 = s.getReg .x28 := by
    have h := read_reg dfSymA0.res.st s q1 .x16 128#64 rfl; rw [h16] at h; exact h
  have e0 : s.getReg .x15 >>> 14 = BitVec.ofNat 64 F := by rw [h15, shr_nat 14 hW, hF]
  have e1 : rv64_divu (s.getReg .x15 >>> 14) 5265#64 = BitVec.ofNat 64 (F / 5265) := by rw [e0]; exact rv64_divu_ofNat _ _ (by omega) (by decide) (by decide)
  have e2 : rv64_divu (rv64_divu (s.getReg .x15 >>> 14) 5265#64) 255#64 = BitVec.ofNat 64 (F / 5265 / 255) := by rw [e1]; exact rv64_divu_ofNat _ _ (by omega) (by decide) (by decide)
  have g1 : rv64_remu (rv64_divu (s.getReg .x15 >>> 14) 5265#64) 255#64 = BitVec.ofNat 64 (F / 5265 % 255) := by rw [e1]; exact rv64_remu_ofNat _ _ (by omega) (by decide) (by decide)
  have t1_6 : (dfSymA0.res.st.toState s q1).getReg .x6 = BitVec.ofNat 64 (F / 5265 / 255) := by
    simpa only [SymState.toState_getReg, dfSymA0.res, RegFile.get, E.eval, BinOp.eval, show ((14#64 : Word).toNat % 64) = 14 from rfl] using e2
  have t1_7 : (dfSymA0.res.st.toState s q1).getReg .x7 = 255#64 := rfl
  have t1_29 : (dfSymA0.res.st.toState s q1).getReg .x29 = 0xffe000#64 := rfl
  have t1_28 : (dfSymA0.res.st.toState s q1).getReg .x28 = BitVec.ofNat 64 (F / 5265 % 255 + 0xffe000) := by
    have : (dfSymA0.res.st.toState s q1).getReg .x28 = rv64_remu (rv64_divu (s.getReg .x15 >>> 14) 5265#64) 255#64 + 0xffe000#64 := rfl
    rw [this, g1, bv_ofNat_add]
  generalize dfSymA0.res.st.toState s q1 = t1 at *
  have hro1 : MidTabAt t1 := hro.keep fun n h1 h2 => m1 _ fun r hr => by
    rw [bv_ofNat_toNat_of_lt h2]; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl <;> simp only <;> omega
  obtain ⟨t2, s2, p2, r2, t2_28, m2⟩ := lbu_r0_psteps hc hP t1 p1 hro1 (Nat.mod_lt _ (by decide)) t1_28
  have t2_16 : t2.getReg .x16 = 0x1470#64 := (r2 .x16 (by decide)).trans ((r1 .x16 (by decide)).trans h16)
  have t2_6 : t2.getReg .x6 = BitVec.ofNat 64 (F / 5265 / 255) := (r2 .x6 (by decide)).trans t1_6
  have t2_7 : t2.getReg .x7 = 255#64 := (r2 .x7 (by decide)).trans t1_7
  have t2_29 : t2.getReg .x29 = 0xffe000#64 := (r2 .x29 (by decide)).trans t1_29
  have s3 := symRun_psteps_reloc dfSymA1 (by decide) (CodeAt.sub hc 91 4 (by decide)) (hP_sub (k := 91) (m := 4) hP (by decide)) t2 p2 (by
    simp only [Result.obligsSafe, dfSymA1.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, t2_16]; decide)
  generalize hq3 : dfSymA1.res.pc.eval t2 + (p + BitVec.ofNat 64 (4 * 91) - 0x1000#64) = q3 at *
  have p3 : (dfSymA1.res.st.toState t2 q3).pc = p + BitVec.ofNat 64 (4 * 95) := hq3.symm.trans (bv_reloc_off p _ _ _ (by simp [dfSymA1.res, E.eval]))
  have r3 : RegsPreserved [.x6, .x28] t2 (dfSymA1.res.st.toState t2 q3) := SymState.regsPreserved rfl t2 _
  have m3 : ∀ m, m ≠ 0x1500#64 → (dfSymA1.res.st.toState t2 q3).getMem m = t2.getMem m := fun m hm => by
    rw [SymState.toState_getMem, memEval_eq_of_ne]
    intro kv hkv; simp only [dfSymA1.res, List.mem_cons, List.not_mem_nil, or_false] at hkv; subst hkv
    simpa only [Addr.eval, E.eval, t2_16, show (5232#64 + 144#64 : Word) = 5376#64 from rfl] using hm
  have k0 : (dfSymA1.res.st.toState t2 q3).getMem 0x1500#64 = BitVec.ofNat 64 (r0Tab.getD (F / 5265 % 255) 0) := by
    have h := read_reg dfSymA1.res.st t2 q3 .x16 144#64 rfl; rw [t2_16] at h; exact h.trans t2_28
  have t3_6 : (dfSymA1.res.st.toState t2 q3).getReg .x6 = BitVec.ofNat 64 (F / 5265 / 255 / 255) := by
    have : (dfSymA1.res.st.toState t2 q3).getReg .x6 = rv64_divu (t2.getReg .x6) (t2.getReg .x7) := rfl
    rw [this, t2_6, t2_7]; exact rv64_divu_ofNat _ _ (by omega) (by decide) (by decide)
  have t3_28 : (dfSymA1.res.st.toState t2 q3).getReg .x28 = BitVec.ofNat 64 (F / 5265 / 255 % 255 + 0xffe000) := by
    have : (dfSymA1.res.st.toState t2 q3).getReg .x28 = rv64_remu (t2.getReg .x6) (t2.getReg .x7) + t2.getReg .x29 := rfl
    rw [this, t2_6, t2_7, t2_29, rv64_remu_ofNat _ _ (by omega) (by decide) (by decide), bv_ofNat_add]
  generalize dfSymA1.res.st.toState t2 q3 = t3 at *
  have hro3 : MidTabAt t3 := hro1.keep fun n h1 h2 => (m3 _ (adr_ne (by omega) (by decide) (by omega))).trans (m2 _)
  obtain ⟨t4, s4, p4, r4, t4_28, m4⟩ := lbu_r1_psteps hc hP t3 p3 hro3 (Nat.mod_lt _ (by decide)) t3_28
  have t4_16 : t4.getReg .x16 = 0x1470#64 := (r4 .x16 (by decide)).trans ((r3 .x16 (by decide)).trans t2_16)
  have t4_6 : t4.getReg .x6 = BitVec.ofNat 64 (F / 5265 / 255 / 255) := (r4 .x6 (by decide)).trans t3_6
  have t4_7 : t4.getReg .x7 = 255#64 := (r4 .x7 (by decide)).trans ((r3 .x7 (by decide)).trans t2_7)
  have t4_29 : t4.getReg .x29 = 0xffe000#64 := (r4 .x29 (by decide)).trans ((r3 .x29 (by decide)).trans t2_29)
  have s5 := symRun_psteps_reloc dfSymA2 (by decide) (CodeAt.sub hc 96 3 (by decide)) (hP_sub (k := 96) (m := 3) hP (by decide)) t4 p4 (by
    simp only [Result.obligsSafe, dfSymA2.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, t4_16]; decide)
  generalize hq5 : dfSymA2.res.pc.eval t4 + (p + BitVec.ofNat 64 (4 * 96) - 0x1000#64) = q5 at *
  have p5 : (dfSymA2.res.st.toState t4 q5).pc = p + BitVec.ofNat 64 (4 * 99) := hq5.symm.trans (bv_reloc_off p _ _ _ (by simp [dfSymA2.res, E.eval]))
  have r5 : RegsPreserved [.x28] t4 (dfSymA2.res.st.toState t4 q5) := SymState.regsPreserved rfl t4 _
  have m5 : ∀ m, m ≠ 0x1508#64 → (dfSymA2.res.st.toState t4 q5).getMem m = t4.getMem m := fun m hm => by
    rw [SymState.toState_getMem, memEval_eq_of_ne]
    intro kv hkv; simp only [dfSymA2.res, List.mem_cons, List.not_mem_nil, or_false] at hkv; subst hkv
    simpa only [Addr.eval, E.eval, t4_16, show (5232#64 + 152#64 : Word) = 5384#64 from rfl] using hm
  have k1 : (dfSymA2.res.st.toState t4 q5).getMem 0x1508#64 = BitVec.ofNat 64 (r1Tab.getD (F / 5265 / 255 % 255) 0) := by
    have h := read_reg dfSymA2.res.st t4 q5 .x16 152#64 rfl; rw [t4_16] at h; exact h.trans t4_28
  have t5_28 : (dfSymA2.res.st.toState t4 q5).getReg .x28 = BitVec.ofNat 64 (F / 5265 / 255 / 255 % 255 + 0xffe000) := by
    have : (dfSymA2.res.st.toState t4 q5).getReg .x28 = rv64_remu (t4.getReg .x6) (t4.getReg .x7) + t4.getReg .x29 := rfl
    rw [this, t4_6, t4_7, t4_29, rv64_remu_ofNat _ _ (by omega) (by decide) (by decide), bv_ofNat_add]
  generalize dfSymA2.res.st.toState t4 q5 = t5 at *
  have hro5 : MidTabAt t5 := hro3.keep fun n h1 h2 => (m5 _ (adr_ne (by omega) (by decide) (by omega))).trans (m4 _)
  obtain ⟨t6, s6, p6, r6, t6_28, m6⟩ := lbu_r14_psteps hc hP t5 p5 hro5 (Nat.mod_lt _ (by decide)) t5_28
  have t6_16 : t6.getReg .x16 = 0x1470#64 := (r6 .x16 (by decide)).trans ((r5 .x16 (by decide)).trans t4_16)
  have s7 := symRun_psteps_reloc dfSymA3 (by decide) (CodeAt.sub hc 100 1 (by decide)) (hP_sub (k := 100) (m := 1) hP (by decide)) t6 p6 (by
    simp only [Result.obligsSafe, dfSymA3.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, t6_16]; decide)
  generalize hq7 : dfSymA3.res.pc.eval t6 + (p + BitVec.ofNat 64 (4 * 100) - 0x1000#64) = q7 at *
  have p7 : (dfSymA3.res.st.toState t6 q7).pc = p + BitVec.ofNat 64 (4 * 101) := hq7.symm.trans (bv_reloc_off p _ _ _ (by simp [dfSymA3.res, E.eval]))
  have r7 : RegsPreserved [] t6 (dfSymA3.res.st.toState t6 q7) := SymState.regsPreserved rfl t6 _
  have m7 : ∀ m, m ≠ 0x1570#64 → (dfSymA3.res.st.toState t6 q7).getMem m = t6.getMem m := fun m hm => by
    rw [SymState.toState_getMem, memEval_eq_of_ne]
    intro kv hkv; simp only [dfSymA3.res, List.mem_cons, List.not_mem_nil, or_false] at hkv; subst hkv
    simpa only [Addr.eval, E.eval, t6_16, show (5232#64 + 256#64 : Word) = 5488#64 from rfl] using hm
  have k14 : (dfSymA3.res.st.toState t6 q7).getMem 0x1570#64 = BitVec.ofNat 64 (r14Tab.getD (F / 5265 / 255 / 255 % 255) 0) := by
    have h := read_reg dfSymA3.res.st t6 q7 .x16 256#64 rfl; rw [t6_16] at h; exact h.trans t6_28
  generalize dfSymA3.res.st.toState t6 q7 = t7 at *
  have r07 : RegsPreserved [.x6, .x7, .x28, .x29] s t7 :=
    (((((r1.trans r2 (fun _ h => h) (by decide)).trans r3 (fun _ h => h) (by decide)).trans r4 (fun _ h => h) (by decide)).trans r5 (fun _ h => h) (by decide)).trans r6 (fun _ h => h) (by decide)).trans r7 (fun _ h => h) (by decide)
  refine ⟨t7, ((((((s1.trans s2).trans s3).trans s4).trans s5).trans s6).trans s7).of_eq rfl rfl, p7, r07,
    (r7 .x7 (by decide)).trans ((r6 .x7 (by decide)).trans ((r5 .x7 (by decide)).trans t4_7)),
    (m7 _ (by decide)).trans ((m6 _).trans ((m5 _ (by decide)).trans ((m4 _).trans ((m3 _ (by decide)).trans ((m2 _).trans w14))))),
    (m7 _ (by decide)).trans ((m6 _).trans ((m5 _ (by decide)).trans ((m4 _).trans ((m3 _ (by decide)).trans ((m2 _).trans o14))))),
    (m7 _ (by decide)).trans ((m6 _).trans ((m5 _ (by decide)).trans ((m4 _).trans k0))),
    (m7 _ (by decide)).trans ((m6 _).trans k1), k14, fun m hm => ?_⟩
  have h2 := hm _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have h3 := hm _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  simp only at h2 h3
  rw [m7 m (by rintro rfl; simp at h3), m6 m, m5 m (by rintro rfl; simp at h2), m4 m, m3 m (by rintro rfl; simp at h2), m2 m, m1 m hm]

private theorem df_words_psteps {image : Image} {P : Word → Prop} {p : Word} (hc : CodeAt image p CODE_decode_hmsg_fields)
    (hP : ∀ i < 119, P (p + BitVec.ofNat 64 (4 * i))) (s : MachineState) (hpc : s.pc = p + BitVec.ofNat 64 (4 * 101))
    (a : BitVec 256) (hout : HoutAt s a) (hro : MidTabAt s)
    (h5 : s.getReg .x5 = 0x1040#64) (h7 : s.getReg .x7 = 255#64) (h16 : s.getReg .x16 = 0x1470#64) :
    ∃ t, PSteps image P s 99 171 t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧ RegsPreserved [.x6, .x16, .x28, .x29, .x30, .x31] s t ∧
      (∀ j < 6, t.getMem (BitVec.ofNat 64 (0x1510 + 8 * j)) = BitVec.ofNat 64 (midTab.getD (dgF2 a / 255 ^ j % 255) 0)) ∧
      (∀ j < 6, t.getMem (BitVec.ofNat 64 (0x1540 + 8 * j)) = BitVec.ofNat 64 (midTab.getD (dgF3 a / 255 ^ j % 255) 0)) ∧
      MemEqOutside [(0x1510, 0x1570)] s t := by
  obtain ⟨-, f2, f3, -⟩ := dg_fields a
  have l2 := dw_lt a 2
  have l3 := dw_lt a 3
  obtain ⟨t1, s1, v1, p1, r1, m1⟩ := read_block_psteps hc 101 6 rfl (by decide) dfSymB (by decide) rfl
    (hP_sub (k := 101) (m := 6) hP (by decide)) s hpc (by
      simp only [Result.obligsSafe, dfSymB.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, h5]; decide)
  replace r1 : RegsPreserved [.x6, .x16, .x29, .x30, .x31] s t1 := r1 _ rfl
  have e6 : t1.getReg .x6 = BitVec.ofNat 64 (dgF2 a) := by
    have e : t1.getReg .x6 = s.getMem (s.getReg .x5 + 16#64) >>> 2 := v1 _
    rw [e, h5, show s.getMem (0x1040#64 + 16#64) = _ from hout_dw hout 2 (by decide), shr_nat 2 l2, f2]
  have e16a : t1.getReg .x16 = 0x1510#64 := by
    have e : t1.getReg .x16 = s.getReg .x16 + 160#64 := v1 _
    rw [e, h16]; rfl
  have e30 : t1.getReg .x30 = 0x1540#64 := by
    rw [v1 .x30]; simp only [dfSymB.res, RegFile.get, E.eval, BinOp.eval, h16]; decide
  have e31 : t1.getReg .x31 = 0x1570#64 := by
    rw [v1 .x31]; simp only [dfSymB.res, RegFile.get, E.eval, BinOp.eval, h16]; decide
  have e7 : t1.getReg .x7 = 255#64 := (r1 .x7 (by decide)).trans h7
  have e29 : t1.getReg .x29 = 0x1000000#64 := v1 _
  have o1 : MidTabAt t1 := hro.keep fun n _ _ => m1 _
  obtain ⟨t2, s2, p2, r2, e16, w2, m2⟩ := rk_loop_psteps hc hP 0x1540 (by decide) 5 0x1510 _ rfl rfl (by rw [f2]; omega) t1
    (p1.trans (bv_reloc_off p _ _ _ (by simp [dfSymB.res, E.eval]))) o1 e16a e30 e7 e29 e6
  have g5 : t2.getReg .x5 = 0x1040#64 := (r2 .x5 (by decide)).trans ((r1 .x5 (by decide)).trans h5)
  obtain ⟨t3, s3, v3, p3, r3, m3⟩ := read_block_psteps hc 114 4 rfl (by decide) dfSymC (by decide) rfl
    (hP_sub (k := 114) (m := 4) hP (by decide)) t2 p2 (by
      simp only [Result.obligsSafe, dfSymC.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, g5]; decide)
  replace r3 : RegsPreserved [.x6, .x30] t2 t3 := r3 _ rfl
  have f6 : t3.getReg .x6 = BitVec.ofNat 64 (dgF3 a) := by
    have e : t3.getReg .x6 = t2.getMem (t2.getReg .x5 + 24#64) >>> 1 := v3 _
    rw [e, g5, m2 _ (by decide), m1, show s.getMem (0x1040#64 + 24#64) = _ from hout_dw hout 3 (by decide), shr_nat 1 l3, f3]
  have f30 : t3.getReg .x30 = 0x1570#64 := by
    have e : t3.getReg .x30 = t2.getReg .x30 + 48#64 := v3 _
    rw [e, r2 _ (by decide), e30]; rfl
  have q3 : t3.pc = p + BitVec.ofNat 64 (4 * 107) := by
    rw [p3]; simp only [dfSymC.res, E.eval, CmpOp.eval, e16, (r2 .x31 (by decide)).trans e31]
    exact bv_reloc_off p _ _ _ (by decide)
  have o3 : MidTabAt t3 := o1.keep fun n h1 h2 => (m3 _).trans (m2 _ fun r hr => by rw [List.mem_singleton.1 hr, bv_ofNat_toNat_of_lt h2]; right; simp only; omega)
  obtain ⟨t4, s4, p4, r4, f16, w4, m4⟩ := rk_loop_psteps hc hP 0x1570 (by decide) 5 0x1540 _ rfl rfl (by rw [f3]; omega) t3 q3 o3
    ((r3 _ (by decide)).trans e16) f30 ((r3 _ (by decide)).trans ((r2 _ (by decide)).trans e7)) ((r3 _ (by decide)).trans ((r2 _ (by decide)).trans e29)) f6
  have k5 : t4.getReg .x5 = 0x1040#64 := (r4 .x5 (by decide)).trans ((r3 .x5 (by decide)).trans g5)
  obtain ⟨t5, s5, v5, p5, r5, m5⟩ := read_block_psteps hc 114 4 rfl (by decide) dfSymC (by decide) rfl
    (hP_sub (k := 114) (m := 4) hP (by decide)) t4 p4 (by
      simp only [Result.obligsSafe, dfSymC.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, k5]; decide)
  replace r5 : RegsPreserved [.x6, .x30] t4 t5 := r5 _ rfl
  have q5 : t5.pc = p + BitVec.ofNat 64 (4 * 118) := by
    rw [p5]; simp only [dfSymC.res, E.eval, CmpOp.eval, f16, (r4 .x31 (by decide)).trans ((r3 .x31 (by decide)).trans ((r2 .x31 (by decide)).trans e31))]
    exact bv_reloc_off p _ _ _ (by decide)
  have r15 : RegsPreserved [.x6, .x16, .x28, .x29, .x30, .x31] s t5 :=
    (((r1.trans r2 (by decide) (by decide)).trans r3 (fun _ h => h) (by decide)).trans r4 (fun _ h => h) (by decide)).trans r5 (fun _ h => h) (by decide)
  refine ⟨_, (((((s1.trans s2).trans s3).trans s4).trans s5).trans (PSteps.of_ret hc 118 rfl t5 q5 (q5 ▸ hP 118 (by decide)))).of_eq rfl rfl,
    ?_, fun r h => MachineState.getReg_setPC.trans (r15 r h), fun j hj => ?_, fun j hj => (m5 _).trans (w4 j (by omega)), fun m hm => ?_⟩
  · change t5.getReg .x1 &&& ~~~1#64 = _
    rw [r15 _ (by decide)]
  · refine Eq.trans ?_ (w2 j (by omega))
    refine (m5 _).trans ((m4 _ fun r hr => ?_).trans (m3 _))
    rw [List.mem_singleton.1 hr, bv_ofNat_toNat_of_lt (by omega)]; left; simp only; omega
  · have h0 := hm _ (List.mem_singleton_self _)
    simp only at h0
    refine (m5 m).trans (((m4 m fun r hr => ?_).trans (m3 m)).trans ((m2 m fun r hr => ?_).trans (m1 m))) <;>
      (rw [List.mem_singleton.1 hr]; simp only; omega)

private theorem decodeHmsgFields_run_psteps {image : Image} {P : Word → Prop} {p : Word} (hc : CodeAt image p CODE_decode_hmsg_fields)
    (hP : ∀ i < 119, P (p + BitVec.ofNat 64 (4 * i))) (s : MachineState) (hpc : s.pc = p)
    (a : BitVec 256) (gd : Good p60) (carry : Nat) (hout : HoutAt s a) (hro : MidTabAt s) (hgd : dec ok60 a = some (gd, carry))
    (ha2 : s.getReg .x12 = BitVec.ofNat 64 gd.pos.lf3.val) (ha3 : s.getReg .x13 = BitVec.ofNat 64 gd.pos.lf2.val) :
    ∃ t k cyc, k ≤ 500 ∧ cyc ≤ 600 ∧ PSteps image P s k cyc t ∧ Ret s t leafClob digestRange ∧ DigestInMem t gd := by
  obtain rfl : gd = ⟨dgPos a, dgChoice a⟩ := by
    rw [dec] at hgd
    split_ifs at hgd
    exact (Prod.mk.inj (Option.some.inj hgd)).1.symm
  obtain ⟨f1, -, -, fr⟩ := dg_fields a
  have l0 := dw_lt a 0
  have l1 := dw_lt a 1
  have hX : dgRaw a < 2 ^ 81 := by omega
  have hu : (dgPos a).uLog ≤ 6 := by simp only [Pos.uLog, Pos.sh, CodeW.Dig.shallow]; split_ifs <;> omega
  have hU : (dgPos a).U ≤ 512 ∧ 0 < (dgPos a).U := ⟨le_trans (Nat.pow_le_pow_right (by decide) hu) (by decide), by unfold Pos.U; positivity⟩
  have hO := owner_lt (dgPos a).U hU.1 hU.2 (dgChoice a)
  have hO0 : owner (dgPos a).U (dgChoice a) 0 = dw a 0 / 2 ^ 29 % 2 ^ (dgPos a).uLog := by
    have e : dgRaw a / 2 ^ 29 = dw a 0 / 2 ^ 29 + 64 * (dgRaw a / 2 ^ 64 * 2 ^ 29) := by omega
    change dgRaw a / 2 ^ 29 % 64 % 2 ^ (dgPos a).uLog = _
    rw [e, Nat.add_mul_mod_self_left]
    exact Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 hu)
  have hOs : ∀ r < 14, owner (dgPos a).U (dgChoice a) (r + 1) = (owner (dgPos a).U (dgChoice a) r * 2 ^ roundL r + dgRaw a / 2 ^ leafBit r % 2 ^ roundL r) % 512 := fun r hr => by
    rw [owner, dif_pos (by omega), ← leaf_val a (by omega : r < 15), Choice.leaf, dif_pos (by omega)]; rfl
  obtain ⟨t1, k1, c1, hk1, hc1, s1, p1, r1, m1, g5, g31, g14, g15, g16⟩ := dh_lf1_psteps hc hP s hpc a hout
  have hout1 : HoutAt t1 a := fun i hi => (m1 _).trans (hout i hi)
  obtain ⟨t2, s2, p2, r2, m2, H2, e6, e28, e16, e17, e30⟩ := dh_store_psteps hc hP t1 p1 a hout1 g5 g31 g14 g15 g16 ((r1 _ (by decide)).trans ha3) ((r1 _ (by decide)).trans ha2)
  obtain ⟨t3, s3, p3, r3, I3, m3⟩ := leaf_loop_psteps hc hP (dgRaw a) hX _ hO hOs 14 0 rfl t2 p2
    ⟨e16, e6, by rw [e28, hO0], e17, fun _ => e30, fun j hj => absurd hj (by omega), fun j hj => absurd hj (by omega)⟩
  have hro3 : MidTabAt t3 := hro.keep fun n h1 h2 => by
    rw [m3, m2, m1] <;> intro r hr <;> rw [List.mem_singleton.1 hr, bv_ofNat_toNat_of_lt h2] <;> simp only <;> omega
  obtain ⟨t4, s4, p4, r4, h7, w14, o14, k0, k1', k14, m4⟩ := df_mid_psteps hc hP t3 p3 hro3 (dw a 1) (dgF1 a) l1 f1 I3.x16 (by rw [r3 _ (by decide), r2 _ (by decide), g15])
  have M4 : MemEqOutside [(0x10e0, 0x1120), (0x1400, 0x1578)] s t4 := fun m hm => by
    have h1 := hm _ (List.mem_cons_self ..)
    have h2 := hm _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    simp only at h1 h2
    rw [m4 m, m3 m, m2 m, m1 m] <;> intro r hr <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    · rw [hr]; simp only; omega
    · rw [hr]; simp only; omega
    · rcases hr with rfl | rfl | rfl <;> simp only <;> omega
  have hout4 : HoutAt t4 a := fun i hi => (M4 _ (by interval_cases i <;> decide)).trans (hout i hi)
  obtain ⟨t5, s5, p5, r5, w5, w6, m5⟩ := df_words_psteps hc hP t4 p4 a hout4
    (hro.keep fun n h1 h2 => M4 _ fun r hr => by
      rw [bv_ofNat_toNat_of_lt h2]; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> simp only <;> omega)
    (by rw [r4 _ (by decide), r3 _ (by decide), r2 _ (by decide), g5]) h7 ((r4 _ (by decide)).trans I3.x16)
  have r04 : RegsPreserved leafClob s t4 := ((r1.trans r2 (c := leafClob) (by decide) (by decide)).trans r3 (fun _ h => h) (by decide)).trans r4 (fun _ h => h) (by decide)
  have r05 : RegsPreserved leafClob s t5 := r04.trans r5 (fun _ h => h) (by decide)
  have low : ∀ n < 0x1400, t5.getMem (BitVec.ofNat 64 n) = t2.getMem (BitVec.ofNat 64 n) := fun n hn => by
    rw [m5, m4, m3] <;> intro r hr <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hr <;> rw [bv_ofNat_toNat_of_lt (by omega)]
    · rw [hr]; simp only; omega
    · rcases hr with rfl | rfl | rfl <;> simp only <;> omega
    · rw [hr]; simp only; omega
  have mid : ∀ n, 0x1400 ≤ n → n < 0x1510 → n < 0x1470 ∨ 0x1478 ≤ n ∧ n < 0x14f0 → t5.getMem (BitVec.ofNat 64 n) = t3.getMem (BitVec.ofNat 64 n) := fun n h1 h2 h3 => by
    rw [m5, m4] <;> intro r hr <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hr <;> rw [bv_ofNat_toNat_of_lt (by omega)]
    · rcases hr with rfl | rfl | rfl <;> simp only <;> omega
    · rw [hr]; simp only; omega
  have hi : ∀ m : Word, m.toNat < 0x1510 ∨ 0x1570 ≤ m.toNat → t5.getMem m = t4.getMem m := fun m h => m5 m fun r hr => by rw [List.mem_singleton.1 hr]; exact h
  obtain ⟨q0, q1, q14, q2, q3⟩ := wd_val a
  refine ⟨t5, _, _, ?_, ?_, (((s1.trans s2).trans s3).trans s4).trans s5, ⟨by rw [p5, r04 _ (by decide)], r05, fun m hm => ?_⟩, ?_⟩
  · omega
  · omega
  · exact (hi m (by have h := hm (0x1400, 0x1578) (by simp [digestRange]); simp only at h; omega)).trans (M4 m hm)
  refine ⟨(low 0x10e0 (by decide)).trans H2.pos, fun l hl => ?_, ?_, (low 0x1118 (by decide)).trans H2.uLog, fun r hr => ?_, fun r hr => ?_, fun r => ?_⟩
  · rw [low _ (by omega)]; exact H2.leaf l hl
  · exact ((low 0x1110 (by decide)).trans H2.own0).trans (by rw [← hO0]; rfl)
  · rw [leaf_val a hr]
    by_cases h : r = 14
    · subst h
      refine ((hi 0x1470#64 (by decide)).trans w14).trans (I3.x6.trans (congrArg _ ?_))
      rw [show leafBit 14 = 79 from rfl, show roundL 14 = 2 from rfl]; omega
    · rw [mid _ (by omega) (by omega) (by omega)]; exact I3.leaf r (by omega)
  · rw [Good.owner]
    by_cases h : r = 14
    · subst h
      exact ((hi 0x14f0#64 (by decide)).trans o14).trans I3.x28
    · rw [mid _ (by omega) (by omega) (by omega)]; exact I3.own r (by omega)
  · obtain ⟨r, hr⟩ := r
    change t5.getMem (BitVec.ofNat 64 (0x1500 + 8 * r)) = BitVec.ofNat 64 (plainNo r (word p60 a r % roundN r))
    rcases (show r = 0 ∨ r = 1 ∨ (2 ≤ r ∧ r < 8) ∨ (8 ≤ r ∧ r < 14) ∨ r = 14 by omega) with rfl | rfl | ⟨h1, h2⟩ | ⟨h1, h2⟩ | rfl
    · rw [plainNo, if_pos rfl, q0, show roundN 0 = 255 from rfl]; exact (hi 0x1500#64 (by decide)).trans k0
    · rw [plainNo, if_neg (by decide), if_pos rfl, q1, show roundN 1 = 255 from rfl]; exact (hi 0x1508#64 (by decide)).trans k1'
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h1
      rw [plainNo, if_neg (by omega), if_neg (by omega), if_pos (by omega), q2 j (by omega), show roundN (2 + j) = 255 from rfl, ← w5 j (by omega)]; congr 2; omega
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h1
      rw [plainNo, if_neg (by omega), if_neg (by omega), if_pos (by omega), q3 j (by omega), show roundN (8 + j) = 255 from rfl, ← w6 j (by omega)]; congr 2; omega
    · rw [plainNo, if_neg (by decide), if_neg (by decide), if_neg (by decide), q14, show roundN 14 = 255 from rfl]; exact (hi 0x1570#64 (by decide)).trans k14

end DecodeHmsgCold
end ShrincsGolfCandidate.CodeW.Dig.M

namespace ShrincsGolfCandidate.S2769.Machine.SgColdLib

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2795.Machine.FieldRun ShrincsGolfCandidate.S2795.Machine.LeafMathSpecs
open ShrincsGolfCandidate.S2769.Machine ShrincsGolfCandidate.S2769.Machine.VmSafe
open ShrincsGolfCandidate.S2769.Machine.SgVm ShrincsGolfCandidate.S2769.Machine.HybridSafe

set_option maxRecDepth 16000
set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

private theorem dh_cold_all : coldRangeFast SG_PC_decode_hmsg_fields 119 = true := by decide +kernel

theorem decodeHmsgFields_cold (s : MachineState) (hpc : s.pc = SG_PC_decode_hmsg_fields)
    (ans : BitVec 256) (gd : GoodDigest) (carry : Nat) (hout : HoutAt s ans)
    (hmt : CodeW.Dig.M.MidTabAt s) (hgd : decodeHMsg ans = some (gd, carry))
    (ha2 : s.getReg .x12 = BitVec.ofNat 64 gd.pos.lf3.val) (ha3 : s.getReg .x13 = BitVec.ofNat 64 gd.pos.lf2.val) :
    ∃ t k cyc, k ≤ 500 ∧ cyc ≤ 600 ∧ ColdSteps s k cyc t ∧ Ret s t leafClob CodeW.Dig.M.digestRange ∧
      CodeW.Dig.M.DigestInMem t (goodEquiv60 gd) :=
  CodeW.Dig.M.decodeHmsgFields_run_psteps (codeAt_sgGuest_of_sign codeAt_SG_decode_hmsg_fields)
    (coldRangeFast_spec dh_cold_all) s hpc ans (goodEquiv60 gd) carry hout hmt (decodeHMsg_some.1 hgd) ha2 ha3

/-! ### 6. Cold `unrank_cw` (`SG_PC_unrank_cw`, 32 words) -/

section UnrankCwCold

private theorem ucw_plain_psteps {image : Image} {P : Word → Prop} {p : Word} (hc : CodeAt image p CODE_unrank_cw)
    (hP : ∀ i < 32, P (p + BitVec.ofNat 64 (4 * i)))
    {sub : List (BitVec 32)} {res : Result} {fuel : Nat} (idx len : Nat) (hs : (CODE_unrank_cw.drop idx).take len = sub)
    (hlen : idx + len ≤ CODE_unrank_cw.length) (hrun : symRun {} sub 0x1000#64 fuel = some res) (hind : allPcIndep sub = true)
    (hobl : res.st.obl = []) (hmem : res.st.mem = [])
    (s : MachineState) (hpc : s.pc = p + BitVec.ofNat 64 (4 * idx))
    (hcs : symRunConstSafe {} sub 0x1000#64 fuel SymState.init = true := by decide) :
    ∃ t, PSteps image P s res.steps res.cycles t ∧ (∀ r, t.getReg r = (res.st.regs.get r).eval s) ∧
      t.pc = res.pc.eval s + (p + BitVec.ofNat 64 (4 * idx) - 0x1000#64) ∧
      (∀ clob, regFilePreserved clob res.st.regs = true → RegsPreserved clob s t) ∧ ∀ m, t.getMem m = s.getMem m :=
  plain_block_psteps hc idx len hs hlen hrun hind hobl hmem
    (fun j hj => by
      have hl : sub.length ≤ len := by rw [← hs]; simp
      have h32 : CODE_unrank_cw.length = 32 := rfl
      rw [BitVec.add_assoc, bv_ofNat_add, show 4 * idx + 4 * j = 4 * (idx + j) by omega]
      exact hP (idx + j) (by omega))
    s hpc hcs

private theorem lbu_ro_ucw {image : Image} {P : Word → Prop} {p : Word} (hc : CodeAt image p CODE_unrank_cw)
    (hP : ∀ i < 32, P (p + BitVec.ofNat 64 (4 * i)))
    (idx : Nat) {w : BitVec 32} (hw : CODE_unrank_cw[idx]? = some w) {rd rs : Reg} {off : BitVec 12}
    (hdec : decodeInstruction w = some (.base (.LBU rd rs off))) (hrd : rd ≠ .x0) (hidx : idx < 32)
    (s : MachineState) (hpc : s.pc = p + BitVec.ofNat 64 (4 * idx)) (hro : RodataAt s) {a : Nat} (ha : a < 1424)
    (haddr : s.getReg rs + signExtend12 off = BitVec.ofNat 64 (RODATA_LO + a)) :
    ∃ t, PSteps image P s 1 1 t ∧ t.pc = p + BitVec.ofNat 64 (4 * (idx + 1)) ∧ RegsPreserved [rd] s t ∧
      t.getReg rd = BitVec.ofNat 64 (Dig.rob a) ∧ ∀ m, t.getMem m = s.getMem m :=
  lbu_ro_psteps hc idx hw hdec hrd s hpc (hP idx hidx) hro ha haddr

private theorem cw_in_psteps {image : Image} {P : Word → Prop} {p : Word} (hc : CodeAt image p CODE_unrank_cw)
    (hP : ∀ i < 32, P (p + BitVec.ofNat 64 (4 * i))) (q e lim : Nat) (he : e < 256) (hl : lim < 256) :
    ∀ f k d k' d' st, k < 256 → Dig.cwIn q e lim f k d = some (k', d', st) → ∀ s : MachineState, s.pc = p + BitVec.ofNat 64 (4 * 18) → RodataAt s →
      s.getReg .x7 = BitVec.ofNat 64 lim → s.getReg .x28 = BitVec.ofNat 64 (RODATA_LO + (832 + 32 * q)) → s.getReg .x29 = BitVec.ofNat 64 d →
      s.getReg .x14 = BitVec.ofNat 64 e → s.getReg .x11 = BitVec.ofNat 64 k →
      ∃ t, PSteps image P s st st t ∧ t.pc = p + BitVec.ofNat 64 (4 * 25) ∧ RegsPreserved [.x11, .x29, .x30, .x31] s t ∧
        t.getReg .x11 = BitVec.ofNat 64 k' ∧ t.getReg .x29 = BitVec.ofNat 64 d' ∧ ∀ m, t.getMem m = s.getMem m := by
  have hk : RODATA_LO = 0xfffa70 := rfl
  intro f
  induction f with
  | zero => intro k d k' d' st _ h; simp [Dig.cwIn] at h
  | succ f ih =>
    intro k d k' d' st hk256 h s hpc hro h7 h28 h29 h14 h11
    rw [Dig.cwIn] at h
    by_cases hg : d ≤ e ∧ 832 + 32 * q + (e - d) < 1424
    swap
    · rw [if_neg hg] at h; cases h
    rw [if_pos hg] at h
    obtain ⟨t1, s1, v1, p1, r1, m1⟩ := ucw_plain_psteps hc hP 18 2 rfl (by decide) Dig.cwSymG (by decide) rfl rfl s hpc
    replace r1 : RegsPreserved [.x30] s t1 := r1 _ rfl
    have e30 : t1.getReg .x30 = BitVec.ofNat 64 (RODATA_LO + (832 + 32 * q + (e - d))) := by
      rw [v1]; simp only [Dig.cwSymG.res, RegFile.get, E.eval, BinOp.eval, h28, h29, h14]
      rw [bv_ofNat_sub hg.1 (by omega), bv_ofNat_add, Nat.add_assoc]
    replace p1 : t1.pc = p + BitVec.ofNat 64 (4 * 20) := p1.trans (bv_reloc_off p _ _ _ (by simp [Dig.cwSymG.res, E.eval]))
    obtain ⟨t2, s2, p2, r2, e31, m2⟩ := lbu_ro_ucw hc hP 20 rfl (rd := .x31) (rs := .x30) (off := 0#12) rfl (by decide) (by decide) t1 p1
      (fun i hi => (m1 _).trans (hro i hi)) hg.2 ((BitVec.add_zero _).trans e30)
    obtain ⟨t3, s3, v3, p3, r3, m3⟩ := ucw_plain_psteps hc hP 21 1 rfl (by decide) Dig.cwSymH (by decide) rfl rfl t2 p2
    replace r3 : RegsPreserved [] t2 t3 := r3 _ rfl
    have hC := Dig.rob_lt (832 + 32 * q + (e - d))
    generalize Dig.rob (832 + 32 * q + (e - d)) = C at *
    have r13 : RegsPreserved [.x30, .x31] s t3 := (r1.trans r2 (c := [.x30, .x31]) (by decide) (by decide)).trans r3 (fun _ h => h) (by decide)
    have p3' : t3.pc = p + BitVec.ofNat 64 (4 * if k < C then 25 else 22) := by
      rw [p3]
      simp only [Dig.cwSymH.res, E.eval, CmpOp.eval, e31, (r2 .x11 (by decide)).trans ((r1 .x11 (by decide)).trans h11),
        Dig.bv_ult_nat (by omega : k < 2 ^ 64) (by omega : C < 2 ^ 64), decide_eq_true_eq]
      split_ifs <;> exact bv_reloc_off p _ _ _ (by decide)
    have mm : ∀ m, t3.getMem m = s.getMem m := fun m => ((m3 m).trans (m2 m)).trans (m1 m)
    split_ifs at h with hlt hle
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      rw [if_pos hlt] at p3'
      exact ⟨t3, (s1.trans s2).trans s3, p3', r13.mono (by decide), (r13 _ (by decide)).trans h11, (r13 _ (by decide)).trans h29, mm⟩
    · rw [Option.map_eq_some_iff] at h
      obtain ⟨⟨k1, d1, st1⟩, h, hx⟩ := h
      simp only [Prod.mk.injEq] at hx
      obtain ⟨rfl, rfl, rfl⟩ := hx
      rw [if_neg hlt] at p3'
      obtain ⟨t4, s4, v4, p4, r4, m4⟩ := ucw_plain_psteps hc hP 22 3 rfl (by decide) Dig.cwSymI (by decide) rfl rfl t3 p3'
      replace r4 : RegsPreserved [.x11, .x29] t3 t4 := r4 _ rfl
      have e29 : t3.getReg .x29 + 1#64 = BitVec.ofNat 64 (d + 1) := by rw [r13 _ (by decide), h29]; exact bv_ofNat_add _ 1
      have f29 : t4.getReg .x29 = BitVec.ofNat 64 (d + 1) := (v4 _).trans e29
      have f11 : t4.getReg .x11 = BitVec.ofNat 64 (k - C) := by
        rw [v4]; simp only [Dig.cwSymI.res, RegFile.get, E.eval, BinOp.eval]
        rw [r13 _ (by decide), h11, r3 _ (by decide), e31, bv_ofNat_sub (by omega) (by omega)]
      have p4' : t4.pc = p + BitVec.ofNat 64 (4 * 18) := by
        rw [p4]
        simp only [Dig.cwSymI.res, E.eval, BinOp.eval, CmpOp.eval, e29, (r13 .x7 (by decide)).trans h7,
          Dig.bv_ult_nat (by omega : lim < 2 ^ 64) (by omega : d + 1 < 2 ^ 64)]
        rw [decide_eq_false (by omega), Bool.not_false, if_pos rfl]
        exact bv_reloc_off p _ _ _ (by decide)
      obtain ⟨t5, s5, p5, r5, e11, e29', m5⟩ := ih _ _ _ _ _ (by omega) h t4 p4'
        (fun i hi => (m4 _).trans ((mm _).trans (hro i hi)))
        (by rw [r4 _ (by decide), r13 _ (by decide), h7]) (by rw [r4 _ (by decide), r13 _ (by decide), h28]) f29
        (by rw [r4 _ (by decide), r13 _ (by decide), h14]) f11
      exact ⟨t5, ((((s1.trans s2).trans s3).trans s4).trans s5).of_eq (by simp only [Dig.cwSymG.res, Dig.cwSymH.res, Dig.cwSymI.res]; omega)
        (by simp only [Dig.cwSymG.res, Dig.cwSymH.res, Dig.cwSymI.res]; omega),
        p5, (r13.trans r4 (by decide) (by decide)).trans r5 (fun _ h => h) (fun _ h => h), e11, e29',
        fun m => (m5 m).trans ((m4 m).trans (mm m))⟩

private theorem cw_turn_psteps {image : Image} {P : Word → Prop} {p : Word} (hc : CodeAt image p CODE_unrank_cw)
    (hP : ∀ i < 32, P (p + BitVec.ofNat 64 (4 * i))) (r n q i e k k' d st f : Nat) (hr : r < 15) (hn : n < 256) (hq : q < 256) (hi : i < 4) (he : e < 256)
    (hk : k < 256) (hin : Dig.cwIn (q + i) e (min (Dig.rob (712 + 8 * r + i)) e) f k 0 = some (k', d, st)) (hd : d ≤ e)
    (s : MachineState) (hpc : s.pc = p + BitVec.ofNat 64 (4 * 10)) (hro : RodataAt s) (hS : Dig.CwSt s r n q i e k) :
    ∃ t N, N ≤ st + 14 ∧ PSteps image P s N N t ∧ t.pc = p + BitVec.ofNat 64 (4 * if i + 1 < n then 10 else 31) ∧
      RegsPreserved Dig.cwClob s t ∧ Dig.CwSt t r n q (i + 1) (e - d) k' ∧
      t.getMem (BitVec.ofNat 64 (0x1240 + 8 * i)) = BitVec.ofNat 64 d ∧ ∀ m, m ≠ BitVec.ofNat 64 (0x1240 + 8 * i) → t.getMem m = s.getMem m := by
  have hK : RODATA_LO = 0xfffa70 := rfl
  have hMB : MEMORY_BYTES = 2 ^ 24 := rfl
  obtain ⟨t1, s1, v1, p1, r1, m1⟩ := ucw_plain_psteps hc hP 10 1 rfl (by decide) Dig.cwSymC (by decide) rfl rfl s hpc
  replace r1 : RegsPreserved [.x6] s t1 := r1 _ rfl
  replace p1 : t1.pc = p + BitVec.ofNat 64 (4 * 11) := p1.trans (bv_reloc_off p _ _ _ (by simp [Dig.cwSymC.res, E.eval]))
  have e6 : t1.getReg .x6 = BitVec.ofNat 64 (RODATA_LO + (712 + 8 * r + i)) := by
    rw [v1]; simp only [Dig.cwSymC.res, RegFile.get, E.eval, BinOp.eval, hS.x5, hS.x17]
    rw [bv_ofNat_add, Nat.add_assoc]
  obtain ⟨t2, s2, p2, r2, e7, m2⟩ := lbu_ro_ucw hc hP 11 rfl (rd := .x7) (rs := .x6) (off := 0#12) rfl (by decide) (by decide) t1 p1
    (fun i hi => (m1 _).trans (hro i hi)) (by omega) ((BitVec.add_zero _).trans e6)
  obtain ⟨t3, s3, v3, p3, r3, m3⟩ := ucw_plain_psteps hc hP 12 1 rfl (by decide) Dig.cwSymD (by decide) rfl rfl t2 p2
  replace r3 : RegsPreserved [] t2 t3 := r3 _ rfl
  have hC := Dig.rob_lt (712 + 8 * r + i)
  generalize Dig.rob (712 + 8 * r + i) = C at *
  have r13 : RegsPreserved [.x6, .x7] s t3 := (r1.trans r2 (c := [.x6, .x7]) (by decide) (by decide)).trans r3 (fun _ h => h) (by decide)
  have mm : ∀ m, t3.getMem m = s.getMem m := fun m => ((m3 m).trans (m2 m)).trans (m1 m)
  have p3' : t3.pc = p + BitVec.ofNat 64 (4 * if C < e then 14 else 13) := by
    rw [p3]
    simp only [Dig.cwSymD.res, E.eval, CmpOp.eval, e7, (r2 .x14 (by decide)).trans ((r1 .x14 (by decide)).trans hS.x14),
      Dig.bv_ult_nat (by omega : C < 2 ^ 64) (by omega : e < 2 ^ 64), decide_eq_true_eq]
    split_ifs <;> exact bv_reloc_off p _ _ _ (by decide)
  obtain ⟨t4, n4, hn4, s4, p4, r4, e7', m4⟩ : ∃ t4 n4, n4 ≤ 1 ∧ PSteps image P t3 n4 n4 t4 ∧ t4.pc = p + BitVec.ofNat 64 (4 * 14) ∧
      RegsPreserved [.x7] t3 t4 ∧ t4.getReg .x7 = BitVec.ofNat 64 (min C e) ∧ ∀ m, t4.getMem m = t3.getMem m := by
    by_cases h : C < e
    · rw [if_pos h] at p3'
      exact ⟨t3, 0, by omega, PSteps.refl _, p3', fun _ _ => rfl, by rw [min_eq_left h.le, r3 _ (by decide), e7], fun _ => rfl⟩
    · rw [if_neg h] at p3'
      obtain ⟨t4, s4, v4, p4, r4, m4⟩ := ucw_plain_psteps hc hP 13 1 rfl (by decide) Dig.cwSymE (by decide) rfl rfl t3 p3'
      exact ⟨t4, 1, le_rfl, s4, p4.trans (bv_reloc_off p _ _ _ (by simp [Dig.cwSymE.res, E.eval])), r4 _ rfl,
        by rw [v4, min_eq_right (by omega), ← hS.x14, ← r13 .x14 (by decide)]; rfl, m4⟩
  have r14 : RegsPreserved [.x6, .x7] s t4 := r13.trans r4 (fun _ h => h) (by decide)
  obtain ⟨t5, s5, v5, p5, r5, m5⟩ := ucw_plain_psteps hc hP 14 4 rfl (by decide) Dig.cwSymF (by decide) rfl rfl t4 p4
  replace r5 : RegsPreserved [.x28, .x29] t4 t5 := r5 _ rfl
  replace p5 : t5.pc = p + BitVec.ofNat 64 (4 * 18) := p5.trans (bv_reloc_off p _ _ _ (by simp [Dig.cwSymF.res, E.eval]))
  have r15 : RegsPreserved [.x6, .x7, .x28, .x29] s t5 := r14.trans r5 (by decide) (by decide)
  have e28 : t5.getReg .x28 = BitVec.ofNat 64 (RODATA_LO + (832 + 32 * (q + i))) := by
    rw [v5]; simp only [Dig.cwSymF.res, RegFile.get, E.eval, BinOp.eval]
    rw [r14 _ (by decide), r14 _ (by decide), r14 _ (by decide), hS.x15, hS.x16, hS.x17, bv_ofNat_add,
      show (5#64 : Word).toNat % 64 = 5 from rfl, bv_shl_ofNat_eq _ 5 (by decide) (by omega), bv_ofNat_add]
    congr 1; omega
  obtain ⟨t6, s6, p6, r6, f11, f29, m6⟩ := cw_in_psteps hc hP (q + i) e _ he (by omega) f k 0 k' d st hk hin t5 p5
    (fun i hi => (m5 _).trans ((m4 _).trans ((mm _).trans (hro i hi))))
    ((r5 _ (by decide)).trans e7') e28 (v5 _) ((r15 _ (by decide)).trans hS.x14) ((r15 _ (by decide)).trans hS.x11)
  have r16 : RegsPreserved [.x6, .x7, .x11, .x28, .x29, .x30, .x31] s t6 := r15.trans r6 (by decide) (by decide)
  have eA : t6.getReg .x12 + t6.getReg .x17 <<< 3 = BitVec.ofNat 64 (0x1240 + 8 * i) := by
    rw [r16 _ (by decide), r16 _ (by decide), hS.x12, hS.x17, bv_shl_ofNat_eq _ 3 (by decide) (by omega), bv_ofNat_add]; congr 1; omega
  have s7 := symRun_psteps_reloc Dig.cwSymJ (by decide) (CodeAt.sub hc 25 6 (by decide))
    (fun j hj => by
      have hj6 : j < 6 := by change j < ((CODE_unrank_cw.drop 25).take 6).length at hj; simp at hj; omega
      rw [BitVec.add_assoc, bv_ofNat_add, show 4 * 25 + 4 * j = 4 * (25 + j) by omega]
      exact hP (25 + j) (by omega))
    t6 p6 (by
      simp only [Result.obligsSafe, Dig.cwSymJ.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BinOp.eval]
      rw [show (3#64 : Word).toNat % 64 = 3 from rfl, eA]
      simp only [BitVec.add_zero]
      exact safeAv (by omega) (by omega) (Or.inl (by unfold VM_LO; omega)))
  have m7 : ∀ m, (Dig.cwSymJ.res.st.toState t6 (Dig.cwSymJ.res.pc.eval t6 + (p + BitVec.ofNat 64 (4 * 25) - 0x1000#64))).getMem m =
      if m = BitVec.ofNat 64 (0x1240 + 8 * i) then BitVec.ofNat 64 d else t6.getMem m := fun m => by
    rw [← eA, ← f29, SymState.toState_getMem]
    simp only [Dig.cwSymJ.res, memEval, Addr.eval, E.eval, BinOp.eval, BitVec.add_zero]; rfl
  have r7 : RegsPreserved [.x14, .x17, .x30] t6 (Dig.cwSymJ.res.st.toState t6 (Dig.cwSymJ.res.pc.eval t6 + (p + BitVec.ofNat 64 (4 * 25) - 0x1000#64))) := SymState.regsPreserved rfl t6 _
  have e17 : t6.getReg .x17 + 1#64 = BitVec.ofNat 64 (i + 1) := by rw [r16 _ (by decide), hS.x17]; exact bv_ofNat_add _ 1
  have r17 : RegsPreserved Dig.cwClob s (Dig.cwSymJ.res.st.toState t6 (Dig.cwSymJ.res.pc.eval t6 + (p + BitVec.ofNat 64 (4 * 25) - 0x1000#64))) := r16.trans r7 (by decide) (by decide)
  refine ⟨_, _, ?_, ((((((s1.trans s2).trans s3).trans s4).trans s5).trans s6).trans s7), ?_, r17,
    ⟨(r17 _ (by decide)).trans hS.x5, (r7 _ (by decide)).trans f11, (r17 _ (by decide)).trans hS.x12, (r17 _ (by decide)).trans hS.x13, ?_,
      (r17 _ (by decide)).trans hS.x15, (r17 _ (by decide)).trans hS.x16, ?_⟩, ?_, fun m hm => ?_⟩
  · simp only [Dig.cwSymC.res, Dig.cwSymD.res, Dig.cwSymF.res, Dig.cwSymJ.res]; omega
  · simp only [SymState.toState_pc, Dig.cwSymJ.res, E.eval, BinOp.eval, CmpOp.eval, e17, (r16 .x13 (by decide)).trans hS.x13,
      Dig.bv_ult_nat (by omega : i + 1 < 2 ^ 64) (by omega : n < 2 ^ 64), decide_eq_true_eq]
    split_ifs <;> exact bv_reloc_off p _ _ _ (by decide)
  · simp only [SymState.toState_getReg, Dig.cwSymJ.res, RegFile.get, E.eval, BinOp.eval]
    rw [r16 _ (by decide), hS.x14, f29, bv_ofNat_sub hd (by omega)]
  · rw [SymState.toState_getReg]; exact e17
  · rw [m7, if_pos rfl]
  · rw [m7, if_neg hm, m6, m5, m4, mm]

private theorem cw_out_psteps {image : Image} {P : Word → Prop} {p : Word} (hc : CodeAt image p CODE_unrank_cw)
    (hP : ∀ i < 32, P (p + BitVec.ofNat 64 (4 * i))) (r n q : Nat) (hr : r < 15) (hn : n < 256) (hq : q < 256) :
    ∀ f i e k ds st, Dig.cwOut r n q f i e k = some (ds, st) → i < n → ∀ s : MachineState, s.pc = p + BitVec.ofNat 64 (4 * 10) →
      RodataAt s → Dig.CwSt s r n q i e k →
      ∃ t N, N ≤ st ∧ PSteps image P s N N t ∧ t.pc = p + BitVec.ofNat 64 (4 * 31) ∧ RegsPreserved Dig.cwClob s t ∧ n ≤ 4 ∧
        (∀ j, i ≤ j → j < n → t.getMem (BitVec.ofNat 64 (0x1240 + 8 * j)) = BitVec.ofNat 64 (ds.getD (j - i) 0)) ∧
        MemEqOutside [(0x1240 + 8 * i, 0x1260)] s t := by
  have hK : RODATA_LO = 0xfffa70 := rfl
  intro f
  induction f with
  | zero => intro i e k ds st h; simp [Dig.cwOut] at h
  | succ f ih =>
    intro i e k ds st h hin s hpc hro hS
    rw [Dig.cwOut] at h
    by_cases hg : i < 4 ∧ e < 256 ∧ k < 256
    swap
    · rw [if_neg hg] at h; cases h
    rw [if_pos hg] at h
    split at h
    · cases h
    · rename_i k' d st1 h1
      by_cases hd : d ≤ e
      swap
      · rw [if_neg hd] at h; cases h
      rw [if_pos hd] at h
      split_ifs at h with hn1
      · rw [Option.map_eq_some_iff] at h
        obtain ⟨⟨ds2, st2⟩, h, hx⟩ := h
        simp only [Prod.mk.injEq] at hx
        obtain ⟨rfl, rfl⟩ := hx
        obtain ⟨t, N, hN, s1, p1, r1, S1, w1, m1⟩ := cw_turn_psteps hc hP r n q i e k k' d st1 _ hr hn hq hg.1 hg.2.1 hg.2.2 h1 hd s hpc hro hS
        rw [if_pos hn1] at p1
        have hro1 : RodataAt t := fun j hj => (m1 _ (fun e => by have h := congrArg BitVec.toNat e; simp only [BitVec.toNat_ofNat] at h; omega)).trans (hro j hj)
        obtain ⟨u, N2, hN2, s2, p2, r2, n4, w2, m2⟩ := ih (i + 1) _ _ _ _ h hn1 t p1 hro1 S1
        refine ⟨u, N + N2, by omega, s1.trans s2, p2, r1.trans r2 (fun _ h => h) (fun _ h => h), n4, fun j h1 h2 => ?_, fun m hm => ?_⟩
        · by_cases hj : j = i
          · subst hj
            rw [m2, w1, Nat.sub_self]; · rfl
            intro r hr; rw [List.mem_singleton.1 hr, bv_ofNat_toNat_of_lt (by omega)]; left; simp only; omega
          · rw [w2 j (by omega) h2, show j - i = j - (i + 1) + 1 by omega, List.getD_cons_succ]
        · have h0 := hm _ (List.mem_singleton_self _)
          simp only at h0
          rw [m2, m1]
          · rintro rfl; rw [bv_ofNat_toNat_of_lt (by omega)] at h0; omega
          · intro r hr; rw [List.mem_singleton.1 hr]; simp only; omega
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨t, N, hN, s1, p1, r1, S1, w1, m1⟩ := cw_turn_psteps hc hP r n q i e k k' d st1 _ hr hn hq hg.1 hg.2.1 hg.2.2 h1 hd s hpc hro hS
        rw [if_neg hn1] at p1
        refine ⟨t, N, hN, s1, p1, r1, by omega, fun j h1 h2 => ?_, fun m hm => m1 m ?_⟩
        · obtain rfl : j = i := by omega
          rw [w1, Nat.sub_self]; rfl
        · rintro rfl
          have h0 := hm _ (List.mem_singleton_self _)
          rw [bv_ofNat_toNat_of_lt (by omega)] at h0; simp only at h0; omega

private theorem unrankCw_psteps {image : Image} {P : Word → Prop} {p : Word} (hc : CodeAt image p CODE_unrank_cw)
    (hP : ∀ i < 32, P (p + BitVec.ofNat 64 (4 * i))) (s : MachineState) (hpc : s.pc = p) (r k : Nat)
    (hr : r < 15) (hk : k < CodeW.plainN r) (hro : RodataAt s) (ha0 : s.getReg .x10 = BitVec.ofNat 64 r)
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 k) (ha2 : s.getReg .x12 = ADDR_BGS_DIGS) :
    ∃ t n cyc, n ≤ 300 ∧ cyc ≤ 300 ∧ PSteps image P s n cyc t ∧ Ret s t leafClob [(0x1240, 0x1260)] ∧
      FDigs t r (CodeW.plainDigitsOf r k) := by
  have hK : RODATA_LO = 0xfffa70 := rfl
  obtain ⟨hn, st, hst, hrun⟩ := Dig.cwRun_spec r k hr hk
  obtain ⟨t1, s1, v1, p1, r1, m1⟩ := ucw_plain_psteps hc hP 0 4 rfl (by decide) Dig.cwSymA (by decide) rfl rfl s (hpc.trans (BitVec.add_zero p).symm)
  replace r1 : RegsPreserved [.x5, .x6] s t1 := r1 _ rfl
  replace p1 : t1.pc = p + BitVec.ofNat 64 (4 * 4) := p1.trans (bv_reloc_off p _ _ _ (by simp [Dig.cwSymA.res, E.eval]))
  have e5 : t1.getReg .x5 = BitVec.ofNat 64 (RODATA_LO + (712 + 8 * r)) := by
    rw [v1]; simp only [Dig.cwSymA.res, RegFile.get, E.eval, BinOp.eval, ha0]
    rw [show (3#64 : Word).toNat % 64 = 3 from rfl, bv_shl_ofNat_eq _ 3 (by decide) (by omega)]
    have hc : (16776504#64 : Word) = BitVec.ofNat 64 (RODATA_LO + 712) := by rw [hK]
    rw [hc, bv_ofNat_add]; congr 1; omega
  obtain ⟨t2, s2, p2, r2, e13, m2⟩ := lbu_ro_ucw hc hP 4 rfl (rd := .x13) (rs := .x5) (off := 4#12) rfl (by decide) (by decide) t1 p1
    (fun i hi => (m1 _).trans (hro i hi)) (a := 712 + 8 * r + 4) (by omega) (by rw [e5]; exact bv_ofNat_add _ 4)
  have g2 : ∀ m, t2.getMem m = s.getMem m := fun m => (m2 m).trans (m1 m)
  obtain ⟨t3, s3, p3, r3, e14, m3⟩ := lbu_ro_ucw hc hP 5 rfl (rd := .x14) (rs := .x5) (off := 5#12) rfl (by decide) (by decide) t2 p2
    (fun i hi => (g2 _).trans (hro i hi)) (a := 712 + 8 * r + 5) (by omega) (by rw [r2 _ (by decide), e5]; exact bv_ofNat_add _ 5)
  have g3 : ∀ m, t3.getMem m = s.getMem m := fun m => (m3 m).trans (g2 m)
  obtain ⟨t4, s4, p4, r4, e15, m4⟩ := lbu_ro_ucw hc hP 6 rfl (rd := .x15) (rs := .x5) (off := 6#12) rfl (by decide) (by decide) t3 p3
    (fun i hi => (g3 _).trans (hro i hi)) (a := 712 + 8 * r + 6) (by omega) (by rw [r3 _ (by decide), r2 _ (by decide), e5]; exact bv_ofNat_add _ 6)
  have g4 : ∀ m, t4.getMem m = s.getMem m := fun m => (m4 m).trans (g3 m)
  obtain ⟨t5, s5, v5, p5, r5, m5⟩ := ucw_plain_psteps hc hP 7 3 rfl (by decide) Dig.cwSymB (by decide) rfl rfl t4 p4
  replace r5 : RegsPreserved [.x16, .x17] t4 t5 := r5 _ rfl
  replace p5 : t5.pc = p + BitVec.ofNat 64 (4 * 10) := p5.trans (bv_reloc_off p _ _ _ (by simp [Dig.cwSymB.res, E.eval]))
  have r04 : RegsPreserved [.x5, .x6, .x13, .x14, .x15, .x16, .x17] s t5 :=
    (((r1.trans r2 (c := [.x5, .x6, .x13, .x14, .x15, .x16, .x17]) (by decide) (by decide)).trans r3 (fun _ h => h) (by decide)).trans r4 (fun _ h => h) (by decide)).trans r5
      (fun _ h => h) (by decide)
  have hS : Dig.CwSt t5 r (Dig.rob (712 + 8 * r + 4)) (Dig.rob (712 + 8 * r + 6)) 0 (Dig.rob (712 + 8 * r + 5)) k :=
    ⟨by rw [r5 _ (by decide), r4 _ (by decide), r3 _ (by decide), r2 _ (by decide), e5], (r04 _ (by decide)).trans ha1, (r04 _ (by decide)).trans ha2,
      by rw [r5 _ (by decide), r4 _ (by decide), r3 _ (by decide), e13], by rw [r5 _ (by decide), r4 _ (by decide), e14], by rw [r5 _ (by decide), e15], v5 _, v5 _⟩
  have hpos : 0 < (S2795.caps r).length := by unfold S2795.caps; split_ifs <;> simp
  obtain ⟨t6, N, hN, s6, p6, r6, hn4, w6, m6⟩ := cw_out_psteps hc hP r _ _ hr (Dig.rob_lt _) (Dig.rob_lt _) 4 0 _ k _ st hrun (by omega) t5 p5
    (fun i hi => (m5 _).trans ((g4 _).trans (hro i hi))) hS
  have s7 := PSteps.of_ret (P := P) hc 31 rfl t6 p6 (p6 ▸ hP 31 (by decide))
  have r07 : RegsPreserved leafClob s t6 := r04.trans r6 (by decide) (by decide)
  refine ⟨_, _, _, ?_, ?_, (((((s1.trans s2).trans s3).trans s4).trans s5).trans s6).trans s7,
    ⟨?_, fun r hr => MachineState.getReg_setPC.trans (r07 r hr), fun m hm => ?_⟩, fun d hd => ?_⟩
  · simp only [Dig.cwSymA.res, Dig.cwSymB.res]; omega
  · simp only [Dig.cwSymA.res, Dig.cwSymB.res]; omega
  · change t6.getReg .x1 &&& ~~~1#64 = _
    rw [r07 _ (by decide)]
  · exact (m6 m hm).trans ((m5 m).trans (g4 m))
  · have h := w6 d (by omega) (by omega)
    rw [← bv_ofNat_add, Nat.sub_zero] at h
    exact h

private theorem ucw_cold_all : coldRangeFast SG_PC_unrank_cw 32 = true := by decide +kernel

theorem unrankCw_cold (s : MachineState) (hpc : s.pc = SG_PC_unrank_cw) (r k : Nat)
    (hr : r < 15) (hk : k < CodeW.plainN r) (hro : RodataAt s) (ha0 : s.getReg .x10 = BitVec.ofNat 64 r)
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 k) (ha2 : s.getReg .x12 = ADDR_BGS_DIGS) :
    ∃ t n cyc, n ≤ 300 ∧ cyc ≤ 300 ∧ ColdSteps s n cyc t ∧ Ret s t leafClob [(0x1240, 0x1260)] ∧
      FDigs t r (CodeW.plainDigitsOf r k) :=
  unrankCw_psteps (codeAt_sgGuest_of_sign codeAt_SG_unrank_cw) (coldRangeFast_spec ucw_cold_all) s hpc r k hr hk hro ha0 ha1 ha2

end UnrankCwCold

/-! ### 7. Cold `build_dp0_only` (`SG_PC_build_dp0_only`, 47 words) -/

section BuildDpCold
open ShrincsGolfCandidate.S2795.WotsCode ShrincsGolfCandidate.S2769.Machine.WDp

section
variable {image : Image} {Pc : Word → Prop} {b : Word} (hc : CodeAt image b CODE_build_dp0_only)
  (hPc : ∀ i < CODE_build_dp0_only.length, Pc (b + BitVec.ofNat 64 (4 * i))) (s : MachineState)
include hc hPc

private theorem dp_elem0 (hpc : s.pc = b + BitVec.ofNat 64 (4 * 19)) {P Q R : Nat}
    (h28 : s.getReg .x28 = BitVec.ofNat 64 P) (h30 : s.getReg .x30 = BitVec.ofNat 64 Q) (h10 : s.getReg .x10 = BitVec.ofNat 64 R)
    (hP : P % 8 = 0 ∧ P + 32 ≤ VM_LO) (hQ : Q % 8 = 0 ∧ Q + 32 ≤ VM_LO) (hR : R % 8 = 0 ∧ R + 32 ≤ VM_LO) :
    let v := s.getReg .x7 + s.getMem (BitVec.ofNat 64 (P + 0)) - s.getMem (BitVec.ofNat 64 (Q + 0))
    ∃ t, PSteps image Pc s 5 5 t ∧ t.pc = b + BitVec.ofNat 64 (4 * 24) ∧ t.getReg .x7 = v ∧ RegsPreserved [.x5, .x6, .x7] s t ∧
      ∀ a, t.getMem a = if a = BitVec.ofNat 64 (R + 0) then v else s.getMem a := by
  intro v
  have e1 : s.getReg .x28 + 0#64 = BitVec.ofNat 64 (P + 0) := by rw [h28]; exact ofNat_add P 0
  have e2 : s.getReg .x30 + 0#64 = BitVec.ofNat 64 (Q + 0) := by rw [h30]; exact ofNat_add Q 0
  have e3 : s.getReg .x10 + 0#64 = BitVec.ofNat 64 (R + 0) := by rw [h10]; exact ofNat_add R 0
  have f1 : s.getReg .x28 = BitVec.ofNat 64 (P + 0) := h28
  have f2 : s.getReg .x30 = BitVec.ofNat 64 (Q + 0) := h30
  have h := symRun_psteps_reloc dp0s (by decide) (CodeAt.sub hc 19 5 (by decide)) (hP_sub (k := 19) (m := 5) hPc (by decide)) s hpc (by
    simp only [Result.obligsSafe, dp0s.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, e1, e2, e3]
    unfold VM_LO at hP hQ hR
    exact ⟨safeAccessValid_of_align8 (by omega) (by unfold MEMORY_BYTES; omega) (Or.inl (by unfold VM_LO; omega)),
           safeAccessValid_of_align8 (by omega) (by unfold MEMORY_BYTES; omega) (Or.inl (by unfold VM_LO; omega)),
           safeAccessValid_of_align8 (by omega) (by unfold MEMORY_BYTES; omega) (Or.inl (by unfold VM_LO; omega))⟩)
  refine ⟨_, h, bv_reloc_off b _ _ _ (by simp [dp0s.res, E.eval]), ?_, SymState.regsPreserved rfl s _, fun a => ?_⟩
  · simp only [SymState.toState_getReg, dp0s.res, RegFile.get, E.eval, BinOp.eval, f1, f2]; rfl
  · simp only [SymState.toState_getMem, dp0s.res, memEval, Addr.eval, E.eval, BinOp.eval, f1, f2, e3]; rfl

private theorem dp_elem1 (hpc : s.pc = b + BitVec.ofNat 64 (4 * 24)) {P Q R : Nat}
    (h28 : s.getReg .x28 = BitVec.ofNat 64 P) (h30 : s.getReg .x30 = BitVec.ofNat 64 Q) (h10 : s.getReg .x10 = BitVec.ofNat 64 R)
    (hP : P % 8 = 0 ∧ P + 32 ≤ VM_LO) (hQ : Q % 8 = 0 ∧ Q + 32 ≤ VM_LO) (hR : R % 8 = 0 ∧ R + 32 ≤ VM_LO) :
    let v := s.getReg .x7 + s.getMem (BitVec.ofNat 64 (P + 8)) - s.getMem (BitVec.ofNat 64 (Q + 8))
    ∃ t, PSteps image Pc s 5 5 t ∧ t.pc = b + BitVec.ofNat 64 (4 * 29) ∧ t.getReg .x7 = v ∧ RegsPreserved [.x5, .x6, .x7] s t ∧
      ∀ a, t.getMem a = if a = BitVec.ofNat 64 (R + 8) then v else s.getMem a := by
  intro v
  have e1 : s.getReg .x28 + 8#64 = BitVec.ofNat 64 (P + 8) := by rw [h28]; exact ofNat_add P 8
  have e2 : s.getReg .x30 + 8#64 = BitVec.ofNat 64 (Q + 8) := by rw [h30]; exact ofNat_add Q 8
  have e3 : s.getReg .x10 + 8#64 = BitVec.ofNat 64 (R + 8) := by rw [h10]; exact ofNat_add R 8
  have h := symRun_psteps_reloc dp1s (by decide) (CodeAt.sub hc 24 5 (by decide)) (hP_sub (k := 24) (m := 5) hPc (by decide)) s hpc (by
    simp only [Result.obligsSafe, dp1s.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, e1, e2, e3]
    unfold VM_LO at hP hQ hR
    exact ⟨safeAccessValid_of_align8 (by omega) (by unfold MEMORY_BYTES; omega) (Or.inl (by unfold VM_LO; omega)),
           safeAccessValid_of_align8 (by omega) (by unfold MEMORY_BYTES; omega) (Or.inl (by unfold VM_LO; omega)),
           safeAccessValid_of_align8 (by omega) (by unfold MEMORY_BYTES; omega) (Or.inl (by unfold VM_LO; omega))⟩)
  refine ⟨_, h, bv_reloc_off b _ _ _ (by simp [dp1s.res, E.eval]), ?_, SymState.regsPreserved rfl s _, fun a => ?_⟩
  · simp only [SymState.toState_getReg, dp1s.res, RegFile.get, E.eval, BinOp.eval, e1, e2]; rfl
  · simp only [SymState.toState_getMem, dp1s.res, memEval, Addr.eval, E.eval, BinOp.eval, e1, e2, e3]; rfl

private theorem dp_elem2 (hpc : s.pc = b + BitVec.ofNat 64 (4 * 29)) {P Q R : Nat}
    (h28 : s.getReg .x28 = BitVec.ofNat 64 P) (h30 : s.getReg .x30 = BitVec.ofNat 64 Q) (h10 : s.getReg .x10 = BitVec.ofNat 64 R)
    (hP : P % 8 = 0 ∧ P + 32 ≤ VM_LO) (hQ : Q % 8 = 0 ∧ Q + 32 ≤ VM_LO) (hR : R % 8 = 0 ∧ R + 32 ≤ VM_LO) :
    let v := s.getReg .x7 + s.getMem (BitVec.ofNat 64 (P + 16)) - s.getMem (BitVec.ofNat 64 (Q + 16))
    ∃ t, PSteps image Pc s 5 5 t ∧ t.pc = b + BitVec.ofNat 64 (4 * 34) ∧ t.getReg .x7 = v ∧ RegsPreserved [.x5, .x6, .x7] s t ∧
      ∀ a, t.getMem a = if a = BitVec.ofNat 64 (R + 16) then v else s.getMem a := by
  intro v
  have e1 : s.getReg .x28 + 16#64 = BitVec.ofNat 64 (P + 16) := by rw [h28]; exact ofNat_add P 16
  have e2 : s.getReg .x30 + 16#64 = BitVec.ofNat 64 (Q + 16) := by rw [h30]; exact ofNat_add Q 16
  have e3 : s.getReg .x10 + 16#64 = BitVec.ofNat 64 (R + 16) := by rw [h10]; exact ofNat_add R 16
  have h := symRun_psteps_reloc dp2s (by decide) (CodeAt.sub hc 29 5 (by decide)) (hP_sub (k := 29) (m := 5) hPc (by decide)) s hpc (by
    simp only [Result.obligsSafe, dp2s.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, e1, e2, e3]
    unfold VM_LO at hP hQ hR
    exact ⟨safeAccessValid_of_align8 (by omega) (by unfold MEMORY_BYTES; omega) (Or.inl (by unfold VM_LO; omega)),
           safeAccessValid_of_align8 (by omega) (by unfold MEMORY_BYTES; omega) (Or.inl (by unfold VM_LO; omega)),
           safeAccessValid_of_align8 (by omega) (by unfold MEMORY_BYTES; omega) (Or.inl (by unfold VM_LO; omega))⟩)
  refine ⟨_, h, bv_reloc_off b _ _ _ (by simp [dp2s.res, E.eval]), ?_, SymState.regsPreserved rfl s _, fun a => ?_⟩
  · simp only [SymState.toState_getReg, dp2s.res, RegFile.get, E.eval, BinOp.eval, e1, e2]; rfl
  · simp only [SymState.toState_getMem, dp2s.res, memEval, Addr.eval, E.eval, BinOp.eval, e1, e2, e3]; rfl

private theorem dp_elem3 (hpc : s.pc = b + BitVec.ofNat 64 (4 * 34)) {P Q R : Nat}
    (h28 : s.getReg .x28 = BitVec.ofNat 64 P) (h30 : s.getReg .x30 = BitVec.ofNat 64 Q) (h10 : s.getReg .x10 = BitVec.ofNat 64 R)
    (hP : P % 8 = 0 ∧ P + 32 ≤ VM_LO) (hQ : Q % 8 = 0 ∧ Q + 32 ≤ VM_LO) (hR : R % 8 = 0 ∧ R + 32 ≤ VM_LO) :
    let v := s.getReg .x7 + s.getMem (BitVec.ofNat 64 (P + 24)) - s.getMem (BitVec.ofNat 64 (Q + 24))
    ∃ t, PSteps image Pc s 5 5 t ∧ t.pc = b + BitVec.ofNat 64 (4 * 39) ∧ t.getReg .x7 = v ∧ RegsPreserved [.x5, .x6, .x7] s t ∧
      ∀ a, t.getMem a = if a = BitVec.ofNat 64 (R + 24) then v else s.getMem a := by
  intro v
  have e1 : s.getReg .x28 + 24#64 = BitVec.ofNat 64 (P + 24) := by rw [h28]; exact ofNat_add P 24
  have e2 : s.getReg .x30 + 24#64 = BitVec.ofNat 64 (Q + 24) := by rw [h30]; exact ofNat_add Q 24
  have e3 : s.getReg .x10 + 24#64 = BitVec.ofNat 64 (R + 24) := by rw [h10]; exact ofNat_add R 24
  have h := symRun_psteps_reloc dp3s (by decide) (CodeAt.sub hc 34 5 (by decide)) (hP_sub (k := 34) (m := 5) hPc (by decide)) s hpc (by
    simp only [Result.obligsSafe, dp3s.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, e1, e2, e3]
    unfold VM_LO at hP hQ hR
    exact ⟨safeAccessValid_of_align8 (by omega) (by unfold MEMORY_BYTES; omega) (Or.inl (by unfold VM_LO; omega)),
           safeAccessValid_of_align8 (by omega) (by unfold MEMORY_BYTES; omega) (Or.inl (by unfold VM_LO; omega)),
           safeAccessValid_of_align8 (by omega) (by unfold MEMORY_BYTES; omega) (Or.inl (by unfold VM_LO; omega))⟩)
  refine ⟨_, h, bv_reloc_off b _ _ _ (by simp [dp3s.res, E.eval]), ?_, SymState.regsPreserved rfl s _, fun a => ?_⟩
  · simp only [SymState.toState_getReg, dp3s.res, RegFile.get, E.eval, BinOp.eval, e1, e2]; rfl
  · simp only [SymState.toState_getMem, dp3s.res, memEval, Addr.eval, E.eval, BinOp.eval, e1, e2, e3]; rfl

private theorem dpI_psteps (hpc : s.pc = b) {tbl w : Nat} (h8 : tbl % 8 = 0) (ht : tbl ≤ 0x28000) (hw0 : 0 < w) (hw : w ≤ 54)
    (h10 : s.getReg .x10 = BitVec.ofNat 64 tbl) (h12 : s.getReg .x12 = BitVec.ofNat 64 w) :
    ∃ t, PSteps image Pc s 6 6 t ∧ t.pc = b + BitVec.ofNat 64 (4 * 6) ∧ t.getReg .x14 = BitVec.ofNat 64 (w - 1) ∧
      t.getReg .x15 = BitVec.ofNat 64 (8 * w) ∧ t.getReg .x16 = BitVec.ofNat 64 1 ∧ t.getReg .x17 = BitVec.ofNat 64 (cell tbl 0 64) ∧
      RegsPreserved leafClob s t ∧ t.getReg .x11 = s.getReg .x11 ∧ t.getReg .x13 = s.getReg .x13 ∧
      ∀ a, t.getMem a = if a = BitVec.ofNat 64 (cell tbl 0 64) then 1#64 else s.getMem a := by
  have e : s.getReg .x10 + 512#64 = BitVec.ofNat 64 (cell tbl 0 64) := by rw [h10]; exact ofNat_add tbl 512
  have h := symRun_psteps_reloc dpIs (by decide)
    (by have h := CodeAt.sub hc 0 6 (by decide); rwa [show b + BitVec.ofNat 64 (4 * 0) = b from BitVec.add_zero b] at h)
    (fun i hi => hPc i (by change i < (CODE_build_dp0_only.take 6).length at hi; simp at hi; omega)) s hpc (by
      simp only [Result.obligsSafe, dpIs.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, e]
      exact safeAccessValid_of_align8 (by unfold cell; omega) (by unfold cell MEMORY_BYTES; omega) (Or.inl (by unfold cell VM_LO; omega)))
  refine ⟨_, h, bv_reloc_eq b _ _ rfl, ?_, ?_, rfl, e, SymState.regsPreserved rfl s _, rfl, rfl, fun a => ?_⟩
  · refine (sub_imm _ 1#64 18446744073709551615#64 (by decide)).trans ?_
    change s.getReg .x12 - 1#64 = _
    rw [h12]; exact bv_ofNat_sub hw0 (by omega)
  · simp only [SymState.toState_getReg, dpIs.res, RegFile.get, E.eval, BinOp.eval, h12]
    exact (bv_shl_ofNat_eq w 3 (by decide) (by omega)).trans (congrArg (BitVec.ofNat 64) (by omega))
  · simp only [SymState.toState_getMem, dpIs.res, memEval, Addr.eval, E.eval, e]

private theorem dpHead_psteps (hpc : s.pc = b + BitVec.ofNat 64 (4 * 6)) {tbl w V k : Nat}
    (ht : tbl ≤ 0x28000) (hw : w ≤ 54) (hV : V ≤ 445) (hk : k ≤ 10)
    (h13 : s.getReg .x13 = BitVec.ofNat 64 V) (h14 : s.getReg .x14 = BitVec.ofNat 64 (w - 1))
    (h15 : s.getReg .x15 = BitVec.ofNat 64 (8 * w)) (h16 : s.getReg .x16 = BitVec.ofNat 64 (k + 1))
    (h17 : s.getReg .x17 = BitVec.ofNat 64 (cell tbl k 64)) :
    ∃ t n c, n ≤ 13 ∧ c ≤ 16 ∧ PSteps image Pc s n c t ∧ t.pc = b + BitVec.ofNat 64 (4 * 19) ∧
      t.getReg .x28 = BitVec.ofNat 64 (cell tbl k 64) ∧ t.getReg .x30 = BitVec.ofNat 64 (cell tbl k (64 - w)) ∧
      t.getReg .x10 = BitVec.ofNat 64 (cell tbl (k + 1) 64) ∧ t.getReg .x7 = BitVec.ofNat 64 0 ∧
      t.getReg .x29 = BitVec.ofNat 64 (cell tbl (k + 1) 64) ∧ t.getReg .x31 = BitVec.ofNat 64 (cell tbl k (64 + rowN w V k)) ∧
      RegsPreserved [.x5, .x7, .x10, .x28, .x29, .x30, .x31] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have hp : (k + 1) * (w - 1) ≤ 11 * 53 := Nat.mul_le_mul (by omega) (by omega)
  have h1 := symRun_psteps_reloc dpAs (by decide) (CodeAt.sub hc 6 4 (by decide)) (hP_sub (k := 6) (m := 4) hPc (by decide)) s hpc
    (by simp [Result.obligsSafe, dpAs.res, Oblig.allSafe])
  have p1 : (dpAs.res.st.toState s (dpAs.res.pc.eval s + (b + BitVec.ofNat 64 (4 * 6) - 0x1000#64))).pc =
      if (s.getReg .x16 * s.getReg .x14).ult (s.getReg .x13) = true then b + BitVec.ofNat 64 (4 * 11) else b + BitVec.ofNat 64 (4 * 10) :=
    br_pc (x := 4116#64) (y := 4112#64) rfl (by decide) (by decide)
  have a5 : (dpAs.res.st.toState s (dpAs.res.pc.eval s + (b + BitVec.ofNat 64 (4 * 6) - 0x1000#64))).getReg .x5 = s.getReg .x16 * s.getReg .x14 := rfl
  have a29 : (dpAs.res.st.toState s (dpAs.res.pc.eval s + (b + BitVec.ofNat 64 (4 * 6) - 0x1000#64))).getReg .x29 = s.getReg .x17 + 8192#64 := rfl
  have r1 : RegsPreserved [.x5, .x29, .x30] s _ := SymState.regsPreserved (st := dpAs.res.st) rfl s (dpAs.res.pc.eval s + (b + BitVec.ofNat 64 (4 * 6) - 0x1000#64))
  have m1 := SymState.memEq_of_nil (st := dpAs.res.st) rfl s (dpAs.res.pc.eval s + (b + BitVec.ofNat 64 (4 * 6) - 0x1000#64))
  have hst : dpAs.res.steps = 4 ∧ dpAs.res.cycles = 7 := ⟨rfl, rfl⟩
  rw [hst.1, hst.2] at h1
  generalize dpAs.res.st.toState s (dpAs.res.pc.eval s + (b + BitVec.ofNat 64 (4 * 6) - 0x1000#64)) = t at *
  rw [h16, h14, bv_ofNat_mul] at a5 p1
  rw [h13, ofNat_ult (by omega) (by omega)] at p1
  simp only [decide_eq_true_eq] at p1
  have mid : ∃ u n, n ≤ 1 ∧ PSteps image Pc t n n u ∧ u.pc = b + BitVec.ofNat 64 (4 * 11) ∧ u.getReg .x5 = BitVec.ofNat 64 (min ((k + 1) * (w - 1)) V) ∧
      RegsPreserved [.x5] t u ∧ ∀ a, u.getMem a = t.getMem a := by
    by_cases hlt : (k + 1) * (w - 1) < V
    · rw [if_pos hlt] at p1
      exact ⟨t, 0, by omega, PSteps.refl t, p1, by rw [a5, min_eq_left hlt.le], RegsPreserved.refl _ _, fun _ => rfl⟩
    · rw [if_neg hlt] at p1
      have h2 := symRun_psteps_reloc dpBs (by decide) (CodeAt.sub hc 10 1 (by decide)) (hP_sub (k := 10) (m := 1) hPc (by decide)) t p1
        (by simp [Result.obligsSafe, dpBs.res, Oblig.allSafe])
      refine ⟨_, 1, le_rfl, h2, bv_reloc_off b _ _ _ (by simp [dpBs.res, E.eval]), ?_, SymState.regsPreserved rfl t _, SymState.memEq_of_nil rfl t _⟩
      change t.getReg .x13 = _
      rw [r1 .x13 (by decide), h13, min_eq_right (by omega)]
  obtain ⟨u, n, hn, s2, p2, b5, r2, m2⟩ := mid
  have u17 : u.getReg .x17 = BitVec.ofNat 64 (cell tbl k 64) := by rw [r2 .x17 (by decide), r1 .x17 (by decide), h17]
  have u15 : u.getReg .x15 = BitVec.ofNat 64 (8 * w) := by rw [r2 .x15 (by decide), r1 .x15 (by decide), h15]
  have u29 : u.getReg .x29 = BitVec.ofNat 64 (cell tbl (k + 1) 64) := by
    rw [r2 .x29 (by decide), a29, h17]; exact (ofNat_add _ 8192).trans (congrArg (BitVec.ofNat 64) (by unfold cell; omega))
  have h3 := symRun_psteps_reloc dpCs (by decide) (CodeAt.sub hc 11 8 (by decide)) (hP_sub (k := 11) (m := 8) hPc (by decide)) u p2
    (by simp [Result.obligsSafe, dpCs.res, Oblig.allSafe])
  refine ⟨_, _, _, ?_, ?_, (h1.trans s2).trans h3, bv_reloc_off b _ _ _ (by simp [dpCs.res, E.eval]), u17, ?_, u29, rfl, u29, ?_,
    (r1.trans r2 (c := [.x5, .x7, .x10, .x28, .x29, .x30, .x31]) (by decide) (by decide)).trans
      (SymState.regsPreserved (clob := [.x5, .x7, .x10, .x28, .x29, .x30, .x31]) rfl u _) (fun _ h => h) (fun _ h => h),
    fun a => (SymState.memEq_of_nil rfl u _ a).trans ((m2 a).trans (m1 a))⟩
  · change 4 + n + 8 ≤ 13; omega
  · change 7 + n + 8 ≤ 16; omega
  · simp only [SymState.toState_getReg, dpCs.res, RegFile.get, E.eval, BinOp.eval, u17, u15]
    rw [bv_ofNat_sub (by unfold cell; omega) (by unfold cell; omega)]
    exact congrArg (BitVec.ofNat 64) (by unfold cell; omega)
  · simp only [SymState.toState_getReg, dpCs.res, RegFile.get, E.eval, BinOp.eval, u17, b5]
    refine (congrArg (BitVec.ofNat 64 (cell tbl k 64) + ·) (mask4 _ (by omega))).trans ?_
    rw [ofNat_add]
    exact congrArg (BitVec.ofNat 64) (by unfold cell rowN; omega)

private theorem dpS_psteps (hpc : s.pc = b + BitVec.ofNat 64 (4 * 39)) :
    ∃ t, PSteps image Pc s 4 4 t ∧
      t.pc = (if (s.getReg .x28 + 32#64).ult (s.getReg .x31) = true then b + BitVec.ofNat 64 (4 * 19) else b + BitVec.ofNat 64 (4 * 43)) ∧
      t.getReg .x10 = s.getReg .x10 + 32#64 ∧ t.getReg .x28 = s.getReg .x28 + 32#64 ∧ t.getReg .x30 = s.getReg .x30 + 32#64 ∧
      RegsPreserved [.x10, .x28, .x30] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have h := symRun_psteps_reloc dpSs (by decide) (CodeAt.sub hc 39 4 (by decide)) (hP_sub (k := 39) (m := 4) hPc (by decide)) s hpc
    (by simp [Result.obligsSafe, dpSs.res, Oblig.allSafe])
  exact ⟨_, h, br_pc (x := 4016#64) (y := 4112#64) rfl (by decide) (by decide), rfl, rfl, rfl,
    SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩

private theorem dpK_psteps (hpc : s.pc = b + BitVec.ofNat 64 (4 * 43)) :
    ∃ t, PSteps image Pc s 3 3 t ∧
      t.pc = (if (!(s.getReg .x11).ult (s.getReg .x16 + 1#64)) = true then b + BitVec.ofNat 64 (4 * 6) else b + BitVec.ofNat 64 (4 * 46)) ∧
      t.getReg .x17 = s.getReg .x29 ∧ t.getReg .x16 = s.getReg .x16 + 1#64 ∧ RegsPreserved [.x16, .x17] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have h := symRun_psteps_reloc dpKs (by decide) (CodeAt.sub hc 43 3 (by decide)) (hP_sub (k := 43) (m := 3) hPc (by decide)) s hpc
    (by simp [Result.obligsSafe, dpKs.res, Oblig.allSafe])
  exact ⟨_, h, br_pc (x := 3948#64) (y := 4108#64) rfl (by decide) (by decide), rfl, rfl,
    SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
end

section
variable {image : Image} {Pc : Word → Prop} {b : Word} (hc : CodeAt image b CODE_build_dp0_only)
  (hPc : ∀ i < CODE_build_dp0_only.length, Pc (b + BitVec.ofNat 64 (4 * i)))
  {tbl w N k : Nat} (h8 : tbl % 8 = 0) (ht : tbl ≤ 0x28000) (hw0 : 0 < w) (hw : w ≤ 54)
  (hN : N ≤ 448) (hk : k ≤ 10)
include hc hPc h8 ht hw0 hw hN hk

private theorem dp_quad_psteps {M : Nat} (hMN : M ≤ N) (n : Nat) (hn : n + 4 ≤ M) (s : MachineState) (hpc : s.pc = b + BitVec.ofNat 64 (4 * 19))
    (hf : Filled tbl w N k n s) (h7 : s.getReg .x7 = BitVec.ofNat 64 (run w k n)) (h28 : s.getReg .x28 = BitVec.ofNat 64 (cell tbl k (64 + n)))
    (h30 : s.getReg .x30 = BitVec.ofNat 64 (cell tbl k (64 + n - w))) (h10 : s.getReg .x10 = BitVec.ofNat 64 (cell tbl (k + 1) (64 + n)))
    (h31 : s.getReg .x31 = BitVec.ofNat 64 (cell tbl k (64 + M))) :
    ∃ t, PSteps image Pc s 24 24 t ∧ t.pc = (if n + 4 < M then b + BitVec.ofNat 64 (4 * 19) else b + BitVec.ofNat 64 (4 * 43)) ∧
      Filled tbl w N k (n + 4) t ∧ t.getReg .x7 = BitVec.ofNat 64 (run w k (n + 4)) ∧
      t.getReg .x28 = BitVec.ofNat 64 (cell tbl k (64 + (n + 4))) ∧ t.getReg .x30 = BitVec.ofNat 64 (cell tbl k (64 + (n + 4) - w)) ∧
      t.getReg .x10 = BitVec.ofNat 64 (cell tbl (k + 1) (64 + (n + 4))) ∧ RegsPreserved sumClob s t ∧
      MemEqOutside [(tbl, tbl + 0x18000)] s t := by
  have bP : cell tbl k (64 + n) % 8 = 0 ∧ cell tbl k (64 + n) + 32 ≤ VM_LO := by unfold cell VM_LO; omega
  have bQ : cell tbl k (64 + n - w) % 8 = 0 ∧ cell tbl k (64 + n - w) + 32 ≤ VM_LO := by unfold cell VM_LO; omega
  have bR : cell tbl (k + 1) (64 + n) % 8 = 0 ∧ cell tbl (k + 1) (64 + n) + 32 ≤ VM_LO := by unfold cell VM_LO; omega
  have aP : ∀ j, cell tbl k (64 + n) + 8 * j = cell tbl k (64 + (n + j)) := fun j => by unfold cell; omega
  have aQ : ∀ j, cell tbl k (64 + n - w) + 8 * j = cell tbl k (64 + (n + j) - w) := fun j => by unfold cell; omega
  have aR : ∀ j, cell tbl (k + 1) (64 + n) + 8 * j = cell tbl (k + 1) (64 + (n + j)) := fun j => by unfold cell; omega
  obtain ⟨t0, s0, p0, v0, r0, m0⟩ := dp_elem0 hc hPc s hpc h28 h30 h10 bP bQ bR
  rw [aR 0] at m0
  obtain ⟨e0, f0, o0⟩ := fill_step ht hw0 hw hN hk (by omega) hf (by rw [h7, aP 0, aQ 0]; rfl) m0
  obtain ⟨t1, s1, p1, v1, r1, m1⟩ := dp_elem1 hc hPc t0 p0 ((r0 _ (by decide)).trans h28) ((r0 _ (by decide)).trans h30) ((r0 _ (by decide)).trans h10) bP bQ bR
  rw [aR 1] at m1
  obtain ⟨e1, f1, o1⟩ := fill_step ht hw0 hw hN hk (by omega) f0 (by rw [v0, e0, aP 1, aQ 1]) m1
  obtain ⟨t2, s2, p2, v2, r2, m2⟩ := dp_elem2 hc hPc t1 p1 ((r1 _ (by decide)).trans ((r0 _ (by decide)).trans h28)) ((r1 _ (by decide)).trans ((r0 _ (by decide)).trans h30))
    ((r1 _ (by decide)).trans ((r0 _ (by decide)).trans h10)) bP bQ bR
  rw [aR 2] at m2
  obtain ⟨e2, f2, o2⟩ := fill_step ht hw0 hw hN hk (by omega) f1 (by rw [v1, e1, aP 2, aQ 2]) m2
  have id3 : ∀ r ∈ [Reg.x5, .x6, .x7], r ∈ [Reg.x5, .x6, .x7] := fun _ h => h
  have R2 := (r0.trans r1 id3 id3).trans r2 id3 id3
  obtain ⟨t3, s3, p3, v3, r3, m3⟩ := dp_elem3 hc hPc t2 p2 ((R2 _ (by decide)).trans h28) ((R2 _ (by decide)).trans h30) ((R2 _ (by decide)).trans h10) bP bQ bR
  rw [aR 3] at m3
  obtain ⟨e3, f3, o3⟩ := fill_step ht hw0 hw hN hk (by omega) f2 (by rw [v2, e2, aP 3, aQ 3]) m3
  have R3 := R2.trans r3 id3 id3
  obtain ⟨t4, s4, p4, w10, w28, w30, r4, m4⟩ := dpS_psteps hc hPc t3 p3
  rw [R3 .x28 (by decide), h28, show (32#64 : Word) = BitVec.ofNat 64 (8 * 4) from rfl, ofNat_add, aP 4] at w28 p4
  rw [R3 .x31 (by decide), h31, ofNat_ult (by unfold cell; omega) (by unfold cell; omega)] at p4
  rw [R3 .x30 (by decide), h30, show (32#64 : Word) = BitVec.ofNat 64 (8 * 4) from rfl, ofNat_add, aQ 4] at w30
  rw [R3 .x10 (by decide), h10, show (32#64 : Word) = BitVec.ofNat 64 (8 * 4) from rfl, ofNat_add, aR 4] at w10
  refine ⟨t4, (((s0.trans s1).trans s2).trans s3).trans s4, ?_, fun i hi y hy => (m4 _).trans (f3 i hi y hy),
    (r4 _ (by decide)).trans (v3.trans e3), w28, w30, w10, R3.trans r4 (by decide) (by decide),
    fun a ha => (m4 a).trans ((o3 a ha).trans ((o2 a ha).trans ((o1 a ha).trans (o0 a ha))))⟩
  rw [p4]
  exact if_congr (by rw [decide_eq_true_eq]; unfold cell; omega) rfl rfl

private theorem dp_sum_psteps {M : Nat} (hMN : M ≤ N) : ∀ (c n : Nat) (s : MachineState),
    n + 4 * (c + 1) = M → s.pc = b + BitVec.ofNat 64 (4 * 19) → Filled tbl w N k n s →
    s.getReg .x7 = BitVec.ofNat 64 (run w k n) → s.getReg .x28 = BitVec.ofNat 64 (cell tbl k (64 + n)) →
    s.getReg .x30 = BitVec.ofNat 64 (cell tbl k (64 + n - w)) → s.getReg .x10 = BitVec.ofNat 64 (cell tbl (k + 1) (64 + n)) →
    s.getReg .x31 = BitVec.ofNat 64 (cell tbl k (64 + M)) →
    ∃ t, PSteps image Pc s (24 * (c + 1)) (24 * (c + 1)) t ∧ t.pc = b + BitVec.ofNat 64 (4 * 43) ∧ Filled tbl w N k M t ∧
      RegsPreserved sumClob s t ∧ MemEqOutside [(tbl, tbl + 0x18000)] s t := by
  intro c
  induction c with
  | zero =>
    intro n s hM hpc hf h7 h28 h30 h10 h31
    obtain ⟨t, s1, p1, f1, -, -, -, -, r1, m1⟩ := dp_quad_psteps hc hPc h8 ht hw0 hw hN hk hMN n (by omega) s hpc hf h7 h28 h30 h10 h31
    rw [if_neg (by omega)] at p1
    exact ⟨t, s1, p1, (show n + 4 = M by omega) ▸ f1, r1, m1⟩
  | succ c ih =>
    intro n s hM hpc hf h7 h28 h30 h10 h31
    obtain ⟨t, s1, p1, f1, g7, g28, g30, g10, r1, m1⟩ := dp_quad_psteps hc hPc h8 ht hw0 hw hN hk hMN n (by omega) s hpc hf h7 h28 h30 h10 h31
    rw [if_pos (by omega)] at p1
    obtain ⟨u, s2, p2, f2, r2, m2⟩ := ih (n + 4) t (by omega) p1 f1 g7 g28 g30 g10 ((r1 _ (by decide)).trans h31)
    exact ⟨u, (s1.trans s2).of_eq (by omega) (by omega), p2, f2, r1.trans r2 (fun _ h => h) (fun _ h => h), m1.trans m2⟩
end

private theorem dp_rows_psteps {image : Image} {Pc : Word → Prop} {b : Word} (hc : CodeAt image b CODE_build_dp0_only)
    (hPc : ∀ i < CODE_build_dp0_only.length, Pc (b + BitVec.ofNat 64 (4 * i)))
    {tbl w V : Nat} (h8 : tbl % 8 = 0) (ht : tbl ≤ 0x28000) (hw0 : 0 < w) (hw : w ≤ 54) (hV : V ≤ 445) :
    ∀ (c k : Nat) (s : MachineState), k + c = 10 → s.pc = b + BitVec.ofNat 64 (4 * 6) → Filled tbl w (V / 4 * 4 + 4) k 0 s →
    s.getReg .x11 = BitVec.ofNat 64 11 → s.getReg .x13 = BitVec.ofNat 64 V → s.getReg .x14 = BitVec.ofNat 64 (w - 1) →
    s.getReg .x15 = BitVec.ofNat 64 (8 * w) → s.getReg .x16 = BitVec.ofNat 64 (k + 1) → s.getReg .x17 = BitVec.ofNat 64 (cell tbl k 64) →
    ∃ t n cyc, n ≤ rowsCost w V (c + 1) k ∧ cyc ≤ rowsCost w V (c + 1) k ∧ PSteps image Pc s n cyc t ∧ t.pc = b + BitVec.ofNat 64 (4 * 46) ∧
      Filled tbl w (V / 4 * 4 + 4) 11 0 t ∧ RegsPreserved leafClob s t ∧ MemEqOutside [(tbl, tbl + 0x18000)] s t := by
  have row : ∀ (k : Nat) (s : MachineState), k ≤ 10 → s.pc = b + BitVec.ofNat 64 (4 * 6) → Filled tbl w (V / 4 * 4 + 4) k 0 s →
      s.getReg .x11 = BitVec.ofNat 64 11 → s.getReg .x13 = BitVec.ofNat 64 V → s.getReg .x14 = BitVec.ofNat 64 (w - 1) →
      s.getReg .x15 = BitVec.ofNat 64 (8 * w) → s.getReg .x16 = BitVec.ofNat 64 (k + 1) → s.getReg .x17 = BitVec.ofNat 64 (cell tbl k 64) →
      ∃ t n cyc, n ≤ 19 + 6 * rowN w V k ∧ cyc ≤ 19 + 6 * rowN w V k ∧ PSteps image Pc s n cyc t ∧
        t.pc = (if k < 10 then b + BitVec.ofNat 64 (4 * 6) else b + BitVec.ofNat 64 (4 * 46)) ∧ Filled tbl w (V / 4 * 4 + 4) (k + 1) 0 t ∧
        t.getReg .x16 = BitVec.ofNat 64 (k + 1 + 1) ∧ t.getReg .x17 = BitVec.ofNat 64 (cell tbl (k + 1) 64) ∧
        RegsPreserved [.x5, .x6, .x7, .x10, .x16, .x17, .x28, .x29, .x30, .x31] s t ∧ MemEqOutside [(tbl, tbl + 0x18000)] s t := by
    intro k s hk hpc hf h11 h13 h14 h15 h16 h17
    obtain ⟨t1, n1, c1, hn1, hc1, s1, p1, a28, a30, a10, a7, a29, a31, r1, m1⟩ := dpHead_psteps hc hPc s hpc ht hw hV hk h13 h14 h15 h16 h17
    have hle : rowN w V k ≤ V / 4 * 4 + 4 := by unfold rowN; omega
    obtain ⟨t2, s2, p2, f2, r2, m2⟩ := dp_sum_psteps hc hPc h8 ht hw0 hw (N := V / 4 * 4 + 4) (by omega) hk hle
      (min ((k + 1) * (w - 1)) V / 4) 0 t1 (by unfold rowN; omega) p1
      (fun i hi y hy => (m1 _).trans (hf i hi y hy)) a7 a28 a30 a10 a31
    obtain ⟨t3, s3, p3, b17, b16, r3, m3⟩ := dpK_psteps hc hPc t2 p2
    rw [r2 .x16 (by decide), r1 .x16 (by decide), h16, show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, ofNat_add] at b16 p3
    rw [r2 .x11 (by decide), r1 .x11 (by decide), h11, ofNat_ult (by omega) (by omega)] at p3
    refine ⟨t3, _, _, ?_, ?_, (s1.trans s2).trans s3, ?_, fun i hi y hy => ?_, b16, b17.trans ((r2 _ (by decide)).trans a29),
      (r1.trans r2 (c := [.x5, .x6, .x7, .x10, .x16, .x17, .x28, .x29, .x30, .x31]) (by decide) (by decide)).trans r3 (fun _ h => h) (by decide),
      fun a ha => (m3 a).trans ((m2 a ha).trans (m1 a))⟩
    · unfold rowN; omega
    · unfold rowN; omega
    · rw [p3]
      exact if_congr (by rw [Bool.not_eq_true', decide_eq_false_iff_not]; omega) rfl rfl
    · rw [m3, f2 i hi y hy]
      by_cases e : i = k + 1 ∧ 64 + rowN w V k ≤ y
      · obtain ⟨rfl, hy'⟩ := e
        rw [if_neg (by omega), if_pos ⟨by omega, by omega⟩, cnt_zero w (k + 1) _ (by unfold rowN at hy'; omega)]
      · exact if_congr (by omega) rfl rfl
  intro c
  induction c with
  | zero =>
    intro k s hk hpc hf h11 h13 h14 h15 h16 h17
    obtain ⟨t, n, cyc, hn, hcyc, s1, p1, f1, -, -, r1, m1⟩ := row k s (by omega) hpc hf h11 h13 h14 h15 h16 h17
    obtain rfl : k = 10 := by omega
    exact ⟨t, n, cyc, hn, hcyc, s1, p1, f1, r1.mono (by decide), m1⟩
  | succ c ih =>
    intro k s hk hpc hf h11 h13 h14 h15 h16 h17
    obtain ⟨t, n, cyc, hn, hcyc, s1, p1, f1, g16, g17, r1, m1⟩ := row k s (by omega) hpc hf h11 h13 h14 h15 h16 h17
    rw [if_pos (by omega)] at p1
    obtain ⟨u, n', cyc', hn', hcyc', s2, p2, f2, r2, m2⟩ := ih (k + 1) t (by omega) p1 f1
      ((r1 _ (by decide)).trans h11) ((r1 _ (by decide)).trans h13) ((r1 _ (by decide)).trans h14) ((r1 _ (by decide)).trans h15) g16 g17
    refine ⟨u, _, _, ?_, ?_, s1.trans s2, p2, f2, r1.trans r2 (by decide) (fun _ h => h), m1.trans m2⟩ <;> rw [rowsCost] <;> omega

private theorem build_run_psteps {image : Image} {Pc : Word → Prop} {b : Word} (hc : CodeAt image b CODE_build_dp0_only)
    (hPc : ∀ i < CODE_build_dp0_only.length, Pc (b + BitVec.ofNat 64 (4 * i)))
    (s : MachineState) (hpc : s.pc = b) (l : Nat) (hl : l < 4)
    (hz : ∀ a : Word, dpA l ≤ a.toNat → a.toNat < dpA l + 0x18000 → s.getMem a = 0) (ha0 : s.getReg .x10 = BitVec.ofNat 64 (dpA l))
    (ha1 : s.getReg .x11 = 11#64) (ha2 : s.getReg .x12 = BitVec.ofNat 64 (htW l)) (ha3 : s.getReg .x13 = BitVec.ofNat 64 (htV l)) :
    ∃ t k cyc, k ≤ 21000 ∧ cyc ≤ 21000 ∧ PSteps image Pc s k cyc t ∧ Ret s t leafClob [(dpA l, dpA l + 0x18000)] ∧ DpInMem t (dpA l) (htW l) (htV l) := by
  obtain ⟨fw0, fw, fV, f8, fb, fc⟩ : 0 < htW l ∧ htW l ≤ 54 ∧ htV l ≤ 445 ∧ dpA l % 8 = 0 ∧ dpA l ≤ 0x28000 ∧ rowsCost (htW l) (htV l) 11 0 ≤ 20000 := by
    interval_cases l <;> decide
  generalize dpA l = tbl at *
  generalize htW l = w at *
  generalize htV l = V at *
  obtain ⟨t1, s1, p1, a14, a15, a16, a17, r1, a11, a13, m1⟩ := dpI_psteps hc hPc s hpc f8 fb fw0 fw ha0 ha2
  have f1 : Filled tbl w (V / 4 * 4 + 4) 0 0 t1 := fun i hi y hy => by
    have hz' := hz (BitVec.ofNat 64 (cell tbl i y))
    rw [bv_ofNat_toNat_of_lt (by unfold cell; omega)] at hz'
    rw [m1]
    by_cases e : i = 0 ∧ y = 64
    · obtain ⟨rfl, rfl⟩ := e
      rw [if_pos rfl, if_pos ⟨by omega, by omega⟩]; rfl
    · rw [if_neg (ofNat_ne (by unfold cell; omega) (by unfold cell; omega) (by unfold cell; omega)), hz' (by unfold cell; omega) (by unfold cell; omega)]
      by_cases e' : 64 ≤ y ∧ (i ≤ 0 ∨ i = 0 + 1 ∧ y < 64 + 0)
      · obtain rfl : i = 0 := by omega
        rw [if_pos e', cntW, if_neg (by omega)]; rfl
      · rw [if_neg e']; rfl
  obtain ⟨t2, n, cyc, hn, hcyc, s2, p2, f2, r2, m2⟩ := dp_rows_psteps hc hPc f8 fb fw0 fw fV 10 0 t1 (by omega) p1 f1
    (a11.trans ha1) (a13.trans ha3) a14 a15 a16 a17
  simp only [Nat.reduceAdd] at hn hcyc
  have s3 := PSteps.of_ret hc 46 rfl t2 p2 (p2 ▸ hPc 46 (by decide))
  have R := r1.trans r2 (fun _ h => h) (fun _ h => h)
  refine ⟨_, _, _, ?_, ?_, (s1.trans s2).trans s3, ⟨?_, fun r hr => MachineState.getReg_setPC.trans (R r hr), fun a ha => (m2 a ha).trans ?_⟩, fun k hk x hx => ?_⟩
  · omega
  · omega
  · change t2.getReg .x1 &&& ~~~1#64 = _
    rw [R .x1 (by decide)]
  · rw [m1, if_neg]
    rintro rfl
    have := ha _ List.mem_cons_self
    rw [bv_ofNat_toNat_of_lt (by unfold cell; omega)] at this
    unfold cell at this; simp only at this; omega
  · have h := f2 k hk (64 + x) (by omega)
    rw [if_pos ⟨by omega, by omega⟩, Nat.add_sub_cancel_left] at h
    rw [← h]
    exact congrArg t2.getMem (congrArg (BitVec.ofNat 64) (by unfold cell; omega))

private theorem dp_cold_all : coldRangeFast SG_PC_build_dp0_only CODE_build_dp0_only.length = true := by decide +kernel

theorem buildDp_cold (s : MachineState) (hpc : s.pc = SG_PC_build_dp0_only) (l : Nat) (hl : l < 4)
    (hz : ∀ a : Word, dpA l ≤ a.toNat → a.toNat < dpA l + 0x18000 → s.getMem a = 0)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 (dpA l)) (ha1 : s.getReg .x11 = 11#64)
    (ha2 : s.getReg .x12 = BitVec.ofNat 64 (htW l)) (ha3 : s.getReg .x13 = BitVec.ofNat 64 (htV l)) :
    ∃ t k cyc, k ≤ 21000 ∧ cyc ≤ 21000 ∧ ColdSteps s k cyc t ∧
      Ret s t leafClob [(dpA l, dpA l + 0x18000)] ∧ DpInMem t (dpA l) (htW l) (htV l) :=
  build_run_psteps (codeAt_sgGuest_of_sign codeAt_SG_build_dp0_only) (coldRangeFast_spec dp_cold_all) s hpc l hl hz ha0 ha1 ha2 ha3

end BuildDpCold

end ShrincsGolfCandidate.S2769.Machine.SgColdLib
