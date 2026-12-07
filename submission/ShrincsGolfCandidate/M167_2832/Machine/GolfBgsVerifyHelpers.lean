import ShrincsGolfCandidate.M167_2832.Machine.VfBgsVerifyHelpers

/-!
# Compact Drop-In BGS Verification Helpers (`GolfBgsVerifyHelpers.lean`)

Ultra-compact drop-in replacement `CODE_golf_bgs_verify` (`140` insns = `560 B`, saving
`113` insns = `452 B` vs `CODE_bgs_verify`'s `253` insns = `1,012 B`) and supporting lemmas:
1. `CODE_golf_bgs_verify`, `CODE_golf_bgs_verify_length`, and fetch lemmas.
2. General `Steps.of_jal_reg` and `Steps.of_jalr_t6` steppers for `t6`-linked local helpers.
3. `unrankCw_t0_spec`: upgrades `unrankCw_spec` with `t.getReg .x5 = DATA_BASE + RO_BGS_META + 8*sh`
   without duplicating `VfUnrankCwProof`.
4. Compact arithmetic, address, header-packing, and `SavedSlots72` stack-frame lemmas.
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.GolfBgsVerifyHelpers

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.Wire
open ShrincsGolfCandidate.M167_2832.BgsCode
open ShrincsGolfCandidate.M167_2832.Scheme
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.M167_2832.Machine.Images
open ShrincsGolfCandidate.M167_2832.Machine.AutoLayout
open ShrincsGolfCandidate.M167_2832.Machine.Base
open ShrincsGolfCandidate.M167_2832.Machine.Rodata
open ShrincsGolfCandidate.M167_2832.Machine.LeafHashSpecs
open ShrincsGolfCandidate.M167_2832.Machine.MemPreds
open ShrincsGolfCandidate.M167_2832.Machine.VfCommonHelpers
open ShrincsGolfCandidate.M167_2832.Machine.VfUnrankCwProof
open ShrincsGolfCandidate.M167_2832.Machine.VfBgsVerifyHelpers

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

/-! ### Compact `CODE_golf_bgs_verify` (`140` insns = `560 B`) -/

def CODE_golf_bgs_verify : List (BitVec 32) := [
  0xfb810113#32, 0x00113023#32, 0x00813423#32, 0x00913823#32, 0x01213c23#32, 0x03313023#32, 0x00b00413#32, 0x00940513#32,
  0x00a00293#32, 0x02555533#32, 0x20040293#32, 0x00329293#32, 0x1e02b583#32, 0x1202b483#32, 0x1802b303#32, 0x00001637#32,
  0x0e063383#32, 0x03031313#32, 0x0063e933#32, 0x24060613#32, 0xcb8ff0ef#32, 0x02513423#32, 0x00200993#32, 0x01351c63#32,
  0x000022b7#32, 0x00048693#32, 0x00100893#32, 0x0ec000ef#32, 0x0640006f#32, 0x00149493#32, 0x00000993#32, 0x00000513#32,
  0x00000593#32, 0x00000613#32, 0x40000e93#32, 0x00100f13#32, 0x13c00fef#32, 0x00300993#32, 0x00048693#32, 0xfff00813#32,
  0x00000893#32, 0x0cc000ef#32, 0x17800fef#32, 0x00241293#32, 0x013282b3#32, 0x10528293#32, 0x00529293#32, 0x0014c693#32,
  0x00000893#32, 0x094000ef#32, 0x50000e93#32, 0x01346f33#32, 0x0d800fef#32, 0xfff98993#32, 0xfc09d0e3#32, 0xfff40413#32,
  0xf2045ee3#32, 0x000012b7#32, 0x1102b483#32, 0x0e02b903#32, 0x00000413#32, 0x00000993#32, 0x60000e93#32, 0x18698293#32,
  0x00529293#32, 0x0002b503#32, 0x0082b583#32, 0x0102b603#32, 0x0039b293#32, 0x025e8eb3#32, 0x09000fef#32, 0x00198993#32,
  0xfc0e9ee3#32, 0x00060513#32, 0x00068593#32, 0x00070613#32, 0x00078693#32, 0x00080713#32, 0x00088793#32, 0x00013083#32,
  0x00813403#32, 0x01013483#32, 0x01813903#32, 0x02013983#32, 0x04810113#32, 0x00008067#32, 0x0002b503#32, 0x0082b583#32,
  0x0102b603#32, 0x24898293#32, 0x00329293#32, 0x0002b803#32, 0x02813283#32, 0x013282b3#32, 0x0002c283#32, 0x00085463#32,
  0x00028813#32, 0x410287b3#32, 0x00c99293#32, 0x0056e6b3#32, 0x00469693#32, 0x0086e6b3#32, 0x00c69693#32, 0x3006e693#32,
  0x00090713#32, 0xa04ff06f#32, 0x0014f293#32, 0x02029063#32, 0x00060893#32, 0x00058813#32, 0x00050793#32, 0x03013603#32,
  0x03813683#32, 0x04013703#32, 0x01c0006f#32, 0x00060713#32, 0x00058693#32, 0x00050613#32, 0x03013783#32, 0x03813803#32,
  0x04013883#32, 0x040e8463#32, 0x0014d493#32, 0x00c99513#32, 0x00956533#32, 0x00451513#32, 0x00856533#32, 0x00c51513#32,
  0x01d56533#32, 0x00090593#32, 0x950ff0ef#32, 0x000f1663#32, 0x914ff0ef#32, 0x00c0006f#32, 0x08500693#32, 0x8d8ff0ef#32,
  0x02a13823#32, 0x02b13c23#32, 0x04c13023#32, 0x000f8067#32
]

theorem CODE_golf_bgs_verify_length : CODE_golf_bgs_verify.length = 140 := by decide

theorem gbv_insn_20  : CODE_golf_bgs_verify[20]?  = some 0xcb8ff0ef#32 := by decide
theorem gbv_insn_27  : CODE_golf_bgs_verify[27]?  = some 0x0ec000ef#32 := by decide
theorem gbv_insn_28  : CODE_golf_bgs_verify[28]?  = some 0x0640006f#32 := by decide
theorem gbv_insn_36  : CODE_golf_bgs_verify[36]?  = some 0x13c00fef#32 := by decide
theorem gbv_insn_41  : CODE_golf_bgs_verify[41]?  = some 0x0cc000ef#32 := by decide
theorem gbv_insn_42  : CODE_golf_bgs_verify[42]?  = some 0x17800fef#32 := by decide
theorem gbv_insn_49  : CODE_golf_bgs_verify[49]?  = some 0x094000ef#32 := by decide
theorem gbv_insn_52  : CODE_golf_bgs_verify[52]?  = some 0x0d800fef#32 := by decide
theorem gbv_insn_70  : CODE_golf_bgs_verify[70]?  = some 0x09000fef#32 := by decide
theorem gbv_insn_85  : CODE_golf_bgs_verify[85]?  = some 0x00008067#32 := by decide
theorem gbv_insn_94  : CODE_golf_bgs_verify[94]?  = some 0x0002c283#32 := by decide
theorem gbv_insn_105 : CODE_golf_bgs_verify[105]? = some 0xa04ff06f#32 := by decide
theorem gbv_insn_130 : CODE_golf_bgs_verify[130]? = some 0x950ff0ef#32 := by decide
theorem gbv_insn_132 : CODE_golf_bgs_verify[132]? = some 0x914ff0ef#32 := by decide
theorem gbv_insn_135 : CODE_golf_bgs_verify[135]? = some 0x8d8ff0ef#32 := by decide
theorem gbv_insn_139 : CODE_golf_bgs_verify[139]? = some 0x000f8067#32 := by decide

/-! ### General `jal rd` and `jalr zero, 0(t6)` Steppers -/

theorem Steps.of_jal_reg {image : Image} {s : MachineState} {rd : Reg} {off : BitVec 21}
    (hf : fetch image s = some (.base (.JAL rd off))) :
    Steps image s 1 1 ((s.setReg rd (s.pc + 4#64)).setPC (s.pc + signExtend21 off)) := by
  have hs : ordinaryStep s (.base (.JAL rd off)) =
      some ((s.setReg rd (s.pc + 4#64)).setPC (s.pc + signExtend21 off)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr]
  exact Steps.step hf hs (Steps.refl _)

theorem decode_ret_t6 : decodeInstruction 0x000f8067#32 = some (.base (.JALR .x0 .x31 0#12)) := rfl

theorem Steps.of_ret_t6 {image : Image} {base : Word} {code : List (BitVec 32)}
    (hcode : CodeAt image base code) (idx : Nat) (hw : code[idx]? = some 0x000f8067#32)
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * idx)) :
    Steps image s 1 1 (s.setPC (s.getReg .x31 &&& ~~~1#64)) := by
  have hf : fetch image s = some (.base (.JALR .x0 .x31 0#12)) := by
    rw [CodeAt.fetch_at hcode idx _ hw s hpc, decode_ret_t6]
  have hs : ordinaryStep s (.base (.JALR .x0 .x31 0#12)) =
      some (s.setPC (s.getReg .x31 &&& ~~~1#64)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr,
      MachineState.setReg, signExtend12]
  exact Steps.step hf hs (Steps.refl _)

theorem jal_reg_getReg_eq (s : MachineState) {rd : Reg} (hrd : rd ≠ .x0) (p v : Word) :
    ((s.setReg rd v).setPC p).getReg rd = v := by
  rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq hrd]

theorem jal_reg_getReg_ne (s : MachineState) {rd r : Reg} (hne : r ≠ rd) (p v : Word) :
    ((s.setReg rd v).setPC p).getReg r = s.getReg r := by
  rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hne)]

theorem jal_reg_getMem (s : MachineState) (rd : Reg) (p v a : Word) :
    ((s.setReg rd v).setPC p).getMem a = s.getMem a := by
  rw [MachineState.getMem_setPC, MachineState.getMem_setReg]

/-! ### `unrankCw_t0_spec`: `unrank_cw` returns `t0 = DATA_BASE + RO_BGS_META + 8 * sh` -/

private theorem Steps.det_prefix {img : Image} {s u v : MachineState} {k₁ c₁ k₂ c₂ : Nat}
    (h₁ : Steps img s k₁ c₁ u) (h₂ : Steps img s k₂ c₂ v) (hv : fetch img v = none) :
    k₁ ≤ k₂ ∧ c₁ ≤ c₂ ∧ Steps img u (k₂ - k₁) (c₂ - c₁) v := by
  induction h₁ generalizing k₂ c₂ with
  | refl _ => exact ⟨Nat.zero_le _, Nat.zero_le _, by simpa using h₂⟩
  | @step a b c i k₁ c₁ hf₁ hs₁ _ ih =>
    cases h₂ with
    | refl => rw [hv] at hf₁; cases hf₁
    | @step _ b₂ _ i₂ k₂' c₂' hf₂ hs₂ hrest₂ =>
      rw [hf₁] at hf₂; injection hf₂ with hi; subst hi
      rw [hs₁] at hs₂; injection hs₂ with hb; subst hb
      obtain ⟨hk, hc, hst⟩ := ih hrest₂
      exact ⟨by omega, by omega, by simpa [Nat.add_sub_add_left] using hst⟩

private theorem ite_some_none_eq {α : Type} {p : Prop} [Decidable p] {a b : α}
    (h : (if p then some a else none) = some b) : p ∧ a = b := by
  split_ifs at h with hp
  exact ⟨hp, Option.some.inj h⟩

private theorem setReg_x1_comm (u : MachineState) {rd : Reg} (hne : rd ≠ .x1) (v1 v2 : Word) :
    (u.setReg .x1 v1).setReg rd v2 = (u.setReg rd v2).setReg .x1 v1 := by
  by_cases h0 : rd = .x0
  · subst h0; rfl
  · have hdef : ∀ (s : MachineState) (w : Word), s.setReg rd w =
        { s with regs := fun r' => if r' == rd then w else s.regs r' } := by
      cases rd <;> first | exact absurd rfl h0 | intro _ _; rfl
    rw [hdef, hdef]
    simp only [MachineState.setReg]
    congr 1; funext r
    by_cases h1 : r = .x1
    · subst h1; simp [hne.symm]
    · simp [h1]

private def ucwBodyStepOk (j : Nat) (w : BitVec 32) : Bool :=
  match decodeInstruction w with
  | some (.base i) =>
      match i with
      | .LUI rd _ => rd != .x5 && rd != .x1 && (j + 1 < 32)
      | .ADDI rd rs1 _ | .SLTI rd rs1 _ | .SLTIU rd rs1 _ | .XORI rd rs1 _ | .ORI rd rs1 _
      | .ANDI rd rs1 _ | .SLLI rd rs1 _ | .SRLI rd rs1 _ | .SRAI rd rs1 _
      | .LB rd rs1 _ | .LH rd rs1 _ | .LW rd rs1 _ | .LD rd rs1 _
      | .LBU rd rs1 _ | .LHU rd rs1 _ | .LWU rd rs1 _ =>
          rd != .x5 && rd != .x1 && rs1 != .x1 && (j + 1 < 32)
      | .ADD rd rs1 rs2 | .SUB rd rs1 rs2 | .SLL rd rs1 rs2 | .SLT rd rs1 rs2 | .SLTU rd rs1 rs2
      | .XOR rd rs1 rs2 | .SRL rd rs1 rs2 | .SRA rd rs1 rs2 | .OR rd rs1 rs2 | .AND rd rs1 rs2 =>
          rd != .x5 && rd != .x1 && rs1 != .x1 && rs2 != .x1 && (j + 1 < 32)
      | .SB rs1 rs2 _ | .SH rs1 rs2 _ | .SW rs1 rs2 _ | .SD rs1 rs2 _ =>
          rs1 != .x1 && rs2 != .x1 && (j + 1 < 32)
      | .BEQ rs1 rs2 off | .BNE rs1 rs2 off | .BLT rs1 rs2 off | .BGE rs1 rs2 off
      | .BLTU rs1 rs2 off | .BGEU rs1 rs2 off =>
          let t := (0x1000#64 + BitVec.ofNat 64 (4 * j)) + signExtend13 off
          rs1 != .x1 && rs2 != .x1 && (j + 1 < 32) && (0x1010 ≤ t.toNat) && (t.toNat < 0x1080) && (t.toNat % 4 == 0)
      | _ => false
  | _ => false

private theorem ucwBody_all_ok :
    ∀ j : Fin 27, ucwBodyStepOk (4 + j.val) (CODE_unrank_cw.getD (4 + j.val) 0#32) = true := by
  decide

private theorem ucw_step_body_lift {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_unrank_cw) (raVal : Word)
    {u v : MachineState} {i : Instruction}
    (hj : 4 ≤ (u.pc.toNat - 0x1000) / 4 ∧ (u.pc.toNat - 0x1000) / 4 < 31)
    (halign : 0x1000 ≤ u.pc.toNat ∧ u.pc.toNat % 4 = 0)
    (hf : fetch ⟨CODE_unrank_cw, []⟩ u = some i)
    (hs : ordinaryStep u i = some v) :
    v.getReg .x5 = u.getReg .x5 ∧
    v.getReg .x1 = u.getReg .x1 ∧
    0x1010 ≤ v.pc.toNat ∧ v.pc.toNat < 0x1080 ∧ v.pc.toNat % 4 = 0 ∧
    fetch image ((u.setReg .x1 raVal).setPC (u.pc + (base - 0x1000#64))) = some i ∧
    ordinaryStep ((u.setReg .x1 raVal).setPC (u.pc + (base - 0x1000#64))) i =
      some ((v.setReg .x1 raVal).setPC (v.pc + (base - 0x1000#64))) := by
  set idx := (u.pc.toNat - 0x1000) / 4
  have hupc : u.pc = 0x1000#64 + BitVec.ofNat 64 (4 * idx) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, show (0x1000#64 : Word).toNat = 0x1000 from rfl,
      bv_ofNat_toNat_of_lt (by omega)]; omega
  have hget : CODE_unrank_cw[idx]? = some (CODE_unrank_cw.getD idx 0#32) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by change idx < 32; omega), Option.getD_some]
  have hdec : decodeInstruction (CODE_unrank_cw.getD idx 0#32) = some i := by
    unfold Riscv.fetch at hf
    simp only [show 0x1000 ≤ u.pc.toNat ∧ u.pc.toNat % 4 = 0 from halign, and_self, ↓reduceIte] at hf
    change (match CODE_unrank_cw[idx]? with | some w => decodeInstruction w | none => none) = some i at hf
    rw [hget] at hf; exact hf
  have hok : ucwBodyStepOk idx (CODE_unrank_cw.getD idx 0#32) = true := by
    have := ucwBody_all_ok ⟨idx - 4, by omega⟩
    rwa [show 4 + (idx - 4) = idx by omega] at this
  have hpc_reloc : u.pc + (base - 0x1000#64) = base + BitVec.ofNat 64 (4 * idx) := by
    rw [hupc]; exact bv_reloc_pc0 base _
  have hf_img : fetch image ((u.setReg .x1 raVal).setPC (u.pc + (base - 0x1000#64))) = some i := by
    rw [CodeAt.fetch_at hcode idx _ hget _ hpc_reloc, hdec]
  unfold ucwBodyStepOk at hok; rw [hdec] at hok
  cases i with
  | word _ _ _ _ => simp at hok
  | sraiw _ _ _ => simp at hok
  | base bi =>
    have hpc4 : (u.pc + 4#64).toNat = 0x1000 + 4 * (idx + 1) := by
      rw [BitVec.toNat_add, hupc, BitVec.toNat_add, show (0x1000#64 : Word).toNat = 0x1000 from rfl,
        show (4#64 : Word).toNat = 4 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
    have hind : pcIndep (.base bi) = true := by
      cases bi <;> simp only at hok <;> first | cases hok | rfl
    have hcore : v.getReg .x5 = u.getReg .x5 ∧ v.getReg .x1 = u.getReg .x1 ∧
        0x1010 ≤ v.pc.toNat ∧ v.pc.toNat < 0x1080 ∧ v.pc.toNat % 4 = 0 ∧
        ordinaryStep (u.setReg .x1 raVal) (.base bi) = some (v.setReg .x1 raVal) := by
      cases bi <;> simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq, beq_iff_eq] at hok
      all_goals
        first
        | exact absurd hok (by decide)
        | (simp only [ordinaryStep] at hs ⊢
           have hrg : ∀ {r : Reg}, r ≠ .x1 → (u.setReg .x1 raVal).getReg r = u.getReg r := fun hne =>
             MachineState.getReg_setReg_ne _ _ _ _ hne.symm
           try simp only [memoryArgumentsValid, memAccess, execInstrBr, MachineState.getMem_setReg,
             show (u.setReg .x1 raVal).pc = u.pc from rfl] at hs ⊢
           try simp only [hrg hok.1.1.1.1.1] at *
           try simp only [hrg hok.1.1.1.1.2] at *
           try simp only [hrg hok.1.1.1.2] at *
           try simp only [hrg hok.1.1.2] at *
           try simp only [hrg hok.1.2] at *
           try simp only [hrg hok.1.1] at *
           try simp only [↓reduceIte] at hs ⊢
           first
           | (injection hs with hv; subst hv)
           | (obtain ⟨hcond, hv⟩ := ite_some_none_eq hs; subst hv; rw [if_pos hcond])
           try rw [← hupc] at hok
           refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
           · first
             | exact MachineState.getReg_setPC
             | (split_ifs <;> exact MachineState.getReg_setPC)
             | (simp only [MachineState.getReg_setPC]
                first | exact MachineState.getReg_setReg_ne _ _ _ _ hok.1.1.1.1 | exact MachineState.getReg_setReg_ne _ _ _ _ hok.1.1.1 | exact MachineState.getReg_setReg_ne _ _ _ _ hok.1.1)
           · first
             | exact MachineState.getReg_setPC
             | (split_ifs <;> exact MachineState.getReg_setPC)
             | (simp only [MachineState.getReg_setPC]
                first | exact MachineState.getReg_setReg_ne _ _ _ _ hok.1.1.1.2 | exact MachineState.getReg_setReg_ne _ _ _ _ hok.1.1.2 | exact MachineState.getReg_setReg_ne _ _ _ _ hok.1.2)
           · first
             | (split_ifs <;> first | (simp only [MachineState.setPC]; omega) | (simp only [MachineState.setPC, show (4 : Word) = 4#64 from rfl, hpc4]; omega))
             | (simp only [MachineState.setPC, show (4 : Word) = 4#64 from rfl, hpc4]; omega)
           · first
             | (split_ifs <;> first | (simp only [MachineState.setPC]; omega) | (simp only [MachineState.setPC, show (4 : Word) = 4#64 from rfl, hpc4]; omega))
             | (simp only [MachineState.setPC, show (4 : Word) = 4#64 from rfl, hpc4]; omega)
           · first
             | (split_ifs <;> first | (simp only [MachineState.setPC]; omega) | (simp only [MachineState.setPC, show (4 : Word) = 4#64 from rfl, hpc4]; omega))
             | (simp only [MachineState.setPC, show (4 : Word) = 4#64 from rfl, hpc4]; omega)
           · first
             | rfl
             | (congr 1; split_ifs <;> rfl)
             | (congr 1
                rw [setReg_x1_comm _ (by first | exact hok.1.1.1.2 | exact hok.1.1.2 | exact hok.1.2)]; rfl))
    have hs_reloc := ordinaryStep_reloc (base - 0x1000#64) hind hcore.2.2.2.2.2
    exact ⟨hcore.1, hcore.2.1, hcore.2.2.1, hcore.2.2.2.1, hcore.2.2.2.2.1, hf_img, hs_reloc⟩

private theorem ucw_tail_lift_clean {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_unrank_cw) (realRa : Word) :
    ∀ {u v : MachineState} {k c : Nat},
      Steps ⟨CODE_unrank_cw, []⟩ u k c v →
      0x1010 ≤ u.pc.toNat → u.pc.toNat < 0x1080 → u.pc.toNat % 4 = 0 →
      u.getReg .x1 = 0#64 →
      v.pc = 0#64 →
      v.getReg .x5 = u.getReg .x5 ∧
      Steps image ((u.setReg .x1 realRa).setPC (u.pc + (base - 0x1000#64))) k c
        ((v.setReg .x1 realRa).setPC (realRa &&& ~~~1#64)) := by
  intro u v k c hst
  induction hst with
  | refl a =>
    intro h1 h2 _ _ hpc; rw [hpc] at h1 h2; simp at h1
  | @step a b v i k c hf hs hrest ih =>
    intro h1 h2 h4 hax1 hvpc
    by_cases h31 : a.pc = 0x107c#64
    · have hget31 : CODE_unrank_cw[31]? = some 0x00008067#32 := by decide
      have hfi : i = .base (.JALR .x0 .x1 0#12) := by
        unfold Riscv.fetch at hf
        simp only [h31, show (0x107c#64 : Word).toNat = 0x107c from rfl,
          show 0x1000 ≤ 0x107c ∧ 0x107c % 4 = 0 by decide, and_self, ↓reduceIte,
          show (0x107c - 0x1000) / 4 = 31 by decide, hget31, decode_ret] at hf
        exact Option.some.inj hf.symm
      subst hfi
      have hb_eq : b = a.setPC 0#64 := by
        simp only [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr,
          MachineState.setReg, signExtend12, show BitVec.signExtend 64 0#12 = 0#64 from rfl,
          BitVec.add_zero, ↓reduceIte, Option.some.injEq] at hs
        rw [← hs, hax1]; rfl
      have hpc31 : a.pc + (base - 0x1000#64) = base + BitVec.ofNat 64 (4 * 31) := by
        rw [h31]; exact bv_reloc_eq base 0x107c#64 (BitVec.ofNat 64 (4 * 31)) rfl
      have hret_img := Steps.of_ret hcode 31 hget31
        ((a.setReg .x1 realRa).setPC (a.pc + (base - 0x1000#64))) hpc31
      have hset : ((a.setReg .x1 realRa).setPC (a.pc + (base - 0x1000#64))).setPC
          (((a.setReg .x1 realRa).setPC (a.pc + (base - 0x1000#64))).getReg .x1 &&& ~~~1#64) =
          (b.setReg .x1 realRa).setPC (realRa &&& ~~~1#64) := by
        rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hb_eq]
        cases a; rfl
      rw [hset] at hret_img
      cases hrest with
      | refl => exact ⟨by rw [hb_eq, MachineState.getReg_setPC], hret_img⟩
      | @step _ _ _ _ _ _ hf2 _ _ =>
        exfalso
        unfold Riscv.fetch at hf2
        have hbpc : b.pc = 0#64 := by rw [hb_eq]; rfl
        rw [hbpc] at hf2; simp at hf2
    · have hj : 4 ≤ (a.pc.toNat - 0x1000) / 4 ∧ (a.pc.toNat - 0x1000) / 4 < 31 := by
        have hne : a.pc.toNat ≠ 0x107c := fun h => h31 (BitVec.eq_of_toNat_eq h)
        omega
      obtain ⟨hx5, hx1, hb1, hb2, hb4, hf_img, hs_img⟩ := ucw_step_body_lift hcode realRa hj ⟨by omega, h4⟩ hf hs
      obtain ⟨hvx5, hst_img⟩ := ih hb1 hb2 hb4 (hx1.trans hax1) hvpc
      exact ⟨hvx5.trans hx5, Steps.step hf_img hs_img hst_img⟩

private def ucwPre4 : List (BitVec 32) := CODE_unrank_cw.take 4
shrincs_block ucwSymPre4 := symRun {} ucwPre4 0x1000#64 8
private theorem ucwIndepPre4 : allPcIndep ucwPre4 = true := rfl
private theorem ucwPresPre4 : regFilePreserved [.x5, .x6] ucwSymPre4.res.st.regs = true := rfl
private theorem ucwMemPre4 : ucwSymPre4.res.st.mem = [] := rfl

/-- Upgraded `unrankCw_spec` also guaranteeing `t.getReg .x5 = DATA_BASE + RO_BGS_META + 8 * sh`. -/
theorem unrankCw_t0_spec {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_unrank_cw) (s : MachineState)
    (hro : RodataAt s) (hpc : s.pc = base)
    (sh rk : Nat) (hsh : sh < 3) (hrk : rk < (bgsShapeOf sh).N)
    (outPtr : Word) (hout8 : outPtr.toNat % 8 = 0)
    (houtHi : outPtr.toNat + 8 * (bgsShapeOf sh).m ≤ RODATA_LO)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 sh)
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 rk)
    (ha2 : s.getReg .x12 = outPtr) :
    let B := bgsShapeOf sh
    ∃ t : MachineState, ∃ k : Nat,
      k ≤ 11 + 18 * B.m + 7 * B.E ∧
      Steps image s k k t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x5 = DATA_BASE + RO_BGS_META + BitVec.ofNat 64 (8 * sh) ∧
      (∀ i < B.m, t.getMem (outPtr + BitVec.ofNat 64 (8 * i)) =
        BitVec.ofNat 64 ((unrankRec B 0 B.E rk).getD i 0)) ∧
      RegsPreserved unrankCwClob s t ∧
      MemEqOutside [(outPtr.toNat, outPtr.toNat + 8 * B.m)] s t := by
  intro B
  set s0 := (s.setReg .x1 0#64).setPC 0x1000#64 with hs0
  have hself : CodeAt ⟨CODE_unrank_cw, []⟩ 0x1000#64 CODE_unrank_cw :=
    CodeAt.self CODE_unrank_cw (by decide)
  have hro0 : RodataAt s0 := fun off hoff => hro off hoff
  obtain ⟨t0, k, hk, hst0, ht0pc, ht0mem, ht0reg, ht0memo⟩ :=
    unrankCw_spec hself s0 hro0 rfl sh rk hsh hrk outPtr hout8 houtHi
      (by simp [hs0, MachineState.getReg_setReg_ne s .x1 .x10 0#64 (by decide), ha0])
      (by simp [hs0, MachineState.getReg_setReg_ne s .x1 .x11 0#64 (by decide), ha1])
      (by simp [hs0, MachineState.getReg_setReg_ne s .x1 .x12 0#64 (by decide), ha2])
  have ht0pc0 : t0.pc = 0#64 := by
    rw [ht0pc, hs0, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)]; rfl
  have hsub4_0 : CodeAt ⟨CODE_unrank_cw, []⟩ 0x1000#64 ucwPre4 := by
    simpa [ucwPre4] using CodeAt.sub hself 0 4 (by decide)
  have hst4_0 := symRun_reloc ucwSymPre4 ucwIndepPre4 hsub4_0 s0 rfl
    (by simp [Result.obligs, ucwSymPre4.res, Oblig.all])
  set u0 := ucwSymPre4.res.st.toState s0 _ with hu0
  have hu0pc : u0.pc = 0x1010#64 := by
    simp [hu0, SymState.toState_pc, ucwSymPre4.res, E.eval]
  have hu0_x5 : u0.getReg .x5 = DATA_BASE + RO_BGS_META + BitVec.ofNat 64 (8 * sh) := by
    simp only [hu0, SymState.toState_getReg, ucwSymPre4.res, RegFile.get, E.eval, BinOp.eval,
      hs0, MachineState.getReg_setPC, MachineState.getReg_setReg_ne s .x1 .x10 0#64 (by decide), ha0,
      show (3#64 : Word).toNat % 64 = 3 from rfl]
    rw [bv_shl_ofNat_eq sh 3 (by decide) (by omega), show sh * 2 ^ 3 = 8 * sh by omega, BitVec.add_comm]
    congr 1
  have hu0_x1 : u0.getReg .x1 = 0#64 := by
    rw [SymState.regsPreserved ucwPresPre4 s0 _ .x1 (by decide), hs0, MachineState.getReg_setPC,
      MachineState.getReg_setReg_eq (by decide)]
  have hfetch_t : fetch ⟨CODE_unrank_cw, []⟩ t0 = none := by
    unfold Riscv.fetch; rw [ht0pc0]; simp
  obtain ⟨hk4, _, hst_tail0⟩ := Steps.det_prefix (Steps.of_eq hst4_0 rfl rfl) hst0 hfetch_t
  obtain ⟨ht_x5, hst_tail⟩ := ucw_tail_lift_clean hcode (s.getReg .x1) hst_tail0
    (by rw [hu0pc]; decide) (by rw [hu0pc]; decide) (by rw [hu0pc]; decide) hu0_x1 ht0pc0
  have hsub4_img : CodeAt image base ucwPre4 := by
    simpa [ucwPre4] using CodeAt.sub hcode 0 4 (by decide)
  have hst4_img := symRun_reloc ucwSymPre4 ucwIndepPre4 hsub4_img s hpc
    (by simp [Result.obligs, ucwSymPre4.res, Oblig.all])
  have hu_match : ucwSymPre4.res.st.toState s (ucwSymPre4.res.pc.eval s + (base - 0x1000#64)) =
      (u0.setReg .x1 (s.getReg .x1)).setPC (u0.pc + (base - 0x1000#64)) := by
    rw [hu0]
    simp only [SymState.toState, MachineState.setReg, MachineState.setPC, MachineState.mk.injEq]
    refine ⟨?_, ?_, rfl, ?_, rfl, rfl, rfl, rfl⟩
    · funext r
      by_cases h1 : r = .x1
      · subst h1
        have hp := SymState.regsPreserved ucwPresPre4 s (ucwSymPre4.res.pc.eval s + (base - 0x1000#64)) .x1 (by decide)
        simpa [SymState.toState, MachineState.getReg] using hp
      · simp only [beq_iff_eq, h1, ↓reduceIte]
        by_cases h5 : r = .x5
        · subst h5; simp [ucwSymPre4.res, RegFile.get, E.eval, BinOp.eval, hs0, MachineState.getReg_setPC,
            MachineState.getReg_setReg_ne s .x1 .x10 0#64 (by decide)]
        · by_cases h6 : r = .x6
          · subst h6; simp [ucwSymPre4.res, RegFile.get, E.eval, BinOp.eval, hs0, MachineState.getReg_setPC,
              MachineState.getReg_setReg_ne s .x1 .x10 0#64 (by decide)]
          · have hr1 := SymState.regsPreserved ucwPresPre4 s (ucwSymPre4.res.pc.eval s + (base - 0x1000#64)) r
              (by simp [h5, h6])
            have hr2 := SymState.regsPreserved ucwPresPre4 s0 (ucwSymPre4.res.pc.eval s0 + (0x1000#64 - 0x1000#64)) r
              (by simp [h5, h6])
            have heq : s0.getReg r = s.getReg r := by
              rw [hs0, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm h1)]
            by_cases h0 : r = .x0
            · subst h0; rfl
            · have hg : ∀ (m : MachineState), m.getReg r = m.regs r := by
                cases r <;> first | exact absurd rfl h0 | intro _; rfl
              simpa [SymState.toState, hg] using hr1.trans (heq.symm.trans hr2.symm)
    · funext a; simp [ucwMemPre4, memEval, hs0, MachineState.getMem_setPC, MachineState.getMem_setReg]
    · simp [ucwSymPre4.res, E.eval, BitVec.add_assoc]
  rw [hu_match] at hst4_img
  set t := (t0.setReg .x1 (s.getReg .x1)).setPC (s.getReg .x1 &&& ~~~1#64) with ht
  have hst_full : Steps image s k k t :=
    Steps.of_eq ((Steps.of_eq hst4_img rfl rfl).trans hst_tail) (by omega) (by omega)
  refine ⟨t, k, hk, hst_full, rfl, ?_, ?_, ?_, ?_⟩
  · rw [ht, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
    exact ht_x5.trans hu0_x5
  · intro i hi; rw [ht, MachineState.getMem_setPC, MachineState.getMem_setReg]; exact ht0mem i hi
  · intro r hr; rw [ht, MachineState.getReg_setPC]
    by_cases h1 : r = .x1
    · subst h1; exact MachineState.getReg_setReg_eq (by decide)
    · rw [MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm h1), ht0reg r hr, hs0,
        MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm h1)]
  · intro a ha; rw [ht, MachineState.getMem_setPC, MachineState.getMem_setReg]
    simpa [hs0, MachineState.getMem_setPC, MachineState.getMem_setReg] using ht0memo a ha

/-! ### Compact Arithmetic, Address, and Header-Packing Lemmas -/

theorem bgsSh_eq_divu (ri : Nat) (hri : ri < 12) :
    rv64_divu (BitVec.ofNat 64 ri + 9#64) 10#64 = BitVec.ofNat 64 (bgsSh ri) := by
  rcases (show ri = 0 ∨ ri = 1 ∨ ri = 2 ∨ ri = 3 ∨ ri = 4 ∨ ri = 5 ∨
      ri = 6 ∨ ri = 7 ∨ ri = 8 ∨ ri = 9 ∨ ri = 10 ∨ ri = 11 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem packHdr0_bgs_golf (kind ri idx d : Nat)
    (hkind : kind < 16) (hri : ri < 16) (hidx : idx < 4096) (hd : d < 32) :
    ((((BitVec.ofNat 64 d <<< 12) ||| BitVec.ofNat 64 idx) <<< 4 |||
      BitVec.ofNat 64 ri) <<< 12) ||| BitVec.ofNat 64 (kind * 256) =
      packHdr0 0 kind ri idx d 0 0 := by
  have h1 : BitVec.ofNat 64 idx ||| (BitVec.ofNat 64 d <<< 12) = BitVec.ofNat 64 (idx + d * 2 ^ 12) :=
    bv_or_shift_eq_add hidx (by decide) (by omega)
  have h2 : (BitVec.ofNat 64 d <<< 12) ||| BitVec.ofNat 64 idx = BitVec.ofNat 64 (idx + d * 2 ^ 12) := by
    rw [BitVec.or_comm]; exact h1
  rw [h2]
  have h3 : BitVec.ofNat 64 ri ||| (BitVec.ofNat 64 (idx + d * 2 ^ 12) <<< 4) =
      BitVec.ofNat 64 (ri + (idx + d * 2 ^ 12) * 2 ^ 4) :=
    bv_or_shift_eq_add hri (by decide) (by omega)
  rw [BitVec.or_comm _ (BitVec.ofNat 64 ri), h3]
  have h4 : BitVec.ofNat 64 (kind * 256) |||
      (BitVec.ofNat 64 (ri + (idx + d * 2 ^ 12) * 2 ^ 4) <<< 12) =
      BitVec.ofNat 64 (kind * 256 + (ri + (idx + d * 2 ^ 12) * 2 ^ 4) * 2 ^ 12) :=
    bv_or_shift_eq_add (by omega) (by decide) (by
      have : (ri + (idx + d * 2 ^ 12) * 2 ^ 4) * 2 ^ 12 < 2 ^ 33 := by omega
      exact lt_trans this (by decide))
  rw [BitVec.or_comm, h4]
  unfold packHdr0
  apply congrArg (BitVec.ofNat 64)
  rw [Nat.mod_eq_of_lt hkind, Nat.mod_eq_of_lt hri, Nat.mod_eq_of_lt hidx, Nat.mod_eq_of_lt hd]
  simp; ring

theorem packHdr0_bgs_golf_guard (ri idx d : Nat) (hri : ri < 16) (hidx : idx < 4096) (hd : d < 32) :
    (((BitVec.ofNat 64 idx ||| (BitVec.ofNat 64 d <<< 12)) <<< 4 |||
      BitVec.ofNat 64 ri) <<< 12) ||| 768#64 =
      packHdr0 0 KIND_BGS_GUARD ri idx d 0 0 := by
  rw [BitVec.or_comm (BitVec.ofNat 64 idx)]
  simpa [KIND_BGS_GUARD] using packHdr0_bgs_golf KIND_BGS_GUARD ri idx d (by decide) hri hidx hd

theorem addr_ri_golf (ri : Nat) (hri : ri < 12) :
    (BitVec.ofNat 64 ri + 512#64) <<< 3 = 0x1000#64 + BitVec.ofNat 64 (8 * ri) := by
  rw [show (512#64 : Word) = BitVec.ofNat 64 512 from rfl, bv_ofNat_add,
    bv_shl_ofNat_eq _ 3 (by decide) (by omega), show (0x1000#64 : Word) = BitVec.ofNat 64 0x1000 from rfl,
    bv_ofNat_add]
  exact congrArg (BitVec.ofNat 64) (by omega)

theorem addr_ri_off_golf (ri off : Nat) (hri : ri < 12) (_hoff : off < 2048) :
    ((BitVec.ofNat 64 ri + 512#64) <<< 3) + BitVec.ofNat 64 off =
      BitVec.ofNat 64 (0x1000 + off) + BitVec.ofNat 64 (8 * ri) := by
  rw [addr_ri_golf ri hri, show (0x1000#64 : Word) = BitVec.ofNat 64 0x1000 from rfl,
    bv_ofNat_add, bv_ofNat_add, bv_ofNat_add]
  exact congrArg (BitVec.ofNat 64) (by omega)

theorem addr_dig_golf (d : Nat) (hd : d < 4) :
    (BitVec.ofNat 64 d + 584#64) <<< 3 = ADDR_BGS_DIGS + BitVec.ofNat 64 (8 * d) := by
  rw [show (584#64 : Word) = BitVec.ofNat 64 584 from rfl, bv_ofNat_add,
    bv_shl_ofNat_eq _ 3 (by decide) (by omega),
    show ADDR_BGS_DIGS = BitVec.ofNat 64 0x1240 from rfl, bv_ofNat_add]
  exact congrArg (BitVec.ofNat 64) (by omega)

theorem addr_chain_golf (ri d : Nat) (hri : ri < 12) (hd : d < 4) :
    ((BitVec.ofNat 64 ri <<< 2) + BitVec.ofNat 64 d + 261#64) <<< 5 =
      ADDR_NARR + BitVec.ofNat 64 (32 * (5 + (4 * ri + d))) := by
  rw [bv_shl_ofNat_eq ri 2 (by decide) (by omega), show (261#64 : Word) = BitVec.ofNat 64 261 from rfl,
    bv_ofNat_add, bv_ofNat_add, bv_shl_ofNat_eq _ 5 (by decide) (by omega),
    show ADDR_NARR = BitVec.ofNat 64 0x2000 from rfl, bv_ofNat_add]
  exact congrArg (BitVec.ofNat 64) (by omega)

theorem addr_merkle_golf (k : Nat) (hk : k < 4) :
    (BitVec.ofNat 64 k + 390#64) <<< 5 = ADDR_NARR + BitVec.ofNat 64 (32 * (134 + k)) := by
  rw [show (390#64 : Word) = BitVec.ofNat 64 390 from rfl, bv_ofNat_add,
    bv_shl_ofNat_eq _ 5 (by decide) (by omega),
    show ADDR_NARR = BitVec.ofNat 64 0x2000 from rfl, bv_ofNat_add]
  exact congrArg (BitVec.ofNat 64) (by omega)

theorem bv_shl1_shr1_of_lt16 (n : Nat) (hn : n < 16) :
    (BitVec.ofNat 64 n <<< 1) >>> 1 = BitVec.ofNat 64 n := by
  rw [bv_shl_ofNat_eq n 1 (by decide) (by omega), bv_shr_ofNat_eq _ 1 (by omega)]
  exact congrArg (BitVec.ofNat 64) (by omega)

theorem bv_lt_zero_of_nat (n : Nat) (hn : n < 2 ^ 63) :
    (BitVec.ofNat 64 n).slt 0#64 = false := by
  have h : (BitVec.ofNat 64 n).toInt = (n : Int) := by
    rw [BitVec.toInt_eq_toNat_cond, bv_ofNat_toNat_of_lt (by omega)]
    rw [if_pos (by omega)]
  simp [BitVec.slt, h]

theorem bv_neg1_slt_zero : (0xffffffffffffffff#64 : Word).slt 0#64 = true := by decide

/-! ### Stack-Frame Predicates (`SavedSlots72` at `sp' + 0..32`, `CurAt` at `sp' + 48..64`) -/

/-- Saved `ra, s0..s3` at `sp' + 0 .. sp' + 32`. -/
def SavedSlots72 (s u : MachineState) (sp' : Word) : Prop :=
  u.getMem sp' = s.getReg .x1 ∧
  u.getMem (sp' + 8#64) = s.getReg .x8 ∧
  u.getMem (sp' + 16#64) = s.getReg .x9 ∧
  u.getMem (sp' + 24#64) = s.getReg .x18 ∧
  u.getMem (sp' + 32#64) = s.getReg .x19

theorem savedSlots72_of_memEqOutside {ranges : List (Nat × Nat)} {s u v : MachineState} {sp' : Word}
    (hsp'Hi : sp'.toNat + 72 ≤ RODATA_LO)
    (hsav : SavedSlots72 s u sp') (hm : MemEqOutside ranges u v)
    (hout : ∀ r ∈ ranges, r.2 ≤ sp'.toNat ∨ sp'.toNat + 40 ≤ r.1) :
    SavedSlots72 s v sp' := by
  have hget : ∀ k < 5, v.getMem (sp' + BitVec.ofNat 64 (8 * k)) = u.getMem (sp' + BitVec.ofNat 64 (8 * k)) := fun k hk => by
    have htn : (sp' + BitVec.ofNat 64 (8 * k)).toNat = sp'.toNat + 8 * k := by
      rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega)]
      exact Nat.mod_eq_of_lt (by unfold RODATA_LO at hsp'Hi; omega)
    exact hm _ fun r hr => by rw [htn]; rcases hout r hr with h | h <;> omega
  exact ⟨(show v.getMem sp' = u.getMem sp' by simpa using hget 0 (by decide)).trans hsav.1,
    (hget 1 (by decide)).trans hsav.2.1, (hget 2 (by decide)).trans hsav.2.2.1,
    (hget 3 (by decide)).trans hsav.2.2.2.1, (hget 4 (by decide)).trans hsav.2.2.2.2⟩

theorem sp_off_toNat {sp' : Word} (hsp'Hi : sp'.toNat + 72 ≤ RODATA_LO) {off : Nat} (hoff : off < 72) :
    (sp' + BitVec.ofNat 64 off).toNat = sp'.toNat + off := by
  rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega)]
  exact Nat.mod_eq_of_lt (by unfold RODATA_LO at hsp'Hi; omega)

theorem sp_off_valid8 {sp' : Word} (hsp'8 : sp'.toNat % 8 = 0) (hsp'Hi : sp'.toNat + 72 ≤ RODATA_LO)
    {off : Nat} (hoff : off ≤ 64) (h8 : off % 8 = 0) :
    accessValid (sp' + BitVec.ofNat 64 off) 8 = true :=
  accessValid_of_nat _ 8
    (by rw [sp_off_toNat hsp'Hi (by omega)]; unfold RODATA_LO MEMORY_BYTES at *; omega)
    (by rw [sp_off_toNat hsp'Hi (by omega)]; omega)

/-- Current 129-bit node stored in stack slots `sp' + 48 .. sp' + 64`. -/
def CurAt (u : MachineState) (sp' : Word) (cur : Node) : Prop :=
  u.getMem (sp' + 48#64) = nodeLo0 cur ∧
  u.getMem (sp' + 56#64) = nodeLo1 cur ∧
  u.getMem (sp' + 64#64) = BitVec.ofNat 64 (nodeHiBit cur)

theorem curAt_of_memEqOutside {ranges : List (Nat × Nat)} {u v : MachineState} {sp' : Word} {cur : Node}
    (hsp'Hi : sp'.toNat + 72 ≤ RODATA_LO)
    (hcur : CurAt u sp' cur) (hm : MemEqOutside ranges u v)
    (hout : ∀ r ∈ ranges, r.2 ≤ sp'.toNat + 48 ∨ sp'.toNat + 72 ≤ r.1) :
    CurAt v sp' cur := by
  have hget : ∀ off : Nat, 48 ≤ off → off ≤ 64 →
      v.getMem (sp' + BitVec.ofNat 64 off) = u.getMem (sp' + BitVec.ofNat 64 off) := fun off hlo hhi =>
    hm _ fun r hr => by rw [sp_off_toNat hsp'Hi (by omega)]; rcases hout r hr with h | h <;> omega
  exact ⟨(hget 48 (by decide) (by decide)).trans hcur.1,
    (hget 56 (by decide) (by decide)).trans hcur.2.1,
    (hget 64 (by decide) (by decide)).trans hcur.2.2⟩

theorem sp40_of_memEqOutside {ranges : List (Nat × Nat)} {u v : MachineState} {sp' : Word}
    (hsp'Hi : sp'.toNat + 72 ≤ RODATA_LO)
    (hm : MemEqOutside ranges u v)
    (hout : ∀ r ∈ ranges, r.2 ≤ sp'.toNat + 40 ∨ sp'.toNat + 48 ≤ r.1) :
    v.getMem (sp' + 40#64) = u.getMem (sp' + 40#64) :=
  hm _ fun r hr => by rw [sp_off_toNat hsp'Hi (by decide)]; rcases hout r hr with h | h <;> omega

theorem bv_ult3_mul_1536 (k : Nat) (hk : k < 4) :
    (1536#64 : Word) * (if (BitVec.ofNat 64 k).ult 3#64 then 1#64 else 0#64) =
      if k < 3 then 1536#64 else 0#64 := by
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl | rfl <;> decide

end ShrincsGolfCandidate.M167_2832.Machine.GolfBgsVerifyHelpers
