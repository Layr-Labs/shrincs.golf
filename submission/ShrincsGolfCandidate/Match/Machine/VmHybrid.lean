import ShrincsGolfCandidate.Match.Machine.ImgSign
import ShrincsGolfCandidate.Match.Machine.VmSafe
import ShrincsGolfCandidate.S2795.Machine.Defs
import ShrincsGolfCandidate.S2795.Machine.TreeLeafBlocks

/-!
# Hybrid Bytecode VM Simulation Framework (`VmHybrid.lean`)

Provides:
1. `coldSignImage`, which masks all code below `SG_PC_COLD_BASE` (`0x23b8`) to illegal
   instruction `0#32`, so any `SafeSteps coldSignImage` automatically proves every fetched PC
   is `≥ SG_PC_COLD_BASE` and matches `coldSgCode`.
2. `HybridSimRun0` and `HybridSimRun`, matching `SafeSimRun`'s `ExecCost` API where:
   - `maxSteps` bounds **host execution steps** (`30 * k` for cold steps, `30` for cold HASH,
     `c_nat.steps + 32` for native calls), guaranteeing `fuel = CYCLE_LIMIT` never runs out.
   - `c.cycles` bounds **host cycles** (`30 * k` for cold steps,
     `30 + ORACLE_QUERY_RISCV_CYCLES * q.blocks` for cold HASH, `c_nat.cycles + 32` for native calls).
   - `c.blocks` and `c.calls` match exact oracle compressions and calls.
3. One-line lifting from `SafeSimRun coldSignImage` (`HybridSimRun.of_safeSimRun`) and one-line
   native escape adapter (`HybridSimRun.of_native`).
-/

namespace ShrincsGolfCandidate.S2769.Machine.VmHybrid

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM)
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine ShrincsGolfCandidate.S2795.Machine.Img ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2769.Machine
open ShrincsGolfCandidate.S2769.Machine.VmSafe
open ShrincsGolfCandidate.S2795.Machine.TreeT

macro "oblwSafe" : tactic => `(tactic| (
  repeat' with_reducible apply And.intro
  all_goals first
    | exact True.intro
    | (apply safeAccessValid_of_nat <;> [natw; natw; (dsimp only [SafeWord, VM_LO, VM_HI] at *; natw)] <;> omega)
    | (intro h; have h' := congrArg BitVec.toNat h; natw at h'; omega)))

theorem safeCall_step {image : Image} {p tgt : Word} (hc : CallAt image p tgt) (s : MachineState) (hpc : s.pc = p) :
    ∃ t, SafeSteps image s 1 1 t ∧ t.pc = tgt ∧ t.getReg .x1 &&& ~~~1#64 = p + 4#64 ∧ RegsPreserved [.x1] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  obtain ⟨w, off, hw, hd, ht⟩ := hc
  have hf : fetch image s = some (.base (.JAL .x1 off)) := by
    rw [CodeAt.fetch_at hw 0 w rfl s (hpc.trans (BitVec.add_zero p).symm), hd]
  refine ⟨_, SafeSteps.of_jal_ra hf, by change s.pc + signExtend21 off = tgt; rw [hpc]; exact ht,
    by rw [jal_getReg_x1, hpc]; exact bv_ret_align hw 1, fun r hr => jal_getReg_ne s _ _ (by simpa using hr), jal_getMem s _ _⟩

set_option maxRecDepth 8000
set_option maxHeartbeats 400000
set_option linter.unusedSimpArgs false

/-! ### Part 1: Masked cold image `coldSignImage` -/

abbrev PC_SG_VM_NATIVE_RET : Word := SG_PC_VM_NATIVE_RET
abbrev SG_COLD_IDX : Nat := 1414

theorem sg_cold_idx_eq : (SG_PC_COLD_BASE.toNat - 0x1000) / 4 = SG_COLD_IDX := by decide
theorem decode_zero_none : decodeInstruction 0#32 = none := by decide

/-- Mask all code words below `SG_PC_COLD_BASE` to `0#32` (invalid instruction). -/
def coldSignImage : Image :=
  ⟨List.replicate SG_COLD_IDX 0#32 ++ coldSgCode, sgData⟩

theorem signCode_eq_hyb_append_cold :
    signImage.code = hybridSignImage.code ++ coldSgCode := by
  change vmSgCode ++ (natSgCode ++ coldSgCode) = (vmSgCode ++ natSgCode) ++ coldSgCode
  rw [List.append_assoc]

theorem hybridSignCode_len : hybridSignImage.code.length = SG_COLD_IDX := by decide +kernel
theorem coldSgCode_len : coldSgCode.length = 1409 := by decide +kernel

theorem coldSignImage_len : coldSignImage.code.length = signImage.code.length := by
  rw [signCode_eq_hyb_append_cold]
  simp [coldSignImage, hybridSignCode_len]

/-- Any valid fetch from `coldSignImage` is automatically at `pc ≥ SG_PC_COLD_BASE`
    and fetches the exact corresponding word from `coldSgCode`. -/
theorem fetch_cold_spec {s : MachineState} {i : Instruction}
    (hf : fetch coldSignImage s = some i) :
    SG_PC_COLD_BASE.toNat ≤ s.pc.toNat ∧
    s.pc.toNat % 4 = 0 ∧
    ∃ idx w, idx = (s.pc.toNat - SG_PC_COLD_BASE.toNat) / 4 ∧
      idx < coldSgCode.length ∧
      coldSgCode[idx]? = some w ∧
      decodeInstruction w = some i ∧
      fetch signImage s = some i := by
  unfold Riscv.fetch at hf
  split_ifs at hf with hpc
  · set j := (s.pc.toNat - 0x1000) / 4
    have hpc_eq : s.pc.toNat = 0x1000 + 4 * j := by omega
    by_cases hlt : j < SG_COLD_IDX
    · have hget : coldSignImage.code[j]? = some 0#32 := by
        simp [coldSignImage, List.getElem?_append_left, hlt]
      rw [hget] at hf
      simp [decode_zero_none] at hf
    · have hge : SG_COLD_IDX ≤ j := Nat.le_of_not_lt hlt
      have hcb : SG_PC_COLD_BASE.toNat = 0x1000 + 4 * SG_COLD_IDX := by decide
      have hget : coldSignImage.code[j]? = coldSgCode[j - SG_COLD_IDX]? := by
        simp [coldSignImage, List.getElem?_append_right, hge]
      rw [hget] at hf
      cases hw : coldSgCode[j - SG_COLD_IDX]? with
      | none => rw [hw] at hf; cases hf
      | some w =>
        rw [hw] at hf; dsimp only at hf
        have hlt_c : j - SG_COLD_IDX < coldSgCode.length := by
          by_contra h
          rw [List.getElem?_eq_none (Nat.not_lt.mp h)] at hw; cases hw
        have hidx : j - SG_COLD_IDX = (s.pc.toNat - SG_PC_COLD_BASE.toNat) / 4 := by omega
        refine ⟨by omega, hpc.2, j - SG_COLD_IDX, w, hidx, hlt_c, hw, hf, ?_⟩
        unfold Riscv.fetch
        rw [if_pos hpc, signCode_eq_hyb_append_cold]
        have hget2 : (hybridSignImage.code ++ coldSgCode)[j]? = coldSgCode[j - SG_COLD_IDX]? := by
          rw [List.getElem?_append_right (by rw [hybridSignCode_len]; exact hge), hybridSignCode_len]
        rw [hget2, hw]; exact hf

/-- Lift any `CodeAt signImage base code` with `base ≥ SG_PC_COLD_BASE` to `CodeAt coldSignImage`. -/
theorem codeAt_cold {base : Word} {code : List (BitVec 32)}
    (hc : CodeAt signImage base code) (hge : SG_PC_COLD_BASE.toNat ≤ base.toNat := by decide) :
    CodeAt coldSignImage base code := by
  obtain ⟨h1, h2, h3, h4⟩ := hc
  have hcb : SG_PC_COLD_BASE.toNat = 0x1000 + 4 * SG_COLD_IDX := by decide
  have hj : SG_COLD_IDX ≤ (base.toNat - 0x1000) / 4 := by omega
  refine ⟨h1, h2, h3, ?_⟩
  rw [signCode_eq_hyb_append_cold] at h4
  have hd1 : (hybridSignImage.code ++ coldSgCode).drop ((base.toNat - 0x1000) / 4) =
      coldSgCode.drop ((base.toNat - 0x1000) / 4 - SG_COLD_IDX) := by
    rw [List.drop_append, hybridSignCode_len, List.drop_eq_nil_of_le (by rw [hybridSignCode_len]; exact hj), List.nil_append]
  have hd2 : coldSignImage.code.drop ((base.toNat - 0x1000) / 4) =
      coldSgCode.drop ((base.toNat - 0x1000) / 4 - SG_COLD_IDX) := by
    simp only [coldSignImage]
    rw [List.drop_append, List.length_replicate, List.drop_eq_nil_of_le (by simp [hj]), List.nil_append]
  rw [hd2, ← hd1]; exact h4

/-! ### Part 2: Guest state after a native escape call -/

def nativeInRegs : List Reg := [.x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x24]
def nativeOutRegs : List Reg := [.x10, .x11, .x12, .x17]

/-- Resulting guest state after a native call from `s` finishes in native state `t_nat`. -/
def guestAfterNative (s t_nat : MachineState) : MachineState :=
  { regs := fun r => if r ∈ nativeOutRegs then t_nat.getReg r else s.getReg r
    mem  := fun a => if safeWordBool a then t_nat.getMem a else s.getMem a
    pc   := s.getReg .x1 &&& ~~~1#64 }

@[simp] theorem guestAfterNative_pc (s t_nat : MachineState) :
    (guestAfterNative s t_nat).pc = s.getReg .x1 &&& ~~~1#64 := rfl

theorem guestAfterNative_getReg_out (s t_nat : MachineState) {r : Reg} (hr : r ∈ nativeOutRegs) :
    (guestAfterNative s t_nat).getReg r = t_nat.getReg r := by
  have hne : r ≠ .x0 := by
    simp only [nativeOutRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide
  simp [MachineState.getReg, hne, guestAfterNative, hr]

theorem guestAfterNative_getReg_other (s t_nat : MachineState) {r : Reg} (hr : r ∉ nativeOutRegs) :
    (guestAfterNative s t_nat).getReg r = s.getReg r := by
  by_cases h0 : r = .x0
  · subst h0; rfl
  · simp [MachineState.getReg, h0, guestAfterNative, hr]

theorem guestAfterNative_regsPreserved (s t_nat : MachineState) (clob : List Reg)
    (hclob : ∀ r ∈ nativeOutRegs, r ∈ clob) :
    RegsPreserved clob s (guestAfterNative s t_nat) := by
  intro r hr
  exact guestAfterNative_getReg_other s t_nat fun hm => hr (hclob r hm)

theorem guestAfterNative_getMem_safe (s t_nat : MachineState) {a : Word} (ha : SafeWord a) :
    (guestAfterNative s t_nat).getMem a = t_nat.getMem a := by
  simp [MachineState.getMem, guestAfterNative, safeWordBool_iff.mpr ha]

theorem guestAfterNative_getMem_unsafe (s t_nat : MachineState) {a : Word} (ha : ¬SafeWord a) :
    (guestAfterNative s t_nat).getMem a = s.getMem a := by
  have hf : safeWordBool a = false := by
    cases h : safeWordBool a
    · rfl
    · exact absurd (safeWordBool_iff.mp h) ha
  simp [MachineState.getMem, guestAfterNative, hf]

/-- Resulting guest state after a native call from `s` finishes in native state `t_nat`
    (also copying back `s8`/`x24` for `fold_buf`). -/
def guestAfterNativeS8 (s t_nat : MachineState) : MachineState :=
  { regs := fun r => if r ∈ nativeOutRegs ∨ r = .x24 then t_nat.getReg r else s.getReg r
    mem  := fun a => if safeWordBool a then t_nat.getMem a else s.getMem a
    pc   := s.getReg .x1 &&& ~~~1#64 }

theorem guestAfterNativeS8_eq (s t_nat : MachineState) (h24 : t_nat.getReg .x24 = s.getReg .x24) :
    guestAfterNativeS8 s t_nat = guestAfterNative s t_nat := by
  apply MachineState.ext'
  · funext r
    simp only [guestAfterNativeS8, guestAfterNative]
    by_cases h24r : r = .x24
    · subst h24r
      have hnot : Reg.x24 ∉ nativeOutRegs := by decide
      simp [hnot, h24]
    · simp [h24r]
  all_goals rfl

@[simp] theorem guestAfterNativeS8_pc (s t_nat : MachineState) :
    (guestAfterNativeS8 s t_nat).pc = s.getReg .x1 &&& ~~~1#64 := rfl

theorem guestAfterNativeS8_getReg_out (s t_nat : MachineState) {r : Reg} (hr : r ∈ nativeOutRegs ∨ r = .x24) :
    (guestAfterNativeS8 s t_nat).getReg r = t_nat.getReg r := by
  have hne : r ≠ .x0 := by
    rcases hr with hr | rfl
    · simp only [nativeOutRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl <;> decide
    · decide
  simp [MachineState.getReg, hne, guestAfterNativeS8, hr]

theorem guestAfterNativeS8_getReg_other (s t_nat : MachineState) {r : Reg} (hr : r ∉ nativeOutRegs ∧ r ≠ .x24) :
    (guestAfterNativeS8 s t_nat).getReg r = s.getReg r := by
  by_cases h0 : r = .x0
  · subst h0; rfl
  · simp [MachineState.getReg, h0, guestAfterNativeS8, hr.1, hr.2]

theorem guestAfterNativeS8_regsPreserved (s t_nat : MachineState) (clob : List Reg)
    (hclob : ∀ r, (r ∈ nativeOutRegs ∨ r = .x24) → r ∈ clob) :
    RegsPreserved clob s (guestAfterNativeS8 s t_nat) := by
  intro r hr
  exact guestAfterNativeS8_getReg_other s t_nat ⟨fun hm => hr (hclob r (Or.inl hm)), fun hm => hr (hclob r (Or.inr hm))⟩

theorem guestAfterNativeS8_memEqOutside (s h_nat t_nat : MachineState) (rs : List (Nat × Nat))
    (hs : ∀ a : Word, SafeWord a → h_nat.getMem a = s.getMem a)
    (hm : MemEqOutside rs h_nat t_nat) :
    MemEqOutside rs s (guestAfterNativeS8 s t_nat) := by
  intro a ha
  by_cases hsa : SafeWord a
  · simp only [MachineState.getMem, guestAfterNativeS8, safeWordBool_iff.mpr hsa, ↓reduceIte]
    exact (hm a ha).trans (hs a hsa)
  · have hf : safeWordBool a = false := by
      cases h : safeWordBool a
      · rfl
      · exact absurd (safeWordBool_iff.mp h) hsa
    simp only [MachineState.getMem, guestAfterNativeS8, hf, Bool.false_eq_true, ↓reduceIte]

theorem guestAfterNative_memEqOutside (s h_nat t_nat : MachineState) (rs : List (Nat × Nat))
    (hs : ∀ a : Word, SafeWord a → h_nat.getMem a = s.getMem a)
    (hm : MemEqOutside rs h_nat t_nat) :
    MemEqOutside rs s (guestAfterNative s t_nat) := by
  intro a ha
  by_cases hsa : SafeWord a
  · rw [guestAfterNative_getMem_safe s t_nat hsa, hm a ha, hs a hsa]
  · exact guestAfterNative_getMem_unsafe s t_nat hsa

theorem guestAfterNative_ret (s h_nat t_nat : MachineState) (clob : List Reg) (rs : List (Nat × Nat))
    (hclob : ∀ r ∈ nativeOutRegs, r ∈ clob)
    (hs : ∀ a : Word, SafeWord a → h_nat.getMem a = s.getMem a)
    (hm : MemEqOutside rs h_nat t_nat) :
    Ret s (guestAfterNative s t_nat) clob rs :=
  ⟨rfl, guestAfterNative_regsPreserved s t_nat clob hclob, guestAfterNative_memEqOutside s h_nat t_nat rs hs hm⟩

/-- Helper: if every range in `rs` is disjoint from `[VM_LO, VM_HI)`, then `MemEqOutside rs`
    preserves all memory inside `[VM_LO, VM_HI)`. -/
theorem memEqOutside_preserves_vm {rs : List (Nat × Nat)} {s t : MachineState}
    (hm : MemEqOutside rs s t)
    (hdisj : ∀ r ∈ rs, r.2 ≤ VM_LO ∨ VM_HI ≤ r.1) :
    ∀ a : Word, ¬SafeWord a → t.getMem a = s.getMem a := by
  intro a hns
  apply hm a
  intro r hr
  have hnot : VM_LO ≤ a.toNat ∧ a.toNat < VM_HI := by
    unfold SafeWord at hns; omega
  rcases hdisj r hr with hlo | hhi
  · exact Or.inr (by omega)
  · exact Or.inl (by omega)

theorem nativeOutRegs_sub_callerClob : ∀ r ∈ nativeOutRegs, r ∈ callerClob := by decide
theorem nativeOutRegs_sub_leafClob : ∀ r ∈ nativeOutRegs, r ∈ leafClob := by decide

theorem pc_hyb_lt_cold {pc : Word} (h : pc.toNat < SG_PC_COLD_BASE.toNat := by decide) :
    pc.toNat < SG_PC_COLD_BASE.toNat := h

/-! ### Part 3: `HybridSimRun0` and `HybridSimRun` -/

/-- Host-step-budgeted, host-cycle-tracking hybrid simulation for `signImage` on `hybridSignImage`. -/
inductive HybridSimRun0 :
    MachineState → {α : Type} → OracleComp HashSpec α → Nat →
    (MachineState → α → ExecCost → Prop) → Prop where
  | of_steps_val {s t : MachineState} {k cyc : Nat} {α : Type}
      (val : α) (h : SafeSteps coldSignImage s k cyc t) :
      HybridSimRun0 s (pure val) (28 * k)
        (fun t' a c => t' = t ∧ a = val ∧ c = ⟨28 * k, 28 * k, 0, 0⟩)
  | of_hash {s : MachineState} {q : Query}
      (hf : fetch coldSignImage s = some (.base .ECALL)) (ht0 : s.getReg .x5 = 0#64)
      (hv : hashArgumentsValid s = true) (hsafe : SafeHash s) (hq : hashInput s = q) :
      HybridSimRun0 s (hQuery q) 28
        (fun t a c => t = writeHash s a ∧ c = ⟨28, 28 + ORACLE_QUERY_RISCV_CYCLES * q.blocks, q.blocks, 1⟩)
  | nativeCall {s : MachineState} {α : Type} {comp : OracleComp HashSpec α}
      {k_nat : Nat} {P : MachineState → α → ExecCost → Prop}
      (hnat : s.pc.toNat < SG_PC_COLD_BASE.toNat)
      (hrun : ∀ (h_nat : MachineState),
        h_nat.pc = s.pc →
        h_nat.getReg .x1 = PC_SG_VM_NATIVE_RET →
        h_nat.getReg .x2 = s.getReg .x2 →
        h_nat.getReg .x3 = s.getReg .x3 →
        h_nat.getReg .x4 = s.getReg .x4 →
        (∀ r ∈ nativeInRegs, h_nat.getReg r = s.getReg r) →
        (∀ a : Word, SafeWord a → h_nat.getMem a = s.getMem a) →
        SimRun0 hybridSignImage h_nat comp k_nat (fun t_nat a c =>
          t_nat.pc = PC_SG_VM_NATIVE_RET ∧
          RegsPreserved callerClob h_nat t_nat ∧
          (∀ a : Word, ¬SafeWord a → t_nat.getMem a = h_nat.getMem a) ∧
          P (guestAfterNative s t_nat) a ⟨c.steps + 24, c.cycles + 24, c.blocks, c.calls⟩)) :
      HybridSimRun0 s comp (k_nat + 24) P
  | nativeCallS8 {s : MachineState} {α : Type} {comp : OracleComp HashSpec α}
      {k_nat : Nat} {P : MachineState → α → ExecCost → Prop}
      (hnat : s.pc.toNat < SG_PC_COLD_BASE.toNat)
      (hrun : ∀ (h_nat : MachineState),
        h_nat.pc = s.pc →
        h_nat.getReg .x1 = PC_SG_VM_NATIVE_RET →
        h_nat.getReg .x2 = s.getReg .x2 →
        h_nat.getReg .x3 = s.getReg .x3 →
        h_nat.getReg .x4 = s.getReg .x4 →
        (∀ r ∈ nativeInRegs, h_nat.getReg r = s.getReg r) →
        (∀ a : Word, SafeWord a → h_nat.getMem a = s.getMem a) →
        SimRun0 hybridSignImage h_nat comp k_nat (fun t_nat a c =>
          t_nat.pc = PC_SG_VM_NATIVE_RET ∧
          RegsPreserved (.x24 :: callerClob) h_nat t_nat ∧
          (∀ a : Word, ¬SafeWord a → t_nat.getMem a = h_nat.getMem a) ∧
          P (guestAfterNativeS8 s t_nat) a ⟨c.steps + 24, c.cycles + 24, c.blocks, c.calls⟩)) :
      HybridSimRun0 s comp (k_nat + 24) P
  | bind_var {s : MachineState} {α β : Type}
      {ideal₁ : OracleComp HashSpec α} {ideal₂ : α → OracleComp HashSpec β}
      {m₁ M : Nat} {m₂ : MachineState → α → ExecCost → Nat}
      {P₁ : MachineState → α → ExecCost → Prop}
      {P₂ : MachineState → α → ExecCost → MachineState → β → ExecCost → Prop}
      (h₁ : HybridSimRun0 s ideal₁ m₁ P₁) (hm : m₁ ≤ M)
      (hbound : ∀ t a c₁, P₁ t a c₁ → c₁.steps ≤ m₁ → c₁.steps + m₂ t a c₁ ≤ M)
      (h₂ : ∀ t a c₁, P₁ t a c₁ → c₁.steps ≤ m₁ →
        HybridSimRun0 t (ideal₂ a) (m₂ t a c₁) (P₂ t a c₁)) :
      HybridSimRun0 s (ideal₁ >>= ideal₂) M
        (fun u b c => ∃ t a c₁ c₂, P₁ t a c₁ ∧ c₁.steps ≤ m₁ ∧
          P₂ t a c₁ u b c₂ ∧ c₂.steps ≤ m₂ t a c₁ ∧ c = c₁.add c₂)
  | ghost {s : MachineState} {α γ : Type} (g0 : γ) {y : OracleComp HashSpec (α × γ)} {m : Nat}
      {P : MachineState → α → ExecCost → Prop}
      (h : HybridSimRun0 s (Prod.fst <$> y) m (fun t a c => P t a c ∧ Out (Prod.fst <$> y) a)) :
      HybridSimRun0 s y m (fun t x c => P t x.1 c ∧ Out y x)
  | conseq {s : MachineState} {α : Type}
      {ideal : OracleComp HashSpec α} {m₁ m₂ : Nat}
      {P₁ P₂ : MachineState → α → ExecCost → Prop}
      (h : HybridSimRun0 s ideal m₁ P₁) (hm : m₁ ≤ m₂)
      (himp : ∀ t a c, P₁ t a c → c.steps ≤ m₁ → P₂ t a c) :
      HybridSimRun0 s ideal m₂ P₂

theorem HybridSimRun0.bind {s : MachineState} {α β : Type}
    {ideal₁ : OracleComp HashSpec α} {ideal₂ : α → OracleComp HashSpec β}
    {m₁ m₂ : Nat}
    {P₁ : MachineState → α → ExecCost → Prop}
    {P₂ : MachineState → α → ExecCost → MachineState → β → ExecCost → Prop}
    (h₁ : HybridSimRun0 s ideal₁ m₁ P₁)
    (h₂ : ∀ t a c₁, P₁ t a c₁ → c₁.steps ≤ m₁ →
      HybridSimRun0 t (ideal₂ a) m₂ (P₂ t a c₁)) :
    HybridSimRun0 s (ideal₁ >>= ideal₂) (m₁ + m₂)
      (fun u b c => ∃ t a c₁ c₂, P₁ t a c₁ ∧ c₁.steps ≤ m₁ ∧
        P₂ t a c₁ u b c₂ ∧ c₂.steps ≤ m₂ ∧ c = c₁.add c₂) :=
  HybridSimRun0.bind_var (m₂ := fun _ _ _ => m₂) h₁ (Nat.le_add_right m₁ m₂)
    (fun _ _ _ _ hst => Nat.add_le_add_right hst m₂) h₂

theorem HybridSimRun0.of_steps {s t : MachineState} {k cyc : Nat}
    (h : SafeSteps coldSignImage s k cyc t) :
    HybridSimRun0 s (pure ()) (28 * k) (fun t' _ c => t' = t ∧ c = ⟨28 * k, 28 * k, 0, 0⟩) :=
  (HybridSimRun0.of_steps_val () h).conseq le_rfl (fun _ _ _ ⟨h1, _, h3⟩ _ => ⟨h1, h3⟩)

theorem HybridSimRun0.steps_then {s t : MachineState} {k cyc : Nat}
    {α : Type} {ideal : OracleComp HashSpec α} {m : Nat}
    {P : MachineState → α → ExecCost → Prop}
    (hs : SafeSteps coldSignImage s k cyc t) (hr : HybridSimRun0 t ideal m P) :
    HybridSimRun0 s ideal (28 * k + m)
      (fun u a c => ∃ c', P u a c' ∧ c'.steps ≤ m ∧ c = (ExecCost.mk (28 * k) (28 * k) 0 0).add c') := by
  have hb := HybridSimRun0.bind (P₂ := fun _ _ _ u a c' => P u a c') (HybridSimRun0.of_steps hs)
    (fun _ _ _ hp _ => hp.1.symm ▸ hr)
  rw [pure_bind] at hb
  exact hb.conseq le_rfl (fun u a c ⟨_, _, c₁, c₂, ⟨_, hc₁⟩, _, hp₂, hst₂, hc⟩ _ =>
    ⟨c₂, hp₂, hst₂, hc₁ ▸ hc⟩)

theorem HybridSimRun0.then_steps_var {s : MachineState}
    {α : Type} {ideal : OracleComp HashSpec α} {m M : Nat}
    {P Q : MachineState → α → ExecCost → Prop}
    (hr : HybridSimRun0 s ideal m P)
    (hs : ∀ t a c, P t a c → c.steps ≤ m →
      ∃ k cyc u, k ≤ M ∧ SafeSteps coldSignImage t k cyc u ∧
        Q u a (c.add ⟨28 * k, 28 * k, 0, 0⟩)) :
    HybridSimRun0 s ideal (m + 28 * M) Q := by
  have hb := HybridSimRun0.bind (P₂ := fun _ a c₁ u a' c₂ => a' = a ∧ Q u a (c₁.add c₂)) hr
    (fun t a c₁ hp hst => by
      obtain ⟨k, cyc, u, hk, hsteps, hq⟩ := hs t a c₁ hp hst
      exact (HybridSimRun0.of_steps_val a hsteps).conseq (Nat.mul_le_mul_left 28 hk)
        (fun u' a' c₂ ⟨hu', ha', hc₂⟩ _ => ⟨ha', hu' ▸ hc₂ ▸ hq⟩))
  rw [bind_pure] at hb
  exact hb.conseq le_rfl (fun u a c ⟨_, a', c₁, c₂, _, _, ⟨ha', hq⟩, _, hc⟩ _ =>
    hc ▸ ha' ▸ hq)

theorem HybridSimRun0.then_steps {s : MachineState}
    {α : Type} {ideal : OracleComp HashSpec α} {m k cyc : Nat}
    {P : MachineState → α → ExecCost → Prop} {f : MachineState → MachineState}
    (hr : HybridSimRun0 s ideal m P)
    (hs : ∀ t a c, P t a c → c.steps ≤ m → SafeSteps coldSignImage t k cyc (f t)) :
    HybridSimRun0 s ideal (m + 28 * k)
      (fun u a c => ∃ t c', P t a c' ∧ c'.steps ≤ m ∧ u = f t ∧ c = c'.add ⟨28 * k, 28 * k, 0, 0⟩) :=
  hr.then_steps_var (M := k) fun t a c hp hst =>
    ⟨k, cyc, f t, le_rfl, hs t a c hp hst, ⟨t, c, hp, hst, rfl, rfl⟩⟩

theorem HybridSimRun0.map {s : MachineState} {α β : Type}
    {ideal : OracleComp HashSpec α} {m : Nat}
    {P : MachineState → α → ExecCost → Prop}
    (hr : HybridSimRun0 s ideal m P) (f : α → β) :
    HybridSimRun0 s (f <$> ideal) m (fun t b c => ∃ a, P t a c ∧ b = f a) := by
  rw [map_eq_bind_pure_comp]
  have hb := HybridSimRun0.bind (P₂ := fun t a _ u b c₂ => u = t ∧ b = f a ∧ c₂ = ⟨0, 0, 0, 0⟩) hr
    (fun t a _ _ _ => HybridSimRun0.of_steps_val (f a) (SafeSteps.refl t))
  exact hb.conseq (by omega) (fun u b c ⟨t, a, c₁, c₂, hp, _, ⟨hu, hb', hc₂⟩, _, hc⟩ _ =>
    ⟨a, hu ▸ (by simpa [ExecCost.add, hc₂] using hc) ▸ hp, hb'⟩)

/-! ### Part 4: `HybridSimRun` (with `Out` tracking) -/

def HybridSimRun (s : MachineState) {α : Type} (ideal : OracleComp HashSpec α) (maxSteps : Nat)
    (Post : MachineState → α → ExecCost → Prop) : Prop :=
  HybridSimRun0 s ideal maxSteps (fun t a c => Post t a c ∧ Out ideal a)

theorem HybridSimRun.conseq {s : MachineState} {α : Type} {ideal : OracleComp HashSpec α}
    {m₁ m₂ : Nat} {P₁ P₂ : MachineState → α → ExecCost → Prop}
    (h : HybridSimRun s ideal m₁ P₁) (hm : m₁ ≤ m₂)
    (himp : ∀ t a c, P₁ t a c → c.steps ≤ m₁ → P₂ t a c) :
    HybridSimRun s ideal m₂ P₂ :=
  HybridSimRun0.conseq h hm fun t a c ⟨hp, ho⟩ hs => ⟨himp t a c hp hs, ho⟩

theorem HybridSimRun.inv {s : MachineState} {α : Type} {ideal : OracleComp HashSpec α} {m : Nat}
    {P : MachineState → α → ExecCost → Prop} {Q : α → Prop}
    (h : HybridSimRun s ideal m P) (hQ : PathInv Q ideal) :
    HybridSimRun s ideal m (fun t a c => P t a c ∧ Q a) :=
  HybridSimRun0.conseq h le_rfl fun _ _ _ hp _ => ⟨⟨hp.1, hp.2 Q hQ⟩, hp.2⟩

theorem HybridSimRun.of_steps {s t : MachineState} {k cyc : Nat}
    (h : SafeSteps coldSignImage s k cyc t) :
    HybridSimRun s (pure ()) (28 * k) (fun t' _ c => t' = t ∧ c = ⟨28 * k, 28 * k, 0, 0⟩) :=
  (HybridSimRun0.of_steps h).conseq le_rfl fun _ _ _ hp _ => ⟨hp, Out.pure ()⟩

theorem HybridSimRun.of_steps_val {s t : MachineState} {k cyc : Nat} {α : Type}
    (val : α) (h : SafeSteps coldSignImage s k cyc t) :
    HybridSimRun s (pure val) (28 * k)
      (fun t' a c => t' = t ∧ a = val ∧ c = ⟨28 * k, 28 * k, 0, 0⟩) :=
  (HybridSimRun0.of_steps_val val h).conseq le_rfl fun _ _ _ hp _ => ⟨hp, hp.2.1 ▸ Out.pure val⟩

theorem HybridSimRun.steps_then {s t : MachineState} {k cyc : Nat}
    {α : Type} {ideal : OracleComp HashSpec α} {m : Nat}
    {P : MachineState → α → ExecCost → Prop}
    (hs : SafeSteps coldSignImage s k cyc t) (hr : HybridSimRun t ideal m P) :
    HybridSimRun s ideal (28 * k + m)
      (fun u a c => ∃ c', P u a c' ∧ c'.steps ≤ m ∧ c = (ExecCost.mk (28 * k) (28 * k) 0 0).add c') :=
  (HybridSimRun0.steps_then hs hr).conseq le_rfl fun _ _ _ ⟨c', ⟨hp, ho⟩, h1, h2⟩ _ => ⟨⟨c', hp, h1, h2⟩, ho⟩

theorem HybridSimRun.steps_run {s t : MachineState} {k cyc m M : Nat}
    {α : Type} {ideal : OracleComp HashSpec α} {P : MachineState → α → ExecCost → Prop}
    (hs : SafeSteps coldSignImage s k cyc t)
    (hr : HybridSimRun t ideal m (fun u a c => P u a ((ExecCost.mk (28 * k) (28 * k) 0 0).add c)))
    (hM : 28 * k + m ≤ M) : HybridSimRun s ideal M P :=
  (hr.steps_then hs).conseq hM fun _ _ _ ⟨_, hp, _, hc⟩ _ => hc ▸ hp

theorem HybridSimRun.then_steps_var {s : MachineState} {α : Type}
    {ideal : OracleComp HashSpec α} {m M : Nat}
    {P Q : MachineState → α → ExecCost → Prop}
    (hr : HybridSimRun s ideal m P)
    (hs : ∀ t a c, P t a c → c.steps ≤ m →
      ∃ k cyc u, k ≤ M ∧ SafeSteps coldSignImage t k cyc u ∧
        Q u a (c.add ⟨28 * k, 28 * k, 0, 0⟩)) :
    HybridSimRun s ideal (m + 28 * M) Q :=
  HybridSimRun0.then_steps_var hr fun t a c ⟨hp, ho⟩ hs' =>
    let ⟨k, cyc, u, hk, hst, hq⟩ := hs t a c hp hs'
    ⟨k, cyc, u, hk, hst, hq, ho⟩

theorem HybridSimRun.then_steps {s : MachineState} {α : Type}
    {ideal : OracleComp HashSpec α} {m k cyc : Nat}
    {P : MachineState → α → ExecCost → Prop} {f : MachineState → MachineState}
    (hr : HybridSimRun s ideal m P)
    (hs : ∀ t a c, P t a c → c.steps ≤ m → SafeSteps coldSignImage t k cyc (f t)) :
    HybridSimRun s ideal (m + 28 * k)
      (fun u a c => ∃ t c', P t a c' ∧ c'.steps ≤ m ∧ u = f t ∧ c = c'.add ⟨28 * k, 28 * k, 0, 0⟩) :=
  (HybridSimRun0.then_steps hr fun t a c hp hs' => hs t a c hp.1 hs').conseq le_rfl
    fun _ _ _ ⟨t, c', ⟨hp, ho⟩, h1, h2, h3⟩ _ => ⟨⟨t, c', hp, h1, h2, h3⟩, ho⟩

theorem HybridSimRun.bind_var {s : MachineState} {α β : Type}
    {ideal₁ : OracleComp HashSpec α} {ideal₂ : α → OracleComp HashSpec β}
    {m₁ M : Nat} {m₂ : MachineState → α → ExecCost → Nat}
    {P₁ : MachineState → α → ExecCost → Prop}
    {P₂ : MachineState → α → ExecCost → MachineState → β → ExecCost → Prop}
    (h₁ : HybridSimRun s ideal₁ m₁ P₁) (hm : m₁ ≤ M)
    (hbound : ∀ t a c₁, P₁ t a c₁ → c₁.steps ≤ m₁ → c₁.steps + m₂ t a c₁ ≤ M)
    (h₂ : ∀ t a c₁, P₁ t a c₁ → c₁.steps ≤ m₁ →
      HybridSimRun t (ideal₂ a) (m₂ t a c₁) (P₂ t a c₁)) :
    HybridSimRun s (ideal₁ >>= ideal₂) M
      (fun u b c => ∃ t a c₁ c₂, P₁ t a c₁ ∧ c₁.steps ≤ m₁ ∧
        P₂ t a c₁ u b c₂ ∧ c₂.steps ≤ m₂ t a c₁ ∧ c = c₁.add c₂) :=
  (HybridSimRun0.bind_var h₁ hm (fun t a c₁ hp hs => hbound t a c₁ hp.1 hs)
    (fun t a c₁ hp hs => h₂ t a c₁ hp.1 hs)).conseq le_rfl
    fun _ _ _ ⟨t, a, c₁, c₂, ⟨hp₁, ho₁⟩, hs₁, ⟨hp₂, ho₂⟩, hs₂, hc⟩ _ =>
      ⟨⟨t, a, c₁, c₂, hp₁, hs₁, hp₂, hs₂, hc⟩, ho₁.bind ho₂⟩

theorem HybridSimRun.bind {s : MachineState} {α β : Type}
    {ideal₁ : OracleComp HashSpec α} {ideal₂ : α → OracleComp HashSpec β}
    {m₁ m₂ : Nat}
    {P₁ : MachineState → α → ExecCost → Prop}
    {P₂ : MachineState → α → ExecCost → MachineState → β → ExecCost → Prop}
    (h₁ : HybridSimRun s ideal₁ m₁ P₁)
    (h₂ : ∀ t a c₁, P₁ t a c₁ → c₁.steps ≤ m₁ →
      HybridSimRun t (ideal₂ a) m₂ (P₂ t a c₁)) :
    HybridSimRun s (ideal₁ >>= ideal₂) (m₁ + m₂)
      (fun u b c => ∃ t a c₁ c₂, P₁ t a c₁ ∧ c₁.steps ≤ m₁ ∧
        P₂ t a c₁ u b c₂ ∧ c₂.steps ≤ m₂ ∧ c = c₁.add c₂) :=
  (HybridSimRun0.bind h₁ fun t a c₁ hp hst => h₂ t a c₁ hp.1 hst).conseq le_rfl
    fun _ _ _ ⟨t, a, c₁, c₂, ⟨hp₁, ho₁⟩, hs₁, ⟨hp₂, ho₂⟩, hs₂, hc⟩ _ =>
      ⟨⟨t, a, c₁, c₂, hp₁, hs₁, hp₂, hs₂, hc⟩, ho₁.bind ho₂⟩

theorem HybridSimRun.bind_flat {s : MachineState} {α β : Type}
    {ideal₁ : OracleComp HashSpec α} {ideal₂ : α → OracleComp HashSpec β}
    {m₁ m₂ : Nat}
    {P₁ : MachineState → α → ExecCost → Prop} {Q : MachineState → β → ExecCost → Prop}
    (h₁ : HybridSimRun s ideal₁ m₁ P₁)
    (h₂ : ∀ t a c₁, P₁ t a c₁ → c₁.steps ≤ m₁ →
      HybridSimRun t (ideal₂ a) m₂ (fun u b c₂ => Q u b (c₁.add c₂))) :
    HybridSimRun s (ideal₁ >>= ideal₂) (m₁ + m₂) Q :=
  (h₁.bind h₂).conseq le_rfl fun _ _ _ ⟨_, _, _, _, _, _, hq, _, hc⟩ _ => hc ▸ hq

theorem HybridSimRun.ghost {s : MachineState} {α γ : Type} (g0 : γ)
    {y : OracleComp HashSpec (α × γ)} {m : Nat} {P : MachineState → α → ExecCost → Prop}
    (h : HybridSimRun s (Prod.fst <$> y) m P) :
    HybridSimRun s y m (fun t x c => P t x.1 c) :=
  HybridSimRun0.ghost g0 h

theorem HybridSimRun.map {s : MachineState} {α β : Type}
    {ideal : OracleComp HashSpec α} {m : Nat}
    {P : MachineState → α → ExecCost → Prop}
    (hr : HybridSimRun s ideal m P) (f : α → β) :
    HybridSimRun s (f <$> ideal) m (fun t b c => ∃ a, P t a c ∧ b = f a) :=
  (HybridSimRun0.map hr f).conseq le_rfl fun _ _ _ ⟨a, ⟨hp, ho⟩, hf⟩ _ =>
    ⟨⟨a, hp, hf⟩, by rw [map_eq_bind_pure_comp]; exact hf ▸ Out.bind ho (Out.pure (f a))⟩

theorem HybridSimRun.seqM_run {α : Type} {f : Nat → OracleComp HashSpec α} {m K B : Nat}
    {I : Nat → List α → MachineState → Prop}
    (hstep : ∀ i xs s, I i xs s →
      HybridSimRun s (f i) m fun t a c => I (i + 1) (xs ++ [a]) t ∧ Cost c K B) :
    ∀ n i xs s, I i xs s →
      HybridSimRun s (seqM f n i) (n * m) fun t ys c => I (i + n) (xs ++ ys) t ∧ Cost c (n * K) (n * B) := by
  intro n
  induction n with
  | zero =>
    intro i xs s hI
    exact (HybridSimRun.of_steps_val [] (SafeSteps.refl s)).conseq (by omega)
      fun t ys c ⟨ht, hys, hc⟩ _ => by
        subst ht; subst hys; subst hc
        exact ⟨by simpa using hI, ⟨by simp, by simp⟩⟩
  | succ n ih =>
    intro i xs s hI
    change HybridSimRun s (f i >>= fun a => seqM f n (i + 1) >>= fun ys => pure (a :: ys)) _ _
    refine ((hstep i xs s hI).bind_flat (m₂ := n * m) (fun t a c₁ ⟨hI', hc₁⟩ _ => ?_)).conseq
      (by rw [Nat.succ_mul, Nat.add_comm]) (fun _ _ _ h _ => h)
    refine ((ih (i + 1) (xs ++ [a]) t hI').bind_flat (m₂ := 0) (fun u ys c₂ ⟨hI'', hc₂⟩ _ => ?_)).conseq
      (by omega) (fun _ _ _ h _ => h)
    exact (HybridSimRun.of_steps_val (a :: ys) (SafeSteps.refl u)).conseq (by omega)
      fun v zs c₃ ⟨hv, hzs, hc₃⟩ _ => by
        subst hv; subst hzs; subst hc₃
        refine ⟨by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm, List.append_assoc] using hI'', ?_⟩
        refine ⟨?_, ?_⟩
        · have h1 := hc₁.1; have h2 := hc₂.1
          simp only [ExecCost.add, Nat.add_zero, Nat.mul_add, Nat.succ_mul]; omega
        · have h1 := hc₁.2; have h2 := hc₂.2
          simp only [ExecCost.add]
          rw [Nat.succ_mul]; omega

theorem HybridSimRun.seqM_run' {α : Type} {f : Nat → OracleComp HashSpec α} {m K B : Nat}
    {I : Nat → List α → MachineState → Prop} {N : Nat}
    (hstep : ∀ i xs s, i < N → I i xs s →
      HybridSimRun s (f i) m fun t a c => I (i + 1) (xs ++ [a]) t ∧ Cost c K B) :
    ∀ n i xs s, i + n ≤ N → I i xs s →
      HybridSimRun s (seqM f n i) (n * m) fun t ys c => I (i + n) (xs ++ ys) t ∧ Cost c (n * K) (n * B) := by
  intro n
  induction n with
  | zero =>
    intro i xs s _ hI
    exact (HybridSimRun.of_steps_val [] (SafeSteps.refl s)).conseq (by omega)
      fun t ys c ⟨ht, hys, hc⟩ _ => by
        subst ht; subst hys; subst hc
        exact ⟨by simpa using hI, ⟨by simp, by simp⟩⟩
  | succ n ih =>
    intro i xs s hle hI
    change HybridSimRun s (f i >>= fun a => seqM f n (i + 1) >>= fun ys => pure (a :: ys)) _ _
    refine ((hstep i xs s (by omega) hI).bind_flat (m₂ := n * m) (fun t a c₁ ⟨hI', hc₁⟩ _ => ?_)).conseq
      (by rw [Nat.succ_mul, Nat.add_comm]) (fun _ _ _ h _ => h)
    refine ((ih (i + 1) (xs ++ [a]) t (by omega) hI').bind_flat (m₂ := 0) (fun u ys c₂ ⟨hI'', hc₂⟩ _ => ?_)).conseq
      (by omega) (fun _ _ _ h _ => h)
    exact (HybridSimRun.of_steps_val (a :: ys) (SafeSteps.refl u)).conseq (by omega)
      fun v zs c₃ ⟨hv, hzs, hc₃⟩ _ => by
        subst hv; subst hzs; subst hc₃
        refine ⟨by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm, List.append_assoc] using hI'', ?_⟩
        refine ⟨?_, ?_⟩
        · have h1 := hc₁.1; have h2 := hc₂.1
          simp only [ExecCost.add, Nat.add_zero, Nat.mul_add, Nat.succ_mul]; omega
        · have h1 := hc₁.2; have h2 := hc₂.2
          simp only [ExecCost.add]
          rw [Nat.succ_mul]; omega

/-- Generic wrapper turning any native `SimRun hybridSignImage` with `Ret` + safe ranges
    into a `HybridSimRun`! -/
theorem HybridSimRun.of_hash {s : MachineState} {q : Query}
    (hf : fetch coldSignImage s = some (.base .ECALL)) (ht0 : s.getReg .x5 = 0#64)
    (hv : hashArgumentsValid s = true) (hsafe : SafeHash s) (hq : hashInput s = q) :
    HybridSimRun s (hQuery q) 28
      (fun t a c => t = writeHash s a ∧ c = ⟨28, 28 + ORACLE_QUERY_RISCV_CYCLES * q.blocks, q.blocks, 1⟩) :=
  (HybridSimRun0.of_hash hf ht0 hv hsafe hq).conseq le_rfl fun _ a _ hp _ => ⟨hp, fun _ hP => hP a⟩

theorem HybridSimRun.of_safeSimRun0 {s : MachineState} {α : Type} {ideal : OracleComp HashSpec α} {m : Nat}
    {P : MachineState → α → ExecCost → Prop}
    (h : SafeSimRun0 coldSignImage s ideal m P) :
    HybridSimRun0 s ideal (28 * m) (fun t a c =>
      ∃ c', P t a c' ∧ c'.steps ≤ m ∧
        c.steps ≤ 28 * c'.steps ∧ c.cycles ≤ 28 * c'.steps + ORACLE_QUERY_RISCV_CYCLES * c'.blocks ∧
        c.blocks = c'.blocks ∧ c.calls = c'.calls) := by
  induction h with
  | of_steps_val val hsteps =>
    exact (HybridSimRun0.of_steps_val val hsteps).conseq le_rfl fun _ _ _ ⟨ht, ha, hc⟩ _ =>
      ⟨_, ⟨ht, ha, rfl⟩, le_rfl, by simp [hc], by simp [hc], by simp [hc], by simp [hc]⟩
  | of_hash hf ht0 hv hsafe hq =>
    exact (HybridSimRun0.of_hash hf ht0 hv hsafe hq).conseq (by omega) fun _ _ _ ⟨ht, hc⟩ _ =>
      ⟨_, ⟨ht, rfl⟩, le_rfl, by simp [hc], by simp [hc], by simp [hc], by simp [hc]⟩
  | bind_var h1 hm hbound h2 ih1 ih2 =>
    rename_i s0 α0 β0 ideal₁ ideal₂ m₁ M m₂ P₁ P₂
    let Q₂ : MachineState → α0 → ExecCost → MachineState → β0 → ExecCost → Prop :=
      fun t a c₁ u b c₂ => ∃ c₁' c₂', P₁ t a c₁' ∧ c₁'.steps ≤ m₁ ∧
        c₁.steps ≤ 28 * c₁'.steps ∧ c₁.cycles ≤ 28 * c₁'.steps + ORACLE_QUERY_RISCV_CYCLES * c₁'.blocks ∧
        c₁.blocks = c₁'.blocks ∧ c₁.calls = c₁'.calls ∧
        P₂ t a c₁' u b c₂' ∧ c₂'.steps ≤ m₂ t a c₁' ∧
        c₂.steps ≤ 28 * c₂'.steps ∧ c₂.cycles ≤ 28 * c₂'.steps + ORACLE_QUERY_RISCV_CYCLES * c₂'.blocks ∧
        c₂.blocks = c₂'.blocks ∧ c₂.calls = c₂'.calls
    have hb' := HybridSimRun0.bind_var (P₂ := Q₂)
      (m₂ := fun _ _ c₁ => 28 * M - c₁.steps) ih1 (Nat.mul_le_mul_left 28 hm)
      (fun _ _ c₁ _ hst => by omega)
      (fun t a c₁ ⟨c₁', hp₁, hst₁, hs1, hy1, hb1, hc1⟩ _ =>
        (ih2 t a c₁' hp₁ hst₁).conseq (by have := hbound t a c₁' hp₁ hst₁; omega)
          (fun u b c₂ ⟨c₂', hp₂, hst₂, hs2, hy2, hb2, hc2⟩ _ =>
            ⟨c₁', c₂', hp₁, hst₁, hs1, hy1, hb1, hc1, hp₂, hst₂, hs2, hy2, hb2, hc2⟩))
    exact hb'.conseq le_rfl fun u b c ⟨t, a, c₁, c₂, _, _, ⟨c₁', c₂', hp₁, hst₁, hs1, hy1, hb1, hc1, hp₂, hst₂, hs2, hy2, hb2, hc2⟩, _, hc⟩ _ =>
      ⟨c₁'.add c₂', ⟨t, a, c₁', c₂', hp₁, hst₁, hp₂, hst₂, rfl⟩,
        by simp only [ExecCost.add]; exact Nat.le_trans (Nat.add_le_add_left hst₂ _) (hbound t a c₁' hp₁ hst₁),
        by simp only [hc, ExecCost.add]; omega,
        by simp only [hc, ExecCost.add, Nat.mul_add]; omega,
        by simp only [hc, ExecCost.add, hb1, hb2],
        by simp only [hc, ExecCost.add, hc1, hc2]⟩
  | ghost g0 h0 ih =>
    rename_i s0 α0 γ0 y0 m0 P0
    have hg := HybridSimRun0.ghost g0
      (P := fun t a c => ∃ c', P0 t a c' ∧ c'.steps ≤ m0 ∧
        c.steps ≤ 28 * c'.steps ∧ c.cycles ≤ 28 * c'.steps + ORACLE_QUERY_RISCV_CYCLES * c'.blocks ∧
        c.blocks = c'.blocks ∧ c.calls = c'.calls)
      (ih.conseq le_rfl fun _ _ _ ⟨c', ⟨hp, ho⟩, h1, h2, h3, h4, h5⟩ _ => ⟨⟨c', hp, h1, h2, h3, h4, h5⟩, ho⟩)
    exact hg.conseq le_rfl fun _ _ _ ⟨⟨c', hp, h1, h2, h3, h4, h5⟩, ho⟩ _ => ⟨c', ⟨hp, ho⟩, h1, h2, h3, h4, h5⟩
  | conseq _ hm himp ih =>
    exact ih.conseq (Nat.mul_le_mul_left 28 hm) fun t a c ⟨c', hp, hst, h1, h2, h3, h4⟩ _ =>
      ⟨c', himp t a c' hp hst, Nat.le_trans hst hm, h1, h2, h3, h4⟩

theorem HybridSimRun.of_safeSimRun {s : MachineState} {α : Type} {ideal : OracleComp HashSpec α} {m : Nat}
    {P : MachineState → α → ExecCost → Prop}
    (h : SafeSimRun coldSignImage s ideal m P) :
    HybridSimRun s ideal (28 * m) (fun t a c =>
      ∃ c', P t a c' ∧ c'.steps ≤ m ∧
        c.steps ≤ 28 * c'.steps ∧ c.cycles ≤ 28 * c'.steps + ORACLE_QUERY_RISCV_CYCLES * c'.blocks ∧
        c.blocks = c'.blocks ∧ c.calls = c'.calls) :=
  (HybridSimRun.of_safeSimRun0 h).conseq le_rfl fun _ _ _ ⟨c', ⟨hp, ho⟩, h1, h2, h3, h4, h5⟩ _ =>
    ⟨⟨c', hp, h1, h2, h3, h4, h5⟩, ho⟩

theorem HybridSimRun.of_native {s : MachineState} {α : Type} {comp : OracleComp HashSpec α}
    {k_nat : Nat} {P : MachineState → α → ExecCost → Prop}
    (hnat : s.pc.toNat < SG_PC_COLD_BASE.toNat)
    (hrun : ∀ (h_nat : MachineState),
      h_nat.pc = s.pc →
      h_nat.getReg .x1 = PC_SG_VM_NATIVE_RET →
      h_nat.getReg .x2 = s.getReg .x2 →
      h_nat.getReg .x3 = s.getReg .x3 →
      h_nat.getReg .x4 = s.getReg .x4 →
      (∀ r ∈ nativeInRegs, h_nat.getReg r = s.getReg r) →
      (∀ a : Word, SafeWord a → h_nat.getMem a = s.getMem a) →
      SimRun hybridSignImage h_nat comp k_nat (fun t_nat a c =>
        t_nat.pc = PC_SG_VM_NATIVE_RET ∧
        RegsPreserved callerClob h_nat t_nat ∧
        (∀ a : Word, ¬SafeWord a → t_nat.getMem a = h_nat.getMem a) ∧
        P (guestAfterNative s t_nat) a ⟨c.steps + 24, c.cycles + 24, c.blocks, c.calls⟩)) :
    HybridSimRun s comp (k_nat + 24) P :=
  HybridSimRun0.nativeCall hnat fun h_nat hpc h1 h2 h3 h4 hin hmem =>
    SimRun0.conseq (hrun h_nat hpc h1 h2 h3 h4 hin hmem) le_rfl
      fun _ _ _ ⟨⟨p1, p2, p3, p4⟩, ho⟩ _ => ⟨p1, p2, p3, ⟨p4, ho⟩⟩

theorem HybridSimRun.of_native_s8 {s : MachineState} {α : Type} {comp : OracleComp HashSpec α}
    {k_nat : Nat} {P : MachineState → α → ExecCost → Prop}
    (hnat : s.pc.toNat < SG_PC_COLD_BASE.toNat)
    (hrun : ∀ (h_nat : MachineState),
      h_nat.pc = s.pc →
      h_nat.getReg .x1 = PC_SG_VM_NATIVE_RET →
      h_nat.getReg .x2 = s.getReg .x2 →
      h_nat.getReg .x3 = s.getReg .x3 →
      h_nat.getReg .x4 = s.getReg .x4 →
      (∀ r ∈ nativeInRegs, h_nat.getReg r = s.getReg r) →
      (∀ a : Word, SafeWord a → h_nat.getMem a = s.getMem a) →
      SimRun hybridSignImage h_nat comp k_nat (fun t_nat a c =>
        t_nat.pc = PC_SG_VM_NATIVE_RET ∧
        RegsPreserved (.x24 :: callerClob) h_nat t_nat ∧
        (∀ a : Word, ¬SafeWord a → t_nat.getMem a = h_nat.getMem a) ∧
        P (guestAfterNativeS8 s t_nat) a ⟨c.steps + 24, c.cycles + 24, c.blocks, c.calls⟩)) :
    HybridSimRun s comp (k_nat + 24) P :=
  HybridSimRun0.nativeCallS8 hnat fun h_nat hpc h1 h2 h3 h4 hin hmem =>
    SimRun0.conseq (hrun h_nat hpc h1 h2 h3 h4 hin hmem) le_rfl
      fun _ _ _ ⟨⟨p1, p2, p3, p4⟩, ho⟩ _ => ⟨p1, p2, p3, ⟨p4, ho⟩⟩

end ShrincsGolfCandidate.S2769.Machine.VmHybrid
