import ShrincsGolfCandidate.M167_2832.Machine.Rv
import ShrincsGolfCandidate.S2795.Machine.Base
import ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
set_option debug.skipKernelTC true
namespace ShrincsGolfCandidate.S2769.Machine.SignVmSafe
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
abbrev VM_LO : Nat := 0xfa4000
abbrev VM_HI : Nat := 0xfd4000
def SafeWord (a : Word) : Prop := a.toNat < VM_LO ∨ VM_HI ≤ a.toNat
def safeWordBool (a : Word) : Bool := decide (a.toNat < VM_LO) || decide (VM_HI ≤ a.toNat)
def safeAccessValid (a : Word) (w : Nat) : Bool := accessValid a w && safeWordBool a
theorem safeWordBool_iff {a : Word} : safeWordBool a = true ↔ SafeWord a := by
  simp only [safeWordBool, SafeWord, Bool.or_eq_true, decide_eq_true_eq]
theorem safeAccessValid_accessValid {a : Word} {w : Nat} (h : safeAccessValid a w = true) :
    accessValid a w = true := by
  simp only [safeAccessValid, Bool.and_eq_true] at h; exact h.1
theorem safeAccessValid_safeWord {a : Word} {w : Nat} (h : safeAccessValid a w = true) :
    SafeWord a := by
  simp only [safeAccessValid, safeWordBool, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  exact h.2
theorem safeAccessValid_of_accessValid {a : Word} {w : Nat}
    (hv : accessValid a w = true) (hs : SafeWord a) : safeAccessValid a w = true := by
  simp only [safeAccessValid, safeWordBool, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  exact ⟨hv, hs⟩
theorem safeAccessValid_of_nat (a : Word) (w : Nat) (h1 : a.toNat + w ≤ MEMORY_BYTES)
    (h2 : a.toNat % w = 0) (hs : SafeWord a) : safeAccessValid a w = true :=
  safeAccessValid_of_accessValid (accessValid_of_nat a w h1 h2) hs
theorem safeAccessValid_of_align8 {a : Nat} (h8 : a % 8 = 0) (hhi : a + 8 ≤ MEMORY_BYTES)
    (hs : a < VM_LO ∨ VM_HI ≤ a) : safeAccessValid (BitVec.ofNat 64 a) 8 = true := by
  have hmb : MEMORY_BYTES = 16777216 := rfl
  have hn : (BitVec.ofNat 64 a).toNat = a := bv_ofNat_toNat_of_lt (by omega)
  exact safeAccessValid_of_nat _ 8 (by omega) (by omega) (by unfold SafeWord; omega)
theorem safeAccessValid_of_valid_lt {a : Word} {w : Nat}
    (hv : accessValid a w = true) (hlo : a.toNat < VM_LO) : safeAccessValid a w = true :=
  safeAccessValid_of_accessValid hv (Or.inl hlo)
theorem safeAccessValid_of_valid_ge {a : Word} {w : Nat}
    (hv : accessValid a w = true) (hhi : VM_HI ≤ a.toNat) : safeAccessValid a w = true :=
  safeAccessValid_of_accessValid hv (Or.inr hhi)
def SafeInstr (s : MachineState) : Instruction → Prop
  | .base i =>
    match memAccess s i with
    | some (addr, _, _) => SafeWord addr
    | none => True
  | .word _ _ _ _ => True
  | .sraiw _ _ _ => True
theorem SafeInstr_setPC {s : MachineState} {pc : Word} {i : Instruction} (h : SafeInstr s i) :
    SafeInstr (s.setPC pc) i := by
  cases i with
  | base j => cases j <;> simp only [SafeInstr, memAccess, MachineState.getReg_setPC] at h ⊢ <;> exact h
  | word _ _ _ _ => trivial
  | sraiw _ _ _ => trivial
inductive SafeSteps (image : Image) : MachineState → Nat → Nat → MachineState → Prop where
  | refl (s : MachineState) : SafeSteps image s 0 0 s
  | step {s t u : MachineState} {i : Instruction} {k c : Nat}
      (hf : fetch image s = some i) (hs : ordinaryStep s i = some t)
      (hsafe : SafeInstr s i) (tail : SafeSteps image t k c u) :
      SafeSteps image s (k + 1) (instructionCycles i + c) u
theorem SafeSteps.of_eq {image : Image} {s t : MachineState} {k c k' c' : Nat}
    (h : SafeSteps image s k c t) (hk : k = k') (hc : c = c') : SafeSteps image s k' c' t := by
  subst hk hc; exact h
theorem SafeSteps.trans {image : Image} {s t u : MachineState} {k₁ c₁ k₂ c₂ : Nat}
    (h₁ : SafeSteps image s k₁ c₁ t) (h₂ : SafeSteps image t k₂ c₂ u) :
    SafeSteps image s (k₁ + k₂) (c₁ + c₂) u := by
  induction h₁ with
  | refl => simpa using h₂
  | @step s t u i k c hf hs hsafe _ ih =>
    exact SafeSteps.of_eq (SafeSteps.step hf hs hsafe (ih h₂)) (by omega) (by omega)
theorem SafeSteps.toSteps {image : Image} {s t : MachineState} {k c : Nat}
    (h : SafeSteps image s k c t) : Steps image s k c t := by
  induction h with
  | refl s => exact .refl s
  | step hf hs _ _ ih => exact .step hf hs ih
theorem Steps.det {image : Image} {s t₁ t₂ : MachineState} {k c₁ c₂ : Nat}
    (h₁ : Steps image s k c₁ t₁) (h₂ : Steps image s k c₂ t₂) : t₁ = t₂ := by
  induction h₁ generalizing t₂ c₂ with
  | refl _ => cases h₂; rfl
  | step hf₁ hs₁ _ ih =>
    cases h₂ with
    | step hf₂ hs₂ tail₂ =>
      rw [hf₁] at hf₂; injection hf₂ with hi; subst hi
      rw [hs₁] at hs₂; injection hs₂ with ht; subst ht
      exact ih tail₂
theorem Steps.det_full {image : Image} {s t₁ t₂ : MachineState} {k c₁ c₂ : Nat}
    (h₁ : Steps image s k c₁ t₁) (h₂ : Steps image s k c₂ t₂) : t₁ = t₂ ∧ c₁ = c₂ := by
  induction h₁ generalizing t₂ c₂ with
  | refl _ => cases h₂; exact ⟨rfl, rfl⟩
  | step hf₁ hs₁ _ ih =>
    cases h₂ with
    | step hf₂ hs₂ tail₂ =>
      rw [hf₁] at hf₂; injection hf₂ with hi; subst hi
      rw [hs₁] at hs₂; injection hs₂ with ht; subst ht
      obtain ⟨rfl, rfl⟩ := ih tail₂
      exact ⟨rfl, rfl⟩
theorem SafeSteps.of_jalr_ra {image : Image} {s : MachineState} {rs : Reg} {off : BitVec 12}
    (hf : fetch image s = some (.base (.JALR .x1 rs off))) :
    SafeSteps image s 1 1 ((s.setReg .x1 (s.pc + 4#64)).setPC ((s.getReg rs + signExtend12 off) &&& ~~~1#64)) := by
  have hs : ordinaryStep s (.base (.JALR .x1 rs off)) =
      some ((s.setReg .x1 (s.pc + 4#64)).setPC ((s.getReg rs + signExtend12 off) &&& ~~~1#64)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr]
  exact SafeSteps.step hf hs trivial (SafeSteps.refl _)
theorem SafeSteps.of_ret {image : Image} {base : Word} {code : List (BitVec 32)}
    (hcode : CodeAt image base code) (idx : Nat) (hw : code[idx]? = some 0x8067#32)
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * idx)) :
    SafeSteps image s 1 1 (s.setPC (s.getReg .x1 &&& ~~~1#64)) := by
  have hf : fetch image s = some (.base (.JALR .x0 .x1 0#12)) := by
    rw [CodeAt.fetch_at hcode idx _ hw s hpc, decode_ret]
  have hs : ordinaryStep s (.base (.JALR .x0 .x1 0#12)) =
      some (s.setPC (s.getReg .x1 &&& ~~~1#64)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, MachineState.setReg, signExtend12]
  exact SafeSteps.step hf hs trivial (SafeSteps.refl _)
theorem SafeSteps.of_jal_ra {image : Image} {s : MachineState} {off : BitVec 21}
    (hf : fetch image s = some (.base (.JAL .x1 off))) :
    SafeSteps image s 1 1 ((s.setReg .x1 (s.pc + 4#64)).setPC (s.pc + signExtend21 off)) := by
  have hs : ordinaryStep s (.base (.JAL .x1 off)) =
      some ((s.setReg .x1 (s.pc + 4#64)).setPC (s.pc + signExtend21 off)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr]
  exact SafeSteps.step hf hs trivial (SafeSteps.refl _)
theorem SafeSteps.of_jal {image : Image} {s : MachineState} {rd : Reg} {off : BitVec 21}
    (hf : fetch image s = some (.base (.JAL rd off))) :
    SafeSteps image s 1 1 ((s.setReg rd (s.pc + 4#64)).setPC (s.pc + signExtend21 off)) := by
  have hs : ordinaryStep s (.base (.JAL rd off)) =
      some ((s.setReg rd (s.pc + 4#64)).setPC (s.pc + signExtend21 off)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr]
  exact SafeSteps.step hf hs trivial (SafeSteps.refl _)
theorem SafeSteps.of_j {image : Image} {s : MachineState} {off : BitVec 21}
    (hf : fetch image s = some (.base (.JAL .x0 off))) :
    SafeSteps image s 1 1 (s.setPC (s.pc + signExtend21 off)) := by
  have hs : ordinaryStep s (.base (.JAL .x0 off)) =
      some (s.setPC (s.pc + signExtend21 off)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, MachineState.setReg]
  exact SafeSteps.step hf hs trivial (SafeSteps.refl _)
theorem SafeSteps.of_lbu {image : Image} {s : MachineState} {rd rs1 : Reg} {off : BitVec 12}
    (hf : fetch image s = some (.base (.LBU rd rs1 off)))
    (hv : safeAccessValid (s.getReg rs1 + signExtend12 off) 1 = true) :
    SafeSteps image s 1 1
      ((s.setReg rd ((s.getByte (s.getReg rs1 + signExtend12 off)).zeroExtend 64)).setPC (s.pc + 4#64)) := by
  have hv0 : accessValid (s.getReg rs1 + signExtend12 off) 1 = true := safeAccessValid_accessValid hv
  have hs : ordinaryStep s (.base (.LBU rd rs1 off)) =
      some ((s.setReg rd ((s.getByte (s.getReg rs1 + signExtend12 off)).zeroExtend 64)).setPC (s.pc + 4#64)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, hv0, execInstrBr]
  exact SafeSteps.step hf hs (safeAccessValid_safeWord hv) (SafeSteps.refl _)
def obligHoldsSafe (s : MachineState) : Oblig → Prop
  | .valid a w => safeAccessValid (a.eval s) w = true
  | .align8 b => (b.eval s).toNat % 8 = 0
  | .ne a b => a.eval s ≠ b.eval s
theorem obligHoldsSafe_toHolds {s : MachineState} {o : Oblig} (h : obligHoldsSafe s o) : o.holds s := by
  cases o with
  | valid a w => exact safeAccessValid_accessValid h
  | align8 _ => exact h
  | ne _ _ => exact h
def obligAllSafe (s : MachineState) : List Oblig → Prop
  | [] => True
  | [o] => obligHoldsSafe s o
  | o :: os => obligHoldsSafe s o ∧ obligAllSafe s os
theorem obligAllSafe_iff (s : MachineState) (os : List Oblig) :
    obligAllSafe s os ↔ ∀ o ∈ os, obligHoldsSafe s o := by
  induction os with
  | nil => simp [obligAllSafe]
  | cons o os ih =>
    cases os with
    | nil => simp [obligAllSafe]
    | cons o' os' => simp only [obligAllSafe] at ih ⊢; simp [ih]
def obligsSafe (r : Result) (s : MachineState) : Prop := obligAllSafe s r.st.obl
theorem obligs_of_obligsSafe {r : Result} {s : MachineState} (h : obligsSafe r s) : r.obligs s := by
  unfold Result.obligs
  rw [Oblig.all_iff]
  intro o ho
  exact obligHoldsSafe_toHolds ((obligAllSafe_iff s r.st.obl).mp h o ho)
def shadowImg (base : Nat) (code : List (BitVec 32)) : Image :=
  ⟨List.replicate ((base - 0x1000) / 4) 0#32 ++ code, []⟩
theorem shadowImg_codeAt (base : Nat) (code : List (BitVec 32))
    (hlo : 0x1000 ≤ base) (hal : base % 4 = 0) (hhi : base + 4 * code.length < 2 ^ 64) :
    CodeAt (shadowImg base code) (BitVec.ofNat 64 base) code := by
  have hn : (BitVec.ofNat 64 base).toNat = base := bv_ofNat_toNat_of_lt (by omega)
  refine ⟨by omega, by omega, by omega, ?_⟩
  rw [hn, shadowImg, List.drop_append_of_le_length (by simp), List.drop_replicate,
    Nat.sub_self, List.replicate_zero, List.nil_append]
theorem obligHoldsSafe_setPC (s : MachineState) (pc : Word) (o : Oblig) :
    obligHoldsSafe (s.setPC pc) o ↔ obligHoldsSafe s o := by
  cases o <;> simp only [obligHoldsSafe, Addr.eval_setPC, E.eval_setPC]
theorem obligAllSafe_setPC (s : MachineState) (pc : Word) (os : List Oblig) :
    obligAllSafe (s.setPC pc) os ↔ obligAllSafe s os := by
  rw [obligAllSafe_iff, obligAllSafe_iff]
  exact forall_congr' fun o => forall_congr' fun _ => obligHoldsSafe_setPC s pc o
def microSafe (s : MachineState) : Micro → Prop
  | .load _ _ rs off => SafeWord (s.getReg rs + off)
  | .store _ rs1 _ off => SafeWord (s.getReg rs1 + off)
  | _ => True
set_option maxHeartbeats 1000000 in
theorem classify_safe {i : Instruction} {m : Micro} (h : classify i = some m)
    {s : MachineState} (hs : microSafe s m) : SafeInstr s i := by
  cases i with
  | base i =>
    cases i <;> simp only [classify, Option.some.injEq, reduceCtorEq] at h <;> subst h <;>
      trivial
  | word _ _ _ _ => trivial
  | sraiw _ _ _ => trivial
def symMicroConstSafe (σ : SymState) : Micro → Bool
  | .load _ _ rs off =>
    let a := norm (mkAdd (σ.regs.get rs) (.c off))
    match a.base with | none => safeWordBool a.off | some _ => true
  | .store _ rs1 _ off =>
    let a := norm (mkAdd (σ.regs.get rs1) (.c off))
    match a.base with | none => safeWordBool a.off | some _ => true
  | _ => true
def symRunConstSafe (cfg : Config) : List (BitVec 32) → Word → Nat → SymState → Bool
  | [], _, _, _ => true
  | _, _, 0, _ => true
  | w :: ws, pc, fuel + 1, σ =>
    match decodeInstruction w with
    | none => false
    | some i =>
      if isEcall i then true
      else match classify i with
      | none => false
      | some m =>
        symMicroConstSafe σ m &&
        match symMicro cfg pc σ m with
        | none => false
        | some (σ', none) => symRunConstSafe cfg ws (pc + 4) fuel σ'
        | some (_, some _) => true
theorem subKey_sub {σ σ₂ : SymState} {a key : Addr} {bo : Nat}
    (h : subKey σ a = (σ₂, key, bo)) : σ.obl ⊆ σ₂.obl := by
  unfold subKey at h
  cases ha : a.base <;> simp only [ha, Prod.mk.injEq] at h
  · rw [← h.1]; exact List.Subset.refl _
  · rw [← h.1]; exact SymState.addObl_sub σ _
theorem checkValid_safe {σ σ₁ : SymState} {a : Addr} {w : Nat} (h : checkValid σ a w = some σ₁)
    (hcs : match a.base with | none => safeWordBool a.off = true | some _ => True)
    (s : MachineState) (hobl : ∀ o ∈ σ₁.obl, obligHoldsSafe s o) :
    SafeWord (a.eval s) := by
  unfold checkValid at h
  cases hb : a.base with
  | none =>
    simp only [hb] at h hcs
    simp only [Addr.eval, hb]
    exact safeWordBool_iff.mp hcs
  | some b =>
    simp only [hb, Option.some.injEq] at h; subst h
    exact safeAccessValid_safeWord (hobl _ (SymState.addObl_mem_obl _ _))
theorem symMicro_safe {cfg : Config} {pc : Word} {σ σ' : SymState} {m : Micro} {ctl : Option E}
    (h : symMicro cfg pc σ m = some (σ', ctl)) (hcs : symMicroConstSafe σ m = true)
    (s : MachineState) (hobl : ∀ o ∈ σ'.obl, obligHoldsSafe s o) :
    microSafe (σ.toState s pc) m := by
  cases m with
  | load k rd rs off =>
    simp only [symMicro] at h
    split at h
    · cases h
    · rename_i σ₁ hcv
      have haddr : (norm (mkAdd (σ.regs.get rs) (.c off))).eval s = (σ.toState s pc).getReg rs + off := by
        rw [norm_eval, mkAdd_eval]; simp [E.eval]
      have hcs' : match (norm (mkAdd (σ.regs.get rs) (.c off))).base with
          | none => safeWordBool (norm (mkAdd (σ.regs.get rs) (.c off))).off = true
          | some _ => True := by
        simp only [symMicroConstSafe] at hcs
        cases hb : (norm (mkAdd (σ.regs.get rs) (.c off))).base <;> simp [hb] at hcs ⊢
        exact hcs
      simp only [microSafe, ← haddr]
      split at h
      · split at h
        · cases h
        · rename_i v os hr; simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
          exact checkValid_safe hcv hcs' s (fun o ho => hobl o (SymState.addObls_sub σ₁ os ho))
      · generalize hsk : subKey σ₁ (norm (mkAdd (σ.regs.get rs) (E.c off))) = p at h
        obtain ⟨σ₂, key, bo⟩ := p; simp only at h
        split at h
        · cases h
        · rename_i w os hr; simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
          exact checkValid_safe hcv hcs' s (fun o ho => hobl o (SymState.addObls_sub σ₂ os (subKey_sub hsk ho)))
  | store k rs1 rs2 off =>
    simp only [symMicro] at h
    split at h
    · cases h
    · rename_i σ₁ hcv
      have haddr : (norm (mkAdd (σ.regs.get rs1) (.c off))).eval s = (σ.toState s pc).getReg rs1 + off := by
        rw [norm_eval, mkAdd_eval]; simp [E.eval]
      have hcs' : match (norm (mkAdd (σ.regs.get rs1) (.c off))).base with
          | none => safeWordBool (norm (mkAdd (σ.regs.get rs1) (.c off))).off = true
          | some _ => True := by
        simp only [symMicroConstSafe] at hcs
        cases hb : (norm (mkAdd (σ.regs.get rs1) (.c off))).base <;> simp [hb] at hcs ⊢
        exact hcs
      simp only [microSafe, ← haddr]
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
        exact checkValid_safe hcv hcs' s hobl
      · generalize hsk : subKey σ₁ (norm (mkAdd (σ.regs.get rs1) (E.c off))) = p at h
        obtain ⟨σ₂, key, bo⟩ := p; simp only at h
        split at h
        · cases h
        · rename_i old os hr; simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
          exact checkValid_safe hcv hcs' s (fun o ho => hobl o (SymState.addObls_sub σ₂ os (subKey_sub hsk ho)))
  | _ => trivial
theorem symRunAux_safe_sound (cfg : Config) (image : Image) (s : MachineState) :
    ∀ (code : List (BitVec 32)) (pc : Word) (fuel : Nat) (σ : SymState) (r : Result),
      symRunAux cfg code pc fuel σ = some r →
      symRunConstSafe cfg code pc fuel σ = true →
      CodeAt image pc code →
      (∀ o ∈ r.st.obl, obligHoldsSafe s o) →
      SafeSteps image (σ.toState s pc) r.steps r.cycles (r.toState s) ∧ σ.obl ⊆ r.st.obl ∧
        (r.stop = .ecall → fetch image (r.toState s) = some (.base .ECALL)) := by
  intro code
  induction code with
  | nil =>
    intro pc fuel σ r h _ _ _
    cases fuel <;> simp only [symRunAux, Option.some.injEq] at h <;> subst h <;>
      exact ⟨SafeSteps.refl _, List.Subset.refl _, by simp⟩
  | cons w ws ih =>
    intro pc fuel σ r h hcs hcode hobl
    cases fuel with
    | zero =>
      simp only [symRunAux, Option.some.injEq] at h; subst h
      exact ⟨SafeSteps.refl _, List.Subset.refl _, by simp⟩
    | succ f =>
      simp only [symRunAux] at h
      simp only [symRunConstSafe] at hcs
      split at h
      · cases h
      · rename_i i hdec
        simp only [hdec] at hcs
        split at h
        · rename_i he
          simp only [Option.some.injEq] at h; subst h
          refine ⟨SafeSteps.refl _, List.Subset.refl _, fun _ => ?_⟩
          rw [hcode.fetch _ rfl, hdec, isEcall_eq he]
        · rename_i hne
          simp only [hne] at hcs
          split at h
          · cases h
          · rename_i m hcl
            simp only [hcl] at hcs
            have ⟨hcs_m, hcs_rest⟩ : symMicroConstSafe σ m = true ∧
                (match symMicro cfg pc σ m with
                  | none => false
                  | some (σ', none) => symRunConstSafe cfg ws (pc + 4) f σ'
                  | some (_, some _) => true) = true := by
              cases hmcs : symMicroConstSafe σ m
              · simp [hmcs] at hcs
              · simp only [hmcs, Bool.true_and] at hcs; exact ⟨rfl, hcs⟩
            split at h
            · cases h
            · rename_i σ' hm
              simp only [hm] at hcs_rest
              split at h
              · cases h
              · rename_i r' hr'
                simp only [Option.some.injEq] at h; subst h
                obtain ⟨hsteps, hsub, hec⟩ := ih (pc + 4) f σ' r' hr' hcs_rest hcode.tail hobl
                obtain ⟨hsub', hexec⟩ := symMicro_sound hm s (fun o ho => obligHoldsSafe_toHolds (hobl o (hsub ho)))
                have hsafe := symMicro_safe hm hcs_m s (fun o ho => hobl o (hsub ho))
                refine ⟨?_, List.Subset.trans hsub' hsub, hec⟩
                refine SafeSteps.step ((hcode.fetch (σ.toState s pc) rfl).trans hdec) ?_ (classify_safe hcl hsafe) hsteps
                rw [classify_sound hcl, hexec]; rfl
            · rename_i σ' t hm
              simp only [Option.some.injEq] at h; subst h
              obtain ⟨hsub', hexec⟩ := symMicro_sound hm s (fun o ho => obligHoldsSafe_toHolds (hobl o ho))
              have hsafe := symMicro_safe hm hcs_m s hobl
              refine ⟨?_, hsub', ?_⟩
              · refine SafeSteps.step (i := i) ((hcode.fetch (σ.toState s pc) rfl).trans hdec) ?_ (classify_safe hcl hsafe) (SafeSteps.refl _)
                rw [classify_sound hcl, hexec]; rfl
              · intro hst; cases m <;> cases hst
theorem symRun_safe_sound {cfg : Config} {image : Image} {code : List (BitVec 32)} {pc : Word}
    {fuel : Nat} {r : Result} (hrun : symRun cfg code pc fuel = some r)
    (hcode : CodeAt image pc code) (s : MachineState) (hpc : s.pc = pc) (hobl : obligsSafe r s)
    (hcs : symRunConstSafe cfg code pc fuel SymState.init = true := by decide) :
    SafeSteps image s r.steps r.cycles (r.toState s) := by
  have := (symRunAux_safe_sound cfg image s code pc fuel _ r hrun hcs hcode
    ((obligAllSafe_iff s _).mp hobl)).1
  rwa [← hpc, SymState.init_toState] at this
theorem symRun_pair {cfg : Config} {im₁ im₂ : Image} {code : List (BitVec 32)} {pc : Word}
    {fuel : Nat} {r : Result} (hrun : symRun cfg code pc fuel = some r)
    (h₁ : CodeAt im₁ pc code) (h₂ : CodeAt im₂ pc code)
    (s : MachineState) (hpc : s.pc = pc) (hobl : obligsSafe r s)
    (hcs : symRunConstSafe cfg code pc fuel SymState.init = true := by decide) :
    SafeSteps im₁ s r.steps r.cycles (r.toState s) ∧ Steps im₂ s r.steps r.cycles (r.toState s) :=
  ⟨symRun_safe_sound hrun h₁ s hpc hobl hcs,
   symRun_sound hrun h₂ s hpc (obligs_of_obligsSafe hobl)⟩
theorem SafeSteps.relocate {image : Image} {sub : List (BitVec 32)} {pc : Word}
    (hcode : CodeAt image pc sub) (hindep : allPcIndep sub = true)
    {s t : MachineState} {k cyc : Nat}
    (h : SafeSteps ⟨sub, []⟩ s k cyc t) :
    SafeSteps image (s.setPC (s.pc + (pc - 0x1000#64))) k cyc (t.setPC (t.pc + (pc - 0x1000#64))) := by
  induction h with
  | refl u => exact SafeSteps.refl _
  | @step u v w i k c hf hs hsafe _ ih =>
    unfold Riscv.fetch at hf
    split_ifs at hf with hpc
    cases hget : sub[(u.pc.toNat - 0x1000) / 4]? with
    | none => rw [hget] at hf; cases hf
    | some word =>
      rw [hget] at hf; dsimp only at hf
      have hmem : word ∈ sub := List.mem_of_getElem? hget
      have hind : pcIndep i = true := by
        have hall := List.all_eq_true.mp hindep word hmem
        simpa [hf] using hall
      set idx := (u.pc.toNat - 0x1000) / 4
      have hupc : u.pc.toNat = 0x1000 + 4 * idx := by omega
      have hidx_lt : idx < sub.length := by
        by_contra hge
        rw [List.getElem?_eq_none (Nat.not_lt.mp hge)] at hget; cases hget
      have hpc_eq : u.pc + (pc - 0x1000#64) = pc + BitVec.ofNat 64 (4 * idx) := by
        have hb1 := hcode.1; have hb3 := hcode.2.2.1
        have hsub_toNat : (pc - 0x1000#64).toNat = pc.toNat - 0x1000 := by
          rw [BitVec.toNat_sub]
          have h1000 : (0x1000#64).toNat = 0x1000 := rfl
          have hblt := pc.isLt; rw [h1000]; omega
        have h4i : 4 * idx < 2 ^ 64 := by omega
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_add, hsub_toNat, hupc, BitVec.toNat_add, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt h4i]
        have heq : 0x1000 + 4 * idx + (pc.toNat - 0x1000) = pc.toNat + 4 * idx := by omega
        rw [heq]
      have hf' : fetch image (u.setPC (u.pc + (pc - 0x1000#64))) = some i := by
        rw [CodeAt.fetch_at hcode idx word hget _ hpc_eq, hf]
      exact SafeSteps.step hf' (ordinaryStep_reloc (pc - 0x1000#64) hind hs) (SafeInstr_setPC hsafe) ih
theorem symRun_safe_reloc {cfg : Config} {image : Image} {sub : List (BitVec 32)} {pc : Word}
    {fuel : Nat} {r : Result}
    (hrun : symRun cfg sub 0x1000#64 fuel = some r)
    (hindep : allPcIndep sub = true)
    (hcode : CodeAt image pc sub)
    (s : MachineState) (hpc : s.pc = pc) (hobl : obligsSafe r s)
    (hcs : symRunConstSafe cfg sub 0x1000#64 fuel SymState.init = true := by decide) :
    SafeSteps image s r.steps r.cycles (r.st.toState s (r.pc.eval s + (pc - 0x1000#64))) := by
  have hcode0 : CodeAt ⟨sub, []⟩ 0x1000#64 sub := by
    refine ⟨by decide, by decide, ?_, by simp⟩
    have h1 := hcode.1; have h3 := hcode.2.2.1; have h4 : (0x1000#64 : Word).toNat = 0x1000 := rfl; omega
  have hsteps := symRun_safe_sound hrun hcode0 (s.setPC 0x1000#64) rfl
    ((obligAllSafe_setPC s 0x1000#64 r.st.obl).mpr hobl) hcs
  have hrel := SafeSteps.relocate hcode hindep hsteps
  have hstart : (s.setPC 0x1000#64).setPC ((s.setPC 0x1000#64).pc + (pc - 0x1000#64)) = s := by
    change s.setPC (0x1000#64 + (pc - 0x1000#64)) = s
    rw [show (0x1000#64 + (pc - 0x1000#64)) = pc by rw [BitVec.add_comm, BitVec.sub_add_cancel], ← hpc]
    cases s; rfl
  have hend : (r.toState (s.setPC 0x1000#64)).setPC
      ((r.toState (s.setPC 0x1000#64)).pc + (pc - 0x1000#64)) =
      r.st.toState s (r.pc.eval s + (pc - 0x1000#64)) := by
    simp only [Result.toState, SymState.toState_setPC, SymState.toState_pc, E.eval_setPC,
      SymState.toState_setPC_base]
  rw [hstart, hend] at hrel
  exact hrel
theorem safe_read_block {image : Image} {p : Word} {code sub : List (BitVec 32)} {res : Result} {fuel : Nat}
    (hc : CodeAt image p code) (idx len : Nat) (hs : (code.drop idx).take len = sub)
    (hlen : idx + len ≤ code.length) (hrun : symRun {} sub 0x1000#64 fuel = some res)
    (hind : allPcIndep sub = true) (hmem : res.st.mem = [])
    (s : MachineState) (hpc : s.pc = p + BitVec.ofNat 64 (4 * idx)) (hobl : obligsSafe res s)
    (hcs : symRunConstSafe {} sub 0x1000#64 fuel SymState.init = true := by decide) :
    ∃ t, SafeSteps image s res.steps res.cycles t ∧ (∀ r, t.getReg r = (res.st.regs.get r).eval s) ∧
      t.pc = res.pc.eval s + (p + BitVec.ofNat 64 (4 * idx) - 0x1000#64) ∧
      (∀ clob, regFilePreserved clob res.st.regs = true → RegsPreserved clob s t) ∧
      ∀ m, t.getMem m = s.getMem m :=
  ⟨_, symRun_safe_reloc hrun hind (hs ▸ CodeAt.sub hc idx len hlen) s hpc hobl hcs,
    fun _ => SymState.toState_getReg .., rfl,
    fun _ h => SymState.regsPreserved h s _, SymState.memEq_of_nil hmem s _⟩
theorem safe_plain_block {image : Image} {p : Word} {code sub : List (BitVec 32)} {res : Result} {fuel : Nat}
    (hc : CodeAt image p code) (idx len : Nat) (hs : (code.drop idx).take len = sub)
    (hlen : idx + len ≤ code.length) (hrun : symRun {} sub 0x1000#64 fuel = some res)
    (hind : allPcIndep sub = true) (hobl : res.st.obl = []) (hmem : res.st.mem = [])
    (s : MachineState) (hpc : s.pc = p + BitVec.ofNat 64 (4 * idx))
    (hcs : symRunConstSafe {} sub 0x1000#64 fuel SymState.init = true := by decide) :
    ∃ t, SafeSteps image s res.steps res.cycles t ∧ (∀ r, t.getReg r = (res.st.regs.get r).eval s) ∧
      t.pc = res.pc.eval s + (p + BitVec.ofNat 64 (4 * idx) - 0x1000#64) ∧
      (∀ clob, regFilePreserved clob res.st.regs = true → RegsPreserved clob s t) ∧
      ∀ m, t.getMem m = s.getMem m :=
  ⟨_, symRun_safe_reloc hrun hind (hs ▸ CodeAt.sub hc idx len hlen) s hpc
      (by rw [obligsSafe, hobl]; trivial) hcs,
    fun _ => SymState.toState_getReg .., rfl,
    fun _ h => SymState.regsPreserved h s _, SymState.memEq_of_nil hmem s _⟩
open OracleComp OracleSpec
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
def PreservesVM (s t : MachineState) : Prop :=
  ∀ a : Word, VM_LO ≤ a.toNat → a.toNat < VM_HI → t.getMem a = s.getMem a
theorem PreservesVM.refl (s : MachineState) : PreservesVM s s := fun _ _ _ => rfl
theorem PreservesVM.trans {s t u : MachineState}
    (h1 : PreservesVM s t) (h2 : PreservesVM t u) : PreservesVM s u :=
  fun a hlo hhi => (h2 a hlo hhi).trans (h1 a hlo hhi)
theorem PreservesVM.of_memEqOutside {rs : List (Nat × Nat)} {s t : MachineState}
    (h : MemEqOutside rs s t)
    (hdisj : ∀ r ∈ rs, r.2 ≤ VM_LO ∨ VM_HI ≤ r.1) : PreservesVM s t := by
  intro a hlo hhi
  apply h a
  intro r hr
  rcases hdisj r hr with hlt | hge <;> omega
def SafeHash (s : MachineState) : Prop :=
  ((s.getReg .x10).toNat + (s.getReg .x11).toNat ≤ VM_LO ∨ VM_HI ≤ (s.getReg .x10).toNat) ∧
  ((s.getReg .x12).toNat + 32 ≤ VM_LO ∨ VM_HI ≤ (s.getReg .x12).toNat)
def callNativeWord (targetPC : Word) : BitVec 32 :=
  BitVec.ofNat 32 ((targetPC.toNat / 4) * 128 + 0x73)
def CallNativeAt (guestIm : Image) (pc targetPC : Word) : Prop :=
  CodeAt guestIm pc [callNativeWord targetPC] ∧
  0 < targetPC.toNat ∧ targetPC.toNat < 0x8000 ∧ targetPC.toNat % 4 = 0
theorem decode_callNativeWord {targetPC : Word}
    (hpos : 0 < targetPC.toNat) (hlt : targetPC.toNat < 0x8000) (hal : targetPC.toNat % 4 = 0) :
    decodeInstruction (callNativeWord targetPC) = none := by
  have hval : (callNativeWord targetPC).toNat = (targetPC.toNat / 4) * 128 + 0x73 := by
    unfold callNativeWord; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hop : ((callNativeWord targetPC).extractLsb' 0 7).toNat = 0x73 := by
    rw [BitVec.extractLsb'_toNat, Nat.shiftRight_zero, hval]; omega
  have hne0 : callNativeWord targetPC ≠ 115 := by
    intro h; have := congrArg BitVec.toNat h; rw [hval] at this; simp at this; omega
  have hne1 : callNativeWord targetPC ≠ 1048691 := by
    intro h; have := congrArg BitVec.toNat h; rw [hval] at this; simp at this; omega
  unfold decodeInstruction
  simp only [hop, ↓reduceIte]
  rw [if_neg hne0, if_neg hne1]
theorem callNativeWord_target {targetPC : Word}
    (hlt : targetPC.toNat < 0x8000) (hal : targetPC.toNat % 4 = 0) :
    BitVec.ofNat 64 (4 * ((callNativeWord targetPC) >>> 7).toNat) = targetPC := by
  have hval : (callNativeWord targetPC).toNat = (targetPC.toNat / 4) * 128 + 0x73 := by
    unfold callNativeWord; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hsh : ((callNativeWord targetPC) >>> 7).toNat = targetPC.toNat / 4 := by
    rw [BitVec.toNat_ushiftRight, hval, Nat.shiftRight_eq_div_pow]; omega
  rw [hsh]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
def NativeBridge (hostIm : Image) (retPC targetPC : Word) (g : MachineState)
    {α : Type} (ideal : OracleComp HashSpec α) (m : Nat)
    (Post : MachineState → α → ExecCost → Prop) : Prop :=
  ∀ h : MachineState,
    h.pc = targetPC →
    h.getReg .x1 = retPC →
    (∀ r : Reg, r ≠ .x0 → r ≠ .x1 → h.getReg r = g.getReg r) →
    (∀ a : Word, SafeWord a → h.getMem a = g.getMem a) →
    SimRun hostIm h ideal m (fun h' a c =>
      h'.pc = retPC ∧ PreservesVM h h' ∧
      ∃ g', g'.pc = g.pc + 4#64 ∧
        g'.getReg .x1 = g.getReg .x1 ∧
        (∀ r : Reg, r ≠ .x0 → r ≠ .x1 → g'.getReg r = h'.getReg r) ∧
        (∀ a : Word, SafeWord a → g'.getMem a = h'.getMem a) ∧
        Post g' a c)
def mkGuestState (g h' : MachineState) : MachineState :=
  { g with
    pc := g.pc + 4#64
    regs := fun r => if r = .x0 then g.regs .x0 else if r = .x1 then g.getReg .x1 else h'.getReg r
    mem := fun a => if safeWordBool a then h'.getMem a else g.getMem a }
theorem mkGuestState_pc (g h' : MachineState) : (mkGuestState g h').pc = g.pc + 4#64 := rfl
theorem mkGuestState_getReg_x1 (g h' : MachineState) :
    (mkGuestState g h').getReg .x1 = g.getReg .x1 := rfl
theorem mkGuestState_getReg_ne (g h' : MachineState) {r : Reg} (h0 : r ≠ .x0) (h1 : r ≠ .x1) :
    (mkGuestState g h').getReg r = h'.getReg r := by
  cases r <;> first | exact absurd rfl h0 | exact absurd rfl h1 | rfl
theorem mkGuestState_getMem_safe (g h' : MachineState) {a : Word} (ha : SafeWord a) :
    (mkGuestState g h').getMem a = h'.getMem a := by
  simp [mkGuestState, MachineState.getMem, safeWordBool_iff.mpr ha]
theorem mkGuestState_getMem_unsafe (g h' : MachineState) {a : Word} (ha : ¬ SafeWord a) :
    (mkGuestState g h').getMem a = g.getMem a := by
  have hb : safeWordBool a = false := by
    cases h : safeWordBool a
    · rfl
    · exact absurd (safeWordBool_iff.mp h) ha
  simp [mkGuestState, MachineState.getMem, hb]
theorem mkGuestState_regsPreserved {clob : List Reg} {g h h' : MachineState}
    (hregs_m : ∀ r : Reg, r ≠ .x0 → r ≠ .x1 → h.getReg r = g.getReg r)
    (hpres : RegsPreserved clob h h') :
    RegsPreserved clob g (mkGuestState g h') := by
  intro r hr
  by_cases h0 : r = .x0
  · subst h0; rfl
  by_cases h1 : r = .x1
  · subst h1; exact mkGuestState_getReg_x1 g h'
  rw [mkGuestState_getReg_ne g h' h0 h1, hpres r hr, hregs_m r h0 h1]
theorem mkGuestState_memEqOutside {rs : List (Nat × Nat)} {g h h' : MachineState}
    (hmem_m : ∀ a : Word, SafeWord a → h.getMem a = g.getMem a)
    (hm : MemEqOutside rs h h') :
    MemEqOutside rs g (mkGuestState g h') := by
  intro a ha
  by_cases hsa : SafeWord a
  · rw [mkGuestState_getMem_safe g h' hsa, hm a ha, hmem_m a hsa]
  · exact mkGuestState_getMem_unsafe g h' hsa
theorem NativeBridge.of_steps {hostIm : Image} {retPC targetPC : Word} {g : MachineState}
    {α : Type} {val : α} {k cyc : Nat}
    {Post : MachineState → α → ExecCost → Prop}
    (hstep : ∀ h : MachineState,
      h.pc = targetPC → h.getReg .x1 = retPC →
      (∀ r : Reg, r ≠ .x0 → r ≠ .x1 → h.getReg r = g.getReg r) →
      (∀ a : Word, SafeWord a → h.getMem a = g.getMem a) →
      ∃ h', Steps hostIm h k cyc h' ∧ h'.pc = retPC ∧ PreservesVM h h' ∧
        Post (mkGuestState g h') val ⟨k, cyc, 0, 0⟩) :
    NativeBridge hostIm retPC targetPC g (pure val) k Post := by
  intro h hpc hra hregs hmem
  obtain ⟨h', hst, hret, hpvm, hpost⟩ := hstep h hpc hra hregs hmem
  refine (SimRun.of_steps_val val hst).conseq le_rfl ?_
  rintro h_out _ _ ⟨rfl, rfl, rfl⟩ _
  exact ⟨hret, hpvm, mkGuestState g h_out, rfl, mkGuestState_getReg_x1 g h_out,
    fun _ h0 h1 => mkGuestState_getReg_ne g h_out h0 h1,
    fun _ ha => mkGuestState_getMem_safe g h_out ha, hpost⟩
structure VmEngine (hostIm guestIm : Image) (retPC enterPC : Word) : Type where
  Match : MachineState → MachineState → Prop
  Saved : MachineState → Prop
  saved_of_preserves : ∀ {h h'}, Saved h → PreservesVM h h' → Saved h'
  step : ∀ {g g' : MachineState} {k c : Nat},
    SafeSteps guestIm g k c g' → ∀ {h : MachineState}, Match h g →
    ∃ h' hk hc, hk ≤ 30 * k ∧ hc ≤ 30 * k ∧ Steps hostIm h hk hc h' ∧ Match h' g'
  hash : ∀ {g : MachineState} {q : Query},
    fetch guestIm g = some (.base .ECALL) → g.getReg .x5 = 0#64 →
    hashArgumentsValid g = true → SafeHash g → hashInput g = q →
    ∀ {h : MachineState}, Match h g →
    SimRun hostIm h (hQuery q) 23 (fun h' a c =>
      Match h' (writeHash g a) ∧ c.steps ≤ 23 ∧
      c.cycles ≤ ORACLE_QUERY_RISCV_CYCLES * q.blocks + 23 ∧
      c.blocks = q.blocks ∧ c.calls = 1)
  call : ∀ {g : MachineState} {targetPC : Word} {α : Type} {ideal : OracleComp HashSpec α} {m : Nat}
    {P : MachineState → α → ExecCost → Prop},
    CallNativeAt guestIm g.pc targetPC →
    NativeBridge hostIm retPC targetPC g ideal m P →
    ∀ {h : MachineState}, Match h g →
    SimRun hostIm h ideal (m + 90) (fun h' a c =>
      ∃ g' c_nat, Match h' g' ∧ P g' a c_nat ∧
        c.steps ≤ c_nat.steps + 90 ∧ c.cycles ≤ c_nat.cycles + 90 ∧
        c.blocks = c_nat.blocks ∧ c.calls = c_nat.calls)
  exit : ∀ {g : MachineState} {targetPC : Word},
    CallNativeAt guestIm g.pc targetPC →
    ∀ {h : MachineState}, Match h g →
    ∃ h_nat k, k ≤ 52 ∧ Steps hostIm h k k h_nat ∧
      h_nat.pc = targetPC ∧
      h_nat.getReg .x1 = retPC ∧
      (∀ r : Reg, r ≠ .x0 → r ≠ .x1 → h_nat.getReg r = g.getReg r) ∧
      (∀ a : Word, SafeWord a → h_nat.getMem a = g.getMem a) ∧
      Saved h_nat
  enter : ∀ {h : MachineState} {targetGuestPC : Word},
    h.pc = enterPC → h.getReg .x5 = targetGuestPC → Saved h →
    ∃ h' k, k ≤ 40 ∧ Steps hostIm h k k h' ∧
      ∃ g', Match h' g' ∧
        g'.pc = targetGuestPC ∧
        (∀ r : Reg, r ≠ .x0 → r ≠ .x1 → g'.getReg r = h.getReg r) ∧
        (∀ a : Word, SafeWord a → g'.getMem a = h.getMem a)
def VmRun {hostIm guestIm : Image} {retPC enterPC : Word}
    (E : VmEngine hostIm guestIm retPC enterPC)
    (g : MachineState) {α : Type} (ideal : OracleComp HashSpec α) (maxHostSteps : Nat)
    (Post : MachineState → α → ExecCost → Prop) : Prop :=
  ∀ h : MachineState, E.Match h g →
    SimRun hostIm h ideal maxHostSteps (fun h' a c => ∃ g', E.Match h' g' ∧ Post g' a c)
namespace VmRun
variable {hostIm guestIm : Image} {retPC enterPC : Word}
variable {E : VmEngine hostIm guestIm retPC enterPC}
theorem conseq {g : MachineState} {α : Type} {ideal : OracleComp HashSpec α} {m₁ m₂ : Nat}
    {P₁ P₂ : MachineState → α → ExecCost → Prop}
    (hr : VmRun E g ideal m₁ P₁) (hm : m₁ ≤ m₂)
    (himp : ∀ g' a c, P₁ g' a c → c.steps ≤ m₁ → P₂ g' a c) :
    VmRun E g ideal m₂ P₂ := fun h hmatch =>
  (hr h hmatch).conseq hm fun _ a c ⟨g', hm', hp⟩ hst => ⟨g', hm', himp g' a c hp hst⟩
theorem inv {g : MachineState} {α : Type} {ideal : OracleComp HashSpec α} {m : Nat}
    {P : MachineState → α → ExecCost → Prop} {Q : α → Prop}
    (hr : VmRun E g ideal m P) (hQ : PathInv Q ideal) :
    VmRun E g ideal m (fun g' a c => P g' a c ∧ Q a) := fun h hmatch =>
  ((hr h hmatch).inv hQ).conseq le_rfl fun _ _ _ ⟨⟨g', hm', hp⟩, hq⟩ _ => ⟨g', hm', hp, hq⟩
theorem of_steps_val {g g' : MachineState} {k cyc : Nat} {α : Type}
    (val : α) (hst : SafeSteps guestIm g k cyc g') :
    VmRun E g (pure val) (30 * k) (fun t a c =>
      t = g' ∧ a = val ∧ c.steps ≤ 30 * k ∧ c.cycles ≤ 30 * k ∧ c.blocks = 0 ∧ c.calls = 0) := by
  intro h hm
  obtain ⟨h', hk, hc, hkle, hcle, hsteps, hm'⟩ := E.step hst hm
  refine (SimRun.of_steps_val val hsteps).conseq hkle ?_
  rintro _ _ _ ⟨rfl, rfl, rfl⟩ _
  exact ⟨g', hm', rfl, rfl, hkle, hcle, rfl, rfl⟩
theorem of_hash {g : MachineState} {q : Query}
    (hf : fetch guestIm g = some (.base .ECALL)) (ht0 : g.getReg .x5 = 0#64)
    (hv : hashArgumentsValid g = true) (hsafe : SafeHash g) (hq : hashInput g = q) :
    VmRun E g (hQuery q) 23 (fun t a c =>
      t = writeHash g a ∧ c.steps ≤ 23 ∧
      c.cycles ≤ ORACLE_QUERY_RISCV_CYCLES * q.blocks + 23 ∧
      c.blocks = q.blocks ∧ c.calls = 1) := by
  intro h hm
  refine (E.hash hf ht0 hv hsafe hq hm).conseq le_rfl ?_
  rintro h' a c ⟨hm', h1, h2, h3, h4⟩ _
  exact ⟨writeHash g a, hm', rfl, h1, h2, h3, h4⟩
theorem of_native {g : MachineState} {targetPC : Word} {α : Type} {ideal : OracleComp HashSpec α} {m : Nat}
    {P : MachineState → α → ExecCost → Prop}
    (hcall : CallNativeAt guestIm g.pc targetPC)
    (hbr : NativeBridge hostIm retPC targetPC g ideal m P) :
    VmRun E g ideal (m + 90) (fun g' a c =>
      ∃ c_nat, P g' a c_nat ∧ c.steps ≤ c_nat.steps + 90 ∧ c.cycles ≤ c_nat.cycles + 90 ∧
        c.blocks = c_nat.blocks ∧ c.calls = c_nat.calls) := by
  intro h hm
  refine (E.call hcall hbr hm).conseq le_rfl ?_
  rintro h' a c ⟨g', c_nat, hm', hp, h1, h2, h3, h4⟩ _
  exact ⟨g', hm', c_nat, hp, h1, h2, h3, h4⟩
theorem bind {g : MachineState} {α β : Type}
    {ideal₁ : OracleComp HashSpec α} {ideal₂ : α → OracleComp HashSpec β} {m₁ m₂ : Nat}
    {P₁ : MachineState → α → ExecCost → Prop}
    {P₂ : MachineState → α → ExecCost → MachineState → β → ExecCost → Prop}
    (h₁ : VmRun E g ideal₁ m₁ P₁)
    (h₂ : ∀ t a c₁, P₁ t a c₁ → c₁.steps ≤ m₁ → VmRun E t (ideal₂ a) m₂ (P₂ t a c₁)) :
    VmRun E g (ideal₁ >>= ideal₂) (m₁ + m₂)
      (fun u b c => ∃ t a c₁ c₂, P₁ t a c₁ ∧ c₁.steps ≤ m₁ ∧
        P₂ t a c₁ u b c₂ ∧ c₂.steps ≤ m₂ ∧ c = c₁.add c₂) := by
  intro h hm
  refine (SimRun.bind (h₁ h hm)
    (P₂ := fun _ a c₁ h₂' b c₂ => ∃ g₁ g₂, P₁ g₁ a c₁ ∧ E.Match h₂' g₂ ∧ P₂ g₁ a c₁ g₂ b c₂)
    fun h₁' a c₁ ⟨g₁, hm₁, hp₁⟩ hst₁ =>
      (h₂ g₁ a c₁ hp₁ hst₁ h₁' hm₁).conseq le_rfl fun _ _ _ ⟨g₂, hm₂, hp₂⟩ _ => ⟨g₁, g₂, hp₁, hm₂, hp₂⟩).conseq le_rfl ?_
  rintro h₂' b c ⟨_, a, c₁, c₂, _, hst₁, ⟨g₁, g₂, hp₁, hm₂, hp₂⟩, hst₂, rfl⟩ _
  exact ⟨g₂, hm₂, g₁, a, c₁, c₂, hp₁, hst₁, hp₂, hst₂, rfl⟩
theorem steps_then {g g₁ : MachineState} {k cyc : Nat}
    {α : Type} {ideal : OracleComp HashSpec α} {m : Nat}
    {P : MachineState → α → ExecCost → Prop}
    (hst : SafeSteps guestIm g k cyc g₁) (hr : VmRun E g₁ ideal m P) :
    VmRun E g ideal (30 * k + m)
      (fun u a c => ∃ (c₀ c' : ExecCost), c₀.steps ≤ 30 * k ∧ c₀.cycles ≤ 30 * k ∧ c₀.blocks = 0 ∧ c₀.calls = 0 ∧
        P u a c' ∧ c'.steps ≤ m ∧ c = c₀.add c') := by
  intro h hm
  obtain ⟨h₁, hk, hc, hkle, hcle, hsteps, hm₁⟩ := E.step hst hm
  refine (SimRun.steps_then hsteps (hr h₁ hm₁)).conseq (by omega) ?_
  rintro h' a c ⟨c', ⟨g', hm', hp⟩, hst', rfl⟩ _
  exact ⟨g', hm', ⟨hk, hc, 0, 0⟩, c', hkle, hcle, rfl, rfl, hp, hst', rfl⟩
theorem then_steps_var {g : MachineState} {α : Type}
    {ideal : OracleComp HashSpec α} {m M : Nat}
    {P Q : MachineState → α → ExecCost → Prop}
    (hr : VmRun E g ideal m P)
    (hs : ∀ t a c, P t a c → c.steps ≤ m →
      ∃ k cyc u, k ≤ M ∧ SafeSteps guestIm t k cyc u ∧
        ∀ c_tail, c_tail.steps ≤ 30 * k → c_tail.cycles ≤ 30 * k →
          c_tail.blocks = 0 → c_tail.calls = 0 → Q u a (c.add c_tail)) :
    VmRun E g ideal (m + 30 * M) Q := by
  intro h hm
  refine SimRun.then_steps_var (hr h hm) ?_
  rintro h₁ a c ⟨g₁, hm₁, hp⟩ hst
  obtain ⟨k, cyc, g₂, hkm, hgsteps, hq⟩ := hs g₁ a c hp hst
  obtain ⟨h₂, hk, hc, hkle, hcle, hsteps, hm₂⟩ := E.step hgsteps hm₁
  exact ⟨hk, hc, h₂, by omega, hsteps, g₂, hm₂, hq ⟨hk, hc, 0, 0⟩ hkle hcle rfl rfl⟩
theorem map {g : MachineState} {α β : Type} {ideal : OracleComp HashSpec α} {m : Nat}
    {P : MachineState → α → ExecCost → Prop} (f : α → β) (hr : VmRun E g ideal m P) :
    VmRun E g (f <$> ideal) m (fun t b c => ∃ a, P t a c ∧ b = f a) := fun h hm =>
  (SimRun.map f (hr h hm)).conseq le_rfl fun _ _ _ ⟨a, ⟨g', hm', hp⟩, hb⟩ _ => ⟨g', hm', a, hp, hb⟩
end VmRun
def VmAmt {hostIm guestIm : Image} {retPC enterPC : Word}
    (E : VmEngine hostIm guestIm retPC enterPC)
    (g : MachineState) {α : Type} (i : OracleComp HashSpec α) (K : Nat)
    (Q : MachineState → α → Nat → Nat → Prop) : Prop :=
  VmRun E g i (30 * K) (fun t a c =>
    ∃ k, k ≤ K ∧ c.steps ≤ 30 * k ∧
      c.cycles ≤ 30 * k + ORACLE_QUERY_RISCV_CYCLES * c.blocks ∧ Q t a k c.blocks)
namespace VmAmt
variable {hostIm guestIm : Image} {retPC enterPC : Word}
variable {E : VmEngine hostIm guestIm retPC enterPC}
theorem mono {g : MachineState} {α : Type} {i : OracleComp HashSpec α} {K K' : Nat}
    {Q Q' : MachineState → α → Nat → Nat → Prop}
    (h : VmAmt E g i K Q) (hK : K ≤ K')
    (hQ : ∀ t a k n, k ≤ K → Q t a k n → Q' t a k n) : VmAmt E g i K' Q' :=
  VmRun.conseq h (by omega) fun t a _ ⟨k, h0, h1, h2, h3⟩ _ =>
    ⟨k, h0.trans hK, h1, h2, hQ t a k _ h0 h3⟩
theorem pure {g : MachineState} {α : Type} {a : α} {K : Nat}
    {Q : MachineState → α → Nat → Nat → Prop} (h : Q g a 0 0) :
    VmAmt E g (Pure.pure a) K Q :=
  (VmRun.of_steps_val a (SafeSteps.refl g)).conseq (by omega)
    fun _ _ c ⟨ht, ha, h1, h2, h3, _⟩ _ => by
      subst ht ha; exact ⟨0, Nat.zero_le _, h1, by omega, by simpa [h3] using h⟩
theorem steps {g t : MachineState} {n cyc k1 : Nat} {α : Type}
    {i : OracleComp HashSpec α} {K : Nat} {Q : MachineState → α → Nat → Nat → Prop}
    (hs : SafeSteps guestIm g n cyc t) (h1 : n ≤ k1) (_h2 : cyc ≤ k1)
    (h : VmAmt E t i K fun u a k m => Q u a (k1 + k) m) : VmAmt E g i (k1 + K) Q :=
  (VmRun.steps_then hs h).conseq (by omega) fun u a c ⟨c₀, c', hc0s, hc0c, hc0b, _, ⟨k, hk, hcs, hcc, hq⟩, _, hc⟩ _ => by
    subst hc
    exact ⟨k1 + k, by omega, by simp only [ExecCost.add]; omega,
      by simp only [ExecCost.add, hc0b, Nat.zero_add]; omega,
      by simpa [ExecCost.add, hc0b] using hq⟩
theorem of_hash {g : MachineState} {q : Query}
    (hf : fetch guestIm g = some (.base .ECALL)) (ht0 : g.getReg .x5 = 0#64)
    (hv : hashArgumentsValid g = true) (hsafe : SafeHash g) (hq : hashInput g = q) :
    VmAmt E g (hQuery q) 1 (fun t a k n => t = writeHash g a ∧ k = 1 ∧ n = q.blocks) :=
  (VmRun.of_hash hf ht0 hv hsafe hq).conseq (by omega)
    fun _ _ _ ⟨ht, h1, h2, h3, _⟩ _ => ⟨1, le_rfl, by omega, by rw [h3]; omega, ht, rfl, h3⟩
theorem bind {g : MachineState} {α β : Type}
    {i : OracleComp HashSpec α} {j : α → OracleComp HashSpec β} {K M : Nat}
    {P : MachineState → α → Nat → Nat → Prop}
    {Q : MachineState → β → Nat → Nat → Prop}
    (h : VmAmt E g i K P) (hK : K ≤ M)
    (h' : ∀ t a k m, k ≤ K → P t a k m →
      VmAmt E t (j a) (M - k) fun u b k' m' => Q u b (k + k') (m + m')) :
    VmAmt E g (i >>= j) M Q := by
  intro hst hm fuel hfuel γ cont R hcont
  rw [bind_assoc]
  apply h hst hm fuel (by omega) (fun a => j a >>= cont) R
  rintro h₁ a c₁ ⟨⟨g₁, hm₁, k, k0, k1, k2, hp⟩, o₁⟩ hst₁
  apply h' g₁ a k _ k0 hp h₁ hm₁ (fuel - c₁.steps) (by omega) cont
    (fun e b tb tc => R (e.charge c₁.cycles c₁.blocks) b (c₁.blocks + tb) (c₁.calls + tc))
  rintro h₂ b c₂ ⟨⟨g₂, hm₂, k', l0, l1, l2, hq⟩, o₂⟩ hst₂
  have hc := hcont h₂ b (c₁.add c₂)
    ⟨⟨g₂, hm₂, k + k', by omega, by simp only [ExecCost.add]; omega,
      by simp only [ExecCost.add, Nat.mul_add]; omega, hq⟩, o₁.bind o₂⟩
    (by simp only [ExecCost.add]; omega)
  rw [Nat.sub_sub]
  refine hc.conseq ?_
  intro e x tb tc hr
  simp only [Execution.charge, ExecCost.add, Nat.add_assoc] at hr ⊢
  exact hr
theorem inv {g : MachineState} {α : Type} {i : OracleComp HashSpec α} {K : Nat}
    {Q : MachineState → α → Nat → Nat → Prop} {R : α → Prop}
    (h : VmAmt E g i K Q) (hR : PathInv R i) :
    VmAmt E g i K (fun t a k m => Q t a k m ∧ R a) :=
  (VmRun.inv h hR).conseq le_rfl fun _ _ _ ⟨⟨k, h0, h1, h2, h3⟩, hr⟩ _ => ⟨k, h0, h1, h2, h3, hr⟩
end VmAmt
end ShrincsGolfCandidate.S2769.Machine.SignVmSafe
