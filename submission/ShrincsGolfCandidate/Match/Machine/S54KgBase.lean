-- Modified 2026-12-19 (Yukon, VM keygen): merged module of the VM-hosted keygen proof (S54Kg); parts are kept in their original order, each in its own section.
import ShrincsGolfCandidate.M167_2832.Machine.Rv
import ShrincsGolfCandidate.S2795.Machine.Base
import ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
import ShrincsGolfCandidate.Match.Machine.Img
import ShrincsGolfCandidate.Match.ProgramSearchDefs
import ShrincsGolfCandidate.Match.Machine.FoldGen
import ShrincsGolfCandidate.Match.Machine.IfaceSign
import ShrincsGolfCandidate.S2795.Machine.RodInit
import ShrincsGolfCandidate.Match.Machine.SrTwins
import ShrincsGolfCandidate.Match.Machine.Hash
import ShrincsGolfCandidate.Match.Machine.SrChain
import ShrincsGolfCandidate.Match.Machine.SrSum
import ShrincsGolfCandidate.Match.Machine.ImgKeygen
import ShrincsGolfCandidate.Match.Machine.TreeLeafFieldPrf

/-! ## Formerly module `ShrincsGolfCandidate.Match.Machine.S54KgVmSafe` -/
section
/-!
# Scoped VM-safe execution (`S54KgVmSafe.lean`)

Provides `SafeSteps` (memory accesses stay outside `[VM_LO, VM_HI)`) and inductive `SafeSimRun0` /
`SafeSimRun` (with `SafeHash` on oracle queries) **without modifying `Rv.lean` or `S2795/Machine/Base.lean`**,
so `Verify*` and `Sign*` proofs remain completely untouched.
-/

namespace ShrincsGolfCandidate.S2769.Machine.S54KgVmSafe

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

abbrev VM_LO : Nat := 0xf80000
abbrev VM_HI : Nat := 0xfc0000

/-- A memory address outside the VM's private `[0xf80000, 0xfc0000)` window. -/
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

/-- A guest instruction whose data memory access (if any) stays outside `[0xf80000, 0xfc0000)`. -/
def SafeInstr (s : MachineState) : Instruction → Prop
  | .base i =>
    match memAccess s i with
    | some (addr, _, _) => SafeWord addr
    | none => True
  | .word _ _ _ _ => True
  | .sraiw _ _ _ => True

/-- A guest `HASH` ecall whose input and output buffers stay outside `[0xf80000, 0xfc0000)`. -/
def SafeHash (s : MachineState) : Prop :=
  ((s.getReg .x10).toNat + (s.getReg .x11).toNat ≤ VM_LO ∨ VM_HI ≤ (s.getReg .x10).toNat) ∧
  ((s.getReg .x12).toNat + 32 ≤ VM_LO ∨ VM_HI ≤ (s.getReg .x12).toNat)

theorem SafeInstr_setPC {s : MachineState} {pc : Word} {i : Instruction} (h : SafeInstr s i) :
    SafeInstr (s.setPC pc) i := by
  cases i with
  | base j => cases j <;> simp only [SafeInstr, memAccess, MachineState.getReg_setPC] at h ⊢ <;> exact h
  | word _ _ _ _ => trivial
  | sraiw _ _ _ => trivial

/-- Multi-step execution where every instruction's memory access stays outside `[VM_LO, VM_HI)`. -/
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

theorem SafeSteps.execute {image : Image} {s t : MachineState} {k c : Nat}
    (h : SafeSteps image s k c t) (fuel : Nat) :
    Riscv.execute image (fuel + k) s = (fun r => r.charge c 0) <$> Riscv.execute image fuel t :=
  h.toSteps.execute fuel

theorem SafeSteps.of_ret {image : Image} {base : Word} {code : List (BitVec 32)}
    (hcode : CodeAt image base code) (idx : Nat) (hw : code[idx]? = some 0x00008067#32)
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

/-! ### Safe symbolic execution (`Oblig.holdsSafe`, `symRun_safe_sound`, `symRun_safe_reloc`) -/

end ShrincsGolfCandidate.S2769.Machine.S54KgVmSafe

namespace ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2769.Machine.S54KgVmSafe

def Oblig.holdsSafe (s : MachineState) : Oblig → Prop
  | .valid a w => safeAccessValid (a.eval s) w = true
  | .align8 b => (b.eval s).toNat % 8 = 0
  | .ne a b => a.eval s ≠ b.eval s

theorem Oblig.holdsSafe_toHolds {s : MachineState} {o : Oblig} (h : o.holdsSafe s) : o.holds s := by
  cases o with
  | valid a w => exact safeAccessValid_accessValid h
  | align8 _ => exact h
  | ne _ _ => exact h

def Oblig.allSafe (s : MachineState) : List Oblig → Prop
  | [] => True
  | [o] => o.holdsSafe s
  | o :: os => o.holdsSafe s ∧ Oblig.allSafe s os

theorem Oblig.allSafe_iff (s : MachineState) (os : List Oblig) :
    Oblig.allSafe s os ↔ ∀ o ∈ os, o.holdsSafe s := by
  induction os with
  | nil => simp [Oblig.allSafe]
  | cons o os ih =>
    cases os with
    | nil => simp [Oblig.allSafe]
    | cons o' os' => simp only [Oblig.allSafe] at ih ⊢; simp [ih]

def Result.obligsSafe (r : Result) (s : MachineState) : Prop := Oblig.allSafe s r.st.obl

theorem Oblig.holdsSafe_setPC (s : MachineState) (pc : Word) (o : Oblig) :
    o.holdsSafe (s.setPC pc) ↔ o.holdsSafe s := by
  cases o <;> simp only [Oblig.holdsSafe, Addr.eval_setPC, E.eval_setPC]

theorem Oblig.allSafe_setPC (s : MachineState) (pc : Word) (os : List Oblig) :
    Oblig.allSafe (s.setPC pc) os ↔ Oblig.allSafe s os := by
  rw [Oblig.allSafe_iff, Oblig.allSafe_iff]
  exact forall_congr' fun o => forall_congr' fun _ => Oblig.holdsSafe_setPC s pc o

def Micro.safe (s : MachineState) : Micro → Prop
  | .load _ _ rs off => SafeWord (s.getReg rs + off)
  | .store _ rs1 _ off => SafeWord (s.getReg rs1 + off)
  | _ => True

end ShrincsGolfCandidate.M167_2832.Machine.Rv

namespace ShrincsGolfCandidate.S2769.Machine.S54KgVmSafe

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

set_option maxHeartbeats 1000000 in
theorem classify_safe {i : Instruction} {m : Micro} (h : classify i = some m)
    {s : MachineState} (hs : m.safe s) : SafeInstr s i := by
  cases i with
  | base i =>
    cases i <;> simp only [classify, Option.some.injEq, reduceCtorEq] at h <;> subst h <;>
      first | trivial | exact hs
  | word _ _ _ _ => trivial
  | sraiw _ _ _ => trivial

/-- Compile-time check that any constant (`a.base = none`) memory access in `symMicro` is safe. -/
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
    (s : MachineState) (hobl : ∀ o ∈ σ₁.obl, o.holdsSafe s) :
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
    (s : MachineState) (hobl : ∀ o ∈ σ'.obl, o.holdsSafe s) :
    m.safe (σ.toState s pc) := by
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
      simp only [Micro.safe, ← haddr]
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
      simp only [Micro.safe, ← haddr]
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
      (∀ o ∈ r.st.obl, o.holdsSafe s) →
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
                (match symMicro cfg pc σ m with | none => false | some (σ', none) => symRunConstSafe cfg ws (pc + 4) f σ' | some (_, some _) => true) = true := by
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
                obtain ⟨hsub', hexec⟩ := symMicro_sound hm s (fun o ho => Oblig.holdsSafe_toHolds (hobl o (hsub ho)))
                have hsafe := symMicro_safe hm hcs_m s (fun o ho => hobl o (hsub ho))
                refine ⟨?_, List.Subset.trans hsub' hsub, hec⟩
                refine SafeSteps.step ((hcode.fetch (σ.toState s pc) rfl).trans hdec) ?_ (classify_safe hcl hsafe) hsteps
                rw [classify_sound hcl, hexec]; rfl
            · rename_i σ' t hm
              simp only [Option.some.injEq] at h; subst h
              obtain ⟨hsub', hexec⟩ := symMicro_sound hm s (fun o ho => Oblig.holdsSafe_toHolds (hobl o ho))
              have hsafe := symMicro_safe hm hcs_m s hobl
              refine ⟨?_, hsub', ?_⟩
              · refine SafeSteps.step (i := i) ((hcode.fetch (σ.toState s pc) rfl).trans hdec) ?_ (classify_safe hcl hsafe) (SafeSteps.refl _)
                rw [classify_sound hcl, hexec]; rfl
              · intro hst; cases m <;> cases hst

theorem symRun_safe_sound {cfg : Config} {image : Image} {code : List (BitVec 32)} {pc : Word}
    {fuel : Nat} {r : Result} (hrun : symRun cfg code pc fuel = some r)
    (hcode : CodeAt image pc code) (s : MachineState) (hpc : s.pc = pc) (hobl : r.obligsSafe s)
    (hcs : symRunConstSafe cfg code pc fuel SymState.init = true := by decide) :
    SafeSteps image s r.steps r.cycles (r.toState s) := by
  have := (symRunAux_safe_sound cfg image s code pc fuel _ r hrun hcs hcode
    ((Oblig.allSafe_iff s _).mp hobl)).1
  rwa [← hpc, SymState.init_toState] at this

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
    (s : MachineState) (hpc : s.pc = pc) (hobl : r.obligsSafe s)
    (hcs : symRunConstSafe cfg sub 0x1000#64 fuel SymState.init = true := by decide) :
    SafeSteps image s r.steps r.cycles (r.st.toState s (r.pc.eval s + (pc - 0x1000#64))) := by
  have hcode0 : CodeAt ⟨sub, []⟩ 0x1000#64 sub := by
    refine ⟨by decide, by decide, ?_, by simp⟩
    have h1 := hcode.1; have h3 := hcode.2.2.1; have h4 : (0x1000#64 : Word).toNat = 0x1000 := rfl; omega
  have hsteps := symRun_safe_sound hrun hcode0 (s.setPC 0x1000#64) rfl
    ((Oblig.allSafe_setPC s 0x1000#64 r.st.obl).mpr hobl) hcs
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

/-! ### Inductive `SafeSimRun0` and `SafeSimRun` -/

def headQBase {β : Type} : OracleComp HashSpec β → Option (Query × (BitVec 256 → OracleComp HashSpec β))
  | .pure _ => none
  | .liftBind q c => some (q, c)

theorem headQBase_query {β : Type} (q : Query) (g : BitVec 256 → OracleComp HashSpec β) :
    headQBase ((HashSpec.query q : OracleComp HashSpec (BitVec 256)) >>= g) = some (q, g) := rfl

theorem execSim_ghost_base {α γ β : Type} (g0 : γ) (cont : α × γ → OracleComp HashSpec β) (y : OracleComp HashSpec (α × γ)) :
    ∀ (R : Execution → β → Nat → Nat → Prop) (E : OracleComp HashSpec Execution),
      (∀ g, ExecSim R E ((Prod.fst <$> y) >>= fun a => cont (a, g))) → ExecSim R E (y >>= cont) := by
  have hinv : ∀ {β' : Type} {R' : Execution → β' → Nat → Nat → Prop} {E' : OracleComp HashSpec Execution}
      {q : Query} {g : BitVec 256 → OracleComp HashSpec β'},
      ExecSim R' E' ((HashSpec.query q : OracleComp HashSpec (BitVec 256)) >>= g) →
      ∃ f, E' = ((HashSpec.query q : OracleComp HashSpec (BitVec 256)) >>= f) ∧
        ∀ a, ExecSim (fun e b blks calls => R' e b (q.blocks + blks) (1 + calls)) (f a) (g a) := by
    intro β' R' E' q g h
    generalize hp : ((HashSpec.query q : OracleComp HashSpec (BitVec 256)) >>= g) = p at h
    cases h with
    | pure _ => have := congrArg headQBase hp; rw [headQBase_query] at this; exact absurd this (by intro h; cases h)
    | @query_bind _ q' f g' h' =>
      have e := congrArg headQBase hp
      rw [headQBase_query, headQBase_query, Option.some.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e; exact ⟨f, rfl, h'⟩
  have hinj : ∀ {β' : Type} {q : Query} {f g : BitVec 256 → OracleComp HashSpec β'},
      ((HashSpec.query q : OracleComp HashSpec (BitVec 256)) >>= f) =
      ((HashSpec.query q : OracleComp HashSpec (BitVec 256)) >>= g) → f = g := by
    intro β' q f g h
    have e := congrArg headQBase h
    rw [headQBase_query, headQBase_query, Option.some.injEq, Prod.mk.injEq] at e; exact e.2
  induction y using OracleComp.inductionOn with
  | pure x => intro R E h; simpa using h x.2
  | query_bind q k ih =>
    intro R E h
    have h' : ∀ g, ExecSim R E ((HashSpec.query q : OracleComp HashSpec (BitVec 256)) >>= fun v => (Prod.fst <$> k v) >>= fun a => cont (a, g)) := fun g => by
      have := h g; rwa [map_bind, bind_assoc] at this
    obtain ⟨f, hE, _⟩ := hinv (h' g0)
    subst hE
    rw [bind_assoc]
    refine ExecSim.query_bind fun a => ih a _ _ fun g => ?_
    obtain ⟨f', hE, h2⟩ := hinv (h' g)
    have : f = f' := hinj hE
    subst this
    exact h2 a

inductive SafeSimRun0 (image : Image) : MachineState → {α : Type} → OracleComp HashSpec α →
    Nat → (MachineState → α → ExecCost → Prop) → Prop where
  | of_steps_val {s t : MachineState} {k cyc : Nat} {α : Type}
      (val : α) (h : SafeSteps image s k cyc t) :
      SafeSimRun0 image s (pure val) k (fun t' a c => t' = t ∧ a = val ∧ c = ⟨k, cyc, 0, 0⟩)
  | of_hash {s : MachineState} {q : Query}
      (hf : fetch image s = some (.base .ECALL)) (ht0 : s.getReg .x5 = 0#64)
      (hv : hashArgumentsValid s = true) (hsafe : SafeHash s) (hq : hashInput s = q) :
      SafeSimRun0 image s (hQuery q) 1
        (fun t a c => t = writeHash s a ∧ c = ⟨1, ORACLE_QUERY_RISCV_CYCLES * q.blocks, q.blocks, 1⟩)
  | bind_var {s : MachineState} {α β : Type}
      {ideal₁ : OracleComp HashSpec α} {ideal₂ : α → OracleComp HashSpec β}
      {m₁ M : Nat} {m₂ : MachineState → α → ExecCost → Nat}
      {P₁ : MachineState → α → ExecCost → Prop}
      {P₂ : MachineState → α → ExecCost → MachineState → β → ExecCost → Prop}
      (h₁ : SafeSimRun0 image s ideal₁ m₁ P₁) (hm : m₁ ≤ M)
      (hbound : ∀ t a c₁, P₁ t a c₁ → c₁.steps ≤ m₁ → c₁.steps + m₂ t a c₁ ≤ M)
      (h₂ : ∀ t a c₁, P₁ t a c₁ → c₁.steps ≤ m₁ →
        SafeSimRun0 image t (ideal₂ a) (m₂ t a c₁) (P₂ t a c₁)) :
      SafeSimRun0 image s (ideal₁ >>= ideal₂) M
        (fun u b c => ∃ t a c₁ c₂, P₁ t a c₁ ∧ c₁.steps ≤ m₁ ∧
          P₂ t a c₁ u b c₂ ∧ c₂.steps ≤ m₂ t a c₁ ∧ c = c₁.add c₂)
  | ghost {s : MachineState} {α γ : Type} (g0 : γ) {y : OracleComp HashSpec (α × γ)} {m : Nat}
      {P : MachineState → α → ExecCost → Prop}
      (h : SafeSimRun0 image s (Prod.fst <$> y) m (fun t a c => P t a c ∧ Out (Prod.fst <$> y) a)) :
      SafeSimRun0 image s y m (fun t x c => P t x.1 c ∧ Out y x)
  | conseq {s : MachineState} {α : Type}
      {ideal : OracleComp HashSpec α} {m₁ m₂ : Nat}
      {P₁ P₂ : MachineState → α → ExecCost → Prop}
      (h : SafeSimRun0 image s ideal m₁ P₁) (hm : m₁ ≤ m₂)
      (himp : ∀ t a c, P₁ t a c → c.steps ≤ m₁ → P₂ t a c) :
      SafeSimRun0 image s ideal m₂ P₂

theorem SafeSimRun0.toSimRun0 {image : Image} {s : MachineState} {α : Type}
    {ideal : OracleComp HashSpec α} {m : Nat}
    {P : MachineState → α → ExecCost → Prop}
    (hrun : SafeSimRun0 image s ideal m P) :
    SimRun0 image s ideal m P := by
  induction hrun with
  | @of_steps_val s t k cyc α val h =>
    exact SimRun0.of_steps_val val h.toSteps
  | @of_hash s q hf ht0 hv _ hq =>
    exact SimRun0.of_hash hf ht0 hv hq
  | @bind_var s α β ideal₁ ideal₂ m₁ M m₂ P₁ P₂ _ hm hbound _ ih₁ ih₂ =>
    intro fuel hfuel γ cont R hcont
    rw [bind_assoc]
    apply ih₁ fuel (hm.trans hfuel) (fun a => ideal₂ a >>= cont) R
    intro t a c₁ hp₁ hst₁
    have hbd := hbound t a c₁ hp₁ hst₁
    apply ih₂ t a c₁ hp₁ hst₁ (fuel - c₁.steps) (by omega) cont
      (fun e b tailBlks tailCalls =>
        R (e.charge c₁.cycles c₁.blocks) b (c₁.blocks + tailBlks) (c₁.calls + tailCalls))
    intro u b c₂ hp₂ hst₂
    have hc := hcont u b (c₁.add c₂) ⟨t, a, c₁, c₂, hp₁, hst₁, hp₂, hst₂, rfl⟩
      (by simp [ExecCost.add]; omega)
    rw [Nat.sub_sub]
    refine hc.conseq ?_
    intro e g tailBlks tailCalls hr
    simpa [ExecCost.add, charge_charge, Nat.add_assoc] using hr
  | @ghost s α γ g0 y m P _ ih =>
    intro fuel hfuel β cont R hcont
    classical
    have ex : ∀ a, Out (Prod.fst <$> y) a → ∃ g, Out y (a, g) := fun a ha => ha (fun a => ∃ g, Out y (a, g)) <| by
      rw [map_eq_bind_pure_comp]; exact (Out.all y).bind fun x hx => (show ∃ g, Out y (x.1, g) from ⟨x.2, hx⟩)
    obtain ⟨f, hf1, hf2⟩ : ∃ f : α → γ → γ, (∀ a g, Out (Prod.fst <$> y) a → Out y (a, f a g)) ∧ ∀ a g, Out y (a, g) → f a g = g :=
      ⟨fun a g => if Out y (a, g) then g else if h : ∃ g, Out y (a, g) then h.choose else g, fun a g ha => by
        dsimp only; split_ifs with h1 h2
        · exact h1
        · exact h2.choose_spec
        · exact absurd (ex a ha) h2, fun a g h => if_pos h⟩
    rw [← PathInv.congr (f := fun b => cont (b.1, f b.1 b.2)) ((Out.all y).mono fun b hb => by rw [hf2 b.1 b.2 hb])]
    exact execSim_ghost_base g0 (fun b => cont (b.1, f b.1 b.2)) y R _ fun g =>
      ih fuel hfuel (fun a => cont (a, f a g)) R fun t a c hp hs => hcont t (a, f a g) c ⟨hp.1, hf1 a g hp.2⟩ hs
  | @conseq s α ideal m₁ m₂ P₁ P₂ _ hm himp ih =>
    exact ih.conseq hm himp

theorem SafeSimRun0.bind {image : Image} {s : MachineState} {α β : Type}
    {ideal₁ : OracleComp HashSpec α} {ideal₂ : α → OracleComp HashSpec β}
    {m₁ m₂ : Nat}
    {P₁ : MachineState → α → ExecCost → Prop}
    {P₂ : MachineState → α → ExecCost → MachineState → β → ExecCost → Prop}
    (h₁ : SafeSimRun0 image s ideal₁ m₁ P₁)
    (h₂ : ∀ t a c₁, P₁ t a c₁ → c₁.steps ≤ m₁ →
      SafeSimRun0 image t (ideal₂ a) m₂ (P₂ t a c₁)) :
    SafeSimRun0 image s (ideal₁ >>= ideal₂) (m₁ + m₂)
      (fun u b c => ∃ t a c₁ c₂, P₁ t a c₁ ∧ c₁.steps ≤ m₁ ∧
        P₂ t a c₁ u b c₂ ∧ c₂.steps ≤ m₂ ∧ c = c₁.add c₂) :=
  SafeSimRun0.bind_var (m₂ := fun _ _ _ => m₂) h₁ (Nat.le_add_right m₁ m₂)
    (fun _ _ _ _ hst => Nat.add_le_add_right hst m₂) h₂

theorem SafeSimRun0.of_steps {image : Image} {s t : MachineState} {k cyc : Nat}
    (h : SafeSteps image s k cyc t) :
    SafeSimRun0 image s (pure ()) k (fun t' _ c => t' = t ∧ c = ⟨k, cyc, 0, 0⟩) :=
  (SafeSimRun0.of_steps_val () h).conseq le_rfl (fun _ _ _ ⟨h1, _, h3⟩ _ => ⟨h1, h3⟩)

theorem SafeSimRun0.steps_then {image : Image} {s t : MachineState} {k cyc : Nat}
    {α : Type} {ideal : OracleComp HashSpec α} {m : Nat}
    {P : MachineState → α → ExecCost → Prop}
    (hs : SafeSteps image s k cyc t) (hr : SafeSimRun0 image t ideal m P) :
    SafeSimRun0 image s ideal (k + m)
      (fun u a c => ∃ c', P u a c' ∧ c'.steps ≤ m ∧ c = (ExecCost.mk k cyc 0 0).add c') := by
  have hb := SafeSimRun0.bind (P₂ := fun _ _ _ u a c' => P u a c') (SafeSimRun0.of_steps hs)
    (fun t' _ _ hp _ => hp.1.symm ▸ hr)
  rw [pure_bind] at hb
  exact hb.conseq le_rfl (fun u a c ⟨_, _, c₁, c₂, ⟨_, hc₁⟩, _, hp₂, hst₂, hc⟩ _ =>
    ⟨c₂, hp₂, hst₂, hc₁ ▸ hc⟩)

theorem SafeSimRun0.then_steps_var {image : Image} {s : MachineState}
    {α : Type} {ideal : OracleComp HashSpec α} {m M : Nat}
    {P Q : MachineState → α → ExecCost → Prop}
    (hr : SafeSimRun0 image s ideal m P)
    (hs : ∀ t a c, P t a c → c.steps ≤ m →
      ∃ k cyc u, k ≤ M ∧ SafeSteps image t k cyc u ∧ Q u a (c.add ⟨k, cyc, 0, 0⟩)) :
    SafeSimRun0 image s ideal (m + M) Q := by
  have hb := SafeSimRun0.bind (P₂ := fun _ a c₁ u a' c₂ => a' = a ∧ Q u a (c₁.add c₂)) hr
    (fun t a c₁ hp hst => by
      obtain ⟨k, cyc, u, hk, hsteps, hq⟩ := hs t a c₁ hp hst
      exact (SafeSimRun0.of_steps_val a hsteps).conseq hk
        (fun u' a' c₂ ⟨hu', ha', hc₂⟩ _ => ⟨ha', hu' ▸ hc₂ ▸ hq⟩))
  rw [bind_pure] at hb
  exact hb.conseq le_rfl (fun u a c ⟨_, a', c₁, c₂, _, _, ⟨ha', hq⟩, _, hc⟩ _ =>
    hc ▸ ha' ▸ hq)

theorem SafeSimRun0.then_steps {image : Image} {s : MachineState}
    {α : Type} {ideal : OracleComp HashSpec α} {m k cyc : Nat}
    {P : MachineState → α → ExecCost → Prop}
    {f : MachineState → MachineState}
    (hr : SafeSimRun0 image s ideal m P)
    (hs : ∀ t a c, P t a c → c.steps ≤ m → SafeSteps image t k cyc (f t)) :
    SafeSimRun0 image s ideal (m + k)
      (fun u a c => ∃ t c', P t a c' ∧ c'.steps ≤ m ∧ u = f t ∧ c = c'.add ⟨k, cyc, 0, 0⟩) :=
  hr.then_steps_var (M := k) (fun t a c hp hst => ⟨k, cyc, f t, le_rfl, hs t a c hp hst, ⟨t, c, hp, hst, rfl, rfl⟩⟩)

theorem SafeSimRun0.map {image : Image} {s : MachineState} {α β : Type}
    {ideal : OracleComp HashSpec α} {m : Nat}
    {P : MachineState → α → ExecCost → Prop}
    (hr : SafeSimRun0 image s ideal m P) (f : α → β) :
    SafeSimRun0 image s (f <$> ideal) m (fun t b c => ∃ a, P t a c ∧ b = f a) := by
  rw [map_eq_bind_pure_comp]
  have hb := SafeSimRun0.bind (P₂ := fun t a _ u b c₂ => u = t ∧ b = f a ∧ c₂ = ⟨0, 0, 0, 0⟩) hr
    (fun t a _ _ _ => SafeSimRun0.of_steps_val (f a) (SafeSteps.refl t))
  exact hb.conseq (by omega) (fun u b c ⟨t, a, c₁, c₂, hp, _, ⟨hu, hb', hc₂⟩, _, hc⟩ _ =>
    ⟨a, hu ▸ (by simpa [ExecCost.add, hc₂] using hc) ▸ hp, hb'⟩)

def SafeSimRun (image : Image) (s : MachineState) {α : Type} (ideal : OracleComp HashSpec α) (maxSteps : Nat)
    (Post : MachineState → α → ExecCost → Prop) : Prop :=
  SafeSimRun0 image s ideal maxSteps (fun t a c => Post t a c ∧ Out ideal a)

theorem SafeSimRun.toSimRun {image : Image} {s : MachineState} {α : Type}
    {ideal : OracleComp HashSpec α} {m : Nat} {P : MachineState → α → ExecCost → Prop}
    (h : SafeSimRun image s ideal m P) : SimRun image s ideal m P :=
  h.toSimRun0

theorem SafeSimRun.conseq {image : Image} {s : MachineState} {α : Type}
    {ideal : OracleComp HashSpec α} {m₁ m₂ : Nat}
    {P₁ P₂ : MachineState → α → ExecCost → Prop}
    (h : SafeSimRun image s ideal m₁ P₁) (hm : m₁ ≤ m₂)
    (himp : ∀ t a c, P₁ t a c → c.steps ≤ m₁ → P₂ t a c) :
    SafeSimRun image s ideal m₂ P₂ :=
  SafeSimRun0.conseq h hm fun t a c ⟨hp, ho⟩ hs => ⟨himp t a c hp hs, ho⟩

theorem SafeSimRun.inv {image : Image} {s : MachineState} {α : Type} {ideal : OracleComp HashSpec α} {m : Nat}
    {P : MachineState → α → ExecCost → Prop} {Q : α → Prop}
    (h : SafeSimRun image s ideal m P) (hQ : PathInv Q ideal) :
    SafeSimRun image s ideal m (fun t a c => P t a c ∧ Q a) :=
  SafeSimRun0.conseq h le_rfl fun _ _ _ hp _ => ⟨⟨hp.1, hp.2 Q hQ⟩, hp.2⟩

theorem SafeSimRun.of_steps_val {image : Image} {s t : MachineState} {k cyc : Nat} {α : Type}
    (val : α) (h : SafeSteps image s k cyc t) :
    SafeSimRun image s (pure val) k (fun t' a c => t' = t ∧ a = val ∧ c = ⟨k, cyc, 0, 0⟩) :=
  (SafeSimRun0.of_steps_val val h).conseq le_rfl fun _ _ _ hp _ => ⟨hp, hp.2.1 ▸ Out.pure val⟩

theorem SafeSimRun.of_hash {image : Image} {s : MachineState} {q : Query}
    (hf : fetch image s = some (.base .ECALL)) (ht0 : s.getReg .x5 = 0#64)
    (hv : hashArgumentsValid s = true) (hsafe : SafeHash s) (hq : hashInput s = q) :
    SafeSimRun image s (hQuery q) 1
      (fun t a c => t = writeHash s a ∧ c = ⟨1, ORACLE_QUERY_RISCV_CYCLES * q.blocks, q.blocks, 1⟩) :=
  (SafeSimRun0.of_hash hf ht0 hv hsafe hq).conseq le_rfl fun _ a _ hp _ => ⟨hp, fun _ hQ => hQ a⟩

theorem SafeSimRun.steps_then {image : Image} {s t : MachineState} {k cyc : Nat}
    {α : Type} {ideal : OracleComp HashSpec α} {m : Nat}
    {P : MachineState → α → ExecCost → Prop}
    (hs : SafeSteps image s k cyc t) (hr : SafeSimRun image t ideal m P) :
    SafeSimRun image s ideal (k + m)
      (fun u a c => ∃ c', P u a c' ∧ c'.steps ≤ m ∧ c = (ExecCost.mk k cyc 0 0).add c') :=
  (SafeSimRun0.steps_then hs hr).conseq le_rfl fun _ _ _ ⟨c', ⟨hp, ho⟩, h1, h2⟩ _ => ⟨⟨c', hp, h1, h2⟩, ho⟩

theorem SafeSimRun.then_steps_var {image : Image} {s : MachineState}
    {α : Type} {ideal : OracleComp HashSpec α} {m M : Nat}
    {P Q : MachineState → α → ExecCost → Prop}
    (hr : SafeSimRun image s ideal m P)
    (hs : ∀ t a c, P t a c → c.steps ≤ m →
      ∃ k cyc u, k ≤ M ∧ SafeSteps image t k cyc u ∧ Q u a (c.add ⟨k, cyc, 0, 0⟩)) :
    SafeSimRun image s ideal (m + M) Q :=
  SafeSimRun0.then_steps_var hr fun t a c ⟨hp, ho⟩ hst =>
    let ⟨k, cyc, u, hk, hs', hq⟩ := hs t a c hp hst
    ⟨k, cyc, u, hk, hs', hq, ho⟩

theorem SafeSimRun.then_steps {image : Image} {s : MachineState}
    {α : Type} {ideal : OracleComp HashSpec α} {m k cyc : Nat}
    {P : MachineState → α → ExecCost → Prop} {f : MachineState → MachineState}
    (hr : SafeSimRun image s ideal m P)
    (hs : ∀ t a c, P t a c → c.steps ≤ m → SafeSteps image t k cyc (f t)) :
    SafeSimRun image s ideal (m + k)
      (fun u a c => ∃ t c', P t a c' ∧ c'.steps ≤ m ∧ u = f t ∧ c = c'.add ⟨k, cyc, 0, 0⟩) :=
  (SafeSimRun0.then_steps hr fun t a c hp hst => hs t a c hp.1 hst).conseq le_rfl
    fun _ _ _ ⟨t, c', ⟨hp, ho⟩, h1, h2, h3⟩ _ => ⟨⟨t, c', hp, h1, h2, h3⟩, ho⟩

theorem SafeSimRun.bind {image : Image} {s : MachineState} {α β : Type}
    {ideal₁ : OracleComp HashSpec α} {ideal₂ : α → OracleComp HashSpec β}
    {m₁ m₂ : Nat}
    {P₁ : MachineState → α → ExecCost → Prop}
    {P₂ : MachineState → α → ExecCost → MachineState → β → ExecCost → Prop}
    (h₁ : SafeSimRun image s ideal₁ m₁ P₁)
    (h₂ : ∀ t a c₁, P₁ t a c₁ → c₁.steps ≤ m₁ →
      SafeSimRun image t (ideal₂ a) m₂ (P₂ t a c₁)) :
    SafeSimRun image s (ideal₁ >>= ideal₂) (m₁ + m₂)
      (fun u b c => ∃ t a c₁ c₂, P₁ t a c₁ ∧ c₁.steps ≤ m₁ ∧
        P₂ t a c₁ u b c₂ ∧ c₂.steps ≤ m₂ ∧ c = c₁.add c₂) :=
  (SafeSimRun0.bind h₁ fun t a c₁ hp hst => h₂ t a c₁ hp.1 hst).conseq le_rfl
    fun _ _ _ ⟨t, a, c₁, c₂, ⟨hp₁, ho₁⟩, hs₁, ⟨hp₂, ho₂⟩, hs₂, hc⟩ _ =>
      ⟨⟨t, a, c₁, c₂, hp₁, hs₁, hp₂, hs₂, hc⟩, ho₁.bind ho₂⟩

theorem SafeSimRun.bind_flat {image : Image} {s : MachineState} {α β : Type}
    {ideal₁ : OracleComp HashSpec α} {ideal₂ : α → OracleComp HashSpec β}
    {m₁ m₂ : Nat}
    {P₁ : MachineState → α → ExecCost → Prop} {Q : MachineState → β → ExecCost → Prop}
    (h₁ : SafeSimRun image s ideal₁ m₁ P₁)
    (h₂ : ∀ t a c₁, P₁ t a c₁ → c₁.steps ≤ m₁ →
      SafeSimRun image t (ideal₂ a) m₂ (fun u b c₂ => Q u b (c₁.add c₂))) :
    SafeSimRun image s (ideal₁ >>= ideal₂) (m₁ + m₂) Q :=
  (h₁.bind h₂).conseq le_rfl fun _ _ _ ⟨_, _, _, _, _, _, hq, _, hc⟩ _ => hc ▸ hq

theorem SafeSimRun.map {image : Image} {s : MachineState} {α β : Type}
    {ideal : OracleComp HashSpec α} {m : Nat}
    {P : MachineState → α → ExecCost → Prop}
    (hr : SafeSimRun image s ideal m P) (f : α → β) :
    SafeSimRun image s (f <$> ideal) m (fun t b c => ∃ a, P t a c ∧ b = f a) :=
  (SafeSimRun0.map hr f).conseq le_rfl fun _ _ _ ⟨a, ⟨hp, ho⟩, hf⟩ _ =>
    ⟨⟨a, hp, hf⟩, by rw [map_eq_bind_pure_comp]; exact hf ▸ Out.bind ho (Out.pure (f a))⟩

theorem SafeSimRun.steps_run {image : Image} {s t : MachineState} {k cyc m M : Nat}
    {α : Type} {ideal : OracleComp HashSpec α} {P : MachineState → α → ExecCost → Prop}
    (hs : SafeSteps image s k cyc t)
    (hr : SafeSimRun image t ideal m (fun u a c => P u a ((ExecCost.mk k cyc 0 0).add c)))
    (hM : k + m ≤ M) : SafeSimRun image s ideal M P :=
  (hr.steps_then hs).conseq hM fun _ _ _ ⟨_, hp, _, hc⟩ _ => hc ▸ hp


/-! ### PC-guarded safe multi-step execution (`PSteps`) -/

inductive PSteps (image : Image) (P : Word → Prop) : MachineState → Nat → Nat → MachineState → Prop where
  | refl (s : MachineState) : PSteps image P s 0 0 s
  | step {s t u : MachineState} {i : Instruction} {k c : Nat}
      (hf : fetch image s = some i) (hs : ordinaryStep s i = some t)
      (hsafe : SafeInstr s i) (hp : P s.pc) (tail : PSteps image P t k c u) :
      PSteps image P s (k + 1) (instructionCycles i + c) u

theorem PSteps.of_eq {image : Image} {P : Word → Prop} {s t : MachineState} {k c k' c' : Nat}
    (h : PSteps image P s k c t) (hk : k = k') (hc : c = c') : PSteps image P s k' c' t := by
  subst hk hc; exact h

theorem PSteps.trans {image : Image} {P : Word → Prop} {s t u : MachineState} {k₁ c₁ k₂ c₂ : Nat}
    (h₁ : PSteps image P s k₁ c₁ t) (h₂ : PSteps image P t k₂ c₂ u) :
    PSteps image P s (k₁ + k₂) (c₁ + c₂) u := by
  induction h₁ with
  | refl => simpa using h₂
  | @step s t u i k c hf hs hsafe hp _ ih =>
    exact PSteps.of_eq (PSteps.step hf hs hsafe hp (ih h₂)) (by omega) (by omega)

theorem PSteps.mono {image : Image} {P Q : Word → Prop} (hPQ : ∀ pc, P pc → Q pc)
    {s t : MachineState} {k c : Nat} (h : PSteps image P s k c t) : PSteps image Q s k c t := by
  induction h with
  | refl s => exact .refl s
  | step hf hs hsafe hp _ ih => exact .step hf hs hsafe (hPQ _ hp) ih

theorem PSteps.toSafe {image : Image} {P : Word → Prop} {s t : MachineState} {k c : Nat}
    (h : PSteps image P s k c t) : SafeSteps image s k c t := by
  induction h with
  | refl s => exact .refl s
  | step hf hs hsafe _ _ ih => exact .step hf hs hsafe ih

theorem PSteps.toSteps {image : Image} {P : Word → Prop} {s t : MachineState} {k c : Nat}
    (h : PSteps image P s k c t) : Steps image s k c t :=
  h.toSafe.toSteps

theorem PSteps.of_ret {image : Image} {P : Word → Prop} {base : Word} {code : List (BitVec 32)}
    (hcode : CodeAt image base code) (idx : Nat) (hw : code[idx]? = some 0x00008067#32)
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * idx)) (hp : P s.pc) :
    PSteps image P s 1 1 (s.setPC (s.getReg .x1 &&& ~~~1#64)) := by
  have hf : fetch image s = some (.base (.JALR .x0 .x1 0#12)) := by
    rw [CodeAt.fetch_at hcode idx _ hw s hpc, decode_ret]
  have hs : ordinaryStep s (.base (.JALR .x0 .x1 0#12)) =
      some (s.setPC (s.getReg .x1 &&& ~~~1#64)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, MachineState.setReg, signExtend12]
  exact PSteps.step hf hs trivial hp (PSteps.refl _)

theorem PSteps.of_jal {image : Image} {P : Word → Prop} {s : MachineState} {rd : Reg} {off : BitVec 21}
    (hf : fetch image s = some (.base (.JAL rd off))) (hp : P s.pc) :
    PSteps image P s 1 1 ((s.setReg rd (s.pc + 4#64)).setPC (s.pc + signExtend21 off)) := by
  have hs : ordinaryStep s (.base (.JAL rd off)) =
      some ((s.setReg rd (s.pc + 4#64)).setPC (s.pc + signExtend21 off)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr]
  exact PSteps.step hf hs trivial hp (PSteps.refl _)

theorem PSteps.of_jr {image : Image} {P : Word → Prop} {s : MachineState} {rs1 : Reg}
    (hf : fetch image s = some (.base (.JALR .x0 rs1 0#12))) (hp : P s.pc) :
    PSteps image P s 1 1 (s.setPC (s.getReg rs1 &&& ~~~1#64)) := by
  have hs : ordinaryStep s (.base (.JALR .x0 rs1 0#12)) =
      some (s.setPC (s.getReg rs1 &&& ~~~1#64)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, MachineState.setReg, signExtend12]
  exact PSteps.step hf hs trivial hp (PSteps.refl _)

/-! ### Symbolic execution soundness into `PSteps` -/

theorem symRunAux_psteps_sound (cfg : Config) (image : Image) (P : Word → Prop) (s : MachineState) :
    ∀ (code : List (BitVec 32)) (pc : Word) (fuel : Nat) (σ : SymState) (r : Result),
      symRunAux cfg code pc fuel σ = some r →
      symRunConstSafe cfg code pc fuel σ = true →
      CodeAt image pc code →
      (∀ j < code.length, P (pc + BitVec.ofNat 64 (4 * j))) →
      (∀ o ∈ r.st.obl, o.holdsSafe s) →
      PSteps image P (σ.toState s pc) r.steps r.cycles (r.toState s) ∧ σ.obl ⊆ r.st.obl ∧
        (r.stop = .ecall → fetch image (r.toState s) = some (.base .ECALL)) := by
  intro code
  induction code with
  | nil =>
    intro pc fuel σ r h _ _ _ _
    cases fuel <;> simp only [symRunAux, Option.some.injEq] at h <;> subst h <;>
      exact ⟨PSteps.refl _, List.Subset.refl _, by simp⟩
  | cons w ws ih =>
    intro pc fuel σ r h hcs hcode hP hobl
    cases fuel with
    | zero =>
      simp only [symRunAux, Option.some.injEq] at h; subst h
      exact ⟨PSteps.refl _, List.Subset.refl _, by simp⟩
    | succ f =>
      simp only [symRunAux] at h
      simp only [symRunConstSafe] at hcs
      have hP0 : P pc := by
        have := hP 0 (by simp)
        simpa using this
      have hPtail : ∀ j < ws.length, P ((pc + 4#64) + BitVec.ofNat 64 (4 * j)) := by
        intro j hj
        have := hP (j + 1) (by simp; omega)
        have heq : (pc + 4#64) + BitVec.ofNat 64 (4 * j) = pc + BitVec.ofNat 64 (4 * (j + 1)) := by
          rw [BitVec.add_assoc]; congr 1
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        rw [heq]; exact this
      split at h
      · cases h
      · rename_i i hdec
        simp only [hdec] at hcs
        split at h
        · rename_i he
          simp only [Option.some.injEq] at h; subst h
          refine ⟨PSteps.refl _, List.Subset.refl _, fun _ => ?_⟩
          rw [hcode.fetch _ rfl, hdec, isEcall_eq he]
        · rename_i hne
          simp only [hne] at hcs
          split at h
          · cases h
          · rename_i m hcl
            simp only [hcl] at hcs
            have ⟨hcs_m, hcs_rest⟩ : symMicroConstSafe σ m = true ∧
                (match symMicro cfg pc σ m with | none => false | some (σ', none) => symRunConstSafe cfg ws (pc + 4) f σ' | some (_, some _) => true) = true := by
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
                obtain ⟨hsteps, hsub, hec⟩ := ih (pc + 4) f σ' r' hr' hcs_rest hcode.tail hPtail hobl
                obtain ⟨hsub', hexec⟩ := symMicro_sound hm s (fun o ho => Oblig.holdsSafe_toHolds (hobl o (hsub ho)))
                have hsafe := symMicro_safe hm hcs_m s (fun o ho => hobl o (hsub ho))
                refine ⟨?_, List.Subset.trans hsub' hsub, hec⟩
                refine PSteps.step ((hcode.fetch (σ.toState s pc) rfl).trans hdec) ?_ (classify_safe hcl hsafe) (by simpa [SymState.toState] using hP0) hsteps
                rw [classify_sound hcl, hexec]; rfl
            · rename_i σ' t hm
              simp only [Option.some.injEq] at h; subst h
              obtain ⟨hsub', hexec⟩ := symMicro_sound hm s (fun o ho => Oblig.holdsSafe_toHolds (hobl o ho))
              have hsafe := symMicro_safe hm hcs_m s hobl
              refine ⟨?_, hsub', ?_⟩
              · refine PSteps.step (i := i) ((hcode.fetch (σ.toState s pc) rfl).trans hdec) ?_ (classify_safe hcl hsafe) (by simpa [SymState.toState] using hP0) (PSteps.refl _)
                rw [classify_sound hcl, hexec]; rfl
              · intro hst; cases m <;> cases hst

theorem symRun_psteps_sound {cfg : Config} {image : Image} {P : Word → Prop}
    {code : List (BitVec 32)} {pc : Word} {fuel : Nat} {r : Result}
    (hrun : symRun cfg code pc fuel = some r)
    (hcode : CodeAt image pc code) (hP : ∀ j < code.length, P (pc + BitVec.ofNat 64 (4 * j)))
    (s : MachineState) (hpc : s.pc = pc) (hobl : r.obligsSafe s)
    (hcs : symRunConstSafe cfg code pc fuel SymState.init = true := by decide) :
    PSteps image P s r.steps r.cycles (r.toState s) := by
  have := (symRunAux_psteps_sound cfg image P s code pc fuel _ r hrun hcs hcode hP
    ((Oblig.allSafe_iff s _).mp hobl)).1
  rwa [← hpc, SymState.init_toState] at this

theorem PSteps.relocate {image : Image} {P : Word → Prop} {sub : List (BitVec 32)} {pc : Word}
    (hcode : CodeAt image pc sub) (hindep : allPcIndep sub = true)
    (hP : ∀ j < sub.length, P (pc + BitVec.ofNat 64 (4 * j)))
    {s t : MachineState} {k cyc : Nat}
    (h : SafeSteps ⟨sub, []⟩ s k cyc t) :
    PSteps image P (s.setPC (s.pc + (pc - 0x1000#64))) k cyc (t.setPC (t.pc + (pc - 0x1000#64))) := by
  induction h with
  | refl u => exact PSteps.refl _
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
      have hp' : P (u.setPC (u.pc + (pc - 0x1000#64))).pc := by
        change P (u.pc + (pc - 0x1000#64))
        rw [hpc_eq]; exact hP idx hidx_lt
      exact PSteps.step hf' (ordinaryStep_reloc (pc - 0x1000#64) hind hs) (SafeInstr_setPC hsafe) hp' ih

theorem symRun_psteps_reloc {cfg : Config} {image : Image} {P : Word → Prop}
    {sub : List (BitVec 32)} {pc : Word} {fuel : Nat} {r : Result}
    (hrun : symRun cfg sub 0x1000#64 fuel = some r)
    (hindep : allPcIndep sub = true)
    (hcode : CodeAt image pc sub)
    (hP : ∀ j < sub.length, P (pc + BitVec.ofNat 64 (4 * j)))
    (s : MachineState) (hpc : s.pc = pc) (hobl : r.obligsSafe s)
    (hcs : symRunConstSafe cfg sub 0x1000#64 fuel SymState.init = true := by decide) :
    PSteps image P s r.steps r.cycles (r.st.toState s (r.pc.eval s + (pc - 0x1000#64))) := by
  have hcode0 : CodeAt ⟨sub, []⟩ 0x1000#64 sub := by
    refine ⟨by decide, by decide, ?_, by simp⟩
    have h1 := hcode.1; have h3 := hcode.2.2.1; have h4 : (0x1000#64 : Word).toNat = 0x1000 := rfl; omega
  have hsteps := symRun_safe_sound hrun hcode0 (s.setPC 0x1000#64) rfl
    ((Oblig.allSafe_setPC s 0x1000#64 r.st.obl).mpr hobl) hcs
  have hrel := PSteps.relocate hcode hindep hP hsteps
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


end ShrincsGolfCandidate.S2769.Machine.S54KgVmSafe
end

/-! ## Formerly module `ShrincsGolfCandidate.Match.Machine.S54KgImg` -/
section
set_option Elab.async false

/-!
# Native `S = 2,754` Keygen Guest Image (`S54KgImg.lean`)
Native code: 1210 words (4840 B) + 80 B data = 4920 B.
-/

namespace ShrincsGolfCandidate.S2769.Machine.S54Kg

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base

abbrev KG_SP69 : Nat := 0xfffd30
abbrev KG_ROOT_ADDR : Nat := 0xfffff0

def CODE_boot_fg : List (BitVec 32) := [
  0x00004537#32, 0x90050513#32, 0x02a00613#32, 0x00700693#32, 0x00008f37#32, 0x04800f93#32, 0x00900713#32, 0x00015283#32,
  0x00210113#32, 0x00052023#32, 0x00450513#32, 0x00003337#32, 0x5c030313#32, 0x00060393#32, 0x00000e13#32, 0x02de7e33#32,
  0x001e0e13#32, 0x00f2fe93#32, 0x01de0e33#32, 0x00fe7e13#32, 0x0042d293#32, 0x01cf1eb3#32, 0x01d36333#32, 0x03fe0eb3#32,
  0x006e8eb3#32, 0x01d52023#32, 0x00450513#32, 0xfff38393#32, 0xfc0396e3#32, 0xfff70713#32, 0xfa0712e3#32, 0x00052023#32
]

def CODE_boot_ms_row : List (BitVec 32) := [
  0x010003b7#32, 0xd3038393#32, 0x19c00293#32, 0x0053b023#32, 0x00500293#32, 0x0053b423#32, 0x04038393#32, 0x000011b7#32,
  0x01800413#32, 0x00190fb7#32, 0x005b8e37#32, 0x700036b7#32, 0x20068693#32, 0x100000b7#32, 0x00010eb7#32, 0x01210713#32,
  0x00100593#32, 0x00a00493#32, 0x00100f13#32, 0x00015303#32, 0x00210113#32, 0x0063b823#32, 0x00131313#32, 0x02830333#32,
  0x0063b423#32, 0x00b31333#32, 0x406f82b3#32, 0x0053b023#32, 0x006f8fb3#32, 0x00075503#32, 0x00270713#32, 0x01f57293#32,
  0x00328313#32, 0x0263b423#32, 0x02057793#32, 0x00078a63#32, 0x01000293#32, 0x02029293#32, 0x02428293#32, 0x0080006f#32,
  0x005f12b3#32, 0x0053bc23#32, 0x00b30533#32, 0x00af1533#32, 0x40ae02b3#32, 0x0253b023#32, 0x01e59863#32, 0x0253bc23#32,
  0x00ae0e33#32, 0x0100006f#32, 0x03c3bc23#32, 0x00151513#32, 0x00ae0e33#32, 0x00be92b3#32, 0x405682b3#32, 0x0253b823#32,
  0x401686b3#32, 0x04038393#32, 0x00158593#32, 0xf695e0e3#32, 0x01000137#32, 0xd3010113#32, 0x2680006f#32
]

def CODE_mulmod43 : List (BitVec 32) := [
  0x02d502b3#32, 0x02d53333#32, 0x02d583b3#32, 0x02d5be33#32, 0x02d60f33#32, 0x01ee0e33#32, 0x00e282b3#32, 0x00e2bf33#32,
  0x01e30333#32, 0x00730333#32, 0x00733f33#32, 0x01ee0e33#32, 0x00f30333#32, 0x00f33f33#32, 0x01ee0e33#32, 0x010e0e33#32,
  0x007e1e13#32, 0x03935393#32, 0x007e6e33#32, 0x08700f13#32, 0x03ee58b3#32, 0x03ee7e33#32, 0x01589513#32, 0x41150533#32,
  0x00a28533#32, 0x005532b3#32, 0x407e03b3#32, 0x03939393#32, 0x007305b3#32, 0x005585b3#32, 0x0055b2b3#32, 0x007e5613#32,
  0x00560633#32, 0x02060a63#32, 0x00200f37#32, 0xffff0f13#32, 0x01e502b3#32, 0x01e2b333#32, 0x00658333#32, 0x03935313#32,
  0x00700f13#32, 0x01e31a63#32, 0x00188893#32, 0x00028513#32, 0x00000593#32, 0x00000613#32, 0x00008067#32
]

def CODE_mulmod129 : List (BitVec 32) := [
  0xfd010113#32, 0x02113423#32, 0x00a13023#32, 0x00b13423#32, 0x00c13823#32, 0x01571293#32, 0x0152d293#32, 0x00513c23#32,
  0x02b75293#32, 0x01579313#32, 0x0062e2b3#32, 0x01529293#32, 0x0152d293#32, 0x02513023#32, 0x0167d693#32, 0x02a81313#32,
  0x0066e6b3#32, 0x00000713#32, 0x00000793#32, 0x00000813#32, 0xef5ff0ef#32, 0x00100693#32, 0x02b69693#32, 0x00000713#32,
  0x00000793#32, 0x00000813#32, 0xeddff0ef#32, 0x00050713#32, 0x00058793#32, 0x00060813#32, 0x00013503#32, 0x00813583#32,
  0x01013603#32, 0x02013683#32, 0xebdff0ef#32, 0x00100693#32, 0x02b69693#32, 0x00000713#32, 0x00000793#32, 0x00000813#32,
  0xea5ff0ef#32, 0x00050713#32, 0x00058793#32, 0x00060813#32, 0x00013503#32, 0x00813583#32, 0x01013603#32, 0x01813683#32,
  0xe85ff0ef#32, 0x02813083#32, 0x03010113#32, 0x00008067#32
]

def CODE_addmod129 : List (BitVec 32) := [
  0x00e50533#32, 0x00e532b3#32, 0x00f585b3#32, 0x00f5b333#32, 0x005585b3#32, 0x0055b2b3#32, 0x00530333#32, 0x01060633#32,
  0x00660633#32, 0xffe002b7#32, 0x00128293#32, 0x00700313#32, 0x03931313#32, 0xfff30313#32, 0x005533b3#32, 0x40550e33#32,
  0x40658f33#32, 0x0065b733#32, 0x007f37b3#32, 0x407f0f33#32, 0x00f763b3#32, 0x00100713#32, 0x00770733#32, 0x00e66863#32,
  0x000e0513#32, 0x000f0593#32, 0x40e60633#32, 0x00008067#32
]

def CODE_submod129 : List (BitVec 32) := [
  0x00e532b3#32, 0x40e50533#32, 0x00f5b333#32, 0x40f585b3#32, 0x0055b3b3#32, 0x405585b3#32, 0x00736333#32, 0x00680833#32,
  0x010633b3#32, 0x41060633#32, 0x02038e63#32, 0xffe002b7#32, 0x00128293#32, 0x00700313#32, 0x03931313#32, 0xfff30313#32,
  0x00550533#32, 0x005533b3#32, 0x006585b3#32, 0x0065be33#32, 0x007585b3#32, 0x0075b3b3#32, 0x007e0e33#32, 0x00160613#32,
  0x01c60633#32, 0x00008067#32
]

def CODE_ht_tree : List (BitVec 32) := [
  0x00003337#32, 0x00130313#32, 0x0001b423#32, 0x01003383#32, 0x0071b823#32, 0x01803383#32, 0x0071bc23#32, 0x00004937#32,
  0x000054b7#32, 0x4c048493#32, 0x00090613#32, 0x00018513#32, 0x04000593#32, 0x00000293#32, 0x000103b7#32, 0x0061b023#32,
  0x00000073#32, 0x00730333#32, 0x02060613#32, 0xfe9668e3#32, 0x000069b7#32, 0x00009a37#32, 0x920a0a13#32, 0x00000513#32,
  0x00000593#32, 0x00000613#32, 0x00100693#32, 0x02069693#32, 0x00000793#32, 0x00000813#32, 0xffc48a93#32, 0x000ae703#32,
  0xd1dff0ef#32, 0x011aa023#32, 0xffca8a93#32, 0xff2af8e3#32, 0x00a9b023#32, 0x00b9b423#32, 0x00c9b823#32, 0x02098993#32,
  0xfb49eee3#32, 0x00000413#32, 0x01200493#32, 0x00006937#32, 0x000099b7#32, 0x00010a37#32, 0x00098293#32, 0x0000d337#32,
  0x0002b023#32, 0x0002b423#32, 0x0002b823#32, 0x02028293#32, 0xfe62e8e3#32, 0x00000a93#32, 0x14900b13#32, 0x00100b93#32,
  0x00000c13#32, 0x00000c93#32, 0x000a8293#32, 0x00000393#32, 0x00900e13#32, 0x00139393#32, 0x0012f313#32, 0x0063e3b3#32,
  0x0012d293#32, 0xfffe0e13#32, 0xfe0e16e3#32, 0x005a9293#32, 0x005902b3#32, 0x0002b503#32, 0x0082b583#32, 0x0102b603#32,
  0x00539393#32, 0x007983b3#32, 0x00a3b023#32, 0x00b3b423#32, 0x00c3b823#32, 0x000b8713#32, 0x000c0793#32, 0x000c8813#32,
  0xd19ff0ef#32, 0x005a9293#32, 0x005902b3#32, 0x00a2b023#32, 0x00b2b423#32, 0x00c2b823#32, 0x000b8513#32, 0x000c0593#32,
  0x000c8613#32, 0x000b8713#32, 0x000c0793#32, 0x000c8813#32, 0xdb9ff0ef#32, 0x00050b93#32, 0x00058c13#32, 0x00060c93#32,
  0x001a8a93#32, 0xf76ae2e3#32, 0x00100a93#32, 0x00800b13#32, 0x010002b7#32, 0xff028293#32, 0x0002b503#32, 0x0082b583#32,
  0x00000613#32, 0x000b0b93#32, 0x000b8e63#32, 0x00050713#32, 0x00058793#32, 0x00060813#32, 0xca1ff0ef#32, 0xfffb8b93#32,
  0xfe0b96e3#32, 0xfb810113#32, 0x00a13023#32, 0x00b13423#32, 0x00c13823#32, 0x00100293#32, 0x00513c23#32, 0x02013023#32,
  0x02013423#32, 0x00000b93#32, 0x000b8c13#32, 0x20000c93#32, 0x005c1293#32, 0x00598d33#32, 0x005a9293#32, 0x005d0db3#32,
  0x000db503#32, 0x008db583#32, 0x010db603#32, 0x01813703#32, 0x02013783#32, 0x02813803#32, 0xc41ff0ef#32, 0x02a13823#32,
  0x02b13c23#32, 0x04c13023#32, 0x00050713#32, 0x00058793#32, 0x00060813#32, 0x000d3503#32, 0x008d3583#32, 0x010d3603#32,
  0xd59ff0ef#32, 0x00adb023#32, 0x00bdb423#32, 0x00cdb823#32, 0x000d3503#32, 0x008d3583#32, 0x010d3603#32, 0x03013703#32,
  0x03813783#32, 0x04013803#32, 0xcc1ff0ef#32, 0x00ad3023#32, 0x00bd3423#32, 0x00cd3823#32, 0x001a9293#32, 0x005c0c33#32,
  0xf79c68e3#32, 0x01813503#32, 0x02013583#32, 0x02813603#32, 0x00013703#32, 0x00813783#32, 0x01013803#32, 0xbbdff0ef#32,
  0x00a13c23#32, 0x02b13023#32, 0x02c13423#32, 0x001b8b93#32, 0xf35bece3#32, 0x04810113#32, 0x001a9a93#32, 0xfffb0b13#32,
  0x20000293#32, 0xec5ae6e3#32, 0x00098293#32, 0x0000d337#32, 0x000453b7#32, 0x1c038393#32, 0x027a7463#32, 0x0002b503#32,
  0x0082b583#32, 0x0102b603#32, 0x00aa3023#32, 0x00ba3423#32, 0x00ca3823#32, 0x02028293#32, 0x018a0a13#32, 0xfc62eee3#32,
  0x00140413#32, 0xda946ae3#32, 0x00000b93#32, 0x00010cb7#32, 0x00000c13#32, 0x6e01b023#32, 0x6e01b423#32, 0x00000d93#32,
  0x00003ab7#32, 0x010b9293#32, 0x005aeab3#32, 0x000cb503#32, 0x008cb583#32, 0x010cb603#32, 0x018c8c93#32, 0x01cd9693#32,
  0x0156e6b3#32, 0x074000ef#32, 0x004d9293#32, 0x00518333#32, 0x60a33823#32, 0x60b33c23#32, 0x01b612b3#32, 0x005c6c33#32,
  0x001d8d93#32, 0x01600293#32, 0xfc5de2e3#32, 0x013c5c13#32, 0x73018513#32, 0x100a8313#32, 0x028c1393#32, 0x00736333#32,
  0x007b9593#32, 0x00070637#32, 0x00c585b3#32, 0x0465b023#32, 0x03058613#32, 0x01053283#32, 0x0055b823#32, 0x00850513#32,
  0x00858593#32, 0xfec5e8e3#32, 0x001b8b93#32, 0x19c00293#32, 0xf65be0e3#32, 0x15c0006f#32
]

def CODE_run_fold_chain : List (BitVec 32) := [
  0x01c6d293#32, 0x00d00393#32, 0x0a72ec63#32, 0x00729e63#32, 0x00018e13#32, 0x000033b7#32, 0x60038393#32, 0x000c0f13#32,
  0x00700e93#32, 0x0400006f#32, 0x01100393#32, 0x00729e63#32, 0x0d018e13#32, 0x000033b7#32, 0x7f838393#32, 0x00dc5f13#32,
  0x00200e93#32, 0x0200006f#32, 0x01300393#32, 0x04729c63#32, 0x11018e13#32, 0x000043b7#32, 0x88838393#32, 0x011c5f13#32,
  0x00100e93#32, 0x003f7f93#32, 0x029f9f93#32, 0x01f3b023#32, 0x610e3f83#32, 0x03f3b423#32, 0x618e3f83#32, 0x03f3b823#32,
  0x620e3f83#32, 0x03f3bc23#32, 0x628e3f83#32, 0x05f3b023#32, 0x002f5f13#32, 0x020e0e13#32, 0x04838393#32, 0xfffe8e93#32,
  0xfc0e92e3#32, 0xff328293#32, 0x0ac00393#32, 0x027282b3#32, 0x000048b7#32, 0x9a888893#32, 0x005888b3#32, 0x0080006f#32,
  0x00000893#32, 0x00050e13#32, 0x00058e93#32, 0x00060f13#32, 0x02a00813#32, 0x00000293#32, 0x04000593#32, 0x04018613#32,
  0x08700713#32, 0x01b59393#32, 0x00018513#32, 0x00088663#32, 0x0008d503#32, 0xffc88893#32, 0xff853303#32, 0x028f1f93#32,
  0x01f36333#32, 0x00d36333#32, 0x00653023#32, 0x01c53823#32, 0x01d53c23#32, 0x00000073#32, 0x00063e03#32, 0x00863e83#32,
  0x01063f03#32, 0x02ef7f33#32, 0x007e9e93#32, 0x007ede93#32, 0x039f1313#32, 0x006eeeb3#32, 0x007f5f13#32, 0x007686b3#32,
  0xfff80813#32, 0xfa0812e3#32, 0x000e0513#32, 0x000e8593#32, 0x000f0613#32, 0x00008067#32
]

def CODE_ms_search : List (BitVec 32) := [
  0x00010493#32, 0xf7010113#32, 0x01800913#32, 0x000509b7#32, 0x0004ba03#32, 0x0084ba83#32, 0x001a5b93#32, 0x00110b37#32,
  0x00100413#32, 0x020b0c13#32, 0x01c0006f#32, 0x00541293#32, 0x005b0c33#32, 0x000c3c83#32, 0x05447063#32, 0x55c000ef#32,
  0x0e5cfe63#32, 0x018c3383#32, 0x00039e63#32, 0x008c3283#32, 0x0012f293#32, 0x00141413#32, 0x00540433#32, 0x04048493#32,
  0xfcdff06f#32, 0x0b1000ef#32, 0x00100313#32, 0x02640263#32, 0x0cd000ef#32, 0x00c0006f#32, 0x0d5cf263#32, 0x5e4000ef#32,
  0x674000ef#32, 0xfffc8513#32, 0x0f5000ef#32, 0xfb9ff06f#32, 0x04a9bc23#32, 0x06b9bc23#32, 0x00200413#32, 0x00200d93#32,
  0x01b41663#32, 0x001d9d93#32, 0x04048493#32, 0x00541293#32, 0x005b02b3#32, 0x0002bc83#32, 0x724000ef#32, 0x08089063#32,
  0x00140413#32, 0x001a1293#32, 0xfc546ce3#32, 0x09010493#32, 0x00200413#32, 0x00200d93#32, 0x01b41663#32, 0x001d9d93#32,
  0x04048493#32, 0x510000ef#32, 0x00541293#32, 0x00598fb3#32, 0x018fb383#32, 0x03238e33#32, 0x01c68e33#32, 0x000e3703#32,
  0x008e3783#32, 0x00efb023#32, 0x00ffb423#32, 0x000fb823#32, 0x01447e63#32, 0x00641293#32, 0x005982b3#32, 0x010e5303#32,
  0x0062bc23#32, 0x012e5303#32, 0x0262bc23#32, 0x00140413#32, 0x001a1293#32, 0xfa5462e3#32, 0x3240006f#32, 0x09010493#32,
  0x00100413#32, 0x01447863#32, 0x00141413#32, 0x04048493#32, 0xff5ff06f#32, 0x00541293#32, 0x005b0c33#32, 0x000c3c83#32,
  0x015cf863#32, 0x4fc000ef#32, 0x58c000ef#32, 0xff5ff06f#32, 0x019c3423#32, 0x001302b7#32, 0x00000d13#32, 0x01a2b023#32,
  0x00828293#32, 0x001d0d13#32, 0xff9d6ae3#32, 0x1d80006f#32, 0x00541293#32, 0x005b0c33#32, 0x000c3c83#32, 0x3fc000ef#32,
  0x065cf663#32, 0x018c3383#32, 0x04039a63#32, 0x008c3283#32, 0x00641313#32, 0x006b0333#32, 0x00833383#32, 0x02833e03#32,
  0x01c38eb3#32, 0x05d2f463#32, 0x0012d513#32, 0x0012f313#32, 0x00030463#32, 0x000e0393#32, 0x00756863#32, 0x00128293#32,
  0x005c3423#32, 0xfadff06f#32, 0x00141413#32, 0x00640433#32, 0x04048493#32, 0x788000ef#32, 0xf99ff06f#32, 0x718000ef#32,
  0x73c000ef#32, 0x4f0000ef#32, 0xf89ff06f#32, 0x019c3423#32, 0x00641293#32, 0x005b02b3#32, 0x0002b283#32, 0x00118337#32,
  0x00329293#32, 0x005302b3#32, 0x00033023#32, 0x00830313#32, 0xfe536ce3#32, 0x3c0000ef#32, 0x000c8293#32, 0x032c8333#32,
  0x00668333#32, 0x00118fb7#32, 0x00172f37#32, 0x003c9393#32, 0x007f0f33#32, 0x02028663#32, 0xfe830313#32, 0xff8f0f13#32,
  0x01035e03#32, 0x003e1e13#32, 0x01cf8e33#32, 0x000e3e83#32, 0x01df3023#32, 0x005e3023#32, 0xfff28293#32, 0xfd9ff06f#32,
  0x00000d13#32, 0x00141e13#32, 0x358000ef#32, 0x0002ed83#32, 0x0c0d8a63#32, 0x00100713#32, 0x4e4000ef#32, 0xfffd8513#32,
  0x368000ef#32, 0x00000f93#32, 0x00141293#32, 0x0172f463#32, 0x0584bf83#32, 0x00050293#32, 0x2f0003ef#32, 0x00141e13#32,
  0x001e0e13#32, 0x31c000ef#32, 0x01e282b3#32, 0x0002e283#32, 0x06513823#32, 0x07013383#32, 0x06038663#32, 0x2bc000ef#32,
  0x065d0263#32, 0xfffd8513#32, 0xfff38593#32, 0x01059313#32, 0x00656333#32, 0x08613023#32, 0x00359293#32, 0x00124337#32,
  0x005302b3#32, 0x0002b283#32, 0x300000ef#32, 0x0165d303#32, 0x06613823#32, 0xfff28313#32, 0x00029a63#32, 0x318000ef#32,
  0x08013603#32, 0x3d0000ef#32, 0xfffc8313#32, 0x001302b7#32, 0x003d1393#32, 0x007282b3#32, 0x0062b023#32, 0x001d0d13#32,
  0xf95ff06f#32, 0x00000713#32, 0x434000ef#32, 0x24c000ef#32, 0x005d0a63#32, 0xfffd8513#32, 0x2b0000ef#32, 0x01655d83#32,
  0xf31ff06f#32, 0x478000ef#32, 0x28c000ef#32, 0x00000f93#32, 0x00000393#32, 0x00147e13#32, 0x000e0a63#32, 0x01747863#32,
  0x0184bf83#32, 0x0184e383#32, 0xfff38393#32, 0x0284b303#32, 0x006412b3#32, 0x0384b783#32, 0x00f282b3#32, 0x00339313#32,
  0x00628333#32, 0x0002b023#32, 0x00828293#32, 0xfe537ce3#32, 0x03000713#32, 0x001305b7#32, 0x003d1613#32, 0x00c58633#32,
  0x02c5f263#32, 0x0005b503#32, 0x00858593#32, 0x032502b3#32, 0x005682b3#32, 0x0162d283#32, 0xfe0294e3#32, 0x348000ef#32,
  0xfe1ff06f#32, 0x00147293#32, 0x00140413#32, 0xd4028ce3#32, 0xfff40413#32, 0x00145413#32, 0xfc048493#32, 0x00100293#32,
  0xd85418e3#32, 0x00200e13#32, 0x1d8000ef#32, 0x0002ed83#32, 0x040d8663#32, 0xfffd8513#32, 0x1f0000ef#32, 0x00053f03#32,
  0x0584bf83#32, 0xffff8f93#32, 0x01ff7f33#32, 0x003f1f13#32, 0x00300e13#32, 0x1ac000ef#32, 0x01e282b3#32, 0x0002e283#32,
  0xfff28593#32, 0x06b9bc23#32, 0xfffd8313#32, 0x0469bc23#32, 0x01655d83#32, 0xfa028ee3#32, 0xc75ff06f#32
]

def CODE_kg_finish : List (BitVec 32) := [
  0x0409b603#32, 0x0489b683#32, 0x0609b783#32, 0x0689b803#32, 0x40002537#32, 0x90050513#32, 0x00151513#32, 0x250000ef#32,
  0x01053703#32, 0x01375713#32, 0x0137d793#32, 0x0356f6b3#32, 0x03587833#32, 0x00f70733#32, 0x010686b3#32, 0x00169693#32,
  0x00d70733#32, 0x03577a33#32, 0x00053303#32, 0x0011d393#32, 0x00730333#32, 0x00653023#32, 0x00063383#32, 0x00753823#32,
  0x00863383#32, 0x00753c23#32, 0x01063383#32, 0x02753023#32, 0x01863383#32, 0x02753423#32, 0x00000073#32, 0x01b59393#32,
  0x00730333#32, 0x00653023#32, 0x00063383#32, 0x00753823#32, 0x00863383#32, 0x00753c23#32, 0x01063383#32, 0x02753023#32,
  0x01863383#32, 0x02753423#32, 0x00000073#32, 0x00063683#32, 0x00863703#32, 0x01063803#32, 0x01863883#32, 0x010686b3#32,
  0x0106b333#32, 0x01170733#32, 0x011737b3#32, 0x00670733#32, 0x00673333#32, 0x006787b3#32, 0x035787b3#32, 0x0356b333#32,
  0x035686b3#32, 0x035733b3#32, 0x03570733#32, 0x007787b3#32, 0x00670733#32, 0x00673333#32, 0x006787b3#32, 0x014787b3#32,
  0x00f686b3#32, 0x00f6b333#32, 0x00670733#32, 0x00673333#32, 0x006686b3#32, 0x00e6f333#32, 0x00130313#32, 0x00031663#32,
  0x00000693#32, 0x00000713#32, 0x02d03023#32, 0x02e03423#32, 0x00100293#32, 0x00000513#32, 0x00000073#32
]

def CODE_ms_fix_cap : List (BitVec 32) := [
  0x00d00293#32, 0x01747463#32, 0x0104b283#32, 0x00008067#32
]

def CODE_ms_res : List (BitVec 32) := [
  0x00000f13#32, 0x020f8863#32, 0x020f9e93#32, 0x020ede93#32, 0x020fde13#32, 0x0002bf03#32, 0x0082b303#32, 0x03d37333#32,
  0x03c30333#32, 0x03df7f33#32, 0x006f0f33#32, 0x03df7f33#32, 0x003f1f13#32, 0x00038067#32
]

def CODE_ms_ub_head : List (BitVec 32) := [
  0x0684b303#32, 0x0784b383#32, 0x006e12b3#32, 0x007282b3#32, 0x00008067#32
]

def CODE_ms_base : List (BitVec 32) := [
  0x0084b283#32, 0x028282b3#32, 0x0004b303#32, 0x006286b3#32, 0x00008067#32
]

def CODE_ms_kids : List (BitVec 32) := [
  0x0484be03#32, 0x00141e93#32, 0x03ce8eb3#32, 0x0404b303#32, 0x006e8eb3#32, 0x03250533#32, 0x00ae8533#32, 0x032585b3#32,
  0x00be85b3#32, 0x01c585b3#32, 0x00008067#32
]

def CODE_ms_hjoin : List (BitVec 32) := [
  0x06113c23#32, 0x00053603#32, 0x00853683#32, 0x0005b783#32, 0x0085b803#32, 0x01041513#32, 0x0304b283#32, 0x00550533#32,
  0x074000ef#32, 0x07813083#32, 0x0400006f#32
]

def CODE_ms_htip : List (BitVec 32) := [
  0xe0040513#32, 0x20000593#32, 0x00b47463#32, 0xf9c40513#32, 0x00751513#32, 0x000705b7#32, 0x00b50533#32, 0x04053303#32,
  0x021c9593#32, 0x00b36333#32, 0x00653023#32, 0x00000293#32, 0x04000593#32, 0x04018613#32, 0x00000073#32
]

def CODE_hout_nodem : List (BitVec 32) := [
  0x08700393#32, 0x00063503#32, 0x00863583#32, 0x01063303#32, 0x02737333#32, 0x00859593#32, 0x0085d593#32, 0x03831313#32,
  0x0065e5b3#32, 0x00000613#32, 0x00008067#32
]

def CODE_hash_merge_m : List (BitVec 32) := [
  0x00a1b023#32, 0x00c1b823#32, 0x00d1bc23#32, 0x02f1b023#32, 0x0301b423#32, 0x00000293#32, 0x00018513#32, 0x04000593#32,
  0x04018613#32, 0x00000073#32, 0x00008067#32
]

def CODE_ms_append : List (BitVec 32) := [
  0x0084b283#32, 0x028282b3#32, 0x0004b303#32, 0x006286b3#32, 0x032c82b3#32, 0x005682b3#32, 0x00a2b023#32, 0x00b2b423#32,
  0x00c2b823#32, 0x001c8c93#32, 0x019c3023#32, 0x00008067#32
]

def CODE_ms_link : List (BitVec 32) := [
  0x032502b3#32, 0x005682b3#32, 0xe7dff3ef#32, 0x0284b303#32, 0x00641333#32, 0x00f30333#32, 0x01e30333#32, 0x00150513#32,
  0x00430293#32, 0x0002ee03#32, 0x00a2a023#32, 0x000e1663#32, 0x00a32023#32, 0x00008067#32, 0xfffe0e13#32, 0x032e02b3#32,
  0x005682b3#32, 0x00e51533#32, 0x0102be03#32, 0x00ae6e33#32, 0x01c2b823#32, 0x00008067#32
]

def CODE_ms_mark : List (BitVec 32) := [
  0x06113c23#32, 0xe75ff0ef#32, 0x07813083#32, 0x001182b7#32, 0x003d9313#32, 0x006282b3#32, 0xff82b283#32, 0x00124fb7#32,
  0x40e00733#32, 0x02028c63#32, 0xfff28313#32, 0x032303b3#32, 0x007683b3#32, 0x0123de03#32, 0x003e1e13#32, 0x01cf8e33#32,
  0x00e2feb3#32, 0x01de3023#32, 0x001722b7#32, 0x00331313#32, 0x006282b3#32, 0x0002b283#32, 0xfcdff06f#32, 0x00008067#32
]

def CODE_ms_twins : List (BitVec 32) := [
  0x06113c23#32, 0xe15ff0ef#32, 0x07813083#32, 0x00000893#32, 0x00146537#32, 0x0058c5b7#32, 0x003c9613#32, 0x10060c63#32,
  0x00050293#32, 0x00c50333#32, 0x00d2b023#32, 0x01868693#32, 0x00828293#32, 0xfe62eae3#32, 0x00800713#32, 0x08c77e63#32,
  0x00000293#32, 0x00e287b3#32, 0x00c7e463#32, 0x00060793#32, 0x00e78833#32, 0x00c86463#32, 0x00060813#32, 0x00550333#32,
  0x00558e33#32, 0x00080293#32, 0x010586b3#32, 0x00f503b3#32, 0x00038793#32, 0x01050833#32, 0x00033e83#32, 0x0003bf03#32,
  0x02f37863#32, 0x0303f063#32, 0x000eb883#32, 0x000f3f83#32, 0x01f8ea63#32, 0x01f89e63#32, 0x008eb883#32, 0x008f3f83#32,
  0x011fe863#32, 0x01de3023#32, 0x00830313#32, 0x00c0006f#32, 0x01ee3023#32, 0x00838393#32, 0x008e0e13#32, 0xfade6ee3#32,
  0xf8c2e2e3#32, 0x00050293#32, 0x00058513#32, 0x00028593#32, 0x00171713#32, 0xf69ff06f#32, 0x00000893#32, 0x00c50633#32,
  0xff860613#32, 0x00100f93#32, 0x030f9f93#32, 0x04c57463#32, 0x00053e83#32, 0x00853f03#32, 0x00850513#32, 0x000eb283#32,
  0x000f3303#32, 0xfe6294e3#32, 0x008eb283#32, 0x008f3303#32, 0xfc629ee3#32, 0x00100893#32, 0x010eb283#32, 0x01f2e2b3#32,
  0x005eb823#32, 0x010f3283#32, 0x01f2e2b3#32, 0x005f3823#32, 0xfbdff06f#32, 0x00008067#32
]

def CODE_ms_pair : List (BitVec 32) := [
  0x010c3503#32, 0x018c3583#32, 0xfff58593#32, 0x008c3283#32, 0x0012f293#32, 0x00029863#32, 0x00050313#32, 0x00058513#32,
  0x00030593#32, 0x00008067#32
]

def CODE_ms_next_pair : List (BitVec 32) := [
  0x08113423#32, 0x01059313#32, 0x00656333#32, 0x08613023#32, 0xcbdff0ef#32, 0x008c3283#32, 0x0012f293#32, 0x00058313#32,
  0x00029463#32, 0x00050313#32, 0x01435303#32, 0x006c3c23#32, 0xcc9ff0ef#32, 0x08013603#32, 0x08813083#32, 0x00008067#32
]

def CODE_ms_read : List (BitVec 32) := [
  0x08113423#32, 0x06a13823#32, 0xc71ff0ef#32, 0x00000f93#32, 0x01747463#32, 0x0184bf83#32, 0x02000713#32, 0x0204b783#32,
  0xd89ff0ef#32, 0x00147313#32, 0x00140293#32, 0x00030463#32, 0xfff40293#32, 0x0284b303#32, 0x006292b3#32, 0x00f282b3#32,
  0x01e282b3#32, 0x0002e283#32, 0x07013383#32, 0x00145413#32, 0xfc048493#32, 0x00541313#32, 0x006b0c33#32, 0x008c3303#32,
  0x00130313#32, 0x006c3423#32, 0x007c3823#32, 0x005c3c23#32, 0x000c3c83#32, 0x08813083#32, 0x00008067#32
]

def s54KgCode : List (BitVec 32) :=
  CODE_boot_fg ++ CODE_boot_ms_row ++ CODE_mulmod43 ++ CODE_mulmod129 ++ CODE_addmod129 ++ CODE_submod129 ++ CODE_ht_tree ++ CODE_run_fold_chain ++ CODE_ms_search ++ CODE_kg_finish ++ CODE_ms_fix_cap ++ CODE_ms_res ++ CODE_ms_ub_head ++ CODE_ms_base ++ CODE_ms_kids ++ CODE_ms_hjoin ++ CODE_ms_htip ++ CODE_hout_nodem ++ CODE_hash_merge_m ++ CODE_ms_append ++ CODE_ms_link ++ CODE_ms_mark ++ CODE_ms_twins ++ CODE_ms_pair ++ CODE_ms_next_pair ++ CODE_ms_read

def s54KgData : List Byte := [
  0#8, 0#8, 2#8, 0#8, 4#8, 0#8, 5#8, 0#8, 119#8, 15#8, 88#8, 2#8, 73#8, 231#8, 89#8, 37#8,
  73#8, 71#8, 92#8, 28#8, 221#8, 5#8, 34#8, 2#8, 218#8, 0#8, 160#8, 0#8, 121#8, 0#8, 140#8, 0#8,
  13#8, 0#8, 5#8, 0#8, 19#8, 0#8, 8#8, 0#8, 7#8, 0#8, 38#8, 0#8, 5#8, 0#8, 4#8, 0#8,
  5#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8,
  170#8, 104#8, 166#8, 223#8, 241#8, 129#8, 245#8, 210#8, 96#8, 123#8, 148#8, 161#8, 202#8, 68#8, 202#8, 57#8
]

def s54KgImage : Image := ⟨s54KgCode, s54KgData⟩

theorem s54Kg_codeLen : s54KgCode.length = 1210 := by decide +kernel
theorem s54Kg_dataLen : s54KgData.length = 80 := by decide +kernel
theorem s54Kg_byteSize : s54KgImage.byteSize = 4920 := by decide +kernel
theorem dataBase_s54Kg : dataBase s54KgImage = 0xffffb0 := by decide +kernel

def natKgInit (sk : SecretKey) : MachineState :=
  ((initialMachine.writeBytesAsWords (BitVec.ofNat 64 (dataBase s54KgImage)) s54KgImage.data).writeBytesAsWords
    (BitVec.ofNat 64 0) (bytes sk)).setReg .x2 (BitVec.ofNat 64 (dataBase s54KgImage))

abbrev S54_PC_boot_fg : BitVec 64 := 0x1000#64
theorem codeAt_boot_fg : CodeAt s54KgImage S54_PC_boot_fg CODE_boot_fg := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (s54KgImage.code.drop 0).take 32 = CODE_boot_fg := by decide +kernel
  exact h ▸ List.take_prefix 32 (s54KgImage.code.drop 0)

abbrev S54_PC_boot_ms_row : BitVec 64 := 0x1080#64
theorem codeAt_boot_ms_row : CodeAt s54KgImage S54_PC_boot_ms_row CODE_boot_ms_row := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (s54KgImage.code.drop 32).take 63 = CODE_boot_ms_row := by decide +kernel
  exact h ▸ List.take_prefix 63 (s54KgImage.code.drop 32)

abbrev S54_PC_mulmod43 : BitVec 64 := 0x117c#64
theorem codeAt_mulmod43 : CodeAt s54KgImage S54_PC_mulmod43 CODE_mulmod43 := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (s54KgImage.code.drop 95).take 47 = CODE_mulmod43 := by decide +kernel
  exact h ▸ List.take_prefix 47 (s54KgImage.code.drop 95)

abbrev S54_PC_mulmod129 : BitVec 64 := 0x1238#64
theorem codeAt_mulmod129 : CodeAt s54KgImage S54_PC_mulmod129 CODE_mulmod129 := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (s54KgImage.code.drop 142).take 52 = CODE_mulmod129 := by decide +kernel
  exact h ▸ List.take_prefix 52 (s54KgImage.code.drop 142)

abbrev S54_PC_addmod129 : BitVec 64 := 0x1308#64
theorem codeAt_addmod129 : CodeAt s54KgImage S54_PC_addmod129 CODE_addmod129 := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (s54KgImage.code.drop 194).take 28 = CODE_addmod129 := by decide +kernel
  exact h ▸ List.take_prefix 28 (s54KgImage.code.drop 194)

abbrev S54_PC_submod129 : BitVec 64 := 0x1378#64
theorem codeAt_submod129 : CodeAt s54KgImage S54_PC_submod129 CODE_submod129 := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (s54KgImage.code.drop 222).take 26 = CODE_submod129 := by decide +kernel
  exact h ▸ List.take_prefix 26 (s54KgImage.code.drop 222)

abbrev S54_PC_ht_tree : BitVec 64 := 0x13e0#64
theorem codeAt_ht_tree : CodeAt s54KgImage S54_PC_ht_tree CODE_ht_tree := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (s54KgImage.code.drop 248).take 238 = CODE_ht_tree := by decide +kernel
  exact h ▸ List.take_prefix 238 (s54KgImage.code.drop 248)

abbrev S54_PC_run_fold_chain : BitVec 64 := 0x1798#64
theorem codeAt_run_fold_chain : CodeAt s54KgImage S54_PC_run_fold_chain CODE_run_fold_chain := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (s54KgImage.code.drop 486).take 86 = CODE_run_fold_chain := by decide +kernel
  exact h ▸ List.take_prefix 86 (s54KgImage.code.drop 486)

abbrev S54_PC_ms_search : BitVec 64 := 0x18f0#64
theorem codeAt_ms_search : CodeAt s54KgImage S54_PC_ms_search CODE_ms_search := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (s54KgImage.code.drop 572).take 279 = CODE_ms_search := by decide +kernel
  exact h ▸ List.take_prefix 279 (s54KgImage.code.drop 572)

abbrev S54_PC_kg_finish : BitVec 64 := 0x1d4c#64
theorem codeAt_kg_finish : CodeAt s54KgImage S54_PC_kg_finish CODE_kg_finish := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (s54KgImage.code.drop 851).take 79 = CODE_kg_finish := by decide +kernel
  exact h ▸ List.take_prefix 79 (s54KgImage.code.drop 851)

abbrev S54_PC_ms_fix_cap : BitVec 64 := 0x1e88#64
theorem codeAt_ms_fix_cap : CodeAt s54KgImage S54_PC_ms_fix_cap CODE_ms_fix_cap := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (s54KgImage.code.drop 930).take 4 = CODE_ms_fix_cap := by decide +kernel
  exact h ▸ List.take_prefix 4 (s54KgImage.code.drop 930)

abbrev S54_PC_ms_res : BitVec 64 := 0x1e98#64
theorem codeAt_ms_res : CodeAt s54KgImage S54_PC_ms_res CODE_ms_res := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (s54KgImage.code.drop 934).take 14 = CODE_ms_res := by decide +kernel
  exact h ▸ List.take_prefix 14 (s54KgImage.code.drop 934)

abbrev S54_PC_ms_ub_head : BitVec 64 := 0x1ed0#64
theorem codeAt_ms_ub_head : CodeAt s54KgImage S54_PC_ms_ub_head CODE_ms_ub_head := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (s54KgImage.code.drop 948).take 5 = CODE_ms_ub_head := by decide +kernel
  exact h ▸ List.take_prefix 5 (s54KgImage.code.drop 948)

abbrev S54_PC_ms_base : BitVec 64 := 0x1ee4#64
theorem codeAt_ms_base : CodeAt s54KgImage S54_PC_ms_base CODE_ms_base := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (s54KgImage.code.drop 953).take 5 = CODE_ms_base := by decide +kernel
  exact h ▸ List.take_prefix 5 (s54KgImage.code.drop 953)

abbrev S54_PC_ms_kids : BitVec 64 := 0x1ef8#64
theorem codeAt_ms_kids : CodeAt s54KgImage S54_PC_ms_kids CODE_ms_kids := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (s54KgImage.code.drop 958).take 11 = CODE_ms_kids := by decide +kernel
  exact h ▸ List.take_prefix 11 (s54KgImage.code.drop 958)

abbrev S54_PC_ms_hjoin : BitVec 64 := 0x1f24#64
theorem codeAt_ms_hjoin : CodeAt s54KgImage S54_PC_ms_hjoin CODE_ms_hjoin := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (s54KgImage.code.drop 969).take 11 = CODE_ms_hjoin := by decide +kernel
  exact h ▸ List.take_prefix 11 (s54KgImage.code.drop 969)

abbrev S54_PC_ms_htip : BitVec 64 := 0x1f50#64
theorem codeAt_ms_htip : CodeAt s54KgImage S54_PC_ms_htip CODE_ms_htip := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (s54KgImage.code.drop 980).take 15 = CODE_ms_htip := by decide +kernel
  exact h ▸ List.take_prefix 15 (s54KgImage.code.drop 980)

abbrev S54_PC_hout_nodem : BitVec 64 := 0x1f8c#64
theorem codeAt_hout_nodem : CodeAt s54KgImage S54_PC_hout_nodem CODE_hout_nodem := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (s54KgImage.code.drop 995).take 11 = CODE_hout_nodem := by decide +kernel
  exact h ▸ List.take_prefix 11 (s54KgImage.code.drop 995)

abbrev S54_PC_hash_merge_m : BitVec 64 := 0x1fb8#64
theorem codeAt_hash_merge_m : CodeAt s54KgImage S54_PC_hash_merge_m CODE_hash_merge_m := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (s54KgImage.code.drop 1006).take 11 = CODE_hash_merge_m := by decide +kernel
  exact h ▸ List.take_prefix 11 (s54KgImage.code.drop 1006)

abbrev S54_PC_ms_append : BitVec 64 := 0x1fe4#64
theorem codeAt_ms_append : CodeAt s54KgImage S54_PC_ms_append CODE_ms_append := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (s54KgImage.code.drop 1017).take 12 = CODE_ms_append := by decide +kernel
  exact h ▸ List.take_prefix 12 (s54KgImage.code.drop 1017)

abbrev S54_PC_ms_link : BitVec 64 := 0x2014#64
theorem codeAt_ms_link : CodeAt s54KgImage S54_PC_ms_link CODE_ms_link := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (s54KgImage.code.drop 1029).take 22 = CODE_ms_link := by decide +kernel
  exact h ▸ List.take_prefix 22 (s54KgImage.code.drop 1029)

abbrev S54_PC_ms_mark : BitVec 64 := 0x206c#64
theorem codeAt_ms_mark : CodeAt s54KgImage S54_PC_ms_mark CODE_ms_mark := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (s54KgImage.code.drop 1051).take 24 = CODE_ms_mark := by decide +kernel
  exact h ▸ List.take_prefix 24 (s54KgImage.code.drop 1051)

abbrev S54_PC_ms_twins : BitVec 64 := 0x20cc#64
theorem codeAt_ms_twins : CodeAt s54KgImage S54_PC_ms_twins CODE_ms_twins := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (s54KgImage.code.drop 1075).take 78 = CODE_ms_twins := by decide +kernel
  exact h ▸ List.take_prefix 78 (s54KgImage.code.drop 1075)

abbrev S54_PC_ms_pair : BitVec 64 := 0x2204#64
theorem codeAt_ms_pair : CodeAt s54KgImage S54_PC_ms_pair CODE_ms_pair := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (s54KgImage.code.drop 1153).take 10 = CODE_ms_pair := by decide +kernel
  exact h ▸ List.take_prefix 10 (s54KgImage.code.drop 1153)

abbrev S54_PC_ms_next_pair : BitVec 64 := 0x222c#64
theorem codeAt_ms_next_pair : CodeAt s54KgImage S54_PC_ms_next_pair CODE_ms_next_pair := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (s54KgImage.code.drop 1163).take 16 = CODE_ms_next_pair := by decide +kernel
  exact h ▸ List.take_prefix 16 (s54KgImage.code.drop 1163)

abbrev S54_PC_ms_read : BitVec 64 := 0x226c#64
theorem codeAt_ms_read : CodeAt s54KgImage S54_PC_ms_read CODE_ms_read := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (s54KgImage.code.drop 1179).take 31 = CODE_ms_read := by decide +kernel
  exact h ▸ List.take_prefix 31 (s54KgImage.code.drop 1179)

abbrev S54_PC_prf_loop : BitVec 64 := 0x141c#64
abbrev S54_PC_cf_outer : BitVec 64 := 0x143c#64
abbrev S54_PC_coset_loop : BitVec 64 := 0x1498#64
abbrev S54_PC_leaf_loop : BitVec 64 := 0x16f0#64
abbrev S54_PC_ms_m1_look : BitVec 64 := 0x1934#64
abbrev S54_PC_ms_m2_start : BitVec 64 := 0x1a2c#64
abbrev S54_PC_ms_m2_tw : BitVec 64 := 0x1c54#64

end ShrincsGolfCandidate.S2769.Machine.S54Kg
end

/-! ## Formerly module `ShrincsGolfCandidate.Match.Machine.S54KgVmSpec` -/
section
set_option compiler.extract_closed false
set_option Elab.async false

set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

section -- S54KgVmSpec
/-!
# Compressed-Code RV64IM VM Specification for `S = 2,754` Keygen (`S54KgVmSpec.lean`)

Total `emuKeygenImage` size: `3224` B (`150` words = `600` B `vmKgCode` + `2624` B `vmKgData`
= `2544` B compressed bytecode blob + `80` B `s54KgData`).
- `MAX_HLEN = 8`, `jumpOrigin = 0x1740`, `VM_DATA_BASE = 0xfff5c0`, `N_UOPS = 1210`.
-/

namespace ShrincsGolfCandidate.S2769.Machine.S54Kg

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2769.Machine.S54KgVmSafe

def vmKgCode : List (BitVec 32) := [
  0x00f80437#32, 0x01016483#32, 0x09f10913#32, 0x14947263#32, 0x00010513#32, 0x10c000ef#32, 0x02b6cc83#32, 0x06468c03#32,
  0x040c5463#32, 0x00fc7513#32, 0x0e0000ef#32, 0x00359593#32, 0x030c7393#32, 0x01f39393#32, 0x040c7313#32, 0x01931333#32,
  0x0063e3b3#32, 0x00dcfcb3#32, 0x40b402b3#32, 0xff82b303#32, 0x00730333#32, 0x00643023#32, 0x00840413#32, 0xfffc8c93#32,
  0xfe0c94e3#32, 0x0780006f#32, 0x01940023#32, 0x020c7293#32, 0x00028663#32, 0x0a8000ef#32, 0x00e400a3#32, 0x03ec1293#32,
  0x0002c663#32, 0x00028663#32, 0x094000ef#32, 0x00e40123#32, 0x040c7293#32, 0x00028663#32, 0x084000ef#32, 0x00e401a3#32,
  0x01cc7c13#32, 0x020c0a63#32, 0x01310513#32, 0x074000ef#32, 0x00055c63#32, 0x08050513#32, 0x40a00833#32, 0x04c000ef#32,
  0x01059533#32, 0x41055533#32, 0x2030c337#32, 0x018352b3#32, 0x00551533#32, 0x00a42223#32, 0x00840413#32, 0xf31ffaef#32,
  0x000a1863#32, 0x00094983#32, 0x00190913#32, 0x00800a13#32, 0x0019f293#32, 0x0019d993#32, 0xfffa0a13#32, 0x00159593#32,
  0x0055e5b3#32, 0x000e0067#32, 0x00000593#32, 0xfd5ffe6f#32, 0xfff50513#32, 0xfe051ce3#32, 0x00008067#32, 0x00810513#32,
  0x00000593#32, 0x00050693#32, 0xfb9ffe6f#32, 0x00054303#32, 0x006686b3#32, 0x406585b3#32, 0x00150513#32, 0xfed5e6e3#32,
  0x00b686b3#32, 0x00768503#32, 0x00369713#32, 0x00008067#32, 0x00f7e437#32, 0x0f24b423#32, 0x00013023#32, 0x00810113#32,
  0xff216ce3#32, 0x00001937#32, 0x00191293#32, 0x005402b3#32, 0x0002c303#32, 0x0012ce03#32, 0x0022ce83#32, 0x0032cf03#32,
  0x0042af83#32, 0x01d48eb3#32, 0x000eb503#32, 0x00137293#32, 0x000f8593#32, 0x00029663#32, 0x01e48f33#32, 0x000f3583#32,
  0x00490913#32, 0x01f503b3#32, 0x006a82b3#32, 0x0d028067#32, 0x00090513#32, 0x660a8913#32, 0x01f90933#32, 0xfa0e06e3#32,
  0x01c48e33#32, 0x00ae3023#32, 0xfa1ff06f#32, 0x00b50533#32, 0xfedff06f#32, 0xfeb512e3#32, 0xfeb560e3#32, 0x40b50533#32,
  0xfddff06f#32, 0x0003b503#32, 0x00b51533#32, 0xfd1ff06f#32, 0x0003e503#32, 0x00b55533#32, 0xfc5ff06f#32, 0x0003d503#32,
  0x00b56533#32, 0xfb9ff06f#32, 0xfab578e3#32, 0xfab506e3#32, 0x00b57533#32, 0xfa9ff06f#32, 0x0404b283#32, 0x0904b603#32,
  0x00000073#32, 0x02b53533#32, 0xf95ff06f#32, 0x02b55533#32, 0xf8dff06f#32, 0x02b57533#32, 0xf85ff06f#32, 0x00b3b023#32,
  0x00b3a023#32, 0x00b53533#32, 0xf75ff06f#32, 0xffe3f913#32, 0x02b50533#32, 0xf69ff06f#32
]

def vmKgData : List Byte := [
  0#8, 0#8, 0#8, 5#8, 7#8, 16#8, 28#8, 0#8, 0#8, 0#8, 2#8, 4#8, 10#8, 9#8, 6#8, 0#8,
  208#8, 37#8, 248#8, 0#8, 1#8, 2#8, 4#8, 6#8, 4#8, 0#8, 136#8, 0#8, 1#8, 2#8, 3#8, 138#8,
  140#8, 4#8, 5#8, 7#8, 8#8, 129#8, 142#8, 6#8, 16#8, 32#8, 148#8, 28#8, 1#8, 140#8, 29#8, 29#8,
  29#8, 52#8, 57#8, 28#8, 29#8, 52#8, 29#8, 36#8, 44#8, 2#8, 156#8, 80#8, 5#8, 92#8, 148#8, 160#8,
  88#8, 69#8, 0#8, 0#8, 140#8, 57#8, 40#8, 4#8, 13#8, 6#8, 11#8, 144#8, 5#8, 2#8, 13#8, 116#8,
  5#8, 124#8, 3#8, 80#8, 1#8, 104#8, 3#8, 64#8, 1#8, 140#8, 1#8, 52#8, 92#8, 96#8, 132#8, 36#8,
  97#8, 56#8, 76#8, 0#8, 98#8, 135#8, 85#8, 37#8, 38#8, 32#8, 33#8, 37#8, 97#8, 44#8, 53#8, 36#8,
  29#8, 97#8, 138#8, 1#8, 98#8, 209#8, 29#8, 97#8, 97#8, 93#8, 37#8, 4#8, 36#8, 65#8, 38#8, 93#8,
  133#8, 132#8, 146#8, 132#8, 69#8, 194#8, 147#8, 211#8, 97#8, 135#8, 97#8, 184#8, 97#8, 147#8, 65#8, 138#8,
  37#8, 180#8, 69#8, 164#8, 37#8, 93#8, 97#8, 97#8, 93#8, 37#8, 97#8, 37#8, 0#8, 0#8, 0#8, 46#8,
  21#8, 32#8, 146#8, 58#8, 1#8, 66#8, 129#8, 42#8, 204#8, 229#8, 124#8, 135#8, 128#8, 68#8, 168#8, 64#8,
  254#8, 113#8, 74#8, 206#8, 88#8, 164#8, 71#8, 146#8, 134#8, 99#8, 10#8, 91#8, 7#8, 88#8, 138#8, 148#8,
  190#8, 85#8, 167#8, 168#8, 191#8, 6#8, 224#8, 65#8, 237#8, 171#8, 10#8, 124#8, 3#8, 140#8, 159#8, 185#8,
  102#8, 180#8, 202#8, 52#8, 128#8, 113#8, 145#8, 76#8, 136#8, 23#8, 57#8, 35#8, 225#8, 73#8, 234#8, 25#8,
  85#8, 46#8, 22#8, 233#8, 145#8, 147#8, 43#8, 0#8, 136#8, 244#8, 50#8, 4#8, 148#8, 57#8, 189#8, 32#8,
  96#8, 30#8, 41#8, 130#8, 128#8, 187#8, 28#8, 6#8, 24#8, 46#8, 148#8, 9#8, 78#8, 91#8, 59#8, 220#8,
  252#8, 29#8, 0#8, 88#8, 102#8, 19#8, 128#8, 139#8, 63#8, 2#8, 0#8, 56#8, 123#8, 185#8, 158#8, 32#8,
  133#8, 236#8, 176#8, 2#8, 21#8, 220#8, 127#8, 158#8, 66#8, 53#8, 9#8, 99#8, 160#8, 43#8, 114#8, 144#8,
  208#8, 63#8, 50#8, 199#8, 8#8, 68#8, 58#8, 4#8, 254#8, 83#8, 149#8, 212#8, 248#8, 34#8, 129#8, 207#8,
  68#8, 94#8, 251#8, 219#8, 210#8, 87#8, 180#8, 17#8, 240#8, 14#8, 248#8, 4#8, 144#8, 180#8, 157#8, 39#8,
  63#8, 56#8, 174#8, 107#8, 19#8, 243#8, 47#8, 121#8, 138#8, 161#8, 233#8, 232#8, 79#8, 246#8, 188#8, 34#8,
  104#8, 106#8, 187#8, 80#8, 72#8, 116#8, 13#8, 201#8, 8#8, 254#8, 193#8, 114#8, 140#8, 137#8, 123#8, 198#8,
  115#8, 70#8, 52#8, 73#8, 246#8, 152#8, 87#8, 214#8, 221#8, 121#8, 5#8, 0#8, 57#8, 123#8, 25#8, 218#8,
  158#8, 130#8, 10#8, 105#8, 110#8, 152#8, 102#8, 37#8, 121#8, 110#8, 52#8, 207#8, 202#8, 203#8, 4#8, 117#8,
  64#8, 45#8, 29#8, 21#8, 232#8, 64#8, 41#8, 157#8, 130#8, 80#8, 96#8, 43#8, 157#8, 13#8, 65#8, 160#8,
  125#8, 208#8, 213#8, 8#8, 225#8, 204#8, 84#8, 130#8, 23#8, 225#8, 187#8, 91#8, 253#8, 173#8, 234#8, 38#8,
  221#8, 160#8, 198#8, 41#8, 221#8, 54#8, 33#8, 149#8, 72#8, 136#8, 69#8, 101#8, 16#8, 56#8, 109#8, 166#8,
  64#8, 70#8, 137#8, 140#8, 166#8, 232#8, 130#8, 130#8, 162#8, 0#8, 227#8, 188#8, 9#8, 64#8, 252#8, 180#8,
  72#8, 94#8, 18#8, 110#8, 153#8, 217#8, 144#8, 112#8, 6#8, 95#8, 31#8, 250#8, 144#8, 219#8, 156#8, 32#8,
  149#8, 151#8, 164#8, 81#8, 78#8, 22#8, 232#8, 140#8, 179#8, 63#8, 19#8, 157#8, 217#8, 116#8, 150#8, 48#8,
  168#8, 160#8, 54#8, 0#8, 168#8, 116#8, 34#8, 27#8, 84#8, 168#8, 13#8, 27#8, 168#8, 25#8, 56#8, 0#8,
  84#8, 132#8, 30#8, 219#8, 204#8, 6#8, 154#8, 97#8, 135#8, 42#8, 155#8, 84#8, 117#8, 201#8, 146#8, 46#8,
  118#8, 241#8, 132#8, 233#8, 97#8, 66#8, 61#8, 161#8, 92#8, 147#8, 184#8, 101#8, 113#8, 47#8, 210#8, 233#8,
  204#8, 229#8, 252#8, 60#8, 199#8, 116#8, 253#8, 60#8, 19#8, 225#8, 62#8, 158#8, 83#8, 78#8, 24#8, 210#8,
  8#8, 169#8, 150#8, 72#8, 21#8, 114#8, 43#8, 153#8, 91#8, 130#8, 36#8, 16#8, 80#8, 58#8, 20#8, 58#8,
  84#8, 0#8, 2#8, 7#8, 174#8, 129#8, 112#8, 10#8, 207#8, 82#8, 18#8, 98#8, 77#8, 136#8, 61#8, 179#8,
  172#8, 153#8, 101#8, 115#8, 137#8, 221#8, 229#8, 32#8, 181#8, 133#8, 106#8, 168#8, 50#8, 150#8, 154#8, 156#8,
  84#8, 156#8, 93#8, 113#8, 41#8, 53#8, 141#8, 200#8, 138#8, 83#8, 170#8, 200#8, 138#8, 115#8, 110#8, 165#8,
  100#8, 196#8, 57#8, 35#8, 163#8, 64#8, 103#8, 41#8, 165#8, 199#8, 165#8, 244#8, 66#8, 128#8, 219#8, 114#8,
  33#8, 1#8, 121#8, 144#8, 89#8, 106#8, 38#8, 100#8, 41#8, 37#8, 11#8, 168#8, 72#8, 49#8, 20#8, 77#8,
  163#8, 99#8, 10#8, 77#8, 215#8, 99#8, 47#8, 79#8, 208#8, 37#8, 177#8, 162#8, 251#8, 13#8, 183#8, 78#8,
  89#8, 91#8, 6#8, 184#8, 252#8, 196#8, 233#8, 82#8, 200#8, 8#8, 40#8, 56#8, 121#8, 251#8, 139#8, 167#8,
  148#8, 129#8, 34#8, 229#8, 27#8, 203#8, 202#8, 183#8, 123#8, 63#8, 238#8, 11#8, 164#8, 124#8, 59#8, 9#8,
  84#8, 74#8, 8#8, 193#8, 193#8, 48#8, 191#8, 4#8, 125#8, 222#8, 87#8, 126#8, 46#8, 117#8, 23#8, 54#8,
  23#8, 251#8, 45#8, 217#8, 249#8, 169#8, 247#8, 31#8, 223#8, 253#8, 59#8, 209#8, 59#8, 155#8, 222#8, 37#8,
  228#8, 253#8, 141#8, 239#8, 47#8, 119#8, 106#8, 132#8, 21#8, 36#8, 247#8, 123#8, 220#8, 27#8, 72#8, 247#8,
  125#8, 25#8, 111#8, 57#8, 2#8, 219#8, 227#8, 89#8, 65#8, 240#8, 141#8, 32#8, 223#8, 106#8, 15#8, 255#8,
  82#8, 50#8, 188#8, 172#8, 22#8, 181#8, 49#8, 118#8, 41#8, 9#8, 10#8, 228#8, 32#8, 254#8, 18#8, 206#8,
  132#8, 13#8, 96#8, 209#8, 51#8, 82#8, 190#8, 12#8, 246#8, 105#8, 241#8, 131#8, 78#8, 200#8, 229#8, 6#8,
  153#8, 86#8, 222#8, 210#8, 75#8, 34#8, 201#8, 38#8, 41#8, 193#8, 245#8, 37#8, 110#8, 139#8, 184#8, 111#8,
  234#8, 98#8, 215#8, 71#8, 2#8, 108#8, 143#8, 68#8, 200#8, 38#8, 148#8, 224#8, 244#8, 18#8, 231#8, 69#8,
  92#8, 54#8, 157#8, 129#8, 238#8, 98#8, 247#8, 4#8, 191#8, 146#8, 120#8, 201#8, 226#8, 173#8, 72#8, 118#8,
  143#8, 251#8, 159#8, 141#8, 176#8, 59#8, 252#8, 183#8, 195#8, 21#8, 0#8, 4#8, 60#8, 36#8, 16#8, 168#8,
  194#8, 175#8, 191#8, 138#8, 215#8, 115#8, 166#8, 26#8, 185#8, 242#8, 58#8, 163#8, 23#8, 95#8, 114#8, 210#8,
  113#8, 102#8, 51#8, 192#8, 116#8, 34#8, 233#8, 124#8, 198#8, 17#8, 234#8, 197#8, 203#8, 75#8, 97#8, 107#8,
  2#8, 48#8, 88#8, 166#8, 253#8, 188#8, 129#8, 26#8, 123#8, 124#8, 160#8, 211#8, 145#8, 203#8, 249#8, 122#8,
  102#8, 46#8, 135#8, 116#8, 58#8, 211#8, 67#8, 103#8, 94#8, 116#8, 150#8, 125#8, 6#8, 79#8, 167#8, 79#8,
  46#8, 215#8, 197#8, 30#8, 142#8, 254#8, 72#8, 116#8, 100#8, 211#8, 81#8, 226#8, 12#8, 216#8, 30#8, 25#8,
  189#8, 253#8, 39#8, 209#8, 39#8, 155#8, 62#8, 37#8, 12#8, 118#8, 195#8, 130#8, 113#8, 217#8, 216#8, 222#8,
  239#8, 233#8, 122#8, 230#8, 114#8, 40#8, 216#8, 179#8, 202#8, 203#8, 227#8, 107#8, 103#8, 86#8, 78#8, 36#8,
  134#8, 221#8, 242#8, 63#8, 3#8, 154#8, 0#8, 198#8, 29#8, 52#8, 37#8, 4#8, 59#8, 65#8, 84#8, 164#8,
  28#8, 168#8, 191#8, 2#8, 228#8, 25#8, 199#8, 254#8, 155#8, 232#8, 155#8, 77#8, 223#8, 18#8, 130#8, 79#8,
  190#8, 96#8, 140#8, 32#8, 111#8, 50#8, 60#8, 142#8, 181#8, 182#8, 81#8, 47#8, 183#8, 189#8, 106#8, 185#8,
  93#8, 79#8, 219#8, 193#8, 17#8, 234#8, 112#8, 123#8, 26#8, 188#8, 222#8, 108#8, 135#8, 78#8, 91#8, 46#8,
  39#8, 27#8, 24#8, 102#8, 30#8, 224#8, 100#8, 115#8, 239#8, 34#8, 26#8, 6#8, 199#8, 176#8, 188#8, 112#8,
  99#8, 106#8, 67#8, 184#8, 49#8, 183#8, 97#8, 252#8, 80#8, 142#8, 108#8, 129#8, 28#8, 14#8, 0#8, 109#8,
  60#8, 192#8, 67#8, 179#8, 44#8, 32#8, 115#8, 186#8, 218#8, 25#8, 152#8, 123#8, 9#8, 96#8, 100#8, 129#8,
  34#8, 163#8, 152#8, 252#8, 90#8, 174#8, 224#8, 0#8, 185#8, 80#8, 230#8, 230#8, 146#8, 97#8, 240#8, 72#8,
  65#8, 25#8, 33#8, 105#8, 75#8, 222#8, 99#8, 46#8, 124#8, 163#8, 47#8, 160#8, 204#8, 25#8, 95#8, 96#8,
  189#8, 45#8, 27#8, 26#8, 76#8, 112#8, 130#8, 0#8, 59#8, 66#8, 160#8, 253#8, 64#8, 30#8, 214#8, 75#8,
  78#8, 82#8, 164#8, 13#8, 128#8, 125#8, 81#8, 176#8, 213#8, 22#8, 61#8, 65#8, 64#8, 68#8, 56#8, 235#8,
  85#8, 44#8, 32#8, 92#8, 164#8, 253#8, 163#8, 241#8, 5#8, 216#8, 96#8, 129#8, 240#8, 32#8, 32#8, 127#8,
  32#8, 160#8, 178#8, 94#8, 37#8, 130#8, 147#8, 33#8, 210#8, 17#8, 209#8, 248#8, 2#8, 98#8, 48#8, 127#8,
  131#8, 231#8, 16#8, 160#8, 236#8, 37#8, 60#8, 130#8, 182#8, 33#8, 144#8, 132#8, 57#8, 179#8, 113#8, 15#8,
  209#8, 79#8, 4#8, 9#8, 177#8, 51#8, 50#8, 30#8, 4#8, 60#8, 7#8, 41#8, 106#8, 42#8, 64#8, 220#8,
  61#8, 228#8, 238#8, 172#8, 128#8, 27#8, 109#8, 137#8, 163#8, 110#8, 214#8, 36#8, 182#8, 44#8, 246#8, 162#8,
  208#8, 161#8, 82#8, 8#8, 25#8, 1#8, 46#8, 23#8, 2#8, 161#8, 22#8, 225#8, 70#8, 50#8, 216#8, 156#8,
  46#8, 21#8, 119#8, 252#8, 211#8, 45#8, 185#8, 249#8, 241#8, 76#8, 167#8, 9#8, 14#8, 69#8, 198#8, 144#8,
  113#8, 246#8, 137#8, 148#8, 52#8, 40#8, 89#8, 158#8, 82#8, 214#8, 90#8, 114#8, 185#8, 183#8, 123#8, 29#8,
  108#8, 53#8, 102#8, 203#8, 208#8, 225#8, 204#8, 140#8, 141#8, 251#8, 130#8, 41#8, 210#8, 207#8, 168#8, 115#8,
  193#8, 73#8, 197#8, 217#8, 196#8, 197#8, 149#8, 70#8, 94#8, 79#8, 201#8, 89#8, 59#8, 132#8, 31#8, 24#8,
  238#8, 141#8, 130#8, 254#8, 174#8, 126#8, 95#8, 221#8, 188#8, 190#8, 118#8, 255#8, 18#8, 33#8, 12#8, 243#8,
  242#8, 255#8, 218#8, 242#8, 197#8, 96#8, 76#8, 187#8, 252#8, 161#8, 183#8, 165#8, 30#8, 95#8, 224#8, 187#8,
  216#8, 46#8, 81#8, 111#8, 128#8, 207#8, 203#8, 146#8, 145#8, 60#8, 30#8, 139#8, 191#8, 128#8, 135#8, 97#8,
  24#8, 144#8, 21#8, 129#8, 182#8, 220#8, 233#8, 226#8, 165#8, 70#8, 2#8, 253#8, 28#8, 220#8, 93#8, 188#8,
  212#8, 77#8, 219#8, 196#8, 80#8, 111#8, 59#8, 12#8, 93#8, 188#8, 4#8, 66#8, 23#8, 47#8, 81#8, 194#8,
  105#8, 59#8, 187#8, 120#8, 105#8, 154#8, 107#8, 209#8, 59#8, 1#8, 77#8, 239#8, 12#8, 124#8, 24#8, 17#8,
  142#8, 248#8, 140#8, 35#8, 134#8, 195#8, 72#8, 66#8, 190#8, 197#8, 31#8, 122#8, 67#8, 23#8, 47#8, 25#8,
  19#8, 221#8, 224#8, 203#8, 176#8, 193#8, 215#8, 227#8, 0#8, 175#8, 188#8, 158#8, 69#8, 194#8, 22#8, 219#8,
  197#8, 246#8, 18#8, 196#8, 217#8, 240#8, 134#8, 151#8, 144#8, 149#8, 202#8, 207#8, 234#8, 84#8, 93#8, 53#8,
  215#8, 135#8, 74#8, 161#8, 153#8, 194#8, 19#8, 245#8, 248#8, 62#8, 6#8, 227#8, 177#8, 120#8, 227#8, 79#8,
  125#8, 9#8, 204#8, 63#8, 21#8, 36#8, 2#8, 87#8, 2#8, 214#8, 56#8, 192#8, 69#8, 219#8, 6#8, 131#8,
  108#8, 140#8, 215#8, 227#8, 155#8, 232#8, 65#8, 86#8, 219#8, 244#8, 114#8, 70#8, 178#8, 222#8, 246#8, 76#8,
  224#8, 108#8, 155#8, 17#8, 104#8, 217#8, 236#8, 80#8, 50#8, 168#8, 79#8, 143#8, 143#8, 96#8, 203#8, 199#8,
  227#8, 103#8, 227#8, 167#8, 109#8, 69#8, 57#8, 3#8, 135#8, 245#8, 122#8, 3#8, 88#8, 88#8, 143#8, 4#8,
  20#8, 172#8, 27#8, 142#8, 199#8, 242#8, 79#8, 47#8, 180#8, 87#8, 78#8, 107#8, 162#8, 53#8, 12#8, 196#8,
  38#8, 193#8, 95#8, 194#8, 5#8, 205#8, 162#8, 26#8, 147#8, 164#8, 192#8, 180#8, 192#8, 109#8, 179#8, 0#8,
  202#8, 97#8, 16#8, 21#8, 216#8, 66#8, 8#8, 78#8, 113#8, 140#8, 50#8, 4#8, 163#8, 12#8, 125#8, 216#8,
  208#8, 128#8, 99#8, 137#8, 49#8, 32#8, 45#8, 136#8, 158#8, 143#8, 112#8, 143#8, 4#8, 191#8, 88#8, 102#8,
  108#8, 170#8, 184#8, 253#8, 44#8, 39#8, 93#8, 40#8, 49#8, 156#8, 151#8, 78#8, 70#8, 182#8, 4#8, 151#8,
  2#8, 64#8, 9#8, 185#8, 16#8, 231#8, 227#8, 175#8, 124#8, 7#8, 77#8, 171#8, 65#8, 181#8, 105#8, 239#8,
  214#8, 43#8, 4#8, 103#8, 219#8, 2#8, 162#8, 62#8, 70#8, 135#8, 187#8, 216#8, 158#8, 112#8, 57#8, 160#8,
  226#8, 128#8, 37#8, 84#8, 119#8, 241#8, 146#8, 52#8, 156#8, 142#8, 179#8, 139#8, 237#8, 29#8, 42#8, 24#8,
  12#8, 215#8, 120#8, 217#8, 135#8, 21#8, 104#8, 70#8, 82#8, 39#8, 237#8, 26#8, 136#8, 21#8, 53#8, 226#8,
  0#8, 126#8, 1#8, 68#8, 39#8, 128#8, 243#8, 114#8, 2#8, 87#8, 8#8, 88#8, 152#8, 127#8, 126#8, 0#8,
  6#8, 18#8, 57#8, 203#8, 105#8, 152#8, 223#8, 3#8, 19#8, 233#8, 228#8, 107#8, 144#8, 211#8, 177#8, 36#8,
  65#8, 155#8, 6#8, 144#8, 249#8, 103#8, 6#8, 141#8, 78#8, 2#8, 199#8, 196#8, 25#8, 97#8, 116#8, 177#8,
  253#8, 196#8, 151#8, 243#8, 197#8, 56#8, 115#8, 59#8, 113#8, 107#8, 228#8, 147#8, 0#8, 233#8, 65#8, 220#8,
  182#8, 45#8, 33#8, 170#8, 162#8, 26#8, 217#8, 207#8, 15#8, 70#8, 2#8, 237#8, 255#8, 72#8, 160#8, 181#8,
  45#8, 2#8, 93#8, 188#8, 100#8, 12#8, 102#8, 84#8, 80#8, 242#8, 213#8, 225#8, 66#8, 71#8, 61#8, 94#8,
  233#8, 195#8, 154#8, 23#8, 89#8, 193#8, 16#8, 57#8, 61#8, 215#8, 249#8, 195#8, 160#8, 111#8, 235#8, 2#8,
  52#8, 67#8, 73#8, 75#8, 176#8, 199#8, 35#8, 216#8, 53#8, 193#8, 111#8, 168#8, 48#8, 184#8, 92#8, 50#8,
  152#8, 242#8, 73#8, 91#8, 114#8, 169#8, 115#8, 217#8, 58#8, 101#8, 201#8, 187#8, 66#8, 250#8, 89#8, 76#8,
  252#8, 1#8, 208#8, 34#8, 240#8, 217#8, 197#8, 75#8, 172#8, 180#8, 173#8, 14#8, 95#8, 12#8, 203#8, 112#8,
  129#8, 90#8, 85#8, 198#8, 217#8, 140#8, 97#8, 89#8, 25#8, 8#8, 240#8, 103#8, 160#8, 54#8, 14#8, 26#8,
  9#8, 250#8, 197#8, 1#8, 82#8, 2#8, 189#8, 246#8, 132#8, 109#8, 9#8, 231#8, 203#8, 61#8, 12#8, 158#8,
  65#8, 243#8, 140#8, 54#8, 103#8, 156#8, 244#8, 206#8, 192#8, 51#8, 143#8, 147#8, 222#8, 4#8, 26#8, 61#8,
  5#8, 184#8, 107#8, 155#8, 124#8, 124#8, 121#8, 111#8, 63#8, 223#8, 64#8, 250#8, 246#8, 6#8, 38#8, 231#8,
  210#8, 47#8, 0#8, 64#8, 146#8, 58#8, 1#8, 134#8, 228#8, 46#8, 94#8, 194#8, 195#8, 215#8, 20#8, 77#8,
  173#8, 32#8, 55#8, 173#8, 129#8, 252#8, 158#8, 115#8, 127#8, 247#8, 190#8, 67#8, 109#8, 48#8, 251#8, 48#8,
  13#8, 117#8, 190#8, 191#8, 117#8, 215#8, 76#8, 141#8, 92#8, 6#8, 74#8, 159#8, 168#8, 165#8, 80#8, 146#8,
  152#8, 121#8, 74#8, 217#8, 72#8, 6#8, 123#8, 222#8, 122#8, 22#8, 95#8, 139#8, 125#8, 47#8, 225#8, 239#8,
  146#8, 40#8, 40#8, 57#8, 59#8, 212#8, 187#8, 108#8, 245#8, 134#8, 202#8, 146#8, 149#8, 208#8, 88#8, 181#8,
  182#8, 111#8, 56#8, 247#8, 106#8, 206#8, 125#8, 35#8, 117#8, 175#8, 106#8, 221#8, 161#8, 201#8, 25#8, 8#8,
  104#8, 95#8, 152#8, 173#8, 228#8, 108#8, 9#8, 160#8, 48#8, 249#8, 226#8, 172#8, 66#8, 71#8, 12#8, 53#8,
  85#8, 165#8, 103#8, 14#8, 122#8, 234#8, 196#8, 177#8, 74#8, 40#8, 14#8, 0#8, 182#8, 30#8, 47#8, 123#8,
  172#8, 145#8, 70#8, 229#8, 69#8, 0#8, 218#8, 88#8, 248#8, 26#8, 179#8, 175#8, 209#8, 240#8, 105#8, 135#8,
  39#8, 252#8, 38#8, 173#8, 34#8, 245#8, 237#8, 110#8, 224#8, 68#8, 32#8, 174#8, 82#8, 241#8, 92#8, 129#8,
  245#8, 178#8, 2#8, 255#8, 131#8, 18#8, 32#8, 105#8, 244#8, 88#8, 93#8, 1#8, 67#8, 115#8, 181#8, 19#8,
  76#8, 163#8, 215#8, 21#8, 72#8, 99#8, 195#8, 149#8, 153#8, 122#8, 174#8, 27#8, 140#8, 85#8, 74#8, 63#8,
  155#8, 44#8, 85#8, 57#8, 255#8, 108#8, 182#8, 12#8, 89#8, 211#8, 72#8, 103#8, 4#8, 94#8, 151#8, 228#8,
  103#8, 178#8, 110#8, 57#8, 103#8, 210#8, 120#8, 61#8, 214#8, 7#8, 18#8, 240#8, 230#8, 227#8, 9#8, 124#8,
  123#8, 9#8, 25#8, 78#8, 163#8, 2#8, 8#8, 185#8, 9#8, 160#8, 30#8, 217#8, 156#8, 6#8, 57#8, 67#8,
  90#8, 46#8, 227#8, 0#8, 41#8, 123#8, 166#8, 109#8, 242#8, 6#8, 97#8, 198#8, 220#8, 39#8, 158#8, 29#8,
  62#8, 165#8, 28#8, 164#8, 8#8, 215#8, 169#8, 228#8, 60#8, 75#8, 188#8, 73#8, 25#8, 242#8, 110#8, 114#8,
  222#8, 3#8, 225#8, 200#8, 50#8, 85#8, 73#8, 99#8, 127#8, 37#8, 186#8, 74#8, 208#8, 53#8, 147#8, 174#8,
  54#8, 232#8, 234#8, 83#8, 33#8, 233#8, 33#8, 1#8, 101#8, 235#8, 175#8, 176#8, 253#8, 44#8, 38#8, 206#8,
  53#8, 203#8, 230#8, 126#8, 217#8, 210#8, 152#8, 176#8, 218#8, 73#8, 187#8, 134#8, 231#8, 58#8, 127#8, 28#8,
  4#8, 54#8, 160#8, 75#8, 50#8, 131#8, 227#8, 162#8, 208#8, 2#8, 73#8, 145#8, 198#8, 130#8, 73#8, 105#8,
  20#8, 61#8, 43#8, 232#8, 15#8, 113#8, 191#8, 148#8, 170#8, 87#8, 68#8, 166#8, 137#8, 160#8, 145#8, 160#8,
  216#8, 197#8, 246#8, 18#8, 76#8, 57#8, 148#8, 24#8, 134#8, 71#8, 2#8, 232#8, 129#8, 211#8, 133#8, 146#8,
  36#8, 174#8, 79#8, 45#8, 0#8, 44#8, 19#8, 103#8, 37#8, 252#8, 89#8, 153#8, 242#8, 87#8, 1#8, 41#8,
  81#8, 249#8, 101#8, 168#8, 189#8, 154#8, 67#8, 233#8, 52#8, 48#8, 17#8, 167#8, 129#8, 246#8, 146#8, 10#8,
  147#8, 174#8, 110#8, 151#8, 74#8, 49#8, 151#8, 91#8, 99#8, 76#8, 217#8, 178#8, 40#8, 136#8, 50#8, 146#8,
  44#8, 83#8, 233#8, 49#8, 101#8, 130#8, 33#8, 216#8, 35#8, 200#8, 79#8, 168#8, 187#8, 174#8, 5#8, 50#8,
  5#8, 219#8, 80#8, 199#8, 86#8, 204#8, 173#8, 200#8, 246#8, 86#8, 199#8, 94#8, 188#8, 204#8, 50#8, 193#8,
  106#8, 6#8, 163#8, 203#8, 206#8, 220#8, 173#8, 164#8, 198#8, 77#8, 100#8, 123#8, 234#8, 218#8, 168#8, 93#8,
  106#8, 54#8, 160#8, 107#8, 233#8, 75#8, 223#8, 166#8, 131#8, 143#8, 119#8, 24#8, 159#8, 59#8, 60#8, 43#8,
  143#8, 225#8, 78#8, 212#8, 11#8, 119#8, 123#8, 41#8, 145#8, 94#8, 93#8, 100#8, 139#8, 238#8, 81#8, 39#8,
  119#8, 35#8, 10#8, 7#8, 168#8, 224#8, 148#8, 197#8, 25#8, 26#8, 170#8, 219#8, 75#8, 78#8, 168#8, 219#8,
  150#8, 84#8, 164#8, 240#8, 17#8, 130#8, 135#8, 0#8, 67#8, 157#8, 10#8, 136#8, 218#8, 82#8, 78#8, 210#8,
  214#8, 48#8, 77#8, 255#8, 128#8, 124#8, 174#8, 244#8, 1#8, 121#8, 11#8, 183#8, 143#8, 206#8, 16#8, 200#8,
  16#8, 235#8, 33#8, 136#8, 28#8, 209#8, 94#8, 202#8, 35#8, 141#8, 62#8, 45#8, 145#8, 147#8, 124#8, 38#8,
  177#8, 68#8, 72#8, 102#8, 18#8, 138#8, 56#8, 83#8, 105#8, 164#8, 51#8, 130#8, 120#8, 54#8, 165#8, 139#8,
  237#8, 29#8, 9#8, 208#8, 204#8, 172#8, 8#8, 70#8, 204#8, 159#8, 4#8, 133#8, 22#8, 102#8, 98#8, 178#8,
  143#8, 39#8, 136#8, 9#8, 240#8, 116#8, 38#8, 224#8, 18#8, 195#8, 234#8, 241#8, 178#8, 15#8, 107#8, 134#8,
  250#8, 249#8, 182#8, 142#8, 46#8, 94#8, 98#8, 229#8, 203#8, 97#8, 198#8, 112#8, 65#8, 51#8, 198#8, 233#8,
  185#8, 206#8, 31#8, 64#8, 64#8, 75#8, 52#8, 240#8, 114#8, 2#8, 151#8, 232#8, 98#8, 56#8, 166#8, 93#8,
  254#8, 244#8, 92#8, 44#8, 52#8, 45#8, 52#8, 45#8, 18#8, 180#8, 32#8, 245#8, 182#8, 36#8, 224#8, 1#8,
  0#8, 0#8, 2#8, 0#8, 4#8, 0#8, 5#8, 0#8, 119#8, 15#8, 88#8, 2#8, 73#8, 231#8, 89#8, 37#8,
  73#8, 71#8, 92#8, 28#8, 221#8, 5#8, 34#8, 2#8, 218#8, 0#8, 160#8, 0#8, 121#8, 0#8, 140#8, 0#8,
  13#8, 0#8, 5#8, 0#8, 19#8, 0#8, 8#8, 0#8, 7#8, 0#8, 38#8, 0#8, 5#8, 0#8, 4#8, 0#8,
  5#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8,
  170#8, 104#8, 166#8, 223#8, 241#8, 129#8, 245#8, 210#8, 96#8, 123#8, 148#8, 161#8, 202#8, 68#8, 202#8, 57#8
]

def emuKeygenImage : Image := ⟨vmKgCode, vmKgData⟩

theorem emuKeygen_byteSize : emuKeygenImage.byteSize = 3224 := by decide +kernel
theorem emuKeygen_codeLen : vmKgCode.length = 150 := by decide +kernel
theorem emuKeygen_dataLen : vmKgData.length = 2624 := by decide +kernel
theorem emuKeygen_dataBase : dataBase emuKeygenImage = 0xfff5c0 := by decide +kernel

/-- The tail of `vmKgData` starting at `0xffffb0` is identically `s54KgData`. -/
theorem vmKgData_tail (s : MachineState) :
    s.writeBytesAsWords 0xffffb0#64 (vmKgData.drop 2544) =
      s.writeBytesAsWords 0xffffb0#64 s54KgData := by
  have h : vmKgData.drop 2544 = s54KgData := by decide +kernel
  rw [h]

abbrev PV (i : Nat) : Word := 0x1000#64 + BitVec.ofNat 64 (4 * i)

abbrev PC_BOOT_LOOP : Word := PV 3
abbrev PC_LZ_CP : Word := PV 18
abbrev PC_BOOT_LIT : Word := PV 26
abbrev PC_L_RS1_CHK : Word := PV 33
abbrev PC_L_RS1_ST : Word := PV 35
abbrev PC_L_RS2 : Word := PV 36
abbrev PC_L_IMM : Word := PV 40
abbrev PC_L_SCALE : Word := PV 50
abbrev PC_L_NEXT : Word := PV 54
abbrev PC_READ_BIT : Word := PV 56
abbrev PC_RBIT_OK : Word := PV 60
abbrev PC_READ_BITS : Word := PV 66
abbrev PC_RB_LP : Word := PV 67
abbrev PC_HUFF_REG : Word := PV 71
abbrev PC_HUFF_DEC : Word := PV 72
abbrev PC_HD_LP : Word := PV 74
abbrev PC_HD_HIT : Word := PV 80
abbrev PC_BOOT_DONE : Word := PV 84
abbrev PC_ZERO_BLOB : Word := PV 86
abbrev PC_VM_FETCH : Word := PV 90
abbrev PC_VM_DISP : Word := PV 104
/-- Both decoder paths return through the JAL at word 55. Its link in `x21`
    anchors the interpreter's dispatch and guest jump calculations. -/
abbrev PC_DECODE_LINK : Word := PV 56
abbrev PC_HANDLERS_BASE : Word := PV 108
abbrev PC_H_JAL : Word := PV 108
abbrev PC_VM_BR_TAKEN : Word := PV 110
abbrev PC_VM_WB : Word := PV 111
abbrev PC_H_ADD : Word := PV 115
abbrev PC_H_BNE : Word := PV 117
abbrev PC_H_BLTU : Word := PV 118
abbrev PC_H_SUB : Word := PV 119
abbrev PC_H_LD : Word := PV 121
abbrev PC_H_SLL : Word := PV 122
abbrev PC_H_LWU : Word := PV 124
abbrev PC_H_SRL : Word := PV 125
abbrev PC_H_LHU : Word := PV 127
abbrev PC_H_OR : Word := PV 128
abbrev PC_H_BGEU : Word := PV 130
abbrev PC_H_BEQ : Word := PV 131
abbrev PC_H_AND : Word := PV 132
abbrev PC_H_ECALL : Word := PV 134
abbrev PC_H_MULHU : Word := PV 137
abbrev PC_H_DIVU : Word := PV 139
abbrev PC_H_REMU : Word := PV 141
abbrev PC_H_SD : Word := PV 143
abbrev PC_H_SW : Word := PV 144
abbrev PC_H_SLTU : Word := PV 145
abbrev PC_H_JALR : Word := PV 147
abbrev PC_H_MUL : Word := PV 148

abbrev MAX_HLEN : Nat := 8
abbrev VM_DATA_BASE : Nat := 0xfff5c0
abbrev OFF_T_TAG : Nat := 0
abbrev OFF_T_REG : Nat := 8
abbrev OFF_T_IMM : Nat := 19
abbrev OFF_TAG_INFO : Nat := 43
abbrev OFF_BS : Nat := 159
abbrev N_UOPS : Nat := 1210
abbrev KG_BLOB_PAD : Nat := 2544
abbrev KG_BLOB_DWORDS : Nat := 318

def s54KgUops64 : List (BitVec 64) := [
  0x000040000000801d#64, 0xfffff9000080801d#64, 0x0000002a0000901d#64, 0x000000070000b81d#64,
  0x000080000000681d#64, 0x000000480000701d#64, 0x000000090000981d#64, 0x0000000000e8404c#64,
  0x0000000200e8e81d#64, 0x0000000000800090#64, 0x000000040080801d#64, 0x000030000000481d#64,
  0x000005c00048481d#64, 0x000000000090501d#64, 0x000000000000581d#64, 0x00000000b8585884#64,
  0x000000010058581d#64, 0x0000000f00406061#64, 0x000000006058581c#64, 0x0000000f00585861#64,
  0x0000000400404045#64, 0x0000000058686038#64, 0x0000000060484850#64, 0x00000000705860a0#64,
  0x000000004860601c#64, 0x0000000060800090#64, 0x000000040080801d#64, 0xffffffff0050501d#64,
  0xffffffc800500024#64, 0xffffffff0098981d#64, 0xffffffa000980024#64, 0x0000000000800090#64,
  0x010000000000501d#64, 0xfffffd300050501d#64, 0x0000019c0000401d#64, 0x000000004050008c#64,
  0x000000050000401d#64, 0x000000084050008c#64, 0x000000400050501d#64, 0x000010000000f01d#64,
  0x000000180000b01d#64, 0x001900000000701d#64, 0x005b80000000581d#64, 0x700030000000b81d#64,
  0x0000020000b8b81d#64, 0x100000000000781d#64, 0x000100000000601d#64, 0x0000001200e8981d#64,
  0x000000010000881d#64, 0x0000000a0000c81d#64, 0x000000010000681d#64, 0x0000000000e8484c#64,
  0x0000000200e8e81d#64, 0x000000104850008c#64, 0x0000000100484839#64, 0x00000000b04848a0#64,
  0x000000084850008c#64, 0x0000000088484838#64, 0x000000004870402c#64, 0x000000004050008c#64,
  0x000000004870701c#64, 0x000000000098804c#64, 0x000000020098981d#64, 0x0000001f00804061#64,
  0x000000030040481d#64, 0x000000284850008c#64, 0x000000200080a061#64, 0x0000001000a0005c#64,
  0x000000100000401d#64, 0x0000002000404039#64, 0x000000240040401d#64, 0xfffff9e400000000#64,
  0x0000000040684038#64, 0x000000184050008c#64, 0x000000008848801c#64, 0x0000000080688038#64,
  0x000000008058402c#64, 0x000000204050008c#64, 0x0000000c68880024#64, 0x000000384050008c#64,
  0x000000008058581c#64, 0xfffffa1400000000#64, 0x000000385850008c#64, 0x0000000100808039#64,
  0x000000008058581c#64, 0x0000000088604038#64, 0x0000000040b8402c#64, 0x000000304050008c#64,
  0x0000000078b8b82c#64, 0x000000400050501d#64, 0x000000010088881d#64, 0xffffff5cc8880028#64,
  0x010000000000e81d#64, 0xfffffd3000e8e81d#64, 0xfffffca000000000#64, 0x00000000b88040a0#64,
  0x00000000b8804874#64, 0x00000000b88850a0#64, 0x00000000b8885874#64, 0x00000000b89068a0#64,
  0x000000006858581c#64, 0x000000009840401c#64, 0x0000000098406894#64, 0x000000006848481c#64,
  0x000000005048481c#64, 0x0000000050486894#64, 0x000000006858581c#64, 0x00000000a048481c#64,
  0x00000000a0486894#64, 0x000000006858581c#64, 0x00000000a858581c#64, 0x0000000700585839#64,
  0x0000003900485045#64, 0x0000000050585850#64, 0x000000870000681d#64, 0x000000006858f87c#64,
  0x0000000068585884#64, 0x0000001500f88039#64, 0x00000000f880802c#64, 0x000000008040801c#64,
  0x0000000040804094#64, 0x000000005058502c#64, 0x0000003900505039#64, 0x000000005048881c#64,
  0x000000004088881c#64, 0x0000000040884094#64, 0x0000000700589045#64, 0x000000004090901c#64,
  0x000000300090005c#64, 0x002000000000681d#64, 0xffffffff0068681d#64, 0x000000006880401c#64,
  0x0000000068404894#64, 0x000000004888481c#64, 0x0000003900484845#64, 0x000000070000681d#64,
  0x0000001068480024#64, 0x0000000100f8f81d#64, 0x000000000040801d#64, 0x000000000000881d#64,
  0x000000000000901d#64, 0x000000000078009c#64, 0xffffffd000e8e81d#64, 0x0000002878e8008c#64,
  0x0000000080e8008c#64, 0x0000000888e8008c#64, 0x0000001090e8008c#64, 0x0000001500984039#64,
  0x0000001500404045#64, 0x0000001840e8008c#64, 0x0000002b00984045#64, 0x0000001500a04839#64,
  0x0000000048404050#64, 0x0000001500404039#64, 0x0000001500404045#64, 0x0000002040e8008c#64,
  0x0000001600a0b845#64, 0x0000002a00a84839#64, 0x0000000048b8b850#64, 0x000000000000981d#64,
  0x000000000000a01d#64, 0x000000000000a81d#64, 0xfffffa3c00007800#64, 0x000000010000b81d#64,
  0x0000002b00b8b839#64, 0x000000000000981d#64, 0x000000000000a01d#64, 0x000000000000a81d#64,
  0xfffffa3c00007800#64, 0x000000000080981d#64, 0x000000000088a01d#64, 0x000000000090a81d#64,
  0x0000000000e88034#64, 0x0000000800e88834#64, 0x0000001000e89034#64, 0x0000002000e8b834#64,
  0xfffffa3c00007800#64, 0x000000010000b81d#64, 0x0000002b00b8b839#64, 0x000000000000981d#64,
  0x000000000000a01d#64, 0x000000000000a81d#64, 0xfffffa3c00007800#64, 0x000000000080981d#64,
  0x000000000088a01d#64, 0x000000000090a81d#64, 0x0000000000e88034#64, 0x0000000800e88834#64,
  0x0000001000e89034#64, 0x0000001800e8b834#64, 0xfffffa3c00007800#64, 0x0000002800e87834#64,
  0x0000003000e8e81d#64, 0x000000000078009c#64, 0x000000009880801c#64, 0x0000000098804094#64,
  0x00000000a088881c#64, 0x00000000a0884894#64, 0x000000004088881c#64, 0x0000000040884094#64,
  0x000000004048481c#64, 0x00000000a890901c#64, 0x000000004890901c#64, 0xffe000000000401d#64,
  0x000000010040401d#64, 0x000000070000481d#64, 0x0000003900484839#64, 0xffffffff0048481d#64,
  0x0000000040805094#64, 0x000000004080582c#64, 0x000000004888682c#64, 0x0000000048889894#64,
  0x000000005068a094#64, 0x000000005068682c#64, 0x00000000a0985050#64, 0x000000010000981d#64,
  0x000000005098981c#64, 0x0000000c98900028#64, 0x000000000058801d#64, 0x000000000068881d#64,
  0x000000009890902c#64, 0x000000000078009c#64, 0x0000000098804094#64, 0x000000009880802c#64,
  0x00000000a0884894#64, 0x00000000a088882c#64, 0x0000000040885094#64, 0x000000004088882c#64,
  0x0000000050484850#64, 0x0000000048a8a81c#64, 0x00000000a8905094#64, 0x00000000a890902c#64,
  0x000000380050005c#64, 0xffe000000000401d#64, 0x000000010040401d#64, 0x000000070000481d#64,
  0x0000003900484839#64, 0xffffffff0048481d#64, 0x000000004080801c#64, 0x0000000040805094#64,
  0x000000004888881c#64, 0x0000000048885894#64, 0x000000005088881c#64, 0x0000000050885094#64,
  0x000000005058581c#64, 0x000000010090901d#64, 0x000000005890901c#64, 0x000000000078009c#64,
  0x000030000000481d#64, 0x000000010048481d#64, 0x0000000800f0008c#64, 0x0000001000005034#64,
  0x0000001050f0008c#64, 0x0000001800005034#64, 0x0000001850f0008c#64, 0x000040000000281d#64,
  0x000050000000c81d#64, 0x000004c000c8c81d#64, 0x000000000028901d#64, 0x0000000000f0801d#64,
  0x000000400000881d#64, 0x000000000000401d#64, 0x000100000000501d#64, 0x0000000048f0008c#64,
  0x0000000088800068#64, 0x000000005048481c#64, 0x000000200090901d#64, 0xffffffecc8900028#64,
  0x000060000000101d#64, 0x000090000000201d#64, 0xfffff9200020201d#64, 0x000000000000801d#64,
  0x000000000000881d#64, 0x000000000000901d#64, 0x000000010000b81d#64, 0x0000002000b8b839#64,
  0x000000000000a01d#64, 0x000000000000a81d#64, 0xfffffffc00c8d81d#64, 0x0000000000d89840#64,
  0xfffffa3c00007800#64, 0x00000000f8d80090#64, 0xfffffffc00d8d81d#64, 0xffffffec28d80058#64,
  0x000000008010008c#64, 0x000000088810008c#64, 0x000000109010008c#64, 0x000000200010101d#64,
  0xffffffb820100028#64, 0x000000000000b01d#64, 0x000000120000c81d#64, 0x000060000000281d#64,
  0x000090000000101d#64, 0x000100000000201d#64, 0x000000000010401d#64, 0x0000d0000000481d#64,
  0x000000000040008c#64, 0x000000080040008c#64, 0x000000100040008c#64, 0x000000200040401d#64,
  0xffffffec48400028#64, 0x000000000000d81d#64, 0x000001490000301d#64, 0x000000010000081d#64,
  0x000000000000c01d#64, 0x000000000000d01d#64, 0x0000000000d8401d#64, 0x000000000000501d#64,
  0x000000090000581d#64, 0x0000000100505039#64, 0x0000000100404861#64, 0x0000000048505050#64,
  0x0000000100404045#64, 0xffffffff0058581d#64, 0xffffffe800580024#64, 0x0000000500d84039#64,
  0x000000004028401c#64, 0x0000000000408034#64, 0x0000000800408834#64, 0x0000001000409034#64,
  0x0000000500505039#64, 0x000000005010501c#64, 0x000000008050008c#64, 0x000000088850008c#64,
  0x000000109050008c#64, 0x000000000008981d#64, 0x0000000000c0a01d#64, 0x0000000000d0a81d#64,
  0xfffffaf800007800#64, 0x0000000500d84039#64, 0x000000004028401c#64, 0x000000008040008c#64,
  0x000000088840008c#64, 0x000000109040008c#64, 0x000000000008801d#64, 0x0000000000c0881d#64,
  0x0000000000d0901d#64, 0x000000000008981d#64, 0x0000000000c0a01d#64, 0x0000000000d0a81d#64,
  0xfffffbc800007800#64, 0x000000000080081d#64, 0x000000000088c01d#64, 0x000000000090d01d#64,
  0x0000000100d8d81d#64, 0xffffff6030d80028#64, 0x000000010000d81d#64, 0x000000080000301d#64,
  0x010000000000401d#64, 0xfffffff00040401d#64, 0x0000000000408034#64, 0x0000000800408834#64,
  0x000000000000901d#64, 0x000000000030081d#64, 0x000000180008005c#64, 0x000000000080981d#64,
  0x000000000088a01d#64, 0x000000000090a81d#64, 0xfffffaf800007800#64, 0xffffffff0008081d#64,
  0xffffffe800080024#64, 0xffffffb800e8e81d#64, 0x0000000080e8008c#64, 0x0000000888e8008c#64,
  0x0000001090e8008c#64, 0x000000010000401d#64, 0x0000001840e8008c#64, 0x0000002000e8008c#64,
  0x0000002800e8008c#64, 0x000000000000081d#64, 0x000000000008c01d#64, 0x000002000000d01d#64,
  0x0000000500c04039#64, 0x000000004010181c#64, 0x0000000500d84039#64, 0x000000004018e01c#64,
  0x0000000000e08034#64, 0x0000000800e08834#64, 0x0000001000e09034#64, 0x0000001800e89834#64,
  0x0000002000e8a034#64, 0x0000002800e8a834#64, 0xfffffaf800007800#64, 0x0000003080e8008c#64,
  0x0000003888e8008c#64, 0x0000004090e8008c#64, 0x000000000080981d#64, 0x000000000088a01d#64,
  0x000000000090a81d#64, 0x0000000000188034#64, 0x0000000800188834#64, 0x0000001000189034#64,
  0xfffffc3800007800#64, 0x0000000080e0008c#64, 0x0000000888e0008c#64, 0x0000001090e0008c#64,
  0x0000000000188034#64, 0x0000000800188834#64, 0x0000001000189034#64, 0x0000003000e89834#64,
  0x0000003800e8a034#64, 0x0000004000e8a834#64, 0xfffffbc800007800#64, 0x000000008018008c#64,
  0x000000088818008c#64, 0x000000109018008c#64, 0x0000000100d84039#64, 0x0000000040c0c01c#64,
  0xffffff6cd0c00028#64, 0x0000001800e88034#64, 0x0000002000e88834#64, 0x0000002800e89034#64,
  0x0000000000e89834#64, 0x0000000800e8a034#64, 0x0000001000e8a834#64, 0xfffffaf800007800#64,
  0x0000001880e8008c#64, 0x0000002088e8008c#64, 0x0000002890e8008c#64, 0x000000010008081d#64,
  0xffffff34d8080028#64, 0x0000004800e8e81d#64, 0x0000000100d8d839#64, 0xffffffff0030301d#64,
  0x000002000000401d#64, 0xfffffec840d80028#64, 0x000000000010401d#64, 0x0000d0000000481d#64,
  0x000450000000501d#64, 0x000001c00050501d#64, 0x0000002450200058#64, 0x0000000000408034#64,
  0x0000000800408834#64, 0x0000001000409034#64, 0x000000008020008c#64, 0x000000088820008c#64,
  0x000000109020008c#64, 0x000000200040401d#64, 0x000000180020201d#64, 0xffffffd848400028#64,
  0x0000000100b0b01d#64, 0xfffffdb0c8b00028#64, 0x000000000000081d#64, 0x000100000000d01d#64,
  0x000000000000c01d#64, 0x000006e000f0008c#64, 0x000006e800f0008c#64, 0x000000000000e01d#64,
  0x000030000000d81d#64, 0x0000001000084039#64, 0x0000000040d8d850#64, 0x0000000000d08034#64,
  0x0000000800d08834#64, 0x0000001000d09034#64, 0x0000001800d0d01d#64, 0x0000001c00e0b839#64,
  0x00000000d8b8b850#64, 0x0000005800007800#64, 0x0000000400e04039#64, 0x0000000040f0481c#64,
  0x000006108048008c#64, 0x000006188848008c#64, 0x00000000e0904038#64, 0x0000000040c0c050#64,
  0x0000000100e0e01d#64, 0x000000160000401d#64, 0xffffffc040e00028#64, 0x0000001300c0c045#64,
  0x0000073000f0801d#64, 0x0000010000d8481d#64, 0x0000002800c05039#64, 0x0000000050484850#64,
  0x0000000700088839#64, 0x000700000000901d#64, 0x000000009088881c#64, 0x000000404888008c#64,
  0x000000300088901d#64, 0x0000001000804034#64, 0x000000104088008c#64, 0x000000080080801d#64,
  0x000000080088881d#64, 0xffffffec90880028#64, 0x000000010008081d#64, 0x0000019c0000401d#64,
  0xffffff5c40080028#64, 0x000001b000000000#64, 0x0000001c00b84045#64, 0x0000000d0000501d#64,
  0x000000b450400028#64, 0x0000001850400024#64, 0x0000000000f0581d#64, 0x000030000000501d#64,
  0x000006000050501d#64, 0x0000000000c0681d#64, 0x000000070000601d#64, 0x000000bc00000000#64,
  0x000000110000501d#64, 0x0000001850400024#64, 0x000000d000f0581d#64, 0x000030000000501d#64,
  0x000007f80050501d#64, 0x0000000d00c06845#64, 0x000000020000601d#64, 0x000000bc00000000#64,
  0x000000130000501d#64, 0x0000005450400024#64, 0x0000011000f0581d#64, 0x000040000000501d#64,
  0xfffff8880050501d#64, 0x0000001100c06845#64, 0x000000010000601d#64, 0x0000000300687061#64,
  0x0000002900707039#64, 0x000000007050008c#64, 0x0000061000587034#64, 0x000000287050008c#64,
  0x0000061800587034#64, 0x000000307050008c#64, 0x0000062000587034#64, 0x000000387050008c#64,
  0x0000062800587034#64, 0x000000407050008c#64, 0x0000000200686845#64, 0x000000200058581d#64,
  0x000000480050501d#64, 0xffffffff0060601d#64, 0xffffffc000600024#64, 0xfffffff30040401d#64,
  0x000000ac0000501d#64, 0x00000000504040a0#64, 0x000040000000f81d#64, 0xfffff9a800f8f81d#64,
  0x0000000040f8f81c#64, 0x0000011c00000000#64, 0x000000000000f81d#64, 0x000000000080581d#64,
  0x000000000088601d#64, 0x000000000090681d#64, 0x0000002a0000a81d#64, 0x000000000000401d#64,
  0x000000400000881d#64, 0x0000004000f0901d#64, 0x000000870000981d#64, 0x0000001b00885039#64,
  0x0000000000f0801d#64, 0x0000000800f8005c#64, 0x0000000000f8804c#64, 0xfffffffc00f8f81d#64,
  0xfffffff800804834#64, 0x0000002800687039#64, 0x0000000070484850#64, 0x00000000b8484850#64,
  0x000000004880008c#64, 0x000000105880008c#64, 0x000000186080008c#64, 0x0000000088800068#64,
  0x0000000000905834#64, 0x0000000800906034#64, 0x0000001000906834#64, 0x0000000098686884#64,
  0x0000000700606039#64, 0x0000000700606045#64, 0x0000003900684839#64, 0x0000000048606050#64,
  0x0000000700686845#64, 0x0000000050b8b81c#64, 0xffffffff00a8a81d#64, 0xffffffa000a80024#64,
  0x000000000058801d#64, 0x000000000060881d#64, 0x000000000068901d#64, 0x000000000078009c#64,
  0x0000000000e8c81d#64, 0xffffff7000e8e81d#64, 0x000000180000281d#64, 0x000500000000101d#64,
  0x0000000000c82034#64, 0x0000000800c8d834#64, 0x0000000100200845#64, 0x001100000000301d#64,
  0x000000010000b01d#64, 0x000000200030c01d#64, 0x000001f400000000#64, 0x0000000500b04039#64,
  0x000000004030c01c#64, 0x0000000000c0d034#64, 0x0000003c20b00058#64, 0x0000074800007800#64,
  0x000000f840d00058#64, 0x0000001800c05034#64, 0x0000001800500024#64, 0x0000000800c04034#64,
  0x0000000100404061#64, 0x0000000100b0b039#64, 0x0000000040b0b01c#64, 0x0000004000c8c81d#64,
  0x000001dc00000000#64, 0x00000ac400007800#64, 0x000000010000481d#64, 0x0000002048b0005c#64,
  0x00000aec00007800#64, 0x0000023000000000#64, 0x000000c0d8d00058#64, 0x0000081000007800#64,
  0x000008a400007800#64, 0xffffffff00d0801d#64, 0x00000b2c00007800#64, 0x000001f400000000#64,
  0x000000588010008c#64, 0x000000788810008c#64, 0x000000020000b01d#64, 0x000000020000e01d#64,
  0x00000008e0b00024#64, 0x0000000100e0e039#64, 0x0000004000c8c81d#64, 0x0000000500b04039#64,
  0x000000004030401c#64, 0x000000000040d034#64, 0x0000098c00007800#64, 0x0000007c00f80024#64,
  0x0000000100b0b01d#64, 0x0000000100204039#64, 0xffffffd440b00028#64, 0x0000009000e8c81d#64,
  0x000000020000b01d#64, 0x000000020000e01d#64, 0x00000008e0b00024#64, 0x0000000100e0e039#64,
  0x0000004000c8c81d#64, 0x000007a400007800#64, 0x0000000500b04039#64, 0x000000004010701c#64,
  0x0000001800705034#64, 0x00000000285058a0#64, 0x0000000058b8581c#64, 0x0000000000589834#64,
  0x000000080058a034#64, 0x000000009870008c#64, 0x00000008a070008c#64, 0x000000100070008c#64,
  0x0000001820b00058#64, 0x0000000600b04039#64, 0x000000004010401c#64, 0x000000100058484c#64,
  0x000000184840008c#64, 0x000000120058484c#64, 0x000000384840008c#64, 0x0000000100b0b01d#64,
  0x0000000100204039#64, 0xffffffa040b00028#64, 0x0000060c00000000#64, 0x0000009000e8c81d#64,
  0x000000010000b01d#64, 0x0000000c20b00058#64, 0x0000000100b0b039#64, 0x0000004000c8c81d#64,
  0x000002f400000000#64, 0x0000000500b04039#64, 0x000000004030c01c#64, 0x0000000000c0d034#64,
  0x0000000cd8d00058#64, 0x0000081000007800#64, 0x000008a400007800#64, 0x0000031000000000#64,
  0x00000008d0c0008c#64, 0x001300000000401d#64, 0x000000000000181d#64, 0x000000001840008c#64,
  0x000000080040401d#64, 0x000000010018181d#64, 0xfffffff0d0180028#64, 0x0000051400000000#64,
  0x0000000500b04039#64, 0x000000004030c01c#64, 0x0000000000c0d034#64, 0x0000074800007800#64,
  0x0000006840d00058#64, 0x0000001800c05034#64, 0x0000005000500024#64, 0x0000000800c04034#64,
  0x0000000600b04839#64, 0x000000004830481c#64, 0x0000000800485034#64, 0x0000002800485834#64,
  0x000000005850601c#64, 0x0000004460400058#64, 0x0000000100408045#64, 0x0000000100404861#64,
  0x000000040048005c#64, 0x000000000058501d#64, 0x0000000c50800028#64, 0x000000010040401d#64,
  0x0000000840c0008c#64, 0x0000034000000000#64, 0x0000000100b0b039#64, 0x0000000048b0b01c#64,
  0x0000004000c8c81d#64, 0x00000b2c00007800#64, 0x0000034000000000#64, 0x00000ac400007800#64,
  0x00000aec00007800#64, 0x000008a400007800#64, 0x0000034000000000#64, 0x00000008d0c0008c#64,
  0x0000000600b04039#64, 0x000000004030401c#64, 0x0000000000404034#64, 0x001180000000481d#64,
  0x0000000300404039#64, 0x000000004048401c#64, 0x000000000048008c#64, 0x000000080048481d#64,
  0xfffffff440480028#64, 0x000007a400007800#64, 0x0000000000d0401d#64, 0x0000000028d048a0#64,
  0x0000000048b8481c#64, 0x001180000000701d#64, 0x001720000000681d#64, 0x0000000300d05039#64,
  0x000000005068681c#64, 0x000000280040005c#64, 0xffffffe80048481d#64, 0xfffffff80068681d#64,
  0x000000100048584c#64, 0x0000000300585839#64, 0x000000005870581c#64, 0x0000000000586034#64,
  0x000000006068008c#64, 0x000000004058008c#64, 0xffffffff0040401d#64, 0x0000040400000000#64,
  0x000000000000181d#64, 0x0000000100b05839#64, 0x0000079000007800#64, 0x000000000040e040#64,
  0x000000d000e0005c#64, 0x000000010000981d#64, 0x0000092c00007800#64, 0xffffffff00e0801d#64,
  0x000007b800007800#64, 0x000000000000701d#64, 0x0000000100b04039#64, 0x0000000408400058#64,
  0x0000005800c87034#64, 0x000000000080401d#64, 0x0000075800005000#64, 0x0000000100b05839#64,
  0x000000010058581d#64, 0x0000079000007800#64, 0x000000006840401c#64, 0x0000000000404040#64,
  0x0000007040e8008c#64, 0x0000007000e85034#64, 0x000000680050005c#64, 0x0000074800007800#64,
  0x000000604018005c#64, 0xffffffff00e0801d#64, 0xffffffff0050881d#64, 0x0000001000884839#64,
  0x0000000048804850#64, 0x0000008048e8008c#64, 0x0000000300884039#64, 0x001240000000481d#64,
  0x000000004048401c#64, 0x0000000000404034#64, 0x000007b800007800#64, 0x000000160088484c#64,
  0x0000007048e8008c#64, 0xffffffff0040481d#64, 0x0000001000400024#64, 0x000007e400007800#64,
  0x0000008000e89034#64, 0x000008a400007800#64, 0xffffffff00d0481d#64, 0x001300000000401d#64,
  0x0000000300185039#64, 0x000000005040401c#64, 0x000000004840008c#64, 0x000000010018181d#64,
  0x0000048400000000#64, 0x000000000000981d#64, 0x0000092c00007800#64, 0x0000074800007800#64,
  0x000000104018005c#64, 0xffffffff00e0801d#64, 0x000007b800007800#64, 0x000000160080e04c#64,
  0x0000044000000000#64, 0x0000098c00007800#64, 0x000007a400007800#64, 0x000000000000701d#64,
  0x000000000000501d#64, 0x0000000100b05861#64, 0x000000100058005c#64, 0x0000000c08b00058#64,
  0x0000001800c87034#64, 0x0000001800c85040#64, 0xffffffff0050501d#64, 0x0000002800c84834#64,
  0x0000000048b04038#64, 0x0000003800c8a034#64, 0x00000000a040401c#64, 0x0000000300504839#64,
  0x000000004840481c#64, 0x000000000040008c#64, 0x000000080040401d#64, 0xfffffff440480058#64,
  0x000000300000981d#64, 0x001300000000881d#64, 0x0000000300189039#64, 0x000000009088901c#64,
  0x0000002090880058#64, 0x0000000000888034#64, 0x000000080088881d#64, 0x00000000288040a0#64,
  0x0000000040b8401c#64, 0x000000160040404c#64, 0xffffffe400400024#64, 0x000008d400007800#64,
  0x0000057000000000#64, 0x0000000100b04061#64, 0x0000000100b0b01d#64, 0xfffffd540040005c#64,
  0xffffffff00b0b01d#64, 0x0000000100b0b045#64, 0xffffffc000c8c81d#64, 0x000000010000401d#64,
  0xfffffd8c40b00024#64, 0x000000020000581d#64, 0x0000079000007800#64, 0x000000000040e040#64,
  0x0000004800e0005c#64, 0xffffffff00e0801d#64, 0x000007b800007800#64, 0x0000000000806834#64,
  0x0000005800c87034#64, 0xffffffff0070701d#64, 0x0000000070686860#64, 0x0000000300686839#64,
  0x000000030000581d#64, 0x0000079000007800#64, 0x000000006840401c#64, 0x0000000000404040#64,
  0xffffffff0040881d#64, 0x000000788810008c#64, 0xffffffff00e0481d#64, 0x000000584810008c#64,
  0x000000160080e04c#64, 0xffffffb80040005c#64, 0x0000027c00000000#64, 0x0000004000109034#64,
  0x000000480010b834#64, 0x000000600010a034#64, 0x000000680010a834#64, 0x400020000000801d#64,
  0xfffff9000080801d#64, 0x0000000100808039#64, 0x0000087800007800#64, 0x0000001000809834#64,
  0x0000001300989845#64, 0x0000001300a0a045#64, 0x00000000d8b8b884#64, 0x00000000d8a8a884#64,
  0x00000000a098981c#64, 0x00000000a8b8b81c#64, 0x0000000100b8b839#64, 0x00000000b898981c#64,
  0x00000000d8982084#64, 0x0000000000804834#64, 0x0000000100f05045#64, 0x000000005048481c#64,
  0x000000004880008c#64, 0x0000000000905034#64, 0x000000105080008c#64, 0x0000000800905034#64,
  0x000000185080008c#64, 0x0000001000905034#64, 0x000000205080008c#64, 0x0000001800905034#64,
  0x000000285080008c#64, 0x0000000088800068#64, 0x0000001b00885039#64, 0x000000005048481c#64,
  0x000000004880008c#64, 0x0000000000905034#64, 0x000000105080008c#64, 0x0000000800905034#64,
  0x000000185080008c#64, 0x0000001000905034#64, 0x000000205080008c#64, 0x0000001800905034#64,
  0x000000285080008c#64, 0x0000000088800068#64, 0x000000000090b834#64, 0x0000000800909834#64,
  0x000000100090a834#64, 0x000000180090f834#64, 0x00000000a8b8b81c#64, 0x00000000a8b84894#64,
  0x00000000f898981c#64, 0x00000000f898a094#64, 0x000000004898981c#64, 0x0000000048984894#64,
  0x0000000048a0a01c#64, 0x00000000d8a0a0a0#64, 0x00000000d8b84874#64, 0x00000000d8b8b8a0#64,
  0x00000000d8985074#64, 0x00000000d89898a0#64, 0x0000000050a0a01c#64, 0x000000004898981c#64,
  0x0000000048984894#64, 0x0000000048a0a01c#64, 0x0000000020a0a01c#64, 0x00000000a0b8b81c#64,
  0x00000000a0b84894#64, 0x000000004898981c#64, 0x0000000048984894#64, 0x0000000048b8b81c#64,
  0x0000000098b84860#64, 0x000000010048481d#64, 0x0000000800480024#64, 0x000000000000b81d#64,
  0x000000000000981d#64, 0x00000020b800008c#64, 0x000000289800008c#64, 0x000000010000401d#64,
  0x000000000000801d#64, 0x0000000088800068#64, 0x0000000d0000401d#64, 0x0000000408b00058#64,
  0x0000001000c84034#64, 0x000000000078009c#64, 0x000000000000681d#64, 0x0000002c0070005c#64,
  0x0000002000706039#64, 0x0000002000606045#64, 0x0000002000705845#64, 0x0000000000406834#64,
  0x0000000800404834#64, 0x0000000060484884#64, 0x00000000584848a0#64, 0x0000000060686884#64,
  0x000000004868681c#64, 0x0000000060686884#64, 0x0000000300686839#64, 0x000000000050009c#64,
  0x0000006800c84834#64, 0x0000007800c85034#64, 0x0000000048584038#64, 0x000000005040401c#64,
  0x000000000078009c#64, 0x0000000800c84034#64, 0x00000000b04040a0#64, 0x0000000000c84834#64,
  0x000000004840b81c#64, 0x000000000078009c#64, 0x0000004800c85834#64, 0x0000000100b06039#64,
  0x00000000586060a0#64, 0x0000004000c84834#64, 0x000000004860601c#64, 0x00000000288080a0#64,
  0x000000008060801c#64, 0x00000000288888a0#64, 0x000000008860881c#64, 0x000000005888881c#64,
  0x000000000078009c#64, 0x0000007878e8008c#64, 0x0000000000809034#64, 0x000000080080b834#64,
  0x000000000088a034#64, 0x000000080088a834#64, 0x0000001000b08039#64, 0x0000003000c84034#64,
  0x000000004080801c#64, 0x0000087800007800#64, 0x0000007800e87834#64, 0x0000084c00000000#64,
  0xfffffe0000b0801d#64, 0x000002000000881d#64, 0x0000000488b00058#64, 0xffffff9c00b0801d#64,
  0x0000000700808039#64, 0x000700000000881d#64, 0x000000008880801c#64, 0x0000004000804834#64,
  0x0000002100d08839#64, 0x0000000088484850#64, 0x000000004880008c#64, 0x000000000000401d#64,
  0x000000400000881d#64, 0x0000004000f0901d#64, 0x0000000088800068#64, 0x000000870000501d#64,
  0x0000000000908034#64, 0x0000000800908834#64, 0x0000001000904834#64, 0x0000000050484884#64,
  0x0000000800888839#64, 0x0000000800888845#64, 0x0000003800484839#64, 0x0000000048888850#64,
  0x000000000000901d#64, 0x000000000078009c#64, 0x0000000080f0008c#64, 0x0000001090f0008c#64,
  0x00000018b8f0008c#64, 0x00000020a0f0008c#64, 0x00000028a8f0008c#64, 0x000000000000401d#64,
  0x0000000000f0801d#64, 0x000000400000881d#64, 0x0000004000f0901d#64, 0x0000000088800068#64,
  0x000000000078009c#64, 0x0000000800c84034#64, 0x00000000b04040a0#64, 0x0000000000c84834#64,
  0x000000004840b81c#64, 0x0000000028d040a0#64, 0x0000000040b8401c#64, 0x000000008040008c#64,
  0x000000088840008c#64, 0x000000109040008c#64, 0x0000000100d0d01d#64, 0x00000000d0c0008c#64,
  0x000000000078009c#64, 0x00000000288040a0#64, 0x0000000040b8401c#64, 0x0000075800005000#64,
  0x0000002800c84834#64, 0x0000000048b04838#64, 0x00000000a048481c#64, 0x000000006848481c#64,
  0x000000010080801d#64, 0x000000040048401d#64, 0x0000000000405840#64, 0x0000000080400090#64,
  0x0000000800580024#64, 0x0000000080480090#64, 0x000000000078009c#64, 0xffffffff0058581d#64,
  0x00000000285840a0#64, 0x0000000040b8401c#64, 0x0000000098808038#64, 0x0000001000405834#64,
  0x0000000080585850#64, 0x000000105840008c#64, 0x000000000078009c#64, 0x0000007878e8008c#64,
  0x000007a400007800#64, 0x0000007800e87834#64, 0x001180000000401d#64, 0x0000000300e04839#64,
  0x000000004840401c#64, 0xfffffff800404034#64, 0x001240000000701d#64, 0x000000009800982c#64,
  0x000000340040005c#64, 0xffffffff0040481d#64, 0x00000000284850a0#64, 0x0000000050b8501c#64,
  0x000000120050584c#64, 0x0000000300585839#64, 0x000000005870581c#64, 0x0000000098406060#64,
  0x000000006058008c#64, 0x001720000000401d#64, 0x0000000300484839#64, 0x000000004840401c#64,
  0x0000000000404034#64, 0x0000095000000000#64, 0x000000000078009c#64, 0x0000007878e8008c#64,
  0x000007a400007800#64, 0x0000007800e87834#64, 0x000000000000f81d#64, 0x001460000000801d#64,
  0x0058c0000000881d#64, 0x0000000300d09039#64, 0x000001140090005c#64, 0x000000000080401d#64,
  0x000000009080481c#64, 0x00000000b840008c#64, 0x0000001800b8b81d#64, 0x000000080040401d#64,
  0xfffffff048400028#64, 0x000000080000981d#64, 0x0000009890980058#64, 0x000000000000401d#64,
  0x000000009840a01c#64, 0x0000000490a00028#64, 0x000000000090a01d#64, 0x0000000098a0a81c#64,
  0x0000000490a80028#64, 0x000000000090a81d#64, 0x000000004080481c#64, 0x000000004088581c#64,
  0x0000000000a8401d#64, 0x00000000a888b81c#64, 0x00000000a080501c#64, 0x000000000050a01d#64,
  0x00000000a880a81c#64, 0x0000000000486034#64, 0x0000000000506834#64, 0x0000002ca0480058#64,
  0x0000001ca8500058#64, 0x000000000060f834#64, 0x0000000000687034#64, 0x0000001070f80028#64,
  0x0000001870f80024#64, 0x000000080060f834#64, 0x0000000800687034#64, 0x0000000cf8700028#64,
  0x000000006058008c#64, 0x000000080048481d#64, 0x00000a4400000000#64, 0x000000006858008c#64,
  0x000000080050501d#64, 0x000000080058581d#64, 0xffffffb8b8580028#64, 0xffffff8090400028#64,
  0x000000000080401d#64, 0x000000000088801d#64, 0x000000000040881d#64, 0x0000000100989839#64,
  0x000009c800000000#64, 0x000000000000f81d#64, 0x000000009080901c#64, 0xfffffff80090901d#64,
  0x000000010000701d#64, 0x0000003000707039#64, 0x0000004490800058#64, 0x0000000000806034#64,
  0x0000000800806834#64, 0x000000080080801d#64, 0x0000000000604034#64, 0x0000000000684834#64,
  0xffffffe448400024#64, 0x0000000800604034#64, 0x0000000800684834#64, 0xffffffd848400024#64,
  0x000000010000f81d#64, 0x0000001000604034#64, 0x0000000070404050#64, 0x000000104060008c#64,
  0x0000001000684034#64, 0x0000000070404050#64, 0x000000104068008c#64, 0x00000a7800000000#64,
  0x000000000078009c#64, 0x0000001000c08034#64, 0x0000001800c08834#64, 0xffffffff0088881d#64,
  0x0000000800c04034#64, 0x0000000100404061#64, 0x0000000c00400024#64, 0x000000000080481d#64,
  0x000000000088801d#64, 0x000000000048881d#64, 0x000000000078009c#64, 0x0000008878e8008c#64,
  0x0000001000884839#64, 0x0000000048804850#64, 0x0000008048e8008c#64, 0x000007b800007800#64,
  0x0000000800c04034#64, 0x0000000100404061#64, 0x000000000088481d#64, 0x0000000400400024#64,
  0x000000000080481d#64, 0x000000140048484c#64, 0x0000001848c0008c#64, 0x000007e400007800#64,
  0x0000008000e89034#64, 0x0000008800e87834#64, 0x000000000078009c#64, 0x0000008878e8008c#64,
  0x0000007080e8008c#64, 0x000007a400007800#64, 0x000000000000701d#64, 0x0000000408b00058#64,
  0x0000001800c87034#64, 0x000000200000981d#64, 0x0000002000c8a034#64, 0x000008d400007800#64,
  0x0000000100b04861#64, 0x0000000100b0401d#64, 0x000000040048005c#64, 0xffffffff00b0401d#64,
  0x0000002800c84834#64, 0x0000000048404038#64, 0x00000000a040401c#64, 0x000000006840401c#64,
  0x0000000000404040#64, 0x0000007000e85034#64, 0x0000000100b0b045#64, 0xffffffc000c8c81d#64,
  0x0000000500b04839#64, 0x000000004830c01c#64, 0x0000000800c04834#64, 0x000000010048481d#64,
  0x0000000848c0008c#64, 0x0000001050c0008c#64, 0x0000001840c0008c#64, 0x0000000000c0d034#64,
  0x0000008800e87834#64, 0x000000000078009c#64
]

structure BitSt where
  pos : Nat
  bytes : List Byte
  buf : Nat
  rem : Nat
  deriving DecidableEq, Repr

def readBit (st : BitSt) : Option (Nat × BitSt) :=
  if st.rem = 0 then
    match st.bytes with
    | [] => none
    | b :: bs =>
      let v := b.toNat
      some (v % 2, ⟨st.pos + 1, bs, v / 2, 7⟩)
  else
    some (st.buf % 2, ⟨st.pos, st.bytes, st.buf / 2, st.rem - 1⟩)

def readBitsAux : Nat → Nat → BitSt → Option (Nat × BitSt)
  | 0, acc, st => some (acc, st)
  | k + 1, acc, st => do
    let (b, st') ← readBit st
    readBitsAux k (acc * 2 + b) st'

def readBits (k : Nat) (st : BitSt) : Option (Nat × BitSt) := readBitsAux k 0 st

def huffDecAux (ordOnly : Bool) (syms : List Byte) :
    List Byte → Nat → Nat → BitSt → Option (Nat × BitSt)
  | [], _, _, _ => none
  | c :: cs, code, idx, st => do
    let (b, st') ← readBit st
    let code' := code * 2 + b
    let cnt := c.toNat
    if code' < cnt then
      let ord := idx + code'
      if ordOnly then some (ord, st')
      else do
        let sym ← syms[ord]?
        some (sym.toNat, st')
    else
      huffDecAux ordOnly syms cs (code' - cnt) (idx + cnt) st'

def huffLevels (ordOnly : Bool) : Nat := if ordOnly then 8 else 7

def huffDecMode (ordOnly : Bool) (tbl : List Byte) (st : BitSt) : Option (Nat × BitSt) :=
  huffDecAux ordOnly (tbl.drop 7) (tbl.take (huffLevels ordOnly)) 0 0 st

def huffDec (tbl : List Byte) (st : BitSt) : Option (Nat × BitSt) :=
  huffDecMode false tbl st

def sextNat (v bits : Nat) : Word :=
  let sh : Nat := (64 - bits) % 64
  (BitVec.ofNat 64 v <<< sh).sshiftRight sh

def packUop (op rd8 rs1_8 rs2_8 : Nat) (imm : Word) : Word :=
  let b0 := BitVec.ofNat 64 (op % 256)
  let b1 := BitVec.ofNat 64 (rd8 % 256) <<< 8
  let b2 := BitVec.ofNat 64 (rs1_8 % 256) <<< 16
  let b3 := BitVec.ofNat 64 (rs2_8 % 256) <<< 24
  let hi := (imm.truncate 32).zeroExtend 64 <<< 32
  b0 ||| b1 ||| b2 ||| b3 ||| hi

def vmImmediate (tImm : List Byte) (st : BitSt) : Option (Word × BitSt) := do
  let (sym, st') ← huffDec tImm st
  if 128 ≤ sym then
    let w := sym - 128
    if w = 0 ∨ 21 ≤ w then none
    else do
      let (raw, st'') ← readBits w st'
      some (sextNat raw w, st'')
  else
    some ((BitVec.ofNat 8 sym).signExtend 64, st')

/-- The address of each tag also encodes the mask selecting the copy length. -/
def lzLen (op tag : Nat) : Nat :=
  (BitVec.ofNat 64 op &&& BitVec.ofNat 64 (VM_DATA_BASE + tag)).toNat

def lzBias (op fl : Nat) : Word :=
  let f := (BitVec.ofNat 8 fl).signExtend 64
  ((f &&& 48#64) <<< ((31#64 : Word).toNat % 64)) |||
  ((f &&& 64#64) <<< ((BitVec.ofNat 64 op).toNat % 64))

def lzCopyAux (bias : Word) (dist : Nat) : Nat → List Word → Option (List Word)
  | 0, acc => some acc
  | k + 1, acc => do
    let w ← acc[dist - 1]?
    lzCopyAux bias dist k ((w + bias) :: acc)

def immShiftAmt (fl : Nat) : Nat :=
  (0x2030c000 >>> (fl &&& 28)) % 64

def regOffset (ord : Nat) : Word := BitVec.ofNat 64 (VM_DATA_BASE + OFF_T_REG + ord) <<< 3

def vmRegDecode (t : List Byte) (st : BitSt) : Option (Nat × BitSt) := do
  let (idx, st') ← huffDecMode true t st
  return ((regOffset idx).truncate 8 |>.toNat, st')

def vmDecodeAux (tTag tReg tImm tagInfo : List Byte) :
    Nat → Nat → BitSt → List Word → Option (List Word)
  | _, 0, st, acc => if st.pos = KG_BLOB_PAD then some acc.reverse else none
  | 0, _ + 1, _, _ => none
  | fuel + 1, rem + 1, st, acc => do
    let (tag, st1) ← huffDecMode true tTag st
    let opB ← tagInfo[2 * tag]?
    let flB ← tagInfo[2 * tag + 1]?
    let op := opB.toNat
    let fl := flB.toNat
    if fl &&& 128 != 0 then
      let db := fl &&& 15
      let ln := lzLen op tag
      if db == 0 ∨ ln == 0 ∨ ln > rem + 1 then none
      else do
        let (d0, st2) ← readBits db st1
        let dist := d0 + 1
        let acc' ← lzCopyAux (lzBias op fl) dist ln acc
        vmDecodeAux tTag tReg tImm tagInfo fuel (rem + 1 - ln) st2 acc'
    else
      let (rd8, st2) ← if fl &&& 32 != 0 then vmRegDecode tReg st1 else some (0, st1)
      let (rs1_8, st3) ←
        if fl &&& 32 != 0 && fl &&& 2 != 0 then some (rd8, st2)
        else if fl &&& 1 != 0 then vmRegDecode tReg st2
        else some (0, st2)
      let (rs2_8, st4) ← if fl &&& 64 != 0 then vmRegDecode tReg st3 else some (0, st3)
      let (immW, st8) ←
        if fl &&& 28 == 0 then some (0#64, st4)
        else do
          let (w0, st7) ← vmImmediate tImm st4
          some (w0 <<< immShiftAmt fl, st7)
      let u := packUop op rd8 rs1_8 rs2_8 immW
      vmDecodeAux tTag tReg tImm tagInfo fuel rem st8 (u :: acc)

def vmTTag : List Byte := (vmKgData.drop OFF_T_TAG).take MAX_HLEN
def vmTReg : List Byte := (vmKgData.drop OFF_T_REG).take MAX_HLEN
def vmTImm : List Byte := (vmKgData.drop OFF_T_IMM).take (OFF_TAG_INFO - OFF_T_IMM)
def vmTagInfo : List Byte := (List.range 57).flatMap fun i =>
  [vmKgData.getD (OFF_TAG_INFO + i) 0#8, vmKgData.getD (OFF_TAG_INFO + 57 + i) 0#8]

theorem tagColumnLength : vmTagInfo.length = 114 := by decide +kernel

theorem tagColumns : ∀ i : Fin 57,
    vmTagInfo[2 * i.val]? = vmKgData[OFF_TAG_INFO + i.val]? ∧
    vmTagInfo[2 * i.val + 1]? = vmKgData[OFF_TAG_INFO + 57 + i.val]? := by decide +kernel

def vmDecodeKg : Option (List Word) :=
  vmDecodeAux vmTTag vmTReg vmTImm vmTagInfo N_UOPS N_UOPS
    ⟨OFF_BS, vmKgData.drop OFF_BS, 0, 0⟩ []

private theorem kgDecodePart0 (fuel : Nat) :
    vmDecodeAux vmTTag vmTReg vmTImm vmTagInfo (fuel + 140) 1210 ⟨159, vmKgData.drop 159, 0, 0⟩ [] =
    vmDecodeAux vmTTag vmTReg vmTImm vmTagInfo fuel 1070 ⟨466, vmKgData.drop 466, 75, 7⟩ (s54KgUops64.take 140).reverse := by
  exact (Eq.refl _)

private theorem kgDecodePart1 (fuel : Nat) :
    vmDecodeAux vmTTag vmTReg vmTImm vmTagInfo (fuel + 140) 1070 ⟨466, vmKgData.drop 466, 75, 7⟩ (s54KgUops64.take 140).reverse =
    vmDecodeAux vmTTag vmTReg vmTImm vmTagInfo fuel 906 ⟨756, vmKgData.drop 756, 10, 4⟩ (s54KgUops64.take 304).reverse := by
  exact (Eq.refl _)

private theorem kgDecodePart2 (fuel : Nat) :
    vmDecodeAux vmTTag vmTReg vmTImm vmTagInfo (fuel + 140) 906 ⟨756, vmKgData.drop 756, 10, 4⟩ (s54KgUops64.take 304).reverse =
    vmDecodeAux vmTTag vmTReg vmTImm vmTagInfo fuel 745 ⟨1054, vmKgData.drop 1054, 1, 5⟩ (s54KgUops64.take 465).reverse := by
  exact (Eq.refl _)

private theorem kgDecodePart3 (fuel : Nat) :
    vmDecodeAux vmTTag vmTReg vmTImm vmTagInfo (fuel + 140) 745 ⟨1054, vmKgData.drop 1054, 1, 5⟩ (s54KgUops64.take 465).reverse =
    vmDecodeAux vmTTag vmTReg vmTImm vmTagInfo fuel 600 ⟨1390, vmKgData.drop 1390, 1, 2⟩ (s54KgUops64.take 610).reverse := by
  exact (Eq.refl _)

private theorem kgDecodePart4 (fuel : Nat) :
    vmDecodeAux vmTTag vmTReg vmTImm vmTagInfo (fuel + 140) 600 ⟨1390, vmKgData.drop 1390, 1, 2⟩ (s54KgUops64.take 610).reverse =
    vmDecodeAux vmTTag vmTReg vmTImm vmTagInfo fuel 450 ⟨1687, vmKgData.drop 1687, 1, 1⟩ (s54KgUops64.take 760).reverse := by
  exact (Eq.refl _)

private theorem kgDecodePart5 (fuel : Nat) :
    vmDecodeAux vmTTag vmTReg vmTImm vmTagInfo (fuel + 140) 450 ⟨1687, vmKgData.drop 1687, 1, 1⟩ (s54KgUops64.take 760).reverse =
    vmDecodeAux vmTTag vmTReg vmTImm vmTagInfo fuel 287 ⟨1999, vmKgData.drop 1999, 0, 1⟩ (s54KgUops64.take 923).reverse := by
  exact (Eq.refl _)

private theorem kgDecodePart6 (fuel : Nat) :
    vmDecodeAux vmTTag vmTReg vmTImm vmTagInfo (fuel + 140) 287 ⟨1999, vmKgData.drop 1999, 0, 1⟩ (s54KgUops64.take 923).reverse =
    vmDecodeAux vmTTag vmTReg vmTImm vmTagInfo fuel 131 ⟨2291, vmKgData.drop 2291, 0, 1⟩ (s54KgUops64.take 1079).reverse := by
  exact (Eq.refl _)

private theorem kgDecodeLast :
    vmDecodeAux vmTTag vmTReg vmTImm vmTagInfo 230 131 ⟨2291, vmKgData.drop 2291, 0, 1⟩ (s54KgUops64.take 1079).reverse = some s54KgUops64 := by decide +kernel

theorem vmDecodeKg_eq : vmDecodeKg = some s54KgUops64 :=
  (kgDecodePart0 1070).trans <|
  (kgDecodePart1 930).trans <|
  (kgDecodePart2 790).trans <|
  (kgDecodePart3 650).trans <|
  (kgDecodePart4 510).trans <|
  (kgDecodePart5 370).trans <|
  (kgDecodePart6 230).trans <|
  kgDecodeLast

/-! ### Micro-op decoding & kernel-checked equivalence to `kgOptCode` -/

def uopOp (u : BitVec 64) : Nat := (u.extractLsb' 0 8).toNat
def uopBase (u : BitVec 64) : Nat := uopOp u - uopOp u % 2
def uopUseImm (u : BitVec 64) : Bool := decide (uopOp u % 2 = 1)
def uopRd8 (u : BitVec 64) : Nat := (u.extractLsb' 8 8).toNat
def uopRs1_8 (u : BitVec 64) : Nat := (u.extractLsb' 16 8).toNat
def uopRs2_8 (u : BitVec 64) : Nat := (u.extractLsb' 24 8).toNat
def uopImm (u : BitVec 64) : Word := (u.extractLsb' 32 32).signExtend 64

def uopBinOp : Nat → Option BinOp
  | 28 => some .add | 44 => some .sub | 56 => some .sll | 68 => some .srl
  | 80 => some .or | 96 => some .and | 148 => some .sltu | 160 => some .mul
  | 116 => some .mulhu | 124 => some .divu | 132 => some .remu
  | _ => none

def uopLoadKind : Nat → Option LoadKind
  | 52 => some .d | 64 => some .wu | 76 => some .hu | _ => none

def uopStoreKind : Nat → Option StoreKind
  | 140 => some .d | 144 => some .w | _ => none

def uopCmpOp : Nat → Option CmpOp
  | 88 => some .geu | 92 => some .eq | 36 => some .ne | 40 => some .ltu | _ => none

def uopCommutative : BinOp → Bool
  | .add | .or | .and | .xor | .mul | .mulhu => true
  | _ => false

/-- JAL targets use the handler base as a common origin. -/
def guestPC (idx : Nat) : Word := BitVec.ofNat 64 (4096 + 4 * idx)
abbrev jumpOrigin : Word := 0x1740#64

/-- Canonical positions for guest registers, with adjacent slots for biased copies. -/

def vmSlot : Reg → Nat
  | .x0 => 0
  | .x1 => 15
  | .x2 => 29
  | .x3 => 30
  | .x4 => 7
  | .x5 => 8
  | .x6 => 9
  | .x7 => 10
  | .x8 => 22
  | .x9 => 25
  | .x10 => 16
  | .x11 => 17
  | .x12 => 18
  | .x13 => 23
  | .x14 => 19
  | .x15 => 20
  | .x16 => 21
  | .x17 => 31
  | .x18 => 5
  | .x19 => 2
  | .x20 => 4
  | .x21 => 27
  | .x22 => 6
  | .x23 => 1
  | .x24 => 24
  | .x25 => 26
  | .x26 => 3
  | .x27 => 28
  | .x28 => 11
  | .x29 => 12
  | .x30 => 13
  | .x31 => 14

def uopMatchesMicro (idx : Nat) (u : BitVec 64) (m : Micro) : Bool :=
  let base := uopBase u
  let useImm := uopUseImm u
  let rd8 := uopRd8 u
  let rs1_8 := uopRs1_8 u
  let rs2_8 := uopRs2_8 u
  let imm := uopImm u
  match m with
  | .alu rd op (.reg a) (.reg b) =>
    uopBinOp base == some op && !useImm && rd8 == 8 * vmSlot rd &&
      ((rs1_8 == 8 * vmSlot a && rs2_8 == 8 * vmSlot b) ||
        (uopCommutative op && rs1_8 == 8 * vmSlot b && rs2_8 == 8 * vmSlot a))
  | .alu rd op (.reg a) (.imm v) =>
    uopBinOp base == some op && useImm && rd8 == 8 * vmSlot rd &&
      rs1_8 == 8 * vmSlot a && rs2_8 == 0 && imm == v
  | .alu rd .add (.imm v) (.imm v0) =>
    v0 == 0#64 && base == 28 && useImm && rd8 == 8 * vmSlot rd &&
      rs1_8 == 0 && rs2_8 == 0 && imm == v
  | .load k rd rs off =>
    uopLoadKind base == some k && !useImm && rd8 == 8 * vmSlot rd &&
      rs1_8 == 8 * vmSlot rs && rs2_8 == 0 && imm == off
  | .store k rs1 rs2 off =>
    uopStoreKind base == some k && !useImm && rd8 == 0 &&
      rs1_8 == 8 * vmSlot rs1 && rs2_8 == 8 * vmSlot rs2 && imm == off
  | .branch op rs1 rs2 off =>
    uopCmpOp base == some op && !useImm && rd8 == 0 &&
      rs1_8 == 8 * vmSlot rs1 && rs2_8 == 8 * vmSlot rs2 && imm + 4#64 == off
  | .jal rd off =>
    base == 0 && !useImm && rd8 == 8 * vmSlot rd &&
      rs1_8 == 0 && rs2_8 == 0 && jumpOrigin + imm == guestPC idx + off
  | .jalr rd rs off =>
    rd == .x0 && base == 156 && !useImm && rd8 == 8 * vmSlot rd &&
      rs1_8 == 8 * vmSlot rs && rs2_8 == 0 && imm == off
  | _ => false

def uopOk (idx : Nat) (u : BitVec 64) (w : BitVec 32) : Bool :=
  match decodeInstruction w with
  | some (.base .ECALL) =>
    uopOp u == 104 && uopRd8 u == 0 && uopRs1_8 u == 8 * vmSlot .x10 && uopRs2_8 u == 8 * vmSlot .x11 && uopImm u == 0#64
  | some i =>
    match classify i with
    | some m => uopMatchesMicro idx u m
    | none => false
  | none => false

theorem kgUops_len : s54KgUops64.length = s54KgCode.length := by decide +kernel

private theorem kgAllSplit {α : Type} (xs : List α) (p : α → Bool) (n : Nat)
    (left : (xs.take n).all p = true) (right : (xs.drop n).all p = true) : xs.all p = true := by
  have h : (xs.take n ++ xs.drop n).all p = true := by rw [List.all_append, left, right]; rfl
  rwa [List.take_append_drop] at h

private def kgPairs := (List.zip (List.range s54KgCode.length) (List.zip s54KgUops64 s54KgCode))

private theorem kgValid0 : (kgPairs.take 250).all (fun p => uopOk p.1 p.2.1 p.2.2) = true := by decide +kernel
private theorem kgValid1 : ((kgPairs.drop 250).take 250).all (fun p => uopOk p.1 p.2.1 p.2.2) = true := by decide +kernel
private theorem kgValid2 : (((kgPairs.drop 250).drop 250).take 250).all (fun p => uopOk p.1 p.2.1 p.2.2) = true := by decide +kernel
private theorem kgValid3 : ((((kgPairs.drop 250).drop 250).drop 250).take 250).all (fun p => uopOk p.1 p.2.1 p.2.2) = true := by decide +kernel
private theorem kgValid4 : ((((kgPairs.drop 250).drop 250).drop 250).drop 250).all (fun p => uopOk p.1 p.2.1 p.2.2) = true := by decide +kernel

theorem kgUops_ok : (List.zip (List.range s54KgCode.length) (List.zip s54KgUops64 s54KgCode)).all (fun p => uopOk p.1 p.2.1 p.2.2) = true :=
  kgAllSplit kgPairs _ 250 kgValid0 <|
    kgAllSplit _ _ 250 kgValid1 <|
      kgAllSplit _ _ 250 kgValid2 <|
        kgAllSplit _ _ 250 kgValid3 kgValid4

theorem kgUops_ok_get (idx : Nat) (h : idx < s54KgCode.length) :
    uopOk idx (s54KgUops64[idx]'(by rw [kgUops_len]; exact h)) (s54KgCode[idx]'h) = true := by
  have hall := List.all_eq_true.mp kgUops_ok
  have hmem : (idx, s54KgUops64[idx]'(by rw [kgUops_len]; exact h), s54KgCode[idx]'h) ∈
      List.zip (List.range s54KgCode.length) (List.zip s54KgUops64 s54KgCode) := by
    rw [List.mem_iff_getElem]
    refine ⟨idx, by simp [kgUops_len, h], by simp⟩
  exact hall _ hmem

end ShrincsGolfCandidate.S2769.Machine.S54Kg
end -- S54KgVmSpec
end

/-! ## Formerly module `ShrincsGolfCandidate.Match.Machine.S54KgVmExec` -/
section
set_option Elab.async false

section -- VmExec
/-!
# RV64IM Bytecode VM v2.4 Execution Verification (`VmExec.lean`)

Verifies `emuKeygenImage`'s 150-word VM interpreter loop (`PV 90 .. PV 149`):
- 7-bit direct handler word offsets (no JTAB table or `x19` register);
- `emu_ordinary_step`: any cold guest instruction in `s54KgImage` is simulated
  in `≤ 30` host steps and `≤ 30` host cycles;
- `emu_ecall_pre`, `emu_hash_post`, `emu_hash_input_eq`: cold guest `ECALL` (`HASH`/`HALT`).
-/

namespace ShrincsGolfCandidate.S2769.Machine.S54Kg

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2769.Machine.S54KgVmSafe
open ShrincsGolfCandidate.S2795.Machine.Base

set_option maxRecDepth 8000
set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false

/-! ### VM memory layout & `HostMatches s54KgUops64` invariant -/

private theorem uopCommutative_sound {op : BinOp} (h : uopCommutative op = true)
    (a b : Word) : op.eval a b = op.eval b a := by
  cases op <;> simp [uopCommutative] at h
  · exact BitVec.add_comm a b
  · exact BitVec.and_comm a b
  · exact BitVec.or_comm a b
  · exact BitVec.xor_comm a b
  · exact BitVec.mul_comm a b
  · apply BitVec.eq_of_toNat_eq
    change (rv64_mulhu a b).toNat = (rv64_mulhu b a).toNat
    simp only [ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers.rv64_mulhu_toNat,
      Nat.mul_comm a.toNat b.toNat]

abbrev VM_UOPS : Word := 0xf80000#64
abbrev VM_REGS : Word := 0xf825d0#64

/-- Guest / VM-host correspondence invariant at `PC_VM_FETCH`. -/
structure HostMatches (uops : List (BitVec 64))
    (h g : MachineState) : Prop where
  pcH   : h.pc = PC_VM_FETCH
  s0H   : h.getReg .x8 = 0xf7e000#64
  s1H   : h.getReg .x9 = VM_REGS
  s2H   : h.getReg .x18 = g.pc
  s4H   : h.getReg .x21 = PC_DECODE_LINK
  uopsH : ∀ (idx : Nat) (hi : idx < uops.length),
    h.getMem (VM_UOPS + BitVec.ofNat 64 (8 * idx)) = uops[idx]'hi
  regsH : ∀ r : Reg, h.getMem (VM_REGS + BitVec.ofNat 64 (8 * vmSlot r)) = g.getReg r
  memH  : ∀ a : Word, SafeWord a → h.getMem a = g.getMem a

private theorem safeWord_alignToDword {a : Word} (h : SafeWord a) : SafeWord (alignToDword a) := by
  have hal := alignToDword_toNat a
  rcases h with hlt | hge
  · left; omega
  · right; unfold VM_HI at *; omega

private theorem alignToDword_idemp (a : Word) : alignToDword (alignToDword a) = alignToDword a := by
  apply BitVec.eq_of_toNat_eq
  rw [alignToDword_toNat, alignToDword_toNat]; omega

theorem setMem_getMem_ne (s : MachineState) {a b : Word} (v : Word) (hne : b ≠ a) :
    (s.setMem a v).getMem b = s.getMem b := by
  simp [MachineState.setMem, MachineState.getMem, hne]

private theorem setMem_getMem_self (s : MachineState) (a v : Word) : (s.setMem a v).getMem a = v := by
  simp [MachineState.setMem, MachineState.getMem]

private theorem vmSlot_lt (r : Reg) : vmSlot r < 32 := by
  cases r <;> decide

private theorem getReg_x0_eq_zero (s : MachineState) : s.getReg .x0 = 0#64 := rfl

theorem HostMatches.getByte_eq {uops h g} (hm : HostMatches uops h g)
    {a : Word} (ha : SafeWord a) : h.getByte a = g.getByte a := by
  unfold MachineState.getByte
  rw [hm.memH (alignToDword a) (safeWord_alignToDword ha)]

theorem HostMatches.read_eq {uops h g} (hm : HostMatches uops h g)
    (lk : LoadKind) {a : Word} (ha : SafeWord a) : lk.read h a = lk.read g a := by
  cases lk <;> simp only [LoadKind.read, MachineState.getWord32, MachineState.getHalfword,
    MachineState.getByte]
  · exact hm.memH a ha
  · rw [hm.memH (alignToDword a) (safeWord_alignToDword ha)]
  · rw [hm.memH (alignToDword a) (safeWord_alignToDword ha)]
  · rw [hm.memH (alignToDword a) (safeWord_alignToDword ha)]
  · rw [hm.memH (alignToDword a) (safeWord_alignToDword ha)]
  · rw [hm.memH (alignToDword a) (safeWord_alignToDword ha)]
  · rw [hm.memH (alignToDword a) (safeWord_alignToDword ha)]

theorem HostMatches.readBuffer_eq {uops h g} (hm : HostMatches uops h g)
    {base len : Nat} (hs : base + len ≤ VM_LO ∨ (VM_HI ≤ base ∧ base + len < 2 ^ 64)) :
    readBuffer h base len = readBuffer g base len := by
  unfold readBuffer
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  have hi' : i < len := Finset.mem_range.mp hi
  have hlt : base + i < 2 ^ 64 := by
    rcases hs with h1 | ⟨_, h2⟩ <;> (simp only [VM_LO, VM_HI] at *; omega)
  have hsa : SafeWord (BitVec.ofNat 64 (base + i)) := by
    unfold SafeWord
    rw [bv_ofNat_toNat_of_lt hlt]
    rcases hs with h1 | ⟨h1, _⟩ <;> (simp only [VM_LO, VM_HI] at *; omega)
  rw [hm.getByte_eq hsa]

/-! ### Code slice & `shrincs_block` witnesses -/

theorem codeAt_vmKg : CodeAt emuKeygenImage 0x1000#64 vmKgCode :=
  ⟨by decide, by decide, by decide, List.prefix_rfl⟩

theorem vmBlk {cfg : Config} {k len fuel : Nat} {r : Result}
    (hrun : symRun cfg ((vmKgCode.drop k).take len) (PV k) fuel = some r)
    (h : k + len ≤ 150)
    (s : MachineState) (hpc : s.pc = PV k) (ho : r.obligs s) :
    Steps emuKeygenImage s r.steps r.cycles (r.toState s) :=
  symRun_sound hrun (CodeAt.sub codeAt_vmKg k len h) s hpc ho

theorem vm_fetch_word (k : Nat) (w : BitVec 32) (hw : vmKgCode[k]? = some w)
    (s : MachineState) (hpc : s.pc = PV k) :
    fetch emuKeygenImage s = decodeInstruction w :=
  CodeAt.fetch_at codeAt_vmKg k w hw s hpc

private theorem Steps.of_micro {image : Image} {s t : MachineState} {i : Instruction} {m : Micro}
    (hf : fetch image s = some i) (hc : classify i = some m) (he : m.exec s = some t) :
    Steps image s 1 (instructionCycles i) t :=
  Steps.step hf ((classify_sound hc s).trans he) (Steps.refl t)

shrincs_block b_fetch_head := symRun {} ((vmKgCode.drop 90).take 12) (PV 90) 20
shrincs_block b_fetch_rs2  := symRun {} ((vmKgCode.drop 102).take 2)  (PV 102) 10
shrincs_block b_vm_disp    := symRun {} ((vmKgCode.drop 104).take 4)  (PV 104) 10
shrincs_block b_h_jal      := symRun {} ((vmKgCode.drop 108).take 3)  (PV 108) 10
shrincs_block b_br_taken   := symRun {} ((vmKgCode.drop 110).take 2)  (PV 110) 10
shrincs_block b_wb_chk     := symRun {} ((vmKgCode.drop 111).take 1)  (PV 111) 10
shrincs_block b_wb_st      := symRun {} ((vmKgCode.drop 112).take 3)  (PV 112) 10
shrincs_block b_h_jalr     := symRun {} ((vmKgCode.drop 147).take 3)  (PV 147) 10
shrincs_block b_h_ecall_ld := symRun {} ((vmKgCode.drop 134).take 2)  (PV 134) 10

private theorem setReg_x10_setPC_getReg_eq (s : MachineState) (v p : Word) :
    ((s.setReg .x10 v).setPC p).getReg .x10 = v := by
  rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)]

private theorem setReg_x10_setPC_getReg_ne (s : MachineState) (v p : Word) {r : Reg} (hr : r ≠ .x10) :
    ((s.setReg .x10 v).setPC p).getReg r = s.getReg r := by
  cases r <;> first | exact absurd rfl hr | rfl

private theorem setReg_setPC_getMem (s : MachineState) (r : Reg) (v p a : Word) :
    ((s.setReg r v).setPC p).getMem a = s.getMem a := by
  cases r <;> rfl

/-! ### Pointer arithmetic & disjointness lemmas -/

private theorem extractByte_eq_extractLsb (u : BitVec 64) (bo : Nat) :
    extractByte u bo = u.extractLsb' (8 * bo) 8 := by
  unfold extractByte
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
  congr 1; omega

private theorem extractWord32_eq_extractLsb (u : BitVec 64) (wo : Nat) :
    extractWord32 u wo = u.extractLsb' (32 * wo) 32 := by
  unfold extractWord32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
  congr 1; omega

private theorem uop_ptr_eq (gpc : Word) (hge : 0x1000 ≤ gpc.toNat) (hal : gpc.toNat % 4 = 0)
    (_hlt : (gpc.toNat - 0x1000) / 4 < 1210) :
    0xf7e000#64 + (gpc <<< ((1#64 : Word).toNat % 64)) =
      VM_UOPS + BitVec.ofNat 64 (8 * ((gpc.toNat - 0x1000) / 4)) := by
  have hsh : ((1#64 : Word).toNat % 64) = 1 := by decide
  rw [hsh]
  apply BitVec.eq_of_toNat_eq
  simp only [VM_UOPS, BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
  omega

theorem uop_ptr_valid (idx : Nat) (hi : idx < 1210) :
    accessValid (VM_UOPS + BitVec.ofNat 64 (8 * idx)) 1 = true ∧
    accessValid (VM_UOPS + BitVec.ofNat 64 (8 * idx) + 1#64) 1 = true ∧
    accessValid (VM_UOPS + BitVec.ofNat 64 (8 * idx) + 2#64) 1 = true ∧
    accessValid (VM_UOPS + BitVec.ofNat 64 (8 * idx) + 3#64) 1 = true ∧
    accessValid (VM_UOPS + BitVec.ofNat 64 (8 * idx) + 4#64) 4 = true ∧
    (VM_UOPS + BitVec.ofNat 64 (8 * idx)).toNat % 8 = 0 := by
  have hto : (VM_UOPS + BitVec.ofNat 64 (8 * idx)).toNat = 0xf80000 + 8 * idx := by
    simp only [VM_UOPS, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  refine ⟨?_, ?_, ?_, ?_, ?_, by omega⟩
  · exact accessValid_of_nat _ 1 (by simp only [MEMORY_BYTES]; omega) (by omega)
  · apply accessValid_of_nat _ 1 _ (by omega)
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hto, MEMORY_BYTES]; omega
  · apply accessValid_of_nat _ 1 _ (by omega)
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hto, MEMORY_BYTES]; omega
  · apply accessValid_of_nat _ 1 _ (by omega)
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hto, MEMORY_BYTES]; omega
  · apply accessValid_of_nat _ 4
    · simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hto, MEMORY_BYTES]; omega
    · simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hto]; omega

theorem reg_ptr_valid (r : Reg) :
    accessValid (VM_REGS + BitVec.ofNat 64 (8 * vmSlot r)) 8 = true := by
  have hr : vmSlot r < 32 := vmSlot_lt r
  apply accessValid_of_nat _ 8
    (by simp only [VM_REGS, BitVec.toNat_add, BitVec.toNat_ofNat, MEMORY_BYTES]; omega)
    (by simp only [VM_REGS, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)

theorem reg_ptr_align (r : Reg) :
    alignToDword (VM_REGS + BitVec.ofNat 64 (8 * vmSlot r)) =
      VM_REGS + BitVec.ofNat 64 (8 * vmSlot r) := by
  have hr : vmSlot r < 32 := vmSlot_lt r
  apply BitVec.eq_of_toNat_eq
  rw [alignToDword_toNat]
  simp only [VM_REGS, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem uop_ptr_align (idx : Nat) (_hi : idx < 1210) :
    alignToDword (VM_UOPS + BitVec.ofNat 64 (8 * idx)) =
      VM_UOPS + BitVec.ofNat 64 (8 * idx) := by
  apply BitVec.eq_of_toNat_eq
  rw [alignToDword_toNat]
  simp only [VM_UOPS, BitVec.toNat_add, BitVec.toNat_ofNat]; omega

theorem uop_align_ne_reg (idx : Nat) (hi : idx < 1210) (r : Reg) :
    VM_UOPS + BitVec.ofNat 64 (8 * idx) ≠ VM_REGS + BitVec.ofNat 64 (8 * vmSlot r) := by
  have hr : vmSlot r < 32 := vmSlot_lt r
  intro h
  have ht := congrArg BitVec.toNat h
  simp only [VM_UOPS, VM_REGS, BitVec.toNat_add, BitVec.toNat_ofNat] at ht
  omega

theorem reg_align_ne_safe (a : Word) (ha : SafeWord a) (r : Reg) :
    a ≠ VM_REGS + BitVec.ofNat 64 (8 * vmSlot r) := by
  have hr : vmSlot r < 32 := vmSlot_lt r
  intro h; rw [h] at ha
  rcases ha with hlo | hhi
  · simp only [VM_REGS, VM_LO, BitVec.toNat_add, BitVec.toNat_ofNat] at hlo; omega
  · simp only [VM_REGS, VM_HI, BitVec.toNat_add, BitVec.toNat_ofNat] at hhi; omega

theorem safe_align_ne_uop (a : Word) (ha : SafeWord a) (idx : Nat) (hi : idx < 1210) :
    VM_UOPS + BitVec.ofNat 64 (8 * idx) ≠ alignToDword a := by
  intro h
  have hs := safeWord_alignToDword ha; rw [← h] at hs
  rcases hs with h1 | h1
  · simp only [VM_UOPS, VM_LO, BitVec.toNat_add, BitVec.toNat_ofNat] at h1; omega
  · simp only [VM_UOPS, VM_HI, BitVec.toNat_add, BitVec.toNat_ofNat] at h1; omega

private theorem vmSlot_inj {a b : Reg} (h : vmSlot a = vmSlot b) : a = b := by
  let inv : Nat → Reg := fun n => ([.x0, .x23, .x19, .x26, .x20, .x18, .x22, .x4, .x5, .x6, .x7, .x28, .x29, .x30, .x31, .x1, .x10, .x11, .x12, .x14, .x15, .x16, .x8, .x13, .x24, .x9, .x25, .x21, .x27, .x2, .x3, .x17] : List Reg).getD n .x0
  have left : ∀ r : Reg, inv (vmSlot r) = r := by intro r; cases r <;> rfl
  exact (left a).symm.trans ((congrArg inv h).trans (left b))

theorem reg_align_ne_reg {r r' : Reg} (hne : r' ≠ r) :
    VM_REGS + BitVec.ofNat 64 (8 * vmSlot r') ≠ VM_REGS + BitVec.ofNat 64 (8 * vmSlot r) := by
  intro h
  have ht := congrArg BitVec.toNat h
  have hr1 : vmSlot r' < 32 := vmSlot_lt r'
  have hr2 : vmSlot r < 32 := vmSlot_lt r
  simp only [VM_REGS, BitVec.toNat_add, BitVec.toNat_ofNat] at ht
  apply hne
  have heq : vmSlot r' = vmSlot r := by omega
  exact vmSlot_inj heq

private theorem byte_and_1_ne_zero (n : Nat) (hn : n < 256) :
    ((BitVec.ofNat 64 n &&& 1#64) != 0#64) = decide (n % 2 = 1) := by
  have : n < 256 := hn
  interval_cases n <;> decide

private theorem pc_add_op_and_not1 (n : Nat) (hn : n < 256) :
    ((PC_HANDLERS_BASE + BitVec.ofNat 64 n) &&& 0xfffffffffffffffe#64) =
      ((PC_HANDLERS_BASE + BitVec.ofNat 64 (n - n % 2)) &&& ~~~1#64) := by
  have : n < 256 := hn
  interval_cases n <;> decide

private theorem zext_extractByte_eq (u : BitVec 64) (bo : Nat) :
    (extractByte u bo).zeroExtend 64 = BitVec.ofNat 64 (u.extractLsb' (8 * bo) 8).toNat := by
  rw [extractByte_eq_extractLsb]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]

/-! ### Fetch-Decode-Dispatch (`PV 90 .. PV 107` -> handler) -/

theorem step_fetch_disp {h g : MachineState} {idx : Nat} {u : Word} {rd rs1 rs2 : Reg}
    (hm : HostMatches s54KgUops64 h g)
    (hpc_idx : 0x1000 ≤ g.pc.toNat ∧ g.pc.toNat % 4 = 0 ∧ (g.pc.toNat - 0x1000) / 4 = idx)
    (hidx : idx < s54KgCode.length)
    (hu_at : u = s54KgUops64[idx]'(by rw [kgUops_len]; exact hidx))
    (hrd : uopRd8 u = 8 * vmSlot rd)
    (hrs1 : uopRs1_8 u = 8 * vmSlot rs1)
    (hrs2 : uopRs2_8 u = 8 * vmSlot rs2) :
    ∃ hd k, k ≤ 18 ∧ Steps emuKeygenImage h k k hd ∧
      hd.pc = ((PC_HANDLERS_BASE + BitVec.ofNat 64 (uopBase u)) &&& ~~~1#64) ∧
      hd.getReg .x8  = 0xf7e000#64 ∧
      hd.getReg .x9  = VM_REGS ∧
      hd.getReg .x18 = g.pc + 4#64 ∧
      hd.getReg .x21 = PC_DECODE_LINK ∧
      hd.getReg .x7  = g.getReg rs1 + uopImm u ∧
      hd.getReg .x10 = g.getReg rs1 ∧
      hd.getReg .x11 = (if uopUseImm u then uopImm u else g.getReg rs2) ∧
      hd.getReg .x28 = BitVec.ofNat 64 (8 * vmSlot rd) ∧
      hd.getReg .x31 = uopImm u ∧
      (∀ a, hd.getMem a = h.getMem a) := by
  have hptr : 0xf7e000#64 + (g.pc <<< ((1#64 : Word).toNat % 64)) =
      VM_UOPS + BitVec.ofNat 64 (8 * idx) := by
    rw [← hpc_idx.2.2]
    exact uop_ptr_eq g.pc hpc_idx.1 hpc_idx.2.1 (by have hlen : s54KgCode.length = 1210 := (by decide +kernel); omega)
  have huop_mem : h.getMem (VM_UOPS + BitVec.ofNat 64 (8 * idx)) = u := by
    rw [hu_at]; exact hm.uopsH idx (by rw [kgUops_len]; exact hidx)
  have hv_uop := uop_ptr_valid idx (by have hlen : s54KgCode.length = 1210 := (by decide +kernel); omega)
  have hv_rs1 := reg_ptr_valid rs1
  have hv_rs2 := reg_ptr_valid rs2
  have h_b0 : (extractByte u 0).zeroExtend 64 = BitVec.ofNat 64 (uopOp u) :=
    zext_extractByte_eq u 0
  have h_b1 : (extractByte u 1).zeroExtend 64 = BitVec.ofNat 64 (8 * vmSlot rd) := by
    rw [zext_extractByte_eq u 1]; exact congrArg (BitVec.ofNat 64) hrd
  have h_b2 : (extractByte u 2).zeroExtend 64 = BitVec.ofNat 64 (8 * vmSlot rs1) := by
    rw [zext_extractByte_eq u 2]; exact congrArg (BitVec.ofNat 64) hrs1
  have h_b3 : (extractByte u 3).zeroExtend 64 = BitVec.ofNat 64 (8 * vmSlot rs2) := by
    rw [zext_extractByte_eq u 3]; exact congrArg (BitVec.ofNat 64) hrs2
  have h_w1 : (extractWord32 u 1).signExtend 64 = uopImm u := by
    rw [extractWord32_eq_extractLsb u 1]; rfl
  have hobl1 : b_fetch_head.res.obligs h := by
    simp only [Result.obligs, b_fetch_head.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
      BinOp.eval, UnOp.eval, LoadKind.fromWord, hm.s0H, hm.s1H, hm.s2H, hptr, huop_mem,
      h_b2, BitVec.add_zero]
    exact ⟨hv_rs1, hv_uop.2.2.2.2.1, hv_uop.2.2.2.1, hv_uop.2.2.1, hv_uop.2.1, hv_uop.2.2.2.2.2, hv_uop.1⟩
  have st1 := vmBlk b_fetch_head (by decide) h hm.pcH hobl1
  set h1 := b_fetch_head.res.toState h
  have h1_s0 : h1.getReg .x8  = 0xf7e000#64 := hm.s0H
  have h1_s1 : h1.getReg .x9  = VM_REGS := hm.s1H
  have h1_s2 : h1.getReg .x18 = g.pc := hm.s2H
  have h1_s4 : h1.getReg .x21 = PC_DECODE_LINK := hm.s4H
  have h1_mem : ∀ a, h1.getMem a = h.getMem a := fun _ => rfl
  have h1_t1 : h1.getReg .x6 = BitVec.ofNat 64 (uopOp u) := by
    change (extractByte (h.getMem (h.getReg .x8 + (h.getReg .x18 <<< ((1#64 : Word).toNat % 64)))) 0).zeroExtend 64 = _
    rw [hm.s0H, hm.s2H, hptr, huop_mem, h_b0]
  have h1_t3 : h1.getReg .x28 = BitVec.ofNat 64 (8 * vmSlot rd) := by
    change (extractByte (h.getMem (h.getReg .x8 + (h.getReg .x18 <<< ((1#64 : Word).toNat % 64)))) 1).zeroExtend 64 = _
    rw [hm.s0H, hm.s2H, hptr, huop_mem, h_b1]
  have h1_t5 : h1.getReg .x30 = BitVec.ofNat 64 (8 * vmSlot rs2) := by
    change (extractByte (h.getMem (h.getReg .x8 + (h.getReg .x18 <<< ((1#64 : Word).toNat % 64)))) 3).zeroExtend 64 = _
    rw [hm.s0H, hm.s2H, hptr, huop_mem, h_b3]
  have h1_t6 : h1.getReg .x31 = uopImm u := by
    change (extractWord32 (h.getMem (h.getReg .x8 + (h.getReg .x18 <<< ((1#64 : Word).toNat % 64)))) 1).signExtend 64 = _
    rw [hm.s0H, hm.s2H, hptr, huop_mem, h_w1]
  have h1_a0 : h1.getReg .x10 = g.getReg rs1 := by
    change h.getMem (h.getReg .x9 + (extractByte (h.getMem (h.getReg .x8 + (h.getReg .x18 <<< ((1#64 : Word).toNat % 64)))) 2).zeroExtend 64) = _
    rw [hm.s0H, hm.s1H, hm.s2H, hptr, huop_mem, h_b2, hm.regsH rs1]
  have h1_a1 : h1.getReg .x11 = uopImm u := h1_t6
  have h1_pc_eq : h1.pc = if uopUseImm u then PV 104 else PV 102 := by
    simp only [h1, Result.toState_pc, b_fetch_head.res, E.eval, BinOp.eval, CmpOp.eval,
      UnOp.eval, LoadKind.fromWord, Addr.eval, hm.s0H, hm.s2H, hptr, huop_mem, h_b0]
    rw [byte_and_1_ne_zero (uopOp u) (u.extractLsb' 0 8).isLt]
    unfold uopUseImm; split <;> decide
  have hreach_disp :
      ∃ h2 k2, k2 ≤ 14 ∧ Steps emuKeygenImage h k2 k2 h2 ∧
      h2.pc = PV 104 ∧
      h2.getReg .x8  = 0xf7e000#64 ∧
      h2.getReg .x9  = VM_REGS ∧
      h2.getReg .x18 = g.pc ∧
      h2.getReg .x21 = PC_DECODE_LINK ∧
      h2.getReg .x6  = BitVec.ofNat 64 (uopOp u) ∧
      h2.getReg .x10 = g.getReg rs1 ∧
      h2.getReg .x11 = (if uopUseImm u then uopImm u else g.getReg rs2) ∧
      h2.getReg .x28 = BitVec.ofNat 64 (8 * vmSlot rd) ∧
      h2.getReg .x31 = uopImm u ∧
      (∀ a, h2.getMem a = h.getMem a) := by
    cases himm : uopUseImm u
    · rw [himm] at h1_pc_eq
      have hobl2 : b_fetch_rs2.res.obligs h1 := by
        simp only [Result.obligs, b_fetch_rs2.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
          BinOp.eval, h1_s1, h1_t5, BitVec.add_zero]
        exact hv_rs2
      have st2 := vmBlk b_fetch_rs2 (by decide) h1 h1_pc_eq hobl2
      refine ⟨b_fetch_rs2.res.toState h1, 14, le_rfl, st1.trans st2, rfl,
        h1_s0, h1_s1, h1_s2, h1_s4, h1_t1, h1_a0, ?_, h1_t3, h1_t6, fun _ => rfl⟩
      change h1.getMem (h1.getReg .x9 + h1.getReg .x30) = g.getReg rs2
      rw [h1_s1, h1_t5, h1_mem, hm.regsH rs2]
    · rw [himm] at h1_pc_eq
      exact ⟨h1, 12, by decide, st1, h1_pc_eq,
        h1_s0, h1_s1, h1_s2, h1_s4, h1_t1, h1_a0, h1_a1, h1_t3, h1_t6, h1_mem⟩
  obtain ⟨h2, k2, hk2, st12, h2_pc, h2_s0, h2_s1, h2_s2, h2_s4,
          h2_t1, h2_a0, h2_a1, h2_t3, h2_t6, h2_mem⟩ := hreach_disp
  have st3 := vmBlk b_vm_disp (by decide) h2 h2_pc trivial
  set h3 := b_vm_disp.res.toState h2
  have h3_pc : h3.pc = ((PC_HANDLERS_BASE + BitVec.ofNat 64 (uopBase u)) &&& ~~~1#64) := by
    change (h2.getReg .x21 + h2.getReg .x6 + 208#64) &&& 0xfffffffffffffffe#64 = _
    rw [h2_s4, h2_t1, add_right_comm PC_DECODE_LINK _ (208#64 : Word),
      show PC_DECODE_LINK + 208#64 = PC_HANDLERS_BASE from rfl]
    exact pc_add_op_and_not1 (uopOp u) (u.extractLsb' 0 8).isLt
  have h3_t2 : h3.getReg .x7 = g.getReg rs1 + uopImm u := by
    change h2.getReg .x10 + h2.getReg .x31 = _
    exact congrArg₂ (· + ·) h2_a0 h2_t6
  refine ⟨h3, k2 + 4, by omega,
    Steps.of_eq (st12.trans st3)
      (by dsimp only [b_vm_disp.res])
      (by dsimp only [b_vm_disp.res]),
    h3_pc, h2_s0, h2_s1, ?_, h2_s4, h3_t2, h2_a0, h2_a1, h2_t3, h2_t6, fun a => h2_mem a⟩
  change h2.getReg .x18 + 4#64 = g.pc + 4#64; rw [h2_s2]

/-! ### Writeback (`PC_VM_WB`) & Branch-Taken (`PC_VM_BR_TAKEN`) -/

theorem step_vm_wb {h h0 g : MachineState} {rd : Reg} {val newpc : Word}
    (hm0 : HostMatches s54KgUops64 h0 g)
    (hpc : h.pc = PC_VM_WB)
    (hs0 : h.getReg .x8 = 0xf7e000#64)
    (hs1 : h.getReg .x9 = VM_REGS)
    (hs2 : h.getReg .x18 = newpc)
    (hs4 : h.getReg .x21 = PC_DECODE_LINK)
    (ha0 : h.getReg .x10 = val)
    (ht3 : h.getReg .x28 = BitVec.ofNat 64 (8 * vmSlot rd))
    (hmem : ∀ a, h.getMem a = h0.getMem a) :
    ∃ h' k, k ≤ 4 ∧ Steps emuKeygenImage h k k h' ∧
      HostMatches s54KgUops64 h' ((g.setReg rd val).setPC newpc) := by
  have st1 := vmBlk b_wb_chk (by decide) h hpc trivial
  set h1 := b_wb_chk.res.toState h
  have h1_mem : ∀ a, h1.getMem a = h0.getMem a := hmem
  by_cases hrd0 : rd = .x0
  · subst hrd0
    have h1_pc : h1.pc = PC_VM_FETCH := by
      simp only [h1, Result.toState_pc, b_wb_chk.res, E.eval, CmpOp.eval, ht3]; decide
    refine ⟨h1, 1, by decide, st1, ?_⟩
    exact {
      pcH := h1_pc, s0H := hs0, s1H := hs1, s2H := hs2, s4H := hs4
      uopsH := fun idx hi => (h1_mem _).trans (hm0.uopsH idx hi)
      regsH := fun r => by
        rw [h1_mem, hm0.regsH r, MachineState.getReg_setPC]
        simp [MachineState.setReg]
      memH := fun a ha => (h1_mem a).trans (hm0.memH a ha) }
  · have hne0 : BitVec.ofNat 64 (8 * vmSlot rd) ≠ 0#64 := by
      have hrlt : vmSlot rd < 32 := vmSlot_lt rd
      have hrpos : vmSlot rd ≠ 0 := by intro h0; apply hrd0; cases rd <;> simp_all [vmSlot]
      intro h; have ht := congrArg BitVec.toNat h; simp at ht; omega
    have h1_pc : h1.pc = PV 112 := by
      simp only [h1, Result.toState_pc, b_wb_chk.res, E.eval, CmpOp.eval, ht3,
        beq_iff_eq, hne0, ↓reduceIte]; decide
    have h1_s1 : h1.getReg .x9 = VM_REGS := hs1
    have h1_t3 : h1.getReg .x28 = BitVec.ofNat 64 (8 * vmSlot rd) := ht3
    have h1_a0 : h1.getReg .x10 = val := ha0
    have hobl2 : b_wb_st.res.obligs h1 := by
      simp only [Result.obligs, b_wb_st.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
        BinOp.eval, h1_s1, h1_t3, BitVec.add_zero]
      exact reg_ptr_valid rd
    have st2 := vmBlk b_wb_st (by decide) h1 h1_pc hobl2
    set h2 := b_wb_st.res.toState h1
    have h2_mem : ∀ a, h2.getMem a =
        if a = VM_REGS + BitVec.ofNat 64 (8 * vmSlot rd) then val else h0.getMem a := by
      intro a
      simp only [h2, Result.toState_getMem, b_wb_st.res, memEval, Addr.eval, E.eval,
        BinOp.eval, h1_s1, h1_t3, h1_a0, BitVec.add_zero, h1_mem]
    refine ⟨h2, 4, le_rfl,
      Steps.of_eq (st1.trans st2) (by dsimp only [b_wb_chk.res, b_wb_st.res])
        (by dsimp only [b_wb_chk.res, b_wb_st.res]), ?_⟩
    exact {
      pcH := rfl, s0H := hs0, s1H := hs1, s2H := hs2, s4H := hs4
      uopsH := fun idx hi => by
        have hi1210 : idx < 1210 := by have hlen : s54KgUops64.length = 1210 := (by decide +kernel); omega
        rw [h2_mem, if_neg (uop_align_ne_reg idx hi1210 rd)]; exact hm0.uopsH idx hi
      regsH := fun r => by
        rw [h2_mem, MachineState.getReg_setPC]
        by_cases hr : r = rd
        · subst hr; rw [if_pos rfl, MachineState.getReg_setReg_eq hrd0]
        · rw [if_neg (reg_align_ne_reg hr), hm0.regsH r, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hr)]
      memH := fun a ha => by
        rw [h2_mem, if_neg (reg_align_ne_safe a ha rd), setReg_setPC_getMem]
        exact hm0.memH a ha }

theorem step_vm_br_taken {h h0 g : MachineState} {imm : Word}
    (hm0 : HostMatches s54KgUops64 h0 g)
    (hpc : h.pc = PC_VM_BR_TAKEN)
    (hs0 : h.getReg .x8 = 0xf7e000#64)
    (hs1 : h.getReg .x9 = VM_REGS)
    (hs2 : h.getReg .x18 = g.pc + 4#64)
    (hs4 : h.getReg .x21 = PC_DECODE_LINK)
    (ht3 : h.getReg .x28 = 0#64)
    (ht6 : h.getReg .x31 = imm)
    (hmem : ∀ a, h.getMem a = h0.getMem a) :
    ∃ h', Steps emuKeygenImage h 2 2 h' ∧
      HostMatches s54KgUops64 h' (g.setPC (g.pc + (imm + 4#64))) := by
  have st := vmBlk b_br_taken (by decide) h hpc trivial
  set h1 := b_br_taken.res.toState h
  have h1_mem : ∀ a, h1.getMem a = h0.getMem a := hmem
  have h1_pc : h1.pc = PC_VM_FETCH := by
    simp only [h1, Result.toState_pc, b_br_taken.res, E.eval, CmpOp.eval, ht3]; decide
  refine ⟨h1, st, ?_⟩
  exact {
    pcH := h1_pc, s0H := hs0, s1H := hs1
    s2H := by
      change h.getReg .x18 + h.getReg .x31 = g.pc + (imm + 4#64)
      rw [hs2, ht6]; bv_omega
    s4H := hs4
    uopsH := fun idx hi => (h1_mem _).trans (hm0.uopsH idx hi)
    regsH := fun r => (h1_mem _).trans (hm0.regsH r)
    memH := fun a ha => (h1_mem a).trans (hm0.memH a ha) }

/-! ### Handler dispatchers with shared load, ALU, store and branch paths -/

private theorem step_j_at {k : Nat} {w : BitVec 32} {tgt : Word} {off : BitVec 21} {h : MachineState}
    (hw : vmKgCode[k]? = some w) (hd : decodeInstruction w = some (.base (.JAL .x0 off)))
    (hpc : h.pc = PV k) (htgt : PV k + signExtend21 off = tgt) :
    Steps emuKeygenImage h 1 1 (h.setPC tgt) := by
  have hf : fetch emuKeygenImage h = some (.base (.JAL .x0 off)) := (vm_fetch_word k w hw h hpc).trans hd
  have hm : (Micro.jal .x0 (signExtend21 off)).exec h = some (h.setPC tgt) := by
    simp only [Micro.exec, hpc, htgt]; rfl
  exact Steps.of_micro hf rfl hm

def aluHandlerOk (k : Nat) (op : BinOp) (cyc : Nat) : Bool :=
  match vmKgCode[k]?, vmKgCode[k + 1]? with
  | some wa, some wj =>
    match decodeInstruction wa, decodeInstruction wj with
    | some ia, some (.base (.JAL .x0 off)) =>
      match classify ia with
      | some (.alu .x10 op' (.reg .x10) (.reg .x11)) =>
        op' == op && instructionCycles ia == cyc &&
          PV (k + 1) + signExtend21 off == PC_VM_WB
      | _ => false
    | _, _ => false
  | _, _ => false

theorem step_alu_op {k cyc : Nat} {op : BinOp} {h : MachineState}
    (hok : aluHandlerOk k op cyc = true) (hpc : h.pc = PV k) :
    Steps emuKeygenImage h 2 (cyc + 1)
      ((h.setReg .x10 (op.eval (h.getReg .x10) (h.getReg .x11))).setPC PC_VM_WB) := by
  unfold aluHandlerOk at hok
  split at hok; case h_2 => cases hok
  rename_i wa wj hwa hwj
  split at hok; case h_2 => cases hok
  rename_i ia off hda hdj
  split at hok; case h_2 => cases hok
  rename_i op' hcl
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨rfl, hcyc⟩, htgt⟩ := hok
  have hf1 : fetch emuKeygenImage h = some ia := by rw [vm_fetch_word k wa hwa h hpc, hda]
  have st1 := Steps.of_micro hf1 hcl (show (Micro.alu .x10 op' (.reg .x10) (.reg .x11)).exec h = _ from rfl)
  rw [hcyc] at st1
  set h1 := (h.setReg .x10 (op'.eval (h.getReg .x10) (h.getReg .x11))).setPC (h.pc + 4#64)
  have h1_pc : h1.pc = PV (k + 1) := by
    change h.pc + 4#64 = PV (k + 1); rw [hpc]; apply BitVec.eq_of_toNat_eq
    simp only [PV, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  exact st1.trans (step_j_at hwj hdj h1_pc htgt)

/-- Load dispatch fetches the second operand from guest x0. -/
private theorem kg_load_rhs_zero {h g : MachineState} {u : Word}
    (hnu : uopUseImm u = false)
    (ha : h.getReg .x11 = (if uopUseImm u then uopImm u else g.getReg .x0)) :
    h.getReg .x11 = 0#64 := by
  simpa only [hnu, Bool.false_eq_true, ↓reduceIte, getReg_x0_eq_zero] using ha

/-- Each load falls through a one-cycle ALU operation and its jump to writeback. -/
private def kgLoadTail : LoadKind → BinOp
  | .d => .sll
  | .wu => .srl
  | _ => .or

private theorem kgLoadTail_zero (lk : LoadKind) (v : Word) :
    (kgLoadTail lk).eval v 0#64 = v := by
  cases lk with
  | d => exact BitVec.shiftLeft_zero v
  | wu => exact BitVec.ushiftRight_zero v
  | _ => exact BitVec.or_zero (x := v)

/-- The ALU writes the value that the load has just installed. -/
private theorem kg_load_double_write (s : MachineState) (v : Word) :
    (s.setReg .x10 v).setReg .x10 v = s.setReg .x10 v := by
  cases s
  simp [MachineState.setReg] <;> funext i <;> split <;> simp_all

private theorem kg_load_tail_state (lk : LoadKind) (s : MachineState) (v p : Word)
    (hz : s.getReg .x11 = 0#64) :
    let t := (s.setReg .x10 v).setPC p
    (t.setReg .x10 ((kgLoadTail lk).eval (t.getReg .x10) (t.getReg .x11))).setPC PC_VM_WB =
      (s.setReg .x10 v).setPC PC_VM_WB := by
  dsimp only
  rw [setReg_x10_setPC_getReg_eq, setReg_x10_setPC_getReg_ne _ _ _ (r := .x11) (by decide),
    hz, kgLoadTail_zero]
  change ((s.setReg .x10 v).setReg .x10 v).setPC PC_VM_WB = _
  exact congrArg (fun t : MachineState => t.setPC PC_VM_WB) (kg_load_double_write s v)

def loadHandlerOk (k : Nat) (lk : LoadKind) : Bool :=
  match vmKgCode[k]? with
  | some wl =>
    match decodeInstruction wl with
    | some il =>
      match classify il with
      | some (.load lk' .x10 .x7 0#64) =>
        lk' == lk && instructionCycles il == 1 && aluHandlerOk (k + 1) (kgLoadTail lk') 1
      | _ => false
    | none => false
  | none => false

theorem step_load_op {k : Nat} {lk : LoadKind} {h : MachineState}
    (hok : loadHandlerOk k lk = true) (hpc : h.pc = PV k)
    (hv : accessValid (h.getReg .x7) lk.width = true) (hz : h.getReg .x11 = 0#64) :
    Steps emuKeygenImage h 3 3
      ((h.setReg .x10 (lk.read h (h.getReg .x7))).setPC PC_VM_WB) := by
  unfold loadHandlerOk at hok
  split at hok; case h_2 => cases hok
  rename_i wl hwl
  split at hok; case h_2 => cases hok
  rename_i il hdl
  split at hok; case h_2 => cases hok
  rename_i lk' hcl
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨hkind, hcyc⟩, htail⟩ := hok
  subst lk
  have hf1 : fetch emuKeygenImage h = some il := (vm_fetch_word k wl hwl h hpc).trans hdl
  have hm1 : (Micro.load lk' .x10 .x7 0#64).exec h =
      some ((h.setReg .x10 (lk'.read h (h.getReg .x7 + 0#64))).setPC (h.pc + 4#64)) := by
    simp only [Micro.exec, BitVec.add_zero, hv, ↓reduceIte]; rfl
  have st1 := Steps.of_micro hf1 hcl hm1
  rw [hcyc] at st1
  set h1 := (h.setReg .x10 (lk'.read h (h.getReg .x7 + 0#64))).setPC (h.pc + 4#64)
  have h1_pc : h1.pc = PV (k + 1) := by
    change h.pc + 4#64 = PV (k + 1); rw [hpc]; apply BitVec.eq_of_toNat_eq
    simp only [PV, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have st2 := step_alu_op htail h1_pc
  have hresult : (h1.setReg .x10 ((kgLoadTail lk').eval (h1.getReg .x10) (h1.getReg .x11))).setPC PC_VM_WB =
      (h.setReg .x10 (lk'.read h (h.getReg .x7))).setPC PC_VM_WB := by
    simpa only [h1, BitVec.add_zero] using
      kg_load_tail_state lk' h (lk'.read h (h.getReg .x7)) (h.pc + 4#64) hz
  rw [hresult] at st2
  exact st1.trans st2

def storeHandlerOk (k : Nat) (sk : StoreKind) : Bool :=
  match vmKgCode[k]?, vmKgCode[k + 1]? with
  | some w, some wj =>
    match decodeInstruction w, decodeInstruction wj with
    | some i, some (.base (.JAL .x0 off)) =>
      match classify i with
      | some (.store sk' .x7 .x11 0#64) =>
        sk' == sk && instructionCycles i == 1 &&
          PV (k + 1) + signExtend21 off == PC_VM_FETCH
      | _ => false
    | _, _ => false
  | _, _ => false

theorem step_store_op {k : Nat} {sk : StoreKind} {h : MachineState}
    (hok : storeHandlerOk k sk = true) (hpc : h.pc = PV k)
    (hv : accessValid (h.getReg .x7) sk.width = true) :
    ∃ h', Steps emuKeygenImage h 2 2 h' ∧
      h'.pc = PC_VM_FETCH ∧
      (∀ r : Reg, h'.getReg r = h.getReg r) ∧
      (∀ a : Word, h'.getMem a = (sk.write h (h.getReg .x7) (h.getReg .x11)).getMem a) := by
  unfold storeHandlerOk at hok
  split at hok; case h_2 => cases hok
  rename_i w wj hk0 hk1
  split at hok; case h_2 => cases hok
  rename_i i off hdec hdecj
  split at hok; case h_2 => cases hok
  rename_i sk' hcl
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨rfl, hcyc⟩, hpcj⟩ := hok
  have hf1 : fetch emuKeygenImage h = some i := (vm_fetch_word k w hk0 h hpc).trans hdec
  have hm1 : (Micro.store sk' .x7 .x11 0#64).exec h =
      some ((sk'.write h (h.getReg .x7) (h.getReg .x11)).setPC (h.pc + 4#64)) := by
    simp only [Micro.exec, BitVec.add_zero, hv, ↓reduceIte]; rfl
  have st1 := Steps.of_eq (Steps.of_micro hf1 hcl hm1) rfl hcyc
  set h1 := (sk'.write h (h.getReg .x7) (h.getReg .x11)).setPC (h.pc + 4#64)
  have h1_pc : h1.pc = PV (k + 1) := by
    change h.pc + 4#64 = PV (k + 1); rw [hpc]; apply BitVec.eq_of_toNat_eq
    simp only [PV, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have st2 := step_j_at hk1 hdecj h1_pc hpcj
  have hreg_sw : ∀ (s : MachineState) (a v : Word) (r : Reg), (sk'.write s a v).getReg r = s.getReg r := by
    intro s a v r; cases sk' <;> simp [StoreKind.write, MachineState.setWord32, MachineState.setHalfword, MachineState.setByte, MachineState.setMem, MachineState.getReg]
  exact ⟨h1.setPC PC_VM_FETCH, st1.trans st2, rfl, fun r => hreg_sw h _ _ r, fun _ => rfl⟩

theorem alu_dispatch_ok :
    ∀ b < 164, ∀ op, uopBinOp b = some op →
      ((PC_HANDLERS_BASE + BitVec.ofNat 64 b) &&& ~~~1#64) = PV (108 + b / 4) ∧
      ∃ cyc ≤ 5, aluHandlerOk (108 + b / 4) op cyc = true := by
  intro b hb op hop
  have hb_cases : b = 28 ∨ b = 44 ∨ b = 56 ∨ b = 68 ∨ b = 80 ∨ b = 96 ∨ b = 148 ∨
      b = 160 ∨ b = 116 ∨ b = 124 ∨ b = 132 := by
    unfold uopBinOp at hop; split at hop <;> simp_all
  rcases hb_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [uopBinOp, Option.some.injEq] at hop <;> subst hop <;> refine ⟨by decide, ?_⟩
  · exact ⟨1, by decide, by decide⟩
  · exact ⟨1, by decide, by decide⟩
  · exact ⟨1, by decide, by decide⟩
  · exact ⟨1, by decide, by decide⟩
  · exact ⟨1, by decide, by decide⟩
  · exact ⟨1, by decide, by decide⟩
  · exact ⟨1, by decide, by decide⟩
  · exact ⟨4, by decide, by decide⟩
  · exact ⟨4, by decide, by decide⟩
  · exact ⟨4, by decide, by decide⟩
  · exact ⟨4, by decide, by decide⟩

theorem load_dispatch_ok :
    ∀ b, 52 ≤ b → b < 80 → ∀ lk, uopLoadKind b = some lk →
      ((PC_HANDLERS_BASE + BitVec.ofNat 64 b) &&& ~~~1#64) = PV (108 + b / 4) ∧
      loadHandlerOk (108 + b / 4) lk = true := by
  intro b hlo hhi lk hlk
  have hb_cases : b = 52 ∨ b = 64 ∨ b = 76 := by
    unfold uopLoadKind at hlk; split at hlk <;> simp_all
  rcases hb_cases with rfl | rfl | rfl <;>
    simp only [uopLoadKind, Option.some.injEq] at hlk <;> subst hlk <;> decide

private theorem kg_merge_d (v : Word) :
    StoreKind.merge .w v 0 v = v := by
  unfold StoreKind.merge replaceWord32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  interval_cases i <;> simp [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft,
    BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_ofNat]

set_option maxHeartbeats 4000000 in
private theorem kg_merge_w (old v : Word) (b : Nat) (hb : b = 0 ∨ b = 4) :
    StoreKind.merge .b (StoreKind.merge .w old b v) b v = StoreKind.merge .w old b v := by
  unfold StoreKind.merge replaceWord32 replaceByte
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rcases hb with rfl | rfl <;> interval_cases i <;> simp [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft,
    BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_ofNat]
private theorem kg_d_then_w (s : MachineState) (a v : Word) (hv : accessValid a StoreKind.d.width = true) :
    accessValid a StoreKind.w.width = true ∧
    ∀ x, (StoreKind.w.write (StoreKind.d.write s a v) a v).getMem x = (StoreKind.d.write s a v).getMem x := by
  change accessValid a 8 = true at hv
  unfold accessValid rangeValid at hv; simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
  have ha : alignToDword a = a := by
    apply BitVec.eq_of_toNat_eq; rw [alignToDword_toNat]; omega
  have hb : byteOffset a = 0 := by rw [byteOffset_eq]; omega
  constructor
  · change accessValid a 4 = true
    unfold accessValid rangeValid; simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
  intro x
  rw [StoreKind.write_sub _ _ _ _ (by decide), ha, hb]
  change ((s.setMem a v).setMem a _).getMem x = (s.setMem a v).getMem x
  rw [show StoreKind.d.write s a v = s.setMem a v from rfl, setMem_getMem_self, kg_merge_d]
  by_cases hx : x = a
  · subst hx; simp only [setMem_getMem_self]
  · exact setMem_getMem_ne _ _ hx

private theorem kg_w_then_b (s : MachineState) (a v : Word) (hv : accessValid a StoreKind.w.width = true) :
    accessValid a StoreKind.b.width = true ∧
    ∀ x, (StoreKind.b.write (StoreKind.w.write s a v) a v).getMem x = (StoreKind.w.write s a v).getMem x := by
  change accessValid a 4 = true at hv
  unfold accessValid rangeValid at hv; simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
  have hb : byteOffset a = 0 ∨ byteOffset a = 4 := by rw [byteOffset_eq]; omega
  constructor
  · change accessValid a 1 = true
    unfold accessValid rangeValid; simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
  intro x
  rw [StoreKind.write_sub _ _ _ _ (by decide), StoreKind.write_sub _ _ _ _ (by decide)]
  rw [setMem_getMem_self, kg_merge_w _ _ _ hb]
  by_cases hx : x = alignToDword a
  · subst hx; simp only [setMem_getMem_self]
  · exact setMem_getMem_ne _ _ hx

def KgStoreRun (k : Nat) (sk : StoreKind) (cycles : Nat) : Prop :=
  ∀ (h : MachineState), h.pc = PV k → accessValid (h.getReg .x7) sk.width = true →
    h.getReg .x28 = 0#64 →
    ∃ h', Steps emuKeygenImage h cycles cycles h' ∧
      h'.pc = PC_VM_FETCH ∧
      (∀ r : Reg, r ≠ .x10 → h'.getReg r = h.getReg r) ∧
      (∀ a : Word, h'.getMem a = (sk.write h (h.getReg .x7) (h.getReg .x11)).getMem a)

def kgHasStore (k : Nat) (sk : StoreKind) : Bool :=
  match vmKgCode[k]? with
  | some w =>
    match decodeInstruction w with
    | some i =>
      match classify i with
      | some (.store sk' .x7 .x11 0#64) => sk' == sk && instructionCycles i == 1
      | _ => false
    | none => false
  | none => false

private theorem kg_prepend_store {k cyc : Nat} {sk sk' : StoreKind}
    (hok : kgHasStore k sk = true) (next : KgStoreRun (k + 1) sk' cyc)
    (collapse : ∀ s a v, accessValid a sk.width = true →
      accessValid a sk'.width = true ∧ ∀ x, (sk'.write (sk.write s a v) a v).getMem x = (sk.write s a v).getMem x) :
    KgStoreRun k sk (1 + cyc) := by
  intro h hpc hv ht3
  unfold kgHasStore at hok
  split at hok; case h_2 => cases hok
  rename_i w hw
  split at hok; case h_2 => cases hok
  rename_i i hdec
  split at hok; case h_2 => cases hok
  rename_i sk0 hcl
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨rfl, hcyc⟩ := hok
  have hf1 : fetch emuKeygenImage h = some i := (vm_fetch_word k w hw h hpc).trans hdec
  have hm1 : (Micro.store sk0 .x7 .x11 0#64).exec h =
      some ((sk0.write h (h.getReg .x7) (h.getReg .x11)).setPC (h.pc + 4#64)) := by
    simp only [Micro.exec, BitVec.add_zero, hv, ↓reduceIte]; rfl
  have st1 := Steps.of_eq (Steps.of_micro hf1 hcl hm1) rfl hcyc
  set h1 := (sk0.write h (h.getReg .x7) (h.getReg .x11)).setPC (h.pc + 4#64)
  have h1_pc : h1.pc = PV (k + 1) := by
    change h.pc + 4#64 = PV (k + 1); rw [hpc]; apply BitVec.eq_of_toNat_eq
    simp only [PV, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hreg : ∀ r, h1.getReg r = h.getReg r := by
    intro r; unfold h1; cases sk0 <;> rfl
  obtain ⟨hv', collapse'⟩ := collapse h (h.getReg .x7) (h.getReg .x11) hv
  obtain ⟨h2, st2, h2pc, h2reg, h2mem⟩ := next h1 h1_pc (by rw [hreg]; exact hv') ((hreg _).trans ht3)
  refine ⟨h2, st1.trans st2, h2pc, fun r hr => (h2reg r hr).trans (hreg r), ?_⟩
  intro a
  rw [h2mem, hreg, hreg]
  exact Eq.trans (by unfold h1; cases sk' <;> rfl) (collapse' a)

private theorem kg_plain_store {k : Nat} {sk : StoreKind} (hok : storeHandlerOk k sk = true) :
    KgStoreRun k sk 2 := fun _ hpc hv _ => by
  obtain ⟨h', st, hp, hr, hm⟩ := step_store_op hok hpc hv
  exact ⟨h', st, hp, fun r _ => hr r, hm⟩

/-- A store that falls into an ALU handler: the handler overwrites `x10` and jumps to the writeback
test, which returns to fetch because the destination byte in `x28` is zero. -/
private theorem kg_wb_store {k : Nat} {sk : StoreKind} {op : BinOp}
    (hok : kgHasStore k sk = true) (halu : aluHandlerOk (k + 1) op 1 = true) :
    KgStoreRun k sk 4 := by
  intro h hpc hv ht3
  unfold kgHasStore at hok
  split at hok; case h_2 => cases hok
  rename_i w hw
  split at hok; case h_2 => cases hok
  rename_i i hdec
  split at hok; case h_2 => cases hok
  rename_i sk0 hcl
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨rfl, hcyc⟩ := hok
  have hf1 : fetch emuKeygenImage h = some i := (vm_fetch_word k w hw h hpc).trans hdec
  have hm1 : (Micro.store sk0 .x7 .x11 0#64).exec h =
      some ((sk0.write h (h.getReg .x7) (h.getReg .x11)).setPC (h.pc + 4#64)) := by
    simp only [Micro.exec, BitVec.add_zero, hv, ↓reduceIte]; rfl
  have st1 := Steps.of_eq (Steps.of_micro hf1 hcl hm1) rfl hcyc
  set h1 := (sk0.write h (h.getReg .x7) (h.getReg .x11)).setPC (h.pc + 4#64)
  have h1_pc : h1.pc = PV (k + 1) := by
    change h.pc + 4#64 = PV (k + 1); rw [hpc]; apply BitVec.eq_of_toNat_eq
    simp only [PV, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hreg : ∀ r, h1.getReg r = h.getReg r := by
    intro r; unfold h1; cases sk0 <;> rfl
  have hmem1 : ∀ a, h1.getMem a = (sk0.write h (h.getReg .x7) (h.getReg .x11)).getMem a := fun _ => rfl
  have st2 := step_alu_op halu h1_pc
  set h2 := (h1.setReg .x10 (op.eval (h1.getReg .x10) (h1.getReg .x11))).setPC PC_VM_WB
  have h2_t3 : h2.getReg .x28 = 0#64 :=
    (setReg_x10_setPC_getReg_ne _ _ _ (by decide)).trans ((hreg _).trans ht3)
  have st3 := vmBlk b_wb_chk (by decide) h2 rfl trivial
  set h3 := b_wb_chk.res.toState h2
  have h3_pc : h3.pc = PC_VM_FETCH := by
    simp only [h3, Result.toState_pc, b_wb_chk.res, E.eval, CmpOp.eval, h2_t3]; decide
  have h3_reg : ∀ r, h3.getReg r = h2.getReg r := by
    intro r; cases r <;> rfl
  have h3_mem : ∀ a, h3.getMem a = h2.getMem a := fun _ => rfl
  refine ⟨h3, Steps.of_eq ((st1.trans st2).trans st3) (by dsimp only [b_wb_chk.res])
      (by dsimp only [b_wb_chk.res]), h3_pc, fun r hr => ?_, fun a => ?_⟩
  · exact (h3_reg r).trans ((setReg_x10_setPC_getReg_ne _ _ _ hr).trans (hreg r))
  · exact (h3_mem a).trans ((setReg_setPC_getMem _ _ _ _ _).trans (hmem1 a))

theorem store_dispatch_ok :
    ∀ b, 140 ≤ b → b < 148 → ∀ sk : StoreKind, uopStoreKind b = some sk →
      ((PC_HANDLERS_BASE + BitVec.ofNat 64 b) &&& ~~~1#64) = PV (108 + b / 4) ∧
      ∃ cyc ≤ 5, KgStoreRun (108 + b / 4) sk cyc := by
  intro b h1 h2 sk hsk
  interval_cases b <;> simp only [uopStoreKind, Option.some.injEq, reduceCtorEq] at hsk <;> subst hsk
  · exact ⟨by decide, 5, by decide, kg_prepend_store (by decide)
      (kg_wb_store (op := .sltu) (by decide) (by decide)) kg_d_then_w⟩
  · exact ⟨by decide, 4, by decide, kg_wb_store (op := .sltu) (by decide) (by decide)⟩

private def firstTest (k : Nat) (op : CmpOp) : Bool :=
  match vmKgCode[k]? with
  | some wb =>
    match decodeInstruction wb with
    | some ib =>
      match classify ib with
      | some (.branch op' .x10 .x11 off) =>
        op' == op && instructionCycles ib == 1 && PV k + off == PC_VM_BR_TAKEN
      | _ => false
    | _ => false
  | _ => false

/-- Misses fall through one ALU handler. The zero destination discards the result. -/
def BranchRun (k : Nat) (op : CmpOp) : Prop :=
  ∀ h : MachineState, h.pc = PV k →
    ∃ n v, n ≤ 4 ∧ Steps emuKeygenImage h n n
      (if op.eval (h.getReg .x10) (h.getReg .x11) then h.setPC PC_VM_BR_TAKEN
       else (h.setReg .x10 v).setPC PC_VM_WB)

private theorem branchFirst {k : Nat} {op : CmpOp} (first : firstTest k op = true)
    (miss : ∀ h : MachineState, h.pc = PV (k+1) → op.eval (h.getReg .x10) (h.getReg .x11) ≠ true →
      ∃ n v, n ≤ 3 ∧ Steps emuKeygenImage h n n ((h.setReg .x10 v).setPC PC_VM_WB)) :
    BranchRun k op := fun h hpc => by
  unfold firstTest at first
  split at first; case h_2 => cases first
  rename_i wb hwb
  split at first; case h_2 => cases first
  rename_i ib hdb
  split at first; case h_2 => cases first
  rename_i op' off hcb
  simp only [Bool.and_eq_true, beq_iff_eq] at first
  obtain ⟨⟨rfl, hcyc⟩, htgt⟩ := first
  have hfb : fetch emuKeygenImage h = some ib := by rw [vm_fetch_word k wb hwb h hpc, hdb]
  by_cases hcond : op'.eval (h.getReg .x10) (h.getReg .x11) = true
  · refine ⟨1, 0, by decide, ?_⟩
    rw [if_pos hcond]
    have hmb : (Micro.branch op' .x10 .x11 off).exec h = some (h.setPC PC_VM_BR_TAKEN) := by
      simp only [Micro.exec, hcond, ↓reduceIte, hpc, htgt]
    have st1 := Steps.of_micro hfb hcb hmb; rw [hcyc] at st1; exact st1
  · simp only [if_neg hcond]
    have hmb : (Micro.branch op' .x10 .x11 off).exec h = some (h.setPC (h.pc + 4#64)) := by
      simp only [Micro.exec, if_neg hcond]; rfl
    have st1 := Steps.of_micro hfb hcb hmb; rw [hcyc] at st1
    have h1_pc : (h.setPC (h.pc + 4#64)).pc = PV (k + 1) := by
      change h.pc + 4#64 = PV (k + 1); rw [hpc]; apply BitVec.eq_of_toNat_eq
      simp only [PV, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    obtain ⟨n,v,hn,st⟩ := miss _ h1_pc hcond
    exact ⟨1+n,v,by omega,st1.trans st⟩

private theorem branchAlu {k : Nat} {op : CmpOp} {a : BinOp} (first : firstTest k op = true)
    (last : aluHandlerOk (k+1) a 1 = true) : BranchRun k op := by
  apply branchFirst first
  intro h hp _
  exact ⟨2,_,by decide,step_alu_op last hp⟩

private theorem branchPair {k : Nat} {op next : CmpOp} {a : BinOp} (first : firstTest k op = true)
    (second : firstTest (k+1) next = true) (last : aluHandlerOk (k+2) a 1 = true)
    (miss : ∀ a b : Word, op.eval a b ≠ true → next.eval a b ≠ true) : BranchRun k op := by
  apply branchFirst first
  intro h hpc hcond
  have hn := miss _ _ hcond
  unfold firstTest at second
  split at second; case h_2 => cases second
  rename_i wb hwb
  split at second; case h_2 => cases second
  rename_i ib hdb
  split at second; case h_2 => cases second
  rename_i op' off hcb
  simp only [Bool.and_eq_true, beq_iff_eq] at second
  obtain ⟨⟨rfl, hcyc⟩, _⟩ := second
  have hfb : fetch emuKeygenImage h = some ib := by rw [vm_fetch_word (k+1) wb hwb h hpc, hdb]
  have hmb : (Micro.branch op' .x10 .x11 off).exec h = some (h.setPC (h.pc + 4#64)) := by
    simp only [Micro.exec, if_neg hn]; rfl
  have st1 := Steps.of_micro hfb hcb hmb
  rw [hcyc] at st1
  have h1_pc : (h.setPC (h.pc + 4#64)).pc = PV (k + 2) := by
    change h.pc + 4#64 = PV (k + 2); rw [hpc]; apply BitVec.eq_of_toNat_eq
    simp only [PV, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  exact ⟨3,_,by decide,st1.trans (step_alu_op last h1_pc)⟩

theorem branch_dispatch_ok :
    ∀ b, 36 ≤ b → b < 96 → ∀ op, uopCmpOp b = some op →
      ((PC_HANDLERS_BASE + BitVec.ofNat 64 b) &&& ~~~1#64) = PV (108 + b / 4) ∧
      BranchRun (108 + b / 4) op := by
  intro b hlo hhi op hop
  have hb_cases : b = 88 ∨ b = 92 ∨ b = 36 ∨ b = 40 := by
    unfold uopCmpOp at hop; split at hop <;> simp_all
  rcases hb_cases with rfl | rfl | rfl | rfl <;>
    simp only [uopCmpOp, Option.some.injEq] at hop <;> subst hop <;> refine ⟨by decide, ?_⟩
  · apply branchPair (next := .eq) (a := .and) (by decide) (by decide) (by decide)
    intro a b h he; simp [CmpOp.eval] at he; subst b; simp [CmpOp.eval, BitVec.ult] at h
  · exact branchAlu (a := .and) (by decide) (by decide)
  · apply branchPair (next := .ltu) (a := .sub) (by decide) (by decide) (by decide)
    intro a b h; simp [CmpOp.eval] at h; subst b; simp [CmpOp.eval, BitVec.ult]
  · exact branchAlu (a := .sub) (by decide) (by decide)

theorem emu_ordinary_step {h g g' : MachineState} {i : Instruction}
    (hm : HostMatches s54KgUops64 h g)
    (hf : fetch s54KgImage g = some i)
    (hs : ordinaryStep g i = some g')
    (hsafe : SafeInstr g i) :
    ∃ h' k c, k ≤ 30 ∧ c ≤ 30 ∧ Steps emuKeygenImage h k c h' ∧
      HostMatches s54KgUops64 h' g' := by
  unfold fetch at hf
  by_cases hgpc : 0x1000 ≤ g.pc.toNat ∧ g.pc.toNat % 4 = 0
  case neg => simp [hgpc] at hf
  simp only [hgpc, and_self, ↓reduceIte] at hf
  set idx := (g.pc.toNat - 0x1000) / 4
  cases hget : s54KgImage.code[idx]? with
  | none => rw [hget] at hf; cases hf
  | some w =>
    rw [hget] at hf
    have hidx : idx < s54KgCode.length := (List.getElem?_eq_some_iff.mp hget).1
    have hw_eq : s54KgCode[idx]'hidx = w := (List.getElem?_eq_some_iff.mp hget).2
    have hok := kgUops_ok_get idx hidx
    rw [hw_eq] at hok
    set u := s54KgUops64[idx]'(by rw [kgUops_len]; exact hidx)
    have hu_at : u = s54KgUops64[idx]'(by rw [kgUops_len]; exact hidx) := rfl
    have hne_ecall : i ≠ .base .ECALL := ordinaryStep_ne_ecall hs
    dsimp only at hf
    unfold uopOk at hok
    rw [hf] at hok
    cases hcl : classify i with
    | none =>
      cases i with
      | base j =>
        cases j <;> first | exact absurd rfl hne_ecall | (simp [hcl] at hok)
      | word _ _ _ _ => simp [hcl] at hok
      | sraiw _ _ _ => simp [hcl] at hok
    | some m =>
      have hm_match : uopMatchesMicro idx u m = true := by
        cases i with
        | base j =>
          cases j <;> first | exact absurd rfl hne_ecall | (simpa [hcl] using hok)
        | word _ _ _ _ => simpa [hcl] using hok
        | sraiw _ _ _ => simpa [hcl] using hok
      have hm_exec : m.exec g = some g' := (classify_sound hcl g).symm.trans hs
      cases m with
      | alu rd op a b =>
        simp only [Micro.exec, Option.some.injEq] at hm_exec; subst hm_exec
        cases a <;> cases b <;> simp [uopMatchesMicro] at hm_match
        case reg.reg rs1 rs2 =>
          obtain ⟨⟨⟨hbop, hnu⟩, hrd⟩, hpair⟩ := hm_match
          obtain ⟨a, b, hrs1, hrs2, hval⟩ :
              ∃ a b : Reg, uopRs1_8 u = 8 * vmSlot a ∧ uopRs2_8 u = 8 * vmSlot b ∧
                op.eval (g.getReg a) (g.getReg b) = op.eval (g.getReg rs1) (g.getReg rs2) := by
            rcases hpair with ⟨h1, h2⟩ | ⟨⟨hc, h1⟩, h2⟩
            · exact ⟨rs1, rs2, h1, h2, rfl⟩
            · exact ⟨rs2, rs1, h1, h2, uopCommutative_sound hc _ _⟩
          have hb24 : uopBase u < 164 := by
            unfold uopBinOp at hbop; split at hbop <;> simp_all
          obtain ⟨hd, kd, hkd, std, hd_pc, hd_s0, hd_s1, hd_s2, hd_s4,
                  _, hd_a0, hd_a1, hd_t3, _, hd_mem⟩ :=
            step_fetch_disp hm ⟨hgpc.1, hgpc.2, rfl⟩ hidx hu_at hrd hrs1 hrs2
          rw [hnu] at hd_a1; simp only [Bool.false_eq_true, ↓reduceIte] at hd_a1
          obtain ⟨hpc_alu, cyc, hcyc, halu⟩ := alu_dispatch_ok (uopBase u) hb24 op hbop
          rw [hpc_alu] at hd_pc
          have sta := step_alu_op halu hd_pc; rw [hd_a0, hd_a1, hval] at sta
          set ha := (hd.setReg .x10 (op.eval (g.getReg rs1) (g.getReg rs2))).setPC PC_VM_WB
          obtain ⟨hf', kw, hkw, stw, hmf⟩ :=
            step_vm_wb (h := ha) hm rfl
              ((setReg_x10_setPC_getReg_ne _ _ _ (by decide)).trans hd_s0)
              ((setReg_x10_setPC_getReg_ne _ _ _ (by decide)).trans hd_s1)
              ((setReg_x10_setPC_getReg_ne _ _ _ (by decide)).trans hd_s2)
              ((setReg_x10_setPC_getReg_ne _ _ _ (by decide)).trans hd_s4)
              (setReg_x10_setPC_getReg_eq _ _ _)
              ((setReg_x10_setPC_getReg_ne _ _ _ (by decide)).trans hd_t3) hd_mem
          exact ⟨hf', kd + 2 + kw, kd + (cyc + 1) + kw, by omega, by omega, (std.trans sta).trans stw, hmf⟩
        case reg.imm rs1 v =>
          obtain ⟨⟨⟨⟨⟨hbop, hu⟩, hrd⟩, hrs1⟩, hrs2⟩, himm⟩ := hm_match
          have hb24 : uopBase u < 164 := by
            unfold uopBinOp at hbop; split at hbop <;> simp_all
          obtain ⟨hd, kd, hkd, std, hd_pc, hd_s0, hd_s1, hd_s2, hd_s4,
                  _, hd_a0, hd_a1, hd_t3, _, hd_mem⟩ :=
            step_fetch_disp (rs2 := .x0) hm ⟨hgpc.1, hgpc.2, rfl⟩ hidx hu_at hrd hrs1 hrs2
          rw [hu, himm] at hd_a1; simp only [↓reduceIte] at hd_a1
          obtain ⟨hpc_alu, cyc, hcyc, halu⟩ := alu_dispatch_ok (uopBase u) hb24 op hbop
          rw [hpc_alu] at hd_pc
          have sta := step_alu_op halu hd_pc; rw [hd_a0, hd_a1] at sta
          set ha := (hd.setReg .x10 (op.eval (g.getReg rs1) v)).setPC PC_VM_WB
          obtain ⟨hf', kw, hkw, stw, hmf⟩ :=
            step_vm_wb (h := ha) hm rfl
              ((setReg_x10_setPC_getReg_ne _ _ _ (by decide)).trans hd_s0)
              ((setReg_x10_setPC_getReg_ne _ _ _ (by decide)).trans hd_s1)
              ((setReg_x10_setPC_getReg_ne _ _ _ (by decide)).trans hd_s2)
              ((setReg_x10_setPC_getReg_ne _ _ _ (by decide)).trans hd_s4)
              (setReg_x10_setPC_getReg_eq _ _ _)
              ((setReg_x10_setPC_getReg_ne _ _ _ (by decide)).trans hd_t3) hd_mem
          exact ⟨hf', kd + 2 + kw, kd + (cyc + 1) + kw, by omega, by omega, (std.trans sta).trans stw, hmf⟩
        case imm.imm v v0 =>
          cases op <;> simp at hm_match
          obtain ⟨⟨⟨⟨⟨⟨hv0, hb0⟩, hu⟩, hrd⟩, hrs1⟩, hrs2⟩, himm⟩ := hm_match
          subst hv0
          obtain ⟨hd, kd, hkd, std, hd_pc, hd_s0, hd_s1, hd_s2, hd_s4,
                  _, hd_a0, hd_a1, hd_t3, _, hd_mem⟩ :=
            step_fetch_disp (rs1 := .x0) (rs2 := .x0) hm ⟨hgpc.1, hgpc.2, rfl⟩ hidx hu_at hrd hrs1 hrs2
          rw [hu, himm] at hd_a1; simp only [↓reduceIte] at hd_a1
          rw [getReg_x0_eq_zero] at hd_a0
          rw [hb0] at hd_pc
          have hd_pc' : hd.pc = PV 115 := hd_pc.trans (by decide)
          have sta := step_alu_op (op := .add) (cyc := 1) (by decide) hd_pc'
          rw [hd_a0, hd_a1] at sta
          have hv_eq : BinOp.eval .add 0#64 v = BinOp.eval .add v 0#64 := by
            simp only [BinOp.eval, BitVec.zero_add, BitVec.add_zero]
          rw [hv_eq] at sta
          set ha := (hd.setReg .x10 (BinOp.eval .add v 0#64)).setPC PC_VM_WB
          obtain ⟨hf', kw, hkw, stw, hmf⟩ :=
            step_vm_wb (h := ha) hm rfl
              ((setReg_x10_setPC_getReg_ne _ _ _ (by decide)).trans hd_s0)
              ((setReg_x10_setPC_getReg_ne _ _ _ (by decide)).trans hd_s1)
              ((setReg_x10_setPC_getReg_ne _ _ _ (by decide)).trans hd_s2)
              ((setReg_x10_setPC_getReg_ne _ _ _ (by decide)).trans hd_s4)
              (setReg_x10_setPC_getReg_eq _ _ _)
              ((setReg_x10_setPC_getReg_ne _ _ _ (by decide)).trans hd_t3) hd_mem
          exact ⟨hf', kd + 2 + kw, kd + 2 + kw, by omega, by omega, (std.trans sta).trans stw, hmf⟩
      | load lk rd rs off =>
        simp only [uopMatchesMicro, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hm_match
        obtain ⟨⟨⟨⟨⟨hblk, hnu⟩, hrd⟩, hrs1⟩, hrs2⟩, himm⟩ := hm_match
        simp only [Micro.exec] at hm_exec
        split at hm_exec; case isFalse => cases hm_exec
        rename_i hv
        simp only [Option.some.injEq] at hm_exec; subst hm_exec
        have hsafe_a : SafeWord (g.getReg rs + off) := by
          cases i with
          | base j =>
            cases j <;> simp only [classify, Option.some.injEq, reduceCtorEq] at hcl
            all_goals
              (injection hcl with h1 h2 h3 h4
               cases h1; subst h2 h3 h4; simpa [SafeInstr, memAccess] using hsafe)
          | word _ _ _ _ => simp [classify] at hcl
          | sraiw _ _ _ => simp [classify] at hcl
        have hbrng : 52 ≤ uopBase u ∧ uopBase u < 80 := by
          unfold uopLoadKind at hblk; split at hblk <;> simp_all
        obtain ⟨hd, kd, hkd, std, hd_pc, hd_s0, hd_s1, hd_s2, hd_s4,
                hd_t2, _, hd_a1, hd_t3, _, hd_mem⟩ :=
          step_fetch_disp (rs2 := .x0) hm ⟨hgpc.1, hgpc.2, rfl⟩ hidx hu_at hrd hrs1 hrs2
        obtain ⟨hpc_ld, hldok⟩ := load_dispatch_ok (uopBase u) hbrng.1 hbrng.2 lk hblk
        rw [hpc_ld] at hd_pc
        rw [himm] at hd_t2
        have hv_hd : accessValid (hd.getReg .x7) lk.width = true := by rw [hd_t2]; exact hv
        have hd_zero : hd.getReg .x11 = 0#64 :=
          kg_load_rhs_zero (h := hd) (g := g) (u := u) hnu hd_a1
        have stl := step_load_op hldok hd_pc hv_hd hd_zero
        have hread_eq : lk.read hd (hd.getReg .x7) = lk.read g (g.getReg rs + off) := by
          rw [hd_t2]
          have heq1 : lk.read hd (g.getReg rs + off) = lk.read h (g.getReg rs + off) := by
            cases lk <;> simp only [LoadKind.read, MachineState.getWord32, MachineState.getHalfword, MachineState.getByte, hd_mem]
          exact heq1.trans (hm.read_eq lk hsafe_a)
        rw [hread_eq] at stl
        set hl := (hd.setReg .x10 (lk.read g (g.getReg rs + off))).setPC PC_VM_WB
        obtain ⟨hf', kw, hkw, stw, hmf⟩ :=
          step_vm_wb (h := hl) hm rfl
            ((setReg_x10_setPC_getReg_ne _ _ _ (by decide)).trans hd_s0)
            ((setReg_x10_setPC_getReg_ne _ _ _ (by decide)).trans hd_s1)
            ((setReg_x10_setPC_getReg_ne _ _ _ (by decide)).trans hd_s2)
            ((setReg_x10_setPC_getReg_ne _ _ _ (by decide)).trans hd_s4)
            (setReg_x10_setPC_getReg_eq _ _ _)
            ((setReg_x10_setPC_getReg_ne _ _ _ (by decide)).trans hd_t3) hd_mem
        exact ⟨hf', kd + 3 + kw, kd + 3 + kw, by omega, by omega, (std.trans stl).trans stw, hmf⟩
      | store sk rs1 rs2 off =>
        simp only [uopMatchesMicro, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hm_match
        obtain ⟨⟨⟨⟨⟨hbsk, hnu⟩, hrd⟩, hrs1⟩, hrs2⟩, himm⟩ := hm_match
        simp only [Micro.exec] at hm_exec
        split at hm_exec; case isFalse => cases hm_exec
        rename_i hv
        simp only [Option.some.injEq] at hm_exec; subst hm_exec
        have hsafe_a : SafeWord (g.getReg rs1 + off) := by
          cases i with
          | base j =>
            cases j <;> simp only [classify, Option.some.injEq, reduceCtorEq] at hcl
            all_goals
              (injection hcl with h1 h2 h3 h4
               cases h1; subst h2 h3 h4; simpa [SafeInstr, memAccess] using hsafe)
          | word _ _ _ _ => simp [classify] at hcl
          | sraiw _ _ _ => simp [classify] at hcl
        have hbrng : 140 ≤ uopBase u ∧ uopBase u < 148 := by
          unfold uopStoreKind at hbsk; split at hbsk <;> simp_all
        obtain ⟨hd, kd, hkd, std, hd_pc, hd_s0, hd_s1, hd_s2, hd_s4,
                hd_t2, _, hd_a1, hd_t3, _, hd_mem⟩ :=
          step_fetch_disp (rd := .x0) hm ⟨hgpc.1, hgpc.2, rfl⟩ hidx hu_at hrd hrs1 hrs2
        rw [hnu] at hd_a1; simp only [Bool.false_eq_true, ↓reduceIte] at hd_a1
        rw [himm] at hd_t2
        obtain ⟨hdisp, ks, hks, hst_ok⟩ := store_dispatch_ok (uopBase u) hbrng.1 hbrng.2 sk hbsk
        have hd_pc' : hd.pc = PV (108 + uopBase u / 4) := hd_pc.trans hdisp
        have hv_hd : accessValid (hd.getReg .x7) sk.width = true := by rw [hd_t2]; exact hv
        obtain ⟨hf', st_s, hf_pc, hf_reg, hf_mem⟩ := hst_ok hd hd_pc' hv_hd hd_t3
        have hmem_write : ∀ a : Word, hf'.getMem a = (sk.write hd (g.getReg rs1 + off) (g.getReg rs2)).getMem a := fun a => by
          rw [hf_mem a, hd_t2, hd_a1]
        have halign_d : sk = .d → alignToDword (g.getReg rs1 + off) = g.getReg rs1 + off := by
          intro hskd; subst hskd
          have hv8 : accessValid (g.getReg rs1 + off) 8 = true := hv
          unfold accessValid at hv8; simp only [Bool.and_eq_true] at hv8
          have hm8 : (g.getReg rs1 + off).toNat % 8 = 0 := by
            have := hv8.2; simp only [decide_eq_true_eq] at this; exact this
          apply BitVec.eq_of_toNat_eq; rw [alignToDword_toNat]; omega
        have hwrite_ne' : ∀ a : Word, a ≠ alignToDword (g.getReg rs1 + off) →
            hf'.getMem a = hd.getMem a := fun a hne => by
          rw [hmem_write a]
          cases sk with
          | d =>
            simp only [StoreKind.write]
            have hne' : a ≠ g.getReg rs1 + off := by rw [← halign_d rfl]; exact hne
            exact setMem_getMem_ne hd _ hne'
          | w => simp only [StoreKind.write, MachineState.setWord32]; exact setMem_getMem_ne hd _ hne
          | h => simp only [StoreKind.write, MachineState.setHalfword]; exact setMem_getMem_ne hd _ hne
          | b => simp only [StoreKind.write, MachineState.setByte]; exact setMem_getMem_ne hd _ hne
        have hwrite_eq : ∀ a : Word, SafeWord a →
            hf'.getMem a = (sk.write g (g.getReg rs1 + off) (g.getReg rs2)).getMem a := fun a hsa => by
          rw [hmem_write a]
          have haddr_mem : hd.getMem (alignToDword (g.getReg rs1 + off)) = g.getMem (alignToDword (g.getReg rs1 + off)) := by
            rw [hd_mem]; exact hm.memH _ (safeWord_alignToDword hsafe_a)
          have ha_mem : hd.getMem a = g.getMem a := by rw [hd_mem]; exact hm.memH a hsa
          cases sk with
          | d =>
            simp only [StoreKind.write]
            by_cases he : a = g.getReg rs1 + off
            · subst he; simp only [setMem_getMem_self]
            · rw [setMem_getMem_ne _ _ he, setMem_getMem_ne _ _ he, ha_mem]
          | w =>
            simp only [StoreKind.write, MachineState.setWord32]
            by_cases he : a = alignToDword (g.getReg rs1 + off)
            · subst he; simp only [setMem_getMem_self, haddr_mem]
            · rw [setMem_getMem_ne _ _ he, setMem_getMem_ne _ _ he, ha_mem]
          | h =>
            simp only [StoreKind.write, MachineState.setHalfword]
            by_cases he : a = alignToDword (g.getReg rs1 + off)
            · subst he; simp only [setMem_getMem_self, haddr_mem]
            · rw [setMem_getMem_ne _ _ he, setMem_getMem_ne _ _ he, ha_mem]
          | b =>
            simp only [StoreKind.write, MachineState.setByte]
            by_cases he : a = alignToDword (g.getReg rs1 + off)
            · subst he; simp only [setMem_getMem_self, haddr_mem]
            · rw [setMem_getMem_ne _ _ he, setMem_getMem_ne _ _ he, ha_mem]
        have hg_reg_sk : ∀ r : Reg, (sk.write g (g.getReg rs1 + off) (g.getReg rs2)).getReg r = g.getReg r := by
          intro r; cases sk <;> simp [StoreKind.write, MachineState.setWord32, MachineState.setHalfword, MachineState.setByte, MachineState.setMem, MachineState.getReg]
        refine ⟨hf', kd + ks, kd + ks, by omega, by omega, std.trans st_s, ?_⟩
        exact {
          pcH := hf_pc
          s0H := (hf_reg .x8 (by decide)).trans hd_s0
          s1H := (hf_reg .x9 (by decide)).trans hd_s1
          s2H := (hf_reg .x18 (by decide)).trans hd_s2
          s4H := (hf_reg .x21 (by decide)).trans hd_s4
          uopsH := fun idx' hi' => by
            have hi1210 : idx' < 1210 := by have hlen : s54KgUops64.length = 1210 := (by decide +kernel); omega
            rw [hwrite_ne' _ (safe_align_ne_uop _ hsafe_a idx' hi1210), hd_mem]; exact hm.uopsH idx' hi'
          regsH := fun r => by
            rw [hwrite_ne' _ (reg_align_ne_safe _ (safeWord_alignToDword hsafe_a) r).symm,
              hd_mem, MachineState.getReg_setPC, hg_reg_sk]; exact hm.regsH r
          memH := fun a ha => (hwrite_eq a ha).trans (MachineState.getMem_setPC).symm }
      | branch op rs1 rs2 off =>
        simp only [uopMatchesMicro, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hm_match
        obtain ⟨⟨⟨⟨⟨hbop, hnu⟩, hrd⟩, hrs1⟩, hrs2⟩, himm⟩ := hm_match
        simp only [Micro.exec, Option.some.injEq] at hm_exec; subst hm_exec
        have hbrng : 36 ≤ uopBase u ∧ uopBase u < 96 := by
          unfold uopCmpOp at hbop; split at hbop <;> simp_all
        obtain ⟨hd, kd, hkd, std, hd_pc, hd_s0, hd_s1, hd_s2, hd_s4,
                _, hd_a0, hd_a1, hd_t3, hd_t6, hd_mem⟩ :=
          step_fetch_disp (rd := .x0) hm ⟨hgpc.1, hgpc.2, rfl⟩ hidx hu_at hrd hrs1 hrs2
        rw [hnu] at hd_a1; simp only [Bool.false_eq_true, ↓reduceIte] at hd_a1
        obtain ⟨hpc_br, hbrok⟩ := branch_dispatch_ok (uopBase u) hbrng.1 hbrng.2 op hbop
        rw [hpc_br] at hd_pc
        obtain ⟨nb, tmp, hnb, stb⟩ := hbrok hd hd_pc
        rw [hd_a0, hd_a1] at stb
        by_cases hcond : op.eval (g.getReg rs1) (g.getReg rs2) = true
        · rw [if_pos hcond] at stb ⊢
          obtain ⟨hf', stt, hmf⟩ :=
            step_vm_br_taken (h := hd.setPC PC_VM_BR_TAKEN) hm rfl
              hd_s0 hd_s1 hd_s2 hd_s4 hd_t3 hd_t6 hd_mem
          rw [himm] at hmf
          exact ⟨hf', kd + nb + 2, kd + nb + 2, by omega, by omega, (std.trans stb).trans stt, hmf⟩
        · rw [if_neg hcond] at stb ⊢
          set ha := (hd.setReg .x10 tmp).setPC PC_VM_WB
          obtain ⟨hf', kw, hkw, stw, hmf⟩ :=
            step_vm_wb (rd := .x0) (h := ha) hm rfl
              ((setReg_x10_setPC_getReg_ne _ _ _ (by decide)).trans hd_s0)
              ((setReg_x10_setPC_getReg_ne _ _ _ (by decide)).trans hd_s1)
              ((setReg_x10_setPC_getReg_ne _ _ _ (by decide)).trans hd_s2)
              ((setReg_x10_setPC_getReg_ne _ _ _ (by decide)).trans hd_s4)
              (setReg_x10_setPC_getReg_eq _ _ _)
              ((setReg_x10_setPC_getReg_ne _ _ _ (by decide)).trans hd_t3) hd_mem
          exact ⟨hf', kd + nb + kw, kd + nb + kw, by omega, by omega, (std.trans stb).trans stw, hmf⟩
      | jal rd off =>
        simp only [uopMatchesMicro, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hm_match
        obtain ⟨⟨⟨⟨⟨hb48, hnu⟩, hrd⟩, hrs1⟩, hrs2⟩, himm⟩ := hm_match
        simp only [Micro.exec, Option.some.injEq] at hm_exec; subst hm_exec
        obtain ⟨hd, kd, hkd, std, hd_pc, hd_s0, hd_s1, hd_s2, hd_s4,
                _, _, _, hd_t3, hd_t6, hd_mem⟩ :=
          step_fetch_disp (rs1 := .x0) (rs2 := .x0) hm ⟨hgpc.1, hgpc.2, rfl⟩ hidx hu_at hrd hrs1 hrs2
        rw [hb48] at hd_pc
        have hd_pc' : hd.pc = PV 108 := hd_pc.trans (by decide)
        have stj := vmBlk b_h_jal (by decide) hd hd_pc' trivial
        set hj := b_h_jal.res.toState hd
        have hj_s2 : hj.getReg .x18 = g.pc + off := by
          have hidxpc : guestPC idx = g.pc := by
            unfold guestPC
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := g.pc.isLt; unfold idx; omega)]
            unfold idx
            omega
          change hd.getReg .x21 + 1632#64 + hd.getReg .x31 = g.pc + off
          rw [hd_s4, hd_t6, show PC_DECODE_LINK + 1632#64 = jumpOrigin from rfl, himm, hidxpc]
        obtain ⟨hf', kw, hkw, stw, hmf⟩ :=
          step_vm_wb (h := hj) hm rfl hd_s0 hd_s1 hj_s2 hd_s4 hd_s2 hd_t3 hd_mem
        exact ⟨hf', kd + 3 + kw, kd + 3 + kw, by omega, by omega, (std.trans stj).trans stw, hmf⟩
      | jalr rd rs off =>
        simp only [uopMatchesMicro, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hm_match
        obtain ⟨⟨⟨⟨⟨⟨hr0, hb51⟩, hnu⟩, hrd⟩, hrs1⟩, hrs2⟩, himm⟩ := hm_match
        subst rd
        simp only [Micro.exec, Option.some.injEq] at hm_exec; subst hm_exec
        obtain ⟨hd, kd, hkd, std, hd_pc, hd_s0, hd_s1, hd_s2, hd_s4,
                hd_t2, _, _, hd_t3, _, hd_mem⟩ :=
          step_fetch_disp (rs2 := .x0) hm ⟨hgpc.1, hgpc.2, rfl⟩ hidx hu_at hrd hrs1 hrs2
        rw [hb51] at hd_pc
        have hd_pc' : hd.pc = PV 147 := hd_pc.trans (by decide)
        have stj := vmBlk b_h_jalr (by decide) hd hd_pc' trivial
        set hj := b_h_jalr.res.toState hd
        have hj_s2 : hj.getReg .x18 = (g.getReg rs + off) &&& ~~~1#64 := by
          change hd.getReg .x7 &&& 0xfffffffffffffffe#64 = _
          rw [hd_t2, himm]; rfl
        obtain ⟨hf', kw, hkw, stw, hmf⟩ :=
          step_vm_wb (rd := .x0) (h := hj) hm rfl hd_s0 hd_s1 hj_s2 hd_s4 rfl hd_t3 hd_mem
        exact ⟨hf', kd + 3 + kw, kd + 6 + kw, by omega, by omega, (std.trans stj).trans stw, hmf⟩

/-- Reaching the host `ecall` instruction from `PC_VM_FETCH` when the cold guest is at `ECALL`. -/
theorem emu_ecall_pre {h g : MachineState}
    (hm : HostMatches s54KgUops64 h g)
    (hf : fetch s54KgImage g = some (.base .ECALL)) :
    ∃ h' k, k ≤ 20 ∧ Steps emuKeygenImage h k k h' ∧
      fetch emuKeygenImage h' = some (.base .ECALL) ∧
      h'.pc = PV 136 ∧
      h'.getReg .x8  = 0xf7e000#64 ∧
      h'.getReg .x9  = VM_REGS ∧
      h'.getReg .x18 = g.pc + 4#64 ∧
      h'.getReg .x21 = PC_DECODE_LINK ∧
      h'.getReg .x28 = 0#64 ∧
      h'.getReg .x5  = g.getReg .x5 ∧
      h'.getReg .x10 = g.getReg .x10 ∧
      h'.getReg .x11 = g.getReg .x11 ∧
      h'.getReg .x12 = g.getReg .x12 ∧
      (∀ a, h'.getMem a = h.getMem a) := by
  unfold fetch at hf
  by_cases hgpc : 0x1000 ≤ g.pc.toNat ∧ g.pc.toNat % 4 = 0
  case neg => simp [hgpc] at hf
  simp only [hgpc, and_self, ↓reduceIte] at hf
  set idx := (g.pc.toNat - 0x1000) / 4
  cases hget : s54KgImage.code[idx]? with
  | none => rw [hget] at hf; cases hf
  | some w =>
    rw [hget] at hf
    have hidx : idx < s54KgCode.length := (List.getElem?_eq_some_iff.mp hget).1
    have hw_eq : s54KgCode[idx]'hidx = w := (List.getElem?_eq_some_iff.mp hget).2
    have hok := kgUops_ok_get idx hidx
    rw [hw_eq] at hok
    set u := s54KgUops64[idx]'(by rw [kgUops_len]; exact hidx)
    have hu_at : u = s54KgUops64[idx]'(by rw [kgUops_len]; exact hidx) := rfl
    dsimp only at hf
    unfold uopOk at hok
    rw [hf] at hok
    simp only [Bool.and_eq_true, beq_iff_eq] at hok
    obtain ⟨⟨⟨⟨hop, hrd⟩, hrs1⟩, hrs2⟩, _⟩ := hok
    have hbase : uopBase u = 104 := by unfold uopBase; rw [hop]
    obtain ⟨hd, kd, hkd, std, hd_pc, hd_s0, hd_s1, hd_s2, hd_s4,
            _, hd_a0, hd_a1, hd_t3, _, hd_mem⟩ :=
      step_fetch_disp (rd := .x0) (rs1 := .x10) (rs2 := .x11) hm ⟨hgpc.1, hgpc.2, rfl⟩ hidx hu_at hrd hrs1 hrs2
    have him : uopUseImm u = false := by unfold uopUseImm; rw [hop]; decide
    rw [him] at hd_a1
    simp only [Bool.false_eq_true, ↓reduceIte] at hd_a1
    rw [hbase] at hd_pc
    have hd_pc' : hd.pc = PV 134 := hd_pc.trans (by decide)
    have hobl : b_h_ecall_ld.res.obligs hd := by
      simp only [Result.obligs, b_h_ecall_ld.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hd_s1]
      exact ⟨reg_ptr_valid .x12, reg_ptr_valid .x5⟩
    have ste := vmBlk b_h_ecall_ld (by decide) hd hd_pc' hobl
    set he := b_h_ecall_ld.res.toState hd
    have hfe : fetch emuKeygenImage he = some (.base .ECALL) := by
      rw [vm_fetch_word 136 0x00000073#32 (by decide) he rfl]; rfl
    refine ⟨he, kd + 2, by omega, std.trans ste, hfe, rfl,
      hd_s0, hd_s1, hd_s2, hd_s4, hd_t3, ?_, ?_, ?_, ?_, hd_mem⟩
    · change hd.getMem (hd.getReg .x9 + 64#64) = _; rw [hd_s1, hd_mem]; exact hm.regsH .x5
    · exact hd_a0
    · exact hd_a1
    · change hd.getMem (hd.getReg .x9 + 144#64) = _; rw [hd_s1, hd_mem]; exact hm.regsH .x12

/-- Complete `HASH` ecall simulation across `writeHash` + fallthrough `MULHU; j VM_WB; beq t3, zero, VM_FETCH`. -/
theorem emu_hash_post {h h0 g : MachineState} (ans : BitVec 256)
    (hm : HostMatches s54KgUops64 h0 g)
    (hpc : h.pc = PV 136)
    (hs0 : h.getReg .x8  = 0xf7e000#64)
    (hs1 : h.getReg .x9  = VM_REGS)
    (hs2 : h.getReg .x18 = g.pc + 4#64)
    (hs4 : h.getReg .x21 = PC_DECODE_LINK)
    (ht3 : h.getReg .x28 = 0#64)
    (h12 : h.getReg .x12 = g.getReg .x12)
    (hmem : ∀ a, h.getMem a = h0.getMem a)
    (hv : hashArgumentsValid g = true)
    (hsafe : SafeHash g) :
    ∃ h', Steps emuKeygenImage (writeHash h ans) 3 6 h' ∧
      HostMatches s54KgUops64 h' (writeHash g ans) := by
  have hpc' : (writeHash h ans).pc = PV 137 := by
    change h.pc + 4#64 = PV 137; rw [hpc]; decide
  have st_mul := step_alu_op (op := .mulhu) (k := 137) (cyc := 4) (by decide) hpc'
  set h1 := ((writeHash h ans).setReg .x10
    (BinOp.eval .mulhu ((writeHash h ans).getReg .x10) ((writeHash h ans).getReg .x11))).setPC PC_VM_WB
  have h1_t3 : h1.getReg .x28 = 0#64 :=
    (setReg_x10_setPC_getReg_ne _ _ _ (by decide)).trans (by rw [writeHash_getReg]; exact ht3)
  have st_wb := vmBlk b_wb_chk (by decide) h1 rfl trivial
  set h' := b_wb_chk.res.toState h1
  have h'_pc : h'.pc = PC_VM_FETCH := by
    simp only [h', Result.toState_pc, b_wb_chk.res, E.eval, CmpOp.eval, h1_t3]; decide
  have h'_reg : ∀ r : Reg, r ≠ .x10 → h'.getReg r = h.getReg r := by
    intro r hr
    have hr1 : h'.getReg r = h1.getReg r := by cases r <;> rfl
    exact hr1.trans ((setReg_x10_setPC_getReg_ne _ _ _ hr).trans (writeHash_getReg h ans r))
  have stj : Steps emuKeygenImage (writeHash h ans) 3 6 h' :=
    Steps.of_eq (st_mul.trans st_wb) (by dsimp only [b_wb_chk.res]) (by dsimp only [b_wb_chk.res])
  have hdst_rng : (g.getReg .x12).toNat + 32 ≤ MEMORY_BYTES := by
    unfold hashArgumentsValid rangeValid at hv
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
    exact hv.2
  have hdst_safe : ∀ j < 4, SafeWord (g.getReg .x12 + BitVec.ofNat 64 (8 * j)) := by
    intro j hj
    unfold SafeWord
    have hadd : (g.getReg .x12 + BitVec.ofNat 64 (8 * j)).toNat = (g.getReg .x12).toNat + 8 * j := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      simp only [MEMORY_BYTES] at hdst_rng; omega
    rw [hadd]
    rcases hsafe.2 with hlo | hhi
    · left; omega
    · right; omega
  have hwrite_ne : ∀ a : Word, (∀ j < 4, a ≠ g.getReg .x12 + BitVec.ofNat 64 (8 * j)) →
      (writeHash h ans).getMem a = h0.getMem a := by
    intro a hne
    unfold writeHash
    rw [MachineState.getMem_setPC, h12]
    have hstep : ∀ (s : MachineState) (base : Word) (ws : List Word),
        (∀ j < ws.length, a ≠ base + BitVec.ofNat 64 (8 * j)) →
        (s.writeWords base ws).getMem a = s.getMem a := by
      intro s base ws
      induction ws generalizing s base with
      | nil => intro _; rfl
      | cons w ws ih =>
        intro hne'
        simp only [MachineState.writeWords]
        rw [ih _ _ (fun j hj => by
          have := hne' (j + 1) (by simp; omega)
          have heq : base + 8 + BitVec.ofNat 64 (8 * j) = base + BitVec.ofNat 64 (8 * (j + 1)) := by
            apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
          rw [heq]; exact this)]
        exact setMem_getMem_ne _ _ (by simpa using hne' 0 (by simp))
    rw [hstep h (g.getReg .x12) _ (by simpa using hne), hmem a]
  have hwrite_eq : ∀ a : Word, SafeWord a → (writeHash h ans).getMem a = (writeHash g ans).getMem a := by
    intro a ha
    unfold writeHash
    rw [MachineState.getMem_setPC, MachineState.getMem_setPC, h12]
    have hgo : ∀ (s1 s2 : MachineState) (base : Word) (ws : List Word),
        s1.getMem a = s2.getMem a →
        (s1.writeWords base ws).getMem a = (s2.writeWords base ws).getMem a := by
      intro s1 s2 base ws
      induction ws generalizing s1 s2 base with
      | nil => intro heq; exact heq
      | cons w ws ih =>
        intro heq
        simp only [MachineState.writeWords]
        apply ih
        by_cases hhit : a = base
        · subst hhit; simp [MachineState.setMem, MachineState.getMem]
        · rw [setMem_getMem_ne _ _ hhit, setMem_getMem_ne _ _ hhit, heq]
    exact hgo h g (g.getReg .x12) _ ((hmem a).trans (hm.memH a ha))
  have h'_mem1 : ∀ a, h'.getMem a = h1.getMem a := fun _ => rfl
  have h'_mem : ∀ a, h'.getMem a = (writeHash h ans).getMem a := fun a =>
    (h'_mem1 a).trans (setReg_setPC_getMem _ _ _ _ a)
  refine ⟨h', stj, ?_⟩
  exact {
    pcH := h'_pc
    s0H := (h'_reg .x8 (by decide)).trans hs0
    s1H := (h'_reg .x9 (by decide)).trans hs1
    s2H := (h'_reg .x18 (by decide)).trans hs2
    s4H := (h'_reg .x21 (by decide)).trans hs4
    uopsH := fun idx hi => by
      have hi1210 : idx < 1210 := by have hlen : s54KgUops64.length = 1210 := (by decide +kernel); omega
      rw [h'_mem, hwrite_ne _ (fun j hj heq =>
        safe_align_ne_uop _ (hdst_safe j hj) idx hi1210 (by rw [← uop_ptr_align idx hi1210]; exact congrArg alignToDword heq))]
      exact hm.uopsH idx hi
    regsH := fun r => by
      rw [h'_mem, hwrite_ne _ (fun j hj heq =>
        reg_align_ne_safe _ (hdst_safe j hj) r heq.symm), writeHash_getReg]
      exact hm.regsH r
    memH := fun a ha => (h'_mem a).trans (hwrite_eq a ha) }

theorem emu_hash_input_eq {h h0 g : MachineState}
    (hm : HostMatches s54KgUops64 h0 g)
    (h10 : h.getReg .x10 = g.getReg .x10)
    (h11 : h.getReg .x11 = g.getReg .x11)
    (h12 : h.getReg .x12 = g.getReg .x12)
    (hmem : ∀ a, h.getMem a = h0.getMem a)
    (hv : hashArgumentsValid g = true)
    (hsafe : SafeHash g) :
    hashArgumentsValid h = true ∧ hashInput h = hashInput g := by
  have hv_h : hashArgumentsValid h = true := by
    unfold hashArgumentsValid at hv ⊢; rw [h10, h11, h12]; exact hv
  refine ⟨hv_h, ?_⟩
  have hrng : (g.getReg .x10).toNat + (g.getReg .x11).toNat ≤ MEMORY_BYTES := by
    unfold hashArgumentsValid rangeValid at hv
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
    exact hv.1.1.2
  have hdiv : 64 * ((g.getReg .x11).toNat / 64 - 1 + 1) = (g.getReg .x11).toNat := by
    unfold hashArgumentsValid at hv
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
    omega
  have hrb : readBuffer h (g.getReg .x10).toNat (64 * ((g.getReg .x11).toNat / 64 - 1 + 1)) =
      readBuffer g (g.getReg .x10).toNat (64 * ((g.getReg .x11).toNat / 64 - 1 + 1)) := by
    have h1 : readBuffer h (g.getReg .x10).toNat (64 * ((g.getReg .x11).toNat / 64 - 1 + 1)) =
        readBuffer h0 (g.getReg .x10).toNat (64 * ((g.getReg .x11).toNat / 64 - 1 + 1)) := by
      unfold readBuffer; congr 1; apply Finset.sum_congr rfl
      intro i _; simp only [MachineState.getByte, hmem]
    rw [h1]
    apply hm.readBuffer_eq
    rw [hdiv]
    rcases hsafe.1 with h1 | h2
    · exact .inl h1
    · exact .inr ⟨h2, by simp only [MEMORY_BYTES] at hrng; omega⟩
  unfold hashInput; dsimp only
  have h10n : (h.getReg .x10).toNat = (g.getReg .x10).toNat := congrArg BitVec.toNat h10
  have h11n : (h.getReg .x11).toNat = (g.getReg .x11).toNat := congrArg BitVec.toNat h11
  generalize (h.getReg .x10).toNat = a10 at h10n ⊢
  generalize (h.getReg .x11).toNat = a11 at h11n ⊢
  subst h10n h11n
  exact congrArg (fun b => (⟨(g.getReg .x11).toNat / 64 - 1, b⟩ : Query)) hrb

end ShrincsGolfCandidate.S2769.Machine.S54Kg

end -- VmExec
end

/-! ## Formerly module `ShrincsGolfCandidate.Match.Machine.S54KgVmBoot` -/
section
set_option Elab.async false

section -- VmBoot
/-!
# RV64IM Bytecode VM v2.5 Boot Unpacker Verification (`VmBoot.lean`)

Proves that `emuKeygenImage`'s 150-word keygen image startup (`PV 0 .. PV 89`) starting from `emuKgInit sk`
reaches `PC_VM_FETCH` (`PV 90`) in at most `1,900,000` steps (and equal cycles), producing a
machine state satisfying `HostMatches s54KgUops64 h_boot (natKgInit sk)`.
-/

namespace ShrincsGolfCandidate.S2769.Machine.S54Kg

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2769.Machine.S54KgVmSafe
open ShrincsGolfCandidate.S2795.Machine.Base

set_option maxRecDepth 8000
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

private theorem vmKgData_len : vmKgData.length = 2624 := emuKeygen_dataLen

/-! ### Initial states -/

def emuKgInit (sk : SecretKey) : MachineState :=
  ((initialMachine.writeBytesAsWords (BitVec.ofNat 64 (dataBase emuKeygenImage)) emuKeygenImage.data).writeBytesAsWords
    (BitVec.ofNat 64 0) (bytes sk)).setReg .x2 (BitVec.ofNat 64 (dataBase emuKeygenImage))


/-! ### Symbolic block witnesses for `CODE_vm_boot` (`PV 0 .. PV 89`) -/

shrincs_block b_boot_init    := symRun {} ((vmKgCode.drop 0).take 3)    (PV 0)   15
shrincs_block b_bl_chk       := symRun {} ((vmKgCode.drop 3).take 1)    (PV 3)   10
shrincs_block b_bl_tag       := symRun {} ((vmKgCode.drop 4).take 2)    (PV 4)   10
shrincs_block b_bl_lz_chk    := symRun {} ((vmKgCode.drop 8).take 1)   (PV 8)  10
shrincs_block b_lz_dist_call := symRun {} ((vmKgCode.drop 9).take 2)   (PV 9)  10
shrincs_block b_lz_ptr_bias  := symRun {} ((vmKgCode.drop 11).take 7)  (PV 11)  20
shrincs_block b_lz_cp        := symRun {} ((vmKgCode.drop 18).take 7)   (PV 18)  15
shrincs_block b_lz_end       := symRun {} ((vmKgCode.drop 25).take 1)   (PV 25)  10
shrincs_block b_link         := symRun {} ((vmKgCode.drop 55).take 1)   (PV 55) 10
shrincs_block b_lit_op       := symRun {} ((vmKgCode.drop 26).take 3)   (PV 26)  10
shrincs_block b_lit_rd_call  := symRun {} ((vmKgCode.drop 29).take 1)   (PV 29)  10
shrincs_block b_lit_rd_st    := symRun {} ((vmKgCode.drop 30).take 3)   (PV 30)  10
shrincs_block b_lit_skip := symRun {} ((vmKgCode.drop 31).take 2) (PV 31) 10
shrincs_block b_lit_rs1_b1   := symRun {} ((vmKgCode.drop 33).take 1)   (PV 33)  10
shrincs_block b_lit_rs1_call := symRun {} ((vmKgCode.drop 34).take 1)   (PV 34)  10
shrincs_block b_lit_rs1_st   := symRun {} ((vmKgCode.drop 35).take 1)   (PV 35)  10
shrincs_block b_lit_rs2_chk  := symRun {} ((vmKgCode.drop 36).take 2)   (PV 36)  10
shrincs_block b_lit_rs2_call := symRun {} ((vmKgCode.drop 38).take 1)   (PV 38)  10
shrincs_block b_lit_rs2_st   := symRun {} ((vmKgCode.drop 39).take 1)   (PV 39)  10
shrincs_block b_lit_imm_chk0 := symRun {} ((vmKgCode.drop 40).take 2)   (PV 40)  10
shrincs_block b_lit_imm_call := symRun {} ((vmKgCode.drop 42).take 2)   (PV 42)  10
shrincs_block b_lit_imm_chk  := symRun {} ((vmKgCode.drop 44).take 1)   (PV 44)  10
shrincs_block b_lit_imm_rb   := symRun {} ((vmKgCode.drop 45).take 3)   (PV 45)  10
shrincs_block b_lit_imm_sext := symRun {} ((vmKgCode.drop 48).take 2)   (PV 48)  10
shrincs_block b_lit_scale    := symRun {} ((vmKgCode.drop 50).take 3)   (PV 50)  15
shrincs_block b_lit_imm_st   := symRun {} ((vmKgCode.drop 53).take 1)   (PV 53)  10
shrincs_block b_lit_next     := symRun {} ((vmKgCode.drop 54).take 2)   (PV 54)  10
shrincs_block b_rbit_chk     := symRun {} ((vmKgCode.drop 56).take 1)   (PV 56)  10
shrincs_block b_rbit_refill  := symRun {} ((vmKgCode.drop 58).take 2)   (PV 58)  10
shrincs_block b_rbit_ok      := symRun {} ((vmKgCode.drop 60).take 6)   (PV 60)  12
shrincs_block b_rb_init      := symRun {} ((vmKgCode.drop 66).take 1)   (PV 66)  10
shrincs_block b_rb_call      := symRun {} ((vmKgCode.drop 67).take 1)   (PV 67)  10
shrincs_block b_rb_step      := symRun {} ((vmKgCode.drop 68).take 2)   (PV 68)  10
shrincs_block b_rb_ret       := symRun {} ((vmKgCode.drop 70).take 1)   (PV 70)  10
shrincs_block b_huff_reg     := symRun {} ((vmKgCode.drop 71).take 1)   (PV 71)  10
shrincs_block b_hd_init      := symRun {} ((vmKgCode.drop 72).take 2)   (PV 72)  10
shrincs_block b_hd_call      := symRun {} ((vmKgCode.drop 74).take 1)   (PV 74)  10
shrincs_block b_hd_cmp       := symRun {} ((vmKgCode.drop 76).take 4)   (PV 76)  10
shrincs_block b_hd_hit       := symRun {} ((vmKgCode.drop 80).take 1)   (PV 80)  10
shrincs_block b_hd_ret       := symRun {} ((vmKgCode.drop 82).take 2)   (PV 82)  10
shrincs_block b_boot_done    := symRun {} ((vmKgCode.drop 84).take 2)   (PV 84)  15
shrincs_block b_zero_blob    := symRun {} ((vmKgCode.drop 86).take 3)   (PV 86)  10
shrincs_block b_boot_fin     := symRun {} ((vmKgCode.drop 89).take 1)  (PV 89) 10

/-! ### Helper lemmas for `LBU`, `LB`, byte flags, bias, shift, and packing -/

theorem Steps_of_lbu {image : Image} {s : MachineState} {rd rs1 : Reg} {off : BitVec 12}
    (hf : fetch image s = some (.base (.LBU rd rs1 off)))
    (hv : accessValid (s.getReg rs1 + signExtend12 off) 1 = true) :
    Steps image s 1 1
      ((s.setReg rd ((s.getByte (s.getReg rs1 + signExtend12 off)).zeroExtend 64)).setPC (s.pc + 4#64)) := by
  have hs : ordinaryStep s (.base (.LBU rd rs1 off)) =
      some ((s.setReg rd ((s.getByte (s.getReg rs1 + signExtend12 off)).zeroExtend 64)).setPC (s.pc + 4#64)) := by
    rw [classify_sound (m := .load .bu rd rs1 (signExtend12 off)) rfl s]
    simp [Micro.exec, hv, LoadKind.read, LoadKind.width]
  exact Steps.step hf hs (Steps.refl _)

theorem Steps.of_lb {image : Image} {s : MachineState} {rd rs1 : Reg} {off : BitVec 12}
    (hf : fetch image s = some (.base (.LB rd rs1 off)))
    (hv : accessValid (s.getReg rs1 + signExtend12 off) 1 = true) :
    Steps image s 1 1
      ((s.setReg rd ((s.getByte (s.getReg rs1 + signExtend12 off)).signExtend 64)).setPC (s.pc + 4#64)) := by
  have hs : ordinaryStep s (.base (.LB rd rs1 off)) =
      some ((s.setReg rd ((s.getByte (s.getReg rs1 + signExtend12 off)).signExtend 64)).setPC (s.pc + 4#64)) := by
    rw [classify_sound (m := .load .b rd rs1 (signExtend12 off)) rfl s]
    simp [Micro.exec, hv, LoadKind.read, LoadKind.width]
  exact Steps.step hf hs (Steps.refl _)


private theorem signExtend_byte_bge_zero (b : Byte) :
    (!BitVec.slt (b.signExtend 64) 0#64) = decide ((b.toNat &&& 128) = 0) := by
  revert b; decide

private theorem signExtend_byte_bge_zero_lt128 (b : Byte) :
    (!BitVec.slt (b.signExtend 64) 0#64) = decide (b.toNat < 128) := by
  revert b; decide

private theorem signExtend_byte_add_128 (b : Byte) (h : 128 ≤ b.toNat) :
    b.signExtend 64 + 128#64 = BitVec.ofNat 64 (b.toNat - 128) := by
  revert b h; decide

private theorem signExtend_byte_and_15 (b : Byte) :
    (b.signExtend 64 &&& 15#64) = BitVec.ofNat 64 (b.toNat &&& 15) := by
  revert b; decide

private theorem signExtend_byte_and_16 (b : Byte) :
    (b.signExtend 64 &&& 16#64) = BitVec.ofNat 64 (b.toNat &&& 16) := by
  revert b; decide

private theorem signExtend_byte_and_64 (b : Byte) :
    (b.signExtend 64 &&& 64#64) = BitVec.ofNat 64 (b.toNat &&& 64) := by
  revert b; decide

private theorem signExtend_byte_eq_ofNat (b : Byte) (h : (b.toNat &&& 128) = 0) :
    b.signExtend 64 = BitVec.ofNat 64 b.toNat := by
  revert b h; decide

private theorem signExtend_byte_truncate8 (b : Byte) :
    (b.signExtend 64).truncate 8 = (BitVec.ofNat 64 b.toNat).truncate 8 := by
  revert b; decide

private theorem op_and_neg16 (b : Byte) :
    (BitVec.ofNat 64 b.toNat &&& 0xfffffffffffffff0#64) = BitVec.ofNat 64 (b.toNat &&& 0xf0) := by
  revert b; decide

private theorem imm_scale_shift_eq (b : Byte) :
    ((0x2030c000#64 >>> ((BitVec.ofNat 64 (b.toNat &&& 28)).toNat % 64)).toNat % 64) =
      immShiftAmt b.toNat := by
  revert b; decide

private theorem byte_and_14 (b : Byte) :
    (BitVec.ofNat 64 b.toNat &&& 28#64) = BitVec.ofNat 64 (b.toNat &&& 28) := by
  revert b; decide

private theorem byte_flag_14_eq0 (b : Byte) :
    ((BitVec.ofNat 64 b.toNat &&& 28#64) == 0#64) = decide (b.toNat &&& 28 = 0) := by
  revert b; decide

private theorem sub_zero_neg_mod64 (w : Nat) (hw : 0 < w) (hw2 : w < 21) :
    ((0#64 - BitVec.ofNat 64 w).toNat % 64) = (64 - w) % 64 := by
  interval_cases w <;> decide

theorem blob_addr_valid (k : Nat) (hk : k < vmKgData.length) :
    accessValid (BitVec.ofNat 64 (VM_DATA_BASE + k)) 1 = true := by
  rw [vmKgData_len] at hk
  apply accessValid_of_nat _ 1
  · simp only [BitVec.toNat_ofNat, VM_DATA_BASE, MEMORY_BYTES]; omega
  · simp only [BitVec.toNat_ofNat]; omega

private theorem replaceByte_zero_noop (w : Word) (bo : Nat) (hbo : bo < 8)
    (hz : extractByte w bo = 0#8) :
    replaceByte w bo ((BitVec.ofNat 64 0).truncate 8) = w := by
  have h255 : ∀ k < 64, Nat.testBit 255 k = decide (k < 8) := by decide +kernel
  unfold replaceByte
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft,
    BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_ofNat, hi, decide_true,
    Bool.true_and, Nat.zero_testBit, Bool.and_false, Bool.or_false]
  by_cases h : bo * 8 ≤ i ∧ i < bo * 8 + 8
  · have hlt : i - bo * 8 < 8 := by omega
    have hbit := congrArg (fun x : BitVec 8 => x.getLsbD (i - bo * 8)) hz
    simp only [extractByte, BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ofNat, hlt, decide_true, Bool.true_and,
      Nat.zero_testBit] at hbit
    have hidx : bo * 8 + (i - bo * 8) = i := by omega
    rw [hidx] at hbit
    simp [hbit]
  · by_cases hge : bo * 8 ≤ i
    · have hnot : ¬ (i < bo * 8) := by omega
      have hge8 : ¬ (i - bo * 8 < 8) := by omega
      have hlt64 : i - bo * 8 < 64 := by omega
      simp [hnot, hlt64, h255 (i - bo * 8) hlt64, hge8]
    · have hlt : i < bo * 8 := by omega
      simp [hlt]

private theorem replaceWord32_1_zero_noop (w : Word) (hz : extractWord32 w 1 = 0#32) :
    replaceWord32 w 1 ((0#64 : Word).truncate 32) = w := by
  unfold replaceWord32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft,
    BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_ofNat, hi, decide_true,
    Bool.true_and, Nat.zero_testBit, Bool.and_false, Bool.or_false, Nat.one_mul]
  by_cases hge : 32 ≤ i
  · have hlt : i - 32 < 32 := by omega
    have hbit := congrArg (fun x : BitVec 32 => x.getLsbD (i - 32)) hz
    simp only [extractWord32, BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ofNat, hlt, decide_true, Bool.true_and,
      Nat.zero_testBit, Nat.mul_one] at hbit
    have hidx : 32 + (i - 32) = i := by omega
    rw [hidx] at hbit
    simp [hbit]
  · have hlt : i < 32 := by omega
    simp [hlt]

private theorem extractByte_replaceByte_ne (w : Word) (bo1 bo2 : Nat) (b : BitVec 8)
    (hne : bo1 ≠ bo2) (h1 : bo1 < 8) (h2 : bo2 < 8) :
    extractByte (replaceByte w bo1 b) bo2 = extractByte w bo2 := by
  have h255 : ∀ k < 64, Nat.testBit 255 k = decide (k < 8) := by decide +kernel
  unfold extractByte replaceByte
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and]
  have hlt64 : bo2 * 8 + i < 64 := by omega
  simp only [hlt64, decide_true, Bool.true_and]
  by_cases hge : bo1 * 8 ≤ bo2 * 8 + i
  · have hnot : ¬ (bo2 * 8 + i < bo1 * 8) := by omega
    have hge8 : ¬ (bo2 * 8 + i - bo1 * 8 < 8) := by omega
    have hlt64' : bo2 * 8 + i - bo1 * 8 < 64 := by omega
    have hb0 : b.getLsbD (bo2 * 8 + i - bo1 * 8) = false := by
      simp [BitVec.getLsbD, Nat.testBit_lt_two_pow (lt_of_lt_of_le b.isLt (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 8 ≤ bo2 * 8 + i - bo1 * 8)))]
    simp [hnot, hlt64', h255 (bo2 * 8 + i - bo1 * 8) hlt64', hge8, hb0]
  · have hlt : bo2 * 8 + i < bo1 * 8 := by omega
    simp [hlt]

private theorem extractWord32_1_replaceByte_lo (w : Word) (bo : Nat) (b : BitVec 8) (hbo : bo < 4) :
    extractWord32 (replaceByte w bo b) 1 = extractWord32 w 1 := by
  have h255 : ∀ k < 64, Nat.testBit 255 k = decide (k < 8) := by decide +kernel
  unfold extractWord32 replaceByte
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and, Nat.one_mul, Nat.mul_one]
  have hlt64 : 32 + i < 64 := by omega
  have hnot : ¬ (32 + i < bo * 8) := by omega
  have hge8 : ¬ (32 + i - bo * 8 < 8) := by omega
  have hlt64' : 32 + i - bo * 8 < 64 := by omega
  have hb0 : b.getLsbD (32 + i - bo * 8) = false := by
    simp [BitVec.getLsbD, Nat.testBit_lt_two_pow (lt_of_lt_of_le b.isLt (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 8 ≤ 32 + i - bo * 8)))]
  simp [hlt64, hnot, hlt64', h255 (32 + i - bo * 8) hlt64', hge8, hb0]

theorem replace_bytes_word_eq_packUop (w : Word) (op rd8 rs1_8 rs2_8 : Nat)
    (h0 : op < 256) (h1 : rd8 < 256) (h2 : rs1_8 < 256) (h3 : rs2_8 < 256) (imm : Word) :
    replaceWord32
      (replaceByte
        (replaceByte
          (replaceByte
            (replaceByte w 0 ((BitVec.ofNat 64 op).truncate 8))
            1 ((BitVec.ofNat 64 rd8).truncate 8))
          2 ((BitVec.ofNat 64 rs1_8).truncate 8))
        3 ((BitVec.ofNat 64 rs2_8).truncate 8))
      1 (imm.truncate 32) =
    packUop op rd8 rs1_8 rs2_8 imm := by
  have htr : ∀ n < 256, ((BitVec.ofNat 64 n).truncate 8).zeroExtend 64 = BitVec.ofNat 64 n := by
    intro n hn; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
  unfold replaceWord32 replaceByte packUop
  simp only [htr op h0, htr rd8 h1, htr rs1_8 h2, htr rs2_8 h3,
    Nat.mod_eq_of_lt h0, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt h3]
  have b_hi : ∀ n < 256, ∀ i, 8 ≤ i → Nat.testBit n i = false := fun n hn i hi =>
    Nat.testBit_lt_two_pow (lt_of_lt_of_le hn (Nat.pow_le_pow_right (by decide : 0 < 2) hi))
  have h255 : ∀ k < 64, Nat.testBit 255 k = decide (k < 8) := by decide +kernel
  have h32m : ∀ k < 64, Nat.testBit 4294967295 k = decide (k < 32) := by decide +kernel
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft,
    BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_ofNat, hi, decide_true,
    Bool.true_and, Nat.zero_mul, Nat.one_mul, Nat.sub_zero,
    show 2 * 8 = 16 from rfl, show 3 * 8 = 24 from rfl]
  rw [h255 i hi, h255 (i - 8) (by omega), h255 (i - 16) (by omega),
      h255 (i - 24) (by omega), h32m (i - 32) (by omega)]
  by_cases h8 : i < 8
  · simp [h8, show ¬(16 ≤ i) by omega, show ¬(24 ≤ i) by omega, show ¬(32 ≤ i) by omega,
      show i - 8 < 64 by omega, show i - 16 < 64 by omega, show i - 24 < 64 by omega, show i - 32 < 64 by omega,
      show i < 16 by omega, show i < 24 by omega, show i < 32 by omega]
  · by_cases h16 : i < 16
    · simp [h8, h16, show i - 8 < 8 by omega, show i - 8 < 64 by omega, show i < 24 by omega, show i < 32 by omega,
        b_hi op h0 i (by omega)]
    · by_cases h24 : i < 24
      · simp [h8, h16, h24, show i - 16 < 8 by omega, show i - 16 < 64 by omega, show i < 32 by omega,
          b_hi op h0 i (by omega), b_hi rd8 h1 (i - 8) (by omega)]
      · by_cases h32 : i < 32
        · simp [h8, h16, h24, h32, show i - 24 < 8 by omega, show i - 24 < 64 by omega,
            b_hi op h0 i (by omega), b_hi rd8 h1 (i - 8) (by omega), b_hi rs1_8 h2 (i - 16) (by omega)]
        · simp [h8, h16, h24, h32, show i - 32 < 32 by omega, show i - 32 < 64 by omega,
            b_hi op h0 i (by omega), b_hi rd8 h1 (i - 8) (by omega), b_hi rs1_8 h2 (i - 16) (by omega),
            b_hi rs2_8 h3 (i - 24) (by omega)]

private theorem bv_succ_add_neg1 (k : Nat) :
    BitVec.ofNat 64 (k + 1) + 0xffffffffffffffff#64 = BitVec.ofNat 64 k := by
  rw [show (0xffffffffffffffff#64 : Word) = -1#64 from by decide,
      BitVec.ofNat_add, BitVec.add_assoc,
      show BitVec.ofNat 64 1 + (-1#64) = 0#64 from by decide, BitVec.add_zero]

private theorem bv_ofNat_bne_zero {k : Nat} (hk0 : k ≠ 0) (hklt : k < 2 ^ 64) :
    (BitVec.ofNat 64 k != 0#64) = true := by
  rw [bne_iff_ne]
  intro heq
  have h := congrArg BitVec.toNat heq
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hklt] at h
  exact hk0 h

private theorem byte_and_1 :
    ∀ n < 256, (BitVec.ofNat 64 n &&& 1#64) = BitVec.ofNat 64 (n % 2) := by
  intro n hn
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : n < 2 ^ 64), show (1 : Nat) % 2 ^ 64 = 1 from rfl,
      Nat.and_one_is_mod, Nat.mod_eq_of_lt (by omega : n % 2 < 2 ^ 64)]

private theorem byte_flag_eq0 :
    ∀ n < 256, ∀ mask ∈ [1, 2, 4, 8, 16, 32, 64, 96, 128],
      ((BitVec.ofNat 64 n &&& BitVec.ofNat 64 mask) == 0#64) = decide ((n &&& mask) = 0) := by
  intro n hn mask hm
  have hmlt : mask < 256 := by simp at hm; omega
  have hto : (BitVec.ofNat 64 n &&& BitVec.ofNat 64 mask).toNat = n &&& mask := by
    simp only [BitVec.toNat_and, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : n < 2 ^ 64), Nat.mod_eq_of_lt (by omega : mask < 2 ^ 64)]
  by_cases h : (n &&& mask) = 0
  · rw [decide_eq_true h, beq_iff_eq]
    apply BitVec.eq_of_toNat_eq; rw [hto, h]; rfl
  · rw [decide_eq_false h, beq_eq_false_iff_ne]
    intro heq; exact h (hto.symm.trans (congrArg BitVec.toNat heq))

private theorem byte_flag_ne0 :
    ∀ n < 256, ∀ mask ∈ [1, 2, 4, 8, 16, 32, 64, 96, 128],
      ((BitVec.ofNat 64 n &&& BitVec.ofNat 64 mask) != 0#64) = decide ((n &&& mask) ≠ 0) := by
  intro n hn mask hm
  rw [bne, byte_flag_eq0 n hn mask hm]
  cases h : decide ((n &&& mask) = 0) <;> simp_all

private theorem byte_and_96_val (n : Nat) (hn : n < 256) :
    (BitVec.ofNat 64 n &&& 96#64) = BitVec.ofNat 64 (n &&& 96) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : n < 2 ^ 64), show (96 : Nat) % 2 ^ 64 = 96 from rfl]
  have hle : n &&& 96 < 2 ^ 64 := by have := Nat.and_le_right (n := n) (m := 96); omega
  rw [Nat.mod_eq_of_lt hle]

private theorem mode_and_96_cases (n : Nat) (hn : n < 256) :
    (n &&& 96) = 0 ∨ (n &&& 96) = 32 ∨ (n &&& 96) = 64 ∨ (n &&& 96) = 96 := by
  interval_cases n <;> decide


private theorem append_bit_nat {acc bit : Nat} (hbit : bit < 2) (hacc : acc * 2 + bit < 2 ^ 64) :
    ((BitVec.ofNat 64 acc <<< 1) ||| BitVec.ofNat 64 bit) = BitVec.ofNat 64 (acc * 2 + bit) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  have hacc_mod : acc % 2 ^ 64 * 2 % 2 ^ 64 = acc * 2 := by omega
  rw [hacc_mod, Nat.mod_eq_of_lt (by omega : bit < 2 ^ 64)]
  have hbit_eq : bit = 0 ∨ bit = 1 := by omega
  rcases hbit_eq with rfl | rfl
  · simp only [Nat.or_zero, Nat.add_zero]; omega
  · have : (acc * 2) ||| 1 = acc * 2 + 1 := by
      apply Nat.eq_of_testBit_eq; intro i
      rw [Nat.testBit_or]
      cases i with
      | zero => simp [Nat.testBit_zero]
      | succ j =>
        have h1s : Nat.testBit 1 (j + 1) = false := by
          simp [Nat.testBit, Nat.shiftRight_eq_div_pow]
          have : 2 ^ (j + 1) ≥ 2 := by
            have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (Nat.succ_le_succ (Nat.zero_le j))
            simpa using this
          rw [Nat.div_eq_of_lt (by omega)]
        rw [h1s, Bool.or_false, Nat.testBit_succ, Nat.testBit_succ]
        rw [show (acc * 2 + 1) / 2 = acc by omega, show (acc * 2) / 2 = acc by omega]
    omega

theorem uops_slot_ne_outside (idx : Nat) (hi : idx < N_UOPS) {a : Word}
    (ha : a.toNat < VM_LO ∨ 0xf825d0 ≤ a.toNat) :
    a ≠ VM_UOPS + BitVec.ofNat 64 (8 * idx) := by
  intro h; subst h
  simp only [VM_UOPS, VM_LO, N_UOPS, BitVec.toNat_add, BitVec.toNat_ofNat] at ha hi; omega

theorem uops_slot_ne_blob (idx : Nat) (hi : idx < N_UOPS) (k : Nat) (hk : k < vmKgData.length) :
    alignToDword (BitVec.ofNat 64 (VM_DATA_BASE + k)) ≠ VM_UOPS + BitVec.ofNat 64 (8 * idx) := by
  intro h
  have hlen : vmKgData.length = 2624 := vmKgData_len
  have h1 := alignToDword_toNat (BitVec.ofNat 64 (VM_DATA_BASE + k))
  have h2 := congrArg BitVec.toNat h
  simp only [VM_DATA_BASE, VM_UOPS, N_UOPS, BitVec.toNat_add, BitVec.toNat_ofNat] at h1 h2 hi
  omega

theorem uops_slot_ne_earlier (idx i : Nat) (hi : i < idx) (hlt : idx < N_UOPS) :
    VM_UOPS + BitVec.ofNat 64 (8 * i) ≠ VM_UOPS + BitVec.ofNat 64 (8 * idx) := by
  intro h
  have hto := congrArg BitVec.toNat h
  simp only [VM_UOPS, N_UOPS, BitVec.toNat_add, BitVec.toNat_ofNat] at hto hlt
  omega

theorem uops_slot_ne_later (idx i : Nat) (hi : idx < i) (hlt : i < N_UOPS) :
    VM_UOPS + BitVec.ofNat 64 (8 * i) ≠ VM_UOPS + BitVec.ofNat 64 (8 * idx) := by
  intro h
  have hto := congrArg BitVec.toNat h
  simp only [VM_UOPS, N_UOPS, BitVec.toNat_add, BitVec.toNat_ofNat] at hto hlt
  omega

/-! ### Boot unpacker invariants -/

def BlobAt (h : MachineState) : Prop :=
  ∀ k (hk : k < vmKgData.length), h.getByte (BitVec.ofNat 64 (VM_DATA_BASE + k)) = vmKgData[k]'hk

theorem BlobAt.of_mem_eq {h h' : MachineState} (hb : BlobAt h)
    (hm : ∀ a, h'.getMem a = h.getMem a) : BlobAt h' := by
  intro k hk; unfold MachineState.getByte; rw [hm]; exact hb k hk

theorem BlobAt.of_set_uop {h h' : MachineState} {idx : Nat} (hb : BlobAt h) (hi : idx < N_UOPS)
    (hm : ∀ a, a ≠ VM_UOPS + BitVec.ofNat 64 (8 * idx) → h'.getMem a = h.getMem a) : BlobAt h' := by
  intro k hk
  unfold MachineState.getByte
  rw [hm _ (uops_slot_ne_blob idx hi k hk)]
  exact hb k hk

structure BitStAt (h : MachineState) (st : BitSt) : Prop where
  posLe : st.pos ≤ vmKgData.length
  bsEq  : st.bytes = vmKgData.drop st.pos
  bufLt : st.buf < 256
  remLe : st.rem ≤ 8
  s2    : h.getReg .x18 = BitVec.ofNat 64 (VM_DATA_BASE + st.pos)
  s3    : h.getReg .x19 = BitVec.ofNat 64 st.buf
  s4    : h.getReg .x20 = BitVec.ofNat 64 st.rem

def RbitPreserved (h h' : MachineState) : Prop :=
  ∀ r : Reg, r ≠ .x5 → r ≠ .x11 → r ≠ .x18 → r ≠ .x19 → r ≠ .x20 → h'.getReg r = h.getReg r

def BootRegsPreserved (h h' : MachineState) : Prop :=
  h'.getReg .x2 = h.getReg .x2 ∧
  h'.getReg .x8 = h.getReg .x8 ∧
  h'.getReg .x9 = h.getReg .x9 ∧
  h'.getReg .x16 = h.getReg .x16 ∧
  h'.getReg .x24 = h.getReg .x24 ∧
  h'.getReg .x25 = h.getReg .x25

theorem BootRegsPreserved.trans {a b c : MachineState}
    (h1 : BootRegsPreserved a b) (h2 : BootRegsPreserved b c) : BootRegsPreserved a c :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1,
   h2.2.2.2.1.trans h1.2.2.2.1, h2.2.2.2.2.1.trans h1.2.2.2.2.1,
   h2.2.2.2.2.2.trans h1.2.2.2.2.2⟩

structure BootInv (h h0 : MachineState) (acc : List Word) (st : BitSt) : Prop where
  lenLe    : acc.length ≤ N_UOPS
  sp       : h.getReg .x2  = BitVec.ofNat 64 VM_DATA_BASE
  s0       : h.getReg .x8  = VM_UOPS + BitVec.ofNat 64 (8 * acc.length)
  s1       : h.getReg .x9  = VM_UOPS + BitVec.ofNat 64 (8 * N_UOPS)
  bs       : BitStAt h st
  blob     : BlobAt h
  uops     : ∀ i (hi : i < acc.length),
    h.getMem (VM_UOPS + BitVec.ofNat 64 (8 * i)) = acc.reverse[i]'(by rw [List.length_reverse]; exact hi)
  zeroTail : ∀ i, acc.length ≤ i → i < N_UOPS →
    h.getMem (VM_UOPS + BitVec.ofNat 64 (8 * i)) = 0#64
  outM     : ∀ a : Word, (a.toNat < VM_LO ∨ 0xf825d0 ≤ a.toNat) → h.getMem a = h0.getMem a

/-! ### 1. `read_bit` (`PV 60 .. PV 69`): shifts next bit into `x11`, returns via `x28` -/

theorem step_read_bit {h : MachineState} {st st' : BitSt} {bit : Nat} {retpc : Word}
    (hblob : BlobAt h) (hbs : BitStAt h st)
    (hcall : readBit st = some (bit, st'))
    (hpc : h.pc = PC_READ_BIT)
    (ht3 : h.getReg .x28 = retpc)
    (hret : (retpc &&& 0xfffffffffffffffe#64) = retpc) :
    ∃ h' k, k ≤ 10 ∧ Steps emuKeygenImage h k k h' ∧
      h'.pc = retpc ∧
      h'.getReg .x5 = BitVec.ofNat 64 bit ∧
      h'.getReg .x11 = ((h.getReg .x11 <<< 1) ||| BitVec.ofNat 64 bit) ∧
      bit < 2 ∧
      BitStAt h' st' ∧ RbitPreserved h h' ∧ (∀ a, h'.getMem a = h.getMem a) := by
  have st_chk := vmBlk b_rbit_chk (by decide) h hpc trivial
  set h1 := b_rbit_chk.res.toState h
  unfold readBit at hcall
  by_cases hrem0 : st.rem = 0
  · simp only [hrem0, ↓reduceIte] at hcall
    cases hbytes : st.bytes with
    | nil => rw [hbytes] at hcall; cases hcall
    | cons b bs =>
      rw [hbytes] at hcall
      simp only [Option.some.injEq, Prod.mk.injEq] at hcall
      obtain ⟨rfl, rfl⟩ := hcall
      have hpos_lt : st.pos < vmKgData.length := by
        have hlen := congrArg List.length (hbs.bsEq.symm.trans hbytes)
        simp only [List.length_drop, List.length_cons] at hlen; omega
      have hb_eq : b = vmKgData[st.pos]'hpos_lt := by
        have h0 := congrArg (fun l => l[0]?) (hbs.bsEq.symm.trans hbytes)
        simp only [List.getElem?_drop, Nat.add_zero, List.getElem?_eq_getElem hpos_lt,
          List.getElem?_cons_zero, Option.some.injEq] at h0
        exact h0.symm
      have hbs_eq : bs = vmKgData.drop (st.pos + 1) := by
        have htl := congrArg List.tail (hbs.bsEq.symm.trans hbytes)
        simp only [List.tail_cons] at htl
        have hdrop : ∀ (l : List Byte) (n : Nat), (l.drop n).tail = l.drop (n + 1) := by
          intro l n; induction n generalizing l with
          | zero => cases l <;> rfl
          | succ n ih => cases l with | nil => rfl | cons _ t => exact ih t
        rw [hdrop] at htl; exact htl.symm
      have h1_pc : h1.pc = PV 57 := by
        simp only [h1, Result.toState_pc, b_rbit_chk.res, E.eval, BinOp.eval, CmpOp.eval]
        simp only [hbs.s4, hrem0]; decide
      have hf_lbu : fetch emuKeygenImage h1 = some (.base (.LBU .x19 .x18 0#12)) := by
        rw [vm_fetch_word 57 0x00094983#32 (by decide) h1 h1_pc]; rfl
      have h1_s2 : h1.getReg .x18 = BitVec.ofNat 64 (VM_DATA_BASE + st.pos) := hbs.s2
      have hv_lbu : accessValid (h1.getReg .x18 + signExtend12 0#12) 1 = true := by
        rw [h1_s2, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
        exact blob_addr_valid st.pos hpos_lt
      have st_lbu := Steps_of_lbu hf_lbu hv_lbu
      set h2 := (h1.setReg .x19 ((h1.getByte (h1.getReg .x18 + signExtend12 0#12)).zeroExtend 64)).setPC (h1.pc + 4#64)
      have h2_pc : h2.pc = PV 58 := by
        change h1.pc + 4#64 = PV 58; rw [h1_pc]; decide
      have h2_s3 : h2.getReg .x19 = BitVec.ofNat 64 b.toNat := by
        have hg : h2.getReg .x19 = (h1.getByte (h1.getReg .x18 + signExtend12 0#12)).zeroExtend 64 := by
          simp [h2, MachineState.getReg_setPC, MachineState.getReg_setReg_eq]
        rw [hg, h1_s2, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
        have hgetb : h1.getByte (BitVec.ofNat 64 (VM_DATA_BASE + st.pos)) = b := by
          rw [hb_eq]; exact (hblob.of_mem_eq (h' := h1) (fun _ => rfl)) st.pos hpos_lt
        rw [hgetb]; apply BitVec.eq_of_toNat_eq
        simp [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth]
      have st_ref := vmBlk b_rbit_refill (by decide) h2 h2_pc trivial
      set h3 := b_rbit_refill.res.toState h2
      have h3_pc : h3.pc = PC_RBIT_OK := rfl
      have st_ok := vmBlk b_rbit_ok (by decide) h3 h3_pc trivial
      set h4 := b_rbit_ok.res.toState h3
      have hb_lt : b.toNat < 256 := b.isLt
      have h3_s2 : h3.getReg .x18 = BitVec.ofNat 64 (VM_DATA_BASE + (st.pos + 1)) := by
        change h2.getReg .x18 + 1#64 = _
        have h2_s2 : h2.getReg .x18 = BitVec.ofNat 64 (VM_DATA_BASE + st.pos) := by
          simpa [h2, MachineState.setPC, MachineState.setReg, MachineState.getReg] using h1_s2
        rw [h2_s2]; apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat, VM_DATA_BASE]
        rw [vmKgData_len] at hpos_lt; omega
      have h3_s3 : h3.getReg .x19 = BitVec.ofNat 64 b.toNat := h2_s3
      have h3_s4 : h3.getReg .x20 = 8#64 := rfl
      have h3_t3 : h3.getReg .x28 = retpc := by
        change h2.getReg .x28 = retpc
        have h1_t3 : h1.getReg .x28 = retpc := ht3
        simpa [h2, MachineState.setPC, MachineState.setReg, MachineState.getReg] using h1_t3
      have h3_a1 : h3.getReg .x11 = h.getReg .x11 := by
        change h2.getReg .x11 = h.getReg .x11
        have h1_a1 : h1.getReg .x11 = h.getReg .x11 := rfl
        simpa [h2, MachineState.setPC, MachineState.setReg, MachineState.getReg] using h1_a1
      have hand1 : (BitVec.ofNat 64 b.toNat &&& 1#64) = BitVec.ofNat 64 (b.toNat % 2) :=
        byte_and_1 b.toNat hb_lt
      have hshr1 : (BitVec.ofNat 64 b.toNat >>> ((1#64 : Word).toNat % 64)) = BitVec.ofNat 64 (b.toNat / 2) := by
        have : ((1#64 : Word).toNat % 64) = 1 := by decide
        rw [this]; apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat]; omega
      refine ⟨h4, 10, by decide,
        Steps.of_eq (((st_chk.trans st_lbu).trans st_ref).trans st_ok)
          (by dsimp only [b_rbit_chk.res, b_rbit_refill.res, b_rbit_ok.res])
          (by dsimp only [b_rbit_chk.res, b_rbit_refill.res, b_rbit_ok.res]),
        ?_, ?_, ?_, by omega,
        { posLe := by dsimp only; omega, bsEq := hbs_eq, bufLt := by dsimp only; omega, remLe := by dsimp only; decide,
          s2 := h3_s2,
          s3 := by change (h3.getReg .x19 >>> ((1#64 : Word).toNat % 64)) = _; rw [h3_s3, hshr1],
          s4 := by change h3.getReg .x20 + 0xffffffffffffffff#64 = 7#64; rw [h3_s4]; decide },
        fun r h5 h11 h18 h19 h20 => by
          cases r <;> first
            | exact absurd rfl h5 | exact absurd rfl h11 | exact absurd rfl h18
            | exact absurd rfl h19 | exact absurd rfl h20 | rfl,
        fun _ => rfl⟩
      · change (h3.getReg .x28 &&& 0xfffffffffffffffe#64) = retpc
        rw [h3_t3]; exact hret
      · change (h3.getReg .x19 &&& 1#64) = BitVec.ofNat 64 (b.toNat % 2)
        rw [h3_s3, hand1]
      · change ((h3.getReg .x11 <<< ((1#64 : Word).toNat % 64)) ||| (h3.getReg .x19 &&& 1#64)) = _
        rw [h3_a1, h3_s3, hand1]; rfl
  · simp only [hrem0, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hcall
    obtain ⟨rfl, rfl⟩ := hcall
    have hrem_nz : (BitVec.ofNat 64 st.rem != 0#64) = true :=
      bv_ofNat_bne_zero hrem0 (by have := hbs.remLe; omega)
    have h1_pc : h1.pc = PC_RBIT_OK := by
      simp only [h1, Result.toState_pc, b_rbit_chk.res, E.eval, BinOp.eval, CmpOp.eval]
      simp only [hbs.s4, hrem_nz]; decide
    have st_ok := vmBlk b_rbit_ok (by decide) h1 h1_pc trivial
    set h4 := b_rbit_ok.res.toState h1
    have hand1 : (BitVec.ofNat 64 st.buf &&& 1#64) = BitVec.ofNat 64 (st.buf % 2) :=
      byte_and_1 st.buf hbs.bufLt
    have hshr1 : (BitVec.ofNat 64 st.buf >>> ((1#64 : Word).toNat % 64)) = BitVec.ofNat 64 (st.buf / 2) := by
      have := hbs.bufLt; have : ((1#64 : Word).toNat % 64) = 1 := by decide
      rw [this]; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat]; omega
    have hsub1 : BitVec.ofNat 64 st.rem + 0xffffffffffffffff#64 = BitVec.ofNat 64 (st.rem - 1) := by
      have := hbs.remLe; interval_cases st.rem <;> first | exact absurd rfl hrem0 | decide
    refine ⟨h4, 7, by decide,
      Steps.of_eq (st_chk.trans st_ok)
        (by dsimp only [b_rbit_chk.res, b_rbit_ok.res])
        (by dsimp only [b_rbit_chk.res, b_rbit_ok.res]),
      ?_, ?_, ?_, by omega,
      { posLe := hbs.posLe, bsEq := hbs.bsEq, bufLt := by dsimp only; have := hbs.bufLt; omega,
        remLe := by dsimp only; have := hbs.remLe; omega,
        s2 := hbs.s2,
        s3 := by change (h.getReg .x19 >>> ((1#64 : Word).toNat % 64)) = _; rw [hbs.s3, hshr1],
        s4 := by change h.getReg .x20 + 0xffffffffffffffff#64 = _; rw [hbs.s4, hsub1] },
      fun r h5 h11 h18 h19 h20 => by
        cases r <;> first
          | exact absurd rfl h5 | exact absurd rfl h11 | exact absurd rfl h18
          | exact absurd rfl h19 | exact absurd rfl h20 | rfl,
      fun _ => rfl⟩
    · change (h.getReg .x28 &&& 0xfffffffffffffffe#64) = retpc
      rw [ht3]; exact hret
    · change (h.getReg .x19 &&& 1#64) = BitVec.ofNat 64 (st.buf % 2)
      rw [hbs.s3, hand1]
    · change ((h.getReg .x11 <<< ((1#64 : Word).toNat % 64)) ||| (h.getReg .x19 &&& 1#64)) = _
      rw [hbs.s3, hand1]; rfl

/-! ### 2. `read_bits` (`PV 70 .. PV 75`): count in `x10` (`k ≥ 1`), result in `x10` -/

theorem readBitsAux_lt : ∀ k acc st val st',
    readBitsAux k acc st = some (val, st') → val < (acc + 1) * 2 ^ k := by
  intro k
  induction k with
  | zero => intro acc st val st' h; simp [readBitsAux] at h; omega
  | succ k ih =>
    intro acc st val st' h
    unfold readBitsAux at h
    cases hr : readBit st with
    | none => rw [hr] at h; cases h
    | some p =>
      rcases p with ⟨bit, st1⟩
      rw [hr] at h; simp only [Bind.bind, Option.bind_some] at h
      have hbit : bit < 2 := by
        unfold readBit at hr
        by_cases h0 : st.rem = 0
        · simp only [h0, ↓reduceIte] at hr
          cases hb : st.bytes with
          | nil => rw [hb] at hr; cases hr
          | cons b bs => rw [hb] at hr; simp only [Option.some.injEq, Prod.mk.injEq] at hr; omega
        · simp only [h0, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hr; omega
      have hlt := ih (acc * 2 + bit) st1 val st' h
      have hpow : (acc * 2 + bit + 1) * 2 ^ k ≤ (acc + 1) * 2 ^ (k + 1) := by
        rw [Nat.pow_succ]; nlinarith
      omega

theorem step_read_bits_aux :
    ∀ k (_hk : 0 < k) (_hklt : k < 64) (acc : Nat) (_hacc : acc < 2 ^ (64 - k))
      {h : MachineState} {st st' : BitSt} {val : Nat},
      BlobAt h → BitStAt h st →
      readBitsAux k acc st = some (val, st') →
      h.pc = PC_RB_LP →
      h.getReg .x10 = BitVec.ofNat 64 k →
      h.getReg .x11 = BitVec.ofNat 64 acc →
      ∃ h' steps, steps ≤ 13 * k ∧ Steps emuKeygenImage h steps steps h' ∧
        h'.pc = PV 70 ∧
        h'.getReg .x11 = BitVec.ofNat 64 val ∧
        h'.getReg .x1 = h.getReg .x1 ∧
        val < (acc + 1) * 2 ^ k ∧
        BitStAt h' st' ∧ BootRegsPreserved h h' ∧ h'.getReg .x13 = h.getReg .x13 ∧ (∀ a, h'.getMem a = h.getMem a) := by
  intro k
  induction k with
  | zero => intro hk; omega
  | succ k ih =>
    intro _ hklt acc hacc h st st' val hblob hbs hcall hpc ha0 ha1
    unfold readBitsAux at hcall
    cases hrb : readBit st with
    | none => rw [hrb] at hcall; cases hcall
    | some p =>
      rcases p with ⟨bit, st1⟩
      rw [hrb] at hcall; simp only [Bind.bind, Option.bind_some] at hcall
      have st_call := vmBlk b_rb_call (by decide) h hpc trivial
      set h1 := b_rb_call.res.toState h
      have h1_bs : BitStAt h1 st :=
        { posLe := hbs.posLe, bsEq := hbs.bsEq, bufLt := hbs.bufLt, remLe := hbs.remLe,
          s2 := hbs.s2, s3 := hbs.s3, s4 := hbs.s4 }
      obtain ⟨h2, krb, hkrb, st_rb, h2_pc, _, h2_a1_raw, hbit, h2_bs, h2_pres, h2_mem⟩ :=
        step_read_bit (retpc := PV 68) (hblob.of_mem_eq (h' := h1) (fun _ => rfl)) h1_bs hrb rfl rfl (by decide)
      have hacc_lt : acc * 2 + bit < 2 ^ 64 := by
        have hpow : 2 ^ (64 - (k + 1)) * 2 ≤ 2 ^ 64 := by
          have : 64 - (k + 1) + 1 ≤ 64 := by omega
          calc 2 ^ (64 - (k + 1)) * 2 = 2 ^ (64 - (k + 1) + 1) := (Nat.pow_succ _ _).symm
            _ ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) this
        omega
      have h2_a1 : h2.getReg .x11 = BitVec.ofNat 64 (acc * 2 + bit) := by
        rw [h2_a1_raw]
        change ((h.getReg .x11 <<< 1) ||| BitVec.ofNat 64 bit) = _
        rw [ha1]
        exact append_bit_nat hbit hacc_lt
      have h2_a0 : h2.getReg .x10 = BitVec.ofNat 64 (k + 1) :=
        (h2_pres .x10 (by decide) (by decide) (by decide) (by decide) (by decide)).trans ha0
      have st_step := vmBlk b_rb_step (by decide) h2 h2_pc trivial
      set h3 := b_rb_step.res.toState h2
      have h3_a0 : h3.getReg .x10 = BitVec.ofNat 64 k := by
        change h2.getReg .x10 + 0xffffffffffffffff#64 = _
        rw [h2_a0, bv_succ_add_neg1]
      have h3_a1 : h3.getReg .x11 = BitVec.ofNat 64 (acc * 2 + bit) := h2_a1
      have h3_ra : h3.getReg .x1 = h.getReg .x1 :=
        h2_pres .x1 (by decide) (by decide) (by decide) (by decide) (by decide)
      have h3_a3 : h3.getReg .x13 = h.getReg .x13 :=
        h2_pres .x13 (by decide) (by decide) (by decide) (by decide) (by decide)
      have h3_boot : BootRegsPreserved h h3 :=
        ⟨h2_pres .x2 (by decide) (by decide) (by decide) (by decide) (by decide),
         h2_pres .x8 (by decide) (by decide) (by decide) (by decide) (by decide),
         h2_pres .x9 (by decide) (by decide) (by decide) (by decide) (by decide),
         h2_pres .x16 (by decide) (by decide) (by decide) (by decide) (by decide),
         h2_pres .x24 (by decide) (by decide) (by decide) (by decide) (by decide),
         h2_pres .x25 (by decide) (by decide) (by decide) (by decide) (by decide)⟩
      have h3_bs : BitStAt h3 st1 :=
        { posLe := h2_bs.posLe, bsEq := h2_bs.bsEq, bufLt := h2_bs.bufLt, remLe := h2_bs.remLe,
          s2 := h2_bs.s2, s3 := h2_bs.s3, s4 := h2_bs.s4 }
      have h3_mem : ∀ a, h3.getMem a = h.getMem a := h2_mem
      have h3_blob : BlobAt h3 := hblob.of_mem_eq h3_mem
      by_cases hk0 : k = 0
      · subst hk0
        simp only [readBitsAux, Option.some.injEq, Prod.mk.injEq] at hcall
        obtain ⟨rfl, rfl⟩ := hcall
        have h3_pc : h3.pc = PV 70 := by
          simp only [h3, Result.toState_pc, b_rb_step.res, E.eval, BinOp.eval, CmpOp.eval]
          simp only [show h2.getReg .x10 + 0xffffffffffffffff#64 = 0#64 from h3_a0]; decide
        exact ⟨h3, 1 + krb + 2, by omega,
          Steps.of_eq ((st_call.trans st_rb).trans st_step)
            (by dsimp only [b_rb_call.res, b_rb_step.res])
            (by dsimp only [b_rb_call.res, b_rb_step.res]),
          h3_pc, h3_a1, h3_ra, by omega, h3_bs, h3_boot, h3_a3, h3_mem⟩
      · have hnz : (BitVec.ofNat 64 k != 0#64) = true := bv_ofNat_bne_zero hk0 (by omega)
        have h3_pc : h3.pc = PC_RB_LP := by
          simp only [h3, Result.toState_pc, b_rb_step.res, E.eval, BinOp.eval, CmpOp.eval]
          simp only [show h2.getReg .x10 + 0xffffffffffffffff#64 = BitVec.ofNat 64 k from h3_a0, hnz]; decide
        have hacc' : acc * 2 + bit < 2 ^ (64 - k) := by
          have hpow : 2 ^ (64 - k) = 2 ^ (64 - (k + 1)) * 2 := by
            rw [show 64 - k = (64 - (k + 1)) + 1 by omega, Nat.pow_succ]
          omega
        obtain ⟨h4, ktail, hktail, st_tail, h4_pc, h4_a1, h4_ra, hval_lt, h4_bs, h4_boot, h4_a3, h4_mem⟩ :=
          ih (by omega) (by omega) (acc * 2 + bit) hacc' h3_blob h3_bs hcall h3_pc h3_a0 h3_a1
        have hval_lt' : val < (acc + 1) * 2 ^ (k + 1) := by
          have hpow : (acc * 2 + bit + 1) * 2 ^ k ≤ (acc + 1) * 2 ^ (k + 1) := by
            rw [Nat.pow_succ]; nlinarith
          omega
        exact ⟨h4, 1 + krb + 2 + ktail, by omega,
          Steps.of_eq (((st_call.trans st_rb).trans st_step).trans st_tail)
            (by dsimp only [b_rb_call.res, b_rb_step.res])
            (by dsimp only [b_rb_call.res, b_rb_step.res]),
          h4_pc, h4_a1, h4_ra.trans h3_ra, hval_lt', h4_bs,
          h3_boot.trans h4_boot, h4_a3.trans h3_a3, fun a => (h4_mem a).trans (h3_mem a)⟩

theorem step_read_bits {h : MachineState} {k val : Nat} {st st' : BitSt} {retpc : Word}
    (hk0 : 0 < k) (hklt : k < 64)
    (hblob : BlobAt h) (hbs : BitStAt h st)
    (hcall : readBits k st = some (val, st'))
    (hpc : h.pc = PC_READ_BITS)
    (ha0 : h.getReg .x10 = BitVec.ofNat 64 k)
    (hra : h.getReg .x1 = retpc)
    (hret : (retpc &&& 0xfffffffffffffffe#64) = retpc) :
    ∃ h' steps, steps ≤ 13 * k + 3 ∧ Steps emuKeygenImage h steps steps h' ∧
      h'.pc = retpc ∧
      h'.getReg .x11 = BitVec.ofNat 64 val ∧
      val < 2 ^ k ∧
      BitStAt h' st' ∧ BootRegsPreserved h h' ∧ h'.getReg .x13 = h.getReg .x13 ∧ (∀ a, h'.getMem a = h.getMem a) := by
  have st_init := vmBlk b_rb_init (by decide) h hpc trivial
  set h1 := b_rb_init.res.toState h
  have h1_bs : BitStAt h1 st :=
    { posLe := hbs.posLe, bsEq := hbs.bsEq, bufLt := hbs.bufLt, remLe := hbs.remLe,
      s2 := hbs.s2, s3 := hbs.s3, s4 := hbs.s4 }
  have h0_lt : 0 < 2 ^ (64 - k) := Nat.two_pow_pos _
  obtain ⟨h2, kloop, hkloop, st_lp, h2_pc, h2_a1, h2_ra, hval_lt, h2_bs, h2_boot, h2_a3, h2_mem⟩ :=
    step_read_bits_aux k hk0 hklt 0 h0_lt (hblob.of_mem_eq (h' := h1) (fun _ => rfl)) h1_bs hcall rfl ha0 rfl
  have st_ret := vmBlk b_rb_ret (by decide) h2 h2_pc trivial
  set h3 := b_rb_ret.res.toState h2
  refine ⟨h3, 1 + kloop + 1, by omega,
    Steps.of_eq ((st_init.trans st_lp).trans st_ret)
      (by dsimp only [b_rb_init.res, b_rb_ret.res])
      (by dsimp only [b_rb_init.res, b_rb_ret.res]),
    ?_, ?_, by simpa using hval_lt,
    { posLe := h2_bs.posLe, bsEq := h2_bs.bsEq, bufLt := h2_bs.bufLt, remLe := h2_bs.remLe,
      s2 := h2_bs.s2, s3 := h2_bs.s3, s4 := h2_bs.s4 },
    h2_boot, h2_a3, h2_mem⟩
  · change (h2.getReg .x1 &&& 0xfffffffffffffffe#64) = retpc
    have h1_ra : h1.getReg .x1 = retpc := hra
    rw [h2_ra, h1_ra]; exact hret
  · change h2.getReg .x11 = _; exact h2_a1

/-! ### 3. `huff_dec` (`PV 72 .. PV 83`) & `huff_reg` (`PV 71`) -/

private def sumBytes : List Byte → Nat
  | [] => 0
  | b :: bs => b.toNat + sumBytes bs

theorem step_huff_dec_aux (ordOnly : Bool) (tblOff tblLen : Nat)
    (htbl_end : tblOff + tblLen ≤ vmKgData.length)
    (htbl_hdr : MAX_HLEN ≤ tblLen)
    (hord_valid : ordOnly = true → tblOff + 7 + 256 ≤ vmKgData.length) :
    ∀ (cnts : List Byte) (step code idx : Nat)
      {h : MachineState} {st st' : BitSt} {sym : Nat} {retpc : Word},
      step + cnts.length = huffLevels ordOnly →
      cnts = ((vmKgData.drop tblOff).take (huffLevels ordOnly)).drop step →
      idx + sumBytes cnts ≤ 256 →
      code < 2 ^ step →
      BlobAt h → BitStAt h st →
      huffDecAux ordOnly (((vmKgData.drop tblOff).take tblLen).drop 7) cnts code idx st = some (sym, st') →
      h.pc = PC_HD_LP →
      h.getReg .x10 = BitVec.ofNat 64 (VM_DATA_BASE + tblOff + step) →
      h.getReg .x11 = BitVec.ofNat 64 code →
      h.getReg .x13 = BitVec.ofNat 64 (VM_DATA_BASE + tblOff + idx) →
      h.getReg .x1 = retpc →
      (retpc &&& 0xfffffffffffffffe#64) = retpc →
      ∃ h' steps, steps ≤ 17 * cnts.length + 6 ∧ Steps emuKeygenImage h steps steps h' ∧
        h'.pc = retpc ∧
        (if ordOnly then h'.getReg .x13 = BitVec.ofNat 64 (VM_DATA_BASE + tblOff + sym) ∧
            h'.getReg .x14 = BitVec.ofNat 64 (VM_DATA_BASE + tblOff + sym) <<< 3
         else h'.getReg .x10 = (BitVec.ofNat 8 sym).signExtend 64) ∧
        sym < 256 ∧
        BitStAt h' st' ∧ BootRegsPreserved h h' ∧ (∀ a, h'.getMem a = h.getMem a) := by
  intro cnts
  induction cnts with
  | nil =>
    intro step code idx h st st' sym retpc _ _ _ _ _ _ hcall
    simp [huffDecAux] at hcall
  | cons cb rest ih =>
    intro step code idx h st st' sym retpc hlen hcnts hsum hcode hblob hbs hcall hpc ha0 ha1 ha3 hra hret
    unfold huffDecAux at hcall
    cases hrb : readBit st with
    | none => rw [hrb] at hcall; cases hcall
    | some p =>
      rcases p with ⟨bit, st1⟩
      rw [hrb] at hcall; simp only [Bind.bind, Option.bind_some] at hcall
      have st_call := vmBlk b_hd_call (by decide) h hpc trivial
      set h1 := b_hd_call.res.toState h
      have h1_bs : BitStAt h1 st :=
        { posLe := hbs.posLe, bsEq := hbs.bsEq, bufLt := hbs.bufLt, remLe := hbs.remLe,
          s2 := hbs.s2, s3 := hbs.s3, s4 := hbs.s4 }
      obtain ⟨h2, krb, hkrb, st_rb, h2_pc, _, h2_a1_raw, hbit, h2_bs, h2_pres, h2_mem⟩ :=
        step_read_bit (retpc := PV 75) (hblob.of_mem_eq (h' := h1) (fun _ => rfl)) h1_bs hrb rfl rfl (by decide)
      have levels_le : huffLevels ordOnly ≤ MAX_HLEN := by cases ordOnly <;> decide
      have hstep_lt : step < MAX_HLEN := by simp only [List.length_cons] at hlen; omega
      have hcode_lt : code * 2 + bit < 2 ^ (step + 1) := by rw [Nat.pow_succ]; omega
      have hcode_64 : code * 2 + bit < 2 ^ 64 := by
        have : 2 ^ (step + 1) ≤ 2 ^ MAX_HLEN := Nat.pow_le_pow_right (by decide) (by omega)
        unfold MAX_HLEN at this; omega
      have h2_a1 : h2.getReg .x11 = BitVec.ofNat 64 (code * 2 + bit) := by
        rw [h2_a1_raw]
        change ((h.getReg .x11 <<< 1) ||| BitVec.ofNat 64 bit) = _
        rw [ha1]
        exact append_bit_nat hbit hcode_64
      have h2_a0 : h2.getReg .x10 = BitVec.ofNat 64 (VM_DATA_BASE + tblOff + step) :=
        (h2_pres .x10 (by decide) (by decide) (by decide) (by decide) (by decide)).trans ha0
      have h2_a3 : h2.getReg .x13 = BitVec.ofNat 64 (VM_DATA_BASE + tblOff + idx) :=
        (h2_pres .x13 (by decide) (by decide) (by decide) (by decide) (by decide)).trans ha3
      have h2_ra : h2.getReg .x1 = retpc :=
        (h2_pres .x1 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hra
      have hpos_lt : tblOff + step < vmKgData.length := by omega
      have hcb_eq : cb = vmKgData[tblOff + step]'hpos_lt := by
        have h0 := congrArg (fun l => l[0]?) hcnts
        simp only [List.getElem?_cons_zero, List.getElem?_drop, Nat.add_zero, List.getElem?_take,
          if_pos (show step < huffLevels ordOnly by simp only [List.length_cons] at hlen; omega), List.getElem?_eq_getElem hpos_lt, Option.some.injEq] at h0
        exact h0
      have hf_lbu : fetch emuKeygenImage h2 = some (.base (.LBU .x6 .x10 0#12)) := by
        rw [vm_fetch_word 75 0x00054303#32 (by decide) h2 h2_pc]; rfl
      have hv_lbu : accessValid (h2.getReg .x10 + signExtend12 0#12) 1 = true := by
        rw [h2_a0, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
        have heq : VM_DATA_BASE + tblOff + step = VM_DATA_BASE + (tblOff + step) := by omega
        rw [heq]; exact blob_addr_valid _ hpos_lt
      have st_lbu := Steps_of_lbu hf_lbu hv_lbu
      set h3 := (h2.setReg .x6 ((h2.getByte (h2.getReg .x10 + signExtend12 0#12)).zeroExtend 64)).setPC (h2.pc + 4#64)
      have h3_pc : h3.pc = PV 76 := by change h2.pc + 4#64 = PV 76; rw [h2_pc]; decide
      have h3_t1 : h3.getReg .x6 = BitVec.ofNat 64 cb.toNat := by
        have hg : h3.getReg .x6 = (h2.getByte (h2.getReg .x10 + signExtend12 0#12)).zeroExtend 64 := by
          simp [h3, MachineState.getReg_setPC, MachineState.getReg_setReg_eq]
        rw [hg, h2_a0, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
        have heq : VM_DATA_BASE + tblOff + step = VM_DATA_BASE + (tblOff + step) := by omega
        rw [heq]
        have hgetb : h2.getByte (BitVec.ofNat 64 (VM_DATA_BASE + (tblOff + step))) = cb := by
          rw [hcb_eq]; exact (hblob.of_mem_eq h2_mem) _ hpos_lt
        rw [hgetb]; apply BitVec.eq_of_toNat_eq
        simp [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth]
      have h3_a0 : h3.getReg .x10 = BitVec.ofNat 64 (VM_DATA_BASE + tblOff + step) := by
        simpa [h3, MachineState.setPC, MachineState.setReg, MachineState.getReg] using h2_a0
      have h3_a1 : h3.getReg .x11 = BitVec.ofNat 64 (code * 2 + bit) := by
        simpa [h3, MachineState.setPC, MachineState.setReg, MachineState.getReg] using h2_a1
      have h3_a3 : h3.getReg .x13 = BitVec.ofNat 64 (VM_DATA_BASE + tblOff + idx) := by
        simpa [h3, MachineState.setPC, MachineState.setReg, MachineState.getReg] using h2_a3
      have h3_ra : h3.getReg .x1 = retpc := by
        simpa [h3, MachineState.setPC, MachineState.setReg, MachineState.getReg] using h2_ra
      have h3_boot : BootRegsPreserved h h3 :=
        ⟨h2_pres .x2 (by decide) (by decide) (by decide) (by decide) (by decide),
         h2_pres .x8 (by decide) (by decide) (by decide) (by decide) (by decide),
         h2_pres .x9 (by decide) (by decide) (by decide) (by decide) (by decide),
         h2_pres .x16 (by decide) (by decide) (by decide) (by decide) (by decide),
         h2_pres .x24 (by decide) (by decide) (by decide) (by decide) (by decide),
         h2_pres .x25 (by decide) (by decide) (by decide) (by decide) (by decide)⟩
      have st_cmp := vmBlk b_hd_cmp (by decide) h3 h3_pc trivial
      set h4 := b_hd_cmp.res.toState h3
      have hcb_lt : cb.toNat < 256 := cb.isLt
      have hult_eq :
          BitVec.ult (BitVec.ofNat 64 (code * 2 + bit) - BitVec.ofNat 64 cb.toNat)
            (BitVec.ofNat 64 (VM_DATA_BASE + tblOff + idx) + BitVec.ofNat 64 cb.toNat) =
          decide (¬ code * 2 + bit < cb.toNat) := by
        have h9 : 2 ^ (step + 1) ≤ 512 := Nat.pow_le_pow_right (by decide : 0 < 2) (show step+1 ≤ 9 by unfold MAX_HLEN at hstep_lt; omega)
        rw [vmKgData_len] at htbl_end
        simp only [sumBytes] at hsum
        simp only [BitVec.ult, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, VM_DATA_BASE]
        rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
        omega
      by_cases hhit : code * 2 + bit < cb.toNat
      · -- HIT branch
        simp only [hhit, ↓reduceIte] at hcall
        have hord_lt : idx + (code * 2 + bit) < 256 := by
          simp only [sumBytes] at hsum; omega
        have h4_pc : h4.pc = PC_HD_HIT := by
          simp only [h4, Result.toState_pc, b_hd_cmp.res, E.eval, BinOp.eval, CmpOp.eval]
          simp only [h3_a1, h3_t1, h3_a3, hult_eq, decide_eq_false (not_not.mpr hhit)]; decide
        have st_hit := vmBlk b_hd_hit (by decide) h4 h4_pc trivial
        set h5 := b_hd_hit.res.toState h4
        have h5_a3 : h5.getReg .x13 = BitVec.ofNat 64 (VM_DATA_BASE + tblOff + (idx + (code * 2 + bit))) := by
          change (h3.getReg .x13 + h3.getReg .x6) + (h3.getReg .x11 - h3.getReg .x6) = _
          have cancel : ∀ a b c : Word, a + c + (b - c) = a + b := by
            intro a b c
            rw [add_assoc,add_comm c,sub_add_cancel]
          rw [cancel]
          rw [h3_a3, h3_a1]; apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat, VM_DATA_BASE]
          rw [vmKgData_len] at htbl_end; omega
        have h5_pc : h5.pc = PV 81 := rfl
        have hf_lb : fetch emuKeygenImage h5 = some (.base (.LB .x10 .x13 7#12)) := by
          rw [vm_fetch_word 81 0x00768503#32 (by decide) h5 h5_pc]; rfl
        cases ordOnly with
        | true =>
          simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hcall
          obtain ⟨rfl, rfl⟩ := hcall
          have hsym_pos_lt : tblOff + 7 + (idx + (code * 2 + bit)) < vmKgData.length := by
            have := hord_valid rfl; omega
          have haddr_sym : h5.getReg .x13 + signExtend12 7#12 =
              BitVec.ofNat 64 (VM_DATA_BASE + (tblOff + 7 + (idx + (code * 2 + bit)))) := by
            rw [h5_a3, show signExtend12 7#12 = 7#64 from by decide]
            apply BitVec.eq_of_toNat_eq
            simp only [BitVec.toNat_add, BitVec.toNat_ofNat, VM_DATA_BASE, MAX_HLEN]
            rw [vmKgData_len] at hsym_pos_lt; omega
          have hv_lb : accessValid (h5.getReg .x13 + signExtend12 7#12) 1 = true := by
            rw [haddr_sym]; exact blob_addr_valid _ hsym_pos_lt
          have st_lb := Steps.of_lb hf_lb hv_lb
          set h6 := (h5.setReg .x10 ((h5.getByte (h5.getReg .x13 + signExtend12 7#12)).signExtend 64)).setPC (h5.pc + 4#64)
          have h6_pc : h6.pc = PV 82 := by change h5.pc + 4#64 = PV 82; rw [h5_pc]; decide
          have st_ret := vmBlk b_hd_ret (by decide) h6 h6_pc trivial
          set h7 := b_hd_ret.res.toState h6
          refine ⟨h7, 1 + krb + 1 + 4 + 1 + 1 + 2, by simp only [List.length_cons]; omega,
            Steps.of_eq ((((((st_call.trans st_rb).trans st_lbu).trans st_cmp).trans st_hit).trans st_lb).trans st_ret)
              (by dsimp only [b_hd_call.res, b_hd_cmp.res, b_hd_hit.res, b_hd_ret.res])
              (by dsimp only [b_hd_call.res, b_hd_cmp.res, b_hd_hit.res, b_hd_ret.res]),
            ?_, ?_, hord_lt,
            { posLe := h2_bs.posLe, bsEq := h2_bs.bsEq, bufLt := h2_bs.bufLt, remLe := h2_bs.remLe,
              s2 := h2_bs.s2, s3 := h2_bs.s3, s4 := h2_bs.s4 },
            h3_boot, h2_mem⟩
          · change (h6.getReg .x1 &&& 0xfffffffffffffffe#64) = retpc
            have h5_ra : h5.getReg .x1 = retpc := h3_ra
            have h6_ra : h6.getReg .x1 = retpc := by
              simpa [h6, MachineState.setPC, MachineState.setReg, MachineState.getReg] using h5_ra
            rw [h6_ra]; exact hret
          · simp only [↓reduceIte]
            have h6_a3 : h6.getReg .x13 = BitVec.ofNat 64 (VM_DATA_BASE + tblOff + (idx + (code * 2 + bit))) := by
              simpa [h6, MachineState.setPC, MachineState.setReg, MachineState.getReg] using h5_a3
            refine ⟨h6_a3, ?_⟩
            change h6.getReg .x13 <<< (3 : Nat) = _
            rw [h6_a3]
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hcall
          cases hgetsym : (((vmKgData.drop tblOff).take tblLen).drop 7)[idx + (code * 2 + bit)]? with
          | none => rw [hgetsym] at hcall; cases hcall
          | some sb =>
            rw [hgetsym] at hcall
            simp only [Bind.bind, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at hcall
            obtain ⟨rfl, rfl⟩ := hcall
            have hsym_idx_lt : idx + (code * 2 + bit) < tblLen - 7 := by
              have := (List.getElem?_eq_some_iff.mp hgetsym).1
              simp only [List.length_drop, List.length_take] at this; omega
            have hsym_pos_lt : tblOff + 7 + (idx + (code * 2 + bit)) < vmKgData.length := by omega
            have hsb_eq : sb = vmKgData[tblOff + 7 + (idx + (code * 2 + bit))]'hsym_pos_lt := by
              rw [List.getElem?_drop, List.getElem?_take, if_pos (by omega), List.getElem?_drop,
                  List.getElem?_eq_getElem (by omega)] at hgetsym
              have := Option.some.inj hgetsym
              have heq_idx : tblOff + (7 + (idx + (code * 2 + bit))) =
                  tblOff + 7 + (idx + (code * 2 + bit)) := by omega
              simpa [heq_idx] using this.symm
            have haddr_sym : h5.getReg .x13 + signExtend12 7#12 =
                BitVec.ofNat 64 (VM_DATA_BASE + (tblOff + 7 + (idx + (code * 2 + bit)))) := by
              rw [h5_a3, show signExtend12 7#12 = 7#64 from by decide]
              apply BitVec.eq_of_toNat_eq
              simp only [BitVec.toNat_add, BitVec.toNat_ofNat, VM_DATA_BASE, MAX_HLEN]
              rw [vmKgData_len] at hsym_pos_lt; omega
            have hv_lb : accessValid (h5.getReg .x13 + signExtend12 7#12) 1 = true := by
              rw [haddr_sym]; exact blob_addr_valid _ hsym_pos_lt
            have st_lb := Steps.of_lb hf_lb hv_lb
            set h6 := (h5.setReg .x10 ((h5.getByte (h5.getReg .x13 + signExtend12 7#12)).signExtend 64)).setPC (h5.pc + 4#64)
            have h6_pc : h6.pc = PV 82 := by change h5.pc + 4#64 = PV 82; rw [h5_pc]; decide
            have h6_a0 : h6.getReg .x10 = (BitVec.ofNat 8 sb.toNat).signExtend 64 := by
              have hg : h6.getReg .x10 = (h5.getByte (h5.getReg .x13 + signExtend12 7#12)).signExtend 64 := by
                simp [h6, MachineState.getReg_setPC, MachineState.getReg_setReg_eq]
              rw [hg, haddr_sym]
              have hgetb : h5.getByte (BitVec.ofNat 64 (VM_DATA_BASE + (tblOff + 7 + (idx + (code * 2 + bit))))) = sb := by
                rw [hsb_eq]; exact (hblob.of_mem_eq h2_mem) _ hsym_pos_lt
              rw [hgetb]; simp [BitVec.ofNat_toNat]
            have st_ret := vmBlk b_hd_ret (by decide) h6 h6_pc trivial
            set h7 := b_hd_ret.res.toState h6
            refine ⟨h7, 1 + krb + 1 + 4 + 1 + 1 + 2, by simp only [List.length_cons]; omega,
              Steps.of_eq ((((((st_call.trans st_rb).trans st_lbu).trans st_cmp).trans st_hit).trans st_lb).trans st_ret)
                (by dsimp only [b_hd_call.res, b_hd_cmp.res, b_hd_hit.res, b_hd_ret.res])
                (by dsimp only [b_hd_call.res, b_hd_cmp.res, b_hd_hit.res, b_hd_ret.res]),
              ?_, ?_, sb.isLt,
              { posLe := h2_bs.posLe, bsEq := h2_bs.bsEq, bufLt := h2_bs.bufLt, remLe := h2_bs.remLe,
                s2 := h2_bs.s2, s3 := h2_bs.s3, s4 := h2_bs.s4 },
              h3_boot, h2_mem⟩
            · change (h6.getReg .x1 &&& 0xfffffffffffffffe#64) = retpc
              have h5_ra : h5.getReg .x1 = retpc := h3_ra
              have h6_ra : h6.getReg .x1 = retpc := by
                simpa [h6, MachineState.setPC, MachineState.setReg, MachineState.getReg] using h5_ra
              rw [h6_ra]; exact hret
            · simp only [Bool.false_eq_true, ↓reduceIte]
              exact h6_a0
      · -- MISS branch
        simp only [hhit, ↓reduceIte] at hcall
        have h4_pc : h4.pc = PV 74 := by
          simp only [h4, Result.toState_pc, b_hd_cmp.res, E.eval, BinOp.eval, CmpOp.eval]
          simp only [h3_a1, h3_t1, h3_a3, hult_eq, decide_eq_true hhit]; decide
        let h5 := h4
        have h5_a1 : h5.getReg .x11 = BitVec.ofNat 64 (code * 2 + bit - cb.toNat) := by
          change h3.getReg .x11 - h3.getReg .x6 = _
          rw [h3_a1, h3_t1]; apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
          rw [Nat.mod_eq_of_lt hcode_64, Nat.mod_eq_of_lt (by omega : cb.toNat < 2 ^ 64)]
          have hge : cb.toNat ≤ code * 2 + bit := by omega
          have hsub_lt : code * 2 + bit - cb.toNat < 2 ^ 64 := by omega
          rw [Nat.mod_eq_of_lt hsub_lt]
          omega
        have h5_a3 : h5.getReg .x13 = BitVec.ofNat 64 (VM_DATA_BASE + tblOff + (idx + cb.toNat)) := by
          change h3.getReg .x13 + h3.getReg .x6 = _
          rw [h3_a3, h3_t1]; apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat, VM_DATA_BASE]
          simp only [sumBytes] at hsum; rw [vmKgData_len] at htbl_end; omega
        have h5_a0 : h5.getReg .x10 = BitVec.ofNat 64 (VM_DATA_BASE + tblOff + (step + 1)) := by
          change h3.getReg .x10 + 1#64 = _
          rw [h3_a0]; apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat, VM_DATA_BASE]
          rw [vmKgData_len] at hpos_lt; omega
        have hrest_eq : rest = ((vmKgData.drop tblOff).take (huffLevels ordOnly)).drop (step + 1) := by
          have hdrop_succ : ∀ (l : List Byte) (n : Nat), l.drop (n + 1) = (l.drop n).tail := by
            intro l n; induction n generalizing l with
            | zero => cases l <;> rfl
            | succ n ih => cases l with | nil => rfl | cons _ t => exact ih t
          rw [hdrop_succ, ← hcnts]; rfl
        have h5_bs : BitStAt h5 st1 :=
          { posLe := h2_bs.posLe, bsEq := h2_bs.bsEq, bufLt := h2_bs.bufLt, remLe := h2_bs.remLe,
            s2 := h2_bs.s2, s3 := h2_bs.s3, s4 := h2_bs.s4 }
        obtain ⟨h6, ktail, hktail, st_tail, h6_pc, h6_res, hsym_lt, h6_bs, h6_boot, h6_mem⟩ :=
          ih (step + 1) (code * 2 + bit - cb.toNat) (idx + cb.toNat)
            (by simp only [List.length_cons] at hlen; omega) hrest_eq
            (by simp only [sumBytes] at hsum; omega) (by omega)
            (hblob.of_mem_eq (h' := h5) h2_mem) h5_bs hcall h4_pc h5_a0 h5_a1 h5_a3 h3_ra hret
        exact ⟨h6, 1 + krb + 1 + 4 + ktail, by simp only [List.length_cons]; omega,
          Steps.of_eq ((((st_call.trans st_rb).trans st_lbu).trans st_cmp).trans st_tail)
            (by dsimp only [b_hd_call.res, b_hd_cmp.res])
            (by dsimp only [b_hd_call.res, b_hd_cmp.res]),
          h6_pc, h6_res, hsym_lt, h6_bs,
          h3_boot.trans h6_boot, fun a => (h6_mem a).trans (h2_mem a)⟩

theorem step_huff_dec (ordOnly : Bool) (tblOff tblLen : Nat)
    (htbl_end : tblOff + tblLen ≤ vmKgData.length)
    (htbl_hdr : MAX_HLEN ≤ tblLen)
    (hsum : sumBytes ((vmKgData.drop tblOff).take (huffLevels ordOnly)) ≤ 256)
    (hord_valid : ordOnly = true → tblOff + 7 + 256 ≤ vmKgData.length)
    {h : MachineState} {st st' : BitSt} {sym : Nat} {retpc : Word}
    (hblob : BlobAt h) (hbs : BitStAt h st)
    (hcall : huffDecMode ordOnly ((vmKgData.drop tblOff).take tblLen) st = some (sym, st'))
    (hpc : h.pc = PC_HUFF_DEC)
    (ha0 : h.getReg .x10 = BitVec.ofNat 64 (VM_DATA_BASE + tblOff))
    (hra : h.getReg .x1 = retpc)
    (hret : (retpc &&& 0xfffffffffffffffe#64) = retpc) :
    ∃ h' steps, steps ≤ 165 ∧ Steps emuKeygenImage h steps steps h' ∧
      h'.pc = retpc ∧
      (if ordOnly then h'.getReg .x13 = BitVec.ofNat 64 (VM_DATA_BASE + tblOff + sym) ∧
            h'.getReg .x14 = BitVec.ofNat 64 (VM_DATA_BASE + tblOff + sym) <<< 3
       else h'.getReg .x10 = (BitVec.ofNat 8 sym).signExtend 64) ∧
      sym < 256 ∧
      BitStAt h' st' ∧ BootRegsPreserved h h' ∧ (∀ a, h'.getMem a = h.getMem a) := by
  have st_init := vmBlk b_hd_init (by decide) h hpc trivial
  set h1 := b_hd_init.res.toState h
  have levels_le : huffLevels ordOnly ≤ MAX_HLEN := by cases ordOnly <;> decide
  have htake_eq : ((vmKgData.drop tblOff).take tblLen).take (huffLevels ordOnly) =
      (vmKgData.drop tblOff).take (huffLevels ordOnly) := by
    rw [List.take_take, Nat.min_eq_left (le_trans levels_le htbl_hdr)]
  have hcnts_len : ((vmKgData.drop tblOff).take (huffLevels ordOnly)).length = huffLevels ordOnly := by
    simp only [List.length_take, List.length_drop]; omega
  unfold huffDecMode at hcall
  rw [htake_eq] at hcall
  have h1_bs : BitStAt h1 st :=
    { posLe := hbs.posLe, bsEq := hbs.bsEq, bufLt := hbs.bufLt, remLe := hbs.remLe,
      s2 := hbs.s2, s3 := hbs.s3, s4 := hbs.s4 }
  have h1_a0 : h1.getReg .x10 = BitVec.ofNat 64 (VM_DATA_BASE + tblOff + 0) := by
    change h.getReg .x10 = _; rw [ha0]; simp
  have h1_a3 : h1.getReg .x13 = BitVec.ofNat 64 (VM_DATA_BASE + tblOff + 0) := by
    have : h1.getReg .x13 = h.getReg .x10 := rfl
    rw [this, ha0]; simp
  obtain ⟨h2, ktail, hktail, st_tail, h2_pc, h2_res, hsym_lt, h2_bs, h2_boot, h2_mem⟩ :=
    step_huff_dec_aux ordOnly tblOff tblLen htbl_end htbl_hdr hord_valid
      ((vmKgData.drop tblOff).take (huffLevels ordOnly)) 0 0 0
      (by omega) rfl (by omega) (by decide)
      (hblob.of_mem_eq (h' := h1) (fun _ => rfl)) h1_bs hcall rfl h1_a0 rfl h1_a3 hra hret
  exact ⟨h2, 2 + ktail, by rw [hcnts_len] at hktail; unfold MAX_HLEN at levels_le; omega,
    Steps.of_eq (st_init.trans st_tail) (by dsimp only [b_hd_init.res]) (by dsimp only [b_hd_init.res]),
    h2_pc, h2_res, hsym_lt, h2_bs, h2_boot, h2_mem⟩

private theorem sumBytes_tTag : sumBytes ((vmKgData.drop OFF_T_TAG).take (huffLevels true)) ≤ 256 := by decide +kernel
private theorem sumBytes_tReg : sumBytes ((vmKgData.drop OFF_T_REG).take (huffLevels true)) ≤ 256 := by decide +kernel
private theorem sumBytes_tImm : sumBytes ((vmKgData.drop OFF_T_IMM).take (huffLevels false)) ≤ 256 := by decide +kernel

theorem step_huff_reg {h : MachineState} {st st' : BitSt} {sym : Nat} {retpc : Word}
    (hblob : BlobAt h) (hbs : BitStAt h st)
    (hcall : vmRegDecode vmTReg st = some (sym, st'))
    (hpc : h.pc = PC_HUFF_REG)
    (hsp : h.getReg .x2 = BitVec.ofNat 64 VM_DATA_BASE)
    (hra : h.getReg .x1 = retpc)
    (hret : (retpc &&& 0xfffffffffffffffe#64) = retpc) :
    ∃ h' steps, steps ≤ 166 ∧ Steps emuKeygenImage h steps steps h' ∧
      h'.pc = retpc ∧
      (h'.getReg .x14).truncate 8 = (BitVec.ofNat 64 sym).truncate 8 ∧
      sym < 256 ∧
      BitStAt h' st' ∧ BootRegsPreserved h h' ∧ (∀ a, h'.getMem a = h.getMem a) := by
  unfold vmRegDecode at hcall
  cases hd : huffDecMode true vmTReg st with
  | none => simp [hd] at hcall
  | some z =>
    obtain ⟨idx, bs⟩ := z
    simp [hd] at hcall
    obtain ⟨rfl, rfl⟩ := hcall
    exact aux idx bs hd
  where
  aux (idx : Nat) (bs : BitSt) (hd : huffDecMode true vmTReg st = some (idx, bs)) :
    ∃ h' steps, steps ≤ 166 ∧ Steps emuKeygenImage h steps steps h' ∧
      h'.pc = retpc ∧
      (h'.getReg .x14).truncate 8 = (BitVec.ofNat 64 ((regOffset idx).truncate 8).toNat).truncate 8 ∧
      ((regOffset idx).truncate 8).toNat < 256 ∧
      BitStAt h' bs ∧ BootRegsPreserved h h' ∧ (∀ a, h'.getMem a = h.getMem a) := by
    have st_r := vmBlk b_huff_reg (by decide) h hpc trivial
    set h1 := b_huff_reg.res.toState h
    have h1_a0 : h1.getReg .x10 = BitVec.ofNat 64 (VM_DATA_BASE + OFF_T_REG) := by
      change h.getReg .x2 + BitVec.ofNat 64 OFF_T_REG = _
      rw [hsp]; decide
    have h1_bs : BitStAt h1 st :=
      { posLe := hbs.posLe, bsEq := hbs.bsEq, bufLt := hbs.bufLt, remLe := hbs.remLe,
        s2 := hbs.s2, s3 := hbs.s3, s4 := hbs.s4 }
    obtain ⟨h2, kdec, hkdec, st_dec, h2_pc, h2_a0, hsym_lt, h2_bs, h2_boot, h2_mem⟩ :=
      step_huff_dec true OFF_T_REG MAX_HLEN (by rw [vmKgData_len]; decide) (by decide)
        sumBytes_tReg (by intro _; rw [vmKgData_len]; decide) (hblob.of_mem_eq (h' := h1) (fun _ => rfl)) h1_bs hd rfl h1_a0 hra hret
    refine ⟨h2, 1 + kdec, by omega,
      Steps.of_eq (st_r.trans st_dec) (by dsimp only [b_huff_reg.res]) (by dsimp only [b_huff_reg.res]),
      h2_pc, ?_, ((regOffset idx).truncate 8).isLt, h2_bs, h2_boot, h2_mem⟩
    rw [h2_a0.2]
    change (regOffset idx).truncate 8 = _
    generalize (regOffset idx).truncate 8 = v
    revert v
    decide +kernel

/-! ### 4. Biased LZ77 copy loop (`PV 18 .. PV 25` → `PV 3`) -/

private theorem uops_dword_valid (idx : Nat) (hi : idx < N_UOPS) :
    accessValid (VM_UOPS + BitVec.ofNat 64 (8 * idx)) 8 = true := by
  apply accessValid_of_nat _ 8
  · simp only [VM_UOPS, N_UOPS, MEMORY_BYTES, BitVec.toNat_add, BitVec.toNat_ofNat] at hi ⊢; omega
  · simp only [VM_UOPS, N_UOPS, BitVec.toNat_add, BitVec.toNat_ofNat] at hi ⊢; omega

private theorem step_lz_cp {h0 : MachineState} (bias : Word) (dist : Nat) (hd_pos : 0 < dist) :
    ∀ (len : Nat) (_hlen : 0 < len) {acc acc' : List Word} {st : BitSt} {h : MachineState},
      dist ≤ acc.length →
      acc.length + len ≤ N_UOPS →
      lzCopyAux bias dist len acc = some acc' →
      BootInv h h0 acc st →
      h.pc = PC_LZ_CP →
      (h.getReg .x8 - h.getReg .x11) + 0xfffffffffffffff8#64 = VM_UOPS + BitVec.ofNat 64 (8 * (acc.length - dist)) →
      h.getReg .x7  = bias →
      h.getReg .x25 = BitVec.ofNat 64 len →
      ∃ h', Steps emuKeygenImage h (7 * len) (7 * len) h' ∧
        h'.pc = PV 25 ∧
        BootInv h' h0 acc' st ∧
        acc'.length = acc.length + len := by
  intro len
  induction len with
  | zero => intro hlen; omega
  | succ len ih =>
    intro _ acc acc' st h hd_le hcap hlz hinv hpc ht0 ht2 hs9
    unfold lzCopyAux at hlz
    have hdm1 : dist - 1 < acc.length := by omega
    rw [List.getElem?_eq_getElem hdm1] at hlz
    simp only [Bind.bind, Option.bind_some] at hlz
    set w := acc[dist - 1]'hdm1
    have hsrc_lt : acc.length - dist < acc.length := by omega
    have hsrc_val : h.getMem (VM_UOPS + BitVec.ofNat 64 (8 * (acc.length - dist))) = w := by
      rw [hinv.uops (acc.length - dist) hsrc_lt, List.getElem_reverse]
      congr 1; omega
    have haddr := ht0
    rw [hinv.s0] at haddr
    have hobl : b_lz_cp.res.obligs h := by
      simp only [Result.obligs, b_lz_cp.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
        BinOp.eval, haddr, hinv.s0, BitVec.add_zero]
      exact ⟨uops_dword_valid acc.length (by omega), uops_dword_valid (acc.length - dist) (by omega)⟩
    have st1 := vmBlk b_lz_cp (by decide) h hpc hobl
    set h1 := b_lz_cp.res.toState h
    have h1_mem : ∀ a, h1.getMem a =
        if a = VM_UOPS + BitVec.ofNat 64 (8 * acc.length) then w + bias else h.getMem a := by
      intro a
      simp only [h1, Result.toState_getMem, b_lz_cp.res, memEval, Addr.eval, E.eval, BinOp.eval,
        haddr, ht2, hinv.s0, BitVec.add_zero, hsrc_val]
    have h1_s0 : h1.getReg .x8 = VM_UOPS + BitVec.ofNat 64 (8 * ((w + bias) :: acc).length) := by
      change h.getReg .x8 + 8#64 = _
      rw [hinv.s0]; simp only [List.length_cons]
      apply BitVec.eq_of_toNat_eq
      simp only [VM_UOPS, N_UOPS, BitVec.toNat_add, BitVec.toNat_ofNat] at hcap ⊢; omega
    have h1_t0 : (h1.getReg .x8 - h1.getReg .x11) + 0xfffffffffffffff8#64 = VM_UOPS + BitVec.ofNat 64 (8 * (((w + bias) :: acc).length - dist)) := by
      change ((h.getReg .x8 + 8#64) - h.getReg .x11) + 0xfffffffffffffff8#64 = _
      rw [show ∀ a b : Word, (a + 8#64) - b + 0xfffffffffffffff8#64 =
          a - b + 0xfffffffffffffff8#64 + 8#64 by intros; abel, ht0]
      simp only [List.length_cons]
      apply BitVec.eq_of_toNat_eq
      simp only [VM_UOPS, N_UOPS, BitVec.toNat_add, BitVec.toNat_ofNat] at hcap hd_le ⊢; omega
    have h1_s9 : h1.getReg .x25 = BitVec.ofNat 64 len := by
      change h.getReg .x25 + 0xffffffffffffffff#64 = _
      rw [hs9, bv_succ_add_neg1]
    have h1_inv : BootInv h1 h0 ((w + bias) :: acc) st :=
      { lenLe := by simp; omega
        sp := hinv.sp, s0 := h1_s0, s1 := hinv.s1
        bs := { posLe := hinv.bs.posLe, bsEq := hinv.bs.bsEq, bufLt := hinv.bs.bufLt,
                remLe := hinv.bs.remLe, s2 := hinv.bs.s2, s3 := hinv.bs.s3, s4 := hinv.bs.s4 }
        blob := hinv.blob.of_set_uop (idx := acc.length) (by omega) (fun a hne => by rw [h1_mem, if_neg hne])
        uops := fun i hi => by
          simp only [List.length_cons] at hi
          simp only [List.reverse_cons]
          by_cases hilt : i < acc.length
          · rw [List.getElem_append_left (by rw [List.length_reverse]; exact hilt),
                h1_mem, if_neg (uops_slot_ne_earlier acc.length i hilt (by omega))]
            exact hinv.uops i hilt
          · have hieq : i = acc.length := by omega
            subst hieq
            rw [List.getElem_append_right (by rw [List.length_reverse])]
            simp [h1_mem]
        zeroTail := fun i hge hilt => by
          simp only [List.length_cons] at hge
          rw [h1_mem, if_neg (uops_slot_ne_later acc.length i (by omega) hilt)]
          exact hinv.zeroTail i (by omega) hilt
        outM := fun a ha => by
          rw [h1_mem, if_neg (uops_slot_ne_outside acc.length (by omega) ha)]
          exact hinv.outM a ha }
    by_cases hlen0 : len = 0
    · subst hlen0
      simp only [lzCopyAux, Option.some.injEq] at hlz
      subst hlz
      have h1_pc : h1.pc = PV 25 := by
        simp only [h1, Result.toState_pc, b_lz_cp.res, E.eval, BinOp.eval, CmpOp.eval]
        simp only [show h.getReg .x25 + 0xffffffffffffffff#64 = 0#64 from h1_s9]; decide
      exact ⟨h1, Steps.of_eq st1 (by dsimp only [b_lz_cp.res]) (by dsimp only [b_lz_cp.res]),
        h1_pc, h1_inv, by simp⟩
    · have hnz : (BitVec.ofNat 64 len != 0#64) = true := bv_ofNat_bne_zero hlen0 (by unfold N_UOPS at hcap; omega)
      have h1_pc : h1.pc = PC_LZ_CP := by
        simp only [h1, Result.toState_pc, b_lz_cp.res, E.eval, BinOp.eval, CmpOp.eval]
        simp only [show h.getReg .x25 + 0xffffffffffffffff#64 = BitVec.ofNat 64 len from h1_s9, hnz]; decide
      obtain ⟨h2, st2, h2_pc, h2_inv, h2_len⟩ :=
        ih (by omega) (by simp; omega) (by simp; omega) hlz h1_inv h1_pc h1_t0 ht2 h1_s9
      exact ⟨h2, Steps.of_eq (st1.trans st2) (by dsimp only [b_lz_cp.res]; ring) (by dsimp only [b_lz_cp.res]; ring),
        h2_pc, h2_inv, by simp only [List.length_cons] at h2_len; omega⟩

/-! ### 5. Literal branch (`PV 26 .. PV 59` → `PV 3`) -/

private theorem boot_slot_valid (idx : Nat) (hi : idx < N_UOPS) :
    accessValid (VM_UOPS + BitVec.ofNat 64 (8 * idx)) 1 = true ∧
    accessValid (VM_UOPS + BitVec.ofNat 64 (8 * idx) + 1#64) 1 = true ∧
    accessValid (VM_UOPS + BitVec.ofNat 64 (8 * idx) + 2#64) 1 = true ∧
    accessValid (VM_UOPS + BitVec.ofNat 64 (8 * idx) + 3#64) 1 = true ∧
    accessValid (VM_UOPS + BitVec.ofNat 64 (8 * idx) + 4#64) 4 = true ∧
    (VM_UOPS + BitVec.ofNat 64 (8 * idx)).toNat % 8 = 0 :=
  uop_ptr_valid idx hi

/-- Immediate post-fixup (`PV 48 .. PV 57` → `PV 58`). -/
private theorem step_boot_imm {hl6 : MachineState} {flB : Byte} {idx : Nat} {st4 st5 : BitSt} {imm0 : Word}
    (hl6_pc : hl6.pc = PV 42) (hl6_blob : BlobAt hl6) (hl6_bs : BitStAt hl6 st4)
    (hl6_s8 : hl6.getReg .x24 = BitVec.ofNat 64 (flB.toNat &&& 28))
    (hl6_sp : hl6.getReg .x2 = BitVec.ofNat 64 VM_DATA_BASE)
    (hl6_s0 : hl6.getReg .x8 = VM_UOPS + BitVec.ofNat 64 (8 * idx))
    (hl6_s1 : hl6.getReg .x9 = VM_UOPS + BitVec.ofNat 64 (8 * N_UOPS))
    (himm_call : vmImmediate vmTImm st4 = some (imm0, st5)) :
    ∃ h66 k66, k66 ≤ 460 ∧ Steps emuKeygenImage hl6 k66 k66 h66 ∧
      h66.pc = PV 53 ∧ h66.getReg .x10 = imm0 <<< immShiftAmt flB.toNat ∧
      h66.getReg .x2 = BitVec.ofNat 64 VM_DATA_BASE ∧
      h66.getReg .x8 = VM_UOPS + BitVec.ofNat 64 (8 * idx) ∧
      h66.getReg .x9 = VM_UOPS + BitVec.ofNat 64 (8 * N_UOPS) ∧
      BitStAt h66 st5 ∧ (∀ a, h66.getMem a = hl6.getMem a) := by
  unfold vmImmediate at himm_call
  cases him : huffDec vmTImm st4 with
  | none => rw [him] at himm_call; cases himm_call
  | some pim =>
    rcases pim with ⟨sym, st'⟩
    rw [him] at himm_call
    simp only [Bind.bind, Option.bind_some] at himm_call
    have st_imc := vmBlk b_lit_imm_call (by decide) hl6 hl6_pc trivial
    set him1 := b_lit_imm_call.res.toState hl6
    have him1_a0 : him1.getReg .x10 = BitVec.ofNat 64 (VM_DATA_BASE + OFF_T_IMM) := by
      change hl6.getReg .x2 + BitVec.ofNat 64 OFF_T_IMM = _
      rw [hl6_sp]; decide
    have him1_bs : BitStAt him1 st4 :=
      { posLe := hl6_bs.posLe, bsEq := hl6_bs.bsEq, bufLt := hl6_bs.bufLt, remLe := hl6_bs.remLe,
        s2 := hl6_bs.s2, s3 := hl6_bs.s3, s4 := hl6_bs.s4 }
    obtain ⟨him2, kimd, hkimd, st_imd, him2_pc, him2_a0, hsym_lt, him2_bs, him2_boot, him2_mem⟩ :=
      step_huff_dec false OFF_T_IMM (OFF_TAG_INFO - OFF_T_IMM) (by rw [vmKgData_len]; decide) (by decide)
        sumBytes_tImm (by intro h; cases h) (retpc := PV 44) (hl6_blob.of_mem_eq (h' := him1) (fun _ => rfl)) him1_bs him rfl him1_a0 rfl (by decide)
    simp only [Bool.false_eq_true, ↓reduceIte] at him2_a0
    have st_chk := vmBlk b_lit_imm_chk (by decide) him2 him2_pc trivial
    set him3 := b_lit_imm_chk.res.toState him2
    have hreach_scale :
        ∃ hsc ksc, ksc ≤ 450 ∧ Steps emuKeygenImage hl6 ksc ksc hsc ∧
          hsc.pc = PC_L_SCALE ∧ hsc.getReg .x10 = imm0 ∧
          hsc.getReg .x24 = BitVec.ofNat 64 (flB.toNat &&& 28) ∧
          hsc.getReg .x2 = BitVec.ofNat 64 VM_DATA_BASE ∧
          hsc.getReg .x8 = VM_UOPS + BitVec.ofNat 64 (8 * idx) ∧
          hsc.getReg .x9 = VM_UOPS + BitVec.ofNat 64 (8 * N_UOPS) ∧
          BitStAt hsc st5 ∧ (∀ a, hsc.getMem a = hl6.getMem a) := by
      set symB : Byte := BitVec.ofNat 8 sym
      have hsymB_toNat : symB.toNat = sym := by
        simp [symB, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsym_lt]
      by_cases hwide : 128 ≤ sym
      · simp only [hwide, ↓reduceIte] at himm_call
        by_cases hbad : sym - 128 = 0 ∨ 21 ≤ sym - 128
        · rw [if_pos hbad] at himm_call; cases himm_call
        · rw [if_neg hbad] at himm_call
          have hw_pos : 0 < sym - 128 := by omega
          have hw_lt : sym - 128 < 21 := by omega
          cases hrb : readBits (sym - 128) st' with
          | none => rw [hrb] at himm_call; cases himm_call
          | some prb =>
            rcases prb with ⟨raw, st''⟩
            rw [hrb] at himm_call
            simp only [Bind.bind, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at himm_call
            obtain ⟨rfl, rfl⟩ := himm_call
            have him3_pc : him3.pc = PV 45 := by
              simp only [him3, Result.toState_pc, b_lit_imm_chk.res, E.eval, BinOp.eval, CmpOp.eval]
              have hnlt : ¬ sym < 128 := by omega
              simp only [him2_a0, signExtend_byte_bge_zero_lt128 symB, hsymB_toNat, decide_eq_false hnlt]; decide
            have st_irbc := vmBlk b_lit_imm_rb (by decide) him3 him3_pc trivial
            set him4 := b_lit_imm_rb.res.toState him3
            have him4_a0 : him4.getReg .x10 = BitVec.ofNat 64 (sym - 128) := by
              change him2.getReg .x10 + 128#64 = _
              rw [him2_a0]
              have := signExtend_byte_add_128 symB (by omega)
              simpa [hsymB_toNat] using this
            have him4_s0x16 : him4.getReg .x16 = 0#64 - BitVec.ofNat 64 (sym - 128) := by
              change 0#64 - (him2.getReg .x10 + 128#64) = _
              rw [show him2.getReg .x10 + 128#64 = BitVec.ofNat 64 (sym - 128) from him4_a0]
            have him4_bs : BitStAt him4 st' :=
              { posLe := him2_bs.posLe, bsEq := him2_bs.bsEq, bufLt := him2_bs.bufLt, remLe := him2_bs.remLe,
                s2 := him2_bs.s2, s3 := him2_bs.s3, s4 := him2_bs.s4 }
            obtain ⟨him5, krb, hkrb, st_irb, him5_pc, him5_a0, _, him5_bs, him5_boot, _, him5_mem⟩ :=
              step_read_bits (retpc := PV 48) hw_pos (by omega) (hl6_blob.of_mem_eq (h' := him4) him2_mem) him4_bs hrb rfl him4_a0 rfl (by decide)
            have st_sext := vmBlk b_lit_imm_sext (by decide) him5 him5_pc trivial
            set him6 := b_lit_imm_sext.res.toState him5
            have him6_a0 : him6.getReg .x10 = sextNat raw (sym - 128) := by
              change ((him5.getReg .x11 <<< ((him5.getReg .x16).toNat % 64)).sshiftRight ((him5.getReg .x16).toNat % 64)) = _
              rw [him5_a0, him5_boot.2.2.2.1.trans him4_s0x16, sub_zero_neg_mod64 (sym - 128) hw_pos hw_lt]; rfl
            exact ⟨him6, 2 + kimd + 1 + 3 + krb + 2, by omega,
              Steps.of_eq (((((st_imc.trans st_imd).trans st_chk).trans st_irbc).trans st_irb).trans st_sext)
                (by dsimp only [b_lit_imm_call.res, b_lit_imm_chk.res, b_lit_imm_rb.res, b_lit_imm_sext.res])
                (by dsimp only [b_lit_imm_call.res, b_lit_imm_chk.res, b_lit_imm_rb.res, b_lit_imm_sext.res]),
              rfl, him6_a0,
              him5_boot.2.2.2.2.1.trans (him2_boot.2.2.2.2.1.trans hl6_s8),
              him5_boot.1.trans (him2_boot.1.trans hl6_sp),
              him5_boot.2.1.trans (him2_boot.2.1.trans hl6_s0),
              him5_boot.2.2.1.trans (him2_boot.2.2.1.trans hl6_s1),
              { posLe := him5_bs.posLe, bsEq := him5_bs.bsEq, bufLt := him5_bs.bufLt, remLe := him5_bs.remLe,
                s2 := him5_bs.s2, s3 := him5_bs.s3, s4 := him5_bs.s4 },
              fun a => (him5_mem a).trans (him2_mem a)⟩
      · simp only [hwide, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at himm_call
        obtain ⟨rfl, rfl⟩ := himm_call
        have him3_pc : him3.pc = PC_L_SCALE := by
          simp only [him3, Result.toState_pc, b_lit_imm_chk.res, E.eval, BinOp.eval, CmpOp.eval]
          have hlt128 : sym < 128 := by omega
          simp only [him2_a0, signExtend_byte_bge_zero_lt128 symB, hsymB_toNat, decide_eq_true hlt128]; decide
        exact ⟨him3, 2 + kimd + 1, by omega,
          Steps.of_eq ((st_imc.trans st_imd).trans st_chk)
            (by dsimp only [b_lit_imm_call.res, b_lit_imm_chk.res])
            (by dsimp only [b_lit_imm_call.res, b_lit_imm_chk.res]),
          him3_pc, him2_a0,
          him2_boot.2.2.2.2.1.trans hl6_s8,
          him2_boot.1.trans hl6_sp,
          him2_boot.2.1.trans hl6_s0,
          him2_boot.2.2.1.trans hl6_s1,
          { posLe := him2_bs.posLe, bsEq := him2_bs.bsEq, bufLt := him2_bs.bufLt, remLe := him2_bs.remLe,
            s2 := him2_bs.s2, s3 := him2_bs.s3, s4 := him2_bs.s4 },
          him2_mem⟩
    obtain ⟨hsc, ksc, hksc, st_sc, hsc_pc, hsc_a0, hsc_s8, hsc_sp, hsc_s0, hsc_s1, hsc_bs, hsc_mem⟩ := hreach_scale
    have st_scale := vmBlk b_lit_scale (by decide) hsc hsc_pc trivial
    set h66 := b_lit_scale.res.toState hsc
    have h66_a0 : h66.getReg .x10 = imm0 <<< immShiftAmt flB.toNat := by
      change hsc.getReg .x10 <<<
        ((0x2030c000#64 >>> ((hsc.getReg .x24).toNat % 64)).toNat % 64) = _
      rw [hsc_a0, hsc_s8, imm_scale_shift_eq flB]
    exact ⟨h66, ksc + 3, by omega,
      Steps.of_eq (st_sc.trans st_scale) (by dsimp only [b_lit_scale.res]) (by dsimp only [b_lit_scale.res]),
      rfl, h66_a0, hsc_sp, hsc_s0, hsc_s1,
      { posLe := hsc_bs.posLe, bsEq := hsc_bs.bsEq, bufLt := hsc_bs.bufLt, remLe := hsc_bs.remLe,
        s2 := hsc_bs.s2, s3 := hsc_bs.s3, s4 := hsc_bs.s4 },
      hsc_mem⟩

private theorem literal_flags : ∀ i : Fin 57,
    let f := (vmTagInfo.getD (2*i.val+1) 0#8).toNat
    f &&& 128 = 0 → f &&& 32 = 0 → f &&& 2 = 0 := by decide +kernel

private theorem shcopy (b : Byte) :
    BitVec.slt (BitVec.ofNat 64 b.toNat <<< ((62#64 : Word).toNat % 64)) 0#64 = decide (b.toNat &&& 2 ≠ 0) := by
  revert b; decide

private theorem shzero (b : Byte) (hb : ¬(b.toNat &&& 2) ≠ 0) :
    ((BitVec.ofNat 64 b.toNat <<< ((62#64 : Word).toNat % 64)) == 0#64) = decide (b.toNat &&& 1 = 0) := by
  revert hb b; decide

private theorem step_boot_lit {h0 h7 : MachineState} {acc : List Word} {st1 st2 st3 st4 st5 : BitSt}
    {opB flB : Byte} {rd8 rs1_8 rs2_8 : Nat} {imm : Word}
    (hacc_lt : acc.length < N_UOPS)
    (h7_inv : BootInv h7 h0 acc st1) (h7_pc : h7.pc = PC_BOOT_LIT)
    (h7_s8 : h7.getReg .x24 = BitVec.ofNat 64 flB.toNat)
    (h7_s9 : h7.getReg .x25 = BitVec.ofNat 64 opB.toNat)
    (hflags : flB.toNat &&& 32 = 0 → flB.toNat &&& 2 = 0)
    (hrd_call : (if flB.toNat &&& 32 != 0 then vmRegDecode vmTReg st1 else some (0, st1)) = some (rd8, st2))
    (hrs1_call :
      (if flB.toNat &&& 32 != 0 && flB.toNat &&& 2 != 0 then some (rd8, st2)
       else if flB.toNat &&& 1 != 0 then vmRegDecode vmTReg st2
       else some (0, st2)) = some (rs1_8, st3))
    (hrs2_call : (if flB.toNat &&& 64 != 0 then vmRegDecode vmTReg st3 else some (0, st3)) = some (rs2_8, st4))
    (himm_call :
      (if flB.toNat &&& 28 == 0 then some (0#64, st4)
       else do
         let (w0, st7) ← vmImmediate vmTImm st4
         some (w0 <<< immShiftAmt flB.toNat, st7)) = some (imm, st5)) :
    let uop := packUop opB.toNat rd8 rs1_8 rs2_8 imm
    ∃ hl8 k, k ≤ 1020 ∧ Steps emuKeygenImage h7 k k hl8 ∧
      hl8.pc = PC_BOOT_LOOP ∧ hl8.getReg .x21 = PC_DECODE_LINK ∧ BootInv hl8 h0 (uop :: acc) st5 := by
  intro uop
  have hslot := boot_slot_valid acc.length hacc_lt
  have hzero0 : h7.getMem (VM_UOPS + BitVec.ofNat 64 (8 * acc.length)) = 0#64 :=
    h7_inv.zeroTail acc.length le_rfl hacc_lt
  have hobl_op : b_lit_op.res.obligs h7 := by
    simp only [Result.obligs, b_lit_op.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
      h7_inv.s0, BitVec.add_zero]
    exact ⟨hslot.2.2.2.2.2, hslot.1⟩
  have st_lop := vmBlk b_lit_op (by decide) h7 h7_pc hobl_op
  set hl0 := b_lit_op.res.toState h7
  set w0 := replaceByte 0#64 0 ((BitVec.ofNat 64 opB.toNat).truncate 8)
  have hl0_mem : ∀ a, hl0.getMem a =
      if a = VM_UOPS + BitVec.ofNat 64 (8 * acc.length) then w0 else h7.getMem a := by
    intro a
    simp only [hl0, Result.toState_getMem, b_lit_op.res, memEval, Addr.eval, E.eval,
      BinOp.eval, StoreKind.merge, h7_inv.s0, h7_s9, BitVec.add_zero]
    by_cases he : a = VM_UOPS + BitVec.ofNat 64 (8 * acc.length)
    · subst he; simp only [↓reduceIte, hzero0]; rfl
    · rw [if_neg he, if_neg he]
  have hl0_blob : BlobAt hl0 :=
    h7_inv.blob.of_set_uop hacc_lt (fun a hne => by rw [hl0_mem, if_neg hne])
  -- Step L2: rd8 and rs1_8 → reach `PC_L_RS2` (`PV 36`)
  have hreach_rs2_entry :
      ∃ hl3 k12, k12 ≤ 350 ∧ Steps emuKeygenImage hl0 k12 k12 hl3 ∧
      hl3.pc = PC_L_RS2 ∧ rd8 < 256 ∧ rs1_8 < 256 ∧
      hl3.getReg .x24 = BitVec.ofNat 64 flB.toNat ∧
      hl3.getReg .x2 = BitVec.ofNat 64 VM_DATA_BASE ∧
      hl3.getReg .x8 = VM_UOPS + BitVec.ofNat 64 (8 * acc.length) ∧
      hl3.getReg .x9 = VM_UOPS + BitVec.ofNat 64 (8 * N_UOPS) ∧
      BitStAt hl3 st3 ∧
      (∀ a, hl3.getMem a =
        if a = VM_UOPS + BitVec.ofNat 64 (8 * acc.length)
        then replaceByte (replaceByte w0 1 ((BitVec.ofNat 64 rd8).truncate 8)) 2 ((BitVec.ofNat 64 rs1_8).truncate 8)
        else h7.getMem a) := by
    by_cases hf1 : (flB.toNat &&& 32) ≠ 0
    · have hf1b : (flB.toNat &&& 32 != 0) = true := bne_iff_ne.mpr hf1
      simp only [hf1b, ↓reduceIte, Bool.true_and] at hrd_call hrs1_call
      have hl0_pc : hl0.pc = PV 29 := by
        simp only [hl0, Result.toState_pc, b_lit_op.res, E.eval, BinOp.eval, CmpOp.eval]
        simp only [h7_s8, byte_flag_eq0 flB.toNat flB.isLt 32 (by decide), decide_eq_false hf1]; decide
      have st_rdc := vmBlk b_lit_rd_call (by decide) hl0 hl0_pc trivial
      set hr1 := b_lit_rd_call.res.toState hl0
      have hr1_bs : BitStAt hr1 st1 :=
        { posLe := h7_inv.bs.posLe, bsEq := h7_inv.bs.bsEq, bufLt := h7_inv.bs.bufLt, remLe := h7_inv.bs.remLe,
          s2 := h7_inv.bs.s2, s3 := h7_inv.bs.s3, s4 := h7_inv.bs.s4 }
      obtain ⟨hr2, krd, hkrd, st_rd, hr2_pc, hr2_a0, hrd_lt, hr2_bs, hr2_boot, hr2_mem⟩ :=
        step_huff_reg (retpc := PV 30) (hl0_blob.of_mem_eq (h' := hr1) (fun _ => rfl)) hr1_bs hrd_call rfl h7_inv.sp rfl (by decide)
      have hobl_rdst : b_lit_rd_st.res.obligs hr2 := by
        simp only [Result.obligs, b_lit_rd_st.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
          hr2_boot.2.1.trans h7_inv.s0]
        exact ⟨hslot.2.2.2.2.2, hslot.2.1⟩
      have st_rdst := vmBlk b_lit_rd_st (by decide) hr2 hr2_pc hobl_rdst
      set hr3 := b_lit_rd_st.res.toState hr2
      set w1 := replaceByte w0 1 ((BitVec.ofNat 64 rd8).truncate 8)
      have hr2_a0_t8 : (hr2.getReg .x14).truncate 8 = (BitVec.ofNat 64 rd8).truncate 8 := hr2_a0
      have hr3_mem : ∀ a, hr3.getMem a =
          if a = VM_UOPS + BitVec.ofNat 64 (8 * acc.length) then w1 else h7.getMem a := by
        intro a
        simp only [hr3, Result.toState_getMem, b_lit_rd_st.res, memEval, Addr.eval, E.eval,
          BinOp.eval, StoreKind.merge, hr2_boot.2.1.trans h7_inv.s0, hr2_a0_t8, BitVec.add_zero]
        by_cases he : a = VM_UOPS + BitVec.ofNat 64 (8 * acc.length)
        · subst he; simp only [↓reduceIte, hr2_mem, show hr1.getMem _ = hl0.getMem _ from rfl, hl0_mem]; rfl
        · rw [if_neg he, if_neg he, hr2_mem, show hr1.getMem a = hl0.getMem a from rfl, hl0_mem, if_neg he]
      have hr3_s8 : hr3.getReg .x24 = BitVec.ofNat 64 flB.toNat := hr2_boot.2.2.2.2.1.trans h7_s8
      have hr3_sp : hr3.getReg .x2 = BitVec.ofNat 64 VM_DATA_BASE := hr2_boot.1.trans h7_inv.sp
      have hr3_s0 : hr3.getReg .x8 = VM_UOPS + BitVec.ofNat 64 (8 * acc.length) := hr2_boot.2.1.trans h7_inv.s0
      have hr3_s1 : hr3.getReg .x9 = VM_UOPS + BitVec.ofNat 64 (8 * N_UOPS) := hr2_boot.2.2.1.trans h7_inv.s1
      have hr3_a0_t8 : (hr3.getReg .x14).truncate 8 = (BitVec.ofNat 64 rd8).truncate 8 := hr2_a0_t8
      have hr3_bs : BitStAt hr3 st2 :=
        { posLe := hr2_bs.posLe, bsEq := hr2_bs.bsEq, bufLt := hr2_bs.bufLt, remLe := hr2_bs.remLe,
          s2 := hr2_bs.s2, s3 := hr2_bs.s3, s4 := hr2_bs.s4 }
      have hr3_blob : BlobAt hr3 :=
        h7_inv.blob.of_set_uop hacc_lt (fun a hne => by rw [hr3_mem, if_neg hne])
      have hdo_rs1_st : ∀ {hs : MachineState} {sts : BitSt} {val : Nat},
          hs.pc = PC_L_RS1_ST →
          (hs.getReg .x14).truncate 8 = (BitVec.ofNat 64 val).truncate 8 →
          hs.getReg .x24 = BitVec.ofNat 64 flB.toNat →
          hs.getReg .x2 = BitVec.ofNat 64 VM_DATA_BASE →
          hs.getReg .x8 = VM_UOPS + BitVec.ofNat 64 (8 * acc.length) →
          hs.getReg .x9 = VM_UOPS + BitVec.ofNat 64 (8 * N_UOPS) →
          BitStAt hs sts →
          (∀ a, hs.getMem a = if a = VM_UOPS + BitVec.ofNat 64 (8 * acc.length) then w1 else h7.getMem a) →
          ∃ hl3, Steps emuKeygenImage hs 1 1 hl3 ∧ hl3.pc = PC_L_RS2 ∧
            hl3.getReg .x24 = BitVec.ofNat 64 flB.toNat ∧
            hl3.getReg .x2 = BitVec.ofNat 64 VM_DATA_BASE ∧
            hl3.getReg .x8 = VM_UOPS + BitVec.ofNat 64 (8 * acc.length) ∧
            hl3.getReg .x9 = VM_UOPS + BitVec.ofNat 64 (8 * N_UOPS) ∧
            BitStAt hl3 sts ∧
            (∀ a, hl3.getMem a =
              if a = VM_UOPS + BitVec.ofNat 64 (8 * acc.length)
              then replaceByte w1 2 ((BitVec.ofNat 64 val).truncate 8) else h7.getMem a) := by
        intro hs sts val hspc hsa0 hss8 hssp hss0 hss1 hsbs hsmem
        have hobl : b_lit_rs1_st.res.obligs hs := by
          simp only [Result.obligs, b_lit_rs1_st.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hss0]
          exact ⟨hslot.2.2.2.2.2, hslot.2.2.1⟩
        have st_s := vmBlk b_lit_rs1_st (by decide) hs hspc hobl
        set hl3 := b_lit_rs1_st.res.toState hs
        refine ⟨hl3, Steps.of_eq st_s (by dsimp only [b_lit_rs1_st.res]) (by dsimp only [b_lit_rs1_st.res]),
          rfl, hss8, hssp, hss0, hss1,
          { posLe := hsbs.posLe, bsEq := hsbs.bsEq, bufLt := hsbs.bufLt, remLe := hsbs.remLe,
            s2 := hsbs.s2, s3 := hsbs.s3, s4 := hsbs.s4 }, fun a => ?_⟩
        simp only [hl3, Result.toState_getMem, b_lit_rs1_st.res, memEval, Addr.eval, E.eval,
          BinOp.eval, StoreKind.merge, hss0, hsa0, BitVec.add_zero]
        by_cases he : a = VM_UOPS + BitVec.ofNat 64 (8 * acc.length)
        · subst he; simp only [↓reduceIte, hsmem]
        · rw [if_neg he, if_neg he, hsmem, if_neg he]
      by_cases hf4 : (flB.toNat &&& 2) ≠ 0
      · have hf4b : (flB.toNat &&& 2 != 0) = true := bne_iff_ne.mpr hf4
        simp only [hf4b, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hrs1_call
        obtain ⟨rfl, rfl⟩ := hrs1_call
        have hr3_pc : hr3.pc = PC_L_RS1_ST := by
          simp only [hr3, Result.toState_pc, b_lit_rd_st.res, E.eval, BinOp.eval, CmpOp.eval]
          simp only [hr2_boot.2.2.2.2.1.trans h7_s8, shcopy flB, decide_eq_true hf4]; decide
        obtain ⟨hl3, st_rs1st, hl3_pc, hl3_s8, hl3_sp, hl3_s0, hl3_s1, hl3_bs, hl3_mem⟩ :=
          hdo_rs1_st hr3_pc hr3_a0_t8 hr3_s8 hr3_sp hr3_s0 hr3_s1 hr3_bs hr3_mem
        exact ⟨hl3, 1 + krd + 3 + 1, by omega,
          Steps.of_eq (((st_rdc.trans st_rd).trans st_rdst).trans st_rs1st)
            (by dsimp only [b_lit_rd_call.res, b_lit_rd_st.res])
            (by dsimp only [b_lit_rd_call.res, b_lit_rd_st.res]),
          hl3_pc, hrd_lt, hrd_lt, hl3_s8, hl3_sp, hl3_s0, hl3_s1, hl3_bs, hl3_mem⟩
      · have hf4b : (flB.toNat &&& 2 != 0) = false := by rw [show (flB.toNat &&& 2) = 0 by omega]; rfl
        simp only [hf4b, Bool.false_eq_true, ↓reduceIte] at hrs1_call
        have hr3_pc : hr3.pc = PC_L_RS1_CHK := by
          simp only [hr3, Result.toState_pc, b_lit_rd_st.res, E.eval, BinOp.eval, CmpOp.eval]
          simp only [hr2_boot.2.2.2.2.1.trans h7_s8, shcopy flB, decide_eq_false hf4]; decide
        have st_b1 := vmBlk b_lit_rs1_b1 (by decide) hr3 hr3_pc trivial
        have htest : hr3.getReg .x5 = BitVec.ofNat 64 flB.toNat <<< ((62#64 : Word).toNat % 64) := by
          change (hr2.getReg .x24 <<< ((62#64 : Word).toNat % 64)) = _
          rw [hr2_boot.2.2.2.2.1.trans h7_s8]
        set hr4 := b_lit_rs1_b1.res.toState hr3
        by_cases hf2 : (flB.toNat &&& 1) ≠ 0
        · have hf2b : (flB.toNat &&& 1 != 0) = true := bne_iff_ne.mpr hf2
          simp only [hf2b, ↓reduceIte] at hrs1_call
          have hr4_pc : hr4.pc = PV 34 := by
            simp only [hr4, Result.toState_pc, b_lit_rs1_b1.res, E.eval, BinOp.eval, CmpOp.eval]
            simp only [htest, shzero flB hf4, decide_eq_false hf2]; decide
          have st_r1c := vmBlk b_lit_rs1_call (by decide) hr4 hr4_pc trivial
          set hr5 := b_lit_rs1_call.res.toState hr4
          have hr5_bs : BitStAt hr5 st2 :=
            { posLe := hr3_bs.posLe, bsEq := hr3_bs.bsEq, bufLt := hr3_bs.bufLt, remLe := hr3_bs.remLe,
              s2 := hr3_bs.s2, s3 := hr3_bs.s3, s4 := hr3_bs.s4 }
          obtain ⟨hr6, kr1, hkr1, st_r1, hr6_pc, hr6_a0, hrs1_lt, hr6_bs, hr6_boot, hr6_mem⟩ :=
            step_huff_reg (retpc := PV 35) (hr3_blob.of_mem_eq (h' := hr5) (fun _ => rfl)) hr5_bs hrs1_call rfl hr3_sp rfl (by decide)
          have hr6_a0_t8 : (hr6.getReg .x14).truncate 8 = (BitVec.ofNat 64 rs1_8).truncate 8 := hr6_a0
          obtain ⟨hl3, st_rs1st, hl3_pc, hl3_s8, hl3_sp, hl3_s0, hl3_s1, hl3_bs, hl3_mem⟩ :=
            hdo_rs1_st hr6_pc hr6_a0_t8 (hr6_boot.2.2.2.2.1.trans hr3_s8) (hr6_boot.1.trans hr3_sp)
              (hr6_boot.2.1.trans hr3_s0) (hr6_boot.2.2.1.trans hr3_s1) hr6_bs (fun a => (hr6_mem a).trans (hr3_mem a))
          exact ⟨hl3, 1 + krd + 3 + 1 + 1 + kr1 + 1, by omega,
            Steps.of_eq ((((((st_rdc.trans st_rd).trans st_rdst).trans st_b1).trans st_r1c).trans st_r1).trans st_rs1st)
              (by dsimp only [b_lit_rd_call.res, b_lit_rd_st.res, b_lit_rs1_b1.res, b_lit_rs1_call.res])
              (by dsimp only [b_lit_rd_call.res, b_lit_rd_st.res, b_lit_rs1_b1.res, b_lit_rs1_call.res]),
            hl3_pc, hrd_lt, hrs1_lt, hl3_s8, hl3_sp, hl3_s0, hl3_s1, hl3_bs, hl3_mem⟩
        · have hf2b : (flB.toNat &&& 1 != 0) = false := by rw [show (flB.toNat &&& 1) = 0 by omega]; rfl
          simp only [hf2b, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hrs1_call
          obtain ⟨rfl, rfl⟩ := hrs1_call
          have hr4_pc : hr4.pc = PC_L_RS2 := by
            simp only [hr4, Result.toState_pc, b_lit_rs1_b1.res, E.eval, BinOp.eval, CmpOp.eval]
            have hf2_0 : (flB.toNat &&& 1) = 0 := by omega
            simp only [htest, shzero flB hf4, decide_eq_true hf2_0]; decide
          have hnoop : replaceByte w1 2 ((BitVec.ofNat 64 0).truncate 8) = w1 := by
            apply replaceByte_zero_noop w1 2 (by decide)
            rw [extractByte_replaceByte_ne w0 1 2 _ (by decide) (by decide) (by decide),
                extractByte_replaceByte_ne 0#64 0 2 _ (by decide) (by decide) (by decide)]; rfl
          exact ⟨hr4, 1 + krd + 3 + 1, by omega,
            Steps.of_eq (((st_rdc.trans st_rd).trans st_rdst).trans st_b1)
              (by dsimp only [b_lit_rd_call.res, b_lit_rd_st.res, b_lit_rs1_b1.res])
              (by dsimp only [b_lit_rd_call.res, b_lit_rd_st.res, b_lit_rs1_b1.res]),
            hr4_pc, hrd_lt, by decide, hr3_s8, hr3_sp, hr3_s0, hr3_s1,
            { posLe := hr3_bs.posLe, bsEq := hr3_bs.bsEq, bufLt := hr3_bs.bufLt, remLe := hr3_bs.remLe,
              s2 := hr3_bs.s2, s3 := hr3_bs.s3, s4 := hr3_bs.s4 },
            fun a => by rw [show hr4.getMem a = hr3.getMem a from rfl, hr3_mem, hnoop]⟩
    · have hf1_0 : (flB.toNat &&& 32) = 0 := by omega
      have hf1b : (flB.toNat &&& 32 != 0) = false := by simp [hf1_0]
      simp only [hf1b, Bool.false_eq_true, ↓reduceIte, Bool.false_and, Option.some.injEq, Prod.mk.injEq] at hrd_call hrs1_call
      obtain ⟨rfl, rfl⟩ := hrd_call
      have hl0_pc : hl0.pc = PV 31 := by
        simp only [hl0, Result.toState_pc, b_lit_op.res, E.eval, BinOp.eval, CmpOp.eval]
        simp only [h7_s8, byte_flag_eq0 flB.toNat flB.isLt 32 (by decide), decide_eq_true hf1_0]; decide
      have hnoop1 : replaceByte w0 1 ((BitVec.ofNat 64 0).truncate 8) = w0 := by
        apply replaceByte_zero_noop w0 1 (by decide)
        rw [extractByte_replaceByte_ne 0#64 0 1 _ (by decide) (by decide) (by decide)]; rfl
      have hf4 : ¬(flB.toNat &&& 2) ≠ 0 := not_not.mpr (hflags hf1_0)
      have st_skip := vmBlk b_lit_skip (by decide) hl0 hl0_pc trivial
      set hskip := b_lit_skip.res.toState hl0
      have hskip_pc : hskip.pc = PC_L_RS1_CHK := by
        simp only [hskip,Result.toState_pc,b_lit_skip.res,E.eval,BinOp.eval,CmpOp.eval]
        have h0_s8 : hl0.getReg .x24 = BitVec.ofNat 64 flB.toNat := h7_s8
        simp only [h0_s8,shcopy flB,decide_eq_false hf4]; decide
      have htest : hskip.getReg .x5 = BitVec.ofNat 64 flB.toNat <<< ((62#64 : Word).toNat % 64) := by
        change h7.getReg .x24 <<< ((62#64 : Word).toNat % 64) = _
        rw [h7_s8]
      have st_b1 := st_skip.trans (vmBlk b_lit_rs1_b1 (by decide) hskip hskip_pc trivial)
      set hr4 := b_lit_rs1_b1.res.toState hskip
      by_cases hf2 : (flB.toNat &&& 1) ≠ 0
      · have hf2b : (flB.toNat &&& 1 != 0) = true := bne_iff_ne.mpr hf2
        simp only [hf2b, ↓reduceIte] at hrs1_call
        have hr4_pc : hr4.pc = PV 34 := by
          simp only [hr4, Result.toState_pc, b_lit_rs1_b1.res, E.eval, BinOp.eval, CmpOp.eval]
          have h0_s8 : hl0.getReg .x24 = BitVec.ofNat 64 flB.toNat := h7_s8
          simp only [htest, shzero flB hf4, decide_eq_false hf2]; decide
        have st_r1c := vmBlk b_lit_rs1_call (by decide) hr4 hr4_pc trivial
        set hr5 := b_lit_rs1_call.res.toState hr4
        have hr5_bs : BitStAt hr5 st1 :=
          { posLe := h7_inv.bs.posLe, bsEq := h7_inv.bs.bsEq, bufLt := h7_inv.bs.bufLt, remLe := h7_inv.bs.remLe,
            s2 := h7_inv.bs.s2, s3 := h7_inv.bs.s3, s4 := h7_inv.bs.s4 }
        obtain ⟨hr6, kr1, hkr1, st_r1, hr6_pc, hr6_a0, hrs1_lt, hr6_bs, hr6_boot, hr6_mem⟩ :=
          step_huff_reg (retpc := PV 35) (hl0_blob.of_mem_eq (h' := hr5) (fun _ => rfl)) hr5_bs hrs1_call rfl h7_inv.sp rfl (by decide)
        have hr6_a0_t8 : (hr6.getReg .x14).truncate 8 = (BitVec.ofNat 64 rs1_8).truncate 8 := hr6_a0
        have hobl : b_lit_rs1_st.res.obligs hr6 := by
          simp only [Result.obligs, b_lit_rs1_st.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
            hr6_boot.2.1.trans h7_inv.s0]
          exact ⟨hslot.2.2.2.2.2, hslot.2.2.1⟩
        have st_rs1st := vmBlk b_lit_rs1_st (by decide) hr6 hr6_pc hobl
        set hl3 := b_lit_rs1_st.res.toState hr6
        refine ⟨hl3, 3 + 1 + kr1 + 1, by omega,
          Steps.of_eq (((st_b1.trans st_r1c).trans st_r1).trans st_rs1st)
            (by dsimp only [b_lit_skip.res, b_lit_rs1_b1.res, b_lit_rs1_call.res, b_lit_rs1_st.res])
            (by dsimp only [b_lit_skip.res, b_lit_rs1_b1.res, b_lit_rs1_call.res, b_lit_rs1_st.res]),
          rfl, by decide, hrs1_lt,
          hr6_boot.2.2.2.2.1.trans h7_s8, hr6_boot.1.trans h7_inv.sp,
          hr6_boot.2.1.trans h7_inv.s0, hr6_boot.2.2.1.trans h7_inv.s1,
          { posLe := hr6_bs.posLe, bsEq := hr6_bs.bsEq, bufLt := hr6_bs.bufLt, remLe := hr6_bs.remLe,
            s2 := hr6_bs.s2, s3 := hr6_bs.s3, s4 := hr6_bs.s4 }, fun a => ?_⟩
        simp only [hl3, Result.toState_getMem, b_lit_rs1_st.res, memEval, Addr.eval, E.eval,
          BinOp.eval, StoreKind.merge, hr6_boot.2.1.trans h7_inv.s0, hr6_a0_t8, BitVec.add_zero]
        by_cases he : a = VM_UOPS + BitVec.ofNat 64 (8 * acc.length)
        · subst he; simp only [↓reduceIte, hr6_mem, show hr5.getMem _ = hl0.getMem _ from rfl, hl0_mem, hnoop1]
        · rw [if_neg he, if_neg he, hr6_mem, show hr5.getMem a = hl0.getMem a from rfl, hl0_mem, if_neg he]
      · have hf2b : (flB.toNat &&& 1 != 0) = false := by rw [show (flB.toNat &&& 1) = 0 by omega]; rfl
        simp only [hf2b, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hrs1_call
        obtain ⟨rfl, rfl⟩ := hrs1_call
        have hr4_pc : hr4.pc = PC_L_RS2 := by
          simp only [hr4, Result.toState_pc, b_lit_rs1_b1.res, E.eval, BinOp.eval, CmpOp.eval]
          have hf2_0 : (flB.toNat &&& 1) = 0 := by omega
          have h0_s8 : hl0.getReg .x24 = BitVec.ofNat 64 flB.toNat := h7_s8
          simp only [htest, shzero flB hf4, decide_eq_true hf2_0]; decide
        have hnoop2 : replaceByte (replaceByte w0 1 ((BitVec.ofNat 64 0).truncate 8)) 2 ((BitVec.ofNat 64 0).truncate 8) = w0 := by
          rw [hnoop1]
          apply replaceByte_zero_noop w0 2 (by decide)
          rw [extractByte_replaceByte_ne 0#64 0 2 _ (by decide) (by decide) (by decide)]; rfl
        exact ⟨hr4, 3, by decide,
          Steps.of_eq st_b1 (by dsimp only [b_lit_skip.res, b_lit_rs1_b1.res]) (by dsimp only [b_lit_skip.res, b_lit_rs1_b1.res]),
          hr4_pc, by decide, by decide, h7_s8, h7_inv.sp, h7_inv.s0, h7_inv.s1,
          { posLe := h7_inv.bs.posLe, bsEq := h7_inv.bs.bsEq, bufLt := h7_inv.bs.bufLt, remLe := h7_inv.bs.remLe,
            s2 := h7_inv.bs.s2, s3 := h7_inv.bs.s3, s4 := h7_inv.bs.s4 },
          fun a => by rw [show hr4.getMem a = hl0.getMem a from rfl, hl0_mem, hnoop2]⟩
  obtain ⟨hl3, k12, hk12, st_l12, hl3_pc, hrd_lt, hrs1_lt, hl3_s8, hl3_sp, hl3_s0, hl3_s1, hl3_bs, hl3_mem⟩ := hreach_rs2_entry
  set w12 := replaceByte (replaceByte w0 1 ((BitVec.ofNat 64 rd8).truncate 8)) 2 ((BitVec.ofNat 64 rs1_8).truncate 8)
  -- Step L3: rs2_8 → reach `PC_L_IMM` (`PV 40`)
  have st_rs2chk := vmBlk b_lit_rs2_chk (by decide) hl3 hl3_pc trivial
  set hl4 := b_lit_rs2_chk.res.toState hl3
  have hl4_blob : BlobAt hl4 := h7_inv.blob.of_set_uop hacc_lt (fun a hne => by rw [show hl4.getMem a = hl3.getMem a from rfl, hl3_mem, if_neg hne])
  have hreach_imm_entry :
      ∃ hl5 k3, k3 ≤ 170 ∧ Steps emuKeygenImage hl4 k3 k3 hl5 ∧
      hl5.pc = PC_L_IMM ∧ rs2_8 < 256 ∧
      hl5.getReg .x24 = BitVec.ofNat 64 flB.toNat ∧
      hl5.getReg .x2 = BitVec.ofNat 64 VM_DATA_BASE ∧
      hl5.getReg .x8 = VM_UOPS + BitVec.ofNat 64 (8 * acc.length) ∧
      hl5.getReg .x9 = VM_UOPS + BitVec.ofNat 64 (8 * N_UOPS) ∧
      BitStAt hl5 st4 ∧
      (∀ a, hl5.getMem a =
        if a = VM_UOPS + BitVec.ofNat 64 (8 * acc.length)
        then replaceByte w12 3 ((BitVec.ofNat 64 rs2_8).truncate 8)
        else h7.getMem a) := by
    by_cases hf8 : (flB.toNat &&& 64) ≠ 0
    · have hf8b : (flB.toNat &&& 64 != 0) = true := bne_iff_ne.mpr hf8
      simp only [hf8b, ↓reduceIte] at hrs2_call
      have hl4_pc : hl4.pc = PV 38 := by
        simp only [hl4, Result.toState_pc, b_lit_rs2_chk.res, E.eval, BinOp.eval, CmpOp.eval]
        simp only [hl3_s8, byte_flag_eq0 flB.toNat flB.isLt 64 (by decide), decide_eq_false hf8]; decide
      have st_r2c := vmBlk b_lit_rs2_call (by decide) hl4 hl4_pc trivial
      set hr1 := b_lit_rs2_call.res.toState hl4
      have hr1_bs : BitStAt hr1 st3 :=
        { posLe := hl3_bs.posLe, bsEq := hl3_bs.bsEq, bufLt := hl3_bs.bufLt, remLe := hl3_bs.remLe,
          s2 := hl3_bs.s2, s3 := hl3_bs.s3, s4 := hl3_bs.s4 }
      obtain ⟨hr2, kr2, hkr2, st_r2, hr2_pc, hr2_a0, hrs2_lt, hr2_bs, hr2_boot, hr2_mem⟩ :=
        step_huff_reg (retpc := PV 39) (hl4_blob.of_mem_eq (h' := hr1) (fun _ => rfl)) hr1_bs hrs2_call rfl hl3_sp rfl (by decide)
      have hr2_a0_t8 : (hr2.getReg .x14).truncate 8 = (BitVec.ofNat 64 rs2_8).truncate 8 := hr2_a0
      have hobl : b_lit_rs2_st.res.obligs hr2 := by
        simp only [Result.obligs, b_lit_rs2_st.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
          hr2_boot.2.1.trans hl3_s0]
        exact ⟨hslot.2.2.2.2.2, hslot.2.2.2.1⟩
      have st_r2st := vmBlk b_lit_rs2_st (by decide) hr2 hr2_pc hobl
      set hl5 := b_lit_rs2_st.res.toState hr2
      refine ⟨hl5, 1 + kr2 + 1, by omega,
        Steps.of_eq ((st_r2c.trans st_r2).trans st_r2st)
          (by dsimp only [b_lit_rs2_call.res, b_lit_rs2_st.res])
          (by dsimp only [b_lit_rs2_call.res, b_lit_rs2_st.res]),
        rfl, hrs2_lt,
        hr2_boot.2.2.2.2.1.trans hl3_s8, hr2_boot.1.trans hl3_sp,
        hr2_boot.2.1.trans hl3_s0, hr2_boot.2.2.1.trans hl3_s1,
        { posLe := hr2_bs.posLe, bsEq := hr2_bs.bsEq, bufLt := hr2_bs.bufLt, remLe := hr2_bs.remLe,
          s2 := hr2_bs.s2, s3 := hr2_bs.s3, s4 := hr2_bs.s4 }, fun a => ?_⟩
      simp only [hl5, Result.toState_getMem, b_lit_rs2_st.res, memEval, Addr.eval, E.eval,
        BinOp.eval, StoreKind.merge, hr2_boot.2.1.trans hl3_s0, hr2_a0_t8, BitVec.add_zero]
      by_cases he : a = VM_UOPS + BitVec.ofNat 64 (8 * acc.length)
      · subst he; simp only [↓reduceIte, hr2_mem, show hr1.getMem _ = hl4.getMem _ from rfl, show hl4.getMem _ = hl3.getMem _ from rfl, hl3_mem]
      · rw [if_neg he, if_neg he, hr2_mem, show hr1.getMem a = hl4.getMem a from rfl, show hl4.getMem a = hl3.getMem a from rfl, hl3_mem, if_neg he]
    · have hf8b : (flB.toNat &&& 64 != 0) = false := by rw [show (flB.toNat &&& 64) = 0 by omega]; rfl
      simp only [hf8b, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hrs2_call
      obtain ⟨rfl, rfl⟩ := hrs2_call
      have hl4_pc : hl4.pc = PC_L_IMM := by
        simp only [hl4, Result.toState_pc, b_lit_rs2_chk.res, E.eval, BinOp.eval, CmpOp.eval]
        have hf8_0 : (flB.toNat &&& 64) = 0 := by omega
        simp only [hl3_s8, byte_flag_eq0 flB.toNat flB.isLt 64 (by decide), decide_eq_true hf8_0]; decide
      have hnoop3 : replaceByte w12 3 ((BitVec.ofNat 64 0).truncate 8) = w12 := by
        apply replaceByte_zero_noop w12 3 (by decide)
        rw [extractByte_replaceByte_ne _ 2 3 _ (by decide) (by decide) (by decide),
            extractByte_replaceByte_ne _ 1 3 _ (by decide) (by decide) (by decide),
            extractByte_replaceByte_ne _ 0 3 _ (by decide) (by decide) (by decide)]; rfl
      exact ⟨hl4, 0, by decide, Steps.refl hl4, hl4_pc, by decide,
        hl3_s8, hl3_sp, hl3_s0, hl3_s1,
        { posLe := hl3_bs.posLe, bsEq := hl3_bs.bsEq, bufLt := hl3_bs.bufLt, remLe := hl3_bs.remLe,
          s2 := hl3_bs.s2, s3 := hl3_bs.s3, s4 := hl3_bs.s4 },
        fun a => by rw [show hl4.getMem a = hl3.getMem a from rfl, hl3_mem, hnoop3]⟩
  obtain ⟨hl5, k3, hk3, st_l3, hl5_pc, hrs2_lt, hl5_s8, hl5_sp, hl5_s0, hl5_s1, hl5_bs, hl5_mem⟩ := hreach_imm_entry
  set w123 := replaceByte w12 3 ((BitVec.ofNat 64 rs2_8).truncate 8)
  have hw_pack : replaceWord32 w123 1 (imm.truncate 32) = uop :=
    replace_bytes_word_eq_packUop 0#64 opB.toNat rd8 rs1_8 rs2_8 opB.isLt hrd_lt hrs1_lt hrs2_lt imm
  -- Step L4: immediate → reach `PC_L_NEXT` (`PV 58`)
  have st_immchk0 := vmBlk b_lit_imm_chk0 (by decide) hl5 hl5_pc trivial
  set hl6 := b_lit_imm_chk0.res.toState hl5
  have hl6_blob : BlobAt hl6 := h7_inv.blob.of_set_uop hacc_lt (fun a hne => by rw [show hl6.getMem a = hl5.getMem a from rfl, hl5_mem, if_neg hne])
  have hreach_next :
      ∃ hl7 k4, k4 ≤ 465 ∧ Steps emuKeygenImage hl6 k4 k4 hl7 ∧
      hl7.pc = PC_L_NEXT ∧
      hl7.getReg .x2 = BitVec.ofNat 64 VM_DATA_BASE ∧
      hl7.getReg .x8 = VM_UOPS + BitVec.ofNat 64 (8 * acc.length) ∧
      hl7.getReg .x9 = VM_UOPS + BitVec.ofNat 64 (8 * N_UOPS) ∧
      BitStAt hl7 st5 ∧
      (∀ a, hl7.getMem a = if a = VM_UOPS + BitVec.ofNat 64 (8 * acc.length) then uop else h7.getMem a) := by
    by_cases hf16 : (flB.toNat &&& 28) = 0
    · have hf16b : (flB.toNat &&& 28 == 0) = true := beq_iff_eq.mpr hf16
      simp only [hf16b, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at himm_call
      obtain ⟨rfl, rfl⟩ := himm_call
      have hl6_pc : hl6.pc = PC_L_NEXT := by
        simp only [hl6, Result.toState_pc, b_lit_imm_chk0.res, E.eval, BinOp.eval, CmpOp.eval]
        simp only [hl5_s8, byte_flag_14_eq0 flB, decide_eq_true hf16]; decide
      have hw123_eq_uop : w123 = uop := by
        rw [← hw_pack]
        symm; apply replaceWord32_1_zero_noop w123
        rw [extractWord32_1_replaceByte_lo _ 3 _ (by decide),
            extractWord32_1_replaceByte_lo _ 2 _ (by decide),
            extractWord32_1_replaceByte_lo _ 1 _ (by decide),
            extractWord32_1_replaceByte_lo _ 0 _ (by decide)]; rfl
      exact ⟨hl6, 0, by decide, Steps.refl hl6, hl6_pc, hl5_sp, hl5_s0, hl5_s1,
        { posLe := hl5_bs.posLe, bsEq := hl5_bs.bsEq, bufLt := hl5_bs.bufLt, remLe := hl5_bs.remLe,
          s2 := hl5_bs.s2, s3 := hl5_bs.s3, s4 := hl5_bs.s4 },
        fun a => by rw [show hl6.getMem a = hl5.getMem a from rfl, hl5_mem, hw123_eq_uop]⟩
    · have hf16b : (flB.toNat &&& 28 == 0) = false := beq_false_of_ne hf16
      simp only [hf16b, Bool.false_eq_true, ↓reduceIte] at himm_call
      cases himv : vmImmediate vmTImm st4 with
      | none => rw [himv] at himm_call; cases himm_call
      | some pimv =>
        rcases pimv with ⟨imm0, st7⟩
        rw [himv] at himm_call
        simp only [Bind.bind, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at himm_call
        obtain ⟨rfl, rfl⟩ := himm_call
        have hl6_pc : hl6.pc = PV 42 := by
          simp only [hl6, Result.toState_pc, b_lit_imm_chk0.res, E.eval, BinOp.eval, CmpOp.eval]
          simp only [hl5_s8, byte_flag_14_eq0 flB, decide_eq_false hf16]; decide
        have hl6_bs : BitStAt hl6 st4 :=
          { posLe := hl5_bs.posLe, bsEq := hl5_bs.bsEq, bufLt := hl5_bs.bufLt, remLe := hl5_bs.remLe,
            s2 := hl5_bs.s2, s3 := hl5_bs.s3, s4 := hl5_bs.s4 }
        have hl6_s8 : hl6.getReg .x24 = BitVec.ofNat 64 (flB.toNat &&& 28) := by
          change (hl5.getReg .x24 &&& 28#64) = _
          rw [hl5_s8]; exact byte_and_14 flB
        obtain ⟨hi1, ki1, hki1, st_i1, hi1_pc, hi1_a0, hi1_sp, hi1_s0, hi1_s1, hi1_bs, hi1_mem⟩ :=
          step_boot_imm hl6_pc hl6_blob hl6_bs hl6_s8 hl5_sp hl5_s0 hl5_s1 himv
        have hobl_st : b_lit_imm_st.res.obligs hi1 := by
          simp only [Result.obligs, b_lit_imm_st.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
            hi1_s0, BitVec.add_zero]
          exact ⟨hslot.2.2.2.2.2, hslot.2.2.2.2.1⟩
        have st_ist := vmBlk b_lit_imm_st (by decide) hi1 hi1_pc hobl_st
        set hi2 := b_lit_imm_st.res.toState hi1
        refine ⟨hi2, ki1 + 1, by omega,
          Steps.of_eq (st_i1.trans st_ist)
            (by dsimp only [b_lit_imm_st.res]) (by dsimp only [b_lit_imm_st.res]),
          rfl, hi1_sp, hi1_s0, hi1_s1,
          { posLe := hi1_bs.posLe, bsEq := hi1_bs.bsEq, bufLt := hi1_bs.bufLt, remLe := hi1_bs.remLe,
            s2 := hi1_bs.s2, s3 := hi1_bs.s3, s4 := hi1_bs.s4 }, fun a => ?_⟩
        simp only [hi2, Result.toState_getMem, b_lit_imm_st.res, memEval, Addr.eval, E.eval,
          BinOp.eval, StoreKind.merge, hi1_s0, hi1_a0, BitVec.add_zero]
        by_cases he : a = VM_UOPS + BitVec.ofNat 64 (8 * acc.length)
        · subst he; simp only [↓reduceIte, hi1_mem, show hl6.getMem _ = hl5.getMem _ from rfl, hl5_mem]; exact hw_pack
        · rw [if_neg he, if_neg he, hi1_mem, show hl6.getMem a = hl5.getMem a from rfl, hl5_mem, if_neg he]
  obtain ⟨hl7, k4, hk4, st_l4, hl7_pc, hl7_sp, hl7_s0, hl7_s1, hl7_bs, hl7_mem⟩ := hreach_next
  -- Step L5: `addi s0, s0, 8; jal x21, boot_loop`
  have st_end := vmBlk b_lit_next (by decide) hl7 hl7_pc trivial
  set hl8 := b_lit_next.res.toState hl7
  have hl8_mem : ∀ a, hl8.getMem a = hl7.getMem a := fun _ => rfl
  have hl8_s0 : hl8.getReg .x8 = VM_UOPS + BitVec.ofNat 64 (8 * (uop :: acc).length) := by
    change hl7.getReg .x8 + 8#64 = _
    rw [hl7_s0]; simp only [List.length_cons]
    apply BitVec.eq_of_toNat_eq
    simp only [VM_UOPS, N_UOPS, BitVec.toNat_add, BitVec.toNat_ofNat] at hacc_lt ⊢; omega
  have st_all := (((((st_lop.trans st_l12).trans st_rs2chk).trans st_l3).trans st_immchk0).trans st_l4).trans st_end
  refine ⟨hl8, 3 + k12 + 2 + k3 + 2 + k4 + 2, by omega,
    Steps.of_eq st_all
      (by dsimp only [b_lit_op.res, b_lit_rs2_chk.res, b_lit_imm_chk0.res, b_lit_next.res])
      (by dsimp only [b_lit_op.res, b_lit_rs2_chk.res, b_lit_imm_chk0.res, b_lit_next.res]),
    rfl, rfl, ?_⟩
  exact {
    lenLe := by simp; omega
    sp := hl7_sp, s0 := hl8_s0, s1 := hl7_s1
    bs := { posLe := hl7_bs.posLe, bsEq := hl7_bs.bsEq, bufLt := hl7_bs.bufLt, remLe := hl7_bs.remLe,
            s2 := hl7_bs.s2, s3 := hl7_bs.s3, s4 := hl7_bs.s4 }
    blob := h7_inv.blob.of_set_uop hacc_lt (fun a hne => by rw [hl8_mem, hl7_mem, if_neg hne])
    uops := fun i hi => by
      simp only [List.length_cons] at hi
      simp only [List.reverse_cons]
      by_cases hilt : i < acc.length
      · rw [List.getElem_append_left (by rw [List.length_reverse]; exact hilt),
            hl8_mem, hl7_mem, if_neg (uops_slot_ne_earlier acc.length i hilt hacc_lt)]
        exact h7_inv.uops i hilt
      · have hieq : i = acc.length := by omega
        subst hieq
        rw [List.getElem_append_right (by rw [List.length_reverse])]; simp [hl8_mem, hl7_mem]
    zeroTail := fun i hge hilt => by
      simp only [List.length_cons] at hge
      rw [hl8_mem, hl7_mem, if_neg (uops_slot_ne_later acc.length i (by omega) hilt)]
      exact h7_inv.zeroTail i (by omega) hilt
    outM := fun a ha => by
      rw [hl8_mem, hl7_mem, if_neg (uops_slot_ne_outside acc.length hacc_lt ha)]
      exact h7_inv.outM a ha }

/-! ### 6. Main boot loop (`PV 3 .. PV 55` → `PV 83`) & `zero_blob` (`PV 86 .. PV 88`) -/

private theorem lzCopyAux_dist_le : ∀ bias dist len acc acc',
    0 < len → lzCopyAux bias dist len acc = some acc' → dist ≤ acc.length ∧ acc'.length = acc.length + len
  | _, _, 0, _, _, hlen, _ => by omega
  | bias, dist, len + 1, acc, acc', _, h => by
    unfold lzCopyAux at h
    cases hg : acc[dist - 1]? with
    | none => rw [hg] at h; cases h
    | some w =>
      rw [hg] at h; simp only [Bind.bind, Option.bind_some] at h
      have hlt : dist - 1 < acc.length := (List.getElem?_eq_some_iff.mp hg).1
      cases len with
      | zero =>
        simp only [lzCopyAux, Option.some.injEq] at h; subst h; simp; omega
      | succ k =>
        have ih := lzCopyAux_dist_le bias dist (k + 1) ((w + bias) :: acc) acc' (by omega) h
        simp only [List.length_cons] at ih; omega

set_option maxRecDepth 24000 in
private theorem step_boot_loop {h0 : MachineState} :
    ∀ (rem fuel : Nat) {st : BitSt} {acc out : List Word} {h : MachineState},
      acc.length + rem = N_UOPS →
      vmDecodeAux vmTTag vmTReg vmTImm vmTagInfo fuel rem st acc = some out →
      BootInv h h0 acc st →
      h.pc = PC_BOOT_LOOP →
      (rem = 0 → h.getReg .x21 = PC_DECODE_LINK) →
      ∃ h' k stf, k ≤ 1300 * rem + 1 ∧ Steps emuKeygenImage h k k h' ∧
        h'.pc = PC_BOOT_DONE ∧ h'.getReg .x21 = PC_DECODE_LINK ∧ BootInv h' h0 out.reverse stf ∧ out.length = N_UOPS ∧ stf.pos = KG_BLOB_PAD := by
  intro rem
  induction rem using Nat.strongRecOn with
  | ind rem ih =>
    intro fuel st acc out h hsum hdec hinv hpc hlink
    have st_chk := vmBlk b_bl_chk (by decide) h hpc trivial
    set h1 := b_bl_chk.res.toState h
    cases rem with
    | zero =>
      simp only [vmDecodeAux] at hdec
      split at hdec
      case isFalse => contradiction
      rename_i hcheck
      injection hdec with hout
      subst out
      have hlen : acc.length = N_UOPS := by omega
      have h1_pc : h1.pc = PC_BOOT_DONE := by
        simp only [h1, Result.toState_pc, b_bl_chk.res, E.eval, BinOp.eval, CmpOp.eval]
        simp only [hinv.s0, hinv.s1, hlen]; decide
      exact ⟨h1, 1, st, by decide,
        Steps.of_eq st_chk (by dsimp only [b_bl_chk.res]) (by dsimp only [b_bl_chk.res]),
        h1_pc, hlink rfl,
        { lenLe := by simpa using hinv.lenLe, sp := hinv.sp,
          s0 := by change h.getReg .x8 = _; simpa using hinv.s0, s1 := hinv.s1,
          bs := { posLe := hinv.bs.posLe, bsEq := hinv.bs.bsEq, bufLt := hinv.bs.bufLt, remLe := hinv.bs.remLe,
                  s2 := hinv.bs.s2, s3 := hinv.bs.s3, s4 := hinv.bs.s4 },
          blob := hinv.blob.of_mem_eq (h' := h1) (fun _ => rfl),
          uops := fun i hi => by
            have hi' : i < acc.length := by simpa using hi
            change h.getMem _ = _; simpa [List.reverse_reverse] using hinv.uops i hi',
          zeroTail := fun i hge hilt => by
            change h.getMem _ = _; exact hinv.zeroTail i (by simpa using hge) hilt,
          outM := fun a ha => hinv.outM a ha },
        by simp [hlen, hcheck]⟩
    | succ rem =>
      cases fuel with
      | zero => simp [vmDecodeAux] at hdec
      | succ fuel =>
        unfold vmDecodeAux at hdec
        have hacc_lt : acc.length < N_UOPS := by omega
        have hult : BitVec.ult (VM_UOPS + BitVec.ofNat 64 (8 * acc.length))
            (VM_UOPS + BitVec.ofNat 64 (8 * N_UOPS)) = true := by
          simp only [BitVec.ult, VM_UOPS, N_UOPS, BitVec.toNat_add, BitVec.toNat_ofNat, decide_eq_true_eq] at hacc_lt ⊢
          omega
        have h1_pc : h1.pc = PV 4 := by
          simp only [h1, Result.toState_pc, b_bl_chk.res, E.eval, BinOp.eval, CmpOp.eval]
          simp only [hinv.s0, hinv.s1, hult]; decide
        cases htag : huffDecMode true vmTTag st with
        | none => rw [htag] at hdec; cases hdec
        | some pt =>
          rcases pt with ⟨tid, st1⟩
          rw [htag] at hdec; simp only [Bind.bind, Option.bind_some] at hdec
          cases hopB : vmTagInfo[2 * tid]? with
          | none => rw [hopB] at hdec; cases hdec
          | some opB =>
            rw [hopB] at hdec; simp only [Bind.bind, Option.bind_some] at hdec
            cases hflB : vmTagInfo[2 * tid + 1]? with
            | none => rw [hflB] at hdec; cases hdec
            | some flB =>
              rw [hflB] at hdec; simp only [Bind.bind, Option.bind_some] at hdec
              have st_tag1 := vmBlk b_bl_tag (by decide) h1 h1_pc trivial
              set h2 := b_bl_tag.res.toState h1
              have h2_a0 : h2.getReg .x10 = BitVec.ofNat 64 (VM_DATA_BASE + OFF_T_TAG) := by
                change h.getReg .x2 = _
                rw [hinv.sp]; decide
              have h2_bs : BitStAt h2 st :=
                { posLe := hinv.bs.posLe, bsEq := hinv.bs.bsEq, bufLt := hinv.bs.bufLt, remLe := hinv.bs.remLe,
                  s2 := hinv.bs.s2, s3 := hinv.bs.s3, s4 := hinv.bs.s4 }
              obtain ⟨h3, ktag, hktag, st_tag2, h3_pc, h3_tid, htid_lt, h3_bs, h3_boot, h3_mem⟩ :=
                step_huff_dec true OFF_T_TAG MAX_HLEN (by rw [vmKgData_len]; decide) (by decide)
                  sumBytes_tTag (by intro _; rw [vmKgData_len]; decide)
                  (retpc := PV 6) (hinv.blob.of_mem_eq (h' := h2) (fun _ => rfl)) h2_bs htag rfl h2_a0 rfl (by decide)
              let h4 := h3
              have tidlt : tid < 57 := by
                have := (List.getElem?_eq_some_iff.mp hflB).1
                rw [tagColumnLength] at this
                omega
              have hti_len : 2 * tid + 1 < OFF_BS + 1 - OFF_TAG_INFO := by
                unfold OFF_TAG_INFO OFF_BS; omega
              obtain ⟨colOp, colFl⟩ := tagColumns ⟨tid,tidlt⟩
              change vmTagInfo[2 * tid]? = vmKgData[OFF_TAG_INFO + tid]? at colOp
              change vmTagInfo[2 * tid + 1]? = vmKgData[OFF_TAG_INFO + 57 + tid]? at colFl
              have hop_pos : OFF_TAG_INFO + tid < vmKgData.length := by
                rw [vmKgData_len]; unfold OFF_TAG_INFO; omega
              have hfl_pos : OFF_TAG_INFO + 57 + tid < vmKgData.length := by
                rw [vmKgData_len]; unfold OFF_TAG_INFO; omega
              have hopB_eq : opB = vmKgData[OFF_TAG_INFO + tid]'hop_pos :=
                ((List.getElem?_eq_some_iff.mp (colOp.symm.trans hopB)).2).symm
              have hflB_eq : flB = vmKgData[OFF_TAG_INFO + 57 + tid]'hfl_pos :=
                ((List.getElem?_eq_some_iff.mp (colFl.symm.trans hflB)).2).symm
              have h4_t0 : h4.getReg .x13 = BitVec.ofNat 64 (VM_DATA_BASE + tid) := by
                simpa [OFF_T_TAG] using h3_tid.1
              have hf_lbu_op : fetch emuKeygenImage h4 = some (.base (.LBU .x25 .x13 43#12)) := by
                rw [vm_fetch_word 6 0x02b6cc83#32 (by decide) h4 h3_pc]; rfl
              have h4_op_addr : h4.getReg .x13 + signExtend12 43#12 = BitVec.ofNat 64 (VM_DATA_BASE + (OFF_TAG_INFO + tid)) := by
                rw [h4_t0, show signExtend12 43#12 = 43#64 from by decide]
                apply BitVec.eq_of_toNat_eq
                simp only [BitVec.toNat_add, BitVec.toNat_ofNat, VM_DATA_BASE, OFF_TAG_INFO]
                unfold OFF_TAG_INFO OFF_BS at hti_len; omega
              have hv_lbu_op : accessValid (h4.getReg .x13 + signExtend12 43#12) 1 = true := by
                rw [h4_op_addr]; exact blob_addr_valid _ hop_pos
              have st_op := Steps_of_lbu hf_lbu_op hv_lbu_op
              set h5 := (h4.setReg .x25 ((h4.getByte (h4.getReg .x13 + signExtend12 43#12)).zeroExtend 64)).setPC (h4.pc + 4#64)
              have h5_pc : h5.pc = PV 7 := by change h4.pc + 4#64 = PV 7; rw [show h4.pc = PV 6 from h3_pc]; decide
              have h5_t0 : h5.getReg .x13 = BitVec.ofNat 64 (VM_DATA_BASE + tid) := by
                simpa [h5, MachineState.setPC, MachineState.setReg, MachineState.getReg] using h4_t0
              have h5_s9 : h5.getReg .x25 = BitVec.ofNat 64 opB.toNat := by
                have hg : h5.getReg .x25 = (h4.getByte (h4.getReg .x13 + signExtend12 43#12)).zeroExtend 64 := by
                  simp [h5, MachineState.getReg_setPC, MachineState.getReg_setReg_eq]
                rw [hg, h4_op_addr]
                have hgetb : h4.getByte (BitVec.ofNat 64 (VM_DATA_BASE + (OFF_TAG_INFO + tid))) = opB := by
                  rw [hopB_eq]; exact (hinv.blob.of_mem_eq (h' := h4) h3_mem) _ hop_pos
                rw [hgetb]; apply BitVec.eq_of_toNat_eq
                simp [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth]
              have hf_lb_fl : fetch emuKeygenImage h5 = some (.base (.LB .x24 .x13 100#12)) := by
                rw [vm_fetch_word 7 0x06468c03#32 (by decide) h5 h5_pc]; rfl
              have h5_fl_addr : h5.getReg .x13 + signExtend12 100#12 = BitVec.ofNat 64 (VM_DATA_BASE + (OFF_TAG_INFO + 57 + tid)) := by
                rw [h5_t0, show signExtend12 100#12 = 100#64 from by decide]
                apply BitVec.eq_of_toNat_eq
                simp only [BitVec.toNat_add, BitVec.toNat_ofNat, VM_DATA_BASE, OFF_TAG_INFO]
                unfold OFF_TAG_INFO OFF_BS at hti_len; omega
              have hv_lb_fl : accessValid (h5.getReg .x13 + signExtend12 100#12) 1 = true := by
                rw [h5_fl_addr]; exact blob_addr_valid _ hfl_pos
              have st_fl := Steps.of_lb hf_lb_fl hv_lb_fl
              set h6 := (h5.setReg .x24 ((h5.getByte (h5.getReg .x13 + signExtend12 100#12)).signExtend 64)).setPC (h5.pc + 4#64)
              have h6_pc : h6.pc = PV 8 := by change h5.pc + 4#64 = PV 8; rw [h5_pc]; decide
              have h6_s8 : h6.getReg .x24 = flB.signExtend 64 := by
                have hg : h6.getReg .x24 = (h5.getByte (h5.getReg .x13 + signExtend12 100#12)).signExtend 64 := by
                  simp [h6, MachineState.getReg_setPC, MachineState.getReg_setReg_eq]
                rw [hg, h5_fl_addr]
                have hgetb : h5.getByte (BitVec.ofNat 64 (VM_DATA_BASE + (OFF_TAG_INFO + 57 + tid))) = flB := by
                  rw [hflB_eq]; exact (hinv.blob.of_mem_eq (h' := h5) h3_mem) _ hfl_pos
                rw [hgetb]
              have h6_s9 : h6.getReg .x25 = BitVec.ofNat 64 opB.toNat := by
                simpa [h6, MachineState.setPC, MachineState.setReg, MachineState.getReg] using h5_s9
              have st_lzc := vmBlk b_bl_lz_chk (by decide) h6 h6_pc trivial
              set h7 := b_bl_lz_chk.res.toState h6
              have h7_inv : BootInv h7 h0 acc st1 :=
                { lenLe := hinv.lenLe,
                  sp := h3_boot.1.trans hinv.sp,
                  s0 := h3_boot.2.1.trans hinv.s0, s1 := h3_boot.2.2.1.trans hinv.s1,
                  bs := { posLe := h3_bs.posLe, bsEq := h3_bs.bsEq, bufLt := h3_bs.bufLt, remLe := h3_bs.remLe,
                          s2 := h3_bs.s2, s3 := h3_bs.s3, s4 := h3_bs.s4 },
                  blob := hinv.blob.of_mem_eq (h' := h7) h3_mem,
                  uops := fun i hi => (h3_mem _).trans (hinv.uops i hi),
                  zeroTail := fun i hge hilt => (h3_mem _).trans (hinv.zeroTail i hge hilt),
                  outM := fun a ha => (h3_mem a).trans (hinv.outM a ha) }
              have st_pre : Steps emuKeygenImage h (1 + 2 + ktag + 1 + 1 + 1) (1 + 2 + ktag + 1 + 1 + 1) h7 :=
                Steps.of_eq (((((st_chk.trans st_tag1).trans st_tag2).trans st_op).trans st_fl).trans st_lzc)
                  (by dsimp only [b_bl_chk.res, b_bl_tag.res, b_bl_lz_chk.res])
                  (by dsimp only [b_bl_chk.res, b_bl_tag.res, b_bl_lz_chk.res])
              by_cases hlz : (flB.toNat &&& 128) ≠ 0
              · have hlzb : ((flB.toNat &&& 128) != 0) = true := bne_iff_ne.mpr hlz
                simp only [hlzb, ↓reduceIte] at hdec
                by_cases hbad : (flB.toNat &&& 15) == 0 ∨ (lzLen opB.toNat tid) == 0 ∨ (lzLen opB.toNat tid) > rem + 1
                · rw [if_pos hbad] at hdec; cases hdec
                · rw [if_neg hbad] at hdec
                  have hdb_pos : 0 < (flB.toNat &&& 15) := by
                    have : (flB.toNat &&& 15) ≠ 0 := fun h0 => hbad (Or.inl (beq_iff_eq.mpr h0)); omega
                  have hdb_lt : (flB.toNat &&& 15) < 16 := by
                    have := Nat.and_le_right (n := flB.toNat) (m := 15); omega
                  have hln_pos : 0 < (lzLen opB.toNat tid) := by
                    have : (lzLen opB.toNat tid) ≠ 0 := fun h0 => hbad (Or.inr (Or.inl (beq_iff_eq.mpr h0))); omega
                  have hln_le : (lzLen opB.toNat tid) ≤ rem + 1 := by
                    have : ¬ ((lzLen opB.toNat tid) > rem + 1) := fun hgt => hbad (Or.inr (Or.inr hgt)); omega
                  cases hrb : readBits (flB.toNat &&& 15) st1 with
                  | none => rw [hrb] at hdec; cases hdec
                  | some prb =>
                    rcases prb with ⟨d0, st2⟩
                    rw [hrb] at hdec; simp only [Bind.bind, Option.bind_some] at hdec
                    cases hlzc : lzCopyAux (lzBias opB.toNat flB.toNat) (d0 + 1) (lzLen opB.toNat tid) acc with
                    | none => rw [hlzc] at hdec; cases hdec
                    | some acc' =>
                      rw [hlzc] at hdec; simp only [Bind.bind, Option.bind_some] at hdec
                      have ⟨hd_le, hacc'_len⟩ := lzCopyAux_dist_le (lzBias opB.toNat flB.toNat) (d0 + 1) (lzLen opB.toNat tid) acc acc' hln_pos hlzc
                      have h7_pc : h7.pc = PV 9 := by
                        simp only [h7, Result.toState_pc, b_bl_lz_chk.res, E.eval, BinOp.eval, CmpOp.eval]
                        simp only [h6_s8, signExtend_byte_bge_zero flB, decide_eq_false hlz]; decide
                      have st_dc := vmBlk b_lz_dist_call (by decide) h7 h7_pc trivial
                      set hdc := b_lz_dist_call.res.toState h7
                      have hdc_a0 : hdc.getReg .x10 = BitVec.ofNat 64 (flB.toNat &&& 15) := by
                        change h7.getReg .x24 &&& 15#64 = _
                        rw [show h7.getReg .x24 = flB.signExtend 64 from h6_s8, signExtend_byte_and_15]
                      have hdc_bs : BitStAt hdc st1 :=
                        { posLe := h7_inv.bs.posLe, bsEq := h7_inv.bs.bsEq, bufLt := h7_inv.bs.bufLt, remLe := h7_inv.bs.remLe,
                          s2 := h7_inv.bs.s2, s3 := h7_inv.bs.s3, s4 := h7_inv.bs.s4 }
                      obtain ⟨hrbS, krb, hkrb, st_rb, hrb_pc, hrb_a0, hd0_lt, hrb_bs, hrb_boot, hrb_a3, hrb_mem⟩ :=
                        step_read_bits (retpc := PV 11) hdb_pos (by omega) (h7_inv.blob.of_mem_eq (h' := hdc) (fun _ => rfl)) hdc_bs hrb rfl hdc_a0 rfl (by decide)
                      have st_ptr := vmBlk b_lz_ptr_bias (by decide) hrbS hrb_pc trivial
                      set hp := b_lz_ptr_bias.res.toState hrbS
                      have hp_t0 : (hp.getReg .x8 - hp.getReg .x11) + 0xfffffffffffffff8#64 = VM_UOPS + BitVec.ofNat 64 (8 * (acc.length - (d0 + 1))) := by
                        change hrbS.getReg .x8 - (hrbS.getReg .x11 <<< ((3#64 : Word).toNat % 64)) + 0xfffffffffffffff8#64 = _
                        rw [hrb_boot.2.1.trans h7_inv.s0, hrb_a0]
                        have hsh : ((3#64 : Word).toNat % 64) = 3 := by decide
                        have fold : ∀ a b : Word, a - (b <<< 3) + 0xfffffffffffffff8#64 = a - ((b+1#64) <<< 3) := by
                          intro a b
                          rw [BitVec.shiftLeft_add_distrib, ← sub_sub, sub_eq_add_neg _ ((1#64 : Word) <<< 3), show -((1#64 : Word) <<< 3) = 0xfffffffffffffff8#64 by decide]
                        rw [hsh, fold]; apply BitVec.eq_of_toNat_eq
                        simp only [VM_UOPS, N_UOPS, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_shiftLeft,
                          BitVec.toNat_ofNat, Nat.shiftLeft_eq] at hacc_lt hd_le ⊢
                        have : d0 < 2 ^ 16 := lt_of_lt_of_le hd0_lt (Nat.pow_le_pow_right (by decide) (by omega))
                        omega
                      have hp_t2 : hp.getReg .x7 = lzBias opB.toNat flB.toNat := by
                        change ((hrbS.getReg .x24 &&& 48#64) <<< ((31#64 : Word).toNat % 64)) |||
                          ((hrbS.getReg .x24 &&& 64#64) <<< ((hrbS.getReg .x25 ).toNat % 64)) = _
                        rw [hrb_boot.2.2.2.2.2.trans h6_s9, hrb_boot.2.2.2.2.1.trans h6_s8]
                        unfold lzBias
                        rw [show BitVec.ofNat 8 flB.toNat = flB by simp]
                      have hp_s9 : hp.getReg .x25 = BitVec.ofNat 64 (lzLen opB.toNat tid) := by
                        change hrbS.getReg .x25 &&& hrbS.getReg .x13 = _
                        rw [hrb_boot.2.2.2.2.2.trans h6_s9, hrb_a3.trans h5_t0]
                        unfold lzLen; rw [BitVec.ofNat_toNat, BitVec.ofNat_toNat]; try rfl
                      have hp_inv : BootInv hp h0 acc st2 :=
                        { lenLe := h7_inv.lenLe, sp := hrb_boot.1.trans h7_inv.sp,
                          s0 := hrb_boot.2.1.trans h7_inv.s0, s1 := hrb_boot.2.2.1.trans h7_inv.s1,
                          bs := { posLe := hrb_bs.posLe, bsEq := hrb_bs.bsEq, bufLt := hrb_bs.bufLt, remLe := hrb_bs.remLe,
                                  s2 := hrb_bs.s2, s3 := hrb_bs.s3, s4 := hrb_bs.s4 },
                          blob := h7_inv.blob.of_mem_eq (h' := hp) hrb_mem,
                          uops := fun i hi => (hrb_mem _).trans (h7_inv.uops i hi),
                          zeroTail := fun i hge hilt => (hrb_mem _).trans (h7_inv.zeroTail i hge hilt),
                          outM := fun a ha => (hrb_mem a).trans (h7_inv.outM a ha) }
                      obtain ⟨hcp, st_cp, hcp_pc, hcp_inv, _⟩ :=
                        step_lz_cp (lzBias opB.toNat flB.toNat) (d0 + 1) (by omega) (lzLen opB.toNat tid) hln_pos
                          hd_le (by omega) hlzc hp_inv rfl hp_t0 hp_t2 hp_s9
                      have st_end := vmBlk b_lz_end (by decide) hcp hcp_pc trivial
                      -- Route copies through the literal path's JAL, even for the final token.
                      set hback := b_lz_end.res.toState hcp
                      have st_link := vmBlk b_link (by decide) hback rfl trivial
                      set h8 := b_link.res.toState hback
                      have h8_inv : BootInv h8 h0 acc' st2 :=
                        { lenLe := hcp_inv.lenLe, sp := hcp_inv.sp, s0 := hcp_inv.s0, s1 := hcp_inv.s1,
                          bs := { posLe := hcp_inv.bs.posLe, bsEq := hcp_inv.bs.bsEq, bufLt := hcp_inv.bs.bufLt, remLe := hcp_inv.bs.remLe,
                                  s2 := hcp_inv.bs.s2, s3 := hcp_inv.bs.s3, s4 := hcp_inv.bs.s4 },
                          blob := hcp_inv.blob, uops := hcp_inv.uops, zeroTail := hcp_inv.zeroTail, outM := hcp_inv.outM }
                      obtain ⟨hf', ktail, stf, hktail, st_tail, hf'_pc, hf'_link, hf'_inv, hout_len⟩ :=
                        ih (rem + 1 - (lzLen opB.toNat tid)) (by omega) fuel (by omega) hdec h8_inv rfl (fun _ => rfl)
                      have st_lz_all : Steps emuKeygenImage h7 (2 + krb + 7 + 7 * (lzLen opB.toNat tid) + 2)
                          (2 + krb + 7 + 7 * (lzLen opB.toNat tid) + 2) h8 :=
                        Steps.of_eq (((((st_dc.trans st_rb).trans st_ptr).trans st_cp).trans st_end).trans st_link)
                          (by dsimp only [b_lz_dist_call.res, b_lz_ptr_bias.res, b_lz_end.res, b_link.res])
                          (by dsimp only [b_lz_dist_call.res, b_lz_ptr_bias.res, b_lz_end.res, b_link.res])
                      exact ⟨hf', (1 + 2 + ktag + 1 + 1 + 1) + (2 + krb + 7 + 7 * (lzLen opB.toNat tid) + 2) + ktail, stf,
                        by omega, (st_pre.trans st_lz_all).trans st_tail, hf'_pc, hf'_link, hf'_inv, hout_len⟩
              · have hlz_0 : (flB.toNat &&& 128) = 0 := by omega
                have hlzb : ((flB.toNat &&& 128) != 0) = false := by simp [hlz_0]
                simp only [hlzb, Bool.false_eq_true, ↓reduceIte] at hdec
                have h7_pc : h7.pc = PC_BOOT_LIT := by
                  simp only [h7, Result.toState_pc, b_bl_lz_chk.res, E.eval, BinOp.eval, CmpOp.eval]
                  simp only [h6_s8, signExtend_byte_bge_zero flB, decide_eq_true hlz_0]; decide
                have h7_s8 : h7.getReg .x24 = BitVec.ofNat 64 flB.toNat :=
                  (show h7.getReg .x24 = flB.signExtend 64 from h6_s8).trans (signExtend_byte_eq_ofNat flB hlz_0)
                have h7_s9 : h7.getReg .x25 = BitVec.ofNat 64 opB.toNat := h6_s9
                have hsplit_lit : ∃ rd8 rs1_8 rs2_8 imm st2 st3 st4 st5,
                    (if flB.toNat &&& 32 != 0 then vmRegDecode vmTReg st1 else some (0, st1)) = some (rd8, st2) ∧
                    (if flB.toNat &&& 32 != 0 && flB.toNat &&& 2 != 0 then some (rd8, st2)
                     else if flB.toNat &&& 1 != 0 then vmRegDecode vmTReg st2 else some (0, st2)) = some (rs1_8, st3) ∧
                    (if flB.toNat &&& 64 != 0 then vmRegDecode vmTReg st3 else some (0, st3)) = some (rs2_8, st4) ∧
                    (if flB.toNat &&& 28 == 0 then some (0#64, st4)
                     else do let (w0, st7) ← vmImmediate vmTImm st4; some (w0 <<< immShiftAmt flB.toNat, st7)) = some (imm, st5) ∧
                    vmDecodeAux vmTTag vmTReg vmTImm vmTagInfo fuel rem st5
                      (packUop opB.toNat rd8 rs1_8 rs2_8 imm :: acc) = some out := by
                  have htail3 : ∀ rd8 rs1_8 rs2_8 st4,
                      (do
                        let (immW, st8) ←
                          if flB.toNat &&& 28 == 0 then some (0#64, st4)
                          else do let (w0, st7) ← vmImmediate vmTImm st4; some (w0 <<< immShiftAmt flB.toNat, st7)
                        vmDecodeAux vmTTag vmTReg vmTImm vmTagInfo fuel rem st8
                          (packUop opB.toNat rd8 rs1_8 rs2_8 immW :: acc)) = some out →
                      ∃ imm st5,
                        (if flB.toNat &&& 28 == 0 then some (0#64, st4)
                         else do let (w0, st7) ← vmImmediate vmTImm st4; some (w0 <<< immShiftAmt flB.toNat, st7)) = some (imm, st5) ∧
                        vmDecodeAux vmTTag vmTReg vmTImm vmTagInfo fuel rem st5
                          (packUop opB.toNat rd8 rs1_8 rs2_8 imm :: acc) = some out := by
                    intro rd8 rs1_8 rs2_8 st4 ht
                    by_cases h16 : (flB.toNat &&& 28 == 0) = true
                    · simp only [h16, ↓reduceIte, Bind.bind, Option.bind_some] at ht ⊢
                      exact ⟨0#64, st4, rfl, ht⟩
                    · simp only [h16, ↓reduceIte] at ht ⊢
                      cases him : vmImmediate vmTImm st4 with
                      | none => simp [him] at ht
                      | some p =>
                        rcases p with ⟨w0, st7⟩
                        simp only [him, Bind.bind, Option.bind_some] at ht ⊢
                        exact ⟨w0 <<< immShiftAmt flB.toNat, st7, rfl, ht⟩
                  have htail2 : ∀ rd8 rs1_8 st3,
                      (do
                        let (rs2_8, st4) ← if flB.toNat &&& 64 != 0 then vmRegDecode vmTReg st3 else some (0, st3)
                        let (immW, st8) ←
                          if flB.toNat &&& 28 == 0 then some (0#64, st4)
                          else do let (w0, st7) ← vmImmediate vmTImm st4; some (w0 <<< immShiftAmt flB.toNat, st7)
                        vmDecodeAux vmTTag vmTReg vmTImm vmTagInfo fuel rem st8
                          (packUop opB.toNat rd8 rs1_8 rs2_8 immW :: acc)) = some out →
                      ∃ rs2_8 imm st4 st5,
                        (if flB.toNat &&& 64 != 0 then vmRegDecode vmTReg st3 else some (0, st3)) = some (rs2_8, st4) ∧
                        (if flB.toNat &&& 28 == 0 then some (0#64, st4)
                         else do let (w0, st7) ← vmImmediate vmTImm st4; some (w0 <<< immShiftAmt flB.toNat, st7)) = some (imm, st5) ∧
                        vmDecodeAux vmTTag vmTReg vmTImm vmTagInfo fuel rem st5
                          (packUop opB.toNat rd8 rs1_8 rs2_8 imm :: acc) = some out := by
                    intro rd8 rs1_8 st3 ht
                    by_cases h8 : (flB.toNat &&& 64 != 0) = true
                    · simp only [h8, ↓reduceIte] at ht ⊢
                      cases hr : vmRegDecode vmTReg st3 with
                      | none => simp [hr] at ht
                      | some p =>
                        rcases p with ⟨rs2_8, st4⟩
                        simp only [hr, Bind.bind, Option.bind_some] at ht
                        obtain ⟨imm, st5, hi, hd⟩ := htail3 rd8 rs1_8 rs2_8 st4 ht
                        exact ⟨rs2_8, imm, st4, st5, rfl, hi, hd⟩
                    · simp only [h8, ↓reduceIte, Bind.bind, Option.bind_some] at ht ⊢
                      obtain ⟨imm, st5, hi, hd⟩ := htail3 rd8 rs1_8 0 st3 ht
                      exact ⟨0, imm, st3, st5, rfl, hi, hd⟩
                  have htail1 : ∀ rd8 st2,
                      (do
                        let (rs1_8, st3) ←
                          if flB.toNat &&& 32 != 0 && flB.toNat &&& 2 != 0 then some (rd8, st2)
                          else if flB.toNat &&& 1 != 0 then vmRegDecode vmTReg st2 else some (0, st2)
                        let (rs2_8, st4) ← if flB.toNat &&& 64 != 0 then vmRegDecode vmTReg st3 else some (0, st3)
                        let (immW, st8) ←
                          if flB.toNat &&& 28 == 0 then some (0#64, st4)
                          else do let (w0, st7) ← vmImmediate vmTImm st4; some (w0 <<< immShiftAmt flB.toNat, st7)
                        vmDecodeAux vmTTag vmTReg vmTImm vmTagInfo fuel rem st8
                          (packUop opB.toNat rd8 rs1_8 rs2_8 immW :: acc)) = some out →
                      ∃ rs1_8 rs2_8 imm st3 st4 st5,
                        (if flB.toNat &&& 32 != 0 && flB.toNat &&& 2 != 0 then some (rd8, st2)
                         else if flB.toNat &&& 1 != 0 then vmRegDecode vmTReg st2 else some (0, st2)) = some (rs1_8, st3) ∧
                        (if flB.toNat &&& 64 != 0 then vmRegDecode vmTReg st3 else some (0, st3)) = some (rs2_8, st4) ∧
                        (if flB.toNat &&& 28 == 0 then some (0#64, st4)
                         else do let (w0, st7) ← vmImmediate vmTImm st4; some (w0 <<< immShiftAmt flB.toNat, st7)) = some (imm, st5) ∧
                        vmDecodeAux vmTTag vmTReg vmTImm vmTagInfo fuel rem st5
                          (packUop opB.toNat rd8 rs1_8 rs2_8 imm :: acc) = some out := by
                    intro rd8 st2 ht
                    by_cases h14 : (flB.toNat &&& 32 != 0 && flB.toNat &&& 2 != 0) = true
                    · simp only [h14, ↓reduceIte, Bind.bind, Option.bind_some] at ht ⊢
                      obtain ⟨rs2_8, imm, st4, st5, hr2, hi, hd⟩ := htail2 rd8 rd8 st2 ht
                      exact ⟨rd8, rs2_8, imm, st2, st4, st5, rfl, hr2, hi, hd⟩
                    · simp only [h14, ↓reduceIte] at ht ⊢
                      by_cases h2 : (flB.toNat &&& 1 != 0) = true
                      · simp only [h2, ↓reduceIte] at ht ⊢
                        cases hr : vmRegDecode vmTReg st2 with
                        | none => simp [hr] at ht
                        | some p =>
                          rcases p with ⟨rs1_8, st3⟩
                          simp only [hr, Bind.bind, Option.bind_some] at ht
                          obtain ⟨rs2_8, imm, st4, st5, hr2, hi, hd⟩ := htail2 rd8 rs1_8 st3 ht
                          exact ⟨rs1_8, rs2_8, imm, st3, st4, st5, rfl, hr2, hi, hd⟩
                      · simp only [h2, ↓reduceIte, Bind.bind, Option.bind_some] at ht ⊢
                        obtain ⟨rs2_8, imm, st4, st5, hr2, hi, hd⟩ := htail2 rd8 0 st2 ht
                        exact ⟨0, rs2_8, imm, st2, st4, st5, rfl, hr2, hi, hd⟩
                  by_cases h1 : (flB.toNat &&& 32 != 0) = true
                  · rw [if_pos h1] at hdec
                    cases hr : vmRegDecode vmTReg st1 with
                    | none => simp [hr] at hdec
                    | some p =>
                      rcases p with ⟨rd8, st2⟩
                      rw [hr] at hdec; simp only [Bind.bind, Option.bind_some] at hdec
                      obtain ⟨rs1_8, rs2_8, imm, st3, st4, st5, hr1, hr2, hi, hd⟩ := htail1 rd8 st2 hdec
                      exact ⟨rd8, rs1_8, rs2_8, imm, st2, st3, st4, st5, (by rw [if_pos h1]), hr1, hr2, hi, hd⟩
                  · rw [if_neg h1] at hdec
                    obtain ⟨rs1_8, rs2_8, imm, st3, st4, st5, hr1, hr2, hi, hd⟩ := htail1 0 st1 hdec
                    exact ⟨0, rs1_8, rs2_8, imm, st1, st3, st4, st5, by rw [if_neg h1], hr1, hr2, hi, hd⟩
                obtain ⟨rd8, rs1_8, rs2_8, imm, st2, st3, st4, st5, hrd, hrs1, hrs2, himm, hdec4⟩ := hsplit_lit
                have hflags : flB.toNat &&& 32 = 0 → flB.toNat &&& 2 = 0 := by
                  have hget : vmTagInfo.getD (2*tid+1) 0#8 = flB := by
                    simp [List.getD, hflB]
                  have ha := literal_flags ⟨tid,tidlt⟩
                  simp only [hget,hlz_0,true_implies] at ha
                  exact ha
                obtain ⟨hl8, klit, hklit, st_lit, hl8_pc, hl8_link, hl8_inv⟩ :=
                  step_boot_lit hacc_lt h7_inv h7_pc h7_s8 h7_s9 hflags hrd hrs1 hrs2 himm
                obtain ⟨hf', ktail, stf, hktail, st_tail, hf'_pc, hf'_link, hf'_inv, hout_len⟩ :=
                  ih rem (by omega) fuel (by simp; omega) hdec4 hl8_inv hl8_pc (fun _ => hl8_link)
                exact ⟨hf', (1 + 2 + ktag + 1 + 1 + 1) + klit + ktail, stf, by omega,
                  (st_pre.trans st_lit).trans st_tail, hf'_pc, hf'_link, hf'_inv, hout_len⟩

theorem step_zero_blob :
    ∀ n k (_hn : 0 < n) (_hk : k + n = KG_BLOB_DWORDS) {h : MachineState},
      h.pc = PC_ZERO_BLOB →
      h.getReg .x2 = BitVec.ofNat 64 (VM_DATA_BASE + 8 * k) →
      h.getReg .x18 = 0xffffb0#64 →
      ∃ h', Steps emuKeygenImage h (3 * n) (3 * n) h' ∧
        h'.pc = PV 89 ∧
        (∀ r : Reg, r ≠ .x2 → h'.getReg r = h.getReg r) ∧
        (∀ a : Word, h'.getMem a =
          if ∃ j < n, a = BitVec.ofNat 64 (VM_DATA_BASE + 8 * (k + j)) then 0#64 else h.getMem a) := by
  intro n
  induction n with
  | zero => intro _ hn; omega
  | succ n ih =>
    intro k _ hk h hpc hsp ht0
    have hv : accessValid (BitVec.ofNat 64 (VM_DATA_BASE + 8 * k)) 8 = true := by
      apply accessValid_of_nat _ 8
      · simp only [BitVec.toNat_ofNat, VM_DATA_BASE, KG_BLOB_DWORDS, MEMORY_BYTES] at hk ⊢; omega
      · simp only [BitVec.toNat_ofNat, VM_DATA_BASE, KG_BLOB_DWORDS] at hk ⊢; omega
    have hobl : b_zero_blob.res.obligs h := by
      simp only [Result.obligs, b_zero_blob.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
        hsp, BitVec.add_zero]
      exact hv
    have st1 := vmBlk b_zero_blob (by decide) h hpc hobl
    set h1 := b_zero_blob.res.toState h
    have h1_sp : h1.getReg .x2 = BitVec.ofNat 64 (VM_DATA_BASE + 8 * (k + 1)) := by
      change h.getReg .x2 + 8#64 = _
      rw [hsp]; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, VM_DATA_BASE, KG_BLOB_DWORDS] at hk ⊢; omega
    have h1_mem : ∀ a, h1.getMem a =
        if a = BitVec.ofNat 64 (VM_DATA_BASE + 8 * k) then 0#64 else h.getMem a := by
      intro a
      simp only [h1, Result.toState_getMem, b_zero_blob.res, memEval, Addr.eval, E.eval,
        hsp, BitVec.add_zero]
    have h1_reg : ∀ r : Reg, r ≠ .x2 → h1.getReg r = h.getReg r := fun r hr => by
      cases r <;> first | exact absurd rfl hr | rfl
    by_cases hn0 : n = 0
    · rw [hn0] at hk ⊢
      have hk_last : k = 317 := by unfold KG_BLOB_DWORDS at hk; omega
      have h1_pc : h1.pc = PV 89 := by
        simp only [h1, Result.toState_pc, b_zero_blob.res, E.eval, BinOp.eval, CmpOp.eval]
        simp only [show h.getReg .x2 + 8#64 = BitVec.ofNat 64 (VM_DATA_BASE + 8 * (k + 1)) from h1_sp,
            hk_last, ht0]; decide
      refine ⟨h1, Steps.of_eq st1 (by dsimp only [b_zero_blob.res]) (by dsimp only [b_zero_blob.res]),
        h1_pc, h1_reg, fun a => ?_⟩
      rw [h1_mem]
      by_cases heq : a = BitVec.ofNat 64 (VM_DATA_BASE + 8 * k)
      · rw [if_pos heq, if_pos ⟨0, by omega, by simpa using heq⟩]
      · rw [if_neg heq, if_neg (by rintro ⟨j, hj, rfl⟩; exact heq (by congr 2; omega))]
    · have hult : BitVec.ult (BitVec.ofNat 64 (VM_DATA_BASE + 8 * (k + 1))) 0xffffb0#64 = true := by
        simp only [BitVec.ult, BitVec.toNat_ofNat, VM_DATA_BASE, KG_BLOB_DWORDS, decide_eq_true_eq] at hk ⊢; omega
      have h1_pc : h1.pc = PC_ZERO_BLOB := by
        simp only [h1, Result.toState_pc, b_zero_blob.res, E.eval, BinOp.eval, CmpOp.eval]
        simp only [show h.getReg .x2 + 8#64 = BitVec.ofNat 64 (VM_DATA_BASE + 8 * (k + 1)) from h1_sp,
            ht0, hult]; decide
      obtain ⟨h2, st2, h2_pc, h2_reg, h2_mem⟩ :=
        ih (k + 1) (by omega) (by omega) h1_pc h1_sp ((h1_reg .x18 (by decide)).trans ht0)
      refine ⟨h2, Steps.of_eq (st1.trans st2) (by dsimp only [b_zero_blob.res]; omega) (by dsimp only [b_zero_blob.res]; omega),
        h2_pc, fun r hr => (h2_reg r hr).trans (h1_reg r hr), fun a => ?_⟩
      rw [h2_mem a, h1_mem a]
      by_cases hex : ∃ j < n, a = BitVec.ofNat 64 (VM_DATA_BASE + 8 * (k + 1 + j))
      · obtain ⟨j, hj, rfl⟩ := hex
        rw [if_pos ⟨j, hj, rfl⟩, if_pos ⟨j + 1, by omega, by congr 2; omega⟩]
      · rw [if_neg hex]
        by_cases heq : a = BitVec.ofNat 64 (VM_DATA_BASE + 8 * k)
        · rw [if_pos heq, if_pos ⟨0, by omega, by simpa using heq⟩]
        · rw [if_neg heq, if_neg]
          rintro ⟨j, hj, rfl⟩
          cases j with
          | zero => exact heq (by simp)
          | succ j' => exact hex ⟨j', by omega, by congr 2; omega⟩

/-! ### 7. End-to-end boot theorem `boot_unpack` -/

private theorem writeBytesAsWords_nil (s : MachineState) (base : Word) :
    s.writeBytesAsWords base [] = s := by
  unfold MachineState.writeBytesAsWords; rfl

private theorem writeBytesAsWords_append_mul8 :
    ∀ (n : Nat) (s : MachineState) (base : Word) (xs ys : List Byte),
      xs.length = 8 * n →
      s.writeBytesAsWords base (xs ++ ys) =
        (s.writeBytesAsWords base xs).writeBytesAsWords (base + BitVec.ofNat 64 (8 * n)) ys := by
  intro n
  induction n with
  | zero =>
    intro s base xs ys hx
    have : xs = [] := List.eq_nil_of_length_eq_zero hx
    subst this; simp [writeBytesAsWords_nil]
  | succ n ih =>
    intro s base xs ys hx
    have hne : xs ≠ [] := by intro h; subst h; simp at hx
    rcases List.exists_cons_of_ne_nil hne with ⟨b, bs, rfl⟩
    have htake : ((b :: bs) ++ ys).take 8 = (b :: bs).take 8 := by
      rw [List.take_append_of_le_length (by omega)]
    have hdrop : ((b :: bs) ++ ys).drop 8 = (b :: bs).drop 8 ++ ys := by
      rw [List.drop_append_of_le_length (by omega)]
    rw [List.cons_append, MachineState.writeBytesAsWords, MachineState.writeBytesAsWords]
    rw [← List.cons_append, htake, hdrop]
    have hlen : ((b :: bs).drop 8).length = 8 * n := by
      simp only [List.length_drop, List.length_cons] at hx ⊢; omega
    rw [ih _ (base + 8) _ _ hlen]
    congr 1
    have h8 : (8 : Word) + BitVec.ofNat 64 (8 * n) = BitVec.ofNat 64 (8 * (n + 1)) := by
      rw [show (8 : Word) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add]; congr 1; omega
    rw [BitVec.add_assoc, h8]

private theorem writeBytesAsWords_mem_only :
    ∀ (n : Nat) (s : MachineState) (base : Word) (xs : List Byte) (a : Word),
      xs.length = 8 * n →
      (∀ j < n, a ≠ base + BitVec.ofNat 64 (8 * j)) →
      (s.writeBytesAsWords base xs).getMem a = s.getMem a := by
  intro n
  induction n with
  | zero =>
    intro s base xs a hx _
    have : xs = [] := List.eq_nil_of_length_eq_zero hx
    subst this; rw [writeBytesAsWords_nil]
  | succ n ih =>
    intro s base xs a hx hne
    have hne0 : xs ≠ [] := by intro h; subst h; simp at hx
    rcases List.exists_cons_of_ne_nil hne0 with ⟨b, bs, rfl⟩
    rw [MachineState.writeBytesAsWords]
    rw [ih _ (base + 8) _ a (by simp only [List.length_drop, List.length_cons] at hx ⊢; omega) (fun j hj => by
      have := hne (j + 1) (by omega)
      have heq : base + 8 + BitVec.ofNat 64 (8 * j) = base + BitVec.ofNat 64 (8 * (j + 1)) := by
        have h8 : (8 : Word) + BitVec.ofNat 64 (8 * j) = BitVec.ofNat 64 (8 * (j + 1)) := by
          rw [show (8 : Word) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add]; congr 1; omega
        rw [BitVec.add_assoc, h8]
      rw [heq]; exact this)]
    exact setMem_getMem_ne s _ (by simpa using hne 0 (by omega))

private theorem writeBytesAsWords_s54KgData_mem_only (s : MachineState) (a : Word)
    (hne : ∀ j < 10, a ≠ 0xffffb0#64 + BitVec.ofNat 64 (8 * j)) :
    (s.writeBytesAsWords 0xffffb0#64 s54KgData).getMem a = s.getMem a :=
  writeBytesAsWords_mem_only 10 s 0xffffb0#64 s54KgData a (by simp [s54Kg_dataLen]) hne

private theorem writeBytesAsWords_congr_mem (s1 s2 : MachineState) (base : Word) (bs : List Byte) (a : Word)
    (heq : s1.getMem a = s2.getMem a) :
    (s1.writeBytesAsWords base bs).getMem a = (s2.writeBytesAsWords base bs).getMem a := by
  induction bs using WellFounded.induction (measure List.length).wf generalizing s1 s2 base with
  | h bs ih =>
    cases bs with
    | nil => rw [writeBytesAsWords_nil, writeBytesAsWords_nil]; exact heq
    | cons b bs' =>
      rw [MachineState.writeBytesAsWords, MachineState.writeBytesAsWords]
      apply ih ((b :: bs').drop 8) (by show ((b :: bs').drop 8).length < (b :: bs').length; simp)
      by_cases hhit : a = base
      · subst hhit; simp [MachineState.setMem, MachineState.getMem]
      · rw [setMem_getMem_ne s1 _ hhit, setMem_getMem_ne s2 _ hhit, heq]

private theorem getMem_emuKgInit_vs_natKgInit (sk : SecretKey) (a : Word)
    (hnotblob : ∀ j < KG_BLOB_DWORDS, a ≠ BitVec.ofNat 64 (VM_DATA_BASE + 8 * j)) :
    (emuKgInit sk).getMem a = (natKgInit sk).getMem a := by
  unfold emuKgInit natKgInit
  change ((initialMachine.writeBytesAsWords (BitVec.ofNat 64 (dataBase emuKeygenImage)) emuKeygenImage.data).writeBytesAsWords
    (BitVec.ofNat 64 0) (bytes sk)).getMem a =
    ((initialMachine.writeBytesAsWords (BitVec.ofNat 64 (dataBase s54KgImage)) s54KgImage.data).writeBytesAsWords
    (BitVec.ofNat 64 0) (bytes sk)).getMem a
  apply writeBytesAsWords_congr_mem
  rw [emuKeygen_dataBase, dataBase_s54Kg]
  change (initialMachine.writeBytesAsWords (BitVec.ofNat 64 VM_DATA_BASE) vmKgData).getMem a =
    (initialMachine.writeBytesAsWords 0xffffb0#64 s54KgData).getMem a
  have hsplit : vmKgData = vmKgData.take KG_BLOB_PAD ++ vmKgData.drop KG_BLOB_PAD := (List.take_append_drop KG_BLOB_PAD vmKgData).symm
  rw [hsplit, writeBytesAsWords_append_mul8 KG_BLOB_DWORDS initialMachine (BitVec.ofNat 64 VM_DATA_BASE)
      (vmKgData.take KG_BLOB_PAD) (vmKgData.drop KG_BLOB_PAD) (by simp [vmKgData_len, KG_BLOB_PAD, KG_BLOB_DWORDS])]
  have hbase_eq : BitVec.ofNat 64 VM_DATA_BASE + BitVec.ofNat 64 (8 * KG_BLOB_DWORDS) = 0xffffb0#64 := by decide
  rw [hbase_eq, vmKgData_tail]
  apply writeBytesAsWords_congr_mem
  apply writeBytesAsWords_mem_only KG_BLOB_DWORDS initialMachine (BitVec.ofNat 64 VM_DATA_BASE) (vmKgData.take KG_BLOB_PAD) a
    (by simp [vmKgData_len, KG_BLOB_PAD, KG_BLOB_DWORDS])
  intro j hj
  have heq : BitVec.ofNat 64 VM_DATA_BASE + BitVec.ofNat 64 (8 * j) = BitVec.ofNat 64 (VM_DATA_BASE + 8 * j) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, VM_DATA_BASE, KG_BLOB_DWORDS] at hj ⊢; omega
  rw [heq]; exact hnotblob j hj

private theorem getMem_natKgInit_blob_zero (sk : SecretKey) (j : Nat) (hj : j < KG_BLOB_DWORDS) :
    (natKgInit sk).getMem (BitVec.ofNat 64 (VM_DATA_BASE + 8 * j)) = 0#64 := by
  unfold natKgInit
  change ((initialMachine.writeBytesAsWords (BitVec.ofNat 64 (dataBase s54KgImage)) s54KgImage.data).writeBytesAsWords
    (BitVec.ofNat 64 0) (bytes sk)).getMem (BitVec.ofNat 64 (VM_DATA_BASE + 8 * j)) = 0#64
  rw [dataBase_s54Kg]
  rw [writeBytesAsWords_mem_only 4 _ (BitVec.ofNat 64 0) (bytes sk) _ (by simp [bytes]) (fun i hi => by
    intro heq; have hto := congrArg BitVec.toNat heq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, VM_DATA_BASE, KG_BLOB_DWORDS] at hj hto; omega)]
  change (initialMachine.writeBytesAsWords 0xffffb0#64 s54KgData).getMem (BitVec.ofNat 64 (VM_DATA_BASE + 8 * j)) = 0#64
  rw [writeBytesAsWords_s54KgData_mem_only initialMachine _ (fun i hi => by
    intro heq; have hto := congrArg BitVec.toNat heq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, VM_DATA_BASE, KG_BLOB_DWORDS] at hj hto; omega)]
  rfl

private theorem getMem_emuKgInit_vm_zero (sk : SecretKey) (a : Word)
    (ha : VM_LO ≤ a.toNat ∧ a.toNat < VM_HI) :
    (emuKgInit sk).getMem a = 0#64 := by
  unfold emuKgInit
  change ((initialMachine.writeBytesAsWords (BitVec.ofNat 64 (dataBase emuKeygenImage)) emuKeygenImage.data).writeBytesAsWords
    (BitVec.ofNat 64 0) (bytes sk)).getMem a = 0#64
  rw [emuKeygen_dataBase]
  rw [writeBytesAsWords_mem_only 4 _ (BitVec.ofNat 64 0) (bytes sk) _ (by simp [bytes]) (fun i hi => by
    intro heq; have hto := congrArg BitVec.toNat heq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, VM_LO, VM_HI] at ha hto; omega)]
  change (initialMachine.writeBytesAsWords (BitVec.ofNat 64 VM_DATA_BASE) vmKgData).getMem a = 0#64
  have hsplit : vmKgData = vmKgData.take KG_BLOB_PAD ++ vmKgData.drop KG_BLOB_PAD := (List.take_append_drop KG_BLOB_PAD vmKgData).symm
  rw [hsplit, writeBytesAsWords_append_mul8 KG_BLOB_DWORDS initialMachine (BitVec.ofNat 64 VM_DATA_BASE)
      (vmKgData.take KG_BLOB_PAD) (vmKgData.drop KG_BLOB_PAD) (by simp [vmKgData_len, KG_BLOB_PAD, KG_BLOB_DWORDS])]
  have hbase_eq : BitVec.ofNat 64 VM_DATA_BASE + BitVec.ofNat 64 (8 * KG_BLOB_DWORDS) = 0xffffb0#64 := by decide
  rw [hbase_eq, vmKgData_tail]
  rw [writeBytesAsWords_s54KgData_mem_only _ a (fun i hi => by
    intro heq; have hto := congrArg BitVec.toNat heq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, VM_LO, VM_HI] at ha hto; omega)]
  rw [writeBytesAsWords_mem_only KG_BLOB_DWORDS initialMachine (BitVec.ofNat 64 VM_DATA_BASE) (vmKgData.take KG_BLOB_PAD) a
      (by simp [vmKgData_len, KG_BLOB_PAD, KG_BLOB_DWORDS]) (fun i hi => by
    intro heq; have hto := congrArg BitVec.toNat heq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, VM_DATA_BASE, VM_LO, VM_HI, KG_BLOB_DWORDS] at hi ha hto; omega)]
  rfl

private theorem blobAt_emuKgInit (sk : SecretKey) : BlobAt (emuKgInit sk) := by
  intro k hk
  unfold emuKgInit
  change ((initialMachine.writeBytesAsWords (BitVec.ofNat 64 (dataBase emuKeygenImage)) emuKeygenImage.data).writeBytesAsWords
    (BitVec.ofNat 64 0) (bytes sk)).getByte (BitVec.ofNat 64 (VM_DATA_BASE + k)) = vmKgData[k]'hk
  rw [emuKeygen_dataBase]
  simp only [MachineState.getByte]
  rw [writeBytesAsWords_mem_only 4 _ (BitVec.ofNat 64 0) (bytes sk) _ (by simp [bytes]) (fun i hi => by
    intro heq; have hto := congrArg BitVec.toNat heq
    rw [alignToDword_toNat] at hto
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, VM_DATA_BASE] at hto
    rw [vmKgData_len] at hk; omega)]
  have hb := getByte_writeBytesAsWords_eq initialMachine (BitVec.ofNat 64 VM_DATA_BASE) vmKgData
    (by decide) (by rw [vmKgData_len]; decide) k hk
  have heq : BitVec.ofNat 64 VM_DATA_BASE + BitVec.ofNat 64 k = BitVec.ofNat 64 (VM_DATA_BASE + k) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, VM_DATA_BASE]
    rw [vmKgData_len] at hk; omega
  rw [heq] at hb
  exact hb

/-- Full boot unpack theorem: `emuKeygenImage` starting from `emuKgInit sk` reaches `PC_VM_FETCH`
in at most `1,900,000` steps (with `cycles = steps`) satisfying `HostMatches s54KgUops64 h' (natKgInit sk)`. -/
theorem boot_unpack (sk : SecretKey) :
    ∃ h' k, k ≤ 2500000 ∧ Steps emuKeygenImage (emuKgInit sk) k k h' ∧
      HostMatches s54KgUops64 h' (natKgInit sk) := by
  set h0 := emuKgInit sk
  have h0_pc : h0.pc = PV 0 := by
    simp only [h0, emuKgInit, MachineState.pc_setReg, MachineState.pc_writeBytesAsWords]; rfl
  have h0_sp : h0.getReg .x2 = BitVec.ofNat 64 VM_DATA_BASE := by
    simp only [h0, emuKgInit, emuKeygen_dataBase]
    exact MachineState.getReg_setReg_eq (by decide)
  have h0_reg0 : ∀ r : Reg, r ≠ .x2 → h0.getReg r = 0#64 := by
    intro r hr
    have hwb : ∀ (s : MachineState) (b : Word) (bs : List Byte), (s.writeBytesAsWords b bs).getReg r = s.getReg r := by
      intro s b bs
      induction bs using WellFounded.induction (measure List.length).wf generalizing s b with
      | h bs ih =>
        cases bs with
        | nil => rw [writeBytesAsWords_nil]
        | cons b' bs' =>
          rw [MachineState.writeBytesAsWords]
          rw [ih _ (by show ((b' :: bs').drop 8).length < (b' :: bs').length; simp)]
          rfl
    simp only [h0, emuKgInit, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hr), hwb]
    cases r <;> rfl
  -- Step 1: `b_boot_init` (`PV 0 .. PV 2`)
  -- The first count of the immediate table supplies the high zero byte of the end address.
  have hobl0 : b_boot_init.res.obligs h0 := by
    simp only [Result.obligs, b_boot_init.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h0_sp]
    decide
  have htab : h0.getMem (BitVec.ofNat 64 VM_DATA_BASE + 16#64) = 0x0604020100f825d0#64 := by
    change ((initialMachine.writeBytesAsWords (BitVec.ofNat 64 (dataBase emuKeygenImage)) emuKeygenImage.data).writeBytesAsWords
      (BitVec.ofNat 64 0) (bytes sk)).getMem (BitVec.ofNat 64 VM_DATA_BASE + 16#64) = _
    rw [emuKeygen_dataBase]
    rw [writeBytesAsWords_mem_only 4 _ (BitVec.ofNat 64 0) (bytes sk) _ (by simp [bytes]) (fun i hi => by
      intro heq; have hto := congrArg BitVec.toNat heq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, VM_DATA_BASE] at hto; omega)]
    decide +kernel
  have st_init := vmBlk b_boot_init (by decide) h0 h0_pc hobl0
  set h1 := b_boot_init.res.toState h0
  have h1_s2 : h1.getReg .x18 = BitVec.ofNat 64 (VM_DATA_BASE + OFF_BS) := by
    change h0.getReg .x2 + BitVec.ofNat 64 OFF_BS = _
    rw [h0_sp]; decide
  have h1_inv : BootInv h1 h0 [] ⟨OFF_BS, vmKgData.drop OFF_BS, 0, 0⟩ :=
    { lenLe := by simp, sp := h0_sp,
      s0 := by change (0xf80000#64 : Word) = VM_UOPS + BitVec.ofNat 64 (8 * [].length); decide,
      s1 := by
        simp only [h1, Result.toState_getReg, b_boot_init.res, RegFile.get, E.eval, UnOp.eval, Addr.eval, BinOp.eval, h0_sp, htab]
        decide,
      bs := { posLe := by rw [vmKgData_len]; decide, bsEq := rfl, bufLt := by decide, remLe := by decide,
              s2 := h1_s2, s3 := h0_reg0 .x19 (by decide), s4 := h0_reg0 .x20 (by decide) },
      blob := (blobAt_emuKgInit sk).of_mem_eq (h' := h1) (fun _ => rfl),
      uops := fun i hi => by simp at hi,
      zeroTail := fun i _ hilt => getMem_emuKgInit_vm_zero sk _ (by
        simp only [VM_UOPS, VM_LO, VM_HI, N_UOPS, BitVec.toNat_add, BitVec.toNat_ofNat] at hilt ⊢; omega),
      outM := fun _ _ => rfl }
  -- Step 2: `step_boot_loop`
  obtain ⟨h2, klp, stf, hklp, st_lp, h2_pc, h2_link, h2_inv, _, hpos⟩ :=
    step_boot_loop N_UOPS N_UOPS (by simp) vmDecodeKg_eq h1_inv rfl (fun h => absurd h (by decide))
  -- Step 3: `b_boot_done` (`PV 84 .. PV 85`)
  -- The unpacker end pointer already addresses the first free register slot.
  have h2_regs : h2.getReg .x9 = 0xf825d0#64 := h2_inv.s1
  have hobl_done : b_boot_done.res.obligs h2 := by
    simp only [Result.obligs, b_boot_done.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h2_regs] <;> decide
  have st_done := vmBlk b_boot_done (by decide) h2 h2_pc hobl_done
  set h3 := b_boot_done.res.toState h2
  have h3_t0 : h3.getReg .x18 = 0xffffb0#64 := by
    simp only [h3, Result.toState_getReg, b_boot_done.res, RegFile.get, E.eval, BinOp.eval, h2_inv.bs.s2, hpos]
    decide
  have h3_sp : h3.getReg .x2 = BitVec.ofNat 64 (VM_DATA_BASE + 8 * 0) := by
    change h2.getReg .x2 = _; simpa using h2_inv.sp
  have h3_mem : ∀ a, h3.getMem a = if a = 0xf826b8#64 then 0xffffb0#64 else h2.getMem a := by
    intro a
    simp only [h3, Result.toState_getMem, b_boot_done.res, memEval, Addr.eval, E.eval, BinOp.eval,
      h2_regs, h2_inv.bs.s2, hpos]
    rfl
  -- Step 4: `step_zero_blob` (`PV 86 .. PV 88`)
  obtain ⟨h4, st_zb, h4_pc, h4_reg, h4_mem⟩ :=
    step_zero_blob KG_BLOB_DWORDS 0 (by decide) (by decide) rfl h3_sp h3_t0
  -- Step 5: `b_boot_fin` (`PV 89`)
  have st_fin := vmBlk b_boot_fin (by decide) h4 h4_pc trivial
  set h5 := b_boot_fin.res.toState h4
  have h5_mem : ∀ a, h5.getMem a = h4.getMem a := fun _ => rfl
  -- Verify `HostMatches s54KgUops64 h5 (natKgInit sk)`
  have hnat_pc : (natKgInit sk).pc = 0x1000#64 := by
    simp only [natKgInit, MachineState.pc_setReg, MachineState.pc_writeBytesAsWords]; rfl
  have hnat_reg : ∀ r : Reg, (natKgInit sk).getReg r = if r = .x2 then 0xffffb0#64 else 0#64 := by
    intro r
    have hwb : ∀ (s : MachineState) (b : Word) (bs : List Byte), (s.writeBytesAsWords b bs).getReg r = s.getReg r := by
      intro s b bs
      induction bs using WellFounded.induction (measure List.length).wf generalizing s b with
      | h bs ih =>
        cases bs with
        | nil => rw [writeBytesAsWords_nil]
        | cons b' bs' =>
          rw [MachineState.writeBytesAsWords]
          rw [ih _ (by show ((b' :: bs').drop 8).length < (b' :: bs').length; simp)]
          rfl
    unfold natKgInit
    by_cases hr2 : r = .x2
    · subst hr2; rw [if_pos rfl, dataBase_s54Kg]; exact MachineState.getReg_setReg_eq (by decide)
    · rw [if_neg hr2, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hr2), hwb, hwb]; cases r <;> rfl
  refine ⟨h5, 3 + klp + 2 + 3 * KG_BLOB_DWORDS + 1, by simp only [N_UOPS, KG_BLOB_DWORDS] at hklp ⊢; omega,
    Steps.of_eq ((((st_init.trans st_lp).trans st_done).trans st_zb).trans st_fin)
      (by dsimp only [b_boot_init.res, b_boot_done.res, b_boot_fin.res])
      (by dsimp only [b_boot_init.res, b_boot_done.res, b_boot_fin.res]),
    { pcH := rfl,
      s0H := (h4_reg .x8 (by decide)).trans rfl,
      s1H := (h4_reg .x9 (by decide)).trans h2_regs,
      s2H := hnat_pc.symm,
      s4H := (h4_reg .x21 (by decide)).trans h2_link,
      uopsH := fun idx hi => by
        rw [h5_mem, h4_mem]
        have hnotz : ¬ ∃ j < KG_BLOB_DWORDS, VM_UOPS + BitVec.ofNat 64 (8 * idx) = BitVec.ofNat 64 (VM_DATA_BASE + 8 * (0 + j)) := by
          rintro ⟨j, hj, heq⟩; have hto := congrArg BitVec.toNat heq
          have hlen : s54KgUops64.length = N_UOPS := kgUops_len
          simp only [VM_UOPS, VM_DATA_BASE, N_UOPS, KG_BLOB_DWORDS, BitVec.toNat_add, BitVec.toNat_ofNat] at hto hlen hj ⊢; omega
        rw [if_neg hnotz, h3_mem]
        have hlt : idx < 1210 := by have : s54KgUops64.length = N_UOPS := kgUops_len; unfold N_UOPS at this; omega
        have hne_sp : VM_UOPS + BitVec.ofNat 64 (8 * idx) ≠ 0xf826b8#64 := by
          intro heq; have hto := congrArg BitVec.toNat heq; simp only [VM_UOPS, BitVec.toNat_add, BitVec.toNat_ofNat] at hto; omega
        rw [if_neg hne_sp]
        have hu := h2_inv.uops idx (by simp [hi])
        simpa [List.reverse_reverse] using hu,
      regsH := fun r => by
        rw [h5_mem, h4_mem, hnat_reg r]
        have hr : vmSlot r < 32 := by cases r <;> decide
        have hnotz : ¬ ∃ j < KG_BLOB_DWORDS, VM_REGS + BitVec.ofNat 64 (8 * vmSlot r) = BitVec.ofNat 64 (VM_DATA_BASE + 8 * (0 + j)) := by
          rintro ⟨j, hj, heq⟩; have hto := congrArg BitVec.toNat heq
          simp only [VM_REGS, VM_DATA_BASE, KG_BLOB_DWORDS, BitVec.toNat_add, BitVec.toNat_ofNat] at hto hj; omega
        rw [if_neg hnotz, h3_mem]
        by_cases hr2 : r = .x2
        · subst hr2
          rw [if_pos (by decide : VM_REGS + BitVec.ofNat 64 (8 * vmSlot Reg.x2) = 0xf826b8#64), if_pos rfl]
        · have hne2 : VM_REGS + BitVec.ofNat 64 (8 * vmSlot r) ≠ 0xf826b8#64 := by
            intro heq; have hto := congrArg BitVec.toNat heq
            simp only [VM_REGS, BitVec.toNat_add, BitVec.toNat_ofNat] at hto
            have h2 : vmSlot r = 29 := by omega
            cases r <;> first | exact hr2 rfl | (simp [vmSlot] at h2)
          rw [if_neg hne2, if_neg hr2]
          rw [h2_inv.outM _ (Or.inr (by simp only [VM_REGS, BitVec.toNat_add, BitVec.toNat_ofNat]; omega))]
          exact getMem_emuKgInit_vm_zero sk _ (by simp only [VM_REGS, VM_LO, VM_HI, BitVec.toNat_add, BitVec.toNat_ofNat]; omega),
      memH := fun a ha => by
        rw [h5_mem, h4_mem]
        by_cases hz : ∃ j < KG_BLOB_DWORDS, a = BitVec.ofNat 64 (VM_DATA_BASE + 8 * (0 + j))
        · rw [if_pos hz]
          obtain ⟨j, hj, rfl⟩ := hz
          simpa [Nat.zero_add] using (getMem_natKgInit_blob_zero sk j hj).symm
        · rw [if_neg hz, h3_mem]
          have hne_sp : a ≠ 0xf826b8#64 := by
            unfold SafeWord VM_LO VM_HI at ha; rintro rfl; simp at ha
          rw [if_neg hne_sp]
          have hout : a.toNat < VM_LO ∨ 0xf825d0 ≤ a.toNat := by
            unfold SafeWord VM_LO VM_HI at ha; unfold VM_LO; omega
          rw [h2_inv.outM a hout]
          exact getMem_emuKgInit_vs_natKgInit sk a (fun j hj heq => hz ⟨j, hj, by simpa using heq⟩) }⟩

end ShrincsGolfCandidate.S2769.Machine.S54Kg
end -- VmBoot
end

/-! ## Formerly module `ShrincsGolfCandidate.Match.Machine.S54KgLift` -/
section
/-! # Guest-to-host lift for the S54 keygen VM

Any `SafeSimRun0 s54KgImage` run of the guest lifts to the host interpreter image
`emuKeygenImage` with at most `30` host steps and `30` non-oracle host cycles per guest
step, identical oracle queries and identical compression counts (`emu_steps`,
`SafeSimRun0.emulate`). Composed with `boot_unpack`, a guest run of the whole keygen ending at
the halting `ECALL` yields the host `ExecSim` statement (`emu_keygen_sim_of_guest`) and
`ProgOkP` for any image map installing `emuKeygenImage` (`emu_keygen_ok_of_guest`). -/

namespace ShrincsGolfCandidate.S2769.Machine.S54Kg

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2769.Machine.S54KgVmSafe
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud ShrincsGolfCandidate.S2769.Top

set_option maxRecDepth 8000

/-- Multi-step lift of `SafeSteps s54KgImage` into `Steps emuKeygenImage`. -/
theorem emu_steps {g g' : MachineState} {k c : Nat}
    (hst : SafeSteps s54KgImage g k c g') :
    ∀ {h : MachineState}, HostMatches s54KgUops64 h g →
      ∃ h' hk hc, hk ≤ 30 * k ∧ hc ≤ 30 * k ∧
        Steps emuKeygenImage h hk hc h' ∧
        HostMatches s54KgUops64 h' g' := by
  induction hst with
  | refl s =>
    intro h hm
    exact ⟨h, 0, 0, by omega, by omega, Steps.refl h, hm⟩
  | @step s t u i k' c' hf hs hsafe _ ih =>
    intro h hm
    obtain ⟨h1, hk1, hc1, hle1, hce1, st1, hm1⟩ := emu_ordinary_step hm hf hs hsafe
    obtain ⟨h2, hk2, hc2, hle2, hce2, st2, hm2⟩ := ih hm1
    exact ⟨h2, hk1 + hk2, hc1 + hc2, by omega, by omega, st1.trans st2, hm2⟩

/-- Black-box emulation: any `SafeSimRun0 s54KgImage` proof lifts to `emuKeygenImage`. -/
theorem SafeSimRun0.emulate {g : MachineState} {α : Type}
    {ideal : OracleComp HashSpec α} {m : Nat}
    {P : MachineState → α → ExecCost → Prop}
    (hrun : SafeSimRun0 s54KgImage g ideal m P) :
    ∀ {h : MachineState}, HostMatches s54KgUops64 h g →
      ∀ (fuel : Nat), 30 * m ≤ fuel →
        ∀ {β : Type} (cont : α → OracleComp HashSpec β) (R : Execution → β → Nat → Nat → Prop),
          (∀ t a c h' hk hc, P t a c → c.steps ≤ m →
            hk ≤ 30 * c.steps → hc ≤ 30 * c.steps →
            HostMatches s54KgUops64 h' t →
            ExecSim (fun e b tailBlks tailCalls =>
              R (e.charge (hc + ORACLE_QUERY_RISCV_CYCLES * c.blocks) c.blocks)
                b (c.blocks + tailBlks) (c.calls + tailCalls))
              (Riscv.execute emuKeygenImage (fuel - hk) h') (cont a)) →
          ExecSim R (Riscv.execute emuKeygenImage fuel h) (ideal >>= cont) := by
  induction hrun with
  | @of_steps_val s t k cyc α val hst =>
    intro h hm fuel hfuel β cont R hcont
    obtain ⟨h', hk, hc, hle, hce, rst, hm'⟩ := emu_steps hst hm
    have hfk : fuel - hk + hk = fuel := by omega
    rw [← hfk, rst.execute (fuel - hk), pure_bind]
    apply ExecSim.map_left (fun r => r.charge hc 0)
    have hres := hcont t val ⟨k, cyc, 0, 0⟩ h' hk hc ⟨rfl, rfl, rfl⟩ le_rfl hle hce hm'
    simpa [Nat.mul_zero, Nat.add_zero] using hres
  | @of_hash s q hf ht0 hv hsafe hq =>
    intro h hm fuel hfuel β cont R hcont
    obtain ⟨he, ke, hke, ste, hfe, hpe, hs0, hs1, hs2, hs4, ht3, h5, h10, h11, h12, hmem⟩ :=
      emu_ecall_pre hm hf
    obtain ⟨hv_he, hq_he⟩ := emu_hash_input_eq hm h10 h11 h12 hmem hv hsafe
    have hke_fuel : (fuel - ke) + ke = fuel := by omega
    rw [← hke_fuel, ste.execute (fuel - ke)]
    apply ExecSim.map_left (fun r => r.charge ke 0)
    have h1_fuel : (fuel - ke - 1) + 1 = fuel - ke := by omega
    rw [← h1_fuel, execute_hash (fuel - ke - 1) hfe (h5.trans ht0) hv_he, hq_he, hq]
    apply ExecSim.query_bind
    intro a
    apply ExecSim.map_left (fun r => r.charge (ORACLE_QUERY_RISCV_CYCLES * q.blocks) q.blocks)
    obtain ⟨h', stpost, hm'⟩ := emu_hash_post a hm hpe hs0 hs1 hs2 hs4 ht3 h12 hmem hv hsafe
    have hpost_fuel : (fuel - ke - 1 - 3) + 3 = fuel - ke - 1 := by omega
    rw [← hpost_fuel, stpost.execute (fuel - ke - 1 - 3)]
    apply ExecSim.map_left (fun r => r.charge 6 0)
    have hsub : fuel - ke - 1 - 3 = fuel - (ke + 4) := by omega
    rw [hsub]
    have hres := hcont (writeHash s a) a ⟨1, ORACLE_QUERY_RISCV_CYCLES * q.blocks, q.blocks, 1⟩
      h' (ke + 4) (ke + 6) ⟨rfl, rfl⟩ le_rfl (by dsimp only; omega) (by dsimp only; omega) hm'
    refine hres.conseq ?_
    intro e b tailBlks tailCalls hr
    have hchg : ((e.charge 6 0).charge (ORACLE_QUERY_RISCV_CYCLES * q.blocks) q.blocks).charge ke 0 =
        e.charge (ke + 6 + ORACLE_QUERY_RISCV_CYCLES * q.blocks) q.blocks := by
      simp only [charge_charge, Nat.zero_add, Nat.add_zero]
      congr 1; omega
    rw [hchg]; exact hr
  | @bind_var s α β ideal₁ ideal₂ m₁ M m₂ P₁ P₂ _ hm' hbound _ ih₁ ih₂ =>
    intro h hm fuel hfuel γ cont R hcont
    rw [bind_assoc]
    apply ih₁ hm fuel (by omega) (fun a => ideal₂ a >>= cont) R
    intro t a c₁ h1 hk₁ hc₁ hp₁ hst₁ hle₁ hce₁ hm₁
    have hbd := hbound t a c₁ hp₁ hst₁
    apply ih₂ t a c₁ hp₁ hst₁ hm₁ (fuel - hk₁) (by omega) cont
      (fun e b tailBlks tailCalls =>
        R (e.charge (hc₁ + ORACLE_QUERY_RISCV_CYCLES * c₁.blocks) c₁.blocks)
          b (c₁.blocks + tailBlks) (c₁.calls + tailCalls))
    intro u b c₂ h2 hk₂ hc₂ hp₂ hst₂ hle₂ hce₂ hm₂
    have hsub : fuel - hk₁ - hk₂ = fuel - (hk₁ + hk₂) := by omega
    rw [hsub]
    have hres := hcont u b (c₁.add c₂) h2 (hk₁ + hk₂) (hc₁ + hc₂)
      ⟨t, a, c₁, c₂, hp₁, hst₁, hp₂, hst₂, rfl⟩
      (by simp [ExecCost.add]; omega)
      (by simp [ExecCost.add]; omega)
      (by simp [ExecCost.add]; omega) hm₂
    refine hres.conseq ?_
    intro e g tailBlks tailCalls hr
    have hchg : (e.charge (hc₂ + ORACLE_QUERY_RISCV_CYCLES * c₂.blocks) c₂.blocks).charge
          (hc₁ + ORACLE_QUERY_RISCV_CYCLES * c₁.blocks) c₁.blocks =
        e.charge (hc₁ + hc₂ + ORACLE_QUERY_RISCV_CYCLES * (c₁.add c₂).blocks) (c₁.add c₂).blocks := by
      simp only [charge_charge, ExecCost.add]
      congr 1; ring
    rw [hchg]
    simpa [ExecCost.add, Nat.add_assoc] using hr
  | @ghost s α γ g0 y m P _ ih =>
    intro h hm fuel hfuel β cont R hcont
    classical
    have ex : ∀ a, Out (Prod.fst <$> y) a → ∃ g, Out y (a, g) := fun a ha => ha (fun a => ∃ g, Out y (a, g)) <| by
      rw [map_eq_bind_pure_comp]; exact (Out.all y).bind fun x hx => (show ∃ g, Out y (x.1, g) from ⟨x.2, hx⟩)
    obtain ⟨f, hf1, hf2⟩ : ∃ f : α → γ → γ, (∀ a g, Out (Prod.fst <$> y) a → Out y (a, f a g)) ∧ ∀ a g, Out y (a, g) → f a g = g :=
      ⟨fun a g => if Out y (a, g) then g else if h : ∃ g, Out y (a, g) then h.choose else g, fun a g ha => by
        dsimp only; split_ifs with h1 h2
        · exact h1
        · exact h2.choose_spec
        · exact absurd (ex a ha) h2, fun a g h => if_pos h⟩
    rw [← PathInv.congr (f := fun b => cont (b.1, f b.1 b.2)) ((Out.all y).mono fun b hb => by rw [hf2 b.1 b.2 hb])]
    exact execSim_ghost_base g0 (fun b => cont (b.1, f b.1 b.2)) y R _ fun g =>
      ih hm fuel hfuel (fun a => cont (a, f a g)) R fun t a c h' hk hc hp hst hle hce hm' =>
        hcont t (a, f a g) c h' hk hc ⟨hp.1, hf1 a g hp.2⟩ hst hle hce hm'
  | @conseq s α ideal m₁ m₂ P₁ P₂ _ hm' himp ih =>
    intro h hm fuel hfuel β cont R hcont
    apply ih hm fuel (by omega) cont R
    intro t a c h' hk hc hp hst hle hce hm''
    exact hcont t a c h' hk hc (himp t a c hp hst) (Nat.le_trans hst hm') hle hce hm''

private theorem readBuffer_of_mem_eq {s1 s2 : MachineState} (hm : ∀ a, s1.getMem a = s2.getMem a)
    (addr n : Nat) : readBuffer s1 addr n = readBuffer s2 addr n := by
  unfold readBuffer; congr 1; apply Finset.sum_congr rfl
  intro i _; simp only [MachineState.getByte, hm]

/-- The host cycle bound of the lifted keygen, for guest step budget `KS` and block budget `KB`. -/
def emuKgCycles (KS KB : Nat) : Nat := 2500000 + 30 * KS + ORACLE_QUERY_RISCV_CYCLES * KB + 100

/-- The guest whole-run contract: from the native initial state the guest refines the ideal keygen
within `KS` steps and `KB` compression blocks, stopping at the halting `ECALL` with the public key
at bytes `32..48`. -/
def GuestKgRun (KS KB : Nat) : Prop :=
  ∀ sk : SecretKey, SafeSimRun s54KgImage (natKgInit sk) (keygenIdealS searchP sk) KS (fun t pk c =>
    fetch s54KgImage t = some (.base .ECALL) ∧ t.getReg .x5 = 1#64 ∧ t.getReg .x10 = 0#64 ∧
    readBuffer t 32 16 = pk ∧ c.blocks ≤ KB)

theorem initialState_emuKg (imgs : Program → Image) (code : imgs .keygen = emuKeygenImage)
    (sk : SecretKey) : initialState (sub69 layout69 imgs) .keygen sk = emuKgInit sk := by
  simp only [initialState, emuKgInit, sub69, code, inputBuffers, layout69, List.foldl]

/-- Host simulation of the emulated keygen from any guest whole-run proof. -/
theorem emu_keygen_sim_of_guest {KS KB : Nat} (hlim : emuKgCycles KS KB < CYCLE_LIMIT)
    (hrun : GuestKgRun KS KB)
    (imgs : Program → Image) (code : imgs .keygen = emuKeygenImage) (sk : SecretKey) :
    ExecSim
      (fun e pk blks _ => e.exit = .success ∧ readBuffer e.state 32 16 = pk ∧
        e.compressions = blks ∧ e.cycles ≤ emuKgCycles KS KB)
      (Riscv.execute (imgs .keygen) CYCLE_LIMIT (initialState (sub69 layout69 imgs) .keygen sk))
      (keygenIdealS searchP sk) := by
  rw [initialState_emuKg imgs code sk, code]
  obtain ⟨h0, kboot, hkboot, stboot, hm0⟩ := boot_unpack sk
  unfold emuKgCycles at hlim
  have hboot_fuel : (CYCLE_LIMIT - kboot) + kboot = CYCLE_LIMIT := by omega
  rw [← hboot_fuel, stboot.execute (CYCLE_LIMIT - kboot)]
  apply ExecSim.map_left (fun r => r.charge kboot 0)
  have hbind : keygenIdealS searchP sk >>= pure = keygenIdealS searchP sk := bind_pure _
  rw [← hbind]
  apply SafeSimRun0.emulate (hrun sk) hm0 (CYCLE_LIMIT - kboot) (by omega) pure
  intro t pk c h' hk hc ⟨⟨hfe, h5, h10, hpk, hbl⟩, _⟩ hst hle hce hm'
  obtain ⟨he, ke, hke, ste, hfe_he, _, _, _, _, _, _, h5_he, h10_he, _, _, hmem_he⟩ :=
    emu_ecall_pre hm' hfe
  have hke_fuel : (CYCLE_LIMIT - kboot - hk - ke) + ke = CYCLE_LIMIT - kboot - hk := by omega
  rw [← hke_fuel, ste.execute (CYCLE_LIMIT - kboot - hk - ke)]
  apply ExecSim.map_left (fun r => r.charge ke 0)
  have h1_fuel : (CYCLE_LIMIT - kboot - hk - ke - 1) + 1 = CYCLE_LIMIT - kboot - hk - ke := by omega
  rw [← h1_fuel, execute_halt (CYCLE_LIMIT - kboot - hk - ke - 1) hfe_he (h5_he.trans h5)]
  apply ExecSim.pure
  have hrb_he : readBuffer he 32 16 = readBuffer h' 32 16 := readBuffer_of_mem_eq hmem_he 32 16
  have hrb_t : readBuffer h' 32 16 = readBuffer t 32 16 :=
    hm'.readBuffer_eq (Or.inl (by decide))
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [Execution.charge, h10_he, h10]
  · simp only [Execution.charge]; rw [hrb_he, hrb_t, hpk]
  · simp [Execution.charge]
  · simp only [Execution.charge, emuKgCycles]
    have hb := Nat.mul_le_mul_left ORACLE_QUERY_RISCV_CYCLES hbl
    have hs := Nat.mul_le_mul_left 30 hst
    omega

/-- `ProgOkP` for any image map installing `emuKeygenImage`, from a guest whole-run proof. -/
theorem emu_keygen_ok_of_guest {KS KB : Nat} (hlim : emuKgCycles KS KB < CYCLE_LIMIT)
    (hrun : GuestKgRun KS KB) (imgs : Program → Image) (code : imgs .keygen = emuKeygenImage) :
    ProgOkP layout69 imgs .keygen := by
  intro h sk
  let sub := sub69 layout69 imgs
  have sim := emu_keygen_sim_of_guest hlim hrun imgs code sk
  have ho := eval_run_output sub .keygen sk h
  have hb := eval_run_compressions sub .keygen sk h
  have hy := eval_run_cycles sub .keygen sk h
  have ha := hashCalls_run sub .keygen sk h
  obtain ⟨h1, h2, h3, h4⟩ := sim.eval h
  refine ⟨?_, (hb.trans h3).trans (compBlocks_map h _ _).symm,
    (ha.trans (sim.hashCalls_eq h)).trans (hashCalls_map h _ _).symm, hy ▸ lt_of_le_of_lt h4 hlim⟩
  refine ho.trans ((if_pos h1).trans ?_)
  change some (readBuffer _ 32 16) = evalWithAnswerFn h (some <$> keygenIdealS searchP sk)
  rw [evalWithAnswerFn_map]
  exact congrArg some h2

end ShrincsGolfCandidate.S2769.Machine.S54Kg
end

/-! ## Formerly module `ShrincsGolfCandidate.Match.Machine.S54KgRodInit` -/
section
set_option Elab.async false

/-!
# Start-Up Table Expansion for `s54KgImage` (`S54KgRodInit.lean`)

Proves `s54Kg_start` (`SafeSteps s54KgImage (natKgInit sk) ...`):
1. `CODE_boot_fg` (`0x1000..0x1080`) runs `FoldGen` (width `43`, modulus `7`) over `DESC_ODD`
   at `0xffffb0`, writing `paddedFoldTable (row91 3)` to `[0x3900, 0x3f10)`.
2. `CODE_boot_ms_row` (`0x1080..0x117c`) unpacks `s54MsWords` (`80` words) into
   `[0xfffd30, 0xffffb0)`, restores `sp = 0xfffd30`, and jumps to `S54_PC_ht_tree` (`0x13e0`),
   preserving `SkSeedInMem`, `paddedFoldTable (row91 3)`, `htRoot 3` at `0xfffff0`,
   and zero-initialized RAM in `[0x20, 0x3900)` and `[0x3f10, 0xfffd30)`.
-/

namespace ShrincsGolfCandidate.S2769.Machine.S54Kg

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine
open ShrincsGolfCandidate.S2795.Machine.Img ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2769.Machine.S54KgVmSafe ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2769.Machine.Survive (DataAt paddedFoldTable)
open ShrincsGolfCandidate.S2769.Machine.Survive.Fold91 (row91)
open ShrincsGolfCandidate.S2769.Machine.FoldGen

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

/-! ### 1. Exact 80-word Search Table `s54MsWords` -/

def s54MsWords : List Word := [
  -- row 0
  0x19c#64, 0x5#64, 0x0#64, 0x0#64, 0x0#64, 0x0#64, 0x0#64, 0x0#64,
  -- row 1
  0xe5d80#64, 0x55140#64, 0x1c5c#64, 0x80000#64, 0xffffffffffdb8000#64, 0x16#64, 0x6ffe3200#64, 0xffffffffffdb8000#64,
  -- row 2
  0x1f3cc0#64, 0x11970#64, 0x5dd#64, 0x100#64, 0xdb6000#64, 0xb#64, 0x5ffc3200#64, 0xdb8000#64,
  -- row 3
  0x24d540#64, 0x6660#64, 0x222#64, 0x80#64, 0xdba000#64, 0xa#64, 0x4ff83200#64, 0xdbc000#64,
  -- row 4
  0x28ad40#64, 0x28e0#64, 0xda#64, 0x1000000024#64, 0xdbe000#64, 0x9#64, 0x3ff03200#64, 0xdc0000#64,
  -- row 5
  0x2a0940#64, 0x1e00#64, 0xa0#64, 0x20#64, 0xdc2000#64, 0x8#64, 0x2fe03200#64, 0xdc4000#64,
  -- row 6
  0x2bdd40#64, 0x16b0#64, 0x79#64, 0x10#64, 0xdc6000#64, 0x7#64, 0x1fc03200#64, 0xdc8000#64,
  -- row 7
  0x2a1540#64, 0x1a40#64, 0x8c#64, 0x20#64, 0xdc4000#64, 0x8#64, 0xf803200#64, 0xdcc000#64,
  -- row 8
  0x41e540#64, 0x270#64, 0xd#64, 0x1#64, 0xddb800#64, 0x3#64, 0xffffffffff003200#64, 0xddc000#64,
  -- row 9
  0x44e540#64, 0xf0#64, 0x5#64, 0x1#64, 0xddc000#64, 0x3#64, 0xffffffffee003200#64, 0xddd000#64
]

theorem s54MsWords_length : s54MsWords.length = 80 := rfl

def S54MsTabAt (s : MachineState) (tb : Word) : Prop :=
  ∀ i < 80, s.getMem (tb + BitVec.ofNat 64 (8 * i)) = s54MsWords.getD i 0

theorem S54MsTabAt.of_memEqOutside {ranges : List (Nat × Nat)} {s t : MachineState} {tb : Word}
    (hm : MemEqOutside ranges s t) (h : S54MsTabAt s tb)
    (hdisj : ∀ i < 80, ∀ r ∈ ranges, (tb + BitVec.ofNat 64 (8 * i)).toNat < r.1 ∨ r.2 ≤ (tb + BitVec.ofNat 64 (8 * i)).toNat) :
    S54MsTabAt t tb := fun i hi =>
  (hm _ (hdisj i hi)).trans (h i hi)

/-! ### 2. VM-Safe `FoldGen` Execution for `CODE_boot_fg` -/

private theorem mem24 : MEMORY_BYTES = 2 ^ 24 := rfl

theorem safeStep_lhu {im : Image} {s : MachineState} {rd rs : Reg} {off : BitVec 12}
    (hf : fetch im s = some (.base (.LHU rd rs off))) {a : Nat}
    (addr : s.getReg rs + signExtend12 off = BitVec.ofNat 64 a)
    (ha : a % 2 = 0) (hz : a + 2 ≤ MEMORY_BYTES) (hsafe : a < VM_LO ∨ VM_HI ≤ a) :
    SafeSteps im s 1 1 ((s.setReg rd ((s.getHalfword (BitVec.ofNat 64 a)).zeroExtend 64)).setPC (s.pc + 4)) := by
  have hm := mem24
  have acc : accessValid (BitVec.ofNat 64 a) 2 = true := by
    apply accessValid_of_nat <;> rw [bv_ofNat_toNat_of_lt (by omega)] <;> omega
  have step : ordinaryStep s (.base (.LHU rd rs off)) =
      some ((s.setReg rd ((s.getHalfword (BitVec.ofNat 64 a)).zeroExtend 64)).setPC (s.pc + 4)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, addr, acc]
  have hs : SafeInstr s (.base (.LHU rd rs off)) := by
    simp only [SafeInstr, memAccess, addr, SafeWord]
    rw [bv_ofNat_toNat_of_lt (by omega)]
    exact hsafe
  exact SafeSteps.step hf step hs (SafeSteps.refl _)

theorem safeStep_sw {im : Image} {s : MachineState} {rs1 rs2 : Reg} {off : BitVec 12}
    (hf : fetch im s = some (.base (.SW rs1 rs2 off))) {p v : Nat}
    (addr : s.getReg rs1 + signExtend12 off = BitVec.ofNat 64 p) (val : s.getReg rs2 = BitVec.ofNat 64 v)
    (ha : p % 4 = 0) (hz : p + 4 ≤ MEMORY_BYTES) (hsafe : p < VM_LO ∨ VM_HI ≤ p) :
    SafeSteps im s 1 1 ((s.setWord32 (BitVec.ofNat 64 p) (BitVec.ofNat 32 v)).setPC (s.pc + 4)) := by
  have hm := mem24
  have acc : accessValid (BitVec.ofNat 64 p) 4 = true := by
    apply accessValid_of_nat <;> rw [bv_ofNat_toNat_of_lt (by omega)] <;> omega
  have step : ordinaryStep s (.base (.SW rs1 rs2 off)) =
      some ((s.setWord32 (BitVec.ofNat 64 p) (BitVec.ofNat 32 v)).setPC (s.pc + 4)) := by
    have e : (BitVec.ofNat 64 v).truncate 32 = BitVec.ofNat 32 v := by
      apply BitVec.eq_of_toNat_eq; simp
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, addr, acc, val, e]
  have hs : SafeInstr s (.base (.SW rs1 rs2 off)) := by
    simp only [SafeInstr, memAccess, addr, SafeWord]
    rw [bv_ofNat_toNat_of_lt (by omega)]
    exact hsafe
  exact SafeSteps.step hf step hs (SafeSteps.refl _)

private abbrev fgProCode := CODE_boot_fg.take 6
shrincs_block fgProBlock := symRun {} fgProCode 0x1000#64 8

private theorem codeAt_tab26 : CodeAt s54KgImage 0x1018#64 (tabCode.take 26) := by
  have h : CODE_boot_fg.drop 6 = tabCode.take 26 := by decide
  rw [← h]
  exact CodeAt.sub codeAt_boot_fg 6 26 (by decide)

private theorem fg_cell_loop {im : Image} {pc : Word} (hc : CodeAt im pc (tabCode.take 26))
    {m : Nat} (hm1 : 1 ≤ m) (hm : m < 16) :
    ∀ n e q M ptr (s : MachineState), 1 ≤ n → s.pc = pc + W 36 → CellRegs s m e q M n ptr →
      e < 2 ^ 16 → q < 16 → M < 2 ^ 31 → ptr % 4 = 0 → ptr + 4 * n ≤ VM_LO →
      ∃ t, SafeSteps im s (14 * n) (20 * n) t ∧ t.pc = pc + W 92 ∧ Wrote s t ptr (cellsFrom m n e q M) ∧
        t.getReg .x10 = W (ptr + 4 * n) ∧ RegsPreserved [.x5, .x6, .x7, .x10, .x28, .x29] s t := by
  have hmem := mem24
  have hvl : VM_LO = 0xf80000 := rfl
  intro n
  induction n with
  | zero => intro _ _ _ _ _ h; omega
  | succ n ih =>
    intro e q M ptr s _ hpc r he hq hM hp hz
    have hcA : CodeAt im (pc + W 36) cellACode := by
      have hc' := CodeAt.sub hc 9 10 (by decide)
      have heq : ((tabCode.take 26).drop 9).take 10 = cellACode := by decide
      rwa [heq] at hc'
    let u1 := cellABlock.res.st.toState s (cellABlock.res.pc.eval s + ((pc + W 36) - 0x1000#64))
    have hrA : SafeSteps im s 10 16 u1 := symRun_safe_reloc cellABlock (by decide) hcA s hpc trivial
    have hu1_pc : u1.pc = pc + W 76 := by
      simp only [u1, SymState.toState_pc, cellABlock.res, E.eval]
      exact bv_reloc_off pc _ _ _ rfl
    have hu1_pres : RegsPreserved [.x5, .x6, .x28, .x29] s u1 := SymState.regsPreserved rfl s _
    have hu1_mem : ∀ a, u1.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
    have hm0 : W m ≠ 0#64 := by
      intro h; have := congrArg BitVec.toNat h; rw [bv_ofNat_toNat_of_lt (by omega)] at this; simp at this; omega
    have hqv : (rv64_remu (W q) (W m) + 1#64 + (W e &&& 15#64)) &&& 15#64 = W (qNext m q e) := by
      apply BitVec.eq_of_toNat_eq
      have h1 : q % m < m := Nat.mod_lt _ (by omega)
      have h2 : e % 16 < 16 := Nat.mod_lt _ (by decide)
      rw [and15, BitVec.toNat_add, BitVec.toNat_add, rv64_remu_toNat _ _ hm0, and15]
      simp only [bv_ofNat_toNat_of_lt (show q < 2 ^ 64 by omega), bv_ofNat_toNat_of_lt (show m < 2 ^ 64 by omega),
        bv_ofNat_toNat_of_lt (show e < 2 ^ 64 by omega),
        bv_ofNat_toNat_of_lt (show qNext m q e < 2 ^ 64 from (qNext_lt m q e).trans (by decide)),
        show (1#64 : Word).toNat = 1 from rfl]
      rw [Nat.mod_eq_of_lt (by omega : q % m + 1 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : q % m + 1 + e % 16 < 2 ^ 64)]
      rfl
    have hq' := qNext_lt m q e
    have hshl : (W 32768 <<< ((W (qNext m q e)).toNat % 64)) = W (32768 * 2 ^ qNext m q e) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_shiftLeft, bv_ofNat_toNat_of_lt (show qNext m q e < 2 ^ 64 by omega),
        bv_ofNat_toNat_of_lt (show 32768 < 2 ^ 64 by decide),
        Nat.mod_eq_of_lt (by omega : qNext m q e < 64), Nat.shiftLeft_eq]
      have : 2 ^ qNext m q e ≤ 2 ^ 15 := Nat.pow_le_pow_right (by decide) (by omega)
      rw [bv_ofNat_toNat_of_lt (by omega)]
      exact Nat.mod_eq_of_lt (by omega)
    have hMn := mNext_lt hM hq'
    have hor : W M ||| W (32768 * 2 ^ qNext m q e) = W (mNext M (qNext m q e)) := by
      apply BitVec.eq_of_toNat_eq
      have : 2 ^ qNext m q e ≤ 2 ^ 15 := Nat.pow_le_pow_right (by decide) (by omega)
      rw [BitVec.toNat_or, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega),
        bv_ofNat_toNat_of_lt (by omega)]
      rfl
    have hu1_x28 : u1.getReg .x28 = W (qNext m q e) := by
      simp only [u1, SymState.toState_getReg, cellABlock.res, RegFile.get, E.eval, BinOp.eval,
        r.x28, r.x13, r.x5]
      exact hqv
    have hu1_x6 : u1.getReg .x6 = W (mNext M (qNext m q e)) := by
      simp only [u1, SymState.toState_getReg, cellABlock.res, RegFile.get, E.eval, BinOp.eval,
        r.x28, r.x13, r.x5, r.x6, r.x30]
      rw [hqv, hshl, hor]
    have hu1_x5 : u1.getReg .x5 = W (e / 16) := by
      simp only [u1, SymState.toState_getReg, cellABlock.res, RegFile.get, E.eval, BinOp.eval, r.x5]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight, bv_ofNat_toNat_of_lt (show e < 2 ^ 64 by omega),
        bv_ofNat_toNat_of_lt (show e / 16 < 2 ^ 64 by omega), Nat.shiftRight_eq_div_pow]
      rfl
    have hu1_x29 : u1.getReg .x29 = W (qNext m q e * 72 + mNext M (qNext m q e)) := by
      simp only [u1, SymState.toState_getReg, cellABlock.res, RegFile.get, E.eval, BinOp.eval,
        r.x28, r.x13, r.x5, r.x6, r.x30, r.x31]
      rw [hqv, hshl, hor, ← BitVec.ofNat_mul, bv_ofNat_add]
    have hu1_x10 : u1.getReg .x10 = W ptr := (hu1_pres .x10 (by decide)).trans r.x10
    have hfS : fetch im u1 = some (.base (.SW .x10 .x29 0#12)) := by
      rw [CodeAt.fetch_at hc 19 0x01d52023#32 (by decide) u1 (by rw [hu1_pc])]; rfl
    let v := qNext m q e * 72 + mNext M (qNext m q e)
    have hrS := safeStep_sw hfS (p := ptr) (v := v) (by rw [hu1_x10]; exact BitVec.add_zero _) hu1_x29 hp
      (by omega) (Or.inl (by omega))
    let u2 := (u1.setWord32 (BitVec.ofNat 64 ptr) (BitVec.ofNat 32 v)).setPC (u1.pc + 4)
    have hu2_pc : u2.pc = pc + W 80 := by
      show u1.pc + 4 = _; rw [hu1_pc, BitVec.add_assoc]; rfl
    have hw1 : Wrote s u2 ptr [cellVal (qNext m q e) (mNext M (qNext m q e))] := by
      have h := Wrote.one u1 hp (by omega) (show v % 2 ^ 32 < 2 ^ 32 from Nat.mod_lt _ (by decide))
      have e2 : BitVec.ofNat 32 (v % 2 ^ 32) = BitVec.ofNat 32 v := by
        apply BitVec.eq_of_toNat_eq; simp
      rw [e2] at h
      have h' : Wrote s (u1.setWord32 (BitVec.ofNat 64 ptr) (BitVec.ofNat 32 v)) ptr [v % 2 ^ 32] :=
        ⟨h.cells, fun a ha hz ho => (h.out a ha hz ho).trans (w32_congr hu1_mem a),
          fun k hk => (h.keys k hk).trans (hu1_mem k)⟩
      exact h'.congr (fun _ => MachineState.getMem_setPC)
    have hcB : CodeAt im (pc + W 80) cellBCode := by
      have hc' := CodeAt.sub hc 20 3 (by decide)
      have heq : ((tabCode.take 26).drop 20).take 3 = cellBCode := by decide
      rwa [heq] at hc'
    let u3 := cellBBlock.res.st.toState u2 (cellBBlock.res.pc.eval u2 + ((pc + W 80) - 0x1000#64))
    have hrB : SafeSteps im u2 3 3 u3 := symRun_safe_reloc cellBBlock (by decide) hcB u2 hu2_pc trivial
    have hu3_pres : RegsPreserved [.x7, .x10] u2 u3 := SymState.regsPreserved rfl u2 _
    have hu3_mem : ∀ a, u3.getMem a = u2.getMem a := SymState.memEq_of_nil rfl u2 _
    have hu2_reg : ∀ r, u2.getReg r = u1.getReg r := fun _ => rfl
    have hu3_x7 : u3.getReg .x7 = W n := by
      simp only [u3, SymState.toState_getReg, cellBBlock.res, RegFile.get, E.eval, BinOp.eval, hu2_reg,
        (hu1_pres .x7 (by decide)).trans r.x7]
      exact bv_add_neg_one (by omega)
    have hu3_x10 : u3.getReg .x10 = W (ptr + 4) := by
      simp only [u3, SymState.toState_getReg, cellBBlock.res, RegFile.get, E.eval, BinOp.eval, hu2_reg, hu1_x10]
      exact bv_ofNat_add _ _
    have hu3_pc : u3.pc = if n = 0 then pc + W 92 else pc + W 36 := by
      simp only [u3, SymState.toState_pc, cellBBlock.res, E.eval, CmpOp.eval, BinOp.eval, hu2_reg,
        (hu1_pres .x7 (by decide)).trans r.x7]
      rw [bv_add_neg_one (show n + 1 < 2 ^ 64 by omega)]
      by_cases hn : n = 0
      · subst hn; rw [if_pos rfl]; simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_off pc _ _ _ rfl
      · rw [if_neg hn]
        have : (W n != 0#64) = true := by
          simp only [bne_iff_ne, ne_eq]; intro h
          have := congrArg BitVec.toNat h; rw [bv_ofNat_toNat_of_lt (by omega)] at this; simp at this; omega
        simp only [this, ↓reduceIte]
        exact bv_reloc_off pc _ _ _ rfl
    have hpres3 : RegsPreserved [.x5, .x6, .x7, .x10, .x28, .x29] s u3 := fun r hr =>
      (hu3_pres r (fun h => hr (by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with h | h <;> simp [h]))).trans
        ((hu2_reg r).trans (hu1_pres r (fun h => hr (by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with h | h | h | h <;> simp [h]))))
    have hw3 : Wrote s u3 ptr [cellVal (qNext m q e) (mNext M (qNext m q e))] :=
      hw1.congr hu3_mem
    by_cases hn : n = 0
    · subst hn
      rw [if_pos rfl] at hu3_pc
      refine ⟨u3, ?_, hu3_pc, ?_, hu3_x10, hpres3⟩
      · exact SafeSteps.of_eq ((hrA.trans hrS).trans hrB) (by omega) (by omega)
      · simpa [cellsFrom] using hw3
    · rw [if_neg hn] at hu3_pc
      have r3 : CellRegs u3 m (e / 16) (qNext m q e) (mNext M (qNext m q e)) n (ptr + 4) :=
        ⟨(hu3_pres .x5 (by decide)).trans hu1_x5, (hu3_pres .x28 (by decide)).trans hu1_x28,
         (hu3_pres .x6 (by decide)).trans hu1_x6, hu3_x7, hu3_x10,
         (hu3_pres .x13 (by decide)).trans ((hu1_pres .x13 (by decide)).trans r.x13),
         (hu3_pres .x30 (by decide)).trans ((hu1_pres .x30 (by decide)).trans r.x30),
         (hu3_pres .x31 (by decide)).trans ((hu1_pres .x31 (by decide)).trans r.x31)⟩
      obtain ⟨t, hrt, htpc, hwt, ht10, htpres⟩ :=
        ih (e / 16) _ _ (ptr + 4) u3 (by omega) hu3_pc r3 (by omega) hq' hMn (by omega) (by omega)
      refine ⟨t, SafeSteps.of_eq (((hrA.trans hrS).trans hrB).trans hrt) (by omega) (by omega), htpc, ?_,
        by rw [ht10]; congr 1; omega, ?_⟩
      · have := hw3.append (by simpa using hwt) hp (by simp [cellsFrom_length]; omega)
        simpa [cellsFrom] using this
      · exact hpres3.trans htpres (fun _ h => h) (fun _ h => h)

private theorem fg_row_run {im : Image} {pc : Word} (hc : CodeAt im pc (tabCode.take 26))
    {m w : Nat} (hm1 : 1 ≤ m) (hm : m < 16) (hw : 2 ≤ w) {dp ptr k e : Nat}
    (s : MachineState) (hpc : s.pc = pc + W 4) (r : RowRegs s m w dp ptr k)
    (hk : 1 ≤ k) (hk9 : k ≤ 9)
    (hd2 : dp % 2 = 0) (hdlo : VM_HI ≤ dp) (hdz : dp + 2 ≤ MEMORY_BYTES)
    (he : (s.getHalfword (W dp)).toNat = e) (hp : ptr % 4 = 0) (hz : ptr + 4 * w ≤ VM_LO) :
    ∃ t, SafeSteps im s (10 + 14 * (w - 1)) (10 + 20 * (w - 1)) t ∧
      t.pc = (if k = 1 then pc + W 100 else pc + W 4) ∧ Wrote s t ptr (rowCells m w e) ∧
      RowRegs t m w (dp + 2) (ptr + 4 * w) (k - 1) ∧
      RegsPreserved [.x2, .x5, .x6, .x7, .x10, .x14, .x28, .x29] s t := by
  have hmem := mem24
  have hvl : VM_LO = 0xf80000 := rfl
  have hfL : fetch im s = some (.base (.LHU .x5 .x2 0#12)) := by
    rw [CodeAt.fetch_at hc 1 0x00015283#32 (by decide) s (by rw [hpc])]; rfl
  have hrL := safeStep_lhu hfL (a := dp) (by rw [r.x2]; exact BitVec.add_zero _) hd2 hdz (Or.inr hdlo)
  let u1 := (s.setReg .x5 ((s.getHalfword (BitVec.ofNat 64 dp)).zeroExtend 64)).setPC (s.pc + 4)
  have hu1_pc : u1.pc = pc + W 8 := by show s.pc + 4 = _; rw [hpc, BitVec.add_assoc]; rfl
  have hu1_x5 : u1.getReg .x5 = W e := by
    simp only [u1, MachineState.getReg_setPC]
    rw [MachineState.getReg_setReg_eq (by decide)]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, he, bv_ofNat_toNat_of_lt (by have := (s.getHalfword (W dp)).isLt; omega)]
    have := (s.getHalfword (W dp)).isLt
    omega
  have hu1_reg : ∀ x, x ≠ .x5 → u1.getReg x = s.getReg x := fun x hx => by
    simp only [u1, MachineState.getReg_setPC]
    exact MachineState.getReg_setReg_ne s _ _ _ (Ne.symm hx)
  have hu1_mem : ∀ a, u1.getMem a = s.getMem a := fun _ => rfl
  have hcS : CodeAt im (pc + W 8) spCode := by
    have hc' := CodeAt.sub hc 2 1 (by decide)
    have heq : ((tabCode.take 26).drop 2).take 1 = spCode := by decide
    rwa [heq] at hc'
  let u2 := spBlock.res.st.toState u1 (spBlock.res.pc.eval u1 + ((pc + W 8) - 0x1000#64))
  have hrS : SafeSteps im u1 1 1 u2 := symRun_safe_reloc spBlock (by decide) hcS u1 hu1_pc trivial
  have hu2_pc : u2.pc = pc + W 12 := by
    simp only [u2, SymState.toState_pc, spBlock.res, E.eval]; exact bv_reloc_off pc _ _ _ rfl
  have hu2_pres : RegsPreserved [.x2] u1 u2 := SymState.regsPreserved rfl u1 _
  have hu2_mem : ∀ a, u2.getMem a = u1.getMem a := SymState.memEq_of_nil rfl u1 _
  have hu2_x2 : u2.getReg .x2 = W (dp + 2) := by
    simp only [u2, SymState.toState_getReg, spBlock.res, RegFile.get, E.eval, BinOp.eval,
      hu1_reg .x2 (by decide), r.x2]
    exact bv_ofNat_add _ _
  have hu2_x10 : u2.getReg .x10 = W ptr :=
    (hu2_pres .x10 (by decide)).trans ((hu1_reg .x10 (by decide)).trans r.x10)
  have hfZ : fetch im u2 = some (.base (.SW .x10 .x0 0#12)) := by
    rw [CodeAt.fetch_at hc 3 0x00052023#32 (by decide) u2 (by rw [hu2_pc])]; rfl
  have hrZ := safeStep_sw hfZ (p := ptr) (v := 0) (by rw [hu2_x10]; exact BitVec.add_zero _) rfl hp
    (by omega) (Or.inl (by omega))
  let u3 := (u2.setWord32 (BitVec.ofNat 64 ptr) (BitVec.ofNat 32 0)).setPC (u2.pc + 4)
  have hu3_pc : u3.pc = pc + W 16 := by show u2.pc + 4 = _; rw [hu2_pc, BitVec.add_assoc]; rfl
  have hw3 : Wrote s u3 ptr [0] := by
    have h := Wrote.one u2 hp (by omega) (show 0 < 2 ^ 32 by decide)
    have hm2 : ∀ k, u2.getMem k = s.getMem k := fun k => (hu2_mem k).trans (hu1_mem k)
    have h' : Wrote s (u2.setWord32 (BitVec.ofNat 64 ptr) (BitVec.ofNat 32 0)) ptr [0] :=
      ⟨h.cells, fun a ha hz ho => (h.out a ha hz ho).trans (w32_congr hm2 a), fun k hk => (h.keys k hk).trans (hm2 k)⟩
    exact h'.congr (fun _ => MachineState.getMem_setPC)
  have hu3_reg : ∀ x, u3.getReg x = u2.getReg x := fun _ => rfl
  have hcA : CodeAt im (pc + W 16) rowACode := by
    have hc' := CodeAt.sub hc 4 5 (by decide)
    have heq : ((tabCode.take 26).drop 4).take 5 = rowACode := by decide
    rwa [heq] at hc'
  let u4 := rowABlock.res.st.toState u3 (rowABlock.res.pc.eval u3 + ((pc + W 16) - 0x1000#64))
  have hrA : SafeSteps im u3 5 5 u4 := symRun_safe_reloc rowABlock (by decide) hcA u3 hu3_pc trivial
  have hu4_pc : u4.pc = pc + W 36 := by
    simp only [u4, SymState.toState_pc, rowABlock.res, E.eval]; exact bv_reloc_off pc _ _ _ rfl
  have hu4_pres : RegsPreserved [.x6, .x7, .x10, .x28] u3 u4 := SymState.regsPreserved rfl u3 _
  have hu4_mem : ∀ a, u4.getMem a = u3.getMem a := SymState.memEq_of_nil rfl u3 _
  have hs_u3 : ∀ x, x ≠ .x2 → x ≠ .x5 → u3.getReg x = s.getReg x := fun x h2 h5 =>
    (hu3_reg x).trans ((hu2_pres x (by simp [h2])).trans (hu1_reg x h5))
  have hu4_x10 : u4.getReg .x10 = W (ptr + 4) := by
    simp only [u4, SymState.toState_getReg, rowABlock.res, RegFile.get, E.eval, BinOp.eval, hu3_reg, hu2_x10]
    exact bv_ofNat_add _ _
  have hu4_x7 : u4.getReg .x7 = W (w - 1) := by
    simp only [u4, SymState.toState_getReg, rowABlock.res, RegFile.get, E.eval]
    rw [hs_u3 .x12 (by decide) (by decide), r.x12]
  have hu4_x6 : u4.getReg .x6 = W 13760 := by
    simp only [u4, SymState.toState_getReg, rowABlock.res, RegFile.get, E.eval]
  have hu4_x28 : u4.getReg .x28 = W 0 := by
    simp only [u4, SymState.toState_getReg, rowABlock.res, RegFile.get, E.eval]
  have hu4_keep : ∀ x, x ≠ .x2 → x ≠ .x5 → x ≠ .x6 → x ≠ .x7 → x ≠ .x10 → x ≠ .x28 → u4.getReg x = s.getReg x :=
    fun x h2 h5 h6 h7 h10 h28 => (hu4_pres x (by simp [h6, h7, h10, h28])).trans (hs_u3 x h2 h5)
  have hu4_x5 : u4.getReg .x5 = W e :=
    (hu4_pres .x5 (by decide)).trans ((hu3_reg .x5).trans ((hu2_pres .x5 (by decide)).trans hu1_x5))
  have hcr : CellRegs u4 m e 0 13760 (w - 1) (ptr + 4) :=
    ⟨hu4_x5, hu4_x28, hu4_x6, hu4_x7, hu4_x10,
     (hu4_keep .x13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans r.x13,
     (hu4_keep .x30 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans r.x30,
     (hu4_keep .x31 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans r.x31⟩
  have he16 : e < 2 ^ 16 := by rw [← he]; exact (s.getHalfword (W dp)).isLt
  obtain ⟨u5, hrC, hu5_pc, hw5, hu5_x10, hu5_pres⟩ :=
    fg_cell_loop hc hm1 hm (w - 1) e 0 13760 (ptr + 4) u4 (by omega) hu4_pc hcr he16 (by decide) (by decide)
      (by omega) (by omega)
  have hcT : CodeAt im (pc + W 92) tailCode := by
    have hc' := CodeAt.sub hc 23 2 (by decide)
    have heq : ((tabCode.take 26).drop 23).take 2 = tailCode := by decide
    rwa [heq] at hc'
  let u6 := tailBlock.res.st.toState u5 (tailBlock.res.pc.eval u5 + ((pc + W 92) - 0x1000#64))
  have hrT : SafeSteps im u5 2 2 u6 := symRun_safe_reloc tailBlock (by decide) hcT u5 hu5_pc trivial
  have hu6_pres : RegsPreserved [.x14] u5 u6 := SymState.regsPreserved rfl u5 _
  have hu6_mem : ∀ a, u6.getMem a = u5.getMem a := SymState.memEq_of_nil rfl u5 _
  have hu5_keep : ∀ x, x ≠ .x2 → x ≠ .x5 → x ≠ .x6 → x ≠ .x7 → x ≠ .x10 → x ≠ .x28 → x ≠ .x29 →
      u5.getReg x = s.getReg x := fun x h2 h5 h6 h7 h10 h28 h29 =>
    (hu5_pres x (by simp [h5, h6, h7, h10, h28, h29])).trans (hu4_keep x h2 h5 h6 h7 h10 h28)
  have hu5_x14 : u5.getReg .x14 = W k :=
    (hu5_keep .x14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans r.x14
  have hu6_x14 : u6.getReg .x14 = W (k - 1) := by
    simp only [u6, SymState.toState_getReg, tailBlock.res, RegFile.get, E.eval, BinOp.eval, hu5_x14]
    rw [show k = (k - 1) + 1 by omega, Nat.add_sub_cancel]
    exact bv_add_neg_one (by omega)
  have hu6_pc : u6.pc = if k = 1 then pc + W 100 else pc + W 4 := by
    simp only [u6, SymState.toState_pc, tailBlock.res, E.eval, CmpOp.eval, BinOp.eval, hu5_x14]
    rw [show W k = W ((k - 1) + 1) by congr 1; omega, bv_add_neg_one (by omega), bne_W _ (by omega)]
    by_cases hk1 : k - 1 = 0
    · rw [if_pos (show k = 1 by omega), if_neg (show ¬ (decide (k - 1 ≠ 0) = true) by simp [hk1])]
      exact bv_reloc_off pc _ _ _ rfl
    · rw [if_neg (show ¬ k = 1 by omega), if_pos (show decide (k - 1 ≠ 0) = true by simp [hk1])]
      exact bv_reloc_off pc _ _ _ rfl
  have hu6_keep : ∀ x, x ≠ .x2 → x ≠ .x5 → x ≠ .x6 → x ≠ .x7 → x ≠ .x10 → x ≠ .x14 → x ≠ .x28 → x ≠ .x29 →
      u6.getReg x = s.getReg x := fun x h2 h5 h6 h7 h10 h14 h28 h29 =>
    (hu6_pres x (by simp [h14])).trans (hu5_keep x h2 h5 h6 h7 h10 h28 h29)
  refine ⟨u6, SafeSteps.of_eq (((((hrL.trans hrS).trans hrZ).trans hrA).trans hrC).trans hrT) (by omega) (by omega),
    hu6_pc, ?_, ⟨?_, ?_, ?_, ?_, hu6_x14, ?_, ?_⟩, ?_⟩
  · have hw4 : Wrote s u4 ptr [0] := hw3.congr hu4_mem
    have h := hw4.append (by simpa using hw5) hp (by simp [cellsFrom_length]; omega)
    have h' := h.congr hu6_mem
    simpa [rowCells] using h'
  · rw [hu6_pres .x2 (by decide), hu5_pres .x2 (by decide), hu4_pres .x2 (by decide), hu3_reg, hu2_x2]
  · rw [hu6_pres .x10 (by decide), hu5_x10]; congr 1; omega
  · exact (hu6_keep .x12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans r.x12
  · exact (hu6_keep .x13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans r.x13
  · exact (hu6_keep .x30 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans r.x30
  · exact (hu6_keep .x31 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans r.x31
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
    obtain ⟨h2, h5, h6, h7, h10, h14, h28, h29⟩ := hx
    exact hu6_keep x h2 h5 h6 h7 h10 h14 h28 h29

private theorem fg_rows_run {im : Image} {pc : Word} (hc : CodeAt im pc (tabCode.take 26))
    {m w : Nat} (hm1 : 1 ≤ m) (hm : m < 16) (hw : 2 ≤ w) :
    ∀ (ds : List Nat) (s : MachineState) (dp ptr : Nat),
      1 ≤ ds.length → ds.length ≤ 9 → s.pc = pc + W 4 → RowRegs s m w dp ptr ds.length →
      dp % 2 = 0 → VM_HI ≤ dp → dp + 2 * ds.length ≤ MEMORY_BYTES →
      (∀ i < ds.length, (s.getHalfword (W (dp + 2 * i))).toNat = ds.getD i 0) →
      ptr % 4 = 0 → ptr + 4 * w * ds.length ≤ VM_LO → ptr + 4 * w * (ds.length - 1) ≤ dp - dp % 4 →
      ∃ t, SafeSteps im s (ds.length * (10 + 14 * (w - 1))) (ds.length * (10 + 20 * (w - 1))) t ∧
        t.pc = pc + W 100 ∧ Wrote s t ptr (ds.flatMap (rowCells m w)) ∧
        RowRegs t m w (dp + 2 * ds.length) (ptr + 4 * w * ds.length) 0 ∧
        RegsPreserved [.x2, .x5, .x6, .x7, .x10, .x14, .x28, .x29] s t := by
  have hmem := mem24
  have hvl : VM_LO = 0xf80000 := rfl
  intro ds
  induction ds with
  | nil => intro _ _ _ h; simp at h
  | cons e rest ih =>
    intro s dp ptr _ hlen hpc r hd2 hdlo hdz hdesc hp hz hsep
    simp only [List.length_cons] at hlen hdz hz hsep r hdesc ⊢
    obtain ⟨u, hru, hupc, hwu, ru, hupres⟩ :=
      fg_row_run hc hm1 hm hw s hpc r (by omega) hlen hd2 hdlo (by omega)
        (by simpa using hdesc 0 (by omega)) hp (by nlinarith)
    by_cases hrest : rest = []
    · subst hrest
      simp only [List.length_nil, Nat.zero_add, if_pos] at hupc ru ⊢
      refine ⟨u, SafeSteps.of_eq hru (by omega) (by omega), by simpa using hupc, by simpa using hwu,
        by simpa using ru, hupres⟩
    · have hl : 1 ≤ rest.length := by
        cases rest with
        | nil => exact absurd rfl hrest
        | cons _ _ => simp
      rw [if_neg (by omega)] at hupc
      have hdesc' : ∀ i < rest.length, (u.getHalfword (W (dp + 2 + 2 * i))).toNat = rest.getD i 0 := by
        intro i hi
        have h := hdesc (i + 1) (by omega)
        rw [show dp + 2 * (i + 1) = dp + 2 + 2 * i by omega, List.getD_cons_succ] at h
        rw [← h, half_w32 u (by omega) (by omega), half_w32 s (by omega) (by omega)]
        have hw4 : 4 * w ≤ 4 * w * rest.length := Nat.le_mul_of_pos_right _ (by omega)
        have hl1 : 4 * w * (rest.length + 1 - 1) = 4 * w * rest.length := by rw [Nat.add_sub_cancel]
        rw [hwu.out _ (by omega) (by omega) (Or.inr (by
          rw [rowCells_length m w e (by omega)]
          have : dp - dp % 4 ≤ dp + 2 + 2 * i - (dp + 2 + 2 * i) % 4 := by omega
          omega))]
      have ru' : RowRegs u m w (dp + 2) (ptr + 4 * w) rest.length := by simpa using ru
      have hsep' : ptr + 4 * w + 4 * w * (rest.length - 1) ≤ dp + 2 - (dp + 2) % 4 := by
        have e1 : 4 * w * (rest.length + 1 - 1) = 4 * w + 4 * w * (rest.length - 1) := by
          rw [show rest.length + 1 - 1 = (rest.length - 1) + 1 by omega, Nat.mul_add, Nat.mul_one]; ring
        have : dp - dp % 4 ≤ dp + 2 - (dp + 2) % 4 := by omega
        omega
      obtain ⟨t, hrt, htpc, hwt, rt, htpres⟩ :=
        ih u (dp + 2) (ptr + 4 * w) hl (by omega) hupc ru' (by omega) (by omega) (by omega) hdesc' (by omega)
          (by nlinarith) hsep'
      refine ⟨t, SafeSteps.of_eq (hru.trans hrt) (by ring) (by ring), htpc, ?_, ?_, ?_⟩
      · have h := hwu.append (by rw [rowCells_length m w e (by omega)]; exact hwt) hp
          (by rw [rowCells_length m w e (by omega), List.length_flatMap]
              simp only [rowCells_length m w _ (by omega), List.map_const', List.sum_replicate, smul_eq_mul]
              nlinarith)
        simpa using h
      · have e1 : dp + 2 + 2 * rest.length = dp + 2 * (rest.length + 1) := by ring
        have e2 : ptr + 4 * w + 4 * w * rest.length = ptr + 4 * w * (rest.length + 1) := by ring
        rw [← e1, ← e2]; exact rt
      · exact hupres.trans htpres (fun _ h => h) (fun _ h => h)

theorem fg_boot_run (s : MachineState) (hpc : s.pc = 0x1000#64) (hx2 : s.getReg .x2 = 0xffffb0#64)
    (hdesc : ∀ i < 9, (s.getHalfword (W (0xffffb0 + 2 * i))).toNat = descOdd.getD i 0) :
    ∃ t, SafeSteps s54KgImage s 5390 7658 t ∧ t.pc = S54_PC_boot_ms_row ∧
      t.getReg .x2 = 0xffffc2#64 ∧ DataAt (paddedFoldTable (row91 3)) 0x3900 t ∧
      (∀ k : Word, k.toNat < 0x3900 ∨ 0x3f10 ≤ k.toNat → t.getMem k = s.getMem k) := by
  have hmem := mem24
  have hvl : VM_LO = 0xf80000 := rfl
  have hc0 : CodeAt s54KgImage 0x1000#64 fgProCode := CodeAt.sub codeAt_boot_fg 0 6 (by decide)
  let u0 := fgProBlock.res.st.toState s (fgProBlock.res.pc.eval s + (0x1000#64 - 0x1000#64))
  have hr0 : SafeSteps s54KgImage s 6 6 u0 := symRun_safe_reloc fgProBlock (by decide) hc0 s hpc trivial
  have hu0_pc : u0.pc = 0x1018#64 := by simp only [u0, SymState.toState_pc, fgProBlock.res, E.eval]; rfl
  have hu0_pres : RegsPreserved [.x10, .x12, .x13, .x30, .x31] s u0 := SymState.regsPreserved rfl s _
  have hu0_mem : ∀ a, u0.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have hcP : CodeAt s54KgImage (0x1018#64 + W 0) proCode := by
    have hc' := CodeAt.sub codeAt_tab26 0 1 (by decide)
    have heq : ((tabCode.take 26).drop 0).take 1 = proCode := by decide
    rwa [heq] at hc'
  let u1 := proBlock.res.st.toState u0 (proBlock.res.pc.eval u0 + ((0x1018#64 + W 0) - 0x1000#64))
  have hrP : SafeSteps s54KgImage u0 1 1 u1 :=
    symRun_safe_reloc proBlock (by decide) hcP u0 (by rw [hu0_pc]; rfl) trivial
  have hu1_pc : u1.pc = 0x1018#64 + W 4 := by
    simp only [u1, SymState.toState_pc, proBlock.res, E.eval]; exact bv_reloc_off 0x1018#64 _ _ _ rfl
  have hu1_pres : RegsPreserved [.x14] u0 u1 := SymState.regsPreserved rfl u0 _
  have hu1_mem : ∀ a, u1.getMem a = u0.getMem a := SymState.memEq_of_nil rfl u0 _
  have r1 : RowRegs u1 7 43 0xffffb0 0x3900 descOdd.length := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hu1_pres .x2 (by decide), hu0_pres .x2 (by decide), hx2]
    · rw [hu1_pres .x10 (by decide)]; simp only [u0, SymState.toState_getReg, fgProBlock.res, RegFile.get, E.eval]
    · rw [hu1_pres .x12 (by decide)]; simp only [u0, SymState.toState_getReg, fgProBlock.res, RegFile.get, E.eval]
    · rw [hu1_pres .x13 (by decide)]; simp only [u0, SymState.toState_getReg, fgProBlock.res, RegFile.get, E.eval]
    · simp only [u1, SymState.toState_getReg, proBlock.res, RegFile.get, E.eval]; decide
    · rw [hu1_pres .x30 (by decide)]; simp only [u0, SymState.toState_getReg, fgProBlock.res, RegFile.get, E.eval]
    · rw [hu1_pres .x31 (by decide)]; simp only [u0, SymState.toState_getReg, fgProBlock.res, RegFile.get, E.eval]
  have hdesc1 : ∀ i < descOdd.length, (u1.getHalfword (W (0xffffb0 + 2 * i))).toNat = descOdd.getD i 0 := by
    intro i hi
    unfold MachineState.getHalfword
    rw [hu1_mem, hu0_mem]
    exact hdesc i hi
  obtain ⟨u2, hrR, hu2_pc, hw2, r2, -⟩ :=
    fg_rows_run codeAt_tab26 (m := 7) (w := 43) (by decide) (by decide) (by decide) descOdd u1 0xffffb0 0x3900
      (by decide) (by decide) hu1_pc r1 (by decide) (by decide) (by decide) hdesc1 (by decide) (by decide) (by decide)
  have hfZ : fetch s54KgImage u2 = some (.base (.SW .x10 .x0 0#12)) := by
    rw [CodeAt.fetch_at codeAt_tab26 25 0x00052023#32 (by decide) u2 (by rw [hu2_pc])]; rfl
  have hrZ := safeStep_sw hfZ (p := 0x3900 + 4 * 43 * 9) (v := 0)
    (by rw [r2.x10]; exact BitVec.add_zero _) rfl (by decide) (by decide) (Or.inl (by decide))
  let u3 := (u2.setWord32 (W (0x3900 + 4 * 43 * 9)) (BitVec.ofNat 32 0)).setPC (u2.pc + 4)
  have hu3_pc : u3.pc = S54_PC_boot_ms_row := by show u2.pc + 4 = _; rw [hu2_pc]; rfl
  have hw3 : Wrote u2 u3 (0x3900 + 4 * 43 * 9) [0] :=
    (Wrote.one u2 (by decide) (by decide) (show 0 < 2 ^ 32 by decide)).congr (fun _ => MachineState.getMem_setPC)
  have hw12 : Wrote s u2 0x3900 (descOdd.flatMap (rowCells 7 43)) :=
    ⟨hw2.cells, fun a ha hz ho => (hw2.out a ha hz ho).trans (w32_congr (fun k => (hu1_mem k).trans (hu0_mem k)) a),
      fun k hk => (hw2.keys k hk).trans ((hu1_mem k).trans (hu0_mem k))⟩
  have hlen : (descOdd.flatMap (rowCells 7 43)).length = 9 * 43 := by
    rw [List.length_flatMap]
    simp only [rowCells_length 7 43 _ (by decide), List.map_const', List.sum_replicate, smul_eq_mul]; rfl
  have hw : Wrote s u3 0x3900 (tabCells 7 43 descOdd) := by
    have h := hw12.append (by rw [hlen, show 0x3900 + 4 * (9 * 43) = 0x3900 + 4 * 43 * 9 by ring]; exact hw3)
      (by decide) (by rw [hlen]; decide)
    simpa [tabCells] using h
  refine ⟨u3, SafeSteps.of_eq (((hr0.trans hrP).trans hrR).trans hrZ) (by decide) (by decide), hu3_pc,
    by change u2.getReg .x2 = _; rw [r2.x2]; rfl, ?_, ?_⟩
  · intro i hi
    rw [← tabWords_odd3] at hi ⊢
    exact dataAt_of_cells (t := u3) hw.cells (by decide)
      (by rw [tabCells_length _ _ _ (by decide)]; decide) i hi
  · intro k hk
    refine hw.keys k ?_
    rw [tabCells_length _ _ _ (by decide)]
    exact hk

/-! ### 3. VM-Safe `CODE_boot_ms_row` Expansion via `walkSafe` -/

namespace S54Dec

def stepPC (p : Word) (i : Nat) : Word := p + BitVec.ofNat 64 (4 * i)

def walkSafe (code : List (BitVec 32)) (p : Word) : Nat → Nat → SymState → Option Result
  | 0, _, _ => none
  | fuel + 1, i, st =>
    if i < code.length then
      match symRunAux {} (code.drop i) (stepPC p i) 128 st with
      | some r =>
        if r.st.obl.isEmpty && symRunConstSafe {} (code.drop i) (stepPC p i) 128 st then
          match r.pc with
          | .c v =>
            let j := (v.toNat - p.toNat) / 4
            if j = 0 ∨ code.length ≤ j then some r
            else if v = stepPC p j then
              match walkSafe code p fuel j r.st with
              | some t => some { t with steps := r.steps + t.steps, cycles := r.cycles + t.cycles }
              | none => none
            else none
          | _ => none
        else none
      | none => none
    else none

theorem walkSafe_sound {img : Image} {code : List (BitVec 32)} {p : Word}
    (hcode : CodeAt img p code) (s : MachineState) (fuel i : Nat) (st : SymState) (out : Result)
    (hw : walkSafe code p fuel i st = some out) :
    SafeSteps img (st.toState s (stepPC p i)) out.steps out.cycles (out.toState s) := by
  induction fuel generalizing i st out with
  | zero => simp [walkSafe] at hw
  | succ fuel ih =>
    rw [walkSafe] at hw
    split at hw <;> try contradiction
    rename_i hi
    split at hw <;> try contradiction
    rename_i r hr
    split at hw <;> try contradiction
    rename_i hcs
    simp only [Bool.and_eq_true] at hcs
    obtain ⟨ho, hsafe⟩ := hcs
    have hc : CodeAt img (stepPC p i) (code.drop i) := by
      have h := CodeAt.sub hcode i (code.length - i) (by omega)
      rw [← List.length_drop, List.take_length] at h
      exact h
    have steps := (symRunAux_safe_sound {} img s (code.drop i) (stepPC p i) 128 st r hr hsafe hc (by
      have h : r.st.obl = [] := by simpa using ho
      simp [h])).1
    split at hw <;> try contradiction
    rename_i v hv
    dsimp only at hw
    split at hw
    · cases hw; exact steps
    split at hw <;> try contradiction
    rename_i hp
    split at hw <;> try contradiction
    rename_i t ht
    cases hw
    have h := ih _ _ _ ht
    have he : r.toState s = r.st.toState s (stepPC p ((v.toNat - p.toNat) / 4)) := by
      unfold Result.toState
      rw [hv]; exact congrArg (r.st.toState s) hp
    rw [he] at steps
    exact steps.trans h

def seedVals : List Word :=
  [0x022205dd1c5c4749#64, 0x008c007900a000da#64, 0x000800130005000d#64,
   0x0004000500260007#64, 0x0000000000000005#64]

def DataRegion (s : MachineState) : Prop :=
  (∀ k < 5, s.getMem (BitVec.ofNat 64 (0xffffc0 + 8 * k)) = seedVals.getD k 0) ∧
  (∀ a : Word, 0xfffd30 ≤ a.toNat → a.toNat < 0xffffb0 → s.getMem a = 0#64)

def seed : SymState :=
  ⟨RegFile.init.set .x2 (.c 0xffffc2#64),
    [(⟨none, 0xffffc0#64⟩, .c 0x022205dd1c5c4749#64),
     (⟨none, 0xffffc8#64⟩, .c 0x008c007900a000da#64),
     (⟨none, 0xffffd0#64⟩, .c 0x000800130005000d#64),
     (⟨none, 0xffffd8#64⟩, .c 0x0004000500260007#64),
     (⟨none, 0xffffe0#64⟩, .c 0x0000000000000005#64)], []⟩

theorem seed_eq (s : MachineState) (hpc : s.pc = S54_PC_boot_ms_row)
    (hsp : s.getReg .x2 = 0xffffc2#64) (h : DataRegion s) :
    seed.toState s S54_PC_boot_ms_row = s := by
  apply MachineState.ext' <;> try rfl
  · funext r
    cases r <;> first | rfl | exact hsp.symm
  · funext a
    change memEval s seed.mem a = s.getMem a
    change (if a = 0xffffc0#64 then 0x022205dd1c5c4749#64 else
      if a = 0xffffc8#64 then 0x008c007900a000da#64 else
      if a = 0xffffd0#64 then 0x000800130005000d#64 else
      if a = 0xffffd8#64 then 0x0004000500260007#64 else
      if a = 0xffffe0#64 then 0x0000000000000005#64 else s.getMem a) = _
    split
    · subst a; exact (h.1 0 (by decide)).symm
    · split
      · subst a; exact (h.1 1 (by decide)).symm
      · split
        · subst a; exact (h.1 2 (by decide)).symm
        · split
          · subst a; exact (h.1 3 (by decide)).symm
          · split
            · subst a; exact (h.1 4 (by decide)).symm
            · rfl
  · exact hpc.symm

shrincs_block msTrace := walkSafe CODE_boot_ms_row S54_PC_boot_ms_row 80 0 seed

private def fixedEntry (p : Addr × E) : Bool :=
  match p with
  | (⟨none, a⟩, .c v) =>
    if 0xfffd30 ≤ a.toNat ∧ a.toNat < 0xffffb0 then true
    else (List.range 5).any fun k => a == BitVec.ofNat 64 (0xffffc0 + 8 * k) && v == seedVals.getD k 0
  | _ => false

private def fixed (ws : SymMem) : Bool := ws.all fixedEntry

private theorem mem_fixed (ws : SymMem) (h : fixed ws = true) (s : MachineState) (hs : DataRegion s)
    (a : Word) :
    memEval s ws a = if a.toNat < 0xfffd30 ∨ 0xffffb0 ≤ a.toNat then s.getMem a else memEval initialMachine ws a := by
  induction ws with
  | nil =>
    rw [memEval_nil, memEval_nil]
    split
    · rfl
    · next hn => exact hs.2 a (by omega) (by omega)
  | cons p ps ih =>
    simp only [fixed, List.all_cons, Bool.and_eq_true] at h
    obtain ⟨⟨b, k⟩, e⟩ := p
    cases b <;> cases e <;> dsimp only [fixedEntry] at h <;> try exact absurd h.1 Bool.false_ne_true
    next v =>
      rw [memEval_cons, memEval_cons, ih h.2]
      change (if a = k then v else _) = if _ then _ else (if a = k then v else _)
      by_cases hk : 0xfffd30 ≤ k.toNat ∧ k.toNat < 0xffffb0
      · by_cases hl : a.toNat < 0xfffd30 ∨ 0xffffb0 ≤ a.toNat
        · simp only [if_pos hl, if_neg (show a ≠ k from by intro he; subst a; omega)]
        · simp only [if_neg hl]
      · have hseed : ∃ i < 5, k = BitVec.ofNat 64 (0xffffc0 + 8 * i) ∧ v = seedVals.getD i 0 := by
          have ha := h.1
          rw [if_neg hk, List.any_eq_true] at ha
          obtain ⟨i, hi1, hi2⟩ := ha
          rw [List.mem_range] at hi1
          simp only [Bool.and_eq_true, beq_iff_eq] at hi2
          exact ⟨i, hi1, hi2.1, hi2.2⟩
        obtain ⟨i, hi, rfl, rfl⟩ := hseed
        have hkr : 0xffffb0 ≤ (BitVec.ofNat 64 (0xffffc0 + 8 * i)).toNat := by
          rw [bv_ofNat_toNat_of_lt (by omega)]; omega
        by_cases ha : a.toNat < 0xfffd30 ∨ 0xffffb0 ≤ a.toNat
        · simp only [if_pos ha]; split
          · subst a; exact (hs.1 i hi).symm
          · rfl
        · simp only [if_neg ha, if_neg (show a ≠ BitVec.ofNat 64 (0xffffc0 + 8 * i) from by intro he; subst a; omega)]

private theorem fixed_end : fixed msTrace.res.st.mem = true := by decide +kernel
private theorem rows_eq : ∀ k < 80,
    memEval initialMachine msTrace.res.st.mem (BitVec.ofNat 64 (0xfffd30 + 8 * k)) =
      s54MsWords.getD k 0 := by decide +kernel

theorem boot_ms_row (s : MachineState) (hpc : s.pc = S54_PC_boot_ms_row)
    (hsp : s.getReg .x2 = 0xffffc2#64) (h : DataRegion s) :
    ∃ t, SafeSteps s54KgImage s msTrace.res.steps msTrace.res.cycles t ∧
      t.pc = S54_PC_ht_tree ∧ t.getReg .x2 = 0xfffd30#64 ∧
      t.getReg .x3 = 0x1000#64 ∧ t.getReg .x8 = 24#64 ∧
      S54MsTabAt t 0xfffd30#64 ∧
      (∀ a : Word, a.toNat < 0xfffd30 ∨ 0xffffb0 ≤ a.toNat → t.getMem a = s.getMem a) := by
  have hst := walkSafe_sound codeAt_boot_ms_row s 80 0 seed msTrace.res msTrace
  have he : seed.toState s (stepPC S54_PC_boot_ms_row 0) = s := seed_eq s hpc hsp h
  rw [he] at hst
  refine ⟨msTrace.res.toState s, hst, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · intro i hi
    have hv : ¬ ((BitVec.ofNat 64 (0xfffd30 + 8 * i)).toNat < 0xfffd30 ∨
        0xffffb0 ≤ (BitVec.ofNat 64 (0xfffd30 + 8 * i)).toNat) := by
      rw [bv_ofNat_toNat_of_lt (by omega)]; omega
    rw [bv_ofNat_add]
    exact (mem_fixed _ fixed_end s h _).trans ((if_neg hv).trans (rows_eq i hi))
  · intro a ha
    exact (mem_fixed _ fixed_end s h a).trans (if_pos ha)

end S54Dec

/-! ### 4. Initial Memory Invariant & Combined Boot Theorem `s54Kg_start` -/

theorem s54KgData_words : ∀ i < 10,
    bytesToWordLE ((s54KgData.drop (8 * i)).take 8) =
      ([0x0005000400020000#64, 0x2559e74902580f77#64, 0x022205dd1c5c4749#64,
        0x008c007900a000da#64, 0x000800130005000d#64, 0x0004000500260007#64,
        0x0000000000000005#64, 0x0000000000000000#64,
        0xd2f581f1dfa668aa#64, 0x39ca44caa1947b60#64] : List Word).getD i 0 := by decide +kernel

theorem s54Kg_desc_halves : ∀ i < 9,
    ((initialMachine.writeBytesAsWords 0xffffb0#64 s54KgData).getHalfword (W (0xffffb0 + 2 * i))).toNat =
      descOdd.getD i 0 := by decide +kernel

theorem natKgInit_fold (sk : SecretKey) : natKgInit sk =
    ((RodInit.dataSt 0xffffb0 s54KgData).writeBytesAsWords (BitVec.ofNat 64 0) (bytes sk)).setReg .x2
      (BitVec.ofNat 64 0xffffb0) := by
  unfold natKgInit
  rw [dataBase_s54Kg]
  rfl

theorem s54Kg_init (sk : SecretKey) : let s := natKgInit sk
    s.pc = 0x1000#64 ∧ s.getReg .x2 = 0xffffb0#64 ∧ SkSeedInMem s (skSeedOf sk) ∧
    (∀ i < 9, (s.getHalfword (W (0xffffb0 + 2 * i))).toNat = descOdd.getD i 0) ∧
    S54Dec.DataRegion s ∧
    s.getMem 0xfffff0#64 = BitVec.ofNat 64 (htRoot 3 % 2 ^ 64) ∧
    s.getMem 0xfffff8#64 = BitVec.ofNat 64 (htRoot 3 / 2 ^ 64) ∧
    (∀ a : Word, 32 ≤ a.toNat → a.toNat < 0xffffb0 → s.getMem a = 0#64) := by
  rw [natKgInit_fold]
  set d := RodInit.dataSt 0xffffb0 s54KgData with hd
  have m : ∀ a, ((d.writeBytesAsWords (BitVec.ofNat 64 0) (bytes sk)).setReg .x2 (BitVec.ofNat 64 0xffffb0)).getMem a =
      (d.writeBytesAsWords (BitVec.ofNat 64 0) (bytes sk)).getMem a := fun _ => rfl
  have hne : ∀ a : Word, 32 ≤ a.toNat → (d.writeBytesAsWords (BitVec.ofNat 64 0) (bytes sk)).getMem a = d.getMem a :=
    fun a ha => RodInit.load_ne _ 0 32 _ _ (RodInit.len_bytes sk) (by decide) (.inr ha)
  have hdata : ∀ i < 10, d.getMem (BitVec.ofNat 64 (0xffffb0 + 8 * i)) =
      bytesToWordLE ((s54KgData.drop (8 * i)).take 8) := fun i hi =>
    RodInit.load_word s54KgData i 0xffffb0 initialMachine (by rw [s54Kg_dataLen]; decide) (by rw [s54Kg_dataLen]; omega)
  refine ⟨by simp only [hd, MachineState.pc_setReg, MachineState.pc_writeBytesAsWords]; rfl,
    MachineState.getReg_setReg_eq (by decide),
    ⟨(m _).trans ((RodInit.load_bytes _ 0 sk rfl (by decide) 2 (by decide)).trans (RodInit.seed_lo sk)),
     (m _).trans ((RodInit.load_bytes _ 0 sk rfl (by decide) 3 (by decide)).trans (RodInit.seed_hi sk))⟩,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    unfold MachineState.getHalfword
    have ha : (W (0xffffb0 + 2 * i)).toNat = 0xffffb0 + 2 * i := bv_ofNat_toNat_of_lt (by omega)
    rw [m, hne _ (by rw [align_toNat (by omega)]; omega)]
    exact s54Kg_desc_halves i hi
  · refine ⟨fun k hk => ?_, fun a h1 h2 => ?_⟩
    · have e : 0xffffc0 + 8 * k = 0xffffb0 + 8 * (2 + k) := by omega
      rw [e, m, hne _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega), hdata (2 + k) (by omega), s54KgData_words (2 + k) (by omega)]
      rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4) with rfl | rfl | rfl | rfl | rfl <;> rfl
    · rw [m, hne a (by omega)]
      exact RodInit.load_ne initialMachine 0xffffb0 80 s54KgData a s54Kg_dataLen (by decide) (.inl h2)
  · rw [show (0xfffff0#64 : Word) = BitVec.ofNat 64 (0xffffb0 + 8 * 8) by decide,
      m, hne _ (by decide), hdata 8 (by decide), s54KgData_words 8 (by decide)]
    decide
  · rw [show (0xfffff8#64 : Word) = BitVec.ofNat 64 (0xffffb0 + 8 * 9) by decide,
      m, hne _ (by decide), hdata 9 (by decide), s54KgData_words 9 (by decide)]
    decide
  · intro a h1 h2
    rw [m, hne a h1]
    exact RodInit.load_ne initialMachine 0xffffb0 80 s54KgData a s54Kg_dataLen (by decide) (.inl h2)

theorem s54Kg_start (sk : SecretKey) :
    ∃ u, SafeSteps s54KgImage (natKgInit sk) (5390 + S54Dec.msTrace.res.steps) (7658 + S54Dec.msTrace.res.cycles) u ∧
      u.pc = S54_PC_ht_tree ∧ u.getReg .x2 = 0xfffd30#64 ∧
      u.getReg .x3 = 0x1000#64 ∧ u.getReg .x8 = 24#64 ∧
      SkSeedInMem u (skSeedOf sk) ∧ S54MsTabAt u 0xfffd30#64 ∧
      DataAt (paddedFoldTable (row91 3)) 0x3900 u ∧
      u.getMem 0xfffff0#64 = BitVec.ofNat 64 (htRoot 3 % 2 ^ 64) ∧
      u.getMem 0xfffff8#64 = BitVec.ofNat 64 (htRoot 3 / 2 ^ 64) ∧
      (∀ a : Word, 32 ≤ a.toNat → a.toNat < 0x3900 → u.getMem a = 0#64) ∧
      (∀ a : Word, 0x3f10 ≤ a.toNat → a.toNat < 0xfffd30 → u.getMem a = 0#64) := by
  obtain ⟨hpc, hx2, hsk, hdesc, hreg, hr0, hr1, hzero⟩ := s54Kg_init sk
  obtain ⟨t1, hrt1, ht1_pc, ht1_x2, hfold, hmem1⟩ := fg_boot_run (natKgInit sk) hpc hx2 hdesc
  have hreg1 : S54Dec.DataRegion t1 := ⟨fun k hk =>
    (hmem1 _ (Or.inr (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega))).trans (hreg.1 k hk),
    fun a h1 h2 => (hmem1 a (Or.inr (by omega))).trans (hreg.2 a h1 h2)⟩
  obtain ⟨u, hrt2, hupc, ux2, ux3, ux8, hmstab, hmem2⟩ :=
    S54Dec.boot_ms_row t1 ht1_pc ht1_x2 hreg1
  have hmem0 : ∀ a : Word, (a.toNat < 0x3900 ∨ (0x3f10 ≤ a.toNat ∧ a.toNat < 0xfffd30)) ∨ 0xffffb0 ≤ a.toNat →
      u.getMem a = (natKgInit sk).getMem a := fun a ha => by
    have ha2 : a.toNat < 0xfffd30 ∨ 0xffffb0 ≤ a.toNat := by omega
    have ha1 : a.toNat < 0x3900 ∨ 0x3f10 ≤ a.toNat := by omega
    exact (hmem2 a ha2).trans (hmem1 a ha1)
  refine ⟨u, hrt1.trans hrt2, hupc, ux2, ux3, ux8,
    ⟨(hmem0 _ (Or.inl (Or.inl (by decide)))).trans hsk.1,
     (hmem0 _ (Or.inl (Or.inl (by decide)))).trans hsk.2⟩,
    hmstab, ?_,
    (hmem0 _ (Or.inr (by decide))).trans hr0,
    (hmem0 _ (Or.inr (by decide))).trans hr1,
    fun a h1 h2 => (hmem0 a (Or.inl (Or.inl h2))).trans (hzero a h1 (by omega)),
    fun a h1 h2 => (hmem0 a (Or.inl (Or.inr ⟨h1, h2⟩))).trans (hzero a (by omega) (by omega))⟩
  intro i hi
  have hlen : (paddedFoldTable (row91 3)).length = 1552 := by rw [← tabWords_odd3, wordsLE_length', pairWords_length, tabCells_length _ _ _ (by decide)]; rfl
  rw [hmem2 _ (Or.inl (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega))]
  exact hfold i hi

end ShrincsGolfCandidate.S2769.Machine.S54Kg
end

/-! ## Formerly module `ShrincsGolfCandidate.Match.Machine.S54KgSrTwins` -/
section
set_option Elab.async false

/-!
# VM-Safe Sort & Twin Scanner for `s54KgImage` (`S54KgSrTwins.lean`)

Direct `SafeSteps` port of `3e1b5f06` `SrTwins.lean` (reusing pure sort math and
`Sr.CODE_sort` from `HEAD` `SrTwins.lean`), plus `codeAt_s54Kg_sort` linking
`CODE_ms_twins[6..78]` in `s54KgImage` to `Sr.CODE_sort`.
-/


section S54KgSrSortBlk

/-! # Tree search: straight-line blocks of the sort in `ms_twins` -/

namespace ShrincsGolfCandidate.S2769.Machine.S54Kg.Tw

open ShrincsGolfCandidate.S2769.Machine.Sr
  (Srt mrg mrg_nil_left mrg_nil_right mrg_cons mrg_perm mrg_length mrg_srt
   Runs runs_one tw tw_mem tw_iff Dup tw_iff_dup dup_iff_count exists_dup_iff
   CODE_sort ad Arr keyAt)

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2769.Machine.S54KgVmSafe

set_option maxRecDepth 8000

abbrev ss (i n : Nat) : List (BitVec 32) := (CODE_sort.drop i).take n

namespace Compact
/-- `ms_twins` from `slli a2,s9,3` to its return. Labels: `so_fill` 4, `so_pass` 9, `so_run` 11, `so_mid` 14, `so_end` 17, `so_step` 24, `so_left` 35, `so_right` 38,
`so_put` 40, `so_sorted` 48, `so_twin` 51, `so_ret` 65. -/
def CODE_sort : List (BitVec 32) := [
  0x003c9613#32, 0x10060063#32, 0x00050293#32, 0x00c50333#32, 0x00d2b023#32, 0x01868693#32, 0x00828293#32, 0xfe62eae3#32, 0x00800713#32, 0x08c77e63#32, 0x00000293#32, 0x00e287b3#32,
  0x00c7e463#32, 0x00060793#32, 0x00e78833#32, 0x00c86463#32, 0x00060813#32, 0x00550333#32, 0x00558e33#32, 0x00080293#32, 0x010586b3#32, 0x00f503b3#32, 0x00038793#32, 0x01050833#32,
  0x00033e83#32, 0x0003bf03#32, 0x02f37863#32, 0x0303f063#32, 0x000eb883#32, 0x000f3f83#32, 0x01f8ea63#32, 0x01f89e63#32, 0x008eb883#32, 0x008f3f83#32, 0x011fe863#32, 0x01de3023#32,
  0x00830313#32, 0x00c0006f#32, 0x01ee3023#32, 0x00838393#32, 0x008e0e13#32, 0xfade6ee3#32, 0xf8c2e2e3#32, 0x00050293#32, 0x00058513#32, 0x00028593#32, 0x00171713#32, 0xf69ff06f#32,
  0x00000893#32, 0x00c50633#32, 0xff860613#32, 0x02c57c63#32, 0x00053e83#32, 0x00853f03#32, 0x00850513#32, 0x000eb283#32, 0x000f3303#32, 0xfe6294e3#32, 0x008eb283#32, 0x008f3303#32,
  0xfc629ee3#32, 0x00100893#32, 0x011e8b23#32, 0x011f0b23#32, 0xfcdff06f#32, 0x00008067#32]


end Compact

/-- Both versions have the same merge pass. -/
def SortBody (image : Image) (b : Word) : Prop :=
  CodeAt image b CODE_sort ∨ CodeAt image b Compact.CODE_sort

theorem SortBody.piece {image : Image} {b : Word} (hc : SortBody image b) (i n : Nat)
    (h : i+n ≤ CODE_sort.length ∧ i+n ≤ Compact.CODE_sort.length ∧ ss i n = (Compact.CODE_sort.drop i).take n) :
    CodeAt image (ad b i) (ss i n) := by
  rcases hc with h0 | h0
  · exact CodeAt.sub h0 i n h.1
  · rw [h.2.2]
    exact CodeAt.sub h0 i n h.2.1

shrincs_block bA := symRun {} (ss 0 2) 0x1000#64 9
shrincs_block bB := symRun {} (ss 2 2) 0x1000#64 2
shrincs_block bF := symRun {} (ss 4 4) 0x1000#64 9
shrincs_block bG := symRun {} (ss 8 1) 0x1000#64 1
shrincs_block bP := symRun {} (ss 9 1) 0x1000#64 9
shrincs_block bP2 := symRun {} (ss 10 1) 0x1000#64 1
shrincs_block bR1 := symRun {} (ss 11 2) 0x1000#64 9
shrincs_block bR2 := symRun {} (ss 13 1) 0x1000#64 1
shrincs_block bR3 := symRun {} (ss 14 2) 0x1000#64 9
shrincs_block bR4 := symRun {} (ss 16 1) 0x1000#64 1
shrincs_block bR5 := symRun {} (ss 17 7) 0x1000#64 7
shrincs_block bS1 := symRun {} (ss 24 3) 0x1000#64 9
shrincs_block bS2 := symRun {} (ss 27 1) 0x1000#64 9
shrincs_block bS3 := symRun {} (ss 28 3) 0x1000#64 9
shrincs_block bS4 := symRun {} (ss 31 1) 0x1000#64 9
shrincs_block bS5 := symRun {} (ss 32 3) 0x1000#64 9
shrincs_block bL := symRun {} (ss 35 3) 0x1000#64 3
shrincs_block bQ := symRun {} (ss 40 2) 0x1000#64 9
shrincs_block bRt := symRun {} (ss 38 4) 0x1000#64 9
shrincs_block bE := symRun {} (ss 42 1) 0x1000#64 9
shrincs_block bW := symRun {} (ss 43 5) 0x1000#64 5
shrincs_block bT0 := symRun {} (ss 48 5) 0x1000#64 5
shrincs_block bT1 := symRun {} (ss 53 1) 0x1000#64 9
shrincs_block bT2 := symRun {} (ss 54 6) 0x1000#64 9
shrincs_block bT3 := symRun {} (ss 60 3) 0x1000#64 9
shrincs_block bT4 := symRun { noAlias := true } (ss 63 8) 0x1000#64 8

variable {image : Image} {b : Word}

/-- `t` follows `s` after `n` cycles at instruction `p`; only the registers `cl` changed. -/
structure Stp (image : Image) (b : Word) (n p : Nat) (cl : List Reg) (s t : MachineState) : Prop where
  run : SafeSteps image s n n t
  pc : t.pc = ad b p
  regs : RegsPreserved cl s t

/-- The address is a word of memory. -/
abbrev Ok (a : Word) : Prop := safeAccessValid a 8 = true

theorem pcT {b off x y : Word} {c : Bool} {P : Prop} [Decidable P] {p q : Nat} (h : c = true ↔ P) (hx : off + (x - 0x1000#64) = BitVec.ofNat 64 (4 * p))
    (hy : off + (y - 0x1000#64) = BitVec.ofNat 64 (4 * q)) : (if c = true then x else y) + (b + off - 0x1000#64) = ad b (if P then p else q) := by
  by_cases hp : P
  · rw [if_pos (h.mpr hp), if_pos hp]; exact bv_reloc_off _ _ _ _ hx
  · rw [if_neg (fun e => hp (h.mp e)), if_neg hp]; exact bv_reloc_off _ _ _ _ hy

theorem pcF {b off x y : Word} {c : Bool} {P : Prop} [Decidable P] {p q : Nat} (h : c = true ↔ ¬ P) (hx : off + (x - 0x1000#64) = BitVec.ofNat 64 (4 * q))
    (hy : off + (y - 0x1000#64) = BitVec.ofNat 64 (4 * p)) : (if c = true then x else y) + (b + off - 0x1000#64) = ad b (if P then p else q) := by
  by_cases hp : P
  · rw [if_neg (fun e => h.mp e hp), if_pos hp]; exact bv_reloc_off _ _ _ _ hy
  · rw [if_pos (h.mpr hp), if_neg hp]; exact bv_reloc_off _ _ _ _ hx

theorem cU (x y : Word) : x.ult y = true ↔ x.toNat < y.toNat := by simp [BitVec.ult]
theorem cV (x y : Word) : (!x.ult y) = true ↔ ¬ x.toNat < y.toNat := by simp [BitVec.ult]
theorem cE (x y : Word) : (x == y) = true ↔ x = y := by simp
theorem cN (x y : Word) : (x != y) = true ↔ ¬ x = y := by simp
local macro "kg_sr_c" : tactic => `(tactic| first | exact cU _ _ | exact cV _ _ | exact cE _ _ | exact cN _ _)

theorem sA (hc : CodeAt image b CODE_sort) (s : MachineState) (hpc : s.pc = ad b 0) :
    ∃ t, Stp image b 2 (if s.getReg .x25 <<< 3 = 0#64 then 71 else 2) [.x12] s t ∧
      t.getReg .x12 = s.getReg .x25 <<< 3 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_safe_reloc bA rfl (CodeAt.sub hc 0 2 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [bA.res, E.eval]; exact pcT (by kg_sr_c) rfl rfl

theorem sB (hc : SortBody image b) (s : MachineState) (hpc : s.pc = ad b 2) :
    ∃ t, Stp image b 2 4 [.x5, .x6] s t ∧
      t.getReg .x5 = s.getReg .x10 ∧
      t.getReg .x6 = s.getReg .x10 + s.getReg .x12 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_safe_reloc bB rfl (SortBody.piece hc 2 2 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [bB.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

theorem sF (hc : SortBody image b) (s : MachineState) (hpc : s.pc = ad b 4) (h : Ok (s.getReg .x5)) :
    ∃ t, Stp image b 4 (if (s.getReg .x5 + 8#64).toNat < (s.getReg .x6).toNat then 4 else 8) [.x5, .x13] s t ∧
      t.getReg .x5 = s.getReg .x5 + 8#64 ∧
      t.getReg .x13 = s.getReg .x13 + 24#64 ∧
      ∀ a, t.getMem a = if a = s.getReg .x5 then s.getReg .x13 else s.getMem a := by
  refine ⟨_, ⟨symRun_safe_reloc bF rfl (SortBody.piece hc 4 4 (by decide)) s hpc (by simp only [Result.obligsSafe, bF.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BitVec.add_zero]; exact h), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), (rfl), fun a => by simp only [SymState.toState_getMem, bF.res, memEval, Addr.eval, E.eval, BitVec.add_zero]⟩
  rw [SymState.toState_pc]; dsimp only [bF.res, E.eval]; exact pcT (by kg_sr_c) rfl rfl

theorem sG (hc : SortBody image b) (s : MachineState) (hpc : s.pc = ad b 8) :
    ∃ t, Stp image b 1 9 [.x14] s t ∧
      t.getReg .x14 = 8#64 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_safe_reloc bG rfl (SortBody.piece hc 8 1 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [bG.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

theorem sP (hc : SortBody image b) (s : MachineState) (hpc : s.pc = ad b 9) :
    ∃ t, Stp image b 1 (if (s.getReg .x14).toNat < (s.getReg .x12).toNat then 10 else 48) [] s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_safe_reloc bP rfl (SortBody.piece hc 9 1 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [bP.res, E.eval]; exact pcF (by kg_sr_c) rfl rfl

theorem sP2 (hc : SortBody image b) (s : MachineState) (hpc : s.pc = ad b 10) :
    ∃ t, Stp image b 1 11 [.x5] s t ∧
      t.getReg .x5 = 0#64 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_safe_reloc bP2 rfl (SortBody.piece hc 10 1 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [bP2.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

theorem sR1 (hc : SortBody image b) (s : MachineState) (hpc : s.pc = ad b 11) :
    ∃ t, Stp image b 2 (if (s.getReg .x5 + s.getReg .x14).toNat < (s.getReg .x12).toNat then 14 else 13) [.x15] s t ∧
      t.getReg .x15 = s.getReg .x5 + s.getReg .x14 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_safe_reloc bR1 rfl (SortBody.piece hc 11 2 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [bR1.res, E.eval]; exact pcT (by kg_sr_c) rfl rfl

theorem sR2 (hc : SortBody image b) (s : MachineState) (hpc : s.pc = ad b 13) :
    ∃ t, Stp image b 1 14 [.x15] s t ∧
      t.getReg .x15 = s.getReg .x12 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_safe_reloc bR2 rfl (SortBody.piece hc 13 1 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [bR2.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

theorem sR3 (hc : SortBody image b) (s : MachineState) (hpc : s.pc = ad b 14) :
    ∃ t, Stp image b 2 (if (s.getReg .x15 + s.getReg .x14).toNat < (s.getReg .x12).toNat then 17 else 16) [.x16] s t ∧
      t.getReg .x16 = s.getReg .x15 + s.getReg .x14 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_safe_reloc bR3 rfl (SortBody.piece hc 14 2 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [bR3.res, E.eval]; exact pcT (by kg_sr_c) rfl rfl

theorem sR4 (hc : SortBody image b) (s : MachineState) (hpc : s.pc = ad b 16) :
    ∃ t, Stp image b 1 17 [.x16] s t ∧
      t.getReg .x16 = s.getReg .x12 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_safe_reloc bR4 rfl (SortBody.piece hc 16 1 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [bR4.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

theorem sR5 (hc : SortBody image b) (s : MachineState) (hpc : s.pc = ad b 17) :
    ∃ t, Stp image b 7 24 [.x5, .x6, .x7, .x13, .x15, .x16, .x28] s t ∧
      t.getReg .x5 = s.getReg .x16 ∧
      t.getReg .x6 = s.getReg .x10 + s.getReg .x5 ∧
      t.getReg .x7 = s.getReg .x10 + s.getReg .x15 ∧
      t.getReg .x13 = s.getReg .x11 + s.getReg .x16 ∧
      t.getReg .x15 = s.getReg .x10 + s.getReg .x15 ∧
      t.getReg .x16 = s.getReg .x10 + s.getReg .x16 ∧
      t.getReg .x28 = s.getReg .x11 + s.getReg .x5 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_safe_reloc bR5 rfl (SortBody.piece hc 17 7 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), (rfl), (rfl), (rfl), (rfl), (rfl), (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [bR5.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

theorem sS1 (hc : SortBody image b) (s : MachineState) (hpc : s.pc = ad b 24) (h1 : Ok (s.getReg .x6)) (h2 : Ok (s.getReg .x7)) :
    ∃ t, Stp image b 3 (if (s.getReg .x6).toNat < (s.getReg .x15).toNat then 27 else 38) [.x29, .x30] s t ∧
      t.getReg .x29 = s.getMem (s.getReg .x6) ∧
      t.getReg .x30 = s.getMem (s.getReg .x7) ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_safe_reloc bS1 rfl (SortBody.piece hc 24 3 (by decide)) s hpc (by simp only [Result.obligsSafe, bS1.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BitVec.add_zero]; exact ⟨h2, h1⟩), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [bS1.res, E.eval]; exact pcF (by kg_sr_c) rfl rfl

theorem sS2 (hc : SortBody image b) (s : MachineState) (hpc : s.pc = ad b 27) :
    ∃ t, Stp image b 1 (if (s.getReg .x7).toNat < (s.getReg .x16).toNat then 28 else 35) [] s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_safe_reloc bS2 rfl (SortBody.piece hc 27 1 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [bS2.res, E.eval]; exact pcF (by kg_sr_c) rfl rfl

theorem sS3 (hc : SortBody image b) (s : MachineState) (hpc : s.pc = ad b 28) (h1 : Ok (s.getReg .x29)) (h2 : Ok (s.getReg .x30)) :
    ∃ t, Stp image b 3 (if (s.getMem (s.getReg .x29)).toNat < (s.getMem (s.getReg .x30)).toNat then 35 else 31) [.x17, .x31] s t ∧
      t.getReg .x17 = s.getMem (s.getReg .x29) ∧
      t.getReg .x31 = s.getMem (s.getReg .x30) ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_safe_reloc bS3 rfl (SortBody.piece hc 28 3 (by decide)) s hpc (by simp only [Result.obligsSafe, bS3.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BitVec.add_zero]; exact ⟨h2, h1⟩), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [bS3.res, E.eval]; exact pcT (by kg_sr_c) rfl rfl

theorem sS4 (hc : SortBody image b) (s : MachineState) (hpc : s.pc = ad b 31) :
    ∃ t, Stp image b 1 (if s.getReg .x17 = s.getReg .x31 then 32 else 38) [] s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_safe_reloc bS4 rfl (SortBody.piece hc 31 1 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [bS4.res, E.eval]; exact pcF (by kg_sr_c) rfl rfl

theorem sS5 (hc : SortBody image b) (s : MachineState) (hpc : s.pc = ad b 32) (h1 : Ok (s.getReg .x29 + 8#64)) (h2 : Ok (s.getReg .x30 + 8#64)) :
    ∃ t, Stp image b 3 (if (s.getMem (s.getReg .x30 + 8#64)).toNat < (s.getMem (s.getReg .x29 + 8#64)).toNat then 38 else 35) [.x17, .x31] s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_safe_reloc bS5 rfl (SortBody.piece hc 32 3 (by decide)) s hpc (by simp only [Result.obligsSafe, bS5.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BitVec.add_zero]; exact ⟨h2, h1⟩), ?_, SymState.regsPreserved rfl s _⟩,
    SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [bS5.res, E.eval]; exact pcT (by kg_sr_c) rfl rfl

theorem sL (hc : SortBody image b) (s : MachineState) (hpc : s.pc = ad b 35) (h : Ok (s.getReg .x28)) :
    ∃ t, Stp image b 3 40 [.x6] s t ∧
      t.getReg .x6 = s.getReg .x6 + 8#64 ∧
      ∀ a, t.getMem a = if a = s.getReg .x28 then s.getReg .x29 else s.getMem a := by
  refine ⟨_, ⟨symRun_safe_reloc bL rfl (SortBody.piece hc 35 3 (by decide)) s hpc (by simp only [Result.obligsSafe, bL.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BitVec.add_zero]; exact h), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), fun a => by simp only [SymState.toState_getMem, bL.res, memEval, Addr.eval, E.eval, BitVec.add_zero]⟩
  rw [SymState.toState_pc]; dsimp only [bL.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

theorem sRt (hc : SortBody image b) (s : MachineState) (hpc : s.pc = ad b 38) (h : Ok (s.getReg .x28)) :
    ∃ t, Stp image b 4 (if (s.getReg .x28 + 8#64).toNat < (s.getReg .x13).toNat then 24 else 42) [.x7, .x28] s t ∧
      t.getReg .x7 = s.getReg .x7 + 8#64 ∧
      t.getReg .x28 = s.getReg .x28 + 8#64 ∧
      ∀ a, t.getMem a = if a = s.getReg .x28 then s.getReg .x30 else s.getMem a := by
  refine ⟨_, ⟨symRun_safe_reloc bRt rfl (SortBody.piece hc 38 4 (by decide)) s hpc (by simp only [Result.obligsSafe, bRt.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BitVec.add_zero]; exact h), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), (rfl), fun a => by simp only [SymState.toState_getMem, bRt.res, memEval, Addr.eval, E.eval, BitVec.add_zero]⟩
  rw [SymState.toState_pc]; dsimp only [bRt.res, E.eval]; exact pcT (by kg_sr_c) rfl rfl

theorem sQ (hc : SortBody image b) (s : MachineState) (hpc : s.pc = ad b 40) :
    ∃ t, Stp image b 2 (if (s.getReg .x28 + 8#64).toNat < (s.getReg .x13).toNat then 24 else 42) [.x28] s t ∧
      t.getReg .x28 = s.getReg .x28 + 8#64 ∧ ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_safe_reloc bQ rfl (SortBody.piece hc 40 2 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [bQ.res, E.eval]; exact pcT (by kg_sr_c) rfl rfl

theorem sE (hc : SortBody image b) (s : MachineState) (hpc : s.pc = ad b 42) :
    ∃ t, Stp image b 1 (if (s.getReg .x5).toNat < (s.getReg .x12).toNat then 11 else 43) [] s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_safe_reloc bE rfl (SortBody.piece hc 42 1 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [bE.res, E.eval]; exact pcT (by kg_sr_c) rfl rfl

theorem sW (hc : SortBody image b) (s : MachineState) (hpc : s.pc = ad b 43) :
    ∃ t, Stp image b 5 9 [.x5, .x10, .x11, .x14] s t ∧
      t.getReg .x10 = s.getReg .x11 ∧
      t.getReg .x11 = s.getReg .x10 ∧
      t.getReg .x14 = s.getReg .x14 <<< 1 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_safe_reloc bW rfl (SortBody.piece hc 43 5 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), (rfl), (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [bW.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

theorem sT0 (hc : CodeAt image b CODE_sort) (s : MachineState) (hpc : s.pc = ad b 48) :
    ∃ t, Stp image b 5 53 [.x12, .x17, .x31] s t ∧
      t.getReg .x12 = s.getReg .x10 + s.getReg .x12 + 18446744073709551608#64 ∧
      t.getReg .x17 = 0#64 ∧
      t.getReg .x31 = 1#64 <<< 48 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_safe_reloc bT0 rfl (CodeAt.sub hc 48 5 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), (rfl), (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [bT0.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

theorem sT1 (hc : CodeAt image b CODE_sort) (s : MachineState) (hpc : s.pc = ad b 53) :
    ∃ t, Stp image b 1 (if (s.getReg .x10).toNat < (s.getReg .x12).toNat then 54 else 71) [] s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_safe_reloc bT1 rfl (CodeAt.sub hc 53 1 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [bT1.res, E.eval]; exact pcF (by kg_sr_c) rfl rfl

theorem sT2 (hc : CodeAt image b CODE_sort) (s : MachineState) (hpc : s.pc = ad b 54)
    (h1 : Ok (s.getReg .x10)) (h2 : Ok (s.getReg .x10 + 8#64)) (h3 : Ok (s.getMem (s.getReg .x10))) (h4 : Ok (s.getMem (s.getReg .x10 + 8#64))) :
    ∃ t, Stp image b 6 (if s.getMem (s.getMem (s.getReg .x10)) = s.getMem (s.getMem (s.getReg .x10 + 8#64)) then 60 else 53) [.x5, .x6, .x10, .x29, .x30] s t ∧
      t.getReg .x10 = s.getReg .x10 + 8#64 ∧
      t.getReg .x29 = s.getMem (s.getReg .x10) ∧
      t.getReg .x30 = s.getMem (s.getReg .x10 + 8#64) ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_safe_reloc bT2 rfl (CodeAt.sub hc 54 6 (by decide)) s hpc (by simp only [Result.obligsSafe, bT2.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BitVec.add_zero]; exact ⟨h4, h3, h2, h1⟩), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), (rfl), (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [bT2.res, E.eval]; exact pcF (by kg_sr_c) rfl rfl

theorem sT3 (hc : CodeAt image b CODE_sort) (s : MachineState) (hpc : s.pc = ad b 60) (h1 : Ok (s.getReg .x29 + 8#64)) (h2 : Ok (s.getReg .x30 + 8#64)) :
    ∃ t, Stp image b 3 (if s.getMem (s.getReg .x29 + 8#64) = s.getMem (s.getReg .x30 + 8#64) then 63 else 53) [.x5, .x6] s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_safe_reloc bT3 rfl (CodeAt.sub hc 60 3 (by decide)) s hpc (by simp only [Result.obligsSafe, bT3.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BitVec.add_zero]; exact ⟨h2, h1⟩), ?_, SymState.regsPreserved rfl s _⟩,
    SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [bT3.res, E.eval]; exact pcF (by kg_sr_c) rfl rfl

theorem sT4 (hc : CodeAt image b CODE_sort) (s : MachineState) (hpc : s.pc = ad b 63)
    (h1 : Ok (s.getReg .x29 + 16#64)) (h2 : Ok (s.getReg .x30 + 16#64)) (hn : s.getReg .x30 + 16#64 ≠ s.getReg .x29 + 16#64) :
    ∃ t, Stp image b 8 53 [.x5, .x17] s t ∧
      t.getReg .x17 = 1#64 ∧
      ∀ a, t.getMem a = if a = s.getReg .x30 + 16#64 then s.getMem (s.getReg .x30 + 16#64) ||| s.getReg .x31 else if a = s.getReg .x29 + 16#64 then s.getMem (s.getReg .x29 + 16#64) ||| s.getReg .x31 else s.getMem a := by
  refine ⟨_, ⟨symRun_safe_reloc bT4 rfl (CodeAt.sub hc 63 8 (by decide)) s hpc (by simp only [Result.obligsSafe, bT4.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval]; exact ⟨hn, h2, h1⟩), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), fun a => by simp only [SymState.toState_getMem, bT4.res, memEval, Addr.eval, E.eval, BinOp.eval]; rfl⟩
  rw [SymState.toState_pc]; dsimp only [bT4.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

end ShrincsGolfCandidate.S2769.Machine.S54Kg.Tw

end S54KgSrSortBlk

section KgOptSrSortRun

/-! # Tree search: the merge loops of the sort in `ms_twins` -/

namespace ShrincsGolfCandidate.S2769.Machine.S54Kg.Tw

open ShrincsGolfCandidate.S2769.Machine.Sr
  (Srt mrg mrg_nil_left mrg_nil_right mrg_cons mrg_perm mrg_length mrg_srt
   Runs runs_one tw tw_mem tw_iff Dup tw_iff_dup dup_iff_count exists_dup_iff
   CODE_sort ad Arr keyAt)

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2769.Machine.S54KgVmSafe ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

set_option maxRecDepth 8000

variable {image : Image} {b : Word}

/-! ### Words, steps, arrays -/

theorem tn {x : Nat} (h : x ≤ MEMORY_BYTES) : (BitVec.ofNat 64 x).toNat = x := bv_ofNat_toNat_of_lt (by unfold MEMORY_BYTES at h; omega)
theorem ok {x : Nat} (h8 : x % 8 = 0) (h : x + 8 ≤ MEMORY_BYTES)
    (hs : x < 0xf80000 ∨ 0xfc0000 ≤ x := by (try dsimp only [MEMORY_BYTES] at *); omega) : Ok (BitVec.ofNat 64 x) :=
  safeAccessValid_of_align8 h8 h hs
private theorem leM {x : Nat} (h : x ≤ 0xf80000) : x ≤ MEMORY_BYTES := by unfold MEMORY_BYTES; omega
theorem ad8 (x k : Nat) : BitVec.ofNat 64 x + BitVec.ofNat 64 k = BitVec.ofNat 64 (x + k) := bv_ofNat_add x k
theorem ne' {x y : Nat} (hx : x ≤ MEMORY_BYTES) (hy : y ≤ MEMORY_BYTES) (h : x ≠ y) : BitVec.ofNat 64 x ≠ BitVec.ofNat 64 y := fun e => h (by
  rw [← tn hx, ← tn hy, e])

theorem Stp.trans {n m p q : Nat} {c₁ c₂ : List Reg} {s t u : MachineState} (h₁ : Stp image b n p c₁ s t) (h₂ : Stp image b m q c₂ t u) (c : List Reg)
    (k₁ : ∀ r ∈ c₁, r ∈ c := by decide) (k₂ : ∀ r ∈ c₂, r ∈ c := by decide) : Stp image b (n + m) q c s u :=
  ⟨h₁.run.trans h₂.run, h₂.pc, h₁.regs.trans h₂.regs k₁ k₂⟩

/-- The register `r` is not among those that changed. -/
theorem Stp.keep {n p : Nat} {cl : List Reg} {s t : MachineState} (h : Stp image b n p cl s t) (r : Reg) (hr : r ∉ cl := by decide) : t.getReg r = s.getReg r := h.regs r hr

theorem Arr.nil (s : MachineState) (a : Nat) : Arr s a [] := fun i h => absurd h (Nat.not_lt_zero i)
theorem arr_cons {s : MachineState} {a x : Nat} {l : List Nat} : Arr s a (x :: l) ↔ s.getMem (BitVec.ofNat 64 a) = BitVec.ofNat 64 x ∧ Arr s (a + 8) l := by
  constructor
  · intro h
    refine ⟨h 0 (by simp), fun i hi => ?_⟩
    have := h (i + 1) (by simpa using hi)
    rw [show a + 8 + 8 * i = a + 8 * (i + 1) by ring]; exact this
  · rintro ⟨h0, h⟩ i hi
    cases i with
    | zero => exact h0
    | succ i => rw [show a + 8 * (i + 1) = a + 8 + 8 * i by ring]; exact h i (by simpa using hi)
theorem arr_append {s : MachineState} : ∀ {l r : List Nat} {a : Nat}, Arr s a (l ++ r) ↔ Arr s a l ∧ Arr s (a + 8 * l.length) r
  | [], r, a => by simp [Arr.nil]
  | x :: l, r, a => by
      rw [List.cons_append, arr_cons, arr_cons, arr_append, and_assoc, List.length_cons, show a + 8 + 8 * l.length = a + 8 * (l.length + 1) by ring]

theorem Arr.same {s t : MachineState} {a : Nat} {l : List Nat} (h : Arr s a l) (hm : ∀ a, t.getMem a = s.getMem a) : Arr t a l := fun i hi => (hm _).trans (h i hi)
/-- An array apart from the one changed range. -/
theorem Arr.out {s t : MachineState} {a x y : Nat} {l : List Nat} (h : Arr s a l) (hm : MemEqOutside [(x, y)] s t) (hb : a + 8 * l.length ≤ MEMORY_BYTES)
    (hd : a + 8 * l.length ≤ x ∨ y ≤ a) : Arr t a l := fun i hi => by
  rw [hm _ (fun r hr => by rw [List.mem_singleton.mp hr, tn (by omega)]; dsimp only; omega)]; exact h i hi

/-- The `n` entries at `eb` have the keys `K`. -/
def Ks (s : MachineState) (eb n : Nat) (K : Nat → Nat) : Prop := ∀ j < n, keyAt s eb j = K j
theorem Ks.same {s t : MachineState} {eb n : Nat} {K : Nat → Nat} (h : Ks s eb n K) (hm : ∀ a, t.getMem a = s.getMem a) : Ks t eb n K := fun j hj => by
  rw [← h j hj]; unfold keyAt; rw [hm, hm]
theorem Ks.out {s t : MachineState} {eb n x y : Nat} {K : Nat → Nat} (h : Ks s eb n K) (hm : MemEqOutside [(x, y)] s t) (hb : eb + 24 * n ≤ MEMORY_BYTES)
    (hd : eb + 24 * n ≤ x ∨ y ≤ eb) : Ks t eb n K := fun j hj => by
  rw [← h j hj]; unfold keyAt
  rw [hm _ (fun r hr => by rw [List.mem_singleton.mp hr, tn (by omega)]; dsimp only; omega), hm _ (fun r hr => by rw [List.mem_singleton.mp hr, tn (by omega)]; dsimp only; omega)]

/-- Pointers to the entries `l`. -/
abbrev ptr (eb : Nat) (l : List Nat) : List Nat := l.map fun j => eb + 24 * j

theorem memOut {s t : MachineState} {r v : Nat} {w : Word} (hm : ∀ a, t.getMem a = if a = BitVec.ofNat 64 r then w else s.getMem a) (hr : r + 8 ≤ MEMORY_BYTES) (hv : r + 8 ≤ v) :
    MemEqOutside [(r, v)] s t := fun a ha => by
  rw [hm, if_neg]
  rintro rfl
  have := ha (r, v) (by simp)
  rw [tn (by omega)] at this; dsimp only at this; omega

/-! ### `so_step` -/

/-- The comparison of two heads. -/
theorem cmpS (hc : SortBody image b) {s : MachineState} (hpc : s.pc = ad b 27) {eb n x y q e₂ : Nat} {K : Nat → Nat} (hK : Ks s eb n K) (hx : x < n) (hy : y < n)
    (h8 : eb % 8 = 0) (hb : eb + 24 * n ≤ 0xf80000) (r7 : s.getReg .x7 = BitVec.ofNat 64 q) (r16 : s.getReg .x16 = BitVec.ofNat 64 e₂) (hq : q < e₂) (he : e₂ ≤ MEMORY_BYTES)
    (r29 : s.getReg .x29 = BitVec.ofNat 64 (eb + 24 * x)) (r30 : s.getReg .x30 = BitVec.ofNat 64 (eb + 24 * y)) :
    ∃ t k, k ≤ 8 ∧ Stp image b k (if K x ≤ K y then 35 else 38) [.x17, .x31] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  obtain ⟨s1, h1, m1⟩ := sS2 hc s hpc
  rw [r7, r16, tn (by omega), tn he, if_pos hq] at h1
  have k29 := (h1.keep .x29).trans r29
  have k30 := (h1.keep .x30).trans r30
  obtain ⟨s2, h2, a17, a31, m2⟩ := sS3 hc s1 h1.pc (by rw [k29]; exact ok (by omega) (by omega)) (by rw [k30]; exact ok (by omega) (by omega))
  have m12 : ∀ a, s2.getMem a = s.getMem a := fun a => (m2 a).trans (m1 a)
  have kx := hK x hx
  have ky := hK y hy
  unfold keyAt at kx ky
  have bx := (s.getMem (BitVec.ofNat 64 (eb + 24 * x + 8))).isLt
  have bY := (s.getMem (BitVec.ofNat 64 (eb + 24 * y + 8))).isLt
  rw [k29, k30, m1, m1] at h2
  rw [k29, m1] at a17
  rw [k30, m1] at a31
  by_cases c1 : (s.getMem (BitVec.ofNat 64 (eb + 24 * x))).toNat < (s.getMem (BitVec.ofNat 64 (eb + 24 * y))).toNat
  · rw [if_pos c1] at h2
    refine ⟨s2, 4, by omega, ?_, m12⟩
    rw [if_pos (by omega)]
    exact h1.trans h2 [.x17, .x31]
  rw [if_neg c1] at h2
  obtain ⟨s3, h3, m3⟩ := sS4 hc s2 h2.pc
  rw [a17, a31] at h3
  by_cases c2 : s.getMem (BitVec.ofNat 64 (eb + 24 * x)) = s.getMem (BitVec.ofNat 64 (eb + 24 * y))
  · rw [if_pos c2] at h3
    have c2' := congrArg BitVec.toNat c2
    have j29 := ((h2.trans h3 [.x17, .x31]).keep .x29).trans k29
    have j30 := ((h2.trans h3 [.x17, .x31]).keep .x30).trans k30
    obtain ⟨s4, h4, m4⟩ := sS5 hc s3 h3.pc (by rw [j29, ad8]; exact ok (by omega) (by omega)) (by rw [j30, ad8]; exact ok (by omega) (by omega))
    rw [j29, j30, ad8, ad8, m3, m12, m3, m12] at h4
    refine ⟨s4, 8, by omega, ?_, fun a => (m4 a).trans ((m3 a).trans (m12 a))⟩
    have e : (if K x ≤ K y then 35 else 38) = if (s.getMem (BitVec.ofNat 64 (eb + 24 * y + 8))).toNat < (s.getMem (BitVec.ofNat 64 (eb + 24 * x + 8))).toNat then 38 else 35 := by
      split_ifs <;> omega
    rw [e]
    exact ((h1.trans h2 [.x17, .x31]).trans h3 [.x17, .x31]).trans h4 [.x17, .x31]
  · rw [if_neg c2] at h3
    have c2' : (s.getMem (BitVec.ofNat 64 (eb + 24 * x))).toNat ≠ (s.getMem (BitVec.ofNat 64 (eb + 24 * y))).toNat := fun e => c2 (BitVec.eq_of_toNat_eq e)
    refine ⟨s3, 5, by omega, ?_, fun a => (m3 a).trans (m12 a)⟩
    rw [if_neg (by omega)]
    exact (h1.trans h2 [.x17, .x31]).trans h3 [.x17, .x31]

/-- Registers of `so_step`. -/
abbrev clS : List Reg := [.x6, .x7, .x17, .x28, .x29, .x30, .x31]

/-- One entry from the left run to the output. -/
theorem putL (hc : SortBody image b) {s : MachineState} (hpc : s.pc = ad b 35) {p r z : Nat} (r6 : s.getReg .x6 = BitVec.ofNat 64 p) (r28 : s.getReg .x28 = BitVec.ofNat 64 r)
    (r13 : s.getReg .x13 = BitVec.ofNat 64 z) (h8 : r % 8 = 0) (hr : r + 8 ≤ z) (hz : z ≤ 0xf80000) :
    ∃ t, Stp image b 5 (if r + 8 < z then 24 else 42) [.x6, .x28] s t ∧ t.getReg .x6 = BitVec.ofNat 64 (p + 8) ∧ t.getReg .x28 = BitVec.ofNat 64 (r + 8) ∧
      ∀ a, t.getMem a = if a = BitVec.ofNat 64 r then s.getReg .x29 else s.getMem a := by
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  obtain ⟨s1, h1, a6, m1⟩ := sL hc s hpc (by rw [r28]; exact ok h8 (by omega))
  obtain ⟨s2, h2, a28, m2⟩ := sQ hc s1 h1.pc
  rw [h1.keep .x28, h1.keep .x13, r28, r13, ad8, tn (by omega), tn (leM hz)] at h2
  exact ⟨s2, h1.trans h2 _, by rw [h2.keep .x6, a6, r6, ad8], by rw [a28, h1.keep .x28, r28, ad8], fun a => by rw [m2, m1, r28]⟩

/-- One entry from the right run to the output. -/
theorem putR (hc : SortBody image b) {s : MachineState} (hpc : s.pc = ad b 38) {q r z : Nat} (r7 : s.getReg .x7 = BitVec.ofNat 64 q) (r28 : s.getReg .x28 = BitVec.ofNat 64 r)
    (r13 : s.getReg .x13 = BitVec.ofNat 64 z) (h8 : r % 8 = 0) (hr : r + 8 ≤ z) (hz : z ≤ 0xf80000) :
    ∃ t, Stp image b 4 (if r + 8 < z then 24 else 42) [.x7, .x28] s t ∧ t.getReg .x7 = BitVec.ofNat 64 (q + 8) ∧ t.getReg .x28 = BitVec.ofNat 64 (r + 8) ∧
      ∀ a, t.getMem a = if a = BitVec.ofNat 64 r then s.getReg .x30 else s.getMem a := by
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  obtain ⟨s1, h1, a7, a28, m1⟩ := sRt hc s hpc (by rw [r28]; exact ok h8 (by omega))
  rw [r28, r13, ad8, tn (by omega), tn (leM hz)] at h1
  exact ⟨s1, h1, by rw [a7, r7, ad8], by rw [a28, r28, ad8], fun a => by rw [m1, r28]⟩

/-- What `so_step` needs: the rests `L`, `R` of two runs at `p`, `q`, and the output place `r`. -/
structure StI (s : MachineState) (eb n : Nat) (K : Nat → Nat) (L R : List Nat) (p q r : Nat) : Prop where
  r6 : s.getReg .x6 = BitVec.ofNat 64 p
  r15 : s.getReg .x15 = BitVec.ofNat 64 (p + 8 * L.length)
  r7 : s.getReg .x7 = BitVec.ofNat 64 q
  r16 : s.getReg .x16 = BitVec.ofNat 64 (q + 8 * R.length)
  r28 : s.getReg .x28 = BitVec.ofNat 64 r
  r13 : s.getReg .x13 = BitVec.ofNat 64 (r + 8 * (L.length + R.length))
  aL : Arr s p (ptr eb L)
  aR : Arr s q (ptr eb R)
  nL : ∀ x ∈ L, x < n
  nR : ∀ x ∈ R, x < n
  ks : Ks s eb n K
  p8 : p % 8 = 0
  q8 : q % 8 = 0
  r8 : r % 8 = 0
  e8 : eb % 8 = 0
  pb : p + 8 * L.length + 8 ≤ 0xf80000
  qb : q + 8 * R.length + 8 ≤ 0xf80000
  rb : r + 8 * (L.length + R.length) ≤ 0xf80000
  eB : eb + 24 * n ≤ 0xf80000
  dp : p + 8 * L.length ≤ r ∨ r + 8 * (L.length + R.length) ≤ p
  dq : q + 8 * R.length ≤ r ∨ r + 8 * (L.length + R.length) ≤ q
  de : eb + 24 * n ≤ r ∨ r + 8 * (L.length + R.length) ≤ eb

/-- The left head `x` is the next output. -/
theorem StI.left {s u t : MachineState} {eb n p q r x : Nat} {K : Nat → Nat} {L R : List Nat} (h : StI s eb n K (x :: L) R p q r) {c₁ c₂ : List Reg}
    (g₁ : RegsPreserved c₁ s u) (g₂ : RegsPreserved c₂ u t) (d₁ : ∀ r ∈ [Reg.x15, .x7, .x16, .x13], r ∉ c₁ ∧ r ∉ c₂) (t6 : t.getReg .x6 = BitVec.ofNat 64 (p + 8))
    (t28 : t.getReg .x28 = BitVec.ofNat 64 (r + 8)) (hm : MemEqOutside [(r, r + 8)] s t) : StI t eb n K L R (p + 8) q (r + 8) := by
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  have k : ∀ r ∈ [Reg.x15, .x7, .x16, .x13], t.getReg r = s.getReg r := fun r hr => (g₂ r (d₁ r hr).2).trans (g₁ r (d₁ r hr).1)
  have hl : (x :: L).length = L.length + 1 := rfl
  obtain ⟨h6, h15, h7, h16, h28, h13, aL, aR, nL, nR, ks, p8, q8, r8, e8, pb, qb, rb, eB, dp, dq, de⟩ := h
  rw [hl] at h15 h13 pb rb dp dq de
  exact ⟨t6, by rw [k _ (by simp), h15]; congr 1; omega, by rw [k _ (by simp), h7], by rw [k _ (by simp), h16], t28, by rw [k _ (by simp), h13]; congr 1; omega,
    ((arr_cons.mp aL).2).out hm (by simp; omega) (by simp; omega), aR.out hm (by simp; omega) (by simp; omega), fun y hy => nL y (List.mem_cons_of_mem _ hy), nR,
    ks.out hm (leM eB) (by omega), by omega, q8, by omega, e8, by omega, qb, by omega, eB, by omega, by omega, by omega⟩

/-- The right head `y` is the next output. -/
theorem StI.right {s u t : MachineState} {eb n p q r y : Nat} {K : Nat → Nat} {L R : List Nat} (h : StI s eb n K L (y :: R) p q r) {c₁ c₂ : List Reg}
    (g₁ : RegsPreserved c₁ s u) (g₂ : RegsPreserved c₂ u t) (d₁ : ∀ r ∈ [Reg.x15, .x6, .x16, .x13], r ∉ c₁ ∧ r ∉ c₂) (t7 : t.getReg .x7 = BitVec.ofNat 64 (q + 8))
    (t28 : t.getReg .x28 = BitVec.ofNat 64 (r + 8)) (hm : MemEqOutside [(r, r + 8)] s t) : StI t eb n K L R p (q + 8) (r + 8) := by
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  have k : ∀ r ∈ [Reg.x15, .x6, .x16, .x13], t.getReg r = s.getReg r := fun r hr => (g₂ r (d₁ r hr).2).trans (g₁ r (d₁ r hr).1)
  have hl : (y :: R).length = R.length + 1 := rfl
  obtain ⟨h6, h15, h7, h16, h28, h13, aL, aR, nL, nR, ks, p8, q8, r8, e8, pb, qb, rb, eB, dp, dq, de⟩ := h
  rw [hl] at h16 h13 qb rb dp dq de
  exact ⟨by rw [k _ (by simp), h6], by rw [k _ (by simp), h15], t7, by rw [k _ (by simp), h16]; congr 1; omega, t28, by rw [k _ (by simp), h13]; congr 1; omega,
    aL.out hm (by simp; omega) (by simp; omega), ((arr_cons.mp aR).2).out hm (by simp; omega) (by simp; omega), nL, fun y hy => nR y (List.mem_cons_of_mem _ hy),
    ks.out hm (leM eB) (by omega), p8, by omega, by omega, e8, pb, by omega, by omega, eB, by omega, by omega, by omega⟩

/-- One round of `so_step`: the head `m` of the merge goes to `r`, the rests are `L'`, `R'`. -/
theorem stepS (hc : SortBody image b) {s : MachineState} {eb n p q r : Nat} {K : Nat → Nat} {L R : List Nat} (hpc : s.pc = ad b 24) (h : StI s eb n K L R p q r)
    (hne : 0 < L.length + R.length) :
    ∃ t k m L' R' p' q', k ≤ 16 ∧ Stp image b k (if 0 < L'.length + R'.length then 24 else 42) clS s t ∧ mrg K L R = m :: mrg K L' R' ∧ L.length + R.length = L'.length + R'.length + 1 ∧
      StI t eb n K L' R' p' q' (r + 8) ∧ t.getMem (BitVec.ofNat 64 r) = BitVec.ofNat 64 (eb + 24 * m) ∧ MemEqOutside [(r, r + 8)] s t := by
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  have h' := h
  obtain ⟨h6, h15, h7, h16, h28, h13, aL, aR, nL, nR, ks, p8, q8, r8, e8, pb, qb, rb, eB, dp, dq, de⟩ := h'
  obtain ⟨u, hu, a29, a30, mu⟩ := sS1 hc s hpc (by rw [h6]; exact ok p8 (by omega)) (by rw [h7]; exact ok q8 (by omega))
  rw [h6, h15, tn (by omega), tn (by omega)] at hu
  rw [h6] at a29
  rw [h7] at a30
  -- the two ways out, from a state `v` that has made its choice
  have goL : ∀ x L₁ v k, L = x :: L₁ → Stp image b k 35 [.x17, .x29, .x30, .x31] s v → k ≤ 11 → (∀ a, v.getMem a = s.getMem a) → v.getReg .x29 = BitVec.ofNat 64 (eb + 24 * x) →
      mrg K L R = x :: mrg K L₁ R → ∃ t k m L' R' p' q', k ≤ 16 ∧ Stp image b k (if 0 < L'.length + R'.length then 24 else 42) clS s t ∧ mrg K L R = m :: mrg K L' R' ∧
        L.length + R.length = L'.length + R'.length + 1 ∧ StI t eb n K L' R' p' q' (r + 8) ∧ t.getMem (BitVec.ofNat 64 r) = BitVec.ofNat 64 (eb + 24 * m) ∧ MemEqOutside [(r, r + 8)] s t := by
    rintro x L₁ v k rfl hv hk mv v29 hmr
    have hl : (x :: L₁).length = L₁.length + 1 := rfl
    obtain ⟨t, ht, t6, t28, mt⟩ := putL hc hv.pc ((hv.keep .x6).trans h6) ((hv.keep .x28).trans h28) ((hv.keep .x13).trans h13) r8 (by omega) rb
    have hm : MemEqOutside [(r, r + 8)] s t := memOut (w := v.getReg .x29) (fun a => by rw [mt, mv]) (by omega) le_rfl
    refine ⟨t, k + 5, x, L₁, R, p + 8, q, by omega, ?_, hmr, by omega, h.left hv.regs ht.regs (by decide) t6 t28 hm, by rw [mt, if_pos rfl, v29], hm⟩
    have e : (if 0 < L₁.length + R.length then 24 else 42) = if r + 8 < r + 8 * ((x :: L₁).length + R.length) then 24 else 42 := by split_ifs <;> omega
    rw [e]; exact hv.trans ht clS
  have goR : ∀ y R₁ v k, R = y :: R₁ → Stp image b k 38 [.x17, .x29, .x30, .x31] s v → k ≤ 12 → (∀ a, v.getMem a = s.getMem a) → v.getReg .x30 = BitVec.ofNat 64 (eb + 24 * y) →
      mrg K L R = y :: mrg K L R₁ → ∃ t k m L' R' p' q', k ≤ 16 ∧ Stp image b k (if 0 < L'.length + R'.length then 24 else 42) clS s t ∧ mrg K L R = m :: mrg K L' R' ∧
        L.length + R.length = L'.length + R'.length + 1 ∧ StI t eb n K L' R' p' q' (r + 8) ∧ t.getMem (BitVec.ofNat 64 r) = BitVec.ofNat 64 (eb + 24 * m) ∧ MemEqOutside [(r, r + 8)] s t := by
    rintro y R₁ v k rfl hv hk mv v30 hmr
    have hl : (y :: R₁).length = R₁.length + 1 := rfl
    obtain ⟨t, ht, t7, t28, mt⟩ := putR hc hv.pc ((hv.keep .x7).trans h7) ((hv.keep .x28).trans h28) ((hv.keep .x13).trans h13) r8 (by omega) rb
    have hm : MemEqOutside [(r, r + 8)] s t := memOut (w := v.getReg .x30) (fun a => by rw [mt, mv]) (by omega) le_rfl
    refine ⟨t, k + 4, y, L, R₁, p, q + 8, by omega, ?_, hmr, by omega, h.right hv.regs ht.regs (by decide) t7 t28 hm, by rw [mt, if_pos rfl, v30], hm⟩
    have e : (if 0 < L.length + R₁.length then 24 else 42) = if r + 8 < r + 8 * (L.length + (y :: R₁).length) then 24 else 42 := by split_ifs <;> omega
    rw [e]; exact hv.trans ht clS
  rcases hL : L with _ | ⟨x, L₁⟩
  · rcases hR : R with _ | ⟨y, R₁⟩
    · subst hL hR; simp at hne
    · rw [← hL, ← hR]
      rw [if_neg (by subst hL; simp)] at hu
      have a0 := (arr_cons.mp (by rw [hR] at aR; exact aR)).1
      exact goR y R₁ u 3 hR ⟨hu.run, hu.pc, hu.regs.mono (by decide)⟩ (by omega) mu (a30.trans a0) (by rw [hL, hR, mrg_nil_left, mrg_nil_left])
  · have x0 := (arr_cons.mp (by rw [hL] at aL; exact aL)).1
    have hl : L.length = L₁.length + 1 := by rw [hL]; rfl
    rw [if_pos (by omega)] at hu
    rcases hR : R with _ | ⟨y, R₁⟩
    · rw [← hL, ← hR]
      obtain ⟨v, hv, mv⟩ := sS2 hc u hu.pc
      rw [hu.keep .x7, hu.keep .x16, h7, h16, tn (by omega), tn (by omega), if_neg (by rw [hR]; simp)] at hv
      exact goL x L₁ v 4 hL (hu.trans hv _) (by omega) (fun a => (mv a).trans (mu a)) ((hv.keep .x29).trans (a29.trans x0)) (by rw [hL, hR, mrg_nil_right, mrg_nil_right])
    · rw [← hL, ← hR]
      have y0 := (arr_cons.mp (by rw [hR] at aR; exact aR)).1
      have hr : R.length = R₁.length + 1 := by rw [hR]; rfl
      obtain ⟨v, k, hk, hv, mv⟩ := cmpS hc hu.pc (ks.same mu) (nL x (by simp [hL])) (nR y (by simp [hR])) e8 eB ((hu.keep .x7).trans h7) ((hu.keep .x16).trans h16) (by omega) (by omega)
        (a29.trans x0) (a30.trans y0)
      have mv' : ∀ a, v.getMem a = s.getMem a := fun a => (mv a).trans (mu a)
      have hmr := mrg_cons K x y L₁ R₁
      rw [← hL, ← hR] at hmr
      by_cases c : K x ≤ K y
      · rw [if_pos c] at hv hmr
        exact goL x L₁ v (3 + k) hL (hu.trans hv _) (by omega) mv' ((hv.keep .x29).trans (a29.trans x0)) hmr
      · rw [if_neg c] at hv hmr
        exact goR y R₁ v (3 + k) hR (hu.trans hv _) (by omega) mv' ((hv.keep .x30).trans (a30.trans y0)) hmr

/-- **`so_step`.** The merge of the two runs goes to `r`. -/
theorem mergeS (hc : SortBody image b) {eb n : Nat} {K : Nat → Nat} : ∀ (N : Nat) {s : MachineState} {p q r : Nat} {L R : List Nat}, L.length + R.length = N + 1 → s.pc = ad b 24 →
    StI s eb n K L R p q r → ∃ t k, k ≤ 16 * (N + 1) ∧ Stp image b k 42 clS s t ∧ Arr t r (ptr eb (mrg K L R)) ∧ MemEqOutside [(r, r + 8 * (N + 1))] s t := by
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  intro N
  induction N with
  | zero =>
    intro s p q r L R hN hpc h
    obtain ⟨t, k, m, L', R', p', q', hk, ht, hm, hl, -, hw, ho⟩ := stepS hc hpc h (by omega)
    rw [if_neg (by omega)] at ht
    have e := List.eq_nil_of_length_eq_zero (l := mrg K L' R') (by rw [mrg_length]; omega)
    refine ⟨t, k, by omega, ht, ?_, ho⟩
    rw [hm, e]; exact arr_cons.mpr ⟨hw, Arr.nil _ _⟩
  | succ N ih =>
    intro s p q r L R hN hpc h
    obtain ⟨t, k, m, L', R', p', q', hk, ht, hm, hl, hi, hw, ho⟩ := stepS hc hpc h (by omega)
    have rb := h.rb
    rw [if_pos (by omega)] at ht
    obtain ⟨u, k', hk', hu, ha, ho'⟩ := ih (by omega) ht.pc hi
    refine ⟨u, k + k', by omega, ht.trans hu clS, ?_, fun a ha => ?_⟩
    · rw [hm]
      refine arr_cons.mpr ⟨?_, ha⟩
      rw [ho' _ (fun x hx => by rw [List.mem_singleton.mp hx, tn (by omega)]; dsimp only; omega)]; exact hw
    · have h0 := ha _ (List.mem_singleton.mpr rfl)
      dsimp only at h0
      rw [ho' a (fun x hx => by rw [List.mem_singleton.mp hx]; dsimp only; omega), ho a (fun x hx => by rw [List.mem_singleton.mp hx]; dsimp only; omega)]

end ShrincsGolfCandidate.S2769.Machine.S54Kg.Tw

end KgOptSrSortRun

section KgOptSrSortLoop

/-! # Tree search: the passes of the sort in `ms_twins` -/

namespace ShrincsGolfCandidate.S2769.Machine.S54Kg.Tw

open ShrincsGolfCandidate.S2769.Machine.Sr
  (Srt mrg mrg_nil_left mrg_nil_right mrg_cons mrg_perm mrg_length mrg_srt
   Runs runs_one tw tw_mem tw_iff Dup tw_iff_dup dup_iff_count exists_dup_iff
   CODE_sort ad Arr keyAt)

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2769.Machine.S54KgVmSafe ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

set_option maxRecDepth 8000

variable {image : Image} {b : Word}

/-- Two arrays for `m` pointers (one word more must be memory) and `m` entries, apart from each other. -/
structure Geo (a c eb m : Nat) : Prop where
  a8 : a % 8 = 0
  c8 : c % 8 = 0
  e8 : eb % 8 = 0
  ab : a + 8 * m + 8 ≤ 0xf80000
  cb : c + 8 * m + 8 ≤ 0xf80000
  eB : eb + 24 * m ≤ 0xf80000
  ac : a + 8 * m ≤ c ∨ c + 8 * m ≤ a
  ae : a + 8 * m ≤ eb ∨ eb + 24 * m ≤ a
  ce : c + 8 * m ≤ eb ∨ eb + 24 * m ≤ c

theorem Geo.swap {a c eb m : Nat} (h : Geo a c eb m) : Geo c a eb m := ⟨h.c8, h.a8, h.e8, h.cb, h.ab, h.eB, h.ac.symm, h.ce, h.ae⟩

theorem outMono {s t : MachineState} {x y x' y' : Nat} (h : MemEqOutside [(x, y)] s t) (h1 : x' ≤ x) (h2 : y ≤ y') : MemEqOutside [(x', y')] s t := fun a ha =>
  h a fun r hr => by have := ha _ (List.mem_singleton.mpr rfl); rw [List.mem_singleton.mp hr]; dsimp only at this ⊢; omega

/-- `so_run` to `so_step`: the bounds of the two runs. -/
theorem headS (hc : SortBody image b) {s : MachineState} {a c lo w m : Nat} (hpc : s.pc = ad b 11) (r5 : s.getReg .x5 = BitVec.ofNat 64 (8 * lo)) (r14 : s.getReg .x14 = BitVec.ofNat 64 (8 * w))
    (r12 : s.getReg .x12 = BitVec.ofNat 64 (8 * m)) (r10 : s.getReg .x10 = BitVec.ofNat 64 a) (r11 : s.getReg .x11 = BitVec.ofNat 64 c) (hw : w < m) (hlo : lo < m)
    (hm : 32 * m ≤ 4 * MEMORY_BYTES) :
    ∃ t k, k ≤ 13 ∧ Stp image b k 24 [.x5, .x6, .x7, .x13, .x15, .x16, .x28] s t ∧ t.getReg .x5 = BitVec.ofNat 64 (8 * min (lo + 2 * w) m) ∧ t.getReg .x6 = BitVec.ofNat 64 (a + 8 * lo) ∧
      t.getReg .x7 = BitVec.ofNat 64 (a + 8 * min (lo + w) m) ∧ t.getReg .x13 = BitVec.ofNat 64 (c + 8 * min (lo + 2 * w) m) ∧ t.getReg .x15 = BitVec.ofNat 64 (a + 8 * min (lo + w) m) ∧
      t.getReg .x16 = BitVec.ofNat 64 (a + 8 * min (lo + 2 * w) m) ∧ t.getReg .x28 = BitVec.ofNat 64 (c + 8 * lo) ∧ ∀ x, t.getMem x = s.getMem x := by
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  have tl : ∀ x, x < 2 ^ 64 → (BitVec.ofNat 64 x).toNat = x := fun x h => bv_ofNat_toNat_of_lt h
  have p1 : ∃ t k, k ≤ 3 ∧ Stp image b k 14 [.x15] s t ∧ t.getReg .x15 = BitVec.ofNat 64 (8 * min (lo + w) m) ∧ ∀ x, t.getMem x = s.getMem x := by
    obtain ⟨t, h, e, mt⟩ := sR1 hc s hpc
    rw [r5, r14, r12, ad8, tl _ (by omega), tl _ (by omega)] at h
    rw [r5, r14, ad8] at e
    by_cases g : 8 * lo + 8 * w < 8 * m
    · rw [if_pos g] at h
      exact ⟨t, 2, by omega, h, by rw [e]; congr 1; omega, mt⟩
    · rw [if_neg g] at h
      obtain ⟨u, h', e', mu⟩ := sR2 hc t h.pc
      exact ⟨u, 3, le_rfl, h.trans h' _, by rw [e', h.keep .x12, r12]; congr 1; omega, fun x => (mu x).trans (mt x)⟩
  obtain ⟨t, k, hk, ht, t15, mt⟩ := p1
  have p2 : ∃ u k, k ≤ 3 ∧ Stp image b k 17 [.x16] t u ∧ u.getReg .x16 = BitVec.ofNat 64 (8 * min (lo + 2 * w) m) ∧ ∀ x, u.getMem x = t.getMem x := by
    obtain ⟨u, h, e, mu⟩ := sR3 hc t ht.pc
    rw [t15, ht.keep .x14, ht.keep .x12, r14, r12, ad8, tl _ (by omega), tl _ (by omega)] at h
    rw [t15, ht.keep .x14, r14, ad8] at e
    by_cases g : 8 * min (lo + w) m + 8 * w < 8 * m
    · rw [if_pos g] at h
      exact ⟨u, 2, by omega, h, by rw [e]; congr 1; omega, mu⟩
    · rw [if_neg g] at h
      obtain ⟨v, h', e', mv⟩ := sR4 hc u h.pc
      exact ⟨v, 3, le_rfl, h.trans h' _, by rw [e', h.keep .x12, ht.keep .x12, r12]; congr 1; omega, fun x => (mv x).trans (mu x)⟩
  obtain ⟨u, k', hk', hu, u16, mu⟩ := p2
  have j := ht.trans hu [.x15, .x16]
  obtain ⟨v, hv, v5, v6, v7, v13, v15, v16, v28, mv⟩ := sR5 hc u hu.pc
  have u15 := (hu.keep .x15).trans t15
  have u10 := (j.keep .x10).trans r10
  have u11 := (j.keep .x11).trans r11
  have u5 := (j.keep .x5).trans r5
  exact ⟨v, k + k' + 7, by omega, j.trans hv _, by rw [v5, u16], by rw [v6, u10, u5, ad8], by rw [v7, u10, u15, ad8], by rw [v13, u11, u16, ad8], by rw [v15, u10, u15, ad8],
    by rw [v16, u10, u16, ad8], by rw [v28, u11, u5, ad8], fun x => (mv x).trans ((mu x).trans (mt x))⟩

/-- Registers of `so_run`. -/
abbrev clR : List Reg := [.x5, .x6, .x7, .x13, .x15, .x16, .x17, .x28, .x29, .x30, .x31]

/-- **`so_run`.** The runs of length `w` in the rest `l` are merged in pairs. -/
theorem runS (hc : SortBody image b) {a c eb m w : Nat} {K : Nat → Nat} (g : Geo a c eb m) (hw : 0 < w) (hwm : w < m) : ∀ (C : Nat) {s : MachineState} {lo : Nat} {l : List Nat},
    l.length ≤ 2 * w * C → 0 < l.length → lo + l.length = m → s.pc = ad b 11 → s.getReg .x5 = BitVec.ofNat 64 (8 * lo) → s.getReg .x14 = BitVec.ofNat 64 (8 * w) →
    s.getReg .x12 = BitVec.ofNat 64 (8 * m) → s.getReg .x10 = BitVec.ofNat 64 a → s.getReg .x11 = BitVec.ofNat 64 c → Arr s (a + 8 * lo) (ptr eb l) → (∀ x ∈ l, x < m) → Ks s eb m K →
    Runs K w l → ∃ t k l', k ≤ 16 * l.length + 14 * C ∧ Stp image b k 43 clR s t ∧ Arr t (c + 8 * lo) (ptr eb l') ∧ l'.Perm l ∧ Runs K (2 * w) l' ∧
      MemEqOutside [(c + 8 * lo, c + 8 * m)] s t := by
  intro C
  induction C with
  | zero => intro s lo l h1 h2; rw [Nat.mul_zero] at h1; omega
  | succ C ih =>
    intro s lo l h1 h2 h3 hpc r5 r14 r12 r10 r11 hA hl hK hR
    obtain ⟨a8, c8, e8, ab, cb, eB, ac, ae, ce⟩ := g
    have hM : MEMORY_BYTES = 16777216 := rfl
    obtain ⟨s1, k1, hk1, t1, u5, u6, u7, u13, u15, u16, u28, m1⟩ := headS hc hpc r5 r14 r12 r10 r11 hwm (by omega) (by omega)
    generalize hLd : l.take w = L at *
    generalize hRd : (l.drop w).take w = R' at *
    generalize hTd : l.drop (2 * w) = T at *
    have eL : L.length = min w l.length := by rw [← hLd, List.length_take]
    have eR : R'.length = min w (l.length - w) := by rw [← hRd, List.length_take, List.length_drop]
    have eT : T.length = l.length - 2 * w := by rw [← hTd, List.length_drop]
    have e0 : l = L ++ (R' ++ T) := by
      rw [← hLd, ← hRd, ← hTd, show 2 * w = w + w by omega, ← List.drop_drop, List.take_append_drop, List.take_append_drop]
    have hA' := hA
    rw [e0, ptr, List.map_append, List.map_append, arr_append, arr_append] at hA'
    obtain ⟨aL, aR, aT⟩ := hA'
    simp only [List.length_map] at aR aT
    have st : StI s1 eb m K L R' (a + 8 * lo) (a + 8 * lo + 8 * L.length) (c + 8 * lo) :=
      ⟨u6, by rw [u15]; congr 1; omega, by rw [u7]; congr 1; omega, by rw [u16]; congr 1; omega, u28, by rw [u13]; congr 1; omega, aL.same m1, aR.same m1,
        fun x hx => hl x (by rw [e0]; simp [hx]), fun x hx => hl x (by rw [e0]; simp [hx]), hK.same m1, by omega, by omega, by omega, e8, by omega, by omega, by omega, eB,
        by omega, by omega, by omega⟩
    obtain ⟨N, hN⟩ : ∃ N, L.length + R'.length = N + 1 := ⟨L.length + R'.length - 1, by omega⟩
    obtain ⟨s2, k2, hk2, t2, a2, o2⟩ := mergeS hc N hN t1.pc st
    obtain ⟨s3, t3, m3⟩ := sE hc s2 t2.pc
    have j2 := t1.trans t2 clR
    have hM : MEMORY_BYTES = 2 ^ 24 := rfl
    rw [t2.keep .x5, u5, j2.keep .x12, r12, tn (by omega), tn (by omega)] at t3
    have j3 := j2.trans t3 clR
    have o3 : MemEqOutside [(c + 8 * lo, c + 8 * lo + 8 * (N + 1))] s s3 := fun x hx => by rw [m3, o2 x hx, m1]
    have hMs := mrg_srt hR.fst hR.snd
    rw [hLd, hRd] at hMs
    have hMl := mrg_length K L R'
    by_cases c3 : 2 * w < l.length
    · rw [if_pos (by omega)] at t3 j3
      have q : ∀ r ∈ [Reg.x14, .x12, .x10, .x11], s3.getReg r = s.getReg r := fun r hr => j3.regs r (by revert r; decide)
      have hRT := hR.rest
      rw [hTd] at hRT
      have eN : N + 1 = 2 * w := by omega
      obtain ⟨t, k, l', hk, ht, al, pl, rl, ol⟩ := ih (s := s3) (lo := lo + 2 * w) (l := T) (by rw [eT]; rw [Nat.mul_succ] at h1; omega) (by omega) (by omega) t3.pc
        (by rw [t3.keep .x5, t2.keep .x5, u5]; congr 1; omega) (by rw [q _ (by simp), r14]) (by rw [q _ (by simp), r12]) (by rw [q _ (by simp), r10]) (by rw [q _ (by simp), r11])
        (by
          have := aT.out o3 (by simp only [List.length_map]; omega) (by simp only [List.length_map]; omega)
          rwa [show a + 8 * lo + 8 * L.length + 8 * R'.length = a + 8 * (lo + 2 * w) by omega] at this)
        (fun x hx => hl x (by rw [e0]; simp [hx])) (hK.out o3 (leM eB) (by omega)) hRT
      refine ⟨t, k1 + k2 + 1 + k, mrg K L R' ++ l', by omega, j3.trans ht clR, ?_, ?_, Runs.cons hMs rl (Or.inl (by omega)), fun x hx => ?_⟩
      · rw [ptr, List.map_append, arr_append]
        refine ⟨Arr.out (a2.same m3) ol (by simp only [List.length_map]; omega) (by simp only [List.length_map]; omega), ?_⟩
        rw [List.length_map, show c + 8 * lo + 8 * (mrg K L R').length = c + 8 * (lo + 2 * w) by omega]; exact al
      · rw [e0, ← List.append_assoc]; exact (mrg_perm K L R').append pl
      · rw [outMono ol (by omega) le_rfl x hx, outMono o3 le_rfl (by omega) x hx]
    · rw [if_neg (by omega)] at j3
      have T0 : T = [] := List.eq_nil_of_length_eq_zero (by omega)
      refine ⟨s3, k1 + k2 + 1, mrg K L R', by omega, j3, a2.same m3, ?_, ?_, outMono o3 le_rfl (by omega)⟩
      · rw [e0, T0, List.append_nil]; exact mrg_perm K L R'
      · have := Runs.cons (w := 2 * w) (r := []) hMs (fun k => by simp [Srt]) (Or.inr ⟨by omega, rfl⟩)
        rwa [List.append_nil] at this

/-- Registers of `so_pass`. -/
abbrev clP : List Reg := [.x5, .x6, .x7, .x10, .x11, .x13, .x14, .x15, .x16, .x17, .x28, .x29, .x30, .x31]

/-- **`so_pass`.** After at most `p` passes the pointers are sorted, in one of the two arrays. `R` bounds the number of runs. -/
theorem passS (hc : SortBody image b) {eb m : Nat} {K : Nat → Nat} : ∀ (p : Nat) {s : MachineState} {a c w R : Nat} {l : List Nat}, Geo a c eb m → 0 < w → w ≤ 2 * m → m ≤ w * 2 ^ p →
    m ≤ w * R → l.length = m → s.pc = ad b 9 → s.getReg .x14 = BitVec.ofNat 64 (8 * w) → s.getReg .x12 = BitVec.ofNat 64 (8 * m) → s.getReg .x10 = BitVec.ofNat 64 a →
    s.getReg .x11 = BitVec.ofNat 64 c → Arr s a (ptr eb l) → (∀ x ∈ l, x < m) → Ks s eb m K → Runs K w l →
    ∃ t k l' a', k ≤ p * (16 * m + 21) + 14 * R + 1 ∧ Stp image b k 48 clP s t ∧ (a' = a ∨ a' = c) ∧ t.getReg .x10 = BitVec.ofNat 64 a' ∧ Arr t a' (ptr eb l') ∧ l'.Perm l ∧ Srt K l' ∧
      Ks t eb m K ∧ MemEqOutside [(a, a + 8 * m), (c, c + 8 * m)] s t := by
  intro p
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  induction p with
  | zero =>
    intro s a c w R l g hw hw2 hp hR hl hpc r14 r12 r10 r11 hA hn hK hr
    have ab := g.ab
    obtain ⟨t, ht, mt⟩ := sP hc s hpc
    rw [r14, r12, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega), if_neg (by simp at hp; omega)] at ht
    exact ⟨t, 1, l, a, by omega, ⟨ht.run, ht.pc, ht.regs.mono (by decide)⟩, Or.inl rfl, (ht.keep .x10).trans r10, hA.same mt, List.Perm.refl _, hr.srt (by simp at hp; omega), hK.same mt,
      fun x _ => mt x⟩
  | succ p ih =>
    intro s a c w R l g hw hw2 hp hR hl hpc r14 r12 r10 r11 hA hn hK hr
    have ab := g.ab
    have cb := g.cb
    obtain ⟨t, ht, mt⟩ := sP hc s hpc
    rw [r14, r12, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at ht
    by_cases c1 : w < m
    · rw [if_pos (by omega)] at ht
      obtain ⟨u, hu, u5, mu⟩ := sP2 hc t ht.pc
      have j1 := ht.trans hu clP
      have h1 : m ≤ 2 * w * ((R + 1) / 2) := by
        rcases Nat.even_or_odd' R with ⟨z, rfl | rfl⟩
        · rw [show (2 * z + 1) / 2 = z by omega]; nlinarith
        · rw [show (2 * z + 1 + 1) / 2 = z + 1 by omega]; nlinarith
      have q1 : ∀ r ∈ [Reg.x14, .x12, .x10, .x11], u.getReg r = s.getReg r := fun r hr => (hu.regs r (by revert r; decide)).trans (ht.regs r (by simp))
      obtain ⟨v, k, l', hk, hv, av, pv, rv, ov⟩ := runS hc g hw c1 ((R + 1) / 2) (s := u) (lo := 0) (l := l) (by omega) (by omega) (by omega) hu.pc u5 (by rw [q1 _ (by simp), r14])
        (by rw [q1 _ (by simp), r12]) (by rw [q1 _ (by simp), r10]) (by rw [q1 _ (by simp), r11]) ((hA.same mt).same mu) hn ((hK.same mt).same mu) hr
      obtain ⟨y, hy, y10, y11, y14, my⟩ := sW hc v hv.pc
      have q2 : ∀ r ∈ [Reg.x14, .x12, .x10, .x11], v.getReg r = s.getReg r := fun r hr => (hv.regs r (by revert r; decide)).trans (q1 r hr)
      have oy : MemEqOutside [(c, c + 8 * m)] s y := fun x hx => by rw [my, ov x hx, mu, mt]
      obtain ⟨z, k', l2, a', hk', hz, ha', z10, az, pz, sz, kz, oz⟩ := ih (s := y) (a := c) (c := a) (w := 2 * w) (R := (R + 1) / 2) (l := l') g.swap (by omega) (by omega)
        (by rw [Nat.pow_succ] at hp; nlinarith) h1 (by rw [pv.length_eq, hl]) hy.pc
        (by rw [y14, q2 _ (by simp), r14, bv_shl_ofNat_eq _ 1 (by omega) (by omega)]; congr 1; omega)
        (by rw [hy.keep .x12, q2 _ (by simp), r12]) (by rw [y10, q2 _ (by simp), r11]) (by rw [y11, q2 _ (by simp), r10]) (av.same my) (fun x hx => hn x (pv.mem_iff.mp hx))
        (hK.out oy (leM g.eB) g.ce.symm) rv
      refine ⟨z, 1 + 1 + k + 5 + k', l2, a', ?_, ((j1.trans hv clP).trans hy clP).trans hz clP, ha'.symm, z10, az, pz.trans pv, sz, kz, fun x hx => ?_⟩
      · rw [hl] at hk; rw [Nat.succ_mul]; omega
      · rw [oz x (fun r hr => hx r (by simp at hr ⊢; tauto)), oy x (fun r hr => hx r (by simp at hr ⊢; tauto))]
    · rw [if_neg (by omega)] at ht
      exact ⟨t, 1, l, a, by omega, ⟨ht.run, ht.pc, ht.regs.mono (by decide)⟩, Or.inl rfl, (ht.keep .x10).trans r10, hA.same mt, List.Perm.refl _, hr.srt (by omega), hK.same mt,
        fun x _ => mt x⟩

end ShrincsGolfCandidate.S2769.Machine.S54Kg.Tw

end KgOptSrSortLoop

section S54KgSrTwins

/-! # Tree search: `ms_twins` marks the entries whose value occurs twice (`sort_spec`) -/

namespace ShrincsGolfCandidate.S2769.Machine.S54Kg.Tw

open ShrincsGolfCandidate.S2769.Machine.Sr
  (Srt mrg mrg_nil_left mrg_nil_right mrg_cons mrg_perm mrg_length mrg_srt
   Runs runs_one tw tw_mem tw_iff Dup tw_iff_dup dup_iff_count exists_dup_iff
   CODE_sort ad Arr keyAt)

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2769.Machine.S54KgVmSafe ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers ShrincsGolfCandidate.S2795.Machine.Specs

set_option maxRecDepth 8000

variable {image : Image} {b : Word}

/-! ### Marks -/

/-- The twin bit of the last word of an entry. -/
abbrev tbit : Word := 1#64 <<< 48

open Classical in
/-- The only change: the entries `j < m` with `P j` get the twin bit. -/
def Mk (eb m : Nat) (P : Nat → Prop) (s t : MachineState) : Prop :=
  ∀ w : Word, t.getMem w = if ∃ j < m, P j ∧ w = BitVec.ofNat 64 (eb + 24 * j + 16) then s.getMem w ||| tbit else s.getMem w

theorem Mk.refl {eb m : Nat} {P : Nat → Prop} {s t : MachineState} (h : ∀ a, t.getMem a = s.getMem a) (hP : ∀ j, ¬ P j) : Mk eb m P s t := fun w => by
  rw [if_neg (by rintro ⟨j, -, hj, -⟩; exact hP j hj), h]

theorem Mk.trans {eb m : Nat} {P Q O : Nat → Prop} {s t u : MachineState} (h₁ : Mk eb m P s t) (h₂ : Mk eb m Q t u) (hO : ∀ j, O j ↔ P j ∨ Q j) : Mk eb m O s u := fun w => by
  have e : (∃ j < m, O j ∧ w = BitVec.ofNat 64 (eb + 24 * j + 16)) ↔
      (∃ j < m, P j ∧ w = BitVec.ofNat 64 (eb + 24 * j + 16)) ∨ ∃ j < m, Q j ∧ w = BitVec.ofNat 64 (eb + 24 * j + 16) := by
    constructor
    · rintro ⟨j, hj, ho, hw⟩
      rcases (hO j).mp ho with h | h
      · exact Or.inl ⟨j, hj, h, hw⟩
      · exact Or.inr ⟨j, hj, h, hw⟩
    · rintro (⟨j, hj, ho, hw⟩ | ⟨j, hj, ho, hw⟩)
      · exact ⟨j, hj, (hO j).mpr (Or.inl ho), hw⟩
      · exact ⟨j, hj, (hO j).mpr (Or.inr ho), hw⟩
  rw [h₂ w, h₁ w]
  by_cases p : ∃ j < m, P j ∧ w = BitVec.ofNat 64 (eb + 24 * j + 16)
  · by_cases q : ∃ j < m, Q j ∧ w = BitVec.ofNat 64 (eb + 24 * j + 16)
    · rw [if_pos q, if_pos p, if_pos (e.mpr (Or.inl p)), BitVec.or_assoc, BitVec.or_self]
    · rw [if_neg q, if_pos p, if_pos (e.mpr (Or.inl p))]
  · by_cases q : ∃ j < m, Q j ∧ w = BitVec.ofNat 64 (eb + 24 * j + 16)
    · rw [if_pos q, if_neg p, if_pos (e.mpr (Or.inr q))]
    · rw [if_neg q, if_neg p, if_neg (fun h => (e.mp h).elim p q)]

/-- A word that is not the last word of an entry keeps its value. -/
theorem Mk.other {eb m x : Nat} {P : Nat → Prop} {s t : MachineState} (h : Mk eb m P s t) (hb : eb + 24 * m ≤ MEMORY_BYTES) (hx : x ≤ MEMORY_BYTES)
    (hn : ∀ j < m, x ≠ eb + 24 * j + 16) : t.getMem (BitVec.ofNat 64 x) = s.getMem (BitVec.ofNat 64 x) := by
  rw [h, if_neg]
  rintro ⟨j, hj, -, e⟩
  exact ne' hx (by omega) (hn j hj) e

open Classical in
theorem Mk.last {eb m j : Nat} {P : Nat → Prop} {s t : MachineState} (h : Mk eb m P s t) (hb : eb + 24 * m ≤ MEMORY_BYTES) (hj : j < m) :
    t.getMem (BitVec.ofNat 64 (eb + 24 * j + 16)) = s.getMem (BitVec.ofNat 64 (eb + 24 * j + 16)) ||| if P j then tbit else 0#64 := by
  rw [h]
  by_cases p : P j
  · rw [if_pos ⟨j, hj, p, rfl⟩, if_pos p]
  · rw [if_neg, if_neg p, BitVec.or_zero]
    rintro ⟨i, hi, hp, e⟩
    have : i = j := by
      by_contra hne
      exact ne' (by omega) (by omega) (by omega) e
    exact p (this ▸ hp)

theorem Mk.ks {eb m : Nat} {P : Nat → Prop} {K : Nat → Nat} {s t : MachineState} (h : Mk eb m P s t) (hb : eb + 24 * m ≤ MEMORY_BYTES) (hk : Ks s eb m K) : Ks t eb m K := fun j hj => by
  rw [← hk j hj]; unfold keyAt
  rw [h.other hb (by omega) (fun i hi => by omega), h.other hb (by omega) (fun i hi => by omega)]

theorem Mk.arr {eb m a : Nat} {P : Nat → Prop} {l : List Nat} {s t : MachineState} (h : Mk eb m P s t) (hb : eb + 24 * m ≤ MEMORY_BYTES) (ha : a + 8 * l.length ≤ MEMORY_BYTES)
    (hd : a + 8 * l.length ≤ eb ∨ eb + 24 * m ≤ a) (hA : Arr s a l) : Arr t a l := fun i hi => by
  rw [h.other hb (by omega) (fun j hj => by omega)]; exact hA i hi

/-- Registers of `so_twin`. -/
abbrev clT : List Reg := [.x5, .x6, .x10, .x17, .x29, .x30]

open Classical in
/-- **`so_twin`.** Equal neighbours of the rest `x :: l` get the mark. -/
theorem twinS (hc : CodeAt image b CODE_sort) {eb m : Nat} {K : Nat → Nat} (e8 : eb % 8 = 0) (eB : eb + 24 * m ≤ 0xf80000) : ∀ (l : List Nat) {s : MachineState} {x a : Nat},
    s.pc = ad b 53 → s.getReg .x10 = BitVec.ofNat 64 a → s.getReg .x12 = BitVec.ofNat 64 (a + 8 * l.length) → s.getReg .x31 = tbit → a % 8 = 0 → a + 8 * l.length + 8 ≤ 0xf80000 →
    (a + 8 * l.length + 8 ≤ eb ∨ eb + 24 * m ≤ a) → Arr s a (ptr eb (x :: l)) → (∀ j ∈ x :: l, j < m) → (x :: l).Nodup → Ks s eb m K →
    ∃ t k, k ≤ 18 * l.length + 1 ∧ Stp image b k 71 clT s t ∧ t.getReg .x17 = (if ∃ j, tw K (x :: l) j then 1#64 else s.getReg .x17) ∧ Mk eb m (tw K (x :: l)) s t := by
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  intro l
  induction l with
  | nil =>
    intro s x a hpc r10 r12 _ _ ab _ _ _ _ _
    obtain ⟨t, ht, mt⟩ := sT1 hc s hpc
    rw [r10, r12, if_neg (by simp)] at ht
    exact ⟨t, 1, by simp, ⟨ht.run, ht.pc, ht.regs.mono (by decide)⟩, by rw [if_neg (by simp [tw]), ht.keep .x17], Mk.refl mt (fun j => by simp [tw])⟩
  | cons y l ih =>
    intro s x a hpc r10 r12 r31 a8 ab ad hA hn hd hK
    have hl : (y :: l).length = l.length + 1 := rfl
    rw [hl] at r12 ab ad
    obtain ⟨t, ht, mt⟩ := sT1 hc s hpc
    rw [r10, r12, tn (by omega), tn (by omega), if_pos (by omega)] at ht
    obtain ⟨x0, hA1⟩ := arr_cons.mp hA
    obtain ⟨y0, -⟩ := arr_cons.mp hA1
    dsimp only at x0 y0
    have hx : x < m := hn x (by simp)
    have hy : y < m := hn y (by simp)
    have hxy : x ≠ y := fun e => (List.nodup_cons.mp hd).1 (by simp [e])
    have t10 := (ht.keep .x10).trans r10
    obtain ⟨u, hu, u10, u29, u30, mu⟩ := sT2 hc t ht.pc (by rw [t10]; exact ok a8 (by omega)) (by rw [t10, ad8]; exact ok (by omega) (by omega))
      (by rw [t10, mt, x0]; exact ok (by omega) (by omega)) (by rw [t10, ad8, mt, y0]; exact ok (by omega) (by omega))
    rw [t10, ad8, mt (BitVec.ofNat 64 a), x0, mt (BitVec.ofNat 64 (a + 8)), y0, mt, mt] at hu
    rw [t10, ad8] at u10
    rw [t10, mt, x0] at u29
    rw [t10, ad8, mt, y0] at u30
    have mu' : ∀ a, u.getMem a = s.getMem a := fun a => (mu a).trans (mt a)
    have kx := hK x hx
    have ky := hK y hy
    unfold keyAt at kx ky
    have bx := (s.getMem (BitVec.ofNat 64 (eb + 24 * x + 8))).isLt
    have bY := (s.getMem (BitVec.ofNat 64 (eb + 24 * y + 8))).isLt
    -- no mark for this pair: go on
    have goN : ∀ v k, Stp image b k 53 clT s v → k ≤ 10 → K x ≠ K y → v.getReg .x10 = BitVec.ofNat 64 (a + 8) → v.getReg .x17 = s.getReg .x17 → (∀ a, v.getMem a = s.getMem a) →
        ∃ t k, k ≤ 18 * (y :: l).length + 1 ∧ Stp image b k 71 clT s t ∧ t.getReg .x17 = (if ∃ j, tw K (x :: y :: l) j then 1#64 else s.getReg .x17) ∧ Mk eb m (tw K (x :: y :: l)) s t := by
      intro v k hv hk hne v10 v17 mv
      obtain ⟨z, k', hk', hz, z17, mz⟩ := ih (s := v) (x := y) (a := a + 8) hv.pc v10 (by rw [hv.keep .x12, r12]; congr 1; omega) ((hv.keep .x31).trans r31) (by omega) (by omega) (by omega)
        (hA1.same mv) (fun j hj => hn j (List.mem_cons_of_mem _ hj)) (List.nodup_cons.mp hd).2 (hK.same mv)
      have e : ∀ j, tw K (x :: y :: l) j ↔ tw K (y :: l) j := fun j => by simp [tw, hne]
      refine ⟨z, k + k', by omega, hv.trans hz clT, ?_, (Mk.refl (P := fun _ => False) mv (fun _ => id)).trans mz (fun j => by rw [e]; simp)⟩
      rw [z17, v17]; simp only [e]
    have j1 := ht.trans hu clT
    by_cases c1 : s.getMem (BitVec.ofNat 64 (eb + 24 * x)) = s.getMem (BitVec.ofNat 64 (eb + 24 * y))
    · rw [if_pos c1] at hu j1
      obtain ⟨v, hv, mv⟩ := sT3 hc u hu.pc (by rw [u29, ad8]; exact ok (by omega) (by omega)) (by rw [u30, ad8]; exact ok (by omega) (by omega))
      rw [u29, u30, ad8, ad8, mu', mu'] at hv
      have mv' : ∀ a, v.getMem a = s.getMem a := fun a => (mv a).trans (mu' a)
      have j2 := j1.trans hv clT
      have v10 := (hv.keep .x10).trans u10
      have v17 : v.getReg .x17 = s.getReg .x17 := by rw [hv.keep .x17, hu.keep .x17, ht.keep .x17]
      by_cases c2 : s.getMem (BitVec.ofNat 64 (eb + 24 * x + 8)) = s.getMem (BitVec.ofNat 64 (eb + 24 * y + 8))
      · rw [if_pos c2] at hv j2
        have hk : K x = K y := by rw [← kx, ← ky, c1, c2]
        have v29 := (hv.keep .x29).trans u29
        have v30 := (hv.keep .x30).trans u30
        obtain ⟨w, hw, w17, mw⟩ := sT4 hc v hv.pc (by rw [v29, ad8]; exact ok (by omega) (by omega)) (by rw [v30, ad8]; exact ok (by omega) (by omega))
          (by rw [v29, v30, ad8, ad8]; exact ne' (by omega) (by omega) (by omega))
        have j3 := j2.trans hw clT
        have mk1 : Mk eb m (fun j => j = x ∨ j = y) s w := fun q => by
          rw [mw, v29, v30, ad8, ad8, j2.keep .x31, r31, mv', mv', mv']
          by_cases q1 : q = BitVec.ofNat 64 (eb + 24 * y + 16)
          · rw [if_pos q1, if_pos ⟨y, hy, Or.inr rfl, q1⟩, q1]
          · by_cases q2 : q = BitVec.ofNat 64 (eb + 24 * x + 16)
            · rw [if_neg q1, if_pos q2, if_pos ⟨x, hx, Or.inl rfl, q2⟩, q2]
            · rw [if_neg q1, if_neg q2, if_neg]
              rintro ⟨j, -, rfl | rfl, e⟩
              · exact q2 e
              · exact q1 e
        obtain ⟨z, k', hk', hz, z17, mz⟩ := ih (s := w) (x := y) (a := a + 8) hw.pc ((hw.keep .x10).trans v10) (by rw [j3.keep .x12, r12]; congr 1; omega) ((j3.keep .x31).trans r31) (by omega)
          (by omega) (by omega) (mk1.arr (leM eB) (by simp only [List.length_map]; omega) (by simp only [List.length_map]; omega) hA1) (fun j hj => hn j (List.mem_cons_of_mem _ hj)) (List.nodup_cons.mp hd).2 (mk1.ks (leM eB) hK)
        refine ⟨z, 1 + 6 + 3 + 8 + k', by omega, j3.trans hz clT, ?_, mk1.trans mz (fun j => by simp [tw, hk])⟩
        rw [z17, w17, ite_self, if_pos ⟨x, Or.inl ⟨hk, Or.inl rfl⟩⟩]
      · rw [if_neg c2] at j2
        have c2' : (s.getMem (BitVec.ofNat 64 (eb + 24 * x + 8))).toNat ≠ (s.getMem (BitVec.ofNat 64 (eb + 24 * y + 8))).toNat := fun e => c2 (BitVec.eq_of_toNat_eq e)
        have c1' := congrArg BitVec.toNat c1
        exact goN v _ j2 (by omega) (by omega) v10 v17 mv'
    · rw [if_neg c1] at j1
      have c1' : (s.getMem (BitVec.ofNat 64 (eb + 24 * x))).toNat ≠ (s.getMem (BitVec.ofNat 64 (eb + 24 * y))).toNat := fun e => c1 (BitVec.eq_of_toNat_eq e)
      exact goN u _ j1 (by omega) (by omega) u10 (by rw [hu.keep .x17, ht.keep .x17]) mu'

theorem subL : ∀ r ∈ Reg.x12 :: clP, r ∈ leafClob := by decide

/-- **`so_fill`.** -/
theorem fillS (hc : SortBody image b) {a eb m : Nat} (a8 : a % 8 = 0) (ab : a + 8 * m + 8 ≤ 0xf80000) : ∀ (N : Nat) {s : MachineState} {i : Nat}, i + N + 1 = m → s.pc = ad b 4 →
    s.getReg .x5 = BitVec.ofNat 64 (a + 8 * i) → s.getReg .x6 = BitVec.ofNat 64 (a + 8 * m) → s.getReg .x13 = BitVec.ofNat 64 (eb + 24 * i) →
    ∃ t, Stp image b (4 * (N + 1)) 8 [.x5, .x13] s t ∧ Arr t (a + 8 * i) (ptr eb (List.range' i (N + 1))) ∧ MemEqOutside [(a + 8 * i, a + 8 * m)] s t := by
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  intro N
  induction N with
  | zero =>
    intro s i hi hpc r5 r6 r13
    obtain ⟨t, ht, -, -, mt⟩ := sF hc s hpc (by rw [r5]; exact ok (by omega) (by omega))
    rw [r5, r6, ad8, tn (by omega), tn (by omega), if_neg (by omega)] at ht
    rw [r5, r13] at mt
    exact ⟨t, ht, arr_cons.mpr ⟨by rw [mt, if_pos rfl], Arr.nil _ _⟩, memOut mt (by omega) (by omega)⟩
  | succ N ih =>
    intro s i hi hpc r5 r6 r13
    obtain ⟨t, ht, t5, t13, mt⟩ := sF hc s hpc (by rw [r5]; exact ok (by omega) (by omega))
    rw [r5, r6, ad8, tn (by omega), tn (by omega), if_pos (by omega)] at ht
    rw [r5, r13] at mt
    obtain ⟨u, hu, au, ou⟩ := ih (s := t) (i := i + 1) (by omega) ht.pc (by rw [t5, r5, ad8]; congr 1) ((ht.keep .x6).trans r6) (by rw [t13, r13, ad8]; congr 1)
    have j := ht.trans hu [.x5, .x13]
    rw [show 4 + 4 * (N + 1) = 4 * (N + 1 + 1) by omega] at j
    refine ⟨u, j, ?_, fun x hx => ?_⟩
    · rw [List.range'_succ]
      refine arr_cons.mpr ⟨?_, au⟩
      rw [ou _ (fun r hr => by rw [List.mem_singleton.mp hr, tn (by omega)]; dsimp only; omega), mt, if_pos rfl]
    · rw [outMono ou (by omega) le_rfl x hx, memOut mt (v := a + 8 * m) (by omega) (by omega) x hx]

open Classical in
/-- **The sort of `ms_twins`**, from its first instruction after the array addresses are set: `m` entries at `eb`, arrays at `a` and `c`. The entries keep their values; the twin bit
is set exactly where a value occurs twice, and a7 tells if there is such an entry. -/
theorem sort_spec (hc : CodeAt image b CODE_sort) {s : MachineState} {a c eb m : Nat} (g : Geo a c eb m) (hpc : s.pc = b) (r25 : s.getReg .x25 = BitVec.ofNat 64 m)
    (r10 : s.getReg .x10 = BitVec.ofNat 64 a) (r11 : s.getReg .x11 = BitVec.ofNat 64 c) (r13 : s.getReg .x13 = BitVec.ofNat 64 eb) (r17 : s.getReg .x17 = 0#64) :
    ∃ t k, k ≤ Nat.clog 2 m * (16 * m + 21) + 36 * m + 3 ∧ SafeSteps image s k k t ∧
      t.getReg .x17 = (if ∃ j < m, Dup (keyAt s eb) m j then 1#64 else 0#64) ∧
      (∀ j < m, t.getMem (BitVec.ofNat 64 (eb + 24 * j)) = s.getMem (BitVec.ofNat 64 (eb + 24 * j)) ∧
        t.getMem (BitVec.ofNat 64 (eb + 24 * j + 8)) = s.getMem (BitVec.ofNat 64 (eb + 24 * j + 8)) ∧
        t.getMem (BitVec.ofNat 64 (eb + 24 * j + 16)) = s.getMem (BitVec.ofNat 64 (eb + 24 * j + 16)) ||| if Dup (keyAt s eb) m j then tbit else 0#64) ∧
      Ret s t leafClob [(a, a + 8 * m), (c, c + 8 * m), (eb, eb + 24 * m)] := by
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  have ab := g.ab
  have cb := g.cb
  have eB := g.eB
  obtain ⟨s1, h1, e12, m1⟩ := sA hc s (by rw [hpc]; exact (BitVec.add_zero b).symm)
  rw [r25, bv_shl_ofNat_eq _ 3 (by omega) (by omega)] at h1 e12
  -- the return
  have fin : ∀ (t : MachineState) (k : Nat), Stp image b k 71 (.x12 :: clP) s t →
      ∃ u, SafeSteps image s (k + 1) (k + 1) u ∧ (∀ r, u.getReg r = t.getReg r) ∧ (∀ w, u.getMem w = t.getMem w) ∧ u.pc = s.getReg .x1 &&& ~~~1#64 := fun t k h =>
    ⟨_, h.run.trans (SafeSteps.of_ret hc 71 rfl t h.pc), fun r => MachineState.getReg_setPC .., fun w => MachineState.getMem_setPC .., by rw [← h.keep .x1]; rfl⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [if_pos (by simp)] at h1
    obtain ⟨u, su, ru, mu, pu⟩ := fin s1 2 ⟨h1.run, h1.pc, h1.regs.mono (by decide)⟩
    refine ⟨u, 3, by omega, su, by rw [ru, h1.keep .x17, r17, if_neg (by simp)], fun j hj => absurd hj (Nat.not_lt_zero j), pu, fun r hr => ?_, fun w _ => by rw [mu, m1]⟩
    rw [ru]; exact h1.regs r (fun h => hr (subL r (List.mem_cons.mpr (Or.inl (List.mem_singleton.mp h)))))
  have ne0 : ¬ BitVec.ofNat 64 (m * 2 ^ 3) = 0#64 := fun e => by
    have := congrArg BitVec.toNat e
    rw [bv_ofNat_toNat_of_lt (by omega)] at this
    simp at this; omega
  rw [if_neg ne0] at h1
  obtain ⟨s2, h2, e5, e6, m2⟩ := sB (Or.inl hc) s1 h1.pc
  obtain ⟨N, hN⟩ : ∃ N, m = N + 1 := ⟨m - 1, by omega⟩
  obtain ⟨s3, h3, a3, o3⟩ := fillS (Or.inl hc) g.a8 ab N (s := s2) (i := 0) (by omega) h2.pc (by rw [e5, h1.keep .x10, r10]; rfl) (by rw [e6, h1.keep .x10, r10, e12, ad8]; congr 1; omega)
    (by rw [h2.keep .x13, h1.keep .x13, r13]; rfl)
  obtain ⟨s4, h4, e14, m4⟩ := sG (Or.inl hc) s3 h3.pc
  have j4 := ((h1.trans h2 (.x12 :: clP)).trans h3 (.x12 :: clP)).trans h4 (.x12 :: clP)
  have k4 : ∀ r ∈ [Reg.x10, .x11], s4.getReg r = s.getReg r := fun r hr =>
    (h4.regs r (by revert r; decide)).trans ((h3.regs r (by revert r; decide)).trans ((h2.regs r (by revert r; decide)).trans (h1.regs r (by revert r; decide))))
  have f12 : s4.getReg .x12 = BitVec.ofNat 64 (8 * m) := by rw [h4.keep .x12, h3.keep .x12, h2.keep .x12, e12]; congr 1; omega
  have o4 : MemEqOutside [(a, a + 8 * m)] s s4 := fun w hw => by rw [m4, o3 w hw, m2, m1]
  have K0 : Ks s eb m (keyAt s eb) := fun _ _ => rfl
  rw [← hN, ← List.range_eq_range'] at a3
  obtain ⟨s5, k5, l, a', hk5, h5, ha', f10, a5, p5, t5, K5, o5⟩ := passS (Or.inl hc) (Nat.clog 2 m) (s := s4) (w := 1) (R := m) (l := List.range m) g (by omega) (by omega)
    (by rw [Nat.one_mul]; exact Nat.le_pow_clog (by omega) m) (by omega) List.length_range h4.pc e14 f12 (by rw [k4 _ (by simp), r10]) (by rw [k4 _ (by simp), r11]) (a3.same m4)
    (fun x hx => List.mem_range.mp hx) (K0.out o4 (leM eB) g.ae.symm) (runs_one _ _)
  obtain ⟨s6, h6, g12, g17, g31, m6⟩ := sT0 hc s5 h5.pc
  have hl : l.length = m := by rw [p5.length_eq, List.length_range]
  obtain ⟨x, l, rfl⟩ : ∃ x l', l = x :: l' := by
    cases l with
    | nil => simp at hl; omega
    | cons x l => exact ⟨x, l, rfl⟩
  rw [List.length_cons] at hl
  have ga : a' % 8 = 0 ∧ a' + 8 * m + 8 ≤ 0xf80000 ∧ (a' + 8 * m ≤ eb ∨ eb + 24 * m ≤ a') := by
    rcases ha' with rfl | rfl
    · exact ⟨g.a8, ab, g.ae⟩
    · exact ⟨g.c8, cb, g.ce⟩
  obtain ⟨s7, k7, hk7, h7, g7, mk7⟩ := twinS hc g.e8 eB l (s := s6) (x := x) (a := a') h6.pc ((h6.keep .x10).trans f10)
    (by
      rw [g12, f10, h5.keep .x12, f12, ad8]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
      simp only [BitVec.toNat_ofNat]; omega)
    g31 ga.1 (by omega) (by omega) (a5.same m6) (fun j hj => List.mem_range.mp (p5.mem_iff.mp hj)) (p5.nodup_iff.mpr List.nodup_range) (K5.same m6)
  have tw' := tw_iff_dup p5 t5
  have o6 : MemEqOutside [(a, a + 8 * m), (c, c + 8 * m)] s s6 := fun w hw => by
    rw [m6, o5 w hw, o4 w (fun r hr => hw r (by simp at hr ⊢; tauto))]
  have hE : ∀ y, eb ≤ y → y < eb + 24 * m → s6.getMem (BitVec.ofNat 64 y) = s.getMem (BitVec.ofNat 64 y) := fun y h1 h2 => o6 _ (fun r hr => by
    have ae := g.ae
    have ce := g.ce
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rw [tn (by omega)]
    rcases hr with rfl | rfl <;> dsimp only <;> omega)
  have j7 := ((j4.trans h5 (.x12 :: clP)).trans h6 (.x12 :: clP)).trans h7 (.x12 :: clP)
  obtain ⟨u, su, ru, mu, pu⟩ := fin s7 _ j7
  refine ⟨u, _, ?_, su, ?_, fun j hj => ⟨?_, ?_, ?_⟩, pu, fun r hr => ?_, fun w hw => ?_⟩
  · omega
  · rw [ru, g7, g17]; simp only [tw']
  · rw [mu, mk7.other (leM eB) (by omega) (fun i hi => by omega), hE _ (by omega) (by omega)]
  · rw [mu, mk7.other (leM eB) (by omega) (fun i hi => by omega), hE _ (by omega) (by omega)]
  · rw [mu, mk7.last (leM eB) hj, hE _ (by omega) (by omega)]; simp only [tw', hj, true_and]
  · rw [ru]; exact j7.regs r (fun h => hr (subL r h))
  · rw [mu, mk7 w, if_neg, o6 w (fun r hr => hw r (by simp at hr ⊢; tauto))]
    rintro ⟨j, hj, -, rfl⟩
    have := hw (eb, eb + 24 * m) (by simp)
    rw [tn (by omega)] at this; dsimp only at this; omega

end ShrincsGolfCandidate.S2769.Machine.S54Kg.Tw

end S54KgSrTwins

namespace ShrincsGolfCandidate.S2769.Machine.S54Kg

open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base

theorem codeAt_s54Kg_sort :
    CodeAt s54KgImage (S54_PC_ms_twins + 24#64) ShrincsGolfCandidate.S2769.Machine.Sr.CODE_sort := by
  have h := CodeAt.sub codeAt_ms_twins 6 72 (by decide +kernel)
  have heq : (CODE_ms_twins.drop 6).take 72 = ShrincsGolfCandidate.S2769.Machine.Sr.CODE_sort := by
    decide +kernel
  rw [heq] at h
  exact h

end ShrincsGolfCandidate.S2769.Machine.S54Kg
end

/-! ## Formerly module `ShrincsGolfCandidate.Match.Machine.S54KgSrHelpers` -/
section
set_option Elab.async false

/-!
# VM-Safe Search & Hash Helper Proofs for `s54KgImage` (`S54KgSrHelpers.lean`)

Proves `SafeSteps` and `SafeSimRun` contracts for all 14 search/hash/fix helper routines
in `s54KgImage` (`0x1e88..0x22e8`):
- Shared `SafeSteps` micro-lemmas (`s54_call_safe`, `s54_call_t2_safe`, `s54_jmp_safe`,
  `s54_ret_t2_safe`, `s54_ret_t4_safe`, `SafeSteps.of_lwu`, `SafeSteps.of_sw`, subword lemmas)
- `TipStaged128` + `s54_hout_nodem_safe` + `s54_hash_merge_m_safe` + `s54_ms_htip_safe`
- `s54_ms_fix_cap_safe`, `s54_ms_res_safe`, `s54_ms_ub_head_safe`
- `s54_ms_base_safe`, `s54_ms_kids_safe`, `s54_ms_hjoin_safe`, `s54_ms_append_safe`
- `s54_ms_link_safe`, `s54_ms_mark_safe`, `s54_ms_twins_safe`
- `s54_ms_pair_safe`, `s54_ms_next_pair_safe`, `s54_ms_read_safe`
-/

namespace ShrincsGolfCandidate.S2769.Machine.S54Kg

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open ShrincsGolfCandidate.S2769.Scheme.Fold (wireFoldLeaf)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2769.Machine.S54KgVmSafe
open ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2769.Machine (merkleNodeOf_parts inMerkle_merkleNodeOf merkle_hiBit_zero RootInput
  MS_SA MS_SB MS_HN)
open ShrincsGolfCandidate.S2769.Machine.Sr (Tab TabOK AtN AtS Val lw fld EntAt EntsAt hd1 Chain Bkt Bkts
  NodeL WaitAt inB Twin ad Arr keyAt Dup)

set_option maxRecDepth 16000
set_option linter.unusedSimpArgs false

/-! ### 0. Shared `SafeSteps` Micro-Lemmas & Subword Bit Arithmetic -/

theorem s54_call_safe {p tgt : Word} {w : BitVec 32} {off : BitVec 21}
    (hc : CodeAt s54KgImage p [w]) (hd : decodeInstruction w = some (.base (.JAL .x1 off)))
    (ht : p + signExtend21 off = tgt) (s : MachineState) (hpc : s.pc = p) :
    ∃ t, SafeSteps s54KgImage s 1 1 t ∧ t.pc = tgt ∧ t.getReg .x1 = p + 4#64 ∧
      t.getReg .x1 &&& ~~~1#64 = p + 4#64 ∧ RegsPreserved [.x1] s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  have hf : fetch s54KgImage s = some (.base (.JAL .x1 off)) := by
    rw [CodeAt.fetch_at hc 0 w rfl s (hpc.trans (BitVec.add_zero p).symm), hd]
  refine ⟨_, SafeSteps.of_jal_ra hf, by change s.pc + signExtend21 off = tgt; rw [hpc]; exact ht,
    by rw [jal_getReg_x1, hpc], by rw [jal_getReg_x1, hpc]; exact bv_ret_align hc 1,
    fun r hr => jal_getReg_ne s _ _ (by simpa using hr), jal_getMem s _ _⟩

theorem s54_call_t2_safe {p tgt : Word} {w : BitVec 32} {off : BitVec 21}
    (hc : CodeAt s54KgImage p [w]) (hd : decodeInstruction w = some (.base (.JAL .x7 off)))
    (ht : p + signExtend21 off = tgt) (s : MachineState) (hpc : s.pc = p) :
    ∃ t, SafeSteps s54KgImage s 1 1 t ∧ t.pc = tgt ∧ t.getReg .x7 = p + 4#64 ∧
      t.getReg .x7 &&& ~~~1#64 = p + 4#64 ∧ RegsPreserved [.x7] s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  have hf : fetch s54KgImage s = some (.base (.JAL .x7 off)) := by
    rw [CodeAt.fetch_at hc 0 w rfl s (hpc.trans (BitVec.add_zero p).symm), hd]
  have hs : ordinaryStep s (.base (.JAL .x7 off)) =
      some ((s.setReg .x7 (s.pc + 4#64)).setPC (s.pc + signExtend21 off)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr]
  refine ⟨_, SafeSteps.step hf hs trivial (SafeSteps.refl _),
    by change s.pc + signExtend21 off = tgt; rw [hpc]; exact ht,
    by rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hpc],
    by rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hpc]; exact bv_ret_align hc 1,
    fun r hr => by
      rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by intro h; exact hr (by simp [h]))],
    fun a => by rw [MachineState.getMem_setPC, MachineState.getMem_setReg]⟩

theorem s54_jmp_safe {p tgt : Word} {w : BitVec 32} {off : BitVec 21}
    (hc : CodeAt s54KgImage p [w]) (hd : decodeInstruction w = some (.base (.JAL .x0 off)))
    (ht : p + signExtend21 off = tgt) (s : MachineState) (hpc : s.pc = p) :
    ∃ t, SafeSteps s54KgImage s 1 1 t ∧ t.pc = tgt ∧
      (∀ r, t.getReg r = s.getReg r) ∧ (∀ a, t.getMem a = s.getMem a) := by
  have hf : fetch s54KgImage s = some (.base (.JAL .x0 off)) := by
    rw [CodeAt.fetch_at hc 0 w rfl s (hpc.trans (BitVec.add_zero p).symm), hd]
  have hs : ordinaryStep s (.base (.JAL .x0 off)) =
      some ((s.setReg .x0 (s.pc + 4#64)).setPC (s.pc + signExtend21 off)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr]
  refine ⟨_, SafeSteps.step hf hs trivial (SafeSteps.refl _),
    by change s.pc + signExtend21 off = tgt; rw [hpc]; exact ht,
    fun r => by rw [MachineState.getReg_setPC]; simp [MachineState.setReg],
    fun a => by rw [MachineState.getMem_setPC, MachineState.getMem_setReg]⟩

theorem s54_ret_reg_safe {base : Word} {code : List (BitVec 32)} {rs : Reg} {w : BitVec 32}
    (hc : CodeAt s54KgImage base code) (i : Nat) (hw : code[i]? = some w)
    (hd : decodeInstruction w = some (.base (.JALR .x0 rs 0#12)))
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * i)) :
    SafeSteps s54KgImage s 1 1 (s.setPC (s.getReg rs &&& ~~~1#64)) := by
  have hf : fetch s54KgImage s = some (.base (.JALR .x0 rs 0#12)) := by
    rw [CodeAt.fetch_at hc i w hw s hpc, hd]
  have hs : ordinaryStep s (.base (.JALR .x0 rs 0#12)) =
      some (s.setPC (s.getReg rs &&& ~~~1#64)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, MachineState.setReg,
      show signExtend12 0#12 = 0#64 from rfl]
  exact SafeSteps.step hf hs trivial (SafeSteps.refl _)

theorem s54_ret_t2_safe {base : Word} {code : List (BitVec 32)}
    (hc : CodeAt s54KgImage base code) (i : Nat) (hw : code[i]? = some 0x00038067#32)
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * i)) :
    SafeSteps s54KgImage s 1 1 (s.setPC (s.getReg .x7 &&& ~~~1#64)) :=
  s54_ret_reg_safe hc i hw rfl s hpc

theorem s54_ret_t4_safe {base : Word} {code : List (BitVec 32)}
    (hc : CodeAt s54KgImage base code) (i : Nat) (hw : code[i]? = some 0x000e8067#32)
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * i)) :
    SafeSteps s54KgImage s 1 1 (s.setPC (s.getReg .x29 &&& ~~~1#64)) :=
  s54_ret_reg_safe hc i hw rfl s hpc

theorem SafeSteps.of_lwu {image : Image} {s : MachineState} {rd rs1 : Reg} {off : BitVec 12}
    (hf : fetch image s = some (.base (.LWU rd rs1 off)))
    (hv : safeAccessValid (s.getReg rs1 + signExtend12 off) 4 = true) :
    SafeSteps image s 1 1
      ((s.setReg rd ((s.getWord32 (s.getReg rs1 + signExtend12 off)).zeroExtend 64)).setPC (s.pc + 4#64)) := by
  have hs : ordinaryStep s (.base (.LWU rd rs1 off)) =
      some ((s.setReg rd ((s.getWord32 (s.getReg rs1 + signExtend12 off)).zeroExtend 64)).setPC (s.pc + 4#64)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, safeAccessValid_accessValid hv, execInstrBr]
  exact SafeSteps.step hf hs (by simpa [SafeInstr, memAccess] using safeAccessValid_safeWord hv) (SafeSteps.refl _)

theorem SafeSteps.of_sw {image : Image} {s : MachineState} {rs1 rs2 : Reg} {off : BitVec 12}
    (hf : fetch image s = some (.base (.SW rs1 rs2 off)))
    (hv : safeAccessValid (s.getReg rs1 + signExtend12 off) 4 = true) :
    SafeSteps image s 1 1
      ((s.setWord32 (s.getReg rs1 + signExtend12 off) ((s.getReg rs2).truncate 32)).setPC (s.pc + 4#64)) := by
  have hs : ordinaryStep s (.base (.SW rs1 rs2 off)) =
      some ((s.setWord32 (s.getReg rs1 + signExtend12 off) ((s.getReg rs2).truncate 32)).setPC (s.pc + 4#64)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, safeAccessValid_accessValid hv, execInstrBr]
  exact SafeSteps.step hf hs (by simpa [SafeInstr, memAccess] using safeAccessValid_safeWord hv) (SafeSteps.refl _)

theorem ok_lo {a : Nat} (h8 : a % 8 = 0) (hhi : a + 8 ≤ VM_LO) :
    safeAccessValid (BitVec.ofNat 64 a) 8 = true := by
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  have hV : VM_LO = 0xf80000 := rfl
  exact safeAccessValid_of_align8 h8 (by omega) (Or.inl (by omega))

theorem ok_hi {a : Nat} (h8 : a % 8 = 0) (hlo : VM_HI ≤ a) (hhi : a + 8 ≤ MEMORY_BYTES) :
    safeAccessValid (BitVec.ofNat 64 a) 8 = true :=
  safeAccessValid_of_align8 h8 hhi (Or.inr hlo)

theorem ok_sub_lo {a w : Nat} (hw : a % w = 0) (hhi : a + w ≤ VM_LO) (hwpos : 0 < w := by decide) :
    safeAccessValid (BitVec.ofNat 64 a) w = true := by
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  have hV : VM_LO = 0xf80000 := rfl
  apply safeAccessValid_of_nat
  · rw [bv_ofNat_toNat_of_lt (by omega)]; omega
  · rw [bv_ofNat_toNat_of_lt (by omega)]; exact hw
  · left; rw [bv_ofNat_toNat_of_lt (by omega)]; omega

theorem extractHalfword_zeroExtend_toNat (w : Word) (pos : Nat) :
    ((extractHalfword w pos).zeroExtend 64).toNat = w.toNat / 2 ^ (pos * 16) % 2 ^ 16 := by
  simp only [extractHalfword, BitVec.zeroExtend, BitVec.truncate, BitVec.toNat_setWidth,
    BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have h1 : w.toNat / 2 ^ (pos * 16) % 2 ^ 16 < 2 ^ 16 := Nat.mod_lt _ (by decide)
  exact Nat.mod_eq_of_lt (by omega)

theorem extractWord32_zeroExtend_toNat (w : Word) (pos : Nat) :
    ((extractWord32 w pos).zeroExtend 64).toNat = w.toNat / 2 ^ (pos * 32) % 2 ^ 32 := by
  simp only [extractWord32, BitVec.zeroExtend, BitVec.truncate, BitVec.toNat_setWidth,
    BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have h1 : w.toNat / 2 ^ (pos * 32) % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  exact Nat.mod_eq_of_lt (by omega)

theorem replaceWord32_0_toNat (w : Word) (v : BitVec 32) :
    (replaceWord32 w 0 v).toNat = v.toNat + (w.toNat / 2 ^ 32) * 2 ^ 32 := by
  have hlt_v : v.toNat < 2 ^ 32 := v.isLt
  have hlt_w : w.toNat < 2 ^ 64 := w.isLt
  have hmask : ∀ k < 64, (0xFFFFFFFF#64 : Word).getLsbD k = decide (k < 32) := by
    intro k hk
    rw [BitVec.getLsbD_ofNat, decide_eq_true hk, Bool.true_and,
      show (4294967295 : Nat) = 2 ^ 32 - 1 from rfl, Nat.testBit_two_pow_sub_one]
  have heq : replaceWord32 w 0 v = BitVec.ofNat 64 (v.toNat + (w.toNat / 2 ^ 32) * 2 ^ 32) := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hsum : v.toNat + w.toNat / 2 ^ 32 * 2 ^ 32 < 2 ^ 64 := by omega
    simp only [replaceWord32, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
      BitVec.getLsbD_shiftLeft, Nat.zero_mul, Nat.sub_zero, Nat.not_lt_zero, not_false_eq_true,
      decide_true, Bool.true_and, BitVec.zeroExtend, BitVec.getLsbD_setWidth, hi,
      hmask i hi, BitVec.getLsbD_ofNat, Nat.mod_eq_of_lt hsum]
    by_cases h32 : i < 32
    · have hb : (v.toNat + w.toNat / 2 ^ 32 * 2 ^ 32).testBit i = v.toNat.testBit i := by
        rw [← nat_lor_eq_add_of_shift hlt_v, Nat.testBit_or,
          Nat.testBit_shiftLeft, decide_eq_false (by omega), Bool.false_and, Bool.or_false]
      rw [hb, BitVec.testBit_toNat]
      simp [h32]
    · have hv0 : v.getLsbD i = false := by
        rw [← BitVec.testBit_toNat]
        exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt_v (Nat.pow_le_pow_right (by decide) (by omega)))
      have hb : (v.toNat + w.toNat / 2 ^ 32 * 2 ^ 32).testBit i = w.toNat.testBit i := by
        rw [← nat_lor_eq_add_of_shift hlt_v, Nat.testBit_or,
          Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt_v (Nat.pow_le_pow_right (by decide) (by omega))),
          Bool.false_or, Nat.testBit_shiftLeft, decide_eq_true (by omega), Bool.true_and,
          Nat.testBit_div_two_pow, Nat.sub_add_cancel (by omega)]
      rw [hb, BitVec.testBit_toNat]
      simp [h32, hv0]
  rw [heq, bv_ofNat_toNat_of_lt (by omega)]

theorem replaceWord32_1_toNat (w : Word) (v : BitVec 32) :
    (replaceWord32 w 1 v).toNat = w.toNat % 2 ^ 32 + v.toNat * 2 ^ 32 := by
  have hlt_v : v.toNat < 2 ^ 32 := v.isLt
  have hlt_w : w.toNat < 2 ^ 64 := w.isLt
  have hlt_m : w.toNat % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have hmask : ∀ k < 64, (0xFFFFFFFF#64 : Word).getLsbD k = decide (k < 32) := by
    intro k hk
    rw [BitVec.getLsbD_ofNat, decide_eq_true hk, Bool.true_and,
      show (4294967295 : Nat) = 2 ^ 32 - 1 from rfl, Nat.testBit_two_pow_sub_one]
  have heq : replaceWord32 w 1 v = BitVec.ofNat 64 (w.toNat % 2 ^ 32 + v.toNat * 2 ^ 32) := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hsum : w.toNat % 2 ^ 32 + v.toNat * 2 ^ 32 < 2 ^ 64 := by omega
    by_cases h32 : i < 32
    · simp only [replaceWord32, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
        BitVec.getLsbD_shiftLeft, Nat.one_mul, BitVec.zeroExtend, BitVec.getLsbD_setWidth, hi,
        BitVec.getLsbD_ofNat, Nat.mod_eq_of_lt hsum]
      have hb : (w.toNat % 2 ^ 32 + v.toNat * 2 ^ 32).testBit i = w.toNat.testBit i := by
        rw [← nat_lor_eq_add_of_shift hlt_m, Nat.testBit_or,
          Nat.testBit_shiftLeft, decide_eq_false (by omega), Bool.false_and, Bool.or_false,
          Nat.testBit_mod_two_pow, decide_eq_true h32, Bool.true_and]
      rw [hb, BitVec.testBit_toNat]
      simp [show ¬ 32 ≤ i by omega, h32]
    · simp only [replaceWord32, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
        BitVec.getLsbD_shiftLeft, Nat.one_mul, BitVec.zeroExtend, BitVec.getLsbD_setWidth, hi,
        hmask (i - 32) (by omega), BitVec.getLsbD_ofNat, Nat.mod_eq_of_lt hsum]
      have hb : (w.toNat % 2 ^ 32 + v.toNat * 2 ^ 32).testBit i = v.toNat.testBit (i - 32) := by
        rw [← nat_lor_eq_add_of_shift hlt_m, Nat.testBit_or,
          Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt_m (Nat.pow_le_pow_right (by decide) (by omega))),
          Bool.false_or, Nat.testBit_shiftLeft, decide_eq_true (by omega), Bool.true_and]
      rw [hb, BitVec.testBit_toNat]
      simp [h32, show 32 ≤ i by omega, show i - 32 < 64 by omega, show i - 32 < 32 by omega]
  rw [heq, bv_ofNat_toNat_of_lt (by omega)]

theorem replaceWord32_0_ofNat {a b v : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) (hv : v < 2 ^ 32) :
    replaceWord32 (BitVec.ofNat 64 (a + b * 2 ^ 32)) 0 ((BitVec.ofNat 64 v).truncate 32) =
      BitVec.ofNat 64 (v + b * 2 ^ 32) := by
  apply BitVec.eq_of_toNat_eq
  rw [replaceWord32_0_toNat, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega),
    BitVec.truncate, BitVec.toNat_setWidth, bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt hv]
  omega

theorem replaceWord32_1_ofNat {a b v : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) (hv : v < 2 ^ 32) :
    replaceWord32 (BitVec.ofNat 64 (a + b * 2 ^ 32)) 1 ((BitVec.ofNat 64 v).truncate 32) =
      BitVec.ofNat 64 (a + v * 2 ^ 32) := by
  apply BitVec.eq_of_toNat_eq
  rw [replaceWord32_1_toNat, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega),
    BitVec.truncate, BitVec.toNat_setWidth, bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt hv]
  omega

theorem extractWord32_0_ofNat {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    (extractWord32 (BitVec.ofNat 64 (a + b * 2 ^ 32)) 0).zeroExtend 64 = BitVec.ofNat 64 a := by
  apply BitVec.eq_of_toNat_eq
  rw [extractWord32_zeroExtend_toNat, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
  omega

theorem extractWord32_1_ofNat {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    (extractWord32 (BitVec.ofNat 64 (a + b * 2 ^ 32)) 1).zeroExtend 64 = BitVec.ofNat 64 b := by
  apply BitVec.eq_of_toNat_eq
  rw [extractWord32_zeroExtend_toNat, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
  omega

theorem ofNat_64_sub {a b : Nat} (h1 : b ≤ a) (h2 : a < 2 ^ 64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, bv_ofNat_toNat_of_lt h2, bv_ofNat_toNat_of_lt (by omega),
    bv_ofNat_toNat_of_lt (by omega)]
  omega

theorem bv_shl_ofNat_64 {a k : Nat} (hk : k < 64) (h : a * 2 ^ k < 2 ^ 64) :
    (BitVec.ofNat 64 a <<< k : Word) = BitVec.ofNat 64 (a * 2 ^ k) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, bv_ofNat_toNat_of_lt (by
    have : 1 ≤ 2 ^ k := Nat.one_le_two_pow; nlinarith), bv_ofNat_toNat_of_lt h,
    Nat.shiftLeft_eq, Nat.mod_eq_of_lt h]

theorem packHdr0_wotsLeaf_or_nonce (lf n hiMask : Nat) (hlf : lf < 4096) (hn : n < 128) (hhi : hiMask < 2 ^ 24) :
    packHdr0 TAG_CIRCUIT KIND_WOTS_LEAF 3 lf 0 0 hiMask ||| (BitVec.ofNat 64 n <<< 33) =
      packHdr0 TAG_CIRCUIT KIND_WOTS_LEAF 3 lf 0 n hiMask := by
  change packHdr0 0 KIND_WOTS_LEAF 3 lf 0 0 hiMask ||| (BitVec.ofNat 64 n <<< 33) =
    packHdr0 0 KIND_WOTS_LEAF 3 lf 0 n hiMask
  rw [← packHdr0_or_hiMask KIND_WOTS_LEAF 3 lf 0 0 hiMask hhi,
    BitVec.or_assoc, BitVec.or_comm (BitVec.ofNat 64 hiMask <<< 40), ← BitVec.or_assoc,
    packHdr0_or_step KIND_WOTS_LEAF 3 lf 0 n hn,
    packHdr0_or_hiMask KIND_WOTS_LEAF 3 lf 0 n hiMask hhi]

/-! ### 1. Pre-Headered 128-Byte Tip Staging (`TipStaged128`) -/

/-- Pre-headered 128-byte tip staging for all `412` layer-3 leaves at `[0x70000, 0x7ce00)`. -/
def TipStaged128 (s : MachineState) (nds : List (List Node)) : Prop :=
  ∀ lf < 412,
    let xs := nds.getD lf []
    xs.length = 3 ∧
    s.getMem (BitVec.ofNat 64 (0x70000 + 128 * lf + 8)) = 0#64 ∧
    (∀ j < 3,
      s.getMem (BitVec.ofNat 64 (0x70000 + 128 * lf + 16 + 16 * j)) = nodeLo0 (xs.getD j 0) ∧
      s.getMem (BitVec.ofNat 64 (0x70000 + 128 * lf + 24 + 16 * j)) = nodeLo1 (xs.getD j 0)) ∧
    s.getMem (BitVec.ofNat 64 (0x70000 + 128 * lf + 64)) =
      packHdr0 TAG_CIRCUIT KIND_WOTS_LEAF 3 lf 0 0 (hiMaskOf xs)

theorem TipStaged128.frame {s t : MachineState} {nds : List (List Node)}
    (h : TipStaged128 s nds)
    (keep : ∀ a : Nat, 0x70000 ≤ a → a < 0x7ce00 → a % 128 ≠ 0 →
      t.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a)) :
    TipStaged128 t nds := by
  intro lf hlf
  obtain ⟨hlen, h8, hnds, h64⟩ := h lf hlf
  refine ⟨hlen, (keep _ (by omega) (by omega) (by omega)).trans h8, fun j hj => ?_,
    (keep _ (by omega) (by omega) (by omega)).trans h64⟩
  obtain ⟨h0, h1⟩ := hnds j hj
  exact ⟨(keep _ (by omega) (by omega) (by omega)).trans h0,
    (keep _ (by omega) (by omega) (by omega)).trans h1⟩

/-! ### 2. `CODE_hout_nodem` (11w @ `S54_PC_hout_nodem`) -/

shrincs_block s54HnmSym := symRun {} (CODE_hout_nodem.take 10) S54_PC_hout_nodem 16

theorem s54_hout_nodem_safe (s : MachineState) (hpc : s.pc = S54_PC_hout_nodem)
    (ans : BitVec 256) (ha2 : s.getReg .x12 = ADDR_HOUT)
    (hm0 : s.getMem ADDR_HOUT = ans.extractLsb' 0 64)
    (hm8 : s.getMem (ADDR_HOUT + 8#64) = ans.extractLsb' 64 64)
    (hm16 : s.getMem (ADDR_HOUT + 16#64) = ans.extractLsb' 128 64) :
    ∃ t : MachineState,
      SafeSteps s54KgImage s 11 14 t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10 = nodeLo0 (merkleNodeOf ans) ∧
      t.getReg .x11 = nodeLo1 (merkleNodeOf ans) ∧
      t.getReg .x12 = 0#64 ∧
      RegsPreserved [.x6, .x7, .x10, .x11, .x12] s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have hst := symRun_safe_sound s54HnmSym
    (by have h := CodeAt.sub codeAt_hout_nodem 0 10 (by decide +kernel)
        rwa [BitVec.add_zero] at h)
    s hpc (by
      simp only [Result.obligsSafe, s54HnmSym.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, ha2]
      decide)
  set u := s54HnmSym.res.toState s with hu
  have hupc : u.pc = S54_PC_hout_nodem + BitVec.ofNat 64 (4 * 10) := rfl
  have hret := SafeSteps.of_ret codeAt_hout_nodem 10 rfl u hupc
  have hregs : RegsPreserved [.x6, .x7, .x10, .x11, .x12] s u := SymState.regsPreserved rfl s _
  obtain ⟨hp0, hp1, _⟩ := merkleNodeOf_parts ans
  refine ⟨_, (hst.trans hret).of_eq rfl rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change u.getReg .x1 &&& ~~~1#64 = _; rw [hregs .x1 (by decide)]
  · simp only [MachineState.getReg_setPC, hu, Result.toState, SymState.toState_getReg,
      s54HnmSym.res, RegFile.get, E.eval, ha2, hm0, hp0]
  · simp only [MachineState.getReg_setPC, hu, Result.toState, SymState.toState_getReg,
      s54HnmSym.res, RegFile.get, E.eval, BinOp.eval, ha2]
    change (((s.getMem (ADDR_HOUT + 8#64) <<< 8) >>> 8) |||
      ((rv64_remu (s.getMem (ADDR_HOUT + 16#64)) 135#64) <<< 56)) = _
    rw [hm8, hm16]; exact hp1.symm
  · rfl
  · intro r hr; rw [MachineState.getReg_setPC]; exact hregs r hr
  · intro a; rw [MachineState.getMem_setPC]; exact SymState.memEq_of_nil rfl s _ a

/-! ### 3. `CODE_hash_merge_m` (11w @ `S54_PC_hash_merge_m`, `gp = 0x1000`, `8/48/56(gp) = 0`) -/

shrincs_block s54HmmSym := symRun { noAlias := true } (CODE_hash_merge_m.take 9) S54_PC_hash_merge_m 12

theorem s54_hash_merge_m_safe (s : MachineState) (hpc : s.pc = S54_PC_hash_merge_m)
    (kind layer idx1 idx2 step : Nat) (l r : Node)
    (hgp : s.getReg .x3 = 0x1000#64)
    (hz8 : s.getMem 0x1008#64 = 0#64)
    (hz48 : s.getMem 0x1030#64 = 0#64)
    (hz56 : s.getMem 0x1038#64 = 0#64)
    (hlhi : nodeHiBit l = 0) (hrhi : nodeHiBit r = 0)
    (ha0 : s.getReg .x10 = packHdr0 0 kind layer idx1 idx2 step 0)
    (ha2 : s.getReg .x12 = nodeLo0 l) (ha3 : s.getReg .x13 = nodeLo1 l)
    (ha5 : s.getReg .x15 = nodeLo0 r) (ha6 : s.getReg .x16 = nodeLo1 r) :
    let q := wireCircuit 1 le_rfl kind layer 0 idx1 idx2 step [l, r]
    SafeSimRun s54KgImage s (hQuery q) 11 (fun t ans c =>
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x5 = 0#64 ∧ t.getReg .x10 = 0x1000#64 ∧
      t.getReg .x11 = 64#64 ∧ t.getReg .x12 = ADDR_HOUT ∧
      HoutAt t ans ∧ RootInput t (l, r) ∧
      t.getMem 0x1000#64 = packHdr0 0 kind layer idx1 idx2 step 0 ∧
      t.getMem 0x1008#64 = 0#64 ∧ t.getMem 0x1030#64 = 0#64 ∧ t.getMem 0x1038#64 = 0#64 ∧
      RegsPreserved [.x5, .x10, .x11, .x12] s t ∧
      MemEqOutside [(0x1000, 0x1008), (0x1010, 0x1030), (0x1040, 0x1060)] s t ∧
      c = ⟨11, 10 + ORACLE_QUERY_RISCV_CYCLES, 1, 1⟩) := by
  have hst := symRun_safe_sound s54HmmSym
    (by have h := CodeAt.sub codeAt_hash_merge_m 0 9 (by decide +kernel)
        rwa [BitVec.add_zero] at h)
    s hpc (by
      simp only [Result.obligsSafe, s54HmmSym.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, hgp]
      decide)
  set u := s54HmmSym.res.toState s with hu
  have hupc : u.pc = S54_PC_hash_merge_m + BitVec.ofNat 64 (4 * 9) := rfl
  have hf : fetch s54KgImage u = some (.base .ECALL) :=
    (CodeAt.fetch_at codeAt_hash_merge_m 9 0x00000073#32 rfl u hupc).trans decode_ecall
  have hu5 : u.getReg .x5 = 0#64 := rfl
  have hu10 : u.getReg .x10 = 0x1000#64 := by
    simp only [hu, Result.toState, SymState.toState_getReg, s54HmmSym.res, RegFile.get, E.eval, hgp]
  have hu11 : u.getReg .x11 = 64#64 := rfl
  have hu12 : u.getReg .x12 = ADDR_HOUT := by
    simp only [hu, Result.toState, SymState.toState_getReg, s54HmmSym.res, RegFile.get, E.eval, hgp]; decide
  have hva : hashArgumentsValid u = true :=
    hashArgumentsValid_of u 0x1000#64 ADDR_HOUT 1 hu10 hu11 hu12 le_rfl (by decide) (by decide) (by decide) (by decide)
  have hsh : SafeHash u := ⟨Or.inl (by rw [hu10, hu11]; decide), Or.inl (by rw [hu12]; decide)⟩
  have hhi0 : hiMaskOf [l, r] = 0 := by rw [hiMaskOf_pair, hlhi, hrhi]
  have hbuf : ∀ w < 8, u.getMem (0x1000#64 + BitVec.ofNat 64 (8 * w)) =
      if w = 0 then packHdr0 TAG_CIRCUIT kind layer idx1 idx2 step (hiMaskOf [l, r])
      else if w = 1 then 0#64
      else nodesPayloadWord [l, r] (w - 2) := by
    intro w hw
    interval_cases w <;>
      simp only [hu, Result.toState, SymState.toState_getMem, s54HmmSym.res, memEval, Addr.eval, E.eval,
        hgp, hhi0, TAG_CIRCUIT, nodesPayloadWord] <;>
      first | exact ha0 | exact hz8 | exact ha2 | exact ha3 | exact ha5 | exact ha6 | exact hz48 | exact hz56
  have hq : hashInput u = wireCircuit 1 le_rfl kind layer 0 idx1 idx2 step [l, r] := by
    unfold wireCircuit
    apply hashInput_eq_mkQuery u 0x1000#64 1 le_rfl _ hu10 hu11 (by decide) (by decide)
    intro w hw
    simpa [Nat.mul_comm] using hbuf w hw
  have hmout : MemEqOutside [(0x1000, 0x1008), (0x1010, 0x1030)] s u := by
    intro a ha
    have ha0' := ha (0x1000, 0x1008) (by simp)
    have ha1' := ha (0x1010, 0x1030) (by simp)
    dsimp only at ha0' ha1'
    rw [hu, Result.toState, SymState.toState_getMem, memEval_eq_of_ne]
    intro kv hkv
    simp only [s54HmmSym.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl | rfl <;>
      (simp only [Addr.eval, E.eval, hgp]; rintro rfl; simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at ha0' ha1' ⊢; omega)
  have hregs : RegsPreserved [.x5, .x10, .x11, .x12] s u := SymState.regsPreserved rfl s _
  have hstep : SafeSimRun s54KgImage u (hQuery (wireCircuit 1 le_rfl kind layer 0 idx1 idx2 step [l, r])) 2
      (fun t ans c =>
        t.pc = s.getReg .x1 &&& ~~~1#64 ∧
        t.getReg .x5 = 0#64 ∧ t.getReg .x10 = 0x1000#64 ∧
        t.getReg .x11 = 64#64 ∧ t.getReg .x12 = ADDR_HOUT ∧
        HoutAt t ans ∧ RootInput t (l, r) ∧
        t.getMem 0x1000#64 = packHdr0 0 kind layer idx1 idx2 step 0 ∧
        t.getMem 0x1008#64 = 0#64 ∧ t.getMem 0x1030#64 = 0#64 ∧ t.getMem 0x1038#64 = 0#64 ∧
        RegsPreserved [.x5, .x10, .x11, .x12] s t ∧
        MemEqOutside [(0x1000, 0x1008), (0x1010, 0x1030), (0x1040, 0x1060)] s t ∧
        c = ⟨2, 1 + ORACLE_QUERY_RISCV_CYCLES, 1, 1⟩) := by
    refine SafeSimRun.then_steps_var (M := 1) (SafeSimRun.of_hash hf hu5 hva hsh hq) ?_
    rintro v ans c1 ⟨rfl, rfl⟩ _
    have hvpc : (writeHash u ans).pc = S54_PC_hash_merge_m + BitVec.ofNat 64 (4 * 10) := by
      change u.pc + 4#64 = _; rw [hupc]; decide
    have hret := SafeSteps.of_ret codeAt_hash_merge_m 10 rfl (writeHash u ans) hvpc
    have hw := writeHash_getMem_words u ans; rw [hu12] at hw
    refine ⟨1, 1, _, le_rfl, hret, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · change (writeHash u ans).getReg .x1 &&& ~~~1#64 = _
      rw [writeHash_getReg, hregs .x1 (by decide)]
    · rw [MachineState.getReg_setPC, writeHash_getReg, hu5]
    · rw [MachineState.getReg_setPC, writeHash_getReg, hu10]
    · rw [MachineState.getReg_setPC, writeHash_getReg, hu11]
    · rw [MachineState.getReg_setPC, writeHash_getReg, hu12]
    · intro i hi
      rw [MachineState.getMem_setPC]
      interval_cases i
      · exact hw.1
      · exact hw.2.1
      · exact hw.2.2.1
      · exact hw.2.2.2
    · refine ⟨?_, ?_, ?_, ?_⟩
      · rw [MachineState.getMem_setPC, writeHash_getMem_ne u ans _ (by rw [hu12]; decide) (by rw [hu12]; decide) (by rw [hu12]; decide) (by rw [hu12]; decide)]
        simpa [hhi0, nodesPayloadWord] using hbuf 2 (by decide)
      · rw [MachineState.getMem_setPC, writeHash_getMem_ne u ans _ (by rw [hu12]; decide) (by rw [hu12]; decide) (by rw [hu12]; decide) (by rw [hu12]; decide)]
        simpa [hhi0, nodesPayloadWord] using hbuf 3 (by decide)
      · rw [MachineState.getMem_setPC, writeHash_getMem_ne u ans _ (by rw [hu12]; decide) (by rw [hu12]; decide) (by rw [hu12]; decide) (by rw [hu12]; decide)]
        simpa [hhi0, nodesPayloadWord] using hbuf 4 (by decide)
      · rw [MachineState.getMem_setPC, writeHash_getMem_ne u ans _ (by rw [hu12]; decide) (by rw [hu12]; decide) (by rw [hu12]; decide) (by rw [hu12]; decide)]
        simpa [hhi0, nodesPayloadWord] using hbuf 5 (by decide)
    · rw [MachineState.getMem_setPC, writeHash_getMem_ne u ans _ (by rw [hu12]; decide) (by rw [hu12]; decide) (by rw [hu12]; decide) (by rw [hu12]; decide)]
      simpa [hhi0] using hbuf 0 (by decide)
    · rw [MachineState.getMem_setPC, writeHash_getMem_ne u ans _ (by rw [hu12]; decide) (by rw [hu12]; decide) (by rw [hu12]; decide) (by rw [hu12]; decide)]
      exact (hmout _ (by intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> decide)).trans hz8
    · rw [MachineState.getMem_setPC, writeHash_getMem_ne u ans _ (by rw [hu12]; decide) (by rw [hu12]; decide) (by rw [hu12]; decide) (by rw [hu12]; decide)]
      exact (hmout _ (by intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> decide)).trans hz48
    · rw [MachineState.getMem_setPC, writeHash_getMem_ne u ans _ (by rw [hu12]; decide) (by rw [hu12]; decide) (by rw [hu12]; decide) (by rw [hu12]; decide)]
      exact (hmout _ (by intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> decide)).trans hz56
    · intro r hr; rw [MachineState.getReg_setPC, writeHash_getReg]; exact hregs r hr
    · intro a ha
      have h1 := ha (0x1000, 0x1008) (by simp)
      have h2 := ha (0x1010, 0x1030) (by simp)
      have h3 := ha (0x1040, 0x1060) (by simp)
      dsimp only at h1 h2 h3
      rw [MachineState.getMem_setPC, writeHash_getMem_ne u ans a]
      · exact hmout a (by
          intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl <;> assumption)
      all_goals (rw [hu12]; intro heq; have htn := congrArg BitVec.toNat heq; simp [ADDR_HOUT] at htn; omega)
    · simp [ExecCost.add, wireCircuit, mkQuery_blocks]; omega
  refine SafeSimRun.conseq (SafeSimRun.steps_then hst hstep) (by have : s54HmmSym.res.steps = 9 := rfl; rw [this]) ?_
  rintro t ans c ⟨c2, ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, rfl⟩, _, rfl⟩ _
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, ?_⟩
  simp [ExecCost.add, s54HmmSym.res]
  omega

/-! ### 4. `CODE_ms_htip` (15w @ `S54_PC_ms_htip`, falling straight into `CODE_hout_nodem`) -/

shrincs_block s54HtipA := symRun {} (CODE_ms_htip.take 3) S54_PC_ms_htip 6
shrincs_block s54HtipB := symRun {} ((CODE_ms_htip.drop 3).take 1) (S54_PC_ms_htip + 12#64) 4
shrincs_block s54HtipC := symRun { noAlias := true } ((CODE_ms_htip.drop 4).take 10) (S54_PC_ms_htip + 16#64) 16

theorem s54_ms_htip_safe (s : MachineState) (hpc : s.pc = S54_PC_ms_htip)
    (nds : List (List Node)) (i n : Nat)
    (hlo : 412 ≤ i) (hhi : i < 824) (hn : n < 128)
    (hgp : s.getReg .x3 = 0x1000#64)
    (hs0 : s.getReg .x8 = BitVec.ofNat 64 i)
    (hs9 : s.getReg .x25 = BitVec.ofNat 64 n)
    (hstg : TipStaged128 s nds) :
    let lf := ShrincsGolfCandidate.S2769.Machine.Sr.TopE.physical 3 i
    let q := wireFoldLeaf 3 0 lf n (nds.getD lf [])
    SafeSimRun s54KgImage s (hQuery q) 26 (fun t ans c =>
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10 = nodeLo0 (merkleNodeOf ans) ∧
      t.getReg .x11 = nodeLo1 (merkleNodeOf ans) ∧
      t.getReg .x12 = 0#64 ∧
      TipStaged128 t nds ∧
      RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12] s t ∧
      MemEqOutside [(0x70000 + 128 * lf, 0x70000 + 128 * lf + 8), (0x1040, 0x1060)] s t ∧
      c.steps ≤ 26 ∧ c.cycles ≤ ORACLE_QUERY_RISCV_CYCLES + 28 ∧ c.blocks = 1 ∧ c.calls = 1) := by
  set lf := ShrincsGolfCandidate.S2769.Machine.Sr.TopE.physical 3 i with hlf_def
  have hlf_eq : lf = if i < 512 then i - 100 else i - 512 := by
    unfold lf ShrincsGolfCandidate.S2769.Machine.Sr.TopE.physical
    change (if i < 512 then 312 + (i - 412) else i - 512) = _
    split <;> omega
  have hlf_lt : lf < 412 := by rw [hlf_eq]; split_ifs <;> omega
  obtain ⟨hlen, hz8, hnds, h64⟩ := hstg lf hlf_lt
  have hA := symRun_safe_sound s54HtipA
    (by have h := CodeAt.sub codeAt_ms_htip 0 3 (by decide +kernel); rwa [BitVec.add_zero] at h)
    s hpc trivial
  set u1 := s54HtipA.res.toState s with hu1
  have rA : RegsPreserved [.x10, .x11] s u1 := SymState.regsPreserved rfl s _
  have mA : ∀ a, u1.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  obtain ⟨u2, k2, hk2, st2, p2, a0_2, r2, m2⟩ :
      ∃ u2 k2, k2 ≤ 4 ∧ SafeSteps s54KgImage s k2 k2 u2 ∧
        u2.pc = S54_PC_ms_htip + 16#64 ∧ u2.getReg .x10 = BitVec.ofNat 64 lf ∧
        RegsPreserved [.x10, .x11] s u2 ∧ (∀ a, u2.getMem a = s.getMem a) := by
    by_cases h512 : i < 512
    · have hult : BitVec.ult (s.getReg .x8) 512#64 = true := by
        rw [hs0]; simp [BitVec.ult, bv_ofNat_toNat_of_lt (by omega : i < 2 ^ 64)]; omega
      have pu1 : u1.pc = S54_PC_ms_htip + 12#64 := by
        simp only [hu1, Result.toState, SymState.toState_pc, s54HtipA.res, E.eval, CmpOp.eval, hult]
        rfl
      have hB := symRun_safe_sound s54HtipB (CodeAt.sub codeAt_ms_htip 3 1 (by decide +kernel)) u1 pu1 trivial
      refine ⟨s54HtipB.res.toState u1, 4, le_rfl, (hA.trans hB).of_eq rfl rfl, rfl, ?_,
        rA.trans (SymState.regsPreserved (clob := [.x10]) (by decide) u1 _) (by decide) (by decide),
        fun a => (SymState.memEq_of_nil rfl u1 _ a).trans (mA a)⟩
      simp only [Result.toState, SymState.toState_getReg, s54HtipB.res, RegFile.get, E.eval, BinOp.eval,
        rA .x8 (by decide), hs0, hlf_eq, if_pos h512]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
      simp only [BitVec.toNat_ofNat]; omega
    · have hult : BitVec.ult (s.getReg .x8) 512#64 = false := by
        rw [hs0]; simp [BitVec.ult, bv_ofNat_toNat_of_lt (by omega : i < 2 ^ 64)]; omega
      have pu1 : u1.pc = S54_PC_ms_htip + 16#64 := by
        simp only [hu1, Result.toState, SymState.toState_pc, s54HtipA.res, E.eval, CmpOp.eval, hult]
        rfl
      refine ⟨u1, 3, by omega, hA, pu1, ?_, rA, mA⟩
      simp only [hu1, Result.toState, SymState.toState_getReg, s54HtipA.res, RegFile.get, E.eval, BinOp.eval,
        hs0, hlf_eq, if_neg h512]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
      simp only [BitVec.toNat_ofNat]; omega
  have hdest : (u2.getReg .x10 <<< 7) + 0x70000#64 = BitVec.ofNat 64 (0x70000 + 128 * lf) := by
    rw [a0_2, bv_shl_ofNat_64 (by decide) (by omega), BitVec.add_comm, ← BitVec.ofNat_add]
    congr 1; omega
  have hC := symRun_safe_sound s54HtipC (CodeAt.sub codeAt_ms_htip 4 10 (by decide +kernel)) u2 p2 (by
    simp only [Result.obligsSafe, s54HtipC.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BinOp.eval,
      show (7#64 : Word).toNat % 64 = 7 from rfl]
    refine ⟨?_, ?_⟩
    · rw [hdest]; exact ok_lo (by omega) (by unfold VM_LO; omega)
    · rw [show (458816#64 : Word) = 458752#64 + 64#64 from rfl, ← BitVec.add_assoc, hdest,
        show (64#64 : Word) = BitVec.ofNat 64 64 from rfl, ← BitVec.ofNat_add]
      exact ok_lo (by omega) (by unfold VM_LO; omega))
  set u3 := s54HtipC.res.toState u2 with hu3
  have hpc3 : u3.pc = S54_PC_ms_htip + BitVec.ofNat 64 (4 * 14) := rfl
  have hf : fetch s54KgImage u3 = some (.base .ECALL) :=
    (CodeAt.fetch_at codeAt_ms_htip 14 0x00000073#32 rfl u3 hpc3).trans decode_ecall
  have hu3_5 : u3.getReg .x5 = 0#64 := rfl
  have hu3_10 : u3.getReg .x10 = BitVec.ofNat 64 (0x70000 + 128 * lf) := by
    simp only [hu3, Result.toState, SymState.toState_getReg, s54HtipC.res, RegFile.get, E.eval, BinOp.eval,
      show (7#64 : Word).toNat % 64 = 7 from rfl]
    exact hdest
  have hu3_11 : u3.getReg .x11 = 64#64 := rfl
  have hu3_12 : u3.getReg .x12 = ADDR_HOUT := by
    simp only [hu3, Result.toState, SymState.toState_getReg, s54HtipC.res, RegFile.get, E.eval, BinOp.eval,
      r2 .x3 (by decide), hgp]
    decide
  have hva : hashArgumentsValid u3 = true :=
    hashArgumentsValid_of u3 (BitVec.ofNat 64 (0x70000 + 128 * lf)) ADDR_HOUT 1
      hu3_10 hu3_11 hu3_12 le_rfl (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
      (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega) (by decide) (by decide)
  have hsh : SafeHash u3 := by
    refine ⟨Or.inl ?_, Or.inl ?_⟩
    · rw [hu3_10, hu3_11, bv_ofNat_toNat_of_lt (by omega)]; simp only [BitVec.toNat_ofNat]; unfold VM_LO; omega
    · rw [hu3_12]; decide
  have rC : RegsPreserved [.x5, .x6, .x10, .x11, .x12] u2 u3 := SymState.regsPreserved rfl u2 _
  have r23 : RegsPreserved [.x5, .x6, .x10, .x11, .x12] s u3 := r2.trans rC (by decide) (by decide)
  have hm3 : ∀ a, u3.getMem a =
      if a = BitVec.ofNat 64 (0x70000 + 128 * lf) then
        packHdr0 TAG_CIRCUIT KIND_WOTS_LEAF 3 lf 0 n (hiMaskOf (nds.getD lf []))
      else s.getMem a := by
    intro a
    simp only [hu3, Result.toState, SymState.toState_getMem, s54HtipC.res, memEval, Addr.eval, E.eval,
      BinOp.eval, show (7#64 : Word).toNat % 64 = 7 from rfl, show (33#64 : Word).toNat % 64 = 33 from rfl,
      hdest, BitVec.add_zero, m2]
    split_ifs with ha
    · rw [show (458816#64 : Word) = 458752#64 + 64#64 from rfl, ← BitVec.add_assoc, hdest,
        show (64#64 : Word) = BitVec.ofNat 64 64 from rfl, ← BitVec.ofNat_add, h64, r2 .x25 (by decide), hs9]
      exact packHdr0_wotsLeaf_or_nonce lf n (hiMaskOf (nds.getD lf [])) (by omega) hn
        (lt_of_lt_of_le (hiMaskOf_lt_pow _) (by rw [hlen]; decide))
    · rfl
  have hq : hashInput u3 = wireFoldLeaf 3 0 lf n (nds.getD lf []) := by
    unfold wireFoldLeaf wireCircuit
    apply hashInput_eq_mkQuery u3 (BitVec.ofNat 64 (0x70000 + 128 * lf)) 1 le_rfl _ hu3_10 hu3_11
      (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
      (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
    intro w hw
    rw [← BitVec.ofNat_add, hm3]
    have hne : ∀ k, 0 < k → k < 8 →
        BitVec.ofNat 64 (0x70000 + 128 * lf + 8 * k) ≠ BitVec.ofNat 64 (0x70000 + 128 * lf) := by
      intro k hk1 hk2 he
      have := congrArg BitVec.toNat he
      rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this; omega
    have hnl0 : nodeLo0 0#129 = 0#64 := by decide
    have hnl1 : nodeLo1 0#129 = 0#64 := by decide
    interval_cases w
    · simp
    · rw [if_neg (hne 1 (by decide) (by decide))]; exact hz8
    · rw [if_neg (hne 2 (by decide) (by decide))]
      rw [show BitVec.ofNat 64 (0x70000 + 128 * lf + 8 * 2) = BitVec.ofNat 64 (0x70000 + 128 * lf + 16 + 16 * 0) from congrArg (BitVec.ofNat 64) (by omega)]
      have hk := hnds 0 (by decide)
      simp only [nodesPayloadWord, List.getD_eq_getElem?_getD] at hk ⊢
      cases h : (nds[lf]?.getD [])[0]? with
      | none => simp only [h, Option.getD_none] at hk; exact hk.1.trans hnl0
      | some nd => simp only [h, Option.getD_some] at hk ⊢; exact hk.1
    · rw [if_neg (hne 3 (by decide) (by decide))]
      rw [show BitVec.ofNat 64 (0x70000 + 128 * lf + 8 * 3) = BitVec.ofNat 64 (0x70000 + 128 * lf + 24 + 16 * 0) from congrArg (BitVec.ofNat 64) (by omega)]
      have hk := hnds 0 (by decide)
      simp only [nodesPayloadWord, List.getD_eq_getElem?_getD] at hk ⊢
      cases h : (nds[lf]?.getD [])[0]? with
      | none => simp only [h, Option.getD_none] at hk; exact hk.2.trans hnl1
      | some nd => simp only [h, Option.getD_some] at hk ⊢; exact hk.2
    · rw [if_neg (hne 4 (by decide) (by decide))]
      rw [show BitVec.ofNat 64 (0x70000 + 128 * lf + 8 * 4) = BitVec.ofNat 64 (0x70000 + 128 * lf + 16 + 16 * 1) from congrArg (BitVec.ofNat 64) (by omega)]
      have hk := hnds 1 (by decide)
      simp only [nodesPayloadWord, List.getD_eq_getElem?_getD] at hk ⊢
      cases h : (nds[lf]?.getD [])[1]? with
      | none => simp only [h, Option.getD_none] at hk; exact hk.1.trans hnl0
      | some nd => simp only [h, Option.getD_some] at hk ⊢; exact hk.1
    · rw [if_neg (hne 5 (by decide) (by decide))]
      rw [show BitVec.ofNat 64 (0x70000 + 128 * lf + 8 * 5) = BitVec.ofNat 64 (0x70000 + 128 * lf + 24 + 16 * 1) from congrArg (BitVec.ofNat 64) (by omega)]
      have hk := hnds 1 (by decide)
      simp only [nodesPayloadWord, List.getD_eq_getElem?_getD] at hk ⊢
      cases h : (nds[lf]?.getD [])[1]? with
      | none => simp only [h, Option.getD_none] at hk; exact hk.2.trans hnl1
      | some nd => simp only [h, Option.getD_some] at hk ⊢; exact hk.2
    · rw [if_neg (hne 6 (by decide) (by decide))]
      rw [show BitVec.ofNat 64 (0x70000 + 128 * lf + 8 * 6) = BitVec.ofNat 64 (0x70000 + 128 * lf + 16 + 16 * 2) from congrArg (BitVec.ofNat 64) (by omega)]
      have hk := hnds 2 (by decide)
      simp only [nodesPayloadWord, List.getD_eq_getElem?_getD] at hk ⊢
      cases h : (nds[lf]?.getD [])[2]? with
      | none => simp only [h, Option.getD_none] at hk; exact hk.1.trans hnl0
      | some nd => simp only [h, Option.getD_some] at hk ⊢; exact hk.1
    · rw [if_neg (hne 7 (by decide) (by decide))]
      rw [show BitVec.ofNat 64 (0x70000 + 128 * lf + 8 * 7) = BitVec.ofNat 64 (0x70000 + 128 * lf + 24 + 16 * 2) from congrArg (BitVec.ofNat 64) (by omega)]
      have hk := hnds 2 (by decide)
      simp only [nodesPayloadWord, List.getD_eq_getElem?_getD] at hk ⊢
      cases h : (nds[lf]?.getD [])[2]? with
      | none => simp only [h, Option.getD_none] at hk; exact hk.2.trans hnl1
      | some nd => simp only [h, Option.getD_some] at hk ⊢; exact hk.2
  have hstep : SafeSimRun s54KgImage u3 (hQuery (wireFoldLeaf 3 0 lf n (nds.getD lf []))) 12
      (fun t ans c =>
        t.pc = s.getReg .x1 &&& ~~~1#64 ∧
        t.getReg .x10 = nodeLo0 (merkleNodeOf ans) ∧
        t.getReg .x11 = nodeLo1 (merkleNodeOf ans) ∧
        t.getReg .x12 = 0#64 ∧
        TipStaged128 t nds ∧
        RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12] s t ∧
        MemEqOutside [(0x70000 + 128 * lf, 0x70000 + 128 * lf + 8), (0x1040, 0x1060)] s t ∧
        c.steps ≤ 12 ∧ c.cycles ≤ ORACLE_QUERY_RISCV_CYCLES + 14 ∧ c.blocks = 1 ∧ c.calls = 1) := by
    refine SafeSimRun.then_steps_var (M := 11) (SafeSimRun.of_hash hf hu3_5 hva hsh hq) ?_
    rintro v ans c1 ⟨rfl, rfl⟩ _
    have hvpc : (writeHash u3 ans).pc = S54_PC_hout_nodem := by
      change u3.pc + 4#64 = _; rw [hpc3]; decide
    have hw := writeHash_getMem_words u3 ans; rw [hu3_12] at hw
    obtain ⟨t, st_nm, pt, t10, t11, t12, r_nm, m_nm⟩ :=
      s54_hout_nodem_safe (writeHash u3 ans) hvpc ans (by rw [writeHash_getReg, hu3_12])
        hw.1 hw.2.1 hw.2.2.1
    refine ⟨11, 14, t, le_rfl, st_nm, ?_, t10, t11, t12, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [pt, writeHash_getReg, r23 .x1 (by decide)]
    · apply hstg.frame
      intro a ha1 ha2 hmod
      rw [m_nm, writeHash_getMem_ne u3 ans (BitVec.ofNat 64 a)]
      · rw [hm3, if_neg]
        intro he
        have := congrArg BitVec.toNat he
        rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this
        omega
      all_goals (rw [hu3_12]; intro heq; have htn := congrArg BitVec.toNat heq; rw [bv_ofNat_toNat_of_lt (by omega)] at htn; simp [ADDR_HOUT] at htn; omega)
    · intro r hr
      by_cases h5r : r = .x5
      · subst h5r; exact False.elim (hr (by decide))
      · rw [r_nm r (fun h => hr (List.mem_cons_of_mem _ h)), writeHash_getReg]
        exact r23 r (fun h => hr (by simp only [List.mem_cons] at h ⊢; rcases h with rfl | h; exact Or.inl rfl; rcases h with rfl | h; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr (Or.inr h))))
    · intro a ha
      have ha_l := ha (0x70000 + 128 * lf, 0x70000 + 128 * lf + 8) (by simp)
      have ha_o := ha (0x1040, 0x1060) (by simp)
      dsimp only at ha_l ha_o
      rw [m_nm, writeHash_getMem_ne u3 ans a]
      · rw [hm3, if_neg (by rintro rfl; rw [bv_ofNat_toNat_of_lt (by omega)] at ha_l; omega)]
      all_goals (rw [hu3_12]; intro heq; have := congrArg BitVec.toNat heq; simp [ADDR_HOUT] at this; omega)
    · simp [ExecCost.add]
    · simp [ExecCost.add, wireCircuit, wireFoldLeaf, mkQuery_blocks]
    · simp [ExecCost.add, wireCircuit, wireFoldLeaf, mkQuery_blocks]
    · simp [ExecCost.add]
  refine SafeSimRun.conseq (SafeSimRun.steps_then (st2.trans hC) hstep) (by have : s54HtipC.res.steps = 10 := rfl; rw [this]; omega) ?_
  rintro t ans c ⟨c2, ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩, _, rfl⟩ _
  refine ⟨h1, h2, h3, h4, h5, h6, h7, ?_, ?_, ?_, ?_⟩ <;>
    (simp [ExecCost.add, s54HtipC.res] at *; try omega)

/-! ### 5. `CODE_ms_fix_cap` (4w), `CODE_ms_res` (14w), `CODE_ms_ub_head` (5w) -/

shrincs_block s54FixCapA := symRun {} (CODE_ms_fix_cap.take 2) S54_PC_ms_fix_cap 4
shrincs_block s54FixCapB := symRun {} ((CODE_ms_fix_cap.drop 2).take 1) (S54_PC_ms_fix_cap + 8#64) 4

theorem s54_ms_fix_cap_safe (s : MachineState) (hpc : s.pc = S54_PC_ms_fix_cap)
    (i : Nat) (hi : i < 2 ^ 64)
    (hs0 : s.getReg .x8 = BitVec.ofNat 64 i) (hs7 : s.getReg .x23 = 206#64)
    (hok : i < 206 → safeAccessValid (s.getReg .x9 + 16#64) 8 = true) :
    ∃ t k, k ≤ 4 ∧ SafeSteps s54KgImage s k k t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x5 = (if i < 206 then s.getMem (s.getReg .x9 + 16#64) else 13#64) ∧
      RegsPreserved [.x5] s t ∧ (∀ a, t.getMem a = s.getMem a) := by
  have hA := symRun_safe_sound s54FixCapA
    (by have h := CodeAt.sub codeAt_ms_fix_cap 0 2 (by decide +kernel); rwa [BitVec.add_zero] at h)
    s hpc trivial
  set u := s54FixCapA.res.toState s with hu
  have rA : RegsPreserved [.x5] s u := SymState.regsPreserved rfl s _
  have mA : ∀ a, u.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  by_cases hlt : i < 206
  · have hult : BitVec.ult (s.getReg .x8) (s.getReg .x23) = true := by
      rw [hs0, hs7]; simp [BitVec.ult, bv_ofNat_toNat_of_lt hi]; omega
    have pu : u.pc = S54_PC_ms_fix_cap + 8#64 := by
      simp only [hu, Result.toState, SymState.toState_pc, s54FixCapA.res, E.eval, CmpOp.eval, hult]; rfl
    have hB := symRun_safe_sound s54FixCapB (CodeAt.sub codeAt_ms_fix_cap 2 1 (by decide +kernel)) u pu (by
      simp only [Result.obligsSafe, s54FixCapB.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval,
        rA .x9 (by decide)]
      exact hok hlt)
    set v := s54FixCapB.res.toState u with hv
    have rB : RegsPreserved [.x5] u v := SymState.regsPreserved rfl u _
    have hret := SafeSteps.of_ret codeAt_ms_fix_cap 3 rfl v rfl
    refine ⟨_, 4, le_rfl, ((hA.trans hB).trans hret).of_eq rfl rfl, ?_, ?_, ?_, ?_⟩
    · change v.getReg .x1 &&& ~~~1#64 = _; rw [rB .x1 (by decide), rA .x1 (by decide)]
    · rw [if_pos hlt]; simp only [MachineState.getReg_setPC, hv, Result.toState, SymState.toState_getReg,
        s54FixCapB.res, RegFile.get, E.eval, BinOp.eval, rA .x9 (by decide), mA]
    · intro r hr; rw [MachineState.getReg_setPC]
      exact (rB r hr).trans (rA r hr)
    · intro a; rw [MachineState.getMem_setPC]; exact (SymState.memEq_of_nil rfl u _ a).trans (mA a)
  · have hult : BitVec.ult (s.getReg .x8) (s.getReg .x23) = false := by
      rw [hs0, hs7]; simp [BitVec.ult, bv_ofNat_toNat_of_lt hi]; omega
    have pu : u.pc = S54_PC_ms_fix_cap + BitVec.ofNat 64 (4 * 3) := by
      simp only [hu, Result.toState, SymState.toState_pc, s54FixCapA.res, E.eval, CmpOp.eval, hult]; rfl
    have hret := SafeSteps.of_ret codeAt_ms_fix_cap 3 rfl u pu
    refine ⟨_, 3, by omega, (hA.trans hret).of_eq rfl rfl, ?_, ?_, ?_, ?_⟩
    · change u.getReg .x1 &&& ~~~1#64 = _; rw [rA .x1 (by decide)]
    · rw [if_neg hlt]; rfl
    · intro r hr; rw [MachineState.getReg_setPC]; exact rA r hr
    · intro a; rw [MachineState.getMem_setPC]; exact mA a

shrincs_block s54ResA := symRun {} (CODE_ms_res.take 2) S54_PC_ms_res 4
shrincs_block s54ResB := symRun {} ((CODE_ms_res.drop 2).take 11) (S54_PC_ms_res + 8#64) 24

private theorem mod_mul_hi64 (lo hi m k : Nat) (hm : 0 < m) (hk : k = 2 ^ 64 % m) :
    (lo % m + (hi % m) * k) % m = (lo + hi * 2 ^ 64) % m := by
  rw [hk, Nat.add_mod (lo % m), Nat.mod_mod, Nat.mul_mod (hi % m), Nat.mod_mod,
    ← Nat.mul_mod, ← Nat.add_mod]
  rw [Nat.add_mod, Nat.mul_mod hi (2 ^ 64 % m), Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]

private theorem node_toNat_lt_of_hi0 {v : Node} (hv : nodeHiBit v = 0) : v.toNat < 2 ^ 128 := by
  simp only [nodeHiBit, BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq] at hv
  have := v.isLt
  split_ifs at hv <;> omega

theorem s54_ms_res_safe (s : MachineState) (hpc : s.pc = S54_PC_ms_res)
    (ptr m k : Nat) (v : Node) (hm1 : 1 ≤ m) (hm20 : m ≤ 2 ^ 20) (hk_lt : k < m)
    (hp8 : ptr % 8 = 0) (hp_hi : ptr + 16 ≤ VM_LO)
    (ht0 : s.getReg .x5 = BitVec.ofNat 64 ptr)
    (ht6 : s.getReg .x31 = 0#64 ∨ s.getReg .x31 = BitVec.ofNat 64 (m + k * 2 ^ 32))
    (hz : s.getReg .x31 = 0#64 → m = 1)
    (hnz : s.getReg .x31 ≠ 0#64 → k = 2 ^ 64 % m)
    (hv0 : s.getMem (BitVec.ofNat 64 ptr) = nodeLo0 v)
    (hv1 : s.getMem (BitVec.ofNat 64 (ptr + 8)) = nodeLo1 v)
    (hvhi : nodeHiBit v = 0) :
    ∃ t kst cyc, kst ≤ 14 ∧ cyc ≤ 34 ∧ SafeSteps s54KgImage s kst cyc t ∧
      t.pc = s.getReg .x7 &&& ~~~1#64 ∧
      t.getReg .x30 = BitVec.ofNat 64 (8 * (v.toNat % m)) ∧
      RegsPreserved [.x6, .x28, .x29, .x30] s t ∧ (∀ a, t.getMem a = s.getMem a) := by
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  have hV : VM_LO = 0xf80000 := rfl
  have hA := symRun_safe_sound s54ResA
    (by have h := CodeAt.sub codeAt_ms_res 0 2 (by decide +kernel); rwa [BitVec.add_zero] at h)
    s hpc trivial
  set u := s54ResA.res.toState s with hu
  have rA : RegsPreserved [.x30] s u := SymState.regsPreserved rfl s _
  have mA : ∀ a, u.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  by_cases h0 : s.getReg .x31 = 0#64
  · have hm_one : m = 1 := hz h0
    have pu : u.pc = S54_PC_ms_res + BitVec.ofNat 64 (4 * 13) := by
      simp only [hu, Result.toState, SymState.toState_pc, s54ResA.res, E.eval, CmpOp.eval, h0]; rfl
    have hret := s54_ret_t2_safe codeAt_ms_res 13 rfl u pu
    refine ⟨_, 3, 3, by omega, by omega, (hA.trans hret).of_eq rfl rfl,
      by change u.getReg .x7 &&& ~~~1#64 = _; rw [rA .x7 (by decide)],
      by rw [hm_one, Nat.mod_one, Nat.mul_zero, MachineState.getReg_setPC]; rfl,
      fun r hr => (MachineState.getReg_setPC ..).trans (rA r (by simp at hr ⊢; tauto)),
      fun a => (MachineState.getMem_setPC ..).trans (mA a)⟩
  · have ht6' : s.getReg .x31 = BitVec.ofNat 64 (m + k * 2 ^ 32) := by
      rcases ht6 with h | h
      · exact absurd h h0
      · exact h
    have hk_eq : k = 2 ^ 64 % m := hnz h0
    have pu : u.pc = S54_PC_ms_res + 8#64 := by
      simp only [hu, Result.toState, SymState.toState_pc, s54ResA.res, E.eval, CmpOp.eval,
        beq_iff_eq, h0, ite_false]
      rfl
    have hmask32 : ((BitVec.ofNat 64 (m + k * 2 ^ 32) <<< 32) >>> 32) = BitVec.ofNat 64 m := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, bv_ofNat_toNat_of_lt (by omega),
        bv_ofNat_toNat_of_lt (by omega), Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
      omega
    have hB := symRun_safe_sound s54ResB (CodeAt.sub codeAt_ms_res 2 11 (by decide +kernel)) u pu (by
      simp only [Result.obligsSafe, s54ResB.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval,
        BinOp.eval, rA .x5 (by decide), ht0, rA .x31 (by decide), ht6',
        show (32#64 : Word).toNat % 64 = 32 from rfl, hmask32]
      have hm_ne : BitVec.ofNat 64 m ≠ 0#64 := fun he => by
        have := congrArg BitVec.toNat he; rw [bv_ofNat_toNat_of_lt (by omega)] at this; simp at this; omega
      repeat (first
        | exact hm_ne
        | exact ok_lo hp8 (by omega)
        | (rw [← BitVec.ofNat_add]; exact ok_lo (by omega) (by omega))
        | refine ⟨?_, ?_⟩))
    set v_st := s54ResB.res.toState u with hv_st
    have rB : RegsPreserved [.x6, .x28, .x29, .x30] u v_st := SymState.regsPreserved rfl u _
    have hret := s54_ret_t2_safe codeAt_ms_res 13 rfl v_st rfl
    have hlo_hi : v.toNat = (nodeLo0 v).toNat + (nodeLo1 v).toNat * 2 ^ 64 := by
      have hlt : v.toNat < 2 ^ 128 := node_toNat_lt_of_hi0 hvhi
      have h0' : (nodeLo0 v).toNat = v.toNat % 2 ^ 64 := by
        simp only [nodeLo0, BitVec.extractLsb'_toNat, Nat.shiftRight_zero, Nat.div_one]
      have h1' : (nodeLo1 v).toNat = v.toNat / 2 ^ 64 := by
        simp only [nodeLo1, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
        exact Nat.mod_eq_of_lt (by omega)
      rw [h0', h1']; omega
    have hres_eq : v_st.getReg .x30 = BitVec.ofNat 64 (8 * (v.toNat % m)) := by
      have hshr32 : (BitVec.ofNat 64 (m + k * 2 ^ 32) >>> 32 : Word) = BitVec.ofNat 64 k := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_ushiftRight, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega),
          Nat.shiftRight_eq_div_pow]
        omega
      have hm_ne : BitVec.ofNat 64 m ≠ 0#64 := fun he => by
        have := congrArg BitVec.toNat he; rw [bv_ofNat_toNat_of_lt (by omega)] at this; simp at this; omega
      have hm_beq : (BitVec.ofNat 64 m == 0#64) = false := beq_false_of_ne hm_ne
      have hvm : v.toNat % m < m := Nat.mod_lt v.toNat (by omega)
      simp only [hv_st, Result.toState, SymState.toState_getReg, s54ResB.res, RegFile.get, E.eval,
        BinOp.eval, BitVec.add_zero, rA .x5 (by decide), ht0, rA .x31 (by decide), ht6', mA,
        ← BitVec.ofNat_add, hv0, hv1,
        show (32#64 : Word).toNat % 64 = 32 from rfl,
        show (3#64 : Word).toNat % 64 = 3 from rfl, hmask32, hshr32, rv64_remu, hm_beq,
        Bool.false_eq_true, ite_false]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_shiftLeft, BitVec.toNat_mul, BitVec.toNat_add,
        BitVec.toNat_umod, bv_ofNat_toNat_of_lt (by omega : m < 2 ^ 64),
        bv_ofNat_toNat_of_lt (by omega : k < 2 ^ 64),
        bv_ofNat_toNat_of_lt (by omega : 8 * (v.toNat % m) < 2 ^ 64)]
      have hm1_bound : (nodeLo1 v).toNat % m * k < m * m := by
        nlinarith [Nat.mod_lt (nodeLo1 v).toNat hm1]
      have hsq : m * m ≤ 2 ^ 40 := calc
        m * m ≤ 2 ^ 20 * 2 ^ 20 := Nat.mul_le_mul hm20 hm20
        _ = 2 ^ 40 := by norm_num
      have hm0_bound : (nodeLo0 v).toNat % m < m := Nat.mod_lt _ hm1
      have hsum_lt : (nodeLo0 v).toNat % m + (nodeLo1 v).toNat % m * k < 2 ^ 64 := by omega
      have hprod_lt : (nodeLo1 v).toNat % m * k < 2 ^ 64 := by omega
      rw [Nat.mod_eq_of_lt hprod_lt, Nat.mod_eq_of_lt hsum_lt,
        mod_mul_hi64 _ _ m k hm1 hk_eq, ← hlo_hi, Nat.shiftLeft_eq,
        Nat.mod_eq_of_lt (by omega : v.toNat % m * 2 ^ 3 < 2 ^ 64), show (2 : Nat) ^ 3 = 8 from rfl,
        Nat.mul_comm _ 8]
    have hsA : s54ResA.res.steps ≤ 2 := by decide
    have hsB : s54ResB.res.steps ≤ 11 := by decide
    have hcA : s54ResA.res.cycles ≤ 2 := by decide
    have hcB : s54ResB.res.cycles ≤ 31 := by decide
    refine ⟨_, s54ResA.res.steps + s54ResB.res.steps + 1,
      s54ResA.res.cycles + s54ResB.res.cycles + 1,
      by omega, by omega,
      ((hA.trans hB).trans hret).of_eq rfl rfl,
      by change v_st.getReg .x7 &&& ~~~1#64 = _; rw [rB .x7 (by decide), rA .x7 (by decide)],
      by rw [MachineState.getReg_setPC]; exact hres_eq,
      fun r hr => (MachineState.getReg_setPC ..).trans ((rB r hr).trans (rA r (by simp at hr ⊢; tauto))),
      fun a => (MachineState.getMem_setPC ..).trans ((SymState.memEq_of_nil rfl u _ a).trans (mA a))⟩

shrincs_block s54UbHeadSym := symRun {} (CODE_ms_ub_head.take 4) S54_PC_ms_ub_head 6

theorem s54_ms_ub_head_safe (s : MachineState) (hpc : s.pc = S54_PC_ms_ub_head)
    (hok104 : safeAccessValid (s.getReg .x9 + 104#64) 8 = true)
    (hok120 : safeAccessValid (s.getReg .x9 + 120#64) 8 = true) :
    ∃ t, SafeSteps s54KgImage s 5 5 t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x5 = (s.getReg .x28 <<< ((s.getMem (s.getReg .x9 + 104#64)).toNat % 64)) +
        s.getMem (s.getReg .x9 + 120#64) ∧
      RegsPreserved [.x5, .x6, .x7] s t ∧ (∀ a, t.getMem a = s.getMem a) := by
  have h1 := symRun_safe_sound s54UbHeadSym
    (by have h := CodeAt.sub codeAt_ms_ub_head 0 4 (by decide +kernel); rwa [BitVec.add_zero] at h)
    s hpc (by
      simp only [Result.obligsSafe, s54UbHeadSym.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval,
        show signExtend12 104#12 = 104#64 from rfl, show signExtend12 120#12 = 120#64 from rfl]
      exact ⟨hok120, hok104⟩)
  set u := s54UbHeadSym.res.toState s with hu
  have hret := SafeSteps.of_ret codeAt_ms_ub_head 4 rfl u rfl
  have r1 : RegsPreserved [.x5, .x6, .x7] s u := SymState.regsPreserved rfl s _
  refine ⟨_, (h1.trans hret).of_eq rfl rfl,
    by change u.getReg .x1 &&& ~~~1#64 = _; rw [r1 .x1 (by decide)],
    by simp only [MachineState.getReg_setPC, hu, Result.toState, SymState.toState_getReg,
         s54UbHeadSym.res, RegFile.get, E.eval, BinOp.eval,
         show signExtend12 104#12 = 104#64 from rfl, show signExtend12 120#12 = 120#64 from rfl],
    fun r hr => (MachineState.getReg_setPC ..).trans (r1 r hr),
    fun a => (MachineState.getMem_setPC ..).trans (SymState.memEq_of_nil rfl s _ a)⟩

/-! ### 6. `CODE_ms_base` (5w @ `S54_PC_ms_base`) & `CODE_ms_kids` (11w @ `S54_PC_ms_kids`) -/

shrincs_block s54BaseSym := symRun {} (CODE_ms_base.take 4) S54_PC_ms_base 6

theorem s54_ms_base_safe (s : MachineState) (hpc : s.pc = S54_PC_ms_base)
    (hok0 : safeAccessValid (s.getReg .x9) 8 = true)
    (hok8 : safeAccessValid (s.getReg .x9 + 8#64) 8 = true) :
    ∃ t, SafeSteps s54KgImage s 5 8 t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x13 = s.getMem (s.getReg .x9 + 8#64) * s.getReg .x8 + s.getMem (s.getReg .x9) ∧
      RegsPreserved [.x5, .x6, .x13] s t ∧ (∀ a, t.getMem a = s.getMem a) := by
  have h1 := symRun_safe_sound s54BaseSym
    (by have h := CodeAt.sub codeAt_ms_base 0 4 (by decide +kernel); rwa [BitVec.add_zero] at h)
    s hpc (by
      simp only [Result.obligsSafe, s54BaseSym.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BitVec.add_zero]
      exact ⟨hok0, hok8⟩)
  set u := s54BaseSym.res.toState s with hu
  have hret := SafeSteps.of_ret codeAt_ms_base 4 rfl u rfl
  have r1 : RegsPreserved [.x5, .x6, .x13] s u := SymState.regsPreserved rfl s _
  refine ⟨_, (h1.trans hret).of_eq rfl rfl,
    by change u.getReg .x1 &&& ~~~1#64 = _; rw [r1 .x1 (by decide)],
    rfl, fun r hr => (MachineState.getReg_setPC ..).trans (r1 r hr),
    fun a => (MachineState.getMem_setPC ..).trans (SymState.memEq_of_nil rfl s _ a)⟩

shrincs_block s54KidsSym := symRun {} (CODE_ms_kids.take 10) S54_PC_ms_kids 12

theorem s54_ms_kids_safe (s : MachineState) (hpc : s.pc = S54_PC_ms_kids)
    (hs2 : s.getReg .x18 = 24#64)
    (hok64 : safeAccessValid (s.getReg .x9 + 64#64) 8 = true)
    (hok72 : safeAccessValid (s.getReg .x9 + 72#64) 8 = true) :
    ∃ t, SafeSteps s54KgImage s 11 20 t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10 =
        ((s.getReg .x8 <<< 1) * s.getMem (s.getReg .x9 + 72#64) + s.getMem (s.getReg .x9 + 64#64)) +
          s.getReg .x10 * 24#64 ∧
      t.getReg .x11 =
        ((s.getReg .x8 <<< 1) * s.getMem (s.getReg .x9 + 72#64) + s.getMem (s.getReg .x9 + 64#64)) +
          s.getReg .x11 * 24#64 + s.getMem (s.getReg .x9 + 72#64) ∧
      RegsPreserved [.x6, .x10, .x11, .x28, .x29] s t ∧ (∀ a, t.getMem a = s.getMem a) := by
  have h1 := symRun_safe_sound s54KidsSym
    (by have h := CodeAt.sub codeAt_ms_kids 0 10 (by decide +kernel); rwa [BitVec.add_zero] at h)
    s hpc (by
      simp only [Result.obligsSafe, s54KidsSym.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval]
      exact ⟨hok64, hok72⟩)
  set u := s54KidsSym.res.toState s with hu
  have hret := SafeSteps.of_ret codeAt_ms_kids 10 rfl u rfl
  have r1 : RegsPreserved [.x6, .x10, .x11, .x28, .x29] s u := SymState.regsPreserved rfl s _
  refine ⟨_, (h1.trans hret).of_eq rfl rfl,
    by change u.getReg .x1 &&& ~~~1#64 = _; rw [r1 .x1 (by decide)],
    by simp only [MachineState.getReg_setPC, hu, Result.toState, SymState.toState_getReg,
         s54KidsSym.res, RegFile.get, E.eval, BinOp.eval, hs2, show (1#64 : Word).toNat % 64 = 1 from rfl],
    by simp only [MachineState.getReg_setPC, hu, Result.toState, SymState.toState_getReg,
         s54KidsSym.res, RegFile.get, E.eval, BinOp.eval, hs2, show (1#64 : Word).toNat % 64 = 1 from rfl],
    fun r hr => (MachineState.getReg_setPC ..).trans (r1 r hr),
    fun a => (MachineState.getMem_setPC ..).trans (SymState.memEq_of_nil rfl s _ a)⟩

/-! ### 7. `CODE_ms_hjoin` (11w @ `S54_PC_ms_hjoin`) -/

shrincs_block s54HjPre := symRun { noAlias := true } (CODE_ms_hjoin.take 8) S54_PC_ms_hjoin 12
shrincs_block s54HjPost := symRun {} ((CODE_ms_hjoin.drop 9).take 1) (S54_PC_ms_hjoin + 36#64) 4

theorem s54_ms_hjoin_safe (s : MachineState) (hpc : s.pc = S54_PC_ms_hjoin)
    (kind layer idx1 idx2 step : Nat) (l r : Node)
    (hgp : s.getReg .x3 = 0x1000#64)
    (hz8 : s.getMem 0x1008#64 = 0#64) (hz48 : s.getMem 0x1030#64 = 0#64) (hz56 : s.getMem 0x1038#64 = 0#64)
    (hlhi : nodeHiBit l = 0) (hrhi : nodeHiBit r = 0)
    (hsp : safeAccessValid (s.getReg .x2 + 120#64) 8 = true)
    (hsp_hi : 0x1060 ≤ (s.getReg .x2 + 120#64).toNat)
    (hsp_lo : (s.getReg .x2 + 120#64).toNat + 8 ≤ MEMORY_BYTES)
    (ha0_0 : safeAccessValid (s.getReg .x10) 8 = true) (ha0_8 : safeAccessValid (s.getReg .x10 + 8#64) 8 = true)
    (ha1_0 : safeAccessValid (s.getReg .x11) 8 = true) (ha1_8 : safeAccessValid (s.getReg .x11 + 8#64) 8 = true)
    (hrow48 : safeAccessValid (s.getReg .x9 + 48#64) 8 = true)
    (hne0 : s.getReg .x10 ≠ s.getReg .x2 + 120#64) (hne0' : s.getReg .x10 + 8#64 ≠ s.getReg .x2 + 120#64)
    (hne1 : s.getReg .x11 ≠ s.getReg .x2 + 120#64) (hne1' : s.getReg .x11 + 8#64 ≠ s.getReg .x2 + 120#64)
    (hne9 : s.getReg .x9 + 48#64 ≠ s.getReg .x2 + 120#64)
    (hl0 : s.getMem (s.getReg .x10) = nodeLo0 l) (hl1 : s.getMem (s.getReg .x10 + 8#64) = nodeLo1 l)
    (hr0 : s.getMem (s.getReg .x11) = nodeLo0 r) (hr1 : s.getMem (s.getReg .x11 + 8#64) = nodeLo1 r)
    (hhdr : (s.getReg .x8 <<< 16) + s.getMem (s.getReg .x9 + 48#64) = packHdr0 0 kind layer idx1 idx2 step 0) :
    let q := wireCircuit 1 le_rfl kind layer 0 idx1 idx2 step [l, r]
    SafeSimRun s54KgImage s (hQuery q) 33 (fun t ans c =>
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10 = nodeLo0 (merkleNodeOf ans) ∧
      t.getReg .x11 = nodeLo1 (merkleNodeOf ans) ∧
      t.getReg .x12 = 0#64 ∧
      t.getMem 0x1008#64 = 0#64 ∧ t.getMem 0x1030#64 = 0#64 ∧ t.getMem 0x1038#64 = 0#64 ∧
      RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x15, .x16] s t ∧
      MemEqOutside [((s.getReg .x2 + 120#64).toNat, (s.getReg .x2 + 120#64).toNat + 8),
        (0x1000, 0x1008), (0x1010, 0x1030), (0x1040, 0x1060)] s t ∧
      c = ⟨33, 35 + ORACLE_QUERY_RISCV_CYCLES, 1, 1⟩) := by
  have h1 := symRun_safe_sound s54HjPre
    (by have h := CodeAt.sub codeAt_ms_hjoin 0 8 (by decide +kernel); rwa [BitVec.add_zero] at h)
    s hpc (by
      simp only [Result.obligsSafe, s54HjPre.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BitVec.add_zero]
      exact ⟨hne9, hrow48, hne1', ha1_8, hne1, ha1_0, hne0', ha0_8, hne0, ha0_0, hsp⟩)
  set u1 := s54HjPre.res.toState s with hu1
  have r1 : RegsPreserved [.x5, .x10, .x12, .x13, .x15, .x16] s u1 := SymState.regsPreserved rfl s _
  have mu1 : ∀ a, u1.getMem a = if a = s.getReg .x2 + 120#64 then s.getReg .x1 else s.getMem a := by
    intro a; simp only [hu1, Result.toState, SymState.toState_getMem, s54HjPre.res, memEval, Addr.eval, E.eval]; rfl
  obtain ⟨u2, st_c, pu2, ra2, _, rc, mc⟩ :=
    s54_call_safe (tgt := S54_PC_hash_merge_m) (CodeAt.sub codeAt_ms_hjoin 8 1 (by decide +kernel)) rfl (by decide) u1 rfl
  have hz_ne : ∀ a : Word, a.toNat < 0x1060 → a ≠ s.getReg .x2 + 120#64 := by
    intro a ha he; rw [he] at ha; omega
  have hM := s54_hash_merge_m_safe u2 pu2 kind layer idx1 idx2 step l r
    ((rc .x3 (by decide)).trans ((r1 .x3 (by decide)).trans hgp))
    ((mc _).trans ((mu1 _).trans (by rw [if_neg (hz_ne _ (by decide))]; exact hz8)))
    ((mc _).trans ((mu1 _).trans (by rw [if_neg (hz_ne _ (by decide))]; exact hz48)))
    ((mc _).trans ((mu1 _).trans (by rw [if_neg (hz_ne _ (by decide))]; exact hz56)))
    hlhi hrhi
    ((rc .x10 (by decide)).trans hhdr)
    ((rc .x12 (by decide)).trans hl0) ((rc .x13 (by decide)).trans hl1)
    ((rc .x15 (by decide)).trans hr0) ((rc .x16 (by decide)).trans hr1)
  refine SafeSimRun.conseq (SafeSimRun.steps_then (h1.trans st_c)
    (SafeSimRun.then_steps_var (M := 13)
      (Q := fun t ans c =>
        t.pc = s.getReg .x1 &&& ~~~1#64 ∧
        t.getReg .x10 = nodeLo0 (merkleNodeOf ans) ∧
        t.getReg .x11 = nodeLo1 (merkleNodeOf ans) ∧
        t.getReg .x12 = 0#64 ∧
        t.getMem 0x1008#64 = 0#64 ∧ t.getMem 0x1030#64 = 0#64 ∧ t.getMem 0x1038#64 = 0#64 ∧
        RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x15, .x16] s t ∧
        MemEqOutside [((s.getReg .x2 + 120#64).toNat, (s.getReg .x2 + 120#64).toNat + 8),
          (0x1000, 0x1008), (0x1010, 0x1030), (0x1040, 0x1060)] s t ∧
        c = ⟨24, 26 + ORACLE_QUERY_RISCV_CYCLES, 1, 1⟩)
      hM ?_)) (by have : s54HjPre.res.steps ≤ 8 := (by decide); omega) ?_
  · rintro w ans c1 ⟨pw, _, _, _, w12, wh, _, _, wz8, wz48, wz56, rw1, mw1, hc1⟩ _
    subst hc1
    have pw' : w.pc = S54_PC_ms_hjoin + 36#64 := by rw [pw, ra2]; decide
    have hld := symRun_safe_sound s54HjPost (CodeAt.sub codeAt_ms_hjoin 9 1 (by decide +kernel)) w pw' (by
      simp only [Result.obligsSafe, s54HjPost.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval,
        rw1 .x2 (by decide), rc .x2 (by decide), r1 .x2 (by decide)]
      exact hsp)
    set w1 := s54HjPost.res.toState w with hw1
    have rld : RegsPreserved [.x1] w w1 := SymState.regsPreserved rfl w _
    have mld : ∀ a, w1.getMem a = w.getMem a := SymState.memEq_of_nil rfl w _
    have w1_ra : w1.getReg .x1 = s.getReg .x1 := by
      simp only [hw1, Result.toState, SymState.toState_getReg, s54HjPost.res, RegFile.get, E.eval,
        BinOp.eval, rw1 .x2 (by decide), rc .x2 (by decide), r1 .x2 (by decide)]
      rw [mw1 _ (by
        have h1 := (s.getReg .x2 + 120#64); have ha := hsp_hi; have hb := hsp_lo
        intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl <;> (dsimp only; omega)), mc, mu1, if_pos rfl]
    obtain ⟨w2, st_j, pw2, rj, mj⟩ :=
      s54_jmp_safe (tgt := S54_PC_hout_nodem) (CodeAt.sub codeAt_ms_hjoin 10 1 (by decide +kernel)) rfl (by decide) w1 rfl
    obtain ⟨t, st_nm, pt, t10, t11, t12, rnm, mnm⟩ :=
      s54_hout_nodem_safe w2 pw2 ans ((rj .x12).trans ((rld .x12 (by decide)).trans w12))
        ((mj _).trans ((mld _).trans (wh 0 (by decide))))
        ((mj _).trans ((mld _).trans (wh 1 (by decide))))
        ((mj _).trans ((mld _).trans (wh 2 (by decide))))
    refine ⟨13, 16, t, le_rfl, ((hld.trans st_j).trans st_nm).of_eq rfl rfl,
      pt.trans (congrArg (· &&& ~~~1#64) ((rj .x1).trans w1_ra)),
      t10, t11, t12,
      (mnm _).trans ((mj _).trans ((mld _).trans wz8)),
      (mnm _).trans ((mj _).trans ((mld _).trans wz48)),
      (mnm _).trans ((mj _).trans ((mld _).trans wz56)), ?_, ?_, ?_⟩
    · intro r hr
      by_cases h1r : r = .x1
      · subst h1r; exact (rnm .x1 (by decide)).trans ((rj .x1).trans w1_ra)
      · have hrc : r ∉ [Reg.x1] := by simp [h1r]
        exact (rnm.mono (by decide) r hr).trans ((rj r).trans ((rld r hrc).trans
          ((rw1.mono (by decide) r hr).trans ((rc r hrc).trans (r1.mono (by decide) r hr)))))
    · intro a ha
      have hsp0 := ha ((s.getReg .x2 + 120#64).toNat, (s.getReg .x2 + 120#64).toNat + 8) (by simp)
      have ha1 := ha (0x1000, 0x1008) (by simp)
      have ha2 := ha (0x1010, 0x1030) (by simp)
      have ha3 := ha (0x1040, 0x1060) (by simp)
      dsimp only at hsp0 ha1 ha2 ha3
      rw [mnm, mj, mld, mw1 a (by
        intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl <;> assumption), mc, mu1, if_neg]
      rintro rfl; omega
    · simp only [ExecCost.add]; congr 1
  · rintro t ans c ⟨c2, ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩, _, rfl⟩ _
    refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, ?_⟩
    simp [ExecCost.add, s54HjPre.res, h10]
    omega

/-! ### 8. `CODE_ms_append` (12w @ `S54_PC_ms_append`) -/

shrincs_block s54AppSym := symRun { noAlias := true } (CODE_ms_append.take 11) S54_PC_ms_append 16

theorem s54_ms_append_safe (s : MachineState) (hpc : s.pc = S54_PC_ms_append)
    (eb sa n : Nat) (h18 : s.getReg .x18 = 24#64)
    (heb : s.getMem (s.getReg .x9 + 8#64) * s.getReg .x8 + s.getMem (s.getReg .x9) = BitVec.ofNat 64 eb)
    (hsa : s.getReg .x24 = BitVec.ofNat 64 sa) (hn : s.getReg .x25 = BitVec.ofNat 64 n)
    (heb8 : eb % 8 = 0) (heb_hi : eb + 24 * (n + 1) ≤ VM_LO)
    (hsa8 : sa % 8 = 0) (hsa_hi : sa + 8 ≤ VM_LO)
    (hsep : sa + 8 ≤ eb ∨ eb + 24 * (n + 1) ≤ sa)
    (hok0 : safeAccessValid (s.getReg .x9) 8 = true) (hok8 : safeAccessValid (s.getReg .x9 + 8#64) 8 = true) :
    ∃ t, SafeSteps s54KgImage s 12 18 t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x13 = BitVec.ofNat 64 eb ∧
      t.getReg .x25 = BitVec.ofNat 64 (n + 1) ∧
      t.getMem (BitVec.ofNat 64 (eb + 24 * n)) = s.getReg .x10 ∧
      t.getMem (BitVec.ofNat 64 (eb + 24 * n + 8)) = s.getReg .x11 ∧
      t.getMem (BitVec.ofNat 64 (eb + 24 * n + 16)) = s.getReg .x12 ∧
      t.getMem (BitVec.ofNat 64 sa) = BitVec.ofNat 64 (n + 1) ∧
      RegsPreserved [.x5, .x6, .x13, .x25] s t ∧
      MemEqOutside [(eb + 24 * n, eb + 24 * (n + 1)), (sa, sa + 8)] s t := by
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  have hV : VM_LO = 0xf80000 := rfl
  have hdst : (s.getMem (s.getReg .x9 + 8#64) * s.getReg .x8 + s.getMem (s.getReg .x9)) +
      s.getReg .x25 * s.getReg .x18 = BitVec.ofNat 64 (eb + 24 * n) := by
    rw [heb, hn, h18]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_mul, bv_ofNat_toNat_of_lt (by omega),
      bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
    simp only [BitVec.toNat_ofNat]; omega
  have h1 := symRun_safe_sound s54AppSym
    (by have h := CodeAt.sub codeAt_ms_append 0 11 (by decide +kernel); rwa [BitVec.add_zero] at h)
    s hpc (by
      simp only [Result.obligsSafe, s54AppSym.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval,
        BinOp.eval, BitVec.add_zero, hdst, hsa]
      refine ⟨ok_lo hsa8 hsa_hi, ?_, ?_, ?_, hok0, hok8⟩
      · rw [← BitVec.ofNat_add]; exact ok_lo (by omega) (by omega)
      · rw [← BitVec.ofNat_add]; exact ok_lo (by omega) (by omega)
      · exact ok_lo (by omega) (by omega))
  set u := s54AppSym.res.toState s with hu
  have hret := SafeSteps.of_ret codeAt_ms_append 11 rfl u rfl
  have r1 : RegsPreserved [.x5, .x6, .x13, .x25] s u := SymState.regsPreserved rfl s _
  have hne_s : ∀ k, k < 3 → BitVec.ofNat 64 (eb + 24 * n + 8 * k) ≠ BitVec.ofNat 64 sa := by
    intro k hk he
    have := congrArg BitVec.toNat he
    rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this; omega
  have hne_e : ∀ j k, j < 3 → k < 3 → j ≠ k →
      BitVec.ofNat 64 (eb + 24 * n + 8 * j) ≠ BitVec.ofNat 64 (eb + 24 * n + 8 * k) := by
    intro j k hj hk hjk he
    have := congrArg BitVec.toNat he
    rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this; omega
  refine ⟨_, (h1.trans hret).of_eq rfl rfl,
    by change u.getReg .x1 &&& ~~~1#64 = _; rw [r1 .x1 (by decide)],
    by simpa [MachineState.getReg_setPC, hu, Result.toState, SymState.toState_getReg, s54AppSym.res, RegFile.get, E.eval, BinOp.eval] using heb,
    by simp only [MachineState.getReg_setPC, hu, Result.toState, SymState.toState_getReg, s54AppSym.res, RegFile.get, E.eval, BinOp.eval, hn]; exact (BitVec.ofNat_add n 1).symm,
    ?_, ?_, ?_, ?_,
    fun r hr => (MachineState.getReg_setPC ..).trans (r1 r hr), ?_⟩
  · simp only [MachineState.getMem_setPC, hu, Result.toState, SymState.toState_getMem, s54AppSym.res,
      memEval, Addr.eval, E.eval, BinOp.eval, hdst, hsa, BitVec.add_zero]
    rw [if_neg (by simpa using hne_s 0 (by decide)),
      if_neg (by rw [show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, ← BitVec.ofNat_add]; exact hne_e 0 2 (by decide) (by decide) (by decide)),
      if_neg (by rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add]; exact hne_e 0 1 (by decide) (by decide) (by decide)), if_pos trivial]
  · simp only [MachineState.getMem_setPC, hu, Result.toState, SymState.toState_getMem, s54AppSym.res,
      memEval, Addr.eval, E.eval, BinOp.eval, hdst, hsa, BitVec.add_zero]
    rw [if_neg (hne_s 1 (by decide)), if_neg (by rw [show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, ← BitVec.ofNat_add]; exact hne_e 1 2 (by decide) (by decide) (by decide)),
      if_pos (by rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add])]
  · simp only [MachineState.getMem_setPC, hu, Result.toState, SymState.toState_getMem, s54AppSym.res,
      memEval, Addr.eval, E.eval, BinOp.eval, hdst, hsa, BitVec.add_zero]
    rw [if_neg (hne_s 2 (by decide)), if_pos (by rw [show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, ← BitVec.ofNat_add])]
  · simp only [MachineState.getMem_setPC, hu, Result.toState, SymState.toState_getMem, s54AppSym.res,
      memEval, Addr.eval, E.eval, BinOp.eval, hdst, hsa, hn, BitVec.add_zero, if_pos rfl]
    exact (BitVec.ofNat_add n 1).symm
  · intro a ha
    have ha1 := ha (eb + 24 * n, eb + 24 * (n + 1)) (by simp)
    have ha2 := ha (sa, sa + 8) (by simp)
    dsimp only at ha1 ha2
    rw [MachineState.getMem_setPC, hu, Result.toState, SymState.toState_getMem, memEval_eq_of_ne]
    intro kv hkv
    simp only [s54AppSym.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl <;>
      simp only [Addr.eval, E.eval, BinOp.eval, hdst, hsa, BitVec.add_zero]
    · rintro rfl; rw [bv_ofNat_toNat_of_lt (by omega)] at ha2; omega
    · rintro rfl; rw [← BitVec.ofNat_add, bv_ofNat_toNat_of_lt (by omega)] at ha1; omega
    · rintro rfl; rw [← BitVec.ofNat_add, bv_ofNat_toNat_of_lt (by omega)] at ha1; omega
    · rintro rfl; rw [bv_ofNat_toNat_of_lt (by omega)] at ha1; omega

/-! ### 9. `CODE_ms_link` (22w @ `S54_PC_ms_link`) -/

shrincs_block s54Lk0 := symRun {} (CODE_ms_link.take 2) S54_PC_ms_link 4
shrincs_block s54Lk1 := symRun { noAlias := true } ((CODE_ms_link.drop 3).take 9) (S54_PC_ms_link + 12#64) 14
shrincs_block s54Lk2 := symRun {} ((CODE_ms_link.drop 12).take 1) (S54_PC_ms_link + 48#64) 4
shrincs_block s54Lk3 := symRun {} ((CODE_ms_link.drop 14).take 7) (S54_PC_ms_link + 56#64) 12

private theorem alignToDword_add4 {a : Nat} (ha : a % 8 = 0) (hlt : a + 8 < 2 ^ 64) :
    alignToDword (BitVec.ofNat 64 a + 4#64) = BitVec.ofNat 64 a := by
  apply BitVec.eq_of_toNat_eq
  rw [alignToDword_toNat, BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega),
    show (4#64 : Word).toNat = 4 from rfl, Nat.mod_eq_of_lt (by omega)]
  omega

private theorem byteOffset_add4_div4 {a : Nat} (ha : a % 8 = 0) (hlt : a + 8 < 2 ^ 64) :
    byteOffset (BitVec.ofNat 64 a + 4#64) / 4 = 1 := by
  unfold byteOffset
  rw [BitVec.toNat_and, BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega),
    show (4#64 : Word).toNat = 4 from rfl, Nat.mod_eq_of_lt (by omega),
    show (7#64 : Word).toNat = 7 from rfl, Nat.and_two_pow_sub_one_eq_mod _ 3]
  omega

theorem s54_ms_link_safe (s : MachineState) (hpc : s.pc = S54_PC_ms_link)
    (i j f eb bktBase m k sh : Nat) (v : Node)
    (hi : i < 2 ^ 64) (hj : j + 1 < 2 ^ 16) (hf : f = 32 ∨ f = 48)
    (hm1 : 1 ≤ m) (hm20 : m ≤ 2 ^ 20) (hk_lt : k < m) (hsh : sh < 64)
    (hs0 : s.getReg .x8 = BitVec.ofNat 64 i) (hs2 : s.getReg .x18 = 24#64)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 j) (ha3 : s.getReg .x13 = BitVec.ofNat 64 eb)
    (ha4 : s.getReg .x14 = BitVec.ofNat 64 f)
    (ht6 : s.getReg .x31 = 0#64 ∨ s.getReg .x31 = BitVec.ofNat 64 (m + k * 2 ^ 32))
    (hz : s.getReg .x31 = 0#64 → m = 1) (hnz : s.getReg .x31 ≠ 0#64 → k = 2 ^ 64 % m)
    (hsh_val : s.getMem (s.getReg .x9 + 40#64) = BitVec.ofNat 64 sh)
    (hsh_ok : safeAccessValid (s.getReg .x9 + 40#64) 8 = true)
    (hbkt : (BitVec.ofNat 64 i <<< sh) + s.getReg .x15 = BitVec.ofNat 64 bktBase)
    (heb8 : eb % 8 = 0) (heb_hi : eb + 24 * (j + 1) ≤ VM_LO)
    (hb8 : bktBase % 8 = 0) (hb_hi : bktBase + 8 * m ≤ VM_LO)
    (hv0 : s.getMem (BitVec.ofNat 64 (eb + 24 * j)) = nodeLo0 v)
    (hv1 : s.getMem (BitVec.ofNat 64 (eb + 24 * j + 8)) = nodeLo1 v) (hvhi : nodeHiBit v = 0)
    (hcur : let x := v.toNat % m
      ∃ hd tl, hd < 2 ^ 16 ∧ tl < 2 ^ 16 ∧
        s.getMem (BitVec.ofNat 64 (bktBase + 8 * x)) = BitVec.ofNat 64 (hd + tl * 2 ^ 32) ∧
        (0 < tl → eb + 24 * tl ≤ VM_LO ∧ (eb + 24 * tl ≤ bktBase ∨ bktBase + 8 * m ≤ eb))) :
    let x := v.toNat % m
    let bA := bktBase + 8 * x
    let tl := (s.getMem (BitVec.ofNat 64 bA)).toNat / 2 ^ 32
    ∃ t kst cyc, kst ≤ 35 ∧ cyc ≤ 64 ∧ SafeSteps s54KgImage s kst cyc t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x30 = BitVec.ofNat 64 (8 * x) ∧
      t.getMem (BitVec.ofNat 64 bA) =
        (if tl = 0 then BitVec.ofNat 64 ((j + 1) + (j + 1) * 2 ^ 32)
         else BitVec.ofNat 64 ((s.getMem (BitVec.ofNat 64 bA)).toNat % 2 ^ 32 + (j + 1) * 2 ^ 32)) ∧
      (0 < tl → t.getMem (BitVec.ofNat 64 (eb + 24 * (tl - 1) + 16)) =
        s.getMem (BitVec.ofNat 64 (eb + 24 * (tl - 1) + 16)) ||| (BitVec.ofNat 64 (j + 1) <<< f)) ∧
      RegsPreserved [.x5, .x6, .x7, .x10, .x28, .x29, .x30] s t ∧
      MemEqOutside ((bA, bA + 8) :: if 0 < tl then [(eb + 24 * (tl - 1) + 16, eb + 24 * (tl - 1) + 24)] else []) s t := by
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  have hV : VM_LO = 0xf80000 := rfl
  have h0 := symRun_safe_sound s54Lk0
    (by have h := CodeAt.sub codeAt_ms_link 0 2 (by decide +kernel); rwa [BitVec.add_zero] at h)
    s hpc trivial
  set u0 := s54Lk0.res.toState s with hu0
  have r0 : RegsPreserved [.x5] s u0 := SymState.regsPreserved rfl s _
  have m0 : ∀ a, u0.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have u0_t0 : u0.getReg .x5 = BitVec.ofNat 64 (eb + 24 * j) := by
    simp only [hu0, Result.toState, SymState.toState_getReg, s54Lk0.res, RegFile.get, E.eval, BinOp.eval,
      ha3, ha0, hs2]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_mul, bv_ofNat_toNat_of_lt (by omega),
      bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
    simp only [BitVec.toNat_ofNat]; omega
  obtain ⟨u1, st_c, pu1, rt2, rt2_a, rc, mc⟩ :=
    s54_call_t2_safe (tgt := S54_PC_ms_res) (CodeAt.sub codeAt_ms_link 2 1 (by decide +kernel)) rfl (by decide) u0 rfl
  obtain ⟨u2, krs, crs, hkrs, hcrs, st_rs, pu2, u2_t5, rrs, mrs⟩ :=
    s54_ms_res_safe u1 pu1 (eb + 24 * j) m k v hm1 hm20 hk_lt (by omega) (by omega)
      ((rc .x5 (by decide)).trans u0_t0)
      (by rw [rc .x31 (by decide), r0 .x31 (by decide)]; exact ht6)
      (fun h => hz (by rwa [rc .x31 (by decide), r0 .x31 (by decide)] at h))
      (fun h => hnz (by rwa [rc .x31 (by decide), r0 .x31 (by decide)] at h))
      (by rw [mc, m0]; exact hv0) (by rw [mc, m0]; exact hv1) hvhi
  have pu2' : u2.pc = S54_PC_ms_link + 12#64 := by rw [pu2, rt2_a]; decide
  have r02 : RegsPreserved [.x5, .x6, .x7, .x28, .x29, .x30] s u2 :=
    (r0.trans rc (c := [.x5, .x7]) (by decide) (by decide)).trans rrs (by decide) (by decide)
  have m02 : ∀ a, u2.getMem a = s.getMem a := fun a => (mrs a).trans ((mc a).trans (m0 a))
  set x := v.toNat % m with hx_def
  have hx_lt : x < m := Nat.mod_lt _ hm1
  have hbA_eq : (u2.getReg .x8 <<< ((u2.getMem (u2.getReg .x9 + 40#64)).toNat % 64)) +
      u2.getReg .x15 + u2.getReg .x30 = BitVec.ofNat 64 (bktBase + 8 * x) := by
    rw [r02 .x8 (by decide), hs0, r02 .x9 (by decide), m02, hsh_val, bv_ofNat_toNat_of_lt (by omega),
      Nat.mod_eq_of_lt hsh, r02 .x15 (by decide), hbkt, u2_t5, ← BitVec.ofNat_add]
  obtain ⟨hd, tl, hhd, htl, hmemB, htl_hi⟩ := hcur
  have hmemB' : s.getMem (BitVec.ofNat 64 (bktBase + 8 * x)) = BitVec.ofNat 64 (hd + tl * 2 ^ 32) := hmemB
  have htl_eq : (s.getMem (BitVec.ofNat 64 (bktBase + 8 * x))).toNat / 2 ^ 32 = tl := by
    rw [hmemB', bv_ofNat_toNat_of_lt (by omega)]; omega
  have hhd_eq : (s.getMem (BitVec.ofNat 64 (bktBase + 8 * x))).toNat % 2 ^ 32 = hd := by
    rw [hmemB', bv_ofNat_toNat_of_lt (by omega)]; omega
  have h1 := symRun_safe_sound s54Lk1 (CodeAt.sub codeAt_ms_link 3 9 (by decide +kernel)) u2 pu2' (by
    simp only [Result.obligsSafe, s54Lk1.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BinOp.eval,
      hbA_eq, show signExtend12 40#12 = 40#64 from rfl]
    have h4 : BitVec.ofNat 64 (bktBase + 8 * x) + 4#64 = BitVec.ofNat 64 (bktBase + 8 * x + 4) :=
      (BitVec.ofNat_add ..).symm
    repeat (first
      | (rw [r02 .x9 (by decide)]; exact hsh_ok)
      | (rw [h4]; exact ok_sub_lo (by omega) (by omega))
      | (rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
      | refine ⟨?_, ?_⟩))
  set u3 := s54Lk1.res.toState u2 with hu3
  have r1 : RegsPreserved [.x5, .x6, .x10, .x28] u2 u3 := SymState.regsPreserved rfl u2 _
  have hal4 : alignToDword (BitVec.ofNat 64 (bktBase + 8 * x) + 4#64) = BitVec.ofNat 64 (bktBase + 8 * x) :=
    alignToDword_add4 (by omega) (by omega)
  have hbo4 : byteOffset (BitVec.ofNat 64 (bktBase + 8 * x) + 4#64) / 4 = 1 :=
    byteOffset_add4_div4 (by omega) (by omega)
  have u3_t3 : u3.getReg .x28 = BitVec.ofNat 64 tl := by
    simp only [hu3, Result.toState, SymState.toState_getReg, s54Lk1.res, RegFile.get, E.eval, BinOp.eval,
      UnOp.eval, LoadKind.fromWord, BitVec.add_zero, show signExtend12 40#12 = 40#64 from rfl, hbA_eq,
      hal4, hbo4]
    rw [m02, hmemB']
    exact extractWord32_1_ofNat (a := hd) (b := tl) (by omega) (by omega)
  have u3_mem : ∀ a, u3.getMem a =
      if a = BitVec.ofNat 64 (bktBase + 8 * x) then BitVec.ofNat 64 (hd + (j + 1) * 2 ^ 32)
      else s.getMem a := by
    intro a
    simp only [hu3, Result.toState, SymState.toState_getMem, s54Lk1.res, memEval, Addr.eval, E.eval,
      BinOp.eval, BitVec.add_zero, StoreKind.merge, show signExtend12 40#12 = 40#64 from rfl, hbA_eq,
      hal4, hbo4, r02 .x10 (by decide), ha0]
    rw [m02]
    split_ifs with ha
    · rw [hmemB', ← BitVec.ofNat_add]; exact replaceWord32_1_ofNat (by omega) (by omega) (by omega)
    · exact m02 a
  have hl0s : s54Lk0.res.steps ≤ 2 := by decide
  have hl0c : s54Lk0.res.cycles ≤ 6 := by decide
  have hl1s : s54Lk1.res.steps ≤ 9 := by decide
  have hl1c : s54Lk1.res.cycles ≤ 12 := by decide
  by_cases htl0 : tl = 0
  · have pu3 : u3.pc = S54_PC_ms_link + 48#64 := by
      simp only [hu3, Result.toState, SymState.toState_pc, s54Lk1.res, E.eval, BinOp.eval, CmpOp.eval,
        UnOp.eval, LoadKind.fromWord, BitVec.add_zero, show signExtend12 40#12 = 40#64 from rfl, hbA_eq,
        hal4, hbo4]
      rw [m02, hmemB', extractWord32_1_ofNat (a := hd) (b := tl) (by omega) (by omega), htl0]
      rfl
    have h2 := symRun_safe_sound s54Lk2 (CodeAt.sub codeAt_ms_link 12 1 (by decide +kernel)) u3 pu3 (by
      simp only [Result.obligsSafe, s54Lk2.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval,
        BinOp.eval, BitVec.add_zero]
      have u3_t1 : u3.getReg .x6 = BitVec.ofNat 64 (bktBase + 8 * x) := by
        simp only [hu3, Result.toState, SymState.toState_getReg, s54Lk1.res, RegFile.get, E.eval,
          BinOp.eval, show signExtend12 40#12 = 40#64 from rfl, hbA_eq]
      rw [u3_t1]
      exact ⟨by rw [bv_ofNat_toNat_of_lt (by omega)]; omega, ok_sub_lo (by omega) (by omega)⟩)
    set u4 := s54Lk2.res.toState u3 with hu4
    have hret := SafeSteps.of_ret codeAt_ms_link 13 rfl u4 rfl
    have r2 : RegsPreserved [] u3 u4 := SymState.regsPreserved rfl u3 _
    have hl2s : s54Lk2.res.steps ≤ 1 := by decide
    have hl2c : s54Lk2.res.cycles ≤ 1 := by decide
    refine ⟨_, s54Lk0.res.steps + 1 + krs + s54Lk1.res.steps + s54Lk2.res.steps + 1,
      s54Lk0.res.cycles + 1 + crs + s54Lk1.res.cycles + s54Lk2.res.cycles + 1, by omega, by omega,
      ((((h0.trans st_c).trans st_rs).trans h1).trans h2).trans hret,
      ?_, ?_, ?_, fun h => absurd h (by omega), ?_, ?_⟩
    · change u4.getReg .x1 &&& ~~~1#64 = _
      rw [r2 .x1 (by decide), r1 .x1 (by decide), r02 .x1 (by decide)]
    · rw [MachineState.getReg_setPC, r2 .x30 (by decide), r1 .x30 (by decide), u2_t5]
    · rw [htl_eq, if_pos htl0]
      simp only [MachineState.getMem_setPC, hu4, Result.toState, SymState.toState_getMem, s54Lk2.res,
        memEval, Addr.eval, E.eval, BinOp.eval, StoreKind.merge, BitVec.add_zero]
      have u3_t1 : u3.getReg .x6 = BitVec.ofNat 64 (bktBase + 8 * x) := by
        simp only [hu3, Result.toState, SymState.toState_getReg, s54Lk1.res, RegFile.get, E.eval,
          BinOp.eval, show signExtend12 40#12 = 40#64 from rfl, hbA_eq]
      have u3_a0 : u3.getReg .x10 = BitVec.ofNat 64 (j + 1) := by
        simp only [hu3, Result.toState, SymState.toState_getReg, s54Lk1.res, RegFile.get, E.eval,
          BinOp.eval, r02 .x10 (by decide), ha0]; exact (BitVec.ofNat_add j 1).symm
      rw [u3_t1, u3_a0, if_pos rfl, u3_mem, if_pos rfl]
      exact replaceWord32_0_ofNat (by omega) (by omega) (by omega)
    · intro r hr; rw [MachineState.getReg_setPC]
      exact (r2.mono (by decide) r hr).trans ((r1.mono (by decide) r hr).trans (r02.mono (by decide) r hr))
    · intro a ha
      have haB := ha (bktBase + 8 * x, bktBase + 8 * x + 8) (by simp)
      dsimp only at haB
      have hneB : a ≠ BitVec.ofNat 64 (bktBase + 8 * x) := by
        rintro rfl; rw [bv_ofNat_toNat_of_lt (by omega)] at haB; omega
      have u3_t1 : u3.getReg .x6 = BitVec.ofNat 64 (bktBase + 8 * x) := by
        simp only [hu3, Result.toState, SymState.toState_getReg, s54Lk1.res, RegFile.get, E.eval,
          BinOp.eval, show signExtend12 40#12 = 40#64 from rfl, hbA_eq]
      simp only [MachineState.getMem_setPC, hu4, Result.toState, SymState.toState_getMem, s54Lk2.res,
        memEval, Addr.eval, E.eval, u3_t1, BitVec.add_zero, if_neg hneB, u3_mem]
  · have htl_pos : 0 < tl := by omega
    have hne0 : BitVec.ofNat 64 tl ≠ 0#64 := fun he => by
      have := congrArg BitVec.toNat he; rw [bv_ofNat_toNat_of_lt (by omega)] at this; simp at this; omega
    have pu3 : u3.pc = S54_PC_ms_link + 56#64 := by
      simp only [hu3, Result.toState, SymState.toState_pc, s54Lk1.res, E.eval, BinOp.eval, CmpOp.eval,
        UnOp.eval, LoadKind.fromWord, BitVec.add_zero, show signExtend12 40#12 = 40#64 from rfl, hbA_eq,
        hal4, hbo4]
      rw [m02, hmemB', extractWord32_1_ofNat (a := hd) (b := tl) (by omega) (by omega)]
      simp only [bne_iff_ne, ne_eq, hne0, not_false_eq_true, ite_true]
      rfl
    have he_tl : u3.getReg .x13 + (u3.getReg .x28 + 18446744073709551615#64) * u3.getReg .x18 =
        BitVec.ofNat 64 (eb + 24 * (tl - 1)) := by
      rw [r1 .x13 (by decide), r02 .x13 (by decide), ha3, r1 .x18 (by decide), r02 .x18 (by decide),
        hs2, u3_t3]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega),
        bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
      simp only [BitVec.toNat_ofNat]; omega
    have ⟨htl_hi', htl_sep⟩ := htl_hi htl_pos
    have hne_eb_bA : BitVec.ofNat 64 (eb + 24 * (tl - 1) + 16) ≠ BitVec.ofNat 64 (bktBase + 8 * x) := by
      intro heq
      have htn := congrArg BitVec.toNat heq
      rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at htn
      omega
    have h3 := symRun_safe_sound s54Lk3 (CodeAt.sub codeAt_ms_link 14 7 (by decide +kernel)) u3 pu3 (by
      simp only [Result.obligsSafe, s54Lk3.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval,
        BinOp.eval, he_tl, show signExtend12 16#12 = 16#64 from rfl]
      rw [← BitVec.ofNat_add]
      repeat (first | exact ok_lo (by omega) (by omega) | refine ⟨?_, ?_⟩))
    set u4 := s54Lk3.res.toState u3 with hu4
    have hret := SafeSteps.of_ret codeAt_ms_link 21 rfl u4 rfl
    have r3 : RegsPreserved [.x5, .x10, .x28] u3 u4 := SymState.regsPreserved rfl u3 _
    have u3_a0 : u3.getReg .x10 = BitVec.ofNat 64 (j + 1) := by
      simp only [hu3, Result.toState, SymState.toState_getReg, s54Lk1.res, RegFile.get, E.eval,
        BinOp.eval, r02 .x10 (by decide), ha0]; exact (BitVec.ofNat_add j 1).symm
    have hl3s : s54Lk3.res.steps ≤ 7 := by decide
    have hl3c : s54Lk3.res.cycles ≤ 10 := by decide
    refine ⟨_, s54Lk0.res.steps + 1 + krs + s54Lk1.res.steps + s54Lk3.res.steps + 1,
      s54Lk0.res.cycles + 1 + crs + s54Lk1.res.cycles + s54Lk3.res.cycles + 1, by omega, by omega,
      ((((h0.trans st_c).trans st_rs).trans h1).trans h3).trans hret,
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · change u4.getReg .x1 &&& ~~~1#64 = _
      rw [r3 .x1 (by decide), r1 .x1 (by decide), r02 .x1 (by decide)]
    · rw [MachineState.getReg_setPC, r3 .x30 (by decide), r1 .x30 (by decide), u2_t5]
    · rw [htl_eq, hhd_eq, if_neg htl0]
      simp only [MachineState.getMem_setPC, hu4, Result.toState, SymState.toState_getMem, s54Lk3.res,
        memEval, Addr.eval, E.eval, BinOp.eval, he_tl, show signExtend12 16#12 = 16#64 from rfl,
        ← BitVec.ofNat_add]
      rw [if_neg hne_eb_bA.symm, u3_mem, if_pos rfl]
    · intro _
      rw [htl_eq]
      simp only [MachineState.getMem_setPC, hu4, Result.toState, SymState.toState_getMem, s54Lk3.res,
        memEval, Addr.eval, E.eval, BinOp.eval, he_tl, show signExtend12 16#12 = 16#64 from rfl,
        ← BitVec.ofNat_add, if_pos rfl, u3_a0, r1 .x14 (by decide), r02 .x14 (by decide), ha4]
      rw [bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega), u3_mem, if_neg hne_eb_bA, if_pos trivial]
    · intro r hr; rw [MachineState.getReg_setPC]
      exact (r3.mono (by decide) r hr).trans ((r1.mono (by decide) r hr).trans (r02.mono (by decide) r hr))
    · intro a ha
      have haB := ha (bktBase + 8 * x, bktBase + 8 * x + 8) (by simp)
      have haE := ha (eb + 24 * (tl - 1) + 16, eb + 24 * (tl - 1) + 24) (by rw [htl_eq, if_pos htl_pos]; simp)
      dsimp only at haB haE
      simp only [MachineState.getMem_setPC, hu4, Result.toState, SymState.toState_getMem, s54Lk3.res,
        memEval, Addr.eval, E.eval, BinOp.eval, he_tl, show signExtend12 16#12 = 16#64 from rfl,
        ← BitVec.ofNat_add]
      rw [if_neg (by rintro rfl; rw [bv_ofNat_toNat_of_lt (by omega)] at haE; omega), u3_mem,
        if_neg (by rintro rfl; rw [bv_ofNat_toNat_of_lt (by omega)] at haB; omega)]

/-! ### 10. `CODE_ms_mark` (24w @ `S54_PC_ms_mark`, `lhu`/`s2 = 24`) -/

shrincs_block s54MkPre0 := symRun {} (CODE_ms_mark.take 1) S54_PC_ms_mark 4
shrincs_block s54MkPre1 := symRun {} ((CODE_ms_mark.drop 2).take 7) (S54_PC_ms_mark + 8#64) 12
shrincs_block s54MkChk := symRun {} ((CODE_ms_mark.drop 9).take 1) (S54_PC_ms_mark + 36#64) 4
shrincs_block s54MkBody := symRun { noAlias := true } ((CODE_ms_mark.drop 10).take 13) (S54_PC_ms_mark + 40#64) 20

/-- Loop invariant for `CODE_ms_mark`: walks chain `l` in `0x172000`, setting
`0x124000 + 8 * ri(e)` to `if flag = 0 then 0 else e + 1`. -/
def MarkChain (s : MachineState) (eb : Nat) : List Nat → Prop
  | [] => True
  | e :: rest =>
      s.getMem (BitVec.ofNat 64 (0x172000 + 8 * e)) = BitVec.ofNat 64 (hd1 rest) ∧
      MarkChain s eb rest

private theorem s54_ms_mark_loop_safe (eb m : Nat) (flag : Word)
    (heb8 : eb % 8 = 0) (heb_lo : 0x190000 ≤ eb) (heb_hi : eb + 24 * m ≤ VM_LO) (hm : m < 2 ^ 16) :
    ∀ (l : List Nat) (s : MachineState),
      s.pc = S54_PC_ms_mark + 36#64 →
      s.getReg .x5 = BitVec.ofNat 64 (hd1 l) →
      s.getReg .x13 = BitVec.ofNat 64 eb →
      s.getReg .x14 = flag →
      s.getReg .x18 = 24#64 →
      s.getReg .x31 = 0x124000#64 →
      (∀ e ∈ l, e < m) →
      l.Nodup →
      (∀ e ∈ l, (s.getMem (BitVec.ofNat 64 (eb + 24 * e + 16))).toNat / 2 ^ 16 % 2 ^ 16 < 6144) →
      MarkChain s eb l →
      ∃ t k cyc, k ≤ 14 * l.length + 2 ∧ cyc ≤ 17 * l.length + 2 ∧
        SafeSteps s54KgImage s k cyc t ∧
        t.pc = s.getReg .x1 &&& ~~~1#64 ∧
        RegsPreserved [.x5, .x6, .x7, .x28, .x29] s t ∧
        (∀ a : Word,
          (∀ e ∈ l, a ≠ BitVec.ofNat 64 (0x124000 + 8 * ((s.getMem (BitVec.ofNat 64 (eb + 24 * e + 16))).toNat / 2 ^ 16 % 2 ^ 16))) →
          t.getMem a = s.getMem a) ∧
        (∀ e ∈ l,
          let ri := (s.getMem (BitVec.ofNat 64 (eb + 24 * e + 16))).toNat / 2 ^ 16 % 2 ^ 16
          (∀ e' ∈ l, e' ≠ e → (s.getMem (BitVec.ofNat 64 (eb + 24 * e' + 16))).toNat / 2 ^ 16 % 2 ^ 16 ≠ ri) →
          t.getMem (BitVec.ofNat 64 (0x124000 + 8 * ri)) = (BitVec.ofNat 64 (e + 1) &&& flag)) := by
  intro l
  induction l with
  | nil =>
    intro s hpc h5 _ _ _ _ _ _ _ _
    have h1 := symRun_safe_sound s54MkChk (CodeAt.sub codeAt_ms_mark 9 1 (by decide +kernel)) s hpc trivial
    set u := s54MkChk.res.toState s with hu
    have pu : u.pc = S54_PC_ms_mark + BitVec.ofNat 64 (4 * 23) := by
      simp only [hu, Result.toState, SymState.toState_pc, s54MkChk.res, E.eval, CmpOp.eval, h5]; rfl
    have hret := SafeSteps.of_ret codeAt_ms_mark 23 rfl u pu
    have ru1 : RegsPreserved [] s u := SymState.regsPreserved rfl s _
    refine ⟨_, 2, 2, by omega, by omega, (h1.trans hret).of_eq rfl rfl,
      by change u.getReg .x1 &&& ~~~1#64 = _; rw [ru1 .x1 (by simp)],
      fun r _ => (MachineState.getReg_setPC ..).trans (ru1 r (by simp)),
      fun a _ => (MachineState.getMem_setPC ..).trans (SymState.memEq_of_nil rfl s _ a),
      fun _ h => nomatch h⟩
  | cons e rest ih =>
    intro s hpc h5 h13 h14 h18 h31 hlt hnd hri_all ⟨hnxt, hch⟩
    obtain ⟨he_notin, hnd_rest⟩ := List.nodup_cons.mp hnd
    have he : e < m := hlt e (List.mem_cons_self ..)
    have hri_lt : (s.getMem (BitVec.ofNat 64 (eb + 24 * e + 16))).toNat / 2 ^ 16 % 2 ^ 16 < 6144 :=
      hri_all e (List.mem_cons_self ..)
    have h1 := symRun_safe_sound s54MkChk (CodeAt.sub codeAt_ms_mark 9 1 (by decide +kernel)) s hpc trivial
    set u := s54MkChk.res.toState s with hu
    have hne0 : BitVec.ofNat 64 (e + 1) ≠ 0#64 := fun h => by
      have := congrArg BitVec.toNat h; rw [bv_ofNat_toNat_of_lt (by omega)] at this; simp at this
    have pu : u.pc = S54_PC_ms_mark + 40#64 := by
      simp only [hu, Result.toState, SymState.toState_pc, s54MkChk.res, E.eval, CmpOp.eval, h5, hd1,
        beq_iff_eq, hne0, ite_false]
      rfl
    have ru : ∀ r, u.getReg r = s.getReg r := fun r => SymState.regsPreserved (clob := []) rfl s _ r (by simp)
    have mu : ∀ a, u.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
    have hM : MEMORY_BYTES = 2 ^ 24 := rfl
    have hV : VM_LO = 0xf80000 := rfl
    have he_addr : u.getReg .x13 + (u.getReg .x5 + 18446744073709551615#64) * u.getReg .x18 =
        BitVec.ofNat 64 (eb + 24 * e) := by
      rw [ru, ru, ru, h13, h5, h18, hd1]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega),
        bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
      simp only [BitVec.toNat_ofNat]; omega
    set ri := (s.getMem (BitVec.ofNat 64 (eb + 24 * e + 16))).toNat / 2 ^ 16 % 2 ^ 16 with hri_def
    have hri_eq : ((extractHalfword (u.getMem (BitVec.ofNat 64 (eb + 24 * e) + 16#64)) 1).zeroExtend 64) =
        BitVec.ofNat 64 ri := by
      apply BitVec.eq_of_toNat_eq
      rw [extractHalfword_zeroExtend_toNat, show (16#64 : Word) = BitVec.ofNat 64 16 from rfl,
        ← BitVec.ofNat_add, mu, bv_ofNat_toNat_of_lt (by omega)]
    have hri_dst : u.getReg .x31 + (BitVec.ofNat 64 ri <<< 3) = BitVec.ofNat 64 (0x124000 + 8 * ri) := by
      rw [ru, h31, bv_shl_ofNat_64 (by decide) (by omega), ← BitVec.ofNat_add]; congr 1; omega
    have hhn_addr : 0x172000#64 + ((u.getReg .x5 + 18446744073709551615#64) <<< 3) =
        BitVec.ofNat 64 (0x172000 + 8 * e) := by
      rw [ru, h5, hd1]
      have hsub : BitVec.ofNat 64 (e + 1) + 18446744073709551615#64 = BitVec.ofNat 64 e := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
        simp only [BitVec.toNat_ofNat]; omega
      rw [hsub, bv_shl_ofNat_64 (by decide) (by omega), ← BitVec.ofNat_add]; congr 1; omega
    have hhn_addr' : ((u.getReg .x5 + 18446744073709551615#64) <<< 3) + 0x172000#64 =
        BitVec.ofNat 64 (0x172000 + 8 * e) := by
      rw [BitVec.add_comm]; exact hhn_addr
    have h2 := symRun_safe_sound s54MkBody (CodeAt.sub codeAt_ms_mark 10 13 (by decide +kernel)) u pu (by
      simp only [Result.obligsSafe, s54MkBody.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval,
        BinOp.eval, UnOp.eval, LoadKind.fromWord, show (3#64 : Word).toNat % 64 = 3 from rfl,
        show (2 / 2 : Nat) = 1 from rfl,
        BitVec.add_zero, show (16#64 : Word) = BitVec.ofNat 64 16 from rfl,
        he_addr, hri_eq, hri_dst, hhn_addr, hhn_addr']
      refine ⟨?_, ok_lo (by omega) (by omega), ok_lo (by omega) (by omega), ?_, ?_⟩
      · intro heq; have := congrArg BitVec.toNat heq
        rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this; omega
      · rw [bv_ofNat_toNat_of_lt (by omega)]; omega
      · rw [← BitVec.ofNat_add]; exact ok_sub_lo (by omega) (by omega))
    set v := s54MkBody.res.toState u with hv
    have rv : RegsPreserved [.x5, .x6, .x7, .x28, .x29] u v := SymState.regsPreserved rfl u _
    have mv : ∀ a, v.getMem a =
        if a = BitVec.ofNat 64 (0x124000 + 8 * ri) then (BitVec.ofNat 64 (e + 1) &&& flag)
        else s.getMem a := by
      intro a
      simp only [hv, Result.toState, SymState.toState_getMem, s54MkBody.res, memEval, Addr.eval, E.eval,
        BinOp.eval, UnOp.eval, LoadKind.fromWord, show (3#64 : Word).toNat % 64 = 3 from rfl,
        show (2 / 2 : Nat) = 1 from rfl,
        BitVec.add_zero, show (16#64 : Word) = BitVec.ofNat 64 16 from rfl]
      rw [he_addr, hri_eq, hri_dst]
      simp only [ru, mu]
      rw [h5, hd1, h14]
    have hv_eb : ∀ x < m, v.getMem (BitVec.ofNat 64 (eb + 24 * x + 16)) = s.getMem (BitVec.ofNat 64 (eb + 24 * x + 16)) := by
      intro x hx; rw [mv, if_neg]; intro heq
      have := congrArg BitVec.toNat heq
      rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this; omega
    have hv5 : v.getReg .x5 = BitVec.ofNat 64 (hd1 rest) := by
      simp only [hv, Result.toState, SymState.toState_getReg, s54MkBody.res, RegFile.get, E.eval,
        BinOp.eval, show (3#64 : Word).toNat % 64 = 3 from rfl, hhn_addr', mu]; exact hnxt
    have hch_v : MarkChain v eb rest := by
      have aux : ∀ r, (∀ x ∈ r, x < m) → MarkChain s eb r → MarkChain v eb r := by
        intro r; induction r with
        | nil => intros; trivial
        | cons y ys ihy =>
          intro hyl ⟨hy1, hy2⟩
          have hy := hyl y (List.mem_cons_self ..)
          refine ⟨?_, ihy (fun z hz => hyl z (List.mem_cons_of_mem _ hz)) hy2⟩
          rw [mv, if_neg]; exact hy1
          intro heq; have := congrArg BitVec.toNat heq
          rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this; omega
      exact aux rest (fun x hx => hlt x (List.mem_cons_of_mem _ hx)) hch
    obtain ⟨t, k', c', hk', hc', st', pt, rt, mt, hm_t⟩ :=
      ih v rfl hv5 ((rv .x13 (by decide)).trans ((ru _).trans h13))
        ((rv .x14 (by decide)).trans ((ru _).trans h14))
        ((rv .x18 (by decide)).trans ((ru _).trans h18))
        ((rv .x31 (by decide)).trans ((ru _).trans h31))
        (fun x hx => hlt x (List.mem_cons_of_mem _ hx)) hnd_rest
        (fun x hx => by rw [hv_eb x (hlt x (List.mem_cons_of_mem _ hx))]; exact hri_all x (List.mem_cons_of_mem _ hx))
        hch_v
    have hchk_s : s54MkChk.res.steps ≤ 1 := by decide
    have hchk_c : s54MkChk.res.cycles ≤ 1 := by decide
    have hbody_s : s54MkBody.res.steps ≤ 13 := by decide
    have hbody_c : s54MkBody.res.cycles ≤ 16 := by decide
    refine ⟨t, s54MkChk.res.steps + s54MkBody.res.steps + k',
      s54MkChk.res.cycles + s54MkBody.res.cycles + c', by simp only [List.length_cons] at *; omega,
      by simp only [List.length_cons] at *; omega,
      (h1.trans h2).trans st',
      pt.trans (congrArg (· &&& ~~~1#64) ((rv .x1 (by decide)).trans (ru .x1))),
      fun r hr => (rt r hr).trans ((rv r hr).trans (ru r)), ?_, ?_⟩
    · intro a ha
      rw [mt a (fun x hx => by
        rw [hv_eb x (hlt x (List.mem_cons_of_mem _ hx))]
        exact ha x (List.mem_cons_of_mem _ hx)), mv, if_neg (ha e (List.mem_cons_self ..))]
    · intro x hx
      dsimp only
      intro huniq
      rcases List.mem_cons.mp hx with rfl | hx'
      · rw [mt _ (fun y hy => by
          rw [hv_eb y (hlt y (List.mem_cons_of_mem _ hy))]
          intro heq
          have htn := congrArg BitVec.toNat heq
          have hry := hri_all y (List.mem_cons_of_mem _ hy)
          rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at htn
          have hye : y ≠ x := fun h => he_notin (h ▸ hy)
          exact huniq y (List.mem_cons_of_mem _ hy) hye (by omega)), mv, if_pos rfl]
      · have hmv_x := hv_eb x (hlt x (List.mem_cons_of_mem _ hx'))
        simpa [hmv_x] using hm_t x hx' (fun y hy hne => by
          rw [hv_eb y (hlt y (List.mem_cons_of_mem _ hy)), hmv_x]
          exact huniq y (List.mem_cons_of_mem _ hy) hne)

theorem s54_ms_mark_safe (s : MachineState) (hpc : s.pc = S54_PC_ms_mark)
    (eb m x11 : Nat) (l : List Nat) (a4 : Word)
    (heb8 : eb % 8 = 0) (heb_lo : 0x190000 ≤ eb) (heb_hi : eb + 24 * m ≤ VM_LO)
    (hm : m < 2 ^ 16) (hx11_lo : 1 ≤ x11) (hx11_hi : x11 ≤ 6144)
    (hsp : safeAccessValid (s.getReg .x2 + 120#64) 8 = true)
    (hsp_hi : VM_HI ≤ (s.getReg .x2 + 120#64).toNat)
    (hok0 : safeAccessValid (s.getReg .x9) 8 = true) (hok8 : safeAccessValid (s.getReg .x9 + 8#64) 8 = true)
    (hne0 : s.getReg .x9 ≠ s.getReg .x2 + 120#64) (hne8 : s.getReg .x9 + 8#64 ≠ s.getReg .x2 + 120#64)
    (heb : s.getMem (s.getReg .x9 + 8#64) * s.getReg .x8 + s.getMem (s.getReg .x9) = BitVec.ofNat 64 eb)
    (hs2 : s.getReg .x18 = 24#64) (hs11 : s.getReg .x27 = BitVec.ofNat 64 x11) (ha4 : s.getReg .x14 = a4)
    (hhead : s.getMem (BitVec.ofNat 64 (0x118000 + 8 * (x11 - 1))) = BitVec.ofNat 64 (hd1 l))
    (hlt : ∀ e ∈ l, e < m) (hnodup : l.Nodup)
    (hri_all : ∀ e ∈ l, (s.getMem (BitVec.ofNat 64 (eb + 24 * e + 16))).toNat / 2 ^ 16 % 2 ^ 16 < 6144)
    (hch : MarkChain s eb l) :
    ∃ t k cyc, k ≤ 14 * l.length + 16 ∧ cyc ≤ 17 * l.length + 19 ∧
      SafeSteps s54KgImage s k cyc t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      RegsPreserved [.x5, .x6, .x7, .x13, .x14, .x28, .x29, .x31] s t ∧
      MemEqOutside [((s.getReg .x2 + 120#64).toNat, (s.getReg .x2 + 120#64).toNat + 8),
        (0x124000, 0x130000)] s t ∧
      (∀ e ∈ l,
        let ri := (s.getMem (BitVec.ofNat 64 (eb + 24 * e + 16))).toNat / 2 ^ 16 % 2 ^ 16
        (∀ e' ∈ l, e' ≠ e → (s.getMem (BitVec.ofNat 64 (eb + 24 * e' + 16))).toNat / 2 ^ 16 % 2 ^ 16 ≠ ri) →
        t.getMem (BitVec.ofNat 64 (0x124000 + 8 * ri)) = (BitVec.ofNat 64 (e + 1) &&& (0#64 - a4))) ∧
      (∀ y < 6144,
        (∀ e ∈ l, (s.getMem (BitVec.ofNat 64 (eb + 24 * e + 16))).toNat / 2 ^ 16 % 2 ^ 16 ≠ y) →
        t.getMem (BitVec.ofNat 64 (0x124000 + 8 * y)) = s.getMem (BitVec.ofNat 64 (0x124000 + 8 * y))) := by
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  have hV : VM_LO = 0xf80000 := rfl
  have hH : VM_HI = 0xfc0000 := rfl
  have h1 := symRun_safe_sound s54MkPre0
    (by have h := CodeAt.sub codeAt_ms_mark 0 1 (by decide +kernel); rwa [BitVec.add_zero] at h)
    s hpc (by
      simp only [Result.obligsSafe, s54MkPre0.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval]; exact hsp)
  set u1 := s54MkPre0.res.toState s with hu1
  have r1 : ∀ r, u1.getReg r = s.getReg r := fun r => SymState.regsPreserved (clob := []) rfl s _ r (by simp)
  have m1 : ∀ a, u1.getMem a = if a = s.getReg .x2 + 120#64 then s.getReg .x1 else s.getMem a := by
    intro a; simp only [hu1, Result.toState, SymState.toState_getMem, s54MkPre0.res, memEval, Addr.eval, E.eval]; rfl
  obtain ⟨u2, st_c, pu2, ra2, ra2_a, rc, mc⟩ :=
    s54_call_safe (tgt := S54_PC_ms_base) (CodeAt.sub codeAt_ms_mark 1 1 (by decide +kernel)) rfl (by decide) u1 rfl
  obtain ⟨u3, st_b, pu3, u3_a3, rb, mb⟩ :=
    s54_ms_base_safe u2 pu2
      (by rw [rc .x9 (by decide), r1 .x9]; exact hok0)
      (by rw [rc .x9 (by decide), r1 .x9]; exact hok8)
  have pu3' : u3.pc = S54_PC_ms_mark + 8#64 := by rw [pu3, ra2_a]; decide
  have u3_eb : u3.getReg .x13 = BitVec.ofNat 64 eb := by
    rw [u3_a3, rc .x9 (by decide), rc .x8 (by decide), r1 .x9, r1 .x8, mc, mc, m1, m1,
      if_neg hne8, if_neg hne0]; exact heb
  have hhd_addr' : (u3.getReg .x27 <<< ((3#64 : Word).toNat % 64)) + 0x117ff8#64 =
      BitVec.ofNat 64 (0x118000 + 8 * (x11 - 1)) := by
    rw [rb .x27 (by decide), rc .x27 (by decide), r1 .x27, hs11, show (3#64 : Word).toNat % 64 = 3 from rfl,
      bv_shl_ofNat_64 (by decide) (by omega)]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
    simp only [BitVec.toNat_ofNat]; omega
  have h2 := symRun_safe_sound s54MkPre1 (CodeAt.sub codeAt_ms_mark 2 7 (by decide +kernel)) u3 pu3' (by
    simp only [Result.obligsSafe, s54MkPre1.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval,
      BinOp.eval, rb .x2 (by decide), rc .x2 (by decide), r1 .x2, hhd_addr']
    exact ⟨ok_lo (by omega) (by omega), hsp⟩)
  set u4 := s54MkPre1.res.toState u3 with hu4
  have r2 : RegsPreserved [.x1, .x5, .x6, .x14, .x31] u3 u4 := SymState.regsPreserved rfl u3 _
  have m2 : ∀ a, u4.getMem a = u1.getMem a := fun a =>
    (SymState.memEq_of_nil rfl u3 _ a).trans ((mb a).trans (mc a))
  have hne_sp_lo : ∀ a : Nat, a < VM_LO → BitVec.ofNat 64 a ≠ s.getReg .x2 + 120#64 := by
    intro a ha he; have := congrArg BitVec.toNat he; rw [bv_ofNat_toNat_of_lt (by omega)] at this; omega
  have u4_ra : u4.getReg .x1 = s.getReg .x1 := by
    simp only [hu4, Result.toState, SymState.toState_getReg, s54MkPre1.res, RegFile.get, E.eval,
      BinOp.eval, rb .x2 (by decide), rc .x2 (by decide), r1 .x2, mb, mc, m1, if_pos rfl]
    rfl
  have u4_5 : u4.getReg .x5 = BitVec.ofNat 64 (hd1 l) := by
    simp only [hu4, Result.toState, SymState.toState_getReg, s54MkPre1.res, RegFile.get, E.eval,
      BinOp.eval, hhd_addr', mb, mc]
    rw [m1, if_neg (hne_sp_lo (0x118000 + 8 * (x11 - 1)) (by omega))]; exact hhead
  have u4_14 : u4.getReg .x14 = 0#64 - a4 := by
    simp only [hu4, Result.toState, SymState.toState_getReg, s54MkPre1.res, RegFile.get, E.eval,
      BinOp.eval, rb .x14 (by decide), rc .x14 (by decide), r1 .x14, ha4]
  have u4_eb : ∀ x < m, u4.getMem (BitVec.ofNat 64 (eb + 24 * x + 16)) = s.getMem (BitVec.ofNat 64 (eb + 24 * x + 16)) := by
    intro x hx; rw [m2, m1, if_neg (hne_sp_lo _ (by omega))]
  have hch_u4 : MarkChain u4 eb l := by
    have aux : ∀ r, (∀ x ∈ r, x < m) → MarkChain s eb r → MarkChain u4 eb r := by
      intro r; induction r with
      | nil => intros; trivial
      | cons y ys ihy =>
        intro hyl ⟨hy1, hy2⟩
        have hy := hyl y (List.mem_cons_self ..)
        exact ⟨by rw [m2, m1, if_neg (hne_sp_lo _ (by omega))]; exact hy1,
          ihy (fun z hz => hyl z (List.mem_cons_of_mem _ hz)) hy2⟩
    exact aux l hlt hch
  obtain ⟨t, kl, cl, hkl, hcl, st_l, pt, rl, ml, hmark⟩ :=
    s54_ms_mark_loop_safe eb m (0#64 - a4) heb8 heb_lo heb_hi hm l u4 rfl u4_5
      ((r2 .x13 (by decide)).trans u3_eb) u4_14
      ((r2 .x18 (by decide)).trans ((rb .x18 (by decide)).trans ((rc .x18 (by decide)).trans ((r1 .x18).trans hs2))))
      rfl hlt hnodup (fun e he => by rw [u4_eb e (hlt e he)]; exact hri_all e he) hch_u4
  have hpre0_s : s54MkPre0.res.steps = 1 := rfl
  have hpre0_c : s54MkPre0.res.cycles = 1 := rfl
  have hpre1_s : s54MkPre1.res.steps = 7 := rfl
  have hpre1_c : s54MkPre1.res.cycles = 7 := rfl
  refine ⟨t, 1 + 1 + 5 + 7 + kl, 1 + 1 + 8 + 7 + cl, by omega, by omega,
    ((((h1.trans st_c).trans st_b).trans h2).trans st_l).of_eq rfl rfl,
    pt.trans (congrArg (· &&& ~~~1#64) u4_ra), ?_, ?_, ?_, ?_⟩
  · intro r hr
    by_cases h1r : r = .x1
    · subst h1r; exact (rl .x1 (by decide)).trans u4_ra
    · have rb' : RegsPreserved [.x5, .x6, .x7, .x13, .x14, .x28, .x29, .x31] u2 u3 :=
        rb.mono (by decide)
      have hr2 : r ∉ [Reg.x1, .x5, .x6, .x14, .x31] := by
        intro h; rcases List.mem_cons.mp h with rfl | h
        · exact h1r rfl
        · exact hr (by simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢; rcases h with rfl | rfl | rfl | rfl <;> decide)
      have hrc : r ∉ [Reg.x1] := by simp [h1r]
      exact (rl.mono (by decide) r hr).trans ((r2 r hr2).trans ((rb' r hr).trans ((rc r hrc).trans (r1 r))))
  · intro a ha
    have ha_sp := ha ((s.getReg .x2 + 120#64).toNat, (s.getReg .x2 + 120#64).toNat + 8) (by simp)
    have ha_mk := ha (0x124000, 0x130000) (by simp)
    dsimp only at ha_sp ha_mk
    rw [ml a (fun e he => by
      rw [u4_eb e (hlt e he)]
      have hre := hri_all e he
      rintro rfl; rw [bv_ofNat_toNat_of_lt (by omega)] at ha_mk; omega),
      m2, m1, if_neg (by rintro rfl; omega)]
  · intro e he
    dsimp only
    intro huniq
    have hme := u4_eb e (hlt e he)
    simpa [hme] using hmark e he (fun e' he' hne => by
      rw [u4_eb e' (hlt e' he'), hme]; exact huniq e' he' hne)
  · intro y hy hne
    rw [ml _ (fun e he heq => by
      rw [u4_eb e (hlt e he)] at heq
      have hre := hri_all e he
      have htn := congrArg BitVec.toNat heq
      rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at htn
      exact hne e he (by omega)),
      m2, m1, if_neg (hne_sp_lo _ (by omega))]

/-! ### 11. `CODE_ms_twins` (78w @ `S54_PC_ms_twins`) -/

shrincs_block s54Tw0 := symRun {} (CODE_ms_twins.take 1) S54_PC_ms_twins 4
shrincs_block s54Tw1 := symRun {} ((CODE_ms_twins.drop 2).take 4) (S54_PC_ms_twins + 8#64) 8

theorem s54_ms_twins_safe (s : MachineState) (hpc : s.pc = S54_PC_ms_twins)
    (eb m : Nat) (hm : m ≤ 22528)
    (hsp : safeAccessValid (s.getReg .x2 + 120#64) 8 = true)
    (hsp_hi : VM_HI ≤ (s.getReg .x2 + 120#64).toNat)
    (hok0 : safeAccessValid (s.getReg .x9) 8 = true) (hok8 : safeAccessValid (s.getReg .x9 + 8#64) 8 = true)
    (hne0 : s.getReg .x9 ≠ s.getReg .x2 + 120#64) (hne8 : s.getReg .x9 + 8#64 ≠ s.getReg .x2 + 120#64)
    (heb : s.getMem (s.getReg .x9 + 8#64) * s.getReg .x8 + s.getMem (s.getReg .x9) = BitVec.ofNat 64 eb)
    (hs9 : s.getReg .x25 = BitVec.ofNat 64 m)
    (g : Tw.Geo MS_SA MS_SB eb m) :
    ∃ t k cyc, k ≤ Nat.clog 2 m * (16 * m + 21) + 36 * m + 14 ∧
      cyc ≤ Nat.clog 2 m * (16 * m + 21) + 36 * m + 17 ∧
      SafeSteps s54KgImage s k cyc t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x17 = (if ∃ j < m, Dup (keyAt s eb) m j then 1#64 else 0#64) ∧
      (∀ j < m,
        t.getMem (BitVec.ofNat 64 (eb + 24 * j)) = s.getMem (BitVec.ofNat 64 (eb + 24 * j)) ∧
        t.getMem (BitVec.ofNat 64 (eb + 24 * j + 8)) = s.getMem (BitVec.ofNat 64 (eb + 24 * j + 8)) ∧
        t.getMem (BitVec.ofNat 64 (eb + 24 * j + 16)) =
          if Dup (keyAt s eb) m j then s.getMem (BitVec.ofNat 64 (eb + 24 * j + 16)) ||| Tw.tbit
          else s.getMem (BitVec.ofNat 64 (eb + 24 * j + 16))) ∧
      RegsPreserved leafClob s t ∧
      MemEqOutside [((s.getReg .x2 + 120#64).toNat, (s.getReg .x2 + 120#64).toNat + 8),
        (MS_SA, MS_SA + 8 * m), (MS_SB, MS_SB + 8 * m), (eb, eb + 24 * m)] s t := by
  have h1 := symRun_safe_sound s54Tw0
    (by have h := CodeAt.sub codeAt_ms_twins 0 1 (by decide +kernel); rwa [BitVec.add_zero] at h)
    s hpc (by
      simp only [Result.obligsSafe, s54Tw0.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval]; exact hsp)
  set u1 := s54Tw0.res.toState s with hu1
  have r1 : ∀ r, u1.getReg r = s.getReg r := fun r => SymState.regsPreserved (clob := []) rfl s _ r (by simp)
  have m1 : ∀ a, u1.getMem a = if a = s.getReg .x2 + 120#64 then s.getReg .x1 else s.getMem a := by
    intro a; simp only [hu1, Result.toState, SymState.toState_getMem, s54Tw0.res, memEval, Addr.eval, E.eval]; rfl
  obtain ⟨u2, st_c, pu2, ra2, ra2_a, rc, mc⟩ :=
    s54_call_safe (tgt := S54_PC_ms_base) (CodeAt.sub codeAt_ms_twins 1 1 (by decide +kernel)) rfl (by decide) u1 rfl
  obtain ⟨u3, st_b, pu3, u3_a3, rb, mb⟩ :=
    s54_ms_base_safe u2 pu2
      (by rw [rc .x9 (by decide), r1 .x9]; exact hok0)
      (by rw [rc .x9 (by decide), r1 .x9]; exact hok8)
  have pu3' : u3.pc = S54_PC_ms_twins + 8#64 := by rw [pu3, ra2_a]; decide
  have u3_eb : u3.getReg .x13 = BitVec.ofNat 64 eb := by
    rw [u3_a3, rc .x9 (by decide), rc .x8 (by decide), r1 .x9, r1 .x8, mc, mc, m1, m1,
      if_neg hne8, if_neg hne0]; exact heb
  have h2 := symRun_safe_sound s54Tw1 (CodeAt.sub codeAt_ms_twins 2 4 (by decide +kernel)) u3 pu3' (by
    simp only [Result.obligsSafe, s54Tw1.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval,
      rb .x2 (by decide), rc .x2 (by decide), r1 .x2]
    exact hsp)
  set u4 := s54Tw1.res.toState u3 with hu4
  have r2 : RegsPreserved [.x1, .x10, .x11, .x17] u3 u4 := SymState.regsPreserved rfl u3 _
  have m2 : ∀ a, u4.getMem a = u1.getMem a := fun a =>
    (SymState.memEq_of_nil rfl u3 _ a).trans ((mb a).trans (mc a))
  have u4_ra : u4.getReg .x1 = s.getReg .x1 := by
    simp only [hu4, Result.toState, SymState.toState_getReg, s54Tw1.res, RegFile.get, E.eval,
      BinOp.eval, rb .x2 (by decide), rc .x2 (by decide), r1 .x2, mb, mc, m1, if_pos rfl]
    rfl
  obtain ⟨t, ks, hks, st_s, t17, hmark, pt, r_s, m_s⟩ :=
    Tw.sort_spec codeAt_s54Kg_sort g rfl
      ((r2 .x25 (by decide)).trans ((rb .x25 (by decide)).trans ((rc .x25 (by decide)).trans ((r1 .x25).trans hs9))))
      rfl rfl ((r2 .x13 (by decide)).trans u3_eb) rfl
  have hdup_eq : ∀ j < m, Dup (keyAt u4 eb) m j ↔ Dup (keyAt s eb) m j := by
    have hk : ∀ x < m, keyAt u4 eb x = keyAt s eb x := by
      intro x hx; unfold keyAt
      have heB := g.eB
      have hH : VM_HI = 0xfc0000 := rfl
      have hne1 : BitVec.ofNat 64 (eb + 24 * x) ≠ s.getReg .x2 + 120#64 := by
        intro he; have := congrArg BitVec.toNat he; rw [bv_ofNat_toNat_of_lt (by omega)] at this; omega
      have hne2 : BitVec.ofNat 64 (eb + 24 * x + 8) ≠ s.getReg .x2 + 120#64 := by
        intro he; have := congrArg BitVec.toNat he; rw [bv_ofNat_toNat_of_lt (by omega)] at this; omega
      rw [m2, m2, m1, m1, if_neg hne1, if_neg hne2]
    intro j hj; unfold Dup
    constructor
    · rintro ⟨x, hx, hne, he⟩; exact ⟨x, hx, hne, by rw [← hk x hx, ← hk j hj]; exact he⟩
    · rintro ⟨x, hx, hne, he⟩; exact ⟨x, hx, hne, by rw [hk x hx, hk j hj]; exact he⟩
  have htw0_s : s54Tw0.res.steps = 1 := rfl
  have htw0_c : s54Tw0.res.cycles = 1 := rfl
  have htw1_s : s54Tw1.res.steps = 4 := rfl
  have htw1_c : s54Tw1.res.cycles = 4 := rfl
  refine ⟨t, 1 + 1 + 5 + 4 + ks, 1 + 1 + 8 + 4 + ks, by omega, by omega,
    ((((h1.trans st_c).trans st_b).trans h2).trans st_s).of_eq rfl rfl,
    pt.trans (congrArg (· &&& ~~~1#64) u4_ra), ?_, ?_, ?_, ?_⟩
  · rw [t17]
    by_cases hex : ∃ j < m, Dup (keyAt s eb) m j
    · rw [if_pos hex, if_pos (by obtain ⟨j, hj, hd⟩ := hex; exact ⟨j, hj, (hdup_eq j hj).mpr hd⟩)]
    · rw [if_neg hex, if_neg (by rintro ⟨j, hj, hd⟩; exact hex ⟨j, hj, (hdup_eq j hj).mp hd⟩)]
  · intro j hj
    have heB := g.eB
    have hH : VM_HI = 0xfc0000 := rfl
    have hne : ∀ k < 3, BitVec.ofNat 64 (eb + 24 * j + 8 * k) ≠ s.getReg .x2 + 120#64 := by
      intro k hk he; have := congrArg BitVec.toNat he; rw [bv_ofNat_toNat_of_lt (by omega)] at this; omega
    obtain ⟨hm0, hm8, hm16⟩ := hmark j hj
    refine ⟨hm0.trans ((m2 _).trans ((m1 _).trans (if_neg (hne 0 (by decide))))),
      hm8.trans ((m2 _).trans ((m1 _).trans (if_neg (hne 1 (by decide))))), ?_⟩
    rw [hm16, m2, m1, if_neg (hne 2 (by decide))]
    by_cases hd : Dup (keyAt s eb) m j
    · rw [if_pos hd, if_pos ((hdup_eq j hj).mpr hd)]
    · rw [if_neg hd, if_neg (fun h => hd ((hdup_eq j hj).mp h)), BitVec.or_zero]
  · intro r hr
    by_cases h1r : r = .x1
    · subst h1r; exact (r_s .x1 hr).trans u4_ra
    · have hrc1 : r ≠ .x1 := h1r
      exact (r_s r hr).trans ((r2 r (by
          intro h; rcases List.mem_cons.mp h with rfl | h
          · exact hrc1 rfl
          · exact hr (by simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl <;> decide))).trans
        ((rb r (by intro h; exact hr (by simp at h; rcases h with rfl | rfl | rfl <;> decide))).trans
          ((rc r (by simp [h1r])).trans (r1 r))))
  · intro a ha
    rw [m_s a (fun r hr => ha r (by simp at hr ⊢; tauto)), m2, m1, if_neg]
    rintro rfl
    have hsp0 := ha ((s.getReg .x2 + 120#64).toNat, (s.getReg .x2 + 120#64).toNat + 8) (by simp)
    dsimp only at hsp0; omega

/-! ### 12. `CODE_ms_pair` (10w @ `S54_PC_ms_pair`) -/

shrincs_block s54PrA := symRun {} (CODE_ms_pair.take 6) S54_PC_ms_pair 10
shrincs_block s54PrB := symRun {} ((CODE_ms_pair.drop 6).take 3) (S54_PC_ms_pair + 24#64) 6

theorem s54_ms_pair_safe (s : MachineState) (hpc : s.pc = S54_PC_ms_pair)
    (hok8 : safeAccessValid (s.getReg .x24 + 8#64) 8 = true)
    (hok16 : safeAccessValid (s.getReg .x24 + 16#64) 8 = true)
    (hok24 : safeAccessValid (s.getReg .x24 + 24#64) 8 = true) :
    ∃ t k, k ≤ 10 ∧ SafeSteps s54KgImage s k k t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      (let p0 := s.getMem (s.getReg .x24 + 16#64)
       let p1 := s.getMem (s.getReg .x24 + 24#64) + 18446744073709551615#64
       let odd := (s.getMem (s.getReg .x24 + 8#64) &&& 1#64) ≠ 0#64
       t.getReg .x10 = (if odd then p0 else p1) ∧
       t.getReg .x11 = (if odd then p1 else p0)) ∧
      RegsPreserved [.x5, .x6, .x10, .x11] s t ∧ (∀ a, t.getMem a = s.getMem a) := by
  have h1 := symRun_safe_sound s54PrA
    (by have h := CodeAt.sub codeAt_ms_pair 0 6 (by decide +kernel); rwa [BitVec.add_zero] at h)
    s hpc (by
      simp only [Result.obligsSafe, s54PrA.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval]
      exact ⟨hok8, hok24, hok16⟩)
  set u := s54PrA.res.toState s with hu
  have r1 : RegsPreserved [.x5, .x10, .x11] s u := SymState.regsPreserved rfl s _
  have m1 : ∀ a, u.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  by_cases hodd : (s.getMem (s.getReg .x24 + 8#64) &&& 1#64) ≠ 0#64
  · have pu : u.pc = S54_PC_ms_pair + BitVec.ofNat 64 (4 * 9) := by
      simp only [hu, Result.toState, SymState.toState_pc, s54PrA.res, E.eval, BinOp.eval, CmpOp.eval,
        bne_iff_ne, ne_eq, hodd, not_false_eq_true, ite_true]
      rfl
    have hret := SafeSteps.of_ret codeAt_ms_pair 9 rfl u pu
    refine ⟨_, 7, by omega, (h1.trans hret).of_eq rfl rfl,
      by change u.getReg .x1 &&& ~~~1#64 = _; rw [r1 .x1 (by decide)],
      ⟨by rw [if_pos hodd]; rfl, by rw [if_pos hodd]; rfl⟩,
      fun r hr => (MachineState.getReg_setPC ..).trans (r1 r (by simp at hr ⊢; tauto)),
      fun a => (MachineState.getMem_setPC ..).trans (m1 a)⟩
  · have hz : (s.getMem (s.getReg .x24 + 8#64) &&& 1#64) = 0#64 := Classical.not_not.mp hodd
    have pu : u.pc = S54_PC_ms_pair + 24#64 := by
      simp only [hu, Result.toState, SymState.toState_pc, s54PrA.res, E.eval, BinOp.eval, CmpOp.eval, hz]
      rfl
    have h2 := symRun_safe_sound s54PrB (CodeAt.sub codeAt_ms_pair 6 3 (by decide +kernel)) u pu trivial
    set v := s54PrB.res.toState u with hv
    have hret := SafeSteps.of_ret codeAt_ms_pair 9 rfl v rfl
    have r2 : RegsPreserved [.x6, .x10, .x11] u v := SymState.regsPreserved rfl u _
    refine ⟨_, 10, le_rfl, ((h1.trans h2).trans hret).of_eq rfl rfl,
      by change v.getReg .x1 &&& ~~~1#64 = _; rw [r2 .x1 (by decide), r1 .x1 (by decide)],
      ⟨by rw [if_neg hodd]; rfl, by rw [if_neg hodd]; rfl⟩,
      fun r hr => (MachineState.getReg_setPC ..).trans ((r2 r (by simp at hr ⊢; tauto)).trans (r1 r (by simp at hr ⊢; tauto))),
      fun a => (MachineState.getMem_setPC ..).trans ((SymState.memEq_of_nil rfl u _ a).trans (m1 a))⟩

/-! ### 13. `CODE_ms_next_pair` (16w @ `S54_PC_ms_next_pair`, `lhu` next-link) -/

shrincs_block s54Np0 := symRun { noAlias := true } (CODE_ms_next_pair.take 4) S54_PC_ms_next_pair 6
shrincs_block s54Np1 := symRun {} ((CODE_ms_next_pair.drop 5).take 4) (S54_PC_ms_next_pair + 20#64) 6
shrincs_block s54Np2 := symRun {} ((CODE_ms_next_pair.drop 9).take 1) (S54_PC_ms_next_pair + 36#64) 4
shrincs_block s54Np3 := symRun {} ((CODE_ms_next_pair.drop 10).take 2) (S54_PC_ms_next_pair + 40#64) 4
shrincs_block s54Np4 := symRun {} ((CODE_ms_next_pair.drop 13).take 2) (S54_PC_ms_next_pair + 52#64) 4

theorem s54_ms_next_pair_safe (s : MachineState) (hpc : s.pc = S54_PC_ms_next_pair)
    (kind layer idx1 idx2 step : Nat) (l r : Node) (p0 p1 ebL ebR : Nat)
    (hgp : s.getReg .x3 = 0x1000#64) (hs2 : s.getReg .x18 = 24#64)
    (hz8 : s.getMem 0x1008#64 = 0#64) (hz48 : s.getMem 0x1030#64 = 0#64) (hz56 : s.getMem 0x1038#64 = 0#64)
    (hlhi : nodeHiBit l = 0) (hrhi : nodeHiBit r = 0)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 p0) (ha1 : s.getReg .x11 = BitVec.ofNat 64 p1)
    (hp0 : p0 < 2 ^ 16) (hp1 : p1 < 2 ^ 16)
    (hsp_lo : VM_HI ≤ (s.getReg .x2).toNat) (hsp_hi : (s.getReg .x2).toNat + 144 ≤ MEMORY_BYTES)
    (hsp8 : (s.getReg .x2).toNat % 8 = 0)
    (hrow48 : safeAccessValid (s.getReg .x9 + 48#64) 8 = true)
    (hrow64 : safeAccessValid (s.getReg .x9 + 64#64) 8 = true)
    (hrow72 : safeAccessValid (s.getReg .x9 + 72#64) 8 = true)
    (hrow_sep : ∀ k ∈ [48, 64, 72],
      s.getReg .x9 + BitVec.ofNat 64 k ≠ s.getReg .x2 + 120#64 ∧
      s.getReg .x9 + BitVec.ofNat 64 k ≠ s.getReg .x2 + 128#64 ∧
      s.getReg .x9 + BitVec.ofNat 64 k ≠ s.getReg .x2 + 136#64)
    (hebL : ((s.getReg .x8 <<< 1) * s.getMem (s.getReg .x9 + 72#64) + s.getMem (s.getReg .x9 + 64#64)) +
      BitVec.ofNat 64 p0 * 24#64 = BitVec.ofNat 64 ebL)
    (hebR : ((s.getReg .x8 <<< 1) * s.getMem (s.getReg .x9 + 72#64) + s.getMem (s.getReg .x9 + 64#64)) +
      BitVec.ofNat 64 p1 * 24#64 + s.getMem (s.getReg .x9 + 72#64) = BitVec.ofNat 64 ebR)
    (hebL8 : ebL % 8 = 0) (hebL_hi : ebL + 24 ≤ VM_LO)
    (hebR8 : ebR % 8 = 0) (hebR_hi : ebR + 24 ≤ VM_LO)
    (hsa8 : (s.getReg .x24).toNat % 8 = 0) (hsa_lo : 0x1060 ≤ (s.getReg .x24).toNat)
    (hsa_hi : (s.getReg .x24).toNat + 32 ≤ VM_LO)
    (hne_row48_sa : s.getReg .x9 + 48#64 ≠ s.getReg .x24 + 24#64)
    (hsa_eL : s.getReg .x24 + 24#64 ≠ BitVec.ofNat 64 ebL ∧ s.getReg .x24 + 24#64 ≠ BitVec.ofNat 64 (ebL + 8))
    (hsa_eR : s.getReg .x24 + 24#64 ≠ BitVec.ofNat 64 ebR ∧ s.getReg .x24 + 24#64 ≠ BitVec.ofNat 64 (ebR + 8))
    (hl0 : s.getMem (BitVec.ofNat 64 ebL) = nodeLo0 l) (hl1 : s.getMem (BitVec.ofNat 64 (ebL + 8)) = nodeLo1 l)
    (hr0 : s.getMem (BitVec.ofNat 64 ebR) = nodeLo0 r) (hr1 : s.getMem (BitVec.ofNat 64 (ebR + 8)) = nodeLo1 r)
    (hhdr : (s.getReg .x8 <<< 16) + s.getMem (s.getReg .x9 + 48#64) = packHdr0 0 kind layer idx1 idx2 step 0) :
    let q := wireCircuit 1 le_rfl kind layer 0 idx1 idx2 step [l, r]
    let odd := (s.getMem (s.getReg .x24 + 8#64) &&& 1#64) ≠ 0#64
    let nxtAddr := if odd then ebR else ebL
    SafeSimRun s54KgImage s (hQuery q) 60 (fun t ans c =>
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10 = nodeLo0 (merkleNodeOf ans) ∧
      t.getReg .x11 = nodeLo1 (merkleNodeOf ans) ∧
      t.getReg .x12 = BitVec.ofNat 64 (p0 + p1 * 2 ^ 16) ∧
      t.getMem (s.getReg .x24 + 24#64) =
        BitVec.ofNat 64 ((s.getMem (BitVec.ofNat 64 (nxtAddr + 16))).toNat / 2 ^ 32 % 2 ^ 16) ∧
      t.getMem 0x1008#64 = 0#64 ∧ t.getMem 0x1030#64 = 0#64 ∧ t.getMem 0x1038#64 = 0#64 ∧
      RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x15, .x16, .x28, .x29] s t ∧
      MemEqOutside [((s.getReg .x2).toNat + 120, (s.getReg .x2).toNat + 144),
        ((s.getReg .x24).toNat + 24, (s.getReg .x24).toNat + 32),
        (0x1000, 0x1008), (0x1010, 0x1030), (0x1040, 0x1060)] s t ∧
      c.steps ≤ 60 ∧ c.cycles ≤ ORACLE_QUERY_RISCV_CYCLES + 72 ∧ c.blocks = 1 ∧ c.calls = 1) := by
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  have hV : VM_LO = 0xf80000 := rfl
  have hH : VM_HI = 0xfc0000 := rfl
  have hsp_ok : ∀ k, k ∈ [120, 128, 136] → safeAccessValid (s.getReg .x2 + BitVec.ofNat 64 k) 8 = true := by
    intro k hk
    have hlt : k ≤ 136 := by simp at hk; rcases hk with rfl | rfl | rfl <;> omega
    have hk8 : k % 8 = 0 := by simp at hk; rcases hk with rfl | rfl | rfl <;> decide
    have := ok_hi (a := (s.getReg .x2).toNat + k) (by omega) (by omega) (by omega)
    rwa [BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
  have hpack : BitVec.ofNat 64 p0 ||| (BitVec.ofNat 64 p1 <<< 16) = BitVec.ofNat 64 (p0 + p1 * 2 ^ 16) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_or, bv_shl_ofNat_64 (by decide) (by omega), bv_ofNat_toNat_of_lt (by omega),
      bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega),
      show p1 * 2 ^ 16 = p1 <<< 16 from (Nat.shiftLeft_eq ..).symm,
      nat_lor_eq_add_of_shift hp0, Nat.shiftLeft_eq]
  have h0 := symRun_safe_sound s54Np0
    (by have h := CodeAt.sub codeAt_ms_next_pair 0 4 (by decide +kernel); rwa [BitVec.add_zero] at h)
    s hpc (by
      simp only [Result.obligsSafe, s54Np0.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval]
      exact ⟨hsp_ok 128 (by simp), hsp_ok 136 (by simp)⟩)
  set u0 := s54Np0.res.toState s with hu0
  have r0 : RegsPreserved [.x6] s u0 := SymState.regsPreserved rfl s _
  have m0 : ∀ a, u0.getMem a =
      if a = s.getReg .x2 + 128#64 then BitVec.ofNat 64 (p0 + p1 * 2 ^ 16)
      else if a = s.getReg .x2 + 136#64 then s.getReg .x1 else s.getMem a := by
    intro a
    simp only [hu0, Result.toState, SymState.toState_getMem, s54Np0.res, memEval, Addr.eval, E.eval,
      BinOp.eval, show (16#64 : Word).toNat % 64 = 16 from rfl, ha0, ha1, hpack]
    rfl
  obtain ⟨u1, st_c1, pu1, ra1, ra1_a, rc1, mc1⟩ :=
    s54_call_safe (tgt := S54_PC_ms_kids) (CodeAt.sub codeAt_ms_next_pair 4 1 (by decide +kernel)) rfl (by decide) u0 rfl
  obtain ⟨u2, st_k, pu2, u2_a0, u2_a1, rk, mk⟩ :=
    s54_ms_kids_safe u1 pu1 ((rc1 .x18 (by decide)).trans ((r0 .x18 (by decide)).trans hs2))
      (by rw [rc1 .x9 (by decide), r0 .x9 (by decide)]; exact hrow64)
      (by rw [rc1 .x9 (by decide), r0 .x9 (by decide)]; exact hrow72)
  have pu2' : u2.pc = S54_PC_ms_next_pair + 20#64 := by rw [pu2, ra1_a]; decide
  have r02 : RegsPreserved [.x1, .x6, .x10, .x11, .x28, .x29] s u2 :=
    (r0.trans rc1 (c := [.x1, .x6]) (by decide) (by decide)).trans rk (by decide) (by decide)
  have m02 : ∀ a, u2.getMem a = u0.getMem a := fun a => (mk a).trans (mc1 a)
  have hne_sp_lo : ∀ a : Word, a.toNat < VM_LO → a ≠ s.getReg .x2 + 128#64 ∧ a ≠ s.getReg .x2 + 136#64 := by
    intro a ha
    have hsp128 : (s.getReg .x2 + 128#64).toNat = (s.getReg .x2).toNat + 128 := by
      rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
    have hsp136 : (s.getReg .x2 + 136#64).toNat = (s.getReg .x2).toNat + 136 := by
      rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
    exact ⟨fun he => by rw [he, hsp128] at ha; omega, fun he => by rw [he, hsp136] at ha; omega⟩
  have hu2_ebL : u2.getReg .x10 = BitVec.ofNat 64 ebL := by
    rw [u2_a0, rc1 .x8 (by decide), rc1 .x9 (by decide), rc1 .x10 (by decide),
      r0 .x8 (by decide), r0 .x9 (by decide), r0 .x10 (by decide), ha0,
      mc1, mc1, m0, m0, if_neg (hrow_sep 72 (by simp)).2.1, if_neg (hrow_sep 72 (by simp)).2.2,
      if_neg (hrow_sep 64 (by simp)).2.1, if_neg (hrow_sep 64 (by simp)).2.2]
    exact hebL
  have hu2_ebR : u2.getReg .x11 = BitVec.ofNat 64 ebR := by
    rw [u2_a1, rc1 .x8 (by decide), rc1 .x9 (by decide), rc1 .x11 (by decide),
      r0 .x8 (by decide), r0 .x9 (by decide), r0 .x11 (by decide), ha1,
      mc1, mc1, m0, m0, if_neg (hrow_sep 72 (by simp)).2.1, if_neg (hrow_sep 72 (by simp)).2.2,
      if_neg (hrow_sep 64 (by simp)).2.1, if_neg (hrow_sep 64 (by simp)).2.2]
    exact hebR
  have h1 := symRun_safe_sound s54Np1 (CodeAt.sub codeAt_ms_next_pair 5 4 (by decide +kernel)) u2 pu2' (by
    simp only [Result.obligsSafe, s54Np1.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval,
      r02 .x24 (by decide)]
    have := ok_lo (a := (s.getReg .x24).toNat + 8) (by omega) (by omega)
    rwa [BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq] at this)
  set u3 := s54Np1.res.toState u2 with hu3
  have r1 : RegsPreserved [.x5, .x6] u2 u3 := SymState.regsPreserved rfl u2 _
  have m1 : ∀ a, u3.getMem a = u0.getMem a := fun a => (SymState.memEq_of_nil rfl u2 _ a).trans (m02 a)
  have hsa8_val : u2.getMem (u2.getReg .x24 + 8#64) = s.getMem (s.getReg .x24 + 8#64) := by
    rw [r02 .x24 (by decide), m02, m0]
    have hlt : (s.getReg .x24 + 8#64).toNat < VM_LO := by
      rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
    rw [if_neg (hne_sp_lo _ hlt).1, if_neg (hne_sp_lo _ hlt).2]
  set odd := (s.getMem (s.getReg .x24 + 8#64) &&& 1#64) ≠ 0#64 with hodd_def
  set nxtAddr := if odd then ebR else ebL with hnxt_def
  obtain ⟨u4, k4, hk4, st4, pu4, u4_t1, r4, m4⟩ :
      ∃ u4 k4, k4 ≤ 5 ∧ SafeSteps s54KgImage u2 k4 k4 u4 ∧ u4.pc = S54_PC_ms_next_pair + 40#64 ∧
        u4.getReg .x6 = BitVec.ofNat 64 nxtAddr ∧
        RegsPreserved [.x5, .x6] u2 u4 ∧ (∀ a, u4.getMem a = u0.getMem a) := by
    by_cases ho : odd
    · have pu3 : u3.pc = S54_PC_ms_next_pair + 40#64 := by
        simp only [hu3, Result.toState, SymState.toState_pc, s54Np1.res, E.eval, BinOp.eval, CmpOp.eval,
          hsa8_val, bne_iff_ne, ne_eq]
        rw [if_pos ho]; rfl
      refine ⟨u3, 4, by omega, h1, pu3, by
        rw [hnxt_def, if_pos ho]; exact hu2_ebR, r1, m1⟩
    · have hz : (s.getMem (s.getReg .x24 + 8#64) &&& 1#64) = 0#64 := Classical.not_not.mp ho
      have pu3 : u3.pc = S54_PC_ms_next_pair + 36#64 := by
        simp only [hu3, Result.toState, SymState.toState_pc, s54Np1.res, E.eval, BinOp.eval, CmpOp.eval,
          hsa8_val, hz]
        rfl
      have h2 := symRun_safe_sound s54Np2 (CodeAt.sub codeAt_ms_next_pair 9 1 (by decide +kernel)) u3 pu3 trivial
      refine ⟨s54Np2.res.toState u3, 5, le_rfl, (h1.trans h2).of_eq rfl rfl, rfl,
        by rw [hnxt_def, if_neg ho]
           simp only [Result.toState, SymState.toState_getReg, s54Np2.res, RegFile.get, E.eval,
             r1 .x10 (by decide), hu2_ebL],
        r1.trans (SymState.regsPreserved (clob := [.x5, .x6]) (st := s54Np2.res.st) (by decide) u3 _) (by decide) (by decide),
        fun a => (SymState.memEq_of_nil rfl u3 _ a).trans (m1 a)⟩
  have hnxt8 : nxtAddr % 8 = 0 := by rw [hnxt_def]; split <;> assumption
  have hnxt_hi : nxtAddr + 24 ≤ VM_LO := by rw [hnxt_def]; split <;> assumption
  have h3 := symRun_safe_sound s54Np3 (CodeAt.sub codeAt_ms_next_pair 10 2 (by decide +kernel)) u4 pu4 (by
    simp only [Result.obligsSafe, s54Np3.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval,
      u4_t1, r4 .x24 (by decide), r02 .x24 (by decide)]
    refine ⟨?_, ?_, ?_⟩
    · have := ok_lo (a := (s.getReg .x24).toNat + 24) (by omega) (by omega)
      rwa [BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
    · rw [bv_ofNat_toNat_of_lt (by omega)]; omega
    · rw [← BitVec.ofNat_add]; exact ok_sub_lo (by omega) (by omega))
  set u5 := s54Np3.res.toState u4 with hu5
  have r5 : RegsPreserved [.x6] u4 u5 := SymState.regsPreserved rfl u4 _
  have hnxt_val : (extractHalfword (u4.getMem (BitVec.ofNat 64 nxtAddr + 16#64)) 2).zeroExtend 64 =
      BitVec.ofNat 64 ((s.getMem (BitVec.ofNat 64 (nxtAddr + 16))).toNat / 2 ^ 32 % 2 ^ 16) := by
    apply BitVec.eq_of_toNat_eq
    rw [extractHalfword_zeroExtend_toNat, ← BitVec.ofNat_add, m4, m0]
    have hlt : (BitVec.ofNat 64 (nxtAddr + 16)).toNat < VM_LO := by
      rw [bv_ofNat_toNat_of_lt (by omega)]; omega
    rw [if_neg (hne_sp_lo _ hlt).1, if_neg (hne_sp_lo _ hlt).2,
      bv_ofNat_toNat_of_lt (by
        have := Nat.mod_lt ((s.getMem (BitVec.ofNat 64 (nxtAddr + 16))).toNat / 2 ^ 32) (by decide : 0 < 2 ^ 16); omega)]
  have m5 : ∀ a, u5.getMem a =
      if a = s.getReg .x24 + 24#64 then
        BitVec.ofNat 64 ((s.getMem (BitVec.ofNat 64 (nxtAddr + 16))).toNat / 2 ^ 32 % 2 ^ 16)
      else u0.getMem a := by
    intro a
    simp only [hu5, Result.toState, SymState.toState_getMem, s54Np3.res, memEval, Addr.eval, E.eval,
      BinOp.eval, UnOp.eval, LoadKind.fromWord, show (4 / 2 : Nat) = 2 from rfl,
      u4_t1, r4 .x24 (by decide), r02 .x24 (by decide)]
    rw [hnxt_val]
    simp only [m4]
  obtain ⟨u6, st_c2, pu6, ra2, ra2_a, rc2, mc2⟩ :=
    s54_call_safe (tgt := S54_PC_ms_hjoin) (CodeAt.sub codeAt_ms_next_pair 12 1 (by decide +kernel)) rfl (by decide) u5 rfl
  have r04 : RegsPreserved [.x1, .x5, .x6, .x10, .x11, .x28, .x29] s u4 :=
    r02.trans r4 (by decide) (by decide)
  have r05 : RegsPreserved [.x1, .x5, .x6, .x10, .x11, .x28, .x29] s u5 :=
    r04.trans r5 (by decide) (by decide)
  have r06 : RegsPreserved [.x1, .x5, .x6, .x10, .x11, .x28, .x29] s u6 :=
    r05.trans rc2 (by decide) (by decide)
  have u6_a0 : u6.getReg .x10 = BitVec.ofNat 64 ebL :=
    (rc2 .x10 (by decide)).trans ((r5 .x10 (by decide)).trans ((r4 .x10 (by decide)).trans hu2_ebL))
  have u6_a1 : u6.getReg .x11 = BitVec.ofNat 64 ebR :=
    (rc2 .x11 (by decide)).trans ((r5 .x11 (by decide)).trans ((r4 .x11 (by decide)).trans hu2_ebR))
  have hsp120_toNat : (s.getReg .x2 + 120#64).toNat = (s.getReg .x2).toNat + 120 := by
    rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
  have hsp120_ne_lo : ∀ a : Word, a.toNat < VM_LO → a ≠ s.getReg .x2 + 120#64 := by
    intro a ha he; rw [he, hsp120_toNat] at ha; omega
  have hsa_sep : ∀ a, 0x1000 ≤ a → a < 0x1060 → BitVec.ofNat 64 a ≠ s.getReg .x24 + 24#64 := by
    intro a ha1 ha2 he
    have := congrArg BitVec.toNat he
    rw [bv_ofNat_toNat_of_lt (by omega), BitVec.toNat_add] at this
    simp only [BitVec.toNat_ofNat] at this; omega
  have hHj := s54_ms_hjoin_safe u6 pu6 kind layer idx1 idx2 step l r
    ((r06 .x3 (by decide)).trans hgp)
    (by rw [mc2, m5, if_neg (hsa_sep 0x1008 (by decide) (by decide)), m0,
          if_neg (hne_sp_lo _ (by decide)).1, if_neg (hne_sp_lo _ (by decide)).2]; exact hz8)
    (by rw [mc2, m5, if_neg (hsa_sep 0x1030 (by decide) (by decide)), m0,
          if_neg (hne_sp_lo _ (by decide)).1, if_neg (hne_sp_lo _ (by decide)).2]; exact hz48)
    (by rw [mc2, m5, if_neg (hsa_sep 0x1038 (by decide) (by decide)), m0,
          if_neg (hne_sp_lo _ (by decide)).1, if_neg (hne_sp_lo _ (by decide)).2]; exact hz56)
    hlhi hrhi
    (by rw [r06 .x2 (by decide)]; exact hsp_ok 120 (by simp))
    (by rw [r06 .x2 (by decide), hsp120_toNat]; omega)
    (by rw [r06 .x2 (by decide), hsp120_toNat]; omega)
    (by rw [u6_a0]; exact ok_lo hebL8 (by omega))
    (by rw [u6_a0, ← BitVec.ofNat_add]; exact ok_lo (by omega) (by omega))
    (by rw [u6_a1]; exact ok_lo hebR8 (by omega))
    (by rw [u6_a1, ← BitVec.ofNat_add]; exact ok_lo (by omega) (by omega))
    (by rw [r06 .x9 (by decide)]; exact hrow48)
    (by rw [u6_a0, r06 .x2 (by decide)]; exact hsp120_ne_lo _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega))
    (by rw [u6_a0, r06 .x2 (by decide), ← BitVec.ofNat_add]; exact hsp120_ne_lo _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega))
    (by rw [u6_a1, r06 .x2 (by decide)]; exact hsp120_ne_lo _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega))
    (by rw [u6_a1, r06 .x2 (by decide), ← BitVec.ofNat_add]; exact hsp120_ne_lo _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega))
    (by rw [r06 .x9 (by decide), r06 .x2 (by decide)]; exact (hrow_sep 48 (by simp)).1)
    (by rw [u6_a0, mc2, m5, if_neg hsa_eL.1.symm, m0,
          if_neg (hne_sp_lo _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).1,
          if_neg (hne_sp_lo _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).2]; exact hl0)
    (by rw [u6_a0, ← BitVec.ofNat_add, mc2, m5, if_neg hsa_eL.2.symm, m0,
          if_neg (hne_sp_lo _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).1,
          if_neg (hne_sp_lo _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).2]; exact hl1)
    (by rw [u6_a1, mc2, m5, if_neg hsa_eR.1.symm, m0,
          if_neg (hne_sp_lo _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).1,
          if_neg (hne_sp_lo _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).2]; exact hr0)
    (by rw [u6_a1, ← BitVec.ofNat_add, mc2, m5, if_neg hsa_eR.2.symm, m0,
          if_neg (hne_sp_lo _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).1,
          if_neg (hne_sp_lo _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).2]; exact hr1)
    (by rw [r06 .x8 (by decide), r06 .x9 (by decide), mc2, m5, if_neg hne_row48_sa, m0,
          if_neg (hrow_sep 48 (by simp)).2.1, if_neg (hrow_sep 48 (by simp)).2.2]; exact hhdr)
  refine SafeSimRun.conseq (SafeSimRun.steps_then ((((h0.trans st_c1).trans st_k).trans st4).trans (h3.trans st_c2))
    (SafeSimRun.then_steps_var (M := 3)
      (Q := fun t ans c =>
        t.pc = s.getReg .x1 &&& ~~~1#64 ∧
        t.getReg .x10 = nodeLo0 (merkleNodeOf ans) ∧
        t.getReg .x11 = nodeLo1 (merkleNodeOf ans) ∧
        t.getReg .x12 = BitVec.ofNat 64 (p0 + p1 * 2 ^ 16) ∧
        t.getMem (s.getReg .x24 + 24#64) =
          BitVec.ofNat 64 ((s.getMem (BitVec.ofNat 64 (nxtAddr + 16))).toNat / 2 ^ 32 % 2 ^ 16) ∧
        t.getMem 0x1008#64 = 0#64 ∧ t.getMem 0x1030#64 = 0#64 ∧ t.getMem 0x1038#64 = 0#64 ∧
        RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x15, .x16, .x28, .x29] s t ∧
        MemEqOutside [((s.getReg .x2).toNat + 120, (s.getReg .x2).toNat + 144),
          ((s.getReg .x24).toNat + 24, (s.getReg .x24).toNat + 32),
          (0x1000, 0x1008), (0x1010, 0x1030), (0x1040, 0x1060)] s t ∧
        c = ⟨36, 38 + ORACLE_QUERY_RISCV_CYCLES, 1, 1⟩)
      hHj ?_))
    (by
      have h0s : s54Np0.res.steps ≤ 4 := by decide
      have h3s : s54Np3.res.steps ≤ 2 := by decide
      omega) ?_
  · rintro w ans c1 ⟨pw, w10, w11, _, wz8, wz48, wz56, rw1, mw1, hc1⟩ _
    subst hc1
    have pw' : w.pc = S54_PC_ms_next_pair + 52#64 := by rw [pw, ra2_a]; decide
    have h4 := symRun_safe_sound s54Np4 (CodeAt.sub codeAt_ms_next_pair 13 2 (by decide +kernel)) w pw' (by
      simp only [Result.obligsSafe, s54Np4.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval,
        rw1 .x2 (by decide), r06 .x2 (by decide)]
      exact ⟨hsp_ok 136 (by simp), hsp_ok 128 (by simp)⟩)
    set t0 := s54Np4.res.toState w with ht0
    have hret := SafeSteps.of_ret codeAt_ms_next_pair 15 rfl t0 rfl
    have r4' : RegsPreserved [.x1, .x12] w t0 := SymState.regsPreserved rfl w _
    have m4' : ∀ a, t0.getMem a = w.getMem a := SymState.memEq_of_nil rfl w _
    have hsp128_out : w.getMem (s.getReg .x2 + 128#64) = BitVec.ofNat 64 (p0 + p1 * 2 ^ 16) := by
      rw [mw1 _ (by intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                    rw [r06 .x2 (by decide), hsp120_toNat] at hr
                    have h128 : (s.getReg .x2 + 128#64).toNat = (s.getReg .x2).toNat + 128 := by
                      rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
                    rcases hr with rfl | rfl | rfl | rfl <;> omega),
        mc2, m5, if_neg (by
          intro he; have hlt : (s.getReg .x24 + 24#64).toNat < VM_LO := by
            rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
          exact (hne_sp_lo _ hlt).1 he.symm), m0, if_pos rfl]
    have hsp136_out : w.getMem (s.getReg .x2 + 136#64) = s.getReg .x1 := by
      rw [mw1 _ (by intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                    rw [r06 .x2 (by decide), hsp120_toNat] at hr
                    have h136 : (s.getReg .x2 + 136#64).toNat = (s.getReg .x2).toNat + 136 := by
                      rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
                    rcases hr with rfl | rfl | rfl | rfl <;> omega),
        mc2, m5, if_neg (by
          intro he; have hlt : (s.getReg .x24 + 24#64).toNat < VM_LO := by
            rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
          exact (hne_sp_lo _ hlt).2 he.symm), m0, if_neg (by
          intro he; have := congrArg BitVec.toNat he
          rw [BitVec.toNat_add, BitVec.toNat_add] at this; simp only [BitVec.toNat_ofNat] at this; omega), if_pos rfl]
    refine ⟨3, 3, _, le_rfl, (h4.trans hret).of_eq rfl rfl,
      by change t0.getReg .x1 &&& ~~~1#64 = _
         simp only [ht0, Result.toState, SymState.toState_getReg, s54Np4.res, RegFile.get, E.eval,
           BinOp.eval, rw1 .x2 (by decide), r06 .x2 (by decide), hsp136_out],
      (MachineState.getReg_setPC ..).trans ((r4' .x10 (by decide)).trans w10),
      (MachineState.getReg_setPC ..).trans ((r4' .x11 (by decide)).trans w11),
      by simp only [MachineState.getReg_setPC, ht0, Result.toState, SymState.toState_getReg, s54Np4.res,
           RegFile.get, E.eval, BinOp.eval, rw1 .x2 (by decide), r06 .x2 (by decide), hsp128_out],
      by rw [MachineState.getMem_setPC, m4', mw1 _ (by
           intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
           rw [r06 .x2 (by decide), hsp120_toNat] at hr
           have hlt : (s.getReg .x24 + 24#64).toNat < VM_LO := by
             rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
           rcases hr with rfl | rfl | rfl | rfl
           · omega
           · rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
           · rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
           · rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega),
         mc2, m5, if_pos rfl],
      (MachineState.getMem_setPC ..).trans ((m4' _).trans wz8),
      (MachineState.getMem_setPC ..).trans ((m4' _).trans wz48),
      (MachineState.getMem_setPC ..).trans ((m4' _).trans wz56), ?_, ?_, rfl⟩
    · intro r hr
      by_cases h1r : r = .x1
      · subst h1r
        simp only [MachineState.getReg_setPC, ht0, Result.toState, SymState.toState_getReg, s54Np4.res,
          RegFile.get, E.eval, BinOp.eval, rw1 .x2 (by decide), r06 .x2 (by decide), hsp136_out]
      · rw [MachineState.getReg_setPC,
          r4' r (fun hm => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hm; rcases hm with rfl | rfl; exact h1r rfl; exact hr (by simp)),
          rw1 r (fun hm => hr (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hm; rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)),
          r06 r (fun hm => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hm; rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact h1r rfl | exact hr (by simp))]
    · intro a ha
      have ha_sp := ha ((s.getReg .x2).toNat + 120, (s.getReg .x2).toNat + 144) (by simp)
      have ha_sa := ha ((s.getReg .x24).toNat + 24, (s.getReg .x24).toNat + 32) (by simp)
      dsimp only at ha_sp ha_sa
      rw [MachineState.getMem_setPC, m4',
        mw1 a (fun r hr => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl | rfl
          · rw [r06 .x2 (by decide), hsp120_toNat]; dsimp only; omega
          · exact ha (0x1000, 0x1008) (by simp)
          · exact ha (0x1010, 0x1030) (by simp)
          · exact ha (0x1040, 0x1060) (by simp)),
        mc2, m5, if_neg (by
          rintro rfl; rw [BitVec.toNat_add] at ha_sa; simp only [BitVec.toNat_ofNat] at ha_sa; omega),
        m0, if_neg (by
          rintro rfl; rw [BitVec.toNat_add] at ha_sp; simp only [BitVec.toNat_ofNat] at ha_sp; omega),
        if_neg (by
          rintro rfl; rw [BitVec.toNat_add] at ha_sp; simp only [BitVec.toNat_ofNat] at ha_sp; omega)]
  · rintro t ans c ⟨c2, ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, rfl⟩, _, rfl⟩ _
    refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, ?_, ?_, ?_, ?_⟩ <;>
      simp [ExecCost.add, s54Np0.res, s54Np3.res] <;> try omega

/-! ### 14. `CODE_ms_read` (31w @ `S54_PC_ms_read`, `ms_link` + branch-based `s0 ^^^ 1`) -/

shrincs_block s54Rd0 := symRun { noAlias := true } (CODE_ms_read.take 2) S54_PC_ms_read 4
shrincs_block s54Rd1 := symRun {} ((CODE_ms_read.drop 3).take 2) (S54_PC_ms_read + 12#64) 4
shrincs_block s54Rd2 := symRun {} ((CODE_ms_read.drop 5).take 1) (S54_PC_ms_read + 20#64) 4
shrincs_block s54Rd3 := symRun {} ((CODE_ms_read.drop 6).take 2) (S54_PC_ms_read + 24#64) 4
shrincs_block s54Rd4 := symRun {} ((CODE_ms_read.drop 9).take 3) (S54_PC_ms_read + 36#64) 6
shrincs_block s54Rd5 := symRun {} ((CODE_ms_read.drop 12).take 1) (S54_PC_ms_read + 48#64) 4
shrincs_block s54Rd6a := symRun {} ((CODE_ms_read.drop 13).take 5) (S54_PC_ms_read + 52#64) 8
shrincs_block s54Rd6b := symRun { noAlias := true } ((CODE_ms_read.drop 18).take 12) (S54_PC_ms_read + 72#64) 16

/-- Branch-based sibling computation (`ms_read` words 9..12): avoids `XORI`! -/
theorem sib_no_xor (c : Nat) :
    (if c % 2 = 0 then c + 1 else c - 1) = c ^^^ 1 := by
  apply Nat.eq_of_testBit_eq; intro k
  cases k with
  | zero =>
    rw [Nat.testBit_xor, Nat.testBit_zero, show Nat.testBit 1 0 = true from rfl, Nat.testBit_zero]
    rcases Nat.mod_two_eq_zero_or_one c with h | h
    · simp [h, Nat.add_mod]
    · have hc1 : 1 ≤ c := by omega
      simp [h, show (c - 1) % 2 = 0 by omega]
  | succ k =>
    rw [Nat.testBit_xor, show Nat.testBit 1 (k + 1) = false from by
        simp [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt (Nat.one_lt_two_pow (by omega : k + 1 ≠ 0))],
      Bool.xor_false, Nat.testBit_succ, Nat.testBit_succ]
    split
    · next h => rw [show (c + 1) / 2 = c / 2 by omega]
    · next h => rw [show (c - 1) / 2 = c / 2 by omega]

set_option maxHeartbeats 1200000 in
theorem s54_ms_read_safe (s : MachineState) (hpc : s.pc = S54_PC_ms_read)
    (c j eb bktC bktD m k sh stP nP sibHd : Nat) (v : Node)
    (hc_lo : 2 ≤ c) (hc_hi : c < 824) (hj : j + 1 < 2 ^ 16)
    (hm1 : 1 ≤ m) (hm20 : m ≤ 2 ^ 20) (hk_lt : k < m) (hsh : sh < 64) (hstP : stP + 1 < 2 ^ 64)
    (hs0 : s.getReg .x8 = BitVec.ofNat 64 c) (hs2 : s.getReg .x18 = 24#64)
    (hs6 : s.getReg .x22 = 0x110000#64) (hs7 : s.getReg .x23 = 206#64)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 j)
    (hsp_lo : VM_HI ≤ (s.getReg .x2).toNat) (hsp_hi : (s.getReg .x2).toNat + 144 ≤ MEMORY_BYTES)
    (hsp8 : (s.getReg .x2).toNat % 8 = 0)
    (hrow_lo : VM_HI ≤ (s.getReg .x9).toNat) (hrow_hi : (s.getReg .x9).toNat + 64 ≤ MEMORY_BYTES)
    (hrow8 : (s.getReg .x9).toNat % 8 = 0)
    (hrow_sep : ∀ idx < 8,
      s.getReg .x9 + BitVec.ofNat 64 (8 * idx) ≠ s.getReg .x2 + 112#64 ∧
      s.getReg .x9 + BitVec.ofNat 64 (8 * idx) ≠ s.getReg .x2 + 136#64)
    (heb : s.getMem (s.getReg .x9 + 8#64) * BitVec.ofNat 64 c + s.getMem (s.getReg .x9) = BitVec.ofNat 64 eb)
    (hmk : c < 206 → s.getMem (s.getReg .x9 + 24#64) = BitVec.ofNat 64 (m + k * 2 ^ 32) ∧ k = 2 ^ 64 % m)
    (hm_ge : 206 ≤ c → m = 1)
    (hsh_val : s.getMem (s.getReg .x9 + 40#64) = BitVec.ofNat 64 sh)
    (hbktC : (BitVec.ofNat 64 c <<< sh) + s.getMem (s.getReg .x9 + 32#64) = BitVec.ofNat 64 bktC)
    (hbktD : (BitVec.ofNat 64 (c ^^^ 1) <<< sh) + s.getMem (s.getReg .x9 + 32#64) = BitVec.ofNat 64 bktD)
    (heb8 : eb % 8 = 0) (heb_hi : eb + 24 * (j + 1) ≤ VM_LO)
    (hbC8 : bktC % 8 = 0) (hbC_hi : bktC + 8 * m ≤ VM_LO)
    (hbD8 : bktD % 8 = 0) (hbD_hi : bktD + 8 * m ≤ VM_LO)
    (hsa_sep : 0x110000 + 32 * (c / 2) + 32 ≤ eb ∧ 0x110000 + 32 * (c / 2) + 32 ≤ bktC ∧
      0x110000 + 32 * (c / 2) + 32 ≤ bktD)
    (hCD_sep : bktC + 8 * m ≤ bktD ∨ bktD + 8 * m ≤ bktC)
    (hv0 : s.getMem (BitVec.ofNat 64 (eb + 24 * j)) = nodeLo0 v)
    (hv1 : s.getMem (BitVec.ofNat 64 (eb + 24 * j + 8)) = nodeLo1 v)
    (hvhi : nodeHiBit v = 0)
    (hcur : let x := v.toNat % m
      ∃ hd tl, hd < 2 ^ 16 ∧ tl < 2 ^ 16 ∧
        s.getMem (BitVec.ofNat 64 (bktC + 8 * x)) = BitVec.ofNat 64 (hd + tl * 2 ^ 32) ∧
        (0 < tl → eb + 24 * tl ≤ VM_LO ∧ (eb + 24 * tl ≤ bktC ∨ bktC + 8 * m ≤ eb) ∧
          (eb + 24 * tl ≤ bktD ∨ bktD + 8 * m ≤ eb)))
    (hsib_val : let x := v.toNat % m
      ∃ sibTl, sibHd < 2 ^ 32 ∧ sibTl < 2 ^ 32 ∧
        s.getMem (BitVec.ofNat 64 (bktD + 8 * x)) = BitVec.ofNat 64 (sibHd + sibTl * 2 ^ 32))
    (hp_cnt : s.getMem (BitVec.ofNat 64 (0x110000 + 32 * (c / 2))) = BitVec.ofNat 64 nP)
    (hp_st : s.getMem (BitVec.ofNat 64 (0x110000 + 32 * (c / 2) + 8)) = BitVec.ofNat 64 stP) :
    let x := v.toNat % m
    let bA := bktC + 8 * x
    let tl := (s.getMem (BitVec.ofNat 64 bA)).toNat / 2 ^ 32
    let pA := 0x110000 + 32 * (c / 2)
    ∃ t kst cyc, kst ≤ 75 ∧ cyc ≤ 112 ∧ SafeSteps s54KgImage s kst cyc t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x8 = BitVec.ofNat 64 (c / 2) ∧
      t.getReg .x9 = s.getReg .x9 - 64#64 ∧
      t.getReg .x24 = BitVec.ofNat 64 pA ∧
      t.getReg .x25 = BitVec.ofNat 64 nP ∧
      t.getMem (BitVec.ofNat 64 (pA + 8)) = BitVec.ofNat 64 (stP + 1) ∧
      t.getMem (BitVec.ofNat 64 (pA + 16)) = BitVec.ofNat 64 j ∧
      t.getMem (BitVec.ofNat 64 (pA + 24)) = BitVec.ofNat 64 sibHd ∧
      t.getMem (BitVec.ofNat 64 bA) =
        (if tl = 0 then BitVec.ofNat 64 ((j + 1) + (j + 1) * 2 ^ 32)
         else BitVec.ofNat 64 ((s.getMem (BitVec.ofNat 64 bA)).toNat % 2 ^ 32 + (j + 1) * 2 ^ 32)) ∧
      (0 < tl → t.getMem (BitVec.ofNat 64 (eb + 24 * (tl - 1) + 16)) =
        s.getMem (BitVec.ofNat 64 (eb + 24 * (tl - 1) + 16)) ||| (BitVec.ofNat 64 (j + 1) <<< 32)) ∧
      RegsPreserved [.x5, .x6, .x7, .x8, .x9, .x10, .x13, .x14, .x15, .x24, .x25, .x28, .x29, .x30, .x31] s t ∧
      MemEqOutside ([((s.getReg .x2).toNat + 112, (s.getReg .x2).toNat + 144),
        (pA + 8, pA + 32), (bA, bA + 8)] ++
        if 0 < tl then [(eb + 24 * (tl - 1) + 16, eb + 24 * (tl - 1) + 24)] else []) s t := by
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  have hV : VM_LO = 0xf80000 := rfl
  have hH : VM_HI = 0xfc0000 := rfl
  have hsp_ok : ∀ off, off ∈ [112, 136] → safeAccessValid (s.getReg .x2 + BitVec.ofNat 64 off) 8 = true := by
    intro off hoff
    have hlt : off ≤ 136 := by simp at hoff; rcases hoff with rfl | rfl <;> omega
    have hk8 : off % 8 = 0 := by simp at hoff; rcases hoff with rfl | rfl <;> decide
    have := ok_hi (a := (s.getReg .x2).toNat + off) (by omega) (by omega) (by omega)
    rwa [BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
  have hrow_ok : ∀ idx < 8, safeAccessValid (s.getReg .x9 + BitVec.ofNat 64 (8 * idx)) 8 = true := by
    intro idx hidx
    have := ok_hi (a := (s.getReg .x9).toNat + 8 * idx) (by omega) (by omega) (by omega)
    rwa [BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
  have hne_sp_lo : ∀ a : Nat, a < VM_LO →
      BitVec.ofNat 64 a ≠ s.getReg .x2 + 112#64 ∧ BitVec.ofNat 64 a ≠ s.getReg .x2 + 136#64 := by
    intro a ha
    have h112 : (s.getReg .x2 + 112#64).toNat = (s.getReg .x2).toNat + 112 := by
      rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
    have h136 : (s.getReg .x2 + 136#64).toNat = (s.getReg .x2).toNat + 136 := by
      rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
    exact ⟨fun he => by have := congrArg BitVec.toNat he; rw [bv_ofNat_toNat_of_lt (by omega), h112] at this; omega,
           fun he => by have := congrArg BitVec.toNat he; rw [bv_ofNat_toNat_of_lt (by omega), h136] at this; omega⟩
  -- 0..1: save ra and a0
  have h0 := symRun_safe_sound s54Rd0
    (by have h := CodeAt.sub codeAt_ms_read 0 2 (by decide +kernel); rwa [BitVec.add_zero] at h)
    s hpc (by
      simp only [Result.obligsSafe, s54Rd0.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval]
      exact ⟨hsp_ok 112 (by simp), hsp_ok 136 (by simp)⟩)
  set u0 := s54Rd0.res.toState s with hu0
  have r0 : ∀ r, u0.getReg r = s.getReg r := fun r => SymState.regsPreserved (clob := []) rfl s _ r (by simp)
  have m0 : ∀ a, u0.getMem a =
      if a = s.getReg .x2 + 112#64 then BitVec.ofNat 64 j
      else if a = s.getReg .x2 + 136#64 then s.getReg .x1 else s.getMem a := by
    intro a; simp only [hu0, Result.toState, SymState.toState_getMem, s54Rd0.res, memEval, Addr.eval, E.eval, ha0]; rfl
  -- 2: call ms_base
  obtain ⟨u1, st_c1, pu1, ra1, ra1_a, rc1, mc1⟩ :=
    s54_call_safe (tgt := S54_PC_ms_base) (CodeAt.sub codeAt_ms_read 2 1 (by decide +kernel)) rfl (by decide) u0 rfl
  obtain ⟨u2, st_b, pu2, u2_a3, rb, mb⟩ :=
    s54_ms_base_safe u1 pu1
      (by rw [rc1 .x9 (by decide), r0 .x9]; simpa using hrow_ok 0 (by decide))
      (by rw [rc1 .x9 (by decide), r0 .x9]; exact hrow_ok 1 (by decide))
  have pu2' : u2.pc = S54_PC_ms_read + 12#64 := by rw [pu2, ra1_a]; decide
  have r02 : RegsPreserved [.x1, .x5, .x6, .x13] s u2 := fun r hr =>
    ((rc1.trans rb (c := [.x1, .x5, .x6, .x13]) (by decide) (by decide)) r hr).trans (r0 r)
  have m02 : ∀ a, u2.getMem a = u0.getMem a := fun a => (mb a).trans (mc1 a)
  have u2_eb : u2.getReg .x13 = BitVec.ofNat 64 eb := by
    rw [u2_a3, rc1 .x9 (by decide), rc1 .x8 (by decide), r0 .x9, r0 .x8, hs0, mc1, mc1, m0, m0,
      if_neg (hrow_sep 1 (by decide)).1, if_neg (hrow_sep 1 (by decide)).2]
    have h0' := hrow_sep 0 (by decide)
    simp only [Nat.mul_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h0'
    rw [if_neg h0'.1, if_neg h0'.2]; exact heb
  -- 3..5: set t6 = if c < 206 then mem[s1+24] else 0
  have h1 := symRun_safe_sound s54Rd1 (CodeAt.sub codeAt_ms_read 3 2 (by decide +kernel)) u2 pu2' trivial
  set u3 := s54Rd1.res.toState u2 with hu3
  have r1 : RegsPreserved [.x31] u2 u3 := SymState.regsPreserved rfl u2 _
  have m1 : ∀ a, u3.getMem a = u0.getMem a := fun a => (SymState.memEq_of_nil rfl u2 _ a).trans (m02 a)
  obtain ⟨u4, k4, hk4, st4, pu4, u4_t6, u4_hz, u4_hnz, r4, m4⟩ :
      ∃ u4 k4, k4 ≤ 3 ∧ SafeSteps s54KgImage u2 k4 k4 u4 ∧ u4.pc = S54_PC_ms_read + 24#64 ∧
        (u4.getReg .x31 = 0#64 ∨ u4.getReg .x31 = BitVec.ofNat 64 (m + k * 2 ^ 32)) ∧
        (u4.getReg .x31 = 0#64 → m = 1) ∧
        (u4.getReg .x31 ≠ 0#64 → k = 2 ^ 64 % m) ∧
        RegsPreserved [.x31] u2 u4 ∧ (∀ a, u4.getMem a = u0.getMem a) := by
    by_cases hlt : c < 206
    · have hult : BitVec.ult (u2.getReg .x8) (u2.getReg .x23) = true := by
        rw [r02 .x8 (by decide), r02 .x23 (by decide), hs0, hs7]
        simp [BitVec.ult, bv_ofNat_toNat_of_lt (by omega : c < 2 ^ 64)]; omega
      have pu3 : u3.pc = S54_PC_ms_read + 20#64 := by
        simp only [hu3, Result.toState, SymState.toState_pc, s54Rd1.res, E.eval, CmpOp.eval, hult]; rfl
      have h2 := symRun_safe_sound s54Rd2 (CodeAt.sub codeAt_ms_read 5 1 (by decide +kernel)) u3 pu3 (by
        simp only [Result.obligsSafe, s54Rd2.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval,
          r1 .x9 (by decide), r02 .x9 (by decide)]
        exact hrow_ok 3 (by decide))
      have h3' := hrow_sep 3 (by decide)
      simp only [show BitVec.ofNat 64 (8 * 3) = 24#64 from rfl] at h3'
      have ht6_val : (s54Rd2.res.toState u3).getReg .x31 = BitVec.ofNat 64 (m + k * 2 ^ 32) := by
        simp only [Result.toState, SymState.toState_getReg, s54Rd2.res, RegFile.get, E.eval,
          BinOp.eval, r1 .x9 (by decide), r02 .x9 (by decide), m1, m0, if_neg h3'.1, if_neg h3'.2]
        exact (hmk hlt).1
      have hm_ne0 : BitVec.ofNat 64 (m + k * 2 ^ 32) ≠ 0#64 := fun he => by
        have := congrArg BitVec.toNat he; rw [bv_ofNat_toNat_of_lt (by omega)] at this; simp at this; omega
      refine ⟨s54Rd2.res.toState u3, 3, le_rfl, (h1.trans h2).of_eq rfl rfl, rfl, Or.inr ht6_val,
        fun h => absurd (ht6_val.symm.trans h) hm_ne0, fun _ => (hmk hlt).2,
        r1.trans (SymState.regsPreserved (clob := [.x31]) (st := s54Rd2.res.st) (by decide) u3 _) (by decide) (by decide),
        fun a => (SymState.memEq_of_nil rfl u3 _ a).trans (m1 a)⟩
    · have hult : BitVec.ult (u2.getReg .x8) (u2.getReg .x23) = false := by
        rw [r02 .x8 (by decide), r02 .x23 (by decide), hs0, hs7]
        simp [BitVec.ult, bv_ofNat_toNat_of_lt (by omega : c < 2 ^ 64)]; omega
      have pu3 : u3.pc = S54_PC_ms_read + 24#64 := by
        simp only [hu3, Result.toState, SymState.toState_pc, s54Rd1.res, E.eval, CmpOp.eval, hult]; rfl
      have hge : 206 ≤ c := by omega
      refine ⟨u3, 2, by omega, h1, pu3, Or.inl rfl, fun _ => hm_ge hge, fun h => absurd rfl h, r1, m1⟩
  -- 6..7: addi a4, zero, 32; ld a5, s1, 32; 8: call ms_link
  have h3 := symRun_safe_sound s54Rd3 (CodeAt.sub codeAt_ms_read 6 2 (by decide +kernel)) u4 pu4 (by
    simp only [Result.obligsSafe, s54Rd3.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval,
      r4 .x9 (by decide), r02 .x9 (by decide)]
    exact hrow_ok 4 (by decide))
  set u5 := s54Rd3.res.toState u4 with hu5
  have r5 : RegsPreserved [.x14, .x15] u4 u5 := SymState.regsPreserved rfl u4 _
  have m5 : ∀ a, u5.getMem a = u0.getMem a := fun a => (SymState.memEq_of_nil rfl u4 _ a).trans (m4 a)
  obtain ⟨u8, st_c3, pu8, ra3, ra3_a, rc3, mc3⟩ :=
    s54_call_safe (tgt := S54_PC_ms_link) (CodeAt.sub codeAt_ms_read 8 1 (by decide +kernel)) rfl (by decide) u5 rfl
  have r04 : RegsPreserved [.x1, .x5, .x6, .x13, .x31] s u4 := r02.trans r4 (by decide) (by decide)
  have r05 : RegsPreserved [.x1, .x5, .x6, .x13, .x14, .x15, .x31] s u5 := r04.trans r5 (by decide) (by decide)
  have r08 : RegsPreserved [.x1, .x5, .x6, .x13, .x14, .x15, .x31] s u8 := r05.trans rc3 (by decide) (by decide)
  have m08 : ∀ a, u8.getMem a = u0.getMem a := fun a => (mc3 a).trans (m5 a)
  have u5_a5 : u5.getReg .x15 = s.getMem (s.getReg .x9 + 32#64) := by
    simp only [hu5, Result.toState, SymState.toState_getReg, s54Rd3.res, RegFile.get, E.eval,
      BinOp.eval, r4 .x9 (by decide), r02 .x9 (by decide), m4, m0,
      if_neg (hrow_sep 4 (by decide)).1, if_neg (hrow_sep 4 (by decide)).2]
  set x := v.toNat % m with hx_def
  have hx_lt : x < m := Nat.mod_lt _ hm1
  have u8_eb0 : u8.getMem (BitVec.ofNat 64 (eb + 24 * j)) = nodeLo0 v := by
    rw [m08, m0, if_neg (hne_sp_lo _ (by omega)).1, if_neg (hne_sp_lo _ (by omega)).2]; exact hv0
  have u8_eb1 : u8.getMem (BitVec.ofNat 64 (eb + 24 * j + 8)) = nodeLo1 v := by
    rw [m08, m0, if_neg (hne_sp_lo _ (by omega)).1, if_neg (hne_sp_lo _ (by omega)).2]; exact hv1
  obtain ⟨hd, tl, hhd, htl, hmemB, htl_cur⟩ := hcur
  have u8_bC : u8.getMem (BitVec.ofNat 64 (bktC + 8 * x)) = BitVec.ofNat 64 (hd + tl * 2 ^ 32) := by
    rw [m08, m0, if_neg (hne_sp_lo _ (by omega)).1, if_neg (hne_sp_lo _ (by omega)).2]; exact hmemB
  obtain ⟨u9, klk, clk, hklk, hclk, st_lk, pu9, u9_t5, u9_bC, u9_tl, rlk, mlk⟩ :=
    s54_ms_link_safe u8 pu8 c j 32 eb bktC m k sh v (by omega) hj (Or.inl rfl) hm1 hm20 hk_lt hsh
      ((r08 .x8 (by decide)).trans hs0) ((r08 .x18 (by decide)).trans hs2) ((r08 .x10 (by decide)).trans ha0)
      ((rc3 .x13 (by decide)).trans ((r5 .x13 (by decide)).trans ((r4 .x13 (by decide)).trans u2_eb)))
      ((rc3 .x14 (by decide)).trans rfl)
      (by rcases u4_t6 with h | h <;> [left; right] <;> rw [rc3 .x31 (by decide), r5 .x31 (by decide), h])
      (fun h => u4_hz (by rwa [rc3 .x31 (by decide), r5 .x31 (by decide)] at h))
      (fun h => u4_hnz (by rwa [rc3 .x31 (by decide), r5 .x31 (by decide)] at h))
      (by rw [r08 .x9 (by decide), m08, m0, if_neg (hrow_sep 5 (by decide)).1, if_neg (hrow_sep 5 (by decide)).2]
          exact hsh_val)
      (by rw [r08 .x9 (by decide)]; exact hrow_ok 5 (by decide))
      (by rw [rc3 .x15 (by decide), u5_a5]; exact hbktC)
      heb8 heb_hi hbC8 hbC_hi u8_eb0 u8_eb1 hvhi
      ⟨hd, tl, hhd, htl, u8_bC, fun hp => ⟨(htl_cur hp).1, (htl_cur hp).2.1⟩⟩
  have pu9' : u9.pc = S54_PC_ms_read + 36#64 := by rw [pu9, ra3_a]; decide
  have r09 : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x13, .x14, .x15, .x28, .x29, .x30, .x31] s u9 :=
    r08.trans rlk (by decide) (by decide)
  have htl_eq : (u8.getMem (BitVec.ofNat 64 (bktC + 8 * x))).toNat / 2 ^ 32 = tl := by
    rw [u8_bC, bv_ofNat_toNat_of_lt (by omega)]; omega
  have htl_eq_s : (s.getMem (BitVec.ofNat 64 (bktC + 8 * x))).toNat / 2 ^ 32 = tl := by
    rw [hmemB, bv_ofNat_toNat_of_lt (by omega)]; omega
  -- 9..12: branch-based c ^^^ 1
  have h4 := symRun_safe_sound s54Rd4 (CodeAt.sub codeAt_ms_read 9 3 (by decide +kernel)) u9 pu9' trivial
  set u10 := s54Rd4.res.toState u9 with hu10
  have r10 : RegsPreserved [.x5, .x6] u9 u10 := SymState.regsPreserved rfl u9 _
  have m10 : ∀ a, u10.getMem a = u9.getMem a := SymState.memEq_of_nil rfl u9 _
  obtain ⟨u11, ks1, hks1, st_s1, pu11, u11_t0, rs1, ms1⟩ :
      ∃ u11 ks1, ks1 ≤ 4 ∧ SafeSteps s54KgImage u9 ks1 ks1 u11 ∧ u11.pc = S54_PC_ms_read + 52#64 ∧
        u11.getReg .x5 = BitVec.ofNat 64 (c ^^^ 1) ∧
        RegsPreserved [.x5, .x6] u9 u11 ∧ (∀ a, u11.getMem a = u9.getMem a) := by
    have hand : (u9.getReg .x8 &&& 1#64) = if c % 2 = 0 then 0#64 else 1#64 := by
      rw [r09 .x8 (by decide), hs0]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_and, bv_ofNat_toNat_of_lt (by omega), show (1#64 : Word).toNat = 1 from rfl,
        show c &&& 1 = c % 2 from Nat.and_one_is_mod c]
      split <;> simp <;> omega
    by_cases hev : c % 2 = 0
    · have pu10 : u10.pc = S54_PC_ms_read + 52#64 := by
        simp only [hu10, Result.toState, SymState.toState_pc, s54Rd4.res, E.eval, BinOp.eval, CmpOp.eval,
          hand, if_pos hev]
        rfl
      refine ⟨u10, 3, by omega, h4, pu10, ?_, r10, m10⟩
      rw [← sib_no_xor c, if_pos hev]
      simp only [hu10, Result.toState, SymState.toState_getReg, s54Rd4.res, RegFile.get, E.eval, BinOp.eval,
        r09 .x8 (by decide), hs0]; exact (BitVec.ofNat_add c 1).symm
    · have pu10 : u10.pc = S54_PC_ms_read + 48#64 := by
        simp only [hu10, Result.toState, SymState.toState_pc, s54Rd4.res, E.eval, BinOp.eval, CmpOp.eval,
          hand, if_neg hev]
        rfl
      have h5 := symRun_safe_sound s54Rd5 (CodeAt.sub codeAt_ms_read 12 1 (by decide +kernel)) u10 pu10 trivial
      refine ⟨s54Rd5.res.toState u10, 4, le_rfl, (h4.trans h5).of_eq rfl rfl, rfl, ?_,
        r10.trans (SymState.regsPreserved (clob := [.x5]) rfl u10 _) (by decide) (by decide),
        fun a => (SymState.memEq_of_nil rfl u10 _ a).trans (m10 a)⟩
      rw [← sib_no_xor c, if_neg hev]
      simp only [Result.toState, SymState.toState_getReg, s54Rd5.res, RegFile.get, E.eval, BinOp.eval,
        r10 .x8 (by decide), r09 .x8 (by decide), hs0]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
      simp only [BitVec.toNat_ofNat]; omega
  -- 13..29: read sibling bucket head, move to parent, update parent state, reload s9 & ra
  have h11_out : ∀ a : Nat, a < VM_LO →
      (a < bktC + 8 * x ∨ bktC + 8 * x + 8 ≤ a) →
      (0 < tl → a < eb + 24 * (tl - 1) + 16 ∨ eb + 24 * (tl - 1) + 24 ≤ a) →
      u11.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) := by
    intro a ha haB haE
    rw [ms1, mlk _ (by
      intro r hr; rw [htl_eq] at hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rw [bv_ofNat_toNat_of_lt (by omega)]
      rcases hr with rfl | hr
      · exact haB
      · split at hr
        · next hp => simp only [List.mem_singleton] at hr; subst hr; exact haE hp
        · simp at hr),
      m08, m0, if_neg (hne_sp_lo a ha).1, if_neg (hne_sp_lo a ha).2]
  have u11_sh : u11.getMem (u11.getReg .x9 + 40#64) = BitVec.ofNat 64 sh := by
    rw [rs1 .x9 (by decide), r09 .x9 (by decide), ms1, mlk _ (by
      intro r hr
      have h9_hi : VM_HI ≤ (s.getReg .x9 + 40#64).toNat := by
        rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
      rw [htl_eq] at hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | hr
      · dsimp only; omega
      · split at hr
        · next hp =>
          simp only [List.mem_singleton] at hr; subst hr
          have := (htl_cur hp).1; dsimp only; omega
        · simp at hr),
      m08, m0, if_neg (hrow_sep 5 (by decide)).1, if_neg (hrow_sep 5 (by decide)).2]
    exact hsh_val
  have hu11_sib : (u11.getReg .x5 <<< ((u11.getMem (u11.getReg .x9 + 40#64)).toNat % 64)) +
      u11.getReg .x15 + u11.getReg .x30 = BitVec.ofNat 64 (bktD + 8 * x) := by
    rw [u11_t0, u11_sh, bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt hsh,
      rs1 .x15 (by decide), rlk .x15 (by decide), rc3 .x15 (by decide), u5_a5,
      hbktD, rs1 .x30 (by decide), u9_t5, ← BitVec.ofNat_add]
  have hu11_pA : u11.getReg .x22 + ((u11.getReg .x8 >>> ((1#64 : Word).toNat % 64)) <<< ((5#64 : Word).toNat % 64)) =
      BitVec.ofNat 64 (0x110000 + 32 * (c / 2)) := by
    rw [rs1 .x22 (by decide), r09 .x22 (by decide), hs6, rs1 .x8 (by decide), r09 .x8 (by decide), hs0,
      show (1#64 : Word).toNat % 64 = 1 from rfl, show (5#64 : Word).toNat % 64 = 5 from rfl]
    have hshr : (BitVec.ofNat 64 c >>> 1 : Word) = BitVec.ofNat 64 (c / 2) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega),
        Nat.shiftRight_eq_div_pow]
    rw [hshr, bv_shl_ofNat_64 (by decide) (by omega), ← BitVec.ofNat_add]; congr 1; omega
  have hsp_out : ∀ off, off ∈ [112, 136] → u11.getMem (s.getReg .x2 + BitVec.ofNat 64 off) =
      if off = 112 then BitVec.ofNat 64 j else s.getReg .x1 := by
    intro off hoff
    have hk_hi : VM_HI ≤ (s.getReg .x2 + BitVec.ofNat 64 off).toNat := by
      rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]
      rcases (by simpa using hoff : off = 112 ∨ off = 136) with rfl | rfl <;> omega
    rw [ms1, mlk _ (by
      intro r hr; rw [htl_eq] at hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | hr
      · dsimp only; omega
      · split at hr
        · next hp =>
          simp only [List.mem_singleton] at hr; subst hr
          have := (htl_cur hp).1; dsimp only; omega
        · simp at hr), m08, m0]
    rcases (by simpa using hoff : off = 112 ∨ off = 136) with rfl | rfl
    · simp
    · rw [if_neg (by
        intro he
        have := congrArg BitVec.toNat he
        rw [BitVec.toNat_add, BitVec.toNat_add] at this
        simp only [BitVec.toNat_ofNat] at this
        omega), if_pos rfl, if_neg (by decide)]
  have hpA_ne_sp : ∀ o < 32, BitVec.ofNat 64 (0x110000 + 32 * (c / 2) + o) ≠ s.getReg .x2 + 136#64 := by
    intro o ho; exact (hne_sp_lo _ (by omega)).2
  have h6a := symRun_safe_sound s54Rd6a (CodeAt.sub codeAt_ms_read 13 5 (by decide +kernel)) u11 pu11 (by
    simp only [Result.obligsSafe, s54Rd6a.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval,
      BinOp.eval, BitVec.add_zero, show signExtend12 40#12 = 40#64 from rfl, hu11_sib]
    refine ⟨by rw [bv_ofNat_toNat_of_lt (by omega)]; omega,
      ok_sub_lo (a := bktD + 8 * x) (w := 4) (by omega) (by omega), ?_⟩
    rw [rs1 .x9 (by decide), r09 .x9 (by decide)]; exact hrow_ok 5 (by decide))
  set u12 := s54Rd6a.res.toState u11 with hu12
  have r12 : RegsPreserved [.x5, .x6] u11 u12 := SymState.regsPreserved rfl u11 _
  have m12 : ∀ a, u12.getMem a = u11.getMem a := SymState.memEq_of_nil rfl u11 _
  obtain ⟨sibTl, hsibHd, hsibTl, hsibM⟩ := hsib_val
  have hu11_sibM : u11.getMem (BitVec.ofNat 64 (bktD + 8 * x)) = BitVec.ofNat 64 (sibHd + sibTl * 2 ^ 32) := by
    rw [h11_out (bktD + 8 * x) (by omega) (by omega) (fun hp => by have := (htl_cur hp).2.2; omega)]; exact hsibM
  have hu12_t0 : u12.getReg .x5 = BitVec.ofNat 64 sibHd := by
    simp only [hu12, Result.toState, SymState.toState_getReg, s54Rd6a.res, RegFile.get, E.eval,
      BinOp.eval, UnOp.eval, LoadKind.fromWord, show (0 / 4 : Nat) = 0 from rfl, BitVec.add_zero,
      show signExtend12 40#12 = 40#64 from rfl, hu11_sib, hu11_sibM, extractWord32_0_ofNat hsibHd hsibTl]
  have hu12_pA : u12.getReg .x22 + ((u12.getReg .x8 >>> 1) <<< 5) =
      BitVec.ofNat 64 (0x110000 + 32 * (c / 2)) := by
    rw [r12 .x22 (by decide), r12 .x8 (by decide)]
    simpa [show (1#64 : Word).toNat % 64 = 1 from rfl, show (5#64 : Word).toNat % 64 = 5 from rfl] using hu11_pA
  have hsp112 := hsp_ok 112 (by simp)
  have hsp136 := hsp_ok 136 (by simp)
  have h6b := symRun_safe_sound s54Rd6b (CodeAt.sub codeAt_ms_read 18 12 (by decide +kernel)) u12 rfl (by
    simp only [Result.obligsSafe, s54Rd6b.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval,
      BinOp.eval, BitVec.add_zero, show signExtend12 112#12 = 112#64 from rfl,
      show signExtend12 136#12 = 136#64 from rfl, show signExtend12 8#12 = 8#64 from rfl,
      show signExtend12 16#12 = 16#64 from rfl, show signExtend12 24#12 = 24#64 from rfl,
      show (1#64 : Word).toNat % 64 = 1 from rfl, show (5#64 : Word).toNat % 64 = 5 from rfl,
      hu12_pA, r12 .x2 (by decide), rs1 .x2 (by decide), r09 .x2 (by decide)]
    repeat (first
      | exact hsp136
      | exact hsp112
      | (rw [← BitVec.ofNat_add]; exact ok_lo (by omega) (by omega))
      | exact ok_lo (by omega) (by omega)
      | (intro he; rw [← BitVec.ofNat_add] at he; exact hpA_ne_sp _ (by omega) he.symm)
      | (intro he; have := congrArg BitVec.toNat he
         try rw [← BitVec.ofNat_add] at this
         rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this; omega)
      | refine ⟨?_, ?_⟩))
  set u14 := s54Rd6b.res.toState u12 with hu14
  have hret := SafeSteps.of_ret codeAt_ms_read 30 rfl u14 rfl
  have r14b : RegsPreserved [.x1, .x6, .x7, .x8, .x9, .x24, .x25] u12 u14 := SymState.regsPreserved rfl u12 _
  have r14 : RegsPreserved [.x1, .x5, .x6, .x7, .x8, .x9, .x24, .x25] u11 u14 :=
    r12.trans r14b (by decide) (by decide)
  have hu12_p0 : u12.getMem (BitVec.ofNat 64 (0x110000 + 32 * (c / 2))) = BitVec.ofNat 64 nP := by
    rw [m12, h11_out _ (by omega) (by omega) (fun hp => by omega)]; exact hp_cnt
  have hu12_p8 : u12.getMem (BitVec.ofNat 64 (0x110000 + 32 * (c / 2) + 8)) = BitVec.ofNat 64 stP := by
    rw [m12, h11_out _ (by omega) (by omega) (fun hp => by omega)]; exact hp_st
  have h14_mem : ∀ a, u14.getMem a =
      if a = BitVec.ofNat 64 (0x110000 + 32 * (c / 2) + 24) then BitVec.ofNat 64 sibHd
      else if a = BitVec.ofNat 64 (0x110000 + 32 * (c / 2) + 16) then BitVec.ofNat 64 j
      else if a = BitVec.ofNat 64 (0x110000 + 32 * (c / 2) + 8) then BitVec.ofNat 64 (stP + 1)
      else u11.getMem a := by
    intro a
    simp only [hu14, Result.toState, SymState.toState_getMem, s54Rd6b.res, memEval, Addr.eval, E.eval,
      BinOp.eval, BitVec.add_zero, show signExtend12 112#12 = 112#64 from rfl,
      show signExtend12 8#12 = 8#64 from rfl, show signExtend12 16#12 = 16#64 from rfl,
      show signExtend12 24#12 = 24#64 from rfl,
      show (1#64 : Word).toNat % 64 = 1 from rfl, show (5#64 : Word).toNat % 64 = 5 from rfl,
      hu12_pA, r12 .x2 (by decide), rs1 .x2 (by decide), r09 .x2 (by decide), ← BitVec.ofNat_add,
      hu12_t0, hu12_p8, m12, hsp_out 112 (by simp), (BitVec.ofNat_add stP 1).symm]
    rfl
  have hne_p : ∀ o1 o2 : Nat, o1 < 32 → o2 < 32 → o1 ≠ o2 →
      BitVec.ofNat 64 (0x110000 + 32 * (c / 2) + o1) ≠ BitVec.ofNat 64 (0x110000 + 32 * (c / 2) + o2) := by
    intro o1 o2 h1' h2' hne he
    have := congrArg BitVec.toNat he
    rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this; omega
  have u14_ra : u14.getReg .x1 = s.getReg .x1 := by
    simp only [hu14, Result.toState, SymState.toState_getReg, s54Rd6b.res, RegFile.get, E.eval, BinOp.eval,
      show signExtend12 136#12 = 136#64 from rfl, r12 .x2 (by decide), rs1 .x2 (by decide), r09 .x2 (by decide), m12]
    simpa using hsp_out 136 (by simp)
  have hrd0s : s54Rd0.res.steps ≤ 2 := by decide
  have hrd0c : s54Rd0.res.cycles ≤ 2 := by decide
  have hrd3s : s54Rd3.res.steps ≤ 2 := by decide
  have hrd3c : s54Rd3.res.cycles ≤ 3 := by decide
  have hrd6as : s54Rd6a.res.steps ≤ 5 := by decide
  have hrd6ac : s54Rd6a.res.cycles ≤ 8 := by decide
  have hrd6bs : s54Rd6b.res.steps ≤ 12 := by decide
  have hrd6bc : s54Rd6b.res.cycles ≤ 16 := by decide
  refine ⟨_, s54Rd0.res.steps + 1 + 5 + k4 + s54Rd3.res.steps + 1 + klk + ks1 + s54Rd6a.res.steps + s54Rd6b.res.steps + 1,
    s54Rd0.res.cycles + 1 + 8 + k4 + s54Rd3.res.cycles + 1 + clk + ks1 + s54Rd6a.res.cycles + s54Rd6b.res.cycles + 1,
    by omega, by omega,
    (((((((((h0.trans st_c1).trans st_b).trans st4).trans h3).trans st_c3).trans
      st_lk).trans st_s1).trans h6a).trans h6b).trans hret,
    by change u14.getReg .x1 &&& ~~~1#64 = _; rw [u14_ra], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [MachineState.getReg_setPC, hu14, Result.toState, SymState.toState_getReg, s54Rd6b.res,
      RegFile.get, E.eval, BinOp.eval, show (1#64 : Word).toNat % 64 = 1 from rfl,
      r12 .x8 (by decide), rs1 .x8 (by decide), r09 .x8 (by decide), hs0]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega),
      Nat.shiftRight_eq_div_pow]
  · simp only [MachineState.getReg_setPC, hu14, Result.toState, SymState.toState_getReg, s54Rd6b.res,
      RegFile.get, E.eval, BinOp.eval, r12 .x9 (by decide), rs1 .x9 (by decide), r09 .x9 (by decide)]
    rw [BitVec.sub_eq_add_neg]; rfl
  · simp only [MachineState.getReg_setPC, hu14, Result.toState, SymState.toState_getReg, s54Rd6b.res,
      RegFile.get, E.eval, BinOp.eval, show (1#64 : Word).toNat % 64 = 1 from rfl,
      show (5#64 : Word).toNat % 64 = 5 from rfl, hu12_pA]
  · simp only [MachineState.getReg_setPC, hu14, Result.toState, SymState.toState_getReg, s54Rd6b.res,
      RegFile.get, E.eval, BinOp.eval, show (1#64 : Word).toNat % 64 = 1 from rfl,
      show (5#64 : Word).toNat % 64 = 5 from rfl, hu12_pA, BitVec.add_zero, hu12_p0]
  · rw [MachineState.getMem_setPC, h14_mem, if_neg (hne_p 8 24 (by decide) (by decide) (by decide)),
      if_neg (hne_p 8 16 (by decide) (by decide) (by decide)), if_pos rfl]
  · rw [MachineState.getMem_setPC, h14_mem, if_neg (hne_p 16 24 (by decide) (by decide) (by decide)), if_pos rfl]
  · rw [MachineState.getMem_setPC, h14_mem, if_pos rfl]
  · rw [MachineState.getMem_setPC, h14_mem]
    have hne_bA : ∀ o, 8 ≤ o → o < 32 → BitVec.ofNat 64 (bktC + 8 * x) ≠ BitVec.ofNat 64 (0x110000 + 32 * (c / 2) + o) := by
      intro o ho1 ho2 he; have := congrArg BitVec.toNat he
      rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this; omega
    rw [if_neg (hne_bA 24 (by decide) (by decide)), if_neg (hne_bA 16 (by decide) (by decide)),
      if_neg (hne_bA 8 (by decide) (by decide)), ms1]
    have hu9_bC' := u9_bC
    rw [← hx_def, htl_eq, u8_bC, bv_ofNat_toNat_of_lt (by omega)] at hu9_bC'
    rw [htl_eq_s, hmemB, bv_ofNat_toNat_of_lt (by omega)]
    simpa [Nat.mod_eq_of_lt (by omega : hd < 2 ^ 32)] using hu9_bC'
  · intro hp
    rw [MachineState.getMem_setPC, h14_mem, htl_eq_s]
    rw [htl_eq_s] at hp
    have htl_hi' := (htl_cur hp).1
    have hne_e : ∀ o, 8 ≤ o → o < 32 →
        BitVec.ofNat 64 (eb + 24 * (tl - 1) + 16) ≠ BitVec.ofNat 64 (0x110000 + 32 * (c / 2) + o) := by
      intro o ho1 ho2 he; have := congrArg BitVec.toNat he
      rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this; omega
    rw [if_neg (hne_e 24 (by decide) (by decide)), if_neg (hne_e 16 (by decide) (by decide)),
      if_neg (hne_e 8 (by decide) (by decide)), ms1]
    have hu9_tl' := u9_tl (by rw [← hx_def, htl_eq]; exact hp)
    rw [← hx_def, htl_eq] at hu9_tl'
    rw [hu9_tl', m08, m0, if_neg (hne_sp_lo _ (by omega)).1, if_neg (hne_sp_lo _ (by omega)).2]
  · intro r hr
    by_cases h1r : r = .x1
    · subst h1r; rw [MachineState.getReg_setPC, u14_ra]
    · have r14' : r ∉ [Reg.x1, .x5, .x6, .x7, .x8, .x9, .x24, .x25] := by
        intro h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact h1r rfl
        all_goals exact absurd (by decide : _ ∈ _) hr
      have r09' : r ∉ [Reg.x1, .x5, .x6, .x7, .x10, .x13, .x14, .x15, .x28, .x29, .x30, .x31] := by
        intro h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact h1r rfl
        all_goals exact absurd (by decide : _ ∈ _) hr
      rw [MachineState.getReg_setPC, r14 r r14', rs1.mono (by decide) r hr, r09 r r09']
  · intro a ha
    have ha_sp := ha ((s.getReg .x2).toNat + 112, (s.getReg .x2).toNat + 144) (by simp)
    have ha_pA := ha (0x110000 + 32 * (c / 2) + 8, 0x110000 + 32 * (c / 2) + 32) (by simp)
    have ha_bA := ha (bktC + 8 * x, bktC + 8 * x + 8) (by simp)
    dsimp only at ha_sp ha_pA ha_bA
    rw [MachineState.getMem_setPC, h14_mem,
      if_neg (by rintro rfl; rw [bv_ofNat_toNat_of_lt (by omega)] at ha_pA; omega),
      if_neg (by rintro rfl; rw [bv_ofNat_toNat_of_lt (by omega)] at ha_pA; omega),
      if_neg (by rintro rfl; rw [bv_ofNat_toNat_of_lt (by omega)] at ha_pA; omega),
      ms1, mlk a (fun r hr => by
        rw [htl_eq] at hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | hr
        · exact ha_bA
        · split at hr
          · next hp =>
            simp only [List.mem_singleton] at hr; subst hr
            exact ha (eb + 24 * (tl - 1) + 16, eb + 24 * (tl - 1) + 24) (by
              simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, htl_eq_s, hp,
                ↓reduceIte, or_true])
          · simp at hr),
      m08, m0,
      if_neg (by rintro rfl; rw [BitVec.toNat_add] at ha_sp; simp only [BitVec.toNat_ofNat] at ha_sp; omega),
      if_neg (by rintro rfl; rw [BitVec.toNat_add] at ha_sp; simp only [BitVec.toNat_ofNat] at ha_sp; omega)]

end ShrincsGolfCandidate.S2769.Machine.S54Kg
end

/-! ## Formerly module `ShrincsGolfCandidate.Match.Machine.S54KgArith` -/
section
set_option Elab.async false

/-!
# VM-Safe Arithmetic, PRF, Coefficient Extraction & Coset NTT (`S54KgArith.lean`)

Proves `SafeSteps` / `SafeSimRun` correctness for the `P_F = 135 * 2^121 - 2^21 + 1`
64-bit `NatRegs` arithmetic routines and the first three phases of `CODE_ht_tree`
(`0x13e0..0x16f0`):
1. `CODE_mulmod43` (`47w @ 0x117c`), `CODE_mulmod129` (`52w @ 0x1238`),
   `CODE_addmod129` (`28w @ 0x1308`), `CODE_submod129` (`26w @ 0x1378`).
2. `CODE_ht_tree` PRF (`0..19`, `166` `wireHtCall 3 0` queries -> `[0x4000, 0x54c0)`).
3. `CODE_ht_tree` conversion (`20..40`, `329` `coefsOf` limbs -> `[0x6000, 0x8920)`).
4. `CODE_ht_tree` 18-coset 512-pt DIT NTT (`41..193`, `9,064` `startOf` nodes -> `[0x10000, 0x451c0)`).
-/

namespace ShrincsGolfCandidate.S2769.Machine.S54Kg

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2769
open ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2769.Machine.S54KgVmSafe
open ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2769.Machine.FieldRun (joinAns_lt joinAns_limb small_lt)
open ShrincsGolfCandidate.S2769.Machine.TreeField (PrfAnswers prfHeader prfHeader_eq)

set_option maxRecDepth 65536
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

/-! ### 0. Shared Field-Modulus & BitVec Helpers -/

private theorem P_F_val : P_F = 135 * 2 ^ 121 - 2 ^ 21 + 1 := rfl
private theorem P_F_pos : 0 < P_F := by decide
private theorem P_F_lt_2_129 : P_F < 2 ^ 129 := by decide
private theorem P_F_eq_mod : P_F = TreeField.modulus := by decide
private theorem Coset_P_eq : CosetNTT.P = P_F := rfl
private theorem mem_bytes_val : MEMORY_BYTES = 16777216 := rfl

private theorem mulhu_add_mul_eq (a x : Word) :
    (a * x).toNat + (rv64_mulhu a x).toNat * 2 ^ 64 = a.toNat * x.toNat := by
  rw [BitVec.toNat_mul, rv64_mulhu_toNat]; omega

private theorem sltu_64 (x y : Word) :
    (if BitVec.ult x y = true then (1 : Word) else 0).toNat =
      if x.toNat < y.toNat then 1 else 0 :=
  sltu_toNat x y

private theorem bv_add_carry (x y : Word) :
    (x + y).toNat + (if (x + y).toNat < y.toNat then 1 else 0) * 2 ^ 64 =
      x.toNat + y.toNat := by
  have hx := x.isLt; have hy := y.isLt
  rw [BitVec.toNat_add]; split <;> omega

private theorem bv_add_carry_left (x y : Word) :
    (x + y).toNat + (if (x + y).toNat < x.toNat then 1 else 0) * 2 ^ 64 =
      x.toNat + y.toNat := by
  have hx := x.isLt; have hy := y.isLt
  rw [BitVec.toNat_add]; split <;> omega

private theorem not_mem_sub {l1 l2 : List Reg} (h : ∀ r ∈ l1, r ∈ l2) {r : Reg} (hr : r ∉ l2) :
    r ∉ l1 :=
  fun hm => hr (h r hm)

private theorem bv_sub_borrow (x y : Word) :
    (x - y).toNat + y.toNat =
      x.toNat + (if x.toNat < y.toNat then 1 else 0) * 2 ^ 64 := by
  have hx := x.isLt; have hy := y.isLt
  rw [BitVec.toNat_sub]; split <;> omega

private theorem mod64_7 : (7#64 : Word).toNat % 64 = 7 := rfl
private theorem mod64_21 : (21#64 : Word).toNat % 64 = 21 := rfl
private theorem mod64_22 : (22#64 : Word).toNat % 64 = 22 := rfl
private theorem mod64_42 : (42#64 : Word).toNat % 64 = 42 := rfl
private theorem mod64_43 : (43#64 : Word).toNat % 64 = 43 := rfl
private theorem mod64_57 : (57#64 : Word).toNat % 64 = 57 := rfl

private theorem mm_mid_recomb (t1 r : Word) (hr : r.toNat < 135) :
    (t1 + ((r - (t1 >>> 57)) <<< 57)).toNat = t1.toNat % 2 ^ 57 + (r.toNat % 128) * 2 ^ 57 := by
  have ht1 := t1.isLt
  have hsh : (t1 >>> 57).toNat = t1.toNat / 2 ^ 57 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_sub, hsh, Nat.shiftLeft_eq]
  have h1 : t1.toNat = t1.toNat % 2 ^ 57 + (t1.toNat / 2 ^ 57) * 2 ^ 57 := (Nat.mod_add_div' ..).symm
  have h2 : t1.toNat / 2 ^ 57 < 128 := by omega
  have hpow : (2 : Nat) ^ 64 = 128 * 2 ^ 57 := by norm_num
  have h3 : (2 ^ 64 - t1.toNat / 2 ^ 57 + r.toNat) % 2 ^ 64 * 2 ^ 57 % 2 ^ 64 =
      ((128 + r.toNat - t1.toNat / 2 ^ 57) % 128) * 2 ^ 57 := by
    rw [hpow, Nat.mul_mod_mul_right]
    have hdvd : 128 ∣ 128 * 2 ^ 57 := ⟨2 ^ 57, rfl⟩
    have ha : (128 * 2 ^ 57 - t1.toNat / 2 ^ 57 + r.toNat) % (128 * 2 ^ 57) % 128 =
        (128 + r.toNat - t1.toNat / 2 ^ 57) % 128 := by
      rw [Nat.mod_mod_of_dvd _ hdvd]
      omega
    rw [ha]
  rw [h3]; omega

/-! ### 1. `CODE_mulmod43` (`47w @ 0x117c`) -/

def s54Mm43Clob : List Reg := [.x5, .x6, .x7, .x10, .x11, .x12, .x17, .x28, .x30]

shrincs_block s54Mm43A := symRun {} (CODE_mulmod43.take 16) S54_PC_mulmod43 20
shrincs_block s54Mm43B := symRun {} ((CODE_mulmod43.drop 16).take 18) (S54_PC_mulmod43 + 64#64) 24
shrincs_block s54Mm43C := symRun {} ((CODE_mulmod43.drop 34).take 8) (S54_PC_mulmod43 + 136#64) 12
shrincs_block s54Mm43D := symRun {} ((CODE_mulmod43.drop 42).take 4) (S54_PC_mulmod43 + 168#64) 8

private theorem s54_mm43A_val (a b c x d e f : Word)
    (hc : c.toNat ≤ 1) (hf : f.toNat ≤ 1) (hx : x.toNat ≤ 2 ^ 43) (s : MachineState)
    (h10 : s.getReg .x10 = a) (h11 : s.getReg .x11 = b) (h12 : s.getReg .x12 = c)
    (h13 : s.getReg .x13 = x) (h14 : s.getReg .x14 = d) (h15 : s.getReg .x15 = e) (h16 : s.getReg .x16 = f) :
    let u := s54Mm43A.res.toState s
    let V := (a.toNat + b.toNat * 2 ^ 64 + c.toNat * 2 ^ 128) * x.toNat +
      (d.toNat + e.toNat * 2 ^ 64 + f.toNat * 2 ^ 128)
    (u.getReg .x5).toNat + (u.getReg .x6).toNat * 2 ^ 64 + (u.getReg .x28).toNat * 2 ^ 128 = V ∧
    (u.getReg .x28).toNat < 2 ^ 45 := by
  have ha := a.isLt; have hb := b.isLt; have hd := d.isLt; have he := e.isLt
  have hlo := mulhu_add_mul_eq a x
  have hmi := mulhu_add_mul_eq b x
  have hcx : c.toNat * x.toNat ≤ 2 ^ 43 := by
    calc c.toNat * x.toNat ≤ 1 * 2 ^ 43 := Nat.mul_le_mul hc hx
      _ = 2 ^ 43 := Nat.one_mul _
  have hhi : (c * x).toNat = c.toNat * x.toNat := by
    rw [BitVec.toNat_mul, Nat.mod_eq_of_lt (by omega)]
  have hq1 : (rv64_mulhu a x).toNat ≤ 2 ^ 43 := by
    rw [rv64_mulhu_toNat]
    have hmul : a.toNat * x.toNat ≤ (2 ^ 64 - 1) * 2 ^ 43 := Nat.mul_le_mul (by omega) hx
    omega
  have hq2 : (rv64_mulhu b x).toNat ≤ 2 ^ 43 := by
    rw [rv64_mulhu_toNat]
    have hmul : b.toNat * x.toNat ≤ (2 ^ 64 - 1) * 2 ^ 43 := Nat.mul_le_mul (by omega) hx
    omega
  simp only [Result.toState, SymState.toState_getReg, s54Mm43A.res, RegFile.get, E.eval, BinOp.eval,
    h10, h11, h12, h13, h14, h15, h16]
  set c0W : Word := if BitVec.ult (a * x + d) d = true then (1 : Word) else 0
  have hc0 : c0W.toNat = if (a * x + d).toNat < d.toNat then 1 else 0 := sltu_64 (a * x + d) d
  have hc0_le : c0W.toNat ≤ 1 := by rw [hc0]; split <;> omega
  have hc1 := sltu_64 (rv64_mulhu a x + c0W + b * x) (b * x)
  have hc2 := sltu_64 (rv64_mulhu a x + c0W + b * x + e) e
  have hax := (a * x).isLt; have hbx := (b * x).isLt
  have hr1 : (rv64_mulhu a x + c0W).toNat = (rv64_mulhu a x).toNat + c0W.toNat := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
  have h1 := bv_add_carry (a * x) d
  have h2 := bv_add_carry (rv64_mulhu a x + c0W) (b * x)
  have h3 := bv_add_carry (rv64_mulhu a x + c0W + b * x) e
  have hc1_le : (if (rv64_mulhu a x + c0W + b * x).toNat < (b * x).toNat then 1 else 0) ≤ 1 := by split <;> omega
  have hc2_le : (if (rv64_mulhu a x + c0W + b * x + e).toNat < e.toNat then 1 else 0) ≤ 1 := by split <;> omega
  have h4 : (rv64_mulhu b x + c * x +
      (if BitVec.ult (rv64_mulhu a x + c0W + b * x) (b * x) = true then (1 : Word) else 0) +
      (if BitVec.ult (rv64_mulhu a x + c0W + b * x + e) e = true then (1 : Word) else 0) + f).toNat =
      (rv64_mulhu b x).toNat + c.toNat * x.toNat +
      (if (rv64_mulhu a x + c0W + b * x).toNat < (b * x).toNat then 1 else 0) +
      (if (rv64_mulhu a x + c0W + b * x + e).toNat < e.toNat then 1 else 0) + f.toNat := by
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add, hhi, hc1, hc2]
    repeat (rw [Nat.mod_eq_of_lt (by omega)])
  rw [h4]
  constructor
  · have hdist : (a.toNat + b.toNat * 2 ^ 64 + c.toNat * 2 ^ 128) * x.toNat =
        a.toNat * x.toNat + (b.toNat * x.toNat) * 2 ^ 64 + (c.toNat * x.toNat) * 2 ^ 128 := by ring
    rw [hdist]
    linarith
  · omega

private theorem or57_45 (u h : Word) (hu : u.toNat < 2 ^ 45) :
    (u <<< 7 ||| h >>> 57).toNat = u.toNat * 2 ^ 7 + h.toNat / 2 ^ 57 := by
  have hh : h.toNat / 2 ^ 57 < 2 ^ 7 := by have := h.isLt; omega
  have h1 := nat_lor_eq_add_of_shift (b := u.toNat) hh
  rw [Nat.shiftLeft_eq] at h1
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt (by omega : u.toNat * 2 ^ 7 < 2 ^ 64), Nat.or_comm, h1, Nat.add_comm]

private theorem s54_mm43B_val (x5 x6 x28 : Word) (V : Nat)
    (hV_id : x5.toNat + x6.toNat * 2 ^ 64 + x28.toNat * 2 ^ 128 = V)
    (hhi_lt : x28.toNat < 2 ^ 45) (hq_le : V / 2 ^ 121 / 135 ≤ 2 ^ 43)
    (s : MachineState) (h5 : s.getReg .x5 = x5) (h6 : s.getReg .x6 = x6) (h28 : s.getReg .x28 = x28) :
    let v := s54Mm43B.res.toState s
    let top := V / 2 ^ 121
    let q := top / 135
    let r := top % 135
    let S := V % 2 ^ 121 + r * 2 ^ 121 + (2 ^ 21 - 1) * q
    v.getReg .x17 = BitVec.ofNat 64 q ∧
    (v.getReg .x10).toNat + (v.getReg .x11).toNat * 2 ^ 64 + (v.getReg .x12).toNat * 2 ^ 128 = S ∧
    (v.getReg .x12).toNat ≤ 1 := by
  set top := V / 2 ^ 121
  set q := top / 135
  set r := top % 135
  set S := V % 2 ^ 121 + r * 2 ^ 121 + (2 ^ 21 - 1) * q
  have hx5 := x5.isLt; have hx6 := x6.isLt
  have htop_eq : ((x28 <<< 7) ||| (x6 >>> 57)).toNat = top := by
    dsimp only [top]; rw [or57_45 x28 x6 hhi_lt, ← hV_id]; omega
  have hr_lt : r < 135 := Nat.mod_lt _ (by decide)
  set remW := rv64_remu ((x28 <<< 7) ||| (x6 >>> 57)) 135#64
  set qW := rv64_divu ((x28 <<< 7) ||| (x6 >>> 57)) 135#64
  have hqW : qW.toNat = q := by
    rw [rv64_divu_toNat _ _ (by decide), htop_eq]; rfl
  have hrem_eq : remW.toNat = r := by
    rw [rv64_remu_toNat _ _ (by decide), htop_eq]; rfl
  have hcorr_q : ((qW <<< 21) - qW).toNat = (2 ^ 21 - 1) * q := by
    have h21_lt : (2 ^ 21 - 1) * q < 2 ^ 64 := by
      have h1 : (2 ^ 21 - 1) * q ≤ (2 ^ 21 - 1) * 2 ^ 43 := Nat.mul_le_mul_left _ hq_le
      omega
    rw [BitVec.toNat_sub, BitVec.toNat_shiftLeft, hqW, Nat.shiftLeft_eq]
    by_cases hq_max : q < 2 ^ 43
    · have : q * 2 ^ 21 < 2 ^ 64 := by omega
      rw [Nat.mod_eq_of_lt this]; omega
    · have hq_val : q = 2 ^ 43 := by omega
      rw [hq_val]; decide
  have hmid := mm_mid_recomb x6 remW (by rw [hrem_eq]; exact hr_lt)
  rw [hrem_eq] at hmid
  set corrW := (qW <<< 21) - qW
  have hc0 := sltu_64 (x5 + corrW) x5
  have ha0_sum := bv_add_carry_left x5 corrW
  set midW := x6 + ((remW - (x6 >>> 57)) <<< 57)
  set c0W : Word := if BitVec.ult (x5 + corrW) x5 = true then (1 : Word) else 0
  have hc0W_le : c0W.toNat ≤ 1 := by rw [hc0]; split <;> omega
  have hc1 := sltu_64 (midW + c0W) c0W
  have ha1_sum := bv_add_carry midW c0W
  have hr7 : (remW >>> 7).toNat = r / 128 := by
    rw [BitVec.toNat_ushiftRight, hrem_eq, Nat.shiftRight_eq_div_pow]
  have ha2_eq : ((remW >>> 7) + (if BitVec.ult (midW + c0W) c0W = true then (1 : Word) else 0)).toNat =
      r / 128 + (if (midW + c0W).toNat < c0W.toNat then 1 else 0) := by
    rw [BitVec.toNat_add, hr7, hc1, Nat.mod_eq_of_lt (by omega)]
  have hVmod : V % 2 ^ 121 = x5.toNat + x6.toNat % 2 ^ 57 * 2 ^ 64 := by
    rw [← hV_id]; omega
  simp only [Result.toState, SymState.toState_getReg, s54Mm43B.res, RegFile.get, E.eval, BinOp.eval,
    h5, h6, h28, mod64_7, mod64_57, mod64_21]
  refine ⟨?_, ?_, ?_⟩
  · apply BitVec.eq_of_toNat_eq
    rw [hqW, bv_ofNat_toNat_of_lt (by omega)]
  · change (x5 + corrW).toNat + (midW + c0W).toNat * 2 ^ 64 +
        ((remW >>> 7) + (if BitVec.ult (midW + c0W) c0W = true then (1 : Word) else 0)).toNat * 2 ^ 128 = S
    rw [ha2_eq]
    dsimp only [S]
    have hha0 : (x5 + corrW).toNat + c0W.toNat * 2 ^ 64 = x5.toNat + (2 ^ 21 - 1) * q := by
      rw [hc0, ← hcorr_q]; exact ha0_sum
    have hr_split : r = r % 128 + r / 128 * 128 := (Nat.mod_add_div' r 128).symm
    have hmid' : midW.toNat = x6.toNat % 2 ^ 57 + r % 128 * 2 ^ 57 := hmid
    linarith
  · change ((remW >>> 7) + (if BitVec.ult (midW + c0W) c0W = true then (1 : Word) else 0)).toNat ≤ 1
    rw [ha2_eq]
    have : r / 128 ≤ 1 := by omega
    have h128 : r / 128 = 1 → (midW + c0W).toNat < c0W.toNat → False := by
      intro hr1 hlt
      have hrm : r % 128 < 7 := by omega
      have hmid_lt : midW.toNat < 2 ^ 64 - 1 := by omega
      rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)] at hlt
      omega
    by_cases hlt : (midW + c0W).toNat < c0W.toNat
    · rw [if_pos hlt]
      have hr0 : r / 128 = 0 := by by_contra hne; exact h128 (by omega) hlt
      omega
    · rw [if_neg hlt]; omega

private theorem s54_mm43C_val (v10 v11 : Word) (v12_1 : Nat) (S : Nat)
    (hS_eq : v10.toNat + v11.toNat * 2 ^ 64 + v12_1 * 2 ^ 128 = S)
    (hv12 : v12_1 = 1) (hS_bd : S < P_F + 2 ^ 64)
    (s : MachineState) (h10 : s.getReg .x10 = v10) (h11 : s.getReg .x11 = v11) :
    let w := s54Mm43C.res.toState s
    w.getReg .x5 = v10 + 0x1fffff#64 ∧
    (v10 + 0x1fffff#64).toNat + (if (v10 + 0x1fffff#64).toNat < 2 ^ 21 - 1 then 1 else 0) * 2 ^ 64 =
      v10.toNat + (2 ^ 21 - 1) ∧
    (w.getReg .x6 = 7#64 ↔ P_F ≤ S) := by
  have hP : P_F = 135 * 2 ^ 121 - 2 ^ 21 + 1 := rfl
  have hv10 := v10.isLt; have hv11 := v11.isLt
  have hc_corr := sltu_64 (v10 + 0x1fffff#64) 0x1fffff#64
  have hw5_sum : (v10 + 0x1fffff#64).toNat + (if (v10 + 0x1fffff#64).toNat < 2 ^ 21 - 1 then 1 else 0) * 2 ^ 64 =
      v10.toNat + (2 ^ 21 - 1) := by
    rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; split <;> omega
  simp only [Result.toState, SymState.toState_getReg, s54Mm43C.res, RegFile.get, E.eval, BinOp.eval,
    h10, h11, mod64_57]
  refine ⟨trivial, hw5_sum, ?_⟩
  have hw6_toNat : ((v11 + if (v10 + 2097151#64).ult 2097151#64 = true then (1 : Word) else 0) >>> 57).toNat =
      (v11.toNat + (if (v10 + 0x1fffff#64).toNat < 2 ^ 21 - 1 then 1 else 0)) / 2 ^ 57 := by
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_add, hc_corr,
      show (0x1fffff#64 : Word).toNat = 2 ^ 21 - 1 from rfl,
      Nat.mod_eq_of_lt (by omega), Nat.shiftRight_eq_div_pow]
  rw [← BitVec.toNat_inj, hw6_toNat, show (7#64 : Word).toNat = 7 from rfl]
  omega

private theorem mm43_divmod_facts (acc x c : Nat) (hacc : acc < P_F) (hx : x ≤ 2 ^ 43) (hc : c < P_F) :
    let V := acc * x + c
    let top := V / 2 ^ 121
    let q := top / 135
    let r := top % 135
    let S := V % 2 ^ 121 + r * 2 ^ 121 + (2 ^ 21 - 1) * q
    q ≤ 2 ^ 43 ∧ V = q * P_F + S ∧ S < P_F + 2 ^ 64 := by
  intro V top q r S
  have hmul : acc * x ≤ (P_F - 1) * 2 ^ 43 := Nat.mul_le_mul (Nat.le_sub_one_of_lt hacc) hx
  have hV_bd : V ≤ (P_F - 1) * 2 ^ 43 + (P_F - 1) := Nat.add_le_add hmul (Nat.le_sub_one_of_lt hc)
  have hconst : (P_F - 1) * 2 ^ 43 + (P_F - 1) < (2 ^ 43 + 1) * (135 * 2 ^ 121) := by decide
  have hVlt : V < (2 ^ 43 + 1) * (135 * 2 ^ 121) := Nat.lt_of_le_of_lt hV_bd hconst
  have htop_lt : top < (2 ^ 43 + 1) * 135 :=
    Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm (2 ^ 121), Nat.mul_assoc]; exact hVlt)
  have hq_lt : q < 2 ^ 43 + 1 :=
    Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact htop_lt)
  have hq_le : q ≤ 2 ^ 43 := Nat.le_of_lt_succ hq_lt
  have hV_S : V = q * P_F + S := by
    have h1 : V = top * 2 ^ 121 + V % 2 ^ 121 := (Nat.div_add_mod' V (2 ^ 121)).symm
    have h2 : top = q * 135 + r := (Nat.div_add_mod' top 135).symm
    have hP_add : P_F + (2 ^ 21 - 1) = 135 * 2 ^ 121 := by decide
    have hqP : q * P_F + (2 ^ 21 - 1) * q = q * (135 * 2 ^ 121) := by
      rw [Nat.mul_comm (2 ^ 21 - 1) q, ← Nat.left_distrib, hP_add]
    calc V = (q * 135 + r) * 2 ^ 121 + V % 2 ^ 121 := by rw [← h2, ← h1]
      _ = q * (135 * 2 ^ 121) + (V % 2 ^ 121 + r * 2 ^ 121) := by ring
      _ = q * P_F + S := by dsimp only [S]; rw [← hqP]; ring
  have hS_bd : S < P_F + 2 ^ 64 := by
    have hmod : V % 2 ^ 121 < 2 ^ 121 := Nat.mod_lt V (by decide)
    have hr : r ≤ 134 := Nat.le_of_lt_succ (Nat.mod_lt top (by decide))
    have h1 : V % 2 ^ 121 + r * 2 ^ 121 ≤ (2 ^ 121 - 1) + 134 * 2 ^ 121 :=
      Nat.add_le_add (Nat.le_sub_one_of_lt hmod) (Nat.mul_le_mul_right _ hr)
    have h2 : (2 ^ 21 - 1) * q ≤ (2 ^ 21 - 1) * 2 ^ 43 := Nat.mul_le_mul_left _ hq_le
    have h3 : (2 ^ 121 - 1) + 134 * 2 ^ 121 + (2 ^ 21 - 1) * 2 ^ 43 < P_F + 2 ^ 64 := by decide
    exact Nat.lt_of_le_of_lt (Nat.add_le_add h1 h2) h3
  exact ⟨hq_le, hV_S, hS_bd⟩

/-- **`CODE_mulmod43` (`47w @ 0x117c`, VM-safe)**: computes `V = acc * x + c` mod/div `P_F`,
valid for all `acc < P_F`, `x ≤ 2^43`, `c < P_F`! Preserves `.x29`, `.x31`, `sp`, `ra`, and all memory. -/
theorem s54_mulmod43_safe (s : MachineState) (hpc : s.pc = S54_PC_mulmod43)
    (acc x c : Nat) (hacc : acc < P_F) (hx : x ≤ 2 ^ 43) (hc : c < P_F)
    (hA : NatRegs s .x10 .x11 .x12 acc) (hxR : s.getReg .x13 = BitVec.ofNat 64 x)
    (hC : NatRegs s .x14 .x15 .x16 c) :
    ∃ t k cyc, k ≤ 47 ∧ cyc ≤ 75 ∧ SafeSteps s54KgImage s k cyc t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      NatRegs t .x10 .x11 .x12 ((acc * x + c) % P_F) ∧
      t.getReg .x17 = BitVec.ofNat 64 ((acc * x + c) / P_F) ∧
      RegsPreserved s54Mm43Clob s t ∧ (∀ a, t.getMem a = s.getMem a) := by
  have hP : P_F = 135 * 2 ^ 121 - 2 ^ 21 + 1 := rfl
  have hacc_b : acc / 2 ^ 128 ≤ 1 := by omega
  have hc_b : c / 2 ^ 128 ≤ 1 := by omega
  have hA0 : (s.getReg .x10).toNat = acc % 2 ^ 64 := by rw [hA.1, BitVec.toNat_ofNat]
  have hA1 : (s.getReg .x11).toNat = acc / 2 ^ 64 % 2 ^ 64 := by rw [hA.2.1, BitVec.toNat_ofNat]
  have hA2 : (s.getReg .x12).toNat = acc / 2 ^ 128 := by rw [hA.2.2, bv_ofNat_toNat_of_lt (by omega)]
  have hC0 : (s.getReg .x14).toNat = c % 2 ^ 64 := by rw [hC.1, BitVec.toNat_ofNat]
  have hC1 : (s.getReg .x15).toNat = c / 2 ^ 64 % 2 ^ 64 := by rw [hC.2.1, BitVec.toNat_ofNat]
  have hC2 : (s.getReg .x16).toNat = c / 2 ^ 128 := by rw [hC.2.2, bv_ofNat_toNat_of_lt (by omega)]
  have hxN : (s.getReg .x13).toNat = x := by rw [hxR, bv_ofNat_toNat_of_lt (by omega)]
  have hstA := symRun_safe_sound s54Mm43A
    (by have h := CodeAt.sub codeAt_mulmod43 0 16 (by decide +kernel); rwa [BitVec.add_zero] at h)
    s hpc trivial
  have rA : RegsPreserved [.x5, .x6, .x7, .x28, .x30] s (s54Mm43A.res.toState s) := SymState.regsPreserved rfl s _
  have mA : ∀ a, (s54Mm43A.res.toState s).getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have pu_pc : (s54Mm43A.res.toState s).pc = S54_PC_mulmod43 + 64#64 := rfl
  obtain ⟨hV_eq, hhi_lt⟩ := s54_mm43A_val (s.getReg .x10) (s.getReg .x11) (s.getReg .x12)
    (s.getReg .x13) (s.getReg .x14) (s.getReg .x15) (s.getReg .x16)
    (by omega) (by omega) (by omega) s rfl rfl rfl rfl rfl rfl rfl
  generalize s54Mm43A.res.toState s = u at hstA rA mA pu_pc hV_eq hhi_lt
  have hV_id : (u.getReg .x5).toNat + (u.getReg .x6).toNat * 2 ^ 64 + (u.getReg .x28).toNat * 2 ^ 128 = acc * x + c := by
    have ha_sum : (s.getReg .x10).toNat + (s.getReg .x11).toNat * 2 ^ 64 + (s.getReg .x12).toNat * 2 ^ 128 = acc := by
      rw [hA0, hA1, hA2]; omega
    have hc_sum : (s.getReg .x14).toNat + (s.getReg .x15).toNat * 2 ^ 64 + (s.getReg .x16).toNat * 2 ^ 128 = c := by
      rw [hC0, hC1, hC2]; omega
    rw [hV_eq, ha_sum, hc_sum, hxN]
  set V := acc * x + c with hV_def
  set top := V / 2 ^ 121 with htop_def
  set q := top / 135 with hq_def
  set r := top % 135 with hr_def
  set S := V % 2 ^ 121 + r * 2 ^ 121 + (2 ^ 21 - 1) * q with hS_def
  obtain ⟨hq_le, hV_S, hS_bd⟩ : q ≤ 2 ^ 43 ∧ V = q * P_F + S ∧ S < P_F + 2 ^ 64 :=
    mm43_divmod_facts acc x c hacc hx hc
  have hstB := symRun_safe_sound s54Mm43B (CodeAt.sub codeAt_mulmod43 16 18 (by decide +kernel)) u pu_pc trivial
  have rB : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x17, .x28, .x30] u (s54Mm43B.res.toState u) := SymState.regsPreserved rfl u _
  have mB : ∀ a, (s54Mm43B.res.toState u).getMem a = u.getMem a := SymState.memEq_of_nil rfl u _
  have pv_pc : (s54Mm43B.res.toState u).pc =
      if (s54Mm43B.res.toState u).getReg .x12 == 0#64 then S54_PC_mulmod43 + BitVec.ofNat 64 (4 * 46)
      else S54_PC_mulmod43 + 136#64 := by
    simp only [Result.toState, SymState.toState_pc, SymState.toState_getReg, s54Mm43B.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval]
    rfl
  obtain ⟨hq_eq, hS_eq, hS_hi⟩ :
      (s54Mm43B.res.toState u).getReg .x17 = BitVec.ofNat 64 q ∧
      ((s54Mm43B.res.toState u).getReg .x10).toNat + ((s54Mm43B.res.toState u).getReg .x11).toNat * 2 ^ 64 + ((s54Mm43B.res.toState u).getReg .x12).toNat * 2 ^ 128 = S ∧
      ((s54Mm43B.res.toState u).getReg .x12).toNat ≤ 1 :=
    s54_mm43B_val (u.getReg .x5) (u.getReg .x6) (u.getReg .x28) V
      hV_id hhi_lt hq_le u rfl rfl rfl
  generalize s54Mm43B.res.toState u = v at hstB rB mB pv_pc hq_eq hS_eq hS_hi
  clear hV_def htop_def hq_def hr_def hS_def hV_id hV_eq hhi_lt hA0 hA1 hA2 hC0 hC1 hC2 hxN hacc_b hc_b
  by_cases ha2_0 : v.getReg .x12 = 0#64
  · have hS_lt_P : S < P_F := by
      have h0 : (v.getReg .x12).toNat = 0 := by rw [ha2_0]; rfl
      have := (v.getReg .x10).isLt; have := (v.getReg .x11).isLt; omega
    have hdiv : V / P_F = q := ((Nat.div_mod_unique P_F_pos).mpr ⟨by rw [hV_S, Nat.add_comm, Nat.mul_comm], hS_lt_P⟩).1
    have hmod : V % P_F = S := ((Nat.div_mod_unique P_F_pos).mpr ⟨by rw [hV_S, Nat.add_comm, Nat.mul_comm], hS_lt_P⟩).2
    have pv : v.pc = S54_PC_mulmod43 + BitVec.ofNat 64 (4 * 46) := by
      rw [pv_pc, ha2_0]; rfl
    have hret := SafeSteps.of_ret codeAt_mulmod43 46 rfl v pv
    refine ⟨_, 16 + 18 + 1, _, by omega, ?_, (hstA.trans hstB).trans hret,
      by change v.getReg .x1 &&& ~~~1#64 = _; rw [rB .x1 (by decide), rA .x1 (by decide)],
      ?_, ?_, fun r hr => (MachineState.getReg_setPC ..).trans ((rB r hr).trans (rA r (not_mem_sub (by decide) hr))),
      fun a => (MachineState.getMem_setPC ..).trans ((mB a).trans (mA a))⟩
    · have hcA : s54Mm43A.res.cycles ≤ 36 := by decide
      have hcB : s54Mm43B.res.cycles ≤ 38 := by decide
      omega
    · rw [hmod]
      have := (v.getReg .x10).isLt; have := (v.getReg .x11).isLt
      have h0 : (v.getReg .x12).toNat = 0 := by rw [ha2_0]; rfl
      refine ⟨BitVec.eq_of_toNat_eq (by rw [MachineState.getReg_setPC, BitVec.toNat_ofNat]; omega),
        BitVec.eq_of_toNat_eq (by rw [MachineState.getReg_setPC, BitVec.toNat_ofNat]; omega),
        BitVec.eq_of_toNat_eq (by rw [MachineState.getReg_setPC, h0, show S / 2 ^ 128 = 0 by omega]; rfl)⟩
    · rw [MachineState.getReg_setPC, hq_eq, hdiv]
  · have ha2_1 : (v.getReg .x12).toNat = 1 := by
      have hne : (v.getReg .x12).toNat ≠ 0 := fun h => ha2_0 (BitVec.eq_of_toNat_eq h)
      omega
    have pv : v.pc = S54_PC_mulmod43 + 136#64 := by
      rw [pv_pc, if_neg (by simpa [beq_iff_eq] using ha2_0)]
    have hstC := symRun_safe_sound s54Mm43C (CodeAt.sub codeAt_mulmod43 34 8 (by decide +kernel)) v pv trivial
    have rC : RegsPreserved [.x5, .x6, .x30] v (s54Mm43C.res.toState v) := SymState.regsPreserved rfl v _
    have mC : ∀ a, (s54Mm43C.res.toState v).getMem a = v.getMem a := SymState.memEq_of_nil rfl v _
    have pw_pc : (s54Mm43C.res.toState v).pc =
        if (s54Mm43C.res.toState v).getReg .x6 != 7#64 then S54_PC_mulmod43 + BitVec.ofNat 64 (4 * 46)
        else S54_PC_mulmod43 + 168#64 := by
      simp only [Result.toState, SymState.toState_pc, SymState.toState_getReg, s54Mm43C.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval]
      rfl
    have hv10 := (v.getReg .x10).isLt; have hv11 := (v.getReg .x11).isLt
    obtain ⟨hw5, hw5_sum, hge_iff⟩ :
        (s54Mm43C.res.toState v).getReg .x5 = v.getReg .x10 + 0x1fffff#64 ∧
        (v.getReg .x10 + 0x1fffff#64).toNat + (if (v.getReg .x10 + 0x1fffff#64).toNat < 2 ^ 21 - 1 then 1 else 0) * 2 ^ 64 =
          (v.getReg .x10).toNat + (2 ^ 21 - 1) ∧
        ((s54Mm43C.res.toState v).getReg .x6 = 7#64 ↔ P_F ≤ S) :=
      s54_mm43C_val (v.getReg .x10) (v.getReg .x11) (v.getReg .x12).toNat S
        hS_eq ha2_1 hS_bd v rfl rfl
    generalize s54Mm43C.res.toState v = w at hstC rC mC pw_pc hw5 hge_iff
    by_cases hge : P_F ≤ S
    · have hw6_7 : w.getReg .x6 = 7#64 := hge_iff.mpr hge
      have pw : w.pc = S54_PC_mulmod43 + 168#64 := by
        rw [pw_pc, hw6_7]; rfl
      have hstD := symRun_safe_sound s54Mm43D (CodeAt.sub codeAt_mulmod43 42 4 (by decide +kernel)) w pw trivial
      have rD : RegsPreserved [.x10, .x11, .x12, .x17] w (s54Mm43D.res.toState w) := SymState.regsPreserved rfl w _
      have mD : ∀ a, (s54Mm43D.res.toState w).getMem a = w.getMem a := SymState.memEq_of_nil rfl w _
      have pz_pc : (s54Mm43D.res.toState w).pc = S54_PC_mulmod43 + BitVec.ofNat 64 (4 * 46) := rfl
      have hz10 : (s54Mm43D.res.toState w).getReg .x10 = w.getReg .x5 := rfl
      have hz11 : (s54Mm43D.res.toState w).getReg .x11 = 0#64 := rfl
      have hz12 : (s54Mm43D.res.toState w).getReg .x12 = 0#64 := rfl
      have hz17 : (s54Mm43D.res.toState w).getReg .x17 = w.getReg .x17 + 1#64 := rfl
      generalize s54Mm43D.res.toState w = z at hstD rD mD pz_pc hz10 hz11 hz12 hz17
      have hret := SafeSteps.of_ret codeAt_mulmod43 46 rfl z pz_pc
      have hVS_sub : (q + 1) * P_F + (S - P_F) = V := by
        calc (q + 1) * P_F + (S - P_F) = q * P_F + (P_F + (S - P_F)) := by ring
          _ = q * P_F + S := by rw [Nat.add_sub_of_le hge]
          _ = V := hV_S.symm
      have hdiv : V / P_F = q + 1 := ((Nat.div_mod_unique P_F_pos).mpr ⟨by rw [← hVS_sub, Nat.add_comm, Nat.mul_comm], by omega⟩).1
      have hmod : V % P_F = S - P_F := ((Nat.div_mod_unique P_F_pos).mpr ⟨by rw [← hVS_sub, Nat.add_comm, Nat.mul_comm], by omega⟩).2
      have hrem_eq_w5 : (v.getReg .x10 + 0x1fffff#64).toNat = S - P_F := by
        have hlt_w5 : S - P_F < 2 ^ 64 := by omega
        have hv11_ge : (v.getReg .x11).toNat ≥ 7 * 2 ^ 57 - 1 := by omega
        have hcarry_if : (v.getReg .x10 + 0x1fffff#64).toNat < 2 ^ 21 - 1 →
            (v.getReg .x11).toNat = 7 * 2 ^ 57 - 1 := by intro _; omega
        have hS_sub : S - P_F = (v.getReg .x10).toNat + (2 ^ 21 - 1) + ((v.getReg .x11).toNat - (7 * 2 ^ 57 - 1)) * 2 ^ 64 - 2 ^ 64 := by
          omega
        split at hw5_sum <;> omega
      refine ⟨_, 16 + 18 + 8 + 4 + 1, _, by omega, ?_, ((((hstA.trans hstB).trans hstC).trans hstD).trans hret),
        by change z.getReg .x1 &&& ~~~1#64 = _; rw [rD .x1 (by decide), rC .x1 (by decide), rB .x1 (by decide), rA .x1 (by decide)],
        ?_, ?_,
        fun r hr => (MachineState.getReg_setPC ..).trans <| (rD r (not_mem_sub (by decide) hr)).trans <|
          (rC r (not_mem_sub (by decide) hr)).trans <|
          (rB r hr).trans (rA r (not_mem_sub (by decide) hr)),
        fun a => (MachineState.getMem_setPC ..).trans ((mD a).trans ((mC a).trans ((mB a).trans (mA a))))⟩
      · exact (by decide : s54Mm43A.res.cycles + s54Mm43B.res.cycles + s54Mm43C.res.cycles + s54Mm43D.res.cycles + 1 ≤ 75)
      · rw [hmod]
        have hS_small : S - P_F < 2 ^ 64 := by omega
        refine ⟨BitVec.eq_of_toNat_eq (by rw [MachineState.getReg_setPC, hz10, hw5, hrem_eq_w5, bv_ofNat_toNat_of_lt hS_small]),
          BitVec.eq_of_toNat_eq (by rw [MachineState.getReg_setPC, hz11, BitVec.toNat_ofNat]; simp only [BitVec.toNat_ofNat]; omega),
          BitVec.eq_of_toNat_eq (by rw [MachineState.getReg_setPC, hz12, BitVec.toNat_ofNat]; simp only [BitVec.toNat_ofNat]; omega)⟩
      · rw [MachineState.getReg_setPC, hz17, rC .x17 (by decide), hq_eq, hdiv]
        exact (BitVec.ofNat_add q 1).symm
    · have hw6_ne : w.getReg .x6 ≠ 7#64 := fun h => hge (hge_iff.mp h)
      have pw : w.pc = S54_PC_mulmod43 + BitVec.ofNat 64 (4 * 46) := by
        rw [pw_pc, if_pos (by simpa [bne_iff_ne] using hw6_ne)]
      have hret := SafeSteps.of_ret codeAt_mulmod43 46 rfl w pw
      have hdiv : V / P_F = q := ((Nat.div_mod_unique P_F_pos).mpr ⟨by rw [hV_S, Nat.add_comm, Nat.mul_comm], by omega⟩).1
      have hmod : V % P_F = S := ((Nat.div_mod_unique P_F_pos).mpr ⟨by rw [hV_S, Nat.add_comm, Nat.mul_comm], by omega⟩).2
      refine ⟨_, 16 + 18 + 8 + 1, _, by omega, ?_, (((hstA.trans hstB).trans hstC).trans hret),
        by change w.getReg .x1 &&& ~~~1#64 = _; rw [rC .x1 (by decide), rB .x1 (by decide), rA .x1 (by decide)],
        ?_, ?_,
        fun r hr => (MachineState.getReg_setPC ..).trans <| (rC r (not_mem_sub (by decide) hr)).trans <|
          (rB r hr).trans (rA r (not_mem_sub (by decide) hr)),
        fun a => (MachineState.getMem_setPC ..).trans ((mC a).trans ((mB a).trans (mA a)))⟩
      · exact (by decide : s54Mm43A.res.cycles + s54Mm43B.res.cycles + s54Mm43C.res.cycles + 1 ≤ 75)
      · rw [hmod]
        refine ⟨BitVec.eq_of_toNat_eq (by rw [MachineState.getReg_setPC, rC .x10 (by decide), BitVec.toNat_ofNat]; omega),
          BitVec.eq_of_toNat_eq (by rw [MachineState.getReg_setPC, rC .x11 (by decide), BitVec.toNat_ofNat]; omega),
          BitVec.eq_of_toNat_eq (by rw [MachineState.getReg_setPC, rC .x12 (by decide), ha2_1, show S / 2 ^ 128 = 1 by omega]; rfl)⟩
      · rw [MachineState.getReg_setPC, rC .x17 (by decide), hq_eq, hdiv]

/-! ### 2. `CODE_mulmod129` (`52w @ 0x1238`), `CODE_addmod129` (`28w @ 0x1308`), `CODE_submod129` (`26w @ 0x1378`) -/

def s54Mm129Clob : List Reg :=
  [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x28, .x30]

private abbrev KMM129 (k : Nat) : Word := S54_PC_mulmod129 + BitVec.ofNat 64 (4 * k)

shrincs_block s54Mm129A := symRun {} (CODE_mulmod129.take 20) (KMM129 0) 24
shrincs_block s54Mm129B := symRun {} ((CODE_mulmod129.drop 21).take 5) (KMM129 21) 8
shrincs_block s54Mm129C := symRun {} ((CODE_mulmod129.drop 27).take 7) (KMM129 27) 10
shrincs_block s54Mm129D := symRun {} ((CODE_mulmod129.drop 35).take 5) (KMM129 35) 8
shrincs_block s54Mm129E := symRun {} ((CODE_mulmod129.drop 41).take 7) (KMM129 41) 10
shrincs_block s54Mm129F := symRun {} ((CODE_mulmod129.drop 49).take 2) (KMM129 49) 4

private theorem limbs43_of_lt {b : Nat} (hb : b < 2 ^ 129) :
    let b0 := b % 2 ^ 43
    let b1 := b / 2 ^ 43 % 2 ^ 43
    let b2 := b / 2 ^ 86
    b0 < 2 ^ 43 ∧ b1 < 2 ^ 43 ∧ b2 < 2 ^ 43 ∧ b = b0 + 2 ^ 43 * (b1 + 2 ^ 43 * b2) := by
  refine ⟨Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide), by omega, by omega⟩

private theorem mm129_b0_eq (b0 : Nat) (h0 : b0 < 2 ^ 64) :
    ((BitVec.ofNat 64 b0 <<< 21) >>> 21) = BitVec.ofNat 64 (b0 % 2 ^ 43) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, bv_ofNat_toNat_of_lt h0,
    bv_ofNat_toNat_of_lt (lt_trans (Nat.mod_lt _ (by decide)) (by decide)),
    Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  have hpow : (2 : Nat) ^ 64 = 2 ^ 43 * 2 ^ 21 := by norm_num
  rw [hpow, Nat.mul_mod_mul_right, Nat.mul_div_cancel _ (by decide)]

private theorem mm129_b1_eq (b : Nat) (_hb : b < 2 ^ 129) :
    ((((BitVec.ofNat 64 b >>> 43) ||| (BitVec.ofNat 64 (b / 2 ^ 64) <<< 21)) <<< 21) >>> 21) =
      BitVec.ofNat 64 (b / 2 ^ 43 % 2 ^ 43) := by
  have hb0 : b % 2 ^ 64 / 2 ^ 43 < 2 ^ 21 := by omega
  have hb1 : b / 2 ^ 64 % 2 ^ 22 < 2 ^ 43 := by omega
  have hor : ((BitVec.ofNat 64 b >>> 43) ||| (BitVec.ofNat 64 (b / 2 ^ 64) <<< 21)).toNat =
      (b / 2 ^ 43) % 2 ^ 64 := by
    rw [BitVec.toNat_or, BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
    have hpow : (2 : Nat) ^ 64 = 2 ^ 43 * 2 ^ 21 := by norm_num
    have h1 := nat_lor_eq_add_of_shift (b := (b / 2 ^ 64 % 2 ^ 64 * 2 ^ 21) % 2 ^ 64) (a := b % 2 ^ 64 / 2 ^ 43) hb0
    rw [Nat.shiftLeft_eq] at h1
    have hmod : (b / 2 ^ 64 % 2 ^ 64 * 2 ^ 21) % 2 ^ 64 = (b / 2 ^ 64 % 2 ^ 43) * 2 ^ 21 := by
      have hpow : (2 : Nat) ^ 64 = 2 ^ 43 * 2 ^ 21 := by norm_num
      omega
    rw [hmod]
    have h1 := nat_lor_eq_add_of_shift (b := b / 2 ^ 64 % 2 ^ 43) (a := b % 2 ^ 64 / 2 ^ 43) hb0
    rw [Nat.shiftLeft_eq] at h1
    rw [h1]
    omega
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, hor,
    Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow,
    bv_ofNat_toNat_of_lt (lt_trans (Nat.mod_lt _ (by decide)) (by decide))]
  have hpow : (2 : Nat) ^ 64 = 2 ^ 43 * 2 ^ 21 := by norm_num
  omega

private theorem mm129_b2_eq (b : Nat) (hb : b < 2 ^ 129) :
    ((BitVec.ofNat 64 (b / 2 ^ 64) >>> 22) ||| (BitVec.ofNat 64 (b / 2 ^ 128) <<< 42)) =
      BitVec.ofNat 64 (b / 2 ^ 86) := by
  have hb1 : b / 2 ^ 64 % 2 ^ 64 / 2 ^ 22 < 2 ^ 42 := by omega
  have hb2 : b / 2 ^ 128 ≤ 1 := by omega
  have h1 := nat_lor_eq_add_of_shift (b := b / 2 ^ 128) (a := b / 2 ^ 64 % 2 ^ 64 / 2 ^ 22) hb1
  rw [Nat.shiftLeft_eq] at h1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_or, BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
    bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega),
    Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (by omega : b / 2 ^ 128 * 2 ^ 42 < 2 ^ 64), h1]
  omega

/-- **`CODE_mulmod129` (`52w @ 0x1238`, VM-safe)**: computes `(a * b) % P_F` in 64-bit `NatRegs`,
using `48 B` of stack below `sp` (`sp % 8 = 0`, `VM_HI + 48 ≤ sp ≤ MEMORY_BYTES`). -/
theorem s54_mulmod129_safe (s : MachineState) (hpc : s.pc = S54_PC_mulmod129)
    (spVal a b : Nat) (hsp : s.getReg .x2 = BitVec.ofNat 64 spVal)
    (hsp8 : spVal % 8 = 0) (hsplo : VM_HI + 48 ≤ spVal) (hsphi : spVal ≤ MEMORY_BYTES)
    (ha : a < P_F) (hb : b < P_F)
    (hA : NatRegs s .x10 .x11 .x12 a) (hB : NatRegs s .x14 .x15 .x16 b) :
    ∃ t k cyc, k ≤ 290 ∧ cyc ≤ 430 ∧ SafeSteps s54KgImage s k cyc t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      NatRegs t .x10 .x11 .x12 ((a * b) % P_F) ∧
      RegsPreserved s54Mm129Clob s t ∧
      MemEqOutside [(spVal - 48, spVal)] s t := by
  have hmb := mem_bytes_val
  have hb_lt : b < 2 ^ 129 := hb.trans P_F_lt_2_129
  obtain ⟨hb0_lt, hb1_lt, hb2_lt, hb_eq⟩ := limbs43_of_lt hb_lt
  set b0 := b % 2 ^ 43
  set b1 := b / 2 ^ 43 % 2 ^ 43
  set b2 := b / 2 ^ 86
  have hsp_lit : ∀ (c : Word) (off : Nat), off ≤ 40 → off % 8 = 0 →
      c.toNat = 2 ^ 64 - 48 + off →
      s.getReg .x2 + c = BitVec.ofNat 64 (spVal - 48 + off) := by
    intro c off hoff _ hc
    rw [hsp]; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, hc, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
    omega
  have hsp_0 : s.getReg .x2 + 18446744073709551568#64 = BitVec.ofNat 64 (spVal - 48 + 0) :=
    hsp_lit 18446744073709551568#64 0 (by decide) (by decide) (by decide)
  have hsp_8 : s.getReg .x2 + 18446744073709551576#64 = BitVec.ofNat 64 (spVal - 48 + 8) :=
    hsp_lit 18446744073709551576#64 8 (by decide) (by decide) (by decide)
  have hsp_16 : s.getReg .x2 + 18446744073709551584#64 = BitVec.ofNat 64 (spVal - 48 + 16) :=
    hsp_lit 18446744073709551584#64 16 (by decide) (by decide) (by decide)
  have hsp_24 : s.getReg .x2 + 18446744073709551592#64 = BitVec.ofNat 64 (spVal - 48 + 24) :=
    hsp_lit 18446744073709551592#64 24 (by decide) (by decide) (by decide)
  have hsp_32 : s.getReg .x2 + 18446744073709551600#64 = BitVec.ofNat 64 (spVal - 48 + 32) :=
    hsp_lit 18446744073709551600#64 32 (by decide) (by decide) (by decide)
  have hsp_40 : s.getReg .x2 + 18446744073709551608#64 = BitVec.ofNat 64 (spVal - 48 + 40) :=
    hsp_lit 18446744073709551608#64 40 (by decide) (by decide) (by decide)
  have hsp_off_ok : ∀ off : Nat, off ≤ 40 → off % 8 = 0 →
      safeAccessValid (BitVec.ofNat 64 (spVal - 48 + off)) 8 = true := by
    intro off hoff hoff8
    exact ok_hi (by omega) (by omega) (by omega)
  have hsp_add_ok : ∀ off : Nat, off ≤ 40 → off % 8 = 0 →
      safeAccessValid (BitVec.ofNat 64 (spVal - 48) + BitVec.ofNat 64 off) 8 = true := by
    intro off hoff hoff8
    rw [← BitVec.ofNat_add]; exact hsp_off_ok off hoff hoff8
  have hA_run := symRun_safe_sound s54Mm129A
    (by have h := CodeAt.sub codeAt_mulmod129 0 20 (by decide +kernel); rwa [BitVec.add_zero] at h)
    s hpc (by
      simp only [Result.obligsSafe, s54Mm129A.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BinOp.eval,
        BitVec.add_zero, hsp_0, hsp_8, hsp_16, hsp_24, hsp_32, hsp_40]
      exact ⟨hsp_off_ok 32 (by decide) (by decide), hsp_off_ok 24 (by decide) (by decide),
        hsp_off_ok 16 (by decide) (by decide), hsp_off_ok 8 (by decide) (by decide),
        hsp_off_ok 0 (by decide) (by decide), hsp_off_ok 40 (by decide) (by decide)⟩)
  set u1 := s54Mm129A.res.toState s with hu1
  have r1 : RegsPreserved [.x2, .x5, .x6, .x13, .x14, .x15, .x16] s u1 := SymState.regsPreserved rfl s _
  have pu1 : u1.pc = KMM129 20 := rfl
  have hsp1 : u1.getReg .x2 = BitVec.ofNat 64 (spVal - 48) := by
    simp only [hu1, Result.toState, SymState.toState_getReg, s54Mm129A.res, RegFile.get, E.eval, BinOp.eval]
    simpa only [Nat.add_zero] using hsp_0
  have m1_slot : ∀ off : Nat, off ≤ 40 →
      u1.getMem (BitVec.ofNat 64 (spVal - 48 + off)) =
        if off = 32 then BitVec.ofNat 64 b1
        else if off = 24 then BitVec.ofNat 64 b0
        else if off = 16 then BitVec.ofNat 64 (a / 2 ^ 128)
        else if off = 8 then BitVec.ofNat 64 (a / 2 ^ 64 % 2 ^ 64)
        else if off = 0 then BitVec.ofNat 64 a
        else if off = 40 then s.getReg .x1
        else s.getMem (BitVec.ofNat 64 (spVal - 48 + off)) := by
    intro off hoff
    have ha1_eq : BitVec.ofNat 64 (a / 2 ^ 64) = BitVec.ofNat 64 (a / 2 ^ 64 % 2 ^ 64) := by
      apply BitVec.eq_of_toNat_eq; simp
    have hslot_ne : ∀ o1 o2 : Nat, o1 ≤ 40 → o2 ≤ 40 → o1 ≠ o2 →
        BitVec.ofNat 64 (spVal - 48 + o1) ≠ BitVec.ofNat 64 (spVal - 48 + o2) := by
      intro o1 o2 ho1 ho2 hne he
      have := congrArg BitVec.toNat he
      rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this; omega
    simp only [hu1, Result.toState, SymState.toState_getMem, s54Mm129A.res, memEval, Addr.eval, E.eval, BinOp.eval,
      BitVec.add_zero, hsp_0, hsp_8, hsp_16, hsp_24, hsp_32, hsp_40]
    by_cases h32 : off = 32
    · subst h32; simp only [↓reduceIte, hB.1, hB.2.1, mod64_43, mod64_21]
      exact mm129_b1_eq b hb_lt
    · rw [if_neg (hslot_ne off 32 hoff (by decide) h32), if_neg h32]
      by_cases h24 : off = 24
      · subst h24
        have hb_mod64 : BitVec.ofNat 64 b = BitVec.ofNat 64 (b % 2 ^ 64) :=
          BitVec.eq_of_toNat_eq (by simp)
        rw [if_pos rfl, if_pos rfl, hB.1, mod64_21, hb_mod64, mm129_b0_eq (b % 2 ^ 64) (Nat.mod_lt _ (by decide))]
        exact congrArg (BitVec.ofNat 64) (Nat.mod_mod_of_dvd b (Nat.pow_dvd_pow 2 (by decide)))
      · rw [if_neg (hslot_ne off 24 hoff (by decide) h24), if_neg h24]
        by_cases h16 : off = 16
        · subst h16; rw [if_pos rfl, if_pos rfl, hA.2.2]
        · rw [if_neg (hslot_ne off 16 hoff (by decide) h16), if_neg h16]
          by_cases h8 : off = 8
          · subst h8; rw [if_pos rfl, if_pos rfl, hA.2.1, ha1_eq]
          · rw [if_neg (hslot_ne off 8 hoff (by decide) h8), if_neg h8]
            by_cases h0 : off = 0
            · subst h0; rw [if_pos rfl, if_pos rfl, hA.1]
            · rw [if_neg (hslot_ne off 0 hoff (by decide) h0), if_neg h0]
              by_cases h40 : off = 40
              · subst h40; rw [if_pos rfl, if_pos rfl]
              · rw [if_neg (hslot_ne off 40 hoff (by decide) h40), if_neg h40]
  have hm1_out : MemEqOutside [(spVal - 48, spVal)] s u1 := by
    intro addr ha
    have h0 := ha (spVal - 48, spVal) (by simp); dsimp only at h0
    have hne_sp : ∀ off : Nat, off ≤ 40 → addr ≠ BitVec.ofNat 64 (spVal - 48 + off) := by
      intro off hoff heq
      rw [heq, bv_ofNat_toNat_of_lt (by omega)] at h0; omega
    rw [hu1, Result.toState, SymState.toState_getMem, memEval_eq_of_ne]
    intro kv hkv
    simp only [s54Mm129A.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [Addr.eval, E.eval, BinOp.eval, BitVec.add_zero, hsp_0, hsp_8, hsp_16, hsp_24, hsp_32, hsp_40]
    · exact hne_sp 32 (by decide)
    · exact hne_sp 24 (by decide)
    · exact hne_sp 16 (by decide)
    · exact hne_sp 8 (by decide)
    · exact hne_sp 0 (by decide)
    · exact hne_sp 40 (by decide)
  have u1_b2 : u1.getReg .x13 = BitVec.ofNat 64 b2 := by
    simp only [hu1, Result.toState, SymState.toState_getReg, s54Mm129A.res, RegFile.get, E.eval, BinOp.eval]
    rw [hB.2.1, hB.2.2, mod64_22, mod64_42]
    exact mm129_b2_eq b hb_lt
  -- Call 1: r1 = (a * b2) % P_F
  obtain ⟨c1, st_c1, pc1, ra1, ra1_a, rc1, mc1⟩ :=
    s54_call_safe (tgt := S54_PC_mulmod43) (CodeAt.sub codeAt_mulmod129 20 1 (by decide +kernel)) rfl (by decide) u1 pu1
  obtain ⟨u2, k1, cy1, hk1, hcy1, st_m1, pu2, hA2, _, rm1, mm1⟩ :=
    s54_mulmod43_safe c1 pc1 a b2 0 ha (by omega) P_F_pos
      ⟨(rc1 .x10 (by decide)).trans ((r1 .x10 (by decide)).trans hA.1),
       (rc1 .x11 (by decide)).trans ((r1 .x11 (by decide)).trans hA.2.1),
       (rc1 .x12 (by decide)).trans ((r1 .x12 (by decide)).trans hA.2.2)⟩
      ((rc1 .x13 (by decide)).trans u1_b2)
      ⟨(rc1 .x14 (by decide)).trans rfl, (rc1 .x15 (by decide)).trans rfl, (rc1 .x16 (by decide)).trans rfl⟩
  rw [Nat.add_zero] at hA2
  have pu2' : u2.pc = KMM129 21 := by rw [pu2, ra1_a]; decide
  -- Block B + Call 2: r2 = (r1 * 2^43) % P_F
  have hB_run := symRun_safe_sound s54Mm129B (CodeAt.sub codeAt_mulmod129 21 5 (by decide +kernel)) u2 pu2' trivial
  set u3 := s54Mm129B.res.toState u2 with hu3
  have rB : RegsPreserved [.x13, .x14, .x15, .x16] u2 u3 := SymState.regsPreserved rfl u2 _
  have mB : ∀ addr, u3.getMem addr = u2.getMem addr := SymState.memEq_of_nil rfl u2 _
  obtain ⟨c2, st_c2, pc2, ra2, ra2_a, rc2, mc2⟩ :=
    s54_call_safe (tgt := S54_PC_mulmod43) (CodeAt.sub codeAt_mulmod129 26 1 (by decide +kernel)) rfl (by decide) u3 rfl
  obtain ⟨u4, k2, cy2, hk2, hcy2, st_m2, pu4, hA4, _, rm2, mm2⟩ :=
    s54_mulmod43_safe c2 pc2 ((a * b2) % P_F) (2 ^ 43) 0 (Nat.mod_lt _ P_F_pos) le_rfl P_F_pos
      ⟨(rc2 .x10 (by decide)).trans ((rB .x10 (by decide)).trans hA2.1),
       (rc2 .x11 (by decide)).trans ((rB .x11 (by decide)).trans hA2.2.1),
       (rc2 .x12 (by decide)).trans ((rB .x12 (by decide)).trans hA2.2.2)⟩
      (by rw [rc2 .x13 (by decide)]; rfl)
      ⟨(rc2 .x14 (by decide)).trans rfl, (rc2 .x15 (by decide)).trans rfl, (rc2 .x16 (by decide)).trans rfl⟩
  rw [Nat.add_zero] at hA4
  have pu4' : u4.pc = KMM129 27 := by rw [pu4, ra2_a]; decide
  -- Block C + Call 3: r3 = (a * b1 + r2) % P_F
  have hsp_mem : ∀ o, u4.getMem (BitVec.ofNat 64 (spVal - 48 + o)) = u1.getMem (BitVec.ofNat 64 (spVal - 48 + o)) := by
    intro o; rw [mm2, mc2, mB, mm1, mc1]
  have u4_sp : u4.getReg .x2 = BitVec.ofNat 64 (spVal - 48) :=
    (rm2 .x2 (by decide)).trans <| (rc2 .x2 (by decide)).trans <| (rB .x2 (by decide)).trans <|
      (rm1 .x2 (by decide)).trans <| (rc1 .x2 (by decide)).trans hsp1
  have hC_run := symRun_safe_sound s54Mm129C (CodeAt.sub codeAt_mulmod129 27 7 (by decide +kernel)) u4 pu4' (by
    simp only [Result.obligsSafe, s54Mm129C.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval,
      u4_sp, BitVec.add_zero]
    exact ⟨hsp_add_ok 32 (by decide) (by decide), hsp_add_ok 16 (by decide) (by decide),
      hsp_add_ok 8 (by decide) (by decide), by simpa only [Nat.add_zero] using hsp_off_ok 0 (by decide) (by decide)⟩)
  set u5 := s54Mm129C.res.toState u4 with hu5
  have rC : RegsPreserved [.x10, .x11, .x12, .x13, .x14, .x15, .x16] u4 u5 := SymState.regsPreserved rfl u4 _
  have mC : ∀ addr, u5.getMem addr = u4.getMem addr := SymState.memEq_of_nil rfl u4 _
  have ha_mod : BitVec.ofNat 64 (a / 2 ^ 64 % 2 ^ 64) = BitVec.ofNat 64 (a / 2 ^ 64) := by
    apply BitVec.eq_of_toNat_eq; simp
  have u5_A : NatRegs u5 .x10 .x11 .x12 a := by
    refine ⟨?_, ?_, ?_⟩ <;> simp only [hu5, Result.toState, SymState.toState_getReg, s54Mm129C.res, RegFile.get, E.eval, BinOp.eval]
    · rw [u4_sp, show BitVec.ofNat 64 (spVal - 48) = BitVec.ofNat 64 (spVal - 48 + 0) from rfl, hsp_mem 0, m1_slot 0 (by decide)]; rfl
    · rw [u4_sp, ← BitVec.ofNat_add, hsp_mem 8, m1_slot 8 (by decide)]
      change BitVec.ofNat 64 (a / 2 ^ 64 % 2 ^ 64) = _; exact ha_mod
    · rw [u4_sp, ← BitVec.ofNat_add, hsp_mem 16, m1_slot 16 (by decide)]; rfl
  have u5_13 : u5.getReg .x13 = BitVec.ofNat 64 b1 := by
    simp only [hu5, Result.toState, SymState.toState_getReg, s54Mm129C.res, RegFile.get, E.eval, BinOp.eval]
    rw [u4_sp, ← BitVec.ofNat_add, hsp_mem 32, m1_slot 32 (by decide)]; rfl
  have u5_C : NatRegs u5 .x14 .x15 .x16 (((a * b2) % P_F * 2 ^ 43) % P_F) := by
    simp only [NatRegs, hu5, Result.toState, SymState.toState_getReg, s54Mm129C.res, RegFile.get, E.eval]
    exact ⟨hA4.1, hA4.2.1, hA4.2.2⟩
  obtain ⟨c3, st_c3, pc3, ra3, ra3_a, rc3, mc3⟩ :=
    s54_call_safe (tgt := S54_PC_mulmod43) (CodeAt.sub codeAt_mulmod129 34 1 (by decide +kernel)) rfl (by decide) u5 rfl
  obtain ⟨u6, k3, cy3, hk3, hcy3, st_m3, pu6, hA6, _, rm3, mm3⟩ :=
    s54_mulmod43_safe c3 pc3 a b1 (((a * b2) % P_F * 2 ^ 43) % P_F) ha (by omega) (Nat.mod_lt _ P_F_pos)
      ⟨(rc3 .x10 (by decide)).trans u5_A.1, (rc3 .x11 (by decide)).trans u5_A.2.1, (rc3 .x12 (by decide)).trans u5_A.2.2⟩
      ((rc3 .x13 (by decide)).trans u5_13)
      ⟨(rc3 .x14 (by decide)).trans u5_C.1, (rc3 .x15 (by decide)).trans u5_C.2.1, (rc3 .x16 (by decide)).trans u5_C.2.2⟩
  have pu6' : u6.pc = KMM129 35 := by rw [pu6, ra3_a]; decide
  -- Block D + Call 4: r4 = (r3 * 2^43) % P_F
  have hD_run := symRun_safe_sound s54Mm129D (CodeAt.sub codeAt_mulmod129 35 5 (by decide +kernel)) u6 pu6' trivial
  set u7 := s54Mm129D.res.toState u6 with hu7
  have rD : RegsPreserved [.x13, .x14, .x15, .x16] u6 u7 := SymState.regsPreserved rfl u6 _
  have mD : ∀ addr, u7.getMem addr = u6.getMem addr := SymState.memEq_of_nil rfl u6 _
  obtain ⟨c4, st_c4, pc4, ra4, ra4_a, rc4, mc4⟩ :=
    s54_call_safe (tgt := S54_PC_mulmod43) (CodeAt.sub codeAt_mulmod129 40 1 (by decide +kernel)) rfl (by decide) u7 rfl
  obtain ⟨u8, k4, cy4, hk4, hcy4, st_m4, pu8, hA8, _, rm4, mm4⟩ :=
    s54_mulmod43_safe c4 pc4 _ (2 ^ 43) 0 (Nat.mod_lt _ P_F_pos) le_rfl P_F_pos
      ⟨(rc4 .x10 (by decide)).trans ((rD .x10 (by decide)).trans hA6.1),
       (rc4 .x11 (by decide)).trans ((rD .x11 (by decide)).trans hA6.2.1),
       (rc4 .x12 (by decide)).trans ((rD .x12 (by decide)).trans hA6.2.2)⟩
      (by rw [rc4 .x13 (by decide)]; rfl)
      ⟨(rc4 .x14 (by decide)).trans rfl, (rc4 .x15 (by decide)).trans rfl, (rc4 .x16 (by decide)).trans rfl⟩
  rw [Nat.add_zero] at hA8
  have pu8' : u8.pc = KMM129 41 := by rw [pu8, ra4_a]; decide
  -- Block E + Call 5: r5 = (a * b0 + r4) % P_F
  have hsp_mem2 : ∀ o, u8.getMem (BitVec.ofNat 64 (spVal - 48 + o)) = u1.getMem (BitVec.ofNat 64 (spVal - 48 + o)) := by
    intro o; rw [mm4, mc4, mD, mm3, mc3, mC, hsp_mem]
  have u8_sp : u8.getReg .x2 = BitVec.ofNat 64 (spVal - 48) :=
    (rm4 .x2 (by decide)).trans <| (rc4 .x2 (by decide)).trans <| (rD .x2 (by decide)).trans <|
      (rm3 .x2 (by decide)).trans <| (rc3 .x2 (by decide)).trans <| (rC .x2 (by decide)).trans u4_sp
  have hE_run := symRun_safe_sound s54Mm129E (CodeAt.sub codeAt_mulmod129 41 7 (by decide +kernel)) u8 pu8' (by
    simp only [Result.obligsSafe, s54Mm129E.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval,
      u8_sp, BitVec.add_zero]
    exact ⟨hsp_add_ok 24 (by decide) (by decide), hsp_add_ok 16 (by decide) (by decide),
      hsp_add_ok 8 (by decide) (by decide), by simpa only [Nat.add_zero] using hsp_off_ok 0 (by decide) (by decide)⟩)
  set u9 := s54Mm129E.res.toState u8 with hu9
  have rE : RegsPreserved [.x10, .x11, .x12, .x13, .x14, .x15, .x16] u8 u9 := SymState.regsPreserved rfl u8 _
  have mE : ∀ addr, u9.getMem addr = u8.getMem addr := SymState.memEq_of_nil rfl u8 _
  have u9_A : NatRegs u9 .x10 .x11 .x12 a := by
    refine ⟨?_, ?_, ?_⟩ <;> simp only [hu9, Result.toState, SymState.toState_getReg, s54Mm129E.res, RegFile.get, E.eval, BinOp.eval]
    · rw [u8_sp, show BitVec.ofNat 64 (spVal - 48) = BitVec.ofNat 64 (spVal - 48 + 0) from rfl, hsp_mem2 0, m1_slot 0 (by decide)]; rfl
    · rw [u8_sp, ← BitVec.ofNat_add, hsp_mem2 8, m1_slot 8 (by decide)]
      change BitVec.ofNat 64 (a / 2 ^ 64 % 2 ^ 64) = _; exact ha_mod
    · rw [u8_sp, ← BitVec.ofNat_add, hsp_mem2 16, m1_slot 16 (by decide)]; rfl
  have u9_13 : u9.getReg .x13 = BitVec.ofNat 64 b0 := by
    simp only [hu9, Result.toState, SymState.toState_getReg, s54Mm129E.res, RegFile.get, E.eval, BinOp.eval]
    rw [u8_sp, ← BitVec.ofNat_add, hsp_mem2 24, m1_slot 24 (by decide)]; rfl
  have u9_C : NatRegs u9 .x14 .x15 .x16 (((a * b1 + a * b2 % P_F * 2 ^ 43 % P_F) % P_F * 2 ^ 43) % P_F) := by
    simp only [NatRegs, hu9, Result.toState, SymState.toState_getReg, s54Mm129E.res, RegFile.get, E.eval]
    exact ⟨hA8.1, hA8.2.1, hA8.2.2⟩
  obtain ⟨c5, st_c5, pc5, ra5, ra5_a, rc5, mc5⟩ :=
    s54_call_safe (tgt := S54_PC_mulmod43) (CodeAt.sub codeAt_mulmod129 48 1 (by decide +kernel)) rfl (by decide) u9 rfl
  obtain ⟨u10, k5, cy5, hk5, hcy5, st_m5, pu10, hA10, _, rm5, mm5⟩ :=
    s54_mulmod43_safe c5 pc5 a b0 _ ha (by omega) (Nat.mod_lt _ P_F_pos)
      ⟨(rc5 .x10 (by decide)).trans u9_A.1, (rc5 .x11 (by decide)).trans u9_A.2.1, (rc5 .x12 (by decide)).trans u9_A.2.2⟩
      ((rc5 .x13 (by decide)).trans u9_13)
      ⟨(rc5 .x14 (by decide)).trans u9_C.1, (rc5 .x15 (by decide)).trans u9_C.2.1, (rc5 .x16 (by decide)).trans u9_C.2.2⟩
  have pu10' : u10.pc = KMM129 49 := by rw [pu10, ra5_a]; decide
  have u10_sp : u10.getReg .x2 = BitVec.ofNat 64 (spVal - 48) :=
    (rm5 .x2 (by decide)).trans <| (rc5 .x2 (by decide)).trans <| (rE .x2 (by decide)).trans u8_sp
  have hF_run := symRun_safe_sound s54Mm129F (CodeAt.sub codeAt_mulmod129 49 2 (by decide +kernel)) u10 pu10' (by
    simp only [Result.obligsSafe, s54Mm129F.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, u10_sp]
    exact hsp_add_ok 40 (by decide) (by decide))
  set u11 := s54Mm129F.res.toState u10 with hu11
  have rF : RegsPreserved [.x1, .x2] u10 u11 := SymState.regsPreserved rfl u10 _
  have mF : ∀ addr, u11.getMem addr = u10.getMem addr := SymState.memEq_of_nil rfl u10 _
  have hret := SafeSteps.of_ret codeAt_mulmod129 51 rfl u11 rfl
  have u11_ra : u11.getReg .x1 = s.getReg .x1 := by
    simp only [hu11, Result.toState, SymState.toState_getReg, s54Mm129F.res, RegFile.get, E.eval, BinOp.eval]
    rw [u10_sp, ← BitVec.ofNat_add, mm5, mc5, mE, hsp_mem2 40, m1_slot 40 (by decide)]; rfl
  have u11_sp : u11.getReg .x2 = BitVec.ofNat 64 spVal := by
    simp only [hu11, Result.toState, SymState.toState_getReg, s54Mm129F.res, RegFile.get, E.eval, BinOp.eval, u10_sp]
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega),
      bv_ofNat_toNat_of_lt (by omega)]; simp only [BitVec.toNat_ofNat]; omega
  have hmath : (a * b0 + ((a * b1 + (a * b2) % P_F * 2 ^ 43 % P_F) % P_F * 2 ^ 43) % P_F) % P_F = (a * b) % P_F := by
    change (a * b0 + ((a * b1 + (a * b2) % P_F * 2 ^ 43 % P_F) % P_F * 2 ^ 43) % P_F) ≡ a * b [MOD P_F]
    have h1 : (a * b2) % P_F * 2 ^ 43 % P_F ≡ a * b2 * 2 ^ 43 [MOD P_F] :=
      (Nat.mod_modEq _ _).trans ((Nat.mod_modEq _ _).mul_right _)
    have h2 : (a * b1 + (a * b2) % P_F * 2 ^ 43 % P_F) % P_F * 2 ^ 43 % P_F ≡
        (a * b1 + a * b2 * 2 ^ 43) * 2 ^ 43 [MOD P_F] :=
      (Nat.mod_modEq _ _).trans (((Nat.mod_modEq _ _).trans (h1.add_left _)).mul_right _)
    have h3 : a * b0 + (a * b1 + a * b2 * 2 ^ 43) * 2 ^ 43 = a * b := by rw [hb_eq]; ring
    rw [← h3]
    exact h2.add_left _
  have hsteps := (((((((((((((hA_run.trans st_c1).trans st_m1).trans hB_run).trans st_c2).trans st_m2).trans
    hC_run).trans st_c3).trans st_m3).trans hD_run).trans st_c4).trans st_m4).trans hE_run).trans st_c5).trans st_m5 |>.trans hF_run |>.trans hret
  have hs_blk : s54Mm129A.res.steps + s54Mm129B.res.steps + s54Mm129C.res.steps +
      s54Mm129D.res.steps + s54Mm129E.res.steps + s54Mm129F.res.steps + 6 ≤ 55 := by decide
  have hc_blk : s54Mm129A.res.cycles + s54Mm129B.res.cycles + s54Mm129C.res.cycles +
      s54Mm129D.res.cycles + s54Mm129E.res.cycles + s54Mm129F.res.cycles + 6 ≤ 55 := by decide
  refine ⟨_, _, _, by omega, by omega, hsteps,
    by change u11.getReg .x1 &&& ~~~1#64 = _; rw [u11_ra],
    ?_, ?_, ?_⟩
  · rw [← hmath]
    exact ⟨(MachineState.getReg_setPC ..).trans ((rF .x10 (by decide)).trans hA10.1),
      (MachineState.getReg_setPC ..).trans ((rF .x11 (by decide)).trans hA10.2.1),
      (MachineState.getReg_setPC ..).trans ((rF .x12 (by decide)).trans hA10.2.2)⟩
  · intro r hr
    by_cases hr1 : r = .x1
    · subst hr1; exact (MachineState.getReg_setPC ..).trans u11_ra
    · by_cases hr2 : r = .x2
      · subst hr2; exact (MachineState.getReg_setPC ..).trans (u11_sp.trans hsp.symm)
      · exact (MachineState.getReg_setPC ..).trans <| (rF r (by simp [hr1, hr2])).trans <|
          (rm5 r (not_mem_sub (by decide) hr)).trans <|
          (rc5 r (by simp [hr1])).trans <|
          (rE r (not_mem_sub (by decide) hr)).trans <|
          (rm4 r (not_mem_sub (by decide) hr)).trans <|
          (rc4 r (by simp [hr1])).trans <|
          (rD r (not_mem_sub (by decide) hr)).trans <|
          (rm3 r (not_mem_sub (by decide) hr)).trans <|
          (rc3 r (by simp [hr1])).trans <|
          (rC r (not_mem_sub (by decide) hr)).trans <|
          (rm2 r (not_mem_sub (by decide) hr)).trans <|
          (rc2 r (by simp [hr1])).trans <|
          (rB r (not_mem_sub (by decide) hr)).trans <|
          (rm1 r (not_mem_sub (by decide) hr)).trans <|
          (rc1 r (by simp [hr1])).trans <|
          r1 r (by intro hm; rcases (by simpa using hm : r = .x2 ∨ r ∈ [.x5, .x6, .x13, .x14, .x15, .x16]) with rfl | hm'; exact hr2 rfl; exact not_mem_sub (by decide) hr hm')
  · intro addr ha
    rw [MachineState.getMem_setPC, mF, mm5, mc5, mE, mm4, mc4, mD, mm3, mc3, mC, mm2, mc2, mB, mm1, mc1, hm1_out addr ha]

/-! ### `CODE_addmod129` (`28w @ 0x1308`) and `CODE_submod129` (`26w @ 0x1378`) -/

def s54AmClob : List Reg := [.x5, .x6, .x7, .x10, .x11, .x12, .x14, .x15, .x28, .x30]
shrincs_block s54AmA := symRun {} (CODE_addmod129.take 24) S54_PC_addmod129 28
shrincs_block s54AmB := symRun {} ((CODE_addmod129.drop 24).take 3) (S54_PC_addmod129 + 96#64) 6

private theorem sub_2limbs_id (x0 x1 y0 y1 : Word) :
    let c0 : Word := if BitVec.ult x0 y0 = true then (1 : Word) else 0
    let b1 := if x1.toNat < y1.toNat then 1 else 0
    let b2 := if (x1 - y1).toNat < c0.toNat then 1 else 0
    (x0 - y0).toNat + (x1 - y1 - c0).toNat * 2 ^ 64 + (y0.toNat + y1.toNat * 2 ^ 64) =
      x0.toNat + x1.toNat * 2 ^ 64 + (b1 + b2) * 2 ^ 128 ∧
    ((if BitVec.ult x1 y1 = true then (1 : Word) else 0) |||
      (if BitVec.ult (x1 - y1) c0 = true then (1 : Word) else 0)).toNat = b1 + b2 ∧
    b1 + b2 ≤ 1 := by
  have hc0 := sltu_64 x0 y0
  have hc1 := sltu_64 x1 y1
  have hc2 := sltu_64 (x1 - y1) (if BitVec.ult x0 y0 = true then (1 : Word) else 0)
  have hs0 := bv_sub_borrow x0 y0
  have hs1 := bv_sub_borrow x1 y1
  have hs2 := bv_sub_borrow (x1 - y1) (if BitVec.ult x0 y0 = true then (1 : Word) else 0)
  have hx1 := x1.isLt; have hy1 := y1.isLt
  have hnb : ¬ (x1.toNat < y1.toNat ∧ (x1 - y1).toNat < (if BitVec.ult x0 y0 = true then (1 : Word) else 0).toNat) := by
    rintro ⟨h1, h2⟩
    have : (x1 - y1).toNat = 2 ^ 64 + x1.toNat - y1.toNat := by rw [BitVec.toNat_sub]; omega
    rw [hc0] at h2; split at h2 <;> omega
  have hor : ((if BitVec.ult x1 y1 = true then (1 : Word) else 0) |||
      (if BitVec.ult (x1 - y1) (if BitVec.ult x0 y0 = true then (1 : Word) else 0) = true then (1 : Word) else 0)).toNat =
      (if x1.toNat < y1.toNat then 1 else 0) +
      (if (x1 - y1).toNat < (if BitVec.ult x0 y0 = true then (1 : Word) else 0).toNat then 1 else 0) := by
    rw [BitVec.toNat_or, hc1, hc2]
    by_cases h1 : x1.toNat < y1.toNat <;> by_cases h2 : (x1 - y1).toNat < (if BitVec.ult x0 y0 = true then (1 : Word) else 0).toNat
    · exact absurd ⟨h1, h2⟩ hnb
    · rw [if_pos h1, if_neg h2]; decide
    · rw [if_neg h1, if_pos h2]; decide
    · rw [if_neg h1, if_neg h2]; decide
  refine ⟨?_, hor, ?_⟩
  · linarith
  · by_cases h1 : x1.toNat < y1.toNat <;>
      by_cases h2 : (x1 - y1).toNat < (if BitVec.ult x0 y0 = true then (1 : Word) else 0).toNat
    · exact absurd ⟨h1, h2⟩ hnb
    · rw [if_pos h1, if_neg h2]
    · rw [if_neg h1, if_pos h2]
    · rw [if_neg h1, if_neg h2]; decide

private theorem s54_amA_val (a0W a1W a2W b0W b1W b2W : Word) (a b : Nat)
    (ha : a < P_F) (hb : b < P_F)
    (hsum_a : a0W.toNat + a1W.toNat * 2 ^ 64 + a2W.toNat * 2 ^ 128 = a)
    (hsum_b : b0W.toNat + b1W.toNat * 2 ^ 64 + b2W.toNat * 2 ^ 128 = b)
    (_ha2L : a2W.toNat ≤ 1) (_hb2L : b2W.toNat ≤ 1)
    (s : MachineState)
    (h10 : s.getReg .x10 = a0W) (h11 : s.getReg .x11 = a1W) (h12 : s.getReg .x12 = a2W)
    (h14 : s.getReg .x14 = b0W) (h15 : s.getReg .x15 = b1W) (h16 : s.getReg .x16 = b2W) :
    let u := s54AmA.res.toState s
    (u.getReg .x10).toNat + (u.getReg .x11).toNat * 2 ^ 64 + (u.getReg .x12).toNat * 2 ^ 128 = a + b ∧
    (u.getReg .x12).toNat ≤ 2 ∧
    (P_F ≤ a + b → (u.getReg .x28).toNat + (u.getReg .x30).toNat * 2 ^ 64 +
      ((u.getReg .x12).toNat - (u.getReg .x14).toNat) * 2 ^ 128 = a + b - P_F) ∧
    (u.getReg .x14).toNat ≤ 2 ∧
    ((u.getReg .x12).toNat < (u.getReg .x14).toNat ↔ a + b < P_F) := by
  have hP : P_F = 135 * 2 ^ 121 - 2 ^ 21 + 1 := rfl
  set s0 := a0W + b0W
  set c0W : Word := if BitVec.ult s0 b0W = true then (1 : Word) else 0
  set s1 := a1W + b1W + c0W
  set c1W : Word := if BitVec.ult (a1W + b1W) b1W = true then (1 : Word) else 0
  set c2W : Word := if BitVec.ult s1 c0W = true then (1 : Word) else 0
  set s2 := a2W + b2W + (c1W + c2W)
  have hc0 := sltu_64 s0 b0W
  have hc1 := sltu_64 (a1W + b1W) b1W
  have hc2 := sltu_64 s1 c0W
  have hc0L : c0W.toNat ≤ 1 := by rw [hc0]; split <;> omega
  have hc1L : c1W.toNat ≤ 1 := by rw [hc1]; split <;> omega
  have hc2L : c2W.toNat ≤ 1 := by rw [hc2]; split <;> omega
  have h1 := bv_add_carry a0W b0W
  have h2a := bv_add_carry a1W b1W
  have h2b := bv_add_carry (a1W + b1W) c0W
  have hs2_eq : s2.toNat = a2W.toNat + b2W.toNat + c1W.toNat + c2W.toNat := by
    have h12 : (a2W + b2W).toNat = a2W.toNat + b2W.toNat := by
      rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
    have hc12 : (c1W + c2W).toNat = c1W.toNat + c2W.toNat := by
      rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
    dsimp only [s2]
    rw [BitVec.toNat_add, h12, hc12, Nat.mod_eq_of_lt (by omega)]; omega
  have hsum : s0.toNat + s1.toNat * 2 ^ 64 + s2.toNat * 2 ^ 128 = a + b := by
    have h1' : s0.toNat + c0W.toNat * 2 ^ 64 = a0W.toNat + b0W.toNat := by rw [hc0]; exact h1
    have h2b' : s1.toNat + c2W.toNat * 2 ^ 64 = (a1W + b1W).toNat + c0W.toNat := by rw [hc2]; exact h2b
    have h2a' : (a1W + b1W).toNat + c1W.toNat * 2 ^ 64 = a1W.toNat + b1W.toNat := by rw [hc1]; exact h2a
    linarith
  have hs0L := s0.isLt; have hs1L := s1.isLt
  have hs2L : s2.toNat ≤ 2 := by
    have hP2 : 2 * P_F ≤ 3 * 2 ^ 128 := by decide
    have hab : a + b < 3 * 2 ^ 128 := by linarith
    by_contra hgt
    have : 3 ≤ s2.toNat := Nat.succ_le_of_lt (Nat.lt_of_not_ge hgt)
    linarith
  set t0 : Word := 18446744073707454465#64
  set t1 : Word := 1008806316530991103#64
  have ht0_val : t0.toNat = P_F % 2 ^ 64 := by decide
  have ht1_val : t1.toNat = P_F / 2 ^ 64 % 2 ^ 64 := by decide
  have hP_parts : P_F = (P_F % 2 ^ 64) + (P_F / 2 ^ 64 % 2 ^ 64) * 2 ^ 64 + 1 * 2 ^ 128 := by decide
  obtain ⟨hsub_eq, hor_eq, hor_le⟩ := sub_2limbs_id s0 s1 t0 t1
  set bor14 : Word := ((if BitVec.ult s1 t1 = true then (1 : Word) else 0) |||
    (if BitVec.ult (s1 - t1) (if BitVec.ult s0 t0 = true then (1 : Word) else 0) = true then (1 : Word) else 0)) + 1#64
  have hbor14 : bor14.toNat = 1 + (if s1.toNat < t1.toNat then 1 else 0) +
      (if (s1 - t1).toNat < (if BitVec.ult s0 t0 = true then (1 : Word) else 0).toNat then 1 else 0) := by
    dsimp only [bor14]
    rw [BitVec.toNat_add, hor_eq, show (1#64 : Word).toNat = 1 from rfl, Nat.mod_eq_of_lt (by linarith)]
    ring
  have hbor_le : bor14.toNat ≤ 2 := by linarith
  have hsub_tot : (s0 - t0).toNat + (s1 - t1 - if BitVec.ult s0 t0 = true then (1 : Word) else 0).toNat * 2 ^ 64 +
      P_F + s2.toNat * 2 ^ 128 = a + b + bor14.toNat * 2 ^ 128 := by
    linarith
  have hsub_lo_lt : (s0 - t0).toNat + (s1 - t1 - if BitVec.ult s0 t0 = true then (1 : Word) else 0).toNat * 2 ^ 64 < 2 ^ 128 := by
    have := (s0 - t0).isLt
    have := (s1 - t1 - if BitVec.ult s0 t0 = true then (1 : Word) else 0).isLt
    linarith
  have hneg0 : ∀ x : Word, x + 2097151#64 = x - t0 := fun x => by
    rw [BitVec.sub_eq_add_neg, show (-t0 : Word) = 2097151#64 by decide]
  have hneg1 : ∀ x : Word, x + 17437937757178560513#64 = x - t1 := fun x => by
    rw [BitVec.sub_eq_add_neg, show (-t1 : Word) = 17437937757178560513#64 by decide]
  simp only [Result.toState, SymState.toState_getReg, s54AmA.res, RegFile.get, E.eval, BinOp.eval,
    h10, h11, h12, h14, h15, h16, hneg0, hneg1]
  refine ⟨hsum, hs2L, ?_, hbor_le, ?_⟩
  · intro hgeP
    change (s0 - t0).toNat + (s1 - t1 - if BitVec.ult s0 t0 = true then (1 : Word) else 0).toNat * 2 ^ 64 +
        (s2.toNat - bor14.toNat) * 2 ^ 128 = a + b - P_F
    have hle : bor14.toNat ≤ s2.toNat := by
      by_contra hlt; have : s2.toNat + 1 ≤ bor14.toNat := Nat.succ_le_of_lt (Nat.lt_of_not_ge hlt); linarith
    have : (s2.toNat - bor14.toNat) * 2 ^ 128 + bor14.toNat * 2 ^ 128 = s2.toNat * 2 ^ 128 := by
      rw [← Nat.right_distrib, Nat.sub_add_cancel hle]
    have hsub : a + b - P_F + P_F = a + b := Nat.sub_add_cancel hgeP
    linarith
  · change s2.toNat < bor14.toNat ↔ a + b < P_F
    constructor <;> intro h
    · have : s2.toNat + 1 ≤ bor14.toNat := Nat.succ_le_of_lt h
      linarith
    · by_contra hge
      have : bor14.toNat ≤ s2.toNat := Nat.le_of_not_lt hge
      linarith

/-- **`CODE_addmod129` (`28w @ 0x1308`, stack-free, VM-safe)**: computes `(a + b) % P_F`. -/
theorem s54_addmod129_safe (s : MachineState) (hpc : s.pc = S54_PC_addmod129)
    (a b : Nat) (ha : a < P_F) (hb : b < P_F)
    (hA : NatRegs s .x10 .x11 .x12 a) (hB : NatRegs s .x14 .x15 .x16 b) :
    ∃ t k cyc, k ≤ 28 ∧ cyc ≤ 28 ∧ SafeSteps s54KgImage s k cyc t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      NatRegs t .x10 .x11 .x12 ((a + b) % P_F) ∧
      RegsPreserved s54AmClob s t ∧ (∀ addr, t.getMem addr = s.getMem addr) := by
  have hP : P_F = 135 * 2 ^ 121 - 2 ^ 21 + 1 := rfl
  have ha0 : (s.getReg .x10).toNat = a % 2 ^ 64 := by rw [hA.1, BitVec.toNat_ofNat]
  have ha1 : (s.getReg .x11).toNat = a / 2 ^ 64 % 2 ^ 64 := by rw [hA.2.1, BitVec.toNat_ofNat]
  have ha2 : (s.getReg .x12).toNat = a / 2 ^ 128 := by rw [hA.2.2, bv_ofNat_toNat_of_lt (by omega)]
  have hb0 : (s.getReg .x14).toNat = b % 2 ^ 64 := by rw [hB.1, BitVec.toNat_ofNat]
  have hb1 : (s.getReg .x15).toNat = b / 2 ^ 64 % 2 ^ 64 := by rw [hB.2.1, BitVec.toNat_ofNat]
  have hb2 : (s.getReg .x16).toNat = b / 2 ^ 128 := by rw [hB.2.2, bv_ofNat_toNat_of_lt (by omega)]
  have hsum_a : (s.getReg .x10).toNat + (s.getReg .x11).toNat * 2 ^ 64 + (s.getReg .x12).toNat * 2 ^ 128 = a := by
    rw [ha0, ha1, ha2]; omega
  have hsum_b : (s.getReg .x14).toNat + (s.getReg .x15).toNat * 2 ^ 64 + (s.getReg .x16).toNat * 2 ^ 128 = b := by
    rw [hb0, hb1, hb2]; omega
  have ha2L : (s.getReg .x12).toNat ≤ 1 := by rw [ha2]; omega
  have hb2L : (s.getReg .x16).toNat ≤ 1 := by rw [hb2]; omega
  have hA_run := symRun_safe_sound s54AmA
    (by have h := CodeAt.sub codeAt_addmod129 0 24 (by decide +kernel); rwa [BitVec.add_zero] at h)
    s hpc trivial
  have rA : RegsPreserved s54AmClob s (s54AmA.res.toState s) := SymState.regsPreserved rfl s _
  have mA : ∀ addr, (s54AmA.res.toState s).getMem addr = s.getMem addr := SymState.memEq_of_nil rfl s _
  have pu_pc : (s54AmA.res.toState s).pc =
      if BitVec.ult ((s54AmA.res.toState s).getReg .x12) ((s54AmA.res.toState s).getReg .x14) = true
      then S54_PC_addmod129 + BitVec.ofNat 64 (4 * 27) else S54_PC_addmod129 + 96#64 := by
    simp only [Result.toState, SymState.toState_pc, SymState.toState_getReg, s54AmA.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval]
    rfl
  obtain ⟨hsum, hu12_le, hu_eq, hu_14, hu_iff⟩ :
      ((s54AmA.res.toState s).getReg .x10).toNat + ((s54AmA.res.toState s).getReg .x11).toNat * 2 ^ 64 + ((s54AmA.res.toState s).getReg .x12).toNat * 2 ^ 128 = a + b ∧
      ((s54AmA.res.toState s).getReg .x12).toNat ≤ 2 ∧
      (P_F ≤ a + b → ((s54AmA.res.toState s).getReg .x28).toNat + ((s54AmA.res.toState s).getReg .x30).toNat * 2 ^ 64 +
        (((s54AmA.res.toState s).getReg .x12).toNat - ((s54AmA.res.toState s).getReg .x14).toNat) * 2 ^ 128 = a + b - P_F) ∧
      ((s54AmA.res.toState s).getReg .x14).toNat ≤ 2 ∧
      (((s54AmA.res.toState s).getReg .x12).toNat < ((s54AmA.res.toState s).getReg .x14).toNat ↔ a + b < P_F) :=
    s54_amA_val (s.getReg .x10) (s.getReg .x11) (s.getReg .x12) (s.getReg .x14) (s.getReg .x15) (s.getReg .x16)
      a b ha hb hsum_a hsum_b ha2L hb2L s rfl rfl rfl rfl rfl rfl
  generalize s54AmA.res.toState s = u at hA_run rA mA pu_pc hsum hu12_le hu_eq hu_14 hu_iff
  have hu10 := (u.getReg .x10).isLt; have hu11 := (u.getReg .x11).isLt
  by_cases hlt : a + b < P_F
  · have hult : BitVec.ult (u.getReg .x12) (u.getReg .x14) = true := by
      simp [BitVec.ult]; exact hu_iff.mpr hlt
    have pu : u.pc = S54_PC_addmod129 + BitVec.ofNat 64 (4 * 27) := by rw [pu_pc, hult]; rfl
    have hret := SafeSteps.of_ret codeAt_addmod129 27 rfl u pu
    have hmod : (a + b) % P_F = a + b := Nat.mod_eq_of_lt hlt
    refine ⟨_, 24 + 1, 25, by omega, ?_, (hA_run.trans hret),
      by change u.getReg .x1 &&& ~~~1#64 = _; rw [rA .x1 (by decide)],
      ?_, fun r hr => (MachineState.getReg_setPC ..).trans (rA r hr),
      fun addr => (MachineState.getMem_setPC ..).trans (mA addr)⟩
    · exact (by decide : s54AmA.res.cycles + 1 ≤ 28)
    · rw [hmod, ← hsum]
      refine ⟨BitVec.eq_of_toNat_eq (by rw [MachineState.getReg_setPC, BitVec.toNat_ofNat]; omega),
        BitVec.eq_of_toNat_eq (by rw [MachineState.getReg_setPC, BitVec.toNat_ofNat]; omega),
        BitVec.eq_of_toNat_eq (by rw [MachineState.getReg_setPC, BitVec.toNat_ofNat]; omega)⟩
  · have hge : P_F ≤ a + b := by omega
    have hult : BitVec.ult (u.getReg .x12) (u.getReg .x14) = false :=
      Bool.eq_false_iff.mpr fun h => hlt (hu_iff.mp (by simpa [BitVec.ult] using h))
    have hle_14 : (u.getReg .x14).toNat ≤ (u.getReg .x12).toNat :=
      Nat.not_lt.mp fun h => hlt (hu_iff.mp h)
    have pu : u.pc = S54_PC_addmod129 + 96#64 := by rw [pu_pc, hult]; rfl
    have hB_run := symRun_safe_sound s54AmB (CodeAt.sub codeAt_addmod129 24 3 (by decide +kernel)) u pu trivial
    have rB : RegsPreserved [.x10, .x11, .x12] u (s54AmB.res.toState u) := SymState.regsPreserved rfl u _
    have mB : ∀ addr, (s54AmB.res.toState u).getMem addr = u.getMem addr := SymState.memEq_of_nil rfl u _
    have pv_pc : (s54AmB.res.toState u).pc = S54_PC_addmod129 + BitVec.ofNat 64 (4 * 27) := rfl
    have hv_10 : (s54AmB.res.toState u).getReg .x10 = u.getReg .x28 := rfl
    have hv_11 : (s54AmB.res.toState u).getReg .x11 = u.getReg .x30 := rfl
    have hv_12 : ((s54AmB.res.toState u).getReg .x12).toNat = (u.getReg .x12).toNat - (u.getReg .x14).toNat := by
      simp only [Result.toState, SymState.toState_getReg, s54AmB.res, RegFile.get, E.eval, BinOp.eval]
      rw [BitVec.toNat_sub]; omega
    generalize s54AmB.res.toState u = v at hB_run rB mB pv_pc hv_10 hv_11 hv_12
    have hret := SafeSteps.of_ret codeAt_addmod129 27 rfl v pv_pc
    have hmod : (a + b) % P_F = a + b - P_F := by rw [Nat.mod_eq_sub_mod hge]; exact Nat.mod_eq_of_lt (by omega)
    have hu28 := (u.getReg .x28).isLt; have hu30 := (u.getReg .x30).isLt
    refine ⟨_, 24 + 3 + 1, _, by omega, ?_, ((hA_run.trans hB_run).trans hret),
      by change v.getReg .x1 &&& ~~~1#64 = _; rw [rB .x1 (by decide), rA .x1 (by decide)],
      ?_, fun r hr => (MachineState.getReg_setPC ..).trans ((rB r (not_mem_sub (by decide) hr)).trans (rA r hr)),
      fun addr => (MachineState.getMem_setPC ..).trans ((mB addr).trans (mA addr))⟩
    · exact (by decide : s54AmA.res.cycles + s54AmB.res.cycles + 1 ≤ 28)
    · rw [hmod, ← hu_eq hge]
      refine ⟨BitVec.eq_of_toNat_eq (by rw [MachineState.getReg_setPC, hv_10, BitVec.toNat_ofNat]; omega),
        BitVec.eq_of_toNat_eq (by rw [MachineState.getReg_setPC, hv_11, BitVec.toNat_ofNat]; omega),
        BitVec.eq_of_toNat_eq (by rw [MachineState.getReg_setPC, hv_12, BitVec.toNat_ofNat]; omega)⟩

def s54SmClob : List Reg := [.x5, .x6, .x7, .x10, .x11, .x12, .x16, .x28]
shrincs_block s54SmA := symRun {} (CODE_submod129.take 11) S54_PC_submod129 14
shrincs_block s54SmB := symRun {} ((CODE_submod129.drop 11).take 14) (S54_PC_submod129 + 44#64) 18

private theorem s54_smA_val (a0W a1W a2W b0W b1W b2W : Word) (a b : Nat)
    (_ha : a < P_F) (_hb : b < P_F)
    (hsum_a : a0W.toNat + a1W.toNat * 2 ^ 64 + a2W.toNat * 2 ^ 128 = a)
    (hsum_b : b0W.toNat + b1W.toNat * 2 ^ 64 + b2W.toNat * 2 ^ 128 = b)
    (ha2L : a2W.toNat ≤ 1) (hb2L : b2W.toNat ≤ 1)
    (s : MachineState)
    (h10 : s.getReg .x10 = a0W) (h11 : s.getReg .x11 = a1W) (h12 : s.getReg .x12 = a2W)
    (h14 : s.getReg .x14 = b0W) (h15 : s.getReg .x15 = b1W) (h16 : s.getReg .x16 = b2W) :
    let u := s54SmA.res.toState s
    (u.getReg .x10).toNat + (u.getReg .x11).toNat * 2 ^ 64 +
      ((u.getReg .x12).toNat : Int) * 2 ^ 128 - (if u.getReg .x7 = 0#64 then 0 else (2 ^ 192 : Int)) = (a : Int) - b ∧
    (u.getReg .x7 = 0#64 ↔ b ≤ a) := by
  have ha0L := a0W.isLt; have hb0L := b0W.isLt; have ha1L := a1W.isLt; have hb1L := b1W.isLt
  obtain ⟨hsub_eq, hor_eq, hor_le⟩ := sub_2limbs_id a0W a1W b0W b1W
  set borrowMid : Word := (if BitVec.ult a1W b1W = true then (1 : Word) else 0) |||
    (if BitVec.ult (a1W - b1W) (if BitVec.ult a0W b0W = true then (1 : Word) else 0) = true then (1 : Word) else 0)
  have htop_rhs : (b2W + borrowMid).toNat = b2W.toNat + borrowMid.toNat := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
  have hb2_fin := sltu_64 a2W (b2W + borrowMid)
  have ha2_sub : (a2W - (b2W + borrowMid)).toNat = if a2W.toNat < b2W.toNat + borrowMid.toNat then 2 ^ 64 + a2W.toNat - (b2W.toNat + borrowMid.toNat) else a2W.toNat - (b2W.toNat + borrowMid.toNat) := by
    rw [BitVec.toNat_sub, htop_rhs]; split <;> omega
  have hb2_zero : (if BitVec.ult a2W (b2W + borrowMid) = true then (1 : Word) else 0) = 0#64 ↔ a2W.toNat ≥ b2W.toNat + borrowMid.toNat := by
    rw [← BitVec.toNat_inj, hb2_fin, htop_rhs, show (0#64 : Word).toNat = 0 from rfl]
    split <;> omega
  simp only [Result.toState, SymState.toState_getReg, s54SmA.res, RegFile.get, E.eval, BinOp.eval,
    h10, h11, h12, h14, h15, h16]
  change ((a0W - b0W).toNat + (a1W - b1W - if BitVec.ult a0W b0W = true then (1 : Word) else 0).toNat * 2 ^ 64 +
      ((a2W - (b2W + borrowMid)).toNat : Int) * 2 ^ 128 -
      (if (if BitVec.ult a2W (b2W + borrowMid) = true then (1 : Word) else 0) = 0#64 then 0 else (2 ^ 192 : Int)) = (a : Int) - b) ∧
      ((if BitVec.ult a2W (b2W + borrowMid) = true then (1 : Word) else 0) = 0#64 ↔ b ≤ a)
  constructor
  · have hsubI : ((a0W - b0W).toNat : Int) + ((a1W - b1W - if BitVec.ult a0W b0W = true then (1 : Word) else 0).toNat : Int) * 2 ^ 64 +
        ((b0W.toNat : Int) + (b1W.toNat : Int) * 2 ^ 64) =
        (a0W.toNat : Int) + (a1W.toNat : Int) * 2 ^ 64 + (borrowMid.toNat : Int) * 2 ^ 128 := by
      have h1 : (a0W - b0W).toNat + (a1W - b1W - if BitVec.ult a0W b0W = true then (1 : Word) else 0).toNat * 2 ^ 64 +
          (b0W.toNat + b1W.toNat * 2 ^ 64) = a0W.toNat + a1W.toNat * 2 ^ 64 + borrowMid.toNat * 2 ^ 128 := by
        rw [hor_eq]; exact hsub_eq
      exact_mod_cast h1
    have haI : (a0W.toNat : Int) + (a1W.toNat : Int) * 2 ^ 64 + (a2W.toNat : Int) * 2 ^ 128 = (a : Int) := by exact_mod_cast hsum_a
    have hbI : (b0W.toNat : Int) + (b1W.toNat : Int) * 2 ^ 64 + (b2W.toNat : Int) * 2 ^ 128 = (b : Int) := by exact_mod_cast hsum_b
    by_cases hle : b2W.toNat + borrowMid.toNat ≤ a2W.toNat
    · rw [if_pos (hb2_zero.mpr hle), ha2_sub, if_neg (Nat.not_lt.mpr hle)]
      have hcast : ((a2W.toNat - (b2W.toNat + borrowMid.toNat) : Nat) : Int) = (a2W.toNat : Int) - ((b2W.toNat : Int) + (borrowMid.toNat : Int)) := by
        rw [Int.ofNat_sub hle]; push_cast; rfl
      rw [hcast]; linarith
    · rw [if_neg (mt hb2_zero.mp hle), ha2_sub, if_pos (Nat.lt_of_not_ge hle)]
      have hle2 : b2W.toNat + borrowMid.toNat ≤ 2 ^ 64 + a2W.toNat := by linarith
      have hcast : ((2 ^ 64 + a2W.toNat - (b2W.toNat + borrowMid.toNat) : Nat) : Int) = (2 ^ 64 : Int) + (a2W.toNat : Int) - ((b2W.toNat : Int) + (borrowMid.toNat : Int)) := by
        rw [Int.ofNat_sub hle2]; push_cast; rfl
      rw [hcast]; linarith
  · rw [hb2_zero]
    have hlo_lt : (a0W - b0W).toNat + (a1W - b1W - if BitVec.ult a0W b0W = true then (1 : Word) else 0).toNat * 2 ^ 64 < 2 ^ 128 := by
      have := (a0W - b0W).isLt
      have := (a1W - b1W - if BitVec.ult a0W b0W = true then (1 : Word) else 0).isLt
      linarith
    have hbm : borrowMid.toNat = (if a1W.toNat < b1W.toNat then 1 else 0) +
        (if (a1W - b1W).toNat < (if BitVec.ult a0W b0W = true then (1 : Word) else 0).toNat then 1 else 0) := hor_eq
    constructor <;> intro h
    · linarith
    · by_contra hlt
      have : a2W.toNat + 1 ≤ b2W.toNat + borrowMid.toNat := Nat.succ_le_of_lt (Nat.lt_of_not_ge hlt)
      linarith

private theorem s54_smB_val (u0 u1 u2 : Word) (a b : Nat) (ha : a < P_F) (hb : b < P_F)
    (hba : ¬ b ≤ a)
    (hu_wrap : u0.toNat + u1.toNat * 2 ^ 64 + (u2.toNat : Int) * 2 ^ 128 - 2 ^ 192 = (a : Int) - b)
    (s : MachineState) (h10 : s.getReg .x10 = u0) (h11 : s.getReg .x11 = u1) (h12 : s.getReg .x12 = u2) :
    let v := s54SmB.res.toState s
    (v.getReg .x10).toNat + (v.getReg .x11).toNat * 2 ^ 64 + (v.getReg .x12).toNat * 2 ^ 128 = a + P_F - b := by
  have hP : P_F = 135 * 2 ^ 121 - 2 ^ 21 + 1 := rfl
  set t0 : Word := 18446744073707454465#64
  set t1 : Word := 1008806316530991103#64
  have ht0_v : t0.toNat = P_F % 2 ^ 64 := by decide
  have ht1_v : t1.toNat = P_F / 2 ^ 64 % 2 ^ 64 := by decide
  have hP_parts : (P_F : Int) = ((P_F % 2 ^ 64 : Nat) : Int) + ((P_F / 2 ^ 64 % 2 ^ 64 : Nat) : Int) * 2 ^ 64 + 2 ^ 128 := by decide
  have hu0L := u0.isLt; have hu1L := u1.isLt; have hu2L := u2.isLt
  set k0 : Word := if BitVec.ult (u0 + t0) t0 = true then (1 : Word) else 0
  have hc0 := sltu_64 (u0 + t0) t0
  have hc1 := sltu_64 (u1 + t1) t1
  have hc2 := sltu_64 (u1 + t1 + k0) k0
  have h0 := bv_add_carry u0 t0
  have h1a := bv_add_carry u1 t1
  have h1b := bv_add_carry (u1 + t1) k0
  have hk0_le : k0.toNat ≤ 1 := by rw [hc0]; split <;> omega
  have h1 : (u1 + t1 + k0).toNat +
      ((if (u1 + t1).toNat < t1.toNat then 1 else 0) + (if (u1 + t1 + k0).toNat < k0.toNat then 1 else 0)) * 2 ^ 64 =
      u1.toNat + t1.toNat + k0.toNat := by linarith
  set c_top := 1 + (if (u1 + t1).toNat < t1.toNat then 1 else 0) +
    (if (u1 + t1 + k0).toNat < k0.toNat then 1 else 0)
  have hc_top_bd : 1 ≤ c_top ∧ c_top ≤ 3 := by
    have : (if (u1 + t1).toNat < t1.toNat then 1 else 0) ≤ 1 := by split <;> omega
    have : (if (u1 + t1 + k0).toNat < k0.toNat then 1 else 0) ≤ 1 := by split <;> omega
    dsimp only [c_top]; omega
  have hsum_int : ((u0 + t0).toNat : Int) + ((u1 + t1 + k0).toNat : Int) * 2 ^ 64 +
      ((u2.toNat : Int) + c_top - 2 ^ 64) * 2 ^ 128 = (a : Int) + P_F - b := by
    have hk0_eq : (k0.toNat : Int) = if (u0 + t0).toNat < t0.toNat then 1 else 0 := by
      rw [hc0]; split <;> rfl
    have h0I : ((u0 + t0).toNat : Int) + (k0.toNat : Int) * 2 ^ 64 = (u0.toNat : Int) + (t0.toNat : Int) := by
      rw [hk0_eq]; exact_mod_cast h0
    have h1I : ((u1 + t1 + k0).toNat : Int) + ((c_top : Int) - 1) * 2 ^ 64 =
        (u1.toNat : Int) + (t1.toNat : Int) + (k0.toNat : Int) := by
      have hc' : c_top - 1 = (if (u1 + t1).toNat < t1.toNat then 1 else 0) +
          (if (u1 + t1 + k0).toNat < k0.toNat then 1 else 0) := by dsimp only [c_top]; omega
      have h1' : (u1 + t1 + k0).toNat + (c_top - 1) * 2 ^ 64 = u1.toNat + t1.toNat + k0.toNat := by
        rw [hc']; exact h1
      have : ((c_top - 1 : Nat) : Int) = (c_top : Int) - 1 := by omega
      rw [← this]; exact_mod_cast h1'
    have ht0I : (t0.toNat : Int) = (P_F % 2 ^ 64 : Nat) := by exact_mod_cast ht0_v
    have ht1I : (t1.toNat : Int) = (P_F / 2 ^ 64 % 2 ^ 64 : Nat) := by exact_mod_cast ht1_v
    linarith
  have hrem_bd : (0 : Int) < (a : Int) + P_F - b ∧ (a : Int) + P_F - b < 2 ^ 129 := by
    have hP_lt : (P_F : Int) < 2 ^ 129 := by decide
    have haI : (a : Int) < P_F := by exact_mod_cast ha
    have hbI : (b : Int) < P_F := by exact_mod_cast hb
    have hltI : (a : Int) < b := by exact_mod_cast (Nat.lt_of_not_ge hba)
    have h0a : (0 : Int) ≤ a := Int.natCast_nonneg a
    exact ⟨by linarith, by linarith⟩
  have hu2_c_ge : (2 ^ 64 : Nat) ≤ u2.toNat + c_top := by
    by_contra hlt_c
    have hlt_c' : ((u2.toNat : Int) + c_top - 2 ^ 64) ≤ -1 := by
      have : (u2.toNat : Int) + c_top < 2 ^ 64 := by exact_mod_cast (Nat.lt_of_not_ge hlt_c)
      linarith
    have hlo : ((u0 + t0).toNat : Int) + ((u1 + t1 + k0).toNat : Int) * 2 ^ 64 < 2 ^ 128 := by
      have : ((u0 + t0).toNat : Int) < 2 ^ 64 := by exact_mod_cast (u0 + t0).isLt
      have : ((u1 + t1 + k0).toNat : Int) < 2 ^ 64 := by exact_mod_cast (u1 + t1 + k0).isLt
      linarith
    linarith
  have hu2_c_lt : u2.toNat + c_top < 2 ^ 64 + 2 := by
    by_contra hge_c
    have hge_c' : (2 : Int) ≤ (u2.toNat : Int) + c_top - 2 ^ 64 := by
      have : (2 ^ 64 + 2 : Int) ≤ (u2.toNat : Int) + c_top := by exact_mod_cast (Nat.le_of_not_lt hge_c)
      linarith
    have hlo : (0 : Int) ≤ ((u0 + t0).toNat : Int) + ((u1 + t1 + k0).toNat : Int) * 2 ^ 64 := by
      have : (0 : Int) ≤ (u0 + t0).toNat := Int.natCast_nonneg _
      have : (0 : Int) ≤ (u1 + t1 + k0).toNat := Int.natCast_nonneg _
      linarith
    linarith
  have h2 : (u2 + 1#64 + ((if BitVec.ult (u1 + t1) t1 = true then (1 : Word) else 0) +
      (if BitVec.ult (u1 + t1 + k0) k0 = true then (1 : Word) else 0))).toNat =
      u2.toNat + c_top - 2 ^ 64 := by
    have ha' : (if (u1 + t1).toNat < t1.toNat then 1 else 0) ≤ 1 := by split <;> decide
    have hb' : (if (u1 + t1 + k0).toNat < k0.toNat then 1 else 0) ≤ 1 := by split <;> decide
    have hcsum : ((if BitVec.ult (u1 + t1) t1 = true then (1 : Word) else 0) +
        (if BitVec.ult (u1 + t1 + k0) k0 = true then (1 : Word) else 0)).toNat =
        (if (u1 + t1).toNat < t1.toNat then 1 else 0) + (if (u1 + t1 + k0).toNat < k0.toNat then 1 else 0) := by
      rw [BitVec.toNat_add, hc1, hc2, Nat.mod_eq_of_lt (by linarith)]
    rw [BitVec.toNat_add, BitVec.toNat_add, hcsum, show (1#64 : Word).toNat = 1 from rfl]
    have hmod_add : ((u2.toNat + 1) % 2 ^ 64 +
        ((if (u1 + t1).toNat < t1.toNat then 1 else 0) + (if (u1 + t1 + k0).toNat < k0.toNat then 1 else 0))) % 2 ^ 64 =
        (u2.toNat + c_top) % 2 ^ 64 := by
      rw [Nat.mod_add_mod]; dsimp only [c_top]
      exact congrArg (· % 2 ^ 64) ((Nat.add_assoc _ _ _).trans (congrArg (u2.toNat + ·) (Nat.add_assoc 1 _ _).symm))
    rw [hmod_add, Nat.mod_eq_sub_mod hu2_c_ge, Nat.mod_eq_of_lt (Nat.sub_lt_left_of_lt_add hu2_c_ge (lt_trans hu2_c_lt (by decide)))]
  simp only [Result.toState, SymState.toState_getReg, s54SmB.res, RegFile.get, E.eval, BinOp.eval,
    h10, h11, h12]
  change (u0 + t0).toNat + (u1 + t1 + k0).toNat * 2 ^ 64 +
      (u2 + 1#64 + ((if BitVec.ult (u1 + t1) t1 = true then (1 : Word) else 0) +
        (if BitVec.ult (u1 + t1 + k0) k0 = true then (1 : Word) else 0))).toNat * 2 ^ 128 = a + P_F - b
  rw [h2]
  have hI : ((u0 + t0).toNat : Int) + ((u1 + t1 + k0).toNat : Int) * 2 ^ 64 +
      ((u2.toNat + c_top - 2 ^ 64 : Nat) : Int) * 2 ^ 128 = ((a + P_F - b : Nat) : Int) := by
    have h1' : ((u2.toNat + c_top - 2 ^ 64 : Nat) : Int) = (u2.toNat : Int) + c_top - 2 ^ 64 := by
      rw [Int.ofNat_sub hu2_c_ge]; push_cast; rfl
    have h2' : ((a + P_F - b : Nat) : Int) = (a : Int) + P_F - b := by
      rw [Int.ofNat_sub (by linarith)]; push_cast; rfl
    rw [h1', h2']; exact hsum_int
  exact_mod_cast hI

/-- **`CODE_submod129` (`26w @ 0x1378`, stack-free, VM-safe)**: computes `(a + P_F - b) % P_F`. -/
theorem s54_submod129_safe (s : MachineState) (hpc : s.pc = S54_PC_submod129)
    (a b : Nat) (ha : a < P_F) (hb : b < P_F)
    (hA : NatRegs s .x10 .x11 .x12 a) (hB : NatRegs s .x14 .x15 .x16 b) :
    ∃ t k cyc, k ≤ 26 ∧ cyc ≤ 26 ∧ SafeSteps s54KgImage s k cyc t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      NatRegs t .x10 .x11 .x12 ((a + P_F - b) % P_F) ∧
      RegsPreserved s54SmClob s t ∧ (∀ addr, t.getMem addr = s.getMem addr) := by
  have hP : P_F = 135 * 2 ^ 121 - 2 ^ 21 + 1 := rfl
  have ha0 : (s.getReg .x10).toNat = a % 2 ^ 64 := by rw [hA.1, BitVec.toNat_ofNat]
  have ha1 : (s.getReg .x11).toNat = a / 2 ^ 64 % 2 ^ 64 := by rw [hA.2.1, BitVec.toNat_ofNat]
  have ha2 : (s.getReg .x12).toNat = a / 2 ^ 128 := by rw [hA.2.2, bv_ofNat_toNat_of_lt (by omega)]
  have hb0 : (s.getReg .x14).toNat = b % 2 ^ 64 := by rw [hB.1, BitVec.toNat_ofNat]
  have hb1 : (s.getReg .x15).toNat = b / 2 ^ 64 % 2 ^ 64 := by rw [hB.2.1, BitVec.toNat_ofNat]
  have hb2 : (s.getReg .x16).toNat = b / 2 ^ 128 := by rw [hB.2.2, bv_ofNat_toNat_of_lt (by omega)]
  have hsum_a : (s.getReg .x10).toNat + (s.getReg .x11).toNat * 2 ^ 64 + (s.getReg .x12).toNat * 2 ^ 128 = a := by
    rw [ha0, ha1, ha2]; omega
  have hsum_b : (s.getReg .x14).toNat + (s.getReg .x15).toNat * 2 ^ 64 + (s.getReg .x16).toNat * 2 ^ 128 = b := by
    rw [hb0, hb1, hb2]; omega
  have ha2L : (s.getReg .x12).toNat ≤ 1 := by rw [ha2]; omega
  have hb2L : (s.getReg .x16).toNat ≤ 1 := by rw [hb2]; omega
  have hA_run := symRun_safe_sound s54SmA
    (by have h := CodeAt.sub codeAt_submod129 0 11 (by decide +kernel); rwa [BitVec.add_zero] at h)
    s hpc trivial
  have rA : RegsPreserved s54SmClob s (s54SmA.res.toState s) := SymState.regsPreserved rfl s _
  have mA : ∀ addr, (s54SmA.res.toState s).getMem addr = s.getMem addr := SymState.memEq_of_nil rfl s _
  have pu_pc : (s54SmA.res.toState s).pc =
      if (s54SmA.res.toState s).getReg .x7 == 0#64
      then S54_PC_submod129 + BitVec.ofNat 64 (4 * 25) else S54_PC_submod129 + 44#64 := by
    simp only [Result.toState, SymState.toState_pc, SymState.toState_getReg, s54SmA.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval]
    rfl
  obtain ⟨hd_eq, hd_iff⟩ :
      ((s54SmA.res.toState s).getReg .x10).toNat + ((s54SmA.res.toState s).getReg .x11).toNat * 2 ^ 64 +
        (((s54SmA.res.toState s).getReg .x12).toNat : Int) * 2 ^ 128 -
        (if (s54SmA.res.toState s).getReg .x7 = 0#64 then 0 else (2 ^ 192 : Int)) = (a : Int) - b ∧
      ((s54SmA.res.toState s).getReg .x7 = 0#64 ↔ b ≤ a) :=
    s54_smA_val (s.getReg .x10) (s.getReg .x11) (s.getReg .x12) (s.getReg .x14) (s.getReg .x15) (s.getReg .x16)
      a b ha hb hsum_a hsum_b ha2L hb2L s rfl rfl rfl rfl rfl rfl
  generalize s54SmA.res.toState s = u at hA_run rA mA pu_pc hd_eq hd_iff
  by_cases hle : b ≤ a
  · have hz : u.getReg .x7 = 0#64 := hd_iff.mpr hle
    have pu : u.pc = S54_PC_submod129 + BitVec.ofNat 64 (4 * 25) := by rw [pu_pc, hz]; rfl
    have hret := SafeSteps.of_ret codeAt_submod129 25 rfl u pu
    have hmod : (a + P_F - b) % P_F = a - b := by
      rw [show a + P_F - b = P_F + (a - b) by omega, Nat.add_mod_left]
      exact Nat.mod_eq_of_lt (by omega)
    have h1 : (u.getReg .x10).toNat + (u.getReg .x11).toNat * 2 ^ 64 + (u.getReg .x12).toNat * 2 ^ 128 = a - b := by
      rw [if_pos hz] at hd_eq; omega
    have := (u.getReg .x10).isLt; have := (u.getReg .x11).isLt
    refine ⟨_, 11 + 1, _, by omega, ?_, (hA_run.trans hret),
      by change u.getReg .x1 &&& ~~~1#64 = _; rw [rA .x1 (by decide)],
      ?_, fun r hr => (MachineState.getReg_setPC ..).trans (rA r hr),
      fun addr => (MachineState.getMem_setPC ..).trans (mA addr)⟩
    · exact (by decide : s54SmA.res.cycles + 1 ≤ 26)
    · rw [hmod]
      refine ⟨BitVec.eq_of_toNat_eq (by rw [MachineState.getReg_setPC, BitVec.toNat_ofNat]; omega),
        BitVec.eq_of_toNat_eq (by rw [MachineState.getReg_setPC, BitVec.toNat_ofNat]; omega),
        BitVec.eq_of_toNat_eq (by rw [MachineState.getReg_setPC, BitVec.toNat_ofNat]; omega)⟩
  · have hnz : u.getReg .x7 ≠ 0#64 := fun h => hle (hd_iff.mp h)
    have pu : u.pc = S54_PC_submod129 + 44#64 := by
      rw [pu_pc, if_neg (by simpa [beq_iff_eq] using hnz)]
    have hB_run := symRun_safe_sound s54SmB (CodeAt.sub codeAt_submod129 11 14 (by decide +kernel)) u pu trivial
    have rB : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x28] u (s54SmB.res.toState u) := SymState.regsPreserved rfl u _
    have mB : ∀ addr, (s54SmB.res.toState u).getMem addr = u.getMem addr := SymState.memEq_of_nil rfl u _
    have pv_pc : (s54SmB.res.toState u).pc = S54_PC_submod129 + BitVec.ofNat 64 (4 * 25) := rfl
    have hmod : (a + P_F - b) % P_F = a + P_F - b := Nat.mod_eq_of_lt (by omega)
    have hu_sum_wrap : (u.getReg .x10).toNat + (u.getReg .x11).toNat * 2 ^ 64 + ((u.getReg .x12).toNat : Int) * 2 ^ 128 - 2 ^ 192 = (a : Int) - b := by
      rw [if_neg hnz] at hd_eq; exact hd_eq
    have hv_sum : ((s54SmB.res.toState u).getReg .x10).toNat + ((s54SmB.res.toState u).getReg .x11).toNat * 2 ^ 64 + ((s54SmB.res.toState u).getReg .x12).toNat * 2 ^ 128 = a + P_F - b :=
      s54_smB_val (u.getReg .x10) (u.getReg .x11) (u.getReg .x12) a b ha hb hle hu_sum_wrap u rfl rfl rfl
    generalize s54SmB.res.toState u = v at hB_run rB mB pv_pc hv_sum
    have hret := SafeSteps.of_ret codeAt_submod129 25 rfl v pv_pc
    have hv10 := (v.getReg .x10).isLt; have hv11 := (v.getReg .x11).isLt
    refine ⟨_, 11 + 14 + 1, _, by omega, ?_, ((hA_run.trans hB_run).trans hret),
      by change v.getReg .x1 &&& ~~~1#64 = _; rw [rB .x1 (by decide), rA .x1 (by decide)],
      ?_, fun r hr => (MachineState.getReg_setPC ..).trans ((rB r (not_mem_sub (by decide) hr)).trans (rA r hr)),
      fun addr => (MachineState.getMem_setPC ..).trans ((mB addr).trans (mA addr))⟩
    · exact (by decide : s54SmA.res.cycles + s54SmB.res.cycles + 1 ≤ 26)
    · rw [hmod]
      have h10 : (v.getReg .x10).toNat = (a + P_F - b) % 2 ^ 64 := by omega
      have h11 : (v.getReg .x11).toNat = (a + P_F - b) / 2 ^ 64 % 2 ^ 64 := by omega
      have h12 : (v.getReg .x12).toNat = (a + P_F - b) / 2 ^ 128 := by omega
      refine ⟨BitVec.eq_of_toNat_eq (by rw [MachineState.getReg_setPC, BitVec.toNat_ofNat]; exact h10),
        BitVec.eq_of_toNat_eq (by rw [MachineState.getReg_setPC, BitVec.toNat_ofNat]; exact h11),
        BitVec.eq_of_toNat_eq (by rw [MachineState.getReg_setPC, bv_ofNat_toNat_of_lt (by omega)]; exact h12)⟩

end ShrincsGolfCandidate.S2769.Machine.S54Kg
end
