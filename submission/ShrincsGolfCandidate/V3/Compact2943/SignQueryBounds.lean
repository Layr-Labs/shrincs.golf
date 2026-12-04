import ShrincsGolfCandidate.V3.Compact2943.SignImage
import ShrincsGolfCandidate.V3.SignCommon
import ShrincsGolfCandidate.V3.Spec
import ShrincsGolfCandidate.V3.RvTactic
set_option maxRecDepth 8192

namespace ShrincsGolfCandidate.V3.Compact2943.SignQueryBounds
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp Rv

/-- A register equality required at an instruction boundary. -/
private inductive Requirement where
  | any
  | equals (r : Reg) (w : Word)
  deriving DecidableEq

private def Requirement.holds (s : MachineState) : Requirement → Prop
  | .any => True
  | .equals r w => s.getReg r = w

private def Requirement.matches (r : Reg) (w : Word) : Requirement → Bool
  | .any => false
  | .equals reg val => decide (reg = r ∧ val = w)

private theorem Requirement.of_matches {p : Requirement} {s : MachineState}
    {r : Reg} {w : Word} (h : p.matches r w = true) (hs : p.holds s) :
    s.getReg r = w := by
  cases p <;> simp [Requirement.matches, Requirement.holds] at h hs
  obtain ⟨rfl, rfl⟩ := h
  exact hs

/-- Hash calls require the length loaded two instructions before the ECALL. Halt calls
require the selector loaded two instructions before their ECALL. -/
private def requirement (pc : Word) : Requirement :=
  if pc ∈ ([0x1078, 0x107c, 0x1120, 0x1124, 0x1578, 0x157c, 0x1660, 0x1664,
      0x16e0, 0x16e4, 0x1894, 0x1898, 0x1954, 0x1958, 0x1abc, 0x1ac0,
      0x1dd4, 0x1dd8, 0x1f14, 0x1f18, 0x1fe0, 0x1fe4, 0x21b8, 0x21bc] : List Word)
    then .equals .x11 64
  else if pc ∈ ([0x20b8, 0x20bc] : List Word) then .equals .x11 384
  else if pc ∈ ([0x2400, 0x2404, 0x2304, 0x2308] : List Word) then .equals .x5 1
  else .any

private def literalWrite : Micro → Option (Reg × Word)
  | .alu rd .add (.reg .x0) (.imm w) => some (rd, w)
  | _ => none

private def writtenReg : Micro → Option Reg
  | .alu rd .. | .load _ rd .. | .jal rd .. | .jalr rd .. => some rd
  | .store .. | .branch .. => none

private def establishes (p : Requirement) (m : Micro) : Requirement → Bool
  | .any => true
  | .equals r w =>
      if writtenReg m = some r then (literalWrite m).any (fun v => decide (v = (r, w)))
      else p.matches r w

private def checkedMicro (pc : Word) (m : Micro) : Bool :=
  let check := establishes (requirement pc) m
  match m with
  | .jal _ off => check (requirement (pc + off))
  | .jalr .. => false
  | .branch _ _ _ off => check (requirement (pc + off)) && check (requirement (pc + 4))
  | _ => check (requirement (pc + 4))

private def safeEcall (p : Requirement) : Bool :=
  p.matches .x5 1 || p.matches .x11 64 || p.matches .x11 384

private def checkedInstruction (word : BitVec 32) (index : Nat) : Bool :=
  let pc := BitVec.ofNat 64 (0x1000 + 4 * index)
  match decodeInstruction word with
  | some i =>
      if isEcall i then
        safeEcall (requirement pc) &&
          (match requirement (pc + 4) with | .any => true | _ => false)
      else (classify i).any (checkedMicro pc)
  | none => false

private def allFrom (n : Nat) : Bool :=
  (SignImage.image.code.zipIdx.drop n).all (fun e => checkedInstruction e.1 e.2)

private def window (n : Nat) : Bool :=
  ((SignImage.image.code.zipIdx.drop n).take 96).all (fun e => checkedInstruction e.1 e.2)

private theorem window_and_rest (n : Nat) (a : window n = true) (b : allFrom (n+96)=true) :
    allFrom n = true := by
  unfold allFrom
  rw [← List.take_append_drop 96 (SignImage.image.code.zipIdx.drop n), List.all_append]
  change (window n && _) = true
  rw [a, List.drop_drop]
  simpa only [Bool.true_and, allFrom, Nat.add_comm] using b

set_option maxHeartbeats 0
private theorem window_0 : window 0 = true := by decide +kernel
private theorem window_96 : window 96 = true := by decide +kernel
private theorem window_192 : window 192 = true := by decide +kernel
private theorem window_288 : window 288 = true := by decide +kernel
private theorem window_384 : window 384 = true := by decide +kernel
private theorem window_480 : window 480 = true := by decide +kernel
private theorem window_576 : window 576 = true := by decide +kernel
private theorem window_672 : window 672 = true := by decide +kernel
private theorem window_768 : window 768 = true := by decide +kernel
private theorem window_864 : window 864 = true := by decide +kernel
private theorem window_960 : window 960 = true := by decide +kernel
private theorem window_1056 : window 1056 = true := by decide +kernel
private theorem window_1152 : window 1152 = true := by decide +kernel
private theorem window_1248 : window 1248 = true := by decide +kernel

private theorem allInstructionsChecked :
    SignImage.image.code.zipIdx.all (fun e => checkedInstruction e.1 e.2) = true := by
  change allFrom 0 = true
  apply window_and_rest 0 window_0
  apply window_and_rest 96 window_96
  apply window_and_rest 192 window_192
  apply window_and_rest 288 window_288
  apply window_and_rest 384 window_384
  apply window_and_rest 480 window_480
  apply window_and_rest 576 window_576
  apply window_and_rest 672 window_672
  apply window_and_rest 768 window_768
  apply window_and_rest 864 window_864
  apply window_and_rest 960 window_960
  apply window_and_rest 1056 window_1056
  apply window_and_rest 1152 window_1152
  apply window_and_rest 1248 window_1248
  rfl

private theorem pc_from_index {s : MachineState} (ha : 0x1000 ≤ s.pc.toNat ∧ s.pc.toNat % 4 = 0) :
    BitVec.ofNat 64 (0x1000 + 4 * ((s.pc.toNat - 0x1000) / 4)) = s.pc := by
  have he : 0x1000 + 4 * ((s.pc.toNat - 0x1000) / 4) = s.pc.toNat := by omega
  rw [he]
  exact BitVec.eq_of_toNat_eq (Nat.mod_eq_of_lt s.pc.isLt)

private theorem checked_of_fetch {s : MachineState} {i : Instruction}
    (hf : fetch SignImage.image s = some i) :
    (i = .base .ECALL ∧ safeEcall (requirement s.pc) = true ∧
        requirement (s.pc + 4) = .any) ∨
      ∃ m, classify i = some m ∧ checkedMicro s.pc m = true := by
  unfold fetch at hf
  split at hf
  · rename_i ha
    split at hf
    · rename_i w hw
      let k := (s.pc.toNat - 0x1000) / 4
      have hk : SignImage.image.code[k]? = some w := hw
      have hz : SignImage.image.code.zipIdx[k]? = some (w, k) := by
        simp [List.getElem?_zipIdx, hk]
      have h := List.all_eq_true.mp allInstructionsChecked (w, k) (List.mem_of_getElem? hz)
      change checkedInstruction w k = true at h
      unfold checkedInstruction at h
      rw [hf, pc_from_index ha] at h
      dsimp only at h
      split at h
      · rename_i he
        simp only [Bool.and_eq_true] at h
        refine Or.inl ⟨isEcall_eq he, h.1, ?_⟩
        have hnext := h.2
        cases hh : requirement (s.pc + 4) <;> simp_all
      · exact Or.inr (by simpa only [Option.any_eq_true] using h)
    · contradiction
  · contradiction

private theorem setReg_other (s : MachineState) (rd r : Reg) (v : Word) (h : rd ≠ r) :
    (s.setReg rd v).getReg r = s.getReg r := by
  cases rd <;> cases r <;> first | exact rfl | exact False.elim (h rfl)

private theorem literalWrite_sound {m : Micro} {s t : MachineState} {r : Reg} {w : Word}
    (hm : literalWrite m = some (r, w)) (hs : m.exec s = some t) (hr : r ≠ .x0) :
    t.getReg r = w := by
  cases m with
  | alu rd op a b =>
    cases op <;> cases a <;> cases b <;> simp [literalWrite] at hm
    rename_i reg v
    cases reg <;> simp at hm
    obtain ⟨rfl, rfl⟩ := hm
    simp only [Micro.exec, Option.some.injEq] at hs
    subst t
    rw [MachineState.getReg_setPC, setReg_of_ne _ _ hr]
    simp [Src.eval, BinOp.eval, MachineState.getReg]
  | load _ _ _ _ | store _ _ _ _ | jal _ _ | jalr _ _ _ | branch _ _ _ _ =>
    contradiction

private theorem unchangedReg {m : Micro} {s t : MachineState} {r : Reg}
    (hm : writtenReg m ≠ some r) (hs : m.exec s = some t) :
    t.getReg r = s.getReg r := by
  cases m with
  | alu rd op a b | jal rd off | jalr rd rs off =>
    simp only [Micro.exec, Option.some.injEq] at hs
    subst t
    exact setReg_other s rd r _ (fun h => hm (congrArg some h))
  | load kind rd rs off =>
    simp only [Micro.exec] at hs
    split at hs
    · simp only [Option.some.injEq] at hs
      subst t
      exact setReg_other s rd r _ (fun h => hm (congrArg some h))
    · contradiction
  | store kind rs1 rs2 off =>
    simp only [Micro.exec] at hs
    split at hs
    · simp only [Option.some.injEq] at hs
      subst t
      cases kind <;> rfl
    · contradiction
  | branch op rs1 rs2 off =>
    simp only [Micro.exec, Option.some.injEq] at hs
    subst t
    rfl

private theorem requirement_ne_zero {pc : Word} {r : Reg} {w : Word}
    (h : requirement pc = .equals r w) : r ≠ .x0 := by
  unfold requirement at h
  split at h
  · cases h; decide
  · split at h
    · cases h; decide
    · split at h
      · cases h; decide
      · contradiction

private theorem establishes_sound {m : Micro} {s t : MachineState} {pc : Word}
    {p : Requirement} (h : establishes p m (requirement pc) = true) (hs : m.exec s = some t)
    (hp : p.holds s) : (requirement pc).holds t := by
  cases hd : requirement pc with
  | any => trivial
  | equals r w =>
    change t.getReg r = w
    have hr := requirement_ne_zero hd
    rw [hd] at h
    simp only [establishes] at h
    split at h
    · cases hw : literalWrite m with
      | none => simp [hw] at h
      | some v =>
        have he : v = (r, w) := by simpa [hw] using h
        exact literalWrite_sound (hw.trans (congrArg some he)) hs hr
    · rename_i hn
      exact (unchangedReg hn hs).trans (Requirement.of_matches h hp)

private theorem micro_preserves {m : Micro} {s t : MachineState}
    (hm : checkedMicro s.pc m = true) (hs : m.exec s = some t)
    (h : (requirement s.pc).holds s) : (requirement t.pc).holds t := by
  cases m with
  | alu _ _ _ _ | jal _ _ =>
    have he := hs
    simp only [Micro.exec, Option.some.injEq] at he
    subst t
    exact establishes_sound hm hs h
  | jalr _ _ _ => contradiction
  | store _ _ _ _ | load _ _ _ _ =>
    have hs' := hs
    simp only [Micro.exec] at hs'
    split at hs'
    · simp only [Option.some.injEq] at hs'
      subst t
      exact establishes_sound hm hs h
    · contradiction
  | branch op a b off =>
    have hs' := hs
    simp only [Micro.exec, Option.some.injEq] at hs'
    subst t
    simp only [checkedMicro, Bool.and_eq_true] at hm
    change (requirement (if op.eval (s.getReg a) (s.getReg b) then s.pc + off else s.pc + 4)).holds _
    split
    · rename_i ht
      exact establishes_sound hm.1 (by simpa only [ht, if_true] using hs) h
    · rename_i ht
      exact establishes_sound hm.2 (by simpa only [ht, Bool.false_eq_true, if_false] using hs) h

private theorem bounded_execute (fuel : Nat) (s : MachineState)
    (h : (requirement s.pc).holds s) :
    Spec.AllQueriesBounded (execute SignImage.image fuel s) := by
  induction fuel generalizing s with
  | zero => exact Spec.allQueriesBounded_pure _
  | succ fuel ih =>
    cases hf : fetch SignImage.image s with
    | none => simp only [execute, hf]; exact Spec.allQueriesBounded_pure _
    | some i =>
      rcases checked_of_fetch hf with ⟨rfl, he, hn⟩ | ⟨m, hm, hc⟩
      · by_cases hr : s.getReg .x5 = 0#64
        · by_cases hv : hashArgumentsValid s = true
          · rw [Rv.execute_hash fuel hf hr hv]
            change Spec.AllQueriesBounded (Spec.queryH (hashInput s) >>= _)
            apply Spec.allQueriesBounded_bind
            · change (hashInput s).1 < 6 ∧ ∀ y : BitVec 256, True
              refine ⟨?_, fun _ => trivial⟩
              simp only [safeEcall, Bool.or_eq_true] at he
              rcases he with (he | he) | he
              · exact False.elim (by have heq := Requirement.of_matches he h; rw [hr] at heq; contradiction)
              · simp [hashInput, Requirement.of_matches he h]
              · simp [hashInput, Requirement.of_matches he h]
            · intro answer
              have ha : (requirement (writeHash s answer).pc).holds (writeHash s answer) := by
                change (requirement (s.pc + 4)).holds _
                rw [hn]
                trivial
              rw [map_eq_bind_pure_comp]
              exact Spec.allQueriesBounded_bind (ih _ ha) (fun _ => Spec.allQueriesBounded_pure _)
          · simp [execute, hf, hr, hv, Spec.allQueriesBounded_pure]
        · by_cases hh : s.getReg .x5 = 1#64 <;> simp [execute, hf, hr, hh, Spec.allQueriesBounded_pure]
      · cases hs : ordinaryStep s i with
        | none =>
          cases i with
          | base b => cases b <;> simp_all [classify, execute, Spec.allQueriesBounded_pure]
          | word op rd a b => simp [execute, hf, hs, Spec.allQueriesBounded_pure]
          | sraiw rd a sh => simp [execute, hf, hs, Spec.allQueriesBounded_pure]
        | some t =>
          rw [execute_ordinary fuel hf hs, map_eq_bind_pure_comp]
          rw [classify_sound hm] at hs
          exact Spec.allQueriesBounded_bind (ih t (micro_preserves hc hs h))
            (fun _ => Spec.allQueriesBounded_pure _)

theorem sign_queries_bounded (input : Input SignImage.submission.sizes .sign) :
    Spec.AllQueriesBounded (SignImage.submission.run .sign input) := by
  apply Spec.allQueriesBounded_bind
  · apply bounded_execute
    rcases input with ⟨sk, msg⟩
    have hpc : (initialState SignImage.submission .sign (sk, msg)).pc = 0x1000 :=
      (ShrincsGolfCandidate.V3.SignCommon.initialSignInput sk msg).1
    rw [hpc, show requirement 0x1000 = .any by decide +kernel]
    trivial
  · intro _
    exact Spec.allQueriesBounded_pure _

end ShrincsGolfCandidate.V3.Compact2943.SignQueryBounds
