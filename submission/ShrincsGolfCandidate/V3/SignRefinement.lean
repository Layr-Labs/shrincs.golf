import ShrincsGolfCandidate.V3.SignFtsRefinement
import ShrincsGolfCandidate.V3.SignTailRefinement
import ShrincsGolfCandidate.V3.Selective2933SignHalt
import ShrincsGolfCandidate.V3.SignBgsStage
import ShrincsGolfCandidate.V3.SignHtPath

set_option maxRecDepth 8192

namespace ShrincsGolfCandidate.V3.SignRefinement
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp Rv SignCommon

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
  if pc ∈ ([0x105c, 0x1060, 0x111c, 0x1120, 0x1520, 0x1524, 0x1620, 0x1624,
      0x16bc, 0x16c0, 0x1888, 0x188c, 0x1964, 0x1968, 0x1b24, 0x1b28,
      0x1ec0, 0x1ec4, 0x2028, 0x202c, 0x2100, 0x2104, 0x22dc, 0x22e0] : List Word)
    then .equals .x11 64
  else if pc ∈ ([0x21e8, 0x21ec] : List Word) then .equals .x11 384
  else if pc ∈ ([0x1244, 0x1248, 0x1250, 0x1254] : List Word) then .equals .x5 1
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

set_option maxHeartbeats 0 in
private theorem allInstructionsChecked :
    Images.signImage.code.zipIdx.all (fun e => checkedInstruction e.1 e.2) = true := by
  decide +kernel

private theorem pc_from_index {s : MachineState} (ha : 0x1000 ≤ s.pc.toNat ∧ s.pc.toNat % 4 = 0) :
    BitVec.ofNat 64 (0x1000 + 4 * ((s.pc.toNat - 0x1000) / 4)) = s.pc := by
  have he : 0x1000 + 4 * ((s.pc.toNat - 0x1000) / 4) = s.pc.toNat := by omega
  rw [he]
  exact BitVec.eq_of_toNat_eq (Nat.mod_eq_of_lt s.pc.isLt)

private theorem checked_of_fetch {s : MachineState} {i : Instruction}
    (hf : fetch Images.signImage s = some i) :
    (i = .base .ECALL ∧ safeEcall (requirement s.pc) = true ∧
        requirement (s.pc + 4) = .any) ∨
      ∃ m, classify i = some m ∧ checkedMicro s.pc m = true := by
  unfold fetch at hf
  split at hf
  · rename_i ha
    split at hf
    · rename_i w hw
      let k := (s.pc.toNat - 0x1000) / 4
      have hk : Images.signImage.code[k]? = some w := hw
      have hz : Images.signImage.code.zipIdx[k]? = some (w, k) := by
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
    Spec.AllQueriesBounded (execute Images.signImage fuel s) := by
  induction fuel generalizing s with
  | zero => exact Spec.allQueriesBounded_pure _
  | succ fuel ih =>
    cases hf : fetch Images.signImage s with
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

theorem sign_queries_bounded (input : Input Images.submission.sizes .sign) :
    Spec.AllQueriesBounded (Images.submission.run .sign input) := by
  apply Spec.allQueriesBounded_bind
  · apply bounded_execute
    rcases input with ⟨sk, msg⟩
    rw [(initialSignInput sk msg).1, show requirement 0x1000 = .any by decide +kernel]
    trivial
  · intro _
    exact Spec.allQueriesBounded_pure _

open Requests BgsCode Digits SignFtsRefinement SignTailRefinement

/-- Slot-wise signature memory before the counters are packed. -/
structure SignatureNodes (s : MachineState) (sig : Spec.Sig) : Prop where
  rand : MemNode s 128 sig.rand
  top : ∀ i : Fin 4, MemNode s (144 + 16 * i.val) (sig.uPath i)
  guard6 : ∀ i : Fin 7, MemNode s (208 + 112 * i.val) (node129To128 (sig.bgs6 i).guard)
  edges6 : ∀ (i : Fin 7) (j : Fin 6), MemNode s (224 + 112 * i.val + 16 * j.val)
    (node129To128 ((sig.bgs6 i).edges j))
  guard5 : MemNode s 992 (node129To128 sig.bgs7.guard)
  edges5 : ∀ j : Fin 5, MemNode s (1008 + 16 * j.val) (node129To128 (sig.bgs7.edges j))
  wots : ∀ (l : Fin 4) (i : Fin (htL l)),
    MemNode s (128 + htSigOff l + 16 * i.val) (node129To128 ((sig.ht l).wots i))
  auth : ∀ (l : Fin 4) (i : Fin (htH l)),
    MemNode s (128 + htSigOff l + 16 * htL l + 16 * i.val) ((sig.ht l).auth i)

theorem SignatureNodes.node {s : MachineState} {sig : Spec.Sig}
    (hs : SignatureNodes s sig) (i : Fin 182) :
    MemNode s (128 + 16 * i.val) (preSigNode sig i) := by
  have hi := i.isLt
  have chainSlot {j : Fin 140} (hj : Spec.chainNodeIdx j = i) (n : Node129)
      (hnd : Spec.sigNode sig (Spec.chainNodeIdx j) = Spec.chainSlotNode sig j n)
      (hm : MemNode s (128 + 16 * i.val) (node129To128 n)) :
      MemNode s (128 + 16 * i.val) (preSigNode sig i) := by
    rw [← hj, preSigNode_chainSlot sig j n hnd, hj]
    exact hm
  by_cases hz : i.val = 0
  · have hp : preSigNode sig i = sig.rand := by
      simp [preSigNode, Spec.sigNode, hz]
    rw [hp, hz]
    exact hs.rand
  · by_cases h1 : i.val < 5
    · have hp : preSigNode sig i = sig.uPath ⟨i.val - 1, by omega⟩ := by
        simp [preSigNode, Spec.sigNode, hz, h1]
      let k : Fin 4 := ⟨i.val - 1, by omega⟩
      have ha : 128 + 16 * i.val = 144 + 16 * k.val := by dsimp [k]; omega
      rw [hp, ha]
      exact hs.top k
    · by_cases h2 : i.val < 54
      · let j : Fin 140 := ⟨i.val - 5, by omega⟩
        have hj : Spec.chainNodeIdx j = i := by
          apply Fin.ext
          dsimp [Spec.chainNodeIdx, j]
          split_ifs <;> simp <;> omega
        let ri : Fin 7 := ⟨(i.val - 5) / 7, by omega⟩
        let slot := (i.val - 5) % 7
        let nd := if slot = 0 then (sig.bgs6 ri).guard else (sig.bgs6 ri).edges ⟨slot - 1, by omega⟩
        have hnd : Spec.sigNode sig (Spec.chainNodeIdx j) = Spec.chainSlotNode sig j nd := by
          rw [hj]; simp [Spec.sigNode, hz, h1, h2, ri, slot, nd]; rfl
        refine chainSlot hj nd hnd ?_
        by_cases hg : slot = 0
        · have ha : 128 + 16 * i.val = 208 + 112 * ri.val := by dsimp [ri, slot] at *; omega
          rw [ha]; dsimp [nd]; rw [if_pos hg]; exact hs.guard6 ri
        · let e : Fin 6 := ⟨slot - 1, by omega⟩
          have ha : 128 + 16 * i.val = 224 + 112 * ri.val + 16 * e.val := by
            dsimp [ri, slot, e] at *; omega
          rw [ha]; dsimp [nd]; rw [if_neg hg]; exact hs.edges6 ri e
      · by_cases h2b : i.val < 60
        · let j : Fin 140 := ⟨i.val - 5, by omega⟩
          have hj : Spec.chainNodeIdx j = i := by
            apply Fin.ext
            dsimp [Spec.chainNodeIdx, j]
            split_ifs <;> simp <;> omega
          let slot := i.val - 54
          let nd := if slot = 0 then sig.bgs7.guard else sig.bgs7.edges ⟨slot - 1, by omega⟩
          have hnd : Spec.sigNode sig (Spec.chainNodeIdx j) = Spec.chainSlotNode sig j nd := by
            rw [hj]; simp [Spec.sigNode, hz, h1, h2, h2b, slot, nd]; rfl
          refine chainSlot hj nd hnd ?_
          by_cases h0 : slot = 0
          · have ha : 128 + 16 * i.val = 992 := by dsimp [slot] at *; omega
            rw [ha]; dsimp [nd]; rw [if_pos h0]; exact hs.guard5
          · let e : Fin 5 := ⟨slot - 1, by omega⟩
            have ha : 128 + 16 * i.val = 1008 + 16 * e.val := by dsimp [slot, e] at *; omega
            rw [ha]; dsimp [nd]; rw [if_neg h0]; exact hs.edges5 e
        · by_cases h3 : i.val < 90
          · by_cases hw : i.val - 60 < 21
            · let j : Fin 140 := ⟨i.val - 5, by omega⟩
              have hj : Spec.chainNodeIdx j = i := by
                apply Fin.ext
                dsimp [Spec.chainNodeIdx, j]
                split_ifs <;> simp <;> omega
              let k : Fin 21 := ⟨i.val - 60, hw⟩
              have hnd : Spec.sigNode sig (Spec.chainNodeIdx j) = Spec.chainSlotNode sig j ((sig.ht 0).wots k) := by
                rw [hj]; simp [Spec.sigNode, hz, h1, h2, h2b, h3, hw, j, k]; rfl
              refine chainSlot hj ((sig.ht 0).wots k) hnd ?_
              have ha : 128 + 16 * i.val = 128 + htSigOff 0 + 16 * k.val := by
                change 128 + 16 * i.val = 128 + 960 + 16 * (i.val - 60); omega
              rw [ha]; exact hs.wots 0 k
            · let k : Fin 9 := ⟨i.val - 60 - 21, by omega⟩
              have hp : preSigNode sig i = (sig.ht 0).auth k := by
                simp [preSigNode, Spec.sigNode, hz, h1, h2, h2b, h3, hw,
                  show ¬ (i.val < 81) by omega, k]; rfl
              have ha : 128 + 16 * i.val = 128 + htSigOff 0 + 16 * htL 0 + 16 * k.val := by
                change 128 + 16 * i.val = 128 + 960 + 16 * 21 + 16 * (i.val - 60 - 21); omega
              rw [hp, ha]; exact hs.auth 0 k
          · by_cases h4 : i.val < 122
            · by_cases hw : i.val - 90 < 22
              · let j : Fin 140 := ⟨i.val - 14, by omega⟩
                have hj : Spec.chainNodeIdx j = i := by
                  apply Fin.ext
                  dsimp [Spec.chainNodeIdx, j]
                  split_ifs <;> simp <;> omega
                let k : Fin 22 := ⟨i.val - 90, hw⟩
                have hnd : Spec.sigNode sig (Spec.chainNodeIdx j) = Spec.chainSlotNode sig j ((sig.ht 1).wots k) := by
                  rw [hj]; simp [Spec.sigNode, hz, h1, h2, h2b, h3, h4, hw, j, k]; rfl
                refine chainSlot hj ((sig.ht 1).wots k) hnd ?_
                have ha : 128 + 16 * i.val = 128 + htSigOff 1 + 16 * k.val := by
                  change 128 + 16 * i.val = 128 + 1440 + 16 * (i.val - 90); omega
                rw [ha]; exact hs.wots 1 k
              · let k : Fin 10 := ⟨i.val - 90 - 22, by omega⟩
                have hp : preSigNode sig i = (sig.ht 1).auth k := by
                  simp [preSigNode, Spec.sigNode, hz, h1, h2, h2b, h3, h4, hw,
                    show ¬ (i.val < 81) by omega, show ¬ (i.val < 112) by omega, k]; rfl
                have ha : 128 + 16 * i.val = 128 + htSigOff 1 + 16 * htL 1 + 16 * k.val := by
                  change 128 + 16 * i.val = 128 + 1440 + 16 * 22 + 16 * (i.val - 90 - 22); omega
                rw [hp, ha]; exact hs.auth 1 k
            · by_cases h5 : i.val < 151
              · by_cases hw : i.val - 122 < 20
                · let j : Fin 140 := ⟨i.val - 24, by omega⟩
                  have hj : Spec.chainNodeIdx j = i := by
                    apply Fin.ext
                    dsimp [Spec.chainNodeIdx, j]
                    split_ifs <;> simp <;> omega
                  let k : Fin 20 := ⟨i.val - 122, hw⟩
                  have hnd : Spec.sigNode sig (Spec.chainNodeIdx j) = Spec.chainSlotNode sig j ((sig.ht 2).wots k) := by
                    rw [hj]; simp [Spec.sigNode, hz, h1, h2, h2b, h3, h4, h5, hw, j, k]; rfl
                  refine chainSlot hj ((sig.ht 2).wots k) hnd ?_
                  have ha : 128 + 16 * i.val = 128 + htSigOff 2 + 16 * k.val := by
                    change 128 + 16 * i.val = 128 + 1952 + 16 * (i.val - 122); omega
                  rw [ha]; exact hs.wots 2 k
                · let k : Fin 9 := ⟨i.val - 122 - 20, by omega⟩
                  have hp : preSigNode sig i = (sig.ht 2).auth k := by
                    simp [preSigNode, Spec.sigNode, hz, h1, h2, h2b, h3, h4, h5, hw,
                      show ¬ (i.val < 81) by omega, show ¬ (i.val < 112) by omega,
                      show ¬ (i.val < 142) by omega, k]; rfl
                  have ha : 128 + 16 * i.val = 128 + htSigOff 2 + 16 * htL 2 + 16 * k.val := by
                    change 128 + 16 * i.val = 128 + 1952 + 16 * 20 + 16 * (i.val - 122 - 20); omega
                  rw [hp, ha]; exact hs.auth 2 k
              · by_cases hw : i.val - 151 < 22
                · let j : Fin 140 := ⟨i.val - 33, by omega⟩
                  have hj : Spec.chainNodeIdx j = i := by
                    apply Fin.ext
                    dsimp [Spec.chainNodeIdx, j]
                    split_ifs <;> simp <;> omega
                  let k : Fin 22 := ⟨i.val - 151, hw⟩
                  have hnd : Spec.sigNode sig (Spec.chainNodeIdx j) = Spec.chainSlotNode sig j ((sig.ht 3).wots k) := by
                    rw [hj]; simp [Spec.sigNode, hz, h1, h2, h2b, h3, h4, h5, hw, j, k]; rfl
                  refine chainSlot hj ((sig.ht 3).wots k) hnd ?_
                  have ha : 128 + 16 * i.val = 128 + htSigOff 3 + 16 * k.val := by
                    change 128 + 16 * i.val = 128 + 2416 + 16 * (i.val - 151); omega
                  rw [ha]; exact hs.wots 3 k
                · let k : Fin 9 := ⟨i.val - 151 - 22, by omega⟩
                  have hp : preSigNode sig i = (sig.ht 3).auth k := by
                    simp [preSigNode, Spec.sigNode, hz, h1, h2, h2b, h3, h4, h5, hw,
                      show ¬ (i.val < 81) by omega, show ¬ (i.val < 112) by omega,
                      show ¬ (i.val < 142) by omega, show ¬ (i.val < 173) by omega, k]; rfl
                  have ha : 128 + 16 * i.val = 128 + htSigOff 3 + 16 * htL 3 + 16 * k.val := by
                    change 128 + 16 * i.val = 128 + 2416 + 16 * 22 + 16 * (i.val - 151 - 22); omega
                  rw [hp, ha]; exact hs.auth 3 k

private def signMachine (sk : SecretKey) (msg : Message) : OracleComp HashSpec Execution :=
  execute Images.signImage CYCLE_LIMIT (initialState Images.submission .sign (sk, msg))

private def signResult (e : Execution) : RunResult (Bytes 2933) :=
  ⟨if e.exit = .success then some (readBuffer e.state 128 2933) else none, e.cycles, e.compressions⟩

private theorem signRun_eval (h : Hash) (sk : SecretKey) (msg : Message) :
    evalWithAnswerFn h (Images.submission.run .sign (sk, msg)) =
      signResult (evalWithAnswerFn h (signMachine sk msg)) := by
  unfold Submission.run
  rw [evalWithAnswerFn_bind, evalWithAnswerFn_pure]
  rfl

private theorem signRun_calls (h : Hash) (sk : SecretKey) (msg : Message) :
    Spec.hashCalls h (Images.submission.run .sign (sk, msg)) =
      Spec.hashCalls h (signMachine sk msg) := by
  unfold Submission.run
  rw [Spec.hashCalls_bind, Spec.hashCalls_pure, Nat.add_zero]
  rfl

/-- Close a certified successful prefix by packing the tail and executing HALT. -/
theorem finishSavedSignature (h : Hash) (sk : SecretKey) (msg : Message) (sig : Spec.Sig)
    {s : MachineState} {c : Cost}
    (hprefix : Segment h (initialState Images.submission .sign (sk, msg)) s c)
    (hp : s.pc = 0x2370) (hout : s.getReg .x3 = 0x2200)
    (hn : SignatureNodes s sig) (ht : SigTrits s sig) (hc : TailFields s sig)
    (hs : Spec.v3SignStructF h sk msg = some sig)
    (hfuel : c.steps + 2967 ≤ CYCLE_LIMIT) (hcycles : c.cycles + 3387 < CYCLE_LIMIT)
    (hcomp : c.blocks ≤ Spec.signCompBoundF h sk msg)
    (hcalls : Spec.signCallsF h sk msg ≤ c.calls) :
    let program := Images.submission.run .sign (sk, msg)
    let result := evalWithAnswerFn h program
    result.output = (Spec.v3SignStructF h sk msg).map (fun p => Selective2933.compact (Spec.encodeSig p)) ∧
      result.compressions ≤ Spec.signCompBoundF h sk msg ∧
      Spec.signCallsF h sk msg ≤ Spec.hashCalls h program ∧ result.cycles < CYCLE_LIMIT := by
  dsimp only
  obtain ⟨t, htail, hp', hsig⟩ := signTail_readSignature hp hout hn.node ht hc
  let u := Selective2933SignHalt.state t
  have hfin := Selective2933SignHalt.steps hp'
  let cost := (c.add ⟨2953, 3373, 0, 0⟩).add ⟨11, 11, 0, 0⟩
  have hseg : Segment h (initialState Images.submission .sign (sk, msg)) u cost :=
    (hprefix.trans (Segment.ordinary h htail)).trans (Segment.ordinary h hfin)
  let fuel := CYCLE_LIMIT - (cost.steps + 3)
  have he : CYCLE_LIMIT = (fuel + 3) + cost.steps := by
    dsimp only [fuel, cost, Cost.add]
    omega
  have hev := hseg.eval (fuel + 3)
  have hca := hseg.calls (fuel + 3)
  rw [← he, signHalt_exec (Selective2933SignHalt.state_pc t) fuel] at hev hca
  have hresult : evalWithAnswerFn h (signMachine sk msg) =
      ⟨.success, signHalt.res.toState u, c.cycles + 3387, c.blocks⟩ := by
    simpa only [signMachine, evalWithAnswerFn_pure, Execution.charge, cost, Cost.add,
      Nat.add_assoc, Nat.add_zero, Nat.reduceAdd] using hev
  have hcount : Spec.hashCalls h (signMachine sk msg) = c.calls := by
    simpa only [signMachine, Spec.hashCalls_pure, cost, Cost.add, Nat.add_zero] using hca
  have houtput : readBuffer (signHalt.res.toState u) 128 2933 =
      Selective2933.compact (Spec.encodeSig sig) :=
    (Selective2933SignHalt.buffer t).trans (congrArg Selective2933.compact hsig)
  rw [signRun_eval, signRun_calls, hresult, hcount, hs]
  exact ⟨congrArg some houtput, hcomp, hcalls, hcycles⟩

private theorem findCtrSteps_le (p : Nat → Bool) (fuel i : Nat) :
    Spec.findCtrSteps p fuel i ≤ fuel := by
  induction fuel generalizing i with
  | zero => rfl
  | succ fuel ih =>
    rw [Spec.findCtrSteps]
    split
    · omega
    · exact Nat.add_le_add_left (ih (i + 1)) 1 |>.trans (by omega)

section
attribute [local irreducible] Spec.findCtrAux Spec.findCtrSteps Spec.findFtsCtrF

/-- If the FTS grind exhausts its counters, the image halts with the prescribed
failure result and the exact compression and call counts. -/
theorem sign_refines_of_fts_failure (h : Hash) (sk : SecretKey) (msg : Message)
    (hfail : Spec.findFtsCtrF h (signRand h sk msg) msg = none) :
    let program := Images.submission.run .sign (sk, msg)
    let result := evalWithAnswerFn h program
    result.output = (Spec.v3SignStructF h sk msg).map (fun p => Selective2933.compact (Spec.encodeSig p)) ∧
      result.compressions = Spec.signCompBoundF h sk msg ∧
      Spec.signCallsF h sk msg = Spec.hashCalls h program ∧ result.cycles < CYCLE_LIMIT := by
  dsimp only
  let r := signRand h sk msg
  let accept := fun ctr => hmsgAccept (h (reqHMsg ctr r msg))
  let tries := Spec.findCtrSteps accept (BGS_GM + 1) 0
  have htries : tries ≤ 33554432 := findCtrSteps_le accept (BGS_GM + 1) 0
  obtain ⟨s, hs, hready, _, _⟩ := signEntry h sk msg
  obtain ⟨t, c, ht, hc, _, hend⟩ := ftsGrind h r msg s hready
  change c.Fits (40 * tries) (169 * tries) tries tries at hc
  change match Spec.findFtsCtrF h r msg with | none => t.pc = 0x116c | some _ => _ at hend
  rw [hfail] at hend
  let cost := (⟨57, 186, 1, 1⟩ : Cost).add c
  have hseg : Segment h (initialState Images.submission .sign (sk, msg)) t cost := hs.trans ht
  have hsteps : cost.steps + 4 ≤ CYCLE_LIMIT := by
    have := hc.1
    unfold CYCLE_LIMIT
    dsimp only [cost, Cost.add]
    omega
  have hcycles : cost.cycles + 4 < CYCLE_LIMIT := by
    have := hc.2.1
    unfold CYCLE_LIMIT
    dsimp only [cost, Cost.add]
    omega
  let fuel := CYCLE_LIMIT - (cost.steps + 4)
  have he : CYCLE_LIMIT = (fuel + 4) + cost.steps := by dsimp [fuel]; omega
  have heval := hseg.eval (fuel + 4)
  have hcalls := hseg.calls (fuel + 4)
  rw [← he, ftsFail_exec hend fuel] at heval hcalls
  have hresult : evalWithAnswerFn h (signMachine sk msg) =
      ⟨.failure, ftsFail.res.toState t, cost.cycles + 4, cost.blocks⟩ := by
    simpa only [signMachine, evalWithAnswerFn_pure, Execution.charge, Nat.add_zero] using heval
  have hcount : Spec.hashCalls h (signMachine sk msg) = cost.calls := by
    simpa only [signMachine, Spec.hashCalls_pure, Nat.add_zero] using hcalls
  have hf : Spec.findFtsCtrF h (saltNode (h (reqPrfMsg (Spec.skPrfOf sk) msg))) msg = none := hfail
  have hspec : Spec.v3SignStructF h sk msg = none := by
    simp only [Spec.v3SignStructF, hf]
    rfl
  have hcomp : Spec.signCompBoundF h sk msg = 1 + tries := by
    simp only [Spec.signCompBoundF, hf]
    rfl
  have hcall : Spec.signCallsF h sk msg = 1 + tries := by
    simp only [Spec.signCallsF, hf]
    rfl
  rw [signRun_eval, signRun_calls, hresult, hcount, hspec, hcomp, hcall]
  exact ⟨rfl, congrArg (1 + ·) hc.2.2.1, congrArg (1 + ·) hc.2.2.2.symm, hcycles⟩


end
open SignHtRefinement SignHtPath SignBgsSignature SignBgsStage

attribute [local irreducible] Spec.findCtrAux Spec.findCtrSteps Spec.findFtsCtrF Spec.findWotsCtrF
  Spec.xmssNodeF Spec.xmssRootF Spec.xmssAuthF Spec.wotsChainF Spec.bgsRootF

private def signature (h : Hash) (seed r : Node) (d : HMsgDecoded) (ctr : Nat)
    (layers : (l : Fin 4) → Spec.HtLayerSig l) : Spec.Sig :=
  ⟨r, Spec.bgsSignUPathF h seed (BitVec.ofNat 64 d.treeIdx.val) d.uIdx.val,
    signedRound6 h seed d, signedRound5 h seed d, layers, BitVec.ofNat BGS_CTR_STORED_BITS (ctr / 8), true⟩

shrincs_block htFailureJump := pathRun {} Images.signImage 0x124c 2 0x1f6c SymState.init

private theorem finishHtFailure (h : Hash) (sk : SecretKey) (msg : Message) {s : MachineState} {c : Cost}
    (hseg : Segment h (initialState Images.submission .sign (sk, msg)) s c) (hp : s.pc = 0x1f6c)
    (hs : Spec.v3SignStructF h sk msg = none) (hcomp : c.blocks ≤ Spec.signCompBoundF h sk msg)
    (hcall : Spec.signCallsF h sk msg ≤ c.calls) (hsteps : c.steps + 4 ≤ CYCLE_LIMIT)
    (hcycle : c.cycles + 4 < CYCLE_LIMIT) :
    let program := Images.submission.run .sign (sk, msg)
    let result := evalWithAnswerFn h program
    result.output = (Spec.v3SignStructF h sk msg).map (fun p => Selective2933.compact (Spec.encodeSig p)) ∧
      result.compressions ≤ Spec.signCompBoundF h sk msg ∧
      Spec.signCallsF h sk msg ≤ Spec.hashCalls h program ∧ result.cycles < CYCLE_LIMIT := by
  let t := htFailureJump.res.toState s
  have hj : Segment h s t ⟨1, 1, 0, 0⟩ := Segment.ordinary h (blockSteps htFailureJump hp trivial)
  let fuel := CYCLE_LIMIT - (c.steps + 4)
  have he : CYCLE_LIMIT = (fuel + 3) + (c.add ⟨1, 1, 0, 0⟩).steps := by
    dsimp only [fuel, Cost.add]
    omega
  have hev := (hseg.trans hj).eval (fuel + 3)
  have hca := (hseg.trans hj).calls (fuel + 3)
  rw [← he, signFail_exec (show t.pc = 0x124c from rfl) fuel] at hev hca
  have hresult : evalWithAnswerFn h (signMachine sk msg) =
      ⟨.failure, signFail.res.toState t, c.cycles + 4, c.blocks⟩ := by
    simpa only [signMachine, evalWithAnswerFn_pure, Execution.charge, Cost.add, Nat.add_assoc,
      Nat.add_zero, Nat.reduceAdd] using hev
  have hcount : Spec.hashCalls h (signMachine sk msg) = c.calls := by
    simpa only [signMachine, Spec.hashCalls_pure, Cost.add, Nat.add_zero] using hca
  dsimp only
  rw [signRun_eval, signRun_calls, hresult, hcount, hs]
  exact ⟨rfl, hcomp, hcall, hcycle⟩

private theorem deterministicBlocks :
    1 + 759551 + htDetBlocks 0 + htDetBlocks 1 + htDetBlocks 2 + htDetBlocks 3 = Spec.SIGN_DET_COMPS := by decide

private theorem signRefines (h : Hash) (sk : SecretKey) (msg : Message) :
    let program := Images.submission.run .sign (sk, msg)
    let result := evalWithAnswerFn h program
    result.output = (Spec.v3SignStructF h sk msg).map (fun p => Selective2933.compact (Spec.encodeSig p)) ∧
      result.compressions ≤ Spec.signCompBoundF h sk msg ∧
      Spec.signCallsF h sk msg ≤ Spec.hashCalls h program ∧ result.cycles < CYCLE_LIMIT := by
  let r := signRand h sk msg
  let seed := Spec.skSeedOf sk
  cases hFound : Spec.findFtsCtrF h r msg with
  | none =>
    obtain ⟨ho, hc, hq, hy⟩ := sign_refines_of_fts_failure h sk msg hFound
    exact ⟨ho, hc.le, hq.le, hy⟩
  | some ctr =>
    let d := decodeHMsg (h (reqHMsg ctr r msg))
    let root := Spec.bgsRootF h seed (BitVec.ofNat 64 d.treeIdx.val)
    let tries := Spec.findCtrSteps (fun ctr => hmsgAccept (h (reqHMsg ctr r msg))) (BGS_GM + 1) 0
    have htry : tries ≤ 33554432 := findCtrSteps_le _ _ _
    obtain ⟨s0, h0, hready, hR, hK, _⟩ := signEntry h sk msg
    obtain ⟨s1, c1, h1, hc1, hf1, he1⟩ := ftsGrind h r msg s0 hready
    rw [hFound] at he1
    have hseed : MemNode s1 0 seed := hf1.node (by decide) (by decide) (by decide) hK
    have hr : MemNode s1 128 r := hf1.node (by decide) (by decide) (by decide) hR
    obtain ⟨s2, c2, h2, hc2, hbgs⟩ := bgsStage h s1 r seed msg ctr he1 hseed hr
    have hstart : HtLayerInput 0 (BitVec.ofNat 64 d.treeIdx.val) seed root s2 :=
      ⟨hbgs.pc, hbgs.layer, hbgs.address, hbgs.inputBase, hbgs.outputBase, hbgs.seedMem, hbgs.root⟩
    obtain ⟨s3, c3, h3, hs3, hy3, hb3, hq3, hf3, he3⟩ := htPath h s2 d.treeIdx seed root hstart
    let cost := (((⟨57, 186, 1, 1⟩ : Cost).add c1).add c2).add c3
    have hseg : Segment h (initialState Images.submission .sign (sk, msg)) s3 cost := ((h0.trans h1).trans h2).trans h3
    have hFound' : Spec.findFtsCtrF h (saltNode (h (reqPrfMsg (Spec.skPrfOf sk) msg))) msg = some ctr := hFound
    have hspec : Spec.v3SignStructF h sk msg =
        (htPathResult h seed root d.treeIdx.val).map (signature h seed r d ctr) := by
      simp only [Spec.v3SignStructF, hFound', Bind.bind, Option.bind]
      exact htPath_bind h seed root d.treeIdx.val (signature h seed r d ctr)
    let cHT := htPathBlocks h seed root d.treeIdx.val
    have hcomp : cost.blocks ≤ Spec.signCompBoundF h sk msg := by
      have hk : Spec.signCompBoundF h sk msg = 1 + 759551 + tries + cHT := by
        have hdet := deterministicBlocks
        rw [Spec.signCompBoundF, hFound']
        change Spec.SIGN_DET_COMPS + tries + htTrials h d.treeIdx.val 0 (htChild h seed root d.treeIdx.val 0) +
          htTrials h d.treeIdx.val 1 (htChild h seed root d.treeIdx.val 1) +
          htTrials h d.treeIdx.val 2 (htChild h seed root d.treeIdx.val 2) +
          htTrials h d.treeIdx.val 3 (htChild h seed root d.treeIdx.val 3) = _
        rw [← hdet]
        dsimp only [cHT, htPathBlocks, htPathBlocksWith, pathBlocks]
        omega
      rw [hk]
      have htc : c3.blocks ≤ cHT := hb3
      have hf : c1.blocks = tries := hc1.2.2.1
      have hb : c2.blocks = 759551 := hc2.2.2.1
      dsimp only [cost, Cost.add]
      omega
    have hcalls : Spec.signCallsF h sk msg ≤ cost.calls := by
      have hf : c1.calls = tries := hc1.2.2.2
      have hb : c2.calls = 759551 := hc2.2.2.2
      dsimp only [cost, Cost.add]
      rw [hf, hb, hq3, signCallsF_of_fts h sk msg ctr hFound']
      exact le_rfl
    have hsteps : cost.steps + 2967 ≤ CYCLE_LIMIT := by
      have h1' : c1.steps ≤ 40 * tries := hc1.1
      have h2' := hc2.1
      unfold CYCLE_LIMIT
      dsimp only [cost, Cost.add]
      omega
    have hcycles : cost.cycles + 3387 < CYCLE_LIMIT := by
      have h1' : c1.cycles ≤ 169 * tries := hc1.2.1
      have h2' := hc2.2.1
      unfold CYCLE_LIMIT
      dsimp only [cost, Cost.add]
      omega
    cases hout : htPathResult h seed root d.treeIdx.val with
    | none =>
      rw [hout] at he3 hspec
      exact finishHtFailure h sk msg hseg he3 hspec hcomp hcalls (by omega) (by omega)
    | some layers =>
      rw [hout] at he3 hspec
      let sig := signature h seed r d ctr layers
      obtain ⟨hsig, h3, hlayers⟩ := he3
      have keep {a : Nat} {n : Node} (ha : a + 8 < 1088) (hm : MemNode s2 a n) : MemNode s3 a n :=
        hf3.node (ha.trans (by decide)) (by unfold htPathWrites; omega) (by unfold htPathWrites; omega) hm
      have nodes : SignatureNodes s3 sig := by
        refine ⟨keep (by decide) hbgs.randMem, ?_, ?_, ?_, keep (by decide) hbgs.guard5, ?_,
          fun l k => (hlayers l).wots k, fun l k => (hlayers l).auth k⟩
        · intro i
          exact keep (by have := i.isLt; omega) (hbgs.top i)
        · intro i
          exact keep (by have := i.isLt; omega) (hbgs.guard6 i)
        · intro i j
          exact keep (by have := i.isLt; have := j.isLt; omega) (hbgs.edges6 i j)
        · intro j
          exact keep (by have := j.isLt; omega) (hbgs.edges5 j)
      have trits : SigTrits s3 sig := by
        intro j
        have hj := j.isLt
        by_cases h55 : j.val < 55
        · have hb := (hf3 (tritArrayAddr j.val)
            (by unfold tritArrayAddr; omega) (by unfold tritArrayAddr htPathWrites; omega)).trans
            (hbgs.bgsTrits ⟨j.val, h55⟩)
          have heq := bgsChainTrit_eq_sigChainTrit h seed d sig rfl rfl ⟨j.val, h55⟩
          change MemTrit s3 j.val (bgsChainTrit h seed d ⟨j.val, h55⟩) at hb
          rwa [heq] at hb
        · by_cases h76 : j.val < 76
          · have hlt : j.val - 55 < htL 0 := by change j.val - 55 < 21; omega
            have hmem := (hlayers 0).trits (j.val - 55) hlt
            have hadd : htTritBase 0 + (j.val - 55) = j.val := by change 55 + (j.val - 55) = j.val; omega
            have htr : Spec.sigChainTrit sig j =
                ((layers 0).wots ⟨j.val - 55, hlt⟩).2.2 := by
              unfold Spec.sigChainTrit
              rw [dif_neg (by omega), dif_neg h55, dif_pos h76]
              rfl
            rw [htr]
            simpa only [hadd, dif_pos hlt] using hmem
          · by_cases h98 : j.val < 98
            · have hlt : j.val - 76 < htL 1 := by change j.val - 76 < 22; omega
              have hmem := (hlayers 1).trits (j.val - 76) hlt
              have hadd : htTritBase 1 + (j.val - 76) = j.val := by change 76 + (j.val - 76) = j.val; omega
              have htr : Spec.sigChainTrit sig j =
                  ((layers 1).wots ⟨j.val - 76, hlt⟩).2.2 := by
                unfold Spec.sigChainTrit
                rw [dif_neg (by omega), dif_neg h55, dif_neg h76, dif_pos h98]
                rfl
              rw [htr]
              simpa only [hadd, dif_pos hlt] using hmem
            · by_cases h118 : j.val < 118
              · have hlt : j.val - 98 < htL 2 := by change j.val - 98 < 20; omega
                have hmem := (hlayers 2).trits (j.val - 98) hlt
                have hadd : htTritBase 2 + (j.val - 98) = j.val := by change 98 + (j.val - 98) = j.val; omega
                have htr : Spec.sigChainTrit sig j =
                    ((layers 2).wots ⟨j.val - 98, hlt⟩).2.2 := by
                  unfold Spec.sigChainTrit
                  rw [dif_neg (by omega), dif_neg h55, dif_neg h76, dif_neg h98, dif_pos h118]
                  rfl
                rw [htr]
                simpa only [hadd, dif_pos hlt] using hmem
              · have hlt : j.val - 118 < htL 3 := by change j.val - 118 < 22; omega
                have hmem := (hlayers 3).trits (j.val - 118) hlt
                have hadd : htTritBase 3 + (j.val - 118) = j.val := by change 118 + (j.val - 118) = j.val; omega
                have htr : Spec.sigChainTrit sig j =
                    ((layers 3).wots ⟨j.val - 118, hlt⟩).2.2 := by
                  unfold Spec.sigChainTrit
                  rw [dif_neg (by omega), dif_neg h55, dif_neg h76, dif_neg h98, dif_neg h118]
                  rfl
                rw [htr]
                simpa only [hadd, dif_pos hlt] using hmem
      have fields : TailFields s3 sig := by
        refine ⟨?_, fun l => (hlayers l).counter⟩
        have hh := (hf3 0x2400 (by decide) (by decide)).trans hbgs.counter
        change MemWord s3 0x2400 ((BitVec.ofNat BGS_CTR_STORED_BITS (ctr / 8)).setWidth 64)
        rw [grpCounterWord_fts ctr he1.withinLimit]
        exact hh
      exact finishSavedSignature h sk msg sig hseg hsig h3 nodes trits fields hspec (by omega) (by omega) hcomp hcalls

theorem sign_output (h : Hash) (sk : SecretKey) (msg : Message) :
    (evalWithAnswerFn h (Images.submission.run .sign (sk, msg))).output =
      (Spec.v3SignStructF h sk msg).map (fun p => Selective2933.compact (Spec.encodeSig p)) :=
  (signRefines h sk msg).1

theorem sign_compressions (h : Hash) (sk : SecretKey) (msg : Message) :
    (evalWithAnswerFn h (Images.submission.run .sign (sk, msg))).compressions ≤
      Spec.signCompBoundF h sk msg :=
  (signRefines h sk msg).2.1

theorem sign_calls (h : Hash) (sk : SecretKey) (msg : Message) :
    Spec.signCallsF h sk msg ≤
      Spec.hashCalls h (Images.submission.run .sign (sk, msg)) :=
  (signRefines h sk msg).2.2.1

theorem sign_cycles (h : Hash) (sk : SecretKey) (msg : Message) :
    (evalWithAnswerFn h (Images.submission.run .sign (sk, msg))).cycles < CYCLE_LIMIT :=
  (signRefines h sk msg).2.2.2

end ShrincsGolfCandidate.V3.SignRefinement
