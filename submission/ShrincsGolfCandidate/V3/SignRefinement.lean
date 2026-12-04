import ShrincsGolfCandidate.V3.Selective2940SignHalt
import ShrincsGolfCandidate.V3.SignFtsRefinement
import ShrincsGolfCandidate.V3.SignTailRefinement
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
  if pc ∈ ([0x1070, 0x1074, 0x1118, 0x111c, 0x1530, 0x1534, 0x15f4, 0x15f8,
      0x1674, 0x1678, 0x17ec, 0x17f0, 0x18ac, 0x18b0, 0x1a04, 0x1a08,
      0x1cb0, 0x1cb4, 0x1dc0, 0x1dc4, 0x1e7c, 0x1e80, 0x2034, 0x2038] : List Word)
    then .equals .x11 64
  else if pc ∈ ([0x1f44, 0x1f48] : List Word) then .equals .x11 384
  else if pc ∈ ([0x1290, 0x1294, 0x129c, 0x12a0] : List Word) then .equals .x5 1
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
    MemNode s (128 + 16 * i.val) (Spec.sigNode sig i) := by
  unfold Spec.sigNode
  split
  · rename_i hz
    rw [hz]
    exact hs.rand
  · rename_i hz
    split
    · rename_i ht
      let k : Fin 4 := ⟨i.val - 1, by omega⟩
      have ha : 128 + 16 * i.val = 144 + 16 * k.val := by dsimp [k]; omega
      rw [ha]
      exact hs.top k
    · rename_i ht
      split
      · rename_i hb
        dsimp only
        let ri : Fin 7 := ⟨(i.val - 5) / 7, by omega⟩
        split
        · rename_i hg
          have ha : 128 + 16 * i.val = 208 + 112 * ri.val := by dsimp [ri]; omega
          rw [ha]
          exact hs.guard6 ri
        · rename_i he
          let j : Fin 6 := ⟨(i.val - 5) % 7 - 1, by omega⟩
          have ha : 128 + 16 * i.val = 224 + 112 * ri.val + 16 * j.val := by
            dsimp [ri, j]
            omega
          rw [ha]
          exact hs.edges6 ri j
      · rename_i hb
        split
        · rename_i hb7
          dsimp only
          split
          · rename_i h0
            rw [show 128 + 16 * i.val = 992 by omega]
            exact hs.guard5
          · rename_i hk
            let j : Fin 5 := ⟨i.val - 54 - 1, by omega⟩
            rw [show 128 + 16 * i.val = 1008 + 16 * j.val by dsimp [j]; omega]
            exact hs.edges5 j
        · rename_i hb7
          split
          · rename_i hl
            dsimp only
            split
            · rename_i hw
              let j : Fin 21 := ⟨i.val - 60, hw⟩
              have ha : 128 + 16 * i.val = 128 + htSigOff 0 + 16 * j.val := by
                change 128 + 16 * i.val = 128 + 960 + 16 * (i.val - 60)
                omega
              rw [ha]
              exact hs.wots 0 j
            · rename_i hauth
              let j : Fin 9 := ⟨i.val - 60 - 21, by omega⟩
              have ha : 128 + 16 * i.val = 128 + htSigOff 0 + 16 * htL 0 + 16 * j.val := by
                change 128 + 16 * i.val = 128 + 960 + 16 * 21 + 16 * (i.val - 60 - 21)
                omega
              rw [ha]
              exact hs.auth 0 j
          · rename_i hl
            split
            · rename_i hl
              dsimp only
              split
              · rename_i hw
                let j : Fin 22 := ⟨i.val - 90, hw⟩
                have ha : 128 + 16 * i.val = 128 + htSigOff 1 + 16 * j.val := by
                  change 128 + 16 * i.val = 128 + 1440 + 16 * (i.val - 90)
                  omega
                rw [ha]
                exact hs.wots 1 j
              · rename_i hauth
                let j : Fin 10 := ⟨i.val - 90 - 22, by omega⟩
                have ha : 128 + 16 * i.val = 128 + htSigOff 1 + 16 * htL 1 + 16 * j.val := by
                  change 128 + 16 * i.val = 128 + 1440 + 16 * 22 + 16 * (i.val - 90 - 22)
                  omega
                rw [ha]
                exact hs.auth 1 j
            · rename_i hl
              split
              · rename_i hl
                dsimp only
                split
                · rename_i hw
                  let j : Fin 20 := ⟨i.val - 122, hw⟩
                  have ha : 128 + 16 * i.val = 128 + htSigOff 2 + 16 * j.val := by
                    change 128 + 16 * i.val = 128 + 1952 + 16 * (i.val - 122)
                    omega
                  rw [ha]
                  exact hs.wots 2 j
                · rename_i hauth
                  let j : Fin 9 := ⟨i.val - 122 - 20, by omega⟩
                  have ha : 128 + 16 * i.val = 128 + htSigOff 2 + 16 * htL 2 + 16 * j.val := by
                    change 128 + 16 * i.val = 128 + 1952 + 16 * 20 + 16 * (i.val - 122 - 20)
                    omega
                  rw [ha]
                  exact hs.auth 2 j
              · rename_i hl
                have hi := i.isLt
                dsimp only
                split
                · rename_i hw
                  let j : Fin 22 := ⟨i.val - 151, hw⟩
                  have ha : 128 + 16 * i.val = 128 + htSigOff 3 + 16 * j.val := by
                    change 128 + 16 * i.val = 128 + 2416 + 16 * (i.val - 151)
                    omega
                  rw [ha]
                  exact hs.wots 3 j
                · rename_i hauth
                  let j : Fin 9 := ⟨i.val - 151 - 22, by omega⟩
                  have ha : 128 + 16 * i.val = 128 + htSigOff 3 + 16 * htL 3 + 16 * j.val := by
                    change 128 + 16 * i.val = 128 + 2416 + 16 * 22 + 16 * (i.val - 151 - 22)
                    omega
                  rw [ha]
                  exact hs.auth 3 j

private def signMachine (sk : SecretKey) (msg : Message) : OracleComp HashSpec Execution :=
  execute Images.signImage CYCLE_LIMIT (initialState Images.submission .sign (sk, msg))

private def signResult (e : Execution) : RunResult (Bytes 2940) :=
  ⟨if e.exit = .success then some (readBuffer e.state 128 2940) else none, e.cycles, e.compressions⟩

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

/-- Close a certified successful prefix by packing the counters and executing HALT. -/
theorem finishSavedSignature (h : Hash) (sk : SecretKey) (msg : Message) (sig : Spec.Sig)
    {s : MachineState} {c : Cost}
    (hprefix : Segment h (initialState Images.submission .sign (sk, msg)) s c)
    (hp : s.pc = 0x1bcc) (hin : s.getReg .x31 = 0x2000) (hout : s.getReg .x3 = 0x2200)
    (hn : SignatureNodes s sig) (hc : TailFields s sig)
    (hs : Spec.v3SignStructF h sk msg = some sig)
    (hfuel : c.steps + 79 ≤ CYCLE_LIMIT) (hcycles : c.cycles + 106 < CYCLE_LIMIT)
    (hcomp : c.blocks ≤ Spec.signCompBoundF h sk msg)
    (hcalls : Spec.signCallsF h sk msg ≤ c.calls) :
    let program := Images.submission.run .sign (sk, msg)
    let result := evalWithAnswerFn h program
    result.output = (Spec.v3SignStructF h sk msg).map (fun p => Selective2940.compact (Spec.encodeSig p)) ∧
      result.compressions ≤ Spec.signCompBoundF h sk msg ∧
      Spec.signCallsF h sk msg ≤ Spec.hashCalls h program ∧ result.cycles < CYCLE_LIMIT := by
  dsimp only
  obtain ⟨hpack, hp', htail, hframe⟩ := packTail_steps hp hin hout hc
  let t := packTail.res.toState s
  have hslots (i : Fin 182) : MemNode t (128 + 16 * i.val) (Spec.sigNode sig i) := by
    have hi := i.isLt
    have hb : 128 + 16 * i.val + 8 < 3040 := by omega
    exact hframe.node (hb.trans (by decide)) (by omega) (by omega) (hn.node i)
  have hsig := SignWire.readShortSignature t sig hslots htail
  let cost := c.add ⟨71, 98, 0, 0⟩
  have hseg : Segment h (initialState Images.submission .sign (sk, msg)) t cost :=
    hprefix.trans (Segment.ordinary h hpack)
  let fuel := CYCLE_LIMIT - (cost.steps + 6)
  have he : CYCLE_LIMIT = (fuel + 6) + cost.steps := by
    dsimp only [fuel, cost, Cost.add]
    omega
  have hev := hseg.eval (fuel + 6)
  have hca := hseg.calls (fuel + 6)
  rw [← he, Selective2940SignHalt.execute hp' (show t.getReg .x21 = 3040 from rfl) fuel] at hev hca
  have hresult : evalWithAnswerFn h (signMachine sk msg) =
      ⟨.success, Selective2940SignHalt.state t, c.cycles + 104, c.blocks⟩ := by
    simpa only [signMachine, evalWithAnswerFn_pure, Execution.charge, cost, Cost.add,
      Nat.add_assoc, Nat.add_zero, Nat.reduceAdd] using hev
  have hcount : Spec.hashCalls h (signMachine sk msg) = c.calls := by
    simpa only [signMachine, Spec.hashCalls_pure, cost, Cost.add, Nat.add_zero] using hca
  have houtput : readBuffer (Selective2940SignHalt.state t) 128 2940 = Selective2940.compact (Spec.encodeSig sig) :=
    (Selective2940SignHalt.buffer t).trans (congrArg Selective2940.compact hsig)
  rw [signRun_eval, signRun_calls, hresult, hcount, hs]
  exact ⟨congrArg some houtput, hcomp, hcalls, show c.cycles + 104 < CYCLE_LIMIT by omega⟩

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
    result.output = (Spec.v3SignStructF h sk msg).map (fun p => Selective2940.compact (Spec.encodeSig p)) ∧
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
  change match Spec.findFtsCtrF h r msg with | none => t.pc = 0x1164 | some _ => _ at hend
  rw [hfail] at hend
  let cost := (⟨52, 181, 1, 1⟩ : Cost).add c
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
    signedRound6 h seed d, signedRound5 h seed d, layers, BitVec.ofNat 25 ctr⟩

private theorem ftsCounterWord (ctr : Nat) (hc : ctr ≤ BGS_GM) :
    (BitVec.ofNat 25 ctr).setWidth 64 = BitVec.ofNat 64 ctr := by
  have h : ctr < 2 ^ 25 := hc.trans_lt (by decide)
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

shrincs_block htFailureJump := pathRun {} Images.signImage 0x1298 2 0x1d2c SymState.init

private theorem finishHtFailure (h : Hash) (sk : SecretKey) (msg : Message) {s : MachineState} {c : Cost}
    (hseg : Segment h (initialState Images.submission .sign (sk, msg)) s c) (hp : s.pc = 0x1d2c)
    (hs : Spec.v3SignStructF h sk msg = none) (hcomp : c.blocks ≤ Spec.signCompBoundF h sk msg)
    (hcall : Spec.signCallsF h sk msg ≤ c.calls) (hsteps : c.steps + 4 ≤ CYCLE_LIMIT)
    (hcycle : c.cycles + 4 < CYCLE_LIMIT) :
    let program := Images.submission.run .sign (sk, msg)
    let result := evalWithAnswerFn h program
    result.output = (Spec.v3SignStructF h sk msg).map (fun p => Selective2940.compact (Spec.encodeSig p)) ∧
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
  rw [← he, signFail_exec (show t.pc = 0x1298 from rfl) fuel] at hev hca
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
    result.output = (Spec.v3SignStructF h sk msg).map (fun p => Selective2940.compact (Spec.encodeSig p)) ∧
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
    obtain ⟨s0, h0, hready, hR, hK, hM⟩ := signEntry h sk msg
    obtain ⟨s1, c1, h1, hc1, hf1, he1⟩ := ftsGrind h r msg s0 hready
    rw [hFound] at he1
    have hseed : MemNode s1 0 seed := hf1.node (by decide) (by decide) (by decide) hK
    have hr : MemNode s1 128 r := hf1.node (by decide) (by decide) (by decide) hR
    have hmask : MemWord s1 0x2408 0 := (hf1 0x2408 (by decide) (by decide)).trans (hM ⟨0, by decide⟩)
    have hmasks (l : Fin 4) : MemWord s1 (0x2410 + 8 * l.val) 0 := by
      have hh := l.isLt
      have ha : 0x2410 + 8 * l.val < 0x2430 := by omega
      exact (hf1 _ (ha.trans (by decide)) (by omega)).trans (by
        have hmem := hM ⟨l.val + 1, by omega⟩
        rw [show 0x2408 + 8 * (l.val + 1) = 0x2410 + 8 * l.val by omega] at hmem
        exact hmem)
    obtain ⟨s2, c2, h2, hc2, hbgs⟩ := bgsStage h s1 r seed msg ctr he1 hseed hr hmask hmasks
    have hstart : HtLayerInput 0 (BitVec.ofNat 64 d.treeIdx.val) seed root s2 :=
      ⟨hbgs.pc, hbgs.layer, hbgs.address, hbgs.inputBase, hbgs.outputBase, hbgs.seedMem, hbgs.root⟩
    obtain ⟨s3, c3, h3, hs3, hy3, hb3, hq3, hf3, he3⟩ := htPath h s2 d.treeIdx seed root hstart hbgs.wotsTop
    let cost := (((⟨52, 181, 1, 1⟩ : Cost).add c1).add c2).add c3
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
      rw [hf, hb, hq3, signCallsF_of_fts h sk msg ctr hFound'] <;> exact le_rfl
    have hsteps : cost.steps + 79 ≤ CYCLE_LIMIT := by
      have h1' : c1.steps ≤ 40 * tries := hc1.1
      have h2' := hc2.1
      unfold CYCLE_LIMIT
      dsimp only [cost, Cost.add]
      omega
    have hcycles : cost.cycles + 106 < CYCLE_LIMIT := by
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
      obtain ⟨hsig, hin3, hout3, hlayers⟩ := he3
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
      have fields : TailFields s3 sig := by
        refine ⟨?_, ?_, fun l => (hlayers l).top, fun l => (hlayers l).counter⟩
        · have hh := (hf3 0x2400 (by decide) (by decide)).trans hbgs.counter
          change MemWord s3 0x2400 ((BitVec.ofNat 25 ctr).setWidth 64)
          rw [ftsCounterWord ctr he1.withinLimit]
          exact hh
        · have hh := (hf3 0x2408 (by decide) (by decide)).trans hbgs.mask
          rw [← bgsRoundsMask_encode h seed d sig rfl rfl]
          exact hh
      exact finishSavedSignature h sk msg sig hseg hsig hin3 hout3 nodes fields hspec (by omega) (by omega) hcomp hcalls

theorem sign_output (h : Hash) (sk : SecretKey) (msg : Message) :
    (evalWithAnswerFn h (Images.submission.run .sign (sk, msg))).output =
      (Spec.v3SignStructF h sk msg).map (fun p => Selective2940.compact (Spec.encodeSig p)) :=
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
