import ShrincsGolf
import ShrincsGolfCandidate.Match.SearchP6
import ShrincsGolfCandidate.Match.Machine.Img
import ShrincsGolfCandidate.S2795.Machine.Base

/-! # Black-Box `.data` Boot-Synthesizer Lift (`S54BootLift`)

Pure black-box `Steps` + `Riscv.execute` + `Submission.run` + `Top.ProgOkP` + `Certificate`
lift for `.data`-synthesizing boot wrappers (`Keygen` and `Sign`), keeping `Verify`
(`271,848 B`, `C = 550,800 <= 550,800`) unchanged.

Fully proved and kernel-typechecked.
-/

namespace ShrincsGolfCandidate.S2769.BootLift

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base (CodeAt.of_take)
open ShrincsGolfCandidate.S2795.Transfer (calls calls_bind calls_pure)
open ShrincsGolfCandidate.S2769.Top (ProgOkP sub69)

/-! ### 1. Code Agreement & Safe Execution Predicate -/

/-- `newImg` agrees with `oldImg` on all instruction words `[1 .. oldImg.code.length)`
(everything except word 0 at `0x1000` and appended boot code at `>= 0x1000 + 4*oldLen`). -/
def CodeTailEq (oldImg newImg : Riscv.Image) : Prop :=
  ∀ i : Nat, 1 ≤ i → i < oldImg.code.length → newImg.code[i]? = oldImg.code[i]?

/-- `fetch` agrees whenever `s.pc ≠ 0x1000#64` and `fetch oldImg s ≠ none`. -/
theorem fetch_eq_of_codeTailEq {oldImg newImg : Riscv.Image}
    (heq : CodeTailEq oldImg newImg) {s : MachineState}
    (hne : s.pc ≠ 0x1000#64) (hsome : (fetch oldImg s).isSome = true) :
    fetch newImg s = fetch oldImg s := by
  unfold fetch at hsome ⊢
  split at hsome
  · rename_i hbounds
    rw [if_pos hbounds, if_pos hbounds]
    have hidx_ne : (s.pc.toNat - 0x1000) / 4 ≠ 0 := by
      intro hz
      apply hne
      have hdiv : s.pc.toNat - 0x1000 < 4 := by omega
      have hmod : s.pc.toNat % 4 = 0 := hbounds.2
      have hge : 0x1000 ≤ s.pc.toNat := hbounds.1
      have hpc : s.pc.toNat = 0x1000 := by omega
      exact BitVec.eq_of_toNat_eq (by rw [hpc]; rfl)
    match hmatch : oldImg.code[(s.pc.toNat - 0x1000) / 4]? with
    | none => simp [hmatch] at hsome
    | some w =>
      have hlt : (s.pc.toNat - 0x1000) / 4 < oldImg.code.length := by
        exact (List.getElem?_eq_some_iff.mp hmatch).1
      have hge1 : 1 ≤ (s.pc.toNat - 0x1000) / 4 := Nat.pos_of_ne_zero hidx_ne
      rw [heq _ hge1 hlt, hmatch]
  · simp at hsome

/-- Any `CodeAt oldImg pc code` at `pc ≥ 0x1004` transfers verbatim to `newImg`. -/
theorem codeAt_of_codeTailEq {oldImg newImg : Riscv.Image}
    (heq : CodeTailEq oldImg newImg) {pc : Word} {code : List (BitVec 32)}
    (hpc : 0x1004 ≤ pc.toNat) (hc : CodeAt oldImg pc code) :
    CodeAt newImg pc code := by
  obtain ⟨h1, h2, h3, h4⟩ := hc
  refine CodeAt.of_take h1 h2 h3 ?_
  obtain ⟨tail, htail⟩ := h4
  have hdrop_len : code.length ≤ oldImg.code.length - (pc.toNat - 0x1000) / 4 := by
    have := congrArg List.length htail
    rw [List.length_append, List.length_drop] at this
    omega
  have helem : ∀ j, (hj : j < code.length) →
      newImg.code[(pc.toNat - 0x1000) / 4 + j]? = some code[j] := by
    intro j hj
    have hold : oldImg.code[(pc.toNat - 0x1000) / 4 + j]? = some code[j] := by
      rw [← List.getElem?_drop, ← htail, List.getElem?_append_left hj, List.getElem?_eq_getElem hj]
    have hge1 : 1 ≤ (pc.toNat - 0x1000) / 4 + j := by omega
    have hlt_old : (pc.toNat - 0x1000) / 4 + j < oldImg.code.length := by omega
    exact (heq _ hge1 hlt_old).trans hold
  have hnew_len : code.length ≤ newImg.code.length - (pc.toNat - 0x1000) / 4 := by
    cases hc_len : code.length with
    | zero => exact Nat.zero_le _
    | succ m =>
      have hsome := helem m (by omega)
      have hlt_new : (pc.toNat - 0x1000) / 4 + m < newImg.code.length := by
        by_contra hge
        rw [List.getElem?_eq_none (Nat.not_lt.mp hge)] at hsome
        cases hsome
      omega
  apply List.ext_getElem
  · rw [List.length_take, List.length_drop, Nat.min_eq_left hnew_len]
  · intro j h1j h2j
    have hj : j < code.length := h2j
    have hj' : (pc.toNat - 0x1000) / 4 + j < newImg.code.length := by omega
    have hsome := helem j hj
    rw [List.getElem?_eq_getElem hj'] at hsome
    have hget : newImg.code[(pc.toNat - 0x1000) / 4 + j] = code[j] := Option.some.inj hsome
    simpa [List.getElem_take, List.getElem_drop] using hget

/-- `SafeHalt oldImg h n s` holds when, under deterministic oracle `h`, `oldImg` starting
from `s` executes within `n` steps, never faults (`fetch = none` or `ordinaryStep = none`),
and never fetches `pc = 0x1000#64` before halting at an `ECALL`. -/
def SafeHalt (oldImg : Riscv.Image) (h : Hash) : Nat → MachineState → Prop
  | 0, _ => False
  | n + 1, s =>
    s.pc ≠ 0x1000#64 ∧
    match fetch oldImg s with
    | none => False
    | some (.base .ECALL) =>
      if s.getReg .x5 = 0 && hashArgumentsValid s then
        SafeHalt oldImg h n (writeHash s (h (hashInput s)))
      else
        True
    | some instr =>
      match ordinaryStep s instr with
      | none => False
      | some next => SafeHalt oldImg h n next

/-! ### 2. Generic `Riscv.execute` Equivalence -/

theorem execute_eq_of_safeHalt {oldImg newImg : Riscv.Image} {h : Hash}
    (heq : CodeTailEq oldImg newImg) :
    ∀ (n m : Nat) (s : MachineState),
      n ≤ m → SafeHalt oldImg h n s →
      evalWithAnswerFn h (execute newImg m s) = evalWithAnswerFn h (execute oldImg n s) ∧
      calls h (execute newImg m s) = calls h (execute oldImg n s)
  | 0, _, _, _, hsafe => False.elim hsafe
  | n + 1, 0, _, hle, _ => absurd hle (Nat.not_succ_le_zero n)
  | n + 1, m + 1, s, hle, hsafe => by
    rcases hsafe with ⟨hpc_ne, hstep⟩
    have hle' : n ≤ m := Nat.le_of_succ_le_succ hle
    cases hf : fetch oldImg s with
    | none =>
      rw [hf] at hstep
      exact False.elim hstep
    | some instr =>
      have hf_some : (fetch oldImg s).isSome = true := by simp [hf]
      have hf_new : fetch newImg s = some instr := (fetch_eq_of_codeTailEq heq hpc_ne hf_some).trans hf
      rw [hf] at hstep
      cases instr with
      | base b =>
        cases b
        case ECALL =>
          dsimp only at hstep
          by_cases hhash : (s.getReg .x5 = 0 && hashArgumentsValid s) = true
          · rw [if_pos hhash] at hstep
            have ih := execute_eq_of_safeHalt heq n m (writeHash s (h (hashInput s))) hle' hstep
            simp only [execute, hf, hf_new, hhash, ↓reduceIte, evalWithAnswerFn_bind,
              evalWithAnswerFn_pure, calls_bind, calls_pure, Nat.add_zero]
            have hq : evalWithAnswerFn h (HashSpec.query (hashInput s)) = h (hashInput s) := rfl
            have hqc : calls h (HashSpec.query (hashInput s)) = 1 := rfl
            rw [hq, hqc, ih.1, ih.2]
            exact ⟨rfl, rfl⟩
          · have hhash_f : (s.getReg .x5 = 0 && hashArgumentsValid s) = false :=
              Bool.eq_false_iff.mpr hhash
            simp only [execute, hf, hf_new, hhash_f]
            exact ⟨rfl, rfl⟩
        all_goals
          dsimp only at hstep
          split at hstep
          · exact False.elim hstep
          · rename_i next ho
            have ih := execute_eq_of_safeHalt heq n m next hle' hstep
            simp only [execute, hf, hf_new, ho, evalWithAnswerFn_bind, evalWithAnswerFn_pure,
              calls_bind, calls_pure, Nat.add_zero]
            rw [ih.1, ih.2]
            exact ⟨rfl, rfl⟩
      | word op rd rs1 rs2 =>
        dsimp only at hstep
        cases ho : ordinaryStep s (.word op rd rs1 rs2) with
        | none => rw [ho] at hstep; exact False.elim hstep
        | some next =>
          rw [ho] at hstep
          have ih := execute_eq_of_safeHalt heq n m next hle' hstep
          simp only [execute, hf, hf_new, ho, evalWithAnswerFn_bind, evalWithAnswerFn_pure,
            calls_bind, calls_pure, Nat.add_zero]
          rw [ih.1, ih.2]
          exact ⟨rfl, rfl⟩
      | sraiw rd rs sh =>
        dsimp only at hstep
        cases ho : ordinaryStep s (.sraiw rd rs sh) with
        | none => rw [ho] at hstep; exact False.elim hstep
        | some next =>
          rw [ho] at hstep
          have ih := execute_eq_of_safeHalt heq n m next hle' hstep
          simp only [execute, hf, hf_new, ho, evalWithAnswerFn_bind, evalWithAnswerFn_pure,
            calls_bind, calls_pure, Nat.add_zero]
          rw [ih.1, ih.2]
          exact ⟨rfl, rfl⟩

/-! ### 3. Boot-Prefix Lift for `Submission.run` & `Top.ProgOkP` -/

/-- Boot equivalence for program `p`:
1. `newImg` agrees with `oldImg` on `[1 .. oldLen)`.
2. `newImg` takes `kBoot` deterministic steps (`cycBoot` cycles) from `initialState newSub p input`
   to the 1-step post-word-0 state `s1` of `initialState oldSub p input`.
3. Under oracle `h`, `oldImg` safely halts from `s1` within `nSafe ≤ CYCLE_LIMIT - kBoot` steps
   and `≤ CYCLE_LIMIT - 1` steps, with `oldCycles + cycBoot - 1 < CYCLE_LIMIT`. -/
structure BootWitness (oldSub newSub : Submission) (p : Program) (h : Hash)
    (input : Input oldSub.sizes p) (heqSz : newSub.sizes = oldSub.sizes) where
  codeEq : CodeTailEq (oldSub.image p) (newSub.image p)
  kBoot : Nat
  cycBoot : Nat
  kBoot_le : kBoot ≤ CYCLE_LIMIT
  s1 : MachineState
  oldWord0 : Steps (oldSub.image p) (initialState oldSub p input) 1 1 s1
  newBoot : Steps (newSub.image p)
    (initialState newSub p (heqSz ▸ input)) kBoot cycBoot s1
  nSafe : Nat
  nSafe_le_new : nSafe ≤ CYCLE_LIMIT - kBoot
  nSafe_le_old : nSafe ≤ CYCLE_LIMIT - 1
  safe : SafeHalt (oldSub.image p) h nSafe s1
  cycBound : (evalWithAnswerFn h (oldSub.run p input)).cycles + cycBoot < CYCLE_LIMIT + 1

private theorem output_cast_eq {s1 s2 : Sizes} (hs : s2 = s1) {l1 l2 : Layout} (hl : l2 = l1)
    (p : Program) (ex : Exit) (st : MachineState) :
    (hs ▸ (if ex = .success then some (readOutput s2 l2 p st) else none)) =
      (if ex = .success then some (readOutput s1 l1 p st) else none) := by
  cases hs; cases hl; rfl

/-- Lift `Submission.run` (`output`, `compressions`, `calls`, `cycles`) across a boot synthesizer. -/
theorem run_lift_of_boot {oldSub newSub : Submission} {p : Program} {h : Hash}
    {input : Input oldSub.sizes p} {heqSz : newSub.sizes = oldSub.sizes}
    (layEq : newSub.layout = oldSub.layout)
    (w : BootWitness oldSub newSub p h input heqSz) :
    let rNew := evalWithAnswerFn h (newSub.run p (heqSz ▸ input))
    let rOld := evalWithAnswerFn h (oldSub.run p input)
    (heqSz ▸ rNew.output) = rOld.output ∧
    rNew.compressions = rOld.compressions ∧
    calls h (newSub.run p (heqSz ▸ input)) = calls h (oldSub.run p input) ∧
    rNew.cycles + 1 = rOld.cycles + w.cycBoot ∧
    rNew.cycles < CYCLE_LIMIT := by
  have hNewFuel : (CYCLE_LIMIT - w.kBoot) + w.kBoot = CYCLE_LIMIT := Nat.sub_add_cancel w.kBoot_le
  have hOldFuel : (CYCLE_LIMIT - 1) + 1 = CYCLE_LIMIT := by decide
  have hNewExec : execute (newSub.image p) CYCLE_LIMIT (initialState newSub p (heqSz ▸ input)) =
      (fun r => r.charge w.cycBoot 0) <$> execute (newSub.image p) (CYCLE_LIMIT - w.kBoot) w.s1 := by
    conv_lhs => rw [← hNewFuel]
    exact w.newBoot.execute (CYCLE_LIMIT - w.kBoot)
  have hOldExec : execute (oldSub.image p) CYCLE_LIMIT (initialState oldSub p input) =
      (fun r => r.charge 1 0) <$> execute (oldSub.image p) (CYCLE_LIMIT - 1) w.s1 := by
    conv_lhs => rw [← hOldFuel]
    exact w.oldWord0.execute (CYCLE_LIMIT - 1)
  have hMidNew := execute_eq_of_safeHalt w.codeEq w.nSafe (CYCLE_LIMIT - w.kBoot) w.s1 w.nSafe_le_new w.safe
  have hMidOld := execute_eq_of_safeHalt (fun _ _ _ => rfl) w.nSafe (CYCLE_LIMIT - 1) w.s1 w.nSafe_le_old w.safe
  have hExecEq : evalWithAnswerFn h (execute (newSub.image p) (CYCLE_LIMIT - w.kBoot) w.s1) =
      evalWithAnswerFn h (execute (oldSub.image p) (CYCLE_LIMIT - 1) w.s1) :=
    hMidNew.1.trans hMidOld.1.symm
  have hCallsEq : calls h (execute (newSub.image p) (CYCLE_LIMIT - w.kBoot) w.s1) =
      calls h (execute (oldSub.image p) (CYCLE_LIMIT - 1) w.s1) :=
    hMidNew.2.trans hMidOld.2.symm
  -- Unfold Submission.run on both sides
  dsimp only
  have hNewRun : evalWithAnswerFn h (newSub.run p (heqSz ▸ input)) =
      let e := (evalWithAnswerFn h (execute (newSub.image p) (CYCLE_LIMIT - w.kBoot) w.s1)).charge w.cycBoot 0
      ⟨if e.exit = .success then some (readOutput newSub.sizes newSub.layout p e.state) else none,
        e.cycles, e.compressions⟩ := by
    simp only [Submission.run, hNewExec, map_eq_bind_pure_comp, evalWithAnswerFn_bind,
      evalWithAnswerFn_pure, Function.comp_apply]
  have hOldRun : evalWithAnswerFn h (oldSub.run p input) =
      let e := (evalWithAnswerFn h (execute (oldSub.image p) (CYCLE_LIMIT - 1) w.s1)).charge 1 0
      ⟨if e.exit = .success then some (readOutput oldSub.sizes oldSub.layout p e.state) else none,
        e.cycles, e.compressions⟩ := by
    simp only [Submission.run, hOldExec, map_eq_bind_pure_comp, evalWithAnswerFn_bind,
      evalWithAnswerFn_pure, Function.comp_apply]
  rw [hNewRun, hOldRun, hExecEq]
  refine ⟨?_, rfl, ?_, ?_, ?_⟩
  · exact output_cast_eq heqSz layEq p _ _
  · simp only [Submission.run, hNewExec, hOldExec, map_eq_bind_pure_comp, calls_bind,
      evalWithAnswerFn_bind, calls_pure, Nat.add_zero]
    exact hCallsEq
  · simp only [Execution.charge]; omega
  · have hb := w.cycBound
    rw [hOldRun] at hb
    simp only [Execution.charge] at hb ⊢
    omega

/-- Lift `Top.ProgOkP` from `oldImgs` to `newImgs` for program `p`. -/
theorem progOkP_lift {layout69 : Layout} {oldImgs newImgs : Program → Riscv.Image} {p : Program}
    (hok : ProgOkP layout69 oldImgs p)
    (hw : ∀ (h : Hash) (input : Input Red.Sizes69 p),
      BootWitness (sub69 layout69 oldImgs) (sub69 layout69 newImgs) p h input rfl) :
    ProgOkP layout69 newImgs p := by
  intro h input
  have hold := hok h input
  have hlift := run_lift_of_boot (oldSub := sub69 layout69 oldImgs) (newSub := sub69 layout69 newImgs)
    (p := p) (h := h) (input := input) (heqSz := rfl) rfl (hw h input)
  rcases hold with ⟨ho, hc, hca, _⟩
  refine ⟨?_, ?_, ?_, hlift.2.2.2.2⟩
  · exact (show (evalWithAnswerFn h ((sub69 layout69 newImgs).run p input)).output =
        (evalWithAnswerFn h ((sub69 layout69 oldImgs).run p input)).output from hlift.1).trans ho
  · exact hlift.2.1.trans hc
  · exact hlift.2.2.1.trans hca

/-- Lift `Admission` when `newImg` only shrinks data (`data.length ≤ oldImg.data.length`,
so `dataBase newImg ≥ dataBase oldImg`) and `newImg.byteSize < MAX_PROGRAM_BYTES`. -/
theorem admission_lift {layout69 : Layout} {oldImgs newImgs : Program → Riscv.Image}
    (hadm : (sub69 layout69 oldImgs).Admission)
    (hsize : ∀ p, (newImgs p).byteSize < MAX_PROGRAM_BYTES)
    (hdata : ∀ p, (newImgs p).data.length ≤ (oldImgs p).data.length) :
    (sub69 layout69 newImgs).Admission := by
  refine ⟨hadm.1, fun p => ⟨hsize p, ?_, (hadm.2 p).2.2⟩⟩
  intro buf hbuf
  have hold := (hadm.2 p).2.1 buf hbuf
  refine ⟨hold.1, Nat.le_trans hold.2 ?_⟩
  change Riscv.dataBase (oldImgs p) ≤ Riscv.dataBase (newImgs p)
  unfold Riscv.dataBase
  have hd := hdata p
  omega

/-- Black-box `Certificate` lift from `#974` (`C = 550,800`, `Verify` unchanged). -/
theorem certificate_lift
    {layout69 : Layout}
    (ideal_secure_j9 : ShrincsGolfCandidate.S2795.Transfer.IdealSecure
      (sizes := Red.Sizes69) Red.idealProgram)
    {oldImgs newImgs : Program → Riscv.Image}
    (hadm_old : (sub69 layout69 oldImgs).Admission)
    (hok_old : ∀ p, ProgOkP layout69 oldImgs p)
    (hver_eq : newImgs .verify = oldImgs .verify)
    (hcyc_old : (sub69 layout69 oldImgs).VerificationCycles 550800)
    (hsize : ∀ p, (newImgs p).byteSize < MAX_PROGRAM_BYTES)
    (hdata : ∀ p, (newImgs p).data.length ≤ (oldImgs p).data.length)
    (hw_kg : ∀ h input, BootWitness (sub69 layout69 oldImgs) (sub69 layout69 newImgs) .keygen h input rfl)
    (hw_sg : ∀ h input, BootWitness (sub69 layout69 oldImgs) (sub69 layout69 newImgs) .sign h input rfl) :
    ShrincsGolf.Certificate (sub69 layout69 newImgs) 550800 := by
  refine SearchP.certificateP ideal_secure_j9
    (admission_lift hadm_old hsize hdata) ?_ ?_ (by decide)
  · intro p
    cases p with
    | keygen => exact progOkP_lift (hok_old .keygen) hw_kg
    | sign => exact progOkP_lift (hok_old .sign) hw_sg
    | verify =>
      intro h input
      have hv := hok_old .verify h input
      simpa only [sub69, Submission.run, initialState, hver_eq] using hv
  · intro h input
    have hc := hcyc_old h input
    simpa only [sub69, Submission.run, initialState, hver_eq] using hc

end ShrincsGolfCandidate.S2769.BootLift
