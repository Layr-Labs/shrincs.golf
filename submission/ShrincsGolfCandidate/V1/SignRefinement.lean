import ShrincsGolfCandidate.V1.SignHtRefinement
import ShrincsGolfCandidate.V1.SignForsRefinement

namespace ShrincsGolfCandidate.V1.SignRefinement
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp Rv SignCommon

private abbrev queryLengthOK (w : Word) : Prop :=
  w = 0 ∨ w = 64 ∨ w = 192 ∨ w = 384

private def preservesQueryLength : Micro → Bool
  | .alu rd .add (.reg .x0) (.imm w) => rd != .x11 || decide (queryLengthOK w)
  | .alu rd .. | .load _ rd .. | .jal rd .. | .jalr rd .. => rd != .x11
  | .store .. | .branch .. => true

private def checkedInstruction (word : BitVec 32) : Bool :=
  match decodeInstruction word with
  | some i => isEcall i || (classify i).any preservesQueryLength
  | none => false

private theorem allInstructionsChecked :
    Images.signImage.code.all checkedInstruction = true := by decide +kernel

private theorem checked_of_fetch {s : MachineState} {i : Instruction}
    (hf : fetch Images.signImage s = some i) :
    i = .base .ECALL ∨ ∃ m, classify i = some m ∧ preservesQueryLength m = true := by
  unfold fetch at hf
  split at hf
  · split at hf
    · rename_i w hw
      have h := List.all_eq_true.mp allInstructionsChecked w (List.mem_of_getElem? hw)
      unfold checkedInstruction at h
      rw [hf] at h
      have hc : isEcall i = true ∨ (classify i).any preservesQueryLength = true := by
        cases hh : isEcall i <;> simp_all
      rcases hc with he | hm
      · exact Or.inl (isEcall_eq he)
      · exact Or.inr (by simpa [Option.any_eq_true] using hm)
    · contradiction
  · contradiction

private theorem setReg_preserves_queryLength (s : MachineState) (r : Reg) (v : Word)
    (h : queryLengthOK (s.getReg .x11)) (hr : r ≠ .x11) :
    queryLengthOK ((s.setReg r v).getReg .x11) := by
  cases r <;> first | exact h | exact False.elim (hr rfl)

private theorem micro_preserves_queryLength {s t : MachineState} {m : Micro}
    (hm : preservesQueryLength m = true) (hs : m.exec s = some t)
    (h : queryLengthOK (s.getReg .x11)) : queryLengthOK (t.getReg .x11) := by
  cases m with
  | alu rd op a b =>
    simp only [Micro.exec, Option.some.injEq] at hs
    subst t
    by_cases hr : rd = .x11
    · subst rd
      cases op <;> cases a <;> cases b <;> simp [preservesQueryLength] at hm
      rename_i r w
      cases r <;> simp at hm
      simpa [queryLengthOK, Src.eval, BinOp.eval, MachineState.getReg, MachineState.setReg, MachineState.setPC] using hm
    · exact setReg_preserves_queryLength s rd _ h hr
  | load k rd rs off =>
    simp [preservesQueryLength] at hm
    simp only [Micro.exec] at hs
    split at hs
    · simp only [Option.some.injEq] at hs
      subst t
      exact setReg_preserves_queryLength s rd _ h hm
    · contradiction
  | store k r₁ r₂ off =>
    simp only [Micro.exec] at hs
    split at hs
    · simp only [Option.some.injEq] at hs
      subst t
      cases k <;> exact h
    · contradiction
  | branch op r₁ r₂ off =>
    simp only [Micro.exec, Option.some.injEq] at hs
    subst t
    exact h
  | jal rd off =>
    simp [preservesQueryLength] at hm
    simp only [Micro.exec, Option.some.injEq] at hs
    subst t
    exact setReg_preserves_queryLength s rd _ h hm
  | jalr rd rs off =>
    simp [preservesQueryLength] at hm
    simp only [Micro.exec, Option.some.injEq] at hs
    subst t
    exact setReg_preserves_queryLength s rd _ h hm

private theorem bounded_execute (fuel : Nat) (s : MachineState)
    (h : queryLengthOK (s.getReg .x11)) :
    Spec.AllQueriesBounded (execute Images.signImage fuel s) := by
  induction fuel generalizing s with
  | zero => exact Spec.allQueriesBounded_pure _
  | succ fuel ih =>
    cases hf : fetch Images.signImage s with
    | none => simp only [execute, hf]; exact Spec.allQueriesBounded_pure _
    | some i =>
      rcases checked_of_fetch hf with he | ⟨m, hm, hc⟩
      · subst i
        by_cases hr : s.getReg .x5 = 0#64
        · by_cases hv : hashArgumentsValid s = true
          · rw [Rv.execute_hash fuel hf hr hv]
            change Spec.AllQueriesBounded (Spec.queryH (hashInput s) >>= _)
            apply Spec.allQueriesBounded_bind
            · change (hashInput s).1 < 6 ∧ ∀ y : BitVec 256, True
              refine ⟨?_, fun _ => trivial⟩
              rcases h with h | h | h | h <;> simp [hashInput, h]
            · intro answer
              rw [map_eq_bind_pure_comp]
              exact Spec.allQueriesBounded_bind (ih _ h) (fun _ => Spec.allQueriesBounded_pure _)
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
          exact Spec.allQueriesBounded_bind (ih t (micro_preserves_queryLength hc hs h))
            (fun _ => Spec.allQueriesBounded_pure _)

theorem sign_queries_bounded (input : Input Images.submission.sizes .sign) :
    Spec.AllQueriesBounded (Images.submission.run .sign input) := by
  rcases input with ⟨sk, msg⟩
  apply Spec.allQueriesBounded_bind
  · apply bounded_execute
    left
    have hreg (s : MachineState) (w : Word) : (s.setReg .x2 w).getReg .x11 = s.getReg .x11 := rfl
    simp only [initialState, Images.submission, inputBuffers, List.foldl_cons, List.foldl_nil,
      hreg, MachineState.getReg_writeBytesAsWords]
    rfl
  · intro _
    exact Spec.allQueriesBounded_pure _

/-- Execute a certified prefix and HALT within the submission's instruction fuel. -/
theorem finishExecution {h : Hash} {s t : MachineState} {c : Cost}
    (hs : Segment h s t c) (hfuel : c.steps + 3 ≤ CYCLE_LIMIT)
    (ht : t.pc = 0x173c ∨ t.pc = 0x1410) :
    let p := execute Images.signImage CYCLE_LIMIT s
    let result := evalWithAnswerFn h p
    result.cycles = c.cycles + 3 ∧ result.compressions = c.blocks ∧
      Spec.hashCalls h p = c.calls ∧
      result.exit = (if t.pc = 0x173c then .success else .failure) := by
  dsimp only
  let fuel := CYCLE_LIMIT - (c.steps + 3)
  have he : CYCLE_LIMIT = (fuel + 3) + c.steps := by dsimp [fuel]; omega
  have heval := hs.eval (fuel + 3)
  have hcalls := hs.calls (fuel + 3)
  rw [← he] at heval hcalls
  rcases ht with hp | hp
  · rw [SignHtRefinement.signHalt_exec hp fuel] at heval hcalls
    simp [heval, hcalls, hp, Execution.charge, Spec.hashCalls_pure]
  · rw [SignHtRefinement.grindFail_exec hp fuel] at heval hcalls
    simp [heval, hcalls, hp, Execution.charge, Spec.hashCalls_pure]

open Requests SignForsRefinement SignHtRefinement

private def signRand0 (h : Hash) (sk : SecretKey) (msg : Message) : Node :=
  loNode (h (reqPrfMsg (Spec.skPrf sk) msg))

private def signatureF (h : Hash) (sk : SecretKey) (r : Node) (dig : BitVec 256) : Spec.Sig :=
  ⟨r, forsSigF h sk dig, htLayerSig h sk (Spec.parseDigest dig).1⟩

private theorem signature_spec (h : Hash) (sk : SecretKey) (msg : Message)
    (ctr : Nat) (r : Node) (dig : BitVec 256)
    (hgrind : Spec.grindHMsgF h (signRand0 h sk msg) msg = some (ctr, r, dig)) :
    (if (htPlan h sk (Spec.parseDigest dig).1 0 5).2 then some (signatureF h sk r dig) else none) =
      Spec.v1SignStructF h sk msg := by
  let tree := (Spec.parseDigest dig).1
  let sig : Option Spec.Sig := do
    let a ← htGrind h sk tree 0
    let b ← htGrind h sk tree 1
    let c ← htGrind h sk tree 2
    let d ← htGrind h sk tree 3
    let e ← htGrind h sk tree 4
    pure (Spec.Sig.mk r (forsSigF h sk dig)
      (fun l => layerSigF h sk tree l (![a, b, c, d, e] l)))
  have eq : sig = Spec.v1SignStructF h sk msg := by
    dsimp only [sig]
    unfold Spec.v1SignStructF
    change _ = (Spec.grindHMsgF h (signRand0 h sk msg) msg >>= _)
    rw [hgrind]
    simp only [Option.bind_some, htGrind_eq]
    rfl
  rw [← eq]
  dsimp only [sig]
  change (if (htPlan h sk tree 0 5).2 then some (signatureF h sk r dig) else none) = _
  cases ha : htGrind h sk tree 0 with
  | none => simp only [htPlan, ha]; rfl
  | some a =>
    cases hb : htGrind h sk tree 1 with
    | none => simp only [htPlan, ha, hb]; rfl
    | some b =>
      cases hc : htGrind h sk tree 2 with
      | none => simp only [htPlan, ha, hb, hc]; rfl
      | some c =>
        cases hd : htGrind h sk tree 3 with
        | none => simp only [htPlan, ha, hb, hc, hd]; rfl
        | some d =>
          cases he : htGrind h sk tree 4 with
          | none => simp only [htPlan, ha, hb, hc, hd, he]; rfl
          | some e =>
            simp only [htPlan, ha, hb, hc, hd, he]
            change some (signatureF h sk r dig) =
              some ⟨r, forsSigF h sk dig,
                fun l => layerSigF h sk tree l (![a, b, c, d, e] l)⟩
            apply congrArg some
            apply congrArg (fun layers => Spec.Sig.mk r (forsSigF h sk dig) layers)
            change htLayerSig h sk tree = _
            funext i
            fin_cases i <;> first
              | (unfold htLayerSig; rw [ha]; rfl)
              | (unfold htLayerSig; rw [hb]; rfl)
              | (unfold htLayerSig; rw [hc]; rfl)
              | (unfold htLayerSig; rw [hd]; rfl)
              | (unfold htLayerSig; rw [he]; rfl)

private def layerCallsF (h : Hash) (sk : SecretKey) (tree : Word) : Nat → Nat → Nat
  | _, 0 => 0
  | l, rem+1 =>
    match htGrind h sk tree l with
    | none => 65536
    | some _ => htGrindCount h sk tree l + 342783 + layerCallsF h sk tree (l+1) rem

private theorem plan_calls (h : Hash) (sk : SecretKey) (tree : Word) (l rem : Nat) :
    (htPlan h sk tree l rem).1.calls = layerCallsF h sk tree l rem := by
  induction rem generalizing l with
  | zero => rfl
  | succ rem ih =>
    rw [htPlan, layerCallsF]
    cases hg : htGrind h sk tree l
    · simp only [htGrindCount, hg, grindCount]
    · simp only [Cost.add, ih]

section
attribute [local irreducible] Spec.grindCtrF Spec.grindStepsF

private theorem call_spec (h : Hash) (sk : SecretKey) (msg : Message)
    (ctr : Nat) (r : Node) (dig : BitVec 256)
    (hgrind : Spec.grindHMsgF h (signRand0 h sk msg) msg = some (ctr, r, dig)) :
    1310714 + Spec.hmsgGrindStepsF h (signRand0 h sk msg) msg +
      (htPlan h sk (Spec.parseDigest dig).1 0 5).1.calls = Spec.signCallsF h sk msg := by
  rw [plan_calls]
  unfold Spec.signCallsF
  change 1310714 + Spec.hmsgGrindStepsF h (signRand0 h sk msg) msg + _ =
    match Spec.grindHMsgF h (signRand0 h sk msg) msg with
    | none => _
    | some _ => _
  rw [hgrind]
  simp only [layerCallsF, htGrind_eq, htGrindCount_eq, Nat.add_zero, Nat.reduceAdd]
  all_goals rfl

end

private theorem blocks_spec (h : Hash) (sk : SecretKey) (msg : Message)
    (ctr : Nat) (r : Node) (dig : BitVec 256)
    (hgrind : Spec.grindHMsgF h (signRand0 h sk msg) msg = some (ctr, r, dig)) :
    1310716 + Spec.hmsgGrindStepsF h (signRand0 h sk msg) msg +
      (htPlan h sk (Spec.parseDigest dig).1 0 5).1.blocks ≤ Spec.signCompBoundF h sk msg := by
  let tree := (Spec.parseDigest dig).1
  let hsteps := Spec.hmsgGrindStepsF h (signRand0 h sk msg) msg
  obtain ⟨_, _, hb⟩ := htPlan_bound h sk tree 0 5
  unfold Spec.signCompBoundF
  change 1310716 + hsteps + (htPlan h sk tree 0 5).1.blocks ≤
    match Spec.grindHMsgF h (signRand0 h sk msg) msg with
    | none => _
    | some _ => _
  rw [hgrind]
  change 1310716 + hsteps + (htPlan h sk tree 0 5).1.blocks ≤
    3031031 + hsteps + ∑ l : Fin 5, Spec.grindStepsF h l.val (htLeaf tree l.val) (htLayerTree tree l.val) (htChild h sk tree l.val)
  simp only [← htGrindCount_eq, Fin.sum_univ_eq_sum_range]
  have hh := Nat.add_le_add_left hb (1310716 + hsteps)
  omega

set_option maxRecDepth 4096 in
private theorem fullyWritten (h : Hash) (sk : SecretKey) (r : Node) (dig : BitVec 256) (s : MachineState)
    (rand : MemNode s 128 r)
    (forsLeaf : ∀ i : Fin 8, MemNode s (144+272*i.val) ((signatureF h sk r dig).fors i).skLeaf)
    (forsAuth : ∀ (i : Fin 8) (j : Fin 16), MemNode s (144+272*i.val+16+16*j.val) (((signatureF h sk r dig).fors i).auth j))
    (ht : HtSaved h sk (Spec.parseDigest dig).1 5 s) :
    readBuffer s 128 4602 = Spec.encodeSig (signatureF h sk r dig) := by
  let sig := signatureF h sk r dig
  have hn (i : Fin 287) : MemNode s (128+16*i.val) (Spec.sigNode sig i) := by
    unfold Spec.sigNode
    split
    · rename_i hz
      have hh : 128+16*i.val = 128 := by omega
      rw [hh]
      exact rand
    · rename_i hz
      split
      · rename_i hf
        dsimp only
        let k : Fin 8 := ⟨(i.val-1)/17, by omega⟩
        by_cases h : (i.val-1)%17 = 0
        · rw [if_pos h]
          have he : 128+16*i.val = 144+272*k.val := by dsimp [k]; omega
          rw [he]
          exact forsLeaf k
        · rw [if_neg h]
          let j : Fin 16 := ⟨(i.val-1)%17-1, by omega⟩
          have he : 128+16*i.val = 144+272*k.val+16+16*j.val := by dsimp [k,j]; omega
          rw [he]
          exact forsAuth k j
      · rename_i hf
        dsimp only
        have hi := i.isLt
        let k : Fin 5 := ⟨(i.val-137)/30, by omega⟩
        split
        · rename_i hw
          let j : Fin 22 := ⟨(i.val-137)%30, hw⟩
          have he : 128+16*i.val = 2320+480*k.val+16*j.val := by dsimp [k,j]; omega
          rw [he]
          exact ht.wots k k.isLt j
        · rename_i hw
          let j : Fin 8 := ⟨(i.val-137)%30-22, by omega⟩
          have he : 128+16*i.val = 2320+480*k.val+352+16*j.val := by dsimp [k,j]; omega
          rw [he]
          exact ht.auth k k.isLt j
  apply readSignature s sig
  · intro j
    let i : Fin 287 := ⟨j.val/2, by have := j.isLt; omega⟩
    unfold Spec.sigWord
    split
    · rename_i hodd
      have he : 128+8*j.val = 128+16*i.val+8 := by dsimp [i]; omega
      rw [he]
      exact (hn i).2
    · rename_i heven
      have he : 128+8*j.val = 128+16*i.val := by dsimp [i]; omega
      rw [he]
      exact (hn i).1
  · intro i
    exact ht.ctr i i.isLt

private def signMachine (sk : SecretKey) (msg : Message) : OracleComp HashSpec Execution :=
  execute Images.signImage CYCLE_LIMIT (initialState Images.submission .sign (sk, msg))

private def signResult (e : Execution) : RunResult (Bytes 4602) :=
  ⟨if e.exit = .success then some (readBuffer e.state 128 4602) else none, e.cycles, e.compressions⟩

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

private theorem signComplete (h : Hash) (sk : SecretKey) (msg : Message) :
    let program := Images.submission.run .sign (sk, msg)
    let result := evalWithAnswerFn h program
    result.output = (Spec.v1SignStructF h sk msg).map Spec.encodeSig ∧
      result.compressions ≤ Spec.signCompBoundF h sk msg ∧
      Spec.signCallsF h sk msg ≤ Spec.hashCalls h program ∧ result.cycles < CYCLE_LIMIT := by
  dsimp only
  let s := initialState Images.submission .sign (sk, msg)
  let r0 := signRand0 h sk msg
  cases hgrind : Spec.grindHMsgF h r0 msg with
  | none =>
    obtain ⟨t, ce, hentry, hce, hpc⟩ := signEntry_none h sk msg hgrind
    have hlimit : ce.steps + 3 ≤ CYCLE_LIMIT := by
      obtain ⟨hs, _, _, _⟩ := hce
      unfold CYCLE_LIMIT Spec.HMSG_GRIND_MAX at *
      omega
    let fuel := CYCLE_LIMIT - (ce.steps + 3)
    have hEq : CYCLE_LIMIT = (fuel + 3) + ce.steps := by dsimp [fuel]; omega
    have heval := hentry.eval (fuel + 3)
    have hcall := hentry.calls (fuel + 3)
    rw [← hEq] at heval hcall
    let p := signMachine sk msg
    change evalWithAnswerFn h p = _ at heval
    change Spec.hashCalls h p = _ at hcall
    rw [hmsgFail_exec hpc fuel] at heval hcall
    simp only [evalWithAnswerFn_pure, Spec.hashCalls_pure, Execution.charge, Nat.add_zero] at heval hcall
    rw [signRun_eval, signRun_calls, heval, hcall]
    obtain ⟨_, hcyc, hblk, hcl⟩ := hce
    have hstruct : Spec.v1SignStructF h sk msg = none := by
      unfold Spec.v1SignStructF
      change (Spec.grindHMsgF h r0 msg >>= _) = none
      rw [hgrind]; rfl
    have hcomp : Spec.signCompBoundF h sk msg = 1 + Spec.HMSG_GRIND_MAX := by
      unfold Spec.signCompBoundF
      change (match Spec.grindHMsgF h r0 msg with | none => _ | some _ => _) = _
      rw [hgrind]
    have hcalls : Spec.signCallsF h sk msg = 1 + Spec.HMSG_GRIND_MAX := by
      unfold Spec.signCallsF
      change (match Spec.grindHMsgF h r0 msg with | none => _ | some _ => _) = _
      rw [hgrind]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hstruct]; rfl
    · change ce.blocks ≤ _; rw [hblk, hcomp]
    · rw [hcl, hcalls]
    · change ce.cycles + 3 < CYCLE_LIMIT
      unfold CYCLE_LIMIT Spec.HMSG_GRIND_MAX at *
      omega
  | some val =>
    rcases val with ⟨ctr, r, d⟩
    let tree := (Spec.parseDigest d).1
    let plan := htPlan h sk tree 0 5
    let hsteps := Spec.hmsgGrindStepsF h r0 msg
    obtain ⟨entry_s, ce, entry, hce, hentry, hR, hseed, hd⟩ := signEntry_some h sk msg hgrind
    obtain ⟨f, cf, hf, hcf, he⟩ := forsExecution h sk _ d r hentry hseed hd hR
    have hready : HtReady h sk tree 0 f :=
      htReady_init h sk tree f he.pc he.x5 he.x8 he.x9 he.x18 he.x19 he.x20 he.x25 he.seed he.child
    obtain ⟨t, ch, hh, hch, hend, hframe⟩ := hypertreeExecution h sk tree f hready
    change ch.Fits plan.1.steps plan.1.cycles plan.1.blocks plan.1.calls at hch
    let c := (ce.add cf).add ch
    have seg : Segment h s t c := (entry.trans hf).trans hh
    have hbound := htPlan_bound h sk tree 0 5
    change plan.1.steps ≤ 15000000*5 ∧ plan.1.cycles ≤ 71000000*5 ∧ _ at hbound
    have hsteps_le : hsteps ≤ Spec.HMSG_GRIND_MAX := Spec.hmsgGrindStepsF_le h r0 msg
    have hcost : c.Fits (45 + 7 * Spec.HMSG_GRIND_MAX + 32000126 + 15000000*5)
        (303 + 136 * Spec.HMSG_GRIND_MAX + 208000515 + 71000000*5)
        (1310716 + hsteps + plan.1.blocks) (1310714 + hsteps + plan.1.calls) := by
      obtain ⟨he₁, he₂, he₃, he₄⟩ := hce
      obtain ⟨hc₁, hc₂, hc₃, hc₄⟩ := hcf
      obtain ⟨hh₁, hh₂, hh₃, hh₄⟩ := hch
      obtain ⟨hb₁, hb₂, hb₃⟩ := hbound
      exact ⟨by dsimp only [c, Cost.add]; omega, by dsimp only [c, Cost.add]; omega,
        by dsimp only [c, Cost.add]; omega, by dsimp only [c, Cost.add]; omega⟩
    have hsteps_fit := hcost.1
    have hcycles := hcost.2.1
    have hblocks := hcost.2.2.1
    have hcalls := hcost.2.2.2
    have hlimit : c.steps+3 ≤ CYCLE_LIMIT := by unfold CYCLE_LIMIT Spec.HMSG_GRIND_MAX at *; omega
    let fuel := CYCLE_LIMIT - (c.steps+3)
    have hEq : CYCLE_LIMIT = (fuel+3)+c.steps := by dsimp [fuel]; omega
    have heval := seg.eval (fuel+3)
    have hcall := seg.calls (fuel+3)
    rw [← hEq] at heval hcall
    let p := signMachine sk msg
    change evalWithAnswerFn h p = _ at heval
    change Spec.hashCalls h p = _ at hcall
    have hspec := signature_spec h sk msg ctr r d hgrind
    change (if plan.2 then _ else _) = _ at hspec
    change (if plan.2 then _ else _) at hend
    have hmcomp : c.blocks ≤ Spec.signCompBoundF h sk msg := by
      rw [hblocks]; exact blocks_spec h sk msg ctr r d hgrind
    have hmcalls : Spec.signCallsF h sk msg ≤ c.calls := by
      rw [hcalls, call_spec h sk msg ctr r d hgrind]
    have hmcyc : c.cycles + 3 < CYCLE_LIMIT := by unfold CYCLE_LIMIT Spec.HMSG_GRIND_MAX at *; omega
    rw [signRun_eval, signRun_calls]
    cases hplan : plan.2
    · simp only [hplan, Bool.false_eq_true, if_false] at hspec hend
      rw [grindFail_exec hend fuel] at heval hcall
      simp only [evalWithAnswerFn_pure, Spec.hashCalls_pure, Execution.charge, Nat.add_zero] at heval hcall
      change (signResult (evalWithAnswerFn h p)).output = _ ∧
        (signResult (evalWithAnswerFn h p)).compressions ≤ _ ∧ Spec.signCallsF h sk msg ≤ Spec.hashCalls h p ∧
        (signResult (evalWithAnswerFn h p)).cycles < _
      rw [heval, hcall, ← hspec]
      exact ⟨rfl, hmcomp, hmcalls, hmcyc⟩
    · simp only [hplan, if_true] at hspec hend
      obtain ⟨hp, ht⟩ := hend
      rw [signHalt_exec hp fuel] at heval hcall
      simp only [evalWithAnswerFn_pure, Spec.hashCalls_pure, Execution.charge, Nat.add_zero] at heval hcall
      have hmR : MemNode t 128 r := htFrame_fors hframe (by decide) he.rand
      have hmF (i : Fin 8) : MemNode f (144+272*i.val) ((signatureF h sk r d).fors i).skLeaf := he.leaf i
      have hmA (i : Fin 8) (j : Fin 16) :
          MemNode f (144+272*i.val+16+16*j.val) (((signatureF h sk r d).fors i).auth j) := he.auth i j
      have hsig := fullyWritten h sk r d t hmR
        (fun i => htFrame_fors hframe (by have := i.isLt; omega) (hmF i))
        (fun i j => htFrame_fors hframe (by have := i.isLt; have := j.isLt; omega) (hmA i j)) ht
      change (signResult (evalWithAnswerFn h p)).output = _ ∧
        (signResult (evalWithAnswerFn h p)).compressions ≤ _ ∧ Spec.signCallsF h sk msg ≤ Spec.hashCalls h p ∧
        (signResult (evalWithAnswerFn h p)).cycles < _
      rw [heval, hcall, ← hspec]
      refine ⟨?_, hmcomp, hmcalls, hmcyc⟩
      change some (readBuffer t 128 4602) = some (Spec.encodeSig (signatureF h sk r d))
      rw [hsig]

theorem sign_output (h : Hash) (sk : SecretKey) (msg : Message) :
    (evalWithAnswerFn h (Images.submission.run .sign (sk, msg))).output =
      (Spec.v1SignStructF h sk msg).map Spec.encodeSig :=
  (signComplete h sk msg).1

theorem sign_compressions (h : Hash) (sk : SecretKey) (msg : Message) :
    (evalWithAnswerFn h (Images.submission.run .sign (sk, msg))).compressions ≤
      Spec.signCompBoundF h sk msg :=
  (signComplete h sk msg).2.1

theorem sign_calls (h : Hash) (sk : SecretKey) (msg : Message) :
    Spec.signCallsF h sk msg ≤ Spec.hashCalls h (Images.submission.run .sign (sk, msg)) :=
  (signComplete h sk msg).2.2.1

theorem sign_cycles (h : Hash) (input : Input Images.submission.sizes .sign) :
    (evalWithAnswerFn h (Images.submission.run .sign input)).cycles < CYCLE_LIMIT := by
  obtain ⟨sk, msg⟩ := input
  exact (signComplete h sk msg).2.2.2

end ShrincsGolfCandidate.V1.SignRefinement
