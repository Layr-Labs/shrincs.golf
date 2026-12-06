import ShrincsGolfCandidate.F139_2846.Machine.SignCompletePartialBgs
import ShrincsGolfCandidate.F139_2846.Machine.SignGlue
import ShrincsGolfCandidate.F139_2846.Machine.SignTopTree

namespace ShrincsGolfCandidate.F139_2846.Machine.SignCompletePartial

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open BgsCode Requests Spec Wire Rv Images Base
open SignGlue (Accepted BgsEntry CachedAt MainFrame digestOf)
open SignBgsRunSelection (selection)

set_option maxRecDepth 18000
set_option maxHeartbeats 1500000

attribute [local irreducible] SignBgsIdeal.bgs SignCompletePartialBgs.collect

theorem topTreeRun : SignGlue.TopTreeRun := by
  intro s seed hargs h0 h1
  -- The specialized XMSS theorem already supplies SignWotsLeaf.run.
  exact (SignTopTree.xmss_tree_spec seed SignStart.stack.toNat s
    (by decide) (by decide) (by decide) hargs h0 h1).1.conseq le_rfl (fun _ _ _ h _ => h.1)

def bgsComp : SignGlue.BgsComputation where
  run seed d := SignCompletePartialBgs.collect d <$>
    SignBgsIdeal.bgs seed (BitVec.ofNat 64 d.pos.val) (selection d) d.uInit
  output h seed d := by
    rw [evalWithAnswerFn_map]
    exact SignCompletePartialBgs.eval_collect h seed d
  cost h seed d := by
    rw [Base.qBlocks_map, Base.hashCalls_map]
    -- Both counts are BGS_SIGN_COMPS (= 655807).
    exact SignBgsIdeal.bgs_cost h seed _ _ _
  bounded seed d := by
    rw [map_eq_bind_pure_comp]
    exact allQueriesBounded_bind (k := pure ∘ SignCompletePartialBgs.collect d)
      (SignBgsIdeal.bgs_bounded seed (BitVec.ofNat 64 d.pos.val) (selection d) d.uInit)
      (fun x => allQueriesBounded_pure (SignCompletePartialBgs.collect d x))

private theorem cached_of_frame {s t : MachineState} {a : Accepted}
    (h : CachedAt s a) (hm : MemEqOutside SignBgsRunMain.frame s t) : CachedAt t a := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨h0, h1, h2⟩ := h.salt
    exact ⟨(hm _ (by decide)).trans h0, (hm _ (by decide)).trans h1, (hm _ (by decide)).trans h2⟩
  · unfold SignGlue.TopQuotAt at *
    rw [hm 0x2f60#64 (by decide), hm 0x2f68#64 (by decide)]
    exact h.quotient
  · intro j
    obtain ⟨h0, h1⟩ := h.path j
    exact ⟨(hm _ (by fin_cases j <;> decide)).trans h0, (hm _ (by fin_cases j <;> decide)).trans h1⟩

private theorem bgs_data {s : MachineState} {sk : SecretKey} {msg : Message} {a : Accepted}
    (h : BgsEntry s sk msg a) : SignBgsRunRows.Data s (skSeedOf sk) (digestOf a) :=
  ⟨h.frame.inputs.secret 0, h.frame.inputs.secret 1, h.frame.inputs.rodata, h.decoded⟩

theorem bgsRunSpec : SignGlue.BgsRunSpec bgsComp := by
  intro s sk msg a hs
  have hra : s.getReg .x1 &&& ~~~1#64 = s.getReg .x1 := by rw [hs.link]; rfl
  -- The hypertree continuation needs the selected slots and root on every branch.
  refine (SignCompletePartialBgs.bgs_sign_spec_all_branches s (skSeedOf sk) (digestOf a)
    hs.pc hs.frame.sp hs.arg hra (bgs_data hs)).conseq (by decide) ?_
  rintro t b c ⟨hpc, hsp, hregs, hm, htime, _, _, hslots, hanswer⟩ _
  have htFrame : MainFrame t sk msg :=
    ⟨hsp.trans hs.frame.sp, (hregs 1).trans hs.frame.answerPointer,
      hs.frame.inputs.of_frame hm (by decide) (by decide) (by decide),
      (hm _ (by decide)).trans hs.frame.savedReturn⟩
  exact ⟨htime, hpc.trans hs.link, htFrame, (hm _ (by decide)).trans hs.decoded.pos,
    cached_of_frame hs.cached hm, (hregs 6).trans hs.authLow, (hregs 8).trans hs.authHigh,
    hslots, hanswer⟩

def phase_specs (hHt : SignGlue.HtRunSpec) : SignGlue.SignPhaseSpecs :=
  SignGlue.SignPhaseSpecs.of_runs topTreeRun bgsComp bgsRunSpec hHt

theorem sign_output (hHt : SignGlue.HtRunSpec) : ∀ (h : Hash) (sk : SecretKey) (msg : Message),
    (evalWithAnswerFn h (submission.run .sign (sk, msg))).output =
      (signStructF h sk msg).map WireCodec.encodeSig :=
  SignGlue.sign_output (phase_specs hHt)

theorem sign_compressions (hHt : SignGlue.HtRunSpec) : ∀ (h : Hash) (sk : SecretKey) (msg : Message),
    (evalWithAnswerFn h (submission.run .sign (sk, msg))).compressions ≤ signCompBoundF h sk msg :=
  SignGlue.sign_compressions (phase_specs hHt)

theorem sign_calls (hHt : SignGlue.HtRunSpec) : ∀ (h : Hash) (sk : SecretKey) (msg : Message),
    signCallsF h sk msg ≤ Spec.hashCalls h (submission.run .sign (sk, msg)) :=
  SignGlue.sign_calls (phase_specs hHt)

theorem sign_cycles (hHt : SignGlue.HtRunSpec) : ∀ (h : Hash) (sk : SecretKey) (msg : Message),
    (evalWithAnswerFn h (submission.run .sign (sk, msg))).cycles < CYCLE_LIMIT :=
  SignGlue.sign_cycles (phase_specs hHt)

theorem sign_bounded (hHt : SignGlue.HtRunSpec) : ∀ (sk : SecretKey) (msg : Message),
    AllQueriesBounded (submission.run .sign (sk, msg)) :=
  SignGlue.sign_bounded (phase_specs hHt)

end ShrincsGolfCandidate.F139_2846.Machine.SignCompletePartial
