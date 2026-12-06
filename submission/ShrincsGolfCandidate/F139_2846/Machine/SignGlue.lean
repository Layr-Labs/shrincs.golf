import ShrincsGolfCandidate.F139_2846.Machine.SignGlueIdeal
import ShrincsGolfCandidate.F139_2846.Machine.SignGlueHtCall
import ShrincsGolfCandidate.F139_2846.Machine.SignGlueExit
import ShrincsGolfCandidate.F139_2846.Machine.SignGluePreludeComputation

namespace ShrincsGolfCandidate.F139_2846.Machine.SignGlue

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Requests Spec Wire Rv Images Base
open SignStart (stack)

set_option maxRecDepth 8000
set_option maxHeartbeats 1500000

structure HtReturned (t : MachineState) (a : Accepted) (b : BgsSig)
    (r : Option SignHtSchedule.Layers) (c : ExecCost) : Prop where
  time : c.cycles < 40_000_000_000
  sp : t.getReg .x2 = stack
  savedReturn : t.getMem 0xfff718#64 = 0x1008#64
  result : match r with
    | none => t.pc = 0x1564#64
    | some layers =>
      let sig := assemble a b layers
      t.pc = 0x1554#64 ∧ WireSlots.At t (sigParts sig) ∧ CtrInBounds sig ∧ RodataAt signImage t

def BgsRunSpec (bgs : BgsComputation) : Prop :=
  ∀ s sk msg a, BgsEntry s sk msg a →
    SimRun signImage s (bgs.run (skSeedOf sk) (digestOf a)) 10_000_000_000
      (fun t b c => BgsReturned t sk msg a b c)

def HtRunSpec : Prop :=
  ∀ s sk msg a b, HtEntry s sk msg a b →
    SimRun signImage s (ht (skSeedOf sk) a b.2) 40_000_000_000
      (fun t r c => HtReturned t a b.1 r c)

/-- The oracle computations and machine runs of the three query-bearing phases.
The hypertree run uses the cached top authentication path and the BGS root
returned by the preceding phases. -/
structure SignPhaseSpecs where
  prelude : PreludeComputation
  bgs : BgsComputation
  prelude_run : ∀ sk msg,
    SimRun signImage (initialState submission .sign (sk, msg)) (prelude.run sk msg)
      8_000_000_000 (fun t r c => PreludeReturned t sk msg r c)
  bgs_run : BgsRunSpec bgs
  ht_run : HtRunSpec

/-- Assemble the phase specifications using the prelude variant that
carries the HASH answer pointer into the caller's frame invariant. -/
def SignPhaseSpecs.of_runs (hTree : TopTreeRun) (bgs : BgsComputation)
    (hBgs : BgsRunSpec bgs) (hHt : HtRunSpec) : SignPhaseSpecs :=
  ⟨preludeComputation, bgs, prelude_with_pointer hTree, hBgs, hHt⟩

private abbrev tailBound : Nat := 100_000_020
private abbrev htBound : Nat := 6 + 40_000_000_000 + tailBound
private abbrev hitBound : Nat := 12169 + 10_000_000_000 + htBound
private abbrev runBound : Nat := 8_000_000_000 + hitBound

private def MainReturned (t : MachineState) (r : Option Sig) (c : ExecCost) (limit : Nat) : Prop :=
  t.pc = 0x1008#64 ∧ t.getReg .x10 = (if r.isSome then 0#64 else 1#64) ∧
  (∀ a, r = some a → readOutput submission.sizes submission.layout .sign t = WireCodec.encodeSig a) ∧
  c.cycles < limit

private theorem finish_ht (s : MachineState) (a : Accepted) (b : BgsSig)
    (r : Option SignHtSchedule.Layers) (c : ExecCost) (h : HtReturned s a b r c) :
    SimRun signImage s (pure (r.map (assemble a b))) tailBound
      (fun t out cost => MainReturned t out cost tailBound) := by
  cases r with
  | none =>
    refine (reject_ht s h.result h.sp h.savedReturn).conseq le_rfl ?_
    rintro t out cost ⟨hp, hcode, rfl, htime⟩ _
    exact ⟨hp, hcode, (fun _ hh => by cases hh), htime⟩
  | some layers =>
    obtain ⟨hp, hslots, hctr, hdata⟩ := h.result
    refine (pack_and_return s (assemble a b layers) hp h.sp h.savedReturn
      hslots hdata hctr).conseq le_rfl ?_
    rintro t out cost ⟨hp, hcode, rfl, hout, htime⟩ _
    refine ⟨hp, hcode, ?_, htime⟩
    intro sig hs
    cases hs
    exact hout

private theorem run_ht (hP : SignPhaseSpecs) (s : MachineState) (sk : SecretKey) (msg : Message)
    (a : Accepted) (b : BgsSig × BitVec 256) (c : ExecCost) (hb : BgsReturned s sk msg a b c) :
    SimRun signImage s (afterBgs (skSeedOf sk) a b) htBound
      (fun t r cost => MainReturned t r cost htBound) := by
  obtain ⟨hs, he⟩ := enter_ht s sk msg a b c hb
  rw [afterBgs, map_eq_bind_pure_comp]
  refine (SimRun.steps_then hs ((hP.ht_run _ sk msg a b he).bind_accumulate
    (m₂ := tailBound) (P := fun t r cost => MainReturned t r cost (40_000_000_000 + tailBound))
      ?_)).conseq (by decide) ?_
  · intro t r cost h _
    refine (finish_ht t a b.1 r cost h).conseq le_rfl ?_
    rintro u out d ⟨hp, hc, ho, hd⟩ _
    have ht := h.time
    exact ⟨hp, hc, ho, by simp only [ExecCost.add]; omega⟩
  · rintro t r cost ⟨d, ⟨hp, hc, ho, hd⟩, _, rfl⟩ _
    exact ⟨hp, hc, ho, by simp only [ExecCost.add, htBound]; omega⟩

private theorem run_after_prelude (hP : SignPhaseSpecs) (s : MachineState)
    (sk : SecretKey) (msg : Message) (r : Option Accepted) (c : ExecCost)
    (hs : PreludeReturned s sk msg r c) :
    SimRun signImage s (afterPrelude hP.bgs (skSeedOf sk) r) hitBound
      (fun t out cost => MainReturned t out cost hitBound) := by
  cases r with
  | none =>
    obtain ⟨hp, hc⟩ := hs.result
    refine (SimRun.of_steps_val (none : Option Sig) (Steps.refl s)).conseq (Nat.zero_le _) ?_
    rintro t out cost ⟨rfl, rfl, rfl⟩ _
    exact ⟨hp, hc, (fun _ h => by cases h), by decide⟩
  | some a =>
    obtain ⟨hf, hh⟩ := hs.result
    obtain ⟨u, n, d, hsu, hd, hp, hframe, h19, hdec, hsalt, hcache⟩ := decode s sk msg a hf hh
    obtain ⟨v, huv, hentry⟩ := prepare_bgs u sk msg a hp hframe h19 hdec hsalt hcache
    have hsteps := steps_le_cycles hsu
    change SimRun signImage s (hP.bgs.run (skSeedOf sk) (digestOf a) >>= afterBgs (skSeedOf sk) a)
      hitBound _
    refine (SimRun.steps_then (hsu.trans huv) ((hP.bgs_run v sk msg a hentry).bind_accumulate
      (m₂ := htBound) (P := fun t out cost => MainReturned t out cost (10_000_000_000 + htBound))
      ?_)).conseq (by simp only [hitBound]; omega) ?_
    · intro t b cost hb _
      refine (run_ht hP t sk msg a b cost hb).conseq le_rfl ?_
      rintro u out d ⟨hp, hc, ho, hd⟩ _
      have ht := hb.time
      exact ⟨hp, hc, ho, by simp only [ExecCost.add]; omega⟩
    · rintro t out cost ⟨d', ⟨hp, hc, ho, hd'⟩, _, rfl⟩ _
      exact ⟨hp, hc, ho, by simp only [ExecCost.add, hitBound]; omega⟩

private theorem run_main (hP : SignPhaseSpecs) (sk : SecretKey) (msg : Message) :
    SimRun signImage (initialState submission .sign (sk, msg)) (ideal hP.prelude hP.bgs sk msg)
      runBound SignProof.Returned := by
  unfold ideal
  refine (hP.prelude_run sk msg).bind_accumulate (m₂ := hitBound) ?_
  intro s r c hp _
  refine (run_after_prelude hP s sk msg r c hp).conseq le_rfl ?_
  rintro t out cost ⟨ht, hc, ho, hd⟩ _
  have htime := hp.time
  have hlimit : runBound + 2 ≤ CYCLE_LIMIT := by decide
  exact ⟨ht, hc, ho, by simp only [ExecCost.add, runBound] at *; omega⟩

def refinement (hP : SignPhaseSpecs) (sk : SecretKey) (msg : Message) :
    SignProof.Refinement sk msg :=
  ⟨ideal hP.prelude hP.bgs sk msg,
    SignProof.execute_of_return sk msg _ runBound (by decide) (run_main hP sk msg),
    fun h => ideal_output hP.prelude hP.bgs h sk msg,
    fun h => (ideal_cost hP.prelude hP.bgs h sk msg).1,
    fun h => (ideal_cost hP.prelude hP.bgs h sk msg).2,
    ideal_bounded hP.prelude hP.bgs sk msg⟩

theorem sign_output (hP : SignPhaseSpecs) (h : Hash) (sk : SecretKey) (msg : Message) :
    (evalWithAnswerFn h (submission.run .sign (sk, msg))).output =
      (signStructF h sk msg).map WireCodec.encodeSig :=
  SignProof.output_of_refinement h sk msg (refinement hP sk msg)

theorem sign_compressions (hP : SignPhaseSpecs) (h : Hash) (sk : SecretKey) (msg : Message) :
    (evalWithAnswerFn h (submission.run .sign (sk, msg))).compressions ≤ signCompBoundF h sk msg :=
  SignProof.compressions_of_refinement h sk msg (refinement hP sk msg)

theorem sign_calls (hP : SignPhaseSpecs) (h : Hash) (sk : SecretKey) (msg : Message) :
    signCallsF h sk msg ≤ Spec.hashCalls h (submission.run .sign (sk, msg)) :=
  SignProof.calls_of_refinement h sk msg (refinement hP sk msg)

theorem sign_cycles (hP : SignPhaseSpecs) (h : Hash) (sk : SecretKey) (msg : Message) :
    (evalWithAnswerFn h (submission.run .sign (sk, msg))).cycles < CYCLE_LIMIT :=
  SignProof.cycles_of_refinement h sk msg (refinement hP sk msg)

theorem sign_bounded (hP : SignPhaseSpecs) (sk : SecretKey) (msg : Message) :
    AllQueriesBounded (submission.run .sign (sk, msg)) :=
  SignProof.bounded_of_refinement sk msg (refinement hP sk msg)

end ShrincsGolfCandidate.F139_2846.Machine.SignGlue
