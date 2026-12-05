import ShrincsGolfCandidate.V3.SignFtsRefinement
import ShrincsGolfCandidate.V3.SignBgsSignature
import ShrincsGolfCandidate.V3.R2aSigEncode

/-!
# The R2a signer: spec bridges, the pack interface, and the end of a run

* Bridges between the FTS prefix (`SignFtsRefinement`, stated with V3 helper constants) and
  `R2a.Spec` (`findFtsCtrF`, `findCtrSteps`, `hashCalls`).
* `PackSlots st σ`: the signer's slot memory at the pack entry holds the slot encodings of `σ`
  (the size lane's `R2aSigEncode.sigNode` layout, the chain-top masks and the counters).
* `finishPacked`: from a certified prefix ending at `0x1cc0` with the size lane's `SlotsHold`
  (`R2aSigEncode.pack_encode`), the run outputs
  `encodeSig σ` with the prefix's exact compressions and calls.
* `sign_refines_of_fts_failure`: the FTS grind exhausts its counters.
-/

set_option maxRecDepth 8192

namespace ShrincsGolfCandidate.V3.R2aSignFinish
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp Rv SignCommon
open SignFtsRefinement

/-! ### Spec bridges -/

theorem findCtrAux_bridge (p : Nat → Bool) :
    ∀ fuel ctr, Spec.findCtrAux p fuel ctr = R2a.Spec.findCtrAux p fuel ctr
  | 0, _ => rfl
  | fuel + 1, ctr => by
    simp only [Spec.findCtrAux, R2a.Spec.findCtrAux, findCtrAux_bridge p fuel (ctr + 1)]

theorem findCtrSteps_bridge (p : Nat → Bool) :
    ∀ fuel ctr, Spec.findCtrSteps p fuel ctr = R2a.Spec.findCtrSteps p fuel ctr
  | 0, _ => rfl
  | fuel + 1, ctr => by
    simp only [Spec.findCtrSteps, R2a.Spec.findCtrSteps, findCtrSteps_bridge p fuel (ctr + 1)]

theorem hashCalls_bridge {α : Type} (h : Hash) (p : OracleComp HashSpec α) :
    Spec.hashCalls h p = R2a.Spec.hashCalls h p := rfl

/-- The FTS acceptance predicate of the machine proof is the R2a gate. -/
theorem ftsAccept_bridge (h : Hash) (r : Requests.Node) (f : Nat) (msg : Message) :
    (fun i => r2aAccept (h (Requests.reqHMsg f (foldSalt r i) msg))) =
      (fun i => R2a.BgsCode.hmsgAccept (h (R2a.Requests.reqHMsg f (R2a.Requests.foldSalt r i) msg))) := rfl

theorem findFts_bridge (h : Hash) (r : Requests.Node) (f : Nat) (msg : Message) :
    r2aFindFts h r f msg = R2a.Spec.findFtsCtrF h r f msg := by
  unfold r2aFindFts R2a.Spec.findFtsCtrF
  rw [findCtrAux_bridge, ftsAccept_bridge]
  rfl

theorem ftsTries_bridge (h : Hash) (r : Requests.Node) (f : Nat) (msg : Message) :
    Spec.findCtrSteps (fun i => r2aAccept (h (Requests.reqHMsg f (foldSalt r i) msg))) (r2aGm + 1) 0 =
      R2a.Spec.findCtrSteps
        (fun i => R2a.BgsCode.hmsgAccept (h (R2a.Requests.reqHMsg f (R2a.Requests.foldSalt r i) msg)))
        (R2a.BgsCode.BGS_GM + 1) 0 := by
  rw [findCtrSteps_bridge, ftsAccept_bridge]
  rfl

theorem signRand_bridge (h : Hash) (sk : SecretKey) (msg : Message) :
    signRand h sk msg = R2a.Requests.saltNode (h (R2a.Requests.reqPrfMsg (R2a.Spec.skPrfOf sk) msg)) := rfl

theorem signCtr_bridge (h : Hash) (sk : SecretKey) (msg : Message) :
    signCtr h sk msg = R2a.Requests.saltCtr (h (R2a.Requests.reqPrfMsg (R2a.Spec.skPrfOf sk) msg)) := rfl

theorem foldSalt_bridge (r : Requests.Node) (i : Nat) : foldSalt r i = R2a.Requests.foldSalt r i := rfl

/-! ### The pack interface -/

/-- The slot memory the pack reads: slot `k` at `0x80 + 16 k` holds `sigNode σ k` (low and high words),
`0x2408` the 55 BGS chain-top bits, `0x2410 + 8 l` layer `l`'s WOTS chain-top bits, `0x2400` and
`0x23e0 + 8 l` the counters. -/
structure PackSlots (st : MachineState) (σ : R2a.Spec.Sig) : Prop where
  lo : ∀ k < 182, MemWord st (0x80 + 16 * k) (R2aSigEncode.sigNode σ k).1
  hi : ∀ k < 182, MemWord st (0x88 + 16 * k) (R2aSigEncode.sigNode σ k).2.1
  bgsTop : MemWord st 0x2408 ((SignBgsSignature.bgsTopBits σ).setWidth 64)
  wotsTop : ∀ l : Fin 4, MemWord st (0x2410 + 8 * l.val)
    ((R2a.Spec.packBits (R2a.Digits.htL l) (fun i => ((σ.ht l).wots i).2.2)).setWidth 64)
  ftsCtr : MemWord st 0x2400 (σ.ctrFts.setWidth 64)
  htCtr : ∀ l : Fin 4, MemWord st (0x23e0 + 8 * l.val) ((σ.ht l).ctr.setWidth 64)

/-! ### Runs -/

def signMachine (sk : SecretKey) (msg : Message) : OracleComp HashSpec Execution :=
  execute Images.signImage CYCLE_LIMIT (initialState Images.submission .sign (sk, msg))

def signResult (e : Execution) : RunResult (Bytes Images.SIG_BYTES) :=
  ⟨if e.exit = .success then some (readBuffer e.state 128 Images.SIG_BYTES) else none, e.cycles, e.compressions⟩

theorem signRun_eval (h : Hash) (sk : SecretKey) (msg : Message) :
    evalWithAnswerFn h (Images.submission.run .sign (sk, msg)) =
      signResult (evalWithAnswerFn h (signMachine sk msg)) := by
  unfold Submission.run
  rw [evalWithAnswerFn_bind, evalWithAnswerFn_pure]
  rfl

theorem signRun_calls (h : Hash) (sk : SecretKey) (msg : Message) :
    Spec.hashCalls h (Images.submission.run .sign (sk, msg)) =
      Spec.hashCalls h (signMachine sk msg) := by
  unfold Submission.run
  rw [Spec.hashCalls_bind, Spec.hashCalls_pure, Nat.add_zero]
  rfl

shrincs_block packJump := pathRun {} Images.signImage 0x2600 2 0x1cc0 SymState.init

theorem packJump_steps {s : MachineState} (hp : s.pc = 0x1cc0) :
    Steps Images.signImage s 1 1 (packJump.res.toState s) := blockSteps packJump hp trivial

theorem pack_cost : PackBlocks.pZero.res.steps + PackBlocks.pRuns.res.steps ≤ 20000 ∧
    PackBlocks.pZero.res.cycles + PackBlocks.pRuns.res.cycles ≤ 20000 := by decide

/-- Close a certified prefix at the pack entry: jump to the pack, pack, halt with success. -/
theorem finishPacked (h : Hash) (sk : SecretKey) (msg : Message)
    (σ : R2a.Spec.Sig) {s : MachineState} {c : Cost}
    (hprefix : Segment h (initialState Images.submission .sign (sk, msg)) s c)
    (hp : s.pc = 0x1cc0) (hslots : R2aSigEncode.SlotsHold s σ)
    (hfuel : c.steps + 20002 ≤ CYCLE_LIMIT) (hcycles : c.cycles + 20002 < CYCLE_LIMIT) :
    let program := Images.submission.run .sign (sk, msg)
    let result := evalWithAnswerFn h program
    result.output = some (R2aSigEncode.encodeSig σ) ∧ result.compressions = c.blocks ∧
      Spec.hashCalls h program = c.calls ∧ result.cycles < CYCLE_LIMIT := by
  dsimp only
  let u := packJump.res.toState s
  have hu : u.pc = 0x2600 := rfl
  let v := SignPack.ps2 u
  have hslotsU : R2aSigEncode.SlotsHold u σ :=
    ⟨fun k hk => hslots.lo k hk, fun k hk => hslots.hi k hk, fun f hf hk => hslots.top f hf hk,
      hslots.fts, fun l => hslots.ht l⟩
  have hout : readBuffer v 0x80 Images.SIG_BYTES = R2aSigEncode.encodeSig σ := R2aSigEncode.pack_encode hslotsU
  let k := PackBlocks.pZero.res.steps + PackBlocks.pRuns.res.steps
  let y := PackBlocks.pZero.res.cycles + PackBlocks.pRuns.res.cycles
  have hsteps : Steps Images.signImage s (1 + k) (1 + y) v :=
    (packJump_steps hp).trans (SignPack.pack_steps u hu)
  let cost := c.add ⟨1 + k, 1 + y, 0, 0⟩
  have hseg : Segment h (initialState Images.submission .sign (sk, msg)) v cost :=
    hprefix.trans (Segment.ordinary h hsteps)
  have hk := pack_cost
  let fuel := CYCLE_LIMIT - (cost.steps + 1)
  have he : CYCLE_LIMIT = (fuel + 1) + cost.steps := by
    dsimp only [fuel, cost, Cost.add, k] at *
    omega
  have hev := hseg.eval (fuel + 1)
  have hca := hseg.calls (fuel + 1)
  have halt : execute Images.signImage (fuel + 1) v = pure ⟨.success, v, 1, 0⟩ := by
    have hh := execute_halt fuel (SignPack.pack_ecall u) (SignPack.pack_t0 u)
    rw [SignPack.pack_a0 u, if_pos rfl] at hh
    exact hh
  rw [← he, halt] at hev hca
  have hresult : evalWithAnswerFn h (signMachine sk msg) =
      ⟨.success, v, cost.cycles + 1, cost.blocks⟩ := by
    simpa only [signMachine, evalWithAnswerFn_pure, Execution.charge, Nat.add_zero] using hev
  have hcount : Spec.hashCalls h (signMachine sk msg) = cost.calls := by
    simpa only [signMachine, Spec.hashCalls_pure, Nat.add_zero] using hca
  rw [signRun_eval, signRun_calls, hresult, hcount]
  refine ⟨?_, ?_, ?_, ?_⟩
  · change some (readBuffer v 128 Images.SIG_BYTES) = _
    exact congrArg some hout
  · simp only [signResult, cost, Cost.add, Nat.add_zero]
  · simp only [cost, Cost.add, Nat.add_zero]
  · simp only [signResult, cost, Cost.add]
    dsimp only [k, y] at *
    omega

/-! ### FTS exhaustion -/

private theorem findCtrSteps_le (p : Nat → Bool) (fuel i : Nat) :
    R2a.Spec.findCtrSteps p fuel i ≤ fuel := by
  induction fuel generalizing i with
  | zero => rfl
  | succ fuel ih =>
    rw [R2a.Spec.findCtrSteps]
    split
    · omega
    · exact Nat.add_le_add_left (ih (i + 1)) 1 |>.trans (by omega)

theorem entry_cost : prfMsgSetup.res.steps + 1 + ftsSetup.res.steps ≤ 200 ∧
    prfMsgSetup.res.cycles + 130 + ftsSetup.res.cycles ≤ 400 := by decide

section
attribute [local irreducible] R2a.Spec.findCtrAux R2a.Spec.findCtrSteps R2a.Spec.findFtsCtrF

/-- If the FTS grind exhausts its counters, the image halts with failure and the exact compression
and call counts. -/
theorem sign_refines_of_fts_failure (h : Hash) (sk : SecretKey) (msg : Message)
    (hfail : R2a.Spec.findFtsCtrF h (signRand h sk msg) (signCtr h sk msg) msg = none) :
    let program := Images.submission.run .sign (sk, msg)
    let result := evalWithAnswerFn h program
    result.output = (R2a.Spec.v3SignStructF h sk msg).map R2aSigEncode.encodeSig ∧
      result.compressions = R2a.Spec.signCompBoundF h sk msg ∧
      R2a.Spec.signCallsF h sk msg = R2a.Spec.hashCalls h program ∧ result.cycles < CYCLE_LIMIT := by
  dsimp only
  let r := signRand h sk msg
  let f := signCtr h sk msg
  let tries := R2a.Spec.findCtrSteps
    (fun i => R2a.BgsCode.hmsgAccept (h (R2a.Requests.reqHMsg f (R2a.Requests.foldSalt r i) msg)))
    (R2a.BgsCode.BGS_GM + 1) 0
  have htries : tries ≤ 16777216 := findCtrSteps_le _ _ _
  obtain ⟨s, hs, hready, _, _⟩ := signEntry h sk msg
  obtain ⟨t, c, ht, hc, _, hend⟩ := ftsGrind h r f msg s hready
  rw [ftsTries_bridge] at hc
  change c.Fits (40 * tries) (169 * tries) tries tries at hc
  rw [findFts_bridge] at hend
  change match R2a.Spec.findFtsCtrF h r f msg with | none => t.pc = 0x1170 | some _ => _ at hend
  rw [hfail] at hend
  have he0 := entry_cost
  let cost := (⟨prfMsgSetup.res.steps + 1 + ftsSetup.res.steps,
    prfMsgSetup.res.cycles + 130 + ftsSetup.res.cycles, 1, 1⟩ : Cost).add c
  have hseg : Segment h (initialState Images.submission .sign (sk, msg)) t cost := hs.trans ht
  have hsteps : cost.steps + 4 ≤ CYCLE_LIMIT := by
    have := hc.1
    unfold CYCLE_LIMIT
    dsimp only [cost, Cost.add] at *
    omega
  have hcycles : cost.cycles + 4 < CYCLE_LIMIT := by
    have := hc.2.1
    unfold CYCLE_LIMIT
    dsimp only [cost, Cost.add] at *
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
  have hf : R2a.Spec.findFtsCtrF h (R2a.Requests.saltNode (h (R2a.Requests.reqPrfMsg (R2a.Spec.skPrfOf sk) msg)))
      (R2a.Requests.saltCtr (h (R2a.Requests.reqPrfMsg (R2a.Spec.skPrfOf sk) msg))) msg = none := hfail
  have hspec : R2a.Spec.v3SignStructF h sk msg = none := by
    simp only [R2a.Spec.v3SignStructF, hf]
    rfl
  have hcomp : R2a.Spec.signCompBoundF h sk msg = 1 + tries := by
    simp only [R2a.Spec.signCompBoundF, hf]
    rfl
  have hcall : R2a.Spec.signCallsF h sk msg = 1 + tries := by
    simp only [R2a.Spec.signCallsF, hf]
    rfl
  rw [← hashCalls_bridge, signRun_eval, signRun_calls, hresult, hcount, hspec, hcomp, hcall]
  exact ⟨rfl, congrArg (1 + ·) hc.2.2.1, congrArg (1 + ·) hc.2.2.2.symm, hcycles⟩

end

end ShrincsGolfCandidate.V3.R2aSignFinish
