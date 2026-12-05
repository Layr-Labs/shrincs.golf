import ShrincsGolfCandidate.Bgs4.Machine.SignTrial
import ShrincsGolfCandidate.Bgs4.Machine.SignPackGen
import ShrincsGolfCandidate.Bgs4.Machine.SignHt
import ShrincsGolfCandidate.Bgs4.Security.FiniteTable
import ShrincsGolfCandidate.Bgs4.PublicScheme

/-!
# `S = 2,898 B` signer: top-level lockstep simulation (`SignProof.lean`)

`sign_execSim_fuel`: for every machine fuel `F ≥ SIGN_STEPS HS + 1`, `Riscv.execute signImage F (initialState …)`
lockstep-simulates `signIdealRes sk msg` (the EXT-11 memoized `signIdeal` before its final `encodeSig` map):
equal compressions and calls on every oracle path, failure iff the ideal returns `none`, and on `some x` the
transmitted signature buffer (`2,898` bytes) equals `PublicWire.compact (encodeSig (mkOfRes x))` whenever that
`ParsedSig` is `Encodable` (which holds for every honest output, `SignFinal.encodable_of_signTryLoopMemo`). The
hypertree counters reach `pack_sig` reduced modulo the wire radix (`SignHt.hwOk`).

**Why the four `Certificate` theorems are not derived here.** They run the machine with fuel `CYCLE_LIMIT = 2^36`.
`SIGN_STEPS` charges a full attempt (forest + hypertree, `> 3·10^7` steps) to each of the `M_FTS = 2^27` trials,
because the program has no cap on path rejections: an oracle that accepts every `H_msg` and rejects every layer-0
`H_wots` makes all `2^27` trials full attempts (layer 0 is never memoized). `sign_termination`,
`sign_compressions` and `sign_calls` are false for that oracle (see `SIGNPROOF_TERMINATION_BLOCKER.md`), so
`SIGN_STEPS HS + 1 ≤ CYCLE_LIMIT` cannot hold. With a cap of `K` rejected attempts in program and ideal,
`ATT HS * fuel` becomes `K · ATT HS + M_FTS · (TRIAL_STEPS + 7)` and the same composition closes.

**SIGN-CAP (this version).** The program now fails on the `REJ_CAP + 1 = 15`-th non-skipped rejection (`rej_cap`
stub, `REJ_CNT` at `0x1D038`) and runs `M_FTS = 2^25` trials, so the budget is `LB HS M_FTS 0 =
TRS · 2^25 + EXS HS · 15` (`SignTrial.loop_core`), `SIGN_CYCLES < 2^36` (`sign_cycles_lt`), and the four
`Certificate` theorems are derived at fuel `CYCLE_LIMIT` (section at the end).
-/

namespace ShrincsGolfCandidate.Bgs4.Machine.SignProof

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Wire
open ShrincsGolfCandidate.Bgs4.Codebook
open ShrincsGolfCandidate.Bgs4.Scheme
open ShrincsGolfCandidate.Bgs4.Machine.Rv
open ShrincsGolfCandidate.Bgs4.Machine.Images
open ShrincsGolfCandidate.Bgs4.Machine.Base
open ShrincsGolfCandidate.Bgs4.Machine.SignMemo
open ShrincsGolfCandidate.Bgs4.Machine.SignHMsg
open ShrincsGolfCandidate.Bgs4.Machine.SignStart
open ShrincsGolfCandidate.Bgs4.Machine.SignLoop
open ShrincsGolfCandidate.Bgs4.Machine.SignTrial

set_option maxRecDepth 4000
set_option linter.unusedSimpArgs false

/-- `signIdeal` before the final `encodeSig` map. -/
def signIdealRes (sk : SecretKey) (msg : Message) : OracleComp HashSpec (Option SignRes) := do
  let rAns ← hQuery (wirePrfMsg (skPrfOf sk) msg)
  signTryLoopMemo (skSeedOf sk) (rOfAns rAns) msg M_FTS 0 MemoPR.empty 0

def mkOfRes : SignRes → ParsedSig
  | (r, fts, (s1s, oths, auths, ctrs)) => mkParsedSig r fts s1s oths auths ctrs

def outOf : Option SignRes → Option (Bytes S_BYTES)
  | none => none
  | some x => some (encodeSig (mkOfRes x))

theorem signIdeal_eq (sk : SecretKey) (msg : Message) :
    signIdeal (sk, msg) = (signIdealRes sk msg >>= fun res => pure (outOf res)) := by
  unfold signIdeal signIdealRes
  simp only [bind_assoc]
  congr 1; funext rAns
  congr 1; funext res
  rcases res with _ | ⟨r, fts, s1s, oths, auths, ctrs⟩ <;> rfl

/-- The `Encodable`-independent end of the signer (`call pack_sig`, compaction stub, halt), for reduced counters and
    ANY wire nodes in `NARR`: the halting `ecall` is reached after exactly `FK` steps, and the transmitted buffer is
    `PublicWire.compact (encodeSig …)` when the wire view is `Encodable`. Discharged by `finalGen`. -/
def FinalGen (FK FC : Nat) : Prop :=
  ∀ (s : MachineState) (ctrs : List Nat) (r : RVal) (fts s1s oths auths : List Node), s.pc = 0x1470#64 →
    TablesAndCtrs.HtParamsTableAt s → s.getReg .x2 = SIGN_SEL_BASE → PackScratchZero s →
    (∀ l : Fin D_LAYERS, s.getMem (SigCodec.ctrW l.val) =
      BitVec.ofNat 64 (ctrs.getD l.val 0 % htWireRadix l.val)) →
    BgsTree.NarrSigAt s (mkParsedSig r fts s1s oths auths ctrs) →
    ∃ t, Steps signImage s FK FC t ∧ fetch signImage t = some (.base .ECALL) ∧ t.getReg .x5 = 1#64 ∧
      t.getReg .x10 = 0#64 ∧
      (Encodable (mkParsedSig r fts s1s oths auths ctrs) →
        readBuffer t 80 PUB_BYTES = PublicWire.compact (encodeSig (mkParsedSig r fts s1s oths auths ctrs)))

/-- **`FinalGen` holds** with the exact final-phase constants: `SignPackGen.final_halts` gives the halting run on any
    wire nodes, and by determinism it is `SignFinal.final_spec`'s run whenever the view is `Encodable`. -/
theorem finalGen : FinalGen SignFinal.FINAL_STEPS SignFinal.FINAL_CYCLES := by
  intro s ctrs r fts s1s oths auths hpc ht hsp hz hctr hnarr
  have hc : SignPackGen.CtrsOK (mkParsedSig r fts s1s oths auths ctrs) := fun l =>
    lt_of_lt_of_le (Nat.mod_lt _ (htWireRadix_pos l.val)) (htWireRadix_le l.val)
  obtain ⟨t, hst, hf, h5, h10⟩ := SignPackGen.final_halts s hpc _ hc hnarr hctr ht hsp hz
  refine ⟨t, hst, hf, h5, h10, fun henc => ?_⟩
  obtain ⟨t', hst', _, _, _, hbuf⟩ := SignFinal.final_spec s hpc _ henc hnarr hctr ht hsp hz
  rw [SignPackGen.Steps.det hst hst']; exact hbuf

/-- The relation the machine run satisfies against `signIdealRes`. -/
def SignRel (B : Nat) (e : Execution) (res : Option SignRes) (blks _calls : Nat) : Prop :=
  e.compressions = blks ∧ e.cycles ≤ B ∧
  (res = none → e.exit = .failure) ∧
  (∀ x, res = some x → e.exit = .success ∧
    (Encodable (mkOfRes x) → readBuffer e.state 80 PUB_BYTES = PublicWire.compact (encodeSig (mkOfRes x))))

/-- SIGN-CAP budget: entry, `M_FTS` cheap trials and at most `REJ_CAP + 1` expensive attempts (`LB`), pack + halt. -/
def SIGN_STEPS (HS FK : Nat) : Nat := START_STEPS + LB HS M_FTS 0 + (FK + 2)
def SIGN_CYCLES (HC FC : Nat) : Nat := START_CYCLES + LBC HC M_FTS 0 + (FC + 2) + 1

theorem sign_execSim_fuel (sk : SecretKey) (msg : Message) (HS HC FK FC : Nat)
    (hHt : HtSpecHyp sk msg HS HC) (hFin : FinalGen FK FC) (F : Nat) (hF : SIGN_STEPS HS FK + 1 ≤ F) :
    ExecSim (SignRel (SIGN_CYCLES HC FC))
      (Riscv.execute signImage F (initialState submission .sign (sk, msg))) (signIdealRes sk msg) := by
  have hS := start_spec sk msg
  have hL : SimRun signImage (initialState submission .sign (sk, msg)) (signIdealRes sk msg)
      (START_STEPS + LB HS M_FTS 0)
      (fun t res c => LoopGood sk msg t res ∧ c.steps ≤ START_STEPS + LB HS M_FTS 0 ∧
        c.cycles ≤ START_CYCLES + LBC HC M_FTS 0) := by
    unfold signIdealRes
    refine (SimRun.bind hS (m₂ := LB HS M_FTS 0)
      (P₂ := fun _ _ _ (t : MachineState) (res : Option SignRes) (c : ExecCost) =>
        LoopGood sk msg t res ∧ c.steps ≤ LB HS M_FTS 0 ∧ c.cycles ≤ LBC HC M_FTS 0)
      (fun t ans c hP _ => ?_)).conseq le_rfl ?_
    · obtain ⟨hpc, hstat, hmemo, hcnt, hr, hx19, hx18, hx20, hx21, hbuf, _⟩ := hP
      exact loop_core sk msg (rOfAns ans) HS HC hHt M_FTS 0 MemoPR.empty 0 t (by simp) (Nat.zero_le _)
        (by unfold Next; rw [if_pos (by decide)]; exact ⟨⟨hpc, hstat, hmemo, hr, hx19, hx18, hx20, hx21, hbuf⟩, hcnt⟩)
    · rintro t res c ⟨t₁, a, c₁, c₂, ⟨_, _, _, _, _, _, _, _, _, _, hcs, hcc, _, _⟩, _, ⟨hg, hs2, hc2⟩, _, rfl⟩ _
      exact ⟨hg, by simp only [ExecCost.add]; omega, by simp only [ExecCost.add]; omega⟩
  have hT := SimRun.then_steps_var (M := FK + 2)
    (Q := fun (u : MachineState) (res : Option SignRes) (c : ExecCost) =>
      fetch signImage u = some (.base .ECALL) ∧ u.getReg .x5 = 1#64 ∧
      (res = none → u.getReg .x10 = 1#64) ∧
      (∀ x, res = some x → u.getReg .x10 = 0#64 ∧
        (Encodable (mkOfRes x) → readBuffer u 80 PUB_BYTES = PublicWire.compact (encodeSig (mkOfRes x)))) ∧
      c.cycles ≤ START_CYCLES + LBC HC M_FTS 0 + (FC + 2)) hL ?_
  · refine SimRun.halt hT (by unfold SIGN_STEPS at hF; exact hF) ?_
    rintro t res c ⟨hf, hx5, hnone, hsome, hcy⟩ _
    refine ⟨hf, hx5, rfl, by show c.cycles + 1 ≤ SIGN_CYCLES HC FC; unfold SIGN_CYCLES; omega, ?_, ?_⟩
    · intro h0; rw [hnone h0]; simp
    · intro x hx; obtain ⟨h10, henc⟩ := hsome x hx; exact ⟨by rw [h10]; simp, henc⟩
  · rintro t res c ⟨hg, hcs, hcc⟩ _
    cases res with
    | none =>
      obtain ⟨u, hst, hf, h5, h10⟩ := signFail_spec t hg
      refine ⟨2, 2, u, by omega, hst, ⟨hf, h5, fun _ => h10, fun x hx => (by cases hx), ?_⟩⟩
      simp only [ExecCost.add]; omega
    | some x =>
      obtain ⟨r, fts, s1s, oths, auths, ctrs⟩ := x
      obtain ⟨hpc, hstat, hR, hfl, hfts, hout⟩ := hg
      have hctr : ∀ l : Fin D_LAYERS, t.getMem (SigCodec.ctrW l.val) =
          BitVec.ofNat 64 (ctrs.getD l.val 0 % htWireRadix l.val) := by
        intro l
        have h := (hout.ctr l.val l.isLt).1
        have ha : ADDR_CTRS + BitVec.ofNat 64 (8 * (1 + l.val)) = SigCodec.ctrW l.val := by
          have := l.isLt; unfold D_LAYERS at this
          rcases (show l.val = 0 ∨ l.val = 1 ∨ l.val = 2 ∨ l.val = 3 by omega) with h | h | h | h <;>
            rw [h] <;> decide
        rw [← ha]; exact h
      obtain ⟨u, hst, hf, h5, h10, hbuf⟩ := hFin t ctrs r fts s1s oths auths hpc hstat.ht hstat.sp hstat.packZero hctr
        (SignFinal.narrSigAt_mkParsedSig hR hfts hout.s1 hout.oth hout.auth)
      refine ⟨FK, FC, u, by omega, hst, ⟨hf, h5, fun h => (by cases h), fun x' hx' => ?_, ?_⟩⟩
      · cases hx'
        exact ⟨h10, hbuf⟩
      · simp only [ExecCost.add]; omega


/-! ### The hypertree hypothesis, discharged by `SignHt.ht_spec` -/

theorem keep_outside_htMem (a : Word) (h : KeepRegion a) : ∀ rng ∈ SignHt.htMem, a.toNat < rng.1 ∨ rng.2 ≤ a.toNat := by
  intro rng hr
  simp only [SignHt.htMem, SignHt.narrRng, SIGN_SEL_LO, List.mem_cons, List.mem_nil_iff, or_false] at hr
  unfold KeepRegion at h
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only; omega)

theorem htSpecHyp (sk : SecretKey) (msg : Message) : HtSpecHyp sk msg SignHt.HT_STEPS SignHt.HT_CYCLES := by
  intro s pos cur hpc hstat htp hpos hch
  refine (SignHt.ht_spec sk msg pos cur hpos s hpc hstat htp hch).conseq le_rfl ?_
  rintro t res c ⟨⟨hstat', hmem, _, hres⟩, hcs, hcc⟩ _
  refine ⟨?_, hstat', fun a ha => hmem a (keep_outside_htMem a ha), hcs, hcc⟩
  rcases res with l | ⟨s1s, oths, auths, ctrs⟩
  · exact hres
  · obtain ⟨hpc', h1, h2, h3, h4, hs1, hoth, hauth, hctr⟩ := hres
    exact ⟨hpc', ⟨⟨h1, h2, h3, h4⟩, hs1, hoth, hauth, fun l hl => by rw [SignHt.ctrs_cell l]; exact hctr l hl⟩⟩


/-! ### The top level with the hypertree phase discharged, and the per-oracle consequences -/

/-- `sign_execSim_fuel` with `HtSpecHyp` discharged by `SignHt.ht_spec`. The only remaining hypothesis is
    `FinalGen` (pack + halt on arbitrary `NARR` contents; `SignFinal.final_spec` proves it for `Encodable` ones). -/
theorem sign_execSim (sk : SecretKey) (msg : Message) (FK FC : Nat) (hFin : FinalGen FK FC) (F : Nat)
    (hF : SIGN_STEPS SignHt.HT_STEPS FK + 1 ≤ F) :
    ExecSim (SignRel (SIGN_CYCLES SignHt.HT_CYCLES FC))
      (Riscv.execute signImage F (initialState submission .sign (sk, msg))) (signIdealRes sk msg) :=
  sign_execSim_fuel sk msg _ _ FK FC (htSpecHyp sk msg) hFin F hF

theorem eval_signIdeal (h : Hash) (sk : SecretKey) (msg : Message) :
    evalWithAnswerFn h (signIdeal (sk, msg)) = outOf (evalWithAnswerFn h (signIdealRes sk msg)) := by
  rw [signIdeal_eq, evalWithAnswerFn_bind, evalWithAnswerFn_pure]

theorem qBlocks_signIdeal (h : Hash) (sk : SecretKey) (msg : Message) :
    qBlocks h (signIdeal (sk, msg)) = qBlocks h (signIdealRes sk msg) := by
  rw [signIdeal_eq, qBlocks_bind, qBlocks_pure, Nat.add_zero]

theorem hashCalls_signIdeal (h : Hash) (sk : SecretKey) (msg : Message) :
    hashCalls h (signIdeal (sk, msg)) = hashCalls h (signIdealRes sk msg) := by
  rw [signIdeal_eq, hashCalls_bind, hashCalls_pure, Nat.add_zero]

theorem encodable_of_signIdealRes (h : Hash) (sk : SecretKey) (msg : Message) (x : SignRes)
    (hx : evalWithAnswerFn h (signIdealRes sk msg) = some x) : Encodable (mkOfRes x) := by
  unfold signIdealRes at hx
  rw [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery] at hx
  obtain ⟨r, fts, s1s, oths, auths, ctrs⟩ := x
  exact SignFinal.encodable_of_signTryLoopMemo h _ _ msg _ _ _ _ hx

/-- **Fuel-parametric sign refinement, per oracle.** For every hash `h` and every machine fuel
    `F ≥ SIGN_STEPS HT_STEPS FK + 1` (`FinalGen FK FC` assumed): the run's compressions and hash calls equal
    `signIdeal`'s exactly, its cycles are `≤ SIGN_CYCLES`, it fails iff `signIdeal` returns `none`, and on
    `some out` it succeeds with `PublicWire.compact out` in the 2,898-byte signature buffer. `Encodable` is
    discharged per oracle. -/
theorem sign_eval_fuel (sk : SecretKey) (msg : Message) (FK FC : Nat) (hFin : FinalGen FK FC) (F : Nat)
    (hF : SIGN_STEPS SignHt.HT_STEPS FK + 1 ≤ F) (h : Hash) :
    (evalWithAnswerFn h (Riscv.execute signImage F (initialState submission .sign (sk, msg)))).compressions =
        qBlocks h (signIdeal (sk, msg)) ∧
      hashCalls h (Riscv.execute signImage F (initialState submission .sign (sk, msg))) =
        hashCalls h (signIdeal (sk, msg)) ∧
      (evalWithAnswerFn h (Riscv.execute signImage F (initialState submission .sign (sk, msg)))).cycles ≤
        SIGN_CYCLES SignHt.HT_CYCLES FC ∧
      (evalWithAnswerFn h (signIdeal (sk, msg)) = none →
        (evalWithAnswerFn h (Riscv.execute signImage F (initialState submission .sign (sk, msg)))).exit = .failure) ∧
      (∀ out, evalWithAnswerFn h (signIdeal (sk, msg)) = some out →
        (evalWithAnswerFn h (Riscv.execute signImage F (initialState submission .sign (sk, msg)))).exit = .success ∧
        readBuffer (evalWithAnswerFn h (Riscv.execute signImage F (initialState submission .sign (sk, msg)))).state
          80 PUB_BYTES = PublicWire.compact out) := by
  have hsim := sign_execSim sk msg FK FC hFin F hF
  obtain ⟨hcomp, hcyc, hnone, hsome⟩ := hsim.eval h
  refine ⟨by rw [hcomp, qBlocks_signIdeal], by rw [hsim.hashCalls_eq h, hashCalls_signIdeal], hcyc, ?_, ?_⟩
  · intro h0
    rw [eval_signIdeal] at h0
    apply hnone
    cases hr : evalWithAnswerFn h (signIdealRes sk msg) with
    | none => rfl
    | some x => rw [hr] at h0; cases h0
  · intro out hout
    rw [eval_signIdeal] at hout
    cases hr : evalWithAnswerFn h (signIdealRes sk msg) with
    | none => rw [hr] at hout; cases hout
    | some x =>
      rw [hr] at hout
      cases hout
      obtain ⟨hexit, hbuf⟩ := hsome x hr
      exact ⟨hexit, hbuf (encodable_of_signIdealRes h sk msg x hr)⟩

/-! ### SIGN-CAP: the budget fits `CYCLE_LIMIT = 2^36` -/

theorem sign_steps_lt : SIGN_STEPS SignHt.HT_STEPS SignFinal.FINAL_STEPS + 1 ≤ CYCLE_LIMIT := by decide

theorem sign_cycles_lt : SIGN_CYCLES SignHt.HT_CYCLES SignFinal.FINAL_CYCLES < CYCLE_LIMIT := by decide

/-! ### The `Certificate` sign theorems (given the pack-on-any-`NARR` fact `FinalGen`) -/

private theorem calls_eq_hashCalls' {α : Type} (h : Hash) (p : OracleComp HashSpec α) :
    Security.FiniteTable.calls h p = hashCalls h p := rfl

private theorem qBlocks_eq_compBlocks' {α : Type} (h : Hash) (p : OracleComp HashSpec α) :
    qBlocks h p = compBlocks h p := rfl

/-! Field lemmas for `Submission.run`, stated for an abstract `sub` so that no defeq check unfolds the concrete
RISC-V execution. -/

private theorem run_sign_compressions (h : Hash) (sub : Submission) (input : Input sub.sizes .sign) :
    (evalWithAnswerFn h (sub.run .sign input)).compressions =
      (evalWithAnswerFn h (Riscv.execute (sub.image .sign) CYCLE_LIMIT (initialState sub .sign input))).compressions := by
  unfold Submission.run
  rw [evalWithAnswerFn_bind, evalWithAnswerFn_pure]

private theorem run_sign_cycles (h : Hash) (sub : Submission) (input : Input sub.sizes .sign) :
    (evalWithAnswerFn h (sub.run .sign input)).cycles =
      (evalWithAnswerFn h (Riscv.execute (sub.image .sign) CYCLE_LIMIT (initialState sub .sign input))).cycles := by
  unfold Submission.run
  rw [evalWithAnswerFn_bind, evalWithAnswerFn_pure]

private theorem run_sign_output (h : Hash) (sub : Submission) (input : Input sub.sizes .sign) :
    (evalWithAnswerFn h (sub.run .sign input)).output =
      if (evalWithAnswerFn h (Riscv.execute (sub.image .sign) CYCLE_LIMIT (initialState sub .sign input))).exit =
          .success then
        some (readOutput sub.sizes sub.layout .sign
          (evalWithAnswerFn h (Riscv.execute (sub.image .sign) CYCLE_LIMIT (initialState sub .sign input))).state)
      else none := by
  unfold Submission.run
  rw [evalWithAnswerFn_bind, evalWithAnswerFn_pure]

private theorem calls_run_sign (h : Hash) (sub : Submission) (input : Input sub.sizes .sign) :
    Security.FiniteTable.calls h (sub.run .sign input) =
      hashCalls h (Riscv.execute (sub.image .sign) CYCLE_LIMIT (initialState sub .sign input)) := by
  unfold Submission.run
  rw [Security.FiniteTable.calls_bind]
  simp only [Security.FiniteTable.calls_pure, Nat.add_zero]
  exact calls_eq_hashCalls' h _

private theorem idealProgram_sign (input : SecretKey × Message) : idealProgram .sign input = signIdeal input := rfl

private theorem publicProgram_sign (input : SecretKey × Message) :
    PublicScheme.publicProgram .sign input = (Option.map PublicWire.compact) <$> signIdeal input := rfl

theorem sign_output_of (hFin : FinalGen SignFinal.FINAL_STEPS SignFinal.FINAL_CYCLES) (h : Hash)
    (input : Input submission.sizes .sign) :
    (evalWithAnswerFn h (submission.run .sign input)).output =
      evalWithAnswerFn h (PublicScheme.publicProgram .sign input) := by
  rcases input with ⟨sk, msg⟩
  obtain ⟨_, _, _, hnone, hsome⟩ := sign_eval_fuel sk msg _ _ hFin CYCLE_LIMIT sign_steps_lt h
  have hpub : evalWithAnswerFn h (PublicScheme.publicProgram .sign (sk, msg)) =
      Option.map PublicWire.compact (evalWithAnswerFn h (signIdeal (sk, msg))) :=
    PublicScheme.eval_public_sign h (sk, msg)
  rw [run_sign_output h submission (sk, msg), show submission.image .sign = signImage from rfl]
  cases hI : evalWithAnswerFn h (signIdeal (sk, msg)) with
  | none =>
    rw [hnone hI, if_neg (by decide)]
    exact (hpub.trans (congrArg (Option.map PublicWire.compact) hI)).symm
  | some out =>
    obtain ⟨hex, hbuf⟩ := hsome out hI
    rw [hex, if_pos rfl]
    exact (congrArg some hbuf).trans (hpub.trans (congrArg (Option.map PublicWire.compact) hI)).symm

theorem sign_compressions_of (hFin : FinalGen SignFinal.FINAL_STEPS SignFinal.FINAL_CYCLES) (h : Hash)
    (input : Input submission.sizes .sign) :
    (evalWithAnswerFn h (submission.run .sign input)).compressions =
      compBlocks h (PublicScheme.publicProgram .sign input) := by
  rcases input with ⟨sk, msg⟩
  obtain ⟨hcomp, _, _, _, _⟩ := sign_eval_fuel sk msg _ _ hFin CYCLE_LIMIT sign_steps_lt h
  rw [run_sign_compressions h submission (sk, msg), show submission.image .sign = signImage from rfl, hcomp,
    PublicScheme.compBlocks_public_sign]
  exact qBlocks_eq_compBlocks' h _

theorem sign_calls_of (hFin : FinalGen SignFinal.FINAL_STEPS SignFinal.FINAL_CYCLES) (h : Hash)
    (input : Input submission.sizes .sign) :
    Security.FiniteTable.calls h (PublicScheme.publicProgram .sign input) ≤
      Security.FiniteTable.calls h (submission.run .sign input) := by
  rcases input with ⟨sk, msg⟩
  obtain ⟨_, hcalls, _, _, _⟩ := sign_eval_fuel sk msg _ _ hFin CYCLE_LIMIT sign_steps_lt h
  have e : Security.FiniteTable.calls h (PublicScheme.publicProgram .sign (sk, msg)) =
      Security.FiniteTable.calls h (signIdeal (sk, msg)) :=
    Security.FiniteTable.calls_map h (Option.map PublicWire.compact) (signIdeal (sk, msg))
  rw [e, calls_eq_hashCalls', calls_run_sign h submission (sk, msg),
    show submission.image .sign = signImage from rfl, hcalls]

theorem sign_termination_of (hFin : FinalGen SignFinal.FINAL_STEPS SignFinal.FINAL_CYCLES) (h : Hash)
    (input : Input submission.sizes .sign) :
    (evalWithAnswerFn h (submission.run .sign input)).cycles < CYCLE_LIMIT := by
  rcases input with ⟨sk, msg⟩
  obtain ⟨_, _, hcyc, _, _⟩ := sign_eval_fuel sk msg _ _ hFin CYCLE_LIMIT sign_steps_lt h
  rw [run_sign_cycles h submission (sk, msg), show submission.image .sign = signImage from rfl]
  exact lt_of_le_of_lt hcyc sign_cycles_lt

/-! ### The four `Certificate` sign theorems (unconditional), against the transmitted-format program -/

theorem sign_output (h : Hash) (input : Input submission.sizes .sign) :
    (evalWithAnswerFn h (submission.run .sign input)).output =
      evalWithAnswerFn h (PublicScheme.publicProgram .sign input) :=
  sign_output_of finalGen h input

theorem sign_compressions (h : Hash) (input : Input submission.sizes .sign) :
    (evalWithAnswerFn h (submission.run .sign input)).compressions =
      compBlocks h (PublicScheme.publicProgram .sign input) :=
  sign_compressions_of finalGen h input

theorem sign_calls (h : Hash) (input : Input submission.sizes .sign) :
    Security.FiniteTable.calls h (PublicScheme.publicProgram .sign input) ≤
      Security.FiniteTable.calls h (submission.run .sign input) :=
  sign_calls_of finalGen h input

theorem sign_termination (h : Hash) (input : Input submission.sizes .sign) :
    (evalWithAnswerFn h (submission.run .sign input)).cycles < CYCLE_LIMIT :=
  sign_termination_of finalGen h input

end ShrincsGolfCandidate.Bgs4.Machine.SignProof
