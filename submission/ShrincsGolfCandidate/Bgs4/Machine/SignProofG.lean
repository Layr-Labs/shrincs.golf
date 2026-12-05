import ShrincsGolfCandidate.Bgs4.Machine.SignTrial
import ShrincsGolfCandidate.Bgs4.Machine.SignPackGen
import ShrincsGolfCandidate.Bgs4.Machine.GcHtIface
import ShrincsGolfCandidate.Bgs4.Security.FiniteTable
import ShrincsGolfCandidate.Bgs4.PublicScheme

/-!
# Gate-carry signer (`S = 2,890 B`): top-level lockstep simulation, parametric core (`SignProofG.lean`)

**Gate carry.** `signIdealRes` builds the top table (`topTableM`) right after `PRF_msg`; the machine does it with the
`ttab` stub (sign word `30`). This file is parametric in the table-build constants `TS` / `TC`
(`GcTable.TableBuildHyp`) and in the hypertree constants `HS` / `HC` (`GcHtIface.HtSpecG`); `SignProof.lean` closes
the four `Certificate` theorems with the concrete specs. The signature buffer is `encodeSig (gcStripSig (mkOfRes x))`
(slot `39` stripped to `auth[3][8] >> 16`), for every `EncodableFull` full view.

`sign_execSim_fuel`: for every machine fuel `F ≥ SIGN_STEPS HS + 1`, `Riscv.execute signImage F (initialState …)`
lockstep-simulates `signIdealRes sk msg` (the EXT-11 memoized `signIdeal` before its final `encodeSig` map):
equal compressions and calls on every oracle path, failure iff the ideal returns `none`, and on `some x` the
signature buffer equals `encodeSig (mkOfRes x)` whenever that `ParsedSig` is `Encodable` (which holds for every
honest output, `SignFinal.encodable_of_signTryLoopMemo`).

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
  let tbl ← topTableM (skSeedOf sk)
  signTryLoopMemo (skSeedOf sk) tbl (rOfAns rAns) msg M_FTS 0 MemoPR.empty 0

def mkOfRes : SignRes → ParsedSig
  | (r, fts, (s1s, oths, auths, ctrs)) => mkParsedSig r fts s1s oths auths ctrs

def outOf : Option SignRes → Option (Bytes S_BYTES)
  | none => none
  | some x => some (encodeSig (gcStripSig (mkOfRes x)))

theorem signIdeal_eq (sk : SecretKey) (msg : Message) :
    signIdeal (sk, msg) = (signIdealRes sk msg >>= fun res => pure (outOf res)) := by
  unfold signIdeal signIdealRes
  simp only [bind_assoc]
  refine bind_congr fun rAns => bind_congr fun tbl => bind_congr fun res => ?_
  rcases res with _ | ⟨r, fts, s1s, oths, auths, ctrs⟩ <;> rfl

/-- The `Encodable`-independent end of the signer (`call pack_sig` + halt), for in-range counters and ANY wire nodes
    in `NARR`: the halting `ecall` is reached after exactly `FK` steps, and the buffer is `encodeSig` when the wire view
    is `Encodable`. Discharged by `finalGen`. -/
def FinalGen (FK FC : Nat) : Prop :=
  ∀ (s : MachineState) (ctrs : List Nat) (r : RVal) (fts s1s oths auths : List Node), s.pc = 0x14b4#64 →
    TablesAndCtrs.HtParamsTableAt s → s.getReg .x2 = SEL_BASE →
    (∀ l : Fin D_LAYERS, s.getMem (SigCodec.ctrW l.val) = BitVec.ofNat 64 (ctrs.getD l.val 0)) →
    (∀ l : Fin D_LAYERS, ctrs.getD l.val 0 < htMaxCtr l.val) →
    SigCodec.NarrSigAtSign s (mkParsedSig r fts s1s oths auths ctrs) →
    ∃ t, Steps signImage s FK FC t ∧ fetch signImage t = some (.base .ECALL) ∧ t.getReg .x5 = 1#64 ∧
      t.getReg .x10 = 0#64 ∧
      (EncodableFull (mkParsedSig r fts s1s oths auths ctrs) →
        readBuffer t 80 PUB_BYTES = PublicWire.compact (encodeSig (gcStripSig (mkParsedSig r fts s1s oths auths ctrs))))

/-- **`FinalGen` holds** with the exact final-phase constants: `SignPackGen.final_halts` gives the halting run on any
    wire nodes, and by determinism it is `SignFinal.final_spec`'s run whenever the view is `Encodable`. -/
theorem finalGen : FinalGen SignFinal.FINAL_STEPS SignFinal.FINAL_CYCLES := by
  intro s ctrs r fts s1s oths auths hpc ht hsp hctr hrange hnarr
  have hc : SignPackGen.CtrsOK (mkParsedSig r fts s1s oths auths ctrs) := fun l => hrange l
  obtain ⟨t, hst, hf, h5, h10⟩ := SignPackGen.final_halts s hpc _ hc hnarr hctr ht hsp
  refine ⟨t, hst, hf, h5, h10, fun henc => ?_⟩
  obtain ⟨t', hst', _, _, _, hbuf⟩ := SignFinal.final_spec s hpc _ henc hnarr hctr ht hsp
  rw [SignPackGen.Steps.det hst hst']; exact hbuf

/-- The relation the machine run satisfies against `signIdealRes`. -/
def SignRel (B : Nat) (e : Execution) (res : Option SignRes) (blks _calls : Nat) : Prop :=
  e.compressions = blks ∧ e.cycles ≤ B ∧
  (res = none → e.exit = .failure) ∧
  (∀ x, res = some x → e.exit = .success ∧
    (EncodableFull (mkOfRes x) →
      readBuffer e.state 80 PUB_BYTES = PublicWire.compact (encodeSig (gcStripSig (mkOfRes x)))))

/-- SIGN-CAP budget (gate carry): entry, the top-table build (`TS`), the start tail (`14`), `M_FTS` cheap trials and
    at most `REJ_CAP + 1` expensive attempts (`LB`), pack + halt. -/
def SIGN_STEPS (TS HS FK : Nat) : Nat := START_STEPS + (TS + (14 + LB HS M_FTS 0)) + (FK + 2)
def SIGN_CYCLES (TC HC FC : Nat) : Nat := START_CYCLES + (TC + (14 + LBC HC M_FTS 0)) + (FC + 2) + 1

theorem ttab_static_free : ∀ r ∈ GcTable.ttabMem, StaticFree r := by
  intro r hr
  simp only [GcTable.ttabMem, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [StaticFree, SEL_LO]

theorem ttab_memo_free : ∀ r ∈ GcTable.ttabMem, r.2 ≤ 0x10000 ∨ 0x1D038 ≤ r.1 := by
  intro r hr
  simp only [GcTable.ttabMem, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [SEL_LO]

theorem ttab_rejcnt_free : ∀ r ∈ GcTable.ttabMem, (0x1D038#64 : Word).toNat < r.1 ∨ r.2 ≤ (0x1D038#64 : Word).toNat := by
  intro r hr
  simp only [GcTable.ttabMem, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [SEL_LO]

theorem sign_execSim_fuel (sk : SecretKey) (msg : Message) (TS TC HS HC FK FC : Nat)
    (hTab : GcTable.TableBuildHyp (skSeedOf sk) TS TC) (hHt : HtSpecHyp sk msg HS HC) (hFin : FinalGen FK FC)
    (F : Nat) (hF : SIGN_STEPS TS HS FK + 1 ≤ F) :
    ExecSim (SignRel (SIGN_CYCLES TC HC FC))
      (Riscv.execute signImage F (initialState submission .sign (sk, msg))) (signIdealRes sk msg) := by
  have hS := start_spec sk msg
  have hL : SimRun signImage (initialState submission .sign (sk, msg)) (signIdealRes sk msg)
      (START_STEPS + (TS + (14 + LB HS M_FTS 0)))
      (fun t res c => LoopGood sk msg t res ∧ c.steps ≤ START_STEPS + (TS + (14 + LB HS M_FTS 0)) ∧
        c.cycles ≤ START_CYCLES + (TC + (14 + LBC HC M_FTS 0))) := by
    unfold signIdealRes
    refine (SimRun.bind hS (m₂ := TS + (14 + LB HS M_FTS 0))
      (P₂ := fun _ _ _ (t : MachineState) (res : Option SignRes) (c : ExecCost) =>
        LoopGood sk msg t res ∧ c.steps ≤ TS + (14 + LB HS M_FTS 0) ∧ c.cycles ≤ TC + (14 + LBC HC M_FTS 0))
      (fun t ans c hP _ => ?_)).conseq le_rfl ?_
    · obtain ⟨hpc, hstat, hmemo, hcnt, hr, _, _, _, _⟩ := hP
      refine (SimRun.bind (hTab t hpc hstat.sp hstat.seed hstat.ht) (m₂ := 14 + LB HS M_FTS 0)
        (P₂ := fun _ _ _ (u : MachineState) (res : Option SignRes) (c : ExecCost) =>
          LoopGood sk msg u res ∧ c.steps ≤ 14 + LB HS M_FTS 0 ∧ c.cycles ≤ 14 + LBC HC M_FTS 0)
        (fun t2 tbl c2 hP2 _ => ?_)).conseq le_rfl ?_
      · obtain ⟨hpc2, htbl2, hx2, hx8, hx9, hx21, hmem2, _, _⟩ := hP2
        have hstat2 : SignStatic sk msg t2 := hstat.of_memEqOutside hx2 hmem2 ttab_static_free
        have hmemo2 : MemoAt t2 MemoPR.empty := MemoAt.of_memEqOutside hmem2 ttab_memo_free hmemo
        have hcnt2 : t2.getMem 0x1D038#64 = 0#64 := by rw [hmem2 _ ttab_rejcnt_free]; exact hcnt
        have hr2 : RRegs t2 (rAt (rOfAns ans) 0) := by
          obtain ⟨lo, hi, h1, h2, h3, h8, h9⟩ := hr
          exact ⟨lo, hi, h1, h2, h3, hx8.trans h8, hx9.trans h9⟩
        obtain ⟨u, hst, hpcu, hstatu, hmemou, hcntu, hru, hx19u, hx18u, hx20u, hx21u, hbufu, htblu⟩ :=
          start2_spec sk msg _ tbl t2 hpc2 hstat2 hmemo2 hcnt2 hr2 hx21 htbl2
        refine (SimRun.steps_then hst (loop_core sk msg (rOfAns ans) tbl HS HC hHt M_FTS 0 MemoPR.empty 0 u
          (by simp) (Nat.zero_le _) (by
            unfold Next; rw [if_pos (by decide)]
            exact ⟨⟨hpcu, hstatu, hmemou, hru, hx19u, hx18u, hx20u, hx21u, hbufu, htblu⟩, hcntu⟩))).conseq le_rfl ?_
        rintro v res c ⟨c', ⟨hg, hs', hc'⟩, _, rfl⟩ _
        exact ⟨hg, by simp only [ExecCost.add]; omega, by simp only [ExecCost.add]; omega⟩
      · rintro v res c ⟨t₁, a, c₁, c₂, ⟨_, _, _, _, _, _, _, hcs1, hcc1⟩, _, ⟨hg, hs2, hc2⟩, _, rfl⟩ _
        exact ⟨hg, by simp only [ExecCost.add]; omega, by simp only [ExecCost.add]; omega⟩
    · rintro t res c ⟨t₁, a, c₁, c₂, ⟨_, _, _, _, _, hcs, hcc, _, _⟩, _, ⟨hg, hs2, hc2⟩, _, rfl⟩ _
      exact ⟨hg, by simp only [ExecCost.add]; omega, by simp only [ExecCost.add]; omega⟩
  have hT := SimRun.then_steps_var (M := FK + 2)
    (Q := fun (u : MachineState) (res : Option SignRes) (c : ExecCost) =>
      fetch signImage u = some (.base .ECALL) ∧ u.getReg .x5 = 1#64 ∧
      (res = none → u.getReg .x10 = 1#64) ∧
      (∀ x, res = some x → u.getReg .x10 = 0#64 ∧
        (EncodableFull (mkOfRes x) →
          readBuffer u 80 PUB_BYTES = PublicWire.compact (encodeSig (gcStripSig (mkOfRes x))))) ∧
      c.cycles ≤ START_CYCLES + (TC + (14 + LBC HC M_FTS 0)) + (FC + 2)) hL ?_
  · refine SimRun.halt hT (by unfold SIGN_STEPS at hF; exact hF) ?_
    rintro t res c ⟨hf, hx5, hnone, hsome, hcy⟩ _
    refine ⟨hf, hx5, rfl, by show c.cycles + 1 ≤ SIGN_CYCLES TC HC FC; unfold SIGN_CYCLES; omega, ?_, ?_⟩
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
      have hctr : ∀ l : Fin D_LAYERS, t.getMem (SigCodec.ctrW l.val) = BitVec.ofNat 64 (ctrs.getD l.val 0) := by
        intro l
        have h := (hout.ctr l.val l.isLt).1
        have ha : ADDR_CTRS + BitVec.ofNat 64 (8 * (1 + l.val)) = SigCodec.ctrW l.val := by
          have := l.isLt; unfold D_LAYERS at this
          rcases (show l.val = 0 ∨ l.val = 1 ∨ l.val = 2 ∨ l.val = 3 by omega) with h | h | h | h <;>
            rw [h] <;> decide
        rw [← ha]; exact h
      obtain ⟨u, hst, hf, h5, h10, hbuf⟩ := hFin t ctrs r fts s1s oths auths hpc hstat.ht hstat.sp hctr
        (fun l => (hout.ctr l.val l.isLt).2) (SignFinal.narrSigAt_mkParsedSig hR hfts hout.s1 hout.oth hout.auth)
      refine ⟨FK, FC, u, by omega, hst, ⟨hf, h5, fun h => (by cases h), fun x' hx' => ?_, ?_⟩⟩
      · cases hx'
        exact ⟨h10, hbuf⟩
      · simp only [ExecCost.add]; omega


/-! ### The hypertree hypothesis from the gate-carry interface `GcHtIface.HtSpecG` -/

theorem keep_outside_htMemG (a : Word) (h : KeepRegion a) :
    ∀ rng ∈ GcHtIface.htMemG, a.toNat < rng.1 ∨ rng.2 ≤ a.toNat := by
  intro rng hr
  simp only [GcHtIface.htMemG, GcHtIface.narrRngG, SEL_LO, List.mem_cons, List.mem_nil_iff, or_false] at hr
  unfold KeepRegion at h
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only; omega)

theorem ctrs_cellG (l : Nat) :
    ADDR_CTRS + BitVec.ofNat 64 (8 * (1 + l)) = BitVec.ofNat 64 (0x1350 + 8 * (1 + l)) := by
  rw [show ADDR_CTRS = BitVec.ofNat 64 0x1350 from rfl, bv_ofNat_add]

theorem htSpecHyp_of (sk : SecretKey) (msg : Message) (HS HC : Nat) (hG : GcHtIface.HtSpecG sk msg HS HC) :
    HtSpecHyp sk msg HS HC := by
  intro s pos cur tbl hpc hstat htbl htp hpos hch
  refine (hG pos cur tbl s hpos hpc hstat htbl htp hch).conseq le_rfl ?_
  rintro t res c ⟨⟨hstat', hmem, _, hres⟩, hcs, hcc⟩ _
  refine ⟨?_, hstat', fun a ha => hmem a (keep_outside_htMemG a ha), hcs, hcc⟩
  rcases res with l | ⟨s1s, oths, auths, ctrs⟩
  · exact hres
  · obtain ⟨hpc', h1, h2, h3, h4, hs1, hoth, hauth, hctr⟩ := hres
    exact ⟨hpc', ⟨⟨h1, h2, h3, h4⟩, hs1, hoth, hauth, fun l hl => by rw [ctrs_cellG l]; exact hctr l hl⟩⟩

/-! ### The top level, parametric in the table-build and hypertree constants -/

/-- `sign_execSim_fuel` with `HtSpecHyp` from `GcHtIface.HtSpecG` and `FinalGen` from `finalGen`. -/
theorem sign_execSim (sk : SecretKey) (msg : Message) (TS TC HS HC : Nat)
    (hTab : GcTable.TableBuildHyp (skSeedOf sk) TS TC) (hHt : GcHtIface.HtSpecG sk msg HS HC) (F : Nat)
    (hF : SIGN_STEPS TS HS SignFinal.FINAL_STEPS + 1 ≤ F) :
    ExecSim (SignRel (SIGN_CYCLES TC HC SignFinal.FINAL_CYCLES))
      (Riscv.execute signImage F (initialState submission .sign (sk, msg))) (signIdealRes sk msg) :=
  sign_execSim_fuel sk msg TS TC HS HC _ _ hTab (htSpecHyp_of sk msg HS HC hHt) finalGen F hF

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
    (hx : evalWithAnswerFn h (signIdealRes sk msg) = some x) : EncodableFull (mkOfRes x) := by
  unfold signIdealRes at hx
  simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery] at hx
  obtain ⟨r, fts, s1s, oths, auths, ctrs⟩ := x
  exact SignFinal.encodable_of_signTryLoopMemo h (skSeedOf sk) _ (topTable_canon h (skSeedOf sk)) _ msg _ _ _ _ hx

/-- **Fuel-parametric sign refinement, per oracle.** For every hash `h` and every machine fuel
    `F ≥ SIGN_STEPS TS HS FINAL_STEPS + 1` (table-build and hypertree specs assumed): the run's compressions and hash calls equal
    `signIdeal`'s exactly, its cycles are `≤ SIGN_CYCLES`, it fails iff `signIdeal` returns `none`, and on
    `some out` it succeeds with `out` in the `S_BYTES` signature buffer. `EncodableFull` is discharged per oracle. -/
theorem sign_eval_fuel (sk : SecretKey) (msg : Message) (TS TC HS HC : Nat)
    (hTab : GcTable.TableBuildHyp (skSeedOf sk) TS TC) (hHt : GcHtIface.HtSpecG sk msg HS HC) (F : Nat)
    (hF : SIGN_STEPS TS HS SignFinal.FINAL_STEPS + 1 ≤ F) (h : Hash) :
    (evalWithAnswerFn h (Riscv.execute signImage F (initialState submission .sign (sk, msg)))).compressions =
        qBlocks h (signIdeal (sk, msg)) ∧
      hashCalls h (Riscv.execute signImage F (initialState submission .sign (sk, msg))) =
        hashCalls h (signIdeal (sk, msg)) ∧
      (evalWithAnswerFn h (Riscv.execute signImage F (initialState submission .sign (sk, msg)))).cycles ≤
        SIGN_CYCLES TC HC SignFinal.FINAL_CYCLES ∧
      (evalWithAnswerFn h (signIdeal (sk, msg)) = none →
        (evalWithAnswerFn h (Riscv.execute signImage F (initialState submission .sign (sk, msg)))).exit = .failure) ∧
      (∀ out, evalWithAnswerFn h (signIdeal (sk, msg)) = some out →
        (evalWithAnswerFn h (Riscv.execute signImage F (initialState submission .sign (sk, msg)))).exit = .success ∧
        readBuffer (evalWithAnswerFn h (Riscv.execute signImage F (initialState submission .sign (sk, msg)))).state
          80 PUB_BYTES = PublicWire.compact out) := by
  have hsim := sign_execSim sk msg TS TC HS HC hTab hHt F hF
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

/-- Reference check with the table-build bounds `TTAB_STEPS = 23,010,000` / `TTAB_CYCLES = 130,950,000` and the
    pre-gate-carry hypertree bound `HT_CYCLES = 3,674,534,839` (used for both steps and cycles). -/
theorem sign_steps_fit_ref : SIGN_STEPS 23010000 3674534839 SignFinal.FINAL_STEPS + 1 ≤ CYCLE_LIMIT := by decide

theorem sign_cycles_fit_ref : SIGN_CYCLES 130950000 3674534839 SignFinal.FINAL_CYCLES < CYCLE_LIMIT := by decide

theorem sign_steps_mono {TS HS TS' HS' FK : Nat} (h1 : TS ≤ TS') (h2 : HS ≤ HS') :
    SIGN_STEPS TS HS FK ≤ SIGN_STEPS TS' HS' FK := by
  have he : EXS HS ≤ EXS HS' := by unfold EXS; omega
  have hl : LB HS M_FTS 0 ≤ LB HS' M_FTS 0 := by
    unfold LB; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ he) _
  unfold SIGN_STEPS; omega

theorem sign_cycles_mono {TC HC TC' HC' FC : Nat} (h1 : TC ≤ TC') (h2 : HC ≤ HC') :
    SIGN_CYCLES TC HC FC ≤ SIGN_CYCLES TC' HC' FC := by
  have he : EXC HC ≤ EXC HC' := by unfold EXC; omega
  have hl : LBC HC M_FTS 0 ≤ LBC HC' M_FTS 0 := by
    unfold LBC; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ he) _
  unfold SIGN_CYCLES; omega

/-- Any table-build / hypertree constants within the reference bounds fit `CYCLE_LIMIT`. -/
theorem sign_steps_lt_of {TS HS : Nat} (h1 : TS ≤ 23010000) (h2 : HS ≤ 3674534839) :
    SIGN_STEPS TS HS SignFinal.FINAL_STEPS + 1 ≤ CYCLE_LIMIT :=
  le_trans (Nat.add_le_add_right (sign_steps_mono h1 h2) 1) sign_steps_fit_ref

theorem sign_cycles_lt_of {TC HC : Nat} (h1 : TC ≤ 130950000) (h2 : HC ≤ 3674534839) :
    SIGN_CYCLES TC HC SignFinal.FINAL_CYCLES < CYCLE_LIMIT :=
  lt_of_le_of_lt (sign_cycles_mono h1 h2) sign_cycles_fit_ref

/-! ### The `Certificate` sign theorems, given the table-build and hypertree specs and the budget -/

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

private theorem publicProgram_sign (input : SecretKey × Message) :
    PublicScheme.publicProgram .sign input = (Option.map PublicWire.compact) <$> signIdeal input := rfl

theorem sign_output_of (TS TC HS HC : Nat) (hTab : ∀ skSeed, GcTable.TableBuildHyp skSeed TS TC)
    (hHt : ∀ sk msg, GcHtIface.HtSpecG sk msg HS HC)
    (hS : SIGN_STEPS TS HS SignFinal.FINAL_STEPS + 1 ≤ CYCLE_LIMIT)
    (hC : SIGN_CYCLES TC HC SignFinal.FINAL_CYCLES < CYCLE_LIMIT) (h : Hash)
    (input : Input submission.sizes .sign) :
    (evalWithAnswerFn h (submission.run .sign input)).output =
      evalWithAnswerFn h (PublicScheme.publicProgram .sign input) := by
  rcases input with ⟨sk, msg⟩
  obtain ⟨_, _, _, hnone, hsome⟩ := sign_eval_fuel sk msg TS TC HS HC (hTab _) (hHt sk msg) CYCLE_LIMIT hS h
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

theorem sign_compressions_of (TS TC HS HC : Nat) (hTab : ∀ skSeed, GcTable.TableBuildHyp skSeed TS TC)
    (hHt : ∀ sk msg, GcHtIface.HtSpecG sk msg HS HC)
    (hS : SIGN_STEPS TS HS SignFinal.FINAL_STEPS + 1 ≤ CYCLE_LIMIT)
    (hC : SIGN_CYCLES TC HC SignFinal.FINAL_CYCLES < CYCLE_LIMIT) (h : Hash)
    (input : Input submission.sizes .sign) :
    (evalWithAnswerFn h (submission.run .sign input)).compressions =
      compBlocks h (PublicScheme.publicProgram .sign input) := by
  rcases input with ⟨sk, msg⟩
  obtain ⟨hcomp, _, _, _, _⟩ := sign_eval_fuel sk msg TS TC HS HC (hTab _) (hHt sk msg) CYCLE_LIMIT hS h
  rw [run_sign_compressions h submission (sk, msg), show submission.image .sign = signImage from rfl, hcomp,
    PublicScheme.compBlocks_public_sign]
  exact qBlocks_eq_compBlocks' h _

theorem sign_calls_of (TS TC HS HC : Nat) (hTab : ∀ skSeed, GcTable.TableBuildHyp skSeed TS TC)
    (hHt : ∀ sk msg, GcHtIface.HtSpecG sk msg HS HC)
    (hS : SIGN_STEPS TS HS SignFinal.FINAL_STEPS + 1 ≤ CYCLE_LIMIT)
    (hC : SIGN_CYCLES TC HC SignFinal.FINAL_CYCLES < CYCLE_LIMIT) (h : Hash)
    (input : Input submission.sizes .sign) :
    Security.FiniteTable.calls h (PublicScheme.publicProgram .sign input) ≤
      Security.FiniteTable.calls h (submission.run .sign input) := by
  rcases input with ⟨sk, msg⟩
  obtain ⟨_, hcalls, _, _, _⟩ := sign_eval_fuel sk msg TS TC HS HC (hTab _) (hHt sk msg) CYCLE_LIMIT hS h
  have e : Security.FiniteTable.calls h (PublicScheme.publicProgram .sign (sk, msg)) =
      Security.FiniteTable.calls h (signIdeal (sk, msg)) :=
    Security.FiniteTable.calls_map h (Option.map PublicWire.compact) (signIdeal (sk, msg))
  rw [e, calls_eq_hashCalls', calls_run_sign h submission (sk, msg),
    show submission.image .sign = signImage from rfl, hcalls]

theorem sign_termination_of (TS TC HS HC : Nat) (hTab : ∀ skSeed, GcTable.TableBuildHyp skSeed TS TC)
    (hHt : ∀ sk msg, GcHtIface.HtSpecG sk msg HS HC)
    (hS : SIGN_STEPS TS HS SignFinal.FINAL_STEPS + 1 ≤ CYCLE_LIMIT)
    (hC : SIGN_CYCLES TC HC SignFinal.FINAL_CYCLES < CYCLE_LIMIT) (h : Hash)
    (input : Input submission.sizes .sign) :
    (evalWithAnswerFn h (submission.run .sign input)).cycles < CYCLE_LIMIT := by
  rcases input with ⟨sk, msg⟩
  obtain ⟨_, _, hcyc, _, _⟩ := sign_eval_fuel sk msg TS TC HS HC (hTab _) (hHt sk msg) CYCLE_LIMIT hS h
  rw [run_sign_cycles h submission (sk, msg), show submission.image .sign = signImage from rfl]
  exact lt_of_le_of_lt hcyc hC

end ShrincsGolfCandidate.Bgs4.Machine.SignProof
