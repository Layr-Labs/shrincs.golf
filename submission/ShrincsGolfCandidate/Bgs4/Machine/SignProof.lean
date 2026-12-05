import ShrincsGolfCandidate.Bgs4.Machine.SignTrial
import ShrincsGolfCandidate.Bgs4.Machine.SignPackGen
import ShrincsGolfCandidate.Bgs4.Machine.SignHt
import ShrincsGolfCandidate.Bgs4.Security.FiniteTable

/-!
# `S = 2,889 B` signer: top-level lockstep simulation (`SignProof.lean`)

`sign_execSim_fuel`: for every machine fuel `F ≥ SIGN_STEPS HS FK + 1`, `Riscv.execute signImage F (initialState …)`
lockstep-simulates `signIdealRes sk msg` (the `2,889 B` generalized-carry + EXT-11 memoized `signIdeal` before its
final `encodeSig ∘ carryCompress` map): equal compressions and calls on every oracle path, failure iff the ideal
returns `none`, and on `some x` the signature buffer equals `encodeSig (carryCompress (mkOfRes x))` whenever
`EncodableFull (mkOfRes x)` (discharged per oracle by `encodableFull_of_signIdealRes`).

Under SIGN-CAP (`REJ_CAP = 14`, `M_FTS = 2^25`), `SIGN_CYCLES < CYCLE_LIMIT = 2^36` (`sign_cycles_lt`), yielding the
four unconditional `Certificate` theorems (`sign_output`, `sign_compressions`, `sign_calls`, `sign_termination`).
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

/-- `signIdeal` before the final `encodeSig ∘ carryCompress` map. -/
def signIdealRes (sk : SecretKey) (msg : Message) : OracleComp HashSpec (Option SignRes) := do
  let t3 ← precomputeT3M (skSeedOf sk)
  let rAns ← hQuery (wirePrfMsg (skPrfOf sk) msg)
  signTryLoopMemo (skSeedOf sk) t3 (rOfAns rAns) msg M_FTS 0 MemoPR.empty 0

def mkOfRes : SignRes → ParsedSig
  | (r, fts, (s1s, oths, auths, ctrs)) => mkParsedSig r fts s1s oths auths ctrs

def outOf : Option SignRes → Option (Bytes S_BYTES)
  | none => none
  | some x => some (encodeSig (carryCompress (mkOfRes x)))

theorem signIdeal_eq (sk : SecretKey) (msg : Message) :
    signIdeal (sk, msg) = (signIdealRes sk msg >>= fun res => pure (outOf res)) := by
  unfold signIdeal signIdealRes
  simp only [bind_assoc]
  congr 1; funext t3
  congr 1; funext rAns
  congr 1; funext res
  rcases res with _ | ⟨r, fts, s1s, oths, auths, ctrs⟩ <;> rfl

theorem signIdealRes_eq_start (sk : SecretKey) (msg : Message) :
    signIdealRes sk msg =
      ((do let t3 ← precomputeT3M (skSeedOf sk)
           let ans ← hQuery (wirePrfMsg (skPrfOf sk) msg)
           pure (t3, ans)) >>= fun p =>
        signTryLoopMemo (skSeedOf sk) p.1 (rOfAns p.2) msg M_FTS 0 MemoPR.empty 0) := by
  unfold signIdealRes
  simp only [bind_assoc, pure_bind]

/-- The `EncodableFull`-independent end of the signer (`call pack_sig` + halt), for in-range counters and ANY wire
    nodes in `NARR`: the halting `ecall` is reached after exactly `FK` steps, and the buffer is
    `encodeSig (carryCompress _)` when the full view is `EncodableFull`. Discharged by `finalGen`. -/
def FinalGen (FK FC : Nat) : Prop :=
  ∀ (s : MachineState) (ctrs : List Nat) (r : RVal) (fts s1s oths auths : List Node), s.pc = 0x1510#64 →
    TablesAndCtrs.HtParamsTableAt s → s.getReg .x2 = WOTS_DP_BASE →
    (∀ l : Fin D_LAYERS, s.getMem (SigCodec.ctrW l.val) = BitVec.ofNat 64 (ctrs.getD l.val 0)) →
    (∀ l : Fin D_LAYERS, ctrs.getD l.val 0 < htMaxCtr l.val) →
    BgsTree.NarrSigAt s (mkParsedSig r fts s1s oths auths ctrs) →
    ∃ t, Steps signImage s FK FC t ∧ fetch signImage t = some (.base .ECALL) ∧ t.getReg .x5 = 1#64 ∧
      t.getReg .x10 = 0#64 ∧
      (EncodableFull (mkParsedSig r fts s1s oths auths ctrs) →
        readBuffer t 80 S_BYTES = encodeSig (carryCompress (mkParsedSig r fts s1s oths auths ctrs)))

/-- **`FinalGen` holds** with the exact final-phase constants: `SignPackGen.final_halts` gives the halting run on any
    wire nodes, and by determinism it is `SignFinal.final_spec`'s run whenever the full view is `EncodableFull`. -/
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
    (EncodableFull (mkOfRes x) → readBuffer e.state 80 S_BYTES = encodeSig (carryCompress (mkOfRes x))))

/-- SIGN-CAP budget: entry (`precompute_t3`), `M_FTS` cheap trials and at most `REJ_CAP + 1` expensive attempts (`LB`),
    pack + halt. -/
def SIGN_STEPS (HS FK : Nat) : Nat := START_STEPS + LB HS M_FTS 0 + (FK + 2)
def SIGN_CYCLES (HC FC : Nat) : Nat := START_CYCLES + LBC HC M_FTS 0 + (FC + 2) + 1

theorem sign_execSim_fuel (sk : SecretKey) (msg : Message) (HS HC FK FC : Nat)
    (hHt : ∀ t3, HtSpecHyp sk msg t3 HS HC) (hFin : FinalGen FK FC) (F : Nat) (hF : SIGN_STEPS HS FK + 1 ≤ F) :
    ExecSim (SignRel (SIGN_CYCLES HC FC))
      (Riscv.execute signImage F (initialState submission .sign (sk, msg))) (signIdealRes sk msg) := by
  have hS := start_spec sk msg
  have hL : SimRun signImage (initialState submission .sign (sk, msg)) (signIdealRes sk msg)
      (START_STEPS + LB HS M_FTS 0)
      (fun t res c => (∃ t3, LoopGood sk msg t3 t res) ∧ c.steps ≤ START_STEPS + LB HS M_FTS 0 ∧
        c.cycles ≤ START_CYCLES + LBC HC M_FTS 0) := by
    rw [signIdealRes_eq_start]
    refine (SimRun.bind hS (m₂ := LB HS M_FTS 0)
      (P₂ := fun _ _ _ (t : MachineState) (res : Option SignRes) (c : ExecCost) =>
        (∃ t3, LoopGood sk msg t3 t res) ∧ c.steps ≤ LB HS M_FTS 0 ∧ c.cycles ≤ LBC HC M_FTS 0)
      (fun t p _ hP _ => ?_)).conseq le_rfl ?_
    · obtain ⟨t3, ans⟩ := p
      obtain ⟨hpc, hstat, hmemo, hcnt, hr, hx19, hx18, hx20, hx21, hbuf, _⟩ := hP
      exact (loop_core sk msg t3 (rOfAns ans) HS HC (hHt t3) M_FTS 0 MemoPR.empty 0 t (by simp) (Nat.zero_le _)
        (by unfold Next; rw [if_pos (by decide)]; exact ⟨⟨hpc, hstat, hmemo, hr, hx19, hx18, hx20, hx21, hbuf⟩, hcnt⟩)).conseq
        le_rfl (fun _ _ _ ⟨hg, hs, hc⟩ _ => ⟨⟨t3, hg⟩, hs, hc⟩)
    · rintro t res c ⟨t₁, a, c₁, c₂, ⟨_, _, _, _, _, _, _, _, _, _, hcs, hcc⟩, _, ⟨hg, hs2, hc2⟩, _, rfl⟩ _
      exact ⟨hg, by simp only [ExecCost.add]; omega, by simp only [ExecCost.add]; omega⟩
  have hT := SimRun.then_steps_var (M := FK + 2)
    (Q := fun (u : MachineState) (res : Option SignRes) (c : ExecCost) =>
      fetch signImage u = some (.base .ECALL) ∧ u.getReg .x5 = 1#64 ∧
      (res = none → u.getReg .x10 = 1#64) ∧
      (∀ x, res = some x → u.getReg .x10 = 0#64 ∧
        (EncodableFull (mkOfRes x) → readBuffer u 80 S_BYTES = encodeSig (carryCompress (mkOfRes x)))) ∧
      c.cycles ≤ START_CYCLES + LBC HC M_FTS 0 + (FC + 2)) hL ?_
  · refine SimRun.halt hT (by unfold SIGN_STEPS at hF; exact hF) ?_
    rintro t res c ⟨hf, hx5, hnone, hsome, hcy⟩ _
    refine ⟨hf, hx5, rfl, by show c.cycles + 1 ≤ SIGN_CYCLES HC FC; unfold SIGN_CYCLES; omega, ?_, ?_⟩
    · intro h0; rw [hnone h0]; simp
    · intro x hx; obtain ⟨h10, henc⟩ := hsome x hx; exact ⟨by rw [h10]; simp, henc⟩
  · rintro t res c ⟨⟨t3, hg⟩, hcs, hcc⟩ _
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

/-! ### The hypertree hypothesis, discharged by `SignHt.ht_spec` -/

theorem keep_outside_htMem (a : Word) (h : KeepRegion a) :
    (∀ rng ∈ SignHt.htMem, a.toNat < rng.1 ∨ rng.2 ≤ a.toNat) ∧
    (0x3000 ≤ a.toNat ∧ a.toNat < 0x46a0 →
      (a.toNat - 0x3000) % 32 = 0 ∨ (a.toNat - 0x3000) % 32 = 8 ∨ (a.toNat - 0x3000) % 32 = 16) := by
  unfold KeepRegion at h
  rcases h with h1 | h2 | ⟨j, k, hj, hk, rfl⟩
  · refine ⟨fun rng hr => ?_, fun hN => by omega⟩
    simp only [SignHt.htMem, SignHt.narrRng, DATA_LO, List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only; omega)
  · refine ⟨fun rng hr => ?_, fun hN => by omega⟩
    simp only [SignHt.htMem, SignHt.narrRng, DATA_LO, List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only; omega)
  · have hjN : j < N_NARR := by unfold N_NARR; omega
    have hk32 : k < 32 := by rcases hk with rfl | rfl | rfl <;> decide
    have htn := Base.narrW_toNat hjN hk32
    refine ⟨fun rng hr => ?_, fun _ => by rw [htn]; rcases hk with rfl | rfl | rfl <;> omega⟩
    simp only [SignHt.htMem, SignHt.narrRng, DATA_LO, List.mem_cons, List.mem_nil_iff, or_false] at hr
    rw [htn]
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (dsimp only; rcases hk with rfl | rfl | rfl <;> omega)

theorem htSpecHyp (sk : SecretKey) (msg : Message) (t3 : Nat → Nat → Node) :
    HtSpecHyp sk msg t3 SignHt.HT_STEPS SignHt.HT_CYCLES := by
  intro s pos cur hpc hstat htp hpos hch
  refine (SignHt.ht_spec sk msg t3 pos cur hpos s hpc hstat htp hch).conseq le_rfl ?_
  rintro t res c ⟨⟨hstat', hmem, _, hres⟩, hcs, hcc⟩ _
  refine ⟨?_, hstat', fun a ha => have hko := keep_outside_htMem a ha; hmem a hko.1 hko.2, hcs, hcc⟩
  rcases res with l | ⟨s1s, oths, auths, ctrs⟩
  · exact hres
  · obtain ⟨hpc', h1, h2, h3, h4, hs1, hoth, hauth, hctr⟩ := hres
    exact ⟨hpc', ⟨⟨h1, h2, h3, h4⟩, hs1, hoth, hauth, fun l hl => by rw [SignHt.ctrs_cell l]; exact hctr l hl⟩⟩

/-! ### The top level with the hypertree phase discharged, and the per-oracle consequences -/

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

theorem encodableFull_of_signIdealRes (h : Hash) (sk : SecretKey) (msg : Message) (x : SignRes)
    (hx : evalWithAnswerFn h (signIdealRes sk msg) = some x) : EncodableFull (mkOfRes x) := by
  unfold signIdealRes at hx
  rw [evalWithAnswerFn_bind, evalWithAnswerFn_precomputeT3M_eq, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery] at hx
  obtain ⟨r, fts, s1s, oths, auths, ctrs⟩ := x
  obtain ⟨_, gd, _, _, hfts, hht⟩ :=
    evalWithAnswerFn_signTryLoopMemo_some h (skSeedOf sk) _ msg M_FTS 0 MemoPR.empty 0
      (memoSound_empty h _) _ hx
  dsimp only at hfts hht
  have hftsSpec := evalWithAnswerFn_bgsSignFtsM_spec h (skSeedOf sk) gd
  obtain ⟨_, _, _, _, _, _, _, _, hR1, hRo, hRa, hRc, _, _⟩ :=
    signHtLoop_spec h (skSeedOf sk) _ rfl D_LAYERS gd.pos.toNat
      (evalWithAnswerFn h (bgsSignFtsM (skSeedOf sk) gd)).1 [] [] [] [] _ le_rfl
      gd.inRange (by simp [D_LAYERS]) (by simp [D_LAYERS, htOthBase]) (by simp [D_LAYERS, htAuthBase])
      (by simp [D_LAYERS]) hht
  refine ⟨fun l => hRc (fun i hi => absurd hi (by simp)) l.val l.isLt, fun k => ?_, fun k => ?_, fun k => ?_⟩
  · show InStep1 (if k.val < 8 then fts.getD (bgsLayerSigBase k.val + 6) 0 else s1s.getD (k.val - 8) 0)
    have hk := k.isLt; unfold STEP1_SLOTS at hk
    split_ifs with hk8
    · rw [hfts]; exact hftsSpec.2.2.2.1 _ (by unfold bgsLayerSigBase BGS_R BGS_L; omega)
    · exact hR1 (fun i hi => absurd hi (by simp)) _ (by unfold D_LAYERS; omega)
  · show InChain (if k.val < 48 then fts.getD (bgsLayerSigBase (k.val / 6) + k.val % 6) 0
      else oths.getD (k.val - 48) 0)
    have hk := k.isLt; unfold CHAIN_SLOTS at hk
    split_ifs with hk48
    · rw [hfts]
      exact hftsSpec.2.2.1 _ (by unfold bgsLayerSigBase BGS_R BGS_L; omega)
        (by unfold bgsLayerSigBase BGS_R BGS_L; omega)
    · exact hRo (fun i hi => absurd hi (by simp)) _ (by omega)
  · show InMerkle (if k.val < 3 then fts.getD (56 + k.val) 0 else auths.getD (k.val - 3) 0)
    have hk := k.isLt; unfold MERKLE_SLOTS at hk
    split_ifs with hk3
    · rw [hfts]; exact hftsSpec.2.2.2.2.1 _ (by omega) (by omega)
    · exact hRa (fun i hi => absurd hi (by simp)) _ (by omega)

/-- **Fuel-parametric sign refinement, per oracle.** For every hash `h` and every machine fuel
    `F ≥ SIGN_STEPS HT_STEPS FK + 1` (`FinalGen FK FC` assumed): the run's compressions and hash calls equal
    `signIdeal`'s exactly, its cycles are `≤ SIGN_CYCLES`, it fails iff `signIdeal` returns `none`, and on
    `some out` it succeeds with `out` in the 2,889-byte signature buffer. `EncodableFull` is discharged per oracle. -/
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
          80 S_BYTES = out) := by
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
      exact ⟨hexit, hbuf (encodableFull_of_signIdealRes h sk msg x hr)⟩

/-! ### SIGN-CAP: the budget fits `CYCLE_LIMIT = 2^36` -/

theorem sign_steps_lt : SIGN_STEPS SignHt.HT_STEPS SignFinal.FINAL_STEPS + 1 ≤ CYCLE_LIMIT := by decide

theorem sign_cycles_lt : SIGN_CYCLES SignHt.HT_CYCLES SignFinal.FINAL_CYCLES < CYCLE_LIMIT := by decide

/-! ### The `Certificate` sign theorems (given the pack-on-any-`NARR` fact `FinalGen`) -/

private theorem calls_eq_hashCalls' {α : Type} (h : Hash) (p : OracleComp HashSpec α) :
    Security.FiniteTable.calls h p = hashCalls h p := rfl

private theorem qBlocks_eq_compBlocks' {α : Type} (h : Hash) (p : OracleComp HashSpec α) :
    qBlocks h p = compBlocks h p := rfl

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

theorem sign_output_of (hFin : FinalGen SignFinal.FINAL_STEPS SignFinal.FINAL_CYCLES) (h : Hash)
    (input : Input submission.sizes .sign) :
    (evalWithAnswerFn h (submission.run .sign input)).output = evalWithAnswerFn h (idealProgram .sign input) := by
  rcases input with ⟨sk, msg⟩
  obtain ⟨_, _, _, hnone, hsome⟩ := sign_eval_fuel sk msg _ _ hFin CYCLE_LIMIT sign_steps_lt h
  rw [run_sign_output h submission (sk, msg), show submission.image .sign = signImage from rfl, idealProgram_sign]
  cases hI : evalWithAnswerFn h (signIdeal (sk, msg)) with
  | none => rw [hnone hI, if_neg (by decide)]; exact hI.symm
  | some out =>
    obtain ⟨hex, hbuf⟩ := hsome out hI
    rw [hex, if_pos rfl]
    exact (congrArg some hbuf).trans hI.symm

theorem sign_compressions_of (hFin : FinalGen SignFinal.FINAL_STEPS SignFinal.FINAL_CYCLES) (h : Hash)
    (input : Input submission.sizes .sign) :
    (evalWithAnswerFn h (submission.run .sign input)).compressions = compBlocks h (idealProgram .sign input) := by
  rcases input with ⟨sk, msg⟩
  obtain ⟨hcomp, _, _, _, _⟩ := sign_eval_fuel sk msg _ _ hFin CYCLE_LIMIT sign_steps_lt h
  rw [run_sign_compressions h submission (sk, msg), show submission.image .sign = signImage from rfl, hcomp,
    idealProgram_sign]
  exact qBlocks_eq_compBlocks' h _

theorem sign_calls_of (hFin : FinalGen SignFinal.FINAL_STEPS SignFinal.FINAL_CYCLES) (h : Hash)
    (input : Input submission.sizes .sign) :
    Security.FiniteTable.calls h (idealProgram .sign input) ≤ Security.FiniteTable.calls h (submission.run .sign input) := by
  rcases input with ⟨sk, msg⟩
  obtain ⟨_, hcalls, _, _, _⟩ := sign_eval_fuel sk msg _ _ hFin CYCLE_LIMIT sign_steps_lt h
  rw [calls_eq_hashCalls', idealProgram_sign, calls_run_sign h submission (sk, msg),
    show submission.image .sign = signImage from rfl, hcalls]
  exact le_rfl

theorem sign_termination_of (hFin : FinalGen SignFinal.FINAL_STEPS SignFinal.FINAL_CYCLES) (h : Hash)
    (input : Input submission.sizes .sign) :
    (evalWithAnswerFn h (submission.run .sign input)).cycles < CYCLE_LIMIT := by
  rcases input with ⟨sk, msg⟩
  obtain ⟨_, _, hcyc, _, _⟩ := sign_eval_fuel sk msg _ _ hFin CYCLE_LIMIT sign_steps_lt h
  rw [run_sign_cycles h submission (sk, msg), show submission.image .sign = signImage from rfl]
  exact lt_of_le_of_lt hcyc sign_cycles_lt

/-! ### The four `Certificate` sign theorems (unconditional) -/

theorem sign_output (h : Hash) (input : Input submission.sizes .sign) :
    (evalWithAnswerFn h (submission.run .sign input)).output = evalWithAnswerFn h (idealProgram .sign input) :=
  sign_output_of finalGen h input

theorem sign_compressions (h : Hash) (input : Input submission.sizes .sign) :
    (evalWithAnswerFn h (submission.run .sign input)).compressions = compBlocks h (idealProgram .sign input) :=
  sign_compressions_of finalGen h input

theorem sign_calls (h : Hash) (input : Input submission.sizes .sign) :
    Security.FiniteTable.calls h (idealProgram .sign input) ≤ Security.FiniteTable.calls h (submission.run .sign input) :=
  sign_calls_of finalGen h input

theorem sign_termination (h : Hash) (input : Input submission.sizes .sign) :
    (evalWithAnswerFn h (submission.run .sign input)).cycles < CYCLE_LIMIT :=
  sign_termination_of finalGen h input

end ShrincsGolfCandidate.Bgs4.Machine.SignProof
