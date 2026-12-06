import ShrincsGolfCandidate.Bgs4.Machine.SignTrial
import ShrincsGolfCandidate.Bgs4.Machine.GcTable

/-!
# Gate-carry signer on the base tree (`S = 2,880 B`): the parametric sign refinement (`SignProofG.lean`)

`signIdealResG sk msg` is the gc `signIdeal` before its final encoding map: `PRF_msg`, the top table
`tbl ← topTableM` (built once, before the trial loop: the `ttab` stub at sign word `30`), then the gc trial loop
`signTryLoopMemo skSeed tbl` (acceptance `decodeHMsgT tbl` = the original gate test on `gateXor (gateTgt tbl pos) ans`; layer `3`
reads its auth path from `tbl`).

`sign_execSim_fuel`: for every machine fuel `F ≥ SIGN_STEPS TS HS FK + 1`, the machine lockstep-simulates
`signIdealResG sk msg` (equal compressions and calls on every oracle path, failure iff `none`), given
* `GcTable.TableBuildHyp (skSeedOf sk) TS TC` (the `ttab` stub, `GcTableProof.tableBuild_spec`),
* `SignTrial.HtSpecHyp sk msg HS HC` (the hypertree phase with the layer-`3` table reads, `SignHt.ht_specG`),
* `FinalGenG out E FK FC` (pack + halt, discharged by `SignFinal.finalGenG` in `SignFinalG`; `out` / `E` are the transmitted encoding and the
  encodability predicate of `signIdeal`, e.g. `PublicWire.compact ∘ encodeSig ∘ gcStripSig`).

The budget: `SIGN_STEPS` / `SIGN_CYCLES` charge `TRS = TRIAL_STEPS + 7 = 106` per cheap trial (`2^25` of them), at most
`REJ_CAP + 1 = 15` expensive attempts, the table build once, and the pack phase.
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

/-- The gc `signIdeal` before its final encoding map. -/
def signIdealResG (sk : SecretKey) (msg : Message) : OracleComp HashSpec (Option SignRes) := do
  let rAns ← hQuery (wirePrfMsg (skPrfOf sk) msg)
  let tbl ← topTableM (skSeedOf sk)
  signTryLoopMemo (skSeedOf sk) tbl (rOfAns rAns) msg M_FTS 0 MemoPR.empty 0

def mkOfRes : SignRes → ParsedSig
  | (r, fts, (s1s, oths, auths, ctrs)) => mkParsedSig r fts s1s oths auths ctrs

/-- Pack + halt interface (discharged by `SignFinal.finalGenG`), parametric in the transmitted output `out` and the encodability
    predicate `E` of `signIdeal`: from `call pack_sig` (`0x14a0`) with the signature nodes in `NARR`
    and the reduced counters in `CTRS`, the halting `ecall` is reached after exactly `FK` steps, and the buffer is
    `out p` whenever `E p`. -/
def FinalGenG (out : ParsedSig → Bytes PUB_BYTES) (E : ParsedSig → Prop) (FK FC : Nat) : Prop :=
  ∀ (s : MachineState) (ctrs : List Nat) (r : RVal) (fts s1s oths auths : List Node), s.pc = 0x14a0#64 →
    TablesAndCtrs.HtParamsTableAt s → s.getReg .x2 = SEL_BASE →
    NarrAt s 13 (r.setWidth 129) → fts.length = 58 → (∀ k, k < 58 → NarrAt s (BgsTree.narrOfBgs k) (fts.getD k 0)) →
    HtOut s1s oths auths ctrs s →
    ∃ t, Steps signImage s FK FC t ∧ fetch signImage t = some (.base .ECALL) ∧ t.getReg .x5 = 1#64 ∧
      t.getReg .x10 = 0#64 ∧
      (E (mkParsedSig r fts s1s oths auths ctrs) → readBuffer t 80 PUB_BYTES = out (mkParsedSig r fts s1s oths auths ctrs))

/-- The relation the machine run satisfies against `signIdealResG`. -/
def SignRelG (out : ParsedSig → Bytes PUB_BYTES) (E : ParsedSig → Prop) (B : Nat) (e : Execution)
    (res : Option SignRes) (blks _calls : Nat) : Prop :=
  e.compressions = blks ∧ e.cycles ≤ B ∧
  (res = none → e.exit = .failure) ∧
  (∀ x, res = some x → e.exit = .success ∧ (E (mkOfRes x) → readBuffer e.state 80 PUB_BYTES = out (mkOfRes x)))

/-- SIGN-CAP budget (gate carry): entry, the top-table build (`TS`), the start tail (`14`), `M_FTS` cheap trials and at
    most `REJ_CAP + 1` expensive attempts (`LB`), pack + halt. -/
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

theorem sign_execSim_fuel (sk : SecretKey) (msg : Message) (out : ParsedSig → Bytes PUB_BYTES) (E : ParsedSig → Prop)
    (TS TC HS HC FK FC : Nat) (hTab : GcTable.TableBuildHyp (skSeedOf sk) TS TC) (hHt : HtSpecHyp sk msg HS HC)
    (hFin : FinalGenG out E FK FC) (F : Nat) (hF : SIGN_STEPS TS HS FK + 1 ≤ F) :
    ExecSim (SignRelG out E (SIGN_CYCLES TC HC FC))
      (Riscv.execute signImage F (initialState submission .sign (sk, msg))) (signIdealResG sk msg) := by
  have hS := start_spec sk msg
  have hL : SimRun signImage (initialState submission .sign (sk, msg)) (signIdealResG sk msg)
      (START_STEPS + (TS + (14 + LB HS M_FTS 0)))
      (fun t res c => LoopGood sk msg t res ∧ c.steps ≤ START_STEPS + (TS + (14 + LB HS M_FTS 0)) ∧
        c.cycles ≤ START_CYCLES + (TC + (14 + LBC HC M_FTS 0))) := by
    unfold signIdealResG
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
        (E (mkOfRes x) → readBuffer u 80 PUB_BYTES = out (mkOfRes x))) ∧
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
      obtain ⟨u, hst, hf, h5, h10, hbuf⟩ := hFin t ctrs r fts s1s oths auths hpc hstat.ht hstat.sp hR hfl hfts hout
      refine ⟨FK, FC, u, by omega, hst, ⟨hf, h5, fun h => (by cases h), fun x' hx' => ?_, ?_⟩⟩
      · cases hx'
        exact ⟨h10, hbuf⟩
      · simp only [ExecCost.add]; omega

/-! ### The `signIdeal` is `signIdealResG` followed by the gc encoding -/

/-- The transmitted signature of a result: `encodeSig (gcStripSig …)` (`signIdeal`). -/
def outOf : Option SignRes → Option (Bytes S_BYTES)
  | none => none
  | some x => some (encodeSig (gcStripSig (mkOfRes x)))

theorem signIdeal_eq (sk : SecretKey) (msg : Message) :
    signIdeal (sk, msg) = (signIdealResG sk msg >>= fun res => pure (outOf res)) := by
  unfold signIdeal signIdealResG
  simp only [bind_assoc]
  refine bind_congr fun rAns => bind_congr fun tbl => bind_congr fun res => ?_
  rcases res with _ | ⟨r, fts, s1s, oths, auths, ctrs⟩ <;> rfl

/-! ### SIGN-CAP: monotonicity of the budget (the concrete constants close by `decide` in `SignProofGC`) -/

theorem sign_steps_mono {TS HS FK TS' HS' FK' : Nat} (h1 : TS ≤ TS') (h2 : HS ≤ HS') (h3 : FK ≤ FK') :
    SIGN_STEPS TS HS FK ≤ SIGN_STEPS TS' HS' FK' := by
  have he : EXS HS ≤ EXS HS' := by unfold EXS; omega
  have hl : LB HS M_FTS 0 ≤ LB HS' M_FTS 0 := by
    unfold LB; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ he) _
  unfold SIGN_STEPS; omega

theorem sign_cycles_mono {TC HC FC TC' HC' FC' : Nat} (h1 : TC ≤ TC') (h2 : HC ≤ HC') (h3 : FC ≤ FC') :
    SIGN_CYCLES TC HC FC ≤ SIGN_CYCLES TC' HC' FC' := by
  have he : EXC HC ≤ EXC HC' := by unfold EXC; omega
  have hl : LBC HC M_FTS 0 ≤ LBC HC' M_FTS 0 := by
    unfold LBC; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ he) _
  unfold SIGN_CYCLES; omega

end ShrincsGolfCandidate.Bgs4.Machine.SignProof
