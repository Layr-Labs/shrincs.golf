-- Modified 2026-12-15 (second follow-up entry): cost constants raised for the interpreted seed row loop.
-- Modified 2026-12-15 (third follow-up entry): owner cost constants updated for the interpreted climb loop.
-- Modified 2026-12-15 (follow-up entry on PR 940): the unused 32-bit store handler and the dead boot store of the signer interpreter removed;
-- handler indices, native addresses and sizes updated.
import ShrincsGolfCandidate.Match.Machine.SignTop
import ShrincsGolfCandidate.Match.Machine.SparseTree
import ShrincsGolfCandidate.Match.Machine.SgGen
import ShrincsGolfCandidate.Match.Machine.SgTryNat

/-!
# Certified Hybrid Sign Bytecode VM Top-Level Proof (`SgHybTop.lean`)

Wires together:
- `SgVmBoot.sg_boot_unpack` (uncompressed `sgUopsOpt` from `10,988 B` `emuSignImage`)
- `SgGen.sg_boot_to_start1` (cold VM reconstruction of `r0/r1/r14/msWords/mt/roWords`)
- `SgTreeHyb.htTreeSparse_top` + `SgTreeHyb.htTreeU_top` (`NAT_poly_at` + `NAT_mulmod` + `NAT_cf_limbs` + `NAT_run_chain` + `NAT_run_fold`)
- `FtsSignP.bgsSign_top` (interpreted climb loop calling `NAT_run_chain`, `NAT_hash_merge_m` + `NAT_hout_nodem`)
- `SparseTree.htSign_top` (cold retry/lookup/screen/reopen/pack)
- `SgTryNat.hyb_try_loop` (`NAT_try_loop` at `≤ 220` cyc/iter)
- `SignTopLoop.att_run_top` & `SignTop.body_run_top`

Exports in `ShrincsGolfCandidate.S2769.Machine`:
- `SgVm.emuSignImage : Image`
- `SgVm.emu_sign_byteSize : SgVm.emuSignImage.byteSize = 10988`
- `emu_sign_all_of`: generic `ProgOkP layout69 img .sign` given `MsSpec3Top`, `MsUTop`, `MsUFSpecTopAt`, and `< CYCLE_LIMIT` arithmetic!
-/

namespace ShrincsGolfCandidate.S2769.Machine

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud ShrincsGolfCandidate.S2769.Top
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2769.Machine.SgVm
open ShrincsGolfCandidate.S2769.Machine.HybridSafe

set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

/-! ### 1. Boot-state memory & combinator helpers -/

private theorem topRun_inv {g : MachineState} {α : Type} {ideal : OracleComp HashSpec α} {M : Nat}
    {P : MachineState → α → ExecCost → Prop} {Q : α → Prop}
    (hr : TopRun g ideal M P) (hQ : PathInv Q ideal) :
    TopRun g ideal M (fun g' a c => P g' a c ∧ Q a) := fun h hm =>
  ((hr h hm).inv hQ).conseq le_rfl fun _ _ _ ⟨⟨g', hm', hp⟩, hq⟩ _ => ⟨g', hm', hp, hq⟩

/-- Dynamic-step sequential bind for `TopRun`: charges only actual steps `c₁.steps` taken by `ideal₁`,
    preventing `O(REJ_CAP * M_FTS)` fuel blowup across loop retries. -/
private theorem topRun_bind_dyn {g : MachineState} {α β : Type}
    {ideal₁ : OracleComp HashSpec α} {ideal₂ : α → OracleComp HashSpec β}
    {m₁ M : Nat} {P₁ : MachineState → α → ExecCost → Prop} {Q : MachineState → β → ExecCost → Prop}
    (h₁ : TopRun g ideal₁ m₁ P₁) (hm : m₁ ≤ M)
    (h₂ : ∀ g1 a c₁, P₁ g1 a c₁ → c₁.steps ≤ m₁ →
      ∃ m₂, c₁.steps + m₂ ≤ M ∧ TopRun g1 (ideal₂ a) m₂ (fun u b c₂ => Q u b (c₁.add c₂))) :
    TopRun g (ideal₁ >>= ideal₂) M Q := by
  intro h hm0 fuel hfuel γ cont R hcont
  rw [bind_assoc]
  apply h₁ h hm0 fuel (Nat.le_trans hm hfuel) (fun a => ideal₂ a >>= cont) R
  intro h1 a c₁ ⟨⟨g1, hm1, hp1⟩, hOut1⟩ hst1
  obtain ⟨m₂, hsum, hr2⟩ := h₂ g1 a c₁ hp1 hst1
  apply hr2 h1 hm1 (fuel - c₁.steps) (by omega) cont
    (fun e b tailBlks tailCalls =>
      R (e.charge c₁.cycles c₁.blocks) b (c₁.blocks + tailBlks) (c₁.calls + tailCalls))
  intro h2 b c₂ ⟨⟨g2, hm2, hq2⟩, hOut2⟩ hst2
  have hc := hcont h2 b (c₁.add c₂) ⟨⟨g2, hm2, hq2⟩, Out.bind hOut1 hOut2⟩ (by simp only [ExecCost.add]; omega)
  have hsub : fuel - c₁.steps - c₂.steps = fuel - (c₁.add c₂).steps := by
    simp only [ExecCost.add]; omega
  rw [hsub]
  refine ExecSim.conseq hc fun e x blks calls hR => ?_
  have hch : (e.charge c₂.cycles c₂.blocks).charge c₁.cycles c₁.blocks =
      e.charge (c₁.add c₂).cycles (c₁.add c₂).blocks := by
    simp [Execution.charge, ExecCost.add, Nat.add_left_comm, Nat.add_comm]
  rw [hch]
  simpa [ExecCost.add, Nat.add_assoc] using hR

private theorem pathInv_true {α : Type} (oa : OracleComp HashSpec α) : PathInv (fun _ => True) oa := by
  induction oa using OracleComp.inductionOn with
  | pure _ => trivial
  | query_bind _ _ ih => exact ih

private theorem scanLoopS_free (t3 : Scheme.Top) (msg : Message) (r0 : MRVal) (cache : PrefixCache) :
    ∀ fuel trial, PathInv
      (fun res => ∀ trial' fuel' ans gd, res = some (trial', fuel', ans, gd) → cache.banned gd.pos = false)
      (SgTryNat.scanLoopS t3 msg r0 cache fuel trial)
  | 0, _ => fun _ _ _ _ h => by cases h
  | fuel + 1, trial => by
    unfold SgTryNat.scanLoopS
    refine PathInv.bind (pathInv_true _) fun ans _ => ?_
    cases hd : decodeHMsgTarget (SgTop.tgt t3) ans with
    | none => exact scanLoopS_free t3 msg r0 cache fuel (trial + 1)
    | some gd =>
      dsimp only
      by_cases hb : cache.banned gd.pos = true
      · rw [if_pos hb]; exact scanLoopS_free t3 msg r0 cache fuel (trial + 1)
      · rw [if_neg hb]
        intro _ _ _ _ h; cases h
        cases hcb : cache.banned gd.pos
        · rfl
        · exact absurd hcb hb

private theorem bootGuestInit_inputs (sk : SecretKey) (msg : Message) :
    let s := bootGuestInit sk msg
    SkSeedInMem s (skSeedOf sk) ∧
    SkPrfInMem s (skPrfOf sk) ∧
    MsgInMem s msg ∧
    ∀ a : Word, 80 ≤ a.toNat → a.toNat < RO_R0 → s.getMem a = 0 := by
  unfold bootGuestInit
  set d := initialMachine.writeBytesAsWords SG_DB sgData656 with hd
  set s1 := d.writeBytesAsWords (BitVec.ofNat 64 0) (bytes sk) with h1
  set s2 := s1.writeBytesAsWords (BitVec.ofNat 64 48) (bytes msg) with h2
  have m : ∀ a, (s2.setReg .x2 0#64).getMem a = s2.getMem a := fun _ => rfl
  have m2 : ∀ a : Word, a.toNat < 48 ∨ 80 ≤ a.toNat → s2.getMem a = s1.getMem a := fun a h =>
    RodInit.load_ne _ 48 32 _ _ (RodInit.len_bytes msg) (by decide) h
  have m1 : ∀ a : Word, 32 ≤ a.toNat → s1.getMem a = d.getMem a := fun a h =>
    RodInit.load_ne _ 0 32 _ _ (RodInit.len_bytes sk) (by decide) (.inr h)
  have hi_eq : ∀ a : Word, 80 ≤ a.toNat → (s2.setReg .x2 0#64).getMem a = d.getMem a := fun a h =>
    (m a).trans ((m2 a (.inr h)).trans (m1 a (by omega)))
  have k : ∀ i, 8 * i + 8 ≤ 32 → s1.getMem (BitVec.ofNat 64 (0 + 8 * i)) = sk.extractLsb' (64 * i) 64 :=
    RodInit.load_bytes _ 0 sk rfl (by decide)
  refine ⟨
    ⟨(m _).trans ((m2 _ (.inl (by decide))).trans ((k 2 (by decide)).trans (RodInit.seed_lo sk))),
     (m _).trans ((m2 _ (.inl (by decide))).trans ((k 3 (by decide)).trans (RodInit.seed_hi sk)))⟩,
    ⟨(m _).trans ((m2 _ (.inl (by decide))).trans ((k 0 (by decide)).trans (RodInit.prf_lo sk))),
     (m _).trans ((m2 _ (.inl (by decide))).trans ((k 1 (by decide)).trans (RodInit.prf_hi sk)))⟩,
    fun i hi => (m _).trans (RodInit.load_bytes s1 48 msg rfl (by decide) i (by omega)),
    fun a hlo hhi => ?_⟩
  rw [hi_eq a hlo]
  have hdb : SG_DB = BitVec.ofNat 64 0xfffd70 := rfl
  have hr0 : RO_R0 = 0xffe4f0 := rfl
  exact RodInit.data_zero 0xfffd70 656 sgData656 a sgData656_len (by decide) (by omega)

private theorem readBuffer_sig_eq {s t : MachineState}
    (hm : ∀ a : Word, SafeWord a → s.getMem a = t.getMem a) :
    readBuffer s 80 S_BYTES = readBuffer t 80 S_BYTES := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [readBuffer_getLsbD s 80 S_BYTES i hi, readBuffer_getLsbD t 80 S_BYTES i hi]
  unfold MachineState.getByte
  have hsb : S_BYTES = 2755 := rfl
  have hsf : SafeWord (alignToDword (BitVec.ofNat 64 (80 + i / 8))) := by
    left
    rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega)]
    unfold VM_LO; omega
  rw [hm _ hsf]

/-! ### 2. Wiring `SgTreeHyb` & `FtsSignP` into `SgTop` / `SparseTree` contracts -/

private theorem sparseTree_top_of {msS3 msK3 : Nat} (hMs3 : SgTreeHyb.MsSpec3Top msS3 msK3) :
    SgTop.SparseTreeSpecTopAt (nGrps 3 * SgTreeHyb.SP_GRP_CYC_TOP + msK3 + 780)
      (nGrps 3 * SgTreeHyb.SP_GRP_STEPS_TOP + msS3 + 780) := by
  intro s seed m tab hpc hm hm8 hmlo hmhi htab ht8 htlo hthi hseed hsp ha0 ha1 ha2 ha3 ha4 ha5 ha6
  have hspn : (s.getReg .x2).toNat = RO_R0 := by rw [hsp]; rfl
  have hspM : StackMS s 272 := by unfold StackMS MS_TAB_END MEMORY_BYTES; rw [hspn]; decide
  have hspHi : VM_HI + 272 ≤ (s.getReg .x2).toNat := by rw [hspn]; unfold RO_R0 VM_HI; decide
  have hrun := SgTreeHyb.htTreeSparse_top hMs3 s seed m tab hpc hm hm8 hmlo hmhi
    htab ht8 htlo hthi hseed hspM hspHi ha0 ha1 ha2 ha3 ha4 ha5 ha6
  refine hrun.conseq le_rfl ?_
  rintro t r c ⟨⟨p1, r1, m1⟩, hc, hslots, htop⟩ _
  refine ⟨⟨p1, r1, ?_⟩, hc, ?_⟩
  · refine m1.mono fun a ha => ?_
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at ha ⊢
    have htip : (0x50000 : Nat) + 64 * tip0 3 ≤ 0x58000 := by decide
    omega
  · cases htop_eq : r.1.top with
    | none => rw [htop_eq] at htop; exact htop
    | some p =>
      rw [htop_eq] at htop
      obtain ⟨hx10, hpair⟩ := htop
      refine ⟨hx10, hpair, ?_⟩
      constructor
      · intro j hj c' hc' k hk
        exact (hslots j hj c' hc' k hk).1
      · intro j hj c' hc' k hk
        exact FtsOwn.nd_iff.mpr (hslots j hj c' hc' k hk).2

private theorem htTreeU_top_of {msS msK : Nat → Nat} (hMs : SgTreeHyb.MsUTop msS msK) :
    HtS.TR.HtTreeUSpecHyb
      (fun l => nGrps l * SgTreeHyb.GRP_STEPS_TOP + SgTreeHyb.ACTIVE_DELTA_STEPS_TOP + msS l + 780)
      (fun l => SgTreeHyb.TREE_LEAVES_CYC_TOP l + msK l + 780) :=
  fun s seed l tree tr lf cr opn m mu tab =>
    SgTreeHyb.htTreeU_top hMs s seed l tree tr lf cr opn m mu tab

private theorem bgsSign_top_of {fOwnH fStepH : Nat} (hM : FtsSignP.MsUFSpecTopAt fOwnH fStepH) :
    HtS.Offer.BgsSpecTop (671_470_000 + fStepH + BG_BL + 5000) (453_720_000 + fOwnH + 5000) :=
  fun s seed gd sib m => FtsSignP.bgsSign_top hM s seed gd sib m

/-! ### 3. Hybrid Search Loop `loop_run_top` (`SgTryNat.hyb_try_loop` + `SgTop.att_run_top`) -/

abbrev LOOP_STEPS_HYB (attSteps fuel rej : Nat) : Nat :=
  fuel * 70 + (26 - rej) * (attSteps + 12160)

abbrev LOOP_CYC_HYB (attC attPack fuel rej : Nat) : Nat :=
  fuel * 220 + (26 - rej) * (attC + 130) + attPack

theorem loop_run_top {seed : BitVec 128} {msg : Message} {t3 : Scheme.Top} {r0 : MRVal}
    {attOwn attPack attSteps : Nat}
    (img : SgTop.MainCode) (HS : SgTop.SparseHtSignSpecTopAt attOwn attPack attSteps) :
    ∀ fuel trial rej cache s, trial + fuel = M_FTS → rej ≤ 25 →
      SgTop.Head s seed msg t3 r0 fuel trial rej cache →
      TopRun s (signLoopS searchP (againU fullUP) seed msg t3 r0 fuel trial rej cache)
        (LOOP_STEPS_HYB attSteps fuel rej)
        (SgTop.LoopPost (LOOP_CYC_HYB (attOwn + attemptBlocks * ORACLE_QUERY_RISCV_CYCLES + 12000) attPack fuel rej)) := by
  intro fuel
  induction fuel using Nat.strong_induction_on with
  | h fuel ih =>
    intro trial rej cache s hf hj hs
    cases fuel with
    | zero =>
      rw [signLoopS]
      refine (TopRun.ret (none : Option Sig)).conseq (Nat.zero_le _) ?_
      rintro u o c ⟨rfl, rfl, rfl⟩ _
      exact ⟨Nat.zero_le _, hs⟩
    | succ f =>
      obtain ⟨hpc, he, hb, hch⟩ := hs
      have hmulS : (26 - rej) * (attSteps + 12160) = (26 - (rej + 1)) * (attSteps + 12160) + (attSteps + 12160) := by
        rw [show 26 - rej = (26 - (rej + 1)) + 1 by omega, Nat.add_mul, Nat.one_mul]
      have hmulC : (26 - rej) * (attOwn + attemptBlocks * ORACLE_QUERY_RISCV_CYCLES + 12000 + 130) =
          (26 - (rej + 1)) * (attOwn + attemptBlocks * ORACLE_QUERY_RISCV_CYCLES + 12000 + 130) +
          (attOwn + attemptBlocks * ORACLE_QUERY_RISCV_CYCLES + 12000 + 130) := by
        rw [show 26 - rej = (26 - (rej + 1)) + 1 by omega, Nat.add_mul, Nat.one_mul]
      rw [SgTryNat.signLoopS_eq_scanLoopS]
      have hscan := topRun_inv
        (SgTryNat.hyb_try_loop s (Nat.succ_pos f) hf hpc he hb hch)
        (scanLoopS_free t3 msg r0 cache (f + 1) trial)
      refine topRun_bind_dyn hscan (by unfold LOOP_STEPS_HYB; omega) ?_
      rintro u res c1 ⟨hres, hfree_fn⟩ hc1s
      cases res with
      | none =>
        obtain ⟨upc, hc1⟩ := hres
        refine ⟨0, by unfold LOOP_STEPS_HYB; omega, ?_⟩
        refine (TopRun.ret (none : Option Sig)).conseq le_rfl ?_
        rintro v o c2 ⟨rfl, rfl, rfl⟩ _
        exact ⟨by simp only [ExecCost.add, LOOP_CYC_HYB]; omega, upc⟩
      | some quad =>
        rcases quad with ⟨trial', fuel', ans, gd⟩
        obtain ⟨hf', hlt', upc, ue, ub, uch, uo, ⟨cr, hD⟩, u12, u13, _, _, hc1, hc1st⟩ := hres
        have hfree : cache.banned gd.pos = false := hfree_fn _ _ _ _ rfl
        have hatt := SgTop.att_run_top img HS u upc ue uch (by omega) hj ans gd cr uo hD u12 u13 hfree
        refine ⟨(attSteps + 12000) + LOOP_STEPS_HYB attSteps fuel' (rej + 1),
          by unfold LOOP_STEPS_HYB; omega, ?_⟩
        refine hatt.bind_flat (m₂ := LOOP_STEPS_HYB attSteps fuel' (rej + 1)) ?_
        rintro v r c2 hr _
        cases r with
        | inr sig =>
          obtain ⟨hc2, hwon⟩ := hr
          refine (TopRun.ret (some sig)).conseq (Nat.zero_le _) ?_
          rintro w o c3 ⟨rfl, rfl, rfl⟩ _
          exact ⟨by simp only [ExecCost.add, LOOP_CYC_HYB] at hc1 hc2 ⊢; omega, hwon⟩
        | inl c' =>
          obtain ⟨hc2, ch', hcont⟩ := hr
          dsimp only
          unfold SgTop.Cont at hcont
          by_cases hR : rej + 1 > REJ_CAP
          · rw [if_pos (Or.inl hR)] at hcont; rw [if_pos hR]
            refine (TopRun.ret (none : Option Sig)).conseq (Nat.zero_le _) ?_
            rintro w o c3 ⟨rfl, rfl, rfl⟩ _
            exact ⟨by simp only [ExecCost.add, LOOP_CYC_HYB] at hc1 hc2 ⊢; omega, hcont⟩
          · rw [if_neg hR]
            have hhead : SgTop.Head v seed msg t3 r0 fuel' (trial' + 1) (rej + 1) c' := by
              unfold SgTop.Head
              by_cases h0 : fuel' = 0
              · rw [if_pos h0]; rwa [if_pos (Or.inr (by omega))] at hcont
              · rw [if_neg h0]; rw [if_neg (by omega)] at hcont
                exact ⟨hcont.1, hcont.2.1, hcont.2.2, ch'⟩
            refine (ih fuel' hlt' (trial' + 1) (rej + 1) c' v (by omega)
              (by unfold REJ_CAP at hR; omega) hhead).conseq le_rfl ?_
            rintro w o c3 ⟨hc3, hdone⟩ _
            refine ⟨?_, hdone⟩
            simp only [ExecCost.add, LOOP_CYC_HYB] at hc1 hc2 hc3 ⊢
            omega

/-! ### 4. End-to-End Sign Simulation & `ProgOkP` from `MsSpec3Top`, `MsUTop`, `MsUFSpecTopAt` -/

abbrev SIGN_HOST_STEPS (trSteps attSteps : Nat) : Nat :=
  600_000 + SgTop.MAIN_STEPS_HYB trSteps (LOOP_STEPS_HYB attSteps M_FTS 0)

abbrev SIGN_HOST_CYC (trOwn attOwn attPack : Nat) : Nat :=
  6_700_000 + 600_000 +
    SgTop.MAIN_CYC_HYB (ORACLE_QUERY_RISCV_CYCLES * trBl 3 + trOwn)
      (LOOP_CYC_HYB (attOwn + attemptBlocks * ORACLE_QUERY_RISCV_CYCLES + 12000) attPack M_FTS 0) + 25

theorem emu_sign_sim_of
    {msS3 msK3 : Nat} {msS msK : Nat → Nat} {fOwnH fStepH : Nat}
    (hMs3 : SgTreeHyb.MsSpec3Top msS3 msK3)
    (hMsU : SgTreeHyb.MsUTop msS msK)
    (hMsUF : FtsSignP.MsUFSpecTopAt fOwnH fStepH)
    (hsteps :
      let trSteps := nGrps 3 * SgTreeHyb.SP_GRP_STEPS_TOP + msS3 + 780
      let trS := fun l => nGrps l * SgTreeHyb.GRP_STEPS_TOP + SgTreeHyb.ACTIVE_DELTA_STEPS_TOP + msS l + 780
      let bgS := 671_470_000 + fStepH + BG_BL + 5000
      let attSteps := trS 0 + trS 1 + trS 2 + bgS + 4_800_000
      6_700_000 + SIGN_HOST_STEPS trSteps attSteps + 25 ≤ CYCLE_LIMIT)
    (hcyc :
      let trOwn := nGrps 3 * SgTreeHyb.SP_GRP_CYC_TOP + msK3 + 780
      let trK := fun l => SgTreeHyb.TREE_LEAVES_CYC_TOP l + msK l + 780
      let bgK := 453_720_000 + fOwnH + 5000
      let attOwn := trK 0 + trK 1 + trK 2 + bgK + 3_303_000
      let attPack := PackP.PACK_HYB_CYC + 100
      SIGN_HOST_CYC trOwn attOwn attPack < CYCLE_LIMIT)
    (sk : SecretKey) (msg : Message) :
    ExecSim
      (fun e o blks _ =>
        e.exit = (if o.isSome then .success else .failure) ∧
        (∀ sig, o = some sig → readBuffer e.state 80 S_BYTES = sig) ∧
        e.compressions = blks ∧ e.cycles < CYCLE_LIMIT)
      (Riscv.execute emuSignImage CYCLE_LIMIT (emuSgInit sk msg))
      (signIdealS searchP (againU fullUP) sk msg) := by
  let trSteps := nGrps 3 * SgTreeHyb.SP_GRP_STEPS_TOP + msS3 + 780
  let trOwn := nGrps 3 * SgTreeHyb.SP_GRP_CYC_TOP + msK3 + 780
  let trS := fun l => nGrps l * SgTreeHyb.GRP_STEPS_TOP + SgTreeHyb.ACTIVE_DELTA_STEPS_TOP + msS l + 780
  let trK := fun l => SgTreeHyb.TREE_LEAVES_CYC_TOP l + msK l + 780
  let bgS := 671_470_000 + fStepH + BG_BL + 5000
  let bgK := 453_720_000 + fOwnH + 5000
  let attSteps := trS 0 + trS 1 + trS 2 + bgS + 4_800_000
  let attOwn := trK 0 + trK 1 + trK 2 + bgK + 3_303_000
  let attPack := PackP.PACK_HYB_CYC + 100
  have hHT := sparseTree_top_of hMs3
  have hHS := htSign_top (htTreeU_top_of hMsU) (bgsSign_top_of hMsUF)
  obtain ⟨hsd0, hpr0, hmsg0, hz0⟩ := bootGuestInit_inputs sk msg
  obtain ⟨t1, hboot⟩ := SgGen.sg_boot_to_start1 sk msg
  have hbootTop := TopRun.of_hybRun hboot
  have hfull : TopRun (bootGuestInit sk msg) (signIdealS searchP (againU fullUP) sk msg)
      (SIGN_HOST_STEPS trSteps attSteps)
      (fun t o c => SgTop.Done t o ∧ ColdPC t.pc ∧
        c.cycles ≤ 600_000 +
          SgTop.MAIN_CYC_HYB (ORACLE_QUERY_RISCV_CYCLES * trBl 3 + trOwn)
            (LOOP_CYC_HYB (attOwn + attemptBlocks * ORACLE_QUERY_RISCV_CYCLES + 12000) attPack M_FTS 0)) := by
    rw [show signIdealS searchP (againU fullUP) sk msg =
        ((pure () : OracleComp HashSpec Unit) >>= fun _ => signIdealS searchP (againU fullUP) sk msg) from by simp]
    refine hbootTop.bind_flat (m₂ := SgTop.MAIN_STEPS_HYB trSteps (LOOP_STEPS_HYB attSteps M_FTS 0)) ?_
    rintro u _ c0 ⟨rfl, hc0, upc, usp, u15, uro, ums, umt, umem⟩ _
    have hro0 : RO_R0 = 0xffe4f0 := rfl
    have hmsT : MsTabs u := fun k hk i hi => by
      have hup := (ms_room.1 k hk).1
      rw [bv_ofNat_add, show RO_MS + 8 * msOffset k + 8 * i = 0xffe7f0 + 8 * (msOffset k + i) by unfold RO_MS; omega]
      exact ums (msOffset k + i) (by omega)
    have hbody := SgTop.body_run_top hHT SgTop.mainCode (skSeedOf sk) (skPrfOf sk) msg u
      (LOOP_STEPS_HYB attSteps M_FTS 0)
      (LOOP_CYC_HYB (attOwn + attemptBlocks * ORACLE_QUERY_RISCV_CYCLES + 12000) attPack M_FTS 0)
      (fun t3 r0 => signLoopS searchP (againU fullUP) (skSeedOf sk) msg t3 r0 M_FTS 0 0 {})
      (fun t3 r0 x hx => loop_run_top SgTop.mainCode hHS M_FTS 0 0 {} x (Nat.zero_add _) (by decide) hx)
      upc usp u15
      ⟨(umem _ (by decide)).trans hsd0.1, (umem _ (by decide)).trans hsd0.2⟩
      ⟨(umem _ (by decide)).trans hpr0.1, (umem _ (by decide)).trans hpr0.2⟩
      (fun i hi => (umem _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (hmsg0 i hi))
      uro hmsT umt
      (fun a h1 h2 => (umem a (by omega)).trans (hz0 a h1 h2))
    refine hbody.conseq le_rfl ?_
    rintro t o c1 ⟨hd, hcold, hc1⟩ _
    exact ⟨hd, hcold, by simp only [ExecCost.add]; dsimp only [trOwn, trK, bgK, attOwn, attPack] at *; omega⟩
  refine hfull.halt_from_init hsteps ?_
  rintro g o c ⟨⟨hf, h5, h10, ho⟩, hcold, hcc⟩ _
  refine ⟨hf, hcold, h5, fun h_ec k_boot ke hkb hke hsafe _ _ => ?_⟩
  refine ⟨?_, ?_, rfl, ?_⟩
  · rw [h10]; cases o <;> rfl
  · intro sig hsig
    exact (readBuffer_sig_eq hsafe).trans (ho sig hsig)
  · unfold SIGN_HOST_CYC at hcyc
    dsimp only [trOwn, trK, bgK, attOwn, attPack] at *
    omega

theorem emu_sign_start {img : Program → Image} (hs : img .sign = emuSignImage)
    (sk : SecretKey) (msg : Message) :
    initialState (sub69 layout69 img) .sign (sk, msg) = emuSgInit sk msg := by
  have h : ∀ i : Image, i = emuSignImage →
      initialState (sub69 layout69 fun _ => i) .sign (sk, msg) = emuSgInit sk msg := by
    rintro i rfl; rfl
  exact h _ hs

theorem emu_sign_all_of
    {msS3 msK3 : Nat} {msS msK : Nat → Nat} {fOwnH fStepH : Nat}
    (hMs3 : SgTreeHyb.MsSpec3Top msS3 msK3)
    (hMsU : SgTreeHyb.MsUTop msS msK)
    (hMsUF : FtsSignP.MsUFSpecTopAt fOwnH fStepH)
    (hsteps :
      let trSteps := nGrps 3 * SgTreeHyb.SP_GRP_STEPS_TOP + msS3 + 780
      let trS := fun l => nGrps l * SgTreeHyb.GRP_STEPS_TOP + SgTreeHyb.ACTIVE_DELTA_STEPS_TOP + msS l + 780
      let bgS := 671_470_000 + fStepH + BG_BL + 5000
      let attSteps := trS 0 + trS 1 + trS 2 + bgS + 4_800_000
      6_700_000 + SIGN_HOST_STEPS trSteps attSteps + 25 ≤ CYCLE_LIMIT)
    (hcyc :
      let trOwn := nGrps 3 * SgTreeHyb.SP_GRP_CYC_TOP + msK3 + 780
      let trK := fun l => SgTreeHyb.TREE_LEAVES_CYC_TOP l + msK l + 780
      let bgK := 453_720_000 + fOwnH + 5000
      let attOwn := trK 0 + trK 1 + trK 2 + bgK + 3_303_000
      let attPack := PackP.PACK_HYB_CYC + 100
      SIGN_HOST_CYC trOwn attOwn attPack < CYCLE_LIMIT)
    {img : Program → Image} (hs : img .sign = emuSignImage) :
    ProgOkP layout69 img .sign := by
  rintro h ⟨sk, msg⟩
  have S := emu_sign_sim_of hMs3 hMsU hMsUF hsteps hcyc sk msg
  obtain ⟨h1, h2, h3, h4⟩ := S.eval h
  have ho := eval_run_output (sub69 layout69 img) .sign (sk, msg) h
  have hb := eval_run_compressions (sub69 layout69 img) .sign (sk, msg) h
  have hy := eval_run_cycles (sub69 layout69 img) .sign (sk, msg) h
  have hc := hashCalls_run (sub69 layout69 img) .sign (sk, msg) h
  rw [emu_sign_start hs, show (sub69 layout69 img).image .sign = emuSignImage from hs] at ho hb hy hc
  refine ⟨ho.trans ?_, hb.trans h3, hc.trans (S.hashCalls_eq h), lt_of_eq_of_lt hy h4⟩
  change _ = evalWithAnswerFn h (signIdealS searchP (againU fullUP) sk msg)
  cases hx : evalWithAnswerFn h (signIdealS searchP (againU fullUP) sk msg) with
  | none => rw [hx] at h1; exact if_neg fun hx => by cases h1.symm.trans hx
  | some sig => rw [hx] at h1 h2; exact (if_pos h1).trans (congrArg some (h2 sig rfl))

end ShrincsGolfCandidate.S2769.Machine
