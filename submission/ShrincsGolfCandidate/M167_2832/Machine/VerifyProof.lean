import ShrincsGolfCandidate.M167_2832.Machine.W2826Images
import ShrincsGolfCandidate.M167_2832.Machine.VfStartStages
import ShrincsGolfCandidate.M167_2832.Machine.Rodec

/-!
# `M167_2832` Top-Level `verify` RV64IM Refinement Proof (`VerifyProof.lean`)

Composes `unpackSig_spec`, `wireHMsg` hashing, `checkHMsg_spec`, `decodeHMsgFields_spec`,
`authTopReconstruct`, `bgsVerify_spec`, `buildDp0Only_spec` (Shapes A & B), `buildCumA_spec`,
`htVerify_spec`, and root comparison on `CODE_vf_start` (`0x1000#64`, 92 insns).

Exports the exact `.verify` refinement, compression (`≤ VERIFY_COMPS = 2,299`), cycle
(`≤ 560,600`), hash-call equality, and query-boundedness theorems matching `Scheme.verifyIdeal`
and `BudgetsInfra`'s `OutputRefines` / `CompRefines` contract:
- `verify_execSim`
- `verify_output`
- `verify_compressions_eq`
- `verify_compressions`
- `verify_cycles`
- `verify_hashCalls`
- `verify_bounded`
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.VerifyProof

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.Wire
open ShrincsGolfCandidate.M167_2832.BgsCode
open ShrincsGolfCandidate.M167_2832.WotsCode
open ShrincsGolfCandidate.M167_2832.Scheme
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.M167_2832.Machine.Images
open ShrincsGolfCandidate.M167_2832.Machine.AutoLayout
open ShrincsGolfCandidate.M167_2832.Machine.Base
open ShrincsGolfCandidate.M167_2832.Machine.Rodata
open ShrincsGolfCandidate.M167_2832.Machine.MemPreds
open ShrincsGolfCandidate.M167_2832.Machine.Rodec
open ShrincsGolfCandidate.M167_2832.Machine.VfCommonHelpers
open ShrincsGolfCandidate.M167_2832.Machine.VfCheckHMsgProof
open ShrincsGolfCandidate.M167_2832.Machine.VfDecodeHMsgProof
open ShrincsGolfCandidate.M167_2832.Machine.VfUnpackSigProof
open ShrincsGolfCandidate.M167_2832.Machine.VfBgsVerifyProof
open ShrincsGolfCandidate.M167_2832.Machine.VfHtVerifyHelpers
open ShrincsGolfCandidate.M167_2832.Machine.VfHtVerifyProof
open ShrincsGolfCandidate.M167_2832.Machine.VfStartStages

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

/-! ### Ideal Decomposition Lemmas (Kernel-Light) -/

private def postHMsgIdeal (pk : PublicKey) (p : ParsedSig) (hAns : BitVec 256) :
    OracleComp HashSpec Bool :=
  match decodeHMsgCarry hAns with
  | none => pure false
  | some (gd, carryMsg) =>
    match authTopReconstruct p.authTopRem carryMsg with
    | none => pure false
    | some authTop => do
      let (bgsL, bgsR) ← bgsVerifyFtsM gd p
      let r ← htVerifyIdealM gd p authTop bgsL bgsR
      pure (match r with | none => false | some finalRaw => pkRootOf finalRaw == pk)

private theorem decodeHMsgCarry_none_iff {a : BitVec 256} (h : decodeHMsgCarry a = none) :
    ¬ hMsgCond a := by
  intro hc; unfold decodeHMsgCarry at h; rw [if_pos hc] at h; cases h

private theorem decodeHMsgCarry_some_parts {a : BitVec 256} {gd : GoodDigest} {carryMsg : Nat}
    (h : decodeHMsgCarry a = some (gd, carryMsg)) :
    hMsgCond a ∧ mkGoodDigestOfAns a = gd ∧ hMsgGateVal a % HMSG_T_MSG = carryMsg := by
  unfold decodeHMsgCarry at h
  by_cases hc : hMsgCond a
  · rw [if_pos hc] at h
    obtain ⟨hgd, hcm⟩ := Prod.mk.inj (Option.some.inj h)
    exact ⟨hc, hgd, hcm⟩
  · rw [if_neg hc] at h; cases h

private theorem verifyIdeal_eq_none (pk : PublicKey) (msg : Message) (raw : Sig)
    (h : decodeSig raw = none) : verifyIdeal pk msg raw = pure false := by
  unfold verifyIdeal; rw [h]

private theorem verifyIdeal_eq_some (pk : PublicKey) (msg : Message) (raw : Sig) (p : ParsedSig)
    (h : decodeSig raw = some p) :
    verifyIdeal pk msg raw = (hQuery (wireHMsg p.r msg) >>= postHMsgIdeal pk p) := by
  have h0 : verifyIdeal pk msg raw =
      (match decodeSig raw with
       | none => pure false
       | some p' => hQuery (wireHMsg p'.r msg) >>= postHMsgIdeal pk p') := by
    unfold verifyIdeal
    cases decodeSig raw with
    | none => rfl
    | some p' =>
      dsimp only
      apply congrArg (hQuery (wireHMsg p'.r msg) >>= ·)
      funext hAns; unfold postHMsgIdeal
      cases decodeHMsgCarry hAns with
      | none => rfl
      | some pr =>
        rcases pr with ⟨gd, carryMsg⟩; dsimp only
        cases authTopReconstruct p'.authTopRem carryMsg with
        | none => rfl
        | some authTop =>
          dsimp only
          apply congrArg (bgsVerifyFtsM gd p' >>= ·)
          funext bgs; rcases bgs with ⟨bgsL, bgsR⟩; dsimp only
          unfold htVerifyIdealM; simp only [bind_assoc]
          apply congrArg (verifyHtLayerM gd p' authTop 0 (by decide) bgsL bgsR >>= ·)
          funext r0; rcases r0 with _ | ⟨⟨l0, r0n⟩, _⟩
          · simp
          · simp only [bind_assoc]
            apply congrArg (verifyHtLayerM gd p' authTop 1 (by decide) l0 r0n >>= ·)
            funext r1; rcases r1 with _ | ⟨⟨l1, r1n⟩, _⟩
            · simp
            · simp only [bind_assoc]
              apply congrArg (verifyHtLayerM gd p' authTop 2 (by decide) l1 r1n >>= ·)
              funext r2; rcases r2 with _ | ⟨⟨l2, r2n⟩, _⟩
              · simp
              · simp only [bind_assoc]
                apply congrArg (verifyHtLayerM gd p' authTop 3 (by decide) l2 r2n >>= ·)
                funext r3; rcases r3 with _ | ⟨_, finalRaw⟩ <;> simp
  rw [h0, h]

private theorem postHMsgIdeal_eq_none (pk : PublicKey) (p : ParsedSig) (hAns : BitVec 256)
    (h : decodeHMsgCarry hAns = none) :
    postHMsgIdeal pk p hAns = pure false := by
  unfold postHMsgIdeal; rw [h]

private theorem postHMsgIdeal_eq_authNone (pk : PublicKey) (p : ParsedSig) (hAns : BitVec 256)
    (gd : GoodDigest) (carryMsg : Nat)
    (hd : decodeHMsgCarry hAns = some (gd, carryMsg))
    (ha : authTopReconstruct p.authTopRem carryMsg = none) :
    postHMsgIdeal pk p hAns = pure false := by
  unfold postHMsgIdeal; rw [hd]; dsimp only; rw [ha]

private theorem postHMsgIdeal_eq_authSome (pk : PublicKey) (p : ParsedSig) (hAns : BitVec 256)
    (gd : GoodDigest) (carryMsg : Nat) (authTop : Node)
    (hd : decodeHMsgCarry hAns = some (gd, carryMsg))
    (ha : authTopReconstruct p.authTopRem carryMsg = some authTop) :
    postHMsgIdeal pk p hAns =
      (bgsVerifyFtsM gd p >>= fun bgs =>
        htVerifyIdealM gd p authTop bgs.1 bgs.2 >>= fun r =>
          pure (match r with | none => false | some finalRaw => pkRootOf finalRaw == pk)) := by
  unfold postHMsgIdeal; rw [hd]; dsimp only; rw [ha]

/-! ### Stage A: Post-BGS (`[56..66]`): `ht_verify`, PK compare, halt -/

private theorem vf_postBgs_spec (pk : PublicKey) (gd : GoodDigest) (carryMsg : Nat)
    (p : ParsedSig) (authTop bgsL bgsR : Node)
    (s10 : MachineState) (hs10_pc : s10.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 56))
    (hs10_2 : s10.getReg .x2 = DATA_BASE)
    (hro10 : RodataAt s10) (hsig10 : SigInMem s10 p) (hd10 : DigestInMem s10 gd carryMsg)
    (haT10 : NodeAt s10 ADDR_AUTH_TOP authTop)
    (hdpA10 : Dp0InMem s10 ADDR_DP0_A 11 43 402)
    (hdpB10 : Dp0InMem s10 ADDR_DP0_B 11 65 523)
    (hcum10 : CumAInMem s10)
    (hpk0 : s10.getMem 0x20#64 = pk.extractLsb' 0 64)
    (hpk8 : s10.getMem 0x28#64 = pk.extractLsb' 64 64)
    (hs10_10 : s10.getReg .x10 = nodeLo0 bgsL) (hs10_11 : s10.getReg .x11 = nodeLo1 bgsL)
    (hs10_12 : s10.getReg .x12 = BitVec.ofNat 64 (nodeHiBit bgsL))
    (hs10_13 : s10.getReg .x13 = nodeLo0 bgsR) (hs10_14 : s10.getReg .x14 = nodeLo1 bgsR)
    (hs10_15 : s10.getReg .x15 = BitVec.ofNat 64 (nodeHiBit bgsR)) :
    SimRun verifyImage s10
      (htVerifyIdealM gd p authTop bgsL bgsR >>= fun r =>
        pure (match r with | none => false | some finalRaw => pkRootOf finalRaw == pk))
      91800
      (fun t ok c =>
        VfEnd t ok ∧
        c.steps ≤ 91800 ∧ c.cycles ≤ 348150) := by
  have hpk10 : s10.getMem 0x20#64 = pk.extractLsb' 0 64 ∧ s10.getMem 0x28#64 = pk.extractLsb' 64 64 :=
    ⟨hpk0, hpk8⟩
  -- `[56]` JAL `ht_verify`
  have hfjH : fetch verifyImage s10 = some (.base (.JAL .x1 4368#21)) := by
    rw [CodeAt.fetch_at codeAt_VF_vf_start 56 0x110010ef#32 rfl s10 hs10_pc]; rfl
  have hstJH := Steps.of_jal_ra hfjH
  set s10a := (s10.setReg .x1 (s10.pc + 4#64)).setPC (s10.pc + signExtend21 4368#21) with hs10a
  have hs10a_2 : s10a.getReg .x2 = DATA_BASE := by rw [hs10a, jal_getReg_ne _ _ _ (by decide), hs10_2]
  have hht := htVerify_spec codeAt_VF_ht_verify codeAt_VF_divmod_144_nhtx codeAt_VF_divmod_128_64
    codeAt_VF_unrank_wots_mitm codeAt_VF_run_chain codeAt_VF_hash_merge_m ⟨codeAt_VF_rep_nodem, codeAt_VF_rep_sel, codeAt_VF_hout_nodem⟩
    (by decide) gd carryMsg p authTop bgsL bgsR s10a
    (rodataAt_of_memEq hro10 fun _ => rfl)
    (hsig10.of_memEqOutside (ranges := []) (fun _ _ => rfl) (by intro _ h; cases h) (by intro _ h; cases h))
    (hd10.of_memEqOutside (ranges := []) (fun _ _ => rfl) (by intro _ h; cases h))
    haT10
    (hdpA10.of_memEqOutside (ranges := []) (fun _ _ => rfl) (by decide) (by decide) (by decide) (by intro _ h; cases h))
    (hdpB10.of_memEqOutside (ranges := []) (fun _ _ => rfl) (by decide) (by decide) (by decide) (by intro _ h; cases h))
    (hcum10.of_memEqOutside (ranges := []) (fun _ _ => rfl) (by intro _ h; cases h))
    (by change s10.pc + _ = _; rw [hs10_pc]; decide)
    (by rw [hs10a_2, DATA_BASE_toNat]; unfold RODATA_LO; omega)
    (by rw [hs10a_2, DATA_BASE_toNat]; unfold RODATA_LO; omega)
    (by rw [hs10a_2, DATA_BASE_toNat])
    (by rw [hs10a, jal_getReg_ne _ _ _ (by decide), hs10_10])
    (by rw [hs10a, jal_getReg_ne _ _ _ (by decide), hs10_11])
    (by rw [hs10a, jal_getReg_ne _ _ _ (by decide), hs10_12])
    (by rw [hs10a, jal_getReg_ne _ _ _ (by decide), hs10_13])
    (by rw [hs10a, jal_getReg_ne _ _ _ (by decide), hs10_14])
    (by rw [hs10a, jal_getReg_ne _ _ _ (by decide), hs10_15])
  have hpreHt := SimRun.steps_then hstJH hht
  refine SimRun.conseq (m₁ := (1 + 91700) + 11) ?_ (by omega) (fun _ _ _ h _ => h)
  exact SimRun.bind_flat hpreHt (m₂ := 11) (fun s11 htRes c3 hP3 _ => by
    obtain ⟨c3', ⟨hstH_le, hcycH_le, hresH⟩, _, hc3_eq⟩ := hP3
    cases htRes with
    | none =>
      -- `ht_verify` stopped on a fetch fault: nothing more runs
      refine (SimRun.of_steps_val false (Steps.refl s11)).conseq (Nat.zero_le _) ?_
      rintro t' ok c4 ⟨rfl, rfl, rfl⟩ _
      exact ⟨Or.inr ⟨rfl, hresH⟩,
        by rw [hc3_eq]; simp only [ExecCost.add]; omega,
        by rw [hc3_eq]; simp only [ExecCost.add]; omega⟩
    | some finalRaw =>
      obtain ⟨hs11_pc, _, hmemH, hm0, hm8, _, _⟩ := hresH
      have hs11_pc' : s11.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 57) := by
        rw [hs11_pc, hs10a, jal_getReg_x1, hs10_pc]; decide
      have hpk11 : s11.getMem 0x20#64 = pk.extractLsb' 0 64 ∧ s11.getMem 0x28#64 = pk.extractLsb' 64 64 := by
        have hlt : ∀ a : Word, a.toNat < 80 → s11.getMem a = s10.getMem a := fun a ha => by
          rw [hmemH a (by
            intro r hr; simp only [hs10a_2, List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl | rfl | rfl | rfl | rfl <;> (dsimp only; left; (try rw [DATA_BASE_toNat]); (try unfold RODATA_LO); omega)),
            hs10a, jal_getMem]
        exact ⟨(hlt 0x20#64 (by decide)).trans hpk10.1, (hlt 0x28#64 (by decide)).trans hpk10.2⟩
      obtain ⟨stT, cycT, t, hstT_le, hcycT_le, hstT, hend⟩ :=
        vf_tail_spec pk finalRaw s11 hs11_pc' hpk11.1 hpk11.2 hm0 hm8
      exact (SimRun.of_steps_val _ hstT).conseq (by omega) (by
        rintro t' ok c4 ⟨rfl, rfl, rfl⟩ _
        exact ⟨hend,
          by rw [hc3_eq]; simp only [ExecCost.add]; omega,
          by rw [hc3_eq]; simp only [ExecCost.add]; omega⟩))

/-! ### Stage B: Post-`H_msg` (`[21..66]`): `check_hmsg`, `decode_hmsg_fields`, `authTop`, DP tables, `bgs_verify`, Post-BGS -/

private theorem vf_postHMsg_spec (pk : PublicKey) (p : ParsedSig) (hAns : BitVec 256)
    (s4 : MachineState) (hpc : s4.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 21))
    (hx2 : s4.getReg .x2 = DATA_BASE)
    (hro4 : RodataAt s4) (hsig4 : SigInMem s4 p)
    (hpk0 : s4.getMem 0x20#64 = pk.extractLsb' 0 64)
    (hpk8 : s4.getMem 0x28#64 = pk.extractLsb' 64 64)
    (hzero4 : ∀ a : Word, 0x10000 ≤ a.toNat → a.toNat < 0x40000 → s4.getMem a = 0#64)
    (hw0 : s4.getMem ADDR_HOUT = hMsgW0 hAns)
    (hw1 : s4.getMem (ADDR_HOUT + 8#64) = hMsgW1 hAns)
    (hw2 : s4.getMem (ADDR_HOUT + 16#64) = hMsgW2 hAns)
    (hw3 : s4.getMem (ADDR_HOUT + 24#64) = hMsgW3 hAns) :
    SimRun verifyImage s4 (postHMsgIdeal pk p hAns) 180000
      (fun t ok c =>
        VfEnd t ok ∧
        c.steps ≤ 180000 ∧ c.cycles ≤ 506200) := by
  -- `[21]` JAL `check_hmsg` (`0x1404`)
  have hfjC : fetch verifyImage s4 = some (.base (.JAL .x1 840#21)) := by
    rw [CodeAt.fetch_at codeAt_VF_vf_start 21 0x348000ef#32 rfl s4 hpc]; rfl
  have hstJC := Steps.of_jal_ra hfjC
  set s4a := (s4.setReg .x1 (s4.pc + 4#64)).setPC (s4.pc + signExtend21 840#21) with hs4a
  obtain ⟨s5, stC, cycC, hstC_le, hcycC_le, hstC, hs5_pc, hs5_res, hregC, hmemC⟩ :=
    checkHMsg_spec codeAt_VF_check_hmsg s4a (rodataAt_of_memEq hro4 fun _ => rfl)
      (by change s4.pc + _ = _; rw [hpc]; decide) hAns hw0 hw1 hw2 hw3
  have hs5_pc' : s5.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 22) := by
    rw [hs5_pc, hs4a, jal_getReg_x1, hpc]; decide
  -- `[22]` `beq a0, zero, pc + 2` (fetch fault)
  have hstB2_0 := symRun_reloc vfSymBr2 vfIndepBr2 (vfSub 22 1 vfBlkBr2 rfl (by decide)) s5 hs5_pc'
    (by simp [Result.obligs, vfSymBr2.res, Oblig.all])
  set s6 := vfSymBr2.res.st.toState s5
    (vfSymBr2.res.pc.eval s5 + ((0x1000#64 + BitVec.ofNat 64 (4 * 22)) - 0x1000#64)) with hs6
  have hstB2 : Steps verifyImage s5 1 1 s6 := Steps.of_eq hstB2_0 rfl rfl
  have hregB2 : ∀ r, s6.getReg r = s5.getReg r := fun r => by rw [hs6, SymState.toState_getReg]; cases r <;> rfl
  have hmem46 : ∀ a, s6.getMem a = s4.getMem a := fun a =>
    (SymState.memEq_of_nil vfMemNilBr2 s5 _ a).trans (hmemC a)
  cases hdecH : decodeHMsgCarry hAns with
  | none =>
    rw [postHMsgIdeal_eq_none pk p hAns hdecH]
    rw [if_neg (decodeHMsgCarry_none_iff hdecH)] at hs5_res
    have hs6_pc : s6.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 22 + 2) := by
      rw [hs6, SymState.toState_pc]; simp only [vfSymBr2.res, E.eval, CmpOp.eval, hs5_res]; decide
    exact (SimRun.of_steps_val false ((hstJC.trans hstC).trans hstB2)).conseq
      (by omega) (by
      rintro t' ok c ⟨rfl, rfl, rfl⟩ _
      exact ⟨Or.inr ⟨rfl, fetch_none_at_fault 22 (by decide) hs6_pc⟩, by dsimp only; omega, by dsimp only; omega⟩)
  | some pr =>
    rcases pr with ⟨gd, carryMsg⟩
    obtain ⟨hcond, hgd_eq, hcm_eq⟩ := decodeHMsgCarry_some_parts hdecH
    rw [if_pos hcond] at hs5_res
    obtain ⟨hs5_10, hs5_11⟩ := hs5_res
    rw [hcm_eq] at hs5_11
    have hcarry_lt : carryMsg < HMSG_T_MSG := decodeHMsgCarry_carry_lt hdecH
    have hs6_pc : s6.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 23) := by
      rw [hs6, SymState.toState_pc]; simp only [vfSymBr2.res, E.eval, CmpOp.eval, hs5_10]; decide
    have hs6_2 : s6.getReg .x2 = DATA_BASE := by
      rw [hregB2, hregC .x2 (by decide), hs4a, jal_getReg_ne _ _ _ (by decide), hx2]
    -- `[23..24]` `s0 := a1; a0 := a1`
    have hstPD_0 := symRun_reloc vfSymPreDec vfIndepPreDec (vfSub 23 2 vfBlkPreDec rfl (by decide)) s6 hs6_pc
      (by simp [Result.obligs, vfSymPreDec.res, Oblig.all])
    set s6b := vfSymPreDec.res.st.toState s6
      (vfSymPreDec.res.pc.eval s6 + ((0x1000#64 + BitVec.ofNat 64 (4 * 23)) - 0x1000#64)) with hs6b
    have hstPD : Steps verifyImage s6 2 2 s6b := Steps.of_eq hstPD_0 rfl rfl
    have hs6b_pc : s6b.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 25) := by
      rw [hs6b, SymState.toState_pc]; simp only [vfSymPreDec.res, E.eval]; decide
    have hregPD : RegsPreserved [.x8, .x10] s6 s6b := SymState.regsPreserved (by decide) s6 _
    have hmemPD : ∀ a, s6b.getMem a = s4.getMem a := fun a =>
      (SymState.memEq_of_nil vfMemNilPreDec s6 _ a).trans (hmem46 a)
    have hs6b_8 : s6b.getReg .x8 = BitVec.ofNat 64 carryMsg := by
      simp only [hs6b, SymState.toState_getReg, vfSymPreDec.res, RegFile.get, E.eval, BinOp.eval,
        hregB2, hs5_11, BitVec.add_zero]
    have hs6b_10 : s6b.getReg .x10 = BitVec.ofNat 64 carryMsg := by
      simp only [hs6b, SymState.toState_getReg, vfSymPreDec.res, RegFile.get, E.eval, BinOp.eval,
        hregB2, hs5_11, BitVec.add_zero]
    -- `[25]` JAL `decode_hmsg_fields` (`0x14a4`)
    have hfjD : fetch verifyImage s6b = some (.base (.JAL .x1 920#21)) := by
      rw [CodeAt.fetch_at codeAt_VF_vf_start 25 0x398000ef#32 rfl s6b hs6b_pc]; rfl
    have hstJD := Steps.of_jal_ra hfjD
    set s6a := (s6b.setReg .x1 (s6b.pc + 4#64)).setPC (s6b.pc + signExtend21 920#21) with hs6a
    obtain ⟨s7, hstD, hs7_pc, hd7', hregD, hmemD⟩ :=
      decodeHMsgFields_spec codeAt_VF_decode_hmsg_fields s6a (rodataAt_of_memEq hro4 hmemPD)
        (by change s6b.pc + _ = _; rw [hs6b_pc]; decide) hAns carryMsg
        (by unfold HMSG_T_MSG at hcarry_lt; omega)
        (by rw [hs6a, jal_getReg_ne _ _ _ (by decide), hs6b_10])
        (by rw [hs6a, jal_getMem, hmemPD]; exact hw0)
        (by rw [hs6a, jal_getMem, hmemPD]; exact hw1)
        (by rw [hs6a, jal_getMem, hmemPD]; exact hw2)
        (by rw [hs6a, jal_getMem, hmemPD]; exact hw3)
    have hd7 : DigestInMem s7 gd carryMsg := hgd_eq ▸ hd7'
    have hs7_pc' : s7.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 26) := by
      rw [hs7_pc, hs6a, jal_getReg_x1, hs6b_pc]; decide
    have hs7_2 : s7.getReg .x2 = DATA_BASE := by
      rw [hregD .x2 (by decide), hs6a, jal_getReg_ne _ _ _ (by decide), hregPD .x2 (by decide), hs6_2]
    have hs7_8 : s7.getReg .x8 = BitVec.ofNat 64 carryMsg := by
      rw [hregD .x8 (by decide), hs6a, jal_getReg_ne _ _ _ (by decide), hs6b_8]
    have hmem47 : MemEqOutside [(0x10e0, 0x1240)] s4 s7 := fun a ha => by
      rw [hmemD a ha, hs6a, jal_getMem, hmemPD]
    have hro7 : RodataAt s7 := hro4.of_memEqOutside hmem47 (by intro r hr; simp at hr; subst hr; decide)
    have hsig7 : SigInMem s7 p := hsig4.of_memEqOutside hmem47
      (by intro r hr; simp at hr; subst hr; decide) (by intro r hr; simp at hr; subst hr; decide)
    -- `[26..43]` `authTopReconstruct` + store
    have hAT := vf_authTop_spec p carryMsg hcarry_lt s7 hs7_pc' hro7 hsig7 hs7_8
    cases hat : authTopReconstruct p.authTopRem carryMsg with
    | none =>
      rw [postHMsgIdeal_eq_authNone pk p hAns gd carryMsg hdecH hat]
      rw [hat] at hAT
      obtain ⟨stAT, cycAT, s8, hstAT_le, hcycAT_le, hstAT, hs8_pc⟩ := hAT
      exact (SimRun.of_steps_val false ((((((hstJC.trans hstC).trans hstB2).trans hstPD).trans hstJD).trans hstD).trans hstAT)).conseq
        (by omega) (by
        rintro t' ok c ⟨rfl, rfl, rfl⟩ _
        exact ⟨Or.inr ⟨rfl, fetch_none_at_fault 40 (by decide) hs8_pc⟩, by dsimp only; omega, by dsimp only; omega⟩)
    | some authTop =>
      rw [postHMsgIdeal_eq_authSome pk p hAns gd carryMsg authTop hdecH hat]
      rw [hat] at hAT
      obtain ⟨stAT, cycAT, s8, hstAT_le, hcycAT_le, hstAT, hs8_pc, haT8, hs8_2', hmemAT⟩ := hAT
      have hs8_2 : s8.getReg .x2 = DATA_BASE := hs8_2'.trans hs7_2
      have hro8 : RodataAt s8 := hro7.of_memEqOutside hmemAT (by intro r hr; simp at hr; subst hr; decide)
      have hsig8 : SigInMem s8 p := hsig7.of_memEqOutside hmemAT
        (by intro r hr; simp at hr; subst hr; decide) (by intro r hr; simp at hr; subst hr; decide)
      have hd8 : DigestInMem s8 gd carryMsg := hd7.of_memEqOutside hmemAT (by intro r hr; simp at hr; subst hr; decide)
      have hzero8 : ∀ a : Word, 0x10000 ≤ a.toNat → a.toNat < 0x40000 → s8.getMem a = 0#64 := fun a h1 h2 =>
        (hmemAT a (by intro r hr; simp at hr; subst hr; right; omega)).trans
          ((hmem47 a (by intro r hr; simp at hr; subst hr; right; omega)).trans (hzero4 a h1 h2))
      have hpk8_s8 : s8.getMem 0x20#64 = pk.extractLsb' 0 64 ∧ s8.getMem 0x28#64 = pk.extractLsb' 64 64 := by
        have hlt : ∀ a : Word, a.toNat < 80 → s8.getMem a = s4.getMem a := fun a ha => by
          rw [hmemAT a (by intro r hr; simp at hr; subst hr; left; omega),
            hmem47 a (by intro r hr; simp at hr; subst hr; left; omega)]
        exact ⟨(hlt 0x20#64 (by decide)).trans hpk0, (hlt 0x28#64 (by decide)).trans hpk8⟩
      -- `[44..54]` `DP0_A`, `DP0_B`, `CUM_A`: built before `bgs_verify` (none of the three routines calls HASH)
      obtain ⟨stDP, cycDP, s9, hstDP_le, hcycDP_le, hstDP, hs9_pc, hdpA9, hdpB9, hcum9, hs9_2', hmemDP⟩ :=
        vf_dpAndCumA_spec s8 hs8_pc hzero8
      have hs9_2 : s9.getReg .x2 = DATA_BASE := hs9_2'.trans hs8_2
      have hro9 : RodataAt s9 := hro8.of_memEqOutside hmemDP (by intro r hr; simp at hr; subst hr; decide)
      have hsig9 : SigInMem s9 p := hsig8.of_memEqOutside hmemDP
        (by intro r hr; simp at hr; subst hr; decide) (by intro r hr; simp at hr; subst hr; decide)
      have hd9 : DigestInMem s9 gd carryMsg := hd8.of_memEqOutside hmemDP (by intro r hr; simp at hr; subst hr; decide)
      have haT9 : NodeAt s9 ADDR_AUTH_TOP authTop := by
        have hlt : ∀ a : Word, 0x1340 ≤ a.toNat → a.toNat < 0x1358 → s9.getMem a = s8.getMem a := fun a h1 h2 =>
          hmemDP a (by intro r hr; simp at hr; subst hr; left; omega)
        exact ⟨(hlt _ (by decide) (by decide)).trans haT8.1,
               (hlt _ (by decide) (by decide)).trans haT8.2.1,
               (hlt _ (by decide) (by decide)).trans haT8.2.2⟩
      have hpk9 : s9.getMem 0x20#64 = pk.extractLsb' 0 64 ∧ s9.getMem 0x28#64 = pk.extractLsb' 64 64 :=
        ⟨(hmemDP 0x20#64 (by intro r hr; simp at hr; subst hr; left; decide)).trans hpk8_s8.1,
         (hmemDP 0x28#64 (by intro r hr; simp at hr; subst hr; left; decide)).trans hpk8_s8.2⟩
      -- `[55]` JAL `bgs_verify`
      have hfjB : fetch verifyImage s9 = some (.base (.JAL .x1 3648#21)) := by
        rw [CodeAt.fetch_at codeAt_VF_vf_start 55 0x641000ef#32 rfl s9 hs9_pc]; rfl
      have hstJB := Steps.of_jal_ra hfjB
      set s9a := (s9.setReg .x1 (s9.pc + 4#64)).setPC (s9.pc + signExtend21 3648#21) with hs9a
      have hs9a_2 : s9a.getReg .x2 = DATA_BASE := by rw [hs9a, jal_getReg_ne _ _ _ (by decide), hs9_2]
      have hbgs := bgsVerify_spec codeAt_VF_bgs_verify codeAt_VF_bv_top2 codeAt_VF_unrank_cw W2826Images.vf_ws_body W2826Images.vf_ws_jmp codeAt_VF_run_chain
        codeAt_VF_hash_merge_m codeAt_VF_hout_node_c1 codeAt_VF_rep_nodem (by decide)
        gd carryMsg p s9a (rodataAt_of_memEq hro9 fun _ => rfl)
        (hsig9.of_memEqOutside (ranges := []) (fun _ _ => rfl) (by intro _ h; cases h) (by intro _ h; cases h))
        (hd9.of_memEqOutside (ranges := []) (fun _ _ => rfl) (by intro _ h; cases h))
        (by change s9.pc + _ = _; rw [hs9_pc]; decide)
        (by rw [hs9a_2, DATA_BASE_toNat]; unfold RODATA_LO; omega)
        (by rw [hs9a_2, DATA_BASE_toNat]; unfold RODATA_LO; omega)
        (by rw [hs9a_2, DATA_BASE_toNat])
      have hpreBgs := SimRun.steps_then
        ((((((((hstJC.trans hstC).trans hstB2).trans hstPD).trans hstJD).trans hstD).trans hstAT).trans hstDP).trans hstJB) hbgs
      refine SimRun.conseq (m₁ := (1 + stC + 1 + 2 + 1 + 262 + stAT + stDP + 1 + 21200) + 91800) ?_
        (by omega) (fun _ _ _ h _ => h)
      exact SimRun.bind_flat hpreBgs (m₂ := 91800) (fun s10 bgs c2 hP2 _ => by
        obtain ⟨c2', ⟨hs10_pc, hs10_10, hs10_11, hs10_12, hs10_13, hs10_14, hs10_15, hregB, hmemB, hstB_le, hcycB_le, _, _⟩, _, hc2_eq⟩ := hP2
        have hs10_pc' : s10.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 56) := by
          rw [hs10_pc, hs9a, jal_getReg_x1, hs9_pc]; decide
        have hs10_2 : s10.getReg .x2 = DATA_BASE := by rw [hregB .x2 (by decide), hs9a_2]
        have hmem9X : MemEqOutside [(0x1000, 0x1060), (0x1240, 0x1260), (DATA_BASE.toNat - 144, DATA_BASE.toNat)] s9 s10 :=
          fun a ha => by rw [hmemB a (by simpa only [hs9a_2] using ha), hs9a, jal_getMem]
        have hro10 : RodataAt s10 := hro9.of_memEqOutside hmem9X
          (by intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
              rcases hr with rfl | rfl | rfl
              · dsimp only; unfold RODATA_LO; omega
              · dsimp only; unfold RODATA_LO; omega
              · dsimp only; rw [DATA_BASE_toNat])
        have hsig10 : SigInMem s10 p := hsig9.of_memEqOutside hmem9X
          (by intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
              rcases hr with rfl | rfl | rfl
              · left; dsimp only; omega
              · right; dsimp only; omega
              · right; dsimp only; rw [DATA_BASE_toNat]; unfold RODATA_LO; omega)
          (by intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
              rcases hr with rfl | rfl | rfl
              · left; dsimp only; omega
              · left; dsimp only; omega
              · right; dsimp only; rw [DATA_BASE_toNat]; unfold RODATA_LO; omega)
        have hd10 : DigestInMem s10 gd carryMsg := hd9.of_memEqOutside hmem9X
          (by intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
              rcases hr with rfl | rfl | rfl
              · left; dsimp only; omega
              · right; dsimp only; omega
              · right; dsimp only; rw [DATA_BASE_toNat]; unfold RODATA_LO; omega)
        have haT10 : NodeAt s10 ADDR_AUTH_TOP authTop := by
          have hmem9X_at : ∀ a : Word, 0x1340 ≤ a.toNat → a.toNat < 0x1358 → s10.getMem a = s9.getMem a := fun a h1 h2 =>
            hmem9X a (by intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                         rcases hr with rfl | rfl | rfl
                         · right; dsimp only; omega
                         · right; dsimp only; omega
                         · left; dsimp only; rw [DATA_BASE_toNat]; unfold RODATA_LO; omega)
          exact ⟨(hmem9X_at _ (by decide) (by decide)).trans haT9.1,
                 (hmem9X_at _ (by decide) (by decide)).trans haT9.2.1,
                 (hmem9X_at _ (by decide) (by decide)).trans haT9.2.2⟩
        have hpk10 : s10.getMem 0x20#64 = pk.extractLsb' 0 64 ∧ s10.getMem 0x28#64 = pk.extractLsb' 64 64 := by
          have hlt : ∀ a : Word, a.toNat < 80 → s10.getMem a = s9.getMem a := fun a ha =>
            hmem9X a (by intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                         rcases hr with rfl | rfl | rfl
                         · left; dsimp only; omega
                         · left; dsimp only; omega
                         · left; dsimp only; rw [DATA_BASE_toNat]; unfold RODATA_LO; omega)
          exact ⟨(hlt 0x20#64 (by decide)).trans hpk9.1, (hlt 0x28#64 (by decide)).trans hpk9.2⟩
        -- the three tables lie outside the frame of `bgs_verify`
        have hdpA10 : Dp0InMem s10 ADDR_DP0_A 11 43 402 :=
          hdpA9.of_memEqOutside hmem9X (by decide) (by decide) (by decide)
          (by intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
              rcases hr with rfl | rfl | rfl
              · left; first | decide | (dsimp only; rw [show ADDR_DP0_A.toNat = 0x10000 from rfl]; omega)
              · left; first | decide | (dsimp only; rw [show ADDR_DP0_A.toNat = 0x10000 from rfl]; omega)
              · right; first
                  | (dsimp only; rw [DATA_BASE_toNat, show ADDR_DP0_A.toNat = 0x10000 from rfl]; unfold RODATA_LO; omega)
                  | decide)
        have hdpB10 : Dp0InMem s10 ADDR_DP0_B 11 65 523 :=
          hdpB9.of_memEqOutside hmem9X (by decide) (by decide) (by decide)
          (by intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
              rcases hr with rfl | rfl | rfl
              · left; first | decide | (dsimp only; rw [show ADDR_DP0_B.toNat = 0x28000 from rfl]; omega)
              · left; first | decide | (dsimp only; rw [show ADDR_DP0_B.toNat = 0x28000 from rfl]; omega)
              · right; first
                  | (dsimp only; rw [DATA_BASE_toNat, show ADDR_DP0_B.toNat = 0x28000 from rfl]; unfold RODATA_LO; omega)
                  | decide)
        have hcum10 : CumAInMem s10 := hcum9.of_memEqOutside hmem9X
          (by intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
              rcases hr with rfl | rfl | rfl
              · left; decide
              · left; decide
              · right; dsimp only; rw [DATA_BASE_toNat]; unfold RODATA_LO; omega)
        refine (vf_postBgs_spec pk gd carryMsg p authTop bgs.1 bgs.2 s10 hs10_pc' hs10_2 hro10 hsig10 hd10 haT10
          hdpA10 hdpB10 hcum10 hpk10.1 hpk10.2 hs10_10 hs10_11 hs10_12 hs10_13 hs10_14 hs10_15).conseq le_rfl ?_
        rintro t ok c3 ⟨hend, hst3, hcyc3⟩ _
        exact ⟨hend,
          by rw [hc2_eq]; simp only [ExecCost.add]; omega,
          by rw [hc2_eq]; simp only [ExecCost.add]; omega⟩)

/-! ### Top-Level `verify_execSim` and Exported Verification Theorems -/

private theorem verify_init_reg0 (msg : Message) (pk : PublicKey) (raw : Sig) (r : Reg) (h2 : r ≠ .x2)
    (h0 : Riscv.initialMachine.getReg r = 0#64) :
    (initialState submission .verify (msg, pk, raw)).getReg r = 0#64 := by
  unfold initialState inputBuffers
  dsimp only [submission, m167Layout, m167Images, List.foldl]
  rw [MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm h2)]
  simp only [MachineState.getReg_writeBytesAsWords, h0]

theorem verify_execSim (msg : Message) (pk : PublicKey) (raw : Sig) :
    ExecSim
      (fun exec ok blks _ =>
        exec.exit = (if ok then .success else .failure) ∧
        exec.compressions = blks ∧
        exec.cycles ≤ 560600)
      (Riscv.execute verifyImage CYCLE_LIMIT (initialState submission .verify (msg, pk, raw)))
      (verifyIdeal pk msg raw) := by
  set s0 := initialState submission .verify (msg, pk, raw) with hs0
  obtain ⟨hs0_pc, hs0_sp, hleb0, hrawI, hpk0_I, hpk8_I, hm0_I, hm8_I, hm16_I, hm24_I, hzeroI⟩ :=
    verify_init_mem msg pk raw
  -- `[0]` JAL `rodec` (`0x29ac`), the table decoder, and its tail jump to `unpack_sig` (`0x1ccc`)
  have hfjU : fetch verifyImage s0 = some (.base (.JAL .x1 0x15cc#21)) := by
    rw [CodeAt.fetch_at codeAt_VF_vf_start 0 0x5cc010ef#32 rfl s0 hs0_pc]; rfl
  obtain ⟨s0a, hstJU, hs0a_pc, hs0a_1, hs0a_2, hro0, hmemI, _⟩ :=
    rd_call codeAt_VF_rodec s0 0x15cc#21 0x1ff58c#21 hfjU (by rw [hs0_pc]; decide)
      (fun t ht => by rw [CodeAt.fetch_at codeAt_VF_rodecTail 0 0xd8cff06f#32 rfl t (by rw [ht]; decide)]; rfl)
      hs0_sp (verify_init_reg0 msg pk raw .x16 (by decide) rfl) (verify_init_reg0 msg pk raw .x17 (by decide) rfl) hleb0
  have hraw0 : readBuffer s0a 80 S_BYTES = raw := by
    rw [← hrawI]; apply BitVec.eq_of_getLsbD_eq; intro bit hbit
    rw [readBuffer_getLsbD _ _ _ _ hbit, readBuffer_getLsbD _ _ _ _ hbit]
    unfold MachineState.getByte
    rw [hmemI _ (by
      rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by unfold S_BYTES at hbit; omega)]
      unfold S_BYTES at hbit; omega)]
  have hpk0_0 : s0a.getMem 0x20#64 = pk.extractLsb' 0 64 := (hmemI _ (by decide)).trans hpk0_I
  have hpk8_0 : s0a.getMem 0x28#64 = pk.extractLsb' 64 64 := (hmemI _ (by decide)).trans hpk8_I
  have hm0_0 : s0a.getMem 0x30#64 = msg.extractLsb' 0 64 := (hmemI _ (by decide)).trans hm0_I
  have hm8_0 : s0a.getMem 0x38#64 = msg.extractLsb' 64 64 := (hmemI _ (by decide)).trans hm8_I
  have hm16_0 : s0a.getMem 0x40#64 = msg.extractLsb' 128 64 := (hmemI _ (by decide)).trans hm16_I
  have hm24_0 : s0a.getMem 0x48#64 = msg.extractLsb' 192 64 := (hmemI _ (by decide)).trans hm24_I
  have hzero0 : ∀ a : Word, 0x10000 ≤ a.toNat → a.toNat < 0x40000 → s0a.getMem a = 0#64 := fun a h1 h2 =>
    (hmemI a (by omega)).trans (hzeroI a h1 h2)
  -- `unpack_sig` has no prologue and no status: it stops on a fetch fault when the signature does not decode, and
  -- jumps back to `[1]` otherwise
  obtain ⟨s2, stU, cycU, hstU_le, hcycU_le, hstU, hs2_res, hs2_2', hmemU⟩ :=
    unpackSig_spec codeAt_VF_unpack_sig codeAt_VF_load_le_bytes codeAt_VF_load_le_15 codeAt_VF_divmod_limbs32
      (by decide) raw s0a (by rw [hs0a_pc]; decide)
      hro0
      hraw0
  have hsim : SimRun verifyImage s0 (verifyIdeal pk msg raw) 225700
      (fun t ok c =>
        VfEnd t ok ∧
        c.steps ≤ 225700 ∧ c.cycles ≤ 560599) := by
    cases hdec : decodeSig raw with
    | none =>
      rw [verifyIdeal_eq_none pk msg raw hdec]
      rw [hdec] at hs2_res
      exact (SimRun.of_steps_val false (hstJU.trans hstU)).conseq
        (by omega) (by
        rintro t' ok c ⟨rfl, rfl, rfl⟩ _
        exact ⟨Or.inr ⟨rfl, hs2_res⟩, by dsimp only; omega, by dsimp only; omega⟩)
    | some p =>
      rw [verifyIdeal_eq_some pk msg raw p hdec]
      rw [hdec] at hs2_res
      obtain ⟨hs2_pc0, hsig2⟩ := hs2_res
      have hs2_pc : s2.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 1) := by
        rw [hs2_pc0]; decide
      have hs2_2 : s2.getReg .x2 = DATA_BASE := by rw [hs2_2', hs0a_2]
      -- the third range is no longer written (there is no frame); it is kept so that the transports below are unchanged
      have hmem02 : MemEqOutside [(0x1060, 0x10e0), (0x1800, 0x3540), (DATA_BASE.toNat - 80, DATA_BASE.toNat)] s0a s2 :=
        fun a ha => hmemU a (fun r hr => ha r (by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
          rcases hr with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)))
      have hmem02_lo : ∀ a : Word, a.toNat < 80 → s2.getMem a = s0a.getMem a := fun a ha =>
        hmem02 a (by intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                     rcases hr with rfl | rfl | rfl
                     · left; dsimp only; omega
                     · left; dsimp only; omega
                     · left; dsimp only; rw [DATA_BASE_toNat]; unfold RODATA_LO; omega)
      have hro2 : RodataAt s2 := hro0.of_memEqOutside hmem02 (by
        intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl
        · dsimp only; unfold RODATA_LO; omega
        · dsimp only; unfold RODATA_LO; omega
        · dsimp only; rw [DATA_BASE_toNat])
      have hzero2 : ∀ a : Word, 0x10000 ≤ a.toNat → a.toNat < 0x40000 → s2.getMem a = 0#64 := fun a h1 h2 =>
        (hmem02 a (by intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                      rcases hr with rfl | rfl | rfl
                      · right; dsimp only; omega
                      · right; dsimp only; omega
                      · left; dsimp only; rw [DATA_BASE_toNat]; unfold RODATA_LO; omega)).trans (hzero0 a h1 h2)
      -- `[1..19]` prepare `wireHMsg p.r msg`
      have hstHM_0 := symRun_reloc vfSymHMsg vfIndepHMsg (vfSub 1 19 vfBlkHMsg rfl (by decide)) s2 hs2_pc
        (by simp [Result.obligs, vfSymHMsg.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval])
      set s3 := vfSymHMsg.res.st.toState s2
        (vfSymHMsg.res.pc.eval s2 + ((0x1000#64 + BitVec.ofNat 64 (4 * 1)) - 0x1000#64)) with hs3
      have hstHM : Steps verifyImage s2 19 19 s3 := Steps.of_eq hstHM_0 rfl rfl
      have hs3_pc : s3.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 20) := by
        rw [hs3, SymState.toState_pc]; simp only [vfSymHMsg.res, E.eval]; decide
      have hregHM : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x28] s2 s3 :=
        SymState.regsPreserved (by decide) s2 _
      have hmemHM : MemEqOutside [(0x1000, 0x1040)] s2 s3 := by
        rw [hs3]; apply SymState.memEqOutside s2 _
        intro kv hkv a ha; have h0 := ha _ List.mem_cons_self
        simp only [vfSymHMsg.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
        rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (
          intro heq; have h1 := congrArg BitVec.toNat heq
          simp only [Addr.eval, E.eval, BinOp.eval, BitVec.add_zero] at h1
          first | (change a.toNat = 0x1000 at h1; omega)
                | (change a.toNat = 0x1008 at h1; omega)
                | (change a.toNat = 0x1010 at h1; omega)
                | (change a.toNat = 0x1018 at h1; omega)
                | (change a.toNat = 0x1020 at h1; omega)
                | (change a.toNat = 0x1028 at h1; omega)
                | (change a.toNat = 0x1030 at h1; omega)
                | (change a.toNat = 0x1038 at h1; omega))
      -- `[20]` ECALL hash `wireHMsg p.r msg`
      have hf_ec : fetch verifyImage s3 = some (.base .ECALL) := by
        rw [CodeAt.fetch_at codeAt_VF_vf_start 20 0x00000073#32 rfl s3 hs3_pc, decode_ecall]
      have hs3_5 : s3.getReg .x5 = 0#64 := by simp [hs3, vfSymHMsg.res, RegFile.get, E.eval]
      have hs3_10 : s3.getReg .x10 = ADDR_HBUF := by simp [hs3, vfSymHMsg.res, RegFile.get, E.eval, ADDR_HBUF]
      have hs3_11 : s3.getReg .x11 = BitVec.ofNat 64 (64 * 1) := by simp [hs3, vfSymHMsg.res, RegFile.get, E.eval]
      have hs3_12 : s3.getReg .x12 = ADDR_HOUT := by simp [hs3, vfSymHMsg.res, RegFile.get, E.eval, ADDR_HOUT]
      have hv_ec : hashArgumentsValid s3 = true :=
        hashArgumentsValid_of s3 ADDR_HBUF ADDR_HOUT 1 hs3_10 hs3_11 hs3_12 (by decide) (by decide) (by decide) (by decide) (by decide)
      have hq_ec : hashInput s3 = wireHMsg p.r msg := by
        unfold wireHMsg
        apply hashInput_eq_mkQuery s3 ADDR_HBUF 1 (by decide) _ hs3_10 hs3_11 (by decide) (by decide)
        intro j hj
        have h4192 : s2.getMem 4192#64 = p.r.extractLsb' 0 64 := hsig2.rLo
        have h4200 : s2.getMem 4200#64 = (p.r.extractLsb' 64 31).setWidth 64 := hsig2.rHi
        have h48 : s2.getMem 48#64 = msg.extractLsb' 0 64 := (hmem02_lo 0x30#64 (by decide)).trans hm0_0
        have h56 : s2.getMem 56#64 = msg.extractLsb' 64 64 := (hmem02_lo 0x38#64 (by decide)).trans hm8_0
        have h64 : s2.getMem 64#64 = msg.extractLsb' 128 64 := (hmem02_lo 0x40#64 (by decide)).trans hm16_0
        have h72 : s2.getMem 72#64 = msg.extractLsb' 192 64 := (hmem02_lo 0x48#64 (by decide)).trans hm24_0
        interval_cases j <;>
          simp only [hs3, SymState.toState_getMem, vfSymHMsg.res, memEval, Addr.eval, E.eval, BinOp.eval,
            ADDR_HBUF, h4192, h4200, h48, h56, h64, h72, TAG_H_MSG] <;> rfl
      have hpreHash := SimRun.steps_then ((hstJU.trans hstU).trans hstHM)
        (SimRun.of_hash hf_ec hs3_5 hv_ec hq_ec)
      refine SimRun.conseq (m₁ := (5982 + stU + 19 + 1) + 180000) ?_
        (by omega) (fun _ _ _ h _ => h)
      exact SimRun.bind_flat hpreHash (m₂ := 180000) (fun s4 hAns c1 hP1 _ => by
        obtain ⟨c1', ⟨rfl, rfl⟩, _, hc1_eq⟩ := hP1
        have hs4_pc : (writeHash s3 hAns).pc = 0x1000#64 + BitVec.ofNat 64 (4 * 21) := by
          rw [writeHash_pc, hs3_pc]; decide
        have hs4_2 : (writeHash s3 hAns).getReg .x2 = DATA_BASE := by
          rw [writeHash_getReg, hregHM .x2 (by decide), hs2_2]
        have hmem24 : MemEqOutside [(0x1000, 0x1060)] s2 (writeHash s3 hAns) := fun a ha => by
          have h0 := ha _ List.mem_cons_self
          rw [writeHash_getMem_ne s3 hAns a, hmemHM a (by intro r hr; simp at hr; subst hr; omega)]
          all_goals (rw [hs3_12]; intro heq; have h1 := congrArg BitVec.toNat heq; simp [ADDR_HOUT] at h1; omega)
        have hro4 : RodataAt (writeHash s3 hAns) := hro2.of_memEqOutside hmem24 (by intro r hr; simp at hr; subst hr; decide)
        have hsig4 : SigInMem (writeHash s3 hAns) p := hsig2.of_memEqOutside hmem24
          (by intro r hr; simp at hr; subst hr; decide) (by intro r hr; simp at hr; subst hr; decide)
        have hpk4 : (writeHash s3 hAns).getMem 0x20#64 = pk.extractLsb' 0 64 ∧
            (writeHash s3 hAns).getMem 0x28#64 = pk.extractLsb' 64 64 :=
          ⟨(hmem24 0x20#64 (by intro r hr; simp at hr; subst hr; left; decide)).trans ((hmem02_lo 0x20#64 (by decide)).trans hpk0_0),
           (hmem24 0x28#64 (by intro r hr; simp at hr; subst hr; left; decide)).trans ((hmem02_lo 0x28#64 (by decide)).trans hpk8_0)⟩
        have hzero4 : ∀ a : Word, 0x10000 ≤ a.toNat → a.toNat < 0x40000 → (writeHash s3 hAns).getMem a = 0#64 := fun a h1 h2 =>
          (hmem24 a (by intro r hr; simp at hr; subst hr; right; omega)).trans (hzero2 a h1 h2)
        have hw4 := writeHash_getMem_words s3 hAns; rw [hs3_12] at hw4
        refine (vf_postHMsg_spec pk p hAns (writeHash s3 hAns) hs4_pc hs4_2 hro4 hsig4 hpk4.1 hpk4.2 hzero4
          hw4.1 hw4.2.1 hw4.2.2.1 hw4.2.2.2).conseq le_rfl ?_
        rintro t ok c2 ⟨hend, hst2, hcyc2⟩ _
        exact ⟨hend,
          by rw [hc1_eq]; simp only [ExecCost.add]; omega,
          by rw [hc1_eq]; simp only [ExecCost.add, ORACLE_QUERY_RISCV_CYCLES, blocks_wireHMsg]; omega⟩)
  exact simRun_haltOrFault hsim (by unfold CYCLE_LIMIT; norm_num : 225700 + 1 ≤ CYCLE_LIMIT) (fun t ok c hP _ => by
    obtain ⟨hend, _, hcyc⟩ := hP
    rcases hend with ⟨hf, ht5, ht10⟩ | ⟨hok, hf⟩
    · left
      refine ⟨hf, ht5, ?_, rfl, by dsimp only; omega⟩
      cases ok <;> simp [ht10]
    · right
      subst hok
      exact ⟨hf, rfl, rfl, by dsimp only; omega⟩)

theorem verify_output (h : Hash) (msg : Message) (pk : PublicKey) (raw : Sig) :
    (evalWithAnswerFn h (submission.run .verify (msg, pk, raw))).output =
      evalWithAnswerFn h ((fun ok => if ok then some () else none) <$> verifyIdeal pk msg raw) := by
  have h1 := eval_run_output submission .verify (msg, pk, raw) h
  have himg : submission.image .verify = verifyImage := rfl
  rw [himg] at h1
  obtain ⟨hexit, _, _⟩ := (verify_execSim msg pk raw).eval h
  rw [h1, evalWithAnswerFn_map]; dsimp only
  rw [hexit]
  cases evalWithAnswerFn h (verifyIdeal pk msg raw) <;> rfl

theorem verify_compressions_eq (h : Hash) (msg : Message) (pk : PublicKey) (raw : Sig) :
    (evalWithAnswerFn h (submission.run .verify (msg, pk, raw))).compressions =
      compBlocks h (verifyIdeal pk msg raw) := by
  have h1 := eval_run_compressions submission .verify (msg, pk, raw) h
  have himg : submission.image .verify = verifyImage := rfl
  rw [himg] at h1
  exact h1.trans ((verify_execSim msg pk raw).eval h).2.1

theorem verify_compressions (h : Hash) (msg : Message) (pk : PublicKey) (raw : Sig) :
    (evalWithAnswerFn h (submission.run .verify (msg, pk, raw))).compressions ≤ VERIFY_COMPS := by
  rw [verify_compressions_eq h msg pk raw]
  exact compBlocks_verifyIdeal_le h pk msg raw

theorem verify_cycles (h : Hash) (msg : Message) (pk : PublicKey) (raw : Sig) :
    (evalWithAnswerFn h (submission.run .verify (msg, pk, raw))).cycles ≤ 560600 := by
  have h1 := eval_run_cycles submission .verify (msg, pk, raw) h
  have himg : submission.image .verify = verifyImage := rfl
  rw [himg] at h1
  exact h1 ▸ ((verify_execSim msg pk raw).eval h).2.2

theorem verify_hashCalls (h : Hash) (msg : Message) (pk : PublicKey) (raw : Sig) :
    hashCalls h (submission.run .verify (msg, pk, raw)) =
      hashCalls h (verifyIdeal pk msg raw) := by
  have h1 := hashCalls_run submission .verify (msg, pk, raw) h
  have himg : submission.image .verify = verifyImage := rfl
  rw [himg] at h1
  exact h1.trans ((verify_execSim msg pk raw).hashCalls_eq h)

theorem verify_bounded (msg : Message) (pk : PublicKey) (raw : Sig) :
    AllQueriesBounded (submission.run .verify (msg, pk, raw)) := by
  apply allQueriesBounded_run submission .verify (msg, pk, raw)
  have himg : submission.image .verify = verifyImage := rfl
  rw [himg]
  exact (verify_execSim msg pk raw).allQueriesBounded (verifyIdeal_bounded pk msg raw)

end ShrincsGolfCandidate.M167_2832.Machine.VerifyProof
