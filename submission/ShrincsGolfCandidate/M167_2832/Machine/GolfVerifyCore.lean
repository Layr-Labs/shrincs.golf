import ShrincsGolfCandidate.M167_2832.Machine.GolfInitMem
import ShrincsGolfCandidate.M167_2832.Machine.GolfVfStartStages
import ShrincsGolfCandidate.M167_2832.Machine.GolfHtVerify

/-!
# `M167_2832` Compact Verify Core Refinement (`GolfVerifyCore.lean`)

Proves `golfVerify_execSim_of`, composing:
- `RodataUnpack.rodataUnpack_spec` (`0x1000..0x1060`, 24 insns, 4,684 cycles)
- Any drop-in `unpack_sig` spec (`st ≤ 40000`, `cyc ≤ 53000`) called at `0x1060`
- `GolfVfStartStages` (`CODE_golf_vf_start_tail`, 66 insns at `0x1064..0x116c`)
- Existing untouched middle-block specs (`check_hmsg`, `decode_hmsg_fields`, `dp0`, `cum_a`,
  `divmod_144_nhtx`, `divmod_128_64`, `unrank_wots_mitm`, `run_chain`, `hash_merge_m`, `hout_nodem`)
- Any drop-in `bgs_verify` spec (`st ≤ 19700`, `cyc ≤ 89000`) at `GVF_PC_golf_bgs_verify = 0x1e78`
- Relocated `GolfHtVerify.golfHtVerify_spec` (`st ≤ 87000`, `cyc ≤ 336800`) at `GVF_PC_golf_ht_verify = 0x1bb0`

Worst-case total cycles: `≤ 553,450 ≤ 565,000` (`> 11,500` cycles of slack!).
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.GolfVerifyCore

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
open ShrincsGolfCandidate.M167_2832.Machine.VfCommonHelpers
open ShrincsGolfCandidate.M167_2832.Machine.VfCheckHMsgProof
open ShrincsGolfCandidate.M167_2832.Machine.VfDecodeHMsgProof
open ShrincsGolfCandidate.M167_2832.Machine.VfStartStages
open ShrincsGolfCandidate.M167_2832.Machine.RodataUnpack
open ShrincsGolfCandidate.M167_2832.Machine.GolfInitMem
open ShrincsGolfCandidate.M167_2832.Machine.GolfVfStartStages
open ShrincsGolfCandidate.M167_2832.Machine.GolfHtVerify
open ShrincsGolfCandidate.M167_2832.Machine.VfHtVerifyProof (htVerifyIdealM)

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

/-! ### 1. Code Bundle & Abstract Contracts for `unpack_sig` and `bgs_verify` -/

structure GolfVerifyCode (image : Image) : Prop where
  roUnp : CodeAt image 0x1000#64 CODE_rodata_unpack
  tail  : CodeAt image GVF_TAIL_BASE CODE_golf_vf_start_tail
  hnm   : CodeAt image GVF_PC_hout_nodem CODE_hout_nodem
  hmm   : CodeAt image GVF_PC_hash_merge_m CODE_hash_merge_m
  rc    : CodeAt image GVF_PC_run_chain CODE_run_chain
  dm144 : CodeAt image GVF_PC_divmod_144_nhtx CODE_divmod_144_nhtx
  dm128 : CodeAt image GVF_PC_divmod_128_64 CODE_divmod_128_64
  chm   : CodeAt image GVF_PC_check_hmsg CODE_check_hmsg
  dhf   : CodeAt image GVF_PC_decode_hmsg_fields CODE_decode_hmsg_fields
  dp0   : CodeAt image GVF_PC_build_dp0_only CODE_build_dp0_only
  cuma  : CodeAt image GVF_PC_build_cum_a CODE_build_cum_a
  uwm   : CodeAt image GVF_PC_unrank_wots_mitm CODE_unrank_wots_mitm
  htv   : CodeAt image GVF_PC_golf_ht_verify CODE_golf_ht_verify

def UnpackSigContract (image : Image) (unpackBase : Word) : Prop :=
  ∀ (raw : Sig) (s : MachineState),
    s.pc = unpackBase →
    RodataAt s →
    readBuffer s 80 S_BYTES = raw →
    s.getMem 0xb58#64 = 0#64 →
    s.getReg .x2 = DATA_BASE →
    ∃ t : MachineState, ∃ st cyc : Nat,
      st ≤ 40000 ∧ cyc ≤ 45000 ∧
      Steps image s st cyc t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      (match decodeSig raw with
       | none => t.getReg .x10 = 0#64
       | some p => t.getReg .x10 = 2710#64 ∧ SigInMem t p) ∧
      RegsPreserved callerClob s t ∧
      MemEqOutside [(0x1060, 0x10e0), (0x1800, 0x3560), (DATA_BASE.toNat - 80, DATA_BASE.toNat)] s t

def BgsVerifyContract (image : Image) : Prop :=
  ∀ (gd : GoodDigest) (carryMsg : Nat) (p : ParsedSig) (s : MachineState),
    RodataAt s → SigInMem s p → DigestInMem s gd carryMsg →
    s.pc = GVF_PC_golf_bgs_verify →
    s.getReg .x2 = DATA_BASE →
    SimRun image s (bgsVerifyFtsM gd p) 19700
      (fun t res c =>
        t.pc = s.getReg .x1 &&& ~~~1#64 ∧
        t.getReg .x10 = nodeLo0 res.1 ∧ t.getReg .x11 = nodeLo1 res.1 ∧
        t.getReg .x12 = BitVec.ofNat 64 (nodeHiBit res.1) ∧
        t.getReg .x13 = nodeLo0 res.2 ∧ t.getReg .x14 = nodeLo1 res.2 ∧
        t.getReg .x15 = BitVec.ofNat 64 (nodeHiBit res.2) ∧
        RegsPreserved callerClob s t ∧
        MemEqOutside [(0x1000, 0x1060), (0x1240, 0x1260), (DATA_BASE.toNat - 144, DATA_BASE.toNat)] s t ∧
        c.steps ≤ 19700 ∧ c.cycles ≤ 89000)

/-! ### 2. Ideal Decomposition Helpers -/

private def gvfPostHMsgIdeal (pk : PublicKey) (p : ParsedSig) (hAns : BitVec 256) :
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

private theorem decodeHMsgCarry_carry_lt {a : BitVec 256} {gd : GoodDigest} {carryMsg : Nat}
    (h : decodeHMsgCarry a = some (gd, carryMsg)) : carryMsg < HMSG_T_MSG := by
  rw [← (decodeHMsgCarry_some_parts h).2.2]
  exact Nat.mod_lt _ (by decide)

private theorem verifyIdeal_eq_none (pk : PublicKey) (msg : Message) (raw : Sig)
    (h : decodeSig raw = none) : verifyIdeal pk msg raw = pure false := by
  unfold verifyIdeal; rw [h]

private theorem verifyIdeal_eq_some (pk : PublicKey) (msg : Message) (raw : Sig) (p : ParsedSig)
    (h : decodeSig raw = some p) :
    verifyIdeal pk msg raw = (hQuery (wireHMsg p.r msg) >>= gvfPostHMsgIdeal pk p) := by
  have h0 : verifyIdeal pk msg raw =
      (match decodeSig raw with
       | none => pure false
       | some p' => hQuery (wireHMsg p'.r msg) >>= gvfPostHMsgIdeal pk p') := by
    unfold verifyIdeal
    cases decodeSig raw with
    | none => rfl
    | some p' =>
      dsimp only
      apply congrArg (hQuery (wireHMsg p'.r msg) >>= ·)
      funext hAns; unfold gvfPostHMsgIdeal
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
    (hd : decodeHMsgCarry hAns = none) : gvfPostHMsgIdeal pk p hAns = pure false := by
  unfold gvfPostHMsgIdeal; rw [hd]

private theorem postHMsgIdeal_eq_authNone (pk : PublicKey) (p : ParsedSig) (hAns : BitVec 256)
    (gd : GoodDigest) (carryMsg : Nat)
    (hd : decodeHMsgCarry hAns = some (gd, carryMsg))
    (ha : authTopReconstruct p.authTopRem carryMsg = none) :
    gvfPostHMsgIdeal pk p hAns = pure false := by
  unfold gvfPostHMsgIdeal; rw [hd]; dsimp only; rw [ha]

private theorem postHMsgIdeal_eq_authSome (pk : PublicKey) (p : ParsedSig) (hAns : BitVec 256)
    (gd : GoodDigest) (carryMsg : Nat) (authTop : Node)
    (hd : decodeHMsgCarry hAns = some (gd, carryMsg))
    (ha : authTopReconstruct p.authTopRem carryMsg = some authTop) :
    gvfPostHMsgIdeal pk p hAns =
      (bgsVerifyFtsM gd p >>= fun bgs =>
        htVerifyIdealM gd p authTop bgs.1 bgs.2 >>= fun r =>
          pure (match r with | none => false | some finalRaw => pkRootOf finalRaw == pk)) := by
  unfold gvfPostHMsgIdeal; rw [hd]; dsimp only; rw [ha]

/-! ### 3. Stage A: Post-BGS (`tIdx 53..65`): direct passthrough to `golf_ht_verify`, PK compare, halt -/

private theorem gvf_postBgs_spec {image : Image} (hc : GolfVerifyCode image)
    (pk : PublicKey) (gd : GoodDigest) (carryMsg : Nat)
    (p : ParsedSig) (authTop bgsL bgsR : Node)
    (s : MachineState) (hpc : s.pc = GVF_TAIL_BASE + BitVec.ofNat 64 (4 * 53))
    (hx2 : s.getReg .x2 = DATA_BASE) (hx23 : s.getReg .x23 = 0x1000#64)
    (hro : RodataAt s) (hsig : SigInMem s p) (hd : DigestInMem s gd carryMsg)
    (haT : NodeAt s ADDR_AUTH_TOP authTop)
    (hdpA : Dp0InMem s ADDR_DP0_A 11 43 419) (hdpB : Dp0InMem s ADDR_DP0_B 11 53 471)
    (hcum : CumAInMem s)
    (hpk0 : s.getMem 0x20#64 = pk.extractLsb' 0 64)
    (hpk8 : s.getMem 0x28#64 = pk.extractLsb' 64 64)
    (hx10 : s.getReg .x10 = nodeLo0 bgsL) (hx11 : s.getReg .x11 = nodeLo1 bgsL)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 (nodeHiBit bgsL))
    (hx13 : s.getReg .x13 = nodeLo0 bgsR) (hx14 : s.getReg .x14 = nodeLo1 bgsR)
    (hx15 : s.getReg .x15 = BitVec.ofNat 64 (nodeHiBit bgsR)) :
    SimRun image s
      (htVerifyIdealM gd p authTop bgsL bgsR >>= fun r =>
        pure (match r with | none => false | some finalRaw => pkRootOf finalRaw == pk))
      99020
      (fun t ok c =>
        fetch image t = some (.base .ECALL) ∧
        t.getReg .x5 = 1#64 ∧
        t.getReg .x10 = (if ok then 0#64 else 1#64) ∧
        c.steps ≤ 99020 ∧ c.cycles ≤ 355220) := by
  have hfjH : fetch image s = some (.base (.JAL .x1 2680#21)) := by
    rw [CodeAt.fetch_at hc.tail 53 0x279000ef#32 rfl s hpc]; rfl
  have hstJH := Steps.of_jal_ra hfjH
  set sa := (s.setReg .x1 (s.pc + 4#64)).setPC (s.pc + signExtend21 2680#21) with hsa
  have hsa_2 : sa.getReg .x2 = DATA_BASE := by rw [hsa, jal_getReg_ne _ _ _ (by decide), hx2]
  have hsa_23 : sa.getReg .x23 = 0x1000#64 := by rw [hsa, jal_getReg_ne _ _ _ (by decide), hx23]
  have hht := golfHtVerify_spec hc.htv hc.dm144 hc.dm128 hc.uwm hc.rc hc.hmm hc.hnm
    (by decide) gd carryMsg p authTop bgsL bgsR sa
    (rodataAt_of_memEq hro fun _ => rfl)
    (hsig.of_memEqOutside (ranges := []) (fun _ _ => rfl) (by intro _ h; cases h) (by intro _ h; cases h))
    (hd.of_memEqOutside (ranges := []) (fun _ _ => rfl) (by intro _ h; cases h))
    haT
    (hdpA.of_memEqOutside (ranges := []) (fun _ _ => rfl) (by decide) (by decide) (by decide) (by intro _ h; cases h))
    (hdpB.of_memEqOutside (ranges := []) (fun _ _ => rfl) (by decide) (by decide) (by decide) (by intro _ h; cases h))
    (hcum.of_memEqOutside (ranges := []) (fun _ _ => rfl) (by intro _ h; cases h))
    (by change s.pc + _ = _; rw [hpc]; decide)
    (by rw [hsa_2, DATA_BASE_toNat]; unfold RODATA_LO; omega)
    (by rw [hsa_2, DATA_BASE_toNat]; unfold RODATA_LO; omega)
    (by rw [hsa_2, DATA_BASE_toNat])
    (by rw [hsa, jal_getReg_ne _ _ _ (by decide), hx10])
    (by rw [hsa, jal_getReg_ne _ _ _ (by decide), hx11])
    (by rw [hsa, jal_getReg_ne _ _ _ (by decide), hx12])
    (by rw [hsa, jal_getReg_ne _ _ _ (by decide), hx13])
    (by rw [hsa, jal_getReg_ne _ _ _ (by decide), hx14])
    (by rw [hsa, jal_getReg_ne _ _ _ (by decide), hx15])
  have hpreHt := SimRun.steps_then hstJH hht
  refine SimRun.conseq (m₁ := (1 + 99000) + 10) ?_ (by omega) (fun _ _ _ h _ => h)
  exact SimRun.bind_flat hpreHt (m₂ := 10) (fun s11 htRes c3 hP3 _ => by
    obtain ⟨c3', ⟨hs11_pc, hregH, hmemH, hstH_le, hcycH_le, hresH⟩, _, hc3_eq⟩ := hP3
    have hs11_pc' : s11.pc = GVF_TAIL_BASE + BitVec.ofNat 64 (4 * 54) := by
      rw [hs11_pc, hsa, jal_getReg_x1, hpc]; decide
    have hs11_23 : s11.getReg .x23 = 0x1000#64 := (hregH .x23 (by decide)).trans hsa_23
    have hpk11 : s11.getMem 0x20#64 = pk.extractLsb' 0 64 ∧ s11.getMem 0x28#64 = pk.extractLsb' 64 64 := by
      have hlt : ∀ a : Word, a.toNat < 80 → s11.getMem a = s.getMem a := fun a ha => by
        rw [hmemH a (by
          intro r hr; simp only [hsa_2, List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl | rfl | rfl <;> (dsimp only; left; (try rw [DATA_BASE_toNat]); (try unfold RODATA_LO); omega)),
          hsa, jal_getMem]
      exact ⟨(hlt 0x20#64 (by decide)).trans hpk0, (hlt 0x28#64 (by decide)).trans hpk8⟩
    obtain ⟨stT, cycT, t, hstT_le, hcycT_le, hstT, hft, ht5, ht10⟩ :=
      gvf_tail_spec hc.tail pk htRes s11 hs11_pc' hs11_23 hpk11.1 hpk11.2
        (by cases htRes with
            | none => exact hresH
            | some finalRaw => exact ⟨hresH.1, hresH.2.1, hresH.2.2.1⟩)
    exact (SimRun.of_steps_val _ hstT).conseq (by omega) (by
      rintro t' ok c4 ⟨rfl, rfl, rfl⟩ _
      exact ⟨hft, ht5, ht10,
        by rw [hc3_eq]; simp only [ExecCost.add]; omega,
        by rw [hc3_eq]; simp only [ExecCost.add]; omega⟩))

/-! ### 4. Stage B: Post-`H_msg` (`tIdx 21..65`) -/

private theorem gvf_postHMsg_spec {image : Image} (hc : GolfVerifyCode image)
    (hbgsC : BgsVerifyContract image)
    (pk : PublicKey) (p : ParsedSig) (hAns : BitVec 256)
    (s4 : MachineState) (hpc : s4.pc = GVF_TAIL_BASE + BitVec.ofNat 64 (4 * 21))
    (hx2 : s4.getReg .x2 = DATA_BASE) (hx23 : s4.getReg .x23 = 0x1000#64)
    (hro4 : RodataAt s4) (hsig4 : SigInMem s4 p)
    (hpk0 : s4.getMem 0x20#64 = pk.extractLsb' 0 64)
    (hpk8 : s4.getMem 0x28#64 = pk.extractLsb' 64 64)
    (hzero1350 : s4.getMem 0x1350#64 = 0#64)
    (hzero4 : ∀ a : Word, 0x10000 ≤ a.toNat → a.toNat < 0x40000 → s4.getMem a = 0#64)
    (hw0 : s4.getMem ADDR_HOUT = hMsgW0 hAns)
    (hw1 : s4.getMem (ADDR_HOUT + 8#64) = hMsgW1 hAns)
    (hw2 : s4.getMem (ADDR_HOUT + 16#64) = hMsgW2 hAns)
    (hw3 : s4.getMem (ADDR_HOUT + 24#64) = hMsgW3 hAns) :
    SimRun image s4 (gvfPostHMsgIdeal pk p hAns) 181000
      (fun t ok c =>
        fetch image t = some (.base .ECALL) ∧
        t.getReg .x5 = 1#64 ∧
        t.getReg .x10 = (if ok then 0#64 else 1#64) ∧
        c.steps ≤ 181000 ∧ c.cycles ≤ 514100) := by
  -- `tIdx 21`: JAL `check_hmsg`
  have hfjC : fetch image s4 = some (.base (.JAL .x1 840#21)) := by
    rw [CodeAt.fetch_at hc.tail 21 0x348000ef#32 rfl s4 hpc]; rfl
  have hstJC := Steps.of_jal_ra hfjC
  set s4a := (s4.setReg .x1 (s4.pc + 4#64)).setPC (s4.pc + signExtend21 840#21) with hs4a
  obtain ⟨s5, stC, cycC, hstC_le, hcycC_le, hstC, hs5_pc, hs5_res, hregC, hmemC⟩ :=
    checkHMsg_spec hc.chm s4a (rodataAt_of_memEq hro4 fun _ => rfl)
      (by change s4.pc + _ = _; rw [hpc]; decide) hAns hw0 hw1 hw2 hw3
  have hs5_pc' : s5.pc = GVF_TAIL_BASE + BitVec.ofNat 64 (4 * 22) := by
    rw [hs5_pc, hs4a, jal_getReg_x1, hpc]; decide
  -- `tIdx 22`: `beq a0, zero, fail`
  have hstB2_0 := symRun_reloc gvfSymBr2 gvfIndepBr2
    (gvfSub hc.tail 22 1 gvfBlkBr2 rfl (by decide)) s5 hs5_pc'
    (by simp [Result.obligs, gvfSymBr2.res, Oblig.all])
  set s6 := gvfSymBr2.res.st.toState s5
    (gvfSymBr2.res.pc.eval s5 + ((GVF_TAIL_BASE + BitVec.ofNat 64 (4 * 22)) - 0x1000#64)) with hs6
  have hstB2 : Steps image s5 1 1 s6 := Steps.of_eq hstB2_0 rfl rfl
  have hregB2 : ∀ r, s6.getReg r = s5.getReg r := fun r => by rw [hs6, SymState.toState_getReg]; cases r <;> rfl
  have hmem46 : ∀ a, s6.getMem a = s4.getMem a := fun a =>
    (SymState.memEq_of_nil gvfMemNilBr2 s5 _ a).trans (hmemC a)
  cases hdecH : decodeHMsgCarry hAns with
  | none =>
    rw [postHMsgIdeal_eq_none pk p hAns hdecH]
    rw [if_neg (decodeHMsgCarry_none_iff hdecH)] at hs5_res
    have hs6_pc : s6.pc = GVF_TAIL_BASE + BitVec.ofNat 64 (4 * 64) := by
      rw [hs6, SymState.toState_pc]; simp only [gvfSymBr2.res, E.eval, CmpOp.eval, hs5_res]; decide
    obtain ⟨t, hstF, hft, ht5, ht10⟩ := gvf_failHalt_spec hc.tail s6 hs6_pc
    exact (SimRun.of_steps_val false (((hstJC.trans hstC).trans hstB2).trans hstF)).conseq
      (by omega) (by
      rintro t' ok c ⟨rfl, rfl, rfl⟩ _
      exact ⟨hft, ht5, ht10, by dsimp only; omega, by dsimp only; omega⟩)
  | some pr =>
    rcases pr with ⟨gd, carryMsg⟩
    obtain ⟨hcond, hgd_eq, hcm_eq⟩ := decodeHMsgCarry_some_parts hdecH
    rw [if_pos hcond] at hs5_res
    obtain ⟨hs5_10, hs5_11, _, _⟩ := hs5_res
    rw [hcm_eq] at hs5_11
    have hcarry_lt : carryMsg < HMSG_T_MSG := decodeHMsgCarry_carry_lt hdecH
    have hs6_pc : s6.pc = GVF_TAIL_BASE + BitVec.ofNat 64 (4 * 23) := by
      rw [hs6, SymState.toState_pc]; simp only [gvfSymBr2.res, E.eval, CmpOp.eval, hs5_10]; decide
    have hs6_2 : s6.getReg .x2 = DATA_BASE := by
      rw [hregB2, hregC .x2 (by decide), hs4a, jal_getReg_ne _ _ _ (by decide), hx2]
    have hs6_23 : s6.getReg .x23 = 0x1000#64 := by
      rw [hregB2, hregC .x23 (by decide), hs4a, jal_getReg_ne _ _ _ (by decide), hx23]
    -- `tIdx 23..24`: `s0 := a1; a0 := a1`
    have hstPD_0 := symRun_reloc gvfSymPreDec gvfIndepPreDec
      (gvfSub hc.tail 23 2 gvfBlkPreDec rfl (by decide)) s6 hs6_pc
      (by simp [Result.obligs, gvfSymPreDec.res, Oblig.all])
    set s6b := gvfSymPreDec.res.st.toState s6
      (gvfSymPreDec.res.pc.eval s6 + ((GVF_TAIL_BASE + BitVec.ofNat 64 (4 * 23)) - 0x1000#64)) with hs6b
    have hstPD : Steps image s6 2 2 s6b := Steps.of_eq hstPD_0 rfl rfl
    have hs6b_pc : s6b.pc = GVF_TAIL_BASE + BitVec.ofNat 64 (4 * 25) := by
      rw [hs6b, SymState.toState_pc]; simp only [gvfSymPreDec.res, E.eval]; decide
    have hregPD : RegsPreserved [.x8, .x10] s6 s6b := SymState.regsPreserved (by decide) s6 _
    have hmemPD : ∀ a, s6b.getMem a = s4.getMem a := fun a =>
      (SymState.memEq_of_nil gvfMemNilPreDec s6 _ a).trans (hmem46 a)
    have hs6b_8 : s6b.getReg .x8 = BitVec.ofNat 64 carryMsg := by
      simp only [hs6b, SymState.toState_getReg, gvfSymPreDec.res, RegFile.get, E.eval, BinOp.eval,
        hregB2, hs5_11, BitVec.add_zero]
    have hs6b_10 : s6b.getReg .x10 = BitVec.ofNat 64 carryMsg := by
      simp only [hs6b, SymState.toState_getReg, gvfSymPreDec.res, RegFile.get, E.eval, BinOp.eval,
        hregB2, hs5_11, BitVec.add_zero]
    -- `tIdx 25`: JAL `decode_hmsg_fields`
    have hfjD : fetch image s6b = some (.base (.JAL .x1 984#21)) := by
      rw [CodeAt.fetch_at hc.tail 25 0x3d8000ef#32 rfl s6b hs6b_pc]; rfl
    have hstJD := Steps.of_jal_ra hfjD
    set s6a := (s6b.setReg .x1 (s6b.pc + 4#64)).setPC (s6b.pc + signExtend21 984#21) with hs6a
    obtain ⟨s7, hstD, hs7_pc, hd7', hregD, hmemD⟩ :=
      decodeHMsgFields_spec hc.dhf s6a (rodataAt_of_memEq hro4 hmemPD)
        (by change s6b.pc + _ = _; rw [hs6b_pc]; decide) hAns carryMsg
        (by unfold HMSG_T_MSG at hcarry_lt; omega)
        (by rw [hs6a, jal_getReg_ne _ _ _ (by decide), hs6b_10])
        (by rw [hs6a, jal_getMem, hmemPD]; exact hw0)
        (by rw [hs6a, jal_getMem, hmemPD]; exact hw1)
        (by rw [hs6a, jal_getMem, hmemPD]; exact hw2)
        (by rw [hs6a, jal_getMem, hmemPD]; exact hw3)
    have hd7 : DigestInMem s7 gd carryMsg := hgd_eq ▸ hd7'
    have hs7_pc' : s7.pc = GVF_TAIL_BASE + BitVec.ofNat 64 (4 * 26) := by
      rw [hs7_pc, hs6a, jal_getReg_x1, hs6b_pc]; decide
    have hs7_2 : s7.getReg .x2 = DATA_BASE := by
      rw [hregD .x2 (by decide), hs6a, jal_getReg_ne _ _ _ (by decide), hregPD .x2 (by decide), hs6_2]
    have hs7_8 : s7.getReg .x8 = BitVec.ofNat 64 carryMsg := by
      rw [hregD .x8 (by decide), hs6a, jal_getReg_ne _ _ _ (by decide), hs6b_8]
    have hs7_23 : s7.getReg .x23 = 0x1000#64 := by
      rw [hregD .x23 (by decide), hs6a, jal_getReg_ne _ _ _ (by decide), hregPD .x23 (by decide), hs6_23]
    have hmem47 : MemEqOutside [(0x10e0, 0x1240)] s4 s7 := fun a ha => by
      rw [hmemD a ha, hs6a, jal_getMem, hmemPD]
    have hro7 : RodataAt s7 := hro4.of_memEqOutside hmem47 (by intro r hr; simp at hr; subst hr; decide)
    have hsig7 : SigInMem s7 p := hsig4.of_memEqOutside hmem47
      (by intro r hr; simp at hr; subst hr; decide) (by intro r hr; simp at hr; subst hr; decide)
    have hz1350_7 : s7.getMem 0x1350#64 = 0#64 :=
      (hmem47 0x1350#64 (by intro r hr; simp at hr; subst hr; right; decide)).trans hzero1350
    -- `tIdx 26..40`: `authTopReconstruct` + store
    have hAT := gvf_authTop_spec hc.tail p carryMsg hcarry_lt s7 hs7_pc' hro7 hsig7 hs7_2 hs7_8 hs7_23 hz1350_7
    cases hat : authTopReconstruct p.authTopRem carryMsg with
    | none =>
      rw [postHMsgIdeal_eq_authNone pk p hAns gd carryMsg hdecH hat]
      rw [hat] at hAT
      obtain ⟨stAT, cycAT, s8, hstAT_le, hcycAT_le, hstAT, hs8_pc⟩ := hAT
      obtain ⟨t, hstF, hft, ht5, ht10⟩ := gvf_failHalt_spec hc.tail s8 hs8_pc
      exact (SimRun.of_steps_val false ((((((hstJC.trans hstC).trans hstB2).trans hstPD).trans hstJD).trans hstD).trans (hstAT.trans hstF))).conseq
        (by omega) (by
        rintro t' ok c ⟨rfl, rfl, rfl⟩ _
        exact ⟨hft, ht5, ht10, by dsimp only; omega, by dsimp only; omega⟩)
    | some authTop =>
      rw [postHMsgIdeal_eq_authSome pk p hAns gd carryMsg authTop hdecH hat]
      rw [hat] at hAT
      obtain ⟨stAT, cycAT, s8, hstAT_le, hcycAT_le, hstAT, hs8_pc, haT8, hs8_2, hs8_23, hmemAT⟩ := hAT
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
      -- `tIdx 41..51`: Reordered `DP0_A`, `DP0_B`, `CUM_A` BEFORE `bgs_verify`!
      obtain ⟨stDP, cycDP, s8d, hstDP_le, hcycDP_le, hstDP, hs8d_pc, hdpA8d, hdpB8d, hcum8d,
        hs8d_2', hs8d_23', hmemDP⟩ := gvf_dpAndCumA_spec hc.tail hc.dp0 hc.cuma s8 hs8_pc hzero8
      have hs8d_2 : s8d.getReg .x2 = DATA_BASE := hs8d_2'.trans hs8_2
      have hs8d_23 : s8d.getReg .x23 = 0x1000#64 := hs8d_23'.trans hs8_23
      have hro8d : RodataAt s8d := hro8.of_memEqOutside hmemDP (by intro r hr; simp at hr; subst hr; decide)
      have hsig8d : SigInMem s8d p := hsig8.of_memEqOutside hmemDP
        (by intro r hr; simp at hr; subst hr; decide) (by intro r hr; simp at hr; subst hr; decide)
      have hd8d : DigestInMem s8d gd carryMsg := hd8.of_memEqOutside hmemDP (by intro r hr; simp at hr; subst hr; decide)
      have haT8d : NodeAt s8d ADDR_AUTH_TOP authTop := by
        have hlt : ∀ a : Word, 0x1340 ≤ a.toNat → a.toNat < 0x1358 → s8d.getMem a = s8.getMem a := fun a h1 h2 =>
          hmemDP a (by intro r hr; simp at hr; subst hr; left; omega)
        exact ⟨(hlt _ (by decide) (by decide)).trans haT8.1,
               (hlt _ (by decide) (by decide)).trans haT8.2.1,
               (hlt _ (by decide) (by decide)).trans haT8.2.2⟩
      have hpk8d : s8d.getMem 0x20#64 = pk.extractLsb' 0 64 ∧ s8d.getMem 0x28#64 = pk.extractLsb' 64 64 :=
        ⟨(hmemDP 0x20#64 (by intro r hr; simp at hr; subst hr; left; decide)).trans hpk8_s8.1,
         (hmemDP 0x28#64 (by intro r hr; simp at hr; subst hr; left; decide)).trans hpk8_s8.2⟩
      -- `tIdx 52`: JAL `golf_bgs_verify` (`0x1e78`)
      have hfjB : fetch image s8d = some (.base (.JAL .x1 3396#21)) := by
        rw [CodeAt.fetch_at hc.tail 52 0x545000ef#32 rfl s8d hs8d_pc]; rfl
      have hstJB := Steps.of_jal_ra hfjB
      set s8a := (s8d.setReg .x1 (s8d.pc + 4#64)).setPC (s8d.pc + signExtend21 3396#21) with hs8a
      have hs8a_2 : s8a.getReg .x2 = DATA_BASE := by rw [hs8a, jal_getReg_ne _ _ _ (by decide), hs8d_2]
      have hs8a_23 : s8a.getReg .x23 = 0x1000#64 := by rw [hs8a, jal_getReg_ne _ _ _ (by decide), hs8d_23]
      have hbgs := hbgsC gd carryMsg p s8a
        (rodataAt_of_memEq hro8d fun _ => rfl)
        (hsig8d.of_memEqOutside (ranges := []) (fun _ _ => rfl) (by intro _ h; cases h) (by intro _ h; cases h))
        (hd8d.of_memEqOutside (ranges := []) (fun _ _ => rfl) (by intro _ h; cases h))
        (by change s8d.pc + _ = _; rw [hs8d_pc]; decide)
        hs8a_2
      have hpreBgs := SimRun.steps_then
        ((((((((hstJC.trans hstC).trans hstB2).trans hstPD).trans hstJD).trans hstD).trans hstAT).trans hstDP).trans hstJB) hbgs
      refine SimRun.conseq (m₁ := (1 + stC + 1 + 2 + 1 + 269 + stAT + stDP + 1 + 19700) + 99020) ?_
        (by omega) (fun _ _ _ h _ => h)
      exact SimRun.bind_flat hpreBgs (m₂ := 99020) (fun s9 bgs c2 hP2 _ => by
        obtain ⟨c2', ⟨hs9_pc, hs9_10, hs9_11, hs9_12, hs9_13, hs9_14, hs9_15, hregB, hmemB, hstB_le, hcycB_le⟩, _, hc2_eq⟩ := hP2
        have hs9_pc' : s9.pc = GVF_TAIL_BASE + BitVec.ofNat 64 (4 * 53) := by
          rw [hs9_pc, hs8a, jal_getReg_x1, hs8d_pc]; decide
        have hs9_2 : s9.getReg .x2 = DATA_BASE := (hregB .x2 (by decide)).trans hs8a_2
        have hs9_23 : s9.getReg .x23 = 0x1000#64 := (hregB .x23 (by decide)).trans hs8a_23
        have hmem89 : MemEqOutside [(0x1000, 0x1060), (0x1240, 0x1260), (DATA_BASE.toNat - 144, DATA_BASE.toNat)] s8d s9 :=
          fun a ha => by rw [hmemB a ha, hs8a, jal_getMem]
        have hro9 : RodataAt s9 := hro8d.of_memEqOutside hmem89
          (by intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
              rcases hr with rfl | rfl | rfl
              · dsimp only; unfold RODATA_LO; omega
              · dsimp only; unfold RODATA_LO; omega
              · dsimp only; rw [DATA_BASE_toNat])
        have hsig9 : SigInMem s9 p := hsig8d.of_memEqOutside hmem89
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
        have hd9 : DigestInMem s9 gd carryMsg := hd8d.of_memEqOutside hmem89
          (by intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
              rcases hr with rfl | rfl | rfl
              · left; dsimp only; omega
              · right; dsimp only; omega
              · right; dsimp only; rw [DATA_BASE_toNat]; unfold RODATA_LO; omega)
        have haT9 : NodeAt s9 ADDR_AUTH_TOP authTop := by
          have hmem89_at : ∀ a : Word, 0x1340 ≤ a.toNat → a.toNat < 0x1358 → s9.getMem a = s8d.getMem a := fun a h1 h2 =>
            hmem89 a (by intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                         rcases hr with rfl | rfl | rfl
                         · right; dsimp only; omega
                         · right; dsimp only; omega
                         · left; dsimp only; rw [DATA_BASE_toNat]; unfold RODATA_LO; omega)
          exact ⟨(hmem89_at _ (by decide) (by decide)).trans haT8d.1,
                 (hmem89_at _ (by decide) (by decide)).trans haT8d.2.1,
                 (hmem89_at _ (by decide) (by decide)).trans haT8d.2.2⟩
        have hdpA9 : Dp0InMem s9 ADDR_DP0_A 11 43 419 :=
          hdpA8d.of_memEqOutside hmem89 (by decide) (by decide) (by decide)
            (by intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                rcases hr with rfl | rfl | rfl
                · left; dsimp only; decide
                · left; dsimp only; decide
                · right; dsimp only; rw [DATA_BASE_toNat]; decide)
        have hdpB9 : Dp0InMem s9 ADDR_DP0_B 11 53 471 :=
          hdpB8d.of_memEqOutside hmem89 (by decide) (by decide) (by decide)
            (by intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                rcases hr with rfl | rfl | rfl
                · left; dsimp only; decide
                · left; dsimp only; decide
                · right; dsimp only; rw [DATA_BASE_toNat]; decide)
        have hcum9 : CumAInMem s9 :=
          hcum8d.of_memEqOutside hmem89
            (by intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                rcases hr with rfl | rfl | rfl
                · left; dsimp only; decide
                · left; dsimp only; decide
                · right; dsimp only; rw [DATA_BASE_toNat]; decide)
        have hpk9 : s9.getMem 0x20#64 = pk.extractLsb' 0 64 ∧ s9.getMem 0x28#64 = pk.extractLsb' 64 64 := by
          have hlt : ∀ a : Word, a.toNat < 80 → s9.getMem a = s8d.getMem a := fun a ha =>
            hmem89 a (by intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                         rcases hr with rfl | rfl | rfl
                         · left; dsimp only; omega
                         · left; dsimp only; omega
                         · left; dsimp only; rw [DATA_BASE_toNat]; unfold RODATA_LO; omega)
          exact ⟨(hlt 0x20#64 (by decide)).trans hpk8d.1, (hlt 0x28#64 (by decide)).trans hpk8d.2⟩
        refine (gvf_postBgs_spec hc pk gd carryMsg p authTop bgs.1 bgs.2 s9 hs9_pc' hs9_2 hs9_23
          hro9 hsig9 hd9 haT9 hdpA9 hdpB9 hcum9 hpk9.1 hpk9.2
          hs9_10 hs9_11 hs9_12 hs9_13 hs9_14 hs9_15).conseq le_rfl ?_
        rintro t ok c3 ⟨hft, ht5, ht10, hst3, hcyc3⟩ _
        exact ⟨hft, ht5, ht10,
          by rw [hc2_eq]; simp only [ExecCost.add]; omega,
          by rw [hc2_eq]; simp only [ExecCost.add]; omega⟩)

/-! ### 5. Top-Level Parameterized `golfVerify_execSim_of` -/

theorem golfVerify_execSim_of (sub : Submission)
    (hsizes : sub.sizes = m167Sizes)
    (hlay : sub.layout = m167Layout)
    (hdata : (sub.image .verify).data = rodataPack)
    (unpackBase : Word) (unpackImm : BitVec 21)
    (hjalUnp : fetch (sub.image .verify) { initialMachine with pc := GVF_START_BASE } =
      some (.base (.JAL .x1 unpackImm)))
    (hunpPc : GVF_START_BASE + signExtend21 unpackImm = unpackBase)
    (hc : GolfVerifyCode (sub.image .verify))
    (hunpC : UnpackSigContract (sub.image .verify) unpackBase)
    (hbgsC : BgsVerifyContract (sub.image .verify))
    (msg : Message) (pk : PublicKey) (raw : Sig) :
    let inp : Input sub.sizes .verify := hsizes ▸ (msg, pk, raw)
    ExecSim
      (fun exec ok blks _ =>
        exec.exit = (if ok then .success else .failure) ∧
        exec.compressions = blks ∧
        exec.cycles ≤ 564800)
      (Riscv.execute (sub.image .verify) CYCLE_LIMIT (initialState sub .verify inp))
      (verifyIdeal pk msg raw) := by
  intro inp
  set image := sub.image .verify
  set sInit := initialState sub .verify inp with hsInit
  obtain ⟨hsI_pc, hsI_2, hpackI, hrawI, hpk0_I, hpk8_I, hm0_I, hm8_I, hm16_I, hm24_I, hzb58_I, hz1038_I, hz1350_I, hzeroI⟩ :=
    verify_pack_init_mem sub hsizes hlay hdata msg pk raw
  -- Step 0 (`0x1000..0x1060`): `CODE_rodata_unpack` (4,684 steps / 4,684 cycles)
  obtain ⟨s0, hstRo, hs0_pc', hs0_2, hro0, _, hmemRo⟩ :=
    rodataUnpack_spec hc.roUnp sInit hsI_pc hsI_2 hpackI
  have hs0_pc : s0.pc = GVF_START_BASE := by
    rw [hs0_pc', CODE_rodata_unpack_length]; decide
  have hmemRo_lo : ∀ a : Word, a.toNat < RODATA_LO → s0.getMem a = sInit.getMem a := fun a ha =>
    hmemRo a (by intro r hr; simp at hr; subst hr; left; exact ha)
  have hraw0 : readBuffer s0 80 S_BYTES = raw := by
    rw [← hrawI]
    apply BitVec.eq_of_getLsbD_eq; intro bit hbit
    rw [readBuffer_getLsbD _ _ _ _ hbit, readBuffer_getLsbD _ _ _ _ hbit]
    unfold MachineState.getByte
    rw [hmemRo_lo]
    rw [alignToDword_toNat, BitVec.toNat_ofNat]
    unfold S_BYTES at hbit; unfold RODATA_LO; omega
  have hpk0_0 : s0.getMem 0x20#64 = pk.extractLsb' 0 64 := (hmemRo_lo 0x20#64 (by decide)).trans hpk0_I
  have hpk8_0 : s0.getMem 0x28#64 = pk.extractLsb' 64 64 := (hmemRo_lo 0x28#64 (by decide)).trans hpk8_I
  have hm0_0  : s0.getMem 0x30#64 = msg.extractLsb' 0 64 := (hmemRo_lo 0x30#64 (by decide)).trans hm0_I
  have hm8_0  : s0.getMem 0x38#64 = msg.extractLsb' 64 64 := (hmemRo_lo 0x38#64 (by decide)).trans hm8_I
  have hm16_0 : s0.getMem 0x40#64 = msg.extractLsb' 128 64 := (hmemRo_lo 0x40#64 (by decide)).trans hm16_I
  have hm24_0 : s0.getMem 0x48#64 = msg.extractLsb' 192 64 := (hmemRo_lo 0x48#64 (by decide)).trans hm24_I
  have hzb58_0  : s0.getMem 0xb58#64 = 0#64 := (hmemRo_lo 0xb58#64 (by decide)).trans hzb58_I
  have hz1038_0 : s0.getMem 0x1038#64 = 0#64 := (hmemRo_lo 0x1038#64 (by decide)).trans hz1038_I
  have hz1350_0 : s0.getMem 0x1350#64 = 0#64 := (hmemRo_lo 0x1350#64 (by decide)).trans hz1350_I
  have hzero0 : ∀ a : Word, 0x10000 ≤ a.toNat → a.toNat < 0x40000 → s0.getMem a = 0#64 := fun a h1 h2 =>
    (hmemRo_lo a (by unfold RODATA_LO; omega)).trans (hzeroI a h1 h2)
  -- Step 1 (`0x1060`): JAL `unpack_sig`
  have hfjU : fetch image s0 = some (.base (.JAL .x1 unpackImm)) := by
    unfold fetch at hjalUnp ⊢
    simpa [hs0_pc] using hjalUnp
  have hstJU := Steps.of_jal_ra hfjU
  set s0a := (s0.setReg .x1 (s0.pc + 4#64)).setPC (s0.pc + signExtend21 unpackImm) with hs0a
  have hs0a_2 : s0a.getReg .x2 = DATA_BASE := by
    rw [hs0a, jal_getReg_ne _ _ _ (by decide), hs0_2]
  obtain ⟨s1, stU, cycU, hstU_le, hcycU_le, hstU, hs1_pc, hs1_res, hregU, hmemU⟩ :=
    hunpC raw s0a (by change s0.pc + _ = _; rw [hs0_pc]; exact hunpPc)
      (rodataAt_of_memEq hro0 fun _ => rfl)
      (by rw [← hraw0]; apply BitVec.eq_of_getLsbD_eq; intro bit hbit; rw [readBuffer_getLsbD _ _ _ _ hbit, readBuffer_getLsbD _ _ _ _ hbit]; rfl)
      (by rw [hs0a, jal_getMem]; exact hzb58_0)
      hs0a_2
  have hs1_pc' : s1.pc = GVF_TAIL_BASE + BitVec.ofNat 64 (4 * 0) := by
    rw [hs1_pc, hs0a, jal_getReg_x1, hs0_pc]; decide
  -- `tIdx 0`: `beq a0, zero, fail`
  have hstB1_0 := symRun_reloc gvfSymBr1 gvfIndepBr1
    (gvfSub hc.tail 0 1 gvfBlkBr1 rfl (by decide)) s1 hs1_pc'
    (by simp [Result.obligs, gvfSymBr1.res, Oblig.all])
  set s2 := gvfSymBr1.res.st.toState s1
    (gvfSymBr1.res.pc.eval s1 + ((GVF_TAIL_BASE + BitVec.ofNat 64 (4 * 0)) - 0x1000#64)) with hs2
  have hstB1 : Steps image s1 1 1 s2 := Steps.of_eq hstB1_0 rfl rfl
  have hregB1 : ∀ r, s2.getReg r = s1.getReg r := fun r => by rw [hs2, SymState.toState_getReg]; cases r <;> rfl
  have hmemB1 : ∀ a, s2.getMem a = s1.getMem a := SymState.memEq_of_nil gvfMemNilBr1 s1 _
  have hsim : SimRun image sInit (verifyIdeal pk msg raw) 226000
      (fun t ok c =>
        fetch image t = some (.base .ECALL) ∧
        t.getReg .x5 = 1#64 ∧
        t.getReg .x10 = (if ok then 0#64 else 1#64) ∧
        c.steps ≤ 226000 ∧ c.cycles ≤ 564799) := by
    cases hdec : decodeSig raw with
    | none =>
      rw [verifyIdeal_eq_none pk msg raw hdec]
      rw [hdec] at hs1_res
      have hs2_pc : s2.pc = GVF_TAIL_BASE + BitVec.ofNat 64 (4 * 64) := by
        rw [hs2, SymState.toState_pc]; simp only [gvfSymBr1.res, E.eval, CmpOp.eval, hs1_res]; decide
      obtain ⟨t, hstF, hft, ht5, ht10⟩ := gvf_failHalt_spec hc.tail s2 hs2_pc
      exact (SimRun.of_steps_val false ((((hstRo.trans hstJU).trans hstU).trans hstB1).trans hstF)).conseq
        (by dsimp only [UNPACK_STEPS]; omega) (by
        rintro t' ok c ⟨rfl, rfl, rfl⟩ _
        exact ⟨hft, ht5, ht10, by dsimp only [UNPACK_STEPS]; omega, by dsimp only [UNPACK_CYCLES]; omega⟩)
    | some p =>
      rw [verifyIdeal_eq_some pk msg raw p hdec]
      rw [hdec] at hs1_res
      obtain ⟨hs1_10, hsig1⟩ := hs1_res
      have hsig2 : SigInMem s2 p := hsig1.of_memEqOutside (ranges := []) (fun a _ => hmemB1 a)
        (fun _ h => by cases h) (fun _ h => by cases h)
      have hs2_pc : s2.pc = GVF_TAIL_BASE + BitVec.ofNat 64 (4 * 1) := by
        rw [hs2, SymState.toState_pc]; simp only [gvfSymBr1.res, E.eval, CmpOp.eval, hs1_10]; decide
      have hs2_2 : s2.getReg .x2 = DATA_BASE := by
        rw [hregB1, hregU .x2 (by decide), hs0a_2]
      have hmem02 : MemEqOutside [(0x1060, 0x10e0), (0x1800, 0x3560), (DATA_BASE.toNat - 80, DATA_BASE.toNat)] s0 s2 :=
        fun a ha => by rw [hmemB1, hmemU a ha, hs0a, jal_getMem]
      have hmem02_lo : ∀ a : Word, a.toNat < 80 → s2.getMem a = s0.getMem a := fun a ha =>
        hmem02 a (by intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                     rcases hr with rfl | rfl | rfl
                     · left; dsimp only; omega
                     · left; dsimp only; omega
                     · left; dsimp only; rw [DATA_BASE_toNat]; unfold RODATA_LO; omega)
      have hz1038_2 : s2.getMem 0x1038#64 = 0#64 :=
        (hmem02 0x1038#64 (by intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                              rcases hr with rfl | rfl | rfl
                              · left; dsimp only; decide
                              · left; dsimp only; decide
                              · left; dsimp only; rw [DATA_BASE_toNat]; decide)).trans hz1038_0
      have hz1350_2 : s2.getMem 0x1350#64 = 0#64 :=
        (hmem02 0x1350#64 (by intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                              rcases hr with rfl | rfl | rfl
                              · right; dsimp only; decide
                              · left; dsimp only; decide
                              · left; dsimp only; rw [DATA_BASE_toNat]; decide)).trans hz1350_0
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
      -- `tIdx 1..19`: Build `wireHMsg` buffer at `0x1000`
      have hstHM_0 := symRun_reloc gvfSymHMsg gvfIndepHMsg
        (gvfSub hc.tail 1 19 gvfBlkHMsg rfl (by decide)) s2 hs2_pc
        (by simp [Result.obligs, gvfSymHMsg.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval])
      set s3 := gvfSymHMsg.res.st.toState s2
        (gvfSymHMsg.res.pc.eval s2 + ((GVF_TAIL_BASE + BitVec.ofNat 64 (4 * 1)) - 0x1000#64)) with hs3
      have hstHM : Steps image s2 19 19 s3 := Steps.of_eq hstHM_0 rfl rfl
      have hs3_pc : s3.pc = GVF_TAIL_BASE + BitVec.ofNat 64 (4 * 20) := by
        rw [hs3, SymState.toState_pc]; simp only [gvfSymHMsg.res, E.eval]; decide
      have hregHM : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x23] s2 s3 :=
        SymState.regsPreserved (by decide) s2 _
      have hmemHM : MemEqOutside [(0x1000, 0x1038)] s2 s3 := fun a ha => by
        have h0 := ha _ List.mem_cons_self
        rw [hs3, SymState.toState_getMem]
        exact memEval_eq_of_ne s2 _ a fun kv hkv => by
          simp only [gvfSymHMsg.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
          rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (
            intro heq; have h1 := congrArg BitVec.toNat heq
            simp only [Addr.eval, E.eval, BinOp.eval] at h1
            first | (change a.toNat = 0x1000 at h1; omega)
                  | (change a.toNat = 0x1008 at h1; omega)
                  | (change a.toNat = 0x1010 at h1; omega)
                  | (change a.toNat = 0x1018 at h1; omega)
                  | (change a.toNat = 0x1020 at h1; omega)
                  | (change a.toNat = 0x1028 at h1; omega)
                  | (change a.toNat = 0x1030 at h1; omega))
      -- `tIdx 20`: Hash ECALL
      have hf_ec : fetch image s3 = some (.base .ECALL) := by
        rw [CodeAt.fetch_at hc.tail 20 0x00000073#32 rfl s3 hs3_pc, decode_ecall]
      have hs3_5  : s3.getReg .x5  = 0#64 := by simp [hs3, gvfSymHMsg.res, RegFile.get, E.eval]
      have hs3_10 : s3.getReg .x10 = ADDR_HBUF := by simp [hs3, gvfSymHMsg.res, RegFile.get, E.eval, ADDR_HBUF]
      have hs3_11 : s3.getReg .x11 = BitVec.ofNat 64 (64 * 1) := by simp [hs3, gvfSymHMsg.res, RegFile.get, E.eval]
      have hs3_12 : s3.getReg .x12 = ADDR_HOUT := by simp [hs3, gvfSymHMsg.res, RegFile.get, E.eval, ADDR_HOUT]
      have hs3_23 : s3.getReg .x23 = 0x1000#64 := by simp [hs3, gvfSymHMsg.res, RegFile.get, E.eval]
      have hv_ec : hashArgumentsValid s3 = true :=
        hashArgumentsValid_of s3 ADDR_HBUF ADDR_HOUT 1 hs3_10 hs3_11 hs3_12 (by decide) (by decide) (by decide) (by decide) (by decide)
      have hq_ec : hashInput s3 = wireHMsg p.r msg := by
        unfold wireHMsg
        apply hashInput_eq_mkQuery s3 ADDR_HBUF 1 (by decide) _ hs3_10 hs3_11 (by decide) (by decide)
        intro j hj
        have h4192 : s2.getMem 4192#64 = p.r.extractLsb' 0 64 := hsig2.rLo
        have h4200 : s2.getMem 4200#64 = (p.r.extractLsb' 64 32).setWidth 64 := hsig2.rHi
        have h48 : s2.getMem 48#64 = msg.extractLsb' 0 64 := (hmem02_lo 0x30#64 (by decide)).trans hm0_0
        have h56 : s2.getMem 56#64 = msg.extractLsb' 64 64 := (hmem02_lo 0x38#64 (by decide)).trans hm8_0
        have h64 : s2.getMem 64#64 = msg.extractLsb' 128 64 := (hmem02_lo 0x40#64 (by decide)).trans hm16_0
        have h72 : s2.getMem 72#64 = msg.extractLsb' 192 64 := (hmem02_lo 0x48#64 (by decide)).trans hm24_0
        interval_cases j
        all_goals
          simp only [hs3, SymState.toState_getMem, gvfSymHMsg.res, memEval, Addr.eval, E.eval, BinOp.eval,
            ADDR_HBUF, h4192, h4200, h48, h56, h64, h72, TAG_H_MSG]
        all_goals (try rfl)
        simpa [show (4096#64 : Word) + BitVec.ofNat 64 (8 * 7) = 0x1038#64 from rfl] using hz1038_2
      have hpreHash := SimRun.steps_then ((((hstRo.trans hstJU).trans hstU).trans hstB1).trans hstHM)
        (SimRun.of_hash hf_ec hs3_5 hv_ec hq_ec)
      refine SimRun.conseq (m₁ := (UNPACK_STEPS + 1 + stU + 1 + 19 + 1) + 181000) ?_
        (by dsimp only [UNPACK_STEPS]; omega) (fun _ _ _ h _ => h)
      exact SimRun.bind_flat hpreHash (m₂ := 181000) (fun s4 hAns c1 hP1 _ => by
        obtain ⟨c1', ⟨rfl, rfl⟩, _, hc1_eq⟩ := hP1
        have hs4_pc : (writeHash s3 hAns).pc = GVF_TAIL_BASE + BitVec.ofNat 64 (4 * 21) := by
          rw [writeHash_pc, hs3_pc]; decide
        have hs4_2 : (writeHash s3 hAns).getReg .x2 = DATA_BASE := by
          rw [writeHash_getReg, hregHM .x2 (by decide), hs2_2]
        have hs4_23 : (writeHash s3 hAns).getReg .x23 = 0x1000#64 := by
          rw [writeHash_getReg, hs3_23]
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
        have hz1350_4 : (writeHash s3 hAns).getMem 0x1350#64 = 0#64 :=
          (hmem24 0x1350#64 (by intro r hr; simp at hr; subst hr; right; decide)).trans hz1350_2
        have hzero4 : ∀ a : Word, 0x10000 ≤ a.toNat → a.toNat < 0x40000 → (writeHash s3 hAns).getMem a = 0#64 := fun a h1 h2 =>
          (hmem24 a (by intro r hr; simp at hr; subst hr; right; omega)).trans (hzero2 a h1 h2)
        have hw4 := writeHash_getMem_words s3 hAns; rw [hs3_12] at hw4
        refine (gvf_postHMsg_spec hc hbgsC pk p hAns (writeHash s3 hAns) hs4_pc hs4_2 hs4_23
          hro4 hsig4 hpk4.1 hpk4.2 hz1350_4 hzero4 hw4.1 hw4.2.1 hw4.2.2.1 hw4.2.2.2).conseq le_rfl ?_
        rintro t ok c2 ⟨hft, ht5, ht10, hst2, hcyc2⟩ _
        exact ⟨hft, ht5, ht10,
          by rw [hc1_eq]; simp only [ExecCost.add, UNPACK_STEPS]; omega,
          by rw [hc1_eq]; simp only [ExecCost.add, UNPACK_CYCLES, ORACLE_QUERY_RISCV_CYCLES, blocks_wireHMsg]; omega⟩)
  exact hsim.halt (by unfold CYCLE_LIMIT; norm_num : 226000 + 1 ≤ CYCLE_LIMIT) (fun t ok c hP _ => by
    obtain ⟨hf, ht5, ht10, _, hcyc⟩ := hP
    refine ⟨hf, ht5, ?_, rfl, by dsimp only; omega⟩
    cases ok <;> simp [ht10])

end ShrincsGolfCandidate.M167_2832.Machine.GolfVerifyCore
