import ShrincsGolfCandidate.Bgs4.Machine.SignPadding
import ShrincsGolfCandidate.Bgs4.Machine.SignCore
import ShrincsGolfCandidate.Bgs4.Machine.CompactSigMem
import ShrincsGolfCandidate.Bgs4.Machine.CompactContracts
import ShrincsGolfCandidate.Bgs4.CompactWireViews
namespace ShrincsGolfCandidate.Bgs4.Machine.SignProof

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Wire
open ShrincsGolfCandidate.Bgs4.Codebook
open ShrincsGolfCandidate.Bgs4.Scheme
open ShrincsGolfCandidate.Bgs4.Machine.Rv
open ShrincsGolfCandidate.Bgs4.Machine.Images
open ShrincsGolfCandidate.Bgs4.Machine.Base
open ShrincsGolfCandidate.Bgs4.Machine.TablesAndCtrs
open ShrincsGolfCandidate.Bgs4.Machine.SigMem
open ShrincsGolfCandidate.Bgs4.Security.FiniteTable (calls calls_bind calls_pure)

set_option maxRecDepth 4000
set_option linter.unusedSimpArgs false

/-- Master lockstep `SimRun` of `signImage` from `initialState submission .sign (sk, msg)`
    against `signIdeal (sk, msg)` up to the final halt `ECALL`. -/
theorem sign_simRun_of_specs (packCtr : CompactContracts.Pack) (specs : SignSubSpecs) (sk : SecretKey) (msg : Message) :
    SimRun signImage (initialState submission .sign (sk, msg)) (signIdeal (sk, msg)) SIGN_MAX_STEPS
      (fun t res cost =>
        fetch signImage t = some (.base .ECALL) ∧
        t.getReg .x5 = 1#64 ∧
        cost.steps ≤ SIGN_MAX_STEPS ∧
        cost.cycles ≤ SIGN_MAX_CYCLES ∧
        match res with
        | none => t.getReg .x10 = 1#64
        | some sig =>
            t.getReg .x10 = 0#64 ∧
            readBuffer t LAYOUT_SIG 2981 = CompactWire.pack sig) := by
  have hsubPrfPre : CodeAt signImage (0x1000#64 + BitVec.ofNat 64 (4 * 2)) sgBlkPrfPre :=
    CodeAt.sub codeAt_signTop 2 21 (by rw [signTopCode_len]; decide)
  have hsubPrfPost : CodeAt signImage (0x1000#64 + BitVec.ofNat 64 (4 * 24)) sgBlkPrfPost :=
    CodeAt.sub codeAt_signTop 24 11 (by rw [signTopCode_len]; decide)
  have hsubOk0 : CodeAt signImage SG_PC_sign_hmsg_ok sgBlkHMsgOk0 := by
    simpa [sgBlkHMsgOk0, SG_PC_sign_hmsg_ok] using
      CodeAt.sub codeAt_signTop 51 3 (by rw [signTopCode_len]; decide)
  have hsubOk1 : CodeAt signImage (0x1000#64 + BitVec.ofNat 64 (4 * 55)) sgBlkHMsgOk1 :=
    CodeAt.sub codeAt_signTop 55 9 (by rw [signTopCode_len]; decide)
  have hsubUInit : CodeAt signImage (0x1000#64 + BitVec.ofNat 64 (4 * 109)) sgBlkUInit :=
    CodeAt.sub codeAt_signTop 109 3 (by rw [signTopCode_len]; decide)
  have hsubHtInit : CodeAt signImage (0x1000#64 + BitVec.ofNat 64 (4 * 171)) sgBlkHtInit :=
    CodeAt.sub codeAt_signTop 171 4 (by rw [signTopCode_len]; decide)
  have hsubOk : CodeAt signImage (0x1000#64 + BitVec.ofNat 64 (4 * 242)) sgBlkOk :=
    CodeAt.sub codeAt_signTop 242 2 (by rw [signTopCode_len]; decide)
  have hjal_it  : signTopCode[0]?   = some 0x3d4000ef#32 := rfl
  have hjal_dp  : signTopCode[1]?   = some 0x520000ef#32 := rfl
  have hecall23 : signTopCode[23]?  = some 0x00000073#32 := rfl
  have hjal_er  : signTopCode[54]?  = some 0x600000ef#32 := rfl
  have hjal_pc  : signTopCode[241]? = some 0x491000ef#32 := rfl
  have hsh27 : (27#64 : Word).toNat % 64 = 27 := rfl
  set s0 := initialState submission .sign (sk, msg)
  set skPrf := skPrfOf sk
  set skSeed := skSeedOf sk
  have hs0_pc : s0.pc = 0x1000#64 := initialState_sign_pc sk msg
  have hs0_sp : s0.getReg .x2 = SP_INIT := initialState_sign_sp sk msg
  have hs0_skPrf := initialState_sign_skPrf sk msg
  have hs0_skSeed := initialState_sign_skSeed sk msg
  have hs0_msg := initialState_sign_msg sk msg
  have hs0_zero := initialState_sign_zero sk msg
  -- 1. [0] jal init_tables + initTables_spec
  have hfJalIt : fetch signImage s0 = some (.base (.JAL .x1 0x3d4#21)) := by
    rw [top_fetch_eq 0 _ hjal_it s0 (by simpa using hs0_pc), decode_jal_init_tables]
  have hstJalIt := Steps.of_jal_ra hfJalIt
  set s0a := (s0.setReg .x1 (s0.pc + 4#64)).setPC (s0.pc + signExtend21 0x3d4#21)
  have hpc0a : s0a.pc = SG_PC_init_tables := by
    change s0.pc + signExtend21 0x3d4#21 = _; rw [hs0_pc]; decide
  have hs0a_ra : s0a.getReg .x1 = 0x1000#64 + BitVec.ofNat 64 (4 * 1) := by
    dsimp only [s0a]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hs0_pc]
  have hs0a_mem : ∀ a, s0a.getMem a = s0.getMem a := fun a => by
    dsimp only [s0a]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg]
  obtain ⟨s1, hstIt, hs1_pc, hccap1, hht1, hregsIt, hmemIt⟩ :=
    initTables_spec codeAt_initTables_sign s0a hpc0a
  have hpc1 : s1.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 1) := by rw [hs1_pc, hs0a_ra]; decide
  -- 2. [1] jal bgs_build_dp + hBuildDp
  have hfJalDp : fetch signImage s1 = some (.base (.JAL .x1 0x520#21)) := by
    rw [top_fetch_eq 1 _ hjal_dp s1 hpc1, decode_jal_build_dp]
  have hstJalDp := Steps.of_jal_ra hfJalDp
  set s1a := (s1.setReg .x1 (s1.pc + 4#64)).setPC (s1.pc + signExtend21 0x520#21)
  have hpc1a : s1a.pc = SG_PC_bgs_build_dp := by
    change s1.pc + signExtend21 0x520#21 = _; rw [hpc1]; decide
  have hs1a_ra : s1a.getReg .x1 = 0x1000#64 + BitVec.ofNat 64 (4 * 2) := by
    dsimp only [s1a]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hpc1]; decide
  have hs1a_mem : ∀ a, s1a.getMem a = s1.getMem a := fun a => by
    dsimp only [s1a]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg]
  obtain ⟨kDp, cDp, s2, hkDp, hcDp, hstDp, hs2_pc, hdp2, hregsDp, hmemDp⟩ :=
    specs.hBuildDp s1a hpc1a (fun j hj => by unfold MachineState.getByte; rw [hs1a_mem]; exact hccap1 j hj)
  have hpc2 : s2.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 2) := by rw [hs2_pc, hs1a_ra]; decide
  have hs2_sp : s2.getReg .x2 = SP_INIT := by
    rw [hregsDp .x2 (by decide)]
    dsimp only [s1a]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
      hregsIt .x2 (by decide)]
    dsimp only [s0a]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs0_sp]
  have hmem_s0_s2 : MemEqOutside [(0x1320, 0x1328), (0x1400, 0x1500), (0x2c00, 0x2e00)] s0 s2 := fun a ha => by
    rw [hmemDp a (fun r' hr' => by simp at hr'; subst hr'; exact ha (0x1400, 0x1500) (by simp)),
        hs1a_mem a,
        hmemIt a (fun r' hr' => by
          simp [initTablesMem] at hr'; rcases hr' with rfl | rfl
          · exact ha (0x1320, 0x1328) (by simp)
          · exact ha (0x2c00, 0x2e00) (by simp)),
        hs0a_mem a]
  have hlow_s0_s2 : LowMemEq s0 s2 :=
    LowMemEq.of_memEqOutside hmem_s0_s2 (fun r' hr' => by simp at hr'; rcases hr' with rfl | rfl | rfl <;> decide)
  -- 3. [2..22] sgBlkPrfPre + [23] ecall (wirePrfMsg skPrf msg)
  have hstPrfPre : Steps signImage s2 21 21 _ :=
    symRun_reloc sgSymPrfPre sgIndepPrfPre hsubPrfPre s2 hpc2 trivial
  set s3 := sgSymPrfPre.res.st.toState s2
    (sgSymPrfPre.res.pc.eval s2 + (0x1000#64 + BitVec.ofNat 64 (4 * 2) - 0x1000#64))
  have hpc3 : s3.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 23) := by
    simp only [s3, SymState.toState_pc, sgSymPrfPre.res, E.eval]
    exact bv_reloc_pc 0x1000#64 (BitVec.ofNat 64 (4 * 2)) 0x54#64
  have hregs3 : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x28] s2 s3 :=
    SymState.regsPreserved sgPresPrfPre s2 _
  have hmem3_out : MemEqOutside [(0x1000, 0x1040)] s2 s3 := by
    apply SymState.memEqOutside s2 _
    intro kv hkv a ha
    have h1 := ha (0x1000, 0x1040) (by simp)
    simp only [sgSymPrfPre.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (simp only [Addr.eval]; intro heq; rw [heq] at h1; revert h1; decide)
  have hs3_x5 : s3.getReg .x5 = 0#64 := by simp [s3, sgSymPrfPre.res, RegFile.get, E.eval]
  have hs3_x6 : s3.getReg .x6 = ADDR_HBUF := by simp [s3, sgSymPrfPre.res, RegFile.get, E.eval, ADDR_HBUF]
  have hs3_x10 : s3.getReg .x10 = ADDR_HBUF := by simp [s3, sgSymPrfPre.res, RegFile.get, E.eval, ADDR_HBUF]
  have hs3_x11 : s3.getReg .x11 = BitVec.ofNat 64 (64 * 1) := by simp [s3, sgSymPrfPre.res, RegFile.get, E.eval]
  have hs3_x12 : s3.getReg .x12 = ADDR_HOUT := by simp [s3, sgSymPrfPre.res, RegFile.get, E.eval, ADDR_HOUT]
  have hfEc23 : fetch signImage s3 = some (.base .ECALL) := by
    rw [top_fetch_eq 23 _ hecall23 s3 hpc3, decode_ecall]
  have hval23 : hashArgumentsValid s3 = true :=
    hashArgumentsValid_of s3 ADDR_HBUF ADDR_HOUT 1 hs3_x10 hs3_x11 hs3_x12
      le_rfl (by decide) (by decide) (by decide) (by decide)
  have hq23 : hashInput s3 = wirePrfMsg skPrf msg := by
    rw [hashInput_eq_mkQuery s3 ADDR_HBUF 1 le_rfl hs3_x10 hs3_x11 (by decide) (by decide)]
    unfold wirePrfMsg
    apply mkQuery_congr; intro j hj
    have hcases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp [s3, sgSymPrfPre.res, memEval, Addr.eval, E.eval, ADDR_HBUF, TAG_PRF_MSG]
    · simp only [s3, SymState.toState_getMem, sgSymPrfPre.res, memEval, Addr.eval, E.eval,
        ADDR_HBUF, show (0x1000#64 : Word) + BitVec.ofNat 64 (8 * 1) = 0x1008#64 by decide,
        BitVec.reduceEq, ↓reduceIte]
      rw [hlow_s0_s2 0#64 (by decide)]; exact hs0_skPrf.1
    · simp only [s3, SymState.toState_getMem, sgSymPrfPre.res, memEval, Addr.eval, E.eval,
        ADDR_HBUF, show (0x1000#64 : Word) + BitVec.ofNat 64 (8 * 2) = 0x1010#64 by decide,
        BitVec.reduceEq, ↓reduceIte]
      rw [hlow_s0_s2 8#64 (by decide)]; exact hs0_skPrf.2
    · simp only [s3, SymState.toState_getMem, sgSymPrfPre.res, memEval, Addr.eval, E.eval,
        ADDR_HBUF, show (0x1000#64 : Word) + BitVec.ofNat 64 (8 * 3) = 0x1018#64 by decide,
        BitVec.reduceEq, ↓reduceIte]
      rw [hlow_s0_s2 48#64 (by decide)]; simpa [LAYOUT_MSG] using hs0_msg 0 (by decide)
    · simp only [s3, SymState.toState_getMem, sgSymPrfPre.res, memEval, Addr.eval, E.eval,
        ADDR_HBUF, show (0x1000#64 : Word) + BitVec.ofNat 64 (8 * 4) = 0x1020#64 by decide,
        BitVec.reduceEq, ↓reduceIte]
      rw [hlow_s0_s2 56#64 (by decide)]; simpa [LAYOUT_MSG] using hs0_msg 1 (by decide)
    · simp only [s3, SymState.toState_getMem, sgSymPrfPre.res, memEval, Addr.eval, E.eval,
        ADDR_HBUF, show (0x1000#64 : Word) + BitVec.ofNat 64 (8 * 5) = 0x1028#64 by decide,
        BitVec.reduceEq, ↓reduceIte]
      rw [hlow_s0_s2 64#64 (by decide)]; simpa [LAYOUT_MSG] using hs0_msg 2 (by decide)
    · simp only [s3, SymState.toState_getMem, sgSymPrfPre.res, memEval, Addr.eval, E.eval,
        ADDR_HBUF, show (0x1000#64 : Word) + BitVec.ofNat 64 (8 * 6) = 0x1030#64 by decide,
        BitVec.reduceEq, ↓reduceIte]
      rw [hlow_s0_s2 72#64 (by decide)]; simpa [LAYOUT_MSG] using hs0_msg 3 (by decide)
    · simp [s3, sgSymPrfPre.res, memEval, Addr.eval, E.eval, ADDR_HBUF]
  have hStepInit : Steps signImage s0 (1 + 84 + 1 + kDp + 21) (1 + 129 + 1 + cDp + 21) s3 :=
    Steps.of_eq ((((hstJalIt.trans hstIt).trans hstJalDp).trans hstDp).trans hstPrfPre) (by omega) (by omega)
  have hRunPrf := SimRun.steps_then hStepInit (SimRun.of_hash hfEc23 hs3_x5 hval23 hq23)
  unfold signIdeal
  dsimp only
  refine (SimRun.bind hRunPrf
    (m₂ := 19_990_000_000)
    (P₂ := fun _ _ _ (t : MachineState) (res : Option (Bytes S_BYTES)) (c : ExecCost) =>
      fetch signImage t = some (.base .ECALL) ∧
      t.getReg .x5 = 1#64 ∧
      c.steps ≤ 19_990_000_000 ∧
      c.cycles ≤ 59_990_000_000 ∧
      match res with
      | none => t.getReg .x10 = 1#64
      | some sig =>
          t.getReg .x10 = 0#64 ∧
          readBuffer t LAYOUT_SIG 2981 = CompactWire.pack sig)
    (fun sH rAns c1 ⟨_, ⟨hsH, _⟩, _, _⟩ _ => by
      subst hsH
      set r := rAns.extractLsb' 0 128
      have hpcH : (writeHash s3 rAns).pc = 0x1000#64 + BitVec.ofNat 64 (4 * 24) := by
        rw [writeHash_pc, hpc3, BitVec.add_assoc]; rfl
      have hwOut := writeHash_getMem_words s3 rAns
      rw [hs3_x12] at hwOut
      have hr_lo0 : rAns.extractLsb' 0 64 = r.extractLsb' 0 64 := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [r, hi]
      have hr_lo1 : rAns.extractLsb' 64 64 = r.extractLsb' 64 64 := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [r, hi]
      -- 4. [24..34] sgBlkPrfPost (11 steps)
      have hsH_x6 : (writeHash s3 rAns).getReg .x6 = ADDR_HBUF := by rw [writeHash_getReg, hs3_x6]
      have hoblPost : sgSymPrfPost.res.obligs (writeHash s3 rAns) := by
        simp only [Result.obligs, sgSymPrfPost.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
          hsH_x6]
        decide
      have hstPrfPost : Steps signImage (writeHash s3 rAns) 11 11 _ :=
        symRun_reloc sgSymPrfPost sgIndepPrfPost hsubPrfPost (writeHash s3 rAns) hpcH hoblPost
      set s4 := sgSymPrfPost.res.st.toState (writeHash s3 rAns)
        (sgSymPrfPost.res.pc.eval (writeHash s3 rAns) + (0x1000#64 + BitVec.ofNat 64 (4 * 24) - 0x1000#64))
      have hpc4 : s4.pc = SG_PC_sign_hmsg_loop := by
        simp only [s4, SymState.toState_pc, sgSymPrfPost.res, E.eval]; decide
      have hregs4 : RegsPreserved [.x7, .x8, .x9, .x18, .x28, .x29] (writeHash s3 rAns) s4 :=
        SymState.regsPreserved sgPresPrfPost _ _
      have hmem4_out : MemEqOutside [(0x0050, 0x0060), (0x1008, 0x1018)] (writeHash s3 rAns) s4 := by
        apply SymState.memEqOutside _ _
        intro kv hkv a ha
        have h1 := ha (0x0050, 0x0060) (by simp)
        have h2 := ha (0x1008, 0x1018) (by simp)
        simp only [sgSymPrfPost.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
        rcases hkv with rfl | rfl | rfl | rfl <;>
          (simp only [Addr.eval, E.eval, hsH_x6]; intro heq; rw [heq] at h1 h2; revert h1 h2; decide)
      have hmem_s2_s4 : MemEqOutside [(0x0050, 0x0060), (0x1000, 0x1040), (0x1200, 0x1220)] s2 s4 := fun a ha => by
        have h0 := ha (0x0050, 0x0060) (by simp)
        have h1 := ha (0x1000, 0x1040) (by simp)
        have h2 := ha (0x1200, 0x1220) (by simp)
        rw [hmem4_out a (fun r' hr' => by simp at hr'; rcases hr' with rfl | rfl <;> omega),
            writeHash_getMem_ne s3 rAns a
              (by rw [hs3_x12]; intro h; rw [h] at h2; simp [ADDR_HOUT] at h2)
              (by rw [hs3_x12]; intro h; rw [h] at h2; simp [ADDR_HOUT] at h2)
              (by rw [hs3_x12]; intro h; rw [h] at h2; simp [ADDR_HOUT] at h2)
              (by rw [hs3_x12]; intro h; rw [h] at h2; simp [ADDR_HOUT] at h2),
            hmem3_out a (fun r' hr' => by simp at hr'; subst hr'; omega)]
      have htail4 : HbufHMsgTail r msg s4 := by
        have hkeep_hbuf : ∀ (a : Word), 0x1018 ≤ a.toNat → a.toNat < 0x1040 → s4.getMem a = s3.getMem a := fun a ha1 ha2 => by
          rw [hmem4_out a (fun r' hr' => by simp at hr'; rcases hr' with rfl | rfl <;> omega),
              writeHash_getMem_ne s3 rAns a
                (by rw [hs3_x12]; intro h; rw [h] at ha2; simp [ADDR_HOUT] at ha2)
                (by rw [hs3_x12]; intro h; rw [h] at ha2; simp [ADDR_HOUT] at ha2)
                (by rw [hs3_x12]; intro h; rw [h] at ha2; simp [ADDR_HOUT] at ha2)
                (by rw [hs3_x12]; intro h; rw [h] at ha2; simp [ADDR_HOUT] at ha2)]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp only [s4, SymState.toState_getMem, sgSymPrfPost.res, memEval, Addr.eval, E.eval,
            hsH_x6, ADDR_HBUF, show (0x1000#64 : Word) + 8#64 = 0x1008#64 by decide,
            show (0x1000#64 : Word) + 16#64 = 0x1010#64 by decide, BitVec.reduceEq, ↓reduceIte,
            show (0x1200#64 : Word) = ADDR_HOUT from rfl, hwOut.1, hr_lo0]
        · simp only [s4, SymState.toState_getMem, sgSymPrfPost.res, memEval, Addr.eval, E.eval,
            hsH_x6, ADDR_HBUF, show (0x1000#64 : Word) + 16#64 = 0x1010#64 by decide,
            ↓reduceIte,
            show (0x1208#64 : Word) = ADDR_HOUT + 8#64 by decide, hwOut.2.1, hr_lo1]
        · rw [hkeep_hbuf _ (by decide) (by decide)]
          simp only [s3, SymState.toState_getMem, sgSymPrfPre.res, memEval, Addr.eval, E.eval,
            ADDR_HBUF, hlow_s0_s2 48#64 (by decide)]
          simpa [LAYOUT_MSG] using hs0_msg 0 (by decide)
        · rw [hkeep_hbuf _ (by decide) (by decide)]
          simp only [s3, SymState.toState_getMem, sgSymPrfPre.res, memEval, Addr.eval, E.eval,
            ADDR_HBUF, hlow_s0_s2 56#64 (by decide)]
          simpa [LAYOUT_MSG] using hs0_msg 1 (by decide)
        · rw [hkeep_hbuf _ (by decide) (by decide)]
          simp only [s3, SymState.toState_getMem, sgSymPrfPre.res, memEval, Addr.eval, E.eval,
            ADDR_HBUF, hlow_s0_s2 64#64 (by decide)]
          simpa [LAYOUT_MSG] using hs0_msg 2 (by decide)
        · rw [hkeep_hbuf _ (by decide) (by decide)]
          simp only [s3, SymState.toState_getMem, sgSymPrfPre.res, memEval, Addr.eval, E.eval,
            ADDR_HBUF, hlow_s0_s2 72#64 (by decide)]
          simpa [LAYOUT_MSG] using hs0_msg 3 (by decide)
        · rw [hkeep_hbuf _ (by decide) (by decide)]
          simp [s3, sgSymPrfPre.res, memEval, Addr.eval, E.eval, ADDR_HBUF]
      have hsig4 : SigPrefixInv skSeed r 0 [] s4 := by
        refine ⟨by decide,
          by rw [hmem_s2_s4 16#64 (fun r' hr' => by simp at hr'; rcases hr' with rfl | rfl | rfl <;> left <;> decide),
                 hlow_s0_s2 16#64 (by decide)]; exact hs0_skSeed.1,
          by rw [hmem_s2_s4 24#64 (fun r' hr' => by simp at hr'; rcases hr' with rfl | rfl | rfl <;> left <;> decide),
                 hlow_s0_s2 24#64 (by decide)]; exact hs0_skSeed.2,
          by simp only [s4, SymState.toState_getMem, sgSymPrfPost.res, memEval, Addr.eval, E.eval,
               hsH_x6, LAYOUT_SIG, ADDR_HBUF, show (0x1000#64 : Word) + 8#64 = 0x1008#64 by decide,
               show (0x1000#64 : Word) + 16#64 = 0x1010#64 by decide, BitVec.reduceEq, ↓reduceIte,
               show (0x1200#64 : Word) = ADDR_HOUT from rfl, hwOut.1, hr_lo0],
          by simp only [s4, SymState.toState_getMem, sgSymPrfPost.res, memEval, Addr.eval, E.eval,
               hsH_x6, LAYOUT_SIG, ADDR_HBUF, show BitVec.ofNat 64 (80 + 8) = 88#64 by decide,
               show (0x1000#64 : Word) + 8#64 = 0x1008#64 by decide,
               show (0x1000#64 : Word) + 16#64 = 0x1010#64 by decide, BitVec.reduceEq, ↓reduceIte,
               show (0x1208#64 : Word) = ADDR_HOUT + 8#64 by decide, hwOut.2.1, hr_lo1],
          fun idx _ hhi => by
            unfold MachineState.getByte
            have hdw : (alignToDword (BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + idx / 8))).toNat =
                (LAYOUT_SIG + OFF_HI + idx / 8) / 8 * 8 := by
              rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by unfold TOTAL_NODES at hhi; unfold LAYOUT_SIG OFF_HI; omega)]
              omega
            rw [hmem_s2_s4 _ (fun r' hr' => by
                  simp at hr'; rw [hdw]; unfold TOTAL_NODES at hhi; unfold LAYOUT_SIG OFF_HI
                  rcases hr' with rfl | rfl | rfl <;> omega),
                hlow_s0_s2 _ (by rw [hdw]; unfold TOTAL_NODES at hhi; unfold LAYOUT_SIG OFF_HI; omega),
                hs0_zero _ (by rw [hdw]; unfold TOTAL_NODES at hhi; unfold LAYOUT_SIG OFF_HI; omega)]
            simp [extractByte],
          rfl, fun _ h => nomatch h⟩
      -- 5. signHMsg_loop
      have hHMsg := signHMsg_loop specs.hCheckHMsg r msg M_FTS 0 s4
        (by unfold M_FTS FTS_CTR_BITS; decide) (Nat.zero_add _) hpc4
        (by simp [s4, sgSymPrfPost.res, RegFile.get, E.eval])
        (by simp [s4, sgSymPrfPost.res, RegFile.get, E.eval, M_FTS, FTS_CTR_BITS])
        (by simp [s4, sgSymPrfPost.res, RegFile.get, E.eval, ADDR_HBUF])
        htail4
      have hRunHMsg := SimRun.steps_then hstPrfPost hHMsg
      refine (SimRun.bind hRunHMsg
        (m₂ := 16_000_000_000)
        (P₂ := fun _ _ _ (t : MachineState) (res : Option (Bytes S_BYTES)) (c : ExecCost) =>
          fetch signImage t = some (.base .ECALL) ∧
          t.getReg .x5 = 1#64 ∧
          c.steps ≤ 16_000_000_000 ∧
          c.cycles ≤ 45_000_000_000 ∧
          match res with
          | none => t.getReg .x10 = 1#64
          | some sig =>
              t.getReg .x10 = 0#64 ∧
              readBuffer t LAYOUT_SIG 2981 = CompactWire.pack sig)
        (fun s5 found c2 ⟨_, ⟨_, _, hmatch⟩, _, _⟩ _ => by
          cases found with
          | none =>
            dsimp only at hmatch ⊢
            refine (signFail_simRun s5 hmatch).conseq (by omega) ?_
            rintro t res c ⟨rfl, hfe, hx5, hx10, rfl⟩ _
            exact ⟨hfe, hx5, by dsimp; omega, by dsimp; omega, hx10⟩
          | some pair =>
            rcases pair with ⟨ctrFts, gd⟩
            rcases hmatch with ⟨ans, hdec, hctrFts_lt, hpc5, hs5_x8, hdig5, hregs5, hmem5⟩
            have hs5_sp : s5.getReg .x2 = SP_INIT := by
              rw [hregs5 .x2 (by decide), hregs4 .x2 (by decide), writeHash_getReg, hregs3 .x2 (by decide), hs2_sp]
            -- 6. [51..53] sgBlkHMsgOk0 + [54] jal bgs_extract_ranks + hExtractRanks + [55..63] sgBlkHMsgOk1
            have hstOk0 : Steps signImage s5 3 3 _ :=
              symRun_reloc sgSymHMsgOk0 sgIndepHMsgOk0 hsubOk0 s5 hpc5 trivial
            set s6 := sgSymHMsgOk0.res.st.toState s5
              (sgSymHMsgOk0.res.pc.eval s5 + (SG_PC_sign_hmsg_ok - 0x1000#64))
            have hpc6 : s6.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 54) := by
              simp only [s6, SymState.toState_pc, sgSymHMsgOk0.res, E.eval]
              exact bv_reloc_pc0 SG_PC_sign_hmsg_ok 0xc#64
            have hregs6 : RegsPreserved [.x5] s5 s6 := SymState.regsPreserved sgPresHMsgOk0 s5 _
            have hmem6_ne : ∀ a : Word, a ≠ ADDR_CTRS → s6.getMem a = s5.getMem a := fun a hne => by
              simp only [s6, SymState.toState_getMem, sgSymHMsgOk0.res, memEval, Addr.eval, E.eval,
                show (0x1350#64 : Word) = ADDR_CTRS from rfl, hne, ↓reduceIte]
            have hmem6_ctr : s6.getMem ADDR_CTRS = BitVec.ofNat 64 ctrFts := by
              simp only [s6, SymState.toState_getMem, sgSymHMsgOk0.res, memEval, Addr.eval, E.eval,
                show (0x1350#64 : Word) = ADDR_CTRS from rfl, ↓reduceIte, hs5_x8]
            have hfJalEr : fetch signImage s6 = some (.base (.JAL .x1 0x600#21)) := by
              rw [top_fetch_eq 54 _ hjal_er s6 hpc6, decode_jal_ext_ranks]
            have hstJalEr := Steps.of_jal_ra hfJalEr
            set s6a := (s6.setReg .x1 (s6.pc + 4#64)).setPC (s6.pc + signExtend21 0x600#21)
            have hpc6a : s6a.pc = SG_PC_bgs_extract_ranks := by
              change s6.pc + signExtend21 0x600#21 = _; rw [hpc6]; decide
            have hs6a_ra : s6a.getReg .x1 = 0x1000#64 + BitVec.ofNat 64 (4 * 55) := by
              dsimp only [s6a]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hpc6]; decide
            have hs6a_mem : ∀ a, s6a.getMem a = s6.getMem a := fun a => by
              dsimp only [s6a]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg]
            obtain ⟨kEr, cEr, s7, hkEr, hcEr, hstEr, hs7_pc, hranks7, hregsEr, hmemEr⟩ :=
              specs.hExtractRanks ans s6a hpc6a
                (by rw [hs6a_mem, hmem6_ne _ (by decide)]; exact hdig5 2 (by decide))
                (by rw [hs6a_mem, hmem6_ne _ (by decide)]; exact hdig5 3 (by decide))
            have hpc7 : s7.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 55) := by rw [hs7_pc, hs6a_ra]; decide
            have hstOk1 : Steps signImage s7 9 9 _ :=
              symRun_reloc sgSymHMsgOk1 sgIndepHMsgOk1 hsubOk1 s7 hpc7 trivial
            set s8 := sgSymHMsgOk1.res.st.toState s7
              (sgSymHMsgOk1.res.pc.eval s7 + (0x1000#64 + BitVec.ofNat 64 (4 * 55) - 0x1000#64))
            have hpc8 : s8.pc = SG_PC_sign_bgs_layer := by
              simp only [s8, SymState.toState_pc, sgSymHMsgOk1.res, E.eval]; decide
            have hregs8 : RegsPreserved [.x4, .x5, .x6, .x8, .x18, .x20, .x21, .x27] s7 s8 :=
              SymState.regsPreserved sgPresHMsgOk1 s7 _
            have hmem8 : ∀ a, s8.getMem a = s7.getMem a := SymState.memEq_of_nil sgMemNilHMsgOk1 s7 _
            have hStepOk : Steps signImage s5 (3 + 1 + kEr + 9) (3 + 1 + cEr + 9) s8 :=
              Steps.of_eq (((hstOk0.trans hstJalEr).trans hstEr).trans hstOk1) (by omega) (by omega)
            have hmem_s4_s8 : MemEqOutside [(0x1000, 0x1008), (0x1240, 0x1260), (0x1330, 0x1340), (0x1350, 0x1358)] s4 s8 := fun a ha => by
              rw [hmem8 a, hmemEr a (fun r' hr' => by simp at hr'; subst hr'; exact ha (0x1330, 0x1340) (by simp)),
                  hs6a_mem a,
                  hmem6_ne a (by have h := ha (0x1350, 0x1358) (by simp); intro heq; rw [heq] at h; simp [ADDR_CTRS] at h),
                  hmem5 a (fun r' hr' => by
                    simp [hmsgLoopMem] at hr'; rcases hr' with rfl | rfl
                    · exact ha (0x1000, 0x1008) (by simp)
                    · exact ha (0x1240, 0x1260) (by simp))]
            have hmem_s2_s8 : MemEqOutside [(0x0050, 0x0060), (0x1000, 0x1040), (0x1200, 0x1220),
                (0x1240, 0x1260), (0x1330, 0x1340), (0x1350, 0x1358)] s2 s8 := fun a ha => by
              rw [hmem_s4_s8 a (fun r' hr' => by
                    simp at hr'; rcases hr' with rfl | rfl | rfl | rfl
                    · have h := ha (0x1000, 0x1040) (by simp); omega
                    · exact ha (0x1240, 0x1260) (by simp)
                    · exact ha (0x1330, 0x1340) (by simp)
                    · exact ha (0x1350, 0x1358) (by simp)),
                  hmem_s2_s4 a (fun r' hr' => by
                    simp at hr'; rcases hr' with rfl | rfl | rfl
                    · exact ha (0x0050, 0x0060) (by simp)
                    · exact ha (0x1000, 0x1040) (by simp)
                    · exact ha (0x1200, 0x1220) (by simp))]
            have hs8_sp : s8.getReg .x2 = SP_INIT := by
              rw [hregs8 .x2 (by decide), hregsEr .x2 (by decide)]
              dsimp only [s6a]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
                hregs6 .x2 (by decide), hs5_sp]
            have hgd_pos : gd.pos = extractPos ans := by
              unfold decodeHMsg at hdec; split_ifs at hdec; injection hdec with h; rw [← h]
            have hs7_dig0 : s7.getMem ADDR_DIG = ans.extractLsb' 0 64 := by
              rw [hmemEr _ (fun r' hr' => by simp at hr'; subst hr'; left; decide),
                  hs6a_mem, hmem6_ne _ (by decide)]; simpa using hdig5 0 (by decide)
            have hs7_dig8 : s7.getMem (ADDR_DIG + 8#64) = hMsgW1 ans := by
              rw [hmemEr _ (fun r' hr' => by simp at hr'; subst hr'; left; decide),
                  hs6a_mem, hmem6_ne _ (by decide)]; exact hdig5 1 (by decide)
            have hs8_tp : s8.getReg .x4 = BitVec.ofNat 64 gd.pos.toNat := by
              simp only [s8, SymState.toState_getReg, sgSymHMsgOk1.res, RegFile.get, E.eval, BinOp.eval,
                hsh27, show (0x1240#64 : Word) = ADDR_DIG from rfl, hs7_dig0, hgd_pos]
              exact hmsg_pos_extract ans
            have hs8_s11 : s8.getReg .x27 = hMsgW1 ans := by
              simp only [s8, SymState.toState_getReg, sgSymHMsgOk1.res, RegFile.get, E.eval,
                show (0x1248#64 : Word) = ADDR_DIG + 8#64 by decide, hs7_dig8]
            have hccap8 : CCapTableAt s8 := fun j hj => by
              unfold MachineState.getByte
              have hdw : (alignToDword (ADDR_CCAP + BitVec.ofNat 64 j)).toNat = 0x1320 := by
                rw [alignToDword_toNat, show ADDR_CCAP = BitVec.ofNat 64 0x1320 by rfl, bv_ofNat_add,
                    bv_ofNat_toNat_of_lt (by omega)]; omega
              rw [hmem_s2_s8 _ (fun r' hr' => by simp at hr'; rw [hdw]; rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl <;> omega),
                  hmemDp _ (fun r' hr' => by simp at hr'; subst hr'; rw [hdw]; left; omega),
                  hs1a_mem]
              exact hccap1 j hj
            have hdp8 : specs.BgsDpAt s8 :=
              specs.hDp_frame s2 s8 (fun a _ h1 h2 => hmem_s2_s8 a (fun r' hr' => by
                simp at hr'; rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl <;> omega)) hdp2
            have hranks8 : RanksTableAt ans s8 := fun idx => by
              unfold MachineState.getHalfword; rw [hmem8]; exact hranks7 idx
            have hht8 : HtParamsTableAt s8 :=
              htParams_of_aligned
                (ranges := [(0x0050, 0x0060), (0x1000, 0x1040), (0x1200, 0x1220),
                  (0x1240, 0x1260), (0x1330, 0x1340), (0x1350, 0x1358), (0x1400, 0x1500)])
                hht1
                (fun a _ _ ha => by
                  rw [hmem_s2_s8 a (fun r' hr' => by
                        simp at hr'; rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl
                        · exact ha (0x0050, 0x0060) (by simp)
                        · exact ha (0x1000, 0x1040) (by simp)
                        · exact ha (0x1200, 0x1220) (by simp)
                        · exact ha (0x1240, 0x1260) (by simp)
                        · exact ha (0x1330, 0x1340) (by simp)
                        · exact ha (0x1350, 0x1358) (by simp)),
                      hmemDp a (fun r' hr' => by simp at hr'; subst hr'; exact ha (0x1400, 0x1500) (by simp)),
                      hs1a_mem a])
                (fun r' hr' => by simp at hr'; rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> right <;> omega)
            have hsig8 : SigPrefixInv skSeed r 0 [] s8 :=
              hsig4.of_lowMemEq (LowMemEq.of_memEqOutside hmem_s4_s8
                (fun r' hr' => by simp at hr'; rcases hr' with rfl | rfl | rfl | rfl <;> decide))
            have hctr8 : CtrTableInv ctrFts 0 [] s8 :=
              ⟨by rw [hmem8, hmemEr _ (fun r' hr' => by simp at hr'; subst hr'; right; decide),
                      hs6a_mem, hmem6_ctr],
               rfl, fun _ hj => nomatch hj⟩
            -- 7. bgsSignFtsM = signBgsLayer_loop (rem=8) >>= signULevel_loop (rem=6)
            have hLayers := signBgsLayer_loop specs.BgsDpAt specs.hDp_frame specs.hUnrank
              specs.ownerSteps specs.ownerCycles specs.hBuildOwner skSeed r ans gd hdec
              BGS_R none [] s8 (by unfold BGS_R; decide) le_rfl (by simp) hpc8 hs8_sp hs8_tp
              (by simp [s8, sgSymHMsgOk1.res, RegFile.get, E.eval, BGS_R])
              (by simp [s8, sgSymHMsgOk1.res, RegFile.get, E.eval, bgsNextPtr, BGS_R])
              (by simp [s8, sgSymHMsgOk1.res, RegFile.get, E.eval, bgsLayerSigBase, BGS_R, BGS_L])
              (by simp [s8, sgSymHMsgOk1.res, RegFile.get, E.eval, bgsCurPtr, BGS_R, ADDR_RCUR])
              hs8_s11 hccap8 hdp8 hranks8 (fun _ h => nomatch h)
              (by simpa [bgsLayerSigBase, BGS_R, BGS_L] using hsig8)
            have hRunLayers := SimRun.steps_then hStepOk hLayers
            dsimp only
            unfold bgsSignFtsM
            rw [bind_assoc]
            refine (SimRun.bind hRunLayers
              (m₂ := 15_000_000_000)
              (P₂ := fun _ _ _ (t : MachineState) (res : Option (Bytes S_BYTES)) (c : ExecCost) =>
                fetch signImage t = some (.base .ECALL) ∧
                t.getReg .x5 = 1#64 ∧
                c.steps ≤ 15_000_000_000 ∧
                c.cycles ≤ 40_000_000_000 ∧
                match res with
                | none => t.getReg .x10 = 1#64
                | some sig =>
                    t.getReg .x10 = 0#64 ∧
                    readBuffer t LAYOUT_SIG 2981 = CompactWire.pack sig)
              (fun s9 layRes c3 ⟨_, ⟨hs9_pc, hs9_18, hs9_22, hlayLen, hlayBuf, hlaySig, hregsLay, hmaLay, _, _⟩, _, _⟩ _ => by
                rcases layRes with ⟨layer0Roots, layerSigNodes⟩
                dsimp only
                -- 8. [109..111] sgBlkUInit (3 steps) + signULevel_loop (rem=6)
                have hstUInit : Steps signImage s9 3 3 _ :=
                  symRun_reloc sgSymUInit sgIndepUInit hsubUInit s9 hs9_pc trivial
                set s10 := sgSymUInit.res.st.toState s9
                  (sgSymUInit.res.pc.eval s9 + (0x1000#64 + BitVec.ofNat 64 (4 * 109) - 0x1000#64))
                have hpc10 : s10.pc = SG_PC_sign_u_level := by
                  simp only [s10, SymState.toState_pc, sgSymUInit.res, E.eval]; decide
                have hregsUInit : RegsPreserved [.x8, .x9, .x19] s9 s10 := SymState.regsPreserved sgPresUInit s9 _
                have hmemUInit : ∀ a, s10.getMem a = s9.getMem a := SymState.memEq_of_nil sgMemNilUInit s9 _
                have hULvl := signULevel_loop skSeed r gd.pos.toNat gd.pos.isLt
                  BGS_U 0 gd.uIdx.val layer0Roots [] layerSigNodes s10
                  (by unfold BGS_U; decide) (by unfold BGS_U; decide)
                  (by simpa [BGS_U, BGS_T] using hlayLen)
                  (by simpa [BGS_U, BGS_O] using gd.uIdx.isLt)
                  rfl (by simpa using hlaySig.hlen) hpc10
                  (by rw [hregsUInit .x4 (by decide), hregsLay .x4 (by decide), hs8_tp])
                  (by simp [s10, sgSymUInit.res, RegFile.get, E.eval])
                  (by simp [s10, sgSymUInit.res, RegFile.get, E.eval, BGS_U])
                  (by rw [hregsUInit .x18 (by decide), hs9_18])
                  (by simp [s10, sgSymUInit.res, RegFile.get, E.eval, hs9_22])
                  ⟨hlayBuf.1, fun i hi => by rw [hmemUInit, hmemUInit, hmemUInit]; exact hlayBuf.2 i hi⟩
                  (by simpa using hlaySig.of_lowMemEq (fun a _ => hmemUInit a))
                have hRunULvl := SimRun.steps_then hstUInit hULvl
                rw [bind_assoc]
                refine (SimRun.bind hRunULvl
                  (m₂ := 14_990_000_000)
                  (P₂ := fun _ _ _ (t : MachineState) (res : Option (Bytes S_BYTES)) (c : ExecCost) =>
                    fetch signImage t = some (.base .ECALL) ∧
                    t.getReg .x5 = 1#64 ∧
                    c.steps ≤ 14_990_000_000 ∧
                    c.cycles ≤ 39_990_000_000 ∧
                    match res with
                    | none => t.getReg .x10 = 1#64
                    | some sig =>
                        t.getReg .x10 = 0#64 ∧
                        readBuffer t LAYOUT_SIG 2981 = CompactWire.pack sig)
                  (fun s11 uRes c4 ⟨_, ⟨hs11_pc, hs11_f0, hs11_f1, hs11_f2, huSig, _, _, hregsU, hmaU, _, _⟩, _, _⟩ _ => by
                    rcases uRes with ⟨forestRoot, uAuth⟩
                    dsimp only
                    rw [pure_bind]
                    dsimp only
                    -- 9. [171..174] sgBlkHtInit (4 steps) + signHt_loop (rem=4)
                    have hs11_x18 : s11.getReg .x18 = ADDR_RNEXT := by
                      rw [hregsU .x18 (by decide), hregsUInit .x18 (by decide), hs9_18]
                    have hoblHtInit : sgSymHtInit.res.obligs s11 := by
                      simp only [Result.obligs, sgSymHtInit.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
                        hs11_x18, BitVec.add_zero]
                      decide
                    have hstHtInit : Steps signImage s11 4 4 _ :=
                      symRun_reloc sgSymHtInit sgIndepHtInit hsubHtInit s11 hs11_pc hoblHtInit
                    set s12 := sgSymHtInit.res.st.toState s11
                      (sgSymHtInit.res.pc.eval s11 + (0x1000#64 + BitVec.ofNat 64 (4 * 171) - 0x1000#64))
                    have hpc12 : s12.pc = SG_PC_sign_ht_loop := by
                      simp only [s12, SymState.toState_pc, sgSymHtInit.res, E.eval]; decide
                    have hregsHtInit : RegsPreserved [.x3, .x23, .x24, .x25] s11 s12 :=
                      SymState.regsPreserved sgPresHtInit s11 _
                    have hmemHtInit : ∀ a, s12.getMem a = s11.getMem a := SymState.memEq_of_nil sgMemNilHtInit s11 _
                    have hht12 : HtParamsTableAt s12 := by
                      have hht9 : HtParamsTableAt s9 := htParams_of_aligned hht8 hmaLay (fun r' hr' => by
                        simp only [bgsLayerMem, bgsBuildOwnerMem, MEMORY_BYTES, List.mem_cons, List.not_mem_nil, or_false] at hr'
                        rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega)
                      exact htParams_of_aligned hht9
                        (fun a hal hlt hr => (hmemHtInit a).trans ((hmaU a hal hlt hr).trans (hmemUInit a)))
                        (fun r' hr' => by
                          simp only [uPairMem, List.mem_cons, List.not_mem_nil, or_false] at hr'
                          rcases hr' with rfl | rfl | rfl | rfl <;> omega)
                    have hctr12 : CtrTableInv ctrFts 0 [] s12 := by
                      have hctr9 : CtrTableInv ctrFts 0 [] s9 := ctrTable_of_aligned (by decide) hctr8 hmaLay (fun r' hr' => by
                        simp only [bgsLayerMem, bgsBuildOwnerMem, MEMORY_BYTES, List.mem_cons, List.not_mem_nil, or_false] at hr'
                        rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega)
                      exact ctrTable_of_aligned (by decide) hctr9
                        (fun a hal hlt hr => (hmemHtInit a).trans ((hmaU a hal hlt hr).trans (hmemUInit a)))
                        (fun r' hr' => by
                          simp only [uPairMem, List.mem_cons, List.not_mem_nil, or_false] at hr'
                          rcases hr' with rfl | rfl | rfl | rfl <;> omega)
                    have hHt := signHt_loop specs.hDecodeWots specs.htTreeSteps specs.htTreeCycles specs.hBuildTree
                      skSeed r ctrFts D_LAYERS gd.pos.toNat forestRoot (layerSigNodes ++ uAuth) [] s12
                      (by unfold D_LAYERS; decide) le_rfl gd.pos.isLt hpc12
                      (by rw [hregsHtInit .x2 (by decide), hregsU .x2 (by decide), hregsUInit .x2 (by decide),
                              hregsLay .x2 (by decide), hs8_sp])
                      (by simp [s12, sgSymHtInit.res, RegFile.get, E.eval])
                      (by rw [hregsHtInit .x4 (by decide), hregsU .x4 (by decide), hregsUInit .x4 (by decide),
                              hregsLay .x4 (by decide), hs8_tp])
                      (by simp [s12, sgSymHtInit.res, RegFile.get, E.eval, hs11_x18, hs11_f0])
                      (by simp [s12, sgSymHtInit.res, RegFile.get, E.eval, BinOp.eval, hs11_x18, hs11_f1])
                      (by simp [s12, sgSymHtInit.res, RegFile.get, E.eval, BinOp.eval, hs11_x18, hs11_f2])
                      hht12
                      (by simpa [htSigBase, FTS_NODES] using huSig.of_lowMemEq (fun a _ => hmemHtInit a))
                      (by simpa using hctr12)
                    have hRunHt := SimRun.steps_then hstHtInit hHt
                    refine (SimRun.bind hRunHt
                      (m₂ := 120)
                      (P₂ := fun _ _ _ (t : MachineState) (res : Option (Bytes S_BYTES)) (c : ExecCost) =>
                        fetch signImage t = some (.base .ECALL) ∧
                        t.getReg .x5 = 1#64 ∧
                        c.steps ≤ 120 ∧
                        c.cycles ≤ 120 ∧
                        match res with
                        | none => t.getReg .x10 = 1#64
                        | some sig =>
                            t.getReg .x10 = 0#64 ∧
                            readBuffer t LAYOUT_SIG 2981 = CompactWire.pack sig)
                      (fun s13 htRes c5 ⟨_, ⟨_, _, hmatchHt⟩, _, _⟩ _ => by
                        cases htRes with
                        | none =>
                          dsimp only
                          rcases hmatchHt with ⟨hfe, hx5, hx10⟩
                          refine (SimRun.of_steps_val (none : Option (Bytes S_BYTES)) (Steps.refl s13)).conseq (by omega) ?_
                          rintro t res c ⟨rfl, rfl, rfl⟩ _
                          exact ⟨hfe, hx5, by dsimp; omega, by dsimp; omega, hx10⟩
                        | some pairHt =>
                          rcases pairHt with ⟨allNodes, ctrsHt⟩
                          dsimp only
                          rcases hmatchHt with ⟨hpc13, _, hsig13, hclen, hctrF, hctrHt⟩
                          -- 10. [241] jal pack_ctrs + packCtrs_spec (100) + [242..243] sgBlkOk (2)
                          have hfJalPc : fetch signImage s13 = some (.base (.JAL .x1 0xc90#21)) := by
                            rw [top_fetch_eq 241 _ hjal_pc s13 hpc13, decode_jal_pack_ctrs]
                          have hstJalPc := Steps.of_jal_ra hfJalPc
                          set s13a := (s13.setReg .x1 (s13.pc + 4#64)).setPC (s13.pc + signExtend21 0xc90#21)
                          have hpc13a : s13a.pc = 0x2054 := by
                            change s13.pc + signExtend21 0xc90#21 = _; rw [hpc13]; decide
                          have hs13a_ra : s13a.getReg .x1 = 0x1000#64 + BitVec.ofNat 64 (4 * 242) := by
                            dsimp only [s13a]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hpc13]; decide
                          have hs13a_mem : ∀ a, s13a.getMem a = s13.getMem a := fun a => by
                            dsimp only [s13a]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg]
                          have hc0 := hctrHt 0 (by unfold D_LAYERS; decide)
                          have hc1 := hctrHt 1 (by unfold D_LAYERS; decide)
                          have hc2 := hctrHt 2 (by unfold D_LAYERS; decide)
                          have hc3 := hctrHt 3 (by unfold D_LAYERS; decide)
                          obtain ⟨s14, hstPc, hs14_pc, hbytesPc, houtPc⟩ :=
                            packCtr ctrFts
                              (ctrsHt[0]'(by unfold D_LAYERS at hclen; omega)).toNat
                              (ctrsHt[1]'(by unfold D_LAYERS at hclen; omega)).toNat
                              (ctrsHt[2]'(by unfold D_LAYERS at hclen; omega)).toNat
                              (ctrsHt[3]'(by unfold D_LAYERS at hclen; omega)).toNat
                              (by unfold M_FTS FTS_CTR_BITS at hctrFts_lt; exact hctrFts_lt)
                              (by simpa [htMaxCtr, htCtrBits] using hc0.1)
                              (by simpa [htMaxCtr, htCtrBits] using hc1.1)
                              (by simpa [htMaxCtr, htCtrBits] using hc2.1)
                              (by simpa [htMaxCtr, htCtrBits] using hc3.1)
                              s13a hpc13a
                              (by rw [hs13a_mem]; exact hctrF)
                              (by rw [hs13a_mem]; exact hc0.2)
                              (by rw [hs13a_mem]; exact hc1.2)
                              (by rw [hs13a_mem]; exact hc2.2)
                              (by rw [hs13a_mem]; exact hc3.2)
                          have hpc14 : s14.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 242) := by rw [hs14_pc]; decide
                          have hstOk : Steps signImage s14 2 2 _ :=
                            symRun_reloc sgSymOk sgIndepOk hsubOk s14 hpc14 trivial
                          set s15 := sgSymOk.res.st.toState s14
                            (sgSymOk.res.pc.eval s14 + (0x1000#64 + BitVec.ofNat 64 (4 * 242) - 0x1000#64))
                          have hpc15 : s15.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 244) := by
                            simp only [s15, SymState.toState_pc, sgSymOk.res, E.eval]
                            exact bv_reloc_pc 0x1000#64 (BitVec.ofNat 64 (4 * 242)) 8#64
                          have hmem15 : ∀ a, s15.getMem a = s14.getMem a := SymState.memEq_of_nil sgMemNilOk s14 _
                          have hbyte15 : ∀ a, s15.getByte a = s14.getByte a := fun a => by
                            unfold MachineState.getByte; rw [hmem15]
                          have hStepFin : Steps signImage s13 74 98 s15 :=
                            Steps.of_eq ((hstJalPc.trans hstPc).trans hstOk) rfl rfl
                          set p : ParsedSig := {
                            r := r
                            nodes := fun k => allNodes.getD k.val 0
                            ctrFts := BitVec.ofNat 26 ctrFts
                            ctrsHt := fun l => ctrsHt.getD l.val 0
                          }
                          have hp_enc : Scheme.Encodable p := by
                            intro j
                            have hjlt : j.val < D_LAYERS := j.isLt
                            have hget : p.ctrsHt j = ctrsHt[j.val]'(by omega) := by
                              dsimp only [p]; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
                            rw [hget]; exact (hctrHt j.val hjlt).1
                          have hkeep_lt_ctr : ∀ addr : Nat, addr % 8 = 0 → addr + 8 ≤ LAYOUT_SIG + OFF_CTR →
                              s15.getMem (BitVec.ofNat 64 addr) = s13.getMem (BitVec.ofNat 64 addr) := fun addr hal hle => by
                            rw [hmem15]
                            have hlt64 : addr + 8 < 2 ^ 64 := by unfold LAYOUT_SIG OFF_CTR at hle; omega
                            have h14 := getMem_eq_of_getByte_eq (s := s13a) (t := s14) (a := BitVec.ofNat 64 addr)
                              (by rw [bv_ofNat_toNat_of_lt (by omega)]; exact hal)
                              (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
                              (fun j hj => houtPc _ (by rw [bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]; omega))
                            rw [h14, hs13a_mem]
                          have hrb : readBuffer (SignPadding.clearPad s15) LAYOUT_SIG 2981 = CompactWire.pack (encodeSig p) := by
                            apply CompactSigMem.readShort (SignPadding.clearPad s15) p _ _
                            · exact CompactWire.pack_prefix _
                            · exact CompactWire.pack_tail_encoded p hp_enc
                            · exact SignPadding.pad_cleared s15
                            · exact (SignPadding.clear_low s15 _ (by decide)).trans ((hkeep_lt_ctr LAYOUT_SIG (by decide) (by decide)).trans hsig13.hr0)
                            · exact (SignPadding.clear_low s15 _ (by decide)).trans ((hkeep_lt_ctr (LAYOUT_SIG + 8) (by decide) (by decide)).trans hsig13.hr1)
                            · intro k
                              refine SignPadding.clear_node s15 k _ ?_
                              have hklt : k.val < allNodes.length := by rw [hsig13.hlen]; exact k.isLt
                              have hget : p.nodes k = allNodes[k.val]'hklt := by
                                dsimp only [p]; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hklt]; rfl
                              rw [hget]
                              have hnd := hsig13.hnodes k.val hklt
                              refine ⟨(hkeep_lt_ctr (LAYOUT_SIG + OFF_NODES + 16 * k.val)
                                        (by unfold LAYOUT_SIG OFF_NODES; omega)
                                        (by have hk := k.isLt; unfold TOTAL_NODES at hk; unfold LAYOUT_SIG OFF_NODES OFF_CTR; omega)).trans hnd.1,
                                      (hkeep_lt_ctr (LAYOUT_SIG + OFF_NODES + 16 * k.val + 8)
                                        (by unfold LAYOUT_SIG OFF_NODES; omega)
                                        (by have hk := k.isLt; unfold TOTAL_NODES at hk; unfold LAYOUT_SIG OFF_NODES OFF_CTR; omega)).trans hnd.2.1,
                                      ?_⟩
                              rw [hbyte15, houtPc _ (by
                                    have hk := k.isLt; unfold TOTAL_NODES at hk
                                    rw [bv_ofNat_toNat_of_lt (by unfold LAYOUT_SIG OFF_HI; omega)]
                                    unfold LAYOUT_SIG OFF_HI OFF_CTR; omega)]
                              unfold MachineState.getByte; rw [hs13a_mem]; exact hnd.2.2
                            · intro j hj
                              rw [SignPadding.clear_ctr s15 j (by omega), hbyte15, hbytesPc j hj]
                              have hgetD : ∀ (i : Nat) (hi : i < D_LAYERS),
                                  (p.ctrsHt ⟨i, hi⟩).toNat = (ctrsHt[i]'(by omega)).toNat := fun i hi => by
                                dsimp only [p]; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
                              have hfts_toNat : p.ctrFts.toNat = ctrFts := by
                                dsimp only [p]
                                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold M_FTS FTS_CTR_BITS at hctrFts_lt; exact hctrFts_lt)]
                              rw [hfts_toNat, hgetD 0 (by decide), hgetD 1 (by decide), hgetD 2 (by decide), hgetD 3 (by decide)]
                          obtain ⟨s16,finSteps,finHalt,finX5,finX10,finBytes⟩ :=
                            SignPadding.finish s15 (hpc15.trans (by decide)) 2981
                          refine (SimRun.of_steps_val (some (encodeSig p)) (hStepFin.trans finSteps)).conseq (by omega) ?_
                          rintro t res c ⟨rfl, rfl, rfl⟩ _
                          exact ⟨finHalt,
                            finX5.trans (by simp [s15, sgSymOk.res, RegFile.get, E.eval]),
                            by dsimp; omega, by dsimp; omega,
                            finX10.trans (by simp [s15, sgSymOk.res, RegFile.get, E.eval]), finBytes.trans hrb⟩)).conseq (by
                      have := specs.hHtTreeSteps; unfold D_LAYERS; omega) ?_
                    rintro t res c ⟨s13, htRes, c5, c6, ⟨cH, ⟨hstH, hcyH, _⟩, _, rfl⟩, _, ⟨hfe, hx5, hst6, hcy6, hm6⟩, _, rfl⟩ _
                    have := specs.hHtTreeSteps; have := specs.hHtTreeCycles; unfold D_LAYERS at hstH hcyH
                    exact ⟨hfe, hx5, by simp only [ExecCost.add]; omega, by simp only [ExecCost.add]; omega, hm6⟩)).conseq (by
                  unfold BGS_U; omega) ?_
                rintro t res c ⟨s11, uRes, c4, c5, ⟨cU, ⟨_, _, _, _, _, _, _, _, _, hstU, hcyU⟩, _, rfl⟩, _, ⟨hfe, hx5, hst5, hcy5, hm5⟩, _, rfl⟩ _
                unfold BGS_U at hstU hcyU
                unfold ORACLE_QUERY_RISCV_CYCLES at hcyU
                exact ⟨hfe, hx5, by simp only [ExecCost.add]; omega, by simp only [ExecCost.add]; omega, hm5⟩)).conseq (by
              have := specs.hOwnerSteps; unfold BGS_R BGS_T; omega) ?_
            rintro t res c ⟨s9, layRes, c3, c4, ⟨cL, ⟨_, _, _, _, _, _, _, _, hstL, hcyL⟩, _, rfl⟩, _, ⟨hfe, hx5, hst4, hcy4, hm4⟩, _, rfl⟩ _
            have := specs.hOwnerSteps; have := specs.hOwnerCycles; unfold BGS_R BGS_T at hstL hcyL
            exact ⟨hfe, hx5, by simp only [ExecCost.add]; omega, by simp only [ExecCost.add]; omega, hm4⟩)).conseq (by
          unfold M_FTS FTS_CTR_BITS; omega) ?_
      rintro t res c ⟨s5, found, c2, c3, ⟨cM, ⟨hstM, hcyM, _⟩, _, rfl⟩, _, ⟨hfe, hx5, hst3, hcy3, hm3⟩, _, rfl⟩ _
      unfold M_FTS FTS_CTR_BITS at hstM hcyM
      exact ⟨hfe, hx5, by simp only [ExecCost.add]; omega, by simp only [ExecCost.add]; omega, hm3⟩)).conseq (by
    unfold SIGN_MAX_STEPS; omega) ?_
  rintro t res cost ⟨sH, rAns, c1, c2, ⟨cP, ⟨_, rfl⟩, _, rfl⟩, _, ⟨hfe, hx5, hst2, hcy2, hm2⟩, _, rfl⟩ _
  refine ⟨hfe, hx5, ?_, ?_, hm2⟩
  · simp only [ExecCost.add, SIGN_MAX_STEPS] at *; omega
  · simp only [ExecCost.add, SIGN_MAX_CYCLES, blocks_wirePrfMsg, ORACLE_QUERY_RISCV_CYCLES] at *; omega

end ShrincsGolfCandidate.Bgs4.Machine.SignProof
