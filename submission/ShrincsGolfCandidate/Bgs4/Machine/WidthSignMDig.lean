import ShrincsGolfCandidate.Bgs4.Machine.SignProof
import ShrincsGolfCandidate.Bgs4.Machine.WidthImages

/-! HMSG search subroutine, specialized from the organizer-promoted BGS4 implementation
to the width-compact image. Every decoder branch and each oracle request uses the
original instruction sequence at its new public Image value. -/
namespace ShrincsGolfCandidate.Bgs4.Machine.WidthSignMDig
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open Wire Codebook Scheme Rv Images Base TablesAndCtrs SigMem SignProof
set_option maxRecDepth 12000
set_option maxHeartbeats 1800000
set_option linter.unusedSimpArgs false
private theorem mkQuery_congr {b : Nat} {hb : 1 ≤ b} {w₁ w₂ : Nat → Word}
    (h : ∀ j < 8 * b, w₁ j = w₂ j) : mkQuery b hb w₁ = mkQuery b hb w₂ := by
  unfold mkQuery packWords
  congr 3
  apply Finset.sum_congr rfl
  intro i hi
  rw [h i (Finset.mem_range.mp hi)]

private theorem pack_wireHMsg_w0 (ctr : Nat) (hctr : ctr < 2 ^ 32) :
    (BitVec.ofNat 64 ctr <<< 32 ||| 3#64) =
      BitVec.ofNat 64 (TAG_H_MSG + (ctr % 2 ^ 32) * 2 ^ 32) := by
  rw [Nat.mod_eq_of_lt hctr, BitVec.or_comm, show (3#64 : Word) = BitVec.ofNat 64 TAG_H_MSG from rfl]
  exact bv_or_shift_eq_add (by decide) (by decide) (by omega)

private theorem searchLoop_succ {β : Type} (inputs : Nat → Query) (decode : BitVec 256 → Option β)
    (fuel ctr : Nat) :
    searchLoop inputs decode (fuel + 1) ctr =
      (do
        let ans ← hQuery (inputs ctr)
        match decode ans with
        | some v => pure (some (ctr, v))
        | none => searchLoop inputs decode fuel (ctr + 1)) := rfl

private theorem searchLoop_zero {β : Type} (inputs : Nat → Query) (decode : BitVec 256 → Option β)
    (ctr : Nat) :
    searchLoop inputs decode 0 ctr = pure none := rfl

private def hmsgLoopClob : List Reg := [.x1, .x5, .x6, .x7, .x8, .x10, .x11, .x12]

private def hmsgLoopMem : List (Nat × Nat) := [(0x1000, 0x1008), (0x1240, 0x1260)]

private def sgBlkHMsgPre         : List (BitVec 32) := (signTopCode.drop 35).take 8
private theorem sgIndepHMsgPre         : allPcIndep sgBlkHMsgPre = true := rfl
private theorem sgPresHMsgPre         : regFilePreserved [.x5, .x10, .x11, .x12] sgSymHMsgPre.res.st.regs = true := rfl
private def sgBlkHMsgChk         : List (BitVec 32) := (signTopCode.drop 45).take 1
private theorem sgIndepHMsgChk         : allPcIndep sgBlkHMsgChk = true := rfl
private theorem sgPresHMsgChk         : regFilePreserved [] sgSymHMsgChk.res.st.regs = true := rfl
private theorem sgMemNilHMsgChk         : sgSymHMsgChk.res.st.mem = [] := rfl
private def sgBlkHMsgNext        : List (BitVec 32) := (signTopCode.drop 46).take 2
private theorem sgIndepHMsgNext        : allPcIndep sgBlkHMsgNext = true := rfl
private theorem sgPresHMsgNext        : regFilePreserved [.x8] sgSymHMsgNext.res.st.regs = true := rfl
private theorem sgMemNilHMsgNext        : sgSymHMsgNext.res.st.mem = [] := rfl

theorem run
    (r : BitVec 128) (msg : Message) :
    ∀ (fuel ctr : Nat) (s : MachineState),
      1 ≤ fuel → ctr + fuel = M_FTS →
      s.pc = SG_PC_sign_hmsg_loop →
      s.getReg .x8 = BitVec.ofNat 64 ctr →
      s.getReg .x9 = BitVec.ofNat 64 M_FTS →
      s.getReg .x18 = ADDR_HBUF →
      HbufHMsgTail r msg s →
      SimRun WidthImages.signImage s (searchLoop (fun c => wireHMsg c r msg) decodeHMsg fuel ctr) (50 * fuel)
        (fun t res cost =>
          cost.steps ≤ 50 * fuel ∧
          cost.cycles ≤ 180 * fuel ∧
          match res with
          | none => t.pc = SG_PC_sign_fail
          | some (ctrFts, gd) =>
              ∃ ans : BitVec 256,
                decodeHMsg ans = some gd ∧
                ctrFts < M_FTS ∧
                t.pc = SG_PC_sign_hmsg_ok ∧
                t.getReg .x8 = BitVec.ofNat 64 ctrFts ∧
                (∀ k < 4, t.getMem (ADDR_DIG + BitVec.ofNat 64 (8 * k)) = ans.extractLsb' (64 * k) 64) ∧
                RegsPreserved hmsgLoopClob s t ∧
                MemEqOutside hmsgLoopMem s t) := by
  have hCheckHMsg := CodebookHelpers.bgsCheckHMsg_spec (image:=WidthImages.signImage) (base:=SG_PC_bgs_check_hmsg)
    (CodeAt.of_take (by decide) (by decide) (by decide) (by decide))
  have hsubPre : CodeAt WidthImages.signImage SG_PC_sign_hmsg_loop sgBlkHMsgPre := CodeAt.of_take (by decide) (by decide) (by decide) (by decide)
  have hsubChk : CodeAt WidthImages.signImage (0x1000#64 + BitVec.ofNat 64 (4 * 45)) sgBlkHMsgChk :=
    CodeAt.of_take (by decide) (by decide) (by decide) (by decide)
  have hsubNext : CodeAt WidthImages.signImage (0x1000#64 + BitVec.ofNat 64 (4 * 46)) sgBlkHMsgNext :=
    CodeAt.of_take (by decide) (by decide) (by decide) (by decide)
  have hsh32 : (32#64 : Word).toNat % 64 = 32 := rfl
  intro fuel
  induction fuel with
  | zero => intro _ _ h1; omega
  | succ fuel' ih =>
    intro ctr s _ hcf hpc hx8 hx9 hx18 htail
    have hctr_lt : ctr < M_FTS := by omega
    have hctr_u32 : ctr < 2 ^ 32 := lt_trans hctr_lt (by unfold M_FTS FTS_CTR_BITS; decide)
    -- 1. sgBlkHMsgPre (8 steps)
    have hoblPre : sgSymHMsgPre.res.obligs s := by
      simp only [Result.obligs, sgSymHMsgPre.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
        hx18, BitVec.add_zero]
      decide
    have hstPre : Steps WidthImages.signImage s 8 8 _ :=
      symRun_reloc sgSymHMsgPre sgIndepHMsgPre hsubPre s hpc hoblPre
    set s1 := sgSymHMsgPre.res.st.toState s
      (sgSymHMsgPre.res.pc.eval s + (SG_PC_sign_hmsg_loop - 0x1000#64))
    have hpc1 : s1.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 43) := by
      simp only [s1, SymState.toState_pc, sgSymHMsgPre.res, E.eval]
      exact bv_reloc_pc0 SG_PC_sign_hmsg_loop 0x20#64
    have hregs1 : RegsPreserved [.x5, .x10, .x11, .x12] s s1 := SymState.regsPreserved sgPresHMsgPre s _
    have hmem1_ne : ∀ a : Word, a ≠ ADDR_HBUF → s1.getMem a = s.getMem a := fun a hne => by
      simp only [s1, SymState.toState_getMem, sgSymHMsgPre.res, memEval, Addr.eval, E.eval,
        hx18, BitVec.add_zero, hne, ↓reduceIte]
    have hs1_x5 : s1.getReg .x5 = 0#64 := by simp [s1, sgSymHMsgPre.res, RegFile.get, E.eval]
    have hs1_x10 : s1.getReg .x10 = ADDR_HBUF := by
      simp [s1, sgSymHMsgPre.res, RegFile.get, E.eval, hx18]
    have hs1_x11 : s1.getReg .x11 = BitVec.ofNat 64 (64 * 1) := by simp [s1, sgSymHMsgPre.res, RegFile.get, E.eval]
    have hs1_x12 : s1.getReg .x12 = ADDR_DIG := by simp [s1, sgSymHMsgPre.res, RegFile.get, E.eval, ADDR_DIG]
    have hfEcall : fetch WidthImages.signImage s1 = some (.base .ECALL) := by
      exact (CodeAt.fetch_at (CodeAt.of_take (by decide) (by decide) (by decide) (by decide) : CodeAt WidthImages.signImage (0x1000#64 + BitVec.ofNat 64 (4 * 43)) [0x73#32]) 0 _ rfl s1 (by simpa using hpc1)).trans rfl
    have hvalid : hashArgumentsValid s1 = true :=
      hashArgumentsValid_of s1 ADDR_HBUF ADDR_DIG 1 hs1_x10 hs1_x11 hs1_x12
        le_rfl (by decide) (by decide) (by decide) (by decide)
    have hquery : hashInput s1 = wireHMsg ctr r msg := by
      rw [hashInput_eq_mkQuery s1 ADDR_HBUF 1 le_rfl hs1_x10 hs1_x11 (by decide) (by decide)]
      unfold wireHMsg
      apply mkQuery_congr; intro j hj
      have hcases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp only [s1, SymState.toState_getMem, sgSymHMsgPre.res, memEval, Addr.eval, E.eval, BinOp.eval,
          hx18, hx8, hsh32, BitVec.add_zero, Nat.mul_zero,
          show BitVec.ofNat 64 0 = 0#64 from rfl, ↓reduceIte]
        exact pack_wireHMsg_w0 ctr hctr_u32
      · rw [hmem1_ne _ (by decide)]; exact htail.1
      · rw [hmem1_ne _ (by decide)]; exact htail.2.1
      · rw [hmem1_ne _ (by decide)]; exact htail.2.2.1
      · rw [hmem1_ne _ (by decide)]; exact htail.2.2.2.1
      · rw [hmem1_ne _ (by decide)]; exact htail.2.2.2.2.1
      · rw [hmem1_ne _ (by decide)]; exact htail.2.2.2.2.2.1
      · rw [hmem1_ne _ (by decide)]; exact htail.2.2.2.2.2.2
    have hPreHash := SimRun.steps_then hstPre (SimRun.of_hash hfEcall hs1_x5 hvalid hquery)
    rw [searchLoop_succ]
    refine (SimRun.bind hPreHash
      (m₂ := 40 + 50 * fuel')
      (P₂ := fun _ _ _ (t : MachineState) (res : Option (Nat × GoodDigest)) (c : ExecCost) =>
        c.steps ≤ 40 + 50 * fuel' ∧
        c.cycles ≤ 40 + 180 * fuel' ∧
        match res with
        | none => t.pc = SG_PC_sign_fail
        | some (ctrFts, gd) =>
            ∃ ans : BitVec 256,
              decodeHMsg ans = some gd ∧
              ctrFts < M_FTS ∧
              t.pc = SG_PC_sign_hmsg_ok ∧
              t.getReg .x8 = BitVec.ofNat 64 ctrFts ∧
              (∀ k < 4, t.getMem (ADDR_DIG + BitVec.ofNat 64 (8 * k)) = ans.extractLsb' (64 * k) 64) ∧
              RegsPreserved hmsgLoopClob s t ∧
              MemEqOutside hmsgLoopMem s t)
      (fun sH ans c1 ⟨_, ⟨hsH, _⟩, _, _⟩ _ => by
        subst hsH
        have hpcH : (writeHash s1 ans).pc = 0x1000#64 + BitVec.ofNat 64 (4 * 44) := by
          rw [writeHash_pc, hpc1, BitVec.add_assoc]; rfl
        have hwOut := writeHash_getMem_words s1 ans
        rw [hs1_x12] at hwOut
        -- 2. jal ra, bgs_check_hmsg (1 step) + hCheckHMsg
        have hfJal : fetch WidthImages.signImage (writeHash s1 ans) = some (.base (.JAL .x1 0x710#21)) := by
          exact (CodeAt.fetch_at (CodeAt.of_take (by decide) (by decide) (by decide) (by decide) : CodeAt WidthImages.signImage (0x1000#64 + BitVec.ofNat 64 (4 * 44)) [0x710000ef#32]) 0 _ rfl _ (by simpa using hpcH)).trans rfl
        have hstJal := Steps.of_jal_ra hfJal
        set s2 := ((writeHash s1 ans).setReg .x1 ((writeHash s1 ans).pc + 4#64)).setPC
          ((writeHash s1 ans).pc + signExtend21 0x710#21)
        have hpc2 : s2.pc = SG_PC_bgs_check_hmsg := by
          change (writeHash s1 ans).pc + signExtend21 0x710#21 = _; rw [hpcH]; decide
        have hs2_ra : s2.getReg .x1 = 0x1000#64 + BitVec.ofNat 64 (4 * 45) := by
          dsimp only [s2]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hpcH]; decide
        have hs2_mem : ∀ a, s2.getMem a = (writeHash s1 ans).getMem a := fun a => by
          dsimp only [s2]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg]
        obtain ⟨kC, cC, s3, hkC, hcC, hstC, hpc3, hs3_10, hregs3, hmem3⟩ :=
          hCheckHMsg ans s2 hpc2
            (by rw [hs2_mem, hwOut.1]; rfl)
            (by rw [hs2_mem, hwOut.2.2.1]; rfl)
            (by rw [hs2_mem, hwOut.2.2.2]; rfl)
        have hpc3' : s3.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 45) := by
          rw [hpc3, hs2_ra]; decide
        -- 3. sgBlkHMsgChk (1 step)
        have hstChk : Steps WidthImages.signImage s3 1 1 _ :=
          symRun_reloc sgSymHMsgChk sgIndepHMsgChk hsubChk s3 hpc3' trivial
        set s4 := sgSymHMsgChk.res.st.toState s3
          (sgSymHMsgChk.res.pc.eval s3 + (0x1000#64 + BitVec.ofNat 64 (4 * 45) - 0x1000#64))
        have hregs4 : RegsPreserved [] s3 s4 := SymState.regsPreserved sgPresHMsgChk s3 _
        have hmem4 : ∀ a, s4.getMem a = s3.getMem a := SymState.memEq_of_nil sgMemNilHMsgChk s3 _
        have hregs_s_s4 : RegsPreserved hmsgLoopClob s s4 := by
          have r1 : RegsPreserved [.x5, .x10, .x11, .x12] s (writeHash s1 ans) :=
            hregs1.trans (writeHash_regsPreserved [] s1 ans) (fun _ h => h) (by simp)
          have r2 : RegsPreserved [.x1] (writeHash s1 ans) s2 :=
            (setReg_regsPreserved (by decide) _ _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
          have r12 : RegsPreserved [.x1, .x5, .x10, .x11, .x12] s s2 :=
            r1.trans r2 (by decide) (by decide)
          have r13 : RegsPreserved hmsgLoopClob s s3 := r12.trans hregs3 (by decide) (by decide)
          exact r13.trans hregs4 (fun _ h => h) (by simp)
        have hmem_s_s4 : MemEqOutside hmsgLoopMem s s4 := by
          intro a ha
          have h0 := ha (0x1000, 0x1008) (by simp [hmsgLoopMem])
          have h1 := ha (0x1240, 0x1260) (by simp [hmsgLoopMem])
          rw [hmem4 a, hmem3 a, hs2_mem a,
              writeHash_getMem_ne s1 ans a
                (by rw [hs1_x12]; intro h; rw [h] at h1; simp [ADDR_DIG] at h1)
                (by rw [hs1_x12]; intro h; rw [h] at h1; simp [ADDR_DIG] at h1)
                (by rw [hs1_x12]; intro h; rw [h] at h1; simp [ADDR_DIG] at h1)
                (by rw [hs1_x12]; intro h; rw [h] at h1; simp [ADDR_DIG] at h1),
              hmem1_ne a (by intro h; rw [h] at h0; simp [ADDR_HBUF] at h0)]
        have hStepChk : Steps WidthImages.signImage (writeHash s1 ans) (1 + kC + 1) (1 + cC + 1) s4 :=
          Steps.of_eq ((hstJal.trans hstC).trans hstChk) (by omega) (by omega)
        have hs3_8 : s3.getReg .x8 = BitVec.ofNat 64 ctr := by
          rw [hregs3 .x8 (by decide)]
          dsimp only [s2]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
            writeHash_getReg, hregs1 .x8 (by decide), hx8]
        have hs4_8 : s4.getReg .x8 = BitVec.ofNat 64 ctr := by rw [hregs4 .x8 (by simp), hs3_8]
        cases hdec : decodeHMsg ans with
        | some gd =>
          rw [hdec] at hs3_10
          have hs3_10' : s3.getReg .x10 = 1#64 := by simpa using hs3_10
          have hpc4 : s4.pc = SG_PC_sign_hmsg_ok := by
            simp only [s4, SymState.toState_pc, sgSymHMsgChk.res, E.eval, CmpOp.eval, hs3_10',
              show (1#64 != 0#64) = true by decide, ↓reduceIte]
            decide
          refine (SimRun.of_steps_val (some (ctr, gd)) hStepChk).conseq (by omega) ?_
          rintro t res c ⟨rfl, rfl, rfl⟩ _
          refine ⟨by dsimp; omega, by dsimp; omega, ans, hdec, hctr_lt, hpc4, hs4_8, ?_,
            hregs_s_s4, hmem_s_s4⟩
          intro k hk
          rw [hmem4, hmem3, hs2_mem]
          interval_cases k
          · simpa using hwOut.1
          · exact hwOut.2.1
          · exact hwOut.2.2.1
          · exact hwOut.2.2.2
        | none =>
          rw [hdec] at hs3_10
          have hs3_10' : s3.getReg .x10 = 0#64 := by simpa using hs3_10
          have hpc4 : s4.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 46) := by
            simp only [s4, SymState.toState_pc, sgSymHMsgChk.res, E.eval, CmpOp.eval, hs3_10',
              bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
            exact bv_reloc_pc 0x1000#64 (BitVec.ofNat 64 (4 * 45)) 4#64
          -- 4. sgBlkHMsgNext (2 steps)
          have hstNext : Steps WidthImages.signImage s4 2 2 _ :=
            symRun_reloc sgSymHMsgNext sgIndepHMsgNext hsubNext s4 hpc4 trivial
          set s5 := sgSymHMsgNext.res.st.toState s4
            (sgSymHMsgNext.res.pc.eval s4 + (0x1000#64 + BitVec.ofNat 64 (4 * 46) - 0x1000#64))
          have hregs5 : RegsPreserved [.x8] s4 s5 := SymState.regsPreserved sgPresHMsgNext s4 _
          have hmem5 : ∀ a, s5.getMem a = s4.getMem a := SymState.memEq_of_nil sgMemNilHMsgNext s4 _
          have hs4_9 : s4.getReg .x9 = BitVec.ofNat 64 M_FTS := by rw [hregs_s_s4 .x9 (by decide), hx9]
          have hslt : BitVec.slt (BitVec.ofNat 64 ctr + 1#64) (BitVec.ofNat 64 M_FTS) =
              decide (ctr + 1 < M_FTS) := by
            rw [show (1#64 : Word) = BitVec.ofNat 64 1 by rfl, bv_ofNat_add]
            exact bv_ofNat_slt (by unfold M_FTS FTS_CTR_BITS at hcf; omega)
              (by unfold M_FTS FTS_CTR_BITS; decide)
          have hStepNext : Steps WidthImages.signImage (writeHash s1 ans) (1 + kC + 1 + 2) (1 + cC + 1 + 2) s5 :=
            Steps.of_eq (hStepChk.trans hstNext) (by omega) (by omega)
          cases fuel' with
          | zero =>
            have hge : ¬ (ctr + 1 < M_FTS) := by omega
            have hpc5 : s5.pc = SG_PC_sign_fail := by
              simp only [s5, SymState.toState_pc, sgSymHMsgNext.res, E.eval, CmpOp.eval, BinOp.eval,
                hs4_8, hs4_9, hslt, hge, decide_false, Bool.false_eq_true, ↓reduceIte]
              decide
            rw [searchLoop_zero]
            refine (SimRun.of_steps_val none hStepNext).conseq (by omega) ?_
            rintro t res c ⟨rfl, rfl, rfl⟩ _
            exact ⟨by dsimp; omega, by dsimp; omega, hpc5⟩
          | succ fuel'' =>
            have hlt : ctr + 1 < M_FTS := by omega
            have hpc5 : s5.pc = SG_PC_sign_hmsg_loop := by
              simp only [s5, SymState.toState_pc, sgSymHMsgNext.res, E.eval, CmpOp.eval, BinOp.eval,
                hs4_8, hs4_9, hslt, hlt, decide_true, ↓reduceIte]
              decide
            have hregs_s_s5 : RegsPreserved hmsgLoopClob s s5 :=
              hregs_s_s4.trans hregs5 (fun _ h => h) (by decide)
            have hmem_s_s5 : MemEqOutside hmsgLoopMem s s5 :=
              hmem_s_s4.trans (fun a _ => hmem5 a)
            have hkeep_hbuf : ∀ off ∈ ([8#64, 16#64, 24#64, 32#64, 40#64, 48#64, 56#64] : List Word),
                s5.getMem (ADDR_HBUF + off) = s.getMem (ADDR_HBUF + off) := fun off hoff => by
              apply hmem_s_s5
              intro rng hrng
              simp only [List.mem_cons, List.not_mem_nil, or_false, hmsgLoopMem] at hoff hrng
              rcases hoff with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
                (rcases hrng with rfl | rfl <;> simp [ADDR_HBUF])
            have htail5 : HbufHMsgTail r msg s5 :=
              ⟨by rw [hkeep_hbuf 8#64 (by simp)]; exact htail.1,
               by rw [hkeep_hbuf 16#64 (by simp)]; exact htail.2.1,
               by rw [hkeep_hbuf 24#64 (by simp)]; exact htail.2.2.1,
               by rw [hkeep_hbuf 32#64 (by simp)]; exact htail.2.2.2.1,
               by rw [hkeep_hbuf 40#64 (by simp)]; exact htail.2.2.2.2.1,
               by rw [hkeep_hbuf 48#64 (by simp)]; exact htail.2.2.2.2.2.1,
               by rw [hkeep_hbuf 56#64 (by simp)]; exact htail.2.2.2.2.2.2⟩
            have hrec := ih (ctr + 1) s5 (by omega) (by omega) hpc5
              (by simp only [s5, SymState.toState_getReg, sgSymHMsgNext.res, RegFile.get, E.eval, BinOp.eval,
                    hs4_8, bv_ofNat_add])
              (by rw [hregs_s_s5 .x9 (by decide), hx9])
              (by rw [hregs_s_s5 .x18 (by decide), hx18])
              htail5
            refine (SimRun.steps_then hStepNext hrec).conseq (by omega) ?_
            rintro t res c ⟨c', ⟨hst', hcy', hmatch⟩, _, rfl⟩ _
            refine ⟨by simp [ExecCost.add]; omega, by simp [ExecCost.add]; omega, ?_⟩
            cases res with
            | none => exact hmatch
            | some p =>
              rcases hmatch with ⟨ans', hdec', hlt', hpc', ht8, hdig', hregs', hmem'⟩
              exact ⟨ans', hdec', hlt', hpc', ht8, hdig',
                hregs_s_s5.trans hregs' (fun _ h => h) (fun _ h => h),
                hmem_s_s5.trans hmem'⟩)).conseq (by omega) ?_
    rintro t res cost ⟨sH, ans, c1, c2, ⟨cH, ⟨_, rfl⟩, _, rfl⟩, _, ⟨hst2, hcy2, hmatch⟩, _, rfl⟩ _
    refine ⟨?_, ?_, hmatch⟩
    · simp only [ExecCost.add] at *; omega
    · simp only [ExecCost.add, blocks_wireHMsg, ORACLE_QUERY_RISCV_CYCLES, Nat.one_mul] at *; omega


#print axioms run
end ShrincsGolfCandidate.Bgs4.Machine.WidthSignMDig
