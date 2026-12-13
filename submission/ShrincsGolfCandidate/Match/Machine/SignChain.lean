import ShrincsGolfCandidate.Match.Machine.SignHashSpec
import ShrincsGolfCandidate.Match.Machine.Hash
namespace ShrincsGolfCandidate.S2769.Machine

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs
open ShrincsGolfCandidate.S2769.Machine.VmSafe

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

namespace SharedSign
set_option maxHeartbeats 500000
private def rcBlk0        : List (BitVec 32) := CODE_chain.take 1
private def rcBlkMem      : List (BitVec 32) := (CODE_chain.drop 1).take 6
private def rcBlkPostSet  : List (BitVec 32) := (CODE_chain.drop 8).take 2
private def rcBlkChk7     : List (BitVec 32) := (CODE_chain.drop 10).take 1
private def rcBlkSet241   : List (BitVec 32) := (CODE_chain.drop 11).take 1
private def rcBlkPre      : List (BitVec 32) := (CODE_chain.drop 12).take 2
private def rcBlkTail     : List (BitVec 32) := (CODE_chain.drop 15).take 1
private def rcBlkFin      : List (BitVec 32) := (CODE_chain.drop 16).take 3
private def rcBlkSetup    : List (BitVec 32) := (CODE_chain.drop 20).take 11
private def rcBlkCorePre  : List (BitVec 32) := CODE_core.take 3
private def rcBlkCorePost : List (BitVec 32) := (CODE_core.drop 4).take 12

shrincs_block rcSym0        := symRun {} rcBlk0        0x1000#64 4
shrincs_block rcSymMem      := symRun {} rcBlkMem      0x1000#64 8
shrincs_block rcSymPostSet  := symRun {} rcBlkPostSet  0x1000#64 4
shrincs_block rcSymChk7     := symRun {} rcBlkChk7     0x1000#64 4
shrincs_block rcSymSet241   := symRun {} rcBlkSet241   0x1000#64 4
shrincs_block rcSymPre      := symRun {} rcBlkPre      0x1000#64 4
shrincs_block rcSymTail     := symRun {} rcBlkTail     0x1000#64 4
shrincs_block rcSymFin      := symRun {} rcBlkFin      0x1000#64 8
shrincs_block rcSymSetup    := symRun {} rcBlkSetup    0x1000#64 16
shrincs_block rcSymCorePre  := symRun {} rcBlkCorePre  0x1000#64 8
shrincs_block rcSymCorePost := symRun {} rcBlkCorePost 0x1000#64 20

private theorem rcIndep0        : allPcIndep rcBlk0        = true := rfl
private theorem rcIndepMem      : allPcIndep rcBlkMem      = true := rfl
private theorem rcIndepPostSet  : allPcIndep rcBlkPostSet  = true := rfl
private theorem rcIndepChk7     : allPcIndep rcBlkChk7     = true := rfl
private theorem rcIndepSet241   : allPcIndep rcBlkSet241   = true := rfl
private theorem rcIndepPre      : allPcIndep rcBlkPre      = true := rfl
private theorem rcIndepTail     : allPcIndep rcBlkTail     = true := rfl
private theorem rcIndepFin      : allPcIndep rcBlkFin      = true := rfl
private theorem rcIndepSetup    : allPcIndep rcBlkSetup    = true := rfl
private theorem rcIndepCorePre  : allPcIndep rcBlkCorePre  = true := rfl
private theorem rcIndepCorePost : allPcIndep rcBlkCorePost = true := rfl

def rcSetupClob : List Reg := [.x5, .x7, .x11, .x12, .x13, .x14, .x28, .x29, .x30]
def chainCoreClob : List Reg := [.x13, .x14, .x16, .x28, .x29, .x30, .x31]
def runChainClob : List Reg := [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x16, .x17, .x28, .x29, .x30, .x31]
private theorem rcPres0        : regFilePreserved runChainClob rcSym0.res.st.regs        = true := rfl
private theorem rcPres0All     : regFilePreserved []           rcSym0.res.st.regs        = true := rfl
private theorem rcPresMemAll   : regFilePreserved [.x5]        rcSymMem.res.st.regs      = true := rfl
private theorem rcPresPostSet  : regFilePreserved [.x10]       rcSymPostSet.res.st.regs  = true := rfl
private theorem rcPresChk7     : regFilePreserved runChainClob rcSymChk7.res.st.regs     = true := rfl
private theorem rcPresChk7All  : regFilePreserved []           rcSymChk7.res.st.regs     = true := rfl
private theorem rcPresSet241   : regFilePreserved runChainClob rcSymSet241.res.st.regs   = true := rfl
private theorem rcPresSet241Only : regFilePreserved [.x14]     rcSymSet241.res.st.regs   = true := rfl
private theorem rcPresPre      : regFilePreserved [.x31]       rcSymPre.res.st.regs      = true := rfl
private theorem rcPresTail     : regFilePreserved []           rcSymTail.res.st.regs     = true := rfl
private theorem rcPresFin      : regFilePreserved runChainClob rcSymFin.res.st.regs      = true := rfl
private theorem rcPresSetup    : regFilePreserved rcSetupClob  rcSymSetup.res.st.regs    = true := rfl
private theorem rcPresCorePre  : regFilePreserved []           rcSymCorePre.res.st.regs  = true := rfl
private theorem rcPresCorePost : regFilePreserved chainCoreClob rcSymCorePost.res.st.regs = true := rfl
private theorem rcMemNil0        : rcSym0.res.st.mem        = [] := rfl
private theorem rcMemNilPostSet  : rcSymPostSet.res.st.mem  = [] := rfl
private theorem rcMemNilChk7     : rcSymChk7.res.st.mem     = [] := rfl
private theorem rcMemNilSet241   : rcSymSet241.res.st.mem   = [] := rfl
private theorem rcMemNilPre      : rcSymPre.res.st.mem      = [] := rfl
private theorem rcMemNilTail     : rcSymTail.res.st.mem     = [] := rfl
private theorem rcMemNilFin      : rcSymFin.res.st.mem      = [] := rfl
private theorem rcMemNilSetup    : rcSymSetup.res.st.mem    = [] := rfl
private theorem rcMemNilCorePost : rcSymCorePost.res.st.mem = [] := rfl

private theorem decode_jr_x6 : decodeInstruction 0x00030067#32 = some (.base (.JALR .x0 .x6 0#12)) := rfl
private theorem decode_jr_x31 : decodeInstruction 0x000f8067#32 = some (.base (.JALR .x0 .x31 0#12)) := rfl
private theorem decode_jal_x31_52 : decodeInstruction 0x03400fef#32 = some (.base (.JAL .x31 52#21)) := rfl
private theorem decode_jal_x6_2980 : decodeInstruction 0x3850036f#32 = some (.base (.JAL .x6 2948#21)) := rfl

/-- Shared 12-word setup helper (`CODE_chain.drop 20`, 12 steps), returning via `jr x31`. -/
private theorem rcSetup_header {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_chain) (s : MachineState)
    (hpc : s.pc = base + BitVec.ofNat 64 (4 * 20))
    (kind layer idx1 idx2 start : Nat)
    (hx13 : s.getReg .x13 ||| (s.getReg .x15 <<< 33) = packHdr0 0 kind layer idx1 idx2 start 0) :
    ∃ t : MachineState,
      SafeSteps image s 12 12 t ∧
      t.pc = s.getReg .x31 &&& ~~~1#64 ∧
      t.getReg .x5 = 0#64 ∧
      t.getReg .x7 = (1#64 <<< 33) ∧
      t.getReg .x11 = 64#64 ∧
      t.getReg .x12 = ADDR_HOUT ∧
      t.getReg .x13 = packHdr0 0 kind layer idx1 idx2 start 0 ∧
      t.getReg .x14 = 135#64 ∧
      t.getReg .x28 = s.getReg .x10 ∧
      t.getReg .x29 = s.getReg .x11 ∧
      t.getReg .x30 = s.getReg .x12 ∧
      RegsPreserved rcSetupClob s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have hsub : CodeAt image (base + BitVec.ofNat 64 (4 * 20)) rcBlkSetup := by
    simpa [rcBlkSetup] using CodeAt.sub hcode 20 11 (by decide)
  have hst := symRun_safe_reloc rcSymSetup rcIndepSetup hsub s hpc (by simp [Result.obligsSafe, rcSymSetup.res, Oblig.allSafe])
  set u := rcSymSetup.res.st.toState s (rcSymSetup.res.pc.eval s + ((base + BitVec.ofNat 64 (4 * 20)) - 0x1000#64)) with hu
  have hupc : u.pc = base + BitVec.ofNat 64 (4 * 31) := by
    simp only [hu, SymState.toState_pc, rcSymSetup.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
  have hf_jr : fetch image u = some (.base (.JALR .x0 .x31 0#12)) := by
    rw [CodeAt.fetch_at hcode 31 0x000f8067#32 rfl u hupc, decode_jr_x31]
  have hregs : RegsPreserved rcSetupClob s u := SymState.regsPreserved rcPresSetup s _
  refine ⟨_, SafeSteps.of_eq (hst.trans (SafeSteps.of_jr hf_jr)) rfl rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change u.getReg .x31 &&& ~~~1#64 = _; rw [hregs .x31 (by decide)]
  · simp [hu, rcSymSetup.res, RegFile.get, E.eval]
  · simp [hu, rcSymSetup.res, RegFile.get, E.eval, BinOp.eval]
  · simp [hu, rcSymSetup.res, RegFile.get, E.eval]
  · simp [hu, rcSymSetup.res, RegFile.get, E.eval, BinOp.eval, ADDR_HOUT]
  · simp only [MachineState.getReg_setPC, hu, SymState.toState_getReg, rcSymSetup.res, RegFile.get, E.eval, BinOp.eval]
    exact hx13
  · simp [hu, rcSymSetup.res, RegFile.get, E.eval]
  · simp [hu, rcSymSetup.res, RegFile.get, E.eval]
  · simp [hu, rcSymSetup.res, RegFile.get, E.eval]
  · simp [hu, rcSymSetup.res, RegFile.get, E.eval]
  · intro r hr; rw [MachineState.getReg_setPC]; exact hregs r hr
  · intro a; rw [MachineState.getMem_setPC]; exact SymState.memEq_of_nil rcMemNilSetup s _ a

/-- Shared 17-word hash+reduce+step core (`CODE_core`), returning via `jr x6`. -/
theorem rcSetup_spec_safe {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_chain) (s : MachineState)
    (hpc : s.pc = base + BitVec.ofNat 64 (4 * 20))
    (kind layer idx1 idx2 start : Nat) (hstart : start < 128)
    (hx13 : s.getReg .x13 = packHdr0 0 kind layer idx1 idx2 0 0)
    (hx15 : s.getReg .x15 = BitVec.ofNat 64 start) :
    ∃ t : MachineState,
      SafeSteps image s 12 12 t ∧
      t.pc = s.getReg .x31 &&& ~~~1#64 ∧
      t.getReg .x5 = 0#64 ∧
      t.getReg .x7 = (1#64 <<< 33) ∧
      t.getReg .x11 = 64#64 ∧
      t.getReg .x12 = ADDR_HOUT ∧
      t.getReg .x13 = packHdr0 0 kind layer idx1 idx2 start 0 ∧
      t.getReg .x14 = 135#64 ∧
      t.getReg .x28 = s.getReg .x10 ∧
      t.getReg .x29 = s.getReg .x11 ∧
      t.getReg .x30 = s.getReg .x12 ∧
      RegsPreserved rcSetupClob s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  apply rcSetup_header hcode s hpc kind layer idx1 idx2 start
  rw [hx13, hx15]
  exact packHdr0_or_step kind layer idx1 idx2 start hstart

theorem chainCore_spec_safe {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_core) (s : MachineState)
    (hpc : s.pc = base + BitVec.ofNat 64 (4 * 0))
    (buf : Word) (hbuf_al : buf.toNat % 8 = 0) (hbuf_hi : buf.toNat + 64 ≤ MEMORY_BYTES)
    (hbuf_safe : buf.toNat + 64 ≤ VM_LO ∨ VM_HI ≤ buf.toNat)
    (hx5 : s.getReg .x5 = 0#64)
    (hx7 : s.getReg .x7 = (1#64 <<< 33))
    (hx10 : s.getReg .x10 = buf)
    (hx11 : s.getReg .x11 = 64#64)
    (hx12 : s.getReg .x12 = ADDR_HOUT)
    (useStep1 : Bool) (hx14 : s.getReg .x14 = BitVec.ofNat 64 (if useStep1 then HI_1 else HI_A))
    (w : Nat → Word)
    (hq : ∀ j < 8,
      (if j = 0 then s.getReg .x31
       else if j = 2 then s.getReg .x28
       else if j = 3 then s.getReg .x29
       else s.getMem (buf + BitVec.ofNat 64 (8 * j))) = w j) :
    SafeSimRun image s (hQuery (mkQuery 1 le_rfl w)) 17
      (fun t ans c =>
        let res := if useStep1 then step1NodeOf ans else chainNodeOf ans
        t.pc = s.getReg .x6 &&& ~~~1#64 ∧
        t.getReg .x13 = s.getReg .x13 + (1#64 <<< 33) ∧
        t.getReg .x14 = 135#64 ∧
        t.getReg .x16 = s.getReg .x16 + 0xffffffffffffffff#64 ∧
        t.getReg .x28 = nodeLo0 res ∧
        t.getReg .x29 = nodeLo1 res ∧
        t.getReg .x30 = BitVec.ofNat 64 (nodeHiBit res) ∧
        RegsPreserved chainCoreClob s t ∧
        (∀ a : Word, a ≠ buf → a ≠ buf + 16#64 → a ≠ buf + 24#64 →
          a ≠ ADDR_HOUT → a ≠ ADDR_HOUT + 8#64 → a ≠ ADDR_HOUT + 16#64 → a ≠ ADDR_HOUT + 24#64 →
          t.getMem a = s.getMem a) ∧
        c = ⟨17, 19 + ORACLE_QUERY_RISCV_CYCLES, 1, 1⟩) := by
  have hsubPre : CodeAt image (base + BitVec.ofNat 64 (4 * 0)) rcBlkCorePre := by
    simpa [rcBlkCorePre] using CodeAt.sub hcode 0 3 (by decide)
  have hMB : MEMORY_BYTES = 2 ^ 24 := rfl
  rw [hMB] at hbuf_hi
  have hlt16 : buf.toNat + 16 < 2 ^ 64 := by omega
  have hlt24 : buf.toNat + 24 < 2 ^ 64 := by omega
  have hmem_v0 : safeAccessValid buf 8 = true :=
    safeAccessValid_of_nat buf 8 (by rw [hMB]; omega) hbuf_al (by unfold SafeWord; rcases hbuf_safe with h | h <;> [left; right] <;> omega)
  have hmem_v16 : safeAccessValid (buf + 16#64) 8 = true := by
    apply safeAccessValid_of_nat
    · rw [BitVec.toNat_add, show (16#64 : Word).toNat = 16 from rfl, Nat.mod_eq_of_lt hlt16, hMB]; omega
    · rw [BitVec.toNat_add, show (16#64 : Word).toNat = 16 from rfl, Nat.mod_eq_of_lt hlt16]; omega
    · unfold SafeWord; rw [BitVec.toNat_add, show (16#64 : Word).toNat = 16 from rfl, Nat.mod_eq_of_lt hlt16]; rcases hbuf_safe with h | h <;> [left; right] <;> omega
  have hmem_v24 : safeAccessValid (buf + 24#64) 8 = true := by
    apply safeAccessValid_of_nat
    · rw [BitVec.toNat_add, show (24#64 : Word).toNat = 24 from rfl, Nat.mod_eq_of_lt hlt24, hMB]; omega
    · rw [BitVec.toNat_add, show (24#64 : Word).toNat = 24 from rfl, Nat.mod_eq_of_lt hlt24]; omega
    · unfold SafeWord; rw [BitVec.toNat_add, show (24#64 : Word).toNat = 24 from rfl, Nat.mod_eq_of_lt hlt24]; rcases hbuf_safe with h | h <;> [left; right] <;> omega
  have hoblPre : rcSymCorePre.res.obligsSafe s := by
    simp only [Result.obligsSafe, rcSymCorePre.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, hx10, BitVec.add_zero, hmem_v0, hmem_v16, hmem_v24, and_self]
  have hstPre := symRun_safe_reloc rcSymCorePre rcIndepCorePre hsubPre s hpc hoblPre
  set u1 := rcSymCorePre.res.st.toState s (rcSymCorePre.res.pc.eval s + ((base + BitVec.ofNat 64 (4 * 0)) - 0x1000#64)) with hu1
  have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 3) := by
    simp only [hu1, SymState.toState_pc, rcSymCorePre.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
  have hu1_regs : ∀ r, u1.getReg r = s.getReg r := fun r => SymState.regsPreserved rcPresCorePre s _ r (by simp)
  have hf_ec : fetch image u1 = some (.base .ECALL) := by
    rw [CodeAt.fetch_at hcode 3 0x00000073#32 rfl u1 hu1pc, decode_ecall]
  have hv : hashArgumentsValid u1 = true :=
    hashArgumentsValid_of u1 buf ADDR_HOUT 1 (by rw [hu1_regs, hx10]) (by rw [hu1_regs, hx11]) (by rw [hu1_regs, hx12])
      le_rfl hbuf_al (by omega) (by decide) (by decide)
  have hq_u1 : hashInput u1 = mkQuery 1 le_rfl w := by
    apply hashInput_eq_mkQuery u1 buf 1 le_rfl w (by rw [hu1_regs, hx10]) (by rw [hu1_regs, hx11]) hbuf_al (by omega)
    intro j hj
    rw [← hq j hj]
    have hne : ∀ a b : Nat, a < 8 → b < 8 → a ≠ b → buf + BitVec.ofNat 64 (8 * a) ≠ buf + BitVec.ofNat 64 (8 * b) := by
      intro a b ha hb hab heq
      have := congrArg BitVec.toNat heq
      rw [BitVec.toNat_add, BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
      omega
    simp only [hu1, SymState.toState_getMem, rcSymCorePre.res, memEval, Addr.eval, E.eval, hx10, BitVec.add_zero]
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [if_neg (by simpa using hne 0 3 (by omega) (by omega) (by omega)),
          if_neg (by simpa using hne 0 2 (by omega) (by omega) (by omega)),
          if_pos (by simp)]; rfl
    · rw [if_neg (hne 1 3 (by omega) (by omega) (by omega)),
          if_neg (hne 1 2 (by omega) (by omega) (by omega)),
          if_neg (by simpa using hne 1 0 (by omega) (by omega) (by omega))]; rfl
    · rw [if_neg (hne 2 3 (by omega) (by omega) (by omega)), if_pos rfl]; rfl
    · rw [if_pos rfl]; rfl
    · rw [if_neg (hne 4 3 (by omega) (by omega) (by omega)),
          if_neg (hne 4 2 (by omega) (by omega) (by omega)),
          if_neg (by simpa using hne 4 0 (by omega) (by omega) (by omega))]; rfl
    · rw [if_neg (hne 5 3 (by omega) (by omega) (by omega)),
          if_neg (hne 5 2 (by omega) (by omega) (by omega)),
          if_neg (by simpa using hne 5 0 (by omega) (by omega) (by omega))]; rfl
    · rw [if_neg (hne 6 3 (by omega) (by omega) (by omega)),
          if_neg (hne 6 2 (by omega) (by omega) (by omega)),
          if_neg (by simpa using hne 6 0 (by omega) (by omega) (by omega))]; rfl
    · rw [if_neg (hne 7 3 (by omega) (by omega) (by omega)),
          if_neg (hne 7 2 (by omega) (by omega) (by omega)),
          if_neg (by simpa using hne 7 0 (by omega) (by omega) (by omega))]; rfl
  have hhash := SafeSimRun.of_hash hf_ec (by rw [hu1_regs, hx5]) hv ⟨by rw [hu1_regs, hx10, hu1_regs, hx11, show (64#64 : Word).toNat = 64 from rfl]; exact hbuf_safe, Or.inl (by rw [hu1_regs, hx12]; decide)⟩ hq_u1
  have hsubPost : CodeAt image (base + BitVec.ofNat 64 (4 * 4)) rcBlkCorePost := by
    simpa [rcBlkCorePost] using CodeAt.sub hcode 4 12 (by decide)
  have hcomb := (SafeSimRun.steps_then hstPre hhash).then_steps
    (f := fun t =>
      let w := rcSymCorePost.res.st.toState t (rcSymCorePost.res.pc.eval t + ((base + BitVec.ofNat 64 (4 * 4)) - 0x1000#64))
      w.setPC (w.getReg .x6 &&& ~~~1#64))
    (k := rcSymCorePost.res.steps + 1) (cyc := rcSymCorePost.res.cycles + 1) (fun t ans c hP _ => by
      obtain ⟨c', ⟨rfl, _⟩, _, _⟩ := hP
      have hpc2 : (writeHash u1 ans).pc = base + BitVec.ofNat 64 (4 * 4) := by
        rw [writeHash_pc, hu1pc, BitVec.add_assoc]; rfl
      have hoblPost : rcSymCorePost.res.obligsSafe (writeHash u1 ans) := by
        simp [Result.obligsSafe, rcSymCorePost.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, hu1_regs, hx12, ADDR_HOUT]; decide
      have hstPost := symRun_safe_reloc rcSymCorePost rcIndepCorePost hsubPost (writeHash u1 ans) hpc2 hoblPost
      set w := rcSymCorePost.res.st.toState (writeHash u1 ans) _ with hw
      have hwpc : w.pc = base + BitVec.ofNat 64 (4 * 16) := by
        simp only [hw, SymState.toState_pc, rcSymCorePost.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
      have hf_jr : fetch image w = some (.base (.JALR .x0 .x6 0#12)) := by
        rw [CodeAt.fetch_at hcode 16 0x00030067#32 rfl w hwpc, decode_jr_x6]
      exact hstPost.trans (SafeSteps.of_jr hf_jr))
  refine hcomb.conseq (by simp [rcSymCorePre.res, rcSymCorePost.res]) ?_
  rintro t ans c ⟨v, c1, ⟨c2, ⟨rfl, rfl⟩, _, rfl⟩, _, rfl, rfl⟩ _
  have hw := writeHash_getMem_words u1 ans; rw [hu1_regs, hx12] at hw
  have hregs2 : RegsPreserved chainCoreClob (writeHash u1 ans)
      (rcSymCorePost.res.st.toState (writeHash u1 ans)
        (rcSymCorePost.res.pc.eval (writeHash u1 ans) + ((base + BitVec.ofNat 64 (4 * 4)) - 0x1000#64))) :=
    SymState.regsPreserved rcPresCorePost _ _
  have hregAll : RegsPreserved chainCoreClob s
      (rcSymCorePost.res.st.toState (writeHash u1 ans)
        (rcSymCorePost.res.pc.eval (writeHash u1 ans) + ((base + BitVec.ofNat 64 (4 * 4)) - 0x1000#64))) :=
    (show RegsPreserved chainCoreClob s u1 from fun r _ => hu1_regs r).trans
      ((writeHash_regsPreserved chainCoreClob u1 ans).trans hregs2 (fun _ h => h) (fun _ h => h)) (fun _ h => h) (fun _ h => h)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change (rcSymCorePost.res.st.toState _ _).getReg .x6 &&& ~~~1#64 = _
    rw [hregAll .x6 (by decide)]
  · simp [rcSymCorePost.res, RegFile.get, E.eval, BinOp.eval, writeHash_getReg, hu1_regs, hx7]
  · simp [rcSymCorePost.res, RegFile.get, E.eval]
  · simp [rcSymCorePost.res, RegFile.get, E.eval, BinOp.eval, writeHash_getReg, hu1_regs]
  · simp only [MachineState.getReg_setPC, SymState.toState_getReg, rcSymCorePost.res, RegFile.get, E.eval, Addr.eval,
      writeHash_getReg, hu1_regs, hx12, hw.1]
    cases useStep1 <;> simp [chainNodeOf_parts, step1NodeOf_parts]
  · simp only [MachineState.getReg_setPC, SymState.toState_getReg, rcSymCorePost.res, RegFile.get, E.eval, Addr.eval, BinOp.eval,
      writeHash_getReg, hu1_regs, hx12, hx14, hw.2.1, hw.2.2.1]
    cases useStep1
    · exact (chainNodeOf_parts ans).2.1.symm
    · exact (step1NodeOf_parts ans).2.1.symm
  · simp only [MachineState.getReg_setPC, SymState.toState_getReg, rcSymCorePost.res, RegFile.get, E.eval, Addr.eval, BinOp.eval,
      writeHash_getReg, hu1_regs, hx12, hx14, hw.2.2.1]
    cases useStep1
    · exact (chainNodeOf_parts ans).2.2.symm
    · exact (step1NodeOf_parts ans).2.2.symm
  · intro r hr; rw [MachineState.getReg_setPC]; exact hregAll r hr
  · intro a h0 h16 h24 ho0 ho8 ho16 ho24
    rw [MachineState.getMem_setPC, SymState.memEq_of_nil rcMemNilCorePost,
      writeHash_getMem_ne u1 ans a (by rw [hu1_regs, hx12]; exact ho0) (by rw [hu1_regs, hx12]; exact ho8)
        (by rw [hu1_regs, hx12]; exact ho16) (by rw [hu1_regs, hx12]; exact ho24)]
    simp only [hu1, SymState.toState_getMem, rcSymCorePre.res, memEval, Addr.eval, E.eval, hx10, BitVec.add_zero,
      if_neg h24, if_neg h16, if_neg h0]
  · simp [ExecCost.add, rcSymCorePre.res, rcSymCorePost.res, mkQuery_blocks]; decide

/-- Shared 4-word return epilogue (`CODE_chain.drop 16`, 4 steps). -/
theorem rcFin_spec_safe {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_chain) (s : MachineState)
    (hpc : s.pc = base + BitVec.ofNat 64 (4 * 16)) :
    ∃ t : MachineState,
      SafeSteps image s 4 4 t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10 = s.getReg .x28 ∧
      t.getReg .x11 = s.getReg .x29 ∧
      t.getReg .x12 = s.getReg .x30 ∧
      RegsPreserved [.x10, .x11, .x12] s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have hsubFin : CodeAt image (base + BitVec.ofNat 64 (4 * 16)) rcBlkFin := by
    simpa [rcBlkFin] using CodeAt.sub hcode 16 3 (by decide)
  have hstFin := symRun_safe_reloc rcSymFin rcIndepFin hsubFin s hpc (by simp [Result.obligsSafe, rcSymFin.res, Oblig.allSafe])
  set u := rcSymFin.res.st.toState s (rcSymFin.res.pc.eval s + ((base + BitVec.ofNat 64 (4 * 16)) - 0x1000#64)) with hu
  have hupc : u.pc = base + BitVec.ofNat 64 (4 * 19) := by
    simp only [hu, SymState.toState_pc, rcSymFin.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
  have hret := SafeSteps.of_ret hcode 19 rfl u hupc
  have hregs : RegsPreserved [.x10, .x11, .x12] s u :=
    SymState.regsPreserved (by decide : regFilePreserved [.x10, .x11, .x12] rcSymFin.res.st.regs = true) s _
  refine ⟨_, SafeSteps.of_eq (hstFin.trans hret) rfl rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change u.getReg .x1 &&& ~~~1#64 = _; rw [hregs .x1 (by decide)]
  · simp [hu, rcSymFin.res, RegFile.get, E.eval]
  · simp [hu, rcSymFin.res, RegFile.get, E.eval]
  · simp [hu, rcSymFin.res, RegFile.get, E.eval]
  · intro r hr; rw [MachineState.getReg_setPC]; exact hregs r hr
  · intro a; rw [MachineState.getMem_setPC]; exact SymState.memEq_of_nil rcMemNilFin s _ a

private theorem base_add_al {image : Image} {base : Word} {c : List (BitVec 32)}
    (hcode : CodeAt image base c) (n : Nat) (hn : 4 * n < 2 ^ 64) :
    (base + BitVec.ofNat 64 (4 * n)) &&& ~~~1#64 = base + BitVec.ofNat 64 (4 * n) := by
  have h4 := hcode.2.1
  have h0 : (base + BitVec.ofNat 64 (4 * n))[0] = false := by
    rw [BitVec.getElem_eq_testBit_toNat, BitVec.toNat_add, bv_ofNat_toNat_of_lt hn,
        show (2 : Nat) ^ 64 = 18446744073709551616 from rfl,
        Nat.testBit_zero, decide_eq_false_iff_not]; omega
  ext i hi
  simp only [BitVec.getElem_and, BitVec.getElem_not]
  cases i with
  | zero => simp [h0]
  | succ k => simp [show (1#64 : Word)[k + 1]'hi = false by simp [BitVec.getElem_eq_testBit_toNat, Nat.testBit_succ]]

private theorem runChain_step_safe {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_chain)
    (hworker : CodeAt image (base + 3004#64) CODE_core)
    (kind layer idx1 idx2 word1 : Nat) (useStep1 : Bool) (start k : Nat) (_hbound : start + (k + 1) < 128)
    (nd : Node) (s : MachineState)
    (hpc : s.pc = base + BitVec.ofNat 64 (4 * 12))
    (hx5 : s.getReg .x5 = 0#64) (hx7 : s.getReg .x7 = (1#64 <<< 33))
    (hx10 : s.getReg .x10 = ADDR_HBUF) (hx11 : s.getReg .x11 = 64#64) (hx12 : s.getReg .x12 = ADDR_HOUT)
    (hx13 : s.getReg .x13 = packHdr0 0 kind layer idx1 idx2 start 0)
    (hx14 : s.getReg .x14 = BitVec.ofNat 64 (if useStep1 = true ∧ start = 0 then HI_1 else HI_A))
    (hx16 : s.getReg .x16 = BitVec.ofNat 64 (k + 1))
    (hx28 : s.getReg .x28 = nodeLo0 nd) (hx29 : s.getReg .x29 = nodeLo1 nd) (hx30 : s.getReg .x30 = BitVec.ofNat 64 (nodeHiBit nd))
    (hm8 : s.getMem (ADDR_HBUF + 8#64) = BitVec.ofNat 64 word1)
    (hm32 : s.getMem (ADDR_HBUF + 32#64) = 0#64) (hm40 : s.getMem (ADDR_HBUF + 40#64) = 0#64)
    (hm48 : s.getMem (ADDR_HBUF + 48#64) = 0#64) (hm56 : s.getMem (ADDR_HBUF + 56#64) = 0#64) :
    SafeSimRun image s (hQuery (wireCircuit 1 le_rfl kind layer word1 idx1 idx2 start [nd])) 21
      (fun t ans c =>
        let res := if useStep1 = true ∧ start = 0 then step1NodeOf ans else chainNodeOf ans
        t.pc = base + BitVec.ofNat 64 (if k = 0 then 4 * 16 else 4 * 12) ∧
        t.getReg .x5 = 0#64 ∧ t.getReg .x7 = (1#64 <<< 33) ∧
        t.getReg .x10 = ADDR_HBUF ∧ t.getReg .x11 = 64#64 ∧ t.getReg .x12 = ADDR_HOUT ∧
        t.getReg .x13 = packHdr0 0 kind layer idx1 idx2 (start + 1) 0 ∧
        t.getReg .x14 = 135#64 ∧ t.getReg .x16 = BitVec.ofNat 64 k ∧
        t.getReg .x28 = nodeLo0 res ∧ t.getReg .x29 = nodeLo1 res ∧ t.getReg .x30 = BitVec.ofNat 64 (nodeHiBit res) ∧
        t.getMem (ADDR_HBUF + 8#64) = BitVec.ofNat 64 word1 ∧
        t.getMem (ADDR_HBUF + 32#64) = 0#64 ∧ t.getMem (ADDR_HBUF + 40#64) = 0#64 ∧
        t.getMem (ADDR_HBUF + 48#64) = 0#64 ∧ t.getMem (ADDR_HBUF + 56#64) = 0#64 ∧
        RegsPreserved runChainClob s t ∧
        MemEqOutside hashBufRange s t ∧
        c = ⟨21, 23 + ORACLE_QUERY_RISCV_CYCLES, 1, 1⟩) := by
  have hsubPre : CodeAt image (base + BitVec.ofNat 64 (4 * 12)) rcBlkPre := by
    simpa [rcBlkPre] using CodeAt.sub hcode 12 2 (by decide)
  have hstPre := symRun_safe_reloc rcSymPre rcIndepPre hsubPre s hpc (by simp [Result.obligsSafe, rcSymPre.res, Oblig.allSafe])
  set u1 := rcSymPre.res.st.toState s (rcSymPre.res.pc.eval s + ((base + BitVec.ofNat 64 (4 * 12)) - 0x1000#64)) with hu1
  have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 14) := by
    simp only [hu1, SymState.toState_pc, rcSymPre.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
  have hf_jal : fetch image u1 = some (.base (.JAL .x6 2948#21)) := by
    rw [CodeAt.fetch_at hcode 14 0x3850036f#32 rfl u1 hu1pc, decode_jal_x6_2980]
  have hstJal := SafeSteps.of_jal hf_jal
  set u2 := (u1.setReg .x6 (u1.pc + 4#64)).setPC (u1.pc + signExtend21 2948#21) with hu2
  have hu2pc : u2.pc = base + BitVec.ofNat 64 (4 * 751) := by
    change u1.pc + signExtend21 2948#21 = _; rw [hu1pc, BitVec.add_assoc]; rfl
  have hreg1 : RegsPreserved [.x31] s u1 := SymState.regsPreserved rcPresPre s _
  have hu2_r : ∀ r : Reg, r ≠ .x6 → r ≠ .x31 → u2.getReg r = s.getReg r := by
    intro r hr6 hr31
    rw [hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hr6)]
    exact hreg1 r (by simp [hr31])
  have hreg2 : RegsPreserved runChainClob s u2 := by
    intro r hr
    exact hu2_r r (by intro h; subst h; simp [runChainClob] at hr) (by intro h; subst h; simp [runChainClob] at hr)
  have hu2_6 : u2.getReg .x6 = base + BitVec.ofNat 64 (4 * 15) := by
    rw [hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hu1pc, BitVec.add_assoc]; rfl
  have hu2_31 : u2.getReg .x31 = packHdr0 0 kind layer idx1 idx2 start (nodeHiBit nd) := by
    rw [hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
    simp only [hu1, SymState.toState_getReg, rcSymPre.res, RegFile.get, E.eval, BinOp.eval, hx13, hx30]
    rw [BitVec.or_comm]
    exact packHdr0_or_hiMask kind layer idx1 idx2 start (nodeHiBit nd) (lt_trans (nodeHiBit_lt2 nd) (by decide))
  have hu2_m : ∀ a : Word, u2.getMem a = s.getMem a := by
    intro a; rw [hu2, MachineState.getMem_setPC, MachineState.getMem_setReg]
    exact SymState.memEq_of_nil rcMemNilPre s _ a
  have hcore := chainCore_spec_safe hworker u2 (by rw [hu2pc, show BitVec.ofNat 64 (4 * 0) = 0#64 from rfl, BitVec.add_zero]) ADDR_HBUF (by decide) (by decide) (Or.inl (by decide))
    (by rw [hu2_r .x5 (by decide) (by decide), hx5])
    (by rw [hu2_r .x7 (by decide) (by decide), hx7])
    (by rw [hu2_r .x10 (by decide) (by decide), hx10])
    (by rw [hu2_r .x11 (by decide) (by decide), hx11])
    (by rw [hu2_r .x12 (by decide) (by decide), hx12])
    (decide (useStep1 = true ∧ start = 0))
    (by rw [hu2_r .x14 (by decide) (by decide), hx14]; simp)
    (fun j =>
      if j = 0 then packHdr0 TAG_CIRCUIT kind layer idx1 idx2 start (hiMaskOf [nd])
      else if j = 1 then BitVec.ofNat 64 word1
      else nodesPayloadWord [nd] (j - 2))
    (by
      intro j hj
      rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 by omega) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hu2_31, hiMaskOf_singleton, TAG_CIRCUIT]
      · simp only [if_neg (by decide : (1 : Nat) ≠ 0), if_neg (by decide : (1 : Nat) ≠ 2), if_neg (by decide : (1 : Nat) ≠ 3), if_pos rfl]
        rw [hu2_m]; exact hm8
      · simp [hu2_r .x28 (by decide) (by decide), hx28, nodesPayloadWord]
      · simp [hu2_r .x29 (by decide) (by decide), hx29, nodesPayloadWord]
      · simp only [if_neg (by decide : (4 : Nat) ≠ 0), if_neg (by decide : (4 : Nat) ≠ 1), if_neg (by decide : (4 : Nat) ≠ 2), if_neg (by decide : (4 : Nat) ≠ 3)]
        rw [hu2_m]; exact hm32
      · simp only [if_neg (by decide : (5 : Nat) ≠ 0), if_neg (by decide : (5 : Nat) ≠ 1), if_neg (by decide : (5 : Nat) ≠ 2), if_neg (by decide : (5 : Nat) ≠ 3)]
        rw [hu2_m]; exact hm40
      · simp only [if_neg (by decide : (6 : Nat) ≠ 0), if_neg (by decide : (6 : Nat) ≠ 1), if_neg (by decide : (6 : Nat) ≠ 2), if_neg (by decide : (6 : Nat) ≠ 3)]
        rw [hu2_m]; exact hm48
      · simp only [if_neg (by decide : (7 : Nat) ≠ 0), if_neg (by decide : (7 : Nat) ≠ 1), if_neg (by decide : (7 : Nat) ≠ 2), if_neg (by decide : (7 : Nat) ≠ 3)]
        rw [hu2_m]; exact hm56)
  have hsubTail : CodeAt image (base + BitVec.ofNat 64 (4 * 15)) rcBlkTail := by
    simpa [rcBlkTail] using CodeAt.sub hcode 15 1 (by decide)
  have hbase_al := base_add_al hcode 15 (by decide)
  have hcomb := (SafeSimRun.steps_then (hstPre.trans hstJal) hcore).then_steps
    (f := fun t => rcSymTail.res.st.toState t (rcSymTail.res.pc.eval t + ((base + BitVec.ofNat 64 (4 * 15)) - 0x1000#64)))
    (k := rcSymTail.res.steps) (cyc := rcSymTail.res.cycles) (fun t ans c hP _ => by
      obtain ⟨c', ⟨htpc, _⟩, _, _⟩ := hP
      have htpc' : t.pc = base + BitVec.ofNat 64 (4 * 15) := by rw [htpc, hu2_6, hbase_al]
      exact symRun_safe_reloc rcSymTail rcIndepTail hsubTail t htpc' (by simp [Result.obligsSafe, rcSymTail.res, Oblig.allSafe]))
  have hstP : rcSymPre.res.steps = 2 := rfl
  have hcyP : rcSymPre.res.cycles = 2 := rfl
  have hstT : rcSymTail.res.steps = 1 := rfl
  have hcyT : rcSymTail.res.cycles = 1 := rfl
  refine hcomb.conseq (by rw [hstP, hstT]) ?_
  rintro t ans c ⟨v, c1, ⟨c2, ⟨hvpc, hv13, hv14, hv16, hv28, hv29, hv30, hvReg, hvMem, rfl⟩, _, rfl⟩, _, rfl, rfl⟩ _
  have hres_eq : (if decide (useStep1 = true ∧ start = 0) = true then step1NodeOf ans else chainNodeOf ans) =
      (if useStep1 = true ∧ start = 0 then step1NodeOf ans else chainNodeOf ans) := by simp
  rw [hres_eq] at hv28 hv29 hv30
  have hv_r : ∀ r : Reg, r ∉ chainCoreClob → v.getReg r = u2.getReg r := hvReg
  have hv5 : v.getReg .x5 = 0#64 := (hv_r .x5 (by decide)).trans ((hu2_r .x5 (by decide) (by decide)).trans hx5)
  have hv7 : v.getReg .x7 = (1#64 <<< 33) := (hv_r .x7 (by decide)).trans ((hu2_r .x7 (by decide) (by decide)).trans hx7)
  have hv10 : v.getReg .x10 = ADDR_HBUF := (hv_r .x10 (by decide)).trans ((hu2_r .x10 (by decide) (by decide)).trans hx10)
  have hv11 : v.getReg .x11 = 64#64 := (hv_r .x11 (by decide)).trans ((hu2_r .x11 (by decide) (by decide)).trans hx11)
  have hv12 : v.getReg .x12 = ADDR_HOUT := (hv_r .x12 (by decide)).trans ((hu2_r .x12 (by decide) (by decide)).trans hx12)
  have hv13' : v.getReg .x13 = packHdr0 0 kind layer idx1 idx2 (start + 1) 0 := by
    rw [hv13, hu2_r .x13 (by decide) (by decide), hx13]
    exact packHdr0_add_step kind layer idx1 idx2 start (by omega)
  have hv16' : v.getReg .x16 = BitVec.ofNat 64 k := by
    rw [hv16, hu2_r .x16 (by decide) (by decide), hx16]
    exact bv_add_neg_one (by omega)
  have hregTail : RegsPreserved [] v (rcSymTail.res.st.toState v (rcSymTail.res.pc.eval v + ((base + BitVec.ofNat 64 (4 * 15)) - 0x1000#64))) := SymState.regsPreserved rcPresTail v _
  have hmem_v : ∀ a : Word, (a = ADDR_HBUF + 8#64 ∨ a = ADDR_HBUF + 32#64 ∨ a = ADDR_HBUF + 40#64 ∨ a = ADDR_HBUF + 48#64 ∨ a = ADDR_HBUF + 56#64) →
      v.getMem a = s.getMem a := by
    intro a ha
    rw [hvMem a]
    · rw [hu2_m]
    all_goals (rcases ha with rfl | rfl | rfl | rfl | rfl <;> decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [SymState.toState_pc, rcSymTail.res, E.eval, CmpOp.eval, hv16']
    by_cases hk : k = 0
    · subst hk; simp; exact bv_reloc_off base _ _ _ rfl
    · have hne : BitVec.ofNat 64 k ≠ 0#64 := by
        intro h; have := congrArg BitVec.toNat h; rw [bv_ofNat_toNat_of_lt (by omega)] at this; exact hk this
      simp [hk, bne_iff_ne, if_pos hne]; exact bv_reloc_off base _ _ _ rfl
  · rw [hregTail .x5 (by simp), hv5]
  · rw [hregTail .x7 (by simp), hv7]
  · rw [hregTail .x10 (by simp), hv10]
  · rw [hregTail .x11 (by simp), hv11]
  · rw [hregTail .x12 (by simp), hv12]
  · rw [hregTail .x13 (by simp), hv13']
  · rw [hregTail .x14 (by simp), hv14]
  · rw [hregTail .x16 (by simp), hv16']
  · rw [hregTail .x28 (by simp), hv28]
  · rw [hregTail .x29 (by simp), hv29]
  · rw [hregTail .x30 (by simp), hv30]
  · rw [SymState.memEq_of_nil rcMemNilTail, hmem_v _ (by simp), hm8]
  · rw [SymState.memEq_of_nil rcMemNilTail, hmem_v _ (by simp), hm32]
  · rw [SymState.memEq_of_nil rcMemNilTail, hmem_v _ (by simp), hm40]
  · rw [SymState.memEq_of_nil rcMemNilTail, hmem_v _ (by simp), hm48]
  · rw [SymState.memEq_of_nil rcMemNilTail, hmem_v _ (by simp), hm56]
  · exact hreg2.trans ((hvReg.mono (by decide)).trans (hregTail.mono (by decide)) (fun _ h => h) (fun _ h => h)) (fun _ h => h) (fun _ h => h)
  · intro a ha
    have h0 := ha (0x1000, 0x1060) (by simp [hashBufRange])
    rw [SymState.memEq_of_nil rcMemNilTail, hvMem a]
    · rw [hu2_m]
    all_goals (intro h; subst h; simp [ADDR_HBUF, ADDR_HOUT] at h0)
  · simp [ExecCost.add, hstP, hcyP, hstT, hcyT]; omega

private theorem runChain_loop_safe {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_chain)
    (hworker : CodeAt image (base + 3004#64) CODE_core)
    (kind layer idx1 idx2 word1 : Nat) (useStep1 : Bool) :
    ∀ (steps : Nat) (start : Nat) (_hbound : start + (steps + 1) < 128)
      (nd : Node) (s : MachineState),
      s.pc = base + BitVec.ofNat 64 (4 * 12) →
      s.getReg .x5 = 0#64 →
      s.getReg .x7 = (1#64 <<< 33) →
      s.getReg .x10 = ADDR_HBUF →
      s.getReg .x11 = 64#64 →
      s.getReg .x12 = ADDR_HOUT →
      s.getReg .x13 = packHdr0 0 kind layer idx1 idx2 start 0 →
      s.getReg .x14 = BitVec.ofNat 64 (if useStep1 = true ∧ start = 0 then HI_1 else HI_A) →
      s.getReg .x16 = BitVec.ofNat 64 (steps + 1) →
      s.getReg .x28 = nodeLo0 nd →
      s.getReg .x29 = nodeLo1 nd →
      s.getReg .x30 = BitVec.ofNat 64 (nodeHiBit nd) →
      s.getMem (ADDR_HBUF + 8#64) = BitVec.ofNat 64 word1 →
      s.getMem (ADDR_HBUF + 32#64) = 0#64 →
      s.getMem (ADDR_HBUF + 40#64) = 0#64 →
      s.getMem (ADDR_HBUF + 48#64) = 0#64 →
      s.getMem (ADDR_HBUF + 56#64) = 0#64 →
      SafeSimRun image s (chainIdeal kind layer idx1 idx2 word1 useStep1 start (steps + 1) nd)
        (21 * (steps + 1))
        (fun t res c =>
          t.pc = base + BitVec.ofNat 64 (4 * 16) ∧
          t.getReg .x28 = nodeLo0 res ∧
          t.getReg .x29 = nodeLo1 res ∧
          t.getReg .x30 = BitVec.ofNat 64 (nodeHiBit res) ∧
          t.getReg .x13 = packHdr0 0 kind layer idx1 idx2 (start + (steps + 1)) 0 ∧
          RegsPreserved runChainClob s t ∧
          MemEqOutside hashBufRange s t ∧
          c = ⟨21 * (steps + 1), (23 + ORACLE_QUERY_RISCV_CYCLES) * (steps + 1), steps + 1, steps + 1⟩) := by
  intro steps
  induction steps with
  | zero =>
    intro start hbound nd s hpc hx5 hx7 hx10 hx11 hx12 hx13 hx14 hx16 hx28 hx29 hx30 hm8 hm32 hm40 hm48 hm56
    have h1 := runChain_step_safe hcode hworker kind layer idx1 idx2 word1 useStep1 start 0 hbound nd s hpc hx5 hx7 hx10 hx11 hx12 hx13 hx14 hx16 hx28 hx29 hx30 hm8 hm32 hm40 hm48 hm56
    simp only [chainIdeal, bind_pure]
    refine (h1.map (fun ans => if useStep1 = true ∧ start = 0 then step1NodeOf ans else chainNodeOf ans)).conseq (by omega) ?_
    rintro t res c ⟨ans, ⟨htpc, _, _, _, _, _, h13, _, _, h28, h29, h30, _, _, _, _, _, hreg, hmem, rfl⟩, rfl⟩ _
    refine ⟨htpc, h28, h29, h30, h13, hreg, hmem, by simp⟩
  | succ k ih =>
    intro start hbound nd s hpc hx5 hx7 hx10 hx11 hx12 hx13 hx14 hx16 hx28 hx29 hx30 hm8 hm32 hm40 hm48 hm56
    have h1 := runChain_step_safe hcode hworker kind layer idx1 idx2 word1 useStep1 start (k + 1) hbound nd s hpc hx5 hx7 hx10 hx11 hx12 hx13 hx14 hx16 hx28 hx29 hx30 hm8 hm32 hm40 hm48 hm56
    change SafeSimRun image s (hQuery _ >>= fun ans => chainIdeal kind layer idx1 idx2 word1 useStep1 (start + 1) (k + 1) _) _ _
    have hbind := h1.bind
      (ideal₂ := fun ans => chainIdeal kind layer idx1 idx2 word1 useStep1 (start + 1) (k + 1)
        (if useStep1 = true ∧ start = 0 then step1NodeOf ans else chainNodeOf ans))
      (m₂ := 21 * (k + 1))
      (P₂ := fun u2 _ _ t res c =>
        t.pc = base + BitVec.ofNat 64 (4 * 16) ∧
        t.getReg .x28 = nodeLo0 res ∧ t.getReg .x29 = nodeLo1 res ∧ t.getReg .x30 = BitVec.ofNat 64 (nodeHiBit res) ∧
        t.getReg .x13 = packHdr0 0 kind layer idx1 idx2 (start + 1 + (k + 1)) 0 ∧
        RegsPreserved runChainClob u2 t ∧ MemEqOutside hashBufRange u2 t ∧
        c = ⟨21 * (k + 1), (23 + ORACLE_QUERY_RISCV_CYCLES) * (k + 1), k + 1, k + 1⟩)
      fun u2 ans c1 hP1 _ => by
      obtain ⟨upc, u5, u7, u10, u11, u12, u13, u14, u16, u28, u29, u30, um8, um32, um40, um48, um56, _, _, _⟩ := hP1
      exact ih (start + 1) (by omega) _ u2 (by simpa using upc) u5 u7 u10 u11 u12 u13 (by simpa [HI_A] using u14) u16 u28 u29 u30 um8 um32 um40 um48 um56
    refine hbind.conseq (by omega) ?_
    rintro t res c ⟨u2, ans, c1, c2, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hreg1, hmem1, rfl⟩, _,
      ⟨htpc, h28, h29, h30, h13, hreg2, hmem2, rfl⟩, _, rfl⟩ _
    refine ⟨htpc, h28, h29, h30, by rw [h13, show start + 1 + (k + 1) = start + (k + 1 + 1) by omega], hreg1.trans hreg2 (fun _ h => h) (fun _ h => h), hmem1.trans hmem2, ?_⟩
    simp only [ExecCost.add]; congr 1 <;> ring

/-- A partial chain leaves its next step in the header, which suffices to resume an ordinary chain with zero register offset. -/
theorem runChainHeader {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_chain)
    (hworker : CodeAt image (base + 3004#64) CODE_core) (s : MachineState) (hpc : s.pc = base)
    (kind layer idx1 idx2 word1 start steps : Nat) (useStep1 : Bool) (nd : Node)
    (off : Nat) (ho : off < 128) (heq : useStep1 = true → off = start)
    (hbound : start + steps < 128)
    (ha0 : s.getReg .x10 = nodeLo0 nd)
    (ha1 : s.getReg .x11 = nodeLo1 nd)
    (ha2 : s.getReg .x12 = BitVec.ofNat 64 (nodeHiBit nd))
    (ha3 : s.getReg .x13 ||| (s.getReg .x15 <<< 33) = packHdr0 0 kind layer idx1 idx2 start 0)
    (hzero : start = 0 → s.getReg .x13 = packHdr0 0 kind layer idx1 idx2 0 0)
    (ha4 : s.getReg .x14 = BitVec.ofNat 64 word1)
    (ha5 : s.getReg .x15 = BitVec.ofNat 64 off)
    (ha6 : s.getReg .x16 = BitVec.ofNat 64 steps)
    (ha7 : off = 0 → s.getReg .x17 = if useStep1 then 1#64 else 0#64) :
    SafeSimRun image s (chainIdeal kind layer idx1 idx2 word1 useStep1 start steps nd)
      (28 + 21 * steps)
      (fun t res c =>
        t.pc = s.getReg .x1 &&& ~~~1#64 ∧
        t.getReg .x10 = nodeLo0 res ∧
        t.getReg .x11 = nodeLo1 res ∧
        t.getReg .x12 = BitVec.ofNat 64 (nodeHiBit res) ∧
        (start = 0 → t.getReg .x13 = packHdr0 0 kind layer idx1 idx2 steps 0) ∧
        RegsPreserved runChainClob s t ∧
        MemEqOutside hashBufRange s t ∧
        c.steps ≤ 28 + 21 * steps ∧
        c.cycles ≤ 28 + (23 + ORACLE_QUERY_RISCV_CYCLES) * steps ∧
        c.blocks = steps ∧
        c.calls = steps) := by
  have hsub0 : CodeAt image base rcBlk0 := by
    simpa [rcBlk0] using CodeAt.sub hcode 0 1 (by decide)
  have hobl0 : rcSym0.res.obligsSafe s := by simp [Result.obligsSafe, rcSym0.res, Oblig.allSafe]
  have hst0 := symRun_safe_reloc rcSym0 rcIndep0 hsub0 s hpc hobl0
  set u0 := rcSym0.res.st.toState s (rcSym0.res.pc.eval s + (base - 0x1000#64)) with hu0
  cases steps with
  | zero =>
    have hu0pc : u0.pc = base + BitVec.ofNat 64 (4 * 19) := by
      simp only [hu0, SymState.toState_pc, rcSym0.res, E.eval, CmpOp.eval, ha6, ↓reduceIte]
      exact bv_reloc_eq base _ _ rfl
    have hret := SafeSteps.of_ret hcode 19 rfl u0 hu0pc
    have hregs0 : RegsPreserved runChainClob s u0 := SymState.regsPreserved rcPres0 s _
    refine (SafeSimRun.of_steps_val nd (hst0.trans hret)).conseq (by simp [rcSym0.res]) ?_
    rintro t res c ⟨rfl, rfl, rfl⟩ _
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl⟩
    · change u0.getReg .x1 &&& ~~~1#64 = _; rw [hregs0 .x1 (by decide)]
    · simp [hu0, rcSym0.res, RegFile.get, E.eval, ha0]
    · simp [hu0, rcSym0.res, RegFile.get, E.eval, ha1]
    · simp [hu0, rcSym0.res, RegFile.get, E.eval, ha2]
    · intro hz; change s.getReg .x13 = _; exact hzero hz
    · intro r hr; rw [MachineState.getReg_setPC]; exact hregs0 r hr
    · intro a _; rw [MachineState.getMem_setPC]; exact SymState.memEq_of_nil rcMemNil0 s _ a
    · simp [rcSym0.res]
    · simp [rcSym0.res]
  | succ k =>
    have hne0 : BitVec.ofNat 64 (k + 1) ≠ 0#64 := by
      intro h; have := congrArg BitVec.toNat h
      rw [bv_ofNat_toNat_of_lt (by omega)] at this; simp at this
    have hu0pc : u0.pc = base + BitVec.ofNat 64 (4 * 1) := by
      simp only [hu0, SymState.toState_pc, rcSym0.res, E.eval, CmpOp.eval, ha6, beq_iff_eq, hne0, ↓reduceIte]
      exact bv_reloc_eq base _ _ rfl
    have hmem0 : ∀ a, u0.getMem a = s.getMem a := SymState.memEq_of_nil rcMemNil0 s _
    have hu0_regs : ∀ r, u0.getReg r = s.getReg r := fun r =>
      SymState.regsPreserved rcPres0All s _ r (by simp)
    have hsubMem : CodeAt image (base + BitVec.ofNat 64 (4 * 1)) rcBlkMem := by
      simpa [rcBlkMem] using CodeAt.sub hcode 1 6 (by decide)
    have hoblMem : rcSymMem.res.obligsSafe u0 := by
      simp [Result.obligsSafe, rcSymMem.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, hu0_regs]
    have hstMem := symRun_safe_reloc rcSymMem rcIndepMem hsubMem u0 hu0pc hoblMem
    set um := rcSymMem.res.st.toState u0 (rcSymMem.res.pc.eval u0 + ((base + BitVec.ofNat 64 (4 * 1)) - 0x1000#64)) with hum
    have humpc : um.pc = base + BitVec.ofNat 64 (4 * 7) := by
      simp only [hum, SymState.toState_pc, rcSymMem.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
    have hum_regs : ∀ r, r ≠ .x5 → um.getReg r = s.getReg r := fun r hr =>
      (SymState.regsPreserved rcPresMemAll u0 _ r (by simp [hr])).trans (hu0_regs r)
    have hmem1 : MemEqOutside hashBufRange u0 um := by
      apply SymState.memEqOutside u0 _
      intro kv hkv a ha
      have h0 := ha (0x1000, 0x1060) (by simp [hashBufRange])
      simp only [rcSymMem.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl | rfl | rfl | rfl | rfl <;>
        (intro heq; have := congrArg BitVec.toNat heq; simp [Addr.eval, E.eval, hu0_regs] at this; omega)
    have hf_jal : fetch image um = some (.base (.JAL .x31 52#21)) := by
      rw [CodeAt.fetch_at hcode 7 0x03400fef#32 rfl um humpc, decode_jal_x31_52]
    have hstJal := SafeSteps.of_jal hf_jal
    set uj := (um.setReg .x31 (um.pc + 4#64)).setPC (um.pc + signExtend21 52#21) with huj
    have hujpc : uj.pc = base + BitVec.ofNat 64 (4 * 20) := by
      change um.pc + signExtend21 52#21 = _; rw [humpc, BitVec.add_assoc]; rfl
    have huj_31 : uj.getReg .x31 = base + BitVec.ofNat 64 (4 * 8) := by
      rw [huj, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), humpc, BitVec.add_assoc]; rfl
    have huj_r : ∀ r : Reg, r ≠ .x31 → r ≠ .x5 → uj.getReg r = s.getReg r := fun r hr h5 => by
      rw [huj, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hr), hum_regs r h5]
    have huj_m : ∀ a, uj.getMem a = um.getMem a := fun a => by
      rw [huj, MachineState.getMem_setPC, MachineState.getMem_setReg]
    obtain ⟨us, hstSet, huspc, hus5, hus7, hus11, hus12, hus13, hus14, hus28, hus29, hus30, hregsSet, hmemSet⟩ :=
      rcSetup_header hcode uj hujpc kind layer idx1 idx2 start
        (by rw [huj_r .x13 (by decide) (by decide), huj_r .x15 (by decide) (by decide)]; exact ha3)
    have huspc' : us.pc = base + BitVec.ofNat 64 (4 * 8) := by
      rw [huspc, huj_31, base_add_al hcode 8 (by decide)]
    have hsubPost : CodeAt image (base + BitVec.ofNat 64 (4 * 8)) rcBlkPostSet := by
      simpa [rcBlkPostSet] using CodeAt.sub hcode 8 2 (by decide)
    have hstPost := symRun_safe_reloc rcSymPostSet rcIndepPostSet hsubPost us huspc' (by simp [Result.obligsSafe, rcSymPostSet.res, Oblig.allSafe])
    set u1 := rcSymPostSet.res.st.toState us (rcSymPostSet.res.pc.eval us + ((base + BitVec.ofNat 64 (4 * 8)) - 0x1000#64)) with hu1
    have hregsPost : RegsPreserved [.x10] us u1 := SymState.regsPreserved rcPresPostSet us _
    have hmemPost : ∀ a, u1.getMem a = us.getMem a := SymState.memEq_of_nil rcMemNilPostSet us _
    have hus_15 : us.getReg .x15 = BitVec.ofNat 64 off := by rw [hregsSet .x15 (by decide), huj_r .x15 (by decide) (by decide), ha5]
    have hus_17 : off = 0 → us.getReg .x17 = if useStep1 then 1#64 else 0#64 := fun h0 => by rw [hregsSet .x17 (by decide), huj_r .x17 (by decide) (by decide), ha7 h0]
    have hreach11 : ∃ u2 : MachineState, ∃ k11 cyc11 : Nat,
        k11 ≤ 2 ∧ cyc11 ≤ 2 ∧
        SafeSteps image u1 k11 cyc11 u2 ∧
        u2.pc = base + BitVec.ofNat 64 (4 * 12) ∧
        u2.getReg .x14 = BitVec.ofNat 64 (if useStep1 = true ∧ start = 0 then HI_1 else HI_A) ∧
        RegsPreserved [.x14] u1 u2 ∧
        (∀ a, u2.getMem a = u1.getMem a) := by
      have cond : (useStep1 = true ∧ start = 0) ↔ (useStep1 = true ∧ off = 0) :=
        ⟨fun h => ⟨h.1, (heq h.1).trans h.2⟩, fun h => ⟨h.1, (heq h.1).symm.trans h.2⟩⟩
      simp only [cond]
      by_cases hstZero : off = 0
      · subst hstZero
        have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 10) := by
          simp only [hu1, SymState.toState_pc, rcSymPostSet.res, E.eval, CmpOp.eval, hus_15, ↓reduceIte]
          exact bv_reloc_off base _ _ _ rfl
        have hsubChk7 : CodeAt image (base + BitVec.ofNat 64 (4 * 10)) rcBlkChk7 := by
          simpa [rcBlkChk7] using CodeAt.sub hcode 10 1 (by decide)
        have hstChk7 := symRun_safe_reloc rcSymChk7 rcIndepChk7 hsubChk7 u1 hu1pc
          (by simp [Result.obligsSafe, rcSymChk7.res, Oblig.allSafe])
        set u1a := rcSymChk7.res.st.toState u1 _ with hu1a
        have hu1_17 : u1.getReg .x17 = if useStep1 then 1#64 else 0#64 := by
          rw [hregsPost .x17 (by decide), hus_17 rfl]
        cases useStep1 with
        | false =>
          refine ⟨u1a, 1, 1, by omega, by omega, hstChk7, ?_, ?_, ?_, SymState.memEq_of_nil rcMemNilChk7 u1 _⟩
          · simp only [hu1a, SymState.toState_pc, rcSymChk7.res, E.eval, CmpOp.eval, hu1_17, ↓reduceIte]
            exact bv_reloc_off base _ _ _ rfl
          · rw [SymState.regsPreserved rcPresChk7All u1 _ .x14 (by simp), hregsPost .x14 (by decide), hus14]; rfl
          · intro r _; exact SymState.regsPreserved rcPresChk7All u1 _ r (by simp)
        | true =>
          have hu1apc : u1a.pc = base + BitVec.ofNat 64 (4 * 11) := by
            simp only [hu1a, SymState.toState_pc, rcSymChk7.res, E.eval, CmpOp.eval, hu1_17]
            exact bv_reloc_off base _ _ _ rfl
          have hsubSet241 : CodeAt image (base + BitVec.ofNat 64 (4 * 11)) rcBlkSet241 := by
            simpa [rcBlkSet241] using CodeAt.sub hcode 11 1 (by decide)
          have hstSet241 := symRun_safe_reloc rcSymSet241 rcIndepSet241 hsubSet241 u1a hu1apc
            (by simp [Result.obligsSafe, rcSymSet241.res, Oblig.allSafe])
          set u1b := rcSymSet241.res.st.toState u1a _ with hu1b
          refine ⟨u1b, 2, 2, le_rfl, le_rfl, hstChk7.trans hstSet241, ?_, ?_, ?_, ?_⟩
          · simp only [hu1b, SymState.toState_pc, rcSymSet241.res, E.eval]
            exact bv_reloc_off base _ _ _ rfl
          · simp [hu1b, rcSymSet241.res, RegFile.get, E.eval, HI_1]
          · intro r hr
            exact (SymState.regsPreserved rcPresSet241Only u1a _ r hr).trans
              (SymState.regsPreserved rcPresChk7All u1 _ r (by simp))
          · intro a; rw [SymState.memEq_of_nil rcMemNilSet241, SymState.memEq_of_nil rcMemNilChk7]
      · have hstNe : BitVec.ofNat 64 off ≠ 0#64 := by
          intro h; have := congrArg BitVec.toNat h
          rw [bv_ofNat_toNat_of_lt (by omega)] at this; simp at this; exact hstZero this
        have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 12) := by
          simp only [hu1, SymState.toState_pc, rcSymPostSet.res, E.eval, CmpOp.eval, hus_15,
            bne_iff_ne, if_pos hstNe]
          exact bv_reloc_off base _ _ _ rfl
        refine ⟨u1, 0, 0, by omega, by omega, SafeSteps.refl u1, hu1pc, ?_, RegsPreserved.refl _ _, fun _ => rfl⟩
        rw [hregsPost .x14 (by decide), hus14]; simp [hstZero, HI_A]
    obtain ⟨u2, k11, cyc11, hk11, hcyc11, hst11, hu2pc, hu2_14, hu2_regs, hu2_mem⟩ := hreach11
    have hu2_of_us : ∀ r : Reg, r ≠ .x10 → r ≠ .x14 → u2.getReg r = us.getReg r := fun r h10 h14 =>
      (hu2_regs r (by simp [h14])).trans (hregsPost r (by simp [h10]))
    have hmem_u2_um : ∀ a, u2.getMem a = um.getMem a := fun a => by
      rw [hu2_mem, hmemPost, hmemSet, huj_m]
    have hloop := runChain_loop_safe hcode hworker kind layer idx1 idx2 word1 useStep1 k start hbound nd u2 hu2pc
      (by rw [hu2_of_us .x5 (by decide) (by decide), hus5])
      (by rw [hu2_of_us .x7 (by decide) (by decide), hus7])
      (by rw [hu2_regs .x10 (by decide)]; simp [hu1, rcSymPostSet.res, RegFile.get, E.eval, ADDR_HBUF])
      (by rw [hu2_of_us .x11 (by decide) (by decide), hus11])
      (by rw [hu2_of_us .x12 (by decide) (by decide), hus12])
      (by rw [hu2_of_us .x13 (by decide) (by decide), hus13])
      hu2_14
      (by rw [hu2_of_us .x16 (by decide) (by decide), hregsSet .x16 (by decide), huj_r .x16 (by decide) (by decide), ha6])
      (by rw [hu2_of_us .x28 (by decide) (by decide), hus28, huj_r .x10 (by decide) (by decide), ha0])
      (by rw [hu2_of_us .x29 (by decide) (by decide), hus29, huj_r .x11 (by decide) (by decide), ha1])
      (by rw [hu2_of_us .x30 (by decide) (by decide), hus30, huj_r .x12 (by decide) (by decide), ha2])
      (by rw [hmem_u2_um]; simp [hum, SymState.toState_getMem, rcSymMem.res, memEval, Addr.eval, E.eval, hu0_regs, ha4, ADDR_HBUF])
      (by rw [hmem_u2_um]; simp [hum, SymState.toState_getMem, rcSymMem.res, memEval, Addr.eval, E.eval, hu0_regs, ADDR_HBUF])
      (by rw [hmem_u2_um]; simp [hum, SymState.toState_getMem, rcSymMem.res, memEval, Addr.eval, E.eval, hu0_regs, ADDR_HBUF])
      (by rw [hmem_u2_um]; simp [hum, SymState.toState_getMem, rcSymMem.res, memEval, Addr.eval, E.eval, hu0_regs, ADDR_HBUF])
      (by rw [hmem_u2_um]; simp [hum, SymState.toState_getMem, rcSymMem.res, memEval, Addr.eval, E.eval, hu0_regs, ADDR_HBUF])
    have hpre := hst0.trans (hstMem.trans (hstJal.trans (hstSet.trans (hstPost.trans hst11))))
    have hsubFin : CodeAt image (base + BitVec.ofNat 64 (4 * 16)) rcBlkFin := by
      simpa [rcBlkFin] using CodeAt.sub hcode 16 3 (by decide)
    have hcomb := (SafeSimRun.steps_then hpre hloop).then_steps
      (f := fun t =>
        let u := rcSymFin.res.st.toState t (rcSymFin.res.pc.eval t + ((base + BitVec.ofNat 64 (4 * 16)) - 0x1000#64))
        u.setPC (u.getReg .x1 &&& ~~~1#64))
      (k := rcSymFin.res.steps + 1) (cyc := rcSymFin.res.cycles + 1) (fun t res c hP _ => by
        obtain ⟨c', ⟨htpc, _⟩, _, _⟩ := hP
        have hstFin := symRun_safe_reloc rcSymFin rcIndepFin hsubFin t htpc
          (by simp [Result.obligsSafe, rcSymFin.res, Oblig.allSafe])
        set u := rcSymFin.res.st.toState t _ with hu
        have hupc : u.pc = base + BitVec.ofNat 64 (4 * 19) := by
          simp only [hu, SymState.toState_pc, rcSymFin.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
        exact hstFin.trans (SafeSteps.of_ret hcode 19 rfl u hupc))
    refine hcomb.conseq (by simp [rcSym0.res, rcSymMem.res, rcSymPostSet.res, rcSymFin.res]; omega) ?_
    rintro t res c ⟨v, c1, ⟨c2, ⟨hvpc, hv28, hv29, hv30, hv13, hvRegs, hvMem, rfl⟩, _, rfl⟩, _, rfl, rfl⟩ _
    have hregPre : RegsPreserved runChainClob s u2 := by
      intro r hr
      have h10 : r ≠ .x10 := by intro h; subst h; simp [runChainClob] at hr
      have h14 : r ≠ .x14 := by intro h; subst h; simp [runChainClob] at hr
      have h31 : r ≠ .x31 := by intro h; subst h; simp [runChainClob] at hr
      rw [hu2_of_us r h10 h14, hregsSet r (fun h => hr ((by decide : ∀ x, x ∈ rcSetupClob → x ∈ runChainClob) r h)), huj_r r h31 (by intro eq; subst r; exact hr (by decide))]
    set pcFin := rcSymFin.res.pc.eval v + ((base + BitVec.ofNat 64 (4 * 16)) - 0x1000#64)
    have hregFin : RegsPreserved runChainClob v (rcSymFin.res.st.toState v pcFin) :=
      SymState.regsPreserved rcPresFin v pcFin
    have hregAll : RegsPreserved runChainClob s (rcSymFin.res.st.toState v pcFin) :=
      hregPre.trans (hvRegs.trans hregFin (fun _ h => h) (fun _ h => h)) (fun _ h => h) (fun _ h => h)
    have hmemPre : MemEqOutside hashBufRange s u2 := fun a ha => by
      rw [hmem_u2_um, hmem1 a ha, hmem0]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · change (rcSymFin.res.st.toState v pcFin).getReg .x1 &&& ~~~1#64 = _
      rw [hregAll .x1 (by decide)]
    · simp [rcSymFin.res, RegFile.get, E.eval, hv28]
    · simp [rcSymFin.res, RegFile.get, E.eval, hv29]
    · simp [rcSymFin.res, RegFile.get, E.eval, hv30]
    · intro hz; subst start; simp [rcSymFin.res, RegFile.get, E.eval, hv13]
    · intro r hr; rw [MachineState.getReg_setPC]; exact hregAll r hr
    · intro a ha; rw [MachineState.getMem_setPC, SymState.memEq_of_nil rcMemNilFin]; exact (hmemPre.trans hvMem) a ha
    · simp [ExecCost.add, rcSym0.res, rcSymMem.res, rcSymPostSet.res, rcSymFin.res]; omega
    · simp [ExecCost.add, rcSym0.res, rcSymMem.res, rcSymPostSet.res, rcSymFin.res]; omega
    · simp [ExecCost.add]
    · simp [ExecCost.add]



theorem runChain_spec_safe {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_chain)
    (hworker : CodeAt image (base + 3004#64) CODE_core) (s : MachineState) (hpc : s.pc = base)
    (kind layer idx1 idx2 word1 start steps : Nat) (useStep1 : Bool) (nd : Node)
    (hbound : start + steps < 128)
    (ha0 : s.getReg .x10 = nodeLo0 nd)
    (ha1 : s.getReg .x11 = nodeLo1 nd)
    (ha2 : s.getReg .x12 = BitVec.ofNat 64 (nodeHiBit nd))
    (ha3 : s.getReg .x13 = packHdr0 0 kind layer idx1 idx2 0 0)
    (ha4 : s.getReg .x14 = BitVec.ofNat 64 word1)
    (ha5 : s.getReg .x15 = BitVec.ofNat 64 start)
    (ha6 : s.getReg .x16 = BitVec.ofNat 64 steps)
    (ha7 : start = 0 → s.getReg .x17 = if useStep1 then 1#64 else 0#64) :
    SafeSimRun image s (chainIdeal kind layer idx1 idx2 word1 useStep1 start steps nd)
      (28 + 21 * steps)
      (fun t res c =>
        t.pc = s.getReg .x1 &&& ~~~1#64 ∧
        t.getReg .x10 = nodeLo0 res ∧
        t.getReg .x11 = nodeLo1 res ∧
        t.getReg .x12 = BitVec.ofNat 64 (nodeHiBit res) ∧
        RegsPreserved runChainClob s t ∧
        MemEqOutside hashBufRange s t ∧
        c.steps ≤ 28 + 21 * steps ∧
        c.cycles ≤ 28 + (23 + ORACLE_QUERY_RISCV_CYCLES) * steps ∧
        c.blocks = steps ∧
        c.calls = steps) := by
  refine (runChainHeader hcode hworker s hpc kind layer idx1 idx2 word1 start steps useStep1 nd start (by omega) (fun _ => rfl) hbound ha0 ha1 ha2
    (by rw [ha3, ha5]; exact packHdr0_or_step _ _ _ _ start (by omega)) (fun _ => ha3) ha4 ha5 ha6 ha7).conseq le_rfl ?_
  rintro t x c ⟨hp, h10, h11, h12, _, hr⟩ _
  exact ⟨hp, h10, h11, h12, hr⟩

theorem runChain_spec {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_chain)
    (hworker : CodeAt image (base + 3004#64) CODE_core) (s : MachineState) (hpc : s.pc = base)
    (kind layer idx1 idx2 word1 start steps : Nat) (useStep1 : Bool) (nd : Node)
    (hbound : start + steps < 128)
    (ha0 : s.getReg .x10 = nodeLo0 nd)
    (ha1 : s.getReg .x11 = nodeLo1 nd)
    (ha2 : s.getReg .x12 = BitVec.ofNat 64 (nodeHiBit nd))
    (ha3 : s.getReg .x13 = packHdr0 0 kind layer idx1 idx2 0 0)
    (ha4 : s.getReg .x14 = BitVec.ofNat 64 word1)
    (ha5 : s.getReg .x15 = BitVec.ofNat 64 start)
    (ha6 : s.getReg .x16 = BitVec.ofNat 64 steps)
    (ha7 : start = 0 → s.getReg .x17 = if useStep1 then 1#64 else 0#64) :
    SimRun image s (chainIdeal kind layer idx1 idx2 word1 useStep1 start steps nd)
      (28 + 21 * steps)
      (fun t res c =>
        t.pc = s.getReg .x1 &&& ~~~1#64 ∧
        t.getReg .x10 = nodeLo0 res ∧
        t.getReg .x11 = nodeLo1 res ∧
        t.getReg .x12 = BitVec.ofNat 64 (nodeHiBit res) ∧
        RegsPreserved runChainClob s t ∧
        MemEqOutside hashBufRange s t ∧
        c.steps ≤ 28 + 21 * steps ∧
        c.cycles ≤ 28 + (23 + ORACLE_QUERY_RISCV_CYCLES) * steps ∧
        c.blocks = steps ∧
        c.calls = steps) :=
  (runChain_spec_safe hcode hworker s hpc kind layer idx1 idx2 word1 start steps useStep1 nd hbound ha0 ha1 ha2 ha3 ha4 ha5 ha6 ha7).toSimRun

end SharedSign
end ShrincsGolfCandidate.S2769.Machine
