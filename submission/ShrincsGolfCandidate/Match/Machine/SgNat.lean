import ShrincsGolfCandidate.Match.Machine.HybridSafe
import ShrincsGolfCandidate.Match.Machine.Hash
import ShrincsGolfCandidate.Match.Machine.TreeLeafFieldRun
import ShrincsGolfCandidate.Match.Machine.FoldImg
import ShrincsGolfCandidate.Match.Machine.FtsOwnerSpec

/-!
# Native Hot Routine Instantiations on `emuSignImage` (`SgNat.lean`)

Zero-callback native proofs on `emuSignImage` (Part 1: field, hash, chain, fold, seed_d, bgs_climb):
- `houtNodem_emu`: 13w `NAT_CODE_hout_nodem` (13 steps, 16 cyc)
- `hashMergePacket_emu`: 19w `NAT_CODE_hash_merge_m` (19 steps, `18 + ORACLE` cyc)
- `runChain_emu`: 45w `NAT_CODE_run_chain` (`25 + 20 * steps` steps, `25 + (22 + ORACLE) * steps` cyc)
- `runFoldLoop_emu` & `runFoldLoopEnt_emu`: 5w+10w `NAT_CODE_run_fold_ent` + `NAT_CODE_run_fold_lp`
- `mulmod_emu`: 50w `NAT_CODE_mulmod` (50 steps, 74 cyc)
- `cfLimbs_emu`: 18w `NAT_CODE_cf_limbs` (direct-to-`VM_FETCH` limb loop calling `NAT_PC_mulmod`)
- `seedDLoop_emu`: 37w `NAT_CODE_seed_d_loop` (2048-seed forward difference loop, `6,415,309` cyc)
- `bgsClimb_emu`: 54w `NAT_CODE_bgs_climb` (direct-to-`VM_FETCH` FTS guard-chain loop calling `NAT_PC_run_chain`)
-/

namespace ShrincsGolfCandidate.S2769.Machine.SgNat

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.S2769.Fold (foldA foldM)
open ShrincsGolfCandidate.S2769.Scheme.Fold (foldChainM foldIx wireFold pairOf)
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM)
open ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2769.Machine.SgVm
open ShrincsGolfCandidate.S2769.Machine.HybridSafe

set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! ### 1. Native `hout_nodem` (`NAT_PC_hout_nodem`, 13w) and `hash_merge_m` (`NAT_PC_hash_merge_m`, 19w) -/

section HashNat

private def hnmNatC : List (BitVec 32) := NAT_CODE_hout_nodem.take 10
shrincs_block hnmNatS := symRun {} hnmNatC 0x1000#64 20
private theorem hnmNatIndep : allPcIndep hnmNatC = true := rfl
private theorem hnmNatPres : regFilePreserved houtNodeC1Clob hnmNatS.res.st.regs = true := rfl
private theorem hnmNatMemNil : hnmNatS.res.st.mem = [] := rfl

theorem houtNodem_emu (s : MachineState) (hpc : s.pc = NAT_PC_hout_nodem)
    (ans : BitVec 256) (h12 : s.getReg .x12 = ADDR_HOUT)
    (hm0 : s.getMem ADDR_HOUT = ans.extractLsb' 0 64)
    (hm8 : s.getMem (ADDR_HOUT + 8#64) = ans.extractLsb' 64 64)
    (hm16 : s.getMem (ADDR_HOUT + 16#64) = ans.extractLsb' 128 64) :
    ∃ t : MachineState,
      SafeSteps emuSignImage s 11 14 t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10 = nodeLo0 (S2769.merkleNodeOf ans) ∧
      t.getReg .x11 = nodeLo1 (S2769.merkleNodeOf ans) ∧
      t.getReg .x12 = BitVec.ofNat 64 (nodeHiBit (S2769.merkleNodeOf ans)) ∧
      RegsPreserved houtNodeC1Clob s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have hsub : CodeAt emuSignImage NAT_PC_hout_nodem hnmNatC := by
    simpa [hnmNatC] using CodeAt.sub codeAt_NAT_hout_nodem 0 10 (by decide)
  have hobl : hnmNatS.res.obligsSafe s := by
    simp only [Result.obligsSafe, hnmNatS.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, h12, ADDR_HOUT]
    decide
  have hst := symRun_safe_reloc hnmNatS hnmNatIndep hsub s hpc hobl
  set u := hnmNatS.res.st.toState s (hnmNatS.res.pc.eval s + (NAT_PC_hout_nodem - 0x1000#64)) with hu
  have hupc : u.pc = NAT_PC_hout_nodem + BitVec.ofNat 64 (4 * 10) := by
    simp only [hu, SymState.toState_pc, hnmNatS.res, E.eval]; exact bv_reloc_eq NAT_PC_hout_nodem _ _ rfl
  have hret := SafeSteps.of_ret codeAt_NAT_hout_nodem 10 rfl u hupc
  have hregs : RegsPreserved houtNodeC1Clob s u := SymState.regsPreserved hnmNatPres s _
  obtain ⟨hp0, hp1, hp2⟩ := S2769.Machine.merkleNodeOf_parts ans
  have hq_shr8 : rv64_remu (ans.extractLsb' 128 64) 135#64 >>> (8#64 : Word).toNat = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    have hq := rv64_remu_toNat (ans.extractLsb' 128 64) 135#64 (by decide)
    rw [BitVec.toNat_ushiftRight, hq, Nat.shiftRight_eq_div_pow]
    have : (ans.extractLsb' 128 64).toNat % 135 < 135 := Nat.mod_lt _ (by decide)
    simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega
  refine ⟨_, SafeSteps.of_eq (hst.trans hret) rfl rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change u.getReg .x1 &&& ~~~1#64 = _; rw [hregs .x1 (by decide)]
  · simp [hu, hnmNatS.res, RegFile.get, E.eval, Addr.eval, h12, hm0, hp0]
  · simp only [MachineState.getReg_setPC, hu, SymState.toState_getReg, hnmNatS.res, RegFile.get,
      E.eval, Addr.eval, BinOp.eval, h12, hm8, hm16]
    change (((ans.extractLsb' 64 64 <<< 8) >>> 8) |||
      (rv64_remu (ans.extractLsb' 128 64) 135#64 <<< 56)) = _
    exact hp1.symm
  · simp only [MachineState.getReg_setPC, hu, SymState.toState_getReg, hnmNatS.res, RegFile.get,
      E.eval, Addr.eval, BinOp.eval, h12, hm16, hp2]
    exact hq_shr8
  · intro r hr; rw [MachineState.getReg_setPC]; exact hregs r hr
  · intro a; rw [MachineState.getMem_setPC]; exact SymState.memEq_of_nil hnmNatMemNil s _ a

private def haZeroC : List (BitVec 32) := NAT_CODE_hash_args
shrincs_block haZeroS := symRun {} haZeroC NAT_PC_hash_args 10
private theorem haZeroPres : regFilePreserved [.x5, .x11, .x12] haZeroS.res.st.regs = true := rfl

private def hmmNatC : List (BitVec 32) := NAT_CODE_hash_merge_m.take 12
shrincs_block hmmNatS := symRun {} hmmNatC NAT_PC_hash_merge_m 20
private theorem hmmNatPres : regFilePreserved hashMergeMClob hmmNatS.res.st.regs = true := rfl

theorem hashMergePacket_emu (s : MachineState) (hpc : s.pc = NAT_PC_hash_merge_m)
    (kind layer word1 idx1 idx2 step : Nat) (l r : Node)
    (ha0 : s.getReg .x10 = packHdr0 0 kind layer idx1 idx2 step 0)
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 word1)
    (ha2 : s.getReg .x12 = nodeLo0 l) (ha3 : s.getReg .x13 = nodeLo1 l) (ha4 : s.getReg .x14 = BitVec.ofNat 64 (nodeHiBit l))
    (ha5 : s.getReg .x15 = nodeLo0 r) (ha6 : s.getReg .x16 = nodeLo1 r) (ha7 : s.getReg .x17 = BitVec.ofNat 64 (nodeHiBit r)) :
    let q := wireCircuit 1 le_rfl kind layer word1 idx1 idx2 step [l, r]
    SafeSimRun emuSignImage s (hQuery q) 20
      (fun t ans c =>
        t.pc = s.getReg .x1 &&& ~~~1#64 ∧
        t.getMem ADDR_HOUT = ans.extractLsb' 0 64 ∧
        t.getMem (ADDR_HOUT + 8#64) = ans.extractLsb' 64 64 ∧
        t.getMem (ADDR_HOUT + 16#64) = ans.extractLsb' 128 64 ∧
        t.getMem (ADDR_HOUT + 24#64) = ans.extractLsb' 192 64 ∧
        RegsPreserved hashMergeMClob s t ∧
        MemEqOutside hashBufRange s t ∧
        t.getReg .x5 = 0#64 ∧ t.getReg .x10 = ADDR_HBUF ∧
        t.getReg .x11 = 64#64 ∧ t.getReg .x12 = ADDR_HOUT ∧
        (∀ j < 8, t.getMem (ADDR_HBUF + BitVec.ofNat 64 (8 * j)) =
          S2769.Machine.packet kind layer word1 idx1 idx2 step l r j) ∧
        c = ⟨20, 19 + ORACLE_QUERY_RISCV_CYCLES, 1, 1⟩) := by
  intro q
  have hsub1 : CodeAt emuSignImage NAT_PC_hash_merge_m hmmNatC := by
    simpa [hmmNatC] using CodeAt.sub codeAt_NAT_hash_merge_m 0 12 (by decide)
  have hst1a := symRun_safe_sound hmmNatS hsub1 s hpc (by
    simp [Result.obligsSafe, hmmNatS.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval])
  set u0 := hmmNatS.res.toState s with hu0
  have hu0pc : u0.pc = NAT_PC_hash_args := by simp only [hu0, Result.toState_pc, hmmNatS.res, E.eval]
  have hu0_10 : u0.getReg .x10 = ADDR_HBUF := by simp [hu0, hmmNatS.res, RegFile.get, E.eval, ADDR_HBUF]
  have hu0_6 : u0.getReg .x6 = NAT_PC_hash_merge_m + BitVec.ofNat 64 (4 * 12) := by
    simp only [hu0, Result.toState_getReg, hmmNatS.res, RegFile.get, E.eval]; decide
  have hregs1a : RegsPreserved hashMergeMClob s u0 := SymState.regsPreserved hmmNatPres s _
  have hmem1a : MemEqOutside hashBufRange s u0 := by
    apply SymState.memEqOutside s _
    intro kv hkv a ha
    have h0 := ha (0x1000, 0x1060) (by simp [hashBufRange])
    simp only [hmmNatS.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl <;>
      (intro heq; have := congrArg BitVec.toNat heq; simp [Addr.eval] at this; omega)
  have hst1b := symRun_safe_sound haZeroS codeAt_NAT_hash_args u0 hu0pc (by
    simp [Result.obligsSafe, haZeroS.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, hu0_10, ADDR_HBUF]; decide)
  have hst1 := hst1a.trans hst1b
  set u := haZeroS.res.toState u0 with hu
  have hupc : u.pc = NAT_PC_hash_merge_m + BitVec.ofNat 64 (4 * 12) := by
    simp only [hu, Result.toState_pc, haZeroS.res, E.eval, BinOp.eval, hu0_6]; decide
  have hregs1b : RegsPreserved [.x5, .x11, .x12] u0 u := SymState.regsPreserved haZeroPres u0 _
  have hregs1 : RegsPreserved hashMergeMClob s u := hregs1a.trans hregs1b (fun _ h => h) (by decide)
  have hmem1b : MemEqOutside hashBufRange u0 u := by
    apply SymState.memEqOutside u0 _
    intro kv hkv a ha
    have h0 := ha (0x1000, 0x1060) (by simp [hashBufRange])
    simp only [haZeroS.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl <;>
      (intro heq; have := congrArg BitVec.toNat heq; simp [Addr.eval, E.eval, hu0_10, ADDR_HBUF] at this; omega)
  have hmem1 : MemEqOutside hashBufRange s u := hmem1a.trans hmem1b
  have hf_ec : fetch emuSignImage u = some (.base .ECALL) := by
    rw [CodeAt.fetch_at codeAt_NAT_hash_merge_m 12 0x00000073#32 rfl u hupc, decode_ecall]
  have hu5 : u.getReg .x5 = 0#64 := by simp [hu, haZeroS.res, RegFile.get, E.eval]
  have hu10 : u.getReg .x10 = ADDR_HBUF := (hregs1b .x10 (by decide)).trans hu0_10
  have hu11 : u.getReg .x11 = 64#64 := by simp [hu, haZeroS.res, RegFile.get, E.eval]
  have hu12 : u.getReg .x12 = ADDR_HOUT := by simp [hu, haZeroS.res, RegFile.get, E.eval, BinOp.eval, hu0_10, ADDR_HBUF, ADDR_HOUT]
  have hv : hashArgumentsValid u = true :=
    hashArgumentsValid_of u ADDR_HBUF ADDR_HOUT 1 hu10 hu11 hu12 le_rfl (by decide) (by decide) (by decide) (by decide)
  have buf : ∀ j < 8, u.getMem (ADDR_HBUF + BitVec.ofNat 64 (8 * j)) =
      S2769.Machine.packet kind layer word1 idx1 idx2 step l r j := by
    have hu_lo : ∀ j < 6, u.getMem (ADDR_HBUF + BitVec.ofNat 64 (8 * j)) = u0.getMem (ADDR_HBUF + BitVec.ofNat 64 (8 * j)) := by
      intro j hj
      simp only [hu, Result.toState_getMem, haZeroS.res, memEval, Addr.eval, E.eval, hu0_10, ADDR_HBUF]
      have hne1 : (4096#64 : Word) + BitVec.ofNat 64 (8 * j) ≠ 4096#64 + 56#64 := by interval_cases j <;> decide
      have hne2 : (4096#64 : Word) + BitVec.ofNat 64 (8 * j) ≠ 4096#64 + 48#64 := by interval_cases j <;> decide
      rw [if_neg hne1, if_neg hne2]
    unfold S2769.Machine.packet
    intro j hj
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hu_lo 0 (by decide)]
      simp only [show BitVec.ofNat 64 (8 * 0) = 0#64 from rfl, BitVec.add_zero, ↓reduceIte,
        hu0, Result.toState_getMem, hmmNatS.res, memEval, Addr.eval, E.eval, BinOp.eval,
        ADDR_HBUF, ha0, ha4, ha7]
      exact S2769.Machine.packHdr0_or_pair_hiN kind layer idx1 idx2 step l r
    · rw [hu_lo 1 (by decide)]; simp [hu0, Result.toState_getMem, hmmNatS.res, memEval, Addr.eval, E.eval, ADDR_HBUF, ha1]
    · rw [hu_lo 2 (by decide)]; simp [hu0, Result.toState_getMem, hmmNatS.res, memEval, Addr.eval, E.eval, ADDR_HBUF, ha2, nodesPayloadWord]
    · rw [hu_lo 3 (by decide)]; simp [hu0, Result.toState_getMem, hmmNatS.res, memEval, Addr.eval, E.eval, ADDR_HBUF, ha3, nodesPayloadWord]
    · rw [hu_lo 4 (by decide)]; simp [hu0, Result.toState_getMem, hmmNatS.res, memEval, Addr.eval, E.eval, ADDR_HBUF, ha5, nodesPayloadWord]
    · rw [hu_lo 5 (by decide)]; simp [hu0, Result.toState_getMem, hmmNatS.res, memEval, Addr.eval, E.eval, ADDR_HBUF, ha6, nodesPayloadWord]
    · simp [hu, Result.toState_getMem, haZeroS.res, memEval, Addr.eval, E.eval, hu0_10, ADDR_HBUF, nodesPayloadWord]
    · simp [hu, Result.toState_getMem, haZeroS.res, memEval, Addr.eval, E.eval, hu0_10, ADDR_HBUF, nodesPayloadWord]
  have hq_eq : hashInput u = q := by
    apply hashInput_eq_mkQuery u ADDR_HBUF 1 le_rfl _ hu10 hu11 (by decide) (by decide)
    intro j hj; exact buf j hj
  have hhash := SafeSimRun.of_hash hf_ec hu5 hv
    ⟨Or.inl (by rw [hu10, hu11]; decide), Or.inl (by rw [hu12]; decide)⟩ hq_eq
  have hcomb := (SafeSimRun.steps_then hst1 hhash).then_steps
    (f := fun t => t.setPC (t.getReg .x1 &&& ~~~1#64)) (k := 1) (cyc := 1) (fun t ans c hP _ => by
      obtain ⟨c', ⟨rfl, _⟩, _, _⟩ := hP
      have hpc13 : (writeHash u ans).pc = NAT_PC_hash_merge_m + BitVec.ofNat 64 (4 * 13) := by
        rw [writeHash_pc, hupc, BitVec.add_assoc]; rfl
      exact SafeSteps.of_ret codeAt_NAT_hash_merge_m 13 rfl (writeHash u ans) hpc13)
  refine hcomb.conseq (by simp [hmmNatS.res, haZeroS.res]) ?_
  rintro t ans c ⟨v, c1, ⟨c2, ⟨rfl, rfl⟩, _, rfl⟩, _, rfl, rfl⟩ _
  have hw := writeHash_getMem_words u ans; rw [hu12] at hw
  refine ⟨?_, hw.1, hw.2.1, hw.2.2.1, hw.2.2.2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change (writeHash u ans).getReg .x1 &&& ~~~1#64 = _
    rw [writeHash_getReg, hregs1 .x1 (by decide)]
  · intro r hr; rw [MachineState.getReg_setPC, writeHash_getReg]; exact hregs1 r hr
  · intro a ha
    have h0 : a.toNat < 4096 ∨ 4192 ≤ a.toNat := ha _ (List.mem_singleton.2 rfl)
    rw [MachineState.getMem_setPC,
      writeHash_getMem_ne u ans a
        (by rw [hu12]; rintro rfl; revert h0; decide)
        (by rw [hu12]; rintro rfl; revert h0; decide)
        (by rw [hu12]; rintro rfl; revert h0; decide)
        (by rw [hu12]; rintro rfl; revert h0; decide)]
    exact hmem1 a ha
  · rw [MachineState.getReg_setPC, writeHash_getReg, hu5]
  · rw [MachineState.getReg_setPC, writeHash_getReg, hu10]
  · rw [MachineState.getReg_setPC, writeHash_getReg, hu11]
  · rw [MachineState.getReg_setPC, writeHash_getReg, hu12]
  · intro j hj
    have hne : ∀ k ∈ ([0, 8, 16, 24] : List Nat), ADDR_HBUF + BitVec.ofNat 64 (8 * j) ≠ ADDR_HOUT + BitVec.ofNat 64 k := by
      intro k hk heq; have ht := congrArg BitVec.toNat heq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      simp only [ADDR_HBUF, ADDR_HOUT, BitVec.toNat_add, BitVec.toNat_ofNat] at ht
      rcases hk with rfl | rfl | rfl | rfl <;> omega
    rw [MachineState.getMem_setPC,
      writeHash_getMem_ne u ans _
        (by rw [hu12]; simpa using hne 0 (by simp))
        (by rw [hu12]; exact hne 8 (by simp))
        (by rw [hu12]; exact hne 16 (by simp))
        (by rw [hu12]; exact hne 24 (by simp))]
    exact buf j hj
  · dsimp only [q, wireCircuit]; simp only [ExecCost.add, hmmNatS.res, haZeroS.res, mkQuery_blocks]; decide

end HashNat

/-! ### 2. Native `run_core` (`rc_hdr_shared`, 20w), `run_chain` (`NAT_PC_run_chain`, 43w), and `run_fold` (`5w + 7w`) -/

section RunChainAndFoldNat

private theorem decode_jr_x6_sg : decodeInstruction 0x00030067#32 = some (.base (.JALR .x0 .x6 0#12)) := rfl

private def NAT_CODE_run_core : List (BitVec 32) := (NAT_CODE_run_chain.drop 23).take 20
private abbrev NAT_PC_run_core : Word := NAT_PC_run_chain + BitVec.ofNat 64 (4 * 23)

private theorem codeAt_NAT_run_core : CodeAt emuSignImage NAT_PC_run_core NAT_CODE_run_core := by
  have h := CodeAt.sub codeAt_NAT_run_chain 23 20 (by decide)
  rwa [show (NAT_CODE_run_chain.drop 23).take 20 = NAT_CODE_run_core from rfl] at h

private def rcCorePreC  : List (BitVec 32) := NAT_CODE_run_core.take 6
private def rcCorePostC : List (BitVec 32) := (NAT_CODE_run_core.drop 7).take 12
private def rcChk0C     : List (BitVec 32) := NAT_CODE_run_chain.take 1
private def rcSetA1C    : List (BitVec 32) := (NAT_CODE_run_chain.drop 1).take 8
private def rcSetA2C    : List (BitVec 32) := (NAT_CODE_run_chain.drop 9).take 2
private def rcChk7C     : List (BitVec 32) := (NAT_CODE_run_chain.drop 11).take 1
private def rcSet143C   : List (BitVec 32) := (NAT_CODE_run_chain.drop 12).take 1
private def rcSetBC     : List (BitVec 32) := (NAT_CODE_run_chain.drop 13).take 4
private def rcNextC     : List (BitVec 32) := (NAT_CODE_run_chain.drop 17).take 1
private def rcFinC      : List (BitVec 32) := (NAT_CODE_run_chain.drop 18).take 3
private def rcHdrC      : List (BitVec 32) := (NAT_CODE_run_chain.drop 22).take 1

shrincs_block rcCorePreS  := symRun {} rcCorePreC  0x1000#64 10
shrincs_block rcCorePostS := symRun {} rcCorePostC 0x1000#64 20
shrincs_block rcChk0S     := symRun {} rcChk0C     (NAT_PC_run_chain + BitVec.ofNat 64 (4 * 0)) 4
shrincs_block rcSetA1S    := symRun {} rcSetA1C    (NAT_PC_run_chain + BitVec.ofNat 64 (4 * 1)) 12
shrincs_block rcSetA2S    := symRun {} rcSetA2C    (NAT_PC_run_chain + BitVec.ofNat 64 (4 * 9)) 6
shrincs_block rcChk7S     := symRun {} rcChk7C     (NAT_PC_run_chain + BitVec.ofNat 64 (4 * 11)) 4
shrincs_block rcSet143S   := symRun {} rcSet143C   (NAT_PC_run_chain + BitVec.ofNat 64 (4 * 12)) 4
shrincs_block rcSetBS     := symRun {} rcSetBC     (NAT_PC_run_chain + BitVec.ofNat 64 (4 * 13)) 8
shrincs_block rcNextS     := symRun {} rcNextC     (NAT_PC_run_chain + BitVec.ofNat 64 (4 * 17)) 4
shrincs_block rcFinS      := symRun {} rcFinC      0x1000#64 6
shrincs_block rcHdrS      := symRun {} rcHdrC      (NAT_PC_run_chain + BitVec.ofNat 64 (4 * 22)) 4

private def coreClobN : List Reg := [.x13, .x14, .x16, .x28, .x29, .x30, .x31]

private theorem chainCore_emu (s : MachineState) (hpc : s.pc = NAT_PC_run_core)
    (buf : Word) (hbuf_al : buf.toNat % 8 = 0) (hbuf_hi : buf.toNat + 64 ≤ MEMORY_BYTES)
    (hbuf_safe : buf.toNat + 64 ≤ VM_LO ∨ VM_HI ≤ buf.toNat)
    (hx5 : s.getReg .x5 = 0#64) (hx7 : s.getReg .x7 = (1#64 <<< 33))
    (hx10 : s.getReg .x10 = buf) (hx11 : s.getReg .x11 = 64#64) (hx12 : s.getReg .x12 = ADDR_HOUT)
    (useStep1 : Bool) (hx14 : s.getReg .x14 = BitVec.ofNat 64 (if useStep1 then HI_1 else HI_A))
    (w : Nat → Word)
    (hq : ∀ j < 8,
      (if j = 0 then (s.getReg .x31 ||| (s.getReg .x30 <<< 40)) ||| s.getReg .x13
       else if j = 2 then s.getReg .x28
       else if j = 3 then s.getReg .x29
       else s.getMem (buf + BitVec.ofNat 64 (8 * j))) = w j) :
    SafeSimRun emuSignImage s (hQuery (mkQuery 1 le_rfl w)) 20
      (fun t ans c =>
        let res := if useStep1 then step1NodeOf ans else chainNodeOf ans
        t.pc = s.getReg .x6 &&& ~~~1#64 ∧
        t.getReg .x13 = s.getReg .x13 + (1#64 <<< 33) ∧
        t.getReg .x14 = 135#64 ∧
        t.getReg .x16 = s.getReg .x16 + 0xffffffffffffffff#64 ∧
        NodeRegs t .x28 .x29 .x30 res ∧
        RegsPreserved coreClobN s t ∧
        (∀ a : Word, a ≠ buf → a ≠ buf + 16#64 → a ≠ buf + 24#64 →
          a ≠ ADDR_HOUT → a ≠ ADDR_HOUT + 8#64 → a ≠ ADDR_HOUT + 16#64 → a ≠ ADDR_HOUT + 24#64 →
          t.getMem a = s.getMem a) ∧
        c = ⟨20, 22 + ORACLE_QUERY_RISCV_CYCLES, 1, 1⟩) := by
  have hcode := codeAt_NAT_run_core
  have hsubPre : CodeAt emuSignImage (NAT_PC_run_core + BitVec.ofNat 64 (4 * 0)) rcCorePreC := by
    simpa [rcCorePreC] using CodeAt.sub hcode 0 6 (by decide)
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
  have hstPre := symRun_safe_reloc rcCorePreS (by rfl) hsubPre s (by simpa using hpc) (by
    simp only [Result.obligsSafe, rcCorePreS.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, hx10, BitVec.add_zero, hmem_v0, hmem_v16, hmem_v24, and_self])
  set u1 := rcCorePreS.res.st.toState s (rcCorePreS.res.pc.eval s + ((NAT_PC_run_core + BitVec.ofNat 64 (4 * 0)) - 0x1000#64)) with hu1
  have hu1pc : u1.pc = NAT_PC_run_core + BitVec.ofNat 64 (4 * 6) := by
    simp only [hu1, SymState.toState_pc, rcCorePreS.res, E.eval]; exact bv_reloc_off NAT_PC_run_core _ _ _ rfl
  have hu1_regs : RegsPreserved [.x30, .x31] s u1 := SymState.regsPreserved rfl s _
  have hf_ec : fetch emuSignImage u1 = some (.base .ECALL) := by
    rw [CodeAt.fetch_at hcode 6 0x00000073#32 rfl u1 hu1pc, decode_ecall]
  have hv : hashArgumentsValid u1 = true :=
    hashArgumentsValid_of u1 buf ADDR_HOUT 1
      ((hu1_regs .x10 (by decide)).trans hx10) ((hu1_regs .x11 (by decide)).trans hx11) ((hu1_regs .x12 (by decide)).trans hx12)
      le_rfl hbuf_al (by omega) (by decide) (by decide)
  have hq_u1 : hashInput u1 = mkQuery 1 le_rfl w := by
    apply hashInput_eq_mkQuery u1 buf 1 le_rfl w
      ((hu1_regs .x10 (by decide)).trans hx10) ((hu1_regs .x11 (by decide)).trans hx11) hbuf_al (by omega)
    intro j hj
    rw [← hq j hj]
    have hne : ∀ a b : Nat, a < 8 → b < 8 → a ≠ b → buf + BitVec.ofNat 64 (8 * a) ≠ buf + BitVec.ofNat 64 (8 * b) := by
      intro a b ha hb hab heq
      have := congrArg BitVec.toNat heq
      rw [BitVec.toNat_add, BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
      omega
    have hne0 : ∀ b : Nat, 0 < b → b < 8 → buf ≠ buf + BitVec.ofNat 64 (8 * b) := by
      intro b hb0 hb
      have h := hne 0 b (by omega) hb (by omega)
      rwa [show buf + BitVec.ofNat 64 (8 * 0) = buf from BitVec.add_zero buf] at h
    have hne0' : ∀ a : Nat, 0 < a → a < 8 → buf + BitVec.ofNat 64 (8 * a) ≠ buf := fun a ha0 ha heq =>
      hne0 a ha0 ha heq.symm
    simp only [hu1, SymState.toState_getMem, rcCorePreS.res, memEval, Addr.eval, E.eval, BinOp.eval, hx10, BitVec.add_zero]
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [show buf + BitVec.ofNat 64 (8 * 0) = buf from BitVec.add_zero buf,
          if_neg (hne0 3 (by omega) (by omega)), if_neg (hne0 2 (by omega) (by omega)), if_pos rfl]; rfl
    · rw [if_neg (hne 1 3 (by omega) (by omega) (by omega)),
          if_neg (hne 1 2 (by omega) (by omega) (by omega)),
          if_neg (hne0' 1 (by omega) (by omega))]; rfl
    · rw [if_neg (hne 2 3 (by omega) (by omega) (by omega)), if_pos rfl]; rfl
    · rw [if_pos rfl]; rfl
    · rw [if_neg (hne 4 3 (by omega) (by omega) (by omega)),
          if_neg (hne 4 2 (by omega) (by omega) (by omega)),
          if_neg (hne0' 4 (by omega) (by omega))]; rfl
    · rw [if_neg (hne 5 3 (by omega) (by omega) (by omega)),
          if_neg (hne 5 2 (by omega) (by omega) (by omega)),
          if_neg (hne0' 5 (by omega) (by omega))]; rfl
    · rw [if_neg (hne 6 3 (by omega) (by omega) (by omega)),
          if_neg (hne 6 2 (by omega) (by omega) (by omega)),
          if_neg (hne0' 6 (by omega) (by omega))]; rfl
    · rw [if_neg (hne 7 3 (by omega) (by omega) (by omega)),
          if_neg (hne 7 2 (by omega) (by omega) (by omega)),
          if_neg (hne0' 7 (by omega) (by omega))]; rfl
  have hhash := SafeSimRun.of_hash hf_ec ((hu1_regs .x5 (by decide)).trans hx5) hv
    ⟨by rw [hu1_regs .x10 (by decide), hx10, hu1_regs .x11 (by decide), hx11, show (64#64 : Word).toNat = 64 from rfl]; exact hbuf_safe,
     Or.inl (by rw [hu1_regs .x12 (by decide), hx12]; decide)⟩ hq_u1
  have hsubPost : CodeAt emuSignImage (NAT_PC_run_core + BitVec.ofNat 64 (4 * 7)) rcCorePostC := by
    simpa [rcCorePostC] using CodeAt.sub hcode 7 12 (by decide)
  have hcomb := (SafeSimRun.steps_then hstPre hhash).then_steps
    (f := fun t =>
      let w := rcCorePostS.res.st.toState t (rcCorePostS.res.pc.eval t + ((NAT_PC_run_core + BitVec.ofNat 64 (4 * 7)) - 0x1000#64))
      w.setPC (w.getReg .x6 &&& ~~~1#64))
    (k := rcCorePostS.res.steps + 1) (cyc := rcCorePostS.res.cycles + 1) (fun t ans c hP _ => by
      obtain ⟨c', ⟨rfl, _⟩, _, _⟩ := hP
      have hpc2 : (writeHash u1 ans).pc = NAT_PC_run_core + BitVec.ofNat 64 (4 * 7) := by
        rw [writeHash_pc, hu1pc, BitVec.add_assoc]; rfl
      have hstPost := symRun_safe_reloc rcCorePostS (by rfl) hsubPost (writeHash u1 ans) hpc2 (by
        simp [Result.obligsSafe, rcCorePostS.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval,
          hu1_regs .x12 (by decide), hx12, ADDR_HOUT]; decide)
      set w := rcCorePostS.res.st.toState (writeHash u1 ans) _ with hw
      have hwpc : w.pc = NAT_PC_run_core + BitVec.ofNat 64 (4 * 19) := by
        simp only [hw, SymState.toState_pc, rcCorePostS.res, E.eval]; exact bv_reloc_off NAT_PC_run_core _ _ _ rfl
      have hf_jr : fetch emuSignImage w = some (.base (.JALR .x0 .x6 0#12)) := by
        rw [CodeAt.fetch_at hcode 19 0x00030067#32 rfl w hwpc, decode_jr_x6_sg]
      have hjr : SafeSteps emuSignImage w 1 1 (w.setPC (w.getReg .x6 &&& ~~~1#64)) :=
        SafeSteps.step hf_jr (by simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, MachineState.setReg, signExtend12]) trivial (SafeSteps.refl _)
      exact hstPost.trans hjr)
  refine hcomb.conseq (by simp [rcCorePreS.res, rcCorePostS.res]) ?_
  rintro t ans c ⟨v, c1, ⟨c2, ⟨rfl, rfl⟩, _, rfl⟩, _, rfl, rfl⟩ _
  have hw := writeHash_getMem_words u1 ans; rw [hu1_regs .x12 (by decide), hx12] at hw
  have hregs2 : RegsPreserved coreClobN (writeHash u1 ans)
      (rcCorePostS.res.st.toState (writeHash u1 ans)
        (rcCorePostS.res.pc.eval (writeHash u1 ans) + ((NAT_PC_run_core + BitVec.ofNat 64 (4 * 7)) - 0x1000#64))) :=
    SymState.regsPreserved rfl _ _
  have hregAll : RegsPreserved coreClobN s
      (rcCorePostS.res.st.toState (writeHash u1 ans)
        (rcCorePostS.res.pc.eval (writeHash u1 ans) + ((NAT_PC_run_core + BitVec.ofNat 64 (4 * 7)) - 0x1000#64))) :=
    (hu1_regs.mono (by decide)).trans
      ((writeHash_regsPreserved coreClobN u1 ans).trans hregs2 (fun _ h => h) (fun _ h => h)) (fun _ h => h) (fun _ h => h)
  refine ⟨?_, ?_, ?_, ?_, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · change (rcCorePostS.res.st.toState _ _).getReg .x6 &&& ~~~1#64 = _
    rw [hregAll .x6 (by decide)]
  · simp [rcCorePostS.res, RegFile.get, E.eval, BinOp.eval, writeHash_getReg, hu1_regs .x13 (by decide), hu1_regs .x7 (by decide), hx7]
  · simp [rcCorePostS.res, RegFile.get, E.eval]
  · simp [rcCorePostS.res, RegFile.get, E.eval, BinOp.eval, writeHash_getReg, hu1_regs .x16 (by decide)]
  · simp only [MachineState.getReg_setPC, SymState.toState_getReg, rcCorePostS.res, RegFile.get, E.eval, Addr.eval,
      writeHash_getReg, hu1_regs .x12 (by decide), hx12, hw.1]
    cases useStep1
    · exact (node_c1_parts ans HI_A (by decide) (by decide)).1.symm
    · exact (node_c1_parts ans HI_1 (by decide) (by decide)).1.symm
  · simp only [MachineState.getReg_setPC, SymState.toState_getReg, rcCorePostS.res, RegFile.get, E.eval, Addr.eval, BinOp.eval,
      writeHash_getReg, hu1_regs .x12 (by decide), hx12, hu1_regs .x14 (by decide), hx14, hw.2.1, hw.2.2.1]
    cases useStep1
    · exact (node_c1_parts ans HI_A (by decide) (by decide)).2.1.symm
    · exact (node_c1_parts ans HI_1 (by decide) (by decide)).2.1.symm
  · simp only [MachineState.getReg_setPC, SymState.toState_getReg, rcCorePostS.res, RegFile.get, E.eval, Addr.eval, BinOp.eval,
      writeHash_getReg, hu1_regs .x12 (by decide), hx12, hu1_regs .x14 (by decide), hx14, hw.2.2.1]
    cases useStep1
    · exact (node_c1_parts ans HI_A (by decide) (by decide)).2.2.symm
    · exact (node_c1_parts ans HI_1 (by decide) (by decide)).2.2.symm
  · intro r hr; rw [MachineState.getReg_setPC]; exact hregAll r hr
  · intro a h0 h16 h24 ho0 ho8 ho16 ho24
    rw [MachineState.getMem_setPC, SymState.memEq_of_nil rfl,
      writeHash_getMem_ne u1 ans a (by rw [hu1_regs .x12 (by decide), hx12]; exact ho0)
        (by rw [hu1_regs .x12 (by decide), hx12]; exact ho8)
        (by rw [hu1_regs .x12 (by decide), hx12]; exact ho16)
        (by rw [hu1_regs .x12 (by decide), hx12]; exact ho24)]
    simp only [hu1, SymState.toState_getMem, rcCorePreS.res, memEval, Addr.eval, E.eval, hx10, BitVec.add_zero,
      if_neg h24, if_neg h16, if_neg h0]
  · simp [ExecCost.add, rcCorePreS.res, rcCorePostS.res, mkQuery_blocks]; decide

private theorem runChain_step_emu (kind layer idx1 idx2 word1 start steps : Nat) (useStep1 : Bool) (nd : Node)
    (s : MachineState) (hb : start + (steps + 1) < 128)
    (hpc : s.pc = NAT_PC_run_chain + BitVec.ofNat 64 (4 * 22))
    (h5 : s.getReg .x5 = 0#64) (h6 : s.getReg .x6 = NAT_PC_run_chain + BitVec.ofNat 64 (4 * 17))
    (h7 : s.getReg .x7 = (1#64 <<< 33)) (h10 : s.getReg .x10 = ADDR_HBUF) (h11 : s.getReg .x11 = 64#64) (h12 : s.getReg .x12 = ADDR_HOUT)
    (h13 : s.getReg .x13 = packHdr0 0 kind layer idx1 idx2 start 0)
    (h14 : s.getReg .x14 = BitVec.ofNat 64 (if useStep1 && start == 0 then HI_1 else HI_A))
    (h16 : s.getReg .x16 = BitVec.ofNat 64 (steps + 1))
    (hnd : NodeRegs s .x28 .x29 .x30 nd)
    (hm8 : s.getMem (ADDR_HBUF + 8#64) = BitVec.ofNat 64 word1)
    (hm32 : s.getMem (ADDR_HBUF + 32#64) = 0#64) (hm40 : s.getMem (ADDR_HBUF + 40#64) = 0#64)
    (hm48 : s.getMem (ADDR_HBUF + 48#64) = 0#64) (hm56 : s.getMem (ADDR_HBUF + 56#64) = 0#64) :
    let isS1 := useStep1 && start == 0
    SafeSimRun emuSignImage s (hQuery (wireCircuit 1 le_rfl kind layer word1 idx1 idx2 start [nd])) 22
      (fun t ans c =>
        let nd' := if isS1 then step1NodeOf ans else chainNodeOf ans
        t.pc = NAT_PC_run_chain + BitVec.ofNat 64 (4 * if steps = 0 then 18 else 22) ∧
        t.getReg .x13 = packHdr0 0 kind layer idx1 idx2 (start + 1) 0 ∧
        t.getReg .x14 = BitVec.ofNat 64 (if useStep1 && (start + 1) == 0 then HI_1 else HI_A) ∧
        t.getReg .x16 = BitVec.ofNat 64 steps ∧
        NodeRegs t .x28 .x29 .x30 nd' ∧
        RegsPreserved coreClobN s t ∧
        MemEqOutside hashBufRange s t ∧
        t.getMem (ADDR_HBUF + 8#64) = BitVec.ofNat 64 word1 ∧
        t.getMem (ADDR_HBUF + 32#64) = 0#64 ∧ t.getMem (ADDR_HBUF + 40#64) = 0#64 ∧
        t.getMem (ADDR_HBUF + 48#64) = 0#64 ∧ t.getMem (ADDR_HBUF + 56#64) = 0#64 ∧
        c = ⟨22, 24 + ORACLE_QUERY_RISCV_CYCLES, 1, 1⟩) := by
  intro isS1
  have hstH : SafeSteps emuSignImage s 1 1 (rcHdrS.res.toState s) :=
    symRun_safe_sound rcHdrS (CodeAt.sub codeAt_NAT_run_chain 22 1 (by decide)) s hpc (by simp [Result.obligsSafe, rcHdrS.res, Oblig.allSafe])
  set u := rcHdrS.res.toState s with hu
  have hup : u.pc = NAT_PC_run_core := by simp only [hu, Result.toState_pc, rcHdrS.res, E.eval]; decide
  have hur : RegsPreserved [.x31] s u := SymState.regsPreserved rfl s _
  have hum : ∀ a, u.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have hu31 : u.getReg .x31 = 0#64 := by simp only [hu, Result.toState_getReg, rcHdrS.res, RegFile.get, E.eval]
  have hu_w0 : (u.getReg .x31 ||| (u.getReg .x30 <<< 40)) ||| u.getReg .x13 = packHdr0 0 kind layer idx1 idx2 start (hiMaskOf [nd]) := by
    rw [hu31, BitVec.zero_or, hur .x30 (by decide), hnd.2.2, hur .x13 (by decide), h13, BitVec.or_comm]
    have hh : hiMaskOf [nd] = nodeHiBit nd := by simp [hiMaskOf]
    rw [hh]; exact packHdr0_or_hiMask kind layer idx1 idx2 start (nodeHiBit nd) (by have := nodeHiBit_lt2 nd; omega)
  have hqeq : wireCircuit 1 le_rfl kind layer word1 idx1 idx2 start [nd] =
      mkQuery 1 le_rfl (fun j =>
        if j = 0 then packHdr0 0 kind layer idx1 idx2 start (hiMaskOf [nd])
        else if j = 1 then BitVec.ofNat 64 word1
        else if j = 2 then nodeLo0 nd
        else if j = 3 then nodeLo1 nd
        else 0#64) := by
    unfold wireCircuit; congr 1; funext j
    by_cases h0 : j = 0; · subst h0; simp
    by_cases h1 : j = 1; · subst h1; simp [nodesPayloadWord]
    by_cases h2 : j = 2; · subst h2; simp [nodesPayloadWord]
    by_cases h3 : j = 3; · subst h3; simp [nodesPayloadWord]
    simp [h0, h1, h2, h3, nodesPayloadWord, List.getElem?_eq_none (l := [nd]) (i := (j - 2) / 2) (by simp; omega)]
  rw [hqeq]
  have hcore := chainCore_emu u hup ADDR_HBUF (by decide) (by decide) (Or.inl (by decide))
    ((hur .x5 (by decide)).trans h5) ((hur .x7 (by decide)).trans h7)
    ((hur .x10 (by decide)).trans h10) ((hur .x11 (by decide)).trans h11)
    ((hur .x12 (by decide)).trans h12) isS1 ((hur .x14 (by decide)).trans h14)
    (fun j => if j = 0 then packHdr0 0 kind layer idx1 idx2 start (hiMaskOf [nd])
              else if j = 1 then BitVec.ofNat 64 word1
              else if j = 2 then nodeLo0 nd
              else if j = 3 then nodeLo1 nd
              else 0#64) (by
      intro j hj
      rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 by omega) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hu_w0
      · exact (hum _).trans hm8
      · exact (hur .x28 (by decide)).trans hnd.1
      · exact (hur .x29 (by decide)).trans hnd.2.1
      · exact (hum _).trans hm32
      · exact (hum _).trans hm40
      · exact (hum _).trans hm48
      · exact (hum _).trans hm56)
  have hstep1 := (SafeSimRun.steps_then hstH hcore).then_steps (f := rcNextS.res.toState) (k := 1) (cyc := 1) (fun v ans c hv _ => by
    obtain ⟨c', ⟨vpc, _⟩, _, _⟩ := hv
    have hpc17 : v.pc = NAT_PC_run_chain + BitVec.ofNat 64 (4 * 17) := by
      rw [vpc, hur .x6 (by decide), h6]; decide
    exact symRun_safe_sound rcNextS (CodeAt.sub codeAt_NAT_run_chain 17 1 (by decide)) v hpc17 (by simp [Result.obligsSafe, rcNextS.res, Oblig.allSafe]))
  refine hstep1.conseq (by omega) ?_
  rintro t ans c ⟨v, c1, ⟨c2, ⟨vpc, v13, v14, v16, vnd, vr, vm, rfl⟩, -, rfl⟩, -, rfl, rfl⟩ -
  have htr : ∀ r, (rcNextS.res.toState v).getReg r = v.getReg r := fun r => SymState.regsPreserved (clob := []) rfl v _ r (by simp)
  have htm : ∀ a, (rcNextS.res.toState v).getMem a = v.getMem a := SymState.memEq_of_nil rfl v _
  have hv16 : v.getReg .x16 = BitVec.ofNat 64 steps := by
    rw [v16, hur .x16 (by decide), h16]; exact bv_add_neg_one (by omega)
  have hmem_k : ∀ o : Nat, o = 8 ∨ o = 32 ∨ o = 40 ∨ o = 48 ∨ o = 56 → (rcNextS.res.toState v).getMem (ADDR_HBUF + BitVec.ofNat 64 o) = s.getMem (ADDR_HBUF + BitVec.ofNat 64 o) := by
    intro o ho; rw [htm, vm, hum] <;> (rcases ho with rfl | rfl | rfl | rfl | rfl <;> decide)
  refine ⟨?_, ?_, ?_, (htr .x16).trans hv16, ⟨(htr .x28).trans vnd.1, (htr .x29).trans vnd.2.1, (htr .x30).trans vnd.2.2⟩,
    (hur.trans vr (by decide) (fun _ h => h)).trans (SymState.regsPreserved (clob := []) rfl v _) (fun _ h => h) (by decide), ?_,
    (hmem_k 8 (by omega)).trans hm8, (hmem_k 32 (by omega)).trans hm32, (hmem_k 40 (by omega)).trans hm40,
    (hmem_k 48 (by omega)).trans hm48, (hmem_k 56 (by omega)).trans hm56, ?_⟩
  · simp only [Result.toState_pc, rcNextS.res, E.eval, CmpOp.eval, hv16]
    by_cases h0 : steps = 0
    · subst h0; decide
    · have hne : BitVec.ofNat 64 steps ≠ 0#64 := by
        intro h; have := congrArg BitVec.toNat h; rw [bv_ofNat_toNat_of_lt (by omega)] at this; simp at this; exact h0 this
      simp only [bne_iff_ne, if_pos hne, if_neg h0]; decide
  · rw [htr, v13, hur .x13 (by decide), h13]; exact packHdr0_add_step kind layer idx1 idx2 start (by omega)
  · rw [htr, v14]; simp [HI_A]
  · intro a ha
    have h0 : a.toNat < 4096 ∨ 4192 ≤ a.toNat := ha _ (List.mem_singleton.2 rfl)
    rw [htm, vm a, hum a] <;>
      (rintro rfl; simp only [ADDR_HBUF, ADDR_HOUT, BitVec.toNat_add, BitVec.toNat_ofNat] at h0; omega)
  · dsimp only [ExecCost.add]; simp only [ExecCost.mk.injEq]; refine ⟨trivial, by ring, trivial, trivial⟩

private theorem runChain_loop_emu (kind layer idx1 idx2 word1 : Nat) :
    ∀ (steps start : Nat) (useStep1 : Bool) (nd : Node) (s : MachineState),
      start + steps < 128 →
      s.pc = NAT_PC_run_chain + BitVec.ofNat 64 (4 * if steps = 0 then 18 else 22) →
      s.getReg .x5 = 0#64 → s.getReg .x6 = NAT_PC_run_chain + BitVec.ofNat 64 (4 * 17) →
      s.getReg .x7 = (1#64 <<< 33) → s.getReg .x10 = ADDR_HBUF → s.getReg .x11 = 64#64 → s.getReg .x12 = ADDR_HOUT →
      s.getReg .x13 = packHdr0 0 kind layer idx1 idx2 start 0 →
      s.getReg .x14 = BitVec.ofNat 64 (if useStep1 && start == 0 then HI_1 else HI_A) →
      s.getReg .x16 = BitVec.ofNat 64 steps →
      NodeRegs s .x28 .x29 .x30 nd →
      s.getMem (ADDR_HBUF + 8#64) = BitVec.ofNat 64 word1 →
      s.getMem (ADDR_HBUF + 32#64) = 0#64 → s.getMem (ADDR_HBUF + 40#64) = 0#64 →
      s.getMem (ADDR_HBUF + 48#64) = 0#64 → s.getMem (ADDR_HBUF + 56#64) = 0#64 →
      SafeSimRun emuSignImage s (S2769.Machine.chainIdeal kind layer idx1 idx2 word1 useStep1 start steps nd) (22 * steps)
        (fun t res c =>
          t.pc = NAT_PC_run_chain + BitVec.ofNat 64 (4 * 18) ∧
          t.getReg .x13 = packHdr0 0 kind layer idx1 idx2 (start + steps) 0 ∧
          NodeRegs t .x28 .x29 .x30 res ∧
          RegsPreserved coreClobN s t ∧
          MemEqOutside hashBufRange s t ∧
          c = ⟨22 * steps, (24 + ORACLE_QUERY_RISCV_CYCLES) * steps, steps, steps⟩) := by
  intro steps
  induction steps with
  | zero =>
    intro start useStep1 nd s _ hpc _ _ _ _ _ _ h13 _ _ hnd _ _ _ _ _
    refine (SafeSimRun.of_steps_val nd (SafeSteps.refl s)).conseq (by omega) ?_
    rintro t res c ⟨rfl, rfl, rfl⟩ -
    exact ⟨hpc, h13, hnd, RegsPreserved.refl _ _, MemEqOutside.refl _ _, rfl⟩
  | succ steps ih =>
    intro start useStep1 nd s hb hpc h5 h6 h7 h10 h11 h12 h13 h14 h16 hnd hm8 hm32 hm40 hm48 hm56
    have hst := runChain_step_emu kind layer idx1 idx2 word1 start steps useStep1 nd s hb (by simpa using hpc)
      h5 h6 h7 h10 h11 h12 h13 h14 h16 hnd hm8 hm32 hm40 hm48 hm56
    have hchain_unfold : S2769.Machine.chainIdeal kind layer idx1 idx2 word1 useStep1 start (steps + 1) nd =
        (hQuery (wireCircuit 1 le_rfl kind layer word1 idx1 idx2 start [nd]) >>= fun ans =>
          S2769.Machine.chainIdeal kind layer idx1 idx2 word1 useStep1 (start + 1) steps
            (if useStep1 && start == 0 then step1NodeOf ans else chainNodeOf ans)) := by
      simp [S2769.Machine.chainIdeal]
    rw [hchain_unfold]
    refine (hst.bind (m₂ := 22 * steps)
      (P₂ := fun u _ _ t res c =>
        t.pc = NAT_PC_run_chain + BitVec.ofNat 64 (4 * 18) ∧
        t.getReg .x13 = packHdr0 0 kind layer idx1 idx2 (start + 1 + steps) 0 ∧
        NodeRegs t .x28 .x29 .x30 res ∧
        RegsPreserved coreClobN u t ∧
        MemEqOutside hashBufRange u t ∧
        c = ⟨22 * steps, (24 + ORACLE_QUERY_RISCV_CYCLES) * steps, steps, steps⟩) (by
      rintro u ans c ⟨upc, u13, u14, u16, und, ur, um, um8, um32, um40, um48, um56, rfl⟩ -
      exact ih (start + 1) useStep1 (if useStep1 && start == 0 then step1NodeOf ans else chainNodeOf ans) u (by omega) upc
        ((ur .x5 (by decide)).trans h5) ((ur .x6 (by decide)).trans h6) ((ur .x7 (by decide)).trans h7)
        ((ur .x10 (by decide)).trans h10) ((ur .x11 (by decide)).trans h11) ((ur .x12 (by decide)).trans h12)
        u13 u14 u16 und um8 um32 um40 um48 um56)).conseq (by omega) ?_
    rintro t res c ⟨u, ans, c1, c2, ⟨_, _, _, _, _, ur, um, _, _, _, _, _, rfl⟩, -, ⟨tpc, t13, tnd, tr, tm, rfl⟩, -, rfl⟩ -
    refine ⟨tpc, by rw [t13]; congr 1; omega, tnd, ur.trans tr (fun _ h => h) (fun _ h => h), um.trans tm, ?_⟩
    dsimp only [ExecCost.add]; simp only [ExecCost.mk.injEq]; refine ⟨by omega, by ring, by omega, by omega⟩

def runChainNatClob : List Reg := [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x16, .x28, .x29, .x30, .x31]

theorem runChain_emu_gen (s : MachineState) (hpc : s.pc = NAT_PC_run_chain)
    (kind layer idx1 idx2 word1 baseStep start steps : Nat) (useStep1 : Bool) (nd : Node)
    (hdisj : baseStep = 0 ∨ start = 0) (hno_s1 : baseStep ≠ 0 → useStep1 = false)
    (hbound : baseStep + start + steps < 128)
    (ha0 : s.getReg .x10 = nodeLo0 nd) (ha1 : s.getReg .x11 = nodeLo1 nd) (ha2 : s.getReg .x12 = BitVec.ofNat 64 (nodeHiBit nd))
    (ha3 : s.getReg .x13 = packHdr0 0 kind layer idx1 idx2 baseStep 0) (ha4 : s.getReg .x14 = BitVec.ofNat 64 word1)
    (ha5 : s.getReg .x15 = BitVec.ofNat 64 start) (ha6 : s.getReg .x16 = BitVec.ofNat 64 steps)
    (ha7 : s.getReg .x17 = if useStep1 then 1#64 else 0#64) :
    SafeSimRun emuSignImage s (S2769.Machine.chainIdeal kind layer idx1 idx2 word1 useStep1 (baseStep + start) steps nd) (27 + 22 * steps)
      (fun t res c =>
        t.pc = s.getReg .x1 &&& ~~~1#64 ∧
        t.getReg .x10 = nodeLo0 res ∧ t.getReg .x11 = nodeLo1 res ∧ t.getReg .x12 = BitVec.ofNat 64 (nodeHiBit res) ∧
        ((steps ≠ 0 ∨ start = 0) → t.getReg .x13 = packHdr0 0 kind layer idx1 idx2 (baseStep + start + steps) 0) ∧
        RegsPreserved runChainNatClob s t ∧ MemEqOutside hashBufRange s t ∧
        c.steps ≤ 27 + 22 * steps ∧ c.cycles ≤ 27 + (24 + ORACLE_QUERY_RISCV_CYCLES) * steps ∧
        c.blocks = steps ∧ c.calls = steps) := by
  have hst0 : SafeSteps emuSignImage s 1 1 (rcChk0S.res.toState s) :=
    symRun_safe_sound rcChk0S (CodeAt.sub codeAt_NAT_run_chain 0 1 (by decide)) s (by simpa using hpc) (by simp [Result.obligsSafe, rcChk0S.res, Oblig.allSafe])
  set s1 := rcChk0S.res.toState s with hs1
  have hr1 : ∀ r, s1.getReg r = s.getReg r := fun r => SymState.regsPreserved (clob := []) rfl s _ r (by simp)
  have hm1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  cases steps with
  | zero =>
    have hp1 : s1.pc = NAT_PC_run_chain + BitVec.ofNat 64 (4 * 21) := by
      simp only [hs1, Result.toState_pc, rcChk0S.res, E.eval, CmpOp.eval, ha6]; decide
    have hret := SafeSteps.of_ret codeAt_NAT_run_chain 21 rfl s1 hp1
    refine (SafeSimRun.of_steps_val nd (hst0.trans hret)).conseq (by omega) ?_
    rintro t res c ⟨rfl, rfl, rfl⟩ -
    refine ⟨by change s1.getReg .x1 &&& ~~~1#64 = _; rw [hr1],
      (MachineState.getReg_setPC).trans ((hr1 .x10).trans ha0),
      (MachineState.getReg_setPC).trans ((hr1 .x11).trans ha1),
      (MachineState.getReg_setPC).trans ((hr1 .x12).trans ha2),
      fun h0 => by
        rcases h0 with hne0 | rfl
        · exact absurd rfl hne0
        · simpa only [Nat.add_zero] using (MachineState.getReg_setPC).trans ((hr1 .x13).trans ha3),
      fun r _ => MachineState.getReg_setPC.trans (hr1 r),
      fun a _ => MachineState.getMem_setPC.trans (hm1 a), by decide, by decide, rfl, rfl⟩
  | succ steps' =>
    have hne : BitVec.ofNat 64 (steps' + 1) ≠ 0#64 := by
      intro h; have := congrArg BitVec.toNat h; rw [bv_ofNat_toNat_of_lt (by omega)] at this; simp at this
    have hp1 : s1.pc = NAT_PC_run_chain + BitVec.ofNat 64 (4 * 1) := by
      simp only [hs1, Result.toState_pc, rcChk0S.res, E.eval, CmpOp.eval, ha6, beq_iff_eq, if_neg hne]; decide
    have hstA1 : SafeSteps emuSignImage s1 8 8 (rcSetA1S.res.toState s1) :=
      symRun_safe_sound rcSetA1S (CodeAt.sub codeAt_NAT_run_chain 1 8 (by decide)) s1 hp1 (by
        simp [Result.obligsSafe, rcSetA1S.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval])
    set s1a := rcSetA1S.res.toState s1 with hs1a
    have hr1a : RegsPreserved [.x6, .x10, .x28, .x29, .x30] s1 s1a := SymState.regsPreserved rfl s1 _
    have hs1a_pc : s1a.pc = NAT_PC_hash_args := by simp only [hs1a, Result.toState_pc, rcSetA1S.res, E.eval]
    have hs1a_10 : s1a.getReg .x10 = ADDR_HBUF := by simp [hs1a, rcSetA1S.res, RegFile.get, E.eval, ADDR_HBUF]
    have hs1a_6 : s1a.getReg .x6 = NAT_PC_run_chain + BitVec.ofNat 64 (4 * 9) := by
      simp only [hs1a, Result.toState_getReg, rcSetA1S.res, RegFile.get, E.eval]; decide
    have hstA_ha : SafeSteps emuSignImage s1a 6 6 (haZeroS.res.toState s1a) :=
      symRun_safe_sound haZeroS codeAt_NAT_hash_args s1a hs1a_pc (by
        simp [Result.obligsSafe, haZeroS.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, hs1a_10, ADDR_HBUF]; decide)
    set s1b := haZeroS.res.toState s1a with hs1b
    have hr1b : RegsPreserved [.x5, .x11, .x12] s1a s1b := SymState.regsPreserved haZeroPres s1a _
    have hs1b_pc : s1b.pc = NAT_PC_run_chain + BitVec.ofNat 64 (4 * 9) := by
      simp only [hs1b, Result.toState_pc, haZeroS.res, E.eval, BinOp.eval, hs1a_6]; decide
    have hstA2 : SafeSteps emuSignImage s1b 2 2 (rcSetA2S.res.toState s1b) :=
      symRun_safe_sound rcSetA2S (CodeAt.sub codeAt_NAT_run_chain 9 2 (by decide)) s1b hs1b_pc (by
        simp [Result.obligsSafe, rcSetA2S.res, Oblig.allSafe])
    have hstA : SafeSteps emuSignImage s1 16 16 (rcSetA2S.res.toState s1b) := (hstA1.trans hstA_ha).trans hstA2
    set s2 := rcSetA2S.res.toState s1b with hs2
    have hr2c : RegsPreserved [.x14] s1b s2 := SymState.regsPreserved rfl s1b _
    have hr2 : RegsPreserved [.x5, .x6, .x10, .x11, .x12, .x14, .x28, .x29, .x30] s1 s2 :=
      (hr1a.trans hr1b (by decide) (by decide)).trans hr2c (fun _ h => h) (by decide)
    have hm1a_out : MemEqOutside hashBufRange s1 s1a := fun a ha => by
      have h0 : a.toNat < 4096 ∨ 4192 ≤ a.toNat := ha _ (List.mem_singleton.2 rfl)
      have hne' : ∀ c : Word, 4096 ≤ c.toNat → c.toNat < 4192 → a ≠ c := fun c h1 h2 heq => by subst heq; omega
      simp only [hs1a, Result.toState_getMem, rcSetA1S.res, memEval, Addr.eval, E.eval,
        hne' 4136#64 (by decide) (by decide), hne' 4128#64 (by decide) (by decide),
        hne' 4104#64 (by decide) (by decide), ↓reduceIte]
    have hm1b_out : MemEqOutside hashBufRange s1a s1b := fun a ha => by
      have h0 : a.toNat < 4096 ∨ 4192 ≤ a.toNat := ha _ (List.mem_singleton.2 rfl)
      have hne' : ∀ c : Word, 4096 ≤ c.toNat → c.toNat < 4192 → a ≠ c := fun c h1 h2 heq => by subst heq; omega
      simp only [hs1b, Result.toState_getMem, haZeroS.res, memEval, Addr.eval, E.eval, hs1a_10, ADDR_HBUF,
        show (4096#64 : Word) + 56#64 = 4152#64 from rfl, show (4096#64 : Word) + 48#64 = 4144#64 from rfl,
        hne' 4152#64 (by decide) (by decide), hne' 4144#64 (by decide) (by decide), ↓reduceIte]
    have hm2_eq : ∀ a, s2.getMem a = s1b.getMem a := SymState.memEq_of_nil rfl s1b _
    have hm2_out : MemEqOutside hashBufRange s1 s2 := fun a ha => by rw [hm2_eq, hm1b_out a ha, hm1a_out a ha]
    have hmid : ∃ s3 k3, k3 ≤ 2 ∧ SafeSteps emuSignImage s2 k3 k3 s3 ∧
        s3.pc = NAT_PC_run_chain + BitVec.ofNat 64 (4 * 13) ∧
        s3.getReg .x14 = BitVec.ofNat 64 (if useStep1 && (baseStep + start) == 0 then HI_1 else HI_A) ∧
        RegsPreserved [.x14] s2 s3 ∧ (∀ a, s3.getMem a = s2.getMem a) := by
      have h2_14 : s2.getReg .x14 = BitVec.ofNat 64 HI_A := rfl
      have h1b_15 : s1b.getReg .x15 = BitVec.ofNat 64 start :=
        (hr1b .x15 (by decide)).trans ((hr1a .x15 (by decide)).trans ((hr1 .x15).trans ha5))
      by_cases hst0' : start = 0
      · have hp2 : s2.pc = NAT_PC_run_chain + BitVec.ofNat 64 (4 * 11) := by
          simp only [hs2, Result.toState_pc, rcSetA2S.res, E.eval, CmpOp.eval, h1b_15, hst0']; decide
        have hst7 : SafeSteps emuSignImage s2 1 1 (rcChk7S.res.toState s2) :=
          symRun_safe_sound rcChk7S (CodeAt.sub codeAt_NAT_run_chain 11 1 (by decide)) s2 hp2 (by simp [Result.obligsSafe, rcChk7S.res, Oblig.allSafe])
        set s2b := rcChk7S.res.toState s2
        have hr2b : ∀ r, s2b.getReg r = s2.getReg r := fun r => SymState.regsPreserved (clob := []) rfl s2 _ r (by simp)
        have hm2b : ∀ a, s2b.getMem a = s2.getMem a := SymState.memEq_of_nil rfl s2 _
        cases huse : useStep1
        · refine ⟨s2b, 1, by decide, hst7, ?_, by rw [hr2b, h2_14]; rfl, fun r _ => hr2b r, hm2b⟩
          simp only [s2b, Result.toState_pc, rcChk7S.res, E.eval, CmpOp.eval, hr2 .x17 (by decide), hr1, ha7, huse]; decide
        · have hb0 : baseStep = 0 := by
            by_contra hne0; have := hno_s1 hne0; rw [huse] at this; cases this
          have hp2b : s2b.pc = NAT_PC_run_chain + BitVec.ofNat 64 (4 * 12) := by
            simp only [s2b, Result.toState_pc, rcChk7S.res, E.eval, CmpOp.eval, hr2 .x17 (by decide), hr1, ha7, huse]; decide
          have hst143 : SafeSteps emuSignImage s2b 1 1 (rcSet143S.res.toState s2b) :=
            symRun_safe_sound rcSet143S (CodeAt.sub codeAt_NAT_run_chain 12 1 (by decide)) s2b hp2b (by simp [Result.obligsSafe, rcSet143S.res, Oblig.allSafe])
          refine ⟨_, 2, le_rfl, hst7.trans hst143, by simp only [Result.toState_pc, rcSet143S.res, E.eval]; decide,
            by rw [hb0, hst0']; rfl,
            fun r hr => (SymState.regsPreserved (clob := [.x14]) rfl s2b _ r hr).trans (hr2b r),
            fun a => (SymState.memEq_of_nil rfl s2b _ a).trans (hm2b a)⟩
      · have hne_st : BitVec.ofNat 64 start ≠ 0#64 := by
          intro h; have := congrArg BitVec.toNat h; rw [bv_ofNat_toNat_of_lt (by omega)] at this; exact hst0' this
        refine ⟨s2, 0, by decide, SafeSteps.refl s2, ?_, ?_, RegsPreserved.refl _ _, fun _ => rfl⟩
        · simp only [hs2, Result.toState_pc, rcSetA2S.res, E.eval, CmpOp.eval, h1b_15, bne_iff_ne, if_pos hne_st]; decide
        · rw [h2_14]; simp [show (baseStep + start == 0) = false by simp; omega]
    obtain ⟨s3, k3, hk3, hst3, hp3, h3_14, hr3, hm3⟩ := hmid
    have hstB : SafeSteps emuSignImage s3 4 4 (rcSetBS.res.toState s3) :=
      symRun_safe_sound rcSetBS (CodeAt.sub codeAt_NAT_run_chain 13 4 (by decide)) s3 hp3 (by simp [Result.obligsSafe, rcSetBS.res, Oblig.allSafe])
    set s4 := rcSetBS.res.toState s3 with hs4
    have hr4 : RegsPreserved [.x6, .x7, .x13] s3 s4 := SymState.regsPreserved rfl s3 _
    have hm4 : ∀ a, s4.getMem a = s3.getMem a := SymState.memEq_of_nil rfl s3 _
    have hr_all : RegsPreserved runChainNatClob s s4 :=
      ((show RegsPreserved runChainNatClob s s1 from fun r _ => hr1 r).trans
        (hr2.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
        ((hr3.mono (by decide)).trans (hr4.mono (by decide)) (fun _ h => h) (fun _ h => h)) (fun _ h => h) (fun _ h => h)
    have hm_all : MemEqOutside hashBufRange s s4 := fun a ha => by rw [hm4, hm3, hm2_out a ha, hm1]
    have hs2_5 : s2.getReg .x5 = 0#64 := (hr2c .x5 (by decide)).trans (by simp [hs1b, haZeroS.res, RegFile.get, E.eval])
    have hs2_10 : s2.getReg .x10 = ADDR_HBUF := (hr2c .x10 (by decide)).trans ((hr1b .x10 (by decide)).trans hs1a_10)
    have hs2_11 : s2.getReg .x11 = 64#64 := (hr2c .x11 (by decide)).trans (by simp [hs1b, haZeroS.res, RegFile.get, E.eval])
    have hs2_12 : s2.getReg .x12 = ADDR_HOUT := (hr2c .x12 (by decide)).trans (by simp [hs1b, haZeroS.res, RegFile.get, E.eval, BinOp.eval, hs1a_10, ADDR_HBUF, ADDR_HOUT])
    have hs2_28 : s2.getReg .x28 = nodeLo0 nd := (hr2c .x28 (by decide)).trans ((hr1b .x28 (by decide)).trans (by simp [hs1a, rcSetA1S.res, RegFile.get, E.eval, BinOp.eval, hr1, ha0]))
    have hs2_29 : s2.getReg .x29 = nodeLo1 nd := (hr2c .x29 (by decide)).trans ((hr1b .x29 (by decide)).trans (by simp [hs1a, rcSetA1S.res, RegFile.get, E.eval, BinOp.eval, hr1, ha1]))
    have hs2_30 : s2.getReg .x30 = BitVec.ofNat 64 (nodeHiBit nd) := (hr2c .x30 (by decide)).trans ((hr1b .x30 (by decide)).trans (by simp [hs1a, rcSetA1S.res, RegFile.get, E.eval, BinOp.eval, hr1, ha2]))
    have hloop := runChain_loop_emu kind layer idx1 idx2 word1 (steps' + 1) (baseStep + start) useStep1 nd s4 hbound
      (by simp only [hs4, Result.toState_pc, rcSetBS.res, E.eval, Nat.add_one_ne_zero, ↓reduceIte]; decide)
      ((hr4 .x5 (by decide)).trans ((hr3 .x5 (by decide)).trans hs2_5))
      (by simp only [hs4, Result.toState_getReg, rcSetBS.res, RegFile.get, E.eval]; decide)
      (by simp only [hs4, Result.toState_getReg, rcSetBS.res, RegFile.get, E.eval, BinOp.eval, hr3 .x11 (by decide), hs2_11]
          change (64#64 : Word) <<< ((27#64 : Word).toNat % 64) = _; decide)
      ((hr4 .x10 (by decide)).trans ((hr3 .x10 (by decide)).trans hs2_10))
      ((hr4 .x11 (by decide)).trans ((hr3 .x11 (by decide)).trans hs2_11))
      ((hr4 .x12 (by decide)).trans ((hr3 .x12 (by decide)).trans hs2_12))
      (by simp only [hs4, Result.toState_getReg, rcSetBS.res, RegFile.get, E.eval, BinOp.eval,
            hr3 .x13 (by decide), hr2 .x13 (by decide), hr1, ha3, hr3 .x15 (by decide), hr2 .x15 (by decide), ha5]
          rcases hdisj with rfl | rfl
          · simp only [Nat.zero_add]; exact packHdr0_or_step kind layer idx1 idx2 start (by omega)
          · simp only [Nat.add_zero, show (BitVec.ofNat 64 0 <<< ((33#64 : Word).toNat % 64)) = 0#64 from by decide, BitVec.or_zero])
      ((hr4 .x14 (by decide)).trans h3_14)
      (by rw [hr4 .x16 (by decide), hr3 .x16 (by decide), hr2 .x16 (by decide), hr1, ha6])
      ⟨(hr4 .x28 (by decide)).trans ((hr3 .x28 (by decide)).trans hs2_28),
       (hr4 .x29 (by decide)).trans ((hr3 .x29 (by decide)).trans hs2_29),
       (hr4 .x30 (by decide)).trans ((hr3 .x30 (by decide)).trans hs2_30)⟩
      (by rw [hm4, hm3, hm2_eq]
          simp only [hs1b, Result.toState_getMem, haZeroS.res, memEval, Addr.eval, E.eval, hs1a_10, ADDR_HBUF]
          simp [hs1a, Result.toState_getMem, rcSetA1S.res, memEval, Addr.eval, E.eval, hr1, ha4, ADDR_HBUF])
      (by rw [hm4, hm3, hm2_eq]
          simp only [hs1b, Result.toState_getMem, haZeroS.res, memEval, Addr.eval, E.eval, hs1a_10, ADDR_HBUF]
          simp [hs1a, Result.toState_getMem, rcSetA1S.res, memEval, Addr.eval, E.eval, ADDR_HBUF])
      (by rw [hm4, hm3, hm2_eq]
          simp only [hs1b, Result.toState_getMem, haZeroS.res, memEval, Addr.eval, E.eval, hs1a_10, ADDR_HBUF]
          simp [hs1a, Result.toState_getMem, rcSetA1S.res, memEval, Addr.eval, E.eval, ADDR_HBUF])
      (by rw [hm4, hm3, hm2_eq]; simp [hs1b, Result.toState_getMem, haZeroS.res, memEval, Addr.eval, E.eval, hs1a_10, ADDR_HBUF])
      (by rw [hm4, hm3, hm2_eq]; simp [hs1b, Result.toState_getMem, haZeroS.res, memEval, Addr.eval, E.eval, hs1a_10, ADDR_HBUF])
    have hpre : SafeSteps emuSignImage s (21 + k3) (21 + k3) s4 :=
      (((hst0.trans hstA).trans hst3).trans hstB).of_eq (by omega) (by omega)
    have hfull := (SafeSimRun.steps_then hpre hloop).then_steps_var (M := 4) (Q := fun t res c =>
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10 = nodeLo0 res ∧ t.getReg .x11 = nodeLo1 res ∧ t.getReg .x12 = BitVec.ofNat 64 (nodeHiBit res) ∧
      ((steps' + 1 ≠ 0 ∨ start = 0) → t.getReg .x13 = packHdr0 0 kind layer idx1 idx2 (baseStep + start + (steps' + 1)) 0) ∧
      RegsPreserved runChainNatClob s t ∧ MemEqOutside hashBufRange s t ∧
      c.steps ≤ 27 + 22 * (steps' + 1) ∧ c.cycles ≤ 27 + (24 + ORACLE_QUERY_RISCV_CYCLES) * (steps' + 1) ∧
      c.blocks = steps' + 1 ∧ c.calls = steps' + 1) (by
        rintro t res c ⟨c', ⟨tpc, t13, tnd, tr, tm, rfl⟩, -, rfl⟩ -
        have hst5 := symRun_safe_reloc rcFinS (by rfl) (show CodeAt emuSignImage _ rcFinC by
          simpa [rcFinC] using CodeAt.sub codeAt_NAT_run_chain 18 3 (by decide)) t tpc (by simp [Result.obligsSafe, rcFinS.res, Oblig.allSafe])
        set f := rcFinS.res.st.toState t (rcFinS.res.pc.eval t + ((NAT_PC_run_chain + BitVec.ofNat 64 (4 * 18)) - 0x1000#64)) with hf
        have hfpc : f.pc = NAT_PC_run_chain + BitVec.ofNat 64 (4 * 21) := by
          simp only [hf, SymState.toState_pc, rcFinS.res, E.eval]; exact bv_reloc_off NAT_PC_run_chain _ _ _ rfl
        have hfr : RegsPreserved [.x10, .x11, .x12] t f := SymState.regsPreserved rfl t _
        have hfm : ∀ a, f.getMem a = t.getMem a := SymState.memEq_of_nil rfl t _
        have hall : RegsPreserved runChainNatClob s f := (hr_all.trans (tr.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans (hfr.mono (by decide)) (fun _ h => h) (fun _ h => h)
        refine ⟨4, 4, _, le_rfl, hst5.trans (SafeSteps.of_ret codeAt_NAT_run_chain 21 rfl f hfpc), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · change f.getReg .x1 &&& ~~~1#64 = _; rw [hall .x1 (by decide)]
        · rw [MachineState.getReg_setPC]; simp only [hf, SymState.toState_getReg, rcFinS.res, RegFile.get, E.eval]; exact tnd.1
        · rw [MachineState.getReg_setPC]; simp only [hf, SymState.toState_getReg, rcFinS.res, RegFile.get, E.eval]; exact tnd.2.1
        · rw [MachineState.getReg_setPC]; simp only [hf, SymState.toState_getReg, rcFinS.res, RegFile.get, E.eval]; exact tnd.2.2
        · intro _; rw [MachineState.getReg_setPC, hfr .x13 (by decide)]; exact t13
        · intro r hr; rw [MachineState.getReg_setPC]; exact hall r hr
        · intro a ha; rw [MachineState.getMem_setPC, hfm, tm a ha, hm_all a ha]
        · simp only [ExecCost.add]; omega
        · simp only [ExecCost.add]; omega
        · simp only [ExecCost.add]; omega
        · simp only [ExecCost.add]; omega)
    exact hfull.conseq (by omega) fun _ _ _ h _ => h

theorem runChain_emu (s : MachineState) (hpc : s.pc = NAT_PC_run_chain)
    (kind layer idx1 idx2 word1 start steps : Nat) (useStep1 : Bool) (nd : Node)
    (hbound : start + steps < 128)
    (ha0 : s.getReg .x10 = nodeLo0 nd) (ha1 : s.getReg .x11 = nodeLo1 nd) (ha2 : s.getReg .x12 = BitVec.ofNat 64 (nodeHiBit nd))
    (ha3 : s.getReg .x13 = packHdr0 0 kind layer idx1 idx2 0 0) (ha4 : s.getReg .x14 = BitVec.ofNat 64 word1)
    (ha5 : s.getReg .x15 = BitVec.ofNat 64 start) (ha6 : s.getReg .x16 = BitVec.ofNat 64 steps)
    (ha7 : s.getReg .x17 = if useStep1 then 1#64 else 0#64) :
    SafeSimRun emuSignImage s (S2769.Machine.chainIdeal kind layer idx1 idx2 word1 useStep1 start steps nd) (27 + 22 * steps)
      (fun t res c =>
        t.pc = s.getReg .x1 &&& ~~~1#64 ∧
        t.getReg .x10 = nodeLo0 res ∧ t.getReg .x11 = nodeLo1 res ∧ t.getReg .x12 = BitVec.ofNat 64 (nodeHiBit res) ∧
        RegsPreserved runChainNatClob s t ∧ MemEqOutside hashBufRange s t ∧
        c.steps ≤ 27 + 22 * steps ∧ c.cycles ≤ 27 + (24 + ORACLE_QUERY_RISCV_CYCLES) * steps ∧
        c.blocks = steps ∧ c.calls = steps) := by
  have h := runChain_emu_gen s hpc kind layer idx1 idx2 word1 0 start steps useStep1 nd
    (Or.inl rfl) (fun h => absurd rfl h) (by omega) ha0 ha1 ha2 ha3 ha4 ha5 ha6 ha7
  simpa only [Nat.zero_add] using h.conseq le_rfl fun _ _ _ ⟨h1, h2, h3, h4, _, h5, h6, h7, h8, h9, h10⟩ _ =>
    ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩

theorem foNat_sg (l : Nat) (hl : l < 4) : (htL l = 21 ∧ foldA l = 18 ∧ foldM l = 9 ∧ htW l = 54 ∧ l % 2 = 0) ∨ (htL l = 22 ∧ foldA l = 19 ∧ foldM l = 10 ∧ htW l = 43 ∧ l % 2 = 1) := by
  interval_cases l <;> decide

def PB_sg (s : MachineState) (tree : Nat) (es : List Node) (p : Nat) : Prop :=
  s.getMem (BitVec.ofNat 64 (pairA p)) = BitVec.ofNat 64 ((nodeHiBit (pairOf es p).1 + 2 * nodeHiBit (pairOf es p).2) * 2 ^ 41) ∧
  s.getMem (BitVec.ofNat 64 (pairA p + 16)) = BitVec.ofNat 64 tree ∧
  s.getMem (BitVec.ofNat 64 (pairA p + 40)) = nodeLo0 (pairOf es p).1 ∧ s.getMem (BitVec.ofNat 64 (pairA p + 48)) = nodeLo1 (pairOf es p).1 ∧
  s.getMem (BitVec.ofNat 64 (pairA p + 56)) = nodeLo0 (pairOf es p).2 ∧ s.getMem (BitVec.ofNat 64 (pairA p + 64)) = nodeLo1 (pairOf es p).2

theorem PB_sg.frame {s t : MachineState} {tree : Nat} {es : List Node} {p : Nat} (h : PB_sg s tree es p)
    (hm : ∀ d, d = 0 ∨ d = 16 ∨ d = 40 ∨ d = 48 ∨ d = 56 ∨ d = 64 → t.getMem (BitVec.ofNat 64 (pairA p + d)) = s.getMem (BitVec.ofNat 64 (pairA p + d))) : PB_sg t tree es p := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := h
  exact ⟨(hm 0 (by omega)).trans h0, (hm 16 (by omega)).trans h1, (hm 40 (by omega)).trans h2, (hm 48 (by omega)).trans h3, (hm 56 (by omega)).trans h4, (hm 64 (by omega)).trans h5⟩

structure LoopStNat (s : MachineState) (l tree lf c st n : Nat) (x : Node) (es : List Node) : Prop where
  h5 : s.getReg .x5 = 0#64
  h7 : s.getReg .x7 = 1#64 <<< 33
  h10 : 0 < n → s.getReg .x10 = BitVec.ofNat 64 (pairA (foldIx l c st) + 8)
  h11 : s.getReg .x11 = 64#64
  h12 : s.getReg .x12 = ADDR_HOUT
  h13 : s.getReg .x13 = packHdr0 0 KIND_F_HT l lf c st 0
  h14 : s.getReg .x14 = 135#64
  h15 : s.getReg .x15 = BitVec.ofNat 64 (72 * foldM l)
  h16 : s.getReg .x16 = BitVec.ofNat 64 n
  h17 : s.getReg .x17 = 13832#64
  node : NodeRegs s .x28 .x29 .x30 x
  blk : ∀ p < foldM l, PB_sg s tree es p

private def rfPreN : List (BitVec 32) := NAT_CODE_run_fold_lp.take 2
private def rfCmpN : List (BitVec 32) := NAT_CODE_run_fold_lp.drop 2 |>.take 1
private def rfAddN : List (BitVec 32) := NAT_CODE_run_fold_lp.drop 3 |>.take 1
private def rfEndN : List (BitVec 32) := NAT_CODE_run_fold_lp.drop 4 |>.take 2
private def rfJmpN : List (BitVec 32) := NAT_CODE_run_fold_lp.drop 6 |>.take 1

shrincs_block rfPreNS := symRun {} rfPreN (NAT_PC_run_fold_lp + BitVec.ofNat 64 (4 * 0)) 6
shrincs_block rfCmpNS := symRun {} rfCmpN 0x1000#64 4
shrincs_block rfAddNS := symRun {} rfAddN 0x1000#64 4
shrincs_block rfEndNS := symRun {} rfEndN 0x1000#64 4
shrincs_block rfJmpNS := symRun {} rfJmpN (NAT_PC_run_fold_lp + BitVec.ofNat 64 (4 * 6)) 4

private def lpClobN : List Reg := [.x6, .x10, .x13, .x14, .x16, .x28, .x29, .x30, .x31]
private abbrev foldRngN : List (Nat × Nat) := [(0x1000, 0x1060), (0x3600, 0x38d0)]

private theorem fold_bits_n (a b c : Nat) (ha : a < 2) (hb : b < 2) (hc : c < 2) :
    (BitVec.ofNat 64 ((b + 2 * c) * 2 ^ 41) ||| (BitVec.ofNat 64 a <<< 40) : Word) = BitVec.ofNat 64 (a + 2 * b + 4 * c) <<< 40 := by
  interval_cases a <;> interval_cases b <;> interval_cases c <;> decide

private theorem fold_hdr_n (K l lf c st : Nat) (x y z : Node) :
    ((BitVec.ofNat 64 ((nodeHiBit y + 2 * nodeHiBit z) * 2 ^ 41) ||| (BitVec.ofNat 64 (nodeHiBit x) <<< 40)) ||| packHdr0 0 K l lf c st 0 : Word) = packHdr0 0 K l lf c st (hiMaskOf [x, y, z]) := by
  have hm : hiMaskOf [x, y, z] = nodeHiBit x + 2 * nodeHiBit y + 4 * nodeHiBit z := by simp [hiMaskOf]; ring
  have hx := nodeHiBit_lt2 x
  have hy := nodeHiBit_lt2 y
  have hz := nodeHiBit_lt2 z
  rw [hm, fold_bits_n _ _ _ hx hy hz, BitVec.or_comm]
  exact packHdr0_or_hiMask K l lf c st _ (by omega)

private theorem ix_next_n {l c st : Nat} (hl : l < 4) (hcA : foldA l ≤ c) (hcL : c < htL l) (h : st + 1 ≤ htW l - 2) :
    (foldIx l c st = 0 → foldIx l c (st + 1) = foldM l - 1) ∧ (foldIx l c st ≠ 0 → foldIx l c (st + 1) = foldIx l c st - 1) := by
  unfold foldIx
  rcases foNat_sg l hl with ⟨hL, hA, h1, h2, -⟩ | ⟨hL, hA, h1, h2, -⟩ <;> (rw [hL] at hcL; rw [hA] at hcA ⊢; rw [h2] at h ⊢; rw [h1]; interval_cases c <;> omega)

private theorem fold_step_nat (l tree lf c st n : Nat) (x : Node) (es : List Node) (hl : l < 4) (hcA : foldA l ≤ c) (hcL : c < htL l) (hst : st + (n + 1) ≤ htW l - 1)
    (s : MachineState) (hpc : s.pc = NAT_PC_run_fold_lp + BitVec.ofNat 64 (4 * 0)) (h : LoopStNat s l tree lf c st (n + 1) x es) :
    SafeSimRun emuSignImage s (hQuery (wireFold l tree lf c st x (pairOf es (foldIx l c st)))) 26 fun t ans k =>
      LoopStNat t l tree lf c (st + 1) n (chainNodeOf ans) es ∧ t.pc = NAT_PC_run_fold_lp + BitVec.ofNat 64 (4 * if n = 0 then 6 else 0) ∧ RegsPreserved lpClobN s t ∧ MemEqOutside foldRngN s t ∧ Cost k 28 1 := by
  have hN := foNat_sg l hl
  have hp8 : foldIx l c st < foldM l := Nat.mod_lt _ (by omega)
  have h10 := h.h10 (by omega)
  have hB := h.blk _ hp8
  generalize hP : pairOf es (foldIx l c st) = P at *
  have hp : foldIx l c st < 10 := by omega
  have hst1 : SafeSteps emuSignImage s 2 2 (rfPreNS.res.toState s) :=
    symRun_safe_sound rfPreNS (CodeAt.sub codeAt_NAT_run_fold_lp 0 2 (by decide)) s hpc (by
      simp only [Result.obligsSafe, rfPreNS.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, h10, pairA]
      generalize foldIx l c st = p at hp
      clear * - hp
      interval_cases p <;> decide)
  set u := rfPreNS.res.toState s with hu
  have hupc : u.pc = NAT_PC_run_core := by simp only [hu, Result.toState_pc, rfPreNS.res, E.eval]; decide
  have hur : RegsPreserved [.x6, .x31] s u := SymState.regsPreserved rfl s _
  have hum : ∀ a, u.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have hu6 : u.getReg .x6 = NAT_PC_run_fold_lp + BitVec.ofNat 64 (4 * 2) := by
    simp only [hu, Result.toState_getReg, rfPreNS.res, RegFile.get, E.eval]; decide
  have hu_w0 : (u.getReg .x31 ||| (u.getReg .x30 <<< 40)) ||| u.getReg .x13 = packHdr0 0 KIND_F_HT l lf c st (hiMaskOf [x, P.1, P.2]) := by
    obtain ⟨b0, -, -, -, -, -⟩ := hB; rw [hP] at b0
    rw [hur .x30 (by decide), hur .x13 (by decide), ← fold_hdr_n, ← b0, ← h.node.2.2, ← h.h13]
    have e8 : s.getReg .x10 + 18446744073709551608#64 = BitVec.ofNat 64 (pairA (foldIx l c st)) := by
      rw [h10]; generalize foldIx l c st = p at hp; clear * - hp; interval_cases p <;> decide
    simp only [hu, Result.toState_getReg, rfPreNS.res, RegFile.get, E.eval, Addr.eval, BinOp.eval, e8]
  have eN : (BitVec.ofNat 64 (pairA (foldIx l c st) + 8)).toNat = pairA (foldIx l c st) + 8 := bv_ofNat_toNat_of_lt (by simp only [pairA]; omega)
  have hqeq : wireFold l tree lf c st x P =
      mkQuery 1 le_rfl (fun j =>
        if j = 0 then packHdr0 0 KIND_F_HT l lf c st (hiMaskOf [x, P.1, P.2])
        else if j = 1 then BitVec.ofNat 64 tree
        else if j = 2 then nodeLo0 x
        else if j = 3 then nodeLo1 x
        else if j = 4 then nodeLo0 P.1
        else if j = 5 then nodeLo1 P.1
        else if j = 6 then nodeLo0 P.2
        else if j = 7 then nodeLo1 P.2
        else 0#64) := by
    unfold wireFold wireCircuit; congr 1; funext j
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j ≥ 7 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | hj
    · simp
    · simp [nodesPayloadWord]
    · simp [nodesPayloadWord]
    · simp [nodesPayloadWord]
    · simp [nodesPayloadWord]
    · simp [nodesPayloadWord]
    · simp [nodesPayloadWord]
    · by_cases h7' : j = 7
      · subst h7'; simp [nodesPayloadWord]
      · simp [show j ≠ 0 by omega, show j ≠ 1 by omega, show j ≠ 2 by omega, show j ≠ 3 by omega,
              show j ≠ 4 by omega, show j ≠ 5 by omega, show j ≠ 6 by omega, h7', nodesPayloadWord,
              List.getElem?_eq_none (l := [x, P.1, P.2]) (i := (j - 2) / 2) (by simp; omega)]
  rw [hqeq]
  have hcore := chainCore_emu u hupc (BitVec.ofNat 64 (pairA (foldIx l c st) + 8))
    (by rw [eN]; simp only [pairA]; omega) (by rw [eN]; simp only [pairA, MEMORY_BYTES]; omega)
    (Or.inl (by rw [eN]; simp only [pairA, VM_LO]; omega))
    ((hur .x5 (by decide)).trans h.h5) ((hur .x7 (by decide)).trans h.h7)
    ((hur .x10 (by decide)).trans h10) ((hur .x11 (by decide)).trans h.h11)
    ((hur .x12 (by decide)).trans h.h12) false ((hur .x14 (by decide)).trans h.h14)
    (fun j => if j = 0 then packHdr0 0 KIND_F_HT l lf c st (hiMaskOf [x, P.1, P.2])
              else if j = 1 then BitVec.ofNat 64 tree
              else if j = 2 then nodeLo0 x
              else if j = 3 then nodeLo1 x
              else if j = 4 then nodeLo0 P.1
              else if j = 5 then nodeLo1 P.1
              else if j = 6 then nodeLo0 P.2
              else if j = 7 then nodeLo1 P.2
              else 0#64) (by
      obtain ⟨-, b1, b2, b3, b4, b5⟩ := hB; rw [hP] at b2 b3 b4 b5
      intro j hj
      rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 by omega) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hu_w0
      · rw [hum, ← BitVec.ofNat_add]; exact b1
      · exact (hur .x28 (by decide)).trans h.node.1
      · exact (hur .x29 (by decide)).trans h.node.2.1
      · rw [hum, ← BitVec.ofNat_add]; exact b2
      · rw [hum, ← BitVec.ofNat_add]; exact b3
      · rw [hum, ← BitVec.ofNat_add]; exact b4
      · rw [hum, ← BitVec.ofNat_add]; exact b5)
  refine ((SafeSimRun.steps_then hst1 hcore).then_steps_var (M := 4) ?_).conseq (by omega) fun t a k hp _ => hp
  rintro w ans c' ⟨c0, ⟨wpc, w13, w14, w16, wnd, wr, wm, rfl⟩, -, rfl⟩ -
  have hwpc : w.pc = NAT_PC_run_fold_lp + BitVec.ofNat 64 (4 * 2) := by rw [wpc, hu6]; decide
  have h10w : w.getReg .x10 = BitVec.ofNat 64 (pairA (foldIx l c st) + 8) := (wr .x10 (by decide)).trans ((hur .x10 (by decide)).trans h10)
  have h17w : w.getReg .x17 = 13832#64 := (wr .x17 (by decide)).trans ((hur .x17 (by decide)).trans h.h17)
  have h15w : w.getReg .x15 = BitVec.ofNat 64 (72 * foldM l) := (wr .x15 (by decide)).trans ((hur .x15 (by decide)).trans h.h15)
  have hw13 : w.getReg .x13 = packHdr0 0 KIND_F_HT l lf c (st + 1) 0 := by
    rw [w13, hur .x13 (by decide), h.h13]; exact packHdr0_add_step KIND_F_HT l lf c st (by omega)
  have hw16 : w.getReg .x16 = BitVec.ofNat 64 n := by
    rw [w16, hur .x16 (by decide), h.h16]; exact bv_add_neg_one (by omega)
  have hstC := symRun_safe_reloc rfCmpNS (by rfl) (show CodeAt emuSignImage _ rfCmpN by
    simpa [rfCmpN] using CodeAt.sub codeAt_NAT_run_fold_lp 2 1 (by decide)) w hwpc (by simp [Result.obligsSafe, rfCmpNS.res, Oblig.allSafe])
  set w1 := rfCmpNS.res.st.toState w (rfCmpNS.res.pc.eval w + ((NAT_PC_run_fold_lp + BitVec.ofNat 64 (4 * 2)) - 0x1000#64)) with hw1
  have hrw1 : ∀ r, w1.getReg r = w.getReg r := fun r => SymState.regsPreserved (clob := []) rfl w _ r (by simp)
  have hmw1 : ∀ a, w1.getMem a = w.getMem a := SymState.memEq_of_nil rfl w _
  have hmid : ∃ v k, k ≤ 1 ∧ SafeSteps emuSignImage w1 k k v ∧ v.pc = NAT_PC_run_fold_lp + BitVec.ofNat 64 (4 * 4) ∧ RegsPreserved [.x10] w1 v ∧ (∀ a, v.getMem a = w1.getMem a) ∧
      v.getReg .x10 = BitVec.ofNat 64 (pairA (if foldIx l c st = 0 then foldM l else foldIx l c st) + 8) := by
    by_cases h0 : foldIx l c st = 0
    · have hw1pc : w1.pc = NAT_PC_run_fold_lp + BitVec.ofNat 64 (4 * 3) := by
        simp only [hw1, SymState.toState_pc, rfCmpNS.res, E.eval, h10w, h17w, h0, CmpOp.eval]; exact bv_reloc_off NAT_PC_run_fold_lp _ _ _ rfl
      have hst2 := symRun_safe_reloc rfAddNS (by rfl) (show CodeAt emuSignImage _ rfAddN by
        simpa [rfAddN] using CodeAt.sub codeAt_NAT_run_fold_lp 3 1 (by decide)) w1 hw1pc (by simp [Result.obligsSafe, rfAddNS.res, Oblig.allSafe])
      refine ⟨_, 1, le_rfl, hst2, ?_, SymState.regsPreserved rfl w1 _, SymState.memEq_of_nil rfl w1 _, ?_⟩
      · simp only [SymState.toState_pc, rfAddNS.res, E.eval]; exact bv_reloc_off NAT_PC_run_fold_lp _ _ _ rfl
      · simp only [SymState.toState_getReg, rfAddNS.res, RegFile.get, E.eval, BinOp.eval, hrw1, h10w, h15w, h0, if_true, ← BitVec.ofNat_add, pairA]
        congr 1; ring
    · refine ⟨w1, 0, by omega, SafeSteps.refl w1, ?_, RegsPreserved.refl _ _, fun _ => rfl, ?_⟩
      · have hne : BitVec.ofNat 64 (pairA (foldIx l c st) + 8) ≠ 13832#64 := by
          intro h; have := congrArg BitVec.toNat h
          rw [bv_ofNat_toNat_of_lt (by unfold pairA; omega)] at this; simp only [pairA] at this
          have e : (13832#64).toNat = 13832 := rfl; omega
        simp only [hw1, SymState.toState_pc, rfCmpNS.res, E.eval, h10w, h17w, CmpOp.eval, bne_iff_ne, if_pos hne]; exact bv_reloc_off NAT_PC_run_fold_lp _ _ _ rfl
      · rw [hrw1, h10w, if_neg h0]
  obtain ⟨v, k, hk, hstv, hvpc, hvr, hvm, v10⟩ := hmid
  have hst3 := symRun_safe_reloc rfEndNS (by rfl) (show CodeAt emuSignImage _ rfEndN by
    simpa [rfEndN] using CodeAt.sub codeAt_NAT_run_fold_lp 4 2 (by decide)) v hvpc (by simp [Result.obligsSafe, rfEndNS.res, Oblig.allSafe])
  set t := rfEndNS.res.st.toState v (rfEndNS.res.pc.eval v + ((NAT_PC_run_fold_lp + BitVec.ofNat 64 (4 * 4)) - 0x1000#64)) with ht
  have htr : RegsPreserved [.x10] v t := SymState.regsPreserved rfl v _
  have htm : ∀ a, t.getMem a = v.getMem a := SymState.memEq_of_nil rfl v _
  have hwt : RegsPreserved [.x10] w t := (show RegsPreserved [.x10] w w1 from fun r _ => hrw1 r).trans (hvr.trans htr (fun _ h => h) (fun _ h => h)) (fun _ h => h) (fun _ h => h)
  have hall : RegsPreserved lpClobN s t := (hur.trans wr (by decide) (by decide)).trans (hwt.mono (by decide)) (fun _ h => h) (fun _ h => h)
  have eN16 : (BitVec.ofNat 64 (pairA (foldIx l c st) + 8) + 16#64 : Word).toNat = pairA (foldIx l c st) + 24 := by
    rw [BitVec.toNat_add, eN, show (16#64 : Word).toNat = 16 from rfl, Nat.mod_eq_of_lt (by simp only [pairA]; omega)]
  have eN24 : (BitVec.ofNat 64 (pairA (foldIx l c st) + 8) + 24#64 : Word).toNat = pairA (foldIx l c st) + 32 := by
    rw [BitVec.toNat_add, eN, show (24#64 : Word).toNat = 24 from rfl, Nat.mod_eq_of_lt (by simp only [pairA]; omega)]
  have hmt : MemEqOutside foldRngN s t := fun a ha => by
    have h1 : a.toNat < 4096 ∨ 4192 ≤ a.toNat := ha (0x1000, 0x1060) (by simp)
    have h2 : a.toNat < 13824 ∨ 14544 ≤ a.toNat := ha (0x3600, 0x38d0) (by simp)
    rw [htm, hvm, hmw1, wm a, hum a]
    · rintro rfl; rw [eN] at h2; simp only [pairA] at h2; omega
    · rintro rfl; rw [eN16] at h2; simp only [pairA] at h2; omega
    · rintro rfl; rw [eN24] at h2; simp only [pairA] at h2; omega
    · rintro rfl; simp only [ADDR_HOUT, BitVec.toNat_ofNat] at h1; omega
    · rintro rfl; simp only [ADDR_HOUT, BitVec.toNat_add, BitVec.toNat_ofNat] at h1; omega
    · rintro rfl; simp only [ADDR_HOUT, BitVec.toNat_add, BitVec.toNat_ofNat] at h1; omega
    · rintro rfl; simp only [ADDR_HOUT, BitVec.toNat_add, BitVec.toNat_ofNat] at h1; omega
  have hblk_t : ∀ p < foldM l, PB_sg t tree es p := fun p hp' => (h.blk p hp').frame fun d hd => by
    have hp10 : p < 10 := by omega
    have hd64 : d ≤ 64 := by rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    have eP : (BitVec.ofNat 64 (pairA p + d)).toNat = pairA p + d := bv_ofNat_toNat_of_lt (by simp only [pairA]; omega)
    rw [htm, hvm, hmw1, wm, hum]
    · intro heq; have h' := congrArg BitVec.toNat heq; rw [eP, eN] at h'; simp only [pairA] at h'; rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    · intro heq; have h' := congrArg BitVec.toNat heq; rw [eP, eN16] at h'; simp only [pairA] at h'; rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    · intro heq; have h' := congrArg BitVec.toNat heq; rw [eP, eN24] at h'; simp only [pairA] at h'; rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    · intro heq; have h' := congrArg BitVec.toNat heq; rw [eP] at h'; simp only [ADDR_HOUT, BitVec.toNat_ofNat, pairA] at h'; omega
    · intro heq; have h' := congrArg BitVec.toNat heq; rw [eP] at h'; simp only [ADDR_HOUT, BitVec.toNat_add, BitVec.toNat_ofNat, pairA] at h'; omega
    · intro heq; have h' := congrArg BitVec.toNat heq; rw [eP] at h'; simp only [ADDR_HOUT, BitVec.toNat_add, BitVec.toNat_ofNat, pairA] at h'; omega
    · intro heq; have h' := congrArg BitVec.toNat heq; rw [eP] at h'; simp only [ADDR_HOUT, BitVec.toNat_add, BitVec.toNat_ofNat, pairA] at h'; omega
  refine ⟨1 + k + 2, 1 + k + 2, t, by omega, (hstC.trans hstv).trans hst3, ⟨?_, ?_, fun hn => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hblk_t⟩, ?_, hall, hmt, ?_⟩
  · rw [hall .x5 (by decide), h.h5]
  · rw [hall .x7 (by decide), h.h7]
  · simp only [ht, SymState.toState_getReg, rfEndNS.res, RegFile.get, E.eval, BinOp.eval, v10]
    have hx := ix_next_n hl hcA hcL (show st + 1 ≤ htW l - 2 by omega)
    have e : ∀ q q' : Nat, q < 11 → q' + 1 = q → (BitVec.ofNat 64 (pairA q + 8) + 18446744073709551544#64 : Word) = BitVec.ofNat 64 (pairA q' + 8) := by
      intro q q' hq hq'; subst hq'
      have : q' < 10 := by omega
      interval_cases q' <;> decide
    by_cases h0 : foldIx l c st = 0
    · rw [if_pos h0, hx.1 h0]; exact e _ _ (by omega) (by omega)
    · rw [if_neg h0, hx.2 h0]; exact e _ _ (by omega) (by omega)
  · rw [hall .x11 (by decide), h.h11]
  · rw [hall .x12 (by decide), h.h12]
  · rw [hwt .x13 (by decide), hw13]
  · rw [hwt .x14 (by decide), w14]
  · rw [hall .x15 (by decide), h.h15]
  · rw [hwt .x16 (by decide), hw16]
  · rw [hall .x17 (by decide), h.h17]
  · exact ⟨(hwt .x28 (by decide)).trans wnd.1, (hwt .x29 (by decide)).trans wnd.2.1, (hwt .x30 (by decide)).trans wnd.2.2⟩
  · simp only [ht, SymState.toState_pc, rfEndNS.res, E.eval, hvr .x16 (by decide), hrw1, hw16, CmpOp.eval]
    by_cases h0 : n = 0
    · subst h0; exact bv_reloc_off NAT_PC_run_fold_lp _ _ _ rfl
    · have hne : BitVec.ofNat 64 n ≠ 0#64 := by
        intro h; have := congrArg BitVec.toNat h
        rw [bv_ofNat_toNat_of_lt (by omega)] at this; exact h0 this
      simp only [bne_iff_ne, if_pos hne, if_neg h0]; exact bv_reloc_off NAT_PC_run_fold_lp _ _ _ rfl
  · simp only [Cost, ExecCost.add]; omega

private theorem fold_loop_nat (l tree lf c : Nat) (es : List Node) (hl : l < 4) (hcA : foldA l ≤ c) (hcL : c < htL l) :
    ∀ (n st : Nat) (x : Node) (s : MachineState), st + n ≤ htW l - 1 → s.pc = NAT_PC_run_fold_lp + BitVec.ofNat 64 (4 * if n = 0 then 6 else 0) → LoopStNat s l tree lf c st n x es →
      SafeSimRun emuSignImage s (foldChainM l tree lf c es st n x) (26 * n) fun t y k =>
        NodeRegs t .x28 .x29 .x30 y ∧ (∀ p < foldM l, PB_sg t tree es p) ∧ t.pc = NAT_PC_run_fold_lp + BitVec.ofNat 64 (4 * 6) ∧ RegsPreserved lpClobN s t ∧ MemEqOutside foldRngN s t ∧ Cost k (28 * n) n := by
  intro n
  induction n with
  | zero =>
    intro st x s _ hpc h
    refine (SafeSimRun.of_steps_val x (SafeSteps.refl s)).conseq (by omega) ?_
    rintro t y k ⟨rfl, rfl, rfl⟩ _
    exact ⟨h.node, h.blk, hpc, RegsPreserved.refl _ _, MemEqOutside.refl _ _, by simp [Cost]⟩
  | succ n ih =>
    intro st x s hst hpc h
    rw [if_neg (by omega)] at hpc
    refine ((fold_step_nat l tree lf c st n x es hl hcA hcL hst s hpc h).bind fun u ans k hu _ => ih (st + 1) (chainNodeOf ans) u (by omega) hu.2.1 hu.1).conseq (by omega) ?_
    rintro t y k ⟨u, ans, k1, k2, ⟨-, -, hr1, hm1, hk1⟩, -, ⟨hn, hb, hp, hr2, hm2, hk2⟩, -, rfl⟩ _
    refine ⟨hn, hb, hp, hr1.trans hr2 (fun _ h => h) (fun _ h => h), hm1.trans hm2, ?_⟩
    simp only [Cost, ExecCost.add] at *; constructor
    · have := hk1.1; have := hk2.1; rw [Nat.mul_add]; omega
    · omega

theorem runFoldLoop_emu (s : MachineState) (l tree lf c st n : Nat) (x : Node) (es : List Node)
    (hpc : s.pc = NAT_PC_run_fold_lp) (hl : l < 4) (hcA : foldA l ≤ c) (hcL : c < htL l) (hst : st + n ≤ htW l - 1) (hn : 0 < n)
    (hL : LoopStNat s l tree lf c st n x es) :
    SimRun emuSignImage s (foldChainM l tree lf c es st n x) (26 * n + 5) fun t y k =>
      NodeRegs t .x10 .x11 .x12 y ∧ PairBlk t l tree es ∧ Ret s t leafClob [(0x1000, 0x1060), (0x3600, 0x38d0)] ∧ Cost k (28 * n + 5) n := by
  have hrun := fold_loop_nat l tree lf c es hl hcA hcL n st x s hst (by rw [if_neg (by omega)]; simpa using hpc) hL
  refine (hrun.then_steps_var (M := 5) (Q := fun t y k =>
    NodeRegs t .x10 .x11 .x12 y ∧ PairBlk t l tree es ∧ Ret s t leafClob [(0x1000, 0x1060), (0x3600, 0x38d0)] ∧ Cost k (28 * n + 5) n) ?_).toSimRun
  rintro t y k' ⟨tn, tb, tpc, tr, tm, tk⟩ -
  have hstJ : SafeSteps emuSignImage t 1 1 (rfJmpNS.res.toState t) :=
    symRun_safe_sound rfJmpNS (CodeAt.sub codeAt_NAT_run_fold_lp 6 1 (by decide)) t tpc (by simp [Result.obligsSafe, rfJmpNS.res, Oblig.allSafe])
  set j := rfJmpNS.res.toState t with hj
  have hjpc : j.pc = NAT_PC_run_chain + BitVec.ofNat 64 (4 * 18) := by
    simp only [hj, Result.toState_pc, rfJmpNS.res, E.eval]; decide
  have hjr : ∀ r, j.getReg r = t.getReg r := fun r => SymState.regsPreserved (clob := []) rfl t _ r (by simp)
  have hjm : ∀ a, j.getMem a = t.getMem a := SymState.memEq_of_nil rfl t _
  have hst5 := symRun_safe_reloc rcFinS (by rfl) (show CodeAt emuSignImage _ rcFinC by
    simpa [rcFinC] using CodeAt.sub codeAt_NAT_run_chain 18 3 (by decide)) j hjpc (by simp [Result.obligsSafe, rcFinS.res, Oblig.allSafe])
  set f := rcFinS.res.st.toState j (rcFinS.res.pc.eval j + ((NAT_PC_run_chain + BitVec.ofNat 64 (4 * 18)) - 0x1000#64)) with hf
  have hfpc : f.pc = NAT_PC_run_chain + BitVec.ofNat 64 (4 * 21) := by
    simp only [hf, SymState.toState_pc, rcFinS.res, E.eval]; exact bv_reloc_off NAT_PC_run_chain _ _ _ rfl
  have hfr : RegsPreserved [.x10, .x11, .x12] t f := fun r hr =>
    (SymState.regsPreserved (clob := [.x10, .x11, .x12]) rfl j _ r hr).trans (hjr r)
  have hfm : ∀ a, f.getMem a = t.getMem a := fun a => (SymState.memEq_of_nil rfl j _ a).trans (hjm a)
  have hall : RegsPreserved leafClob s f := tr.trans hfr (by decide) (by decide)
  refine ⟨5, 5, _, le_rfl, (hstJ.trans hst5).trans (SafeSteps.of_ret codeAt_NAT_run_chain 21 rfl f hfpc), ⟨?_, ?_, ?_⟩,
    fun p hp => (tb p hp).frame fun d _ => by rw [MachineState.getMem_setPC, hfm],
    ⟨?_, fun r hr => ?_, fun a ha => ?_⟩, ?_⟩
  · rw [MachineState.getReg_setPC]; simp only [hf, SymState.toState_getReg, rcFinS.res, RegFile.get, E.eval, hjr]; exact tn.1
  · rw [MachineState.getReg_setPC]; simp only [hf, SymState.toState_getReg, rcFinS.res, RegFile.get, E.eval, hjr]; exact tn.2.1
  · rw [MachineState.getReg_setPC]; simp only [hf, SymState.toState_getReg, rcFinS.res, RegFile.get, E.eval, hjr]; exact tn.2.2
  · change f.getReg .x1 &&& ~~~1#64 = _; rw [hall .x1 (by decide)]
  · rw [MachineState.getReg_setPC]; exact hall r hr
  · rw [MachineState.getMem_setPC, hfm, tm a ha]
  · simp only [Cost, ExecCost.add, Nat.zero_add, Nat.add_zero] at tk ⊢; omega

shrincs_block natRfEnt := symRun {} NAT_CODE_run_fold_ent NAT_PC_run_fold_ent 10

theorem runFoldLoopEnt_emu (s : MachineState) (hpc : s.pc = NAT_PC_run_fold_ent)
    (hs1 : s.getReg .x9 = SG_VM_REGS)
    (l tree lf c st n : Nat) (x : Node) (es : List Node)
    (hl : l < 4) (hcA : foldA l ≤ c) (hcL : c < htL l) (hst : st + n ≤ htW l - 1) (hn : 0 < n)
    (h10 : s.getReg .x10 = BitVec.ofNat 64 (pairA (foldIx l c st) + 8))
    (h11 : s.getReg .x11 = 64#64) (h12 : s.getReg .x12 = ADDR_HOUT)
    (h13 : s.getReg .x13 = packHdr0 0 KIND_F_HT l lf c st 0)
    (h14 : s.getReg .x14 = 135#64) (h15 : s.getReg .x15 = BitVec.ofNat 64 (72 * foldM l))
    (h16 : s.getReg .x16 = BitVec.ofNat 64 n) (h17 : s.getReg .x17 = 13832#64)
    (hm28 : s.getMem (SG_VM_REGS + 128#64) = nodeLo0 x)
    (hm29 : s.getMem (SG_VM_REGS + 136#64) = nodeLo1 x)
    (hm30 : s.getMem (SG_VM_REGS + 144#64) = BitVec.ofNat 64 (nodeHiBit x))
    (hblk : ∀ p < foldM l, PB_sg s tree es p) :
    SimRun emuSignImage s (foldChainM l tree lf c es st n x) (26 * n + 10) fun t y k =>
      NodeRegs t .x10 .x11 .x12 y ∧ PairBlk t l tree es ∧ Ret s t leafClob [(0x1000, 0x1060), (0x3600, 0x38d0)] ∧ Cost k (28 * n + 10) n := by
  have st1 := symRun_sound natRfEnt codeAt_NAT_run_fold_ent s hpc (by
    simp only [Result.obligs, natRfEnt.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs1, SG_VM_REGS]; decide)
  set u := natRfEnt.res.toState s with hu
  have ur : RegsPreserved [.x5, .x7, .x28, .x29, .x30] s u := SymState.regsPreserved rfl s _
  have um : ∀ a, u.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have upc : u.pc = NAT_PC_run_fold_lp := by
    simp only [hu, Result.toState_pc, natRfEnt.res, E.eval]
  have hL : LoopStNat u l tree lf c st n x es := ⟨
    by simp only [hu, Result.toState_getReg, natRfEnt.res, RegFile.get, E.eval, BinOp.eval],
    by simp only [hu, Result.toState_getReg, natRfEnt.res, RegFile.get, E.eval, BinOp.eval, h11]; decide,
    fun _ => (ur .x10 (by decide)).trans h10,
    (ur .x11 (by decide)).trans h11, (ur .x12 (by decide)).trans h12,
    (ur .x13 (by decide)).trans h13, (ur .x14 (by decide)).trans h14,
    (ur .x15 (by decide)).trans h15, (ur .x16 (by decide)).trans h16,
    (ur .x17 (by decide)).trans h17,
    ⟨by simp only [hu, Result.toState_getReg, natRfEnt.res, RegFile.get, E.eval, Addr.eval, hs1]; exact hm28,
     by simp only [hu, Result.toState_getReg, natRfEnt.res, RegFile.get, E.eval, Addr.eval, hs1]; exact hm29,
     by simp only [hu, Result.toState_getReg, natRfEnt.res, RegFile.get, E.eval, Addr.eval, hs1]; exact hm30⟩,
    fun p hp => (hblk p hp).frame fun d _ => um _⟩
  have htail := runFoldLoop_emu u l tree lf c st n x es upc hl hcA hcL hst hn hL
  refine (SimRun.steps_then st1 htail).conseq (by simp only [natRfEnt.res]; omega) ?_
  rintro t y _ ⟨k', ⟨tn, tb, ⟨tpc, tr, tm⟩, tk⟩, -, rfl⟩ -
  refine ⟨tn, tb, ⟨by rw [tpc, ur .x1 (by decide)], ur.trans tr (by decide) (fun _ h => h), fun a ha => (tm a ha).trans (um a)⟩, ?_⟩
  simp only [Cost, ExecCost.add, natRfEnt.res, Nat.zero_add] at tk ⊢; omega

end RunChainAndFoldNat

/-! ### 3. Native `mulmod` (`NAT_PC_mulmod`, 45w) and `cf_limbs` (`NAT_PC_cf_limbs`, 13w -> `VM_FETCH`) -/

section FieldNat

open ShrincsGolfCandidate.S2769.Machine.FieldRun

private def mmNA : List (BitVec 32) := NAT_CODE_mulmod.take 16
private def mmNB : List (BitVec 32) := (NAT_CODE_mulmod.drop 16).take 7
private def mmNC : List (BitVec 32) := (NAT_CODE_mulmod.drop 23).take 12
private def mmND : List (BitVec 32) := (NAT_CODE_mulmod.drop 35).take 9

shrincs_block mmNSymA := symRun {} mmNA 0x1000#64 30
shrincs_block mmNSymB := symRun {} mmNB 0x1000#64 20
shrincs_block mmNSymC := symRun {} mmNC (NAT_PC_mulmod + BitVec.ofNat 64 (4 * 23)) 20
shrincs_block mmNSymD := symRun {} mmND 0x1000#64 20

private theorem mmNA_val (a b c x d e f : Word) (hc : c.toNat ≤ 1) (hf : f.toNat ≤ 1) (hx : x.toNat ≤ 2 ^ 32) (s : MachineState)
    (h10 : s.getReg .x10 = a) (h11 : s.getReg .x11 = b) (h12 : s.getReg .x12 = c) (h13 : s.getReg .x13 = x)
    (h14 : s.getReg .x14 = d) (h15 : s.getReg .x15 = e) (h16 : s.getReg .x16 = f) (pc : Word) :
    let V := (a.toNat + 2 ^ 64 * b.toNat + 2 ^ 128 * c.toNat) * x.toNat + (d.toNat + 2 ^ 64 * e.toNat + 2 ^ 128 * f.toNat)
    let t := mmNSymA.res.st.toState s pc
    (t.getReg .x10).toNat = V % 2 ^ 64 ∧ (t.getReg .x11).toNat = V / 2 ^ 64 % 2 ^ 64 ∧ (t.getReg .x28).toNat = V / 2 ^ 128 := by
  intro V t
  simp only [t, SymState.toState_getReg, mmNSymA.res, RegFile.get, E.eval, BinOp.eval, h10, h11, h12, h13, h14, h15, h16]
  have hV : V = a.toNat * x.toNat + 2 ^ 64 * (b.toNat * x.toNat) + 2 ^ 128 * (c.toNat * x.toNat) + (d.toNat + 2 ^ 64 * e.toNat + 2 ^ 128 * f.toNat) := by
    simp only [V]; ring
  have hp0 : a.toNat * x.toNat ≤ (2 ^ 64 - 1) * 2 ^ 32 := Nat.mul_le_mul (by have := a.isLt; omega) hx
  have hp1 : b.toNat * x.toNat ≤ (2 ^ 64 - 1) * 2 ^ 32 := Nat.mul_le_mul (by have := b.isLt; omega) hx
  have hp2 : c.toNat * x.toNat ≤ 1 * 2 ^ 32 := Nat.mul_le_mul hc hx
  have e1 : (a * x).toNat = a.toNat * x.toNat % 2 ^ 64 := BitVec.toNat_mul a x
  have e2 : (b * x).toNat = b.toNat * x.toNat % 2 ^ 64 := BitVec.toNat_mul b x
  have e3 : (c * x).toNat = c.toNat * x.toNat % 2 ^ 64 := BitVec.toNat_mul c x
  have e4 := rv64_mulhu_toNat a x
  have e5 := rv64_mulhu_toNat b x
  clear_value V
  generalize a.toNat * x.toNat = p0 at *
  generalize b.toNat * x.toNat = p1 at *
  generalize c.toNat * x.toNat = p2 at *
  generalize a * x = A at *
  generalize b * x = B at *
  generalize c * x = C at *
  generalize rv64_mulhu a x = Ah at *
  generalize rv64_mulhu b x = Bh at *
  have g1 := BitVec.toNat_add A d
  generalize A + d = u1 at *
  have g2 := sltu_toNat u1 d
  generalize (if u1.ult d = true then (1 : Word) else 0) = k1 at *
  have g3 := BitVec.toNat_add Ah k1
  generalize Ah + k1 = u2 at *
  have g4 := BitVec.toNat_add u2 B
  generalize u2 + B = u3 at *
  have g5 := sltu_toNat u3 B
  generalize (if u3.ult B = true then (1 : Word) else 0) = k2 at *
  have g6 := BitVec.toNat_add u3 e
  generalize u3 + e = u4 at *
  have g7 := sltu_toNat u4 e
  generalize (if u4.ult e = true then (1 : Word) else 0) = k3 at *
  simp only [BitVec.toNat_add]
  have := d.isLt; have := e.isLt
  clear h10 h11 h12 h13 h14 h15 h16
  split_ifs at g2 g5 g7 <;> omega

private theorem mmNB_val (u h : Word) (hu : u.toNat < 2 ^ 33) (s : MachineState) (h11 : s.getReg .x11 = h) (h28 : s.getReg .x28 = u) (pc : Word) :
    let H := u.toNat * 2 ^ 7 + h.toNat / 2 ^ 57
    let t := mmNSymB.res.st.toState s pc
    (t.getReg .x28).toNat = H % 135 ∧ (t.getReg .x17).toNat = H / 135 + 1 ∧ t.getReg .x30 = 135#64 := by
  intro H t
  simp only [t, SymState.toState_getReg, mmNSymB.res, RegFile.get, E.eval, BinOp.eval, h11, h28]
  have hs : ((7#64 : Word).toNat % 64) = 7 ∧ ((57#64 : Word).toNat % 64) = 57 := by decide
  rw [hs.1, hs.2]
  have hO : (u <<< 7 ||| h >>> 57).toNat = H := or57 u h hu
  have hH : H < 2 ^ 40 := by simp only [H]; omega
  rw [BitVec.toNat_add, rv64_remu_toNat _ _ (by decide), rv64_divu_toNat _ _ (by decide), hO]
  refine ⟨rfl, ?_, trivial⟩
  change (H / 135 + 1) % 2 ^ 64 = _
  omega

private theorem mmNC_val (u h w q : Word) (hu : u.toNat < 135) (hq : q.toNat ≤ 2 ^ 40) (s : MachineState)
    (h10 : s.getReg .x10 = w) (h11 : s.getReg .x11 = h) (h28 : s.getReg .x28 = u) (h17 : s.getReg .x17 = q)
    (h30 : s.getReg .x30 = 135#64) :
    let S := u.toNat * 2 ^ 121 + (w.toNat + 2 ^ 64 * (h.toNat % 2 ^ 57)) + 7 * q.toNat
    let t := mmNSymC.res.toState s
    (t.getReg .x10).toNat = S % 2 ^ 64 ∧ (t.getReg .x11).toNat = S / 2 ^ 64 % 2 ^ 57 ∧
    (t.getReg .x12) = 0#64 ∧ (t.getReg .x28).toNat = S / 2 ^ 121 ∧
    t.pc = NAT_PC_mulmod + BitVec.ofNat 64 (4 * if S / 2 ^ 121 = 135 then 44 else 35) := by
  intro S t
  have hs : ((3#64 : Word).toNat % 64) = 3 ∧ ((7#64 : Word).toNat % 64) = 7 := by decide
  have hm : ((q <<< 3) - q).toNat = 7 * q.toNat := by
    rw [BitVec.toNat_sub, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    have hq8 : q.toNat * 2 ^ 3 < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt hq8]; omega
  simp only [t, Result.toState_getReg, Result.toState_pc, mmNSymC.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval,
    h10, h11, h28, h17, h30, hs.1, hs.2]
  generalize (q <<< 3) - q = Q at *
  have g1 := BitVec.toNat_add w Q
  generalize w + Q = w1 at *
  have g2 := sltu_toNat w1 Q
  generalize (if w1.ult Q = true then (1 : Word) else 0) = k at *
  have hk_le : k.toNat ≤ 1 := by split_ifs at g2 <;> omega
  have g3 : (h <<< 7).toNat = (h.toNat % 2 ^ 57) * 2 ^ 7 := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
  have g4 : (k <<< 7).toNat = k.toNat * 2 ^ 7 := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
  generalize h <<< 7 = hsh at *
  generalize k <<< 7 = ksh at *
  have g5 := BitVec.toNat_add hsh ksh
  generalize hsh + ksh = sum at *
  have g6 := sltu_toNat sum ksh
  generalize (if sum.ult ksh = true then (1 : Word) else 0) = c1 at *
  have hSv : S = u.toNat * 2 ^ 121 + (w.toNat + 2 ^ 64 * (h.toNat % 2 ^ 57)) + 7 * q.toNat := rfl
  clear_value S
  have := w.isLt; have := h.isLt; have := w1.isLt; have := sum.isLt
  clear h10 h11 h28 h17 h30 hs
  have hsum_eq : sum.toNat + 2 ^ 64 * c1.toNat = (h.toNat % 2 ^ 57 + k.toNat) * 2 ^ 7 ∧ c1.toNat ≤ 1 := by
    split_ifs at g6 <;> omega
  have hdiv : sum.toNat / 2 ^ 7 = (h.toNat % 2 ^ 57 + k.toNat) % 2 ^ 57 ∧
      c1.toNat = (h.toNat % 2 ^ 57 + k.toNat) / 2 ^ 57 := by omega
  have hS2 : S = u.toNat * 2 ^ 121 + (h.toNat % 2 ^ 57 + k.toNat) * 2 ^ 64 + w1.toNat := by
    split_ifs at g2 <;> omega
  have hS3 : S = (u.toNat + c1.toNat) * 2 ^ 121 + (sum.toNat / 2 ^ 7) * 2 ^ 64 + w1.toNat := by
    have h121 : (2 : Nat) ^ 121 = 2 ^ 57 * 2 ^ 64 := rfl
    have hsplit : h.toNat % 2 ^ 57 + k.toNat = (h.toNat % 2 ^ 57 + k.toNat) % 2 ^ 57 + 2 ^ 57 * ((h.toNat % 2 ^ 57 + k.toNat) / 2 ^ 57) := by omega
    rw [hS2, hsplit, ← hdiv.1, ← hdiv.2]; ring
  have hw_lt : sum.toNat / 2 ^ 7 < 2 ^ 57 := by omega
  have h121 : (2 : Nat) ^ 121 = 2 ^ 57 * 2 ^ 64 := rfl
  have hSdiv64 : S / 2 ^ 64 = (u.toNat + c1.toNat) * 2 ^ 57 + sum.toNat / 2 ^ 7 := by
    rw [hS3]; omega
  have hSdiv121 : S / 2 ^ 121 = u.toNat + c1.toNat := by
    rw [hS3]; omega
  have hu_add : (u + c1).toNat = S / 2 ^ 121 := by rw [BitVec.toNat_add]; omega
  refine ⟨by omega, by rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hSdiv64]; omega, trivial, hu_add, ?_⟩
  by_cases h135 : S / 2 ^ 121 = 135
  · have heq : u + c1 = 135#64 := BitVec.eq_of_toNat_eq (by rw [hu_add, h135]; rfl)
    rw [heq, if_pos h135]; decide
  · have hne : u + c1 ≠ 135#64 := fun e => h135 (by rw [← hu_add, e]; rfl)
    rw [beq_eq_false_iff_ne.mpr hne, if_neg h135]; decide

private theorem mmND_val (S : Nat) (u h w q : Word) (hS : S / 2 ^ 121 < 135) (hS2 : 7 ≤ S) (hq : 1 ≤ q.toNat)
    (hu : u.toNat = S / 2 ^ 121) (hh : h.toNat = S / 2 ^ 64 % 2 ^ 57) (hw : w.toNat = S % 2 ^ 64)
    (s : MachineState) (h10 : s.getReg .x10 = w) (h11 : s.getReg .x11 = h) (h28 : s.getReg .x28 = u) (h17 : s.getReg .x17 = q) (pc : Word) :
    let t := mmNSymD.res.st.toState s pc
    NatRegs t .x10 .x11 .x12 (S - 7) ∧ (t.getReg .x17).toNat = q.toNat - 1 := by
  intro t
  simp only [NatRegs, t, SymState.toState_getReg, mmNSymD.res, RegFile.get, E.eval, BinOp.eval, h10, h11, h28, h17]
  have hs : ((7#64 : Word).toNat % 64) = 7 ∧ ((57#64 : Word).toNat % 64) = 57 := by decide
  rw [hs.1, hs.2]
  have hSw := w.isLt
  clear h10 h11 h28 h17
  have hcl : S = w.toNat + 2 ^ 64 * h.toNat + 2 ^ 121 * u.toNat := by omega
  have g1 := sltu_toNat w 7#64
  generalize (if w.ult 7#64 = true then (1 : Word) else 0) = k at *
  have g2 : (h ||| u <<< 57).toNat = h.toNat + u.toNat % 128 * 2 ^ 57 := or57' u h (by omega)
  generalize h ||| u <<< 57 = X at *
  have g3 := sltu_toNat X k
  generalize (if X.ult k = true then (1 : Word) else 0) = k2 at *
  rw [show (7#64 : Word).toNat = 7 from rfl] at g1
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; split_ifs at g1 <;> omega
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    split_ifs at g1 g3 <;> omega
  · rw [BitVec.toNat_add, show (18446744073709551615#64 : Word).toNat = 2 ^ 64 - 1 from rfl]; have := q.isLt; omega

theorem mulmod_emu (s : MachineState) (hpc : s.pc = NAT_PC_mulmod) (acc x c : Nat)
    (hacc : acc < P_F) (hx : x ≤ 2 ^ 32) (hcP : c < P_F) (hcx : x = 2 ^ 32 → c < 2 ^ 32)
    (ha : NatRegs s .x10 .x11 .x12 acc) (h13 : s.getReg .x13 = BitVec.ofNat 64 x) (hcr : NatRegs s .x14 .x15 .x16 c) :
    ∃ t k cyc, k ≤ 45 ∧ cyc ≤ 66 ∧ Steps emuSignImage s k cyc t ∧ Ret s t mulmodClob [] ∧
      NatRegs t .x10 .x11 .x12 ((acc * x + c) % P_F) ∧
      t.getReg .x17 = BitVec.ofNat 64 ((acc * x + c) / P_F) := by
  have hP : P_F < 2 ^ 129 := by norm_num [P_F]
  have hV : acc * x + c < P_F * 2 ^ 32 := by
    rcases Nat.lt_or_ge x (2 ^ 32) with h | h
    · have := Nat.mul_le_mul (show acc ≤ P_F - 1 by omega) (show x ≤ 2 ^ 32 - 1 by omega)
      simp only [P_F] at *; omega
    · obtain rfl : x = 2 ^ 32 := le_antisymm hx h
      have := hcx rfl; simp only [P_F] at *; omega
  obtain ⟨hH, hS, hm1, hm2⟩ := mm_math _ hV
  have n3 : ∀ y < 2 ^ 129, (BitVec.ofNat 64 y).toNat + 2 ^ 64 * (BitVec.ofNat 64 (y / 2 ^ 64)).toNat + 2 ^ 128 * (BitVec.ofNat 64 (y / 2 ^ 128)).toNat = y ∧
      (BitVec.ofNat 64 (y / 2 ^ 128)).toNat ≤ 1 := fun y hy => by simp only [BitVec.toNat_ofNat]; omega
  obtain ⟨hA1, hA2⟩ := n3 acc (by omega)
  obtain ⟨hC1, hC2⟩ := n3 c (by omega)
  have hxN : (BitVec.ofNat 64 x).toNat = x := by simp only [BitVec.toNat_ofNat]; omega
  have hstA := symRun_reloc mmNSymA rfl (CodeAt.sub codeAt_NAT_mulmod 0 16 (by decide)) s (by simpa using hpc) (by simp [Result.obligs, mmNSymA.res, Oblig.all])
  set s1 := mmNSymA.res.st.toState s (mmNSymA.res.pc.eval s + (NAT_PC_mulmod + BitVec.ofNat 64 (4 * 0) - 0x1000#64)) with hs1
  have hp1 : s1.pc = NAT_PC_mulmod + BitVec.ofNat 64 (4 * 16) := bv_reloc_off NAT_PC_mulmod _ _ _ (by simp [mmNSymA.res, E.eval])
  have hr1 : RegsPreserved mulmodClob s s1 := (SymState.regsPreserved (clob := [.x7, .x10, .x11, .x28, .x29, .x30, .x31]) rfl s _).mono (by decide)
  have hm1_m : ∀ m, s1.getMem m = s.getMem m := SymState.memEq_of_nil rfl s _
  obtain ⟨v10, v11, v28⟩ := mmNA_val _ _ _ _ _ _ _ hA2 hC2 (by rw [hxN]; exact hx) s ha.1 ha.2.1 ha.2.2 h13 hcr.1 hcr.2.1 hcr.2.2 _
  rw [hA1, hC1, hxN] at v10 v11 v28
  have hstB := symRun_reloc mmNSymB rfl (CodeAt.sub codeAt_NAT_mulmod 16 7 (by decide)) s1 hp1 (by simp [Result.obligs, mmNSymB.res, Oblig.all])
  set s2 := mmNSymB.res.st.toState s1 (mmNSymB.res.pc.eval s1 + (NAT_PC_mulmod + BitVec.ofNat 64 (4 * 16) - 0x1000#64)) with hs2
  have hp2 : s2.pc = NAT_PC_mulmod + BitVec.ofNat 64 (4 * 23) := bv_reloc_off NAT_PC_mulmod _ _ _ (by simp [mmNSymB.res, E.eval])
  have hr2 : RegsPreserved [.x17, .x28, .x29, .x30] s1 s2 := SymState.regsPreserved rfl s1 _
  have hm2_m : ∀ m, s2.getMem m = s1.getMem m := SymState.memEq_of_nil rfl s1 _
  have huB : (s1.getReg .x28).toNat < 2 ^ 33 := by rw [v28]; simp only [P_F] at hV; omega
  obtain ⟨b28, b17, b30⟩ := mmNB_val _ _ huB s1 rfl rfl _
  have hHeq : (s1.getReg .x28).toNat * 2 ^ 7 + (s1.getReg .x11).toNat / 2 ^ 57 = (acc * x + c) / 2 ^ 121 := by
    rw [v28, v11]
    set q := (acc * x + c) / 2 ^ 64
    have hq1 : (acc * x + c) / 2 ^ 128 = q / 2 ^ 64 := by
      rw [Nat.div_div_eq_div_mul]; rfl
    have hq2 : (acc * x + c) / 2 ^ 121 = q / 2 ^ 57 := by
      rw [Nat.div_div_eq_div_mul]; rfl
    rw [hq1, hq2]; omega
  rw [hHeq] at b28 b17
  have hstC := symRun_sound mmNSymC (CodeAt.sub codeAt_NAT_mulmod 23 12 (by decide)) s2 hp2 (by simp [Result.obligs, mmNSymC.res, Oblig.all])
  set s3 := mmNSymC.res.toState s2 with hs3
  have hr3 : RegsPreserved [.x10, .x11, .x12, .x28, .x31] s2 s3 := SymState.regsPreserved rfl s2 _
  have hm3_m : ∀ m, s3.getMem m = s2.getMem m := SymState.memEq_of_nil rfl s2 _
  have hr123 : RegsPreserved mulmodClob s s3 :=
    (hr1.trans (hr2.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans (hr3.mono (by decide)) (fun _ h => h) (fun _ h => h)
  have hs2_10 : s2.getReg .x10 = s1.getReg .x10 := hr2 .x10 (by decide)
  have hs2_11 : s2.getReg .x11 = s1.getReg .x11 := hr2 .x11 (by decide)
  obtain ⟨c10, c11, c12, c28, cpc⟩ := mmNC_val (s2.getReg .x28) (s2.getReg .x11) (s2.getReg .x10) (s2.getReg .x17)
    (by rw [b28]; exact Nat.mod_lt _ (by decide)) (by rw [b17]; omega) s2 rfl rfl rfl rfl b30
  set H := (acc * x + c) / 2 ^ 121
  have hSeq : (s2.getReg .x28).toNat * 2 ^ 121 + ((s2.getReg .x10).toNat + 2 ^ 64 * ((s2.getReg .x11).toNat % 2 ^ 57)) + 7 * (s2.getReg .x17).toNat =
      H % 135 * 2 ^ 121 + (acc * x + c) % 2 ^ 121 + 7 * (H / 135 + 1) := by
    rw [b28, b17, hs2_10, hs2_11, v10, v11]
    have hrem : (acc * x + c) % 2 ^ 64 + 2 ^ 64 * ((acc * x + c) / 2 ^ 64 % 2 ^ 64 % 2 ^ 57) = (acc * x + c) % 2 ^ 121 := by
      have hmod : (acc * x + c) / 2 ^ 64 % 2 ^ 64 % 2 ^ 57 = (acc * x + c) / 2 ^ 64 % 2 ^ 57 := by omega
      rw [hmod]
      have hdiv : (acc * x + c) / 2 ^ 121 = (acc * x + c) / 2 ^ 64 / 2 ^ 57 := by
        rw [Nat.div_div_eq_div_mul]; rfl
      have h121 : (2 : Nat) ^ 121 = 2 ^ 64 * 2 ^ 57 := rfl
      omega
    omega
  rw [hSeq] at c10 c11 c28 cpc
  set S := H % 135 * 2 ^ 121 + (acc * x + c) % 2 ^ 121 + 7 * (H / 135 + 1)
  have hS_ge7 : 7 ≤ S := by omega
  by_cases h135 : S / 2 ^ 121 = 135
  · rw [if_pos h135] at cpc
    have hret := (SafeSteps.of_ret codeAt_NAT_mulmod 44 rfl s3 cpc).toSteps
    obtain ⟨hQ, hT⟩ := hm2 (by omega)
    have hSlt_hi : S - 135 * 2 ^ 121 < 2 ^ 121 := by omega
    refine ⟨_, _, _, by simp [mmNSymA.res, mmNSymB.res, mmNSymC.res], by simp [mmNSymA.res, mmNSymB.res, mmNSymC.res],
      ((hstA.trans hstB).trans hstC).trans hret,
      ⟨by change s3.getReg .x1 &&& ~~~1#64 = _; rw [hr123 .x1 (by decide)],
       fun r hr => by rw [MachineState.getReg_setPC]; exact hr123 r hr,
       fun m _ => by rw [MachineState.getMem_setPC, hm3_m, hm2_m, hm1_m]⟩,
      ⟨?_, ?_, ?_⟩, ?_⟩
    · rw [MachineState.getReg_setPC]; apply BitVec.eq_of_toNat_eq; rw [c10, hT, BitVec.toNat_ofNat]; omega
    · rw [MachineState.getReg_setPC]; apply BitVec.eq_of_toNat_eq
      rw [c11, hT, BitVec.toNat_ofNat]
      have hdiv_sub : S / 2 ^ 64 = 135 * 2 ^ 57 + (S - 135 * 2 ^ 121) / 2 ^ 64 := by omega
      have hlt57 : (S - 135 * 2 ^ 121) / 2 ^ 64 < 2 ^ 57 := by omega
      rw [hdiv_sub, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hlt57, Nat.mod_eq_of_lt (by omega)]
    · rw [MachineState.getReg_setPC, c12]; apply BitVec.eq_of_toNat_eq
      rw [hT, show (0#64 : Word).toNat = 0 from rfl, BitVec.toNat_ofNat]; omega
    · rw [MachineState.getReg_setPC, hr3 .x17 (by decide)]; apply BitVec.eq_of_toNat_eq; rw [b17, hQ, BitVec.toNat_ofNat]; omega
  · rw [if_neg h135] at cpc
    have hSlt : S / 2 ^ 121 < 135 := by omega
    have hstD := symRun_reloc mmNSymD rfl (CodeAt.sub codeAt_NAT_mulmod 35 9 (by decide)) s3 cpc (by simp [Result.obligs, mmNSymD.res, Oblig.all])
    set s4 := mmNSymD.res.st.toState s3 (mmNSymD.res.pc.eval s3 + (NAT_PC_mulmod + BitVec.ofNat 64 (4 * 35) - 0x1000#64)) with hs4
    have hp4 : s4.pc = NAT_PC_mulmod + BitVec.ofNat 64 (4 * 44) := bv_reloc_off NAT_PC_mulmod _ _ _ (by simp [mmNSymD.res, E.eval])
    have hr4 : RegsPreserved [.x10, .x11, .x12, .x17, .x30, .x31] s3 s4 := SymState.regsPreserved rfl s3 _
    have hm4_m : ∀ m, s4.getMem m = s3.getMem m := SymState.memEq_of_nil rfl s3 _
    have hrall : RegsPreserved mulmodClob s s4 := hr123.trans (hr4.mono (by decide)) (fun _ h => h) (fun _ h => h)
    have hs3_17 : (s3.getReg .x17).toNat = H / 135 + 1 := by rw [hr3 .x17 (by decide), b17]
    obtain ⟨dA, dQ⟩ := mmND_val S (s3.getReg .x28) (s3.getReg .x11) (s3.getReg .x10) (s3.getReg .x17)
      hSlt hS_ge7 (by omega) c28 c11 c10 s3 rfl rfl rfl rfl _
    have hret := (SafeSteps.of_ret codeAt_NAT_mulmod 44 rfl s4 hp4).toSteps
    obtain ⟨hQ, hT⟩ := hm1 hSlt
    refine ⟨_, _, _, by simp [mmNSymA.res, mmNSymB.res, mmNSymC.res, mmNSymD.res], by simp [mmNSymA.res, mmNSymB.res, mmNSymC.res, mmNSymD.res],
      (((hstA.trans hstB).trans hstC).trans hstD).trans hret,
      ⟨by change s4.getReg .x1 &&& ~~~1#64 = _; rw [hrall .x1 (by decide)],
       fun r hr => by rw [MachineState.getReg_setPC]; exact hrall r hr,
       fun m _ => by rw [MachineState.getMem_setPC, hm4_m, hm3_m, hm2_m, hm1_m]⟩,
      ⟨by rw [MachineState.getReg_setPC, hT]; exact dA.1,
       by rw [MachineState.getReg_setPC, hT]; exact dA.2.1,
       by rw [MachineState.getReg_setPC, hT]; exact dA.2.2⟩,
      by rw [MachineState.getReg_setPC]; apply BitVec.eq_of_toNat_eq; rw [dQ, hs3_17, hQ, BitVec.toNat_ofNat]; omega⟩

private theorem mmCall_emu {s : MachineState} {off : BitVec 21}
    (hf : fetch emuSignImage s = some (.base (.JAL .x1 off)))
    (htgt : s.pc + signExtend21 off = NAT_PC_mulmod)
    (hal : (s.pc + 4#64) &&& ~~~1#64 = s.pc + 4#64) (acc x c : Nat)
    (hacc : acc < P_F) (hx : x ≤ 2 ^ 32) (hcP : c < P_F) (hcx : x = 2 ^ 32 → c < 2 ^ 32)
    (ha : NatRegs s .x10 .x11 .x12 acc) (h13 : s.getReg .x13 = BitVec.ofNat 64 x) (hcr : NatRegs s .x14 .x15 .x16 c) :
    ∃ t k cyc, k ≤ 46 ∧ cyc ≤ 67 ∧ Steps emuSignImage s k cyc t ∧ t.pc = s.pc + 4#64 ∧ RegsPreserved (.x1 :: mulmodClob) s t ∧ (∀ m, t.getMem m = s.getMem m) ∧
      NatRegs t .x10 .x11 .x12 ((acc * x + c) % P_F) ∧ t.getReg .x17 = BitVec.ofNat 64 ((acc * x + c) / P_F) := by
  have s1 : Steps emuSignImage s 1 1 ((s.setReg .x1 (s.pc + 4#64)).setPC (s.pc + signExtend21 off)) := (SafeSteps.of_jal_ra hf).toSteps
  have hr : ∀ r, r ≠ .x1 → ((s.setReg .x1 (s.pc + 4#64)).setPC (s.pc + signExtend21 off)).getReg r = s.getReg r :=
    fun r h => jal_getReg_ne s _ _ h
  have h1 := jal_getReg_x1 s (s.pc + 4#64) (s.pc + signExtend21 off)
  have hm := jal_getMem s (s.pc + 4#64) (s.pc + signExtend21 off)
  have hupc : ((s.setReg .x1 (s.pc + 4#64)).setPC (s.pc + signExtend21 off)).pc = NAT_PC_mulmod := htgt
  generalize (s.setReg .x1 (s.pc + 4#64)).setPC (s.pc + signExtend21 off) = u at *
  obtain ⟨t, k, cyc, hk, hcyc, st, ⟨rp, rr, rm⟩, v1, v2⟩ := mulmod_emu u hupc acc x c hacc hx hcP hcx
    ⟨(hr _ (by decide)).trans ha.1, (hr _ (by decide)).trans ha.2.1, (hr _ (by decide)).trans ha.2.2⟩ ((hr _ (by decide)).trans h13)
    ⟨(hr _ (by decide)).trans hcr.1, (hr _ (by decide)).trans hcr.2.1, (hr _ (by decide)).trans hcr.2.2⟩
  refine ⟨t, 1 + k, 1 + cyc, by omega, by omega, s1.trans st, by rw [rp, h1, hal], fun r h => ?_, fun m => (rm m (by simp)).trans (hm m), v1, v2⟩
  simp only [List.mem_cons, not_or] at h
  exact (rr r h.2).trans (hr r h.1)

private def cfNProC : List (BitVec 32) := NAT_CODE_cf_limbs.take 3
private def cfNDecC : List (BitVec 32) := (NAT_CODE_cf_limbs.drop 6).take 2
private def cfNEpiC : List (BitVec 32) := (NAT_CODE_cf_limbs.drop 8).take 5

shrincs_block cfNProS := symRun {} cfNProC NAT_PC_cf_limbs 8
shrincs_block cfNDecS := symRun {} cfNDecC (NAT_PC_cf_limbs + BitVec.ofNat 64 (4 * 6)) 10
shrincs_block cfNEpiS := symRun {} cfNEpiC (NAT_PC_cf_limbs + BitVec.ofNat 64 (4 * 8)) 10

private theorem steps_lwu_x14 {s : MachineState}
    (hf : fetch emuSignImage s = some (.base (.LWU .x14 .x21 0#12)))
    (hv : accessValid (s.getReg .x21) 4 = true) :
    Steps emuSignImage s 1 1
      ((s.setReg .x14 ((s.getWord32 (s.getReg .x21)).zeroExtend 64)).setPC (s.pc + 4#64)) := by
  have haddr : s.getReg .x21 + signExtend12 0#12 = s.getReg .x21 := by
    rw [show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
  have hs : ordinaryStep s (.base (.LWU .x14 .x21 0#12)) =
      some ((s.setReg .x14 ((s.getWord32 (s.getReg .x21)).zeroExtend 64)).setPC (s.pc + 4#64)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, haddr, hv, execInstrBr]
  exact Steps.step hf hs (Steps.refl _)

private theorem steps_sw_x17 {s : MachineState}
    (hf : fetch emuSignImage s = some (.base (.SW .x21 .x17 0#12)))
    (hv : accessValid (s.getReg .x21) 4 = true) :
    Steps emuSignImage s 1 1
      ((s.setWord32 (s.getReg .x21) ((s.getReg .x17).truncate 32)).setPC (s.pc + 4#64)) := by
  have haddr : s.getReg .x21 + signExtend12 0#12 = s.getReg .x21 := by
    rw [show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
  have hs : ordinaryStep s (.base (.SW .x21 .x17 0#12)) =
      some ((s.setWord32 (s.getReg .x21) ((s.getReg .x17).truncate 32)).setPC (s.pc + 4#64)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, haddr, hv, execInstrBr]
  exact Steps.step hf hs (Steps.refl _)

private theorem getReg_setWord32_nat (s : MachineState) (a : Word) (v : BitVec 32) (r : Reg) :
    (s.setWord32 a v).getReg r = s.getReg r := by cases r <;> rfl

private theorem alignToDword_lo_nat (j : Nat) (hj : j < 52) :
    alignToDword (BitVec.ofNat 64 (0x4000 + 8 * j)) = BitVec.ofNat 64 (0x4000 + 8 * j) ∧
    (byteOffset (BitVec.ofNat 64 (0x4000 + 8 * j))) / 4 = 0 :=
  (by decide +kernel : ∀ j < 52,
    alignToDword (BitVec.ofNat 64 (0x4000 + 8 * j)) = BitVec.ofNat 64 (0x4000 + 8 * j) ∧
    (byteOffset (BitVec.ofNat 64 (0x4000 + 8 * j))) / 4 = 0) j hj

private theorem alignToDword_hi_nat (j : Nat) (hj : j < 52) :
    alignToDword (BitVec.ofNat 64 (0x4000 + 8 * j + 4)) = BitVec.ofNat 64 (0x4000 + 8 * j) ∧
    (byteOffset (BitVec.ofNat 64 (0x4000 + 8 * j + 4))) / 4 = 1 :=
  (by decide +kernel : ∀ j < 52,
    alignToDword (BitVec.ofNat 64 (0x4000 + 8 * j + 4)) = BitVec.ofNat 64 (0x4000 + 8 * j) ∧
    (byteOffset (BitVec.ofNat 64 (0x4000 + 8 * j + 4))) / 4 = 1) j hj

private theorem extractWord32_1_ofNat (w : Nat) (hw : w < 2 ^ 64) :
    (extractWord32 (BitVec.ofNat 64 w) 1).zeroExtend 64 = BitVec.ofNat 64 (w / 2 ^ 32) := by
  apply BitVec.eq_of_toNat_eq
  simp only [extractWord32, BitVec.zeroExtend_eq_setWidth, BitVec.truncate_eq_setWidth,
    BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  omega

private theorem mask32_tb_nat : ∀ k < 64, Nat.testBit 4294967295 k = decide (k < 32) := by decide

private theorem extractWord32_0_replaceWord32_1 (w : Word) (v : BitVec 32) :
    (extractWord32 (replaceWord32 w 1 v) 0).zeroExtend 64 = BitVec.ofNat 64 (w.toNat % 2 ^ 32) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [extractWord32, replaceWord32, BitVec.zeroExtend_eq_setWidth, BitVec.truncate_eq_setWidth,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or, BitVec.getLsbD_and,
    BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and,
    Nat.zero_mul, Nat.zero_add, Nat.one_mul]
  by_cases h32 : i < 32
  · rw [Nat.testBit_mod_two_pow]; simp [h32, BitVec.getLsbD]
  · rw [Nat.testBit_mod_two_pow]; simp [h32]

private theorem replaceWord32_0_1 (w : Word) (qhi qlo : Nat) (h2 : qlo < 2 ^ 32) :
    replaceWord32 (replaceWord32 w 1 ((BitVec.ofNat 64 qhi).truncate 32)) 0 ((BitVec.ofNat 64 qlo).truncate 32) =
      BitVec.ofNat 64 (qhi * 2 ^ 32 + qlo) := by
  unfold replaceWord32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.truncate, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_ofNat, hi, decide_true,
    Bool.true_and, Nat.one_mul, Nat.zero_mul, Nat.sub_zero, Nat.not_lt_zero, decide_false, Bool.not_false]
  rw [mask32_tb_nat i hi]
  by_cases h32 : i < 32
  · simp only [h32, decide_true, Bool.not_true, Bool.and_false, Bool.false_or, Bool.true_and]
    rw [Nat.mul_comm, Nat.two_pow_add_eq_or_of_lt h2, Nat.testBit_or, Nat.testBit_two_pow_mul]
    simp [show ¬ (32 ≤ i) by omega]
  · have hge : 32 ≤ i := by omega
    have hlt : i - 32 < 64 := by omega
    have hlt32 : i - 32 < 32 := by omega
    rw [mask32_tb_nat (i - 32) hlt]
    simp only [h32, hlt32, hlt, decide_false, decide_true, Bool.false_and, Bool.or_false,
      Bool.not_false, Bool.and_true, Bool.not_true, Bool.and_false, Bool.false_or, Bool.true_and]
    rw [Nat.mul_comm, Nat.two_pow_add_eq_or_of_lt h2, Nat.testBit_or, Nat.testBit_two_pow_mul,
      Nat.testBit_lt_two_pow (lt_of_lt_of_le h2 (Nat.pow_le_pow_right (by decide) hge))]
    simp [hge]

private theorem cfHalf_nat (r c j hi : Nat) (hr : r < P_F) (hc32 : c < 2 ^ 32) (hj : j < 52) (hhi : hi < 2)
    (s : MachineState) (hpc : s.pc = NAT_PC_cf_limbs + BitVec.ofNat 64 (4 * 3))
    (h21 : s.getReg .x21 = BitVec.ofNat 64 (0x4000 + 8 * j + 4 * hi))
    (h19 : s.getReg .x19 = 0x4000#64) (h13 : s.getReg .x13 = BitVec.ofNat 64 (2 ^ 32))
    (h15 : s.getReg .x15 = 0#64) (h16 : s.getReg .x16 = 0#64) (hA : NatRegs s .x10 .x11 .x12 r)
    (hval : (s.getWord32 (BitVec.ofNat 64 (0x4000 + 8 * j + 4 * hi))).zeroExtend 64 = BitVec.ofNat 64 c) :
    ∃ t k cyc, k ≤ 50 ∧ cyc ≤ 71 ∧ Steps emuSignImage s k cyc t ∧
      t.pc = NAT_PC_cf_limbs + BitVec.ofNat 64 (4 * if j = 0 ∧ hi = 0 then 8 else 3) ∧
      RegsPreserved limbClob s t ∧
      t.getMem (BitVec.ofNat 64 (0x4000 + 8 * j)) =
        replaceWord32 (s.getMem (BitVec.ofNat 64 (0x4000 + 8 * j))) hi
          ((BitVec.ofNat 64 ((r * 2 ^ 32 + c) / P_F)).truncate 32) ∧
      (∀ m, m ≠ BitVec.ofNat 64 (0x4000 + 8 * j) → t.getMem m = s.getMem m) ∧
      (hi = 1 → t.getReg .x21 = BitVec.ofNat 64 (0x4000 + 8 * j)) ∧
      (∀ i, hi = 0 → j = i + 1 → t.getReg .x21 = BitVec.ofNat 64 (0x4000 + 8 * i + 4)) ∧
      NatRegs t .x10 .x11 .x12 ((r * 2 ^ 32 + c) % P_F) := by
  have hMB : MEMORY_BYTES = 2 ^ 24 := rfl
  have hAv : accessValid (BitVec.ofNat 64 (0x4000 + 8 * j + 4 * hi)) 4 = true :=
    accessValid_of_nat _ 4 (by simp only [BitVec.toNat_ofNat, hMB]; omega) (by simp only [BitVec.toNat_ofNat]; omega)
  have hAlW : alignToDword (BitVec.ofNat 64 (0x4000 + 8 * j + 4 * hi)) = BitVec.ofNat 64 (0x4000 + 8 * j) ∧
      (byteOffset (BitVec.ofNat 64 (0x4000 + 8 * j + 4 * hi))) / 4 = hi := by
    rcases (show hi = 0 ∨ hi = 1 by omega) with rfl | rfl
    · simpa using alignToDword_lo_nat j hj
    · simpa using alignToDword_hi_nat j hj
  have hfL : fetch emuSignImage s = some (.base (.LWU .x14 .x21 0#12)) :=
    (CodeAt.fetch_at codeAt_NAT_cf_limbs 3 0x000ae703#32 rfl s hpc).trans rfl
  have s1 := steps_lwu_x14 hfL (by rw [h21]; exact hAv)
  set t1 := (s.setReg .x14 ((s.getWord32 (s.getReg .x21)).zeroExtend 64)).setPC (s.pc + 4#64) with ht1
  have p1 : t1.pc = NAT_PC_cf_limbs + BitVec.ofNat 64 (4 * 4) := by change s.pc + 4#64 = _; rw [hpc]; decide
  have r1 : RegsPreserved [.x14] s t1 := fun r hr => by
    rw [ht1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by intro h; subst h; simp at hr)]
  have v1 : t1.getReg .x14 = BitVec.ofNat 64 c := by
    rw [ht1, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), h21]; exact hval
  have m1 : ∀ m, t1.getMem m = s.getMem m := fun m => by rw [ht1, MachineState.getMem_setPC, MachineState.getMem_setReg]
  have hf1 : fetch emuSignImage t1 = some (.base (.JAL .x1 (BitVec.ofInt 21 (-196)))) :=
    (CodeAt.fetch_at codeAt_NAT_cf_limbs 4 0xf3dff0ef#32 rfl t1 p1).trans rfl
  obtain ⟨t2, k2, cyc2, hk2, hcyc2, s2, p2, r2, m2, v2, u2⟩ := mmCall_emu hf1 (by rw [p1]; decide) (by rw [p1]; decide)
    r (2 ^ 32) c hr le_rfl (small_lt hc32) (fun _ => hc32)
    ⟨(r1 _ (by decide)).trans hA.1, (r1 _ (by decide)).trans hA.2.1, (r1 _ (by decide)).trans hA.2.2⟩
    ((r1 _ (by decide)).trans h13)
    (small_regs hc32 v1 ((r1 _ (by decide)).trans h15) ((r1 _ (by decide)).trans h16))
  have p2' : t2.pc = NAT_PC_cf_limbs + BitVec.ofNat 64 (4 * 5) := by rw [p2, p1]; decide
  have r12 : RegsPreserved limbClob s t2 := r1.trans r2 (by decide) (by decide)
  have t2_21 : t2.getReg .x21 = BitVec.ofNat 64 (0x4000 + 8 * j + 4 * hi) :=
    (r2 .x21 (by decide)).trans ((r1 .x21 (by decide)).trans h21)
  have hfS : fetch emuSignImage t2 = some (.base (.SW .x21 .x17 0#12)) :=
    (CodeAt.fetch_at codeAt_NAT_cf_limbs 5 0x011aa023#32 rfl t2 p2').trans rfl
  have s3 := steps_sw_x17 hfS (by rw [t2_21]; exact hAv)
  set t3 := (t2.setWord32 (t2.getReg .x21) ((t2.getReg .x17).truncate 32)).setPC (t2.pc + 4#64) with ht3
  have p3 : t3.pc = NAT_PC_cf_limbs + BitVec.ofNat 64 (4 * 6) := by change t2.pc + 4#64 = _; rw [p2']; decide
  have r3 : ∀ r, t3.getReg r = t2.getReg r := fun r => by rw [ht3, MachineState.getReg_setPC, getReg_setWord32_nat]
  have m3_eq : t3.getMem (BitVec.ofNat 64 (0x4000 + 8 * j)) =
      replaceWord32 (s.getMem (BitVec.ofNat 64 (0x4000 + 8 * j))) hi
        ((BitVec.ofNat 64 ((r * 2 ^ 32 + c) / P_F)).truncate 32) := by
    rw [ht3, MachineState.getMem_setPC, MachineState.setWord32, t2_21, hAlW.1, hAlW.2, u2,
        MachineState.getMem_setMem_eq, m2, m1]
  have m3_ne : ∀ m, m ≠ BitVec.ofNat 64 (0x4000 + 8 * j) → t3.getMem m = s.getMem m := fun m hm => by
    rw [ht3, MachineState.getMem_setPC, MachineState.setWord32, t2_21, hAlW.1,
        MachineState.getMem_setMem_ne hm, m2, m1]
  have s4 := symRun_sound cfNDecS (CodeAt.sub codeAt_NAT_cf_limbs 6 2 (by decide)) t3 p3 (by
    simp [Result.obligs, cfNDecS.res, Oblig.all])
  have e21 : t3.getReg .x21 = BitVec.ofNat 64 (0x4000 + 8 * j + 4 * hi) := (r3 .x21).trans t2_21
  have e19 : t3.getReg .x19 = 0x4000#64 := (r3 .x19).trans ((r12 .x19 (by decide)).trans h19)
  have eg : (BitVec.ofNat 64 (0x4000 + 8 * j + 4 * hi) + 18446744073709551612#64).toNat = 0x4000 + 8 * j + 4 * hi - 4 := by
    simp only [wadd, wof]; omega
  refine ⟨_, _, _, by simp [cfNDecS.res]; omega, by simp [cfNDecS.res]; omega, ((s1.trans s2).trans s3).trans s4, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Result.toState_pc, cfNDecS.res, E.eval, BinOp.eval, CmpOp.eval, e21, e19, bv_uge_eq, eg, decide_eq_true_eq]
    rw [show (0x4000#64 : Word).toNat = 0x4000 from rfl]
    by_cases h0 : j = 0 ∧ hi = 0
    · rw [if_pos h0, if_neg (by omega)]; decide
    · rw [if_neg h0, if_pos (by omega)]; decide
  · exact (r12.trans (show RegsPreserved [] t2 t3 from fun r _ => r3 r) (fun _ h => h) (by decide)).trans
      (SymState.regsPreserved (clob := [.x21]) rfl t3 _) (fun _ h => h) (by decide)
  · dsimp only [Result.toState]; rw [SymState.memEq_of_nil rfl t3 _]; exact m3_eq
  · intro m hm; dsimp only [Result.toState]; rw [SymState.memEq_of_nil rfl t3 _]; exact m3_ne m hm
  · intro hhi1; subst hhi1
    simp only [Result.toState_getReg, cfNDecS.res, RegFile.get, E.eval, BinOp.eval, e21]
    apply BitVec.eq_of_toNat_eq; simp only [wadd, wof]; omega
  · intro i hhi0 hji; subst hhi0 hji
    simp only [Result.toState_getReg, cfNDecS.res, RegFile.get, E.eval, BinOp.eval, e21]
    apply BitVec.eq_of_toNat_eq; simp only [wadd, wof]; omega
  · have r34 : RegsPreserved [.x21] t2 (cfNDecS.res.toState t3) :=
      fun r hr => (SymState.regsPreserved (clob := [.x21]) rfl t3 _ r hr).trans (r3 r)
    exact ⟨(r34 .x10 (by decide)).trans v2.1, (r34 .x11 (by decide)).trans v2.2.1, (r34 .x12 (by decide)).trans v2.2.2⟩

private theorem cfLimb_nat (r w j : Nat) (hr : r < P_F) (hw : w < 2 ^ 64) (hj : j < 52)
    (s : MachineState) (hpc : s.pc = NAT_PC_cf_limbs + BitVec.ofNat 64 (4 * 3))
    (h21 : s.getReg .x21 = BitVec.ofNat 64 (0x4000 + 8 * j + 4)) (h19 : s.getReg .x19 = 0x4000#64)
    (h13 : s.getReg .x13 = BitVec.ofNat 64 (2 ^ 32)) (h15 : s.getReg .x15 = 0#64) (h16 : s.getReg .x16 = 0#64)
    (hA : NatRegs s .x10 .x11 .x12 r)
    (hn : s.getMem (BitVec.ofNat 64 (0x4000 + 8 * j)) = BitVec.ofNat 64 w) :
    ∃ t k cyc, k ≤ 100 ∧ cyc ≤ 142 ∧ Steps emuSignImage s k cyc t ∧
      t.pc = NAT_PC_cf_limbs + BitVec.ofNat 64 (4 * if j = 0 then 8 else 3) ∧
      RegsPreserved limbClob s t ∧
      t.getMem (BitVec.ofNat 64 (0x4000 + 8 * j)) = BitVec.ofNat 64 ((r * 2 ^ 64 + w) / P_F) ∧
      (∀ m, m ≠ BitVec.ofNat 64 (0x4000 + 8 * j) → t.getMem m = s.getMem m) ∧
      (∀ i, j = i + 1 → t.getReg .x21 = BitVec.ofNat 64 (0x4000 + 8 * i + 4)) ∧
      NatRegs t .x10 .x11 .x12 ((r * 2 ^ 64 + w) % P_F) := by
  have hhi : w / 2 ^ 32 < 2 ^ 32 := by omega
  have hlo : w % 2 ^ 32 < 2 ^ 32 := by omega
  have hP : 0 < P_F := by norm_num [P_F]
  have hAlH := alignToDword_hi_nat j hj
  have hAlL := alignToDword_lo_nat j hj
  have hvalH : (s.getWord32 (BitVec.ofNat 64 (0x4000 + 8 * j + 4 * 1))).zeroExtend 64 = BitVec.ofNat 64 (w / 2 ^ 32) := by
    simp only [Nat.mul_one, MachineState.getWord32, hAlH.1, hAlH.2, hn]
    exact extractWord32_1_ofNat w hw
  obtain ⟨u, k1, cyc1, hk1, hcyc1, su, upc, ur, umEq, umNe, u21, -, uA⟩ :=
    cfHalf_nat r (w / 2 ^ 32) j 1 hr hhi hj (by decide) s hpc h21 h19 h13 h15 h16 hA hvalH
  simp only [show ¬(j = 0 ∧ (1 : Nat) = 0) by omega, ite_false] at upc
  have hvalL : (u.getWord32 (BitVec.ofNat 64 (0x4000 + 8 * j + 4 * 0))).zeroExtend 64 = BitVec.ofNat 64 (w % 2 ^ 32) := by
    simp only [Nat.mul_zero, Nat.add_zero, MachineState.getWord32, hAlL.1, hAlL.2, umEq, hn]
    rw [extractWord32_0_replaceWord32_1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw]
  obtain ⟨t, k2, cyc2, hk2, hcyc2, st, tpc, tr, tmEq, tmNe, -, t21, tA⟩ :=
    cfHalf_nat _ (w % 2 ^ 32) j 0 (Nat.mod_lt _ hP) hlo hj (by decide) u upc (u21 rfl)
      ((ur .x19 (by decide)).trans h19) ((ur .x13 (by decide)).trans h13)
      ((ur .x15 (by decide)).trans h15) ((ur .x16 (by decide)).trans h16) uA hvalL
  rw [← (half_math r w).1] at tA
  refine ⟨t, k1 + k2, cyc1 + cyc2, by omega, by omega, su.trans st, by simpa using tpc, ur.trans tr (fun _ h => h) (fun _ h => h), ?_,
    fun m hm => (tmNe m hm).trans (umNe m hm), fun i hi => t21 i rfl hi, tA⟩
  rw [tmEq, umEq, hn, replaceWord32_0_1 _ _ _ (half_lt (Nat.mod_lt _ hP) hlo), ← (half_math r w).2]

private theorem cfLimbs_loop_nat (n X : Nat) (hn : n ≤ 52) :
    ∀ j < n, ∀ s : MachineState, s.pc = NAT_PC_cf_limbs + BitVec.ofNat 64 (4 * 3) →
      s.getReg .x21 = BitVec.ofNat 64 (0x4000 + 8 * j + 4) → s.getReg .x19 = 0x4000#64 →
      s.getReg .x13 = BitVec.ofNat 64 (2 ^ 32) → s.getReg .x15 = 0#64 → s.getReg .x16 = 0#64 →
      NatRegs s .x10 .x11 .x12 (X / 2 ^ (64 * (j + 1)) % P_F) → Lims s (j + 1) X →
      ∃ t k cyc, k ≤ 100 * (j + 1) ∧ cyc ≤ 142 * (j + 1) ∧ Steps emuSignImage s k cyc t ∧
        t.pc = NAT_PC_cf_limbs + BitVec.ofNat 64 (4 * 8) ∧ RegsPreserved limbClob s t ∧
        Lims t (j + 1) (X / P_F) ∧ MemEqOutside [(0x4000, 0x4000 + 8 * (j + 1))] s t ∧
        NatRegs t .x10 .x11 .x12 (X % P_F) := by
  have hP : 0 < P_F := by norm_num [P_F]
  have key : ∀ j < n, ∀ s : MachineState, s.pc = NAT_PC_cf_limbs + BitVec.ofNat 64 (4 * 3) →
      s.getReg .x21 = BitVec.ofNat 64 (0x4000 + 8 * j + 4) → s.getReg .x19 = 0x4000#64 →
      s.getReg .x13 = BitVec.ofNat 64 (2 ^ 32) → s.getReg .x15 = 0#64 → s.getReg .x16 = 0#64 →
      NatRegs s .x10 .x11 .x12 (X / 2 ^ (64 * (j + 1)) % P_F) → Lims s (j + 1) X →
      ∃ t k cyc, k ≤ 100 ∧ cyc ≤ 142 ∧ Steps emuSignImage s k cyc t ∧
        t.pc = NAT_PC_cf_limbs + BitVec.ofNat 64 (4 * if j = 0 then 8 else 3) ∧ RegsPreserved limbClob s t ∧
        t.getMem (BitVec.ofNat 64 (0x4000 + 8 * j)) = BitVec.ofNat 64 (X / P_F / 2 ^ (64 * j)) ∧
        (∀ m, m ≠ BitVec.ofNat 64 (0x4000 + 8 * j) → t.getMem m = s.getMem m) ∧
        (∀ i, j = i + 1 → t.getReg .x21 = BitVec.ofNat 64 (0x4000 + 8 * i + 4)) ∧
        NatRegs t .x10 .x11 .x12 (X / 2 ^ (64 * j) % P_F) := by
    intro j hj s hpc h21 h19 h13 h15 h16 hA hL
    have hY : X / 2 ^ (64 * (j + 1)) = X / 2 ^ (64 * j) / 2 ^ 64 := by rw [Nat.div_div_eq_div_mul, ← pow_add]; rfl
    have hY2 : X / P_F / 2 ^ (64 * j) = X / 2 ^ (64 * j) / P_F := by rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.mul_comm]
    have hl := hL j (by omega)
    rw [hY] at hA; rw [hY2]
    generalize X / 2 ^ (64 * j) = Y at *
    have hw : BitVec.ofNat 64 Y = BitVec.ofNat 64 (Y % 2 ^ 64) := BitVec.eq_of_toNat_eq (by simp only [wof]; omega)
    obtain ⟨t, k, cyc, hk, hcyc, st, pt, rt, l1, l2, e, vt⟩ := cfLimb_nat _ _ j (Nat.mod_lt _ hP) (Nat.mod_lt _ (by decide)) (by omega) s hpc h21 h19 h13 h15 h16 hA (hl.trans hw)
    rw [(limb_math Y).1] at vt; rw [(limb_math Y).2] at l1
    exact ⟨t, k, cyc, hk, hcyc, st, pt, rt, l1, l2, e, vt⟩
  intro j
  induction j with
  | zero =>
    intro hj s hpc h21 h19 h13 h15 h16 hA hL
    obtain ⟨t, k, cyc, hk, hcyc, st, pt, rt, l1, l2, -, vt⟩ := key 0 hj s hpc h21 h19 h13 h15 h16 hA hL
    refine ⟨t, k, cyc, by omega, by omega, st, pt, rt, fun i hi => ?_, fun m hm => l2 m ?_, by simpa using vt⟩
    · obtain rfl : i = 0 := by omega
      exact l1
    · rintro rfl; have := hm _ (List.mem_singleton_self _); rw [bv_ofNat_toNat_of_lt (by omega)] at this; omega
  | succ j ih =>
    intro hj s hpc h21 h19 h13 h15 h16 hA hL
    obtain ⟨t, k1, c1, hk1, hc1, st, pt, rt, l1, l2, e, vt⟩ := key (j + 1) hj s hpc h21 h19 h13 h15 h16 hA hL
    obtain ⟨u, k2, c2, hk2, hc2, su, pu, ru, lu, mu, vu⟩ := ih (by omega) t pt (e j rfl) ((rt _ (by decide)).trans h19) ((rt _ (by decide)).trans h13)
      ((rt _ (by decide)).trans h15) ((rt _ (by decide)).trans h16) vt
      (fun i hi => by rw [l2 _ (adr_ne (by omega) (by omega) (by omega))]; exact hL i (by omega))
    refine ⟨u, k1 + k2, c1 + c2, by omega, by omega, st.trans su, pu, rt.trans ru (fun _ h => h) (fun _ h => h), fun i hi => ?_, fun m hm => ?_, vu⟩
    · by_cases h : i = j + 1
      · subst h; rw [mu, l1]; intro r hr; rw [List.mem_singleton.1 hr, bv_ofNat_toNat_of_lt (by omega)]; right; simp only; omega
      · exact lu i (by omega)
    · have h0 := hm _ (List.mem_singleton_self _)
      rw [mu, l2]
      · rintro rfl; rw [bv_ofNat_toNat_of_lt (by omega)] at h0; simp only at h0; omega
      · intro r hr; rw [List.mem_singleton.1 hr]; simp only at h0 ⊢; omega

/-- Complete 13w native `cf_limbs` (`NAT_PC_cf_limbs` → `SG_PC_VM_FETCH`), writing `a0/a1/a2` to
    `SG_VM_REGS + 32/40/48` and advancing `s2` by `+80#64` (slot 1069 → slot 1079 = `coefs[65]`). -/
theorem cfLimbs_emu (n X j : Nat) (hn : n ≤ 52) (hj : j < n) (s : MachineState)
    (hpc : s.pc = NAT_PC_cf_limbs)
    (hs0 : s.getReg .x8 = 0xfce000#64) (hs1 : s.getReg .x9 = SG_VM_REGS) (hs4 : s.getReg .x20 = SG_PC_S4_BASE)
    (hm21 : s.getMem (SG_VM_REGS + 184#64) = BitVec.ofNat 64 (0x4000 + 8 * j))
    (h13 : s.getReg .x13 = BitVec.ofNat 64 (2 ^ 32)) (h15 : s.getReg .x15 = 0#64) (h16 : s.getReg .x16 = 0#64)
    (hA : NatRegs s .x10 .x11 .x12 (X / 2 ^ (64 * (j + 1)) % P_F)) (hL : Lims s (j + 1) X) :
    ∃ t k cyc, k ≤ 100 * (j + 1) + 8 ∧ cyc ≤ 142 * (j + 1) + 8 ∧ Steps emuSignImage s k cyc t ∧
      t.pc = SG_PC_VM_FETCH ∧
      t.getReg .x8 = 0xfce000#64 ∧ t.getReg .x9 = SG_VM_REGS ∧
      t.getReg .x18 = s.getReg .x18 + 80#64 ∧ t.getReg .x20 = SG_PC_S4_BASE ∧
      Lims t (j + 1) (X / P_F) ∧
      t.getMem (SG_VM_REGS + 32#64) = BitVec.ofNat 64 (X % P_F) ∧
      t.getMem (SG_VM_REGS + 40#64) = BitVec.ofNat 64 (X % P_F / 2 ^ 64) ∧
      t.getMem (SG_VM_REGS + 48#64) = BitVec.ofNat 64 (X % P_F / 2 ^ 128) ∧
      MemEqOutside [(0x4000, 0x4000 + 8 * (j + 1)), (SG_VM_REGS.toNat + 32, SG_VM_REGS.toNat + 56)] s t := by
  have st0 := symRun_sound cfNProS (CodeAt.sub codeAt_NAT_cf_limbs 0 3 (by decide)) s (by simpa using hpc) (by
    simp only [Result.obligs, cfNProS.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs1, SG_VM_REGS]; decide)
  set u := cfNProS.res.toState s with hu
  have hur : RegsPreserved [.x19, .x21] s u := SymState.regsPreserved rfl s _
  have hum : ∀ m, u.getMem m = s.getMem m := SymState.memEq_of_nil rfl s _
  have hupc : u.pc = NAT_PC_cf_limbs + BitVec.ofNat 64 (4 * 3) := by
    simp only [hu, Result.toState_pc, cfNProS.res, E.eval]; decide
  have hu21 : u.getReg .x21 = BitVec.ofNat 64 (0x4000 + 8 * j + 4) := by
    simp only [hu, Result.toState_getReg, cfNProS.res, RegFile.get, E.eval, Addr.eval, BinOp.eval, hs1, hm21]
    apply BitVec.eq_of_toNat_eq; simp only [wadd, wof]; omega
  have hu19 : u.getReg .x19 = 0x4000#64 := by
    simp only [hu, Result.toState_getReg, cfNProS.res, RegFile.get, E.eval]
  obtain ⟨v, k1, c1, hk1, hc1, st1, hvpc, hvr, hvL, hvM, hvA⟩ := cfLimbs_loop_nat n X hn j hj u hupc hu21 hu19
    ((hur .x13 (by decide)).trans h13) ((hur .x15 (by decide)).trans h15) ((hur .x16 (by decide)).trans h16)
    ⟨(hur .x10 (by decide)).trans hA.1, (hur .x11 (by decide)).trans hA.2.1, (hur .x12 (by decide)).trans hA.2.2⟩
    (fun i hi => (hum _).trans (hL i hi))
  have hv9 : v.getReg .x9 = SG_VM_REGS := (hvr .x9 (by decide)).trans ((hur .x9 (by decide)).trans hs1)
  have st2 := symRun_sound cfNEpiS (CodeAt.sub codeAt_NAT_cf_limbs 8 5 (by decide)) v hvpc (by
    simp only [Result.obligs, cfNEpiS.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hv9, SG_VM_REGS]; decide)
  set t := cfNEpiS.res.toState v with ht
  have htr : RegsPreserved [.x18] v t := SymState.regsPreserved rfl v _
  have htm : ∀ m, t.getMem m =
      if m = SG_VM_REGS + 48#64 then v.getReg .x12
      else if m = SG_VM_REGS + 40#64 then v.getReg .x11
      else if m = SG_VM_REGS + 32#64 then v.getReg .x10
      else v.getMem m := fun m => by
    simp only [ht, Result.toState_getMem, cfNEpiS.res, memEval, Addr.eval, E.eval, hv9]
  refine ⟨t, _, _, by simp [cfNProS.res, cfNEpiS.res]; omega, by simp [cfNProS.res, cfNEpiS.res]; omega, (st0.trans st1).trans st2,
    by simp only [ht, Result.toState_pc, cfNEpiS.res, E.eval]; decide,
    (htr .x8 (by decide)).trans ((hvr .x8 (by decide)).trans ((hur .x8 (by decide)).trans hs0)),
    (htr .x9 (by decide)).trans hv9,
    by simp only [ht, Result.toState_getReg, cfNEpiS.res, RegFile.get, E.eval, BinOp.eval,
         hvr .x18 (by decide), hur .x18 (by decide)],
    (htr .x20 (by decide)).trans ((hvr .x20 (by decide)).trans ((hur .x20 (by decide)).trans hs4)),
    fun i hi => by
      rw [htm]
      have hne : ∀ o : Nat, o ≤ 48 → BitVec.ofNat 64 (0x4000 + 8 * i) ≠ SG_VM_REGS + BitVec.ofNat 64 o := fun o ho heq => by
        have := congrArg BitVec.toNat heq; simp only [SG_VM_REGS, BitVec.toNat_add, BitVec.toNat_ofNat] at this; omega
      rw [if_neg (hne 48 (by decide)), if_neg (hne 40 (by decide)), if_neg (hne 32 (by decide))]
      exact hvL i hi,
    by rw [htm, if_neg (by decide), if_neg (by decide), if_pos rfl]; exact hvA.1,
    by rw [htm, if_neg (by decide), if_pos rfl]; exact hvA.2.1,
    by rw [htm, if_pos rfl]; exact hvA.2.2,
    fun m hm => by
      have h1 := hm _ (List.mem_cons_self ..)
      have h2 := hm _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      have hne : ∀ o : Nat, 32 ≤ o → o < 56 → m ≠ SG_VM_REGS + BitVec.ofNat 64 o := fun o ho1 ho2 heq => by
        rw [heq] at h2; simp only [SG_VM_REGS, BitVec.toNat_add, BitVec.toNat_ofNat] at h2; omega
      rw [htm, if_neg (hne 48 (by decide) (by decide)), if_neg (hne 40 (by decide) (by decide)),
          if_neg (hne 32 (by decide) (by decide)), hvM m (by simpa using h1), hum]⟩

/-! #### 3b. Native `poly_at` (`NAT_PC_poly_at`, 13w calling `NAT_PC_mulmod` -> `SG_PC_NAT_RET`) -/

def polyAtNatClob : List Reg := [.x1, .x3, .x4, .x13, .x14, .x15, .x16] ++ mulmodClob
private def paLoopClob : List Reg := [.x1, .x3, .x14, .x15, .x16] ++ mulmodClob

private def paNProC : List (BitVec 32) := NAT_CODE_poly_at.take 6
private def paNL1C  : List (BitVec 32) := (NAT_CODE_poly_at.drop 6).take 3
private def paNL2C  : List (BitVec 32) := (NAT_CODE_poly_at.drop 10).take 2
private def paNEpiC : List (BitVec 32) := (NAT_CODE_poly_at.drop 12).take 1

shrincs_block paNProS := symRun {} paNProC NAT_PC_poly_at 10
shrincs_block paNL1S  := symRun {} paNL1C  0x1000#64 8
shrincs_block paNL2S  := symRun {} paNL2C  0x1000#64 8
shrincs_block paNEpiS := symRun {} paNEpiC (NAT_PC_poly_at + BitVec.ofNat 64 (4 * 12)) 4

private theorem av_word_nat {w : Word} (h8 : w.toNat % 8 = 0) (hhi : w.toNat + 8 ≤ MEMORY_BYTES) :
    accessValid w 8 = true := by
  have h := accessValid_of_align8 h8 hhi
  rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at h

private theorem paStep_nat (x acc c i : Nat) (a : Word) (hx : x < 2 ^ 32)
    (ha8 : a.toNat % 8 = 0) (ha1 : 32 ≤ a.toNat) (ha2 : a.toNat + 808 ≤ MEMORY_BYTES)
    (hi : i < 25) (hacc : acc < P_F) (hcP : c < P_F) (s : MachineState)
    (hpc : s.pc = NAT_PC_poly_at + BitVec.ofNat 64 (4 * 6))
    (h3 : s.getReg .x3 = a + BitVec.ofNat 64 (32 * i)) (h4 : s.getReg .x4 = a)
    (h13 : s.getReg .x13 = BitVec.ofNat 64 x) (hA : NatRegs s .x10 .x11 .x12 acc)
    (hn : NodeAt s (a + BitVec.ofNat 64 (32 * i)) (BitVec.ofNat 129 c)) :
    ∃ t k cyc, k ≤ 51 ∧ cyc ≤ 72 ∧ Steps emuSignImage s k cyc t ∧
      t.pc = NAT_PC_poly_at + BitVec.ofNat 64 (4 * if i = 0 then 12 else 6) ∧
      RegsPreserved paLoopClob s t ∧ (∀ m, t.getMem m = s.getMem m) ∧
      (∀ j, i = j + 1 → t.getReg .x3 = a + BitVec.ofNat 64 (32 * j)) ∧
      t.getReg .x13 = BitVec.ofNat 64 x ∧ NatRegs t .x10 .x11 .x12 ((acc * x + c) % P_F) := by
  have hMB : MEMORY_BYTES = 16777216 := rfl
  have hA8 : (a + BitVec.ofNat 64 (32 * i)).toNat = a.toNat + 32 * i := add_nat (by omega)
  rw [nodeAt_nat hcP] at hn
  have s1 := symRun_reloc paNL1S rfl (CodeAt.sub codeAt_NAT_poly_at 6 3 (by decide)) s hpc (by
    simp only [Result.obligs, paNL1S.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h3, BitVec.add_zero]
    refine ⟨?_, ?_, ?_⟩ <;> apply av_word_nat <;> simp only [BitVec.toNat_add, hA8, BitVec.toNat_ofNat] <;> omega)
  set t1 := paNL1S.res.st.toState s (paNL1S.res.pc.eval s + (NAT_PC_poly_at + BitVec.ofNat 64 (4 * 6) - 0x1000#64)) with ht1
  have r1 : RegsPreserved [.x14, .x15, .x16] s t1 := SymState.regsPreserved rfl s _
  have m1 : ∀ m, t1.getMem m = s.getMem m := SymState.memEq_of_nil rfl s _
  have v1 : NatRegs t1 .x14 .x15 .x16 c := by
    simp only [NatRegs, ht1, SymState.toState_getReg, paNL1S.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, h3, BitVec.add_zero, hn.1, hn.2.1, hn.2.2, and_self]
  have p1 : t1.pc = NAT_PC_poly_at + BitVec.ofNat 64 (4 * 9) :=
    bv_reloc_off NAT_PC_poly_at _ _ _ (by simp [paNL1S.res, E.eval])
  have hf : fetch emuSignImage t1 = some (.base (.JAL .x1 (BitVec.ofInt 21 (-1672)))) :=
    (CodeAt.fetch_at codeAt_NAT_poly_at 9 0x979ff0ef#32 rfl t1 p1).trans rfl
  obtain ⟨t2, k2, cyc2, hk2, hcyc2, s2, p2, r2, m2, v2, -⟩ := mmCall_emu hf (by rw [p1]; decide) (by rw [p1]; decide)
    acc x c hacc hx.le hcP (fun h => absurd h (by omega))
    ⟨(r1 _ (by decide)).trans hA.1, (r1 _ (by decide)).trans hA.2.1, (r1 _ (by decide)).trans hA.2.2⟩
    ((r1 _ (by decide)).trans h13) v1
  have p2' : t2.pc = NAT_PC_poly_at + BitVec.ofNat 64 (4 * 10) := by rw [p2, p1]; decide
  have s3 := symRun_reloc paNL2S rfl (CodeAt.sub codeAt_NAT_poly_at 10 2 (by decide)) t2 p2'
    (by simp [Result.obligs, paNL2S.res, Oblig.all])
  have r12 : RegsPreserved paLoopClob s t2 := r1.trans r2 (by decide) (by decide)
  have e3 : t2.getReg .x3 = a + BitVec.ofNat 64 (32 * i) :=
    (r2 .x3 (by decide)).trans ((r1 .x3 (by decide)).trans h3)
  have e4 : t2.getReg .x4 = a := (r12 .x4 (by decide)).trans h4
  have e13 : t2.getReg .x13 = BitVec.ofNat 64 x := (r12 .x13 (by decide)).trans h13
  have eg : (a + BitVec.ofNat 64 (32 * i) + 18446744073709551584#64).toNat = a.toNat + 32 * i - 32 := by
    rw [BitVec.toNat_add, hA8, BitVec.toNat_ofNat]; omega
  refine ⟨_, _, _, by simp [paNL1S.res, paNL2S.res]; omega, by simp [paNL1S.res, paNL2S.res]; omega, (s1.trans s2).trans s3,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [SymState.toState_pc, paNL2S.res, E.eval, BinOp.eval, CmpOp.eval, e3, e4, bv_uge_eq, eg, decide_eq_true_eq]
    by_cases h0 : i = 0
    · rw [if_pos h0, if_neg (by omega)]
      exact bv_reloc_off NAT_PC_poly_at _ _ _ (by decide)
    · rw [if_neg h0, if_pos (by omega)]
      exact bv_reloc_off NAT_PC_poly_at _ _ _ (by decide)
  · exact r12.trans (SymState.regsPreserved (clob := [.x3]) rfl t2 _) (fun _ h => h) (by decide)
  · intro m; rw [SymState.memEq_of_nil rfl t2 _ m, m2 m, m1 m]
  · rintro j rfl
    simp only [SymState.toState_getReg, paNL2S.res, RegFile.get, E.eval, BinOp.eval, e3]
    apply BitVec.eq_of_toNat_eq
    rw [eg, add_nat (by omega)]; omega
  · exact (SymState.regsPreserved (clob := [.x3]) rfl t2 _ .x13 (by decide)).trans e13
  · exact ⟨(SymState.regsPreserved (clob := [.x3]) rfl t2 _ .x10 (by decide)).trans v2.1,
           (SymState.regsPreserved (clob := [.x3]) rfl t2 _ .x11 (by decide)).trans v2.2.1,
           (SymState.regsPreserved (clob := [.x3]) rfl t2 _ .x12 (by decide)).trans v2.2.2⟩

private theorem paLoop_nat (x : Nat) (a : Word) (cs : List Nat) (hx : x < 2 ^ 32)
    (ha8 : a.toNat % 8 = 0) (ha1 : 32 ≤ a.toNat) (ha2 : a.toNat + 808 ≤ MEMORY_BYTES)
    (hlen : cs.length ≤ 25) (hlt : ∀ y ∈ cs, y < P_F) :
    ∀ i < cs.length, ∀ s : MachineState, s.pc = NAT_PC_poly_at + BitVec.ofNat 64 (4 * 6) →
      s.getReg .x3 = a + BitVec.ofNat 64 (32 * i) → s.getReg .x4 = a →
      s.getReg .x13 = BitVec.ofNat 64 x → NatRegs s .x10 .x11 .x12 (polyAt x (cs.drop (i + 1))) →
      (∀ j < cs.length, NodeAt s (a + BitVec.ofNat 64 (32 * j)) (BitVec.ofNat 129 (cs.getD j 0))) →
      ∃ t k cyc, k ≤ 51 * (i + 1) ∧ cyc ≤ 72 * (i + 1) ∧ Steps emuSignImage s k cyc t ∧
        t.pc = NAT_PC_poly_at + BitVec.ofNat 64 (4 * 12) ∧
        RegsPreserved paLoopClob s t ∧ (∀ m, t.getMem m = s.getMem m) ∧ NatRegs t .x10 .x11 .x12 (polyAt x cs) := by
  intro i
  induction i with
  | zero =>
    intro hi s hpc h3 h4 h13 hacc hmem
    obtain ⟨t, k, cyc, hk, hcyc, st, pt, rt, mt, _, _, vt⟩ :=
      paStep_nat x _ _ 0 a hx ha8 ha1 ha2 (by omega) (polyAt_lt x _) (hlt _ (getD_mem hi)) s hpc h3 h4 h13 hacc (hmem _ hi)
    rw [← polyAt_drop x cs 0 hi] at vt
    exact ⟨t, k, cyc, by omega, by omega, st, pt, rt, mt, vt⟩
  | succ i ih =>
    intro hi s hpc h3 h4 h13 hacc hmem
    obtain ⟨u, k1, c1, hk1, hc1, s1, pu, ru, mu, e3, e13, vu⟩ :=
      paStep_nat x _ _ (i + 1) a hx ha8 ha1 ha2 (by omega) (polyAt_lt x _) (hlt _ (getD_mem hi)) s hpc h3 h4 h13 hacc (hmem _ hi)
    rw [← polyAt_drop x cs (i + 1) hi] at vu
    obtain ⟨t, k2, c2, hk2, hc2, s2, pt, rt, mt, vt⟩ := ih (by omega) u pu (e3 i rfl) ((ru .x4 (by decide)).trans h4) e13 vu
      (fun j hj => by have h := hmem j hj; simpa only [NodeAt, mu] using h)
    exact ⟨t, k1 + k2, c1 + c2, by omega, by omega, s1.trans s2, pt, ru.trans rt (fun _ h => h) (fun _ h => h),
      fun m => (mt m).trans (mu m), vt⟩

/-- Complete 13w native `poly_at` (`NAT_PC_poly_at` calling `NAT_PC_mulmod` → `SG_PC_NAT_RET`),
    preserving `{.x8, .x9, .x20} ∪ cbHostKeep` and writing zero memory
    (`≤ 7 + 51 * cs.length ≤ 1282` steps, `≤ 7 + 72 * cs.length ≤ 1807` cycles). -/
theorem polyAt_emu (s : MachineState) (hpc : s.pc = NAT_PC_poly_at)
    (x : Nat) (a : Word) (cs : List Nat) (hx : x < 2 ^ 32)
    (ha8 : a.toNat % 8 = 0) (ha1 : 32 ≤ a.toNat) (ha2 : a.toNat + 808 ≤ MEMORY_BYTES)
    (hpos : 0 < cs.length) (hlen : cs.length ≤ 25) (hlt : ∀ y ∈ cs, y < P_F)
    (hmem : ∀ j < cs.length, NodeAt s (a + BitVec.ofNat 64 (32 * j)) (BitVec.ofNat 129 (cs.getD j 0)))
    (hlast : s.getMem (a + 800#64) = a + BitVec.ofNat 64 (32 * (cs.length - 1)))
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 x) (ha1' : s.getReg .x11 = a) :
    ∃ t k cyc, k ≤ 7 + 51 * cs.length ∧ cyc ≤ 7 + 72 * cs.length ∧ Steps emuSignImage s k cyc t ∧
      t.pc = SG_PC_NAT_RET ∧
      NatRegs t .x10 .x11 .x12 (polyAt x cs) ∧
      RegsPreserved polyAtNatClob s t ∧
      (∀ m, t.getMem m = s.getMem m) := by
  have hMB : MEMORY_BYTES = 16777216 := rfl
  have st0 := symRun_sound paNProS (CodeAt.sub codeAt_NAT_poly_at 0 6 (by decide)) s (by simpa using hpc) (by
    simp only [Result.obligs, paNProS.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, ha1']
    apply av_word_nat <;> simp only [BitVec.toNat_add, BitVec.toNat_ofNat] <;> omega)
  set u := paNProS.res.toState s with hu
  have hur : RegsPreserved [.x3, .x4, .x10, .x11, .x12, .x13] s u := SymState.regsPreserved rfl s _
  have hum : ∀ m, u.getMem m = s.getMem m := SymState.memEq_of_nil rfl s _
  have hupc : u.pc = NAT_PC_poly_at + BitVec.ofNat 64 (4 * 6) := by
    simp only [hu, Result.toState_pc, paNProS.res, E.eval]; decide
  have hu3 : u.getReg .x3 = a + BitVec.ofNat 64 (32 * (cs.length - 1)) := by
    simp only [hu, Result.toState_getReg, paNProS.res, RegFile.get, E.eval, Addr.eval, ha1']; exact hlast
  have hu4 : u.getReg .x4 = a := by
    simp only [hu, Result.toState_getReg, paNProS.res, RegFile.get, E.eval, BinOp.eval, BitVec.add_zero, ha1']
  have hu13 : u.getReg .x13 = BitVec.ofNat 64 x := by
    simp only [hu, Result.toState_getReg, paNProS.res, RegFile.get, E.eval, BinOp.eval, BitVec.add_zero, ha0]
  have huA : NatRegs u .x10 .x11 .x12 (polyAt x (cs.drop (cs.length - 1 + 1))) := by
    rw [List.drop_eq_nil_of_le (by omega)]
    simp only [NatRegs, polyAt, hu, Result.toState_getReg, paNProS.res, RegFile.get, E.eval, BinOp.eval, Nat.zero_div, and_self]
  obtain ⟨v, k1, c1, hk1, hc1, st1, hvpc, hvr, hvm, hvA⟩ := paLoop_nat x a cs hx ha8 ha1 ha2 hlen hlt (cs.length - 1) (by omega)
    u hupc hu3 hu4 hu13 huA (fun j hj => by have h := hmem j hj; simpa only [NodeAt, hum] using h)
  have st2 := symRun_sound paNEpiS (CodeAt.sub codeAt_NAT_poly_at 12 1 (by decide)) v hvpc (by
    simp only [Result.obligs, paNEpiS.res, Oblig.all])
  set t := paNEpiS.res.toState v with ht
  have htr : RegsPreserved [] v t := SymState.regsPreserved rfl v _
  have htm : ∀ m, t.getMem m = v.getMem m := SymState.memEq_of_nil rfl v _
  refine ⟨t, _, _, by simp [paNProS.res, paNEpiS.res]; omega, by simp [paNProS.res, paNEpiS.res]; omega, (st0.trans st1).trans st2,
    by simp only [ht, Result.toState_pc, paNEpiS.res, E.eval]; decide,
    ⟨(htr .x10 (by simp)).trans hvA.1, (htr .x11 (by simp)).trans hvA.2.1, (htr .x12 (by simp)).trans hvA.2.2⟩,
    fun r hr => (htr r (by simp)).trans ((hur.trans hvr (by decide) (by decide)) r hr),
    fun m => (htm m).trans ((hvm m).trans (hum m))⟩

end FieldNat

/-! ### 4. Native `seed_d_loop` (`NAT_PC_seed_d_loop`, 32w -> `RET`) -/

section SeedDNat

open ShrincsGolfCandidate.S2769.Machine.SeedD

private def sdInitC   : List (BitVec 32) := NAT_CODE_seed_d_loop.take 2
private def sdEmitC   : List (BitVec 32) := (NAT_CODE_seed_d_loop.drop 2).take 7
private def sdReadC   : List (BitVec 32) := (NAT_CODE_seed_d_loop.drop 9).take 4
private def sdAdd1C   : List (BitVec 32) := (NAT_CODE_seed_d_loop.drop 13).take 9
private def sdAdd2C   : List (BitVec 32) := (NAT_CODE_seed_d_loop.drop 22).take 1
private def sdAddSubC : List (BitVec 32) := (NAT_CODE_seed_d_loop.drop 23).take 3
private def sdStoreC  : List (BitVec 32) := (NAT_CODE_seed_d_loop.drop 26).take 4
private def sdBackC   : List (BitVec 32) := (NAT_CODE_seed_d_loop.drop 30).take 1

shrincs_block sdInitS   := symRun {} sdInitC   (NAT_PC_seed_d_loop + BitVec.ofNat 64 (4 * 0)) 6
shrincs_block sdEmitS   := symRun {} sdEmitC   (NAT_PC_seed_d_loop + BitVec.ofNat 64 (4 * 2)) 12
shrincs_block sdReadS   := symRun {} sdReadC   0x1000#64 8
shrincs_block sdAdd1S   := symRun {} sdAdd1C   (NAT_PC_seed_d_loop + BitVec.ofNat 64 (4 * 13)) 14
shrincs_block sdAdd2S   := symRun {} sdAdd2C   (NAT_PC_seed_d_loop + BitVec.ofNat 64 (4 * 22)) 4
shrincs_block sdAddSubS := symRun {} sdAddSubC 0x1000#64 6
shrincs_block sdStoreS  := symRun {} sdStoreC  (NAT_PC_seed_d_loop + BitVec.ofNat 64 (4 * 26)) 8
shrincs_block sdBackS   := symRun {} sdBackC   (NAT_PC_seed_d_loop + BitVec.ofNat 64 (4 * 30)) 4

private theorem sd9a_eq (p q : Pair) :
    let u0 := p.1 + 159#64
    let c0 : Word := if u0.ult 159#64 then 1#64 else 0#64
    let t0 := u0 + q.1
    let c1 : Word := if t0.ult q.1 then 1#64 else 0#64
    let t1 := c0 + c1
    let s4 := p.2 + q.2
    let t3 : Word := if s4.ult p.2 then 1#64 else 0#64
    let t4 := s4 + t1
    (if (t3 != 0#64) || t4.ult t1 then (t0, t4)
     else (t0 + 18446744073709551457#64, t4 - (if t0.ult 159#64 then 1#64 else 0#64))) = add p q := by
  intro u0 c0 t0 c1 t1 s4 t3 t4
  have hsum := sum_eq p q
  have hfold := fold_eq (p.1 + q.1, p.2 + q.2 + carry p.1 q.1)
  have hlt_a := p.1.isLt; have hlt_b := p.2.isLt; have hlt_c := q.1.isLt; have hlt_d := q.2.isLt
  have hu0 : u0.toNat + 2 ^ 64 * c0.toNat = p.1.toNat + 159 ∧ c0.toNat ≤ 1 := by
    simp only [u0, c0, BitVec.toNat_add, BitVec.ult, decide_eq_true_eq, show (159#64 : Word).toNat = 159 from rfl]
    split_ifs <;> simp only [show (1#64 : Word).toNat = 1 from rfl, show (0#64 : Word).toNat = 0 from rfl] <;> omega
  have ht0 : t0.toNat + 2 ^ 64 * c1.toNat = u0.toNat + q.1.toNat ∧ c1.toNat ≤ 1 := by
    simp only [t0, c1, BitVec.toNat_add, BitVec.ult, decide_eq_true_eq]
    split_ifs <;> simp only [show (1#64 : Word).toNat = 1 from rfl, show (0#64 : Word).toNat = 0 from rfl] <;> omega
  have ht1 : t1.toNat = c0.toNat + c1.toNat := by
    simp only [t1, BitVec.toNat_add]; omega
  have hs4 : s4.toNat + 2 ^ 64 * t3.toNat = p.2.toNat + q.2.toNat ∧ t3.toNat ≤ 1 := by
    simp only [s4, t3, BitVec.toNat_add, BitVec.ult, decide_eq_true_eq]
    split_ifs <;> simp only [show (1#64 : Word).toNat = 1 from rfl, show (0#64 : Word).toNat = 0 from rfl] <;> omega
  have ht4 : t4.toNat + 2 ^ 64 * (if t4.ult t1 = true then 1 else 0) = s4.toNat + t1.toNat := by
    have := s4.isLt; have := t1.isLt
    simp only [t4, BitVec.toNat_add, BitVec.ult, decide_eq_true_eq]
    split_ifs <;> omega
  have hT : t0.toNat + 2 ^ 64 * t4.toNat + 2 ^ 128 * (t3.toNat + if t4.ult t1 = true then 1 else 0) =
      val p + val q + 159 := by
    unfold val; omega
  have ht0_lt := t0.isLt; have ht4_lt := t4.isLt
  have hov_iff : ((t3 != 0#64) || t4.ult t1) = decide (P_D ≤ val p + val q) := by
    have ht3_nz : (t3 != 0#64) = decide (t3.toNat ≠ 0) := by
      by_cases h : t3.toNat = 0
      · have he : t3 = 0#64 := BitVec.eq_of_toNat_eq h
        simp [he, h]
      · have hne : t3 ≠ 0#64 := fun e => h (by rw [e]; rfl)
        simp [hne, h]
    rw [ht3_nz]
    cases h1 : t4.ult t1 <;> simp only [h1, Bool.or_true, Bool.or_false, Bool.false_eq_true, ↓reduceIte] at hT ⊢
    · unfold P_D; unfold val at hT ⊢; by_cases h3 : t3.toNat = 0 <;> simp [h3] <;> omega
    · unfold P_D; unfold val at hT ⊢; simp only [Bool.true_eq, decide_eq_true_eq]; omega
  have hadd_val : val (add p q) = if P_D ≤ val p + val q then (val p + val q + 159) % 2 ^ 128 else val p + val q := by
    unfold add; dsimp only at hsum hfold ⊢
    have hlo_lt := (p.1 + q.1).isLt; have hhi_lt := (p.2 + q.2 + carry p.1 q.1).isLt
    have hkp := keep_iff (p.1 + q.1, p.2 + q.2 + carry p.1 q.1)
    have hval_s : val (p.1 + q.1, p.2 + q.2 + carry p.1 q.1) < 2 ^ 128 := val_lt _
    by_cases hpd : P_D ≤ val p + val q
    · rw [if_pos hpd]
      have hcond : (carry p.2 q.2 ||| carry (p.2 + q.2) (carry p.1 q.1) != 0#64 ||
          !keep (p.1 + q.1, p.2 + q.2 + carry p.1 q.1)) = true := by
        by_cases hov0 : (carry p.2 q.2 ||| carry (p.2 + q.2) (carry p.1 q.1)) ≠ 0#64
        · simp [bne_iff_ne, hov0]
        · push_neg at hov0; simp only [hov0, ne_eq, not_true_eq_false, ↓reduceIte, Nat.add_zero] at hsum
          have hk : keep (p.1 + q.1, p.2 + q.2 + carry p.1 q.1) = false := by
            cases hk' : keep (p.1 + q.1, p.2 + q.2 + carry p.1 q.1)
            · rfl
            · rw [hkp] at hk'; omega
          simp [hk]
      rw [if_pos hcond, hfold]
      by_cases hov0 : (carry p.2 q.2 ||| carry (p.2 + q.2) (carry p.1 q.1)) ≠ 0#64
      · rw [if_pos hov0] at hsum; omega
      · rw [if_neg hov0] at hsum; omega
    · rw [if_neg hpd]
      have hov0 : ¬ ((carry p.2 q.2 ||| carry (p.2 + q.2) (carry p.1 q.1)) ≠ 0#64) := by
        intro hc; rw [if_pos hc] at hsum; unfold P_D at hpd; omega
      rw [if_neg hov0, Nat.add_zero] at hsum
      push_neg at hov0
      have hk : keep (p.1 + q.1, p.2 + q.2 + carry p.1 q.1) = true := hkp.mpr (by omega)
      simp only [hov0, bne_self_eq_false, hk, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
      exact hsum
  have hval_inj : ∀ x y : Pair, val x = val y → x = y := fun x y hv => by
    unfold val at hv; have := x.1.isLt; have := x.2.isLt; have := y.1.isLt; have := y.2.isLt
    exact Prod.ext (BitVec.eq_of_toNat_eq (by omega)) (BitVec.eq_of_toNat_eq (by omega))
  apply hval_inj
  rw [hov_iff, hadd_val]
  by_cases hpd : P_D ≤ val p + val q
  · simp only [hpd, decide_true, ↓reduceIte]
    have hlt128 : t0.toNat + 2 ^ 64 * t4.toNat < 2 ^ 128 := by omega
    unfold val at hT ⊢; dsimp only; omega
  · simp only [hpd, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hlt_sub : (if t0.ult 159#64 = true then (1#64 : Word) else 0#64).toNat = if t0.toNat < 159 then 1 else 0 := by
      simp only [BitVec.ult, show (159#64 : Word).toNat = 159 from rfl]
      by_cases h : t0.toNat < 159 <;> simp [h]
    have hsub1 : (t0 + 18446744073709551457#64).toNat = if t0.toNat < 159 then t0.toNat + 2 ^ 64 - 159 else t0.toNat - 159 := by
      rw [BitVec.toNat_add, show (18446744073709551457#64 : Word).toNat = 2 ^ 64 - 159 from rfl]
      split_ifs <;> omega
    have h0_ov : t3.toNat + (if t4.ult t1 = true then 1 else 0) = 0 := by
      unfold P_D at hpd; omega
    have hT0 : t0.toNat + 2 ^ 64 * t4.toNat = val p + val q + 159 := by omega
    unfold val at hT0 ⊢
    dsimp only
    rw [BitVec.toNat_sub, hlt_sub, hsub1]
    split_ifs <;> omega

private theorem sd_ok {a : Nat} (h8 : a % 8 = 0) (hi : a + 8 ≤ MEMORY_BYTES) (hs : a + 8 ≤ VM_LO ∨ VM_HI ≤ a) :
    safeAccessValid (ptr a) 8 = true :=
  safeAccessValid_of_nat (ptr a) 8 (by rw [bv_ofNat_toNat_of_lt (by unfold MEMORY_BYTES at hi; omega)]; exact hi)
    (by rw [bv_ofNat_toNat_of_lt (by unfold MEMORY_BYTES at hi; omega)]; exact h8)
    (by unfold SafeWord; rw [bv_ofNat_toNat_of_lt (by unfold MEMORY_BYTES at hi; omega)]; rcases hs with h | h <;> [left; right] <;> omega)

private theorem sd_pair_step (s : MachineState) (hp : s.pc = NAT_PC_seed_d_loop + BitVec.ofNat 64 (4 * 9))
    (h0 : safeAccessValid (s.getReg .x10) 8 = true)
    (h8 : safeAccessValid (s.getReg .x10 + 8#64) 8 = true)
    (h16 : safeAccessValid (s.getReg .x10 + 16#64) 8 = true)
    (h24 : safeAccessValid (s.getReg .x10 + 24#64) 8 = true) :
    ∃ t k, k ≤ 21 ∧ SafeSteps emuSignImage s k k t ∧
      t.pc = NAT_PC_seed_d_loop + BitVec.ofNat 64 (4 * if s.getReg .x10 + 16#64 = s.getReg .x11 then 30 else 9) ∧
      RegsPreserved changes s t ∧
      t.getReg .x10 = s.getReg .x10 + 16#64 ∧
      storePair s t (s.getReg .x10) (add (readPair s (s.getReg .x10)) (readPair s (s.getReg .x10 + 16#64))) := by
  have st1 := symRun_safe_reloc sdReadS rfl (CodeAt.sub codeAt_NAT_seed_d_loop 9 4 (by decide)) s hp (by
    simp only [Result.obligsSafe, sdReadS.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BitVec.add_zero]
    exact ⟨h24, h16, h8, h0⟩)
  set u := sdReadS.res.st.toState s (sdReadS.res.pc.eval s + (NAT_PC_seed_d_loop + BitVec.ofNat 64 (4 * 9) - 0x1000#64)) with hu
  have hupc : u.pc = NAT_PC_seed_d_loop + BitVec.ofNat 64 (4 * 13) := bv_reloc_off NAT_PC_seed_d_loop _ _ _ (by simp [sdReadS.res, E.eval])
  have hur : RegsPreserved [.x14, .x15, .x16, .x17] s u := SymState.regsPreserved rfl s _
  have hum : ∀ a, u.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have hp1 : (u.getReg .x14, u.getReg .x15) = readPair s (s.getReg .x10) := rfl
  have hp2 : (u.getReg .x16, u.getReg .x17) = readPair s (s.getReg .x10 + 16#64) := by
    unfold readPair; rw [BitVec.add_assoc]; rfl
  set P := readPair s (s.getReg .x10)
  set Q := readPair s (s.getReg .x10 + 16#64)
  have hu14 : u.getReg .x14 = P.1 := congrArg Prod.fst hp1
  have hu15 : u.getReg .x15 = P.2 := congrArg Prod.snd hp1
  have hu16 : u.getReg .x16 = Q.1 := congrArg Prod.fst hp2
  have hu17 : u.getReg .x17 = Q.2 := congrArg Prod.snd hp2
  have st2a := symRun_safe_sound sdAdd1S (CodeAt.sub codeAt_NAT_seed_d_loop 13 9 (by decide)) u hupc (by
    simp [Result.obligsSafe, sdAdd1S.res, Oblig.allSafe])
  set v1 := sdAdd1S.res.toState u with hv1
  have hv1r : RegsPreserved [.x5, .x6, .x7, .x28, .x29] u v1 := SymState.regsPreserved rfl u _
  have hv1m : ∀ a, v1.getMem a = u.getMem a := SymState.memEq_of_nil rfl u _
  set u0 := P.1 + 159#64
  set c0 : Word := if u0.ult 159#64 then 1#64 else 0#64
  set t0 := u0 + Q.1
  set c1 : Word := if t0.ult Q.1 then 1#64 else 0#64
  set t1 := c0 + c1
  set s4 := P.2 + Q.2
  set t3 : Word := if s4.ult P.2 then 1#64 else 0#64
  set t4 := s4 + t1
  have hv1_5 : v1.getReg .x5 = t0 := by simp [hv1, sdAdd1S.res, RegFile.get, E.eval, BinOp.eval, hu14, hu16, t0, u0]
  have hv1_6 : v1.getReg .x6 = t1 := by simp [hv1, sdAdd1S.res, RegFile.get, E.eval, BinOp.eval, hu14, hu16, t1, c0, c1, t0, u0]
  have hv1_28 : v1.getReg .x28 = t3 := by simp [hv1, sdAdd1S.res, RegFile.get, E.eval, BinOp.eval, hu15, hu17, t3, s4]
  have hv1_29 : v1.getReg .x29 = t4 := by simp [hv1, sdAdd1S.res, RegFile.get, E.eval, BinOp.eval, hu14, hu15, hu16, hu17, t4, s4, t1, c0, c1, t0, u0]
  have hadd_mid : ∃ v k, k ≤ 13 ∧ SafeSteps emuSignImage u k k v ∧
      v.pc = NAT_PC_seed_d_loop + BitVec.ofNat 64 (4 * 26) ∧
      RegsPreserved [.x5, .x6, .x7, .x28, .x29] u v ∧ (∀ a, v.getMem a = u.getMem a) ∧
      (v.getReg .x5, v.getReg .x29) = add P Q := by
    have heq9a := sd9a_eq P Q
    dsimp only at heq9a
    by_cases ht3_nz : (t3 != 0#64) = true
    · have hv1pc : v1.pc = NAT_PC_seed_d_loop + BitVec.ofNat 64 (4 * 26) := by
        simp only [hv1, Result.toState_pc, sdAdd1S.res, E.eval, BinOp.eval, CmpOp.eval, hu15, hu17]
        change (if (t3 != 0#64) = true then _ else _) = _
        rw [if_pos ht3_nz]; decide
      rw [ht3_nz, Bool.true_or, if_pos rfl] at heq9a
      exact ⟨v1, 9, by decide, st2a, hv1pc, hv1r, hv1m, by rw [hv1_5, hv1_29]; exact heq9a⟩
    · have hv1pc : v1.pc = NAT_PC_seed_d_loop + BitVec.ofNat 64 (4 * 22) := by
        simp only [hv1, Result.toState_pc, sdAdd1S.res, E.eval, BinOp.eval, CmpOp.eval, hu15, hu17]
        change (if (t3 != 0#64) = true then _ else _) = _
        rw [if_neg ht3_nz]; decide
      have st2b := symRun_safe_sound sdAdd2S (CodeAt.sub codeAt_NAT_seed_d_loop 22 1 (by decide)) v1 hv1pc (by
        simp [Result.obligsSafe, sdAdd2S.res, Oblig.allSafe])
      set v2 := sdAdd2S.res.toState v1 with hv2
      have hv2r : ∀ r, v2.getReg r = v1.getReg r := fun r => SymState.regsPreserved (clob := []) rfl v1 _ r (by simp)
      have hv2m : ∀ a, v2.getMem a = v1.getMem a := SymState.memEq_of_nil rfl v1 _
      by_cases hlt4 : t4.ult t1 = true
      · have hv2pc : v2.pc = NAT_PC_seed_d_loop + BitVec.ofNat 64 (4 * 26) := by
          simp only [hv2, Result.toState_pc, sdAdd2S.res, E.eval, CmpOp.eval, hv1_29, hv1_6, if_pos hlt4]; decide
        rw [hlt4, Bool.or_true, if_pos rfl] at heq9a
        exact ⟨v2, 10, by decide, st2a.trans st2b, hv2pc, fun r hr => (hv2r r).trans (hv1r r hr),
          fun a => (hv2m a).trans (hv1m a), by rw [hv2r, hv2r, hv1_5, hv1_29]; exact heq9a⟩
      · have hv2pc : v2.pc = NAT_PC_seed_d_loop + BitVec.ofNat 64 (4 * 23) := by
          simp only [hv2, Result.toState_pc, sdAdd2S.res, E.eval, CmpOp.eval, hv1_29, hv1_6, if_neg hlt4]; decide
        have st2c := symRun_safe_reloc sdAddSubS rfl (CodeAt.sub codeAt_NAT_seed_d_loop 23 3 (by decide)) v2 hv2pc (by
          simp [Result.obligsSafe, sdAddSubS.res, Oblig.allSafe])
        set v3 := sdAddSubS.res.st.toState v2 (sdAddSubS.res.pc.eval v2 + (NAT_PC_seed_d_loop + BitVec.ofNat 64 (4 * 23) - 0x1000#64)) with hv3
        have hv3pc : v3.pc = NAT_PC_seed_d_loop + BitVec.ofNat 64 (4 * 26) := bv_reloc_off NAT_PC_seed_d_loop _ _ _ (by simp [sdAddSubS.res, E.eval])
        have hv3r : RegsPreserved [.x5, .x6, .x29] v2 v3 := SymState.regsPreserved rfl v2 _
        have hv3m : ∀ a, v3.getMem a = v2.getMem a := SymState.memEq_of_nil rfl v2 _
        rw [Bool.eq_false_iff.2 ht3_nz, Bool.eq_false_iff.2 hlt4, Bool.false_or, if_neg (by decide)] at heq9a
        refine ⟨v3, 13, le_rfl, (st2a.trans st2b).trans st2c, hv3pc,
          fun r hr => (hv3r r (by intro h; exact hr (by cases r <;> simp_all))).trans ((hv2r r).trans (hv1r r hr)),
          fun a => (hv3m a).trans ((hv2m a).trans (hv1m a)), ?_⟩
        simp only [hv3, SymState.toState_getReg, sdAddSubS.res, RegFile.get, E.eval, BinOp.eval, hv2r, hv1_5, hv1_29]
        exact heq9a
  obtain ⟨v, ka, hka, st2, hvpc, hvr, hvm, hvadd⟩ := hadd_mid
  have hv10 : v.getReg .x10 = s.getReg .x10 := (hvr .x10 (by decide)).trans (hur .x10 (by decide))
  have hv11 : v.getReg .x11 = s.getReg .x11 := (hvr .x11 (by decide)).trans (hur .x11 (by decide))
  have st3 := symRun_safe_sound sdStoreS (CodeAt.sub codeAt_NAT_seed_d_loop 26 4 (by decide)) v hvpc (by
    simp only [Result.obligsSafe, sdStoreS.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BitVec.add_zero, hv10]
    exact ⟨h8, h0⟩)
  set t := sdStoreS.res.toState v with ht
  have htr : RegsPreserved [.x10] v t := SymState.regsPreserved rfl v _
  refine ⟨t, 4 + ka + 4, by omega, (st1.trans st2).trans st3, ?_,
    fun r hr => (htr r (by intro h; exact hr (by cases r <;> simp_all [changes]))).trans
      ((hvr r (by intro h; exact hr (by cases r <;> simp_all [changes]))).trans
        (hur r (by intro h; exact hr (by cases r <;> simp_all [changes])))),
    by simp only [ht, Result.toState_getReg, sdStoreS.res, RegFile.get, E.eval, BinOp.eval, hv10],
    fun a => by
      simp only [ht, Result.toState_getMem, sdStoreS.res, memEval, Addr.eval, E.eval, BitVec.add_zero, hv10, hvm, hum]
      have h5 : v.getReg .x5 = (add P Q).1 := congrArg Prod.fst hvadd
      have h29 : v.getReg .x29 = (add P Q).2 := congrArg Prod.snd hvadd
      rw [h5, h29]⟩
  simp only [ht, Result.toState_pc, sdStoreS.res, E.eval, BinOp.eval, CmpOp.eval, hv10, hv11]
  by_cases heq : s.getReg .x10 + 16#64 = s.getReg .x11
  · simp [heq]; decide
  · simp [heq]; decide

private theorem sd_update_step {s : MachineState} {a : Nat} {p q : Pair} {ps : List Pair}
    (hp : s.pc = NAT_PC_seed_d_loop + BitVec.ofNat 64 (4 * 9))
    (hx : s.getReg .x10 = ptr a) (hy : s.getReg .x11 = ptr (a + 16 * (ps.length + 1)))
    (ha : a % 8 = 0) (hl : a + 16 * (ps.length + 2) ≤ VM_LO) (hc : Cells s a (p :: q :: ps)) :
    ∃ t k, k ≤ 21 * (ps.length + 1) ∧ SafeSteps emuSignImage s k k t ∧
      t.pc = NAT_PC_seed_d_loop + BitVec.ofNat 64 (4 * 30) ∧ RegsPreserved changes s t ∧
      Cells t a (update (p :: q :: ps)) ∧ Outside s t a (a + 16 * (ps.length + 1)) := by
  have hMB : VM_LO ≤ MEMORY_BYTES := by decide
  induction ps generalizing s a p q with
  | nil =>
    obtain ⟨u, k, hk, hst, upc, ur, _, uw⟩ := sd_pair_step s hp
      (by rw [hx]; exact sd_ok ha (by omega) (Or.inl (by omega)))
      (by rw [hx, show ptr a + 8#64 = ptr (a + 8) from bv_ofNat_add _ 8]; exact sd_ok (by omega) (by omega) (Or.inl (by omega)))
      (by rw [hx, show ptr a + 16#64 = ptr (a + 16) from bv_ofNat_add _ 16]; exact sd_ok (by omega) (by omega) (Or.inl (by omega)))
      (by rw [hx, show ptr a + 24#64 = ptr (a + 24) from bv_ofNat_add _ 24]; exact sd_ok (by omega) (by omega) (Or.inl (by omega)))
    rw [Cells] at hc
    have hc2 := hc.2; rw [Cells] at hc2
    rw [hx, show ptr a + 16#64 = ptr (a + 16) from bv_ofNat_add _ 16, hy] at upc
    simp only [List.length_nil, Nat.zero_add, Nat.mul_one, ↓reduceIte] at upc
    rw [hx, show ptr a + 16#64 = ptr (a + 16) from bv_ofNat_add _ 16, hc.1, hc2.1] at uw
    obtain ⟨r, o⟩ := uw.out (by omega)
    have tail := hc.2.frame (t := u) (by simp; omega) (fun x l _ => o x (Or.inr l))
    exact ⟨u, k, by omega, hst, upc, ur, ⟨r, tail⟩, o⟩
  | cons b ps ih =>
    obtain ⟨u, k1, hk1, hst, upc, ur, u10, uw⟩ := sd_pair_step s hp
      (by rw [hx]; exact sd_ok ha (by omega) (Or.inl (by omega)))
      (by rw [hx, show ptr a + 8#64 = ptr (a + 8) from bv_ofNat_add _ 8]; exact sd_ok (by omega) (by omega) (Or.inl (by omega)))
      (by rw [hx, show ptr a + 16#64 = ptr (a + 16) from bv_ofNat_add _ 16]; exact sd_ok (by omega) (by omega) (Or.inl (by omega)))
      (by rw [hx, show ptr a + 24#64 = ptr (a + 24) from bv_ofNat_add _ 24]; exact sd_ok (by omega) (by omega) (Or.inl (by omega)))
    rw [Cells] at hc
    have hc2 := hc.2; rw [Cells] at hc2
    rw [hx, show ptr a + 16#64 = ptr (a + 16) from bv_ofNat_add _ 16] at upc u10 uw
    rw [hc.1, hc2.1] at uw
    obtain ⟨r, o⟩ := uw.out (by omega)
    have tail := hc.2.frame (t := u) (by simp only [List.length_cons] at hl ⊢; omega) (fun x l _ => o x (Or.inr l))
    have hne : ptr (a + 16) ≠ ptr (a + 16 * (ps.length + 1 + 1)) := by
      intro e; have := congrArg BitVec.toNat e
      rw [bv_ofNat_toNat_of_lt (by simp only [List.length_cons] at hl; unfold VM_LO at hl; omega),
          bv_ofNat_toNat_of_lt (by simp only [List.length_cons] at hl; unfold VM_LO at hl; omega)] at this; omega
    rw [hy, show (b :: ps).length = ps.length + 1 from rfl, if_neg hne] at upc
    obtain ⟨t, k2, hk2, st2, tpc, tr, tc, tout⟩ := ih upc u10
      ((ur .x11 (by decide)).trans (hy.trans (congrArg ptr (by simp only [List.length_cons]; omega))))
      (by omega) (by simp only [List.length_cons] at hl; omega) tail
    refine ⟨t, k1 + k2, by simp only [List.length_cons]; omega,
      hst.trans st2,
      tpc, ur.trans tr (fun _ h => h) (fun _ h => h), ⟨?_, tc⟩, fun x gx => (tout x (by simp only [List.length_cons] at gx; omega)).trans (o x (by omega))⟩
    have e0 : (ptr a).toNat = a := bv_ofNat_toNat_of_lt (by unfold VM_LO at hl; omega)
    have e8 : (ptr a + 8#64).toNat = a + 8 := by rw [bv_ofNat_add, bv_ofNat_toNat_of_lt (by unfold VM_LO at hl; omega)]
    unfold readPair; rw [tout (ptr a) (by omega), tout (ptr a + 8#64) (by omega)]; exact r

private theorem sd_emit_loop {a n : Nat} {ps : List Pair} {s : MachineState}
    (hp : s.pc = NAT_PC_seed_d_loop + BitVec.ofNat 64 (4 * 2))
    (hy : s.getReg .x12 = ptr a) (hz : s.getReg .x13 = ptr (a + 16 * (n + 1)))
    (ha : a % 8 = 0) (lo : 0x611000 ≤ a) (hi : a + 16 * (n + 1) ≤ VM_LO)
    (len : ps.length = 126) (hc : Cells s 0x610000 ps) :
    ∃ t k, k ≤ 2633 * (n + 1) ∧ SafeSteps emuSignImage s k k t ∧
      t.pc = NAT_PC_seed_d_loop + BitVec.ofNat 64 (4 * 31) ∧ RegsPreserved allChanges s t ∧
      Nodes t a (outputs (n + 1) ps) ∧ RowFrame s t a (a + 16 * (n + 1)) := by
  have hMB : VM_LO ≤ MEMORY_BYTES := by decide
  induction n generalizing s a ps with
  | zero =>
    obtain ⟨p, q, l, rfl⟩ : ∃ p q l, ps = p :: q :: l := by
      cases ps with | nil => simp at len | cons p ps => cases ps with | nil => simp at len | cons q l => exact ⟨p, q, l, rfl⟩
    have st1 := symRun_safe_sound sdEmitS (CodeAt.sub codeAt_NAT_seed_d_loop 2 7 (by decide)) s hp (by
      simp only [Result.obligsSafe, sdEmitS.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BitVec.add_zero, hy]
      refine ⟨?_, ?_⟩
      · rw [bv_ofNat_add]; exact sd_ok (by omega) (by omega) (Or.inl (by omega))
      · exact sd_ok ha (by omega) (Or.inl (by omega)))
    set u := sdEmitS.res.toState s with hu
    have hur : RegsPreserved [.x10, .x11, .x12, .x14, .x15] s u := SymState.regsPreserved rfl s _
    have hum : storePair s u (ptr a) (readPair s 0x610000#64) := fun x => by
      simp only [hu, Result.toState_getMem, sdEmitS.res, memEval, Addr.eval, E.eval, BitVec.add_zero, hy, readPair]; rfl
    rw [Cells] at hc; rw [hc.1] at hum
    obtain ⟨r, o⟩ := hum.out (by omega)
    have hupc : u.pc = NAT_PC_seed_d_loop + BitVec.ofNat 64 (4 * 9) := by
      simp only [hu, Result.toState_pc, sdEmitS.res, E.eval]; decide
    have hu10 : u.getReg .x10 = 0x610000#64 := by simp [hu, sdEmitS.res, RegFile.get, E.eval]
    have hu11 : u.getReg .x11 = 0x6107d0#64 := by simp [hu, sdEmitS.res, RegFile.get, E.eval, BinOp.eval]
    have hu12 : u.getReg .x12 = ptr (a + 16) := by
      simp only [hu, Result.toState_getReg, sdEmitS.res, RegFile.get, E.eval, BinOp.eval, hy]; exact bv_ofNat_add a 16
    have hu13 : u.getReg .x13 = ptr (a + 16) := (hur .x13 (by decide)).trans (by simpa using hz)
    have H : Cells u 0x610000 (p :: q :: l) :=
      Cells.frame (s := s) ⟨hc.1, hc.2⟩ (by rw [len]; decide) (fun x _ b => o x (Or.inl (by rw [len] at b; omega)))
    have ll : l.length = 124 := by simp only [List.length_cons] at len; omega
    obtain ⟨v, k2, hk2, st2, hvpc, hvr, _, ho'⟩ := sd_update_step hupc hu10 (by rw [hu11, ll]) (by decide) (by rw [ll]; decide) H
    rw [ll] at hk2 ho'
    have st3 := symRun_safe_sound sdBackS (CodeAt.sub codeAt_NAT_seed_d_loop 30 1 (by decide)) v hvpc (by
      simp [Result.obligsSafe, sdBackS.res, Oblig.allSafe])
    set w := sdBackS.res.toState v with hw
    have hwr : ∀ r, w.getReg r = v.getReg r := fun r => SymState.regsPreserved (clob := []) rfl v _ r (by simp)
    have hwm : ∀ x, w.getMem x = v.getMem x := SymState.memEq_of_nil rfl v _
    have hwpc : w.pc = NAT_PC_seed_d_loop + BitVec.ofNat 64 (4 * 31) := by
      simp only [hw, Result.toState_pc, sdBackS.res, E.eval, CmpOp.eval,
        hvr .x12 (by decide), hvr .x13 (by decide), hu12, hu13, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]; decide
    have hregAll : RegsPreserved allChanges s w :=
      ((hur.mono (by decide)).trans (hvr.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
        (show RegsPreserved allChanges v w from fun r _ => hwr r) (fun _ h => h) (fun _ h => h)
    have e0 : (ptr a).toNat = a := bv_ofNat_toNat_of_lt (by unfold VM_LO at hi; omega)
    have e8 : (ptr a + 8#64).toNat = a + 8 := by rw [bv_ofNat_add, bv_ofNat_toNat_of_lt (by unfold VM_LO at hi; omega)]
    refine ⟨w, 7 + k2 + 1, by omega, (st1.trans st2).trans st3, hwpc, hregAll, ⟨?_, trivial⟩,
      fun x g b => (hwm x).trans ((ho' x (by omega)).trans (o x (by omega)))⟩
    have ew : readPair w (ptr a) = p := by
      unfold readPair
      rw [hwm, hwm, ho' (ptr a) (by omega), ho' (ptr a + 8#64) (by omega)]
      exact r
    simp only [outputs, ew]; rfl
  | succ n ih =>
    obtain ⟨p, q, l, rfl⟩ : ∃ p q l, ps = p :: q :: l := by
      cases ps with | nil => simp at len | cons p ps => cases ps with | nil => simp at len | cons q l => exact ⟨p, q, l, rfl⟩
    have st1 := symRun_safe_sound sdEmitS (CodeAt.sub codeAt_NAT_seed_d_loop 2 7 (by decide)) s hp (by
      simp only [Result.obligsSafe, sdEmitS.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BitVec.add_zero, hy]
      refine ⟨?_, ?_⟩
      · rw [bv_ofNat_add]; exact sd_ok (by omega) (by omega) (Or.inl (by omega))
      · exact sd_ok ha (by omega) (Or.inl (by omega)))
    set u := sdEmitS.res.toState s with hu
    have hur : RegsPreserved [.x10, .x11, .x12, .x14, .x15] s u := SymState.regsPreserved rfl s _
    have hum : storePair s u (ptr a) (readPair s 0x610000#64) := fun x => by
      simp only [hu, Result.toState_getMem, sdEmitS.res, memEval, Addr.eval, E.eval, BitVec.add_zero, hy, readPair]; rfl
    rw [Cells] at hc; rw [hc.1] at hum
    obtain ⟨r, o⟩ := hum.out (by omega)
    have hne : ptr (a + 16) ≠ ptr (a + 16 * (n + 1 + 1)) := by
      intro e; have := congrArg BitVec.toNat e
      rw [bv_ofNat_toNat_of_lt (by unfold VM_LO at hi; omega), bv_ofNat_toNat_of_lt (by unfold VM_LO at hi; omega)] at this; omega
    have hupc : u.pc = NAT_PC_seed_d_loop + BitVec.ofNat 64 (4 * 9) := by
      simp only [hu, Result.toState_pc, sdEmitS.res, E.eval]; decide
    have hu10 : u.getReg .x10 = 0x610000#64 := by simp [hu, sdEmitS.res, RegFile.get, E.eval]
    have hu11 : u.getReg .x11 = 0x6107d0#64 := by simp [hu, sdEmitS.res, RegFile.get, E.eval, BinOp.eval]
    have hu12 : u.getReg .x12 = ptr (a + 16) := by
      simp only [hu, Result.toState_getReg, sdEmitS.res, RegFile.get, E.eval, BinOp.eval, hy]; exact bv_ofNat_add a 16
    have hu13 : u.getReg .x13 = ptr (a + 16 + 16 * (n + 1)) :=
      (hur .x13 (by decide)).trans (hz.trans (congrArg ptr (by omega)))
    have H : Cells u 0x610000 (p :: q :: l) :=
      Cells.frame (s := s) ⟨hc.1, hc.2⟩ (by rw [len]; decide) (fun x _ b => o x (Or.inl (by rw [len] at b; omega)))
    have ll : l.length = 124 := by simp only [List.length_cons] at len; omega
    obtain ⟨v, k2, hk2, st2, hvpc, hvr, hc', ho'⟩ := sd_update_step hupc hu10 (by rw [hu11, ll]) (by decide) (by rw [ll]; decide) H
    rw [ll] at hk2 ho'
    have st3 := symRun_safe_sound sdBackS (CodeAt.sub codeAt_NAT_seed_d_loop 30 1 (by decide)) v hvpc (by
      simp [Result.obligsSafe, sdBackS.res, Oblig.allSafe])
    set w := sdBackS.res.toState v with hw
    have hwr : ∀ r, w.getReg r = v.getReg r := fun r => SymState.regsPreserved (clob := []) rfl v _ r (by simp)
    have hwm : ∀ x, w.getMem x = v.getMem x := SymState.memEq_of_nil rfl v _
    have hwpc : w.pc = NAT_PC_seed_d_loop + BitVec.ofNat 64 (4 * 2) := by
      have hv12 : v.getReg .x12 = ptr (a + 16) := (hvr .x12 (by decide)).trans hu12
      have hv13 : v.getReg .x13 = ptr (a + 16 * (n + 1 + 1)) := (hvr .x13 (by decide)).trans ((hur .x13 (by decide)).trans hz)
      simp only [hw, Result.toState_pc, sdBackS.res, E.eval, CmpOp.eval, hv12, hv13, bne_iff_ne, if_pos hne]; decide
    have len' := (update_length (p :: q :: l)).trans len
    obtain ⟨t, k4, hk4, st4, tpc, tr, tn, tf⟩ := ih hwpc
      ((hwr .x12).trans ((hvr .x12 (by decide)).trans hu12))
      ((hwr .x13).trans ((hvr .x13 (by decide)).trans hu13))
      (by omega) (by omega) (by omega) len' (hc'.frame (by rw [len']; decide) (fun x _ _ => hwm x))
    have hregAll : RegsPreserved allChanges s t :=
      (((hur.mono (by decide)).trans (hvr.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
        (show RegsPreserved allChanges v w from fun r _ => hwr r) (fun _ h => h) (fun _ h => h)).trans
        tr (fun _ h => h) (fun _ h => h)
    refine ⟨t, (7 + k2 + 1) + k4, by omega, ((st1.trans st2).trans st3).trans st4, tpc, hregAll, ?_,
      fun x g b => (tf x g (by omega)).trans ((hwm x).trans ((ho' x (by omega)).trans (o x (by omega))))⟩
    rw [outputs]
    refine ⟨?_, tn⟩
    have e0 : (ptr a).toNat = a := bv_ofNat_toNat_of_lt (by unfold VM_LO at hi; omega)
    have e8 : (ptr a + 8#64).toNat = a + 8 := by rw [bv_ofNat_add, bv_ofNat_toNat_of_lt (by unfold VM_LO at hi; omega)]
    have e : readPair t (ptr a) = p := by
      unfold readPair
      rw [tf (ptr a) (by omega) (by omega), tf (ptr a + 8#64) (by omega) (by omega),
          hwm, hwm, ho' (ptr a) (by omega), ho' (ptr a + 8#64) (by omega)]
      exact r
    rw [e]; rfl

/-- Complete 32w native `seed_d_loop` (`NAT_PC_seed_d_loop` → `ret`), `≤ 5,392,387` steps & cycles (-1.02M vs R1!). -/
theorem seedDLoop_emu {s : MachineState} {xs : List (BitVec 256)}
    (hp : s.pc = NAT_PC_seed_d_loop) (hx : xs.length = D_CALLS)
    (hc : Cells s 0x610000 (compact xs)) :
    ∃ t k, k ≤ 5392387 ∧ SafeSteps emuSignImage s k k t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      RegsPreserved allChanges s t ∧
      Nodes t 0x611000 (seedRow 2048 (seedDiffs xs)) ∧
      RowFrame s t 0x611000 0x619000 := by
  have st0 := symRun_safe_sound sdInitS (CodeAt.sub codeAt_NAT_seed_d_loop 0 2 (by decide)) s (by simpa using hp) (by
    simp [Result.obligsSafe, sdInitS.res, Oblig.allSafe])
  set u := sdInitS.res.toState s with hu
  have hur : RegsPreserved [.x12, .x13] s u := SymState.regsPreserved rfl s _
  have hum : ∀ a, u.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have len := compact_len xs hx
  obtain ⟨v, k1, hk1, st1, hvpc, hvr, hvn, hvf⟩ := sd_emit_loop (a := 0x611000) (n := 2047)
    (by simp only [hu, Result.toState_pc, sdInitS.res, E.eval]; decide)
    (by simp only [hu, Result.toState_getReg, sdInitS.res, RegFile.get, E.eval])
    (by simp only [hu, Result.toState_getReg, sdInitS.res, RegFile.get, E.eval])
    (by decide) (by decide) (by decide) len (hc.frame (by rw [len]; decide) (fun x _ _ => hum x))
  rw [seeds] at hvn
  have hst := (st0.trans st1).trans (SafeSteps.of_ret codeAt_NAT_seed_d_loop 31 rfl v hvpc)
  have hreg : RegsPreserved allChanges s v := (hur.mono (by decide)).trans hvr (fun _ h => h) (fun _ h => h)
  refine ⟨_, 2 + k1 + 1, by omega, hst, ?_, fun r hr => MachineState.getReg_setPC.trans (hreg r hr),
    hvn, fun x g b => (hvf x g b).trans (hum x)⟩
  change v.getReg .x1 &&& ~~~1#64 = _; rw [hreg .x1 (by decide)]

end SeedDNat

/-! ### 5. Native `bgs_climb` (`NAT_PC_bgs_climb`, 50w -> `VM_FETCH`) -/

section BgsClimbNat

private theorem bgs_query_inj {α : Type} {q q' : Query} {g g' : BitVec 256 → OracleComp HashSpec α}
    (h : (hQuery q >>= g) = (hQuery q' >>= g')) : q = q' ∧ g = g' := by
  have h' : (PFunctor.FreeM.liftBind q g : OracleComp HashSpec α) = PFunctor.FreeM.liftBind q' g' := h
  cases h'; exact ⟨rfl, rfl⟩

private theorem bgs_simQ_inv {β : Type} {R : Execution → β → Nat → Nat → Prop} {E : OracleComp HashSpec Execution} {q : Query}
    {g : BitVec 256 → OracleComp HashSpec β} (h : ExecSim R E (hQuery q >>= g)) :
    ∃ f, E = (hQuery q >>= f) ∧ ∀ a, ExecSim (fun e b blks calls => R e b (q.blocks + blks) (1 + calls)) (f a) (g a) := by
  generalize hI : (hQuery q >>= g) = I at h
  cases h with
  | pure _ =>
    have h' : (PFunctor.FreeM.liftBind q g : OracleComp HashSpec β) = PFunctor.FreeM.pure _ := hI
    cases h'
  | query_bind h =>
    obtain ⟨rfl, rfl⟩ := bgs_query_inj hI
    exact ⟨_, rfl, h⟩

private theorem bgs_sim_ghost {X β : Type} [Inhabited X] (p : OracleComp HashSpec X) (G : X → X → OracleComp HashSpec β) :
    ∀ (R : Execution → β → Nat → Nat → Prop) (E : OracleComp HashSpec Execution),
      (∀ y, ExecSim R E (p >>= fun x => G x y)) → ExecSim R E (p >>= fun x => G x x) := by
  induction p using OracleComp.inductionOn with
  | pure a => intro R E h; exact h a
  | query_bind q k ih =>
    intro R E h
    obtain ⟨f, rfl, _⟩ := bgs_simQ_inv (g := fun u => k u >>= fun x => G x default) (h default)
    refine ExecSim.query_bind (g := fun u => k u >>= fun x => G x x) fun a => ih a _ _ fun y => ?_
    obtain ⟨f', hf, h'⟩ := bgs_simQ_inv (g := fun u => k u >>= fun x => G x y) (h y)
    obtain ⟨_, rfl⟩ := bgs_query_inj hf
    exact h' a

private theorem bgs_run_ghost {X α : Type} [Inhabited X] {image : Image} {s : MachineState} {p : OracleComp HashSpec X} {g : X → OracleComp HashSpec α} {m : Nat}
    {P : MachineState → α → ExecCost → Prop} (h : SimRun image s (p >>= g) m P) :
    SimRun image s (p >>= fun x => g x >>= fun a => pure (a, x)) m (fun t b c => P t b.1 c) := by
  classical
  obtain ⟨I, hI⟩ : ∃ I, I = (p >>= fun x => g x >>= fun a => pure (a, x)) := ⟨_, rfl⟩
  have ex : ∀ a, Out (p >>= g) a → ∃ x, Out I (a, x) := fun a ha => ha (fun a => ∃ x, Out I (a, x)) <|
    (Out.all p).bind fun x hx => (Out.all (g x)).mono fun a ha => ⟨x, hI ▸ hx.bind (ha.bind (Out.pure _))⟩
  obtain ⟨f, hf1, hf2⟩ : ∃ f : α → X → X, (∀ a y, Out (p >>= g) a → Out I (a, f a y)) ∧ ∀ a y, Out I (a, y) → f a y = y :=
    ⟨fun a y => if Out I (a, y) then y else if h : ∃ x, Out I (a, x) then h.choose else y, fun a y ha => by
      dsimp only; split_ifs with h1 h2
      · exact h1
      · exact h2.choose_spec
      · exact absurd (ex a ha) h2, fun a y h => if_pos h⟩
  intro fuel hfuel β cont R hcont
  rw [← hI] at hcont ⊢
  rw [← PathInv.congr (f := fun b => cont (b.1, f b.1 b.2)) ((Out.all I).mono fun b hb => by rw [hf2 b.1 b.2 hb]), hI]
  have := bgs_sim_ghost p (fun x y => g x >>= fun a => cont (a, f a y)) R (Riscv.execute image fuel s) fun y => by
    have := h fuel hfuel (fun a => cont (a, f a y)) R fun t a c hp hc => hcont t (a, f a y) c ⟨hp.1, hf1 a y hp.2⟩ hc
    simpa only [bind_assoc] using this
  simpa only [bind_assoc, pure_bind] using this

private theorem bgs_chain_add (pos r ow d j : Nat) : ∀ a st b nd, ftsChainM pos r ow d j st (a + b) nd =
    ftsChainM pos r ow d j st a nd >>= ftsChainM pos r ow d j (st + a) b
  | 0, st, b, nd => by simp [ftsChainM]
  | a + 1, st, b, nd => by
    rw [show a + 1 + b = a + b + 1 by omega]
    simp only [ftsChainM, bind_assoc]
    refine bind_congr fun x => ?_
    rw [bgs_chain_add pos r ow d j a (st + 1) b, show st + 1 + a = st + (a + 1) by omega]

private def bcProC   : List (BitVec 32) := NAT_CODE_bgs_climb.take 15
private def bcHeadC  : List (BitVec 32) := (NAT_CODE_bgs_climb.drop 15).take 8
private def bcAct1C  : List (BitVec 32) := (NAT_CODE_bgs_climb.drop 23).take 7
private def bcAct2C  : List (BitVec 32) := (NAT_CODE_bgs_climb.drop 30).take 10
private def bcDoC    : List (BitVec 32) := (NAT_CODE_bgs_climb.drop 40).take 2
private def bcTailC  : List (BitVec 32) := (NAT_CODE_bgs_climb.drop 42).take 6
private def bcExitC  : List (BitVec 32) := (NAT_CODE_bgs_climb.drop 48).take 2

shrincs_block bcProS   := symRun {} bcProC   (NAT_PC_bgs_climb + BitVec.ofNat 64 (4 * 0)) 20
shrincs_block bcHeadS  := symRun {} bcHeadC  (NAT_PC_bgs_climb + BitVec.ofNat 64 (4 * 15)) 12
shrincs_block bcAct1S  := symRun {} bcAct1C  (NAT_PC_bgs_climb + BitVec.ofNat 64 (4 * 23)) 10
shrincs_block bcAct2S  := symRun {} bcAct2C  (NAT_PC_bgs_climb + BitVec.ofNat 64 (4 * 30)) 14
shrincs_block bcDoS    := symRun {} bcDoC    (NAT_PC_bgs_climb + BitVec.ofNat 64 (4 * 40)) 6
shrincs_block bcTailS  := symRun {} bcTailC  (NAT_PC_bgs_climb + BitVec.ofNat 64 (4 * 42)) 10
shrincs_block bcExitS  := symRun {} bcExitC  (NAT_PC_bgs_climb + BitVec.ofNat 64 (4 * 48)) 6

/-- Registers kept constant throughout the inner loop of `NAT_CODE_bgs_climb`. -/
private def bcKeepRegs : List Reg := [.x2, .x3, .x8, .x9, .x17, .x18, .x20, .x21, .x22, .x23, .x24, .x25]

private theorem bc_hdr_base {r d : Nat} (hr : r < 15) (hd : d < 4) :
    ((768#64 ||| BitVec.ofNat 64 r <<< 12) ||| BitVec.ofNat 64 d <<< 28 : Word) =
      packHdr0 0 KIND_BGS_GUARD r 0 d 0 0 := by
  have h := packHdr0_or_fields 0 KIND_BGS_GUARD r 0 d 0 (by decide) (by decide) (by omega) (by decide) (by omega) (by decide)
  simpa [KIND_BGS_GUARD] using h

private theorem bc_hdr_j {r d j : Nat} (hr : r < 15) (hd : d < 4) (hj : j < 16) :
    (packHdr0 0 KIND_BGS_GUARD r 0 d 0 0 ||| BitVec.ofNat 64 j <<< 16 : Word) =
      packHdr0 0 KIND_BGS_GUARD r j d 0 0 := by
  have h1 := packHdr0_or_fields 0 KIND_BGS_GUARD r 0 d 0 (by decide) (by decide) (by omega) (by decide) (by omega) (by decide)
  have h2 := packHdr0_or_fields 0 KIND_BGS_GUARD r j d 0 (by decide) (by decide) (by omega) (by omega) (by omega) (by decide)
  rw [← h1, ← h2]
  clear h1 h2 hr hd hj
  simp only [show (0#64 : Word) <<< 16 = 0#64 from rfl, show (0#64 : Word) <<< 40 = 0#64 from rfl,
    BitVec.zero_or, BitVec.or_zero]
  rw [BitVec.or_assoc, BitVec.or_comm (BitVec.ofNat 64 d <<< 28), ← BitVec.or_assoc]

/-- One iteration (`j`) of `NAT_CODE_bgs_climb` (`[15..47]`), proving `ftsChainSaveM` directly. -/
private theorem bgsClimb_iter_emu
    (pos r ow d e_d edgeOff n_chains j : Nat) (act : Bool) (sib : Nat) (rowP : Word) (nd : Node)
    (hr : r < 15) (hd : d < 4) (hcap : cap r d ≤ 14) (he : e_d ≤ cap r d) (hnot14 : ¬ (r = 14 ∧ d = 2))
    (hedge : edgeOff + d ≤ 47) (hn : n_chains ≤ 16) (hj : j < n_chains) (hsib : sib < 16)
    (hrow8 : rowP.toNat % 8 = 0) (hrowOut : 0x1060 ≤ rowP.toNat) (hrowHi : rowP.toNat + 8 ≤ MEMORY_BYTES)
    (s : MachineState) (hpc : s.pc = NAT_PC_bgs_climb + BitVec.ofNat 64 (4 * 15))
    (hsp_ok : (s.getReg .x2).toNat % 8 = 0 ∧ 0x200000 ≤ (s.getReg .x2).toNat ∧ (s.getReg .x2).toNat + 144 ≤ MEMORY_BYTES)
    (hgp : s.getReg .x3 = packHdr0 0 KIND_BGS_GUARD r 0 d 0 0)
    (ha7 : s.getReg .x17 = 0#64)
    (hs3 : s.getReg .x19 = BitVec.ofNat 64 (0x5c200 + 32 * j))
    (hs5 : s.getReg .x21 = BitVec.ofNat 64 (bgsWord1 pos 0 ow))
    (hs6 : s.getReg .x22 = BitVec.ofNat 64 n_chains)
    (hs7 : s.getReg .x23 = BitVec.ofNat 64 d)
    (hs8 : s.getReg .x24 = BitVec.ofNat 64 (cap r d))
    (hs9 : s.getReg .x25 = if act then BitVec.ofNat 64 sib else -1#64)
    (hs11 : s.getReg .x27 = BitVec.ofNat 64 j)
    (hnd : NodeAt s (BitVec.ofNat 64 (0x5c200 + 32 * j)) nd)
    (hdig : s.getMem (BitVec.ofNat 64 (0x1240 + 8 * d)) = BitVec.ofNat 64 e_d)
    (hrowP : s.getMem (s.getReg .x2 + 112#64) = rowP)
    (hrowB : (extractByte (s.getMem rowP) 7).zeroExtend 64 = BitVec.ofNat 64 edgeOff) :
    let slot := 0x2000 + 32 * (edgeOff + d)
    let wrRng : List (Nat × Nat) :=
      [(0x1000, 0x1060), (0x5c400 + 32 * j, 0x5c400 + 32 * j + 24),
       if act ∧ j = sib then (slot, slot + 24) else (0x1000, 0x1060)]
    SimRun emuSignImage s (ftsChainSaveM pos r ow d j e_d nd) (87 + 22 * cap r d) (fun t b c =>
      t.pc = NAT_PC_bgs_climb + BitVec.ofNat 64 (4 * if j + 1 < n_chains then 15 else 48) ∧
      (∀ r' ∈ bcKeepRegs, t.getReg r' = s.getReg r') ∧
      t.getReg .x19 = BitVec.ofNat 64 (0x5c200 + 32 * (j + 1)) ∧
      t.getReg .x27 = BitVec.ofNat 64 (j + 1) ∧
      NodeAt t (BitVec.ofNat 64 (0x5c400 + 32 * j)) b.1 ∧
      (act → j = sib → NodeAt t (BitVec.ofNat 64 slot) b.2) ∧
      MemEqOutside wrRng s t ∧
      c.steps ≤ 87 + 22 * cap r d ∧
      c.cycles ≤ (if act ∧ j = sib then 87 else 43) + (24 + ORACLE_QUERY_RISCV_CYCLES) * cap r d ∧
      c.blocks = cap r d ∧ c.calls = cap r d) := by
  intro slot wrRng
  have hMB : MEMORY_BYTES = 2 ^ 24 := rfl
  have hav_in : ∀ o : Nat, o ≤ 16 → o % 8 = 0 → accessValid (BitVec.ofNat 64 (0x5c200 + 32 * j) + BitVec.ofNat 64 o) 8 = true := fun o ho h8 => by
    rw [bv_ofNat_add]; exact accessValid_of_align8 (by omega) (by rw [hMB]; omega)
  have stH := symRun_sound bcHeadS (CodeAt.sub codeAt_NAT_bgs_climb 15 8 (by decide)) s hpc (by
    simp only [Result.obligs, bcHeadS.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs3, BitVec.add_zero]
    exact ⟨hav_in 16 (by decide) (by decide), hav_in 8 (by decide) (by decide), by simpa using hav_in 0 (by decide) (by decide)⟩)
  set u := bcHeadS.res.toState s with hu
  have hur : RegsPreserved [.x5, .x10, .x11, .x12, .x13, .x15, .x16] s u := SymState.regsPreserved rfl s _
  have hum : ∀ a, u.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have hu_nd : NodeRegs u .x10 .x11 .x12 nd := by
    refine ⟨?_, ?_, ?_⟩ <;> simp only [hu, Result.toState_getReg, bcHeadS.res, RegFile.get, E.eval, Addr.eval, hs3, BitVec.add_zero]
    · exact hnd.1
    · exact hnd.2.1
    · exact hnd.2.2
  have hu13 : u.getReg .x13 = packHdr0 0 KIND_BGS_GUARD r j d 0 0 := by
    simp only [hu, Result.toState_getReg, bcHeadS.res, RegFile.get, E.eval, BinOp.eval, hgp, hs11]
    exact bc_hdr_j hr hd (by omega)
  have hu15 : u.getReg .x15 = 0#64 := by simp [hu, bcHeadS.res, RegFile.get, E.eval]
  have hu16 : u.getReg .x16 = BitVec.ofNat 64 (cap r d) := by
    simp only [hu, Result.toState_getReg, bcHeadS.res, RegFile.get, E.eval, BinOp.eval, hs8, BitVec.add_zero]
  have hiff : BitVec.ofNat 64 j = s.getReg .x25 ↔ act = true ∧ j = sib := by
    rw [hs9]; cases act
    · simp only [Bool.false_eq_true, if_false, false_and, iff_false]
      intro e; have := congrArg BitVec.toNat e
      rw [bv_ofNat_toNat_of_lt (by omega)] at this
      have : (-1#64 : Word).toNat = 2 ^ 64 - 1 := by decide
      omega
    · simp only [if_true, true_and]
      constructor
      · intro e; have := congrArg BitVec.toNat e; rwa [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this
      · intro e; rw [e]
  have htail_step : ∀ (v : MachineState) (res : Node),
      v.pc = NAT_PC_bgs_climb + BitVec.ofNat 64 (4 * 42) →
      v.getReg .x19 = BitVec.ofNat 64 (0x5c200 + 32 * j) →
      v.getReg .x22 = BitVec.ofNat 64 n_chains →
      v.getReg .x27 = BitVec.ofNat 64 j →
      NodeRegs v .x10 .x11 .x12 res →
      ∃ t, Steps emuSignImage v 6 6 t ∧
        t.pc = NAT_PC_bgs_climb + BitVec.ofNat 64 (4 * if j + 1 < n_chains then 15 else 48) ∧
        RegsPreserved [.x19, .x27] v t ∧
        t.getReg .x19 = BitVec.ofNat 64 (0x5c200 + 32 * (j + 1)) ∧
        t.getReg .x27 = BitVec.ofNat 64 (j + 1) ∧
        NodeAt t (BitVec.ofNat 64 (0x5c400 + 32 * j)) res ∧
        MemEqOutside [(0x5c400 + 32 * j, 0x5c400 + 32 * j + 24)] v t := fun v res hvpc hv19 hv22 hv27 hvnd => by
    have hav_out : ∀ o : Nat, o ≤ 16 → o % 8 = 0 → accessValid (BitVec.ofNat 64 (0x5c200 + 32 * j) + BitVec.ofNat 64 (512 + o)) 8 = true := fun o ho h8 => by
      rw [bv_ofNat_add]; exact accessValid_of_align8 (by omega) (by rw [hMB]; omega)
    have stT := symRun_sound bcTailS (CodeAt.sub codeAt_NAT_bgs_climb 42 6 (by decide)) v hvpc (by
      simp only [Result.obligs, bcTailS.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hv19]
      exact ⟨hav_out 16 (by decide) (by decide), hav_out 8 (by decide) (by decide), hav_out 0 (by decide) (by decide)⟩)
    set t := bcTailS.res.toState v with ht
    have htm : ∀ a, t.getMem a =
        if a = BitVec.ofNat 64 (0x5c400 + 32 * j + 16) then v.getReg .x12
        else if a = BitVec.ofNat 64 (0x5c400 + 32 * j + 8) then v.getReg .x11
        else if a = BitVec.ofNat 64 (0x5c400 + 32 * j) then v.getReg .x10
        else v.getMem a := fun a => by
      simp only [ht, Result.toState_getMem, bcTailS.res, memEval, Addr.eval, E.eval, hv19]
      rw [show BitVec.ofNat 64 (0x5c200 + 32 * j) + 528#64 = BitVec.ofNat 64 (0x5c400 + 32 * j + 16) from by rw [bv_ofNat_add]; congr 1; omega,
          show BitVec.ofNat 64 (0x5c200 + 32 * j) + 520#64 = BitVec.ofNat 64 (0x5c400 + 32 * j + 8) from by rw [bv_ofNat_add]; congr 1; omega,
          show BitVec.ofNat 64 (0x5c200 + 32 * j) + 512#64 = BitVec.ofNat 64 (0x5c400 + 32 * j) from by rw [bv_ofNat_add]; congr 1; omega]
    have hne : ∀ x y : Nat, x < 24 → y < 24 → x ≠ y → BitVec.ofNat 64 (0x5c400 + 32 * j + x) ≠ BitVec.ofNat 64 (0x5c400 + 32 * j + y) :=
      fun x y _ _ hxy heq => by
        have := congrArg BitVec.toNat heq
        rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this; omega
    refine ⟨t, stT, ?_, SymState.regsPreserved rfl v _, ?_, ?_, ⟨?_, ?_, ?_⟩, fun a ha => ?_⟩
    · simp only [ht, Result.toState_pc, bcTailS.res, E.eval, BinOp.eval, CmpOp.eval, hv27, hv22, bv_ofNat_add,
        bv_ult_eq, bv_ofNat_toNat_of_lt (show j + 1 < 2 ^ 64 by omega), bv_ofNat_toNat_of_lt (show n_chains < 2 ^ 64 by omega), decide_eq_true_eq]
      by_cases hlt : j + 1 < n_chains
      · rw [if_pos hlt, if_pos hlt]
      · rw [if_neg hlt, if_neg hlt]
    · simp only [ht, Result.toState_getReg, bcTailS.res, RegFile.get, E.eval, BinOp.eval, hv19, bv_ofNat_add]; rfl
    · simp only [ht, Result.toState_getReg, bcTailS.res, RegFile.get, E.eval, BinOp.eval, hv27, bv_ofNat_add]
    · rw [htm, if_neg (by simpa using hne 0 16 (by decide) (by decide) (by decide)),
          if_neg (by simpa using hne 0 8 (by decide) (by decide) (by decide)), if_pos rfl]; exact hvnd.1
    · rw [bv_ofNat_add, htm, if_neg (hne 8 16 (by decide) (by decide) (by decide)), if_pos rfl]; exact hvnd.2.1
    · rw [bv_ofNat_add, htm, if_pos rfl]; exact hvnd.2.2
    · have h0 := ha _ (List.mem_singleton_self _)
      have hna : ∀ o : Nat, o < 24 → a ≠ BitVec.ofNat 64 (0x5c400 + 32 * j + o) := fun o ho heq => by
        rw [heq, bv_ofNat_toNat_of_lt (by omega)] at h0; simp only at h0; omega
      rw [htm, if_neg (hna 16 (by decide)), if_neg (hna 8 (by decide)), if_neg (by simpa using hna 0 (by decide))]
  have hdo_step : ∀ (v : MachineState) (st_c steps_c : Nat) (nd_c : Node),
      st_c + steps_c < 128 →
      v.pc = NAT_PC_bgs_climb + BitVec.ofNat 64 (4 * 40) →
      v.getReg .x13 = packHdr0 0 KIND_BGS_GUARD r j d st_c 0 →
      v.getReg .x15 = 0#64 →
      v.getReg .x16 = BitVec.ofNat 64 steps_c →
      v.getReg .x17 = 0#64 →
      v.getReg .x21 = BitVec.ofNat 64 (bgsWord1 pos 0 ow) →
      NodeRegs v .x10 .x11 .x12 nd_c →
      SimRun emuSignImage v (ftsChainM pos r ow d j st_c steps_c nd_c) (29 + 22 * steps_c) (fun w res c =>
        w.pc = NAT_PC_bgs_climb + BitVec.ofNat 64 (4 * 42) ∧
        NodeRegs w .x10 .x11 .x12 res ∧
        RegsPreserved (.x1 :: runChainNatClob) v w ∧
        MemEqOutside hashBufRange v w ∧
        c.steps ≤ 29 + 22 * steps_c ∧ c.cycles ≤ 29 + (24 + ORACLE_QUERY_RISCV_CYCLES) * steps_c ∧
        c.blocks = steps_c ∧ c.calls = steps_c) := fun v st_c steps_c nd_c hb hvpc hv13 hv15 hv16 hv17 hv21 hvnd => by
    have stD := symRun_sound bcDoS (CodeAt.sub codeAt_NAT_bgs_climb 40 2 (by decide)) v hvpc (by simp [Result.obligs, bcDoS.res, Oblig.all])
    set w0 := bcDoS.res.toState v with hw0
    have hw0r : RegsPreserved [.x1, .x14] v w0 := SymState.regsPreserved rfl v _
    have hw0m : ∀ a, w0.getMem a = v.getMem a := SymState.memEq_of_nil rfl v _
    have hw0pc : w0.pc = NAT_PC_run_chain := by simp only [hw0, Result.toState_pc, bcDoS.res, E.eval]
    have hw01 : w0.getReg .x1 = NAT_PC_bgs_climb + BitVec.ofNat 64 (4 * 42) := by
      simp only [hw0, Result.toState_getReg, bcDoS.res, RegFile.get, E.eval]; decide
    have hw014 : w0.getReg .x14 = BitVec.ofNat 64 (bgsWord1 pos 0 ow) := by
      simp only [hw0, Result.toState_getReg, bcDoS.res, RegFile.get, E.eval, BinOp.eval, hv21, BitVec.add_zero]
    rw [← S2769.Machine.chainIdeal_eq_ftsChainM]
    have hrc := (runChain_emu_gen w0 hw0pc KIND_BGS_GUARD r j d (bgsWord1 pos 0 ow) st_c 0 steps_c (decide (r = 14 ∧ d = 2)) nd_c
      (Or.inr rfl) (fun _ => decide_eq_false hnot14) (by omega)
      ((hw0r .x10 (by decide)).trans hvnd.1) ((hw0r .x11 (by decide)).trans hvnd.2.1) ((hw0r .x12 (by decide)).trans hvnd.2.2)
      ((hw0r .x13 (by decide)).trans hv13) hw014 ((hw0r .x15 (by decide)).trans hv15) ((hw0r .x16 (by decide)).trans hv16)
      (by rw [decide_eq_false hnot14]; exact (hw0r .x17 (by decide)).trans hv17)).toSimRun
    simp only [Nat.add_zero] at hrc
    refine (SimRun.steps_then stD hrc).conseq (by simp only [bcDoS.res]; omega) ?_
    rintro w res c ⟨c1, ⟨wpc, r10, r11, r12, _, wr, wm, hcs, hcc, hcb, hca⟩, _, rfl⟩ _
    refine ⟨wpc.trans (by rw [hw01]; decide), ⟨r10, r11, r12⟩,
      (hw0r.mono (by decide)).trans (wr.mono (by decide)) (fun _ h => h) (fun _ h => h),
      fun a ha => (wm a ha).trans (hw0m a),
      by simp [ExecCost.add, bcDoS.res]; omega, by simp [ExecCost.add, bcDoS.res]; omega,
      by simp [ExecCost.add, hcb], by simp [ExecCost.add, hca]⟩
  by_cases hopen : act = true ∧ j = sib
  · have hupc : u.pc = NAT_PC_bgs_climb + BitVec.ofNat 64 (4 * 23) := by
      simp only [hu, Result.toState_pc, bcHeadS.res, E.eval, CmpOp.eval, hs11, hiff.mpr hopen, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]; decide
    have hdig_u : u.getMem (BitVec.ofNat 64 (0x1240 + 8 * d)) = BitVec.ofNat 64 e_d := (hum _).trans hdig
    have h1240 : (BitVec.ofNat 64 d <<< ((3#64 : Word).toNat % 64) + 4672#64 : Word) = BitVec.ofNat 64 (0x1240 + 8 * d) := by
      clear * - hd; interval_cases d <;> decide
    have stA1 := symRun_sound bcAct1S (CodeAt.sub codeAt_NAT_bgs_climb 23 7 (by decide)) u hupc (by
      simp only [Result.obligs, bcAct1S.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hur .x23 (by decide), hs7, h1240]
      exact accessValid_of_align8 (by omega) (by rw [hMB]; omega))
    set v1 := bcAct1S.res.toState u with hv1
    have hv1r : RegsPreserved [.x1, .x4, .x5, .x6, .x14, .x16] u v1 := SymState.regsPreserved rfl u _
    have hv1m : ∀ a, v1.getMem a = u.getMem a := SymState.memEq_of_nil rfl u _
    have hv1pc : v1.pc = NAT_PC_run_chain := by simp only [hv1, Result.toState_pc, bcAct1S.res, E.eval]
    have hv1_1 : v1.getReg .x1 = NAT_PC_bgs_climb + BitVec.ofNat 64 (4 * 30) := by
      simp only [hv1, Result.toState_getReg, bcAct1S.res, RegFile.get, E.eval]; decide
    have hv1_4 : v1.getReg .x4 = BitVec.ofNat 64 e_d := by
      simp only [hv1, Result.toState_getReg, bcAct1S.res, RegFile.get, E.eval, Addr.eval, BinOp.eval, hur .x23 (by decide), hs7, h1240, hdig_u]
    have hv1_14 : v1.getReg .x14 = BitVec.ofNat 64 (bgsWord1 pos 0 ow) := by
      simp only [hv1, Result.toState_getReg, bcAct1S.res, RegFile.get, E.eval, BinOp.eval, hur .x21 (by decide), hs5, BitVec.add_zero]
    have hv1_16 : v1.getReg .x16 = BitVec.ofNat 64 (cap r d - e_d) := by
      simp only [hv1, Result.toState_getReg, bcAct1S.res, RegFile.get, E.eval, Addr.eval, BinOp.eval,
        hur .x24 (by decide), hs8, hur .x23 (by decide), hs7, h1240, hdig_u]
      exact bv_ofNat_sub he (by omega)
    have hrc1 := (runChain_emu_gen v1 hv1pc KIND_BGS_GUARD r j d (bgsWord1 pos 0 ow) 0 0 (cap r d - e_d) (decide (r = 14 ∧ d = 2)) nd
      (Or.inl rfl) (fun h => absurd rfl h) (by omega)
      ((hv1r .x10 (by decide)).trans hu_nd.1) ((hv1r .x11 (by decide)).trans hu_nd.2.1) ((hv1r .x12 (by decide)).trans hu_nd.2.2)
      ((hv1r .x13 (by decide)).trans hu13) hv1_14 ((hv1r .x15 (by decide)).trans hu15) hv1_16
      (by rw [decide_eq_false hnot14]; exact (hv1r .x17 (by decide)).trans ((hur .x17 (by decide)).trans ha7))).toSimRun
    simp only [Nat.zero_add] at hrc1
    rw [S2769.Machine.chainIdeal_eq_ftsChainM] at hrc1
    unfold ftsChainSaveM
    have hslot_lt : slot + 24 ≤ MEMORY_BYTES := by rw [hMB]; omega
    have hslot_ge : 0x2000 ≤ slot := by omega
    have hslot_hi : slot + 24 ≤ 0x5c400 := by omega
    have hchain_all := (SimRun.steps_then (stH.trans stA1) hrc1).bind (m₂ := 10 + (29 + 22 * e_d) + 6)
      (P₂ := fun v2 mid c1 t (b : Node × Node) c2 =>
        t.pc = NAT_PC_bgs_climb + BitVec.ofNat 64 (4 * if j + 1 < n_chains then 15 else 48) ∧
        (∀ r' ∈ bcKeepRegs, t.getReg r' = s.getReg r') ∧
        t.getReg .x19 = BitVec.ofNat 64 (0x5c200 + 32 * (j + 1)) ∧
        t.getReg .x27 = BitVec.ofNat 64 (j + 1) ∧
        NodeAt t (BitVec.ofNat 64 (0x5c400 + 32 * j)) b.1 ∧
        (act → j = sib → NodeAt t (BitVec.ofNat 64 slot) b.2) ∧
        MemEqOutside wrRng s t ∧
        c2.steps ≤ 45 + 22 * e_d ∧ c2.cycles ≤ 45 + (24 + ORACLE_QUERY_RISCV_CYCLES) * e_d ∧
        c2.blocks = e_d ∧ c2.calls = e_d) (by
      rintro v2 mid c1 ⟨c1', ⟨v2pc, r10, r11, r12, v2_13_fn, v2r, v2m, _, _, _, _⟩, _, _⟩ _
      have hv2pc : v2.pc = NAT_PC_bgs_climb + BitVec.ofNat 64 (4 * 30) := v2pc.trans (by rw [hv1_1]; decide)
      have hv2_13 : v2.getReg .x13 = packHdr0 0 KIND_BGS_GUARD r j d (cap r d - e_d) 0 := v2_13_fn (Or.inr trivial)
      have hv2_15 : v2.getReg .x15 = 0#64 := (v2r .x15 (by decide)).trans ((hv1r .x15 (by decide)).trans hu15)
      have hv2_keep : ∀ r' ∈ bcKeepRegs, v2.getReg r' = s.getReg r' := fun r' hr' => by
        have n1 : r' ∉ runChainNatClob := by revert r' hr'; decide
        have n2 : r' ∉ ([Reg.x1, .x4, .x5, .x6, .x14, .x16] : List Reg) := by revert r' hr'; decide
        have n3 : r' ∉ ([Reg.x5, .x10, .x11, .x12, .x13, .x15, .x16] : List Reg) := by revert r' hr'; decide
        rw [v2r r' n1, hv1r r' n2, hur r' n3]
      have hv2_19 : v2.getReg .x19 = BitVec.ofNat 64 (0x5c200 + 32 * j) :=
        (v2r .x19 (by decide)).trans ((hv1r .x19 (by decide)).trans ((hur .x19 (by decide)).trans hs3))
      have hv2_27 : v2.getReg .x27 = BitVec.ofNat 64 j :=
        (v2r .x27 (by decide)).trans ((hv1r .x27 (by decide)).trans ((hur .x27 (by decide)).trans hs11))
      have hv2_4 : v2.getReg .x4 = BitVec.ofNat 64 e_d := (v2r .x4 (by decide)).trans hv1_4
      have hv2_rowP : v2.getMem (s.getReg .x2 + 112#64) = rowP := by
        rw [v2m _ (by intro rng hrng; simp only [hashBufRange, List.mem_singleton] at hrng; subst hrng; right
                      rw [BitVec.toNat_add, show (112#64 : Word).toNat = 112 from rfl, Nat.mod_eq_of_lt (by rw [hMB] at hsp_ok; omega)]; omega),
            hv1m, hum, hrowP]
      have hv2_row : v2.getMem rowP = s.getMem rowP := by
        rw [v2m _ (by intro rng hrng; simp only [hashBufRange, List.mem_singleton] at hrng; subst hrng; right; omega),
            hv1m, hum]
      have hsp112 : accessValid (s.getReg .x2 + 112#64) 8 = true := by
        have h112 : (s.getReg .x2 + 112#64).toNat = (s.getReg .x2).toNat + 112 := by
          rw [BitVec.toNat_add, show (112#64 : Word).toNat = 112 from rfl, Nat.mod_eq_of_lt (by rw [hMB] at hsp_ok; omega)]
        apply accessValid_of_nat
        · rw [h112, hMB]; rw [hMB] at hsp_ok; omega
        · rw [h112]; omega
      have hrow7 : accessValid (rowP + 7#64) 1 = true := by
        apply accessValid_of_nat
        · rw [BitVec.toNat_add, show (7#64 : Word).toNat = 7 from rfl, Nat.mod_eq_of_lt (by rw [hMB] at hrowHi; omega), hMB]; rw [hMB] at hrowHi; omega
        · exact Nat.mod_one _
      have hslot_off : ∀ c : Nat, c ≤ 16 →
          (((UnOp.eval (.ld .bu 7) (s.getMem rowP) + BitVec.ofNat 64 d) <<< ((5#64 : Word).toNat % 64)) + BitVec.ofNat 64 (8192 + c) : Word) =
          BitVec.ofNat 64 (slot + c) := fun c hc => by
        change (((extractByte (s.getMem rowP) 7).zeroExtend 64 + BitVec.ofNat 64 d) <<< 5) + BitVec.ofNat 64 (8192 + c) = BitVec.ofNat 64 (slot + c)
        rw [hrowB, bv_ofNat_add]
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
        omega
      have hav_sl : ∀ o : Nat, o ≤ 16 → o % 8 = 0 → accessValid (BitVec.ofNat 64 (slot + o)) 8 = true := fun o ho h8 =>
        accessValid_of_align8 (by omega) (by omega)
      have stA2 := symRun_sound bcAct2S (CodeAt.sub codeAt_NAT_bgs_climb 30 10 (by decide)) v2 hv2pc (by
        simp only [Result.obligs, bcAct2S.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
          hv2_keep .x2 (by decide), hv2_keep .x23 (by decide), hs7, hv2_rowP, hv2_row, BitVec.add_zero,
          hslot_off 0 (by decide), hslot_off 8 (by decide), hslot_off 16 (by decide),
          hsp112, hrow7, hrow8, hav_sl 0 (by decide) (by decide), hav_sl 8 (by decide) (by decide), hav_sl 16 (by decide) (by decide), and_self])
      set v3 := bcAct2S.res.toState v2 with hv3
      have hv3r : RegsPreserved [.x5, .x6, .x16] v2 v3 := SymState.regsPreserved rfl v2 _
      have hv3m : ∀ a, v3.getMem a =
          if a = BitVec.ofNat 64 (slot + 16) then v2.getReg .x12
          else if a = BitVec.ofNat 64 (slot + 8) then v2.getReg .x11
          else if a = BitVec.ofNat 64 slot then v2.getReg .x10
          else v2.getMem a := fun a => by
        simp only [hv3, Result.toState_getMem, bcAct2S.res, memEval, Addr.eval, E.eval, BinOp.eval,
          hv2_keep .x2 (by decide), hv2_keep .x23 (by decide), hs7, hv2_rowP, hv2_row, BitVec.add_zero,
          hslot_off 0 (by decide), hslot_off 8 (by decide), hslot_off 16 (by decide), Nat.add_zero]
      have hv3_ne : ∀ x y : Nat, x < 24 → y < 24 → x ≠ y → BitVec.ofNat 64 (slot + x) ≠ BitVec.ofNat 64 (slot + y) :=
        fun x y _ _ hxy heq => by
          have := congrArg BitVec.toNat heq
          rw [bv_ofNat_toNat_of_lt (by rw [hMB] at hslot_lt; omega), bv_ofNat_toNat_of_lt (by rw [hMB] at hslot_lt; omega)] at this; omega
      have hv3_slot : NodeAt v3 (BitVec.ofNat 64 slot) mid := by
        refine ⟨?_, ?_, ?_⟩
        · rw [hv3m, if_neg (by simpa using hv3_ne 0 16 (by decide) (by decide) (by decide)),
              if_neg (by simpa using hv3_ne 0 8 (by decide) (by decide) (by decide)), if_pos rfl]; exact r10
        · rw [bv_ofNat_add, hv3m, if_neg (hv3_ne 8 16 (by decide) (by decide) (by decide)), if_pos rfl]; exact r11
        · rw [bv_ofNat_add, hv3m, if_pos rfl]; exact r12
      have hv3_mout : MemEqOutside [(slot, slot + 24)] v2 v3 := fun a ha => by
        have h0 := ha _ (List.mem_singleton_self _)
        have hna : ∀ o : Nat, o < 24 → a ≠ BitVec.ofNat 64 (slot + o) := fun o ho heq => by
          rw [heq, bv_ofNat_toNat_of_lt (by rw [hMB] at hslot_lt; omega)] at h0; simp only at h0; omega
        rw [hv3m, if_neg (hna 16 (by decide)), if_neg (hna 8 (by decide)), if_neg (by simpa using hna 0 (by decide))]
      have hv3pc : v3.pc = NAT_PC_bgs_climb + BitVec.ofNat 64 (4 * 40) := by
        simp only [hv3, Result.toState_pc, bcAct2S.res, E.eval]; decide
      have hv3_13 : v3.getReg .x13 = packHdr0 0 KIND_BGS_GUARD r j d (cap r d - e_d) 0 :=
        (hv3r .x13 (by decide)).trans hv2_13
      have hv3_15 : v3.getReg .x15 = 0#64 := (hv3r .x15 (by decide)).trans hv2_15
      have hv3_16 : v3.getReg .x16 = BitVec.ofNat 64 e_d := by
        simp only [hv3, Result.toState_getReg, bcAct2S.res, RegFile.get, E.eval, BinOp.eval, hv2_4, BitVec.add_zero]
      have hdo2 := hdo_step v3 (cap r d - e_d) e_d mid (by omega) hv3pc hv3_13 hv3_15 hv3_16
        ((hv3r .x17 (by decide)).trans ((hv2_keep .x17 (by decide)).trans ha7))
        ((hv3r .x21 (by decide)).trans ((hv2_keep .x21 (by decide)).trans hs5))
        ⟨(hv3r .x10 (by decide)).trans r10, (hv3r .x11 (by decide)).trans r11, (hv3r .x12 (by decide)).trans r12⟩
      have hdo2_fin := (SimRun.steps_then stA2 hdo2).then_steps_var (M := 6) (Q := fun t fin c2 =>
        t.pc = NAT_PC_bgs_climb + BitVec.ofNat 64 (4 * if j + 1 < n_chains then 15 else 48) ∧
        (∀ r' ∈ bcKeepRegs, t.getReg r' = s.getReg r') ∧
        t.getReg .x19 = BitVec.ofNat 64 (0x5c200 + 32 * (j + 1)) ∧
        t.getReg .x27 = BitVec.ofNat 64 (j + 1) ∧
        NodeAt t (BitVec.ofNat 64 (0x5c400 + 32 * j)) fin ∧
        NodeAt t (BitVec.ofNat 64 slot) mid ∧
        MemEqOutside wrRng s t ∧
        c2.steps ≤ 45 + 22 * e_d ∧ c2.cycles ≤ 45 + (24 + ORACLE_QUERY_RISCV_CYCLES) * e_d ∧
        c2.blocks = e_d ∧ c2.calls = e_d) (by
          rintro v4 fin c2 ⟨c2', ⟨v4pc, v4nd, v4r, v4m, h2s, h2c, h2b, h2a⟩, _, rfl⟩ _
          have hv4_19 : v4.getReg .x19 = BitVec.ofNat 64 (0x5c200 + 32 * j) :=
            (v4r .x19 (by decide)).trans ((hv3r .x19 (by decide)).trans hv2_19)
          have hv4_22 : v4.getReg .x22 = BitVec.ofNat 64 n_chains :=
            (v4r .x22 (by decide)).trans ((hv3r .x22 (by decide)).trans ((hv2_keep .x22 (by decide)).trans hs6))
          have hv4_27 : v4.getReg .x27 = BitVec.ofNat 64 j :=
            (v4r .x27 (by decide)).trans ((hv3r .x27 (by decide)).trans hv2_27)
          obtain ⟨t, stT, tpc, tr, t19, t27, tnd, tm⟩ := htail_step v4 fin v4pc hv4_19 hv4_22 hv4_27 v4nd
          have hslot_m : ∀ o : Nat, o ≤ 16 → t.getMem (BitVec.ofNat 64 slot + BitVec.ofNat 64 o) =
              v3.getMem (BitVec.ofNat 64 slot + BitVec.ofNat 64 o) := fun o ho => by
            rw [bv_ofNat_add]
            have h1 : t.getMem (BitVec.ofNat 64 (slot + o)) = v4.getMem (BitVec.ofNat 64 (slot + o)) :=
              tm _ (by intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng; left
                       rw [bv_ofNat_toNat_of_lt (by rw [hMB] at hslot_lt; omega)]; omega)
            have h2 : v4.getMem (BitVec.ofNat 64 (slot + o)) = v3.getMem (BitVec.ofNat 64 (slot + o)) :=
              v4m _ (by intro rng hrng; simp only [hashBufRange, List.mem_singleton] at hrng; subst hrng; right
                        rw [bv_ofNat_toNat_of_lt (by rw [hMB] at hslot_lt; omega)]; omega)
            exact h1.trans h2
          refine ⟨6, 6, t, le_rfl, stT, tpc, fun r' hr' => ?_, t19, t27, tnd,
            ⟨by simpa [BitVec.add_zero] using (hslot_m 0 (by decide)).trans (by simpa [BitVec.add_zero] using hv3_slot.1),
             (hslot_m 8 (by decide)).trans hv3_slot.2.1,
             (hslot_m 16 (by decide)).trans hv3_slot.2.2⟩,
            fun a ha => ?_,
            by simp only [ExecCost.add, bcAct2S.res]; omega,
            by simp only [ExecCost.add, bcAct2S.res]; omega,
            by simp [ExecCost.add, h2b], by simp [ExecCost.add, h2a]⟩
          · have n4 : r' ∉ (.x1 :: runChainNatClob) := by revert r' hr'; decide
            have n3 : r' ∉ ([Reg.x5, .x6, .x16] : List Reg) := by revert r' hr'; decide
            have nt : r' ∉ ([Reg.x19, .x27] : List Reg) := by revert r' hr'; decide
            rw [tr r' nt, v4r r' n4, hv3r r' n3, hv2_keep r' hr']
          · have ha_hb : ∀ rng ∈ hashBufRange, a.toNat < rng.1 ∨ rng.2 ≤ a.toNat := fun rng hrng =>
              ha rng (by simp only [hashBufRange, List.mem_singleton] at hrng; subst hrng; simp [wrRng])
            have ha_end : ∀ rng ∈ [(0x5c400 + 32 * j, 0x5c400 + 32 * j + 24)], a.toNat < rng.1 ∨ rng.2 ≤ a.toNat := fun rng hrng =>
              ha rng (by simp only [List.mem_singleton] at hrng; subst hrng; simp [wrRng])
            have ha_sl : ∀ rng ∈ [(slot, slot + 24)], a.toNat < rng.1 ∨ rng.2 ≤ a.toNat := fun rng hrng =>
              ha rng (by simp only [List.mem_singleton] at hrng; subst hrng; simp [wrRng, hopen])
            rw [tm a ha_end, v4m a ha_hb, hv3_mout a ha_sl, v2m a ha_hb, hv1m, hum])
      have hbind_pure := hdo2_fin.bind (m₂ := 0) (ideal₂ := fun fin => pure (fin, mid))
        (P₂ := fun t fin _ u b c => u = t ∧ b = (fin, mid) ∧ c = ⟨0, 0, 0, 0⟩)
        (fun t fin _ _ _ => SimRun.of_steps_val (fin, mid) (Steps.refl t))
      refine hbind_pure.conseq (by simp only [bcAct2S.res]; omega) ?_
      rintro u b c ⟨t, fin, c2, c3, ⟨tpc, tk, t19, t27, tnd, tsl, tm, h2s, h2c, h2b, h2a⟩, _, ⟨rfl, rfl, rfl⟩, _, rfl⟩ _
      exact ⟨tpc, tk, t19, t27, tnd, fun _ _ => tsl, tm,
        by simp [ExecCost.add]; omega, by simp [ExecCost.add]; omega,
        by simp [ExecCost.add, h2b], by simp [ExecCost.add, h2a]⟩)
    refine hchain_all.conseq (by simp only [bcHeadS.res, bcAct1S.res]; omega) ?_
    rintro t b c ⟨v2, mid, c1, c2, ⟨c1', ⟨_, _, _, _, _, _, _, h1s, h1c, h1b, h1a⟩, _, rfl⟩, _, ⟨tpc, tk, t19, t27, tnd, tsl, tm, h2s, h2c, h2b, h2a⟩, _, rfl⟩ _
    refine ⟨tpc, tk, t19, t27, tnd, tsl, tm,
      by simp only [ExecCost.add, bcHeadS.res, bcAct1S.res]; omega,
      by simp only [ExecCost.add, bcHeadS.res, bcAct1S.res, if_pos hopen]
         have : (24 + ORACLE_QUERY_RISCV_CYCLES) * (cap r d - e_d) + (24 + ORACLE_QUERY_RISCV_CYCLES) * e_d =
             (24 + ORACLE_QUERY_RISCV_CYCLES) * cap r d := by rw [← Nat.mul_add, Nat.sub_add_cancel he]
         omega,
      by simp only [ExecCost.add]; omega,
      by simp only [ExecCost.add]; omega⟩
  · -- Inactive branch (`¬(act = true ∧ j = sib)`): jumps straight from `bcHeadS` to `bgs_call2` (`[40]`)!
    have hupc : u.pc = NAT_PC_bgs_climb + BitVec.ofNat 64 (4 * 40) := by
      simp only [hu, Result.toState_pc, bcHeadS.res, E.eval, CmpOp.eval, hs11,
        show (BitVec.ofNat 64 j != s.getReg .x25) = true from by rw [bne_iff_ne]; intro heq; exact hopen (hiff.mp heq),
        ↓reduceIte]; decide
    have hdo := hdo_step u 0 (cap r d) nd (by omega) hupc hu13 hu15 hu16
      ((hur .x17 (by decide)).trans ha7) ((hur .x21 (by decide)).trans hs5) hu_nd
    have hfull := (SimRun.steps_then stH hdo).then_steps_var (M := 6) (Q := fun t fin c =>
      t.pc = NAT_PC_bgs_climb + BitVec.ofNat 64 (4 * if j + 1 < n_chains then 15 else 48) ∧
      (∀ r' ∈ bcKeepRegs, t.getReg r' = s.getReg r') ∧
      t.getReg .x19 = BitVec.ofNat 64 (0x5c200 + 32 * (j + 1)) ∧
      t.getReg .x27 = BitVec.ofNat 64 (j + 1) ∧
      NodeAt t (BitVec.ofNat 64 (0x5c400 + 32 * j)) fin ∧
      MemEqOutside wrRng s t ∧
      c.steps ≤ 87 + 22 * cap r d ∧ c.cycles ≤ 43 + (24 + ORACLE_QUERY_RISCV_CYCLES) * cap r d ∧
      c.blocks = cap r d ∧ c.calls = cap r d) (by
        rintro v2 fin c ⟨c1, ⟨v2pc, v2nd, v2r, v2m, h1s, h1c, h1b, h1a⟩, _, rfl⟩ _
        have hv2_19 : v2.getReg .x19 = BitVec.ofNat 64 (0x5c200 + 32 * j) :=
          (v2r .x19 (by decide)).trans ((hur .x19 (by decide)).trans hs3)
        have hv2_22 : v2.getReg .x22 = BitVec.ofNat 64 n_chains :=
          (v2r .x22 (by decide)).trans ((hur .x22 (by decide)).trans hs6)
        have hv2_27 : v2.getReg .x27 = BitVec.ofNat 64 j :=
          (v2r .x27 (by decide)).trans ((hur .x27 (by decide)).trans hs11)
        obtain ⟨t, stT, tpc, tr, t19, t27, tnd, tm⟩ := htail_step v2 fin v2pc hv2_19 hv2_22 hv2_27 v2nd
        refine ⟨6, 6, t, le_rfl, stT, tpc, fun r' hr' => ?_, t19, t27, tnd, fun a ha => ?_,
          by simp only [ExecCost.add, bcHeadS.res]; omega,
          by simp only [ExecCost.add, bcHeadS.res]; omega,
          by simp [ExecCost.add, h1b], by simp [ExecCost.add, h1a]⟩
        · have n2 : r' ∉ (.x1 :: runChainNatClob) := by revert r' hr'; decide
          have nu : r' ∉ ([Reg.x5, .x10, .x11, .x12, .x13, .x15, .x16] : List Reg) := by revert r' hr'; decide
          have nt : r' ∉ ([Reg.x19, .x27] : List Reg) := by revert r' hr'; decide
          rw [tr r' nt, v2r r' n2, hur r' nu]
        · have ha_hb : ∀ rng ∈ hashBufRange, a.toNat < rng.1 ∨ rng.2 ≤ a.toNat := fun rng hrng =>
            ha rng (by simp only [hashBufRange, List.mem_singleton] at hrng; subst hrng; simp [wrRng])
          have ha_end : ∀ rng ∈ [(0x5c400 + 32 * j, 0x5c400 + 32 * j + 24)], a.toNat < rng.1 ∨ rng.2 ≤ a.toNat := fun rng hrng =>
            ha rng (by simp only [List.mem_singleton] at hrng; subst hrng; simp [wrRng])
          rw [tm a ha_end, v2m a ha_hb, hum])
    have heq := bgs_chain_add pos r ow d j (cap r d - e_d) 0 e_d nd
    rw [Nat.sub_add_cancel he, Nat.zero_add] at heq
    rw [heq] at hfull
    exact (bgs_run_ghost hfull).conseq (by simp only [bcHeadS.res]; omega) fun t b c ⟨tpc, tk, t19, t27, tnd, tm, hcs, hcc, hcb, hca⟩ _ =>
      ⟨tpc, tk, t19, t27, tnd, fun ha hj' => absurd ⟨ha, hj'⟩ hopen, tm, hcs, by rw [if_neg hopen]; exact hcc, hcb, hca⟩

/-- Full loop (`j = i .. n_chains - 1`) of `NAT_CODE_bgs_climb` (`[15..47]`), proving `seqM ftsChainSaveM`. -/
private theorem bgsClimb_loop_emu
    (pos r ow d e_d edgeOff n_chains : Nat) (act : Bool) (sib : Nat) (rowP : Word) (cur : List Node)
    (hr : r < 15) (hd : d < 4) (hcap : cap r d ≤ 14) (he : e_d ≤ cap r d) (hnot14 : ¬ (r = 14 ∧ d = 2))
    (hedge : edgeOff + d ≤ 47) (hn : 1 ≤ n_chains) (hn16 : n_chains ≤ 16) (hsib : sib < n_chains)
    (hrow8 : rowP.toNat % 8 = 0) (hrowOut : 0x5c600 ≤ rowP.toNat) (hrowHi : rowP.toNat + 8 ≤ MEMORY_BYTES) :
    ∀ (rem i : Nat), i + rem = n_chains →
      ∀ (s : MachineState),
        s.pc = NAT_PC_bgs_climb + BitVec.ofNat 64 (4 * if i < n_chains then 15 else 48) →
        ((s.getReg .x2).toNat % 8 = 0 ∧ 0x200000 ≤ (s.getReg .x2).toNat ∧ (s.getReg .x2).toNat + 144 ≤ MEMORY_BYTES) →
        s.getReg .x3 = packHdr0 0 KIND_BGS_GUARD r 0 d 0 0 →
        s.getReg .x17 = 0#64 →
        s.getReg .x19 = BitVec.ofNat 64 (0x5c200 + 32 * i) →
        s.getReg .x21 = BitVec.ofNat 64 (bgsWord1 pos 0 ow) →
        s.getReg .x22 = BitVec.ofNat 64 n_chains →
        s.getReg .x23 = BitVec.ofNat 64 d →
        s.getReg .x24 = BitVec.ofNat 64 (cap r d) →
        s.getReg .x25 = (if act then BitVec.ofNat 64 sib else -1#64) →
        s.getReg .x27 = BitVec.ofNat 64 i →
        (∀ j, i ≤ j → j < n_chains → NodeAt s (BitVec.ofNat 64 (0x5c200 + 32 * j)) (cur.getD j 0)) →
        s.getMem (BitVec.ofNat 64 (0x1240 + 8 * d)) = BitVec.ofNat 64 e_d →
        s.getMem (s.getReg .x2 + 112#64) = rowP →
        (extractByte (s.getMem rowP) 7).zeroExtend 64 = BitVec.ofNat 64 edgeOff →
        let slot := 0x2000 + 32 * (edgeOff + d)
        let wrRng : List (Nat × Nat) :=
          [(0x1000, 0x1060), (0x5c400 + 32 * i, 0x5c600), if act ∧ i ≤ sib then (slot, slot + 24) else (0x1000, 0x1060)]
        SimRun emuSignImage s (seqM (fun j => ftsChainSaveM pos r ow d j e_d (cur.getD j 0)) rem i)
          (rem * (87 + 22 * cap r d)) (fun t as c =>
            t.pc = NAT_PC_bgs_climb + BitVec.ofNat 64 (4 * 48) ∧
            as.length = rem ∧
            (∀ r' ∈ bcKeepRegs, t.getReg r' = s.getReg r') ∧
            (∀ k < rem, NodeAt t (BitVec.ofNat 64 (0x5c400 + 32 * (i + k))) (as.getD k 0).1) ∧
            (act → i ≤ sib → NodeAt t (BitVec.ofNat 64 slot) (as.getD (sib - i) 0).2) ∧
            MemEqOutside wrRng s t ∧
            c.steps ≤ rem * (87 + 22 * cap r d) ∧
            c.cycles ≤ (if act ∧ i ≤ sib then 44 else 0) + rem * (43 + (24 + ORACLE_QUERY_RISCV_CYCLES) * cap r d) ∧
            c.blocks = rem * cap r d ∧ c.calls = rem * cap r d) := by
  intro rem
  induction rem with
  | zero =>
    intro i hi s hpc _ _ _ _ _ _ _ _ _ _ _ _ _ _
    simp only [seqM, Nat.zero_mul]
    rw [if_neg (by omega)] at hpc
    refine (SimRun.of_steps_val ([] : List (Node × Node)) (Steps.refl s)).conseq le_rfl ?_
    rintro t as c ⟨rfl, rfl, rfl⟩ _
    exact ⟨hpc, rfl, fun _ _ => rfl, fun k hk => absurd hk (Nat.not_lt_zero _),
      fun _ hle => absurd hle (by omega), fun _ _ => rfl, by decide, Nat.zero_le _, rfl, rfl⟩
  | succ rem' ih =>
    intro i hi s hpc hsp hgp ha7 hs3 hs5 hs6 hs7 hs8 hs9 hs11 hcur hdig hrowP hrowB
    have hilt : i < n_chains := by omega
    rw [if_pos hilt] at hpc
    simp only [seqM]
    have hstep := bgsClimb_iter_emu pos r ow d e_d edgeOff n_chains i act sib rowP (cur.getD i 0)
      hr hd hcap he hnot14 hedge hn16 hilt (by omega) hrow8 (by omega) hrowHi
      s hpc hsp hgp ha7 hs3 hs5 hs6 hs7 hs8 hs9 hs11 (hcur i le_rfl hilt) hdig hrowP hrowB
    have hMB : MEMORY_BYTES = 2 ^ 24 := rfl
    set slot := 0x2000 + 32 * (edgeOff + d)
    have hslot_lt : slot + 24 ≤ 0x5c200 := by omega
    have hslot_ge : 0x2000 ≤ slot := by omega
    have hwr_rec : ∀ (t1 : MachineState) (b1 : Node × Node) (c1 : ExecCost),
        (t1.pc = NAT_PC_bgs_climb + BitVec.ofNat 64 (4 * if i + 1 < n_chains then 15 else 48) ∧
          (∀ r' ∈ bcKeepRegs, t1.getReg r' = s.getReg r') ∧
          t1.getReg .x19 = BitVec.ofNat 64 (0x5c200 + 32 * (i + 1)) ∧
          t1.getReg .x27 = BitVec.ofNat 64 (i + 1) ∧
          NodeAt t1 (BitVec.ofNat 64 (0x5c400 + 32 * i)) b1.1 ∧
          (act → i = sib → NodeAt t1 (BitVec.ofNat 64 slot) b1.2) ∧
          MemEqOutside [(0x1000, 0x1060), (0x5c400 + 32 * i, 0x5c400 + 32 * i + 24),
            if act ∧ i = sib then (slot, slot + 24) else (0x1000, 0x1060)] s t1 ∧
          c1.steps ≤ 87 + 22 * cap r d ∧ c1.cycles ≤ (if act ∧ i = sib then 87 else 43) + (24 + ORACLE_QUERY_RISCV_CYCLES) * cap r d ∧
          c1.blocks = cap r d ∧ c1.calls = cap r d) →
        SimRun emuSignImage t1
          (do let as' ← seqM (fun j => ftsChainSaveM pos r ow d j e_d (cur.getD j 0)) rem' (i + 1); pure (b1 :: as'))
          (rem' * (87 + 22 * cap r d)) (fun t as c2 =>
            t.pc = NAT_PC_bgs_climb + BitVec.ofNat 64 (4 * 48) ∧
            as.length = rem' + 1 ∧
            (∀ r' ∈ bcKeepRegs, t.getReg r' = s.getReg r') ∧
            (∀ k < rem' + 1, NodeAt t (BitVec.ofNat 64 (0x5c400 + 32 * (i + k))) (as.getD k 0).1) ∧
            (act → i ≤ sib → NodeAt t (BitVec.ofNat 64 slot) (as.getD (sib - i) 0).2) ∧
            MemEqOutside [(0x1000, 0x1060), (0x5c400 + 32 * i, 0x5c600),
              if act ∧ i ≤ sib then (slot, slot + 24) else (0x1000, 0x1060)] s t ∧
            c2.steps ≤ rem' * (87 + 22 * cap r d) ∧
            c2.cycles ≤ (if act ∧ i + 1 ≤ sib then 44 else 0) + rem' * (43 + (24 + ORACLE_QUERY_RISCV_CYCLES) * cap r d) ∧
            c2.blocks = rem' * cap r d ∧ c2.calls = rem' * cap r d) := fun t1 b1 c1 h1 => by
      obtain ⟨t1pc, t1k, t1_19, t1_27, t1_nd, t1_sl, t1m, _, _, _, _⟩ := h1
      have hsp1 : (t1.getReg .x2).toNat % 8 = 0 ∧ 0x200000 ≤ (t1.getReg .x2).toNat ∧ (t1.getReg .x2).toNat + 144 ≤ MEMORY_BYTES := by
        rw [t1k .x2 (by decide)]; exact hsp
      have ht1m_out : ∀ a : Word,
          (a.toNat < 0x1000 ∨ 0x1060 ≤ a.toNat) →
          (a.toNat < 0x5c400 + 32 * i ∨ 0x5c400 + 32 * i + 24 ≤ a.toNat) →
          (a.toNat < slot ∨ slot + 24 ≤ a.toNat) →
          t1.getMem a = s.getMem a := fun a ha1 ha2 ha3 =>
        t1m a (by intro rng hrng; simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
                  rcases hrng with rfl | rfl | rfl
                  · exact ha1
                  · exact ha2
                  · split_ifs <;> assumption)
      have hcur1 : ∀ j, i + 1 ≤ j → j < n_chains → NodeAt t1 (BitVec.ofNat 64 (0x5c200 + 32 * j)) (cur.getD j 0) := by
        intro j hji hjn
        have hkeep : ∀ o : Nat, o ≤ 16 → t1.getMem (BitVec.ofNat 64 (0x5c200 + 32 * j) + BitVec.ofNat 64 o) =
            s.getMem (BitVec.ofNat 64 (0x5c200 + 32 * j) + BitVec.ofNat 64 o) := fun o ho => by
          rw [bv_ofNat_add]
          exact ht1m_out _ (Or.inr (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega))
            (Or.inl (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega))
            (Or.inr (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega))
        have hj0 := hcur j (by omega) hjn
        exact ⟨by simpa [BitVec.add_zero] using (hkeep 0 (by decide)).trans (by simpa [BitVec.add_zero] using hj0.1),
               (hkeep 8 (by decide)).trans hj0.2.1,
               (hkeep 16 (by decide)).trans hj0.2.2⟩
      have hdig1 : t1.getMem (BitVec.ofNat 64 (0x1240 + 8 * d)) = BitVec.ofNat 64 e_d :=
        (ht1m_out _ (Or.inr (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega))
          (Or.inl (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega))
          (Or.inl (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega))).trans hdig
      have hrowP1 : t1.getMem (t1.getReg .x2 + 112#64) = rowP := by
        rw [t1k .x2 (by decide)]
        have hto : (s.getReg .x2 + 112#64).toNat = (s.getReg .x2).toNat + 112 := by
          rw [BitVec.toNat_add, show (112#64 : Word).toNat = 112 from rfl, Nat.mod_eq_of_lt (by rw [hMB] at hsp; omega)]
        exact (ht1m_out _ (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega))).trans hrowP
      have hrowB1 : (extractByte (t1.getMem rowP) 7).zeroExtend 64 = BitVec.ofNat 64 edgeOff := by
        rw [ht1m_out _ (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega))]; exact hrowB
      have hrec := ih (i + 1) (by omega) t1 t1pc hsp1
        ((t1k .x3 (by decide)).trans hgp) ((t1k .x17 (by decide)).trans ha7) t1_19
        ((t1k .x21 (by decide)).trans hs5) ((t1k .x22 (by decide)).trans hs6)
        ((t1k .x23 (by decide)).trans hs7) ((t1k .x24 (by decide)).trans hs8)
        ((t1k .x25 (by decide)).trans hs9) t1_27 hcur1 hdig1 hrowP1 hrowB1
      have hrec_map := hrec.bind (m₂ := 0) (ideal₂ := fun as' => pure (b1 :: as'))
        (P₂ := fun t as' _ u as_fin c => u = t ∧ as_fin = b1 :: as' ∧ c = ⟨0, 0, 0, 0⟩)
        (fun t as' _ _ _ => SimRun.of_steps_val (b1 :: as') (Steps.refl t))
      refine hrec_map.conseq (by omega) ?_
      rintro t as_fin c2 ⟨t', as', c2', c3, ⟨tpc, hlen, tk, tarr, tsl, tm, h2s, h2c, h2b, h2a⟩, _, ⟨rfl, rfl, rfl⟩, _, rfl⟩ _
      have htm_out : ∀ a : Word,
          (a.toNat < 0x1000 ∨ 0x1060 ≤ a.toNat) →
          (a.toNat < 0x5c400 + 32 * (i + 1) ∨ 0x5c600 ≤ a.toNat) →
          ((act ∧ i + 1 ≤ sib) → (a.toNat < slot ∨ slot + 24 ≤ a.toNat)) →
          t.getMem a = t1.getMem a := fun a ha1 ha2 ha3 =>
        tm a (by
          intro rng hrng; simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
          rcases hrng with rfl | rfl | rfl
          · exact ha1
          · exact ha2
          · split_ifs with hact
            · exact ha3 hact
            · exact ha1)
      have t_nd_i : NodeAt t (BitVec.ofNat 64 (0x5c400 + 32 * i)) b1.1 := by
        have hk : ∀ o : Nat, o ≤ 16 → t.getMem (BitVec.ofNat 64 (0x5c400 + 32 * i) + BitVec.ofNat 64 o) =
            t1.getMem (BitVec.ofNat 64 (0x5c400 + 32 * i) + BitVec.ofNat 64 o) := fun o ho => by
          rw [bv_ofNat_add]
          exact htm_out _ (Or.inr (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega))
            (Or.inl (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega))
            (fun _ => Or.inr (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega))
        exact ⟨by simpa [BitVec.add_zero] using (hk 0 (by decide)).trans (by simpa [BitVec.add_zero] using t1_nd.1),
               (hk 8 (by decide)).trans t1_nd.2.1,
               (hk 16 (by decide)).trans t1_nd.2.2⟩
      have t_arr_all : ∀ k < rem' + 1, NodeAt t (BitVec.ofNat 64 (0x5c400 + 32 * (i + k))) ((b1 :: as').getD k 0).1 := by
        intro k hk
        cases k with
        | zero => simpa using t_nd_i
        | succ k' =>
          have := tarr k' (by omega)
          simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this
      have t_sl_all : act → i ≤ sib → NodeAt t (BitVec.ofNat 64 slot) ((b1 :: as').getD (sib - i) 0).2 := by
        intro hact hle
        by_cases heq : sib = i
        · subst heq; simp only [Nat.sub_self, List.getD_cons_zero]
          have hns : ¬ (act ∧ sib + 1 ≤ sib) := by omega
          have hk : ∀ o : Nat, o ≤ 16 → t.getMem (BitVec.ofNat 64 slot + BitVec.ofNat 64 o) =
              t1.getMem (BitVec.ofNat 64 slot + BitVec.ofNat 64 o) := fun o ho => by
            rw [bv_ofNat_add]
            exact htm_out _ (Or.inr (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega))
              (Or.inl (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega))
              (fun h => absurd h hns)
          have h1s := t1_sl hact rfl
          exact ⟨by simpa [BitVec.add_zero] using (hk 0 (by decide)).trans (by simpa [BitVec.add_zero] using h1s.1),
                 (hk 8 (by decide)).trans h1s.2.1,
                 (hk 16 (by decide)).trans h1s.2.2⟩
        · have hgt : i + 1 ≤ sib := by omega
          have hsub : sib - i = (sib - (i + 1)) + 1 := by omega
          rw [hsub, List.getD_cons_succ]
          exact tsl hact hgt
      have t_mem : MemEqOutside [(0x1000, 0x1060), (0x5c400 + 32 * i, 0x5c600),
          if act ∧ i ≤ sib then (slot, slot + 24) else (0x1000, 0x1060)] s t := fun a ha => by
        have ha1 : a.toNat < 0x1000 ∨ 0x1060 ≤ a.toNat := ha (0x1000, 0x1060) (by simp)
        have ha2 : a.toNat < 0x5c400 + 32 * i ∨ 0x5c600 ≤ a.toNat := ha (0x5c400 + 32 * i, 0x5c600) (by simp)
        have ha3 : (act ∧ i ≤ sib) → (a.toNat < slot ∨ slot + 24 ≤ a.toNat) := fun h =>
          ha (slot, slot + 24) (by simp [h])
        have htm1 : t.getMem a = t1.getMem a := htm_out a ha1
          (by rcases ha2 with h | h
              · exact Or.inl (by omega)
              · exact Or.inr h)
          (fun h => ha3 ⟨h.1, by omega⟩)
        have ht1s : t1.getMem a = s.getMem a := t1m a (by
          intro rng hrng; simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
          rcases hrng with rfl | rfl | rfl
          · exact ha1
          · rcases ha2 with h | h
            · exact Or.inl h
            · exact Or.inr (by omega)
          · split_ifs with h
            · exact ha3 ⟨h.1, by omega⟩
            · exact ha1)
        exact htm1.trans ht1s
      exact ⟨tpc, by simp [hlen], fun r' hr' => (tk r' hr').trans (t1k r' hr'), t_arr_all, t_sl_all, t_mem,
        by simp [ExecCost.add]; omega, by simp [ExecCost.add] at h2c ⊢; omega,
        by simp [ExecCost.add, h2b], by simp [ExecCost.add, h2a]⟩
    refine (hstep.bind (m₂ := rem' * (87 + 22 * cap r d))
      (P₂ := fun _ _ _ t as c2 =>
        t.pc = NAT_PC_bgs_climb + BitVec.ofNat 64 (4 * 48) ∧
        as.length = rem' + 1 ∧
        (∀ r' ∈ bcKeepRegs, t.getReg r' = s.getReg r') ∧
        (∀ k < rem' + 1, NodeAt t (BitVec.ofNat 64 (0x5c400 + 32 * (i + k))) (as.getD k 0).1) ∧
        (act → i ≤ sib → NodeAt t (BitVec.ofNat 64 slot) (as.getD (sib - i) 0).2) ∧
        MemEqOutside [(0x1000, 0x1060), (0x5c400 + 32 * i, 0x5c600),
          if act ∧ i ≤ sib then (slot, slot + 24) else (0x1000, 0x1060)] s t ∧
        c2.steps ≤ rem' * (87 + 22 * cap r d) ∧
        c2.cycles ≤ (if act ∧ i + 1 ≤ sib then 44 else 0) + rem' * (43 + (24 + ORACLE_QUERY_RISCV_CYCLES) * cap r d) ∧
        c2.blocks = rem' * cap r d ∧ c2.calls = rem' * cap r d)
      (fun t1 b1 c1 h1 _ => hwr_rec t1 b1 c1 h1)).conseq (by ring_nf; omega) ?_
    rintro t as c ⟨t1, b1, c1, c2, ⟨_, _, _, _, _, _, _, h1s, h1c, h1b, h1a⟩, _, ⟨tpc, hlen, tk, tarr, tsl, tm, h2s, h2c, h2b, h2a⟩, _, rfl⟩ _
    exact ⟨tpc, hlen, tk, tarr, tsl, tm,
      by simp only [ExecCost.add]; ring_nf at h1s h2s ⊢; omega,
      by simp only [ExecCost.add]
         have hmul : (rem' + 1) * (43 + (24 + ORACLE_QUERY_RISCV_CYCLES) * cap r d) =
             (43 + (24 + ORACLE_QUERY_RISCV_CYCLES) * cap r d) + rem' * (43 + (24 + ORACLE_QUERY_RISCV_CYCLES) * cap r d) := by ring
         rw [hmul]
         by_cases hact : act = true <;> simp only [hact, true_and, false_and, Bool.false_eq_true, ↓reduceIte] at h1c h2c ⊢ <;>
           (try split_ifs at h1c h2c ⊢) <;> omega,
      by simp only [ExecCost.add, h1b, h2b]; ring,
      by simp only [ExecCost.add, h1a, h2a]; ring⟩

/-- Full `NAT_CODE_bgs_climb` (`[0..49]`): reads `s0, s4, s6, s8, s9, s10` from `SG_VM_REGS`,
    runs all `n_chains` chains (`j = 0 .. n_chains - 1`), writes ends to `0x5c400 + 32*j`
    and (if `act`) the saved mid node to `0x2000 + 32*(edgeOff + d)`, advances `s2 += 464`,
    and jumps straight to `SG_PC_VM_FETCH`! -/
theorem bgsClimb_emu
    (pos r ow d e_d edgeOff n_chains : Nat) (act : Bool) (sib : Nat) (rowP : Word) (cur : List Node)
    (hr : r < 15) (hd : d < 4) (hcap : cap r d ≤ 14) (he : e_d ≤ cap r d) (hnot14 : ¬ (r = 14 ∧ d = 2))
    (hedge : edgeOff + d ≤ 47) (hn : 1 ≤ n_chains) (hn16 : n_chains ≤ 16) (hsib : sib < n_chains)
    (hrow8 : rowP.toNat % 8 = 0) (hrowOut : 0x5c600 ≤ rowP.toNat) (hrowHi : rowP.toNat + 8 ≤ MEMORY_BYTES)
    (s : MachineState) (hpc : s.pc = NAT_PC_bgs_climb)
    (hs1 : s.getReg .x9 = SG_VM_REGS)
    (hsp_ok : (s.getReg .x2).toNat % 8 = 0 ∧ 0x200000 ≤ (s.getReg .x2).toNat ∧ (s.getReg .x2).toNat + 144 ≤ MEMORY_BYTES)
    (hm_s0  : s.getMem (SG_VM_REGS + 112#64) = BitVec.ofNat 64 r)
    (hm_s4  : s.getMem (SG_VM_REGS + 176#64) = BitVec.ofNat 64 (bgsWord1 pos 0 ow))
    (hm_s6  : s.getMem (SG_VM_REGS + 192#64) = BitVec.ofNat 64 n_chains)
    (hm_s8  : s.getMem (SG_VM_REGS + 208#64) = BitVec.ofNat 64 d)
    (hm_s9  : s.getMem (SG_VM_REGS + 216#64) = BitVec.ofNat 64 (cap r d))
    (hm_s10 : s.getMem (SG_VM_REGS + 224#64) = if act then BitVec.ofNat 64 sib else -1#64)
    (hcur   : ∀ j < n_chains, NodeAt s (BitVec.ofNat 64 (0x5c200 + 32 * j)) (cur.getD j 0))
    (hdig   : s.getMem (BitVec.ofNat 64 (0x1240 + 8 * d)) = BitVec.ofNat 64 e_d)
    (hrowP  : s.getMem (s.getReg .x2 + 112#64) = rowP)
    (hrowB  : (extractByte (s.getMem rowP) 7).zeroExtend 64 = BitVec.ofNat 64 edgeOff) :
    let slot := 0x2000 + 32 * (edgeOff + d)
    let wrRng : List (Nat × Nat) :=
      [(0x1000, 0x1060), (0x5c400, 0x5c600), if act then (slot, slot + 24) else (0x1000, 0x1060)]
    SimRun emuSignImage s (seqM (fun j => ftsChainSaveM pos r ow d j e_d (cur.getD j 0)) n_chains 0)
      (17 + n_chains * (87 + 22 * cap r d)) (fun t as c =>
        t.pc = SG_PC_VM_FETCH ∧
        t.getReg .x8 = s.getReg .x8 ∧
        t.getReg .x9 = SG_VM_REGS ∧
        t.getReg .x18 = s.getReg .x18 + 464#64 ∧
        t.getReg .x20 = s.getReg .x20 ∧
        as.length = n_chains ∧
        (∀ j < n_chains, NodeAt t (BitVec.ofNat 64 (0x5c400 + 32 * j)) (as.getD j 0).1) ∧
        (act → NodeAt t (BitVec.ofNat 64 slot) (as.getD sib 0).2) ∧
        MemEqOutside wrRng s t ∧
        c.steps ≤ 17 + n_chains * (87 + 22 * cap r d) ∧
        c.cycles ≤ 17 + (if act then 44 else 0) + n_chains * (43 + (24 + ORACLE_QUERY_RISCV_CYCLES) * cap r d) ∧
        c.blocks = n_chains * cap r d ∧ c.calls = n_chains * cap r d) := by
  intro slot wrRng
  have stP := symRun_sound bcProS (CodeAt.sub codeAt_NAT_bgs_climb 0 15 (by decide)) s (by simpa using hpc) (by
    simp only [Result.obligs, bcProS.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs1]; decide)
  set s1 := bcProS.res.toState s with hs1_def
  have hs1r : RegsPreserved [.x3, .x5, .x17, .x19, .x21, .x22, .x23, .x24, .x25, .x27] s s1 := SymState.regsPreserved rfl s _
  have hs1m : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have hs1pc : s1.pc = NAT_PC_bgs_climb + BitVec.ofNat 64 (4 * if 0 < n_chains then 15 else 48) := by
    rw [if_pos (by omega)]; simp only [hs1_def, Result.toState_pc, bcProS.res, E.eval]; decide
  have hgp1 : s1.getReg .x3 = packHdr0 0 KIND_BGS_GUARD r 0 d 0 0 := by
    simp only [hs1_def, Result.toState_getReg, bcProS.res, RegFile.get, E.eval, Addr.eval, BinOp.eval, hs1, hm_s0, hm_s8]
    exact bc_hdr_base hr hd
  have hlp := bgsClimb_loop_emu pos r ow d e_d edgeOff n_chains act sib rowP cur
    hr hd hcap he hnot14 hedge hn hn16 hsib hrow8 hrowOut hrowHi n_chains 0 (by omega) s1 hs1pc
    (by rw [hs1r .x2 (by decide)]; exact hsp_ok) hgp1
    (by simp [hs1_def, bcProS.res, RegFile.get, E.eval])
    (by simp only [hs1_def, Result.toState_getReg, bcProS.res, RegFile.get, E.eval])
    (by simp [hs1_def, bcProS.res, RegFile.get, E.eval, Addr.eval, BinOp.eval, hs1, hm_s4])
    (by simp [hs1_def, bcProS.res, RegFile.get, E.eval, Addr.eval, BinOp.eval, hs1, hm_s6])
    (by simp [hs1_def, bcProS.res, RegFile.get, E.eval, Addr.eval, BinOp.eval, hs1, hm_s8])
    (by simp [hs1_def, bcProS.res, RegFile.get, E.eval, Addr.eval, BinOp.eval, hs1, hm_s9])
    (by simp [hs1_def, bcProS.res, RegFile.get, E.eval, Addr.eval, BinOp.eval, hs1, hm_s10])
    (by simp [hs1_def, bcProS.res, RegFile.get, E.eval])
    (fun j _ hj => by have h0 := hcur j hj; exact ⟨(hs1m _).trans h0.1, (hs1m _).trans h0.2.1, (hs1m _).trans h0.2.2⟩)
    ((hs1m _).trans hdig)
    (by rw [hs1r .x2 (by decide)]; exact (hs1m _).trans hrowP)
    (by rw [hs1m]; exact hrowB)
  have hfull := (SimRun.steps_then stP hlp).then_steps_var (M := 2) (Q := fun t as c =>
    t.pc = SG_PC_VM_FETCH ∧
    t.getReg .x8 = s.getReg .x8 ∧
    t.getReg .x9 = SG_VM_REGS ∧
    t.getReg .x18 = s.getReg .x18 + 464#64 ∧
    t.getReg .x20 = s.getReg .x20 ∧
    as.length = n_chains ∧
    (∀ j < n_chains, NodeAt t (BitVec.ofNat 64 (0x5c400 + 32 * j)) (as.getD j 0).1) ∧
    (act → NodeAt t (BitVec.ofNat 64 slot) (as.getD sib 0).2) ∧
    MemEqOutside wrRng s t ∧
    c.steps ≤ 17 + n_chains * (87 + 22 * cap r d) ∧
    c.cycles ≤ 17 + (if act then 44 else 0) + n_chains * (43 + (24 + ORACLE_QUERY_RISCV_CYCLES) * cap r d) ∧
    c.blocks = n_chains * cap r d ∧ c.calls = n_chains * cap r d) (by
      rintro u as c ⟨c1, ⟨upc, hlen, uk, uarr, usl, um, hcs, hcc, hcb, hca⟩, _, rfl⟩ _
      have stE := symRun_sound bcExitS (CodeAt.sub codeAt_NAT_bgs_climb 48 2 (by decide)) u upc (by simp [Result.obligs, bcExitS.res, Oblig.all])
      set t := bcExitS.res.toState u with ht
      have htr : RegsPreserved [.x18] u t := SymState.regsPreserved rfl u _
      have htm : ∀ a, t.getMem a = u.getMem a := SymState.memEq_of_nil rfl u _
      refine ⟨2, 2, t, le_rfl, stE,
        by simp only [ht, Result.toState_pc, bcExitS.res, E.eval]; decide,
        (htr .x8 (by decide)).trans ((uk .x8 (by decide)).trans (hs1r .x8 (by decide))),
        (htr .x9 (by decide)).trans ((uk .x9 (by decide)).trans ((hs1r .x9 (by decide)).trans hs1)),
        by simp only [ht, Result.toState_getReg, bcExitS.res, RegFile.get, E.eval, BinOp.eval,
             uk .x18 (by decide), hs1r .x18 (by decide)],
        (htr .x20 (by decide)).trans ((uk .x20 (by decide)).trans (hs1r .x20 (by decide))),
        hlen,
        fun j hj => by have h0 := uarr j hj; simpa [Nat.zero_add] using
          (show NodeAt t _ _ from ⟨(htm _).trans h0.1, (htm _).trans h0.2.1, (htm _).trans h0.2.2⟩),
        fun hact => by have h0 := usl hact (Nat.zero_le _); simpa [Nat.sub_zero] using
          (show NodeAt t _ _ from ⟨(htm _).trans h0.1, (htm _).trans h0.2.1, (htm _).trans h0.2.2⟩),
        fun a ha => by
          rw [htm]
          have ha' : ∀ rng ∈ [(0x1000, 0x1060), (0x5c400 + 32 * 0, 0x5c600),
              if act ∧ 0 ≤ sib then (slot, slot + 24) else (0x1000, 0x1060)], a.toNat < rng.1 ∨ rng.2 ≤ a.toNat := by
            intro rng hrng; apply ha
            simpa [wrRng] using hrng
          exact (um a ha').trans (hs1m a),
        by simp only [ExecCost.add, bcProS.res]; omega,
        by simp only [ExecCost.add, bcProS.res, Nat.zero_le, and_true] at hcc ⊢; omega,
        by simp [ExecCost.add, hcb],
        by simp [ExecCost.add, hca]⟩)
  exact hfull.conseq (by simp only [bcProS.res]; omega) fun _ _ _ h _ => h

end BgsClimbNat

end ShrincsGolfCandidate.S2769.Machine.SgNat
