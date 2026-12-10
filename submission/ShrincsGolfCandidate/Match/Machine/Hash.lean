import ShrincsGolfCandidate.Match.Machine.Defs

/-! # Hash routines of `core.s` with radices 138 and 150: `hout_nodem`, `run_chain`. From `LeafHashSpecs.lean` of 2,790 -/

namespace ShrincsGolfCandidate.S2769.Machine

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

theorem chainNodeOf_parts (ans : BitVec 256) :
    let q : Word := rv64_remu (ans.extractLsb' 128 64) 136#64
    nodeLo0 (chainNodeOf ans) = ans.extractLsb' 0 64 ∧
    nodeLo1 (chainNodeOf ans) = (((ans.extractLsb' 64 64) <<< 7) >>> 7) ||| (q <<< 57) ∧
    BitVec.ofNat 64 (nodeHiBit (chainNodeOf ans)) = q >>> 7 :=
  node_c1_parts ans HI_A (by decide) (by decide)

theorem step1NodeOf_parts (ans : BitVec 256) :
    let q : Word := rv64_remu (ans.extractLsb' 128 64) 146#64
    nodeLo0 (step1NodeOf ans) = ans.extractLsb' 0 64 ∧
    nodeLo1 (step1NodeOf ans) = (((ans.extractLsb' 64 64) <<< 7) >>> 7) ||| (q <<< 57) ∧
    BitVec.ofNat 64 (nodeHiBit (step1NodeOf ans)) = q >>> 7 :=
  node_c1_parts ans HI_1 (by decide) (by decide)

theorem merkleNodeOf_toNat (ans : BitVec 256) :
    (merkleNodeOf ans).toNat = (ans.extractLsb' 0 120).toNat + ((ans.extractLsb' 128 64).toNat % HI_A) * 2 ^ 120 := by
  unfold merkleNodeOf
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  have h1 := (ans.extractLsb' 0 120).isLt
  have h2 : (ans.extractLsb' 128 64).toNat % HI_A < HI_A := Nat.mod_lt _ (by decide)
  have e : HI_A = 136 := rfl
  omega
theorem inMerkle_merkleNodeOf (ans : BitVec 256) : InMerkle (merkleNodeOf ans) := by
  unfold InMerkle; rw [merkleNodeOf_toNat]
  have h1 := (ans.extractLsb' 0 120).isLt
  have h2 : (ans.extractLsb' 128 64).toNat % HI_A < HI_A := Nat.mod_lt _ (by decide)
  have e : HI_A = 136 := rfl
  have e' : MERKLE_RADIX = 136 * 2 ^ 120 := rfl
  omega
theorem merkle_hiBit_zero {x : Node} (hx : InMerkle x) : nodeHiBit x = 0 := by
  unfold nodeHiBit
  have hbit : x.getLsbD 128 = false := by
    rw [← BitVec.testBit_toNat]
    exact Nat.testBit_lt_two_pow (lt_trans hx (by decide))
  rw [hbit]; rfl

theorem merkleNodeOf_parts (ans : BitVec 256) :
    let q : Word := rv64_remu (ans.extractLsb' 128 64) 136#64
    nodeLo0 (merkleNodeOf ans) = ans.extractLsb' 0 64 ∧
    nodeLo1 (merkleNodeOf ans) = (((ans.extractLsb' 64 64) <<< 8) >>> 8) ||| (q <<< 56) ∧
    BitVec.ofNat 64 (nodeHiBit (merkleNodeOf ans)) = 0#64 := by
  intro q
  have hq : q.toNat = (ans.extractLsb' 128 64).toNat % HI_A := rv64_remu_toNat (ans.extractLsb' 128 64) 136#64 (by decide)
  have hq_lt : q.toNat < 256 := by
    have h1 := Nat.mod_lt (ans.extractLsb' 128 64).toNat (show 0 < HI_A by decide)
    have h2 : HI_A = 136 := rfl
    omega
  have hnd_toNat : (merkleNodeOf ans).toNat = (ans.extractLsb' 0 120).toNat + q.toNat * 2 ^ 120 := by
    rw [merkleNodeOf_toNat, hq]
  have h120 : (ans.extractLsb' 0 120).toNat =
      (ans.extractLsb' 0 64).toNat + ((ans.extractLsb' 64 64).toNat % 2 ^ 56) * 2 ^ 64 := by
    simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_zero, Nat.shiftRight_eq_div_pow,
      pow_zero, Nat.div_one]
    have h2 : (ans.toNat / 2 ^ 64 % 2 ^ 64) % 2 ^ 56 = (ans.toNat / 2 ^ 64) % 2 ^ 56 :=
      Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega))
    rw [h2]; omega
  have h120_mul : (2 : Nat) ^ 120 = 2 ^ 56 * 2 ^ 64 := by rw [← pow_add]
  have h64_mul : (2 : Nat) ^ 64 = 256 * 2 ^ 56 := by rw [show (256 : Nat) = 2 ^ 8 by rfl, ← pow_add]
  refine ⟨?_, ?_, ?_⟩
  · apply BitVec.eq_of_toNat_eq
    rw [nodeLo0, BitVec.extractLsb'_toNat, Nat.shiftRight_zero, hnd_toNat, h120]
    have hmul : ((ans.extractLsb' 64 64).toNat % 2 ^ 56) * 2 ^ 64 + q.toNat * 2 ^ 120 =
        ((ans.extractLsb' 64 64).toNat % 2 ^ 56 + q.toNat * 2 ^ 56) * 2 ^ 64 := by
      rw [h120_mul]; ring
    rw [Nat.add_assoc, hmul, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (ans.extractLsb' 0 64).isLt]
  · apply BitVec.eq_of_toNat_eq
    rw [nodeLo1, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, hnd_toNat, h120]
    have hmul : ((ans.extractLsb' 64 64).toNat % 2 ^ 56) * 2 ^ 64 + q.toNat * 2 ^ 120 =
        ((ans.extractLsb' 64 64).toNat % 2 ^ 56 + q.toNat * 2 ^ 56) * 2 ^ 64 := by
      rw [h120_mul]; ring
    rw [Nat.add_assoc, hmul, Nat.add_mul_div_right _ _ (by positivity),
      Nat.div_eq_of_lt (ans.extractLsb' 0 64).isLt, Nat.zero_add]
    rw [BitVec.toNat_or, bv_shl_shr_toNat _ 8 (by decide), BitVec.toNat_shiftLeft,
      Nat.shiftLeft_eq]
    have hq_mul_lt : q.toNat * 2 ^ 56 < 2 ^ 64 := by
      have : (q.toNat + 1) * 2 ^ 56 ≤ 256 * 2 ^ 56 := Nat.mul_le_mul_right _ hq_lt
      linarith [show (0 : Nat) < 2 ^ 56 by positivity]
    have hlor : ((ans.extractLsb' 64 64).toNat % 2 ^ 56) ||| (q.toNat * 2 ^ 56) =
        (ans.extractLsb' 64 64).toNat % 2 ^ 56 + q.toNat * 2 ^ 56 := by
      simpa only [Nat.shiftLeft_eq] using
        nat_lor_eq_add_of_shift (b := q.toNat) (Nat.mod_lt (ans.extractLsb' 64 64).toNat (by positivity : 0 < 2 ^ 56))
    rw [show (64 - 8 : Nat) = 56 by rfl, Nat.mod_eq_of_lt hq_mul_lt, hlor, Nat.mod_eq_of_lt]
    have hlt1 : (ans.extractLsb' 64 64).toNat % 2 ^ 56 < 2 ^ 56 := Nat.mod_lt _ (by positivity)
    have hlt2 : (q.toNat + 1) * 2 ^ 56 ≤ 256 * 2 ^ 56 := Nat.mul_le_mul_right _ hq_lt
    linarith
  · rw [merkle_hiBit_zero (inMerkle_merkleNodeOf ans)]

theorem houtNodeChain_spec {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_hout_node_c1) (s : MachineState) (hpc : s.pc = base)
    (ans : BitVec 256) (ha3 : s.getReg .x13 = 136#64)
    (hm0 : s.getMem ADDR_HOUT = ans.extractLsb' 0 64)
    (hm8 : s.getMem (ADDR_HOUT + 8#64) = ans.extractLsb' 64 64)
    (hm16 : s.getMem (ADDR_HOUT + 16#64) = ans.extractLsb' 128 64) :
    ∃ t : MachineState,
      Steps image s 12 15 t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10 = nodeLo0 (chainNodeOf ans) ∧
      t.getReg .x11 = nodeLo1 (chainNodeOf ans) ∧
      t.getReg .x12 = BitVec.ofNat 64 (nodeHiBit (chainNodeOf ans)) ∧
      RegsPreserved houtNodeC1Clob s t ∧
      (∀ a, t.getMem a = s.getMem a) :=
  houtNodeC1_spec hcode s hpc ans HI_A (by decide) (by decide) ha3 hm0 hm8 hm16

/-! ### 2. `hout_nodem` (13 insns: 12 body + 1 `ret`) -/

private def hnmBlk : List (BitVec 32) := CODE_hout_nodem.take 11
shrincs_block hnmSym := symRun {} hnmBlk 0x1000#64 20
private theorem hnmIndep : allPcIndep hnmBlk = true := rfl
private theorem hnmPres : regFilePreserved houtNodeC1Clob hnmSym.res.st.regs = true := rfl
private theorem hnmMemNil : hnmSym.res.st.mem = [] := rfl

theorem houtNodeM_spec {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_hout_nodem) (s : MachineState) (hpc : s.pc = base)
    (ans : BitVec 256)
    (hm0 : s.getMem ADDR_HOUT = ans.extractLsb' 0 64)
    (hm8 : s.getMem (ADDR_HOUT + 8#64) = ans.extractLsb' 64 64)
    (hm16 : s.getMem (ADDR_HOUT + 16#64) = ans.extractLsb' 128 64) :
    ∃ t : MachineState,
      Steps image s 12 15 t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10 = nodeLo0 (merkleNodeOf ans) ∧
      t.getReg .x11 = nodeLo1 (merkleNodeOf ans) ∧
      t.getReg .x12 = BitVec.ofNat 64 (nodeHiBit (merkleNodeOf ans)) ∧
      RegsPreserved houtNodeC1Clob s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have hsub : CodeAt image base hnmBlk := by
    simpa [hnmBlk] using CodeAt.sub hcode 0 11 (by decide)
  have hobl : hnmSym.res.obligs s := by simp [Result.obligs, hnmSym.res, Oblig.all]
  have hst := symRun_reloc hnmSym hnmIndep hsub s hpc hobl
  set u := hnmSym.res.st.toState s (hnmSym.res.pc.eval s + (base - 0x1000#64)) with hu
  have hupc : u.pc = base + BitVec.ofNat 64 (4 * 11) := by
    simp only [hu, SymState.toState_pc, hnmSym.res, E.eval]; exact bv_reloc_eq base _ _ rfl
  have hret := Steps.of_ret hcode 11 rfl u hupc
  have hregs : RegsPreserved houtNodeC1Clob s u := SymState.regsPreserved hnmPres s _
  obtain ⟨hp0, hp1, hp2⟩ := merkleNodeOf_parts ans
  refine ⟨_, Steps.of_eq (hst.trans hret) rfl rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change u.getReg .x1 &&& ~~~1#64 = _; rw [hregs .x1 (by decide)]
  · simp [hu, hnmSym.res, RegFile.get, E.eval, ADDR_HOUT, hm0, hp0]
  · simp only [MachineState.getReg_setPC, hu, SymState.toState_getReg, hnmSym.res, RegFile.get,
      E.eval, BinOp.eval]
    change (((s.getMem (ADDR_HOUT + 8#64) <<< 8) >>> 8) |||
      ((rv64_remu (s.getMem (ADDR_HOUT + 16#64)) 136#64) <<< 56)) = _
    rw [hm8, hm16]; exact hp1.symm
  · simp [hu, hnmSym.res, RegFile.get, E.eval, hp2]
  · intro r hr; rw [MachineState.getReg_setPC]; exact hregs r hr
  · intro a; rw [MachineState.getMem_setPC]; exact SymState.memEq_of_nil hnmMemNil s _ a


/-! ### `hash_merge_m` with a nonce in the step field -/

theorem packHdr0_or_pair_hiN (kind layer idx1 idx2 step : Nat) (l r : Node) :
    packHdr0 0 kind layer idx1 idx2 step 0 |||
      (((BitVec.ofNat 64 (nodeHiBit r) <<< 1) ||| BitVec.ofNat 64 (nodeHiBit l)) <<< 40) =
      packHdr0 0 kind layer idx1 idx2 step (hiMaskOf [l, r]) := by
  have hl := nodeHiBit_lt2 l
  have hr := nodeHiBit_lt2 r
  have hor : (BitVec.ofNat 64 (nodeHiBit r) <<< 1) ||| BitVec.ofNat 64 (nodeHiBit l) =
      BitVec.ofNat 64 (hiMaskOf [l, r]) := by
    rw [BitVec.or_comm, bv_or_shift_eq_add hl (by decide) (by omega), hiMaskOf_pair]
    congr 1; ring
  rw [hor]
  exact packHdr0_or_hiMask kind layer idx1 idx2 step (hiMaskOf [l, r]) (by rw [hiMaskOf_pair]; omega)

private def hmmBlk : List (BitVec 32) := CODE_hash_merge_m.take 17
shrincs_block hmmSym := symRun {} hmmBlk 0x1000#64 24
private theorem hmmIndep : allPcIndep hmmBlk = true := rfl
private theorem hmmPres : regFilePreserved hashMergeMClob hmmSym.res.st.regs = true := rfl


/-- `hashMergeM_spec` with any step field. -/
theorem hashMergeN_spec {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_hash_merge_m) (s : MachineState) (hpc : s.pc = base)
    (kind layer word1 idx1 idx2 step : Nat) (l r : Node)
    (ha0 : s.getReg .x10 = packHdr0 0 kind layer idx1 idx2 step 0)
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 word1)
    (ha2 : s.getReg .x12 = nodeLo0 l)
    (ha3 : s.getReg .x13 = nodeLo1 l)
    (ha4 : s.getReg .x14 = BitVec.ofNat 64 (nodeHiBit l))
    (ha5 : s.getReg .x15 = nodeLo0 r)
    (ha6 : s.getReg .x16 = nodeLo1 r)
    (ha7 : s.getReg .x17 = BitVec.ofNat 64 (nodeHiBit r)) :
    let q := wireCircuit 1 le_rfl kind layer word1 idx1 idx2 step [l, r]
    SimRun image s (hQuery q) 20
      (fun t ans c =>
        t.pc = s.getReg .x1 &&& ~~~1#64 ∧
        t.getMem ADDR_HOUT = ans.extractLsb' 0 64 ∧
        t.getMem (ADDR_HOUT + 8#64) = ans.extractLsb' 64 64 ∧
        t.getMem (ADDR_HOUT + 16#64) = ans.extractLsb' 128 64 ∧
        t.getMem (ADDR_HOUT + 24#64) = ans.extractLsb' 192 64 ∧
        RegsPreserved hashMergeMClob s t ∧
        MemEqOutside hashBufRange s t ∧
        c = ⟨19, 18 + ORACLE_QUERY_RISCV_CYCLES, 1, 1⟩) := by
  intro q
  have hsub : CodeAt image base hmmBlk := by
    simpa [hmmBlk] using CodeAt.sub hcode 0 17 (by decide)
  have hobl : hmmSym.res.obligs s := by simp [Result.obligs, hmmSym.res, Oblig.all]
  have hst1 := symRun_reloc hmmSym hmmIndep hsub s hpc hobl
  set u := hmmSym.res.st.toState s (hmmSym.res.pc.eval s + (base - 0x1000#64)) with hu
  have hupc : u.pc = base + BitVec.ofNat 64 (4 * 17) := by
    simp only [hu, SymState.toState_pc, hmmSym.res, E.eval]; exact bv_reloc_eq base _ _ rfl
  have hregs1 : RegsPreserved hashMergeMClob s u := SymState.regsPreserved hmmPres s _
  have hmem1 : MemEqOutside hashBufRange s u := by
    apply SymState.memEqOutside s _
    intro kv hkv a ha
    have h0 := ha (0x1000, 0x1060) (by simp [hashBufRange])
    simp only [hmmSym.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (intro heq; have := congrArg BitVec.toNat heq; simp [Addr.eval] at this; omega)
  have hf_ec : fetch image u = some (.base .ECALL) := by
    rw [CodeAt.fetch_at hcode 17 0x00000073#32 rfl u hupc, decode_ecall]
  have hu5 : u.getReg .x5 = 0#64 := by simp [hu, hmmSym.res, RegFile.get, E.eval]
  have hu10 : u.getReg .x10 = ADDR_HBUF := by simp [hu, hmmSym.res, RegFile.get, E.eval, ADDR_HBUF]
  have hu11 : u.getReg .x11 = 64#64 := by simp [hu, hmmSym.res, RegFile.get, E.eval]
  have hu12 : u.getReg .x12 = ADDR_HOUT := by simp [hu, hmmSym.res, RegFile.get, E.eval, ADDR_HOUT]
  have hv : hashArgumentsValid u = true :=
    hashArgumentsValid_of u ADDR_HBUF ADDR_HOUT 1 hu10 hu11 hu12 le_rfl (by decide) (by decide) (by decide) (by decide)
  have hq : hashInput u = q := by
    unfold q wireCircuit
    apply hashInput_eq_mkQuery u ADDR_HBUF 1 le_rfl _ hu10 hu11 (by decide) (by decide)
    intro j hj
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [show BitVec.ofNat 64 (8 * 0) = 0#64 from rfl, BitVec.add_zero, ↓reduceIte,
        hu, SymState.toState_getMem, hmmSym.res, memEval, Addr.eval, E.eval, BinOp.eval,
        ADDR_HBUF, ha0, ha4, ha7]
      exact packHdr0_or_pair_hiN kind layer idx1 idx2 step l r
    · simp [hu, SymState.toState_getMem, hmmSym.res, memEval, Addr.eval, E.eval, ADDR_HBUF, ha1]
    · simp [hu, SymState.toState_getMem, hmmSym.res, memEval, Addr.eval, E.eval, ADDR_HBUF, ha2, nodesPayloadWord]
    · simp [hu, SymState.toState_getMem, hmmSym.res, memEval, Addr.eval, E.eval, ADDR_HBUF, ha3, nodesPayloadWord]
    · simp [hu, SymState.toState_getMem, hmmSym.res, memEval, Addr.eval, E.eval, ADDR_HBUF, ha5, nodesPayloadWord]
    · simp [hu, SymState.toState_getMem, hmmSym.res, memEval, Addr.eval, E.eval, ADDR_HBUF, ha6, nodesPayloadWord]
    · simp [hu, SymState.toState_getMem, hmmSym.res, memEval, Addr.eval, E.eval, ADDR_HBUF, nodesPayloadWord]
    · simp [hu, SymState.toState_getMem, hmmSym.res, memEval, Addr.eval, E.eval, ADDR_HBUF, nodesPayloadWord]
  have hhash := SimRun.of_hash hf_ec hu5 hv hq
  have hcomb := (SimRun.steps_then hst1 hhash).then_steps
    (f := fun t => t.setPC (t.getReg .x1 &&& ~~~1#64)) (k := 1) (cyc := 1) (fun t ans c hP _ => by
      obtain ⟨c', ⟨rfl, _⟩, _, _⟩ := hP
      have hpc2 : (writeHash u ans).pc = base + BitVec.ofNat 64 (4 * 18) := by
        rw [writeHash_pc, hupc, BitVec.add_assoc]; rfl
      exact Steps.of_ret hcode 18 rfl (writeHash u ans) hpc2)
  refine hcomb.conseq (by decide) ?_
  rintro t ans c ⟨v, c1, ⟨c2, ⟨rfl, rfl⟩, _, rfl⟩, _, rfl, rfl⟩ _
  have hw := writeHash_getMem_words u ans
  rw [hu12] at hw
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change (writeHash u ans).getReg .x1 &&& ~~~1#64 = _
    rw [writeHash_getReg, hregs1 .x1 (by decide)]
  · rw [MachineState.getMem_setPC]; exact hw.1
  · rw [MachineState.getMem_setPC]; exact hw.2.1
  · rw [MachineState.getMem_setPC]; exact hw.2.2.1
  · rw [MachineState.getMem_setPC]; exact hw.2.2.2
  · intro reg hreg; rw [MachineState.getReg_setPC, writeHash_getReg]; exact hregs1 reg hreg
  · intro a ha
    have h0 := ha (0x1000, 0x1060) (by simp [hashBufRange])
    rw [MachineState.getMem_setPC, writeHash_getMem_ne u ans a]
    · exact hmem1 a ha
    all_goals (rw [hu12]; intro heq; have := congrArg BitVec.toNat heq; simp [ADDR_HOUT] at this; omega)
  · simp [ExecCost.add, q, wireCircuit, mkQuery_blocks]; decide

/-- `hashMergeM_spec_buf` of the 2,795 tree on the list of this tree: `hash_merge_m`, also giving the registers and the header words that the second call (`repNodeM_spec`) starts from. -/
theorem hashMergeMbuf_spec {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_hash_merge_m) (s : MachineState) (hpc : s.pc = base)
    (kind layer word1 idx1 idx2 : Nat) (l r : Node)
    (ha0 : s.getReg .x10 = packHdr0 0 kind layer idx1 idx2 0 0)
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 word1)
    (ha2 : s.getReg .x12 = nodeLo0 l)
    (ha3 : s.getReg .x13 = nodeLo1 l)
    (ha4 : s.getReg .x14 = BitVec.ofNat 64 (nodeHiBit l))
    (ha5 : s.getReg .x15 = nodeLo0 r)
    (ha6 : s.getReg .x16 = nodeLo1 r)
    (ha7 : s.getReg .x17 = BitVec.ofNat 64 (nodeHiBit r)) :
    let q := wireCircuit 1 le_rfl kind layer word1 idx1 idx2 0 [l, r]
    SimRun image s (hQuery q) 20
      (fun t ans c =>
        t.pc = s.getReg .x1 &&& ~~~1#64 ∧
        t.getMem ADDR_HOUT = ans.extractLsb' 0 64 ∧
        t.getMem (ADDR_HOUT + 8#64) = ans.extractLsb' 64 64 ∧
        t.getMem (ADDR_HOUT + 16#64) = ans.extractLsb' 128 64 ∧
        t.getMem (ADDR_HOUT + 24#64) = ans.extractLsb' 192 64 ∧
        RegsPreserved hashMergeMClob s t ∧
        MemEqOutside hashBufRange s t ∧
        t.getReg .x10 = ADDR_HBUF ∧ t.getReg .x12 = ADDR_HOUT ∧
        t.getMem ADDR_HBUF = packHdr0 0 kind layer idx1 idx2 0 (hiMaskOf [l, r]) ∧
        t.getMem (ADDR_HBUF + 8#64) = BitVec.ofNat 64 word1 ∧
        c = ⟨19, 18 + ORACLE_QUERY_RISCV_CYCLES, 1, 1⟩) := by
  intro q
  have hsub : CodeAt image base hmmBlk := by
    simpa [hmmBlk] using CodeAt.sub hcode 0 17 (by decide)
  have hobl : hmmSym.res.obligs s := by simp [Result.obligs, hmmSym.res, Oblig.all]
  have hst1 := symRun_reloc hmmSym hmmIndep hsub s hpc hobl
  set u := hmmSym.res.st.toState s (hmmSym.res.pc.eval s + (base - 0x1000#64)) with hu
  have hupc : u.pc = base + BitVec.ofNat 64 (4 * 17) := by
    simp only [hu, SymState.toState_pc, hmmSym.res, E.eval]; exact bv_reloc_eq base _ _ rfl
  have hregs1 : RegsPreserved hashMergeMClob s u := SymState.regsPreserved hmmPres s _
  have hmem1 : MemEqOutside hashBufRange s u := by
    apply SymState.memEqOutside s _
    intro kv hkv a ha
    have h0 := ha (0x1000, 0x1060) (by simp [hashBufRange])
    simp only [hmmSym.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (intro heq; have := congrArg BitVec.toNat heq; simp [Addr.eval] at this; omega)
  have hf_ec : fetch image u = some (.base .ECALL) := by
    rw [CodeAt.fetch_at hcode 17 0x00000073#32 rfl u hupc, decode_ecall]
  have hu5 : u.getReg .x5 = 0#64 := by simp [hu, hmmSym.res, RegFile.get, E.eval]
  have hu10 : u.getReg .x10 = ADDR_HBUF := by simp [hu, hmmSym.res, RegFile.get, E.eval, ADDR_HBUF]
  have hu11 : u.getReg .x11 = 64#64 := by simp [hu, hmmSym.res, RegFile.get, E.eval]
  have hu12 : u.getReg .x12 = ADDR_HOUT := by simp [hu, hmmSym.res, RegFile.get, E.eval, ADDR_HOUT]
  have hv : hashArgumentsValid u = true :=
    hashArgumentsValid_of u ADDR_HBUF ADDR_HOUT 1 hu10 hu11 hu12 le_rfl (by decide) (by decide) (by decide) (by decide)
  have hq : hashInput u = q := by
    unfold q wireCircuit
    apply hashInput_eq_mkQuery u ADDR_HBUF 1 le_rfl _ hu10 hu11 (by decide) (by decide)
    intro j hj
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [show BitVec.ofNat 64 (8 * 0) = 0#64 from rfl, BitVec.add_zero, ↓reduceIte,
        hu, SymState.toState_getMem, hmmSym.res, memEval, Addr.eval, E.eval, BinOp.eval,
        ADDR_HBUF, ha0, ha4, ha7]
      exact packHdr0_or_pair_hi kind layer idx1 idx2 l r
    · simp [hu, SymState.toState_getMem, hmmSym.res, memEval, Addr.eval, E.eval, ADDR_HBUF, ha1]
    · simp [hu, SymState.toState_getMem, hmmSym.res, memEval, Addr.eval, E.eval, ADDR_HBUF, ha2, nodesPayloadWord]
    · simp [hu, SymState.toState_getMem, hmmSym.res, memEval, Addr.eval, E.eval, ADDR_HBUF, ha3, nodesPayloadWord]
    · simp [hu, SymState.toState_getMem, hmmSym.res, memEval, Addr.eval, E.eval, ADDR_HBUF, ha5, nodesPayloadWord]
    · simp [hu, SymState.toState_getMem, hmmSym.res, memEval, Addr.eval, E.eval, ADDR_HBUF, ha6, nodesPayloadWord]
    · simp [hu, SymState.toState_getMem, hmmSym.res, memEval, Addr.eval, E.eval, ADDR_HBUF, nodesPayloadWord]
    · simp [hu, SymState.toState_getMem, hmmSym.res, memEval, Addr.eval, E.eval, ADDR_HBUF, nodesPayloadWord]
  have hu0 : u.getMem ADDR_HBUF = packHdr0 0 kind layer idx1 idx2 0 (hiMaskOf [l, r]) := by
    simp only [hu, SymState.toState_getMem, hmmSym.res, memEval, Addr.eval, E.eval, BinOp.eval,
      ADDR_HBUF, ha0, ha4, ha7]
    exact packHdr0_or_pair_hi kind layer idx1 idx2 l r
  have hu8 : u.getMem (ADDR_HBUF + 8#64) = BitVec.ofNat 64 word1 := by
    simp [hu, SymState.toState_getMem, hmmSym.res, memEval, Addr.eval, E.eval, ADDR_HBUF, ha1]
  have hhash := SimRun.of_hash hf_ec hu5 hv hq
  have hcomb := (SimRun.steps_then hst1 hhash).then_steps
    (f := fun t => t.setPC (t.getReg .x1 &&& ~~~1#64)) (k := 1) (cyc := 1) (fun t ans c hP _ => by
      obtain ⟨c', ⟨rfl, _⟩, _, _⟩ := hP
      have hpc2 : (writeHash u ans).pc = base + BitVec.ofNat 64 (4 * 18) := by
        rw [writeHash_pc, hupc, BitVec.add_assoc]; rfl
      exact Steps.of_ret hcode 18 rfl (writeHash u ans) hpc2)
  refine hcomb.conseq (by decide) ?_
  rintro t ans c ⟨v, c1, ⟨c2, ⟨rfl, rfl⟩, _, rfl⟩, _, rfl, rfl⟩ _
  have hw := writeHash_getMem_words u ans
  rw [hu12] at hw
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change (writeHash u ans).getReg .x1 &&& ~~~1#64 = _
    rw [writeHash_getReg, hregs1 .x1 (by decide)]
  · rw [MachineState.getMem_setPC]; exact hw.1
  · rw [MachineState.getMem_setPC]; exact hw.2.1
  · rw [MachineState.getMem_setPC]; exact hw.2.2.1
  · rw [MachineState.getMem_setPC]; exact hw.2.2.2
  · intro reg hreg; rw [MachineState.getReg_setPC, writeHash_getReg]; exact hregs1 reg hreg
  · intro a ha
    have h0 := ha (0x1000, 0x1060) (by simp [hashBufRange])
    rw [MachineState.getMem_setPC, writeHash_getMem_ne u ans a]
    · exact hmem1 a ha
    all_goals (rw [hu12]; intro heq; have := congrArg BitVec.toNat heq; simp [ADDR_HOUT] at this; omega)
  · rw [MachineState.getReg_setPC, writeHash_getReg]; exact hu10
  · rw [MachineState.getReg_setPC, writeHash_getReg]; exact hu12
  · rw [MachineState.getMem_setPC, writeHash_getMem_ne u ans _ (by rw [hu12]; decide) (by rw [hu12]; decide)
      (by rw [hu12]; decide) (by rw [hu12]; decide)]
    exact hu0
  · rw [MachineState.getMem_setPC, writeHash_getMem_ne u ans _ (by rw [hu12]; decide) (by rw [hu12]; decide)
      (by rw [hu12]; decide) (by rw [hu12]; decide)]
    exact hu8
  · simp [ExecCost.add, q, wireCircuit, mkQuery_blocks]; decide

/-! ### `run_chain` -/

/-- Generic chain runner matching both `Scheme.htChainM` and `Scheme.ftsChainM`. -/
def chainIdeal (kind layer idx1 idx2 word1 : Nat) (useStep1 : Bool) :
    Nat → Nat → Node → OracleComp HashSpec Node
  | _, 0, nd => pure nd
  | start, steps + 1, nd => do
      let ans ← hQuery (wireCircuit 1 le_rfl kind layer word1 idx1 idx2 start [nd])
      let nd' := if useStep1 = true ∧ start = 0 then step1NodeOf ans else chainNodeOf ans
      chainIdeal kind layer idx1 idx2 word1 useStep1 (start + 1) steps nd'

theorem chainIdeal_eq_htChainM (layer tree leaf ch : Nat) :
    ∀ steps start nd, chainIdeal KIND_F_HT layer leaf ch tree false start steps nd = htChainM layer tree leaf ch start steps nd := by
  intro steps
  induction steps with
  | zero => intro start nd; rfl
  | succ k ih =>
    intro start nd
    simp only [chainIdeal, htChainM, wireF]
    congr 1; funext ans
    simp [ih]

theorem chainIdeal_eq_ftsChainM (pos r ow d idx : Nat) :
    ∀ steps start nd, chainIdeal KIND_BGS_GUARD r idx d (bgsWord1 pos 0 ow) (decide (r = 14 ∧ d = 2)) start steps nd =
      ftsChainM pos r ow d idx start steps nd := by
  intro steps
  induction steps with
  | zero => intro start nd; rfl
  | succ k ih =>
    intro start nd
    simp only [chainIdeal, ftsChainM, wireBgsGuard, ftsRed]
    congr 1; funext ans
    rw [ih]; congr 1
    simp [and_assoc]

private def rcBlk0        : List (BitVec 32) := CODE_run_chain.take 1
private def rcBlkSetup    : List (BitVec 32) := (CODE_run_chain.drop 1).take 14
private def rcBlkChk7     : List (BitVec 32) := (CODE_run_chain.drop 15).take 1
private def rcBlkSet241   : List (BitVec 32) := (CODE_run_chain.drop 16).take 1
private def rcBlkInitW0   : List (BitVec 32) := (CODE_run_chain.drop 17).take 3
private def rcBlkPre      : List (BitVec 32) := (CODE_run_chain.drop 20).take 2
private def rcBlkLoopEnd  : List (BitVec 32) := (CODE_run_chain.drop 23).take 3
private def rcBlkFin      : List (BitVec 32) := (CODE_run_chain.drop 26).take 3
def rcBlkStepPre          : List (BitVec 32) := (CODE_run_chain.drop 30).take 3
def rcBlkStepPost         : List (BitVec 32) := (CODE_run_chain.drop 34).take 10

shrincs_block rcSym0        := symRun {} rcBlk0        0x1000#64 4
shrincs_block rcSymSetup    := symRun {} rcBlkSetup    0x1000#64 20
shrincs_block rcSymChk7     := symRun {} rcBlkChk7     0x1000#64 4
shrincs_block rcSymSet241   := symRun {} rcBlkSet241   0x1000#64 4
shrincs_block rcSymInitW0   := symRun {} rcBlkInitW0   0x1000#64 8
shrincs_block rcSymPre      := symRun {} rcBlkPre      0x1000#64 4
shrincs_block rcSymLoopEnd  := symRun {} rcBlkLoopEnd  0x1000#64 6
shrincs_block rcSymFin      := symRun {} rcBlkFin      0x1000#64 8
shrincs_block rcSymStepPre  := symRun {} rcBlkStepPre  0x1000#64 6
shrincs_block rcSymStepPost := symRun {} rcBlkStepPost 0x1000#64 16

private theorem rcIndep0        : allPcIndep rcBlk0        = true := rfl
private theorem rcIndepSetup    : allPcIndep rcBlkSetup    = true := rfl
private theorem rcIndepChk7     : allPcIndep rcBlkChk7     = true := rfl
private theorem rcIndepSet241   : allPcIndep rcBlkSet241   = true := rfl
private theorem rcIndepInitW0   : allPcIndep rcBlkInitW0   = true := rfl
private theorem rcIndepPre      : allPcIndep rcBlkPre      = true := rfl
private theorem rcIndepLoopEnd  : allPcIndep rcBlkLoopEnd  = true := rfl
private theorem rcIndepFin      : allPcIndep rcBlkFin      = true := rfl
theorem rcIndepStepPre          : allPcIndep rcBlkStepPre  = true := rfl
theorem rcIndepStepPost         : allPcIndep rcBlkStepPost = true := rfl

def runChainClob : List Reg := [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x16, .x17, .x28, .x29, .x30, .x31]
private theorem rcPres0          : regFilePreserved runChainClob rcSym0.res.st.regs        = true := rfl
private theorem rcPres0All       : regFilePreserved []           rcSym0.res.st.regs        = true := rfl
private theorem rcPresSetup      : regFilePreserved runChainClob rcSymSetup.res.st.regs    = true := rfl
private theorem rcPresChk7       : regFilePreserved runChainClob rcSymChk7.res.st.regs     = true := rfl
private theorem rcPresChk7All    : regFilePreserved []           rcSymChk7.res.st.regs     = true := rfl
private theorem rcPresSet241     : regFilePreserved runChainClob rcSymSet241.res.st.regs   = true := rfl
private theorem rcPresSet241Only : regFilePreserved [.x14]       rcSymSet241.res.st.regs   = true := rfl
private theorem rcPresInitW0     : regFilePreserved runChainClob rcSymInitW0.res.st.regs   = true := rfl
private theorem rcPresPre        : regFilePreserved runChainClob rcSymPre.res.st.regs      = true := rfl
private theorem rcPresLoopEnd    : regFilePreserved runChainClob rcSymLoopEnd.res.st.regs  = true := rfl
private theorem rcPresFin        : regFilePreserved runChainClob rcSymFin.res.st.regs      = true := rfl
theorem rcPresStepPre            : regFilePreserved []           rcSymStepPre.res.st.regs  = true := rfl
theorem rcPresStepPost           : regFilePreserved [.x6, .x14, .x28, .x29, .x30] rcSymStepPost.res.st.regs = true := rfl
private theorem rcMemNil0        : rcSym0.res.st.mem        = [] := rfl
private theorem rcMemNilChk7     : rcSymChk7.res.st.mem     = [] := rfl
private theorem rcMemNilSet241   : rcSymSet241.res.st.mem   = [] := rfl
private theorem rcMemNilInitW0   : rcSymInitW0.res.st.mem   = [] := rfl
private theorem rcMemNilPre      : rcSymPre.res.st.mem      = [] := rfl
private theorem rcMemNilLoopEnd  : rcSymLoopEnd.res.st.mem  = [] := rfl
private theorem rcMemNilFin      : rcSymFin.res.st.mem      = [] := rfl
theorem rcMemNilStepPost         : rcSymStepPost.res.st.mem = [] := rfl

theorem Steps.of_jr_t6 {image : Image} {base : Word} {code : List (BitVec 32)}
    (hcode : CodeAt image base code) (idx : Nat) (hw : code[idx]? = some 0x000f8067#32)
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * idx)) :
    Steps image s 1 1 (s.setPC (s.getReg .x31 &&& ~~~1#64)) := by
  have hdec : decodeInstruction 0x000f8067#32 = some (.base (.JALR .x0 .x31 0#12)) := rfl
  have hf : fetch image s = some (.base (.JALR .x0 .x31 0#12)) := by
    rw [CodeAt.fetch_at hcode idx _ hw s hpc, hdec]
  have hs : ordinaryStep s (.base (.JALR .x0 .x31 0#12)) =
      some (s.setPC (s.getReg .x31 &&& ~~~1#64)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr,
      MachineState.setReg, signExtend12]
  exact Steps.step hf hs (Steps.refl _)

theorem Steps.of_jal_t6 {image : Image} {base : Word} {w : BitVec 32} {off : BitVec 21}
    (hc : CodeAt image base [w]) (hd : decodeInstruction w = some (.base (.JAL .x31 off)))
    (s : MachineState) (hpc : s.pc = base) :
    Steps image s 1 1 ((s.setReg .x31 (base + 4#64)).setPC (base + signExtend21 off)) := by
  have hf : fetch image s = some (.base (.JAL .x31 off)) := by
    rw [CodeAt.fetch_at hc 0 w rfl s (by rw [hpc]; simp), hd]
  have hs : ordinaryStep s (.base (.JAL .x31 off)) =
      some ((s.setReg .x31 (base + 4#64)).setPC (base + signExtend21 off)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, hpc]
  exact Steps.step hf hs (Steps.refl _)

private theorem runChain_step {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_run_chain)
    (kind layer idx1 idx2 word1 : Nat) (useStep1 : Bool) (start k : Nat) (_hbound : start + (k + 1) < 128)
    (nd : Node) (s : MachineState)
    (hpc : s.pc = base + BitVec.ofNat 64 (4 * 20))
    (hx5 : s.getReg .x5 = 0#64) (hx10 : s.getReg .x10 = ADDR_HBUF)
    (hx11 : s.getReg .x11 = 64#64) (hx12 : s.getReg .x12 = ADDR_HOUT)
    (hx13 : s.getReg .x13 = packHdr0 0 kind layer idx1 idx2 start 0)
    (hx14 : s.getReg .x14 = BitVec.ofNat 64 (if useStep1 = true ∧ start = 0 then HI_1 else HI_A))
    (hx16 : s.getReg .x16 = BitVec.ofNat 64 (k + 1)) (hx17 : s.getReg .x17 = (1#64 <<< 33))
    (hx28 : s.getReg .x28 = nodeLo0 nd) (hx29 : s.getReg .x29 = nodeLo1 nd)
    (hx30 : s.getReg .x30 = BitVec.ofNat 64 (nodeHiBit nd))
    (hm8 : s.getMem (ADDR_HBUF + 8#64) = BitVec.ofNat 64 word1)
    (hm32 : s.getMem (ADDR_HBUF + 32#64) = 0#64) (hm40 : s.getMem (ADDR_HBUF + 40#64) = 0#64)
    (hm48 : s.getMem (ADDR_HBUF + 48#64) = 0#64) (hm56 : s.getMem (ADDR_HBUF + 56#64) = 0#64) :
    SimRun image s (hQuery (wireCircuit 1 le_rfl kind layer word1 idx1 idx2 start [nd])) 21
      (fun u ans c =>
        let res := if useStep1 = true ∧ start = 0 then step1NodeOf ans else chainNodeOf ans
        u.pc = base + BitVec.ofNat 64 (4 * if k = 0 then 26 else 20) ∧
        u.getReg .x5 = 0#64 ∧ u.getReg .x10 = ADDR_HBUF ∧ u.getReg .x11 = 64#64 ∧ u.getReg .x12 = ADDR_HOUT ∧
        u.getReg .x13 = packHdr0 0 kind layer idx1 idx2 (start + 1) 0 ∧
        u.getReg .x14 = BitVec.ofNat 64 HI_A ∧ u.getReg .x16 = BitVec.ofNat 64 k ∧ u.getReg .x17 = (1#64 <<< 33) ∧
        u.getReg .x28 = nodeLo0 res ∧ u.getReg .x29 = nodeLo1 res ∧ u.getReg .x30 = BitVec.ofNat 64 (nodeHiBit res) ∧
        u.getMem (ADDR_HBUF + 8#64) = BitVec.ofNat 64 word1 ∧
        u.getMem (ADDR_HBUF + 32#64) = 0#64 ∧ u.getMem (ADDR_HBUF + 40#64) = 0#64 ∧
        u.getMem (ADDR_HBUF + 48#64) = 0#64 ∧ u.getMem (ADDR_HBUF + 56#64) = 0#64 ∧
        RegsPreserved runChainClob s u ∧ MemEqOutside hashBufRange s u ∧
        c = ⟨21, 23 + ORACLE_QUERY_RISCV_CYCLES, 1, 1⟩) := by
  have hba4 : base.toNat % 4 = 0 := hcode.2.1
  have hret_ev : (base + BitVec.ofNat 64 (4 * 23)) &&& ~~~1#64 = base + BitVec.ofNat 64 (4 * 23) := by
    set z := base + BitVec.ofNat 64 (4 * 23)
    have hmod : z.toNat % 2 = 0 := by rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
    have h1 : z &&& 1#64 = 0#64 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_and, show (1#64 : Word).toNat = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, hmod]; rfl
    have h2 : (z &&& ~~~1#64) ||| (z &&& 1#64) = z := by
      rw [← BitVec.and_or_distrib_left, show (~~~1#64 ||| 1#64 : Word) = BitVec.allOnes 64 from rfl, BitVec.and_allOnes]
    rw [h1, BitVec.or_zero] at h2; exact h2
  -- 1. rcBlkPre ([20..21])
  have hstPre := symRun_reloc rcSymPre rcIndepPre (by simpa [rcBlkPre] using CodeAt.sub hcode 20 2 (by decide)) s hpc
    (by simp [Result.obligs, rcSymPre.res, Oblig.all])
  set s1 := rcSymPre.res.st.toState s (rcSymPre.res.pc.eval s + ((base + BitVec.ofNat 64 (4 * 20)) - 0x1000#64)) with hs1
  have hs1pc : s1.pc = base + BitVec.ofNat 64 (4 * 22) := by
    simp only [hs1, SymState.toState_pc, rcSymPre.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
  have hregs1 : RegsPreserved runChainClob s s1 := SymState.regsPreserved rcPresPre s _
  have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil rcMemNilPre s _
  -- 2. jal t6, +32 ([22]) -> [30], t6 = base + 4*23
  have hstJal := Steps.of_jal_t6 (w := 0x02000fef#32) (off := 0x20#21) (CodeAt.sub hcode 22 1 (by decide)) rfl s1 hs1pc
  obtain ⟨s2, hs2eq⟩ : ∃ s2, s2 = (s1.setReg .x31 (base + BitVec.ofNat 64 (4 * 22) + 4#64)).setPC
    (base + BitVec.ofNat 64 (4 * 22) + signExtend21 0x20#21) := ⟨_, rfl⟩
  rw [← hs2eq] at hstJal
  have hs2pc : s2.pc = base + BitVec.ofNat 64 (4 * 30) := by
    rw [hs2eq]; change base + BitVec.ofNat 64 (4 * 22) + signExtend21 0x20#21 = _
    rw [show signExtend21 0x20#21 = BitVec.ofNat 64 32 from rfl, BitVec.add_assoc]; rfl
  have hs2_31 : s2.getReg .x31 = base + BitVec.ofNat 64 (4 * 23) := by
    rw [hs2eq, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (r := .x31) (by decide), BitVec.add_assoc]; rfl
  have hs2_ne : ∀ r, r ≠ .x31 → s2.getReg r = s1.getReg r := fun r hr => by
    rw [hs2eq, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hr)]
  have hs2_mem : ∀ a, s2.getMem a = s.getMem a := fun a => by
    rw [hs2eq, MachineState.getMem_setPC, MachineState.getMem_setReg, hmem1]
  have hregs2 : RegsPreserved runChainClob s1 s2 := fun r hr => hs2_ne r (fun eq => hr (by rw [eq]; decide))
  -- 3. rcBlkStepPre ([30..32])
  have hs2_10 : s2.getReg .x10 = ADDR_HBUF := by rw [hs2_ne .x10 (by decide)]; simp [hs1, rcSymPre.res, RegFile.get, E.eval, hx10]
  have hstSP := symRun_reloc rcSymStepPre rcIndepStepPre (by simpa [rcBlkStepPre] using CodeAt.sub hcode 30 3 (by decide)) s2 hs2pc
    (by simp [Result.obligs, rcSymStepPre.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs2_10, ADDR_HBUF]; decide)
  set u1 := rcSymStepPre.res.st.toState s2 (rcSymStepPre.res.pc.eval s2 + ((base + BitVec.ofNat 64 (4 * 30)) - 0x1000#64)) with hu1
  have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 33) := by
    simp only [hu1, SymState.toState_pc, rcSymStepPre.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
  have hu1_r : ∀ r, u1.getReg r = s2.getReg r := fun r => SymState.regsPreserved rcPresStepPre s2 _ r (by simp)
  have hu1_5  : u1.getReg .x5  = 0#64      := by rw [hu1_r, hs2_ne .x5  (by decide)]; simp [hs1, rcSymPre.res, RegFile.get, E.eval, hx5]
  have hu1_10 : u1.getReg .x10 = ADDR_HBUF := by rw [hu1_r, hs2_10]
  have hu1_11 : u1.getReg .x11 = 64#64     := by rw [hu1_r, hs2_ne .x11 (by decide)]; simp [hs1, rcSymPre.res, RegFile.get, E.eval, hx11]
  have hu1_12 : u1.getReg .x12 = ADDR_HOUT := by rw [hu1_r, hs2_ne .x12 (by decide)]; simp [hs1, rcSymPre.res, RegFile.get, E.eval, hx12]
  have hu1_13 : u1.getReg .x13 = packHdr0 0 kind layer idx1 idx2 start 0 := by
    rw [hu1_r, hs2_ne .x13 (by decide)]; simp [hs1, rcSymPre.res, RegFile.get, E.eval, hx13]
  have hu1_14 : u1.getReg .x14 = BitVec.ofNat 64 (if useStep1 = true ∧ start = 0 then HI_1 else HI_A) := by
    rw [hu1_r, hs2_ne .x14 (by decide)]; simp [hs1, rcSymPre.res, RegFile.get, E.eval, hx14]
  have hu1_16 : u1.getReg .x16 = BitVec.ofNat 64 (k + 1) := by
    rw [hu1_r, hs2_ne .x16 (by decide)]; simp [hs1, rcSymPre.res, RegFile.get, E.eval, hx16]
  have hu1_17 : u1.getReg .x17 = (1#64 <<< 33) := by
    rw [hu1_r, hs2_ne .x17 (by decide)]; simp [hs1, rcSymPre.res, RegFile.get, E.eval, hx17]
  have hu1_31 : u1.getReg .x31 = base + BitVec.ofNat 64 (4 * 23) := by rw [hu1_r, hs2_31]
  have hu1_6 : s2.getReg .x6 = packHdr0 0 kind layer idx1 idx2 start (nodeHiBit nd) := by
    rw [hs2_ne .x6 (by decide)]
    simp only [hs1, SymState.toState_getReg, rcSymPre.res, RegFile.get, E.eval, BinOp.eval, hx13, hx30]
    exact packHdr0_or_hiMask kind layer idx1 idx2 start (nodeHiBit nd) (lt_trans (nodeHiBit_lt2 nd) (by decide))
  have hs2_28 : s2.getReg .x28 = nodeLo0 nd := by rw [hs2_ne .x28 (by decide)]; simp [hs1, rcSymPre.res, RegFile.get, E.eval, hx28]
  have hs2_29 : s2.getReg .x29 = nodeLo1 nd := by rw [hs2_ne .x29 (by decide)]; simp [hs1, rcSymPre.res, RegFile.get, E.eval, hx29]
  have hmem_u1 : MemEqOutside hashBufRange s u1 := by
    intro a ha
    have h0 := ha (0x1000, 0x1060) (by simp [hashBufRange])
    rw [hu1, SymState.toState_getMem]
    refine (memEval_eq_of_ne s2 _ a fun kv hkv => ?_).trans (hs2_mem a)
    simp only [rcSymStepPre.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl <;>
      (intro heq; have := congrArg BitVec.toNat heq; simp [Addr.eval, E.eval, hs2_10, ADDR_HBUF] at this; omega)
  have hf_ec : fetch image u1 = some (.base .ECALL) := by
    rw [CodeAt.fetch_at hcode 33 0x00000073#32 rfl u1 hu1pc, decode_ecall]
  have hv : hashArgumentsValid u1 = true :=
    hashArgumentsValid_of u1 ADDR_HBUF ADDR_HOUT 1 hu1_10 hu1_11 hu1_12 le_rfl (by decide) (by decide) (by decide) (by decide)
  have hq : hashInput u1 = wireCircuit 1 le_rfl kind layer word1 idx1 idx2 start [nd] := by
    unfold wireCircuit
    apply hashInput_eq_mkQuery u1 ADDR_HBUF 1 le_rfl _ hu1_10 hu1_11 (by decide) (by decide)
    intro j hj
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp [show BitVec.ofNat 64 (8 * 0) = 0#64 from rfl, BitVec.add_zero,
        hu1, SymState.toState_getMem, rcSymStepPre.res, memEval, Addr.eval, E.eval, hs2_10, hu1_6, ADDR_HBUF, hiMaskOf_singleton, TAG_CIRCUIT]
    · simp [hu1, SymState.toState_getMem, rcSymStepPre.res, memEval, Addr.eval, E.eval, hs2_10, hs2_mem, ADDR_HBUF]; exact hm8
    · simp [hu1, SymState.toState_getMem, rcSymStepPre.res, memEval, Addr.eval, E.eval, hs2_10, hs2_28, ADDR_HBUF, nodesPayloadWord]
    · simp [hu1, SymState.toState_getMem, rcSymStepPre.res, memEval, Addr.eval, E.eval, hs2_10, hs2_29, ADDR_HBUF, nodesPayloadWord]
    · simp [hu1, SymState.toState_getMem, rcSymStepPre.res, memEval, Addr.eval, E.eval, hs2_10, hs2_mem, ADDR_HBUF, nodesPayloadWord]; exact hm32
    · simp [hu1, SymState.toState_getMem, rcSymStepPre.res, memEval, Addr.eval, E.eval, hs2_10, hs2_mem, ADDR_HBUF, nodesPayloadWord]; exact hm40
    · simp [hu1, SymState.toState_getMem, rcSymStepPre.res, memEval, Addr.eval, E.eval, hs2_10, hs2_mem, ADDR_HBUF, nodesPayloadWord]; exact hm48
    · simp [hu1, SymState.toState_getMem, rcSymStepPre.res, memEval, Addr.eval, E.eval, hs2_10, hs2_mem, ADDR_HBUF, nodesPayloadWord]; exact hm56
  have hhash := SimRun.of_hash hf_ec hu1_5 hv hq
  -- 4. Post-ecall: rcBlkStepPost ([34..43]) -> jr t6 ([44]) -> rcBlkLoopEnd ([23..25])
  have hsubPost : CodeAt image (base + BitVec.ofNat 64 (4 * 34)) rcBlkStepPost := by
    simpa [rcBlkStepPost] using CodeAt.sub hcode 34 10 (by decide)
  have hsubEnd : CodeAt image (base + BitVec.ofNat 64 (4 * 23)) rcBlkLoopEnd := by
    simpa [rcBlkLoopEnd] using CodeAt.sub hcode 23 3 (by decide)
  have hpreAll : Steps image s 6 6 u1 := Steps.of_eq ((hstPre.trans hstJal).trans hstSP) (by decide) (by decide)
  have hcomb := (SimRun.steps_then hpreAll hhash).then_steps
    (f := fun t =>
      let w1 := rcSymStepPost.res.st.toState t (rcSymStepPost.res.pc.eval t + ((base + BitVec.ofNat 64 (4 * 34)) - 0x1000#64))
      let w2 := w1.setPC (w1.getReg .x31 &&& ~~~1#64)
      rcSymLoopEnd.res.st.toState w2 (rcSymLoopEnd.res.pc.eval w2 + ((base + BitVec.ofNat 64 (4 * 23)) - 0x1000#64)))
    (k := 14) (cyc := 17) (fun t ans c hP _ => by
      obtain ⟨c', ⟨rfl, _⟩, _, _⟩ := hP
      have hpc2 : (writeHash u1 ans).pc = base + BitVec.ofNat 64 (4 * 34) := by
        rw [writeHash_pc, hu1pc, BitVec.add_assoc]; rfl
      have hstP := symRun_reloc rcSymStepPost rcIndepStepPost hsubPost (writeHash u1 ans) hpc2
        (by simp [Result.obligs, rcSymStepPost.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hu1_12, ADDR_HOUT]; decide)
      set w1 := rcSymStepPost.res.st.toState (writeHash u1 ans) (rcSymStepPost.res.pc.eval (writeHash u1 ans) + ((base + BitVec.ofNat 64 (4 * 34)) - 0x1000#64)) with hw1
      have hw1pc : w1.pc = base + BitVec.ofNat 64 (4 * 44) := by
        simp only [hw1, SymState.toState_pc, rcSymStepPost.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
      have hstJr := Steps.of_jr_t6 hcode 44 rfl w1 hw1pc
      set w2 := w1.setPC (w1.getReg .x31 &&& ~~~1#64) with hw2
      have hw1_31 : w1.getReg .x31 = base + BitVec.ofNat 64 (4 * 23) :=
        (SymState.regsPreserved rcPresStepPost (writeHash u1 ans) _ .x31 (by decide)).trans (by rw [writeHash_getReg, hu1_31])
      have hw2pc : w2.pc = base + BitVec.ofNat 64 (4 * 23) := by
        change w1.getReg .x31 &&& ~~~1#64 = _; rw [hw1_31, hret_ev]
      have hstE := symRun_reloc rcSymLoopEnd rcIndepLoopEnd hsubEnd w2 hw2pc
        (by simp [Result.obligs, rcSymLoopEnd.res, Oblig.all])
      exact Steps.of_eq ((hstP.trans hstJr).trans hstE) (by decide) (by decide))
  refine hcomb.conseq (by omega) ?_
  rintro u ans c ⟨v, c1, ⟨c2, ⟨rfl, rfl⟩, _, rfl⟩, _, rfl, rfl⟩ _
  have hw := writeHash_getMem_words u1 ans
  rw [hu1_12] at hw
  set w1 := rcSymStepPost.res.st.toState (writeHash u1 ans) (rcSymStepPost.res.pc.eval (writeHash u1 ans) + ((base + BitVec.ofNat 64 (4 * 34)) - 0x1000#64)) with hw1
  set w2 := w1.setPC (w1.getReg .x31 &&& ~~~1#64) with hw2
  have hw1_pres : RegsPreserved [.x6, .x14, .x28, .x29, .x30] (writeHash u1 ans) w1 := SymState.regsPreserved rcPresStepPost _ _
  have hw2_reg : ∀ r, w2.getReg r = w1.getReg r := fun r => MachineState.getReg_setPC
  have hdec : BitVec.ofNat 64 (k + 1) + 0xffffffffffffffff#64 = BitVec.ofNat 64 k := bv_add_neg_one (by omega)
  have hw1_5  : w1.getReg .x5  = 0#64      := (hw1_pres .x5  (by decide)).trans (by rw [writeHash_getReg, hu1_5])
  have hw1_10 : w1.getReg .x10 = ADDR_HBUF := (hw1_pres .x10 (by decide)).trans (by rw [writeHash_getReg, hu1_10])
  have hw1_11 : w1.getReg .x11 = 64#64     := (hw1_pres .x11 (by decide)).trans (by rw [writeHash_getReg, hu1_11])
  have hw1_12 : w1.getReg .x12 = ADDR_HOUT := (hw1_pres .x12 (by decide)).trans (by rw [writeHash_getReg, hu1_12])
  have hw1_13 : w1.getReg .x13 = packHdr0 0 kind layer idx1 idx2 start 0 :=
    (hw1_pres .x13 (by decide)).trans (by rw [writeHash_getReg, hu1_13])
  have hw1_14 : w1.getReg .x14 = BitVec.ofNat 64 HI_A := by simp [hw1, rcSymStepPost.res, RegFile.get, E.eval, HI_A]
  have hw1_16 : w1.getReg .x16 = BitVec.ofNat 64 (k + 1) := (hw1_pres .x16 (by decide)).trans (by rw [writeHash_getReg, hu1_16])
  have hw1_17 : w1.getReg .x17 = (1#64 <<< 33) := (hw1_pres .x17 (by decide)).trans (by rw [writeHash_getReg, hu1_17])
  have hw1_28 : w1.getReg .x28 = nodeLo0 (if useStep1 = true ∧ start = 0 then step1NodeOf ans else chainNodeOf ans) := by
    simp only [hw1, SymState.toState_getReg, rcSymStepPost.res, RegFile.get, E.eval, Addr.eval, writeHash_getReg, hu1_12, hw.1]
    split_ifs <;> simp [chainNodeOf_parts, step1NodeOf_parts]
  have hw1_29 : w1.getReg .x29 = nodeLo1 (if useStep1 = true ∧ start = 0 then step1NodeOf ans else chainNodeOf ans) := by
    simp only [hw1, SymState.toState_getReg, rcSymStepPost.res, RegFile.get, E.eval, Addr.eval, BinOp.eval, writeHash_getReg, hu1_12, hu1_14, hw.2.1, hw.2.2.1]
    split_ifs <;> [exact (step1NodeOf_parts ans).2.1.symm; exact (chainNodeOf_parts ans).2.1.symm]
  have hw1_30 : w1.getReg .x30 = BitVec.ofNat 64 (nodeHiBit (if useStep1 = true ∧ start = 0 then step1NodeOf ans else chainNodeOf ans)) := by
    simp only [hw1, SymState.toState_getReg, rcSymStepPost.res, RegFile.get, E.eval, Addr.eval, BinOp.eval, writeHash_getReg, hu1_12, hu1_14, hw.2.2.1]
    split_ifs <;> [exact (step1NodeOf_parts ans).2.2.symm; exact (chainNodeOf_parts ans).2.2.symm]
  have hmem_all : ∀ a, (rcSymLoopEnd.res.st.toState w2 (rcSymLoopEnd.res.pc.eval w2 + ((base + BitVec.ofNat 64 (4 * 23)) - 0x1000#64))).getMem a = (writeHash u1 ans).getMem a := fun a => by
    rw [SymState.memEq_of_nil rcMemNilLoopEnd, hw2, MachineState.getMem_setPC, SymState.memEq_of_nil rcMemNilStepPost]
  have hbuf_eq : ∀ off : Word, (off = 8#64 ∨ off = 32#64 ∨ off = 40#64 ∨ off = 48#64 ∨ off = 56#64) →
      (writeHash u1 ans).getMem (ADDR_HBUF + off) = s.getMem (ADDR_HBUF + off) := by
    intro off hoff
    rw [writeHash_getMem_ne u1 ans (ADDR_HBUF + off)]
    · rcases hoff with rfl | rfl | rfl | rfl | rfl <;>
        simp [hu1, SymState.toState_getMem, rcSymStepPre.res, memEval, Addr.eval, E.eval, hs2_10, hs2_mem, ADDR_HBUF]
    all_goals (rw [hu1_12]; rcases hoff with rfl | rfl | rfl | rfl | rfl <;> decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change (rcSymLoopEnd.res.st.toState w2 (rcSymLoopEnd.res.pc.eval w2 + ((base + BitVec.ofNat 64 (4 * 23)) - 0x1000#64))).pc = _
    simp only [SymState.toState_pc, rcSymLoopEnd.res, E.eval, BinOp.eval, hw2_reg, hw1_16, hdec, CmpOp.eval]
    by_cases hk0 : k = 0
    · subst hk0; simp; exact bv_reloc_off base _ _ _ rfl
    · have hne : BitVec.ofNat 64 k ≠ 0#64 := by
        intro h; have := congrArg BitVec.toNat h; rw [bv_ofNat_toNat_of_lt (by omega)] at this; exact hk0 this
      simp only [bne_iff_ne, if_pos hne, if_neg hk0]; exact bv_reloc_off base _ _ _ rfl
  · simp [rcSymLoopEnd.res, RegFile.get, E.eval, hw2_reg, hw1_5]
  · simp [rcSymLoopEnd.res, RegFile.get, E.eval, hw2_reg, hw1_10]
  · simp [rcSymLoopEnd.res, RegFile.get, E.eval, hw2_reg, hw1_11]
  · simp [rcSymLoopEnd.res, RegFile.get, E.eval, hw2_reg, hw1_12]
  · change (rcSymLoopEnd.res.st.toState w2 (rcSymLoopEnd.res.pc.eval w2 + ((base + BitVec.ofNat 64 (4 * 23)) - 0x1000#64))).getReg .x13 = _
    simp only [SymState.toState_getReg, rcSymLoopEnd.res, RegFile.get, E.eval, BinOp.eval, hw2_reg, hw1_13, hw1_17]
    exact packHdr0_add_step kind layer idx1 idx2 start (by omega)
  · simp [rcSymLoopEnd.res, RegFile.get, E.eval, hw2_reg, hw1_14]
  · simp [rcSymLoopEnd.res, RegFile.get, E.eval, BinOp.eval, hw2_reg, hw1_16, hdec]
  · simp [rcSymLoopEnd.res, RegFile.get, E.eval, hw2_reg, hw1_17]
  · simp [rcSymLoopEnd.res, RegFile.get, E.eval, hw2_reg, hw1_28]
  · simp [rcSymLoopEnd.res, RegFile.get, E.eval, hw2_reg, hw1_29]
  · simp [rcSymLoopEnd.res, RegFile.get, E.eval, hw2_reg, hw1_30]
  · rw [hmem_all, hbuf_eq 8#64 (by simp), hm8]
  · rw [hmem_all, hbuf_eq 32#64 (by simp), hm32]
  · rw [hmem_all, hbuf_eq 40#64 (by simp), hm40]
  · rw [hmem_all, hbuf_eq 48#64 (by simp), hm48]
  · rw [hmem_all, hbuf_eq 56#64 (by simp), hm56]
  · have hr_end : RegsPreserved runChainClob w2 (rcSymLoopEnd.res.st.toState w2 (rcSymLoopEnd.res.pc.eval w2 + ((base + BitVec.ofNat 64 (4 * 23)) - 0x1000#64))) := SymState.regsPreserved rcPresLoopEnd w2 _
    have hr_w1 : RegsPreserved runChainClob (writeHash u1 ans) w2 := fun r hr =>
      (hw2_reg r).trans (hw1_pres r (fun hm => hr (by rcases (by simpa using hm : r = .x6 ∨ r = .x14 ∨ r = .x28 ∨ r = .x29 ∨ r = .x30) with rfl | rfl | rfl | rfl | rfl <;> decide)))
    have hr_u1 : RegsPreserved runChainClob s u1 := fun r hr => (hu1_r r).trans ((hregs2 r hr).trans (hregs1 r hr))
    exact hr_u1.trans ((writeHash_regsPreserved runChainClob u1 ans).trans (hr_w1.trans hr_end (fun _ h => h) (fun _ h => h)) (fun _ h => h) (fun _ h => h)) (fun _ h => h) (fun _ h => h)
  · intro a ha
    have h0 := ha (0x1000, 0x1060) (by simp [hashBufRange])
    rw [hmem_all, writeHash_getMem_ne u1 ans a]
    · exact hmem_u1 a ha
    all_goals (rw [hu1_12]; intro heq; have := congrArg BitVec.toNat heq; simp [ADDR_HOUT] at this; omega)
  · simp [ExecCost.add, wireCircuit, mkQuery_blocks]; decide

private theorem runChain_loop {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_run_chain)
    (kind layer idx1 idx2 word1 : Nat) (useStep1 : Bool) :
    ∀ (steps : Nat) (start : Nat) (_hbound : start + (steps + 1) < 128)
      (nd : Node) (s : MachineState),
      s.pc = base + BitVec.ofNat 64 (4 * 20) →
      s.getReg .x5 = 0#64 →
      s.getReg .x10 = ADDR_HBUF →
      s.getReg .x11 = 64#64 →
      s.getReg .x12 = ADDR_HOUT →
      s.getReg .x13 = packHdr0 0 kind layer idx1 idx2 start 0 →
      s.getReg .x14 = BitVec.ofNat 64 (if useStep1 = true ∧ start = 0 then HI_1 else HI_A) →
      s.getReg .x16 = BitVec.ofNat 64 (steps + 1) →
      s.getReg .x17 = (1#64 <<< 33) →
      s.getReg .x28 = nodeLo0 nd →
      s.getReg .x29 = nodeLo1 nd →
      s.getReg .x30 = BitVec.ofNat 64 (nodeHiBit nd) →
      s.getMem (ADDR_HBUF + 8#64) = BitVec.ofNat 64 word1 →
      s.getMem (ADDR_HBUF + 32#64) = 0#64 →
      s.getMem (ADDR_HBUF + 40#64) = 0#64 →
      s.getMem (ADDR_HBUF + 48#64) = 0#64 →
      s.getMem (ADDR_HBUF + 56#64) = 0#64 →
      SimRun image s (chainIdeal kind layer idx1 idx2 word1 useStep1 start (steps + 1) nd)
        (21 * (steps + 1))
        (fun t res c =>
          t.pc = base + BitVec.ofNat 64 (4 * 26) ∧
          t.getReg .x28 = nodeLo0 res ∧
          t.getReg .x29 = nodeLo1 res ∧
          t.getReg .x30 = BitVec.ofNat 64 (nodeHiBit res) ∧
          RegsPreserved runChainClob s t ∧
          MemEqOutside hashBufRange s t ∧
          c = ⟨21 * (steps + 1), (23 + ORACLE_QUERY_RISCV_CYCLES) * (steps + 1), steps + 1, steps + 1⟩) := by
  intro steps
  induction steps with
  | zero =>
    intro start hbound nd s hpc hx5 hx10 hx11 hx12 hx13 hx14 hx16 hx17 hx28 hx29 hx30 hm8 hm32 hm40 hm48 hm56
    have hs := runChain_step hcode kind layer idx1 idx2 word1 useStep1 start 0 hbound nd s
      hpc hx5 hx10 hx11 hx12 hx13 hx14 hx16 hx17 hx28 hx29 hx30 hm8 hm32 hm40 hm48 hm56
    simp only [chainIdeal, bind_pure]
    refine (hs.map (fun ans => if useStep1 = true ∧ start = 0 then step1NodeOf ans else chainNodeOf ans)).conseq (by omega) ?_
    rintro t res c ⟨ans, hP, rfl⟩ _
    rcases hP with ⟨hpc', -, -, -, -, -, -, -, -, h28, h29, h30, -, -, -, -, -, hreg, hmem, hc⟩
    exact ⟨by simpa using hpc', h28, h29, h30, hreg, hmem, by simpa using hc⟩
  | succ k ih =>
    intro start hbound nd s hpc hx5 hx10 hx11 hx12 hx13 hx14 hx16 hx17 hx28 hx29 hx30 hm8 hm32 hm40 hm48 hm56
    have hs := runChain_step hcode kind layer idx1 idx2 word1 useStep1 start (k + 1) hbound nd s
      hpc hx5 hx10 hx11 hx12 hx13 hx14 hx16 hx17 hx28 hx29 hx30 hm8 hm32 hm40 hm48 hm56
    change SimRun image s (hQuery _ >>= fun ans => chainIdeal kind layer idx1 idx2 word1 useStep1 (start + 1) (k + 1) _) _ _
    have hbind := hs.bind
      (ideal₂ := fun ans => chainIdeal kind layer idx1 idx2 word1 useStep1 (start + 1) (k + 1)
        (if useStep1 = true ∧ start = 0 then step1NodeOf ans else chainNodeOf ans))
      (m₂ := 21 * (k + 1))
      (P₂ := fun u _ _ t res c =>
        t.pc = base + BitVec.ofNat 64 (4 * 26) ∧
        t.getReg .x28 = nodeLo0 res ∧ t.getReg .x29 = nodeLo1 res ∧ t.getReg .x30 = BitVec.ofNat 64 (nodeHiBit res) ∧
        RegsPreserved runChainClob u t ∧ MemEqOutside hashBufRange u t ∧
        c = ⟨21 * (k + 1), (23 + ORACLE_QUERY_RISCV_CYCLES) * (k + 1), k + 1, k + 1⟩)
      fun u ans c1 hP1 _ => by
        rcases hP1 with ⟨upc, u5, u10, u11, u12, u13, u14, u16, u17, u28, u29, u30, um8, um32, um40, um48, um56, -, -, -⟩
        rw [if_neg (by omega)] at upc
        exact ih (start + 1) (by omega) _ u upc u5 u10 u11 u12 u13 (by simpa using u14) u16 u17 u28 u29 u30 um8 um32 um40 um48 um56
    refine hbind.conseq (by omega) ?_
    rintro t res c ⟨u, ans, c1, c2, hP1, _, ⟨tpc, t28, t29, t30, treg, tmem, rfl⟩, _, rfl⟩ _
    rcases hP1 with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, ureg, umem, rfl⟩
    refine ⟨tpc, t28, t29, t30, ureg.trans treg (fun _ h => h) (fun _ h => h), umem.trans tmem, ?_⟩
    simp only [ExecCost.add]; congr 1 <;> ring

theorem runChain_spec {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_run_chain) (s : MachineState) (hpc : s.pc = base)
    (kind layer idx1 idx2 word1 start steps : Nat) (useStep1 : Bool) (nd : Node)
    (hbound : start + steps < 128)
    (ha0 : s.getReg .x10 = nodeLo0 nd)
    (ha1 : s.getReg .x11 = nodeLo1 nd)
    (ha2 : s.getReg .x12 = BitVec.ofNat 64 (nodeHiBit nd))
    (ha3 : s.getReg .x13 = packHdr0 0 kind layer idx1 idx2 0 0)
    (ha4 : s.getReg .x14 = BitVec.ofNat 64 word1)
    (ha5 : s.getReg .x15 = BitVec.ofNat 64 start)
    (ha6 : s.getReg .x16 = BitVec.ofNat 64 steps)
    (ha7 : s.getReg .x17 = if useStep1 then 1#64 else 0#64) :
    SimRun image s (chainIdeal kind layer idx1 idx2 word1 useStep1 start steps nd)
      (26 + 21 * steps)
      (fun t res c =>
        t.pc = s.getReg .x1 &&& ~~~1#64 ∧
        t.getReg .x10 = nodeLo0 res ∧
        t.getReg .x11 = nodeLo1 res ∧
        t.getReg .x12 = BitVec.ofNat 64 (nodeHiBit res) ∧
        RegsPreserved runChainClob s t ∧
        MemEqOutside hashBufRange s t ∧
        c.steps ≤ 26 + 21 * steps ∧
        c.cycles ≤ 26 + (23 + ORACLE_QUERY_RISCV_CYCLES) * steps ∧
        c.blocks = steps ∧
        c.calls = steps) := by
  have hsub0 : CodeAt image base rcBlk0 := by
    simpa [rcBlk0] using CodeAt.sub hcode 0 1 (by decide)
  have hobl0 : rcSym0.res.obligs s := by simp [Result.obligs, rcSym0.res, Oblig.all]
  have hst0 := symRun_reloc rcSym0 rcIndep0 hsub0 s hpc hobl0
  set u0 := rcSym0.res.st.toState s (rcSym0.res.pc.eval s + (base - 0x1000#64)) with hu0
  cases steps with
  | zero =>
    have hu0pc : u0.pc = base + BitVec.ofNat 64 (4 * 29) := by
      simp only [hu0, SymState.toState_pc, rcSym0.res, E.eval, CmpOp.eval, ha6, ↓reduceIte]
      exact bv_reloc_eq base _ _ rfl
    have hret := Steps.of_ret hcode 29 rfl u0 hu0pc
    have hregs0 : RegsPreserved runChainClob s u0 := SymState.regsPreserved rcPres0 s _
    refine (SimRun.of_steps_val nd (hst0.trans hret)).conseq (by simp [rcSym0.res]) ?_
    rintro t res c ⟨rfl, rfl, rfl⟩ _
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl⟩
    · change u0.getReg .x1 &&& ~~~1#64 = _; rw [hregs0 .x1 (by decide)]
    · simp [hu0, rcSym0.res, RegFile.get, E.eval, ha0]
    · simp [hu0, rcSym0.res, RegFile.get, E.eval, ha1]
    · simp [hu0, rcSym0.res, RegFile.get, E.eval, ha2]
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
    have hregs0 : RegsPreserved runChainClob s u0 := SymState.regsPreserved rcPres0 s _
    have hmem0 : ∀ a, u0.getMem a = s.getMem a := SymState.memEq_of_nil rcMemNil0 s _
    have hsubSetup : CodeAt image (base + BitVec.ofNat 64 (4 * 1)) rcBlkSetup := by
      simpa [rcBlkSetup] using CodeAt.sub hcode 1 14 (by decide)
    have hoblSetup : rcSymSetup.res.obligs u0 := by simp [Result.obligs, rcSymSetup.res, Oblig.all]
    have hstSetup := symRun_reloc rcSymSetup rcIndepSetup hsubSetup u0 hu0pc hoblSetup
    set u1 := rcSymSetup.res.st.toState u0 (rcSymSetup.res.pc.eval u0 + ((base + BitVec.ofNat 64 (4 * 1)) - 0x1000#64)) with hu1
    have hregs1 : RegsPreserved runChainClob u0 u1 := SymState.regsPreserved rcPresSetup u0 _
    have hmem1 : MemEqOutside hashBufRange u0 u1 := by
      apply SymState.memEqOutside u0 _
      intro kv hkv a ha
      have h0 := ha (0x1000, 0x1060) (by simp [hashBufRange])
      simp only [rcSymSetup.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl | rfl | rfl | rfl | rfl <;>
        (intro heq; have := congrArg BitVec.toNat heq; simp [Addr.eval] at this; omega)
    have hu0_regs : ∀ r, u0.getReg r = s.getReg r := fun r =>
      SymState.regsPreserved rcPres0All s _ r (by simp)
    have hreach18 : ∃ u2 : MachineState, ∃ k18 cyc18 : Nat,
        k18 ≤ 2 ∧ cyc18 ≤ 2 ∧
        Steps image u1 k18 cyc18 u2 ∧
        u2.pc = base + BitVec.ofNat 64 (4 * 17) ∧
        u2.getReg .x14 = BitVec.ofNat 64 (if useStep1 = true ∧ start = 0 then HI_1 else HI_A) ∧
        RegsPreserved [.x14] u1 u2 ∧
        (∀ a, u2.getMem a = u1.getMem a) := by
      by_cases hstZero : start = 0
      · subst hstZero
        have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 15) := by
          simp only [hu1, SymState.toState_pc, rcSymSetup.res, E.eval, CmpOp.eval, hu0_regs, ha5, ↓reduceIte]
          exact bv_reloc_off base _ _ _ rfl
        have hsubChk7 : CodeAt image (base + BitVec.ofNat 64 (4 * 15)) rcBlkChk7 := by
          simpa [rcBlkChk7] using CodeAt.sub hcode 15 1 (by decide)
        have hstChk7 := symRun_reloc rcSymChk7 rcIndepChk7 hsubChk7 u1 hu1pc
          (by simp [Result.obligs, rcSymChk7.res, Oblig.all])
        set u1a := rcSymChk7.res.st.toState u1 _ with hu1a
        have hu1_17 : u1.getReg .x17 = if useStep1 then 1#64 else 0#64 := by
          simp [hu1, rcSymSetup.res, RegFile.get, E.eval, hu0_regs, ha7]
        cases useStep1 with
        | false =>
          refine ⟨u1a, 1, 1, by omega, by omega, hstChk7, ?_, ?_, ?_, SymState.memEq_of_nil rcMemNilChk7 u1 _⟩
          · simp only [hu1a, SymState.toState_pc, rcSymChk7.res, E.eval, CmpOp.eval, hu1_17, ↓reduceIte]
            exact bv_reloc_off base _ _ _ rfl
          · simp [hu1a, rcSymChk7.res, RegFile.get, E.eval, hu1, rcSymSetup.res, HI_A]
          · intro r _; exact SymState.regsPreserved rcPresChk7All u1 _ r (by simp)
        | true =>
          have hu1apc : u1a.pc = base + BitVec.ofNat 64 (4 * 16) := by
            simp only [hu1a, SymState.toState_pc, rcSymChk7.res, E.eval, CmpOp.eval, hu1_17]
            exact bv_reloc_off base _ _ _ rfl
          have hsubSet241 : CodeAt image (base + BitVec.ofNat 64 (4 * 16)) rcBlkSet241 := by
            simpa [rcBlkSet241] using CodeAt.sub hcode 16 1 (by decide)
          have hstSet241 := symRun_reloc rcSymSet241 rcIndepSet241 hsubSet241 u1a hu1apc
            (by simp [Result.obligs, rcSymSet241.res, Oblig.all])
          set u1b := rcSymSet241.res.st.toState u1a _ with hu1b
          refine ⟨u1b, 2, 2, le_rfl, le_rfl, hstChk7.trans hstSet241, ?_, ?_, ?_, ?_⟩
          · simp only [hu1b, SymState.toState_pc, rcSymSet241.res, E.eval]
            exact bv_reloc_off base _ _ _ rfl
          · simp [hu1b, rcSymSet241.res, RegFile.get, E.eval, HI_1]
          · intro r hr
            exact (SymState.regsPreserved rcPresSet241Only u1a _ r hr).trans
              (SymState.regsPreserved rcPresChk7All u1 _ r (by simp))
          · intro a; rw [SymState.memEq_of_nil rcMemNilSet241, SymState.memEq_of_nil rcMemNilChk7]
      · have hstNe : BitVec.ofNat 64 start ≠ 0#64 := by
          intro h; have := congrArg BitVec.toNat h
          rw [bv_ofNat_toNat_of_lt (by omega)] at this; simp at this; exact hstZero this
        have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 17) := by
          simp only [hu1, SymState.toState_pc, rcSymSetup.res, E.eval, CmpOp.eval, hu0_regs, ha5,
            bne_iff_ne, if_pos hstNe]
          exact bv_reloc_off base _ _ _ rfl
        refine ⟨u1, 0, 0, by omega, by omega, Steps.refl u1, hu1pc, ?_, RegsPreserved.refl _ _, fun _ => rfl⟩
        simp [hu1, rcSymSetup.res, RegFile.get, E.eval, hstZero, HI_A]
    obtain ⟨u2, k18, cyc18, hk18, hcyc18, hst18, hu2pc, hu2_14, hu2_regs, hu2_mem⟩ := hreach18
    have hsubInitW0 : CodeAt image (base + BitVec.ofNat 64 (4 * 17)) rcBlkInitW0 := by
      simpa [rcBlkInitW0] using CodeAt.sub hcode 17 3 (by decide)
    have hstInitW0 := symRun_reloc rcSymInitW0 rcIndepInitW0 hsubInitW0 u2 hu2pc
      (by simp [Result.obligs, rcSymInitW0.res, Oblig.all])
    set u3 := rcSymInitW0.res.st.toState u2 _ with hu3
    have hu3pc : u3.pc = base + BitVec.ofNat 64 (4 * 20) := by
      simp only [hu3, SymState.toState_pc, rcSymInitW0.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
    have hregs3 : RegsPreserved runChainClob u2 u3 := SymState.regsPreserved rcPresInitW0 u2 _
    have hmem3 : ∀ a, u3.getMem a = u2.getMem a := SymState.memEq_of_nil rcMemNilInitW0 u2 _
    have hu2_of_u1 : ∀ r : Reg, r ≠ .x14 → u2.getReg r = u1.getReg r := fun r hr =>
      hu2_regs r (by simp [hr])
    have hloop := runChain_loop hcode kind layer idx1 idx2 word1 useStep1 k start hbound nd u3 hu3pc
      (by simp [hu3, rcSymInitW0.res, RegFile.get, E.eval, hu2_of_u1, hu1, rcSymSetup.res])
      (by simp [hu3, rcSymInitW0.res, RegFile.get, E.eval, hu2_of_u1, hu1, rcSymSetup.res, ADDR_HBUF])
      (by simp [hu3, rcSymInitW0.res, RegFile.get, E.eval, hu2_of_u1, hu1, rcSymSetup.res])
      (by simp [hu3, rcSymInitW0.res, RegFile.get, E.eval, hu2_of_u1, hu1, rcSymSetup.res, ADDR_HOUT])
      (by simp only [hu3, SymState.toState_getReg, rcSymInitW0.res, RegFile.get, E.eval, BinOp.eval,
            hu2_of_u1 .x13 (by decide), hu2_of_u1 .x15 (by decide)]
          simp only [hu1, SymState.toState_getReg, rcSymSetup.res, RegFile.get, E.eval, hu0_regs, ha3, ha5]
          exact packHdr0_or_step kind layer idx1 idx2 start (by omega))
      (by simp [hu3, rcSymInitW0.res, RegFile.get, E.eval, hu2_14])
      (by simp [hu3, rcSymInitW0.res, RegFile.get, E.eval, hu2_of_u1, hu1, rcSymSetup.res, hu0_regs, ha6])
      (by simp [hu3, rcSymInitW0.res, RegFile.get, E.eval, BinOp.eval, hu2_of_u1, hu1, rcSymSetup.res])
      (by simp [hu3, rcSymInitW0.res, RegFile.get, E.eval, hu2_of_u1, hu1, rcSymSetup.res, hu0_regs, ha0])
      (by simp [hu3, rcSymInitW0.res, RegFile.get, E.eval, hu2_of_u1, hu1, rcSymSetup.res, hu0_regs, ha1])
      (by simp [hu3, rcSymInitW0.res, RegFile.get, E.eval, hu2_of_u1, hu1, rcSymSetup.res, hu0_regs, ha2])
      (by rw [hmem3, hu2_mem]; simp [hu1, SymState.toState_getMem, rcSymSetup.res, memEval, Addr.eval, E.eval, hu0_regs, ha4, ADDR_HBUF])
      (by rw [hmem3, hu2_mem]; simp [hu1, SymState.toState_getMem, rcSymSetup.res, memEval, Addr.eval, E.eval, ADDR_HBUF])
      (by rw [hmem3, hu2_mem]; simp [hu1, SymState.toState_getMem, rcSymSetup.res, memEval, Addr.eval, E.eval, ADDR_HBUF])
      (by rw [hmem3, hu2_mem]; simp [hu1, SymState.toState_getMem, rcSymSetup.res, memEval, Addr.eval, E.eval, ADDR_HBUF])
      (by rw [hmem3, hu2_mem]; simp [hu1, SymState.toState_getMem, rcSymSetup.res, memEval, Addr.eval, E.eval, ADDR_HBUF])
    have hpre := (hst0.trans (hstSetup.trans (hst18.trans hstInitW0)))
    have hsubFin : CodeAt image (base + BitVec.ofNat 64 (4 * 26)) rcBlkFin := by
      simpa [rcBlkFin] using CodeAt.sub hcode 26 3 (by decide)
    have hcomb := (SimRun.steps_then hpre hloop).then_steps
      (f := fun t =>
        let u := rcSymFin.res.st.toState t (rcSymFin.res.pc.eval t + ((base + BitVec.ofNat 64 (4 * 26)) - 0x1000#64))
        u.setPC (u.getReg .x1 &&& ~~~1#64))
      (k := rcSymFin.res.steps + 1) (cyc := rcSymFin.res.cycles + 1) (fun t res c hP _ => by
        obtain ⟨c', ⟨htpc, _⟩, _, _⟩ := hP
        have hstFin := symRun_reloc rcSymFin rcIndepFin hsubFin t htpc
          (by simp [Result.obligs, rcSymFin.res, Oblig.all])
        set u := rcSymFin.res.st.toState t _ with hu
        have hupc : u.pc = base + BitVec.ofNat 64 (4 * 29) := by
          simp only [hu, SymState.toState_pc, rcSymFin.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
        exact hstFin.trans (Steps.of_ret hcode 29 rfl u hupc))
    refine hcomb.conseq (by simp [rcSym0.res, rcSymSetup.res, rcSymInitW0.res, rcSymFin.res]; omega) ?_
    rintro t res c ⟨v, c1, ⟨c2, ⟨hvpc, hv28, hv29, hv30, hvRegs, hvMem, rfl⟩, _, rfl⟩, _, rfl, rfl⟩ _
    have hregPre : RegsPreserved runChainClob s u3 :=
      hregs0.trans (hregs1.trans ((hu2_regs.mono (by decide)).trans hregs3 (fun _ h => h) (fun _ h => h))
        (fun _ h => h) (fun _ h => h)) (fun _ h => h) (fun _ h => h)
    set pcFin := rcSymFin.res.pc.eval v + ((base + BitVec.ofNat 64 (4 * 26)) - 0x1000#64)
    have hregFin : RegsPreserved runChainClob v (rcSymFin.res.st.toState v pcFin) :=
      SymState.regsPreserved rcPresFin v pcFin
    have hregAll : RegsPreserved runChainClob s (rcSymFin.res.st.toState v pcFin) :=
      hregPre.trans (hvRegs.trans hregFin (fun _ h => h) (fun _ h => h)) (fun _ h => h) (fun _ h => h)
    have hmemPre : MemEqOutside hashBufRange s u3 := fun a ha => by
      rw [hmem3, hu2_mem, hmem1 a ha, hmem0]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · change (rcSymFin.res.st.toState v pcFin).getReg .x1 &&& ~~~1#64 = _
      rw [hregAll .x1 (by decide)]
    · simp [rcSymFin.res, RegFile.get, E.eval, hv28]
    · simp [rcSymFin.res, RegFile.get, E.eval, hv29]
    · simp [rcSymFin.res, RegFile.get, E.eval, hv30]
    · intro r hr; rw [MachineState.getReg_setPC]; exact hregAll r hr
    · intro a ha; rw [MachineState.getMem_setPC, SymState.memEq_of_nil rcMemNilFin]; exact (hmemPre.trans hvMem) a ha
    · simp [ExecCost.add, rcSym0.res, rcSymSetup.res, rcSymInitW0.res, rcSymFin.res]; omega
    · simp [ExecCost.add, rcSym0.res, rcSymSetup.res, rcSymInitW0.res, rcSymFin.res]; omega
    · simp [ExecCost.add]
    · simp [ExecCost.add]

end ShrincsGolfCandidate.S2769.Machine
