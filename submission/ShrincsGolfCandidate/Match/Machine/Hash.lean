import ShrincsGolfCandidate.Match.Machine.Defs

/-! # Hash routines of `core.s` with radices 136 and 146: `hout_nodem`, `run_chain`. From `LeafHashSpecs.lean` of 2,790 -/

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

def houtNodeChainClob : List Reg := [.x5, .x6, .x7, .x10, .x11, .x12, .x13]
private def hnc1Blk : List (BitVec 32) := CODE_hout_node_c1.take 10
shrincs_block hnc1Sym := symRun {} hnc1Blk 0x1000#64 20
private theorem hnc1Indep : allPcIndep hnc1Blk = true := rfl
private theorem hnc1Pres : regFilePreserved houtNodeChainClob hnc1Sym.res.st.regs = true := rfl
private theorem hnc1MemNil : hnc1Sym.res.st.mem = [] := rfl

theorem houtNodeChain_spec {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_hout_node_c1) (s : MachineState) (hpc : s.pc = base)
    (hgp : s.getReg .x3 = 0x1000#64)
    (ans : BitVec 256)
    (hm0 : s.getMem ADDR_HOUT = ans.extractLsb' 0 64)
    (hm8 : s.getMem (ADDR_HOUT + 8#64) = ans.extractLsb' 64 64)
    (hm16 : s.getMem (ADDR_HOUT + 16#64) = ans.extractLsb' 128 64) :
    ∃ t : MachineState,
      Steps image s 11 14 t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10 = nodeLo0 (chainNodeOf ans) ∧
      t.getReg .x11 = nodeLo1 (chainNodeOf ans) ∧
      t.getReg .x12 = BitVec.ofNat 64 (nodeHiBit (chainNodeOf ans)) ∧
      RegsPreserved houtNodeChainClob s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have hsub : CodeAt image base hnc1Blk := by
    simpa [hnc1Blk] using CodeAt.sub hcode 0 10 (by decide)
  have hobl : hnc1Sym.res.obligs s := by
    simp only [Result.obligs, hnc1Sym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hgp]; decide
  have hst := symRun_reloc hnc1Sym hnc1Indep hsub s hpc hobl
  set u := hnc1Sym.res.st.toState s (hnc1Sym.res.pc.eval s + (base - 0x1000#64)) with hu
  have hupc : u.pc = base + BitVec.ofNat 64 (4 * 10) := by
    simp only [hu, SymState.toState_pc, hnc1Sym.res, E.eval]; exact bv_reloc_eq base _ _ rfl
  have hret := Steps.of_ret hcode 10 rfl u hupc
  have hregs : RegsPreserved houtNodeChainClob s u := SymState.regsPreserved hnc1Pres s _
  obtain ⟨hp0, hp1, hp2⟩ := chainNodeOf_parts ans
  refine ⟨_, Steps.of_eq (hst.trans hret) rfl rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change u.getReg .x1 &&& ~~~1#64 = _; rw [hregs .x1 (by decide)]
  · simp [hu, hnc1Sym.res, RegFile.get, E.eval, BinOp.eval, hgp, ADDR_HOUT, hm0, hp0]
  · simp only [MachineState.getReg_setPC, hu, SymState.toState_getReg, hnc1Sym.res, RegFile.get,
      E.eval, BinOp.eval, hgp]
    change (((s.getMem (ADDR_HOUT + 8#64) <<< 7) >>> 7) |||
      ((rv64_remu (s.getMem (ADDR_HOUT + 16#64)) 136#64) <<< 57)) = _
    rw [hm8, hm16]; exact hp1.symm
  · simp only [MachineState.getReg_setPC, hu, SymState.toState_getReg, hnc1Sym.res, RegFile.get,
      E.eval, BinOp.eval, hgp]
    change (rv64_remu (s.getMem (ADDR_HOUT + 16#64)) 136#64) >>> 7 = _
    rw [hm16]; exact hp2.symm
  · intro r hr; rw [MachineState.getReg_setPC]; exact hregs r hr
  · intro a; rw [MachineState.getMem_setPC]; exact SymState.memEq_of_nil hnc1MemNil s _ a

/-! ### 2. `hout_nodem` (12 insns: 11 body + 1 `ret`) -/

private def hnmBlk : List (BitVec 32) := CODE_hout_nodem.take 10
shrincs_block hnmSym := symRun {} hnmBlk 0x1000#64 20
private theorem hnmIndep : allPcIndep hnmBlk = true := rfl
private theorem hnmPres : regFilePreserved houtNodeC1Clob hnmSym.res.st.regs = true := rfl
private theorem hnmMemNil : hnmSym.res.st.mem = [] := rfl

theorem houtNodeM_spec {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_hout_nodem) (s : MachineState) (hpc : s.pc = base)
    (hgp : s.getReg .x3 = 0x1000#64)
    (ans : BitVec 256)
    (hm0 : s.getMem ADDR_HOUT = ans.extractLsb' 0 64)
    (hm8 : s.getMem (ADDR_HOUT + 8#64) = ans.extractLsb' 64 64)
    (hm16 : s.getMem (ADDR_HOUT + 16#64) = ans.extractLsb' 128 64) :
    ∃ t : MachineState,
      Steps image s 11 14 t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10 = nodeLo0 (merkleNodeOf ans) ∧
      t.getReg .x11 = nodeLo1 (merkleNodeOf ans) ∧
      t.getReg .x12 = BitVec.ofNat 64 (nodeHiBit (merkleNodeOf ans)) ∧
      RegsPreserved houtNodeC1Clob s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have hsub : CodeAt image base hnmBlk := by
    simpa [hnmBlk] using CodeAt.sub hcode 0 10 (by decide)
  have hobl : hnmSym.res.obligs s := by
    simp only [Result.obligs, hnmSym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hgp]; decide
  have hst := symRun_reloc hnmSym hnmIndep hsub s hpc hobl
  set u := hnmSym.res.st.toState s (hnmSym.res.pc.eval s + (base - 0x1000#64)) with hu
  have hupc : u.pc = base + BitVec.ofNat 64 (4 * 10) := by
    simp only [hu, SymState.toState_pc, hnmSym.res, E.eval]; exact bv_reloc_eq base _ _ rfl
  have hret := Steps.of_ret hcode 10 rfl u hupc
  have hregs : RegsPreserved houtNodeC1Clob s u := SymState.regsPreserved hnmPres s _
  obtain ⟨hp0, hp1, hp2⟩ := merkleNodeOf_parts ans
  refine ⟨_, Steps.of_eq (hst.trans hret) rfl rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change u.getReg .x1 &&& ~~~1#64 = _; rw [hregs .x1 (by decide)]
  · simp [hu, hnmSym.res, RegFile.get, E.eval, BinOp.eval, hgp, ADDR_HOUT, hm0, hp0]
  · simp only [MachineState.getReg_setPC, hu, SymState.toState_getReg, hnmSym.res, RegFile.get,
      E.eval, BinOp.eval, hgp]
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

private def hmmBlk : List (BitVec 32) := CODE_hash_merge_m.take 16
shrincs_block hmmSym := symRun {} hmmBlk 0x1000#64 24
private theorem hmmIndep : allPcIndep hmmBlk = true := rfl
private theorem hmmPres : regFilePreserved hashMergeMClob hmmSym.res.st.regs = true := rfl


/-- `hashMergeM_spec` with any step field. -/
theorem hashMergeN_spec {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_hash_merge_m) (s : MachineState) (hpc : s.pc = base)
    (hgp : s.getReg .x3 = 0x1000#64)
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
    SimRun image s (hQuery q) 18
      (fun t ans c =>
        t.pc = s.getReg .x1 &&& ~~~1#64 ∧
        t.getMem ADDR_HOUT = ans.extractLsb' 0 64 ∧
        t.getMem (ADDR_HOUT + 8#64) = ans.extractLsb' 64 64 ∧
        t.getMem (ADDR_HOUT + 16#64) = ans.extractLsb' 128 64 ∧
        t.getMem (ADDR_HOUT + 24#64) = ans.extractLsb' 192 64 ∧
        RegsPreserved hashMergeMClob s t ∧
        MemEqOutside hashBufRange s t ∧
        c = ⟨18, 17 + ORACLE_QUERY_RISCV_CYCLES, 1, 1⟩) := by
  intro q
  have hsub : CodeAt image base hmmBlk := by
    simpa [hmmBlk] using CodeAt.sub hcode 0 16 (by decide)
  have hobl : hmmSym.res.obligs s := by
    simp only [Result.obligs, hmmSym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hgp]; decide
  have hst1 := symRun_reloc hmmSym hmmIndep hsub s hpc hobl
  set u := hmmSym.res.st.toState s (hmmSym.res.pc.eval s + (base - 0x1000#64)) with hu
  have hupc : u.pc = base + BitVec.ofNat 64 (4 * 16) := by
    simp only [hu, SymState.toState_pc, hmmSym.res, E.eval]; exact bv_reloc_eq base _ _ rfl
  have hregs1 : RegsPreserved hashMergeMClob s u := SymState.regsPreserved hmmPres s _
  have hmem1 : MemEqOutside hashBufRange s u := by
    apply SymState.memEqOutside s _
    intro kv hkv a ha
    have h0 := ha (0x1000, 0x1060) (by simp [hashBufRange])
    simp only [hmmSym.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (intro heq; have := congrArg BitVec.toNat heq; simp [Addr.eval, E.eval, hgp] at this; omega)
  have hf_ec : fetch image u = some (.base .ECALL) := by
    rw [CodeAt.fetch_at hcode 16 0x00000073#32 rfl u hupc, decode_ecall]
  have hu5 : u.getReg .x5 = 0#64 := by simp [hu, hmmSym.res, RegFile.get, E.eval]
  have hu10 : u.getReg .x10 = ADDR_HBUF := by simp [hu, hmmSym.res, RegFile.get, E.eval, hgp, ADDR_HBUF]
  have hu11 : u.getReg .x11 = 64#64 := by simp [hu, hmmSym.res, RegFile.get, E.eval]
  have hu12 : u.getReg .x12 = ADDR_HOUT := by simp [hu, hmmSym.res, RegFile.get, E.eval, BinOp.eval, hgp, ADDR_HOUT]
  have hv : hashArgumentsValid u = true :=
    hashArgumentsValid_of u ADDR_HBUF ADDR_HOUT 1 hu10 hu11 hu12 le_rfl (by decide) (by decide) (by decide) (by decide)
  have hq : hashInput u = q := by
    unfold q wireCircuit
    apply hashInput_eq_mkQuery u ADDR_HBUF 1 le_rfl _ hu10 hu11 (by decide) (by decide)
    intro j hj
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [show BitVec.ofNat 64 (8 * 0) = 0#64 from rfl, BitVec.add_zero, ↓reduceIte,
        hu, SymState.toState_getMem, hmmSym.res, memEval, Addr.eval, E.eval, BinOp.eval, hgp,
        ADDR_HBUF, ha0, ha4, ha7]
      exact packHdr0_or_pair_hiN kind layer idx1 idx2 step l r
    · simp [hu, SymState.toState_getMem, hmmSym.res, memEval, Addr.eval, E.eval, hgp, ADDR_HBUF, ha1]
    · simp [hu, SymState.toState_getMem, hmmSym.res, memEval, Addr.eval, E.eval, hgp, ADDR_HBUF, ha2, nodesPayloadWord]
    · simp [hu, SymState.toState_getMem, hmmSym.res, memEval, Addr.eval, E.eval, hgp, ADDR_HBUF, ha3, nodesPayloadWord]
    · simp [hu, SymState.toState_getMem, hmmSym.res, memEval, Addr.eval, E.eval, hgp, ADDR_HBUF, ha5, nodesPayloadWord]
    · simp [hu, SymState.toState_getMem, hmmSym.res, memEval, Addr.eval, E.eval, hgp, ADDR_HBUF, ha6, nodesPayloadWord]
    · simp [hu, SymState.toState_getMem, hmmSym.res, memEval, Addr.eval, E.eval, hgp, ADDR_HBUF, nodesPayloadWord]
    · simp [hu, SymState.toState_getMem, hmmSym.res, memEval, Addr.eval, E.eval, hgp, ADDR_HBUF, nodesPayloadWord]
  have hhash := SimRun.of_hash hf_ec hu5 hv hq
  have hcomb := (SimRun.steps_then hst1 hhash).then_steps
    (f := fun t => t.setPC (t.getReg .x1 &&& ~~~1#64)) (k := 1) (cyc := 1) (fun t ans c hP _ => by
      obtain ⟨c', ⟨rfl, _⟩, _, _⟩ := hP
      have hpc2 : (writeHash u ans).pc = base + BitVec.ofNat 64 (4 * 17) := by
        rw [writeHash_pc, hupc, BitVec.add_assoc]; rfl
      exact Steps.of_ret hcode 17 rfl (writeHash u ans) hpc2)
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

theorem hashMergeM_spec {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_hash_merge_m) (s : MachineState) (hpc : s.pc = base)
    (hgp : s.getReg .x3 = 0x1000#64)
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
    SimRun image s (hQuery q) 18
      (fun t ans c =>
        t.pc = s.getReg .x1 &&& ~~~1#64 ∧
        t.getMem ADDR_HOUT = ans.extractLsb' 0 64 ∧
        t.getMem (ADDR_HOUT + 8#64) = ans.extractLsb' 64 64 ∧
        t.getMem (ADDR_HOUT + 16#64) = ans.extractLsb' 128 64 ∧
        t.getMem (ADDR_HOUT + 24#64) = ans.extractLsb' 192 64 ∧
        RegsPreserved hashMergeMClob s t ∧
        MemEqOutside hashBufRange s t ∧
        c = ⟨18, 17 + ORACLE_QUERY_RISCV_CYCLES, 1, 1⟩) :=
  hashMergeN_spec hcode s hpc hgp kind layer word1 idx1 idx2 0 l r ha0 ha1 ha2 ha3 ha4 ha5 ha6 ha7

theorem hashMergeM_spec_buf {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_hash_merge_m) (s : MachineState) (hpc : s.pc = base)
    (hgp : s.getReg .x3 = 0x1000#64)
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
    SimRun image s (hQuery q) 18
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
        c = ⟨18, 17 + ORACLE_QUERY_RISCV_CYCLES, 1, 1⟩) := by
  intro q
  have hsub : CodeAt image base hmmBlk := by
    simpa [hmmBlk] using CodeAt.sub hcode 0 16 (by decide)
  have hobl : hmmSym.res.obligs s := by
    simp only [Result.obligs, hmmSym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hgp]; decide
  have hst1 := symRun_reloc hmmSym hmmIndep hsub s hpc hobl
  set u := hmmSym.res.st.toState s (hmmSym.res.pc.eval s + (base - 0x1000#64)) with hu
  have hupc : u.pc = base + BitVec.ofNat 64 (4 * 16) := by
    simp only [hu, SymState.toState_pc, hmmSym.res, E.eval]; exact bv_reloc_eq base _ _ rfl
  have hregs1 : RegsPreserved hashMergeMClob s u := SymState.regsPreserved hmmPres s _
  have hmem1 : MemEqOutside hashBufRange s u := by
    apply SymState.memEqOutside s _
    intro kv hkv a ha
    have h0 := ha (0x1000, 0x1060) (by simp [hashBufRange])
    simp only [hmmSym.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (intro heq; have := congrArg BitVec.toNat heq; simp [Addr.eval, E.eval, hgp] at this; omega)
  have hf_ec : fetch image u = some (.base .ECALL) := by
    rw [CodeAt.fetch_at hcode 16 0x00000073#32 rfl u hupc, decode_ecall]
  have hu5 : u.getReg .x5 = 0#64 := by simp [hu, hmmSym.res, RegFile.get, E.eval]
  have hu10 : u.getReg .x10 = ADDR_HBUF := by simp [hu, hmmSym.res, RegFile.get, E.eval, hgp, ADDR_HBUF]
  have hu11 : u.getReg .x11 = 64#64 := by simp [hu, hmmSym.res, RegFile.get, E.eval]
  have hu12 : u.getReg .x12 = ADDR_HOUT := by simp [hu, hmmSym.res, RegFile.get, E.eval, BinOp.eval, hgp, ADDR_HOUT]
  have hv : hashArgumentsValid u = true :=
    hashArgumentsValid_of u ADDR_HBUF ADDR_HOUT 1 hu10 hu11 hu12 le_rfl (by decide) (by decide) (by decide) (by decide)
  have hum0 : u.getMem ADDR_HBUF = packHdr0 0 kind layer idx1 idx2 0 (hiMaskOf [l, r]) := by
    simp only [hu, SymState.toState_getMem, hmmSym.res, memEval, Addr.eval, E.eval, BinOp.eval, hgp,
      ADDR_HBUF, ha0, ha4, ha7]
    exact packHdr0_or_pair_hiN kind layer idx1 idx2 0 l r
  have hum8 : u.getMem (ADDR_HBUF + 8#64) = BitVec.ofNat 64 word1 := by
    simp [hu, SymState.toState_getMem, hmmSym.res, memEval, Addr.eval, E.eval, hgp, ADDR_HBUF, ha1]
  have hq : hashInput u = q := by
    unfold q wireCircuit
    apply hashInput_eq_mkQuery u ADDR_HBUF 1 le_rfl _ hu10 hu11 (by decide) (by decide)
    intro j hj
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simpa [show BitVec.ofNat 64 (8 * 0) = 0#64 from rfl] using hum0
    · simpa using hum8
    · simp [hu, SymState.toState_getMem, hmmSym.res, memEval, Addr.eval, E.eval, hgp, ADDR_HBUF, ha2, nodesPayloadWord]
    · simp [hu, SymState.toState_getMem, hmmSym.res, memEval, Addr.eval, E.eval, hgp, ADDR_HBUF, ha3, nodesPayloadWord]
    · simp [hu, SymState.toState_getMem, hmmSym.res, memEval, Addr.eval, E.eval, hgp, ADDR_HBUF, ha5, nodesPayloadWord]
    · simp [hu, SymState.toState_getMem, hmmSym.res, memEval, Addr.eval, E.eval, hgp, ADDR_HBUF, ha6, nodesPayloadWord]
    · simp [hu, SymState.toState_getMem, hmmSym.res, memEval, Addr.eval, E.eval, hgp, ADDR_HBUF, nodesPayloadWord]
    · simp [hu, SymState.toState_getMem, hmmSym.res, memEval, Addr.eval, E.eval, hgp, ADDR_HBUF, nodesPayloadWord]
  have hhash := SimRun.of_hash hf_ec hu5 hv hq
  have hcomb := (SimRun.steps_then hst1 hhash).then_steps
    (f := fun t => t.setPC (t.getReg .x1 &&& ~~~1#64)) (k := 1) (cyc := 1) (fun t ans c hP _ => by
      obtain ⟨c', ⟨rfl, _⟩, _, _⟩ := hP
      have hpc2 : (writeHash u ans).pc = base + BitVec.ofNat 64 (4 * 17) := by
        rw [writeHash_pc, hupc, BitVec.add_assoc]; rfl
      exact Steps.of_ret hcode 17 rfl (writeHash u ans) hpc2)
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
  · rw [MachineState.getMem_setPC, writeHash_getMem_ne u ans ADDR_HBUF]
    · exact hum0
    all_goals (rw [hu12]; decide)
  · rw [MachineState.getMem_setPC, writeHash_getMem_ne u ans (ADDR_HBUF + 8#64)]
    · exact hum8
    all_goals (rw [hu12]; decide)
  · simp [ExecCost.add, q, wireCircuit, mkQuery_blocks]; decide

/-! ### Generic `jal` / `jr` single-step helpers and `hash64_go` (`CODE_hash_merge_m.drop 12`) -/

theorem Steps.of_jal {image : Image} {s : MachineState} {rd : Reg} {off : BitVec 21}
    (hf : fetch image s = some (.base (.JAL rd off))) :
    Steps image s 1 1 ((s.setReg rd (s.pc + 4#64)).setPC (s.pc + signExtend21 off)) := by
  have hs : ordinaryStep s (.base (.JAL rd off)) =
      some ((s.setReg rd (s.pc + 4#64)).setPC (s.pc + signExtend21 off)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr]
  exact Steps.step hf hs (Steps.refl _)

theorem Steps.of_jr {image : Image} {s : MachineState} {rs1 : Reg}
    (hf : fetch image s = some (.base (.JALR .x0 rs1 0#12))) :
    Steps image s 1 1 (s.setPC (s.getReg rs1 &&& ~~~1#64)) := by
  have hs : ordinaryStep s (.base (.JALR .x0 rs1 0#12)) =
      some (s.setPC (s.getReg rs1 &&& ~~~1#64)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr,
      MachineState.setReg, signExtend12]
  exact Steps.step hf hs (Steps.refl _)

def hash64GoClob : List Reg := [.x5, .x10, .x11, .x12]
private def h64Blk : List (BitVec 32) := (CODE_hash_merge_m.drop 12).take 4
shrincs_block h64Sym := symRun {} h64Blk 0x1000#64 8
private theorem h64Indep : allPcIndep h64Blk = true := rfl
private theorem h64Pres : regFilePreserved hash64GoClob h64Sym.res.st.regs = true := rfl
private theorem h64MemNil : h64Sym.res.st.mem = [] := rfl

theorem hash64Go_spec {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_hash_merge_m) (s : MachineState)
    (hpc : s.pc = base + BitVec.ofNat 64 (4 * 12))
    (hgp : s.getReg .x3 = 0x1000#64)
    (w : Nat → Word)
    (hw : ∀ j < 8, s.getMem (ADDR_HBUF + BitVec.ofNat 64 (8 * j)) = w j) :
    SimRun image s (hQuery (mkQuery 1 le_rfl w)) 6
      (fun t ans c =>
        t.pc = s.getReg .x1 &&& ~~~1#64 ∧
        t.getReg .x5 = 0#64 ∧ t.getReg .x10 = ADDR_HBUF ∧ t.getReg .x11 = 64#64 ∧ t.getReg .x12 = ADDR_HOUT ∧
        t.getMem ADDR_HOUT = ans.extractLsb' 0 64 ∧
        t.getMem (ADDR_HOUT + 8#64) = ans.extractLsb' 64 64 ∧
        t.getMem (ADDR_HOUT + 16#64) = ans.extractLsb' 128 64 ∧
        t.getMem (ADDR_HOUT + 24#64) = ans.extractLsb' 192 64 ∧
        RegsPreserved hash64GoClob s t ∧
        MemEqOutside [(0x1040, 0x1060)] s t ∧
        c = ⟨6, 5 + ORACLE_QUERY_RISCV_CYCLES, 1, 1⟩) := by
  have hsub : CodeAt image (base + BitVec.ofNat 64 (4 * 12)) h64Blk := by
    simpa [h64Blk] using CodeAt.sub hcode 12 4 (by decide)
  have hst := symRun_reloc h64Sym h64Indep hsub s hpc (by simp [Result.obligs, h64Sym.res, Oblig.all])
  set u := h64Sym.res.st.toState s (h64Sym.res.pc.eval s + ((base + BitVec.ofNat 64 (4 * 12)) - 0x1000#64)) with hu
  have hupc : u.pc = base + BitVec.ofNat 64 (4 * 16) := by
    simp only [hu, SymState.toState_pc, h64Sym.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
  have hf_ec : fetch image u = some (.base .ECALL) := by
    rw [CodeAt.fetch_at hcode 16 0x00000073#32 rfl u hupc, decode_ecall]
  have hu5 : u.getReg .x5 = 0#64 := by simp [hu, h64Sym.res, RegFile.get, E.eval]
  have hu10 : u.getReg .x10 = ADDR_HBUF := by simp [hu, h64Sym.res, RegFile.get, E.eval, hgp, ADDR_HBUF]
  have hu11 : u.getReg .x11 = 64#64 := by simp [hu, h64Sym.res, RegFile.get, E.eval]
  have hu12 : u.getReg .x12 = ADDR_HOUT := by simp [hu, h64Sym.res, RegFile.get, E.eval, BinOp.eval, hgp, ADDR_HOUT]
  have hv : hashArgumentsValid u = true :=
    hashArgumentsValid_of u ADDR_HBUF ADDR_HOUT 1 hu10 hu11 hu12 le_rfl (by decide) (by decide) (by decide) (by decide)
  have hq' : hashInput u = mkQuery 1 le_rfl w := by
    apply hashInput_eq_mkQuery u ADDR_HBUF 1 le_rfl w hu10 hu11 (by decide) (by decide)
    intro j hj; rw [SymState.memEq_of_nil h64MemNil s _]; exact hw j hj
  have hhash := SimRun.of_hash hf_ec hu5 hv hq'
  have hcomb := (SimRun.steps_then hst hhash).then_steps
    (f := fun t => t.setPC (t.getReg .x1 &&& ~~~1#64)) (k := 1) (cyc := 1) (fun t ans c hP _ => by
      obtain ⟨c', ⟨rfl, _⟩, _, _⟩ := hP
      have hpc2 : (writeHash u ans).pc = base + BitVec.ofNat 64 (4 * 17) := by
        rw [writeHash_pc, hupc, BitVec.add_assoc]; rfl
      exact Steps.of_ret hcode 17 rfl (writeHash u ans) hpc2)
  have hst4 : h64Sym.res.steps = 4 := rfl
  have hcy4 : h64Sym.res.cycles = 4 := rfl
  refine hcomb.conseq (by rw [hst4]) ?_
  rintro t ans c ⟨v, c1, ⟨c2, ⟨rfl, rfl⟩, _, rfl⟩, _, rfl, rfl⟩ _
  have hw' := writeHash_getMem_words u ans; rw [hu12] at hw'
  have hregs : RegsPreserved hash64GoClob s u := SymState.regsPreserved h64Pres s _
  have hreg1 : RegsPreserved hash64GoClob s (writeHash u ans) :=
    hregs.trans (writeHash_regsPreserved hash64GoClob u ans) (fun _ h => h) (fun _ h => h)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change (writeHash u ans).getReg .x1 &&& ~~~1#64 = _; rw [hreg1 .x1 (by decide)]
  · rw [MachineState.getReg_setPC, writeHash_getReg, hu5]
  · rw [MachineState.getReg_setPC, writeHash_getReg, hu10]
  · rw [MachineState.getReg_setPC, writeHash_getReg, hu11]
  · rw [MachineState.getReg_setPC, writeHash_getReg, hu12]
  · rw [MachineState.getMem_setPC]; exact hw'.1
  · rw [MachineState.getMem_setPC]; exact hw'.2.1
  · rw [MachineState.getMem_setPC]; exact hw'.2.2.1
  · rw [MachineState.getMem_setPC]; exact hw'.2.2.2
  · intro r hr; rw [MachineState.getReg_setPC]; exact hreg1 r hr
  · intro a ha
    have h0 := ha (0x1040, 0x1060) (by simp)
    rw [MachineState.getMem_setPC, writeHash_getMem_ne u ans a]
    · exact SymState.memEq_of_nil h64MemNil s _ a
    all_goals (rw [hu12]; intro heq; have := congrArg BitVec.toNat heq; simp [ADDR_HOUT] at this; omega)
  · simp [ExecCost.add, hst4, hcy4, mkQuery_blocks]; omega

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

private def rcBlk0       : List (BitVec 32) := CODE_run_chain.take 1
private def rcBlkSetup   : List (BitVec 32) := (CODE_run_chain.drop 1).take 14
private def rcBlkChk7    : List (BitVec 32) := (CODE_run_chain.drop 15).take 1
private def rcBlkSet241  : List (BitVec 32) := (CODE_run_chain.drop 16).take 1
private def rcBlkInitW0  : List (BitVec 32) := (CODE_run_chain.drop 17).take 4
private def rcBlkPre     : List (BitVec 32) := (CODE_run_chain.drop 21).take 3
private def rcBlkTail    : List (BitVec 32) := (CODE_run_chain.drop 25).take 3
private def rcBlkFin     : List (BitVec 32) := (CODE_run_chain.drop 28).take 3
private def rcBlkCorePre : List (BitVec 32) := (CODE_run_chain.drop 32).take 2
private def rcBlkCorePost : List (BitVec 32) := (CODE_run_chain.drop 35).take 10

shrincs_block rcSym0        := symRun {} rcBlk0        0x1000#64 4
shrincs_block rcSymSetup    := symRun {} rcBlkSetup    0x1000#64 20
shrincs_block rcSymChk7     := symRun {} rcBlkChk7     0x1000#64 4
shrincs_block rcSymSet241   := symRun {} rcBlkSet241   0x1000#64 4
shrincs_block rcSymInitW0   := symRun {} rcBlkInitW0   0x1000#64 8
shrincs_block rcSymPre      := symRun {} rcBlkPre      0x1000#64 8
shrincs_block rcSymTail     := symRun {} rcBlkTail     0x1000#64 8
shrincs_block rcSymFin      := symRun {} rcBlkFin      0x1000#64 8
shrincs_block rcSymCorePre  := symRun {} rcBlkCorePre  0x1000#64 8
shrincs_block rcSymCorePost := symRun {} rcBlkCorePost 0x1000#64 20

private theorem rcIndep0        : allPcIndep rcBlk0        = true := rfl
private theorem rcIndepSetup    : allPcIndep rcBlkSetup    = true := rfl
private theorem rcIndepChk7     : allPcIndep rcBlkChk7     = true := rfl
private theorem rcIndepSet241   : allPcIndep rcBlkSet241   = true := rfl
private theorem rcIndepInitW0   : allPcIndep rcBlkInitW0   = true := rfl
private theorem rcIndepPre      : allPcIndep rcBlkPre      = true := rfl
private theorem rcIndepTail     : allPcIndep rcBlkTail     = true := rfl
private theorem rcIndepFin      : allPcIndep rcBlkFin      = true := rfl
private theorem rcIndepCorePre  : allPcIndep rcBlkCorePre  = true := rfl
private theorem rcIndepCorePost : allPcIndep rcBlkCorePost = true := rfl

def chainCoreClob : List Reg := [.x14, .x28, .x29, .x30, .x31]
def runChainClob : List Reg := [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x16, .x17, .x28, .x29, .x30, .x31]
private theorem rcPres0        : regFilePreserved runChainClob rcSym0.res.st.regs      = true := rfl
private theorem rcPres0All     : regFilePreserved []           rcSym0.res.st.regs      = true := rfl
private theorem rcPresSetup    : regFilePreserved runChainClob rcSymSetup.res.st.regs  = true := rfl
private theorem rcPresChk7     : regFilePreserved runChainClob rcSymChk7.res.st.regs   = true := rfl
private theorem rcPresChk7All  : regFilePreserved []           rcSymChk7.res.st.regs   = true := rfl
private theorem rcPresSet241   : regFilePreserved runChainClob rcSymSet241.res.st.regs = true := rfl
private theorem rcPresSet241Only : regFilePreserved [.x14]     rcSymSet241.res.st.regs = true := rfl
private theorem rcPresInitW0   : regFilePreserved runChainClob rcSymInitW0.res.st.regs = true := rfl
private theorem rcPresPre      : regFilePreserved runChainClob rcSymPre.res.st.regs    = true := rfl
private theorem rcPresTail     : regFilePreserved runChainClob rcSymTail.res.st.regs   = true := rfl
private theorem rcPresFin      : regFilePreserved runChainClob rcSymFin.res.st.regs    = true := rfl
private theorem rcPresCorePre  : regFilePreserved []           rcSymCorePre.res.st.regs = true := rfl
private theorem rcPresCorePost : regFilePreserved chainCoreClob rcSymCorePost.res.st.regs = true := rfl
private theorem rcMemNil0        : rcSym0.res.st.mem        = [] := rfl
private theorem rcMemNilChk7     : rcSymChk7.res.st.mem     = [] := rfl
private theorem rcMemNilSet241   : rcSymSet241.res.st.mem   = [] := rfl
private theorem rcMemNilInitW0   : rcSymInitW0.res.st.mem   = [] := rfl
private theorem rcMemNilTail     : rcSymTail.res.st.mem     = [] := rfl
private theorem rcMemNilFin      : rcSymFin.res.st.mem      = [] := rfl
private theorem rcMemNilCorePost : rcSymCorePost.res.st.mem = [] := rfl

private theorem decode_jr_x6 : decodeInstruction 0x00030067#32 = some (.base (.JALR .x0 .x6 0#12)) := rfl
private theorem decode_jal_x6_32 : decodeInstruction 0x0200036f#32 = some (.base (.JAL .x6 32#21)) := rfl

/-- Shared 14-word hash+reduce core (`CODE_run_chain.drop 32`), returning via `jr x6`. -/
theorem chainCore_spec {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_run_chain) (s : MachineState)
    (hpc : s.pc = base + BitVec.ofNat 64 (4 * 32))
    (buf : Word) (hbuf_al : buf.toNat % 8 = 0) (hbuf_hi : buf.toNat + 64 ≤ MEMORY_BYTES)
    (hx5 : s.getReg .x5 = 0#64)
    (hx10 : s.getReg .x10 = buf)
    (hx11 : s.getReg .x11 = 64#64)
    (hx12 : s.getReg .x12 = ADDR_HOUT)
    (useStep1 : Bool) (hx14 : s.getReg .x14 = BitVec.ofNat 64 (if useStep1 then HI_1 else HI_A))
    (w : Nat → Word)
    (hq : ∀ j < 8,
      (if j = 2 then s.getReg .x28 else if j = 3 then s.getReg .x29 else s.getMem (buf + BitVec.ofNat 64 (8 * j))) = w j) :
    SimRun image s (hQuery (mkQuery 1 le_rfl w)) 14
      (fun t ans c =>
        let res := if useStep1 then step1NodeOf ans else chainNodeOf ans
        t.pc = s.getReg .x6 &&& ~~~1#64 ∧
        t.getReg .x14 = 136#64 ∧
        t.getReg .x28 = nodeLo0 res ∧
        t.getReg .x29 = nodeLo1 res ∧
        t.getReg .x30 = BitVec.ofNat 64 (nodeHiBit res) ∧
        RegsPreserved chainCoreClob s t ∧
        (∀ a : Word, a ≠ buf + 16#64 → a ≠ buf + 24#64 →
          a ≠ ADDR_HOUT → a ≠ ADDR_HOUT + 8#64 → a ≠ ADDR_HOUT + 16#64 → a ≠ ADDR_HOUT + 24#64 →
          t.getMem a = s.getMem a) ∧
        c = ⟨14, 16 + ORACLE_QUERY_RISCV_CYCLES, 1, 1⟩) := by
  have hsubPre : CodeAt image (base + BitVec.ofNat 64 (4 * 32)) rcBlkCorePre := by
    simpa [rcBlkCorePre] using CodeAt.sub hcode 32 2 (by decide)
  have hMB : MEMORY_BYTES = 2 ^ 24 := rfl
  rw [hMB] at hbuf_hi
  have hlt16 : buf.toNat + 16 < 2 ^ 64 := by omega
  have hlt24 : buf.toNat + 24 < 2 ^ 64 := by omega
  have hmem_v16 : accessValid (buf + 16#64) 8 = true := by
    apply accessValid_of_nat
    · rw [BitVec.toNat_add, show (16#64 : Word).toNat = 16 from rfl, Nat.mod_eq_of_lt hlt16, hMB]; omega
    · rw [BitVec.toNat_add, show (16#64 : Word).toNat = 16 from rfl, Nat.mod_eq_of_lt hlt16]; omega
  have hmem_v24 : accessValid (buf + 24#64) 8 = true := by
    apply accessValid_of_nat
    · rw [BitVec.toNat_add, show (24#64 : Word).toNat = 24 from rfl, Nat.mod_eq_of_lt hlt24, hMB]; omega
    · rw [BitVec.toNat_add, show (24#64 : Word).toNat = 24 from rfl, Nat.mod_eq_of_lt hlt24]; omega
  have hoblPre : rcSymCorePre.res.obligs s := by
    simp only [Result.obligs, rcSymCorePre.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hx10, hmem_v16, hmem_v24, and_self]
  have hstPre := symRun_reloc rcSymCorePre rcIndepCorePre hsubPre s hpc hoblPre
  set u1 := rcSymCorePre.res.st.toState s (rcSymCorePre.res.pc.eval s + ((base + BitVec.ofNat 64 (4 * 32)) - 0x1000#64)) with hu1
  have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 34) := by
    simp only [hu1, SymState.toState_pc, rcSymCorePre.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
  have hu1_regs : ∀ r, u1.getReg r = s.getReg r := fun r => SymState.regsPreserved rcPresCorePre s _ r (by simp)
  have hf_ec : fetch image u1 = some (.base .ECALL) := by
    rw [CodeAt.fetch_at hcode 34 0x00000073#32 rfl u1 hu1pc, decode_ecall]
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
    simp only [hu1, SymState.toState_getMem, rcSymCorePre.res, memEval, Addr.eval, E.eval, hx10]
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [if_neg (hne 0 3 (by omega) (by omega) (by omega)), if_neg (hne 0 2 (by omega) (by omega) (by omega))]; rfl
    · rw [if_neg (hne 1 3 (by omega) (by omega) (by omega)), if_neg (hne 1 2 (by omega) (by omega) (by omega))]; rfl
    · rw [if_neg (hne 2 3 (by omega) (by omega) (by omega)), if_pos rfl]; rfl
    · rw [if_pos rfl]; rfl
    · rw [if_neg (hne 4 3 (by omega) (by omega) (by omega)), if_neg (hne 4 2 (by omega) (by omega) (by omega))]; rfl
    · rw [if_neg (hne 5 3 (by omega) (by omega) (by omega)), if_neg (hne 5 2 (by omega) (by omega) (by omega))]; rfl
    · rw [if_neg (hne 6 3 (by omega) (by omega) (by omega)), if_neg (hne 6 2 (by omega) (by omega) (by omega))]; rfl
    · rw [if_neg (hne 7 3 (by omega) (by omega) (by omega)), if_neg (hne 7 2 (by omega) (by omega) (by omega))]; rfl
  have hhash := SimRun.of_hash hf_ec (by rw [hu1_regs, hx5]) hv hq_u1
  have hsubPost : CodeAt image (base + BitVec.ofNat 64 (4 * 35)) rcBlkCorePost := by
    simpa [rcBlkCorePost] using CodeAt.sub hcode 35 10 (by decide)
  have hcomb := (SimRun.steps_then hstPre hhash).then_steps
    (f := fun t =>
      let w := rcSymCorePost.res.st.toState t (rcSymCorePost.res.pc.eval t + ((base + BitVec.ofNat 64 (4 * 35)) - 0x1000#64))
      w.setPC (w.getReg .x6 &&& ~~~1#64))
    (k := rcSymCorePost.res.steps + 1) (cyc := rcSymCorePost.res.cycles + 1) (fun t ans c hP _ => by
      obtain ⟨c', ⟨rfl, _⟩, _, _⟩ := hP
      have hpc2 : (writeHash u1 ans).pc = base + BitVec.ofNat 64 (4 * 35) := by
        rw [writeHash_pc, hu1pc, BitVec.add_assoc]; rfl
      have hoblPost : rcSymCorePost.res.obligs (writeHash u1 ans) := by
        simp [Result.obligs, rcSymCorePost.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hu1_regs, hx12, ADDR_HOUT]; decide
      have hstPost := symRun_reloc rcSymCorePost rcIndepCorePost hsubPost (writeHash u1 ans) hpc2 hoblPost
      set w := rcSymCorePost.res.st.toState (writeHash u1 ans) _ with hw
      have hwpc : w.pc = base + BitVec.ofNat 64 (4 * 45) := by
        simp only [hw, SymState.toState_pc, rcSymCorePost.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
      have hf_jr : fetch image w = some (.base (.JALR .x0 .x6 0#12)) := by
        rw [CodeAt.fetch_at hcode 45 0x00030067#32 rfl w hwpc, decode_jr_x6]
      exact hstPost.trans (Steps.of_jr hf_jr))
  refine hcomb.conseq (by simp [rcSymCorePre.res, rcSymCorePost.res]) ?_
  rintro t ans c ⟨v, c1, ⟨c2, ⟨rfl, rfl⟩, _, rfl⟩, _, rfl, rfl⟩ _
  have hw := writeHash_getMem_words u1 ans; rw [hu1_regs, hx12] at hw
  have hregs2 : RegsPreserved chainCoreClob (writeHash u1 ans)
      (rcSymCorePost.res.st.toState (writeHash u1 ans)
        (rcSymCorePost.res.pc.eval (writeHash u1 ans) + ((base + BitVec.ofNat 64 (4 * 35)) - 0x1000#64))) :=
    SymState.regsPreserved rcPresCorePost _ _
  have hregAll : RegsPreserved chainCoreClob s
      (rcSymCorePost.res.st.toState (writeHash u1 ans)
        (rcSymCorePost.res.pc.eval (writeHash u1 ans) + ((base + BitVec.ofNat 64 (4 * 35)) - 0x1000#64))) :=
    (show RegsPreserved chainCoreClob s u1 from fun r _ => hu1_regs r).trans
      ((writeHash_regsPreserved chainCoreClob u1 ans).trans hregs2 (fun _ h => h) (fun _ h => h)) (fun _ h => h) (fun _ h => h)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change (rcSymCorePost.res.st.toState _ _).getReg .x6 &&& ~~~1#64 = _
    rw [hregAll .x6 (by decide)]
  · simp [rcSymCorePost.res, RegFile.get, E.eval]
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
  · intro a h16 h24 ho0 ho8 ho16 ho24
    rw [MachineState.getMem_setPC, SymState.memEq_of_nil rcMemNilCorePost,
      writeHash_getMem_ne u1 ans a (by rw [hu1_regs, hx12]; exact ho0) (by rw [hu1_regs, hx12]; exact ho8)
        (by rw [hu1_regs, hx12]; exact ho16) (by rw [hu1_regs, hx12]; exact ho24)]
    simp only [hu1, SymState.toState_getMem, rcSymCorePre.res, memEval, Addr.eval, E.eval, hx10,
      if_neg h24, if_neg h16]
  · simp [ExecCost.add, rcSymCorePre.res, rcSymCorePost.res, mkQuery_blocks]; decide

/-- Shared 4-word return epilogue (`CODE_run_chain.drop 28`, 4 steps). -/
theorem rcFin_spec {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_run_chain) (s : MachineState)
    (hpc : s.pc = base + BitVec.ofNat 64 (4 * 28)) :
    ∃ t : MachineState,
      Steps image s 4 4 t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10 = s.getReg .x28 ∧
      t.getReg .x11 = s.getReg .x29 ∧
      t.getReg .x12 = s.getReg .x30 ∧
      RegsPreserved [.x10, .x11, .x12] s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have hsubFin : CodeAt image (base + BitVec.ofNat 64 (4 * 28)) rcBlkFin := by
    simpa [rcBlkFin] using CodeAt.sub hcode 28 3 (by decide)
  have hstFin := symRun_reloc rcSymFin rcIndepFin hsubFin s hpc (by simp [Result.obligs, rcSymFin.res, Oblig.all])
  set u := rcSymFin.res.st.toState s (rcSymFin.res.pc.eval s + ((base + BitVec.ofNat 64 (4 * 28)) - 0x1000#64)) with hu
  have hupc : u.pc = base + BitVec.ofNat 64 (4 * 31) := by
    simp only [hu, SymState.toState_pc, rcSymFin.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
  have hret := Steps.of_ret hcode 31 rfl u hupc
  have hregs : RegsPreserved [.x10, .x11, .x12] s u :=
    SymState.regsPreserved (by decide : regFilePreserved [.x10, .x11, .x12] rcSymFin.res.st.regs = true) s _
  refine ⟨_, Steps.of_eq (hstFin.trans hret) rfl rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change u.getReg .x1 &&& ~~~1#64 = _; rw [hregs .x1 (by decide)]
  · simp [hu, rcSymFin.res, RegFile.get, E.eval]
  · simp [hu, rcSymFin.res, RegFile.get, E.eval]
  · simp [hu, rcSymFin.res, RegFile.get, E.eval]
  · intro r hr; rw [MachineState.getReg_setPC]; exact hregs r hr
  · intro a; rw [MachineState.getMem_setPC]; exact SymState.memEq_of_nil rcMemNilFin s _ a

private theorem runChain_step {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_run_chain)
    (kind layer idx1 idx2 word1 : Nat) (useStep1 : Bool) (start k : Nat) (_hbound : start + (k + 1) < 128)
    (nd : Node) (s : MachineState)
    (hpc : s.pc = base + BitVec.ofNat 64 (4 * 21))
    (hx5 : s.getReg .x5 = 0#64) (hx10 : s.getReg .x10 = ADDR_HBUF) (hx11 : s.getReg .x11 = 64#64) (hx12 : s.getReg .x12 = ADDR_HOUT)
    (hx13 : s.getReg .x13 = packHdr0 0 kind layer idx1 idx2 start 0)
    (hx14 : s.getReg .x14 = BitVec.ofNat 64 (if useStep1 = true ∧ start = 0 then HI_1 else HI_A))
    (hx16 : s.getReg .x16 = BitVec.ofNat 64 (k + 1)) (hx17 : s.getReg .x17 = (1#64 <<< 33))
    (hx28 : s.getReg .x28 = nodeLo0 nd) (hx29 : s.getReg .x29 = nodeLo1 nd) (hx30 : s.getReg .x30 = BitVec.ofNat 64 (nodeHiBit nd))
    (hm8 : s.getMem (ADDR_HBUF + 8#64) = BitVec.ofNat 64 word1)
    (hm32 : s.getMem (ADDR_HBUF + 32#64) = 0#64) (hm40 : s.getMem (ADDR_HBUF + 40#64) = 0#64)
    (hm48 : s.getMem (ADDR_HBUF + 48#64) = 0#64) (hm56 : s.getMem (ADDR_HBUF + 56#64) = 0#64) :
    SimRun image s (hQuery (wireCircuit 1 le_rfl kind layer word1 idx1 idx2 start [nd])) 21
      (fun t ans c =>
        let res := if useStep1 = true ∧ start = 0 then step1NodeOf ans else chainNodeOf ans
        t.pc = base + BitVec.ofNat 64 (if k = 0 then 4 * 28 else 4 * 21) ∧
        t.getReg .x5 = 0#64 ∧ t.getReg .x10 = ADDR_HBUF ∧ t.getReg .x11 = 64#64 ∧ t.getReg .x12 = ADDR_HOUT ∧
        t.getReg .x13 = packHdr0 0 kind layer idx1 idx2 (start + 1) 0 ∧
        t.getReg .x14 = 136#64 ∧ t.getReg .x16 = BitVec.ofNat 64 k ∧ t.getReg .x17 = (1#64 <<< 33) ∧
        t.getReg .x28 = nodeLo0 res ∧ t.getReg .x29 = nodeLo1 res ∧ t.getReg .x30 = BitVec.ofNat 64 (nodeHiBit res) ∧
        t.getMem (ADDR_HBUF + 8#64) = BitVec.ofNat 64 word1 ∧
        t.getMem (ADDR_HBUF + 32#64) = 0#64 ∧ t.getMem (ADDR_HBUF + 40#64) = 0#64 ∧
        t.getMem (ADDR_HBUF + 48#64) = 0#64 ∧ t.getMem (ADDR_HBUF + 56#64) = 0#64 ∧
        RegsPreserved runChainClob s t ∧
        MemEqOutside hashBufRange s t ∧
        c = ⟨21, 23 + ORACLE_QUERY_RISCV_CYCLES, 1, 1⟩) := by
  have hsubPre : CodeAt image (base + BitVec.ofNat 64 (4 * 21)) rcBlkPre := by
    simpa [rcBlkPre] using CodeAt.sub hcode 21 3 (by decide)
  have hoblPre : rcSymPre.res.obligs s := by
    simp [Result.obligs, rcSymPre.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hx10, ADDR_HBUF]; decide
  have hstPre := symRun_reloc rcSymPre rcIndepPre hsubPre s hpc hoblPre
  set u1 := rcSymPre.res.st.toState s (rcSymPre.res.pc.eval s + ((base + BitVec.ofNat 64 (4 * 21)) - 0x1000#64)) with hu1
  have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 24) := by
    simp only [hu1, SymState.toState_pc, rcSymPre.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
  have hf_jal : fetch image u1 = some (.base (.JAL .x6 32#21)) := by
    rw [CodeAt.fetch_at hcode 24 0x0200036f#32 rfl u1 hu1pc, decode_jal_x6_32]
  have hstJal := Steps.of_jal hf_jal
  set u2 := (u1.setReg .x6 (u1.pc + 4#64)).setPC (u1.pc + signExtend21 32#21) with hu2
  have hu2pc : u2.pc = base + BitVec.ofNat 64 (4 * 32) := by
    change u1.pc + signExtend21 32#21 = _; rw [hu1pc, BitVec.add_assoc]; rfl
  have hreg1 : RegsPreserved runChainClob s u1 := SymState.regsPreserved rcPresPre s _
  have hreg2 : RegsPreserved runChainClob s u2 := by
    intro r hr; rw [hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by intro h; subst h; simp [runChainClob] at hr)]
    exact hreg1 r hr
  have hu2_r : ∀ r : Reg, r ≠ .x6 → r ≠ .x7 → u2.getReg r = s.getReg r := by
    intro r hr6 hr7
    rw [hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hr6)]
    exact SymState.regsPreserved (by decide : regFilePreserved [.x6, .x7] rcSymPre.res.st.regs = true) s _ r (by simp [hr6, hr7])
  have hu2_6 : u2.getReg .x6 = base + BitVec.ofNat 64 (4 * 25) := by
    rw [hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hu1pc, BitVec.add_assoc]; rfl
  have hu2_m : ∀ a : Word, u2.getMem a = if a = ADDR_HBUF then packHdr0 0 kind layer idx1 idx2 start (nodeHiBit nd) else s.getMem a := by
    intro a; rw [hu2, MachineState.getMem_setPC, MachineState.getMem_setReg]
    simp only [hu1, SymState.toState_getMem, rcSymPre.res, memEval, Addr.eval, E.eval, BinOp.eval, hx10, hx13, hx30, BitVec.add_zero]
    split_ifs with ha
    · exact packHdr0_or_hiMask kind layer idx1 idx2 start (nodeHiBit nd) (lt_trans (nodeHiBit_lt2 nd) (by decide))
    · rfl
  have hcore := chainCore_spec hcode u2 hu2pc ADDR_HBUF (by decide) (by decide)
    (by rw [hu2_r .x5 (by decide) (by decide), hx5])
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
      · simp [hu2_m, hiMaskOf_singleton, TAG_CIRCUIT]
      · simp only [if_neg (by decide : (1 : Nat) ≠ 2), if_neg (by decide : (1 : Nat) ≠ 3), if_neg (by decide : (1 : Nat) ≠ 0), if_pos rfl]
        rw [hu2_m, if_neg (by decide)]; exact hm8
      · simp [hu2_r .x28 (by decide) (by decide), hx28, nodesPayloadWord]
      · simp [hu2_r .x29 (by decide) (by decide), hx29, nodesPayloadWord]
      · simp only [if_neg (by decide : (4 : Nat) ≠ 2), if_neg (by decide : (4 : Nat) ≠ 3), if_neg (by decide : (4 : Nat) ≠ 0), if_neg (by decide : (4 : Nat) ≠ 1)]
        rw [hu2_m, if_neg (by decide)]; exact hm32
      · simp only [if_neg (by decide : (5 : Nat) ≠ 2), if_neg (by decide : (5 : Nat) ≠ 3), if_neg (by decide : (5 : Nat) ≠ 0), if_neg (by decide : (5 : Nat) ≠ 1)]
        rw [hu2_m, if_neg (by decide)]; exact hm40
      · simp only [if_neg (by decide : (6 : Nat) ≠ 2), if_neg (by decide : (6 : Nat) ≠ 3), if_neg (by decide : (6 : Nat) ≠ 0), if_neg (by decide : (6 : Nat) ≠ 1)]
        rw [hu2_m, if_neg (by decide)]; exact hm48
      · simp only [if_neg (by decide : (7 : Nat) ≠ 2), if_neg (by decide : (7 : Nat) ≠ 3), if_neg (by decide : (7 : Nat) ≠ 0), if_neg (by decide : (7 : Nat) ≠ 1)]
        rw [hu2_m, if_neg (by decide)]; exact hm56)
  have hsubTail : CodeAt image (base + BitVec.ofNat 64 (4 * 25)) rcBlkTail := by
    simpa [rcBlkTail] using CodeAt.sub hcode 25 3 (by decide)
  have hbase_al : (base + BitVec.ofNat 64 (4 * 25)) &&& ~~~1#64 = base + BitVec.ofNat 64 (4 * 25) := by
    have h4 := hcode.2.1
    have h0 : (base + BitVec.ofNat 64 (4 * 25))[0] = false := by
      rw [BitVec.getElem_eq_testBit_toNat, BitVec.toNat_add,
          show (BitVec.ofNat 64 (4 * 25)).toNat = 100 from rfl,
          show (2 : Nat) ^ 64 = 18446744073709551616 from rfl,
          Nat.testBit_zero, decide_eq_false_iff_not]; omega
    ext i hi
    simp only [BitVec.getElem_and, BitVec.getElem_not]
    cases i with
    | zero => simp [h0]
    | succ k => simp [show (1#64 : Word)[k + 1]'hi = false by simp [BitVec.getElem_eq_testBit_toNat, Nat.testBit_succ]]
  have hcomb := (SimRun.steps_then (hstPre.trans hstJal) hcore).then_steps
    (f := fun t => rcSymTail.res.st.toState t (rcSymTail.res.pc.eval t + ((base + BitVec.ofNat 64 (4 * 25)) - 0x1000#64)))
    (k := rcSymTail.res.steps) (cyc := rcSymTail.res.cycles) (fun t ans c hP _ => by
      obtain ⟨c', ⟨htpc, _⟩, _, _⟩ := hP
      have htpc' : t.pc = base + BitVec.ofNat 64 (4 * 25) := by rw [htpc, hu2_6, hbase_al]
      exact symRun_reloc rcSymTail rcIndepTail hsubTail t htpc' (by simp [Result.obligs, rcSymTail.res, Oblig.all]))
  have hstP : rcSymPre.res.steps = 3 := rfl
  have hcyP : rcSymPre.res.cycles = 3 := rfl
  have hstT : rcSymTail.res.steps = 3 := rfl
  have hcyT : rcSymTail.res.cycles = 3 := rfl
  refine hcomb.conseq (by rw [hstP, hstT]) ?_
  rintro t ans c ⟨v, c1, ⟨c2, ⟨hvpc, hv14, hv28, hv29, hv30, hvReg, hvMem, rfl⟩, _, rfl⟩, _, rfl, rfl⟩ _
  have hres_eq : (if decide (useStep1 = true ∧ start = 0) = true then step1NodeOf ans else chainNodeOf ans) =
      (if useStep1 = true ∧ start = 0 then step1NodeOf ans else chainNodeOf ans) := by simp
  rw [hres_eq] at hv28 hv29 hv30
  have hv_r : ∀ r : Reg, r ∉ chainCoreClob → v.getReg r = u2.getReg r := hvReg
  have hv5 : v.getReg .x5 = 0#64 := (hv_r .x5 (by decide)).trans ((hu2_r .x5 (by decide) (by decide)).trans hx5)
  have hv10 : v.getReg .x10 = ADDR_HBUF := (hv_r .x10 (by decide)).trans ((hu2_r .x10 (by decide) (by decide)).trans hx10)
  have hv11 : v.getReg .x11 = 64#64 := (hv_r .x11 (by decide)).trans ((hu2_r .x11 (by decide) (by decide)).trans hx11)
  have hv12 : v.getReg .x12 = ADDR_HOUT := (hv_r .x12 (by decide)).trans ((hu2_r .x12 (by decide) (by decide)).trans hx12)
  have hv13 : v.getReg .x13 = packHdr0 0 kind layer idx1 idx2 start 0 := (hv_r .x13 (by decide)).trans ((hu2_r .x13 (by decide) (by decide)).trans hx13)
  have hv16 : v.getReg .x16 = BitVec.ofNat 64 (k + 1) := (hv_r .x16 (by decide)).trans ((hu2_r .x16 (by decide) (by decide)).trans hx16)
  have hv17 : v.getReg .x17 = (1#64 <<< 33) := (hv_r .x17 (by decide)).trans ((hu2_r .x17 (by decide) (by decide)).trans hx17)
  have hdec : BitVec.ofNat 64 (k + 1) + 0xffffffffffffffff#64 = BitVec.ofNat 64 k := bv_add_neg_one (by omega)
  have hregTail : RegsPreserved runChainClob v (rcSymTail.res.st.toState v (rcSymTail.res.pc.eval v + ((base + BitVec.ofNat 64 (4 * 25)) - 0x1000#64))) := SymState.regsPreserved rcPresTail v _
  have hmem_v : ∀ a : Word, (a = ADDR_HBUF + 8#64 ∨ a = ADDR_HBUF + 32#64 ∨ a = ADDR_HBUF + 40#64 ∨ a = ADDR_HBUF + 48#64 ∨ a = ADDR_HBUF + 56#64) →
      v.getMem a = s.getMem a := by
    intro a ha
    rw [hvMem a]
    · rw [hu2_m]; rcases ha with rfl | rfl | rfl | rfl | rfl <;> simp [ADDR_HBUF]
    all_goals (rcases ha with rfl | rfl | rfl | rfl | rfl <;> decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [SymState.toState_pc, rcSymTail.res, E.eval, BinOp.eval, CmpOp.eval, hv16, hdec]
    by_cases hk : k = 0
    · subst hk; simp; exact bv_reloc_off base _ _ _ rfl
    · have hne : BitVec.ofNat 64 k ≠ 0#64 := by
        intro h; have := congrArg BitVec.toNat h; rw [bv_ofNat_toNat_of_lt (by omega)] at this; exact hk this
      simp [hk, bne_iff_ne, if_pos hne]; exact bv_reloc_off base _ _ _ rfl
  · simp [rcSymTail.res, RegFile.get, E.eval, hv5]
  · simp [rcSymTail.res, RegFile.get, E.eval, hv10]
  · simp [rcSymTail.res, RegFile.get, E.eval, hv11]
  · simp [rcSymTail.res, RegFile.get, E.eval, hv12]
  · simp only [SymState.toState_getReg, rcSymTail.res, RegFile.get, E.eval, BinOp.eval, hv13, hv17]
    exact packHdr0_add_step kind layer idx1 idx2 start (by omega)
  · simp [rcSymTail.res, RegFile.get, E.eval, hv14]
  · simp [rcSymTail.res, RegFile.get, E.eval, BinOp.eval, hv16, hdec]
  · simp [rcSymTail.res, RegFile.get, E.eval, hv17]
  · simp [rcSymTail.res, RegFile.get, E.eval, hv28]
  · simp [rcSymTail.res, RegFile.get, E.eval, hv29]
  · simp [rcSymTail.res, RegFile.get, E.eval, hv30]
  · rw [SymState.memEq_of_nil rcMemNilTail, hmem_v _ (by simp), hm8]
  · rw [SymState.memEq_of_nil rcMemNilTail, hmem_v _ (by simp), hm32]
  · rw [SymState.memEq_of_nil rcMemNilTail, hmem_v _ (by simp), hm40]
  · rw [SymState.memEq_of_nil rcMemNilTail, hmem_v _ (by simp), hm48]
  · rw [SymState.memEq_of_nil rcMemNilTail, hmem_v _ (by simp), hm56]
  · exact hreg2.trans ((hvReg.mono (by decide)).trans hregTail (fun _ h => h) (fun _ h => h)) (fun _ h => h) (fun _ h => h)
  · intro a ha
    have h0 := ha (0x1000, 0x1060) (by simp [hashBufRange])
    rw [SymState.memEq_of_nil rcMemNilTail, hvMem a]
    · rw [hu2_m, if_neg (by intro h; subst h; simp [ADDR_HBUF] at h0)]
    all_goals (intro h; subst h; simp [ADDR_HBUF, ADDR_HOUT] at h0)
  · simp [ExecCost.add, hstP, hcyP, hstT, hcyT]; omega

private theorem runChain_loop {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_run_chain)
    (kind layer idx1 idx2 word1 : Nat) (useStep1 : Bool) :
    ∀ (steps : Nat) (start : Nat) (_hbound : start + (steps + 1) < 128)
      (nd : Node) (s : MachineState),
      s.pc = base + BitVec.ofNat 64 (4 * 21) →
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
          t.pc = base + BitVec.ofNat 64 (4 * 28) ∧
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
    have h1 := runChain_step hcode kind layer idx1 idx2 word1 useStep1 start 0 hbound nd s hpc hx5 hx10 hx11 hx12 hx13 hx14 hx16 hx17 hx28 hx29 hx30 hm8 hm32 hm40 hm48 hm56
    simp only [chainIdeal, bind_pure]
    refine (h1.map (fun ans => if useStep1 = true ∧ start = 0 then step1NodeOf ans else chainNodeOf ans)).conseq (by omega) ?_
    rintro t res c ⟨ans, ⟨htpc, _, _, _, _, _, _, _, _, h28, h29, h30, _, _, _, _, _, hreg, hmem, rfl⟩, rfl⟩ _
    refine ⟨htpc, h28, h29, h30, hreg, hmem, by simp⟩
  | succ k ih =>
    intro start hbound nd s hpc hx5 hx10 hx11 hx12 hx13 hx14 hx16 hx17 hx28 hx29 hx30 hm8 hm32 hm40 hm48 hm56
    have h1 := runChain_step hcode kind layer idx1 idx2 word1 useStep1 start (k + 1) hbound nd s hpc hx5 hx10 hx11 hx12 hx13 hx14 hx16 hx17 hx28 hx29 hx30 hm8 hm32 hm40 hm48 hm56
    change SimRun image s (hQuery _ >>= fun ans => chainIdeal kind layer idx1 idx2 word1 useStep1 (start + 1) (k + 1) _) _ _
    have hbind := h1.bind
      (ideal₂ := fun ans => chainIdeal kind layer idx1 idx2 word1 useStep1 (start + 1) (k + 1)
        (if useStep1 = true ∧ start = 0 then step1NodeOf ans else chainNodeOf ans))
      (m₂ := 21 * (k + 1))
      (P₂ := fun u2 _ _ t res c =>
        t.pc = base + BitVec.ofNat 64 (4 * 28) ∧
        t.getReg .x28 = nodeLo0 res ∧ t.getReg .x29 = nodeLo1 res ∧ t.getReg .x30 = BitVec.ofNat 64 (nodeHiBit res) ∧
        RegsPreserved runChainClob u2 t ∧ MemEqOutside hashBufRange u2 t ∧
        c = ⟨21 * (k + 1), (23 + ORACLE_QUERY_RISCV_CYCLES) * (k + 1), k + 1, k + 1⟩)
      fun u2 ans c1 hP1 _ => by
      obtain ⟨upc, u5, u10, u11, u12, u13, u14, u16, u17, u28, u29, u30, um8, um32, um40, um48, um56, _, _, _⟩ := hP1
      exact ih (start + 1) (by omega) _ u2 (by simpa using upc) u5 u10 u11 u12 u13 (by simpa [HI_A] using u14) u16 u17 u28 u29 u30 um8 um32 um40 um48 um56
    refine hbind.conseq (by omega) ?_
    rintro t res c ⟨u2, ans, c1, c2, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hreg1, hmem1, rfl⟩, _,
      ⟨htpc, h28, h29, h30, hreg2, hmem2, rfl⟩, _, rfl⟩ _
    refine ⟨htpc, h28, h29, h30, hreg1.trans hreg2 (fun _ h => h) (fun _ h => h), hmem1.trans hmem2, ?_⟩
    simp only [ExecCost.add]; congr 1 <;> ring

theorem runChain_spec {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_run_chain) (s : MachineState) (hpc : s.pc = base)
    (hx3 : s.getReg .x3 = 0x1000#64)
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
    have hu0pc : u0.pc = base + BitVec.ofNat 64 (4 * 31) := by
      simp only [hu0, SymState.toState_pc, rcSym0.res, E.eval, CmpOp.eval, ha6, ↓reduceIte]
      exact bv_reloc_eq base _ _ rfl
    have hret := Steps.of_ret hcode 31 rfl u0 hu0pc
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
    have hu0_regs : ∀ r, u0.getReg r = s.getReg r := fun r =>
      SymState.regsPreserved rcPres0All s _ r (by simp)
    have hsubSetup : CodeAt image (base + BitVec.ofNat 64 (4 * 1)) rcBlkSetup := by
      simpa [rcBlkSetup] using CodeAt.sub hcode 1 14 (by decide)
    have hoblSetup : rcSymSetup.res.obligs u0 := by
      simp [Result.obligs, rcSymSetup.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hu0_regs, hx3]; decide
    have hstSetup := symRun_reloc rcSymSetup rcIndepSetup hsubSetup u0 hu0pc hoblSetup
    set u1 := rcSymSetup.res.st.toState u0 (rcSymSetup.res.pc.eval u0 + ((base + BitVec.ofNat 64 (4 * 1)) - 0x1000#64)) with hu1
    have hregs1 : RegsPreserved runChainClob u0 u1 := SymState.regsPreserved rcPresSetup u0 _
    have hmem1 : MemEqOutside hashBufRange u0 u1 := by
      apply SymState.memEqOutside u0 _
      intro kv hkv a ha
      have h0 := ha (0x1000, 0x1060) (by simp [hashBufRange])
      simp only [rcSymSetup.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl | rfl | rfl | rfl | rfl <;>
        (intro heq; have := congrArg BitVec.toNat heq; simp [Addr.eval, E.eval, hu0_regs, hx3] at this; omega)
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
      simpa [rcBlkInitW0] using CodeAt.sub hcode 17 4 (by decide)
    have hstInitW0 := symRun_reloc rcSymInitW0 rcIndepInitW0 hsubInitW0 u2 hu2pc
      (by simp [Result.obligs, rcSymInitW0.res, Oblig.all])
    set u3 := rcSymInitW0.res.st.toState u2 _ with hu3
    have hu3pc : u3.pc = base + BitVec.ofNat 64 (4 * 21) := by
      simp only [hu3, SymState.toState_pc, rcSymInitW0.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
    have hregs3 : RegsPreserved runChainClob u2 u3 := SymState.regsPreserved rcPresInitW0 u2 _
    have hmem3 : ∀ a, u3.getMem a = u2.getMem a := SymState.memEq_of_nil rcMemNilInitW0 u2 _
    have hu2_of_u1 : ∀ r : Reg, r ≠ .x14 → u2.getReg r = u1.getReg r := fun r hr =>
      hu2_regs r (by simp [hr])
    have hloop := runChain_loop hcode kind layer idx1 idx2 word1 useStep1 k start hbound nd u3 hu3pc
      (by simp [hu3, rcSymInitW0.res, RegFile.get, E.eval, hu2_of_u1, hu1, rcSymSetup.res])
      (by simp [hu3, rcSymInitW0.res, RegFile.get, E.eval, hu2_of_u1, hu1, rcSymSetup.res, hu0_regs, hx3, ADDR_HBUF])
      (by simp [hu3, rcSymInitW0.res, RegFile.get, E.eval, hu2_of_u1, hu1, rcSymSetup.res])
      (by simp [hu3, rcSymInitW0.res, RegFile.get, E.eval, BinOp.eval, hu2_of_u1, hu1, rcSymSetup.res, hu0_regs, hx3, ADDR_HOUT])
      (by simp only [hu3, SymState.toState_getReg, rcSymInitW0.res, RegFile.get, E.eval, BinOp.eval,
            hu2_of_u1 .x13 (by decide), hu2_of_u1 .x15 (by decide)]
          simp only [hu1, SymState.toState_getReg, rcSymSetup.res, RegFile.get, E.eval, hu0_regs, ha3, ha5]
          exact packHdr0_or_step kind layer idx1 idx2 start (by omega))
      (by simp [hu3, rcSymInitW0.res, RegFile.get, E.eval, hu2_14])
      (by simp [hu3, rcSymInitW0.res, RegFile.get, E.eval, hu2_of_u1, hu1, rcSymSetup.res, hu0_regs, ha6])
      (by simp [hu3, rcSymInitW0.res, RegFile.get, E.eval, BinOp.eval])
      (by simp [hu3, rcSymInitW0.res, RegFile.get, E.eval, hu2_of_u1, hu1, rcSymSetup.res, hu0_regs, ha0])
      (by simp [hu3, rcSymInitW0.res, RegFile.get, E.eval, hu2_of_u1, hu1, rcSymSetup.res, hu0_regs, ha1])
      (by simp [hu3, rcSymInitW0.res, RegFile.get, E.eval, hu2_of_u1, hu1, rcSymSetup.res, hu0_regs, ha2])
      (by rw [hmem3, hu2_mem]; simp [hu1, SymState.toState_getMem, rcSymSetup.res, memEval, Addr.eval, E.eval, hu0_regs, hx3, ha4, ADDR_HBUF])
      (by rw [hmem3, hu2_mem]; simp [hu1, SymState.toState_getMem, rcSymSetup.res, memEval, Addr.eval, E.eval, hu0_regs, hx3, ADDR_HBUF])
      (by rw [hmem3, hu2_mem]; simp [hu1, SymState.toState_getMem, rcSymSetup.res, memEval, Addr.eval, E.eval, hu0_regs, hx3, ADDR_HBUF])
      (by rw [hmem3, hu2_mem]; simp [hu1, SymState.toState_getMem, rcSymSetup.res, memEval, Addr.eval, E.eval, hu0_regs, hx3, ADDR_HBUF])
      (by rw [hmem3, hu2_mem]; simp [hu1, SymState.toState_getMem, rcSymSetup.res, memEval, Addr.eval, E.eval, hu0_regs, hx3, ADDR_HBUF])
    have hpre := (hst0.trans (hstSetup.trans (hst18.trans hstInitW0)))
    have hsubFin : CodeAt image (base + BitVec.ofNat 64 (4 * 28)) rcBlkFin := by
      simpa [rcBlkFin] using CodeAt.sub hcode 28 3 (by decide)
    have hcomb := (SimRun.steps_then hpre hloop).then_steps
      (f := fun t =>
        let u := rcSymFin.res.st.toState t (rcSymFin.res.pc.eval t + ((base + BitVec.ofNat 64 (4 * 28)) - 0x1000#64))
        u.setPC (u.getReg .x1 &&& ~~~1#64))
      (k := rcSymFin.res.steps + 1) (cyc := rcSymFin.res.cycles + 1) (fun t res c hP _ => by
        obtain ⟨c', ⟨htpc, _⟩, _, _⟩ := hP
        have hstFin := symRun_reloc rcSymFin rcIndepFin hsubFin t htpc
          (by simp [Result.obligs, rcSymFin.res, Oblig.all])
        set u := rcSymFin.res.st.toState t _ with hu
        have hupc : u.pc = base + BitVec.ofNat 64 (4 * 31) := by
          simp only [hu, SymState.toState_pc, rcSymFin.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
        exact hstFin.trans (Steps.of_ret hcode 31 rfl u hupc))
    refine hcomb.conseq (by simp [rcSym0.res, rcSymSetup.res, rcSymInitW0.res, rcSymFin.res]; omega) ?_
    rintro t res c ⟨v, c1, ⟨c2, ⟨hvpc, hv28, hv29, hv30, hvRegs, hvMem, rfl⟩, _, rfl⟩, _, rfl, rfl⟩ _
    have hregPre : RegsPreserved runChainClob s u3 :=
      hregs0.trans (hregs1.trans ((hu2_regs.mono (by decide)).trans hregs3 (fun _ h => h) (fun _ h => h))
        (fun _ h => h) (fun _ h => h)) (fun _ h => h) (fun _ h => h)
    set pcFin := rcSymFin.res.pc.eval v + ((base + BitVec.ofNat 64 (4 * 28)) - 0x1000#64)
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
