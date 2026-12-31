import ShrincsGolfCandidate.S2795.Machine.Base
set_option debug.skipKernelTC true
namespace ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795
open ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2795.Scheme
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base
set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false
theorem hiMaskOf_singleton (nd : Node) : hiMaskOf [nd] = nodeHiBit nd := by
  simp [hiMaskOf]
theorem hiMaskOf_pair (l r : Node) : hiMaskOf [l, r] = nodeHiBit l + 2 * nodeHiBit r := by
  simp [hiMaskOf]; ring
theorem nodeHiBit_lt2 (nd : Node) : nodeHiBit nd < 2 := by
  unfold nodeHiBit; split <;> decide
theorem packHdr0_base_lt (kind layer idx1 idx2 : Nat) :
    (0 % 256) + (kind % 16) * 2 ^ 8 + (layer % 16) * 2 ^ 12 +
    (idx1 % 4096) * 2 ^ 16 + (idx2 % 32) * 2 ^ 28 < 2 ^ 33 := by
  have h1 : kind % 16 < 16 := Nat.mod_lt _ (by decide)
  have h2 : layer % 16 < 16 := Nat.mod_lt _ (by decide)
  have h3 : idx1 % 4096 < 4096 := Nat.mod_lt _ (by decide)
  have h4 : idx2 % 32 < 32 := Nat.mod_lt _ (by decide)
  omega
theorem packHdr0_step_lt (kind layer idx1 idx2 step : Nat) :
    (0 % 256) + (kind % 16) * 2 ^ 8 + (layer % 16) * 2 ^ 12 +
    (idx1 % 4096) * 2 ^ 16 + (idx2 % 32) * 2 ^ 28 + (step % 128) * 2 ^ 33 < 2 ^ 40 := by
  have hb := packHdr0_base_lt kind layer idx1 idx2
  have hs : step % 128 < 128 := Nat.mod_lt _ (by decide)
  omega
private theorem add_zero_mod_mul (a m b : Nat) : a + (0 % m) * b = a := by simp
theorem packHdr0_or_step (kind layer idx1 idx2 step : Nat) (hstep : step < 128) :
    packHdr0 0 kind layer idx1 idx2 0 0 ||| (BitVec.ofNat 64 step <<< 33) =
      packHdr0 0 kind layer idx1 idx2 step 0 := by
  have hbase : packHdr0 0 kind layer idx1 idx2 0 0 =
      BitVec.ofNat 64 ((0 % 256) + (kind % 16) * 2 ^ 8 + (layer % 16) * 2 ^ 12 +
        (idx1 % 4096) * 2 ^ 16 + (idx2 % 32) * 2 ^ 28) := by
    unfold packHdr0; apply congrArg (BitVec.ofNat 64)
    rw [add_zero_mod_mul, add_zero_mod_mul]
  have hdst : packHdr0 0 kind layer idx1 idx2 step 0 =
      BitVec.ofNat 64 ((0 % 256) + (kind % 16) * 2 ^ 8 + (layer % 16) * 2 ^ 12 +
        (idx1 % 4096) * 2 ^ 16 + (idx2 % 32) * 2 ^ 28 + step * 2 ^ 33) := by
    unfold packHdr0; apply congrArg (BitVec.ofNat 64)
    rw [add_zero_mod_mul, Nat.mod_eq_of_lt hstep]
  rw [hbase, hdst]
  have hlt : step * 2 ^ 33 < 2 ^ 64 := by
    have h1 : step * 2 ^ 33 < 2 ^ 7 * 2 ^ 33 := Nat.mul_lt_mul_of_pos_right hstep (Nat.pow_pos (by decide))
    have h2 : (2 : Nat) ^ 7 * 2 ^ 33 ≤ 2 ^ 64 := by
      rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by decide)
    exact lt_of_lt_of_le h1 h2
  exact bv_or_shift_eq_add (packHdr0_base_lt kind layer idx1 idx2) (by decide) hlt
theorem packHdr0_add_step (kind layer idx1 idx2 step : Nat) (hstep : step + 1 < 128) :
    packHdr0 0 kind layer idx1 idx2 step 0 + (1#64 <<< 33) =
      packHdr0 0 kind layer idx1 idx2 (step + 1) 0 := by
  have hsh : (1#64 <<< 33 : Word) = BitVec.ofNat 64 (2 ^ 33) := by
    apply BitVec.eq_of_toNat_eq; simp
  have hlhs : packHdr0 0 kind layer idx1 idx2 step 0 =
      BitVec.ofNat 64 ((0 % 256) + (kind % 16) * 2 ^ 8 + (layer % 16) * 2 ^ 12 +
        (idx1 % 4096) * 2 ^ 16 + (idx2 % 32) * 2 ^ 28 + step * 2 ^ 33) := by
    unfold packHdr0; apply congrArg (BitVec.ofNat 64)
    rw [add_zero_mod_mul, Nat.mod_eq_of_lt (by omega : step < 128)]
  have hrhs : packHdr0 0 kind layer idx1 idx2 (step + 1) 0 =
      BitVec.ofNat 64 ((0 % 256) + (kind % 16) * 2 ^ 8 + (layer % 16) * 2 ^ 12 +
        (idx1 % 4096) * 2 ^ 16 + (idx2 % 32) * 2 ^ 28 + (step + 1) * 2 ^ 33) := by
    unfold packHdr0; apply congrArg (BitVec.ofNat 64)
    rw [add_zero_mod_mul, Nat.mod_eq_of_lt hstep]
  rw [hlhs, hrhs, hsh, bv_ofNat_add]
  apply congrArg (BitVec.ofNat 64)
  rw [Nat.add_mul, Nat.one_mul, ← Nat.add_assoc]
theorem packHdr0_or_hiMask (kind layer idx1 idx2 step hiMask : Nat) (hhi : hiMask < 2 ^ 24) :
    packHdr0 0 kind layer idx1 idx2 step 0 ||| (BitVec.ofNat 64 hiMask <<< 40) =
      packHdr0 0 kind layer idx1 idx2 step hiMask := by
  have hbase : packHdr0 0 kind layer idx1 idx2 step 0 =
      BitVec.ofNat 64 ((0 % 256) + (kind % 16) * 2 ^ 8 + (layer % 16) * 2 ^ 12 +
        (idx1 % 4096) * 2 ^ 16 + (idx2 % 32) * 2 ^ 28 + (step % 128) * 2 ^ 33) := by
    unfold packHdr0; apply congrArg (BitVec.ofNat 64)
    rw [add_zero_mod_mul]
  have hdst : packHdr0 0 kind layer idx1 idx2 step hiMask =
      BitVec.ofNat 64 ((0 % 256) + (kind % 16) * 2 ^ 8 + (layer % 16) * 2 ^ 12 +
        (idx1 % 4096) * 2 ^ 16 + (idx2 % 32) * 2 ^ 28 + (step % 128) * 2 ^ 33 + hiMask * 2 ^ 40) := by
    unfold packHdr0; apply congrArg (BitVec.ofNat 64)
    rw [Nat.mod_eq_of_lt hhi]
  rw [hbase, hdst]
  have hlt64 : hiMask * 2 ^ 40 < 2 ^ 64 := by
    have h64 : (2 : Nat) ^ 64 = 2 ^ 24 * 2 ^ 40 := by rw [← pow_add]
    have : hiMask * 2 ^ 40 < 2 ^ 24 * 2 ^ 40 := Nat.mul_lt_mul_of_pos_right hhi (Nat.pow_pos (by decide))
    linarith
  exact bv_or_shift_eq_add (packHdr0_step_lt kind layer idx1 idx2 step) (by decide) hlt64
theorem packHdr0_or_pair_hi (kind layer idx1 idx2 : Nat) (l r : Node) :
    packHdr0 0 kind layer idx1 idx2 0 0 |||
      (((BitVec.ofNat 64 (nodeHiBit r) <<< 1) ||| BitVec.ofNat 64 (nodeHiBit l)) <<< 40) =
      packHdr0 0 kind layer idx1 idx2 0 (hiMaskOf [l, r]) := by
  have hl := nodeHiBit_lt2 l
  have hr := nodeHiBit_lt2 r
  have hor : (BitVec.ofNat 64 (nodeHiBit r) <<< 1) ||| BitVec.ofNat 64 (nodeHiBit l) =
      BitVec.ofNat 64 (hiMaskOf [l, r]) := by
    rw [BitVec.or_comm, bv_or_shift_eq_add hl (by decide) (by omega), hiMaskOf_pair]
    congr 1; ring
  rw [hor]
  exact packHdr0_or_hiMask kind layer idx1 idx2 0 (hiMaskOf [l, r]) (by rw [hiMaskOf_pair]; omega)
private def hnc1Blk : List (BitVec 32) := CODE_hout_node_c1.take 11
shrincs_block hnc1Sym := symRun {} hnc1Blk 0x1000#64 20
private theorem hnc1Indep : allPcIndep hnc1Blk = true := rfl
def houtNodeC1Clob : List Reg := [.x5, .x6, .x7, .x10, .x11, .x12]
private theorem hnc1Pres : regFilePreserved houtNodeC1Clob hnc1Sym.res.st.regs = true := rfl
private theorem hnc1MemNil : hnc1Sym.res.st.mem = [] := rfl
theorem houtNodeC1_spec {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_hout_node_c1) (s : MachineState) (hpc : s.pc = base)
    (ans : BitVec 256) (H : Nat) (hH0 : 0 < H) (hH256 : H < 256)
    (ha3 : s.getReg .x13 = BitVec.ofNat 64 H)
    (hm0 : s.getMem ADDR_HOUT = ans.extractLsb' 0 64)
    (hm8 : s.getMem (ADDR_HOUT + 8#64) = ans.extractLsb' 64 64)
    (hm16 : s.getMem (ADDR_HOUT + 16#64) = ans.extractLsb' 128 64) :
    let nd : Node := BitVec.ofNat 129
      ((ans.extractLsb' 0 121).toNat + ((ans.extractLsb' 128 64).toNat % H) * 2 ^ 121)
    ∃ t : MachineState,
      Steps image s 12 15 t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10 = nodeLo0 nd ∧
      t.getReg .x11 = nodeLo1 nd ∧
      t.getReg .x12 = BitVec.ofNat 64 (nodeHiBit nd) ∧
      RegsPreserved houtNodeC1Clob s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  intro nd
  have hsub : CodeAt image base hnc1Blk := by
    simpa [hnc1Blk] using CodeAt.sub hcode 0 11 (by decide)
  have hobl : hnc1Sym.res.obligs s := by simp [Result.obligs, hnc1Sym.res, Oblig.all]
  have hst := symRun_reloc hnc1Sym hnc1Indep hsub s hpc hobl
  set u := hnc1Sym.res.st.toState s (hnc1Sym.res.pc.eval s + (base - 0x1000#64)) with hu
  have hupc : u.pc = base + BitVec.ofNat 64 (4 * 11) := by
    simp only [hu, SymState.toState_pc, hnc1Sym.res, E.eval]; exact bv_reloc_eq base _ _ rfl
  have hret := Steps.of_ret hcode 11 rfl u hupc
  have hregs : RegsPreserved houtNodeC1Clob s u := SymState.regsPreserved hnc1Pres s _
  obtain ⟨hp0, hp1, hp2⟩ := node_c1_parts ans H hH0 hH256
  refine ⟨_, Steps.of_eq (hst.trans hret) rfl rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change u.getReg .x1 &&& ~~~1#64 = _; rw [hregs .x1 (by decide)]
  · rw [MachineState.getReg_setPC]
    simp only [hu, SymState.toState_getReg, hnc1Sym.res, RegFile.get, E.eval, Addr.eval]
    exact (show s.getMem 4160#64 = ans.extractLsb' 0 64 from hm0).trans hp0.symm
  · simp only [MachineState.getReg_setPC, hu, SymState.toState_getReg, hnc1Sym.res, RegFile.get,
      E.eval, BinOp.eval]
    change (((s.getMem (ADDR_HOUT + 8#64) <<< 7) >>> 7) |||
      ((rv64_remu (s.getMem (ADDR_HOUT + 16#64)) (s.getReg .x13)) <<< 57)) = _
    rw [hm8, hm16, ha3, hp1]
  · simp only [MachineState.getReg_setPC, hu, SymState.toState_getReg, hnc1Sym.res, RegFile.get,
      E.eval, BinOp.eval]
    change (rv64_remu (s.getMem (ADDR_HOUT + 16#64)) (s.getReg .x13)) >>> 7 = _
    rw [hm16, ha3, hp2]
  · intro r hr; rw [MachineState.getReg_setPC]; exact hregs r hr
  · intro a; rw [MachineState.getMem_setPC]; exact SymState.memEq_of_nil hnc1MemNil s _ a
private def hnmBlk : List (BitVec 32) := CODE_hout_nodem.take 12
shrincs_block hnmSym := symRun {} hnmBlk 0x1000#64 20
private def hmdBlk : List (BitVec 32) := (CODE_hout_nodem.drop 1).take 11
shrincs_block hmdSym := symRun {} hmdBlk 0x1000#64 20
private theorem hmdIndep : allPcIndep hmdBlk = true := rfl
private theorem hmdPres : regFilePreserved houtNodeC1Clob hmdSym.res.st.regs = true := rfl
private theorem hmdMemNil : hmdSym.res.st.mem = [] := rfl
theorem houtMod_spec {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_hout_nodem) (s : MachineState) (hpc : s.pc = base + 4#64)
    (e : Nat) (h7 : s.getReg .x7 = BitVec.ofNat 64 (mHi e)) (ans : BitVec 256)
    (hm0 : s.getMem ADDR_HOUT = ans.extractLsb' 0 64)
    (hm8 : s.getMem (ADDR_HOUT + 8#64) = ans.extractLsb' 64 64)
    (hm16 : s.getMem (ADDR_HOUT + 16#64) = ans.extractLsb' 128 64) :
    ∃ t : MachineState,
      Steps image s 12 15 t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10 = nodeLo0 (merkleNodeOf e ans) ∧
      t.getReg .x11 = nodeLo1 (merkleNodeOf e ans) ∧
      t.getReg .x12 = BitVec.ofNat 64 (nodeHiBit (merkleNodeOf e ans)) ∧
      RegsPreserved houtNodeC1Clob s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have hsub : CodeAt image (base + 4#64) hmdBlk := CodeAt.sub hcode 1 11 (by decide)
  have hobl : hmdSym.res.obligs s := by simp [Result.obligs, hmdSym.res, Oblig.all]
  have hst := symRun_reloc hmdSym hmdIndep hsub s hpc hobl
  set u := hmdSym.res.st.toState s (hmdSym.res.pc.eval s + (base + 4#64 - 0x1000#64)) with hu
  have hupc : u.pc = base + BitVec.ofNat 64 (4 * 12) := by
    simp only [hu, SymState.toState_pc, hmdSym.res, E.eval]
    rw [bv_reloc_eq (base + 4#64) 4140#64 44#64 rfl, BitVec.add_assoc]; rfl
  have hret := Steps.of_ret hcode 12 rfl u hupc
  have hregs : RegsPreserved houtNodeC1Clob s u := SymState.regsPreserved hmdPres s _
  obtain ⟨hp0, hp1, hp2⟩ := merkleNodeOf_parts e ans
  refine ⟨_, Steps.of_eq (hst.trans hret) rfl rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change u.getReg .x1 &&& ~~~1#64 = _; rw [hregs .x1 (by decide)]
  · simp [hu, hmdSym.res, RegFile.get, E.eval, ADDR_HOUT, hm0, hp0]
  · simp only [MachineState.getReg_setPC, hu, SymState.toState_getReg, hmdSym.res, RegFile.get,
      E.eval, BinOp.eval]
    change (((s.getMem (ADDR_HOUT + 8#64) <<< 8) >>> 8) |||
      ((rv64_remu (s.getMem (ADDR_HOUT + 16#64)) (s.getReg .x7)) <<< 56)) = _
    rw [hm8, hm16, h7]; exact hp1.symm
  · simp [hu, hmdSym.res, RegFile.get, E.eval, hp2]
  · intro r hr; rw [MachineState.getReg_setPC]; exact hregs r hr
  · intro a; rw [MachineState.getMem_setPC]; exact SymState.memEq_of_nil hmdMemNil s _ a
private def hmmBlk : List (BitVec 32) := CODE_hash_merge_m.take 18
shrincs_block hmmSym := symRun {} hmmBlk 0x1000#64 24
private theorem hmmIndep : allPcIndep hmmBlk = true := rfl
def hashMergeMClob : List Reg := [.x5, .x6, .x7, .x10, .x11, .x12]
private theorem hmmPres : regFilePreserved hashMergeMClob hmmSym.res.st.regs = true := rfl
def hashBufRange : List (Nat × Nat) := [(0x1000, 0x1060)]
theorem hashMergeM_spec {image : Image} {base : Word}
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
        c = ⟨20, 19 + ORACLE_QUERY_RISCV_CYCLES, 1, 1⟩) := by
  intro q
  have hsub : CodeAt image base hmmBlk := by
    simpa [hmmBlk] using CodeAt.sub hcode 0 18 (by decide)
  have hobl : hmmSym.res.obligs s := by simp [Result.obligs, hmmSym.res, Oblig.all]
  have hst1 := symRun_reloc hmmSym hmmIndep hsub s hpc hobl
  set u := hmmSym.res.st.toState s (hmmSym.res.pc.eval s + (base - 0x1000#64)) with hu
  have hupc : u.pc = base + BitVec.ofNat 64 (4 * 18) := by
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
    rw [CodeAt.fetch_at hcode 18 0x00000073#32 rfl u hupc, decode_ecall]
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
  have hhash := SimRun.of_hash hf_ec hu5 hv hq
  have hcomb := (SimRun.steps_then hst1 hhash).then_steps
    (f := fun t => t.setPC (t.getReg .x1 &&& ~~~1#64)) (k := 1) (cyc := 1) (fun t ans c hP _ => by
      obtain ⟨c', ⟨rfl, _⟩, _, _⟩ := hP
      have hpc2 : (writeHash u ans).pc = base + BitVec.ofNat 64 (4 * 19) := by
        rw [writeHash_pc, hupc, BitVec.add_assoc]; rfl
      exact Steps.of_ret hcode 19 rfl (writeHash u ans) hpc2)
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
private def rcBlk0     : List (BitVec 32) := CODE_run_chain.take 1
private def rcBlkSetup : List (BitVec 32) := (CODE_run_chain.drop 1).take 15
private def rcBlkChk7  : List (BitVec 32) := (CODE_run_chain.drop 16).take 1
private def rcBlkSet241 : List (BitVec 32) := (CODE_run_chain.drop 17).take 1
private def rcBlkInitW0 : List (BitVec 32) := (CODE_run_chain.drop 18).take 4
private def rcBlkPre   : List (BitVec 32) := (CODE_run_chain.drop 22).take 5
private def rcBlkPost  : List (BitVec 32) := (CODE_run_chain.drop 28).take 13
private def rcBlkFin   : List (BitVec 32) := (CODE_run_chain.drop 41).take 3
shrincs_block rcSym0      := symRun {} rcBlk0      0x1000#64 4
shrincs_block rcSymSetup  := symRun {} rcBlkSetup  0x1000#64 20
shrincs_block rcSymChk7   := symRun {} rcBlkChk7   0x1000#64 4
shrincs_block rcSymSet241 := symRun {} rcBlkSet241 0x1000#64 4
shrincs_block rcSymInitW0 := symRun {} rcBlkInitW0 0x1000#64 8
shrincs_block rcSymPre    := symRun {} rcBlkPre    0x1000#64 8
shrincs_block rcSymPost   := symRun {} rcBlkPost   0x1000#64 20
shrincs_block rcSymFin    := symRun {} rcBlkFin    0x1000#64 8
def runChainClob : List Reg := [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x16, .x17, .x28, .x29, .x30, .x31]
end ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs
