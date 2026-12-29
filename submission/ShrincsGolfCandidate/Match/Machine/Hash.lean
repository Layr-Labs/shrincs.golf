-- Modified 2026-12-22 (Yukon, HTV relink; ours)
-- Modified 2026-12-22 (Yukon, B44: verifier fail-exit, gate and hash-stub peepholes on 14bfdedf (jackylee0424), relinked; ours)
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
import ShrincsGolfCandidate.Match.Machine.Defs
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
    let q : Word := rv64_remu (ans.extractLsb' 128 64) 135#64
    nodeLo0 (chainNodeOf ans) = ans.extractLsb' 0 64 ∧
    nodeLo1 (chainNodeOf ans) = (((ans.extractLsb' 64 64) <<< 7) >>> 7) ||| (q <<< 57) ∧
    BitVec.ofNat 64 (nodeHiBit (chainNodeOf ans)) = q >>> 7 :=
  node_c1_parts ans HI_A (by decide) (by decide)
theorem step1NodeOf_parts (ans : BitVec 256) :
    let q : Word := rv64_remu (ans.extractLsb' 128 64) 143#64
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
  have e : HI_A = 135 := rfl
  omega
theorem inMerkle_merkleNodeOf (ans : BitVec 256) : InMerkle (merkleNodeOf ans) := by
  unfold InMerkle; rw [merkleNodeOf_toNat]
  have h1 := (ans.extractLsb' 0 120).isLt
  have h2 : (ans.extractLsb' 128 64).toNat % HI_A < HI_A := Nat.mod_lt _ (by decide)
  have e : HI_A = 135 := rfl
  have e' : MERKLE_RADIX = 135 * 2 ^ 120 := rfl
  omega
theorem merkle_hiBit_zero {x : Node} (hx : InMerkle x) : nodeHiBit x = 0 := by
  unfold nodeHiBit
  have hbit : x.getLsbD 128 = false := by
    rw [← BitVec.testBit_toNat]
    exact Nat.testBit_lt_two_pow (lt_trans hx (by decide))
  rw [hbit]; rfl
theorem merkleNodeOf_parts (ans : BitVec 256) :
    let q : Word := rv64_remu (ans.extractLsb' 128 64) 135#64
    nodeLo0 (merkleNodeOf ans) = ans.extractLsb' 0 64 ∧
    nodeLo1 (merkleNodeOf ans) = (((ans.extractLsb' 64 64) <<< 8) >>> 8) ||| (q <<< 56) ∧
    BitVec.ofNat 64 (nodeHiBit (merkleNodeOf ans)) = 0#64 := by
  intro q
  have hq : q.toNat = (ans.extractLsb' 128 64).toNat % HI_A := rv64_remu_toNat (ans.extractLsb' 128 64) 135#64 (by decide)
  have hq_lt : q.toNat < 256 := by
    have h1 := Nat.mod_lt (ans.extractLsb' 128 64).toNat (show 0 < HI_A by decide)
    have h2 : HI_A = 135 := rfl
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
    (ans : BitVec 256) (ha3 : s.getReg .x13 = 135#64)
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
private def hnmBlk : List (BitVec 32) := CODE_hout_nodem.take 12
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
      Steps image s 13 16 t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10 = nodeLo0 (merkleNodeOf ans) ∧
      t.getReg .x11 = nodeLo1 (merkleNodeOf ans) ∧
      t.getReg .x12 = BitVec.ofNat 64 (nodeHiBit (merkleNodeOf ans)) ∧
      RegsPreserved houtNodeC1Clob s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have hsub : CodeAt image base hnmBlk := by
    simpa [hnmBlk] using CodeAt.sub hcode 0 12 (by decide)
  have hobl : hnmSym.res.obligs s := by simp [Result.obligs, hnmSym.res, Oblig.all]
  have hst := symRun_reloc hnmSym hnmIndep hsub s hpc hobl
  set u := hnmSym.res.st.toState s (hnmSym.res.pc.eval s + (base - 0x1000#64)) with hu
  have hupc : u.pc = base + BitVec.ofNat 64 (4 * 12) := by
    simp only [hu, SymState.toState_pc, hnmSym.res, E.eval]; exact bv_reloc_eq base _ _ rfl
  have hret := Steps.of_ret hcode 12 rfl u hupc
  have hregs : RegsPreserved houtNodeC1Clob s u := SymState.regsPreserved hnmPres s _
  obtain ⟨hp0, hp1, hp2⟩ := merkleNodeOf_parts ans
  refine ⟨_, Steps.of_eq (hst.trans hret) rfl rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change u.getReg .x1 &&& ~~~1#64 = _; rw [hregs .x1 (by decide)]
  · simp [hu, hnmSym.res, RegFile.get, E.eval, ADDR_HOUT, hm0, hp0]
  · simp only [MachineState.getReg_setPC, hu, SymState.toState_getReg, hnmSym.res, RegFile.get,
      E.eval, BinOp.eval]
    change (((s.getMem (ADDR_HOUT + 8#64) <<< 8) >>> 8) |||
      ((rv64_remu (s.getMem (ADDR_HOUT + 16#64)) 135#64) <<< 56)) = _
    rw [hm8, hm16]; exact hp1.symm
  · simp [hu, hnmSym.res, RegFile.get, E.eval, hp2]
  · intro r hr; rw [MachineState.getReg_setPC]; exact hregs r hr
  · intro a; rw [MachineState.getMem_setPC]; exact SymState.memEq_of_nil hnmMemNil s _ a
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
private def hmmBlk : List (BitVec 32) := CODE_hash_merge_m.take 18
shrincs_block hmmSym := symRun {} hmmBlk 0x1000#64 24
private theorem hmmIndep : allPcIndep hmmBlk = true := rfl
private theorem hmmPres : regFilePreserved hashMergeMClob hmmSym.res.st.regs = true := rfl
def packet (kind layer word1 idx1 idx2 step : Nat) (l r : Node) (w : Nat) : Word :=
  if w = 0 then packHdr0 TAG_CIRCUIT kind layer idx1 idx2 step (hiMaskOf [l,r])
  else if w = 1 then BitVec.ofNat 64 word1
  else nodesPayloadWord [l,r] (w - 2)
theorem hashMergePacket {image : Image} {base : Word}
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
        t.getReg .x5 = 0#64 ∧ t.getReg .x10 = ADDR_HBUF ∧
        t.getReg .x11 = 64#64 ∧ t.getReg .x12 = ADDR_HOUT ∧
        (∀ j < 8, t.getMem (ADDR_HBUF + BitVec.ofNat 64 (8*j)) =
          packet kind layer word1 idx1 idx2 step l r j) ∧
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
  have buf : ∀ j < 8, u.getMem (ADDR_HBUF + BitVec.ofNat 64 (8*j)) =
      packet kind layer word1 idx1 idx2 step l r j := by
    unfold packet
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
  have hq : hashInput u = q := hashInput_eq_mkQuery u ADDR_HBUF 1 le_rfl
    (packet kind layer word1 idx1 idx2 step l r) hu10 hu11 (by decide) (by decide) buf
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
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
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
  · rw [MachineState.getReg_setPC, writeHash_getReg, hu5]
  · rw [MachineState.getReg_setPC, writeHash_getReg, hu10]
  · rw [MachineState.getReg_setPC, writeHash_getReg, hu11]
  · rw [MachineState.getReg_setPC, writeHash_getReg, hu12]
  · intro j hj
    rw [MachineState.getMem_setPC, writeHash_getMem_ne, buf j hj]
    all_goals
      rw [hu12]
      intro heq
      have hh := congrArg BitVec.toNat heq
      simp only [ADDR_HBUF, ADDR_HOUT, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.reduceToNat] at hh
      omega
  · simp [ExecCost.add, q, wireCircuit, mkQuery_blocks]; decide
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
        c = ⟨20, 19 + ORACLE_QUERY_RISCV_CYCLES, 1, 1⟩) := by
  refine (hashMergePacket hcode s hpc kind layer word1 idx1 idx2 step l r ha0 ha1 ha2 ha3 ha4 ha5 ha6 ha7).conseq le_rfl ?_
  rintro t ans c ⟨p, a, b, d, e, f, g, _, _, _, _, _, h⟩ _
  exact ⟨p, a, b, d, e, f, g, h⟩
def RootInput (t : MachineState) (p : Node × Node) : Prop :=
  t.getMem 0x1010#64 = nodeLo0 p.1 ∧ t.getMem 0x1018#64 = nodeLo1 p.1 ∧
  t.getMem 0x1020#64 = nodeLo0 p.2 ∧ t.getMem 0x1028#64 = nodeLo1 p.2
theorem hashMergeN_input {image : Image} {base : Word}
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
        RootInput t (l, r) ∧
        c = ⟨20, 19 + ORACLE_QUERY_RISCV_CYCLES, 1, 1⟩) := by
  refine (hashMergePacket hcode s hpc kind layer word1 idx1 idx2 step l r ha0 ha1 ha2 ha3 ha4 ha5 ha6 ha7).conseq le_rfl ?_
  rintro t ans c ⟨p, a, b, d, e, f, g, _, _, _, _, buf, h⟩ _
  exact ⟨p, a, b, d, e, f, g, ⟨buf 2 (by decide), buf 3 (by decide), buf 4 (by decide), buf 5 (by decide)⟩, h⟩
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
private theorem rcIndep0      : allPcIndep rcBlk0      = true := rfl
private theorem rcIndepSetup  : allPcIndep rcBlkSetup  = true := rfl
private theorem rcIndepChk7   : allPcIndep rcBlkChk7   = true := rfl
private theorem rcIndepSet241 : allPcIndep rcBlkSet241 = true := rfl
private theorem rcIndepInitW0 : allPcIndep rcBlkInitW0 = true := rfl
private theorem rcIndepPre    : allPcIndep rcBlkPre    = true := rfl
private theorem rcIndepPost   : allPcIndep rcBlkPost   = true := rfl
private theorem rcIndepFin    : allPcIndep rcBlkFin    = true := rfl
def runChainClob : List Reg := [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x16, .x17, .x28, .x29, .x30, .x31]
private theorem rcPres0      : regFilePreserved runChainClob rcSym0.res.st.regs      = true := rfl
private theorem rcPres0All   : regFilePreserved []           rcSym0.res.st.regs      = true := rfl
private theorem rcPresSetup  : regFilePreserved runChainClob rcSymSetup.res.st.regs  = true := rfl
private theorem rcPresChk7All : regFilePreserved []          rcSymChk7.res.st.regs   = true := rfl
private theorem rcPresSet241Only : regFilePreserved [.x14]   rcSymSet241.res.st.regs = true := rfl
private theorem rcPresInitW0 : regFilePreserved runChainClob rcSymInitW0.res.st.regs = true := rfl
private theorem rcPresPre    : regFilePreserved runChainClob rcSymPre.res.st.regs    = true := rfl
private theorem rcPresPost   : regFilePreserved runChainClob rcSymPost.res.st.regs   = true := rfl
private theorem rcPresFin    : regFilePreserved runChainClob rcSymFin.res.st.regs    = true := rfl
private theorem rcMemNil0      : rcSym0.res.st.mem      = [] := rfl
private theorem rcMemNilChk7   : rcSymChk7.res.st.mem   = [] := rfl
private theorem rcMemNilSet241 : rcSymSet241.res.st.mem = [] := rfl
private theorem rcMemNilInitW0 : rcSymInitW0.res.st.mem = [] := rfl
private theorem rcMemNilPost   : rcSymPost.res.st.mem   = [] := rfl
private theorem rcMemNilFin    : rcSymFin.res.st.mem    = [] := rfl
structure ChainSites (image : Image) (base : Word) : Prop where
  test : CodeAt image (base + BitVec.ofNat 64 (4 * 16)) ((CODE_run_chain.drop 16).take 1)
  set : CodeAt image (base + BitVec.ofNat 64 (4 * 17)) ((CODE_run_chain.drop 17).take 1)
  init : CodeAt image (base + BitVec.ofNat 64 (4 * 18)) ((CODE_run_chain.drop 18).take 4)
  pre : CodeAt image (base + BitVec.ofNat 64 (4 * 22)) ((CODE_run_chain.drop 22).take 5)
  ecall : CodeAt image (base + BitVec.ofNat 64 (4 * 27)) ((CODE_run_chain.drop 27).take 1)
  post : CodeAt image (base + BitVec.ofNat 64 (4 * 28)) ((CODE_run_chain.drop 28).take 13)
  fin : CodeAt image (base + BitVec.ofNat 64 (4 * 41)) ((CODE_run_chain.drop 41).take 3)
  ret : CodeAt image (base + BitVec.ofNat 64 (4 * 44)) ((CODE_run_chain.drop 44).take 1)
private theorem chainSites {image : Image} {base : Word} (h : CodeAt image base CODE_run_chain) : ChainSites image base :=
  ⟨CodeAt.sub h 16 1 (by decide),
   CodeAt.sub h 17 1 (by decide),
   CodeAt.sub h 18 4 (by decide),
   CodeAt.sub h 22 5 (by decide),
   CodeAt.sub h 27 1 (by decide),
   CodeAt.sub h 28 13 (by decide),
   CodeAt.sub h 41 3 (by decide),
   CodeAt.sub h 44 1 (by decide)⟩
private theorem runChain_loop {image : Image} {base : Word}
    (hpre : CodeAt image (base + BitVec.ofNat 64 (4 * 22)) ((CODE_run_chain.drop 22).take 5))
    (hecall : CodeAt image (base + BitVec.ofNat 64 (4 * 27)) ((CODE_run_chain.drop 27).take 1))
    (hpost : CodeAt image (base + BitVec.ofNat 64 (4 * 28)) ((CODE_run_chain.drop 28).take 13))
    (kind layer idx1 idx2 word1 : Nat) (useStep1 : Bool) :
    ∀ (steps : Nat) (start : Nat) (_hbound : start + (steps + 1) < 128)
      (nd : Node) (s : MachineState),
      s.pc = base + BitVec.ofNat 64 (4 * 22) →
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
        (19 * (steps + 1))
        (fun t res c =>
          t.pc = base + BitVec.ofNat 64 (4 * 41) ∧
          t.getReg .x28 = nodeLo0 res ∧
          t.getReg .x29 = nodeLo1 res ∧
          t.getReg .x30 = BitVec.ofNat 64 (nodeHiBit res) ∧
          RegsPreserved runChainClob s t ∧
          MemEqOutside hashBufRange s t ∧
          c = ⟨19 * (steps + 1), (21 + ORACLE_QUERY_RISCV_CYCLES) * (steps + 1), steps + 1, steps + 1⟩) := by
  intro steps
  induction steps with
  | zero =>
    intro start _hbound nd s hpc hx5 hx10 hx11 hx12 hx13 hx14 hx16 hx17 hx28 hx29 hx30 hm8 hm32 hm40 hm48 hm56
    have hsubPre : CodeAt image (base + BitVec.ofNat 64 (4 * 22)) rcBlkPre := by
      simpa [rcBlkPre] using hpre
    have hoblPre : rcSymPre.res.obligs s := by
      simp [Result.obligs, rcSymPre.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hx10, ADDR_HBUF]; decide
    have hstPre := symRun_reloc rcSymPre rcIndepPre hsubPre s hpc hoblPre
    set u1 := rcSymPre.res.st.toState s (rcSymPre.res.pc.eval s + ((base + BitVec.ofNat 64 (4 * 22)) - 0x1000#64)) with hu1
    have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 27) := by
      simp only [hu1, SymState.toState_pc, rcSymPre.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
    have hregs1 : RegsPreserved runChainClob s u1 := SymState.regsPreserved rcPresPre s _
    have hmem1 : MemEqOutside hashBufRange s u1 := by
      apply SymState.memEqOutside s _
      intro kv hkv a ha
      have h0 := ha (0x1000, 0x1060) (by simp [hashBufRange])
      simp only [rcSymPre.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl | rfl | rfl <;>
        (intro heq; have := congrArg BitVec.toNat heq; simp [Addr.eval, E.eval, hx10, ADDR_HBUF] at this; omega)
    have hf_ec : fetch image u1 = some (.base .ECALL) := by
      rw [CodeAt.fetch_at hecall 0 0x00000073#32 rfl u1 (by simpa using hu1pc), decode_ecall]
    have hu1_5  : u1.getReg .x5  = 0#64      := by simp [hu1, rcSymPre.res, RegFile.get, E.eval, hx5]
    have hu1_10 : u1.getReg .x10 = ADDR_HBUF := by simp [hu1, rcSymPre.res, RegFile.get, E.eval, hx10]
    have hu1_11 : u1.getReg .x11 = 64#64     := by simp [hu1, rcSymPre.res, RegFile.get, E.eval, hx11]
    have hu1_12 : u1.getReg .x12 = ADDR_HOUT := by simp [hu1, rcSymPre.res, RegFile.get, E.eval, hx12]
    have hv : hashArgumentsValid u1 = true :=
      hashArgumentsValid_of u1 ADDR_HBUF ADDR_HOUT 1 hu1_10 hu1_11 hu1_12 le_rfl (by decide) (by decide) (by decide) (by decide)
    have hq : hashInput u1 = wireCircuit 1 le_rfl kind layer word1 idx1 idx2 start [nd] := by
      unfold wireCircuit
      apply hashInput_eq_mkQuery u1 ADDR_HBUF 1 le_rfl _ hu1_10 hu1_11 (by decide) (by decide)
      intro j hj
      rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 by omega) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp only [show BitVec.ofNat 64 (8 * 0) = 0#64 from rfl, BitVec.add_zero, ↓reduceIte,
          hu1, SymState.toState_getMem, rcSymPre.res, memEval, Addr.eval, E.eval, BinOp.eval,
          hx10, hx13, hx30, ADDR_HBUF]
        rw [hiMaskOf_singleton]
        exact packHdr0_or_hiMask kind layer idx1 idx2 start (nodeHiBit nd)
          (lt_trans (nodeHiBit_lt2 nd) (by decide))
      · simp [hu1, SymState.toState_getMem, rcSymPre.res, memEval, Addr.eval, E.eval, hx10, ADDR_HBUF]; exact hm8
      · simp [hu1, SymState.toState_getMem, rcSymPre.res, memEval, Addr.eval, E.eval, hx10, ADDR_HBUF, hx28, nodesPayloadWord]
      · simp [hu1, SymState.toState_getMem, rcSymPre.res, memEval, Addr.eval, E.eval, hx10, ADDR_HBUF, hx29, nodesPayloadWord]
      · simp [hu1, SymState.toState_getMem, rcSymPre.res, memEval, Addr.eval, E.eval, hx10, ADDR_HBUF, nodesPayloadWord]; exact hm32
      · simp [hu1, SymState.toState_getMem, rcSymPre.res, memEval, Addr.eval, E.eval, hx10, ADDR_HBUF, nodesPayloadWord]; exact hm40
      · simp [hu1, SymState.toState_getMem, rcSymPre.res, memEval, Addr.eval, E.eval, hx10, ADDR_HBUF, nodesPayloadWord]; exact hm48
      · simp [hu1, SymState.toState_getMem, rcSymPre.res, memEval, Addr.eval, E.eval, hx10, ADDR_HBUF, nodesPayloadWord]; exact hm56
    have hhash := SimRun.of_hash hf_ec hu1_5 hv hq
    have hsubPost : CodeAt image (base + BitVec.ofNat 64 (4 * 28)) rcBlkPost := by
      simpa [rcBlkPost] using hpost
    have hcomb := (SimRun.steps_then hstPre hhash).then_steps
      (f := fun t => rcSymPost.res.st.toState t
        (rcSymPost.res.pc.eval t + ((base + BitVec.ofNat 64 (4 * 28)) - 0x1000#64)))
      (k := rcSymPost.res.steps) (cyc := rcSymPost.res.cycles) (fun t ans c hP _ => by
        obtain ⟨c', ⟨rfl, _⟩, _, _⟩ := hP
        have hpc2 : (writeHash u1 ans).pc = base + BitVec.ofNat 64 (4 * 28) := by
          rw [writeHash_pc, hu1pc, BitVec.add_assoc]; rfl
        have hoblPost : rcSymPost.res.obligs (writeHash u1 ans) := by
          simp [Result.obligs, rcSymPost.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hu1_12, ADDR_HOUT]; decide
        exact symRun_reloc rcSymPost rcIndepPost hsubPost (writeHash u1 ans) hpc2 hoblPost)
    simp only [chainIdeal, bind_pure]
    refine (hcomb.map (fun ans => if useStep1 = true ∧ start = 0 then step1NodeOf ans else chainNodeOf ans)).conseq
      (by decide) ?_
    rintro t res c ⟨ans, ⟨v, c1, ⟨c2, ⟨rfl, rfl⟩, _, rfl⟩, _, rfl, rfl⟩, rfl⟩ _
    have hw := writeHash_getMem_words u1 ans
    rw [hu1_12] at hw
    have hu1_14 : u1.getReg .x14 = BitVec.ofNat 64 (if useStep1 = true ∧ start = 0 then HI_1 else HI_A) := by
      simp [hu1, rcSymPre.res, RegFile.get, E.eval, hx14]
    have hu1_16 : u1.getReg .x16 = 1#64 := by
      simp [hu1, rcSymPre.res, RegFile.get, E.eval, hx16]
    have hregs2 : RegsPreserved runChainClob (writeHash u1 ans)
        (rcSymPost.res.st.toState (writeHash u1 ans)
          (rcSymPost.res.pc.eval (writeHash u1 ans) + ((base + BitVec.ofNat 64 (4 * 28)) - 0x1000#64))) :=
      SymState.regsPreserved rcPresPost _ _
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [SymState.toState_pc, rcSymPost.res, E.eval, BinOp.eval, writeHash_getReg, hu1_16]
      exact bv_reloc_off base _ _ _ rfl
    · simp only [SymState.toState_getReg, rcSymPost.res, RegFile.get, E.eval, Addr.eval,
        writeHash_getReg, hu1_12, hw.1]
      split_ifs <;> simp [chainNodeOf_parts, step1NodeOf_parts]
    · simp only [SymState.toState_getReg, rcSymPost.res, RegFile.get, E.eval, Addr.eval, BinOp.eval,
        writeHash_getReg, hu1_12, hu1_14, hw.2.1, hw.2.2.1]
      split_ifs with hcond
      · exact (step1NodeOf_parts ans).2.1.symm
      · exact (chainNodeOf_parts ans).2.1.symm
    · simp only [SymState.toState_getReg, rcSymPost.res, RegFile.get, E.eval, Addr.eval, BinOp.eval,
        writeHash_getReg, hu1_12, hu1_14, hw.2.2.1]
      split_ifs with hcond
      · exact (step1NodeOf_parts ans).2.2.symm
      · exact (chainNodeOf_parts ans).2.2.symm
    · exact hregs1.trans ((writeHash_regsPreserved runChainClob u1 ans).trans hregs2 (fun _ h => h) (fun _ h => h))
        (fun _ h => h) (fun _ h => h)
    · intro a ha
      have h0 := ha (0x1000, 0x1060) (by simp [hashBufRange])
      rw [SymState.memEq_of_nil rcMemNilPost, writeHash_getMem_ne u1 ans a]
      · exact hmem1 a ha
      all_goals (rw [hu1_12]; intro heq; have := congrArg BitVec.toNat heq; simp [ADDR_HOUT] at this; omega)
    · simp [ExecCost.add, wireCircuit, mkQuery_blocks, rcSymPre.res, rcSymPost.res]; decide
  | succ k ih =>
    intro start hbound nd s hpc hx5 hx10 hx11 hx12 hx13 hx14 hx16 hx17 hx28 hx29 hx30 hm8 hm32 hm40 hm48 hm56
    have hsubPre : CodeAt image (base + BitVec.ofNat 64 (4 * 22)) rcBlkPre := by
      simpa [rcBlkPre] using hpre
    have hoblPre : rcSymPre.res.obligs s := by
      simp [Result.obligs, rcSymPre.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hx10, ADDR_HBUF]; decide
    have hstPre := symRun_reloc rcSymPre rcIndepPre hsubPre s hpc hoblPre
    set u1 := rcSymPre.res.st.toState s (rcSymPre.res.pc.eval s + ((base + BitVec.ofNat 64 (4 * 22)) - 0x1000#64)) with hu1
    have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 27) := by
      simp only [hu1, SymState.toState_pc, rcSymPre.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
    have hregs1 : RegsPreserved runChainClob s u1 := SymState.regsPreserved rcPresPre s _
    have hmem1 : MemEqOutside hashBufRange s u1 := by
      apply SymState.memEqOutside s _
      intro kv hkv a ha
      have h0 := ha (0x1000, 0x1060) (by simp [hashBufRange])
      simp only [rcSymPre.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl | rfl | rfl <;>
        (intro heq; have := congrArg BitVec.toNat heq; simp [Addr.eval, E.eval, hx10, ADDR_HBUF] at this; omega)
    have hf_ec : fetch image u1 = some (.base .ECALL) := by
      rw [CodeAt.fetch_at hecall 0 0x00000073#32 rfl u1 (by simpa using hu1pc), decode_ecall]
    have hu1_5  : u1.getReg .x5  = 0#64      := by simp [hu1, rcSymPre.res, RegFile.get, E.eval, hx5]
    have hu1_10 : u1.getReg .x10 = ADDR_HBUF := by simp [hu1, rcSymPre.res, RegFile.get, E.eval, hx10]
    have hu1_11 : u1.getReg .x11 = 64#64     := by simp [hu1, rcSymPre.res, RegFile.get, E.eval, hx11]
    have hu1_12 : u1.getReg .x12 = ADDR_HOUT := by simp [hu1, rcSymPre.res, RegFile.get, E.eval, hx12]
    have hu1_13 : u1.getReg .x13 = packHdr0 0 kind layer idx1 idx2 start 0 := by
      simp [hu1, rcSymPre.res, RegFile.get, E.eval, hx13]
    have hu1_14 : u1.getReg .x14 = BitVec.ofNat 64 (if useStep1 = true ∧ start = 0 then HI_1 else HI_A) := by
      simp [hu1, rcSymPre.res, RegFile.get, E.eval, hx14]
    have hu1_16 : u1.getReg .x16 = BitVec.ofNat 64 (k + 2) := by
      simp [hu1, rcSymPre.res, RegFile.get, E.eval, hx16]
    have hu1_17 : u1.getReg .x17 = (1#64 <<< 33) := by
      simp [hu1, rcSymPre.res, RegFile.get, E.eval, hx17]
    have hv : hashArgumentsValid u1 = true :=
      hashArgumentsValid_of u1 ADDR_HBUF ADDR_HOUT 1 hu1_10 hu1_11 hu1_12 le_rfl (by decide) (by decide) (by decide) (by decide)
    have hq : hashInput u1 = wireCircuit 1 le_rfl kind layer word1 idx1 idx2 start [nd] := by
      unfold wireCircuit
      apply hashInput_eq_mkQuery u1 ADDR_HBUF 1 le_rfl _ hu1_10 hu1_11 (by decide) (by decide)
      intro j hj
      rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 by omega) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp only [show BitVec.ofNat 64 (8 * 0) = 0#64 from rfl, BitVec.add_zero, ↓reduceIte,
          hu1, SymState.toState_getMem, rcSymPre.res, memEval, Addr.eval, E.eval, BinOp.eval,
          hx10, hx13, hx30, ADDR_HBUF]
        rw [hiMaskOf_singleton]
        exact packHdr0_or_hiMask kind layer idx1 idx2 start (nodeHiBit nd)
          (lt_trans (nodeHiBit_lt2 nd) (by decide))
      · simp [hu1, SymState.toState_getMem, rcSymPre.res, memEval, Addr.eval, E.eval, hx10, ADDR_HBUF]; exact hm8
      · simp [hu1, SymState.toState_getMem, rcSymPre.res, memEval, Addr.eval, E.eval, hx10, ADDR_HBUF, hx28, nodesPayloadWord]
      · simp [hu1, SymState.toState_getMem, rcSymPre.res, memEval, Addr.eval, E.eval, hx10, ADDR_HBUF, hx29, nodesPayloadWord]
      · simp [hu1, SymState.toState_getMem, rcSymPre.res, memEval, Addr.eval, E.eval, hx10, ADDR_HBUF, nodesPayloadWord]; exact hm32
      · simp [hu1, SymState.toState_getMem, rcSymPre.res, memEval, Addr.eval, E.eval, hx10, ADDR_HBUF, nodesPayloadWord]; exact hm40
      · simp [hu1, SymState.toState_getMem, rcSymPre.res, memEval, Addr.eval, E.eval, hx10, ADDR_HBUF, nodesPayloadWord]; exact hm48
      · simp [hu1, SymState.toState_getMem, rcSymPre.res, memEval, Addr.eval, E.eval, hx10, ADDR_HBUF, nodesPayloadWord]; exact hm56
    have hhash := SimRun.of_hash hf_ec hu1_5 hv hq
    have hsubPost : CodeAt image (base + BitVec.ofNat 64 (4 * 28)) rcBlkPost := by
      simpa [rcBlkPost] using hpost
    have hstep1 := (SimRun.steps_then hstPre hhash).then_steps
      (f := fun t => rcSymPost.res.st.toState t
        (rcSymPost.res.pc.eval t + ((base + BitVec.ofNat 64 (4 * 28)) - 0x1000#64)))
      (k := rcSymPost.res.steps) (cyc := rcSymPost.res.cycles) (fun t ans c hP _ => by
        obtain ⟨c', ⟨rfl, _⟩, _, _⟩ := hP
        have hpc2 : (writeHash u1 ans).pc = base + BitVec.ofNat 64 (4 * 28) := by
          rw [writeHash_pc, hu1pc, BitVec.add_assoc]; rfl
        have hoblPost : rcSymPost.res.obligs (writeHash u1 ans) := by
          simp [Result.obligs, rcSymPost.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hu1_12, ADDR_HOUT]; decide
        exact symRun_reloc rcSymPost rcIndepPost hsubPost (writeHash u1 ans) hpc2 hoblPost)
    change SimRun image s (hQuery _ >>= fun ans => chainIdeal kind layer idx1 idx2 word1 useStep1 (start + 1) (k + 1) _) _ _
    have hbind := hstep1.bind
      (ideal₂ := fun ans => chainIdeal kind layer idx1 idx2 word1 useStep1 (start + 1) (k + 1)
        (if useStep1 = true ∧ start = 0 then step1NodeOf ans else chainNodeOf ans))
      (m₂ := 19 * (k + 1))
      (P₂ := fun u2 _ _ t res c =>
        t.pc = base + BitVec.ofNat 64 (4 * 41) ∧
        t.getReg .x28 = nodeLo0 res ∧
        t.getReg .x29 = nodeLo1 res ∧
        t.getReg .x30 = BitVec.ofNat 64 (nodeHiBit res) ∧
        RegsPreserved runChainClob u2 t ∧
        MemEqOutside hashBufRange u2 t ∧
        c = ⟨19 * (k + 1), (21 + ORACLE_QUERY_RISCV_CYCLES) * (k + 1), k + 1, k + 1⟩)
      fun u2 ans c1 hP1 _ => by
      obtain ⟨v, c1', ⟨c2', ⟨rfl, rfl⟩, _, rfl⟩, _, rfl, rfl⟩ := hP1
      have hw := writeHash_getMem_words u1 ans
      rw [hu1_12] at hw
      have hdec : BitVec.ofNat 64 (k + 2) + 0xffffffffffffffff#64 = BitVec.ofNat 64 (k + 1) :=
        bv_add_neg_one (by omega)
      have hne0 : BitVec.ofNat 64 (k + 1) ≠ 0#64 := by
        intro h; have := congrArg BitVec.toNat h
        rw [bv_ofNat_toNat_of_lt (by omega)] at this; simp at this
      set pcPost := rcSymPost.res.pc.eval (writeHash u1 ans) + ((base + BitVec.ofNat 64 (4 * 28)) - 0x1000#64)
      have hpc2 : (rcSymPost.res.st.toState (writeHash u1 ans) pcPost).pc =
          base + BitVec.ofNat 64 (4 * 22) := by
        simp only [pcPost, SymState.toState_pc, rcSymPost.res, E.eval, BinOp.eval, writeHash_getReg, hu1_16,
          hdec, CmpOp.eval, bne_iff_ne, if_pos hne0]
        exact bv_reloc_off base _ _ _ rfl
      have hbuf_eq : ∀ off : Word, (off = 8#64 ∨ off = 32#64 ∨ off = 40#64 ∨ off = 48#64 ∨ off = 56#64) →
          (rcSymPost.res.st.toState (writeHash u1 ans) pcPost).getMem (ADDR_HBUF + off) = s.getMem (ADDR_HBUF + off) := by
        intro off hoff
        rw [SymState.memEq_of_nil rcMemNilPost, writeHash_getMem_ne u1 ans (ADDR_HBUF + off)]
        · rcases hoff with rfl | rfl | rfl | rfl | rfl <;>
            simp [hu1, SymState.toState_getMem, rcSymPre.res, memEval, Addr.eval, E.eval, hx10, ADDR_HBUF]
        all_goals (rw [hu1_12]; rcases hoff with rfl | rfl | rfl | rfl | rfl <;> decide)
      exact ih (start + 1) (by omega)
        (if useStep1 = true ∧ start = 0 then step1NodeOf ans else chainNodeOf ans)
        (rcSymPost.res.st.toState (writeHash u1 ans) pcPost) hpc2
        (by simp [rcSymPost.res, RegFile.get, E.eval, hu1_5])
        (by simp [rcSymPost.res, RegFile.get, E.eval, hu1_10])
        (by simp [rcSymPost.res, RegFile.get, E.eval, hu1_11])
        (by simp [rcSymPost.res, RegFile.get, E.eval, hu1_12])
        (by simp [rcSymPost.res, RegFile.get, E.eval, BinOp.eval, hu1_13, hu1_17]; exact packHdr0_add_step kind layer idx1 idx2 start (by omega))
        (by simp [rcSymPost.res, RegFile.get, E.eval, HI_A])
        (by simp [rcSymPost.res, RegFile.get, E.eval, BinOp.eval, hu1_16, hdec])
        (by simp [rcSymPost.res, RegFile.get, E.eval, hu1_17])
        (by simp only [SymState.toState_getReg, rcSymPost.res, RegFile.get, E.eval, Addr.eval, writeHash_getReg, hu1_12, hw.1]
            split_ifs <;> simp [chainNodeOf_parts, step1NodeOf_parts])
        (by simp only [SymState.toState_getReg, rcSymPost.res, RegFile.get, E.eval, Addr.eval, BinOp.eval, writeHash_getReg, hu1_12, hu1_14, hw.2.1, hw.2.2.1]
            split_ifs with hc
            · exact (step1NodeOf_parts ans).2.1.symm
            · exact (chainNodeOf_parts ans).2.1.symm)
        (by simp only [SymState.toState_getReg, rcSymPost.res, RegFile.get, E.eval, Addr.eval, BinOp.eval, writeHash_getReg, hu1_12, hu1_14, hw.2.2.1]
            split_ifs with hc
            · exact (step1NodeOf_parts ans).2.2.symm
            · exact (chainNodeOf_parts ans).2.2.symm)
        (by rw [hbuf_eq 8#64 (by simp), hm8])
        (by rw [hbuf_eq 32#64 (by simp), hm32])
        (by rw [hbuf_eq 40#64 (by simp), hm40])
        (by rw [hbuf_eq 48#64 (by simp), hm48])
        (by rw [hbuf_eq 56#64 (by simp), hm56])
    refine hbind.conseq (by simp [rcSymPre.res, rcSymPost.res]; omega) ?_
    rintro t res c ⟨u2, ans, c1, c2, ⟨v, c1', ⟨c2', ⟨rfl, rfl⟩, _, rfl⟩, _, rfl, rfl⟩, _,
      ⟨htpc, h28, h29, h30, hregT, hmemT, rfl⟩, _, rfl⟩ _
    set pcPost2 := rcSymPost.res.pc.eval (writeHash u1 ans) + ((base + BitVec.ofNat 64 (4 * 28)) - 0x1000#64)
    have hregs2 : RegsPreserved runChainClob (writeHash u1 ans)
        (rcSymPost.res.st.toState (writeHash u1 ans) pcPost2) :=
      SymState.regsPreserved rcPresPost _ pcPost2
    have hmem12 : MemEqOutside hashBufRange s (rcSymPost.res.st.toState (writeHash u1 ans) pcPost2) := by
      intro a ha
      have h0 := ha (0x1000, 0x1060) (by simp [hashBufRange])
      rw [SymState.memEq_of_nil rcMemNilPost, writeHash_getMem_ne u1 ans a]
      · exact hmem1 a ha
      all_goals (rw [hu1_12]; intro heq; have := congrArg BitVec.toNat heq; simp [ADDR_HOUT] at this; omega)
    refine ⟨htpc, h28, h29, h30, ?_, hmem12.trans hmemT, ?_⟩
    · exact hregs1.trans ((writeHash_regsPreserved runChainClob u1 ans).trans
        (hregs2.trans hregT (fun _ h => h) (fun _ h => h)) (fun _ h => h) (fun _ h => h))
        (fun _ h => h) (fun _ h => h)
    · simp only [ExecCost.add, wireCircuit, mkQuery_blocks, rcSymPre.res, rcSymPost.res]
      congr 1 <;> ring
private theorem chainCore {image : Image} {base : Word}
    (hcode : ChainSites image base) (s : MachineState) (u0 : MachineState) (extra : Nat)
    (hregs0 : RegsPreserved runChainClob s u0) (hmem0 : ∀ a, u0.getMem a = s.getMem a)
    (hu0_regs : ∀ r, r ≠ .x7 → u0.getReg r = s.getReg r)
    (hz : s.getReg .x16 = 0#64 → Steps image s 1 1 (s.setPC (base + BitVec.ofNat 64 (4 * 44))))
    (hs : s.getReg .x16 ≠ 0#64 → Steps image s (16+extra) (16+extra)
      (rcSymSetup.res.st.toState u0 (rcSymSetup.res.pc.eval u0 + ((base + BitVec.ofNat 64 (4 * 1)) - 0x1000#64))))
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
      (26 + extra + 19 * steps)
      (fun t res c =>
        t.pc = s.getReg .x1 &&& ~~~1#64 ∧
        t.getReg .x10 = nodeLo0 res ∧
        t.getReg .x11 = nodeLo1 res ∧
        t.getReg .x12 = BitVec.ofNat 64 (nodeHiBit res) ∧
        RegsPreserved runChainClob s t ∧
        MemEqOutside hashBufRange s t ∧
        c.steps ≤ 26 + extra + 19 * steps ∧
        c.cycles ≤ 26 + extra + (21 + ORACLE_QUERY_RISCV_CYCLES) * steps ∧
        c.blocks = steps ∧
        c.calls = steps) := by
  cases steps with
  | zero =>
    have st := hz ha6
    have hr := Steps.of_ret hcode.ret 0 rfl (s.setPC (base + BitVec.ofNat 64 (4 * 44))) (by simp; rfl)
    refine (SimRun.of_steps_val nd (st.trans hr)).conseq (by omega) ?_
    rintro t res c ⟨rfl,rfl,rfl⟩ _
    exact ⟨rfl,ha0,ha1,ha2,fun _ _ => rfl,fun _ _ => rfl,by dsimp; omega,by dsimp; omega,rfl,rfl⟩
  | succ k =>
    have hne0 : BitVec.ofNat 64 (k + 1) ≠ 0#64 := by
      intro h; have := congrArg BitVec.toNat h
      rw [bv_ofNat_toNat_of_lt (by omega)] at this; simp at this
    have hstSetup := hs (fun h => hne0 (ha6.symm.trans h))
    set u1 := rcSymSetup.res.st.toState u0 (rcSymSetup.res.pc.eval u0 + ((base + BitVec.ofNat 64 (4 * 1)) - 0x1000#64)) with hu1
    have hregs1 : RegsPreserved runChainClob u0 u1 := SymState.regsPreserved rcPresSetup u0 _
    have hmem1 : MemEqOutside hashBufRange u0 u1 := by
      apply SymState.memEqOutside u0 _
      intro kv hkv a ha
      have h0 := ha (0x1000, 0x1060) (by simp [hashBufRange])
      simp only [rcSymSetup.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl | rfl | rfl | rfl | rfl <;>
        (intro heq; have := congrArg BitVec.toNat heq; simp [Addr.eval] at this; omega)
    have hreach18 : ∃ u2 : MachineState, ∃ k18 cyc18 : Nat,
        k18 ≤ 2 ∧ cyc18 ≤ 2 ∧
        Steps image u1 k18 cyc18 u2 ∧
        u2.pc = base + BitVec.ofNat 64 (4 * 18) ∧
        u2.getReg .x14 = BitVec.ofNat 64 (if useStep1 = true ∧ start = 0 then HI_1 else HI_A) ∧
        RegsPreserved [.x14] u1 u2 ∧
        (∀ a, u2.getMem a = u1.getMem a) := by
      by_cases hstZero : start = 0
      · subst hstZero
        have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 16) := by
          simp (disch := decide) only [hu1, SymState.toState_pc, rcSymSetup.res, E.eval, CmpOp.eval, hu0_regs, ha5, ↓reduceIte]
          exact bv_reloc_off base _ _ _ rfl
        have hsubChk7 : CodeAt image (base + BitVec.ofNat 64 (4 * 16)) rcBlkChk7 := by
          simpa [rcBlkChk7] using hcode.test
        have hstChk7 := symRun_reloc rcSymChk7 rcIndepChk7 hsubChk7 u1 hu1pc
          (by simp [Result.obligs, rcSymChk7.res, Oblig.all])
        set u1a := rcSymChk7.res.st.toState u1 _ with hu1a
        have hu1_17 : u1.getReg .x17 = if useStep1 then 1#64 else 0#64 := by
          simp (disch := decide) [hu1, rcSymSetup.res, RegFile.get, E.eval, hu0_regs, ha7]
        cases useStep1 with
        | false =>
          refine ⟨u1a, 1, 1, by omega, by omega, hstChk7, ?_, ?_, ?_, SymState.memEq_of_nil rcMemNilChk7 u1 _⟩
          · simp only [hu1a, SymState.toState_pc, rcSymChk7.res, E.eval, CmpOp.eval, hu1_17, ↓reduceIte]
            exact bv_reloc_off base _ _ _ rfl
          · simp [hu1a, rcSymChk7.res, RegFile.get, E.eval, hu1, rcSymSetup.res, HI_A]
          · intro r _; exact SymState.regsPreserved rcPresChk7All u1 _ r (by simp)
        | true =>
          have hu1apc : u1a.pc = base + BitVec.ofNat 64 (4 * 17) := by
            simp only [hu1a, SymState.toState_pc, rcSymChk7.res, E.eval, CmpOp.eval, hu1_17]
            exact bv_reloc_off base _ _ _ rfl
          have hsubSet241 : CodeAt image (base + BitVec.ofNat 64 (4 * 17)) rcBlkSet241 := by
            simpa [rcBlkSet241] using hcode.set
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
        have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 18) := by
          simp (disch := decide) only [hu1, SymState.toState_pc, rcSymSetup.res, E.eval, CmpOp.eval, hu0_regs, ha5,
            bne_iff_ne, if_pos hstNe]
          exact bv_reloc_off base _ _ _ rfl
        refine ⟨u1, 0, 0, by omega, by omega, Steps.refl u1, hu1pc, ?_, RegsPreserved.refl _ _, fun _ => rfl⟩
        simp (disch := decide) [hu1, rcSymSetup.res, RegFile.get, E.eval, hstZero, HI_A]
    obtain ⟨u2, k18, cyc18, hk18, hcyc18, hst18, hu2pc, hu2_14, hu2_regs, hu2_mem⟩ := hreach18
    have hsubInitW0 : CodeAt image (base + BitVec.ofNat 64 (4 * 18)) rcBlkInitW0 := by
      simpa [rcBlkInitW0] using hcode.init
    have hstInitW0 := symRun_reloc rcSymInitW0 rcIndepInitW0 hsubInitW0 u2 hu2pc
      (by simp [Result.obligs, rcSymInitW0.res, Oblig.all])
    set u3 := rcSymInitW0.res.st.toState u2 _ with hu3
    have hu3pc : u3.pc = base + BitVec.ofNat 64 (4 * 22) := by
      simp only [hu3, SymState.toState_pc, rcSymInitW0.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
    have hregs3 : RegsPreserved runChainClob u2 u3 := SymState.regsPreserved rcPresInitW0 u2 _
    have hmem3 : ∀ a, u3.getMem a = u2.getMem a := SymState.memEq_of_nil rcMemNilInitW0 u2 _
    have hu2_of_u1 : ∀ r : Reg, r ≠ .x14 → u2.getReg r = u1.getReg r := fun r hr =>
      hu2_regs r (by simp [hr])
    have hloop := runChain_loop hcode.pre hcode.ecall hcode.post kind layer idx1 idx2 word1 useStep1 k start hbound nd u3 hu3pc
      (by simp (disch := decide) [hu3, rcSymInitW0.res, RegFile.get, E.eval, hu2_of_u1, hu1, rcSymSetup.res])
      (by simp (disch := decide) [hu3, rcSymInitW0.res, RegFile.get, E.eval, hu2_of_u1, hu1, rcSymSetup.res, ADDR_HBUF])
      (by simp (disch := decide) [hu3, rcSymInitW0.res, RegFile.get, E.eval, hu2_of_u1, hu1, rcSymSetup.res])
      (by simp (disch := decide) [hu3, rcSymInitW0.res, RegFile.get, E.eval, hu2_of_u1, hu1, rcSymSetup.res, ADDR_HOUT])
      (by simp only [hu3, SymState.toState_getReg, rcSymInitW0.res, RegFile.get, E.eval, BinOp.eval,
            hu2_of_u1 .x13 (by decide), hu2_of_u1 .x15 (by decide)]
          simp (disch := decide) only [hu1, SymState.toState_getReg, rcSymSetup.res, RegFile.get, E.eval, hu0_regs, ha3, ha5]
          exact packHdr0_or_step kind layer idx1 idx2 start (by omega))
      (by simp (disch := decide) [hu3, rcSymInitW0.res, RegFile.get, E.eval, hu2_14])
      (by simp (disch := decide) [hu3, rcSymInitW0.res, RegFile.get, E.eval, hu2_of_u1, hu1, rcSymSetup.res, hu0_regs, ha6])
      (by simp (disch := decide) [hu3, rcSymInitW0.res, RegFile.get, E.eval, BinOp.eval])
      (by simp (disch := decide) [hu3, rcSymInitW0.res, RegFile.get, E.eval, hu2_of_u1, hu1, rcSymSetup.res, hu0_regs, ha0])
      (by simp (disch := decide) [hu3, rcSymInitW0.res, RegFile.get, E.eval, hu2_of_u1, hu1, rcSymSetup.res, hu0_regs, ha1])
      (by simp (disch := decide) [hu3, rcSymInitW0.res, RegFile.get, E.eval, hu2_of_u1, hu1, rcSymSetup.res, hu0_regs, ha2])
      (by rw [hmem3, hu2_mem]; simp (disch := decide) [hu1, SymState.toState_getMem, rcSymSetup.res, memEval, Addr.eval, E.eval, hu0_regs, ha4, ADDR_HBUF])
      (by rw [hmem3, hu2_mem]; simp (disch := decide) [hu1, SymState.toState_getMem, rcSymSetup.res, memEval, Addr.eval, E.eval, ADDR_HBUF])
      (by rw [hmem3, hu2_mem]; simp (disch := decide) [hu1, SymState.toState_getMem, rcSymSetup.res, memEval, Addr.eval, E.eval, ADDR_HBUF])
      (by rw [hmem3, hu2_mem]; simp (disch := decide) [hu1, SymState.toState_getMem, rcSymSetup.res, memEval, Addr.eval, E.eval, ADDR_HBUF])
      (by rw [hmem3, hu2_mem]; simp (disch := decide) [hu1, SymState.toState_getMem, rcSymSetup.res, memEval, Addr.eval, E.eval, ADDR_HBUF])
    have hpre := (hstSetup.trans (hst18.trans hstInitW0))
    have hsubFin : CodeAt image (base + BitVec.ofNat 64 (4 * 41)) rcBlkFin := by
      simpa [rcBlkFin] using hcode.fin
    have hcomb := (SimRun.steps_then hpre hloop).then_steps
      (f := fun t =>
        let u := rcSymFin.res.st.toState t (rcSymFin.res.pc.eval t + ((base + BitVec.ofNat 64 (4 * 41)) - 0x1000#64))
        u.setPC (u.getReg .x1 &&& ~~~1#64))
      (k := rcSymFin.res.steps + 1) (cyc := rcSymFin.res.cycles + 1) (fun t res c hP _ => by
        obtain ⟨c', ⟨htpc, _⟩, _, _⟩ := hP
        have hstFin := symRun_reloc rcSymFin rcIndepFin hsubFin t htpc
          (by simp [Result.obligs, rcSymFin.res, Oblig.all])
        set u := rcSymFin.res.st.toState t _ with hu
        have hupc : u.pc = base + BitVec.ofNat 64 (4 * 44) := by
          simp only [hu, SymState.toState_pc, rcSymFin.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
        exact hstFin.trans (Steps.of_ret hcode.ret 0 rfl u (by simpa using hupc)))
    refine hcomb.conseq (by simp [rcSym0.res, rcSymSetup.res, rcSymInitW0.res, rcSymFin.res]; omega) ?_
    rintro t res c ⟨v, c1, ⟨c2, ⟨hvpc, hv28, hv29, hv30, hvRegs, hvMem, rfl⟩, _, rfl⟩, _, rfl, rfl⟩ _
    have hregPre : RegsPreserved runChainClob s u3 :=
      hregs0.trans (hregs1.trans ((hu2_regs.mono (by decide)).trans hregs3 (fun _ h => h) (fun _ h => h))
        (fun _ h => h) (fun _ h => h)) (fun _ h => h) (fun _ h => h)
    set pcFin := rcSymFin.res.pc.eval v + ((base + BitVec.ofNat 64 (4 * 41)) - 0x1000#64)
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
      (26 + 19 * steps)
      (fun t res c =>
        t.pc = s.getReg .x1 &&& ~~~1#64 ∧
        t.getReg .x10 = nodeLo0 res ∧
        t.getReg .x11 = nodeLo1 res ∧
        t.getReg .x12 = BitVec.ofNat 64 (nodeHiBit res) ∧
        RegsPreserved runChainClob s t ∧
        MemEqOutside hashBufRange s t ∧
        c.steps ≤ 26 + 19 * steps ∧
        c.cycles ≤ 26 + (21 + ORACLE_QUERY_RISCV_CYCLES) * steps ∧
        c.blocks = steps ∧
        c.calls = steps) := by
  have hsub0 : CodeAt image base rcBlk0 := by
    simpa [rcBlk0] using CodeAt.sub hcode 0 1 (by decide)
  have hobl0 : rcSym0.res.obligs s := by simp [Result.obligs, rcSym0.res, Oblig.all]
  have hst0 := symRun_reloc rcSym0 rcIndep0 hsub0 s hpc hobl0
  set u0 := rcSym0.res.st.toState s (rcSym0.res.pc.eval s + (base - 0x1000#64)) with hu0
  refine chainCore (chainSites hcode) s u0 0 (SymState.regsPreserved rcPres0 s _)
    (SymState.memEq_of_nil rcMemNil0 s _) (fun r _ => SymState.regsPreserved rcPres0All s _ r (by simp)) ?_ ?_
    kind layer idx1 idx2 word1 start steps useStep1 nd hbound ha0 ha1 ha2 ha3 ha4 ha5 ha6 ha7
  · intro h
    have eq : u0.pc = base + BitVec.ofNat 64 (4 * 44) := by
      simp only [hu0, SymState.toState_pc, rcSym0.res, E.eval, CmpOp.eval, h, ↓reduceIte]
      exact bv_reloc_eq base _ _ rfl
    rwa [show s.setPC (base + BitVec.ofNat 64 (4 * 44)) = u0 by refine MachineState.ext' ?_ rfl rfl eq.symm rfl rfl rfl rfl; funext r; cases r <;> rfl]
  · intro h
    have hu0pc : u0.pc = base + BitVec.ofNat 64 (4 * 1) := by
      simp only [hu0, SymState.toState_pc, rcSym0.res, E.eval, CmpOp.eval, beq_iff_eq, h, ↓reduceIte]
      exact bv_reloc_eq base _ _ rfl
    have hsubSetup : CodeAt image (base + BitVec.ofNat 64 (4 * 1)) rcBlkSetup := by
      simpa [rcBlkSetup] using CodeAt.sub hcode 1 15 (by decide)
    have hoblSetup : rcSymSetup.res.obligs u0 := by simp [Result.obligs, rcSymSetup.res, Oblig.all]
    have hstSetup := symRun_reloc rcSymSetup rcIndepSetup hsubSetup u0 hu0pc hoblSetup
    exact hst0.trans hstSetup
namespace Survive
def runCode : List (BitVec 32) := [0x08080663#32, 0x00050e13#32, 0x00058e93#32, 0x00060f13#32, 0x00001537#32, 0x00e53423#32, 0x02053023#32, 0x02053423#32, 0x02053823#32, 0x02053c23#32, 0x1d5013ef#32, 0x08700713#32, 0x00079663#32, 0x00088463#32, 0x08f00713#32, 0x02179313#32, 0x0066e6b3#32, 0x01b59893#32, 0x028f1393#32, 0x0076e333#32, 0x389013ef#32, 0x01063f83#32, 0x02efffb3#32, 0x08700713#32, 0x007e9e93#32, 0x007ede93#32, 0x039f9393#32, 0x007eeeb3#32, 0x007fdf13#32, 0x011686b3#32, 0xfff80813#32, 0xfc0816e3#32, 0x000e0513#32, 0x000e8593#32, 0x000f0613#32, 0x00008067#32]
private def rcBlkInitW0Vf : List (BitVec 32) := (runCode.drop 15).take 3
shrincs_block rcSymInitW0Vf := symRun {} rcBlkInitW0Vf 0x1000#64 8
private theorem rcIndepInitW0Vf : allPcIndep rcBlkInitW0Vf = true := rfl
private theorem rcPresInitW0Vf : regFilePreserved runChainClob rcSymInitW0Vf.res.st.regs = true := rfl
private theorem rcMemNilInitW0Vf : rcSymInitW0Vf.res.st.mem = [] := rfl
shrincs_block front := symRun {} (runCode.take 1) VF_PC_run_chain 1
shrincs_block body := follow {} (VF_PC_run_chain + 4#64) ((runCode.drop 1).take 10)
  SymState.init [(hashPC,hashBody),(VF_PC_run_chain + 44#64,(runCode.drop 11).take 2)]
def extTailCode : List (BitVec 32) := [0x00653023#32, 0x01c53823#32, 0x01d53c23#32, 0x00000073#32, 0x00063e03#32, 0x00863e83#32, 0x00038067#32]
theorem extTailAt : CodeAt verifyImage 0x2d10#64 extTailCode := by
  have h := CodeAt.sub codeAt_ext 90 7 (by rw [extWords_length]; decide)
  rwa [show (extWords.drop 90).take 7 = extTailCode by decide +kernel,
    show (0x2ba8#64 : Word) + BitVec.ofNat 64 (4 * 90) = 0x2d10#64 from by decide] at h
shrincs_block rcPreVf := follow {} (VF_PC_run_chain + 72#64) ((runCode.drop 18).take 3)
  SymState.init [(0x2d10#64, extTailCode.take 3)]
shrincs_block rcExtPostVf := symRun {} (extTailCode.drop 4) 0x2d20#64 6
shrincs_block rcPostVf := symRun {} ((runCode.drop 21).take 11) (VF_PC_run_chain + 84#64) 20
private theorem runChain_loop_vf {image : Image}
    (hpre : CodeAt image (VF_PC_run_chain + 72#64) ((runCode.drop 18).take 3))
    (hext : CodeAt image 0x2d10#64 extTailCode)
    (hpost : CodeAt image (VF_PC_run_chain + 84#64) ((runCode.drop 21).take 11))
    (kind layer idx1 idx2 word1 : Nat) (useStep1 : Bool) :
    ∀ (steps : Nat) (start : Nat) (_hbound : start + (steps + 1) < 128)
      (nd : Node) (s : MachineState),
      s.pc = VF_PC_run_chain + 72#64 →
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
          t.pc = VF_PC_run_chain + 128#64 ∧
          t.getReg .x28 = nodeLo0 res ∧
          t.getReg .x29 = nodeLo1 res ∧
          t.getReg .x30 = BitVec.ofNat 64 (nodeHiBit res) ∧
          RegsPreserved runChainClob s t ∧
          MemEqOutside hashBufRange s t ∧
          c = ⟨21 * (steps + 1), (23 + ORACLE_QUERY_RISCV_CYCLES) * (steps + 1), steps + 1, steps + 1⟩) := by
  intro steps
  induction steps with
  | zero =>
    intro start _hbound nd s hpc hx5 hx10 hx11 hx12 hx13 hx14 hx16 hx17 hx28 hx29 hx30 hm8 hm32 hm40 hm48 hm56
    have hoblPre : rcPreVf.res.obligs s := by
      simp [Result.obligs, rcPreVf.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hx10, ADDR_HBUF]; decide
    have hstPre := follow_run rcPreVf hpre ⟨CodeAt.sub hext 0 3 (by decide), trivial⟩ s hpc hoblPre
    set u1 := rcPreVf.res.toState s with hu1
    have hu1pc : u1.pc = 0x2d1c#64 := rfl
    have hu1_7 : u1.getReg .x7 = VF_PC_run_chain + 84#64 := rfl
    have hregs1 : RegsPreserved runChainClob s u1 := SymState.regsPreserved rfl s _
    have hmem1 : MemEqOutside hashBufRange s u1 := by
      apply SymState.memEqOutside s _
      intro kv hkv a ha
      have h0 := ha (0x1000, 0x1060) (by simp [hashBufRange])
      simp only [rcPreVf.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl | rfl | rfl <;>
        (intro heq; have := congrArg BitVec.toNat heq; simp [Addr.eval, E.eval, hx10, ADDR_HBUF] at this; omega)
    have hf_ec : fetch image u1 = some (.base .ECALL) := by
      rw [CodeAt.fetch_at hext 3 0x00000073#32 rfl u1 hu1pc, decode_ecall]
    have hu1_5  : u1.getReg .x5  = 0#64      := by simp [hu1, rcPreVf.res, RegFile.get, E.eval, hx5]
    have hu1_10 : u1.getReg .x10 = ADDR_HBUF := by simp [hu1, rcPreVf.res, RegFile.get, E.eval, hx10]
    have hu1_11 : u1.getReg .x11 = 64#64     := by simp [hu1, rcPreVf.res, RegFile.get, E.eval, hx11]
    have hu1_12 : u1.getReg .x12 = ADDR_HOUT := by simp [hu1, rcPreVf.res, RegFile.get, E.eval, hx12]
    have hv : hashArgumentsValid u1 = true :=
      hashArgumentsValid_of u1 ADDR_HBUF ADDR_HOUT 1 hu1_10 hu1_11 hu1_12 le_rfl (by decide) (by decide) (by decide) (by decide)
    have hq : hashInput u1 = wireCircuit 1 le_rfl kind layer word1 idx1 idx2 start [nd] := by
      unfold wireCircuit
      apply hashInput_eq_mkQuery u1 ADDR_HBUF 1 le_rfl _ hu1_10 hu1_11 (by decide) (by decide)
      intro j hj
      rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 by omega) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp only [show BitVec.ofNat 64 (8 * 0) = 0#64 from rfl, BitVec.add_zero, ↓reduceIte,
          hu1, SymState.toState_getMem, rcPreVf.res, memEval, Addr.eval, E.eval, BinOp.eval,
          hx10, hx13, hx30, ADDR_HBUF]
        rw [hiMaskOf_singleton]
        exact packHdr0_or_hiMask kind layer idx1 idx2 start (nodeHiBit nd)
          (lt_trans (nodeHiBit_lt2 nd) (by decide))
      · simp [hu1, SymState.toState_getMem, rcPreVf.res, memEval, Addr.eval, E.eval, hx10, ADDR_HBUF]; exact hm8
      · simp [hu1, SymState.toState_getMem, rcPreVf.res, memEval, Addr.eval, E.eval, hx10, ADDR_HBUF, hx28, nodesPayloadWord]
      · simp [hu1, SymState.toState_getMem, rcPreVf.res, memEval, Addr.eval, E.eval, hx10, ADDR_HBUF, hx29, nodesPayloadWord]
      · simp [hu1, SymState.toState_getMem, rcPreVf.res, memEval, Addr.eval, E.eval, hx10, ADDR_HBUF, nodesPayloadWord]; exact hm32
      · simp [hu1, SymState.toState_getMem, rcPreVf.res, memEval, Addr.eval, E.eval, hx10, ADDR_HBUF, nodesPayloadWord]; exact hm40
      · simp [hu1, SymState.toState_getMem, rcPreVf.res, memEval, Addr.eval, E.eval, hx10, ADDR_HBUF, nodesPayloadWord]; exact hm48
      · simp [hu1, SymState.toState_getMem, rcPreVf.res, memEval, Addr.eval, E.eval, hx10, ADDR_HBUF, nodesPayloadWord]; exact hm56
    have hhash := SimRun.of_hash hf_ec hu1_5 hv hq
    have hcomb := (SimRun.steps_then hstPre hhash).then_steps
      (f := fun t => rcPostVf.res.toState (rcExtPostVf.res.toState t))
      (k := rcExtPostVf.res.steps + rcPostVf.res.steps)
      (cyc := rcExtPostVf.res.cycles + rcPostVf.res.cycles) (fun t ans c hP _ => by
        obtain ⟨c', ⟨rfl, _⟩, _, _⟩ := hP
        have hpc2 : (writeHash u1 ans).pc = 0x2d20#64 := by
          rw [writeHash_pc, hu1pc]; rfl
        have hoblExt : rcExtPostVf.res.obligs (writeHash u1 ans) := by
          simp [Result.obligs, rcExtPostVf.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hu1_12, ADDR_HOUT]; decide
        have hstExt := symRun_sound rcExtPostVf (CodeAt.sub hext 4 3 (by decide)) (writeHash u1 ans) hpc2 hoblExt
        have hpc3 : (rcExtPostVf.res.toState (writeHash u1 ans)).pc = VF_PC_run_chain + 84#64 := by
          simp only [Result.toState_pc, rcExtPostVf.res, E.eval, writeHash_getReg, hu1_7]; rfl
        have hoblPost : rcPostVf.res.obligs (rcExtPostVf.res.toState (writeHash u1 ans)) := by
          simp [Result.obligs, rcPostVf.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hu1_12, ADDR_HOUT]; decide
        exact hstExt.trans (symRun_sound rcPostVf hpost _ hpc3 hoblPost))
    simp only [chainIdeal, bind_pure]
    refine (hcomb.map (fun ans => if useStep1 = true ∧ start = 0 then step1NodeOf ans else chainNodeOf ans)).conseq
      (by decide) ?_
    rintro t res c ⟨ans, ⟨v, c1, ⟨c2, ⟨rfl, rfl⟩, _, rfl⟩, _, rfl, rfl⟩, rfl⟩ _
    have hw := writeHash_getMem_words u1 ans
    rw [hu1_12] at hw
    have hu1_14 : u1.getReg .x14 = BitVec.ofNat 64 (if useStep1 = true ∧ start = 0 then HI_1 else HI_A) := by
      simp [hu1, rcPreVf.res, RegFile.get, E.eval, hx14]
    have hu1_16 : u1.getReg .x16 = 1#64 := by
      simp [hu1, rcPreVf.res, RegFile.get, E.eval, hx16]
    have hregs2 : RegsPreserved runChainClob (writeHash u1 ans)
        (rcPostVf.res.toState (rcExtPostVf.res.toState (writeHash u1 ans))) :=
      (SymState.regsPreserved (st := rcExtPostVf.res.st) rfl _ _).trans
        (SymState.regsPreserved (st := rcPostVf.res.st) rfl _ _) (fun _ h => h) (fun _ h => h)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [Result.toState_pc, rcPostVf.res, E.eval, BinOp.eval, writeHash_getReg, hu1_16]
    · simp only [Result.toState_getReg, rcPostVf.res, rcExtPostVf.res, RegFile.get, E.eval, Addr.eval,
        writeHash_getReg, hu1_12, hw.1]
      split_ifs <;> simp [chainNodeOf_parts, step1NodeOf_parts]
    · simp only [Result.toState_getReg, rcPostVf.res, rcExtPostVf.res, RegFile.get, E.eval, Addr.eval, BinOp.eval,
        writeHash_getReg, hu1_12, hu1_14, hw.2.1, hw.2.2.1]
      split_ifs with hcond
      · exact (step1NodeOf_parts ans).2.1.symm
      · exact (chainNodeOf_parts ans).2.1.symm
    · simp only [Result.toState_getReg, rcPostVf.res, rcExtPostVf.res, RegFile.get, E.eval, Addr.eval, BinOp.eval,
        writeHash_getReg, hu1_12, hu1_14, hw.2.2.1]
      split_ifs with hcond
      · exact (step1NodeOf_parts ans).2.2.symm
      · exact (chainNodeOf_parts ans).2.2.symm
    · exact hregs1.trans ((writeHash_regsPreserved runChainClob u1 ans).trans hregs2 (fun _ h => h) (fun _ h => h))
        (fun _ h => h) (fun _ h => h)
    · intro a ha
      have h0 := ha (0x1000, 0x1060) (by simp [hashBufRange])
      rw [show (rcPostVf.res.toState (rcExtPostVf.res.toState (writeHash u1 ans))).getMem a = (writeHash u1 ans).getMem a from rfl, writeHash_getMem_ne u1 ans a]
      · exact hmem1 a ha
      all_goals (rw [hu1_12]; intro heq; have := congrArg BitVec.toNat heq; simp [ADDR_HOUT] at this; omega)
    · simp [ExecCost.add, wireCircuit, mkQuery_blocks, rcPreVf.res, rcExtPostVf.res, rcPostVf.res]; decide
  | succ k ih =>
    intro start hbound nd s hpc hx5 hx10 hx11 hx12 hx13 hx14 hx16 hx17 hx28 hx29 hx30 hm8 hm32 hm40 hm48 hm56
    have hoblPre : rcPreVf.res.obligs s := by
      simp [Result.obligs, rcPreVf.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hx10, ADDR_HBUF]; decide
    have hstPre := follow_run rcPreVf hpre ⟨CodeAt.sub hext 0 3 (by decide), trivial⟩ s hpc hoblPre
    set u1 := rcPreVf.res.toState s with hu1
    have hu1pc : u1.pc = 0x2d1c#64 := rfl
    have hu1_7 : u1.getReg .x7 = VF_PC_run_chain + 84#64 := rfl
    have hregs1 : RegsPreserved runChainClob s u1 := SymState.regsPreserved rfl s _
    have hmem1 : MemEqOutside hashBufRange s u1 := by
      apply SymState.memEqOutside s _
      intro kv hkv a ha
      have h0 := ha (0x1000, 0x1060) (by simp [hashBufRange])
      simp only [rcPreVf.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl | rfl | rfl <;>
        (intro heq; have := congrArg BitVec.toNat heq; simp [Addr.eval, E.eval, hx10, ADDR_HBUF] at this; omega)
    have hf_ec : fetch image u1 = some (.base .ECALL) := by
      rw [CodeAt.fetch_at hext 3 0x00000073#32 rfl u1 hu1pc, decode_ecall]
    have hu1_5  : u1.getReg .x5  = 0#64      := by simp [hu1, rcPreVf.res, RegFile.get, E.eval, hx5]
    have hu1_10 : u1.getReg .x10 = ADDR_HBUF := by simp [hu1, rcPreVf.res, RegFile.get, E.eval, hx10]
    have hu1_11 : u1.getReg .x11 = 64#64     := by simp [hu1, rcPreVf.res, RegFile.get, E.eval, hx11]
    have hu1_12 : u1.getReg .x12 = ADDR_HOUT := by simp [hu1, rcPreVf.res, RegFile.get, E.eval, hx12]
    have hu1_13 : u1.getReg .x13 = packHdr0 0 kind layer idx1 idx2 start 0 := by
      simp [hu1, rcPreVf.res, RegFile.get, E.eval, hx13]
    have hu1_14 : u1.getReg .x14 = BitVec.ofNat 64 (if useStep1 = true ∧ start = 0 then HI_1 else HI_A) := by
      simp [hu1, rcPreVf.res, RegFile.get, E.eval, hx14]
    have hu1_16 : u1.getReg .x16 = BitVec.ofNat 64 (k + 2) := by
      simp [hu1, rcPreVf.res, RegFile.get, E.eval, hx16]
    have hu1_17 : u1.getReg .x17 = (1#64 <<< 33) := by
      simp [hu1, rcPreVf.res, RegFile.get, E.eval, hx17]
    have hv : hashArgumentsValid u1 = true :=
      hashArgumentsValid_of u1 ADDR_HBUF ADDR_HOUT 1 hu1_10 hu1_11 hu1_12 le_rfl (by decide) (by decide) (by decide) (by decide)
    have hq : hashInput u1 = wireCircuit 1 le_rfl kind layer word1 idx1 idx2 start [nd] := by
      unfold wireCircuit
      apply hashInput_eq_mkQuery u1 ADDR_HBUF 1 le_rfl _ hu1_10 hu1_11 (by decide) (by decide)
      intro j hj
      rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 by omega) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp only [show BitVec.ofNat 64 (8 * 0) = 0#64 from rfl, BitVec.add_zero, ↓reduceIte,
          hu1, SymState.toState_getMem, rcPreVf.res, memEval, Addr.eval, E.eval, BinOp.eval,
          hx10, hx13, hx30, ADDR_HBUF]
        rw [hiMaskOf_singleton]
        exact packHdr0_or_hiMask kind layer idx1 idx2 start (nodeHiBit nd)
          (lt_trans (nodeHiBit_lt2 nd) (by decide))
      · simp [hu1, SymState.toState_getMem, rcPreVf.res, memEval, Addr.eval, E.eval, hx10, ADDR_HBUF]; exact hm8
      · simp [hu1, SymState.toState_getMem, rcPreVf.res, memEval, Addr.eval, E.eval, hx10, ADDR_HBUF, hx28, nodesPayloadWord]
      · simp [hu1, SymState.toState_getMem, rcPreVf.res, memEval, Addr.eval, E.eval, hx10, ADDR_HBUF, hx29, nodesPayloadWord]
      · simp [hu1, SymState.toState_getMem, rcPreVf.res, memEval, Addr.eval, E.eval, hx10, ADDR_HBUF, nodesPayloadWord]; exact hm32
      · simp [hu1, SymState.toState_getMem, rcPreVf.res, memEval, Addr.eval, E.eval, hx10, ADDR_HBUF, nodesPayloadWord]; exact hm40
      · simp [hu1, SymState.toState_getMem, rcPreVf.res, memEval, Addr.eval, E.eval, hx10, ADDR_HBUF, nodesPayloadWord]; exact hm48
      · simp [hu1, SymState.toState_getMem, rcPreVf.res, memEval, Addr.eval, E.eval, hx10, ADDR_HBUF, nodesPayloadWord]; exact hm56
    have hhash := SimRun.of_hash hf_ec hu1_5 hv hq
    have hstep1 := (SimRun.steps_then hstPre hhash).then_steps
      (f := fun t => rcPostVf.res.toState (rcExtPostVf.res.toState t))
      (k := rcExtPostVf.res.steps + rcPostVf.res.steps)
      (cyc := rcExtPostVf.res.cycles + rcPostVf.res.cycles) (fun t ans c hP _ => by
        obtain ⟨c', ⟨rfl, _⟩, _, _⟩ := hP
        have hpc2 : (writeHash u1 ans).pc = 0x2d20#64 := by
          rw [writeHash_pc, hu1pc]; rfl
        have hoblExt : rcExtPostVf.res.obligs (writeHash u1 ans) := by
          simp [Result.obligs, rcExtPostVf.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hu1_12, ADDR_HOUT]; decide
        have hstExt := symRun_sound rcExtPostVf (CodeAt.sub hext 4 3 (by decide)) (writeHash u1 ans) hpc2 hoblExt
        have hpc3 : (rcExtPostVf.res.toState (writeHash u1 ans)).pc = VF_PC_run_chain + 84#64 := by
          simp only [Result.toState_pc, rcExtPostVf.res, E.eval, writeHash_getReg, hu1_7]; rfl
        have hoblPost : rcPostVf.res.obligs (rcExtPostVf.res.toState (writeHash u1 ans)) := by
          simp [Result.obligs, rcPostVf.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hu1_12, ADDR_HOUT]; decide
        exact hstExt.trans (symRun_sound rcPostVf hpost _ hpc3 hoblPost))
    change SimRun image s (hQuery _ >>= fun ans => chainIdeal kind layer idx1 idx2 word1 useStep1 (start + 1) (k + 1) _) _ _
    have hbind := hstep1.bind
      (ideal₂ := fun ans => chainIdeal kind layer idx1 idx2 word1 useStep1 (start + 1) (k + 1)
        (if useStep1 = true ∧ start = 0 then step1NodeOf ans else chainNodeOf ans))
      (m₂ := 19 * (k + 1))
      (P₂ := fun u2 _ _ t res c =>
        t.pc = VF_PC_run_chain + 128#64 ∧
        t.getReg .x28 = nodeLo0 res ∧
        t.getReg .x29 = nodeLo1 res ∧
        t.getReg .x30 = BitVec.ofNat 64 (nodeHiBit res) ∧
        RegsPreserved runChainClob u2 t ∧
        MemEqOutside hashBufRange u2 t ∧
        c = ⟨19 * (k + 1), (21 + ORACLE_QUERY_RISCV_CYCLES) * (k + 1), k + 1, k + 1⟩)
      fun u2 ans c1 hP1 _ => by
      obtain ⟨v, c1', ⟨c2', ⟨rfl, rfl⟩, _, rfl⟩, _, rfl, rfl⟩ := hP1
      have hw := writeHash_getMem_words u1 ans
      rw [hu1_12] at hw
      have hdec : BitVec.ofNat 64 (k + 2) + 0xffffffffffffffff#64 = BitVec.ofNat 64 (k + 1) :=
        bv_add_neg_one (by omega)
      have hne0 : BitVec.ofNat 64 (k + 1) ≠ 0#64 := by
        intro h; have := congrArg BitVec.toNat h
        rw [bv_ofNat_toNat_of_lt (by omega)] at this; simp at this
      have hpc2 : (rcPostVf.res.toState (rcExtPostVf.res.toState (writeHash u1 ans))).pc =
          VF_PC_run_chain + 72#64 := by
        simp only [Result.toState_pc, rcPostVf.res, E.eval, BinOp.eval, writeHash_getReg, hu1_16,
          hdec, CmpOp.eval, bne_iff_ne, if_pos hne0]
      have hbuf_eq : ∀ off : Word, (off = 8#64 ∨ off = 32#64 ∨ off = 40#64 ∨ off = 48#64 ∨ off = 56#64) →
          (rcPostVf.res.toState (rcExtPostVf.res.toState (writeHash u1 ans))).getMem (ADDR_HBUF + off) = s.getMem (ADDR_HBUF + off) := by
        intro off hoff
        rw [show (rcPostVf.res.toState (rcExtPostVf.res.toState (writeHash u1 ans))).getMem (ADDR_HBUF + off) = (writeHash u1 ans).getMem (ADDR_HBUF + off) from rfl, writeHash_getMem_ne u1 ans (ADDR_HBUF + off)]
        · rcases hoff with rfl | rfl | rfl | rfl | rfl <;>
            simp [hu1, SymState.toState_getMem, rcPreVf.res, memEval, Addr.eval, E.eval, hx10, ADDR_HBUF]
        all_goals (rw [hu1_12]; rcases hoff with rfl | rfl | rfl | rfl | rfl <;> decide)
      exact ih (start + 1) (by omega)
        (if useStep1 = true ∧ start = 0 then step1NodeOf ans else chainNodeOf ans)
        (rcPostVf.res.toState (rcExtPostVf.res.toState (writeHash u1 ans))) hpc2
        (by simp [rcPostVf.res, rcExtPostVf.res, RegFile.get, E.eval, hu1_5])
        (by simp [rcPostVf.res, rcExtPostVf.res, RegFile.get, E.eval, hu1_10])
        (by simp [rcPostVf.res, rcExtPostVf.res, RegFile.get, E.eval, hu1_11])
        (by simp [rcPostVf.res, rcExtPostVf.res, RegFile.get, E.eval, hu1_12])
        (by simp [rcPostVf.res, rcExtPostVf.res, RegFile.get, E.eval, BinOp.eval, hu1_13, hu1_17]; exact packHdr0_add_step kind layer idx1 idx2 start (by omega))
        (by simp [rcPostVf.res, rcExtPostVf.res, RegFile.get, E.eval, HI_A])
        (by simp [rcPostVf.res, rcExtPostVf.res, RegFile.get, E.eval, BinOp.eval, hu1_16, hdec])
        (by simp [rcPostVf.res, rcExtPostVf.res, RegFile.get, E.eval, hu1_17])
        (by simp only [Result.toState_getReg, rcPostVf.res, rcExtPostVf.res, RegFile.get, E.eval, Addr.eval, writeHash_getReg, hu1_12, hw.1]
            split_ifs <;> simp [chainNodeOf_parts, step1NodeOf_parts])
        (by simp only [Result.toState_getReg, rcPostVf.res, rcExtPostVf.res, RegFile.get, E.eval, Addr.eval, BinOp.eval, writeHash_getReg, hu1_12, hu1_14, hw.2.1, hw.2.2.1]
            split_ifs with hc
            · exact (step1NodeOf_parts ans).2.1.symm
            · exact (chainNodeOf_parts ans).2.1.symm)
        (by simp only [Result.toState_getReg, rcPostVf.res, rcExtPostVf.res, RegFile.get, E.eval, Addr.eval, BinOp.eval, writeHash_getReg, hu1_12, hu1_14, hw.2.2.1]
            split_ifs with hc
            · exact (step1NodeOf_parts ans).2.2.symm
            · exact (chainNodeOf_parts ans).2.2.symm)
        (by rw [hbuf_eq 8#64 (by simp), hm8])
        (by rw [hbuf_eq 32#64 (by simp), hm32])
        (by rw [hbuf_eq 40#64 (by simp), hm40])
        (by rw [hbuf_eq 48#64 (by simp), hm48])
        (by rw [hbuf_eq 56#64 (by simp), hm56])
    refine hbind.conseq (by simp [rcPreVf.res, rcExtPostVf.res, rcPostVf.res]; omega) ?_
    rintro t res c ⟨u2, ans, c1, c2, ⟨v, c1', ⟨c2', ⟨rfl, rfl⟩, _, rfl⟩, _, rfl, rfl⟩, _,
      ⟨htpc, h28, h29, h30, hregT, hmemT, rfl⟩, _, rfl⟩ _
    have hregs2 : RegsPreserved runChainClob (writeHash u1 ans)
        (rcPostVf.res.toState (rcExtPostVf.res.toState (writeHash u1 ans))) :=
      (SymState.regsPreserved (st := rcExtPostVf.res.st) rfl _ _).trans (SymState.regsPreserved (st := rcPostVf.res.st) rfl _ _) (fun _ h => h) (fun _ h => h)
    have hmem12 : MemEqOutside hashBufRange s (rcPostVf.res.toState (rcExtPostVf.res.toState (writeHash u1 ans))) := by
      intro a ha
      have h0 := ha (0x1000, 0x1060) (by simp [hashBufRange])
      rw [show (rcPostVf.res.toState (rcExtPostVf.res.toState (writeHash u1 ans))).getMem a = (writeHash u1 ans).getMem a from rfl, writeHash_getMem_ne u1 ans a]
      · exact hmem1 a ha
      all_goals (rw [hu1_12]; intro heq; have := congrArg BitVec.toNat heq; simp [ADDR_HOUT] at this; omega)
    refine ⟨htpc, h28, h29, h30, ?_, hmem12.trans hmemT, ?_⟩
    · exact hregs1.trans ((writeHash_regsPreserved runChainClob u1 ans).trans
        (hregs2.trans hregT (fun _ h => h) (fun _ h => h)) (fun _ h => h) (fun _ h => h))
        (fun _ h => h) (fun _ h => h)
    · simp only [ExecCost.add, wireCircuit, mkQuery_blocks, rcPreVf.res, rcExtPostVf.res, rcPostVf.res]
      congr 1 <;> ring
theorem runChainVf {image : Image} (hh : CodeAt image hashPC hashBody) (hext : CodeAt image 0x2d10#64 extTailCode)
    (hcode : CodeAt image VF_PC_run_chain runCode) (s : MachineState) (hpc : s.pc = VF_PC_run_chain)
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
  let base := VF_PC_run_chain - 16#64
  have htest : CodeAt image (base + BitVec.ofNat 64 (4 * 17)) ((CODE_run_chain.drop 16).take 1) := by
    have h := CodeAt.sub hcode 13 1 (by decide)
    rwa [show VF_PC_run_chain + BitVec.ofNat 64 (4 * 13) = (VF_PC_run_chain - 16#64) + BitVec.ofNat 64 (4 * 17) from by decide,
      show (runCode.drop 13).take 1 = (CODE_run_chain.drop 16).take 1 from by decide] at h
  have hset : CodeAt image (base + BitVec.ofNat 64 (4 * 18)) ((CODE_run_chain.drop 17).take 1) := by
    have h := CodeAt.sub hcode 14 1 (by decide)
    rwa [show VF_PC_run_chain + BitVec.ofNat 64 (4 * 14) = (VF_PC_run_chain - 16#64) + BitVec.ofNat 64 (4 * 18) from by decide,
      show (runCode.drop 14).take 1 = (CODE_run_chain.drop 17).take 1 from by decide] at h
  have hinit : CodeAt image (base + BitVec.ofNat 64 (4 * 19)) rcBlkInitW0Vf := by
    have h := CodeAt.sub hcode 15 3 (by decide)
    rwa [show VF_PC_run_chain + BitVec.ofNat 64 (4 * 15) = (VF_PC_run_chain - 16#64) + BitVec.ofNat 64 (4 * 19) from by decide] at h
  have hpre : CodeAt image (VF_PC_run_chain + 72#64) ((runCode.drop 18).take 3) := by
    have h := CodeAt.sub hcode 18 3 (by decide)
    rwa [show VF_PC_run_chain + BitVec.ofNat 64 (4 * 18) = VF_PC_run_chain + 72#64 from by decide] at h
  have hpost : CodeAt image (VF_PC_run_chain + 84#64) ((runCode.drop 21).take 11) := by
    have h := CodeAt.sub hcode 21 11 (by decide)
    rwa [show VF_PC_run_chain + BitVec.ofNat 64 (4 * 21) = VF_PC_run_chain + 84#64 from by decide] at h
  have hfin : CodeAt image (VF_PC_run_chain + 128#64) ((CODE_run_chain.drop 41).take 3) := by
    have h := CodeAt.sub hcode 32 3 (by decide)
    rwa [show VF_PC_run_chain + BitVec.ofNat 64 (4 * 32) = VF_PC_run_chain + 128#64 from by decide,
      show (runCode.drop 32).take 3 = (CODE_run_chain.drop 41).take 3 from by decide] at h
  have hret : CodeAt image (VF_PC_run_chain + 140#64) ((CODE_run_chain.drop 44).take 1) := by
    have h := CodeAt.sub hcode 35 1 (by decide)
    rwa [show VF_PC_run_chain + BitVec.ofNat 64 (4 * 35) = VF_PC_run_chain + 140#64 from by decide,
      show (runCode.drop 35).take 1 = (CODE_run_chain.drop 44).take 1 from by decide] at h
  have st0 := symRun_sound front (CodeAt.sub hcode 0 1 (by decide)) s hpc trivial
  obtain ⟨a, ha⟩ : ∃ u, u = front.res.toState s := ⟨_, rfl⟩
  rw [← ha] at st0
  have ra : RegsPreserved [] s a := ha ▸ SymState.regsPreserved rfl s _
  have ma : ∀ q, a.getMem q = s.getMem q := fun q => by rw [ha]; exact SymState.memEq_of_nil (st := front.res.st) rfl s _ q
  cases steps with
  | zero =>
    have a_pc : a.pc = VF_PC_run_chain + 140#64 := by
      rw [ha]; simp only [Result.toState_pc, front.res, E.eval, CmpOp.eval, ha6, ↓reduceIte]; rfl
    have hr := Steps.of_ret hret 0 rfl a a_pc
    refine (SimRun.of_steps_val nd (st0.trans hr)).conseq (by simp [front.res]) ?_
    rintro t res c ⟨rfl, rfl, rfl⟩ _
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, by dsimp [front.res]; omega, by dsimp [front.res]; omega, rfl, rfl⟩
    · show a.getReg .x1 &&& ~~~1#64 = _; rw [ra .x1 (by simp)]
    · rw [MachineState.getReg_setPC, ra .x10 (by simp), ha0]
    · rw [MachineState.getReg_setPC, ra .x11 (by simp), ha1]
    · rw [MachineState.getReg_setPC, ra .x12 (by simp), ha2]
    · intro r _; rw [MachineState.getReg_setPC]; exact ra r (by simp)
    · intro q _; rw [MachineState.getMem_setPC]; exact ma q
  | succ k =>
    have hne0 : BitVec.ofNat 64 (k + 1) ≠ 0#64 := by
      intro h; have := congrArg BitVec.toNat h
      rw [bv_ofNat_toNat_of_lt (by omega)] at this; simp at this
    have a_pc : a.pc = VF_PC_run_chain + 4#64 := by
      rw [ha]; simp only [Result.toState_pc, front.res, E.eval, CmpOp.eval, ha6, beq_iff_eq, if_neg hne0]; rfl
    have st1 := follow_run body (CodeAt.sub hcode 1 10 (by decide))
      ⟨hh, CodeAt.sub hcode 11 2 (by decide), trivial⟩ a a_pc (by simp [Result.obligs, body.res, Oblig.all])
    obtain ⟨u1, hu1⟩ : ∃ u, u = body.res.toState a := ⟨_, rfl⟩
    rw [← hu1] at st1
    have hregs1a : RegsPreserved runChainClob a u1 := hu1 ▸ SymState.regsPreserved rfl a _
    have hregs1 : RegsPreserved runChainClob s u1 :=
      (ra.mono (by decide)).trans hregs1a (fun _ h => h) (fun _ h => h)
    have hmem1a : MemEqOutside hashBufRange a u1 := by
      rw [hu1]; apply SymState.memEqOutside a _
      intro kv hkv q hq
      have h0 := hq (0x1000, 0x1060) (by simp [hashBufRange])
      simp only [body.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl | rfl | rfl | rfl | rfl <;>
        (intro heq; have := congrArg BitVec.toNat heq; simp [Addr.eval] at this; omega)
    have hmem1 : MemEqOutside hashBufRange s u1 := fun q hq => (hmem1a q hq).trans (ma q)
    have a_reg : ∀ r, a.getReg r = s.getReg r := fun r => ra r (by simp)
    have hreach19 : ∃ u2 : MachineState, ∃ k19 cyc19 : Nat,
        k19 ≤ 2 ∧ cyc19 ≤ 2 ∧
        Steps image u1 k19 cyc19 u2 ∧
        u2.pc = base + BitVec.ofNat 64 (4 * 19) ∧
        u2.getReg .x14 = BitVec.ofNat 64 (if useStep1 = true ∧ start = 0 then HI_1 else HI_A) ∧
        RegsPreserved [.x14] u1 u2 ∧
        (∀ q, u2.getMem q = u1.getMem q) := by
      by_cases hstZero : start = 0
      · subst hstZero
        have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 17) := by
          rw [hu1]; simp only [Result.toState_pc, body.res, E.eval, CmpOp.eval, a_reg, ha5, ↓reduceIte]; rfl
        have hsubChk7 : CodeAt image (base + BitVec.ofNat 64 (4 * 17)) rcBlkChk7 := by simpa [rcBlkChk7] using htest
        have hstChk7 := symRun_reloc rcSymChk7 rcIndepChk7 hsubChk7 u1 hu1pc
          (by simp [Result.obligs, rcSymChk7.res, Oblig.all])
        set u1a := rcSymChk7.res.st.toState u1 _ with hu1a
        have hu1_17 : u1.getReg .x17 = if useStep1 then 1#64 else 0#64 := by
          rw [hu1]; simp only [Result.toState_getReg, body.res, RegFile.get, E.eval, a_reg, ha7]
        cases useStep1 with
        | false =>
          refine ⟨u1a, 1, 1, by omega, by omega, hstChk7, ?_, ?_, ?_, SymState.memEq_of_nil rcMemNilChk7 u1 _⟩
          · simp only [hu1a, SymState.toState_pc, rcSymChk7.res, E.eval, CmpOp.eval, hu1_17, ↓reduceIte]
            exact bv_reloc_off base _ _ _ rfl
          · simp only [hu1a, SymState.toState_getReg, rcSymChk7.res, RegFile.get, E.eval, hu1, Result.toState_getReg, body.res, HI_A]; rfl
          · intro r _; exact SymState.regsPreserved rcPresChk7All u1 _ r (by simp)
        | true =>
          have hu1apc : u1a.pc = base + BitVec.ofNat 64 (4 * 18) := by
            simp only [hu1a, SymState.toState_pc, rcSymChk7.res, E.eval, CmpOp.eval, hu1_17]
            exact bv_reloc_off base _ _ _ rfl
          have hsubSet241 : CodeAt image (base + BitVec.ofNat 64 (4 * 18)) rcBlkSet241 := by simpa [rcBlkSet241] using hset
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
          · intro q; rw [SymState.memEq_of_nil rcMemNilSet241, SymState.memEq_of_nil rcMemNilChk7]
      · have hstNe : BitVec.ofNat 64 start ≠ 0#64 := by
          intro h; have := congrArg BitVec.toNat h
          rw [bv_ofNat_toNat_of_lt (by omega)] at this; simp at this; exact hstZero this
        have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 19) := by
          rw [hu1]; simp only [Result.toState_pc, body.res, E.eval, CmpOp.eval, a_reg, ha5, bne_iff_ne, if_pos hstNe]; rfl
        refine ⟨u1, 0, 0, by omega, by omega, Steps.refl u1, hu1pc, ?_, RegsPreserved.refl _ _, fun _ => rfl⟩
        rw [hu1]; simp only [Result.toState_getReg, body.res, RegFile.get, E.eval, hstZero, HI_A, and_false, ite_false]
    obtain ⟨u2, k19, cyc19, hk19, hcyc19, hst19, hu2pc, hu2_14, hu2_regs, hu2_mem⟩ := hreach19
    have hstInitW0 := symRun_reloc rcSymInitW0Vf rcIndepInitW0Vf hinit u2 hu2pc
      (by simp [Result.obligs, rcSymInitW0Vf.res, Oblig.all])
    set u3 := rcSymInitW0Vf.res.st.toState u2 _ with hu3
    have hu3pc : u3.pc = base + BitVec.ofNat 64 (4 * 22) := by
      simp only [hu3, SymState.toState_pc, rcSymInitW0Vf.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
    have hregs3 : RegsPreserved runChainClob u2 u3 := SymState.regsPreserved rcPresInitW0Vf u2 _
    have hmem3 : ∀ q, u3.getMem q = u2.getMem q := SymState.memEq_of_nil rcMemNilInitW0Vf u2 _
    have hu2_of_u1 : ∀ r : Reg, r ≠ .x14 → u2.getReg r = u1.getReg r := fun r hr => hu2_regs r (by simp [hr])
    have hloop := runChain_loop_vf hpre hext hpost kind layer idx1 idx2 word1 useStep1 k start hbound nd u3 (hu3pc.trans (by decide))
      (by simp (disch := decide) [hu3, rcSymInitW0Vf.res, RegFile.get, E.eval, hu2_of_u1, hu1, Result.toState_getReg, body.res])
      (by simp (disch := decide) [hu3, rcSymInitW0Vf.res, RegFile.get, E.eval, hu2_of_u1, hu1, Result.toState_getReg, body.res, ADDR_HBUF])
      (by simp (disch := decide) [hu3, rcSymInitW0Vf.res, RegFile.get, E.eval, hu2_of_u1, hu1, Result.toState_getReg, body.res])
      (by simp (disch := decide) [hu3, rcSymInitW0Vf.res, RegFile.get, E.eval, hu2_of_u1, hu1, Result.toState_getReg, body.res, ADDR_HOUT])
      (by simp only [hu3, SymState.toState_getReg, rcSymInitW0Vf.res, RegFile.get, E.eval, BinOp.eval,
            hu2_of_u1 .x13 (by decide), hu2_of_u1 .x15 (by decide)]
          simp (disch := decide) only [hu1, Result.toState_getReg, body.res, RegFile.get, E.eval, a_reg, ha3, ha5]
          exact packHdr0_or_step kind layer idx1 idx2 start (by omega))
      (by simp (disch := decide) [hu3, rcSymInitW0Vf.res, RegFile.get, E.eval, hu2_14])
      (by simp (disch := decide) [hu3, rcSymInitW0Vf.res, RegFile.get, E.eval, hu2_of_u1, hu1, Result.toState_getReg, body.res, a_reg, ha6])
      (by simp (disch := decide) only [hu3, SymState.toState_getReg, rcSymInitW0Vf.res, RegFile.get, E.eval, BinOp.eval,
            hu2_of_u1 .x11 (by decide), hu1, Result.toState_getReg, body.res]; decide)
      (by simp (disch := decide) [hu3, rcSymInitW0Vf.res, RegFile.get, E.eval, hu2_of_u1, hu1, Result.toState_getReg, body.res, a_reg, ha0])
      (by simp (disch := decide) [hu3, rcSymInitW0Vf.res, RegFile.get, E.eval, hu2_of_u1, hu1, Result.toState_getReg, body.res, a_reg, ha1])
      (by simp (disch := decide) [hu3, rcSymInitW0Vf.res, RegFile.get, E.eval, hu2_of_u1, hu1, Result.toState_getReg, body.res, a_reg, ha2])
      (by rw [hmem3, hu2_mem, hu1]; simp (disch := decide) [Result.toState_getMem, body.res, memEval, Addr.eval, E.eval, a_reg, ha4, ADDR_HBUF])
      (by rw [hmem3, hu2_mem, hu1]; simp (disch := decide) [Result.toState_getMem, body.res, memEval, Addr.eval, E.eval, ADDR_HBUF])
      (by rw [hmem3, hu2_mem, hu1]; simp (disch := decide) [Result.toState_getMem, body.res, memEval, Addr.eval, E.eval, ADDR_HBUF])
      (by rw [hmem3, hu2_mem, hu1]; simp (disch := decide) [Result.toState_getMem, body.res, memEval, Addr.eval, E.eval, ADDR_HBUF])
      (by rw [hmem3, hu2_mem, hu1]; simp (disch := decide) [Result.toState_getMem, body.res, memEval, Addr.eval, E.eval, ADDR_HBUF])
    have hpreStep := (st0.trans st1).trans (hst19.trans hstInitW0)
    have hsubFin : CodeAt image (VF_PC_run_chain + 128#64) rcBlkFin := by simpa [rcBlkFin] using hfin
    have hcomb := (SimRun.steps_then hpreStep hloop).then_steps
      (f := fun t =>
        let u := rcSymFin.res.st.toState t (rcSymFin.res.pc.eval t + ((VF_PC_run_chain + 128#64) - 0x1000#64))
        u.setPC (u.getReg .x1 &&& ~~~1#64))
      (k := rcSymFin.res.steps + 1) (cyc := rcSymFin.res.cycles + 1) (fun t res c hP _ => by
        obtain ⟨c', ⟨htpc, _⟩, _, _⟩ := hP
        have hstFin := symRun_reloc rcSymFin rcIndepFin hsubFin t htpc
          (by simp [Result.obligs, rcSymFin.res, Oblig.all])
        set u := rcSymFin.res.st.toState t _ with hu
        have hupc : u.pc = VF_PC_run_chain + 140#64 := by
          simp only [hu, SymState.toState_pc, rcSymFin.res, E.eval]; decide
        exact hstFin.trans (Steps.of_ret hret 0 rfl u (by simpa using hupc)))
    refine hcomb.conseq (by simp [front.res, body.res, rcSymInitW0Vf.res, rcSymFin.res]; omega) ?_
    rintro t res c ⟨v, c1, ⟨c2, ⟨hvpc, hv28, hv29, hv30, hvRegs, hvMem, rfl⟩, _, rfl⟩, _, rfl, rfl⟩ _
    have hregPre : RegsPreserved runChainClob s u3 :=
      hregs1.trans ((hu2_regs.mono (by decide)).trans hregs3 (fun _ h => h) (fun _ h => h))
        (fun _ h => h) (fun _ h => h)
    set pcFin := rcSymFin.res.pc.eval v + ((VF_PC_run_chain + 128#64) - 0x1000#64)
    have hregFin : RegsPreserved runChainClob v (rcSymFin.res.st.toState v pcFin) :=
      SymState.regsPreserved rcPresFin v pcFin
    have hregAll : RegsPreserved runChainClob s (rcSymFin.res.st.toState v pcFin) :=
      hregPre.trans (hvRegs.trans hregFin (fun _ h => h) (fun _ h => h)) (fun _ h => h) (fun _ h => h)
    have hmemPre : MemEqOutside hashBufRange s u3 := fun q hq => by
      rw [hmem3, hu2_mem]; exact hmem1 q hq
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · change (rcSymFin.res.st.toState v pcFin).getReg .x1 &&& ~~~1#64 = _
      rw [hregAll .x1 (by decide)]
    · simp [rcSymFin.res, RegFile.get, E.eval, hv28]
    · simp [rcSymFin.res, RegFile.get, E.eval, hv29]
    · simp [rcSymFin.res, RegFile.get, E.eval, hv30]
    · intro r hr; rw [MachineState.getReg_setPC]; exact hregAll r hr
    · intro q hq; rw [MachineState.getMem_setPC, SymState.memEq_of_nil rcMemNilFin]; exact (hmemPre.trans hvMem) q hq
    · simp [ExecCost.add, front.res, body.res, rcSymInitW0Vf.res, rcSymFin.res]; omega
    · simp [ExecCost.add, front.res, body.res, rcSymInitW0Vf.res, rcSymFin.res]; omega
    · simp [ExecCost.add]
    · simp [ExecCost.add]
def c1Code : List (BitVec 32) := [0x1cc01eef#32, 0x02d37333#32, 0x00759593#32, 0x0075d593#32, 0x03931393#32, 0x0075e5b3#32, 0x00735613#32, 0x00008067#32]
shrincs_block c1Start := follow {} VF_PC_hout_node_c1 (c1Code.take 1)
  SymState.init [(loadPC,loadBody),(VF_PC_hout_node_c1 + 4#64,(c1Code.drop 1).take 6)]
theorem houtNodeChain_specVf {image : Image} (hh : CodeAt image loadPC loadBody)
    (hcode : CodeAt image VF_PC_hout_node_c1 c1Code) (s : MachineState) (hpc : s.pc = VF_PC_hout_node_c1)
    (ans : BitVec 256) (h12 : s.getReg .x12 = ADDR_HOUT) (ha3 : s.getReg .x13 = 135#64)
    (hm0 : s.getMem ADDR_HOUT = ans.extractLsb' 0 64)
    (hm8 : s.getMem (ADDR_HOUT + 8#64) = ans.extractLsb' 64 64)
    (hm16 : s.getMem (ADDR_HOUT + 16#64) = ans.extractLsb' 128 64) :
    ∃ t : MachineState,
      Steps image s 12 15 t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10 = nodeLo0 (chainNodeOf ans) ∧
      t.getReg .x11 = nodeLo1 (chainNodeOf ans) ∧
      t.getReg .x12 = BitVec.ofNat 64 (nodeHiBit (chainNodeOf ans)) ∧
      RegsPreserved (.x29 :: houtNodeC1Clob) s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have hst := follow_run c1Start (CodeAt.sub hcode 0 1 (by decide))
    ⟨hh,CodeAt.sub hcode 1 6 (by decide),trivial⟩ s hpc (by
      simp only [Result.obligs, c1Start.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h12]; decide)
  let u := c1Start.res.toState s
  have hret := Steps.of_ret hcode 7 rfl u rfl
  obtain ⟨hp0,hp1,hp2⟩ := chainNodeOf_parts ans
  refine ⟨_,hst.trans hret,rfl,?_,?_,?_,?_,fun _ => rfl⟩
  · change s.getMem (s.getReg .x12) = _; rw [h12]; exact hm0.trans hp0.symm
  · change (((s.getMem (s.getReg .x12 + 8#64) <<< 7) >>> 7) |||
      ((rv64_remu (s.getMem (s.getReg .x12 + 16#64)) (s.getReg .x13)) <<< 57)) = _
    rw [h12, hm8, hm16, ha3]; exact hp1.symm
  · change (rv64_remu (s.getMem (s.getReg .x12 + 16#64)) (s.getReg .x13)) >>> 7 = _
    rw [h12, hm16, ha3]; exact hp2.symm
  · exact (show RegsPreserved (.x29 :: houtNodeC1Clob) s u from SymState.regsPreserved rfl s _)
def mdCode : List (BitVec 32) := [0x08700393#32, 0x1a801eef#32, 0x02737333#32, 0x00859593#32, 0x0085d593#32, 0x03831313#32, 0x0065e5b3#32, 0x00000613#32, 0x00008067#32]
shrincs_block mdStart := follow {} VF_PC_hout_nodem (mdCode.take 2)
  SymState.init [(loadPC,loadBody),(VF_PC_hout_nodem + 8#64,(mdCode.drop 2).take 6)]
theorem houtNodeM_specVf {image : Image} (hh : CodeAt image loadPC loadBody)
    (hcode : CodeAt image VF_PC_hout_nodem mdCode) (s : MachineState) (hpc : s.pc = VF_PC_hout_nodem)
    (ans : BitVec 256) (h12 : s.getReg .x12 = ADDR_HOUT)
    (hm0 : s.getMem ADDR_HOUT = ans.extractLsb' 0 64)
    (hm8 : s.getMem (ADDR_HOUT + 8#64) = ans.extractLsb' 64 64)
    (hm16 : s.getMem (ADDR_HOUT + 16#64) = ans.extractLsb' 128 64) :
    ∃ t : MachineState,
      Steps image s 13 16 t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10 = nodeLo0 (merkleNodeOf ans) ∧
      t.getReg .x11 = nodeLo1 (merkleNodeOf ans) ∧
      t.getReg .x12 = BitVec.ofNat 64 (nodeHiBit (merkleNodeOf ans)) ∧
      RegsPreserved (.x29 :: houtNodeC1Clob) s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have hst := follow_run mdStart (CodeAt.sub hcode 0 2 (by decide))
    ⟨hh,CodeAt.sub hcode 2 6 (by decide),trivial⟩ s hpc (by
      simp only [Result.obligs, mdStart.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h12]; decide)
  let u := mdStart.res.toState s
  have hret := Steps.of_ret hcode 8 rfl u rfl
  obtain ⟨hp0,hp1,hp2⟩ := merkleNodeOf_parts ans
  refine ⟨_,hst.trans hret,rfl,?_,?_,?_,?_,fun _ => rfl⟩
  · change s.getMem (s.getReg .x12) = _; rw [h12]; exact hm0.trans hp0.symm
  · change (((s.getMem (s.getReg .x12 + 8#64) <<< 8) >>> 8) |||
      ((rv64_remu (s.getMem (s.getReg .x12 + 16#64)) 135#64) <<< 56)) = _
    rw [h12, hm8, hm16]; exact hp1.symm
  · exact hp2.symm
  · exact (show RegsPreserved (.x29 :: houtNodeC1Clob) s u from SymState.regsPreserved rfl s _)
end Survive
end ShrincsGolfCandidate.S2769.Machine
