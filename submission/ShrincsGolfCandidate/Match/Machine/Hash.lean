import ShrincsGolfCandidate.Match.Machine.Defs
import ShrincsGolfCandidate.Match.Machine.VmSafe

/-! # Hash routines of `core.s` with radices 135 and 143: `hout_nodem`, `run_chain`. From `LeafHashSpecs.lean` of 2,790 -/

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

/-! ### 2. `hout_nodem` (13 insns: 12 body + 1 `ret`) -/

private def hnmBlk : List (BitVec 32) := CODE_hout_nodem.take 12
shrincs_block hnmSym := symRun {} hnmBlk 0x1000#64 20
private theorem hnmIndep : allPcIndep hnmBlk = true := rfl
private theorem hnmPres : regFilePreserved houtNodeC1Clob hnmSym.res.st.regs = true := rfl
private theorem hnmMemNil : hnmSym.res.st.mem = [] := rfl

theorem houtNodeM_spec_safe {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_hout_nodem) (s : MachineState) (hpc : s.pc = base)
    (ans : BitVec 256)
    (hm0 : s.getMem ADDR_HOUT = ans.extractLsb' 0 64)
    (hm8 : s.getMem (ADDR_HOUT + 8#64) = ans.extractLsb' 64 64)
    (hm16 : s.getMem (ADDR_HOUT + 16#64) = ans.extractLsb' 128 64) :
    ∃ t : MachineState,
      SafeSteps image s 13 16 t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10 = nodeLo0 (merkleNodeOf ans) ∧
      t.getReg .x11 = nodeLo1 (merkleNodeOf ans) ∧
      t.getReg .x12 = BitVec.ofNat 64 (nodeHiBit (merkleNodeOf ans)) ∧
      RegsPreserved houtNodeC1Clob s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have hsub : CodeAt image base hnmBlk := by
    simpa [hnmBlk] using CodeAt.sub hcode 0 12 (by decide)
  have hobl : hnmSym.res.obligsSafe s := by
    simp [Result.obligsSafe, hnmSym.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval]
  have hst := symRun_safe_reloc hnmSym hnmIndep hsub s hpc hobl
  set u := hnmSym.res.st.toState s (hnmSym.res.pc.eval s + (base - 0x1000#64)) with hu
  have hupc : u.pc = base + BitVec.ofNat 64 (4 * 12) := by
    simp only [hu, SymState.toState_pc, hnmSym.res, E.eval]; exact bv_reloc_eq base _ _ rfl
  have hret := SafeSteps.of_ret hcode 12 rfl u hupc
  have hregs : RegsPreserved houtNodeC1Clob s u := SymState.regsPreserved hnmPres s _
  obtain ⟨hp0, hp1, hp2⟩ := merkleNodeOf_parts ans
  refine ⟨_, SafeSteps.of_eq (hst.trans hret) rfl rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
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
  obtain ⟨t, hs, h⟩ := houtNodeM_spec_safe hcode s hpc ans hm0 hm8 hm16
  exact ⟨t, hs.toSteps, h⟩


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

private def hmmBlk : List (BitVec 32) := CODE_hash_merge_m.take 18
shrincs_block hmmSym := symRun {} hmmBlk 0x1000#64 24
private theorem hmmIndep : allPcIndep hmmBlk = true := rfl
private theorem hmmPres : regFilePreserved hashMergeMClob hmmSym.res.st.regs = true := rfl


def packet (kind layer word1 idx1 idx2 step : Nat) (l r : Node) (w : Nat) : Word :=
  if w = 0 then packHdr0 TAG_CIRCUIT kind layer idx1 idx2 step (hiMaskOf [l,r])
  else if w = 1 then BitVec.ofNat 64 word1
  else nodesPayloadWord [l,r] (w - 2)

/-- `hashMergeM_spec` with any step field (VM-safe). -/
theorem hashMergePacket_safe {image : Image} {base : Word}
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
    SafeSimRun image s (hQuery q) 20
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
  have hobl : hmmSym.res.obligsSafe s := by
    simp [Result.obligsSafe, hmmSym.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval]
  have hst1 := symRun_safe_reloc hmmSym hmmIndep hsub s hpc hobl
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
  have hhash := SafeSimRun.of_hash hf_ec hu5 hv ⟨Or.inl (by rw [hu10, hu11]; decide), Or.inl (by rw [hu12]; decide)⟩ hq
  have hcomb := (SafeSimRun.steps_then hst1 hhash).then_steps
    (f := fun t => t.setPC (t.getReg .x1 &&& ~~~1#64)) (k := 1) (cyc := 1) (fun t ans c hP _ => by
      obtain ⟨c', ⟨rfl, _⟩, _, _⟩ := hP
      have hpc2 : (writeHash u ans).pc = base + BitVec.ofNat 64 (4 * 19) := by
        rw [writeHash_pc, hupc, BitVec.add_assoc]; rfl
      exact SafeSteps.of_ret hcode 19 rfl (writeHash u ans) hpc2)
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
        c = ⟨20, 19 + ORACLE_QUERY_RISCV_CYCLES, 1, 1⟩) :=
  (hashMergePacket_safe hcode s hpc kind layer word1 idx1 idx2 step l r ha0 ha1 ha2 ha3 ha4 ha5 ha6 ha7).toSimRun

/-- `hashMergeM_spec` with any step field (VM-safe). -/
theorem hashMergeN_spec_safe {image : Image} {base : Word}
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
    SafeSimRun image s (hQuery q) 20
      (fun t ans c =>
        t.pc = s.getReg .x1 &&& ~~~1#64 ∧
        t.getMem ADDR_HOUT = ans.extractLsb' 0 64 ∧
        t.getMem (ADDR_HOUT + 8#64) = ans.extractLsb' 64 64 ∧
        t.getMem (ADDR_HOUT + 16#64) = ans.extractLsb' 128 64 ∧
        t.getMem (ADDR_HOUT + 24#64) = ans.extractLsb' 192 64 ∧
        RegsPreserved hashMergeMClob s t ∧
        MemEqOutside hashBufRange s t ∧
        c = ⟨20, 19 + ORACLE_QUERY_RISCV_CYCLES, 1, 1⟩) := by
  refine (hashMergePacket_safe hcode s hpc kind layer word1 idx1 idx2 step l r ha0 ha1 ha2 ha3 ha4 ha5 ha6 ha7).conseq le_rfl ?_
  rintro t ans c ⟨p, a, b, d, e, f, g, _, _, _, _, _, h⟩ _
  exact ⟨p, a, b, d, e, f, g, h⟩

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
        c = ⟨20, 19 + ORACLE_QUERY_RISCV_CYCLES, 1, 1⟩) :=
  (hashMergeN_spec_safe hcode s hpc kind layer word1 idx1 idx2 step l r ha0 ha1 ha2 ha3 ha4 ha5 ha6 ha7).toSimRun

def RootInput (t : MachineState) (p : Node × Node) : Prop :=
  t.getMem 0x1010#64 = nodeLo0 p.1 ∧ t.getMem 0x1018#64 = nodeLo1 p.1 ∧
  t.getMem 0x1020#64 = nodeLo0 p.2 ∧ t.getMem 0x1028#64 = nodeLo1 p.2

/-- `hashMergeM_spec` with any step field (VM-safe, with `RootInput`). -/
theorem hashMergeN_input_safe {image : Image} {base : Word}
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
    SafeSimRun image s (hQuery q) 20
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
  refine (hashMergePacket_safe hcode s hpc kind layer word1 idx1 idx2 step l r ha0 ha1 ha2 ha3 ha4 ha5 ha6 ha7).conseq le_rfl ?_
  rintro t ans c ⟨p, a, b, d, e, f, g, _, _, _, _, buf, h⟩ _
  exact ⟨p, a, b, d, e, f, g, ⟨buf 2 (by decide), buf 3 (by decide), buf 4 (by decide), buf 5 (by decide)⟩, h⟩

/-- `hashMergeM_spec` with any step field. -/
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
        c = ⟨20, 19 + ORACLE_QUERY_RISCV_CYCLES, 1, 1⟩) :=
  (hashMergeN_input_safe hcode s hpc kind layer word1 idx1 idx2 step l r ha0 ha1 ha2 ha3 ha4 ha5 ha6 ha7).toSimRun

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
private theorem rcPresChk7   : regFilePreserved runChainClob rcSymChk7.res.st.regs   = true := rfl
private theorem rcPresChk7All : regFilePreserved []          rcSymChk7.res.st.regs   = true := rfl
private theorem rcPresSet241 : regFilePreserved runChainClob rcSymSet241.res.st.regs = true := rfl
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

private theorem runChain_loop_safe {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_run_chain)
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
      SafeSimRun image s (chainIdeal kind layer idx1 idx2 word1 useStep1 start (steps + 1) nd)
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
      simpa [rcBlkPre] using CodeAt.sub hcode 22 5 (by decide)
    have hoblPre : rcSymPre.res.obligsSafe s := by
      simp [Result.obligsSafe, rcSymPre.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, hx10, ADDR_HBUF]; decide
    have hstPre := symRun_safe_reloc rcSymPre rcIndepPre hsubPre s hpc hoblPre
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
      rw [CodeAt.fetch_at hcode 27 0x00000073#32 rfl u1 hu1pc, decode_ecall]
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
    have hhash := SafeSimRun.of_hash hf_ec hu1_5 hv ⟨Or.inl (by rw [hu1_10, hu1_11]; decide), Or.inl (by rw [hu1_12]; decide)⟩ hq
    have hsubPost : CodeAt image (base + BitVec.ofNat 64 (4 * 28)) rcBlkPost := by
      simpa [rcBlkPost] using CodeAt.sub hcode 28 13 (by decide)
    have hcomb := (SafeSimRun.steps_then hstPre hhash).then_steps
      (f := fun t => rcSymPost.res.st.toState t
        (rcSymPost.res.pc.eval t + ((base + BitVec.ofNat 64 (4 * 28)) - 0x1000#64)))
      (k := rcSymPost.res.steps) (cyc := rcSymPost.res.cycles) (fun t ans c hP _ => by
        obtain ⟨c', ⟨rfl, _⟩, _, _⟩ := hP
        have hpc2 : (writeHash u1 ans).pc = base + BitVec.ofNat 64 (4 * 28) := by
          rw [writeHash_pc, hu1pc, BitVec.add_assoc]; rfl
        have hoblPost : rcSymPost.res.obligsSafe (writeHash u1 ans) := by
          simp [Result.obligsSafe, rcSymPost.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, hu1_12, ADDR_HOUT]; decide
        exact symRun_safe_reloc rcSymPost rcIndepPost hsubPost (writeHash u1 ans) hpc2 hoblPost)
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
      simpa [rcBlkPre] using CodeAt.sub hcode 22 5 (by decide)
    have hoblPre : rcSymPre.res.obligsSafe s := by
      simp [Result.obligsSafe, rcSymPre.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, hx10, ADDR_HBUF]; decide
    have hstPre := symRun_safe_reloc rcSymPre rcIndepPre hsubPre s hpc hoblPre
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
      rw [CodeAt.fetch_at hcode 27 0x00000073#32 rfl u1 hu1pc, decode_ecall]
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
    have hhash := SafeSimRun.of_hash hf_ec hu1_5 hv ⟨Or.inl (by rw [hu1_10, hu1_11]; decide), Or.inl (by rw [hu1_12]; decide)⟩ hq
    have hsubPost : CodeAt image (base + BitVec.ofNat 64 (4 * 28)) rcBlkPost := by
      simpa [rcBlkPost] using CodeAt.sub hcode 28 13 (by decide)
    have hstep1 := (SafeSimRun.steps_then hstPre hhash).then_steps
      (f := fun t => rcSymPost.res.st.toState t
        (rcSymPost.res.pc.eval t + ((base + BitVec.ofNat 64 (4 * 28)) - 0x1000#64)))
      (k := rcSymPost.res.steps) (cyc := rcSymPost.res.cycles) (fun t ans c hP _ => by
        obtain ⟨c', ⟨rfl, _⟩, _, _⟩ := hP
        have hpc2 : (writeHash u1 ans).pc = base + BitVec.ofNat 64 (4 * 28) := by
          rw [writeHash_pc, hu1pc, BitVec.add_assoc]; rfl
        have hoblPost : rcSymPost.res.obligsSafe (writeHash u1 ans) := by
          simp [Result.obligsSafe, rcSymPost.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, hu1_12, ADDR_HOUT]; decide
        exact symRun_safe_reloc rcSymPost rcIndepPost hsubPost (writeHash u1 ans) hpc2 hoblPost)
    change SafeSimRun image s (hQuery _ >>= fun ans => chainIdeal kind layer idx1 idx2 word1 useStep1 (start + 1) (k + 1) _) _ _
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

theorem runChain_spec_safe {image : Image} {base : Word}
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
    SafeSimRun image s (chainIdeal kind layer idx1 idx2 word1 useStep1 start steps nd)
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
  have hobl0 : rcSym0.res.obligsSafe s := by simp [Result.obligsSafe, rcSym0.res, Oblig.allSafe]
  have hst0 := symRun_safe_reloc rcSym0 rcIndep0 hsub0 s hpc hobl0
  set u0 := rcSym0.res.st.toState s (rcSym0.res.pc.eval s + (base - 0x1000#64)) with hu0
  cases steps with
  | zero =>
    have hu0pc : u0.pc = base + BitVec.ofNat 64 (4 * 44) := by
      simp only [hu0, SymState.toState_pc, rcSym0.res, E.eval, CmpOp.eval, ha6, ↓reduceIte]
      exact bv_reloc_eq base _ _ rfl
    have hret := SafeSteps.of_ret hcode 44 rfl u0 hu0pc
    have hregs0 : RegsPreserved runChainClob s u0 := SymState.regsPreserved rcPres0 s _
    refine (SafeSimRun.of_steps_val nd (hst0.trans hret)).conseq (by simp [rcSym0.res]) ?_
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
      simpa [rcBlkSetup] using CodeAt.sub hcode 1 15 (by decide)
    have hoblSetup : rcSymSetup.res.obligsSafe u0 := by
      simp [Result.obligsSafe, rcSymSetup.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval]
    have hstSetup := symRun_safe_reloc rcSymSetup rcIndepSetup hsubSetup u0 hu0pc hoblSetup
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
    -- Advance from u1 to pc = base + 4*18 (rc_init_w0), resolving the 2-way first-step radix check!
    have hreach18 : ∃ u2 : MachineState, ∃ k18 cyc18 : Nat,
        k18 ≤ 2 ∧ cyc18 ≤ 2 ∧
        SafeSteps image u1 k18 cyc18 u2 ∧
        u2.pc = base + BitVec.ofNat 64 (4 * 18) ∧
        u2.getReg .x14 = BitVec.ofNat 64 (if useStep1 = true ∧ start = 0 then HI_1 else HI_A) ∧
        RegsPreserved [.x14] u1 u2 ∧
        (∀ a, u2.getMem a = u1.getMem a) := by
      by_cases hstZero : start = 0
      · subst hstZero
        have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 16) := by
          simp only [hu1, SymState.toState_pc, rcSymSetup.res, E.eval, CmpOp.eval, hu0_regs, ha5, ↓reduceIte]
          exact bv_reloc_off base _ _ _ rfl
        have hsubChk7 : CodeAt image (base + BitVec.ofNat 64 (4 * 16)) rcBlkChk7 := by
          simpa [rcBlkChk7] using CodeAt.sub hcode 16 1 (by decide)
        have hstChk7 := symRun_safe_reloc rcSymChk7 rcIndepChk7 hsubChk7 u1 hu1pc
          (by simp [Result.obligsSafe, rcSymChk7.res, Oblig.allSafe])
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
          have hu1apc : u1a.pc = base + BitVec.ofNat 64 (4 * 17) := by
            simp only [hu1a, SymState.toState_pc, rcSymChk7.res, E.eval, CmpOp.eval, hu1_17]
            exact bv_reloc_off base _ _ _ rfl
          have hsubSet241 : CodeAt image (base + BitVec.ofNat 64 (4 * 17)) rcBlkSet241 := by
            simpa [rcBlkSet241] using CodeAt.sub hcode 17 1 (by decide)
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
      · have hstNe : BitVec.ofNat 64 start ≠ 0#64 := by
          intro h; have := congrArg BitVec.toNat h
          rw [bv_ofNat_toNat_of_lt (by omega)] at this; simp at this; exact hstZero this
        have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 18) := by
          simp only [hu1, SymState.toState_pc, rcSymSetup.res, E.eval, CmpOp.eval, hu0_regs, ha5,
            bne_iff_ne, if_pos hstNe]
          exact bv_reloc_off base _ _ _ rfl
        refine ⟨u1, 0, 0, by omega, by omega, SafeSteps.refl u1, hu1pc, ?_, RegsPreserved.refl _ _, fun _ => rfl⟩
        simp [hu1, rcSymSetup.res, RegFile.get, E.eval, hstZero, HI_A]
    obtain ⟨u2, k18, cyc18, hk18, hcyc18, hst18, hu2pc, hu2_14, hu2_regs, hu2_mem⟩ := hreach18
    have hsubInitW0 : CodeAt image (base + BitVec.ofNat 64 (4 * 18)) rcBlkInitW0 := by
      simpa [rcBlkInitW0] using CodeAt.sub hcode 18 4 (by decide)
    have hstInitW0 := symRun_safe_reloc rcSymInitW0 rcIndepInitW0 hsubInitW0 u2 hu2pc
      (by simp [Result.obligsSafe, rcSymInitW0.res, Oblig.allSafe])
    set u3 := rcSymInitW0.res.st.toState u2 _ with hu3
    have hu3pc : u3.pc = base + BitVec.ofNat 64 (4 * 22) := by
      simp only [hu3, SymState.toState_pc, rcSymInitW0.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
    have hregs3 : RegsPreserved runChainClob u2 u3 := SymState.regsPreserved rcPresInitW0 u2 _
    have hmem3 : ∀ a, u3.getMem a = u2.getMem a := SymState.memEq_of_nil rcMemNilInitW0 u2 _
    have hu2_of_u1 : ∀ r : Reg, r ≠ .x14 → u2.getReg r = u1.getReg r := fun r hr =>
      hu2_regs r (by simp [hr])
    have hloop := runChain_loop_safe hcode kind layer idx1 idx2 word1 useStep1 k start hbound nd u3 hu3pc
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
      (by simp [hu3, rcSymInitW0.res, RegFile.get, E.eval, BinOp.eval])
      (by simp [hu3, rcSymInitW0.res, RegFile.get, E.eval, hu2_of_u1, hu1, rcSymSetup.res, hu0_regs, ha0])
      (by simp [hu3, rcSymInitW0.res, RegFile.get, E.eval, hu2_of_u1, hu1, rcSymSetup.res, hu0_regs, ha1])
      (by simp [hu3, rcSymInitW0.res, RegFile.get, E.eval, hu2_of_u1, hu1, rcSymSetup.res, hu0_regs, ha2])
      (by rw [hmem3, hu2_mem]; simp [hu1, SymState.toState_getMem, rcSymSetup.res, memEval, Addr.eval, E.eval, hu0_regs, ha4, ADDR_HBUF])
      (by rw [hmem3, hu2_mem]; simp [hu1, SymState.toState_getMem, rcSymSetup.res, memEval, Addr.eval, E.eval, ADDR_HBUF])
      (by rw [hmem3, hu2_mem]; simp [hu1, SymState.toState_getMem, rcSymSetup.res, memEval, Addr.eval, E.eval, ADDR_HBUF])
      (by rw [hmem3, hu2_mem]; simp [hu1, SymState.toState_getMem, rcSymSetup.res, memEval, Addr.eval, E.eval, ADDR_HBUF])
      (by rw [hmem3, hu2_mem]; simp [hu1, SymState.toState_getMem, rcSymSetup.res, memEval, Addr.eval, E.eval, ADDR_HBUF])
    have hpre := (hst0.trans (hstSetup.trans (hst18.trans hstInitW0)))
    have hsubFin : CodeAt image (base + BitVec.ofNat 64 (4 * 41)) rcBlkFin := by
      simpa [rcBlkFin] using CodeAt.sub hcode 41 3 (by decide)
    have hcomb := (SafeSimRun.steps_then hpre hloop).then_steps
      (f := fun t =>
        let u := rcSymFin.res.st.toState t (rcSymFin.res.pc.eval t + ((base + BitVec.ofNat 64 (4 * 41)) - 0x1000#64))
        u.setPC (u.getReg .x1 &&& ~~~1#64))
      (k := rcSymFin.res.steps + 1) (cyc := rcSymFin.res.cycles + 1) (fun t res c hP _ => by
        obtain ⟨c', ⟨htpc, _⟩, _, _⟩ := hP
        have hstFin := symRun_safe_reloc rcSymFin rcIndepFin hsubFin t htpc
          (by simp [Result.obligsSafe, rcSymFin.res, Oblig.allSafe])
        set u := rcSymFin.res.st.toState t _ with hu
        have hupc : u.pc = base + BitVec.ofNat 64 (4 * 44) := by
          simp only [hu, SymState.toState_pc, rcSymFin.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
        exact hstFin.trans (SafeSteps.of_ret hcode 44 rfl u hupc))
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
        c.calls = steps) :=
  (runChain_spec_safe hcode s hpc kind layer idx1 idx2 word1 start steps useStep1 nd hbound ha0 ha1 ha2 ha3 ha4 ha5 ha6 ha7).toSimRun

/-! ### VerifyV (`gp`-based compact verifier hash/chain/divmod routines from `fusion`) -/

def CODE_divmod_128_64V : List (BitVec 32) := [
  0x02c5f2b3#32, 0x02c5d5b3#32, 0x04000393#32, 0x00129293#32, 0x03f55e13#32, 0x01c2e2b3#32, 0x00151513#32, 0x00c2e663#32, 0x40c282b3#32, 0x00156513#32,
  0xfff38393#32, 0xfe0390e3#32, 0x00028613#32, 0x00008067#32
]
/-- The inlined verifier copy: the dead high-quotient `divu` is omitted (12 words, no `ret`). -/
def CODE_dm128W : List (BitVec 32) := [
  0x02c5f2b3#32, 0x04000393#32, 0x00129293#32, 0x03f55e13#32, 0x01c2e2b3#32, 0x00151513#32, 0x00c2e663#32, 0x40c282b3#32, 0x00156513#32,
  0xfff38393#32, 0xfe0390e3#32, 0x00028613#32
]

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

theorem SafeSteps.of_jal {image : Image} {s : MachineState} {rd : Reg} {off : BitVec 21}
    (hf : fetch image s = some (.base (.JAL rd off))) :
    SafeSteps image s 1 1 ((s.setReg rd (s.pc + 4#64)).setPC (s.pc + signExtend21 off)) := by
  have hs : ordinaryStep s (.base (.JAL rd off)) = some ((s.setReg rd (s.pc + 4#64)).setPC (s.pc + signExtend21 off)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr]
  exact SafeSteps.step hf hs trivial (SafeSteps.refl _)

theorem SafeSteps.of_jr {image : Image} {s : MachineState} {rs1 : Reg}
    (hf : fetch image s = some (.base (.JALR .x0 rs1 0#12))) :
    SafeSteps image s 1 1 (s.setPC (s.getReg rs1 &&& ~~~1#64)) := by
  have hs : ordinaryStep s (.base (.JALR .x0 rs1 0#12)) = some (s.setPC (s.getReg rs1 &&& ~~~1#64)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, MachineState.setReg, signExtend12]
  exact SafeSteps.step hf hs trivial (SafeSteps.refl _)

def hash64GoClob : List Reg := [.x5, .x10, .x11, .x12]


namespace VerifyV

def houtNodeChainClob : List Reg := [.x5, .x6, .x7, .x10, .x11, .x12, .x13]
private def hCoreBlk : List (BitVec 32) := (CODE_hout_nodemV.drop 1).take 11
shrincs_block hCoreSym := symRun {} hCoreBlk 0x1000#64 20
private theorem hCoreIndep : allPcIndep hCoreBlk = true := rfl
private theorem hCorePres : regFilePreserved houtNodeC1Clob hCoreSym.res.st.regs = true := rfl
private theorem hCoreMemNil : hCoreSym.res.st.mem = [] := rfl

theorem top_byte56 (A r : BitVec 64) (h : r >>> 8 = 0#64) : (((A <<< 8) >>> 8) ||| (r <<< 56)) >>> 56 = r := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have h2 : ∀ j, r.getLsbD (8 + j) = false := fun j => by
    have := congrArg (fun x => x.getLsbD j) h
    simpa [BitVec.getLsbD_ushiftRight] using this
  simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
  by_cases h8 : i < 8
  · have : 56 + i < 64 := by omega
    have e : 56 + i - 56 = i := by omega
    have : ¬ (56 + i < 56) := by omega
    have : ¬ (8 + (56 + i) < 64) := by omega
    simp [*]
  · have := h2 (i - 8)
    rw [show 8 + (i - 8) = i by omega] at this
    have h3 : ¬ (56 + i < 64) := by omega
    have h4 : ¬ (8 + (56 + i) < 64) := by omega
    simp [h3, h4, this]

private theorem houtCore_spec_safe {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_hout_nodemV) (s : MachineState) (hpc : s.pc = base + 4#64)
    (hgp : s.getReg .x3 = 0x1000#64)
    (sh : Nat) (hsh : s.getReg .x5 = BitVec.ofNat 64 sh)
    (ans : BitVec 256)
    (hm0 : s.getMem ADDR_HOUT = ans.extractLsb' 0 64)
    (hm8 : s.getMem (ADDR_HOUT + 8#64) = ans.extractLsb' 64 64)
    (hm16 : s.getMem (ADDR_HOUT + 16#64) = ans.extractLsb' 128 64) :
    ∃ t : MachineState,
      SafeSteps image s 12 15 t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10 = ans.extractLsb' 0 64 ∧
      t.getReg .x11 = (((ans.extractLsb' 64 64) <<< ((BitVec.ofNat 64 sh).toNat % 64)) >>> ((BitVec.ofNat 64 sh).toNat % 64)) |||
        ((rv64_remu (ans.extractLsb' 128 64) 135#64) <<< ((0#64 - BitVec.ofNat 64 sh).toNat % 64)) ∧
      t.getReg .x12 = (rv64_remu (ans.extractLsb' 128 64) 135#64) >>> ((BitVec.ofNat 64 sh).toNat % 64) ∧
      RegsPreserved houtNodeC1Clob s t ∧
      (∀ a, t.getMem a = s.getMem a) ∧
      t.getReg .x6 = rv64_remu (ans.extractLsb' 128 64) 135#64 := by
  have hsub : CodeAt image (base + 4#64) hCoreBlk := by
    simpa [hCoreBlk] using CodeAt.sub hcode 1 11 (by decide)
  have hobl : hCoreSym.res.obligsSafe s := by
    simp only [Result.obligsSafe, hCoreSym.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, hgp]; decide
  have hst := symRun_safe_reloc hCoreSym hCoreIndep hsub s hpc hobl
  set u := hCoreSym.res.st.toState s (hCoreSym.res.pc.eval s + ((base + 4#64) - 0x1000#64)) with hu
  have hupc : u.pc = base + BitVec.ofNat 64 (4 * 12) := by
    simp only [hu, SymState.toState_pc, hCoreSym.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
  have hret := SafeSteps.of_ret hcode 12 rfl u hupc
  have hregs : RegsPreserved houtNodeC1Clob s u := SymState.regsPreserved hCorePres s _
  refine ⟨_, SafeSteps.of_eq (hst.trans hret) rfl rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change u.getReg .x1 &&& ~~~1#64 = _; rw [hregs .x1 (by decide)]
  · simp [hu, hCoreSym.res, RegFile.get, E.eval, BinOp.eval, hgp, ADDR_HOUT, hm0]
  · simp only [MachineState.getReg_setPC, hu, SymState.toState_getReg, hCoreSym.res, RegFile.get,
      E.eval, BinOp.eval, hgp, hsh]
    change (((s.getMem (ADDR_HOUT + 8#64) <<< ((BitVec.ofNat 64 sh).toNat % 64)) >>> ((BitVec.ofNat 64 sh).toNat % 64)) |||
      ((rv64_remu (s.getMem (ADDR_HOUT + 16#64)) 135#64) <<< ((0#64 - BitVec.ofNat 64 sh).toNat % 64))) = _
    rw [hm8, hm16]
  · simp only [MachineState.getReg_setPC, hu, SymState.toState_getReg, hCoreSym.res, RegFile.get,
      E.eval, BinOp.eval, hgp, hsh]
    change (rv64_remu (s.getMem (ADDR_HOUT + 16#64)) 135#64) >>> ((BitVec.ofNat 64 sh).toNat % 64) = _
    rw [hm16]
  · intro r hr; rw [MachineState.getReg_setPC]; exact hregs r hr
  · intro a; rw [MachineState.getMem_setPC]; exact SymState.memEq_of_nil hCoreMemNil s _ a
  · simp only [MachineState.getReg_setPC, hu, SymState.toState_getReg, hCoreSym.res, RegFile.get,
      E.eval, BinOp.eval, hgp, hsh]
    change rv64_remu (s.getMem (ADDR_HOUT + 16#64)) 135#64 = _
    rw [hm16]

private theorem houtCore_spec {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_hout_nodemV) (s : MachineState)
    (hpc : s.pc = base + 4#64) (hgp : s.getReg .x3 = 0x1000#64)
    (sh : Nat) (hsh : s.getReg .x5 = BitVec.ofNat 64 sh)
    (ans : BitVec 256)
    (hm0 : s.getMem ADDR_HOUT = ans.extractLsb' 0 64)
    (hm8 : s.getMem (ADDR_HOUT + 8#64) = ans.extractLsb' 64 64)
    (hm16 : s.getMem (ADDR_HOUT + 16#64) = ans.extractLsb' 128 64) :
    ∃ t : MachineState,
      Steps image s 12 15 t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10 = ans.extractLsb' 0 64 ∧
      t.getReg .x11 = (((ans.extractLsb' 64 64) <<< ((BitVec.ofNat 64 sh).toNat % 64)) >>> ((BitVec.ofNat 64 sh).toNat % 64)) |||
        ((rv64_remu (ans.extractLsb' 128 64) 135#64) <<< ((0#64 - BitVec.ofNat 64 sh).toNat % 64)) ∧
      t.getReg .x12 = (rv64_remu (ans.extractLsb' 128 64) 135#64) >>> ((BitVec.ofNat 64 sh).toNat % 64) ∧
      RegsPreserved houtNodeC1Clob s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  obtain ⟨t, hs, h1, h2, h3, h4, h5, h6, -⟩ := houtCore_spec_safe hcode s hpc hgp sh hsh ans hm0 hm8 hm16
  exact ⟨t, hs.toSteps, h1, h2, h3, h4, h5, h6⟩

theorem houtCore_chain_spec {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_hout_nodemV) (s : MachineState) (hpc : s.pc = base + 4#64)
    (hgp : s.getReg .x3 = 0x1000#64) (h5 : s.getReg .x5 = 7#64)
    (ans : BitVec 256)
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
      (∀ a, t.getMem a = s.getMem a) := by
  obtain ⟨t, st, p, v0, v1, v2, hr, hm⟩ := houtCore_spec hcode s hpc hgp 7 h5 ans hm0 hm8 hm16
  obtain ⟨hp0, hp1, hp2⟩ := chainNodeOf_parts ans
  have h7 : (BitVec.ofNat 64 7).toNat % 64 = 7 := rfl
  have h57 : (0#64 - BitVec.ofNat 64 7).toNat % 64 = 57 := rfl
  refine ⟨t, st, p, v0.trans hp0.symm, ?_, ?_, hr, hm⟩
  · rw [v1, h7, h57]; exact hp1.symm
  · rw [v2, h7]; exact hp2.symm

private def hnc1Blk : List (BitVec 32) := CODE_hout_node_c1V
shrincs_block hnc1Sym := symRun {} hnc1Blk 0x1000#64 6
private theorem hnc1Indep : allPcIndep hnc1Blk = true := rfl
private theorem hnc1Pres : regFilePreserved houtNodeC1Clob hnc1Sym.res.st.regs = true := rfl
private theorem hnc1MemNil : hnc1Sym.res.st.mem = [] := rfl

theorem houtNodeChain_spec {image : Image} {base : Word}
    (hcode1 : CodeAt image base CODE_hout_node_c1V)
    (hcode2 : CodeAt image (base + 8#64) CODE_hout_nodemV) (s : MachineState) (hpc : s.pc = base)
    (hgp : s.getReg .x3 = 0x1000#64)
    (ans : BitVec 256)
    (hm0 : s.getMem ADDR_HOUT = ans.extractLsb' 0 64)
    (hm8 : s.getMem (ADDR_HOUT + 8#64) = ans.extractLsb' 64 64)
    (hm16 : s.getMem (ADDR_HOUT + 16#64) = ans.extractLsb' 128 64) :
    ∃ t : MachineState,
      Steps image s 14 17 t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10 = nodeLo0 (chainNodeOf ans) ∧
      t.getReg .x11 = nodeLo1 (chainNodeOf ans) ∧
      t.getReg .x12 = BitVec.ofNat 64 (nodeHiBit (chainNodeOf ans)) ∧
      RegsPreserved houtNodeChainClob s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have hst1 := symRun_reloc hnc1Sym hnc1Indep hcode1 s hpc (by simp [Result.obligs, hnc1Sym.res, Oblig.all])
  set u := hnc1Sym.res.st.toState s (hnc1Sym.res.pc.eval s + (base - 0x1000#64)) with hu
  have hupc : u.pc = (base + 8#64) + 4#64 := by
    simp only [hu, SymState.toState_pc, hnc1Sym.res, E.eval]
    rw [BitVec.add_assoc]; exact bv_reloc_eq base _ _ rfl
  have hregs1 : RegsPreserved houtNodeC1Clob s u := SymState.regsPreserved hnc1Pres s _
  have hmem1 : ∀ a, u.getMem a = s.getMem a := SymState.memEq_of_nil hnc1MemNil s _
  have hu5 : u.getReg .x5 = 7#64 := by simp [hu, hnc1Sym.res, RegFile.get, E.eval]
  obtain ⟨t, st2, tp, v0, v1, v2, hregs2, hmem2⟩ := houtCore_chain_spec hcode2 u hupc
    ((hregs1 .x3 (by decide)).trans hgp) hu5 ans ((hmem1 _).trans hm0) ((hmem1 _).trans hm8) ((hmem1 _).trans hm16)
  refine ⟨t, Steps.of_eq (hst1.trans st2) rfl rfl, ?_, v0, v1, v2, ?_, fun a => (hmem2 a).trans (hmem1 a)⟩
  · rw [tp, hregs1 .x1 (by decide)]
  · exact (hregs1.trans hregs2 (fun _ h => h) (fun _ h => h)).mono (by decide)

/-! ### 2. `hout_nodem` (13 insns: `li t0, 8` + 11 shared body + `ret`) -/

private def hnm0Blk : List (BitVec 32) := CODE_hout_nodemV.take 1
shrincs_block hnm0Sym := symRun {} hnm0Blk 0x1000#64 4
private theorem hnm0Indep : allPcIndep hnm0Blk = true := rfl
private theorem hnm0Pres : regFilePreserved houtNodeC1Clob hnm0Sym.res.st.regs = true := rfl
private theorem hnm0MemNil : hnm0Sym.res.st.mem = [] := rfl

theorem houtNodeM_spec_safe6 {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_hout_nodemV) (s : MachineState) (hpc : s.pc = base)
    (hgp : s.getReg .x3 = 0x1000#64)
    (ans : BitVec 256)
    (hm0 : s.getMem ADDR_HOUT = ans.extractLsb' 0 64)
    (hm8 : s.getMem (ADDR_HOUT + 8#64) = ans.extractLsb' 64 64)
    (hm16 : s.getMem (ADDR_HOUT + 16#64) = ans.extractLsb' 128 64) :
    ∃ t : MachineState,
      SafeSteps image s 13 16 t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10 = nodeLo0 (merkleNodeOf ans) ∧
      t.getReg .x11 = nodeLo1 (merkleNodeOf ans) ∧
      t.getReg .x12 = BitVec.ofNat 64 (nodeHiBit (merkleNodeOf ans)) ∧
      RegsPreserved houtNodeC1Clob s t ∧
      (∀ a, t.getMem a = s.getMem a) ∧
      t.getReg .x6 = t.getReg .x11 >>> 56 := by
  have hsub0 : CodeAt image base hnm0Blk := by simpa [hnm0Blk] using CodeAt.sub hcode 0 1 (by decide)
  have hst0 := symRun_safe_reloc hnm0Sym hnm0Indep hsub0 s hpc (by simp [Result.obligsSafe, hnm0Sym.res, Oblig.allSafe])
  set u := hnm0Sym.res.st.toState s (hnm0Sym.res.pc.eval s + (base - 0x1000#64)) with hu
  have hupc : u.pc = base + 4#64 := by
    simp only [hu, SymState.toState_pc, hnm0Sym.res, E.eval]; exact bv_reloc_eq base _ _ rfl
  have hregs0 : RegsPreserved houtNodeC1Clob s u := SymState.regsPreserved hnm0Pres s _
  have hmem0 : ∀ a, u.getMem a = s.getMem a := SymState.memEq_of_nil hnm0MemNil s _
  have hu5 : u.getReg .x5 = 8#64 := by simp [hu, hnm0Sym.res, RegFile.get, E.eval]
  obtain ⟨t, st2, tp, v0, v1, v2, hregs2, hmem2, v6⟩ := houtCore_spec_safe hcode u hupc
    ((hregs0 .x3 (by decide)).trans hgp) 8 hu5 ans ((hmem0 _).trans hm0) ((hmem0 _).trans hm8) ((hmem0 _).trans hm16)
  obtain ⟨hp0, hp1, hp2⟩ := merkleNodeOf_parts ans
  have h8 : (BitVec.ofNat 64 8).toNat % 64 = 8 := rfl
  have h56 : (0#64 - BitVec.ofNat 64 8).toNat % 64 = 56 := rfl
  have hhi0 : (rv64_remu (ans.extractLsb' 128 64) 135#64) >>> 8 = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, rv64_remu_toNat _ _ (by decide)]
    have hlt : (ans.extractLsb' 128 64).toNat % (135#64 : Word).toNat < 256 :=
      lt_trans (Nat.mod_lt _ (by decide)) (by decide)
    simpa using Nat.div_eq_of_lt hlt
  refine ⟨t, SafeSteps.of_eq (hst0.trans st2) rfl rfl, ?_, v0.trans hp0.symm, ?_, ?_,
    hregs0.trans hregs2 (fun _ h => h) (fun _ h => h), fun a => (hmem2 a).trans (hmem0 a), ?_⟩
  · rw [tp, hregs0 .x1 (by decide)]
  · rw [v1, h8, h56]; exact hp1.symm
  · rw [v2, h8, hhi0, hp2]
  · rw [v6, v1, h8, h56]; exact (top_byte56 _ _ hhi0).symm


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

theorem houtNodeM_spec_safe {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_hout_nodemV) (s : MachineState) (hpc : s.pc = base)
    (hgp : s.getReg .x3 = 0x1000#64)
    (ans : BitVec 256)
    (hm0 : s.getMem ADDR_HOUT = ans.extractLsb' 0 64)
    (hm8 : s.getMem (ADDR_HOUT + 8#64) = ans.extractLsb' 64 64)
    (hm16 : s.getMem (ADDR_HOUT + 16#64) = ans.extractLsb' 128 64) :
    ∃ t : MachineState,
      SafeSteps image s 13 16 t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10 = nodeLo0 (merkleNodeOf ans) ∧
      t.getReg .x11 = nodeLo1 (merkleNodeOf ans) ∧
      t.getReg .x12 = BitVec.ofNat 64 (nodeHiBit (merkleNodeOf ans)) ∧
      RegsPreserved houtNodeC1Clob s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  obtain ⟨t, a1, a2, a3, a4, a5, a6, a7, -⟩ := houtNodeM_spec_safe6 hcode s hpc hgp ans hm0 hm8 hm16
  exact ⟨t, a1, a2, a3, a4, a5, a6, a7⟩

theorem houtNodeM_spec6 {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_hout_nodemV) (s : MachineState) (hpc : s.pc = base)
    (hgp : s.getReg .x3 = 0x1000#64)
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
      (∀ a, t.getMem a = s.getMem a) ∧
      t.getReg .x6 = t.getReg .x11 >>> 56 := by
  obtain ⟨t, hs, h⟩ := houtNodeM_spec_safe6 hcode s hpc hgp ans hm0 hm8 hm16
  exact ⟨t, hs.toSteps, h⟩

theorem houtNodeM_spec {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_hout_nodemV) (s : MachineState)
    (hpc : s.pc = base) (hgp : s.getReg .x3 = 0x1000#64) (ans : BitVec 256)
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
  obtain ⟨t, hs, h⟩ := houtNodeM_spec_safe hcode s hpc hgp ans hm0 hm8 hm16
  exact ⟨t, hs.toSteps, h⟩

private def hmmBlk : List (BitVec 32) := CODE_hash_merge_m.take 16
shrincs_block hmmSym := symRun {} hmmBlk 0x1000#64 24
private theorem hmmIndep : allPcIndep hmmBlk = true := rfl
private theorem hmmPres : regFilePreserved hashMergeMClob hmmSym.res.st.regs = true := rfl


/-! ### Verifier `CODE_hash_merge_mV` (`[12]`/`[13]` swapped so `+52` preserves caller `x10`) -/

private def hmmBlkV : List (BitVec 32) := CODE_hash_merge_mV.take 16
shrincs_block hmmSymV := symRun {} hmmBlkV 0x1000#64 24
private theorem hmmIndepV : allPcIndep hmmBlkV = true := rfl
private theorem hmmPresV : regFilePreserved hashMergeMClob hmmSymV.res.st.regs = true := rfl

theorem hashMergeN_specV {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_hash_merge_mV) (s : MachineState) (hpc : s.pc = base)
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
  have hsub : CodeAt image base hmmBlkV := by
    have h0 := CodeAt.sub hcode 0 16 (by decide)
    simpa [hmmBlkV] using h0
  have hst1 := symRun_reloc hmmSymV hmmIndepV hsub s hpc (by
    simp only [Result.obligs, hmmSymV.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hgp]; decide)
  set u := hmmSymV.res.st.toState s (hmmSymV.res.pc.eval s + (base - 0x1000#64)) with hu
  have hupc : u.pc = base + BitVec.ofNat 64 (4 * 16) := by
    simp only [hu, SymState.toState_pc, hmmSymV.res, E.eval]
    exact bv_reloc_eq base _ _ rfl
  have hregs1 : RegsPreserved hashMergeMClob s u := SymState.regsPreserved hmmPresV s _
  have hmem1 : MemEqOutside hashBufRange s u := by
    apply SymState.memEqOutside s _
    intro kv hkv a ha
    have h0 := ha (0x1000, 0x1060) (by simp [hashBufRange])
    simp only [hmmSymV.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (intro heq; have := congrArg BitVec.toNat heq; simp [Addr.eval, E.eval, hgp] at this; omega)
  have hf_ec : fetch image u = some (.base .ECALL) := by
    rw [CodeAt.fetch_at hcode 16 0x00000073#32 rfl u hupc, decode_ecall]
  have hu5 : u.getReg .x5 = 0#64 := by simp [hu, hmmSymV.res, RegFile.get, E.eval]
  have hu10 : u.getReg .x10 = ADDR_HBUF := by simp [hu, hmmSymV.res, RegFile.get, E.eval, hgp, ADDR_HBUF]
  have hu11 : u.getReg .x11 = 64#64 := by simp [hu, hmmSymV.res, RegFile.get, E.eval]
  have hu12 : u.getReg .x12 = ADDR_HOUT := by simp [hu, hmmSymV.res, RegFile.get, E.eval, BinOp.eval, hgp, ADDR_HOUT]
  have hv : hashArgumentsValid u = true :=
    hashArgumentsValid_of u ADDR_HBUF ADDR_HOUT 1 hu10 hu11 hu12 le_rfl (by decide) (by decide) (by decide) (by decide)
  have hq : hashInput u = q := by
    unfold q wireCircuit
    apply hashInput_eq_mkQuery u ADDR_HBUF 1 le_rfl _ hu10 hu11 (by decide) (by decide)
    intro j hj
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [hu, SymState.toState_getMem, hmmSymV.res, memEval, Addr.eval, E.eval, BinOp.eval, hgp,
        ADDR_HBUF, ha0, ha4, ha7, BitVec.add_zero]
      exact packHdr0_or_pair_hiN kind layer idx1 idx2 step l r
    · simp [hu, SymState.toState_getMem, hmmSymV.res, memEval, Addr.eval, E.eval, hgp, ADDR_HBUF, ha1]
    · simp [hu, SymState.toState_getMem, hmmSymV.res, memEval, Addr.eval, E.eval, hgp, ADDR_HBUF, ha2, nodesPayloadWord]
    · simp [hu, SymState.toState_getMem, hmmSymV.res, memEval, Addr.eval, E.eval, hgp, ADDR_HBUF, ha3, nodesPayloadWord]
    · simp [hu, SymState.toState_getMem, hmmSymV.res, memEval, Addr.eval, E.eval, hgp, ADDR_HBUF, ha5, nodesPayloadWord]
    · simp [hu, SymState.toState_getMem, hmmSymV.res, memEval, Addr.eval, E.eval, hgp, ADDR_HBUF, ha6, nodesPayloadWord]
    · simp [hu, SymState.toState_getMem, hmmSymV.res, memEval, Addr.eval, E.eval, hgp, ADDR_HBUF, nodesPayloadWord]
    · simp [hu, SymState.toState_getMem, hmmSymV.res, memEval, Addr.eval, E.eval, hgp, ADDR_HBUF, nodesPayloadWord]
  have hhash := SimRun.of_hash hf_ec hu5 hv hq
  have hcomb := (SimRun.steps_then hst1 hhash).then_steps
    (f := fun t => t.setPC (t.getReg .x1 &&& ~~~1#64)) (k := 1) (cyc := 1) (fun t ans c hP _ => by
      obtain ⟨c', ⟨rfl, _⟩, _, _⟩ := hP
      have hpc2 : (writeHash u ans).pc = base + BitVec.ofNat 64 (4 * 17) := by
        rw [writeHash_pc, hupc, BitVec.add_assoc]; rfl
      exact Steps.of_ret hcode 17 rfl (writeHash u ans) hpc2)
  have hst16 : hmmSymV.res.steps = 16 := rfl
  have hcy16 : hmmSymV.res.cycles = 16 := rfl
  refine hcomb.conseq (by rw [hst16]) ?_
  rintro t ans c ⟨v, c1, ⟨c2, ⟨rfl, rfl⟩, _, rfl⟩, _, rfl, rfl⟩ _
  have hw' := writeHash_getMem_words u ans; rw [hu12] at hw'
  have hreg2 : RegsPreserved hashMergeMClob s (writeHash u ans) :=
    hregs1.trans (writeHash_regsPreserved hashMergeMClob u ans) (fun _ h => h) (fun _ h => h)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change (writeHash u ans).getReg .x1 &&& ~~~1#64 = _; rw [hreg2 .x1 (by decide)]
  · rw [MachineState.getMem_setPC]; exact hw'.1
  · rw [MachineState.getMem_setPC]; exact hw'.2.1
  · rw [MachineState.getMem_setPC]; exact hw'.2.2.1
  · rw [MachineState.getMem_setPC]; exact hw'.2.2.2
  · intro r hr; rw [MachineState.getReg_setPC]; exact hreg2 r hr
  · intro a ha
    have h0 := ha (0x1000, 0x1060) (by simp [hashBufRange])
    rw [MachineState.getMem_setPC, writeHash_getMem_ne u ans a]
    · exact hmem1 a ha
    all_goals (rw [hu12]; intro heq; have := congrArg BitVec.toNat heq; simp [ADDR_HOUT] at this; omega)
  · simp [ExecCost.add, hst16, hcy16, q, wireCircuit, mkQuery_blocks]; omega

private def h64BlkV : List (BitVec 32) := (CODE_hash_merge_mV.drop 12).take 4
shrincs_block h64SymV := symRun {} h64BlkV 0x1000#64 8
private theorem h64IndepV : allPcIndep h64BlkV = true := rfl
private theorem h64PresV : regFilePreserved hash64GoClob h64SymV.res.st.regs = true := rfl
private theorem h64MemNilV : h64SymV.res.st.mem = [] := rfl

theorem hash64Go_specV {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_hash_merge_mV) (s : MachineState)
    (hpc : s.pc = base + BitVec.ofNat 64 (4 * 12)) (hgp : s.getReg .x3 = 0x1000#64)
    (w : Nat → Word) (hw : ∀ j < 8, s.getMem (ADDR_HBUF + BitVec.ofNat 64 (8 * j)) = w j) :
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
  have hsub : CodeAt image (base + BitVec.ofNat 64 (4 * 12)) h64BlkV := by
    simpa [h64BlkV] using CodeAt.sub hcode 12 4 (by decide)
  have hst := symRun_reloc h64SymV h64IndepV hsub s hpc (by simp [Result.obligs, h64SymV.res, Oblig.all])
  set u := h64SymV.res.st.toState s (h64SymV.res.pc.eval s + ((base + BitVec.ofNat 64 (4 * 12)) - 0x1000#64)) with hu
  have hupc : u.pc = base + BitVec.ofNat 64 (4 * 16) := by
    simp only [hu, SymState.toState_pc, h64SymV.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
  have hf_ec : fetch image u = some (.base .ECALL) := by
    rw [CodeAt.fetch_at hcode 16 0x00000073#32 rfl u hupc, decode_ecall]
  have hu5 : u.getReg .x5 = 0#64 := by simp [hu, h64SymV.res, RegFile.get, E.eval]
  have hu10 : u.getReg .x10 = ADDR_HBUF := by simp [hu, h64SymV.res, RegFile.get, E.eval, hgp, ADDR_HBUF]
  have hu11 : u.getReg .x11 = 64#64 := by simp [hu, h64SymV.res, RegFile.get, E.eval]
  have hu12 : u.getReg .x12 = ADDR_HOUT := by simp [hu, h64SymV.res, RegFile.get, E.eval, BinOp.eval, hgp, ADDR_HOUT]
  have hv : hashArgumentsValid u = true :=
    hashArgumentsValid_of u ADDR_HBUF ADDR_HOUT 1 hu10 hu11 hu12 le_rfl (by decide) (by decide) (by decide) (by decide)
  have hq' : hashInput u = mkQuery 1 le_rfl w := by
    apply hashInput_eq_mkQuery u ADDR_HBUF 1 le_rfl w hu10 hu11 (by decide) (by decide)
    intro j hj; rw [SymState.memEq_of_nil h64MemNilV s _]; exact hw j hj
  have hhash := SimRun.of_hash hf_ec hu5 hv hq'
  have hcomb := (SimRun.steps_then hst hhash).then_steps
    (f := fun t => t.setPC (t.getReg .x1 &&& ~~~1#64)) (k := 1) (cyc := 1) (fun t ans c hP _ => by
      obtain ⟨c', ⟨rfl, _⟩, _, _⟩ := hP
      have hpc2 : (writeHash u ans).pc = base + BitVec.ofNat 64 (4 * 17) := by
        rw [writeHash_pc, hupc, BitVec.add_assoc]; rfl
      exact Steps.of_ret hcode 17 rfl (writeHash u ans) hpc2)
  have hst4 : h64SymV.res.steps = 4 := rfl
  have hcy4 : h64SymV.res.cycles = 4 := rfl
  refine hcomb.conseq (by rw [hst4]) ?_
  rintro t ans c ⟨v, c1, ⟨c2, ⟨rfl, rfl⟩, _, rfl⟩, _, rfl, rfl⟩ _
  have hw' := writeHash_getMem_words u ans; rw [hu12] at hw'
  have hregs : RegsPreserved hash64GoClob s u := SymState.regsPreserved h64PresV s _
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
    · exact SymState.memEq_of_nil h64MemNilV s _ a
    all_goals (rw [hu12]; intro heq; have := congrArg BitVec.toNat heq; simp [ADDR_HOUT] at this; omega)
  · simp [ExecCost.add, hst4, hcy4, mkQuery_blocks]; omega

private def h64ZBlkV : List (BitVec 32) := (CODE_hash_merge_mV.drop 10).take 2
shrincs_block h64ZSymV := symRun {} h64ZBlkV 0x1000#64 8
private theorem h64ZIndepV : allPcIndep h64ZBlkV = true := rfl
private theorem h64ZPresV : regFilePreserved [] h64ZSymV.res.st.regs = true := rfl

theorem hash64ZeroGo_specV {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_hash_merge_mV) (s : MachineState)
    (hpc : s.pc = base + BitVec.ofNat 64 (4 * 10)) (hgp : s.getReg .x3 = 0x1000#64)
    (w : Nat → Word)
    (hw6 : ∀ j < 6, s.getMem (ADDR_HBUF + BitVec.ofNat 64 (8 * j)) = w j)
    (hw6z : w 6 = 0#64) (hw7z : w 7 = 0#64) :
    SimRun image s (hQuery (mkQuery 1 le_rfl w)) 8
      (fun t ans c =>
        t.pc = s.getReg .x1 &&& ~~~1#64 ∧
        t.getMem ADDR_HOUT = ans.extractLsb' 0 64 ∧
        t.getMem (ADDR_HOUT + 8#64) = ans.extractLsb' 64 64 ∧
        t.getMem (ADDR_HOUT + 16#64) = ans.extractLsb' 128 64 ∧
        t.getMem (ADDR_HOUT + 24#64) = ans.extractLsb' 192 64 ∧
        RegsPreserved hash64GoClob s t ∧
        MemEqOutside hashBufRange s t ∧
        c = ⟨8, 7 + ORACLE_QUERY_RISCV_CYCLES, 1, 1⟩) := by
  have hsub : CodeAt image (base + BitVec.ofNat 64 (4 * 10)) h64ZBlkV := by
    simpa [h64ZBlkV] using CodeAt.sub hcode 10 2 (by decide)
  have hst := symRun_reloc h64ZSymV h64ZIndepV hsub s hpc (by
    simp only [Result.obligs, h64ZSymV.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hgp]; decide)
  set u := h64ZSymV.res.st.toState s (h64ZSymV.res.pc.eval s + ((base + BitVec.ofNat 64 (4 * 10)) - 0x1000#64)) with hu
  have hupc : u.pc = base + BitVec.ofNat 64 (4 * 12) := by
    simp only [hu, SymState.toState_pc, h64ZSymV.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
  have hregs0 : ∀ r, u.getReg r = s.getReg r := fun r => SymState.regsPreserved h64ZPresV s _ r (by simp)
  have hmem0 : MemEqOutside hashBufRange s u := by
    apply SymState.memEqOutside s _
    intro kv hkv a ha
    have h0 := ha (0x1000, 0x1060) (by simp [hashBufRange])
    simp only [h64ZSymV.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl <;>
      (intro heq; have := congrArg BitVec.toNat heq; simp [Addr.eval, E.eval, hgp] at this; omega)
  have huw : ∀ j < 8, u.getMem (ADDR_HBUF + BitVec.ofNat 64 (8 * j)) = w j := by
    intro j hj
    interval_cases j
    · rw [← hw6 0 (by decide)]; simp only [hu, SymState.toState_getMem, h64ZSymV.res, memEval, Addr.eval, E.eval, hgp, ADDR_HBUF]; simp (config := { decide := true })
    · rw [← hw6 1 (by decide)]; simp only [hu, SymState.toState_getMem, h64ZSymV.res, memEval, Addr.eval, E.eval, hgp, ADDR_HBUF]; simp (config := { decide := true })
    · rw [← hw6 2 (by decide)]; simp only [hu, SymState.toState_getMem, h64ZSymV.res, memEval, Addr.eval, E.eval, hgp, ADDR_HBUF]; simp (config := { decide := true })
    · rw [← hw6 3 (by decide)]; simp only [hu, SymState.toState_getMem, h64ZSymV.res, memEval, Addr.eval, E.eval, hgp, ADDR_HBUF]; simp (config := { decide := true })
    · rw [← hw6 4 (by decide)]; simp only [hu, SymState.toState_getMem, h64ZSymV.res, memEval, Addr.eval, E.eval, hgp, ADDR_HBUF]; simp (config := { decide := true })
    · rw [← hw6 5 (by decide)]; simp only [hu, SymState.toState_getMem, h64ZSymV.res, memEval, Addr.eval, E.eval, hgp, ADDR_HBUF]; simp (config := { decide := true })
    · rw [hw6z]; simp only [hu, SymState.toState_getMem, h64ZSymV.res, memEval, Addr.eval, E.eval, hgp, ADDR_HBUF]; simp (config := { decide := true })
    · rw [hw7z]; simp only [hu, SymState.toState_getMem, h64ZSymV.res, memEval, Addr.eval, E.eval, hgp, ADDR_HBUF]; simp (config := { decide := true })
  have hh := hash64Go_specV hcode u hupc ((hregs0 .x3).trans hgp) w huw
  have hst2 : h64ZSymV.res.steps = 2 := rfl
  have hcy2 : h64ZSymV.res.cycles = 2 := rfl
  refine (SimRun.steps_then hst hh).conseq (by rw [hst2]) ?_
  rintro t ans c ⟨c1, ⟨tpc, _, _, _, _, h0, h8, h16, h24, hreg, hmem, rfl⟩, _, rfl⟩ _
  refine ⟨by rw [tpc, hregs0 .x1], h0, h8, h16, h24,
    fun r hr => (hreg r hr).trans (hregs0 r),
    fun a ha => (hmem a fun r hr => by
      have h0 := ha (0x1000, 0x1060) (by simp [hashBufRange])
      simp at hr; subst hr; omega).trans (hmem0 a ha),
    by simp [ExecCost.add, hst2, hcy2]; omega⟩

private def h64XBlkV : List (BitVec 32) := (CODE_hash_merge_mV.drop 13).take 3
shrincs_block h64XSymV := symRun {} h64XBlkV 0x1000#64 8
private theorem h64XIndepV : allPcIndep h64XBlkV = true := rfl
private theorem h64XPresV : regFilePreserved [.x5, .x11, .x12] h64XSymV.res.st.regs = true := rfl
private theorem h64XMemNilV : h64XSymV.res.st.mem = [] := rfl

theorem hash64GoX10_specV {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_hash_merge_mV) (s : MachineState)
    (hpc : s.pc = base + BitVec.ofNat 64 (4 * 13)) (hgp : s.getReg .x3 = 0x1000#64)
    (src : Nat) (h10 : s.getReg .x10 = BitVec.ofNat 64 src) (h8 : src % 8 = 0) (hr : src + 64 ≤ 0x1000000)
    (w : Nat → Word) (hw : ∀ j < 8, s.getMem (BitVec.ofNat 64 src + BitVec.ofNat 64 (8 * j)) = w j) :
    SimRun image s (hQuery (mkQuery 1 le_rfl w)) 5
      (fun t ans c =>
        t.pc = s.getReg .x1 &&& ~~~1#64 ∧
        t.getReg .x10 = BitVec.ofNat 64 src ∧
        t.getMem ADDR_HOUT = ans.extractLsb' 0 64 ∧
        t.getMem (ADDR_HOUT + 8#64) = ans.extractLsb' 64 64 ∧
        t.getMem (ADDR_HOUT + 16#64) = ans.extractLsb' 128 64 ∧
        t.getMem (ADDR_HOUT + 24#64) = ans.extractLsb' 192 64 ∧
        RegsPreserved [.x5, .x11, .x12] s t ∧
        MemEqOutside [(0x1040, 0x1060)] s t ∧
        c = ⟨5, 4 + ORACLE_QUERY_RISCV_CYCLES, 1, 1⟩) := by
  have hsub : CodeAt image (base + BitVec.ofNat 64 (4 * 13)) h64XBlkV := by
    simpa [h64XBlkV] using CodeAt.sub hcode 13 3 (by decide)
  have hst := symRun_reloc h64XSymV h64XIndepV hsub s hpc (by simp [Result.obligs, h64XSymV.res, Oblig.all])
  set u := h64XSymV.res.st.toState s (h64XSymV.res.pc.eval s + ((base + BitVec.ofNat 64 (4 * 13)) - 0x1000#64)) with hu
  have hupc : u.pc = base + BitVec.ofNat 64 (4 * 16) := by
    simp only [hu, SymState.toState_pc, h64XSymV.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
  have hf_ec : fetch image u = some (.base .ECALL) := by
    rw [CodeAt.fetch_at hcode 16 0x00000073#32 rfl u hupc, decode_ecall]
  have hregs : RegsPreserved [.x5, .x11, .x12] s u := SymState.regsPreserved h64XPresV s _
  have hu5 : u.getReg .x5 = 0#64 := by simp [hu, h64XSymV.res, RegFile.get, E.eval]
  have hu10 : u.getReg .x10 = BitVec.ofNat 64 src := (hregs .x10 (by decide)).trans h10
  have hu11 : u.getReg .x11 = 64#64 := by simp [hu, h64XSymV.res, RegFile.get, E.eval]
  have hu12 : u.getReg .x12 = ADDR_HOUT := by simp [hu, h64XSymV.res, RegFile.get, E.eval, BinOp.eval, hgp, ADDR_HOUT]
  have hsrc_lt : src < 2 ^ 64 := by omega
  have hv : hashArgumentsValid u = true :=
    hashArgumentsValid_of u (BitVec.ofNat 64 src) ADDR_HOUT 1 hu10 hu11 hu12 le_rfl
      (by rw [bv_ofNat_toNat_of_lt hsrc_lt]; exact h8) (by rw [bv_ofNat_toNat_of_lt hsrc_lt]; unfold MEMORY_BYTES; omega) (by decide) (by decide)
  have hq' : hashInput u = mkQuery 1 le_rfl w := by
    apply hashInput_eq_mkQuery u (BitVec.ofNat 64 src) 1 le_rfl w hu10 hu11
      (by rw [bv_ofNat_toNat_of_lt hsrc_lt]; exact h8) (by rw [bv_ofNat_toNat_of_lt hsrc_lt]; omega)
    intro j hj; rw [SymState.memEq_of_nil h64XMemNilV s _]; exact hw j hj
  have hhash := SimRun.of_hash hf_ec hu5 hv hq'
  have hcomb := (SimRun.steps_then hst hhash).then_steps
    (f := fun t => t.setPC (t.getReg .x1 &&& ~~~1#64)) (k := 1) (cyc := 1) (fun t ans c hP _ => by
      obtain ⟨c', ⟨rfl, _⟩, _, _⟩ := hP
      have hpc2 : (writeHash u ans).pc = base + BitVec.ofNat 64 (4 * 17) := by
        rw [writeHash_pc, hupc, BitVec.add_assoc]; rfl
      exact Steps.of_ret hcode 17 rfl (writeHash u ans) hpc2)
  have hst3 : h64XSymV.res.steps = 3 := rfl
  have hcy3 : h64XSymV.res.cycles = 3 := rfl
  refine hcomb.conseq (by rw [hst3]) ?_
  rintro t ans c ⟨v, c1, ⟨c2, ⟨rfl, rfl⟩, _, rfl⟩, _, rfl, rfl⟩ _
  have hw' := writeHash_getMem_words u ans; rw [hu12] at hw'
  have hreg1 : RegsPreserved [.x5, .x11, .x12] s (writeHash u ans) :=
    hregs.trans (writeHash_regsPreserved [.x5, .x11, .x12] u ans) (fun _ h => h) (fun _ h => h)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change (writeHash u ans).getReg .x1 &&& ~~~1#64 = _; rw [hreg1 .x1 (by decide)]
  · rw [MachineState.getReg_setPC, writeHash_getReg, hu10]
  · rw [MachineState.getMem_setPC]; exact hw'.1
  · rw [MachineState.getMem_setPC]; exact hw'.2.1
  · rw [MachineState.getMem_setPC]; exact hw'.2.2.1
  · rw [MachineState.getMem_setPC]; exact hw'.2.2.2
  · intro r hr; rw [MachineState.getReg_setPC]; exact hreg1 r hr
  · intro a ha
    have h0 := ha (0x1040, 0x1060) (by simp)
    rw [MachineState.getMem_setPC, writeHash_getMem_ne u ans a]
    · exact SymState.memEq_of_nil h64XMemNilV s _ a
    all_goals (rw [hu12]; intro heq; have := congrArg BitVec.toNat heq; simp [ADDR_HOUT] at this; omega)
  · simp [ExecCost.add, hst3, hcy3, mkQuery_blocks]; omega



theorem hashMergeN_specV_full {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_hash_merge_mV) (s : MachineState) (hpc : s.pc = base)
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
        t.getReg .x5 = 0#64 ∧ t.getReg .x10 = ADDR_HBUF ∧ t.getReg .x11 = 64#64 ∧ t.getReg .x12 = ADDR_HOUT ∧
        (∀ j < 8, t.getMem (ADDR_HBUF + BitVec.ofNat 64 (8 * j)) = packet kind layer word1 idx1 idx2 step l r j) ∧
        RootInput t (l, r) ∧
        t.getMem ADDR_HOUT = ans.extractLsb' 0 64 ∧
        t.getMem (ADDR_HOUT + 8#64) = ans.extractLsb' 64 64 ∧
        t.getMem (ADDR_HOUT + 16#64) = ans.extractLsb' 128 64 ∧
        t.getMem (ADDR_HOUT + 24#64) = ans.extractLsb' 192 64 ∧
        RegsPreserved hashMergeMClob s t ∧
        MemEqOutside hashBufRange s t ∧
        c = ⟨18, 17 + ORACLE_QUERY_RISCV_CYCLES, 1, 1⟩) := by
  intro q
  have hsub : CodeAt image base hmmBlkV := by
    have h0 := CodeAt.sub hcode 0 16 (by decide)
    simpa [hmmBlkV] using h0
  have hst1 := symRun_reloc hmmSymV hmmIndepV hsub s hpc (by
    simp only [Result.obligs, hmmSymV.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hgp]; decide)
  set u := hmmSymV.res.st.toState s (hmmSymV.res.pc.eval s + (base - 0x1000#64)) with hu
  have hupc : u.pc = base + BitVec.ofNat 64 (4 * 16) := by
    simp only [hu, SymState.toState_pc, hmmSymV.res, E.eval]
    exact bv_reloc_eq base _ _ rfl
  have hregs1 : RegsPreserved hashMergeMClob s u := SymState.regsPreserved hmmPresV s _
  have hmem1 : MemEqOutside hashBufRange s u := by
    apply SymState.memEqOutside s _
    intro kv hkv a ha
    have h0 := ha (0x1000, 0x1060) (by simp [hashBufRange])
    simp only [hmmSymV.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (intro heq; have := congrArg BitVec.toNat heq; simp [Addr.eval, E.eval, hgp] at this; omega)
  have hf_ec : fetch image u = some (.base .ECALL) := by
    rw [CodeAt.fetch_at hcode 16 0x00000073#32 rfl u hupc, decode_ecall]
  have hu5 : u.getReg .x5 = 0#64 := by simp [hu, hmmSymV.res, RegFile.get, E.eval]
  have hu10 : u.getReg .x10 = ADDR_HBUF := by simp [hu, hmmSymV.res, RegFile.get, E.eval, hgp, ADDR_HBUF]
  have hu11 : u.getReg .x11 = 64#64 := by simp [hu, hmmSymV.res, RegFile.get, E.eval]
  have hu12 : u.getReg .x12 = ADDR_HOUT := by simp [hu, hmmSymV.res, RegFile.get, E.eval, BinOp.eval, hgp, ADDR_HOUT]
  have hv : hashArgumentsValid u = true :=
    hashArgumentsValid_of u ADDR_HBUF ADDR_HOUT 1 hu10 hu11 hu12 le_rfl (by decide) (by decide) (by decide) (by decide)
  have huPkt : ∀ j < 8, u.getMem (ADDR_HBUF + BitVec.ofNat 64 (8 * j)) = packet kind layer word1 idx1 idx2 step l r j := by
    intro j hj
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [hu, SymState.toState_getMem, hmmSymV.res, memEval, Addr.eval, E.eval, BinOp.eval, hgp,
        ADDR_HBUF, ha0, ha4, ha7, BitVec.add_zero, packet]
      exact packHdr0_or_pair_hiN kind layer idx1 idx2 step l r
    · simp [hu, SymState.toState_getMem, hmmSymV.res, memEval, Addr.eval, E.eval, hgp, ADDR_HBUF, ha1, packet]
    · simp [hu, SymState.toState_getMem, hmmSymV.res, memEval, Addr.eval, E.eval, hgp, ADDR_HBUF, ha2, packet, nodesPayloadWord]
    · simp [hu, SymState.toState_getMem, hmmSymV.res, memEval, Addr.eval, E.eval, hgp, ADDR_HBUF, ha3, packet, nodesPayloadWord]
    · simp [hu, SymState.toState_getMem, hmmSymV.res, memEval, Addr.eval, E.eval, hgp, ADDR_HBUF, ha5, packet, nodesPayloadWord]
    · simp [hu, SymState.toState_getMem, hmmSymV.res, memEval, Addr.eval, E.eval, hgp, ADDR_HBUF, ha6, packet, nodesPayloadWord]
    · simp [hu, SymState.toState_getMem, hmmSymV.res, memEval, Addr.eval, E.eval, hgp, ADDR_HBUF, packet, nodesPayloadWord]
    · simp [hu, SymState.toState_getMem, hmmSymV.res, memEval, Addr.eval, E.eval, hgp, ADDR_HBUF, packet, nodesPayloadWord]
  have hq : hashInput u = q := by
    unfold q wireCircuit
    apply hashInput_eq_mkQuery u ADDR_HBUF 1 le_rfl _ hu10 hu11 (by decide) (by decide)
    intro j hj; exact (huPkt j hj).trans rfl
  have hhash := SimRun.of_hash hf_ec hu5 hv hq
  have hcomb := (SimRun.steps_then hst1 hhash).then_steps
    (f := fun t => t.setPC (t.getReg .x1 &&& ~~~1#64)) (k := 1) (cyc := 1) (fun t ans c hP _ => by
      obtain ⟨c', ⟨rfl, _⟩, _, _⟩ := hP
      have hpc2 : (writeHash u ans).pc = base + BitVec.ofNat 64 (4 * 17) := by
        rw [writeHash_pc, hupc, BitVec.add_assoc]; rfl
      exact Steps.of_ret hcode 17 rfl (writeHash u ans) hpc2)
  have hst16 : hmmSymV.res.steps = 16 := rfl
  have hcy16 : hmmSymV.res.cycles = 16 := rfl
  refine hcomb.conseq (by rw [hst16]) ?_
  rintro t ans c ⟨v, c1, ⟨c2, ⟨rfl, rfl⟩, _, rfl⟩, _, rfl, rfl⟩ _
  have hw' := writeHash_getMem_words u ans; rw [hu12] at hw'
  have hreg2 : RegsPreserved hashMergeMClob s (writeHash u ans) :=
    hregs1.trans (writeHash_regsPreserved hashMergeMClob u ans) (fun _ h => h) (fun _ h => h)
  have hbuf : ∀ j < 8, ((writeHash u ans).setPC ((writeHash u ans).getReg .x1 &&& ~~~1#64)).getMem (ADDR_HBUF + BitVec.ofNat 64 (8 * j)) = packet kind layer word1 idx1 idx2 step l r j := by
    intro j hj
    rw [MachineState.getMem_setPC, writeHash_getMem_ne u ans]
    · exact huPkt j hj
    all_goals (rw [hu12]; intro heq; have := congrArg BitVec.toNat heq; simp [ADDR_HBUF, ADDR_HOUT] at this; omega)
  refine ⟨?_, ?_, ?_, ?_, ?_, hbuf, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change (writeHash u ans).getReg .x1 &&& ~~~1#64 = _; rw [hreg2 .x1 (by decide)]
  · rw [MachineState.getReg_setPC, writeHash_getReg, hu5]
  · rw [MachineState.getReg_setPC, writeHash_getReg, hu10]
  · rw [MachineState.getReg_setPC, writeHash_getReg, hu11]
  · rw [MachineState.getReg_setPC, writeHash_getReg, hu12]
  · refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [ADDR_HBUF, packet, nodesPayloadWord] using hbuf 2 (by decide)
    · simpa [ADDR_HBUF, packet, nodesPayloadWord] using hbuf 3 (by decide)
    · simpa [ADDR_HBUF, packet, nodesPayloadWord] using hbuf 4 (by decide)
    · simpa [ADDR_HBUF, packet, nodesPayloadWord] using hbuf 5 (by decide)
  · rw [MachineState.getMem_setPC]; exact hw'.1
  · rw [MachineState.getMem_setPC]; exact hw'.2.1
  · rw [MachineState.getMem_setPC]; exact hw'.2.2.1
  · rw [MachineState.getMem_setPC]; exact hw'.2.2.2
  · intro r hr; rw [MachineState.getReg_setPC]; exact hreg2 r hr
  · intro a ha
    have h0 := ha (0x1000, 0x1060) (by simp [hashBufRange])
    rw [MachineState.getMem_setPC, writeHash_getMem_ne u ans a]
    · exact hmem1 a ha
    all_goals (rw [hu12]; intro heq; have := congrArg BitVec.toNat heq; simp [ADDR_HOUT] at this; omega)
  · simp [ExecCost.add, hst16, hcy16, q, wireCircuit, mkQuery_blocks]; omega


private def rcBlk0        : List (BitVec 32) := CODE_run_chainV.take 1
private def rcBlkMem      : List (BitVec 32) := (CODE_run_chainV.drop 1).take 5
private def rcBlkPostSet  : List (BitVec 32) := (CODE_run_chainV.drop 7).take 2
private def rcBlkChk7     : List (BitVec 32) := (CODE_run_chainV.drop 9).take 1
private def rcBlkSet241   : List (BitVec 32) := (CODE_run_chainV.drop 10).take 1
private def rcBlkPre      : List (BitVec 32) := (CODE_run_chainV.drop 11).take 2
private def rcBlkTail     : List (BitVec 32) := (CODE_run_chainV.drop 14).take 1
private def rcBlkFin      : List (BitVec 32) := (CODE_run_chainV.drop 15).take 3
private def rcBlkSetup    : List (BitVec 32) := (CODE_run_chainV.drop 19).take 10
private def rcBlkCorePre  : List (BitVec 32) := (CODE_run_chainV.drop 30).take 3
private def rcBlkCorePost : List (BitVec 32) := (CODE_run_chainV.drop 34).take 12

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
private theorem rcPresMemAll   : regFilePreserved []           rcSymMem.res.st.regs      = true := rfl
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
private theorem decode_jal_x6_68 : decodeInstruction 0x0440036f#32 = some (.base (.JAL .x6 68#21)) := rfl

/-- Shared 11-word setup helper (`CODE_run_chainV.drop 19`, 11 steps), returning via `jr x31`. -/
theorem rcSetup_spec_safe {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_run_chainV) (s : MachineState)
    (hpc : s.pc = base + BitVec.ofNat 64 (4 * 19))
    (hx3 : s.getReg .x3 = 0x1000#64)
    (kind layer idx1 idx2 start : Nat) (hstart : start < 128)
    (hx13 : s.getReg .x13 = packHdr0 0 kind layer idx1 idx2 0 0)
    (hx15 : s.getReg .x15 = BitVec.ofNat 64 start) :
    ∃ t : MachineState,
      SafeSteps image s 11 11 t ∧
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
  have hsub : CodeAt image (base + BitVec.ofNat 64 (4 * 19)) rcBlkSetup := by
    simpa [rcBlkSetup] using CodeAt.sub hcode 19 10 (by decide)
  have hst := symRun_safe_reloc rcSymSetup rcIndepSetup hsub s hpc (by simp [Result.obligsSafe, rcSymSetup.res, Oblig.allSafe])
  set u := rcSymSetup.res.st.toState s (rcSymSetup.res.pc.eval s + ((base + BitVec.ofNat 64 (4 * 19)) - 0x1000#64)) with hu
  have hupc : u.pc = base + BitVec.ofNat 64 (4 * 29) := by
    simp only [hu, SymState.toState_pc, rcSymSetup.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
  have hf_jr : fetch image u = some (.base (.JALR .x0 .x31 0#12)) := by
    rw [CodeAt.fetch_at hcode 29 0x000f8067#32 rfl u hupc, decode_jr_x31]
  have hregs : RegsPreserved rcSetupClob s u := SymState.regsPreserved rcPresSetup s _
  refine ⟨_, SafeSteps.of_eq (hst.trans (SafeSteps.of_jr hf_jr)) rfl rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change u.getReg .x31 &&& ~~~1#64 = _; rw [hregs .x31 (by decide)]
  · simp [hu, rcSymSetup.res, RegFile.get, E.eval]
  · simp [hu, rcSymSetup.res, RegFile.get, E.eval, BinOp.eval]
  · simp [hu, rcSymSetup.res, RegFile.get, E.eval]
  · simp [hu, rcSymSetup.res, RegFile.get, E.eval, BinOp.eval, hx3, ADDR_HOUT]
  · simp only [MachineState.getReg_setPC, hu, SymState.toState_getReg, rcSymSetup.res, RegFile.get, E.eval, BinOp.eval, hx13, hx15]
    exact packHdr0_or_step kind layer idx1 idx2 start hstart
  · simp [hu, rcSymSetup.res, RegFile.get, E.eval]
  · simp [hu, rcSymSetup.res, RegFile.get, E.eval]
  · simp [hu, rcSymSetup.res, RegFile.get, E.eval]
  · simp [hu, rcSymSetup.res, RegFile.get, E.eval]
  · intro r hr; rw [MachineState.getReg_setPC]; exact hregs r hr
  · intro a; rw [MachineState.getMem_setPC]; exact SymState.memEq_of_nil rcMemNilSetup s _ a

/-- Shared 17-word hash+reduce+step core (`CODE_run_chainV.drop 30`), returning via `jr x6`. -/
theorem chainCore_spec_safe {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_run_chainV) (s : MachineState)
    (hpc : s.pc = base + BitVec.ofNat 64 (4 * 30))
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
  have hsubPre : CodeAt image (base + BitVec.ofNat 64 (4 * 30)) rcBlkCorePre := by
    simpa [rcBlkCorePre] using CodeAt.sub hcode 30 3 (by decide)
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
  set u1 := rcSymCorePre.res.st.toState s (rcSymCorePre.res.pc.eval s + ((base + BitVec.ofNat 64 (4 * 30)) - 0x1000#64)) with hu1
  have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 33) := by
    simp only [hu1, SymState.toState_pc, rcSymCorePre.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
  have hu1_regs : ∀ r, u1.getReg r = s.getReg r := fun r => SymState.regsPreserved rcPresCorePre s _ r (by simp)
  have hf_ec : fetch image u1 = some (.base .ECALL) := by
    rw [CodeAt.fetch_at hcode 33 0x00000073#32 rfl u1 hu1pc, decode_ecall]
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
  have hsubPost : CodeAt image (base + BitVec.ofNat 64 (4 * 34)) rcBlkCorePost := by
    simpa [rcBlkCorePost] using CodeAt.sub hcode 34 12 (by decide)
  have hcomb := (SafeSimRun.steps_then hstPre hhash).then_steps
    (f := fun t =>
      let w := rcSymCorePost.res.st.toState t (rcSymCorePost.res.pc.eval t + ((base + BitVec.ofNat 64 (4 * 34)) - 0x1000#64))
      w.setPC (w.getReg .x6 &&& ~~~1#64))
    (k := rcSymCorePost.res.steps + 1) (cyc := rcSymCorePost.res.cycles + 1) (fun t ans c hP _ => by
      obtain ⟨c', ⟨rfl, _⟩, _, _⟩ := hP
      have hpc2 : (writeHash u1 ans).pc = base + BitVec.ofNat 64 (4 * 34) := by
        rw [writeHash_pc, hu1pc, BitVec.add_assoc]; rfl
      have hoblPost : rcSymCorePost.res.obligsSafe (writeHash u1 ans) := by
        simp [Result.obligsSafe, rcSymCorePost.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, hu1_regs, hx12, ADDR_HOUT]; decide
      have hstPost := symRun_safe_reloc rcSymCorePost rcIndepCorePost hsubPost (writeHash u1 ans) hpc2 hoblPost
      set w := rcSymCorePost.res.st.toState (writeHash u1 ans) _ with hw
      have hwpc : w.pc = base + BitVec.ofNat 64 (4 * 46) := by
        simp only [hw, SymState.toState_pc, rcSymCorePost.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
      have hf_jr : fetch image w = some (.base (.JALR .x0 .x6 0#12)) := by
        rw [CodeAt.fetch_at hcode 46 0x00030067#32 rfl w hwpc, decode_jr_x6]
      exact hstPost.trans (SafeSteps.of_jr hf_jr))
  refine hcomb.conseq (by simp [rcSymCorePre.res, rcSymCorePost.res]) ?_
  rintro t ans c ⟨v, c1, ⟨c2, ⟨rfl, rfl⟩, _, rfl⟩, _, rfl, rfl⟩ _
  have hw := writeHash_getMem_words u1 ans; rw [hu1_regs, hx12] at hw
  have hregs2 : RegsPreserved chainCoreClob (writeHash u1 ans)
      (rcSymCorePost.res.st.toState (writeHash u1 ans)
        (rcSymCorePost.res.pc.eval (writeHash u1 ans) + ((base + BitVec.ofNat 64 (4 * 34)) - 0x1000#64))) :=
    SymState.regsPreserved rcPresCorePost _ _
  have hregAll : RegsPreserved chainCoreClob s
      (rcSymCorePost.res.st.toState (writeHash u1 ans)
        (rcSymCorePost.res.pc.eval (writeHash u1 ans) + ((base + BitVec.ofNat 64 (4 * 34)) - 0x1000#64))) :=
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

/-- Shared 4-word return epilogue (`CODE_run_chainV.drop 15`, 4 steps). -/
theorem rcFin_spec_safe {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_run_chainV) (s : MachineState)
    (hpc : s.pc = base + BitVec.ofNat 64 (4 * 15)) :
    ∃ t : MachineState,
      SafeSteps image s 4 4 t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10 = s.getReg .x28 ∧
      t.getReg .x11 = s.getReg .x29 ∧
      t.getReg .x12 = s.getReg .x30 ∧
      RegsPreserved [.x10, .x11, .x12] s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have hsubFin : CodeAt image (base + BitVec.ofNat 64 (4 * 15)) rcBlkFin := by
    simpa [rcBlkFin] using CodeAt.sub hcode 15 3 (by decide)
  have hstFin := symRun_safe_reloc rcSymFin rcIndepFin hsubFin s hpc (by simp [Result.obligsSafe, rcSymFin.res, Oblig.allSafe])
  set u := rcSymFin.res.st.toState s (rcSymFin.res.pc.eval s + ((base + BitVec.ofNat 64 (4 * 15)) - 0x1000#64)) with hu
  have hupc : u.pc = base + BitVec.ofNat 64 (4 * 18) := by
    simp only [hu, SymState.toState_pc, rcSymFin.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
  have hret := SafeSteps.of_ret hcode 18 rfl u hupc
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
    (hcode : CodeAt image base CODE_run_chainV)
    (kind layer idx1 idx2 word1 : Nat) (useStep1 : Bool) (start k : Nat) (_hbound : start + (k + 1) < 128)
    (nd : Node) (s : MachineState)
    (hpc : s.pc = base + BitVec.ofNat 64 (4 * 11))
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
        t.pc = base + BitVec.ofNat 64 (if k = 0 then 4 * 15 else 4 * 11) ∧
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
  have hsubPre : CodeAt image (base + BitVec.ofNat 64 (4 * 11)) rcBlkPre := by
    simpa [rcBlkPre] using CodeAt.sub hcode 11 2 (by decide)
  have hstPre := symRun_safe_reloc rcSymPre rcIndepPre hsubPre s hpc (by simp [Result.obligsSafe, rcSymPre.res, Oblig.allSafe])
  set u1 := rcSymPre.res.st.toState s (rcSymPre.res.pc.eval s + ((base + BitVec.ofNat 64 (4 * 11)) - 0x1000#64)) with hu1
  have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 13) := by
    simp only [hu1, SymState.toState_pc, rcSymPre.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
  have hf_jal : fetch image u1 = some (.base (.JAL .x6 68#21)) := by
    rw [CodeAt.fetch_at hcode 13 0x0440036f#32 rfl u1 hu1pc, decode_jal_x6_68]
  have hstJal := SafeSteps.of_jal hf_jal
  set u2 := (u1.setReg .x6 (u1.pc + 4#64)).setPC (u1.pc + signExtend21 68#21) with hu2
  have hu2pc : u2.pc = base + BitVec.ofNat 64 (4 * 30) := by
    change u1.pc + signExtend21 68#21 = _; rw [hu1pc, BitVec.add_assoc]; rfl
  have hreg1 : RegsPreserved [.x31] s u1 := SymState.regsPreserved rcPresPre s _
  have hu2_r : ∀ r : Reg, r ≠ .x6 → r ≠ .x31 → u2.getReg r = s.getReg r := by
    intro r hr6 hr31
    rw [hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hr6)]
    exact hreg1 r (by simp [hr31])
  have hreg2 : RegsPreserved runChainClob s u2 := by
    intro r hr
    exact hu2_r r (by intro h; subst h; simp [runChainClob] at hr) (by intro h; subst h; simp [runChainClob] at hr)
  have hu2_6 : u2.getReg .x6 = base + BitVec.ofNat 64 (4 * 14) := by
    rw [hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hu1pc, BitVec.add_assoc]; rfl
  have hu2_31 : u2.getReg .x31 = packHdr0 0 kind layer idx1 idx2 start (nodeHiBit nd) := by
    rw [hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
    simp only [hu1, SymState.toState_getReg, rcSymPre.res, RegFile.get, E.eval, BinOp.eval, hx13, hx30]
    rw [BitVec.or_comm]
    exact packHdr0_or_hiMask kind layer idx1 idx2 start (nodeHiBit nd) (lt_trans (nodeHiBit_lt2 nd) (by decide))
  have hu2_m : ∀ a : Word, u2.getMem a = s.getMem a := by
    intro a; rw [hu2, MachineState.getMem_setPC, MachineState.getMem_setReg]
    exact SymState.memEq_of_nil rcMemNilPre s _ a
  have hcore := chainCore_spec_safe hcode u2 hu2pc ADDR_HBUF (by decide) (by decide) (Or.inl (by decide))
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
  have hsubTail : CodeAt image (base + BitVec.ofNat 64 (4 * 14)) rcBlkTail := by
    simpa [rcBlkTail] using CodeAt.sub hcode 14 1 (by decide)
  have hbase_al := base_add_al hcode 14 (by decide)
  have hcomb := (SafeSimRun.steps_then (hstPre.trans hstJal) hcore).then_steps
    (f := fun t => rcSymTail.res.st.toState t (rcSymTail.res.pc.eval t + ((base + BitVec.ofNat 64 (4 * 14)) - 0x1000#64)))
    (k := rcSymTail.res.steps) (cyc := rcSymTail.res.cycles) (fun t ans c hP _ => by
      obtain ⟨c', ⟨htpc, _⟩, _, _⟩ := hP
      have htpc' : t.pc = base + BitVec.ofNat 64 (4 * 14) := by rw [htpc, hu2_6, hbase_al]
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
  have hregTail : RegsPreserved [] v (rcSymTail.res.st.toState v (rcSymTail.res.pc.eval v + ((base + BitVec.ofNat 64 (4 * 14)) - 0x1000#64))) := SymState.regsPreserved rcPresTail v _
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
    (hcode : CodeAt image base CODE_run_chainV)
    (kind layer idx1 idx2 word1 : Nat) (useStep1 : Bool) :
    ∀ (steps : Nat) (start : Nat) (_hbound : start + (steps + 1) < 128)
      (nd : Node) (s : MachineState),
      s.pc = base + BitVec.ofNat 64 (4 * 11) →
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
          t.pc = base + BitVec.ofNat 64 (4 * 15) ∧
          t.getReg .x28 = nodeLo0 res ∧
          t.getReg .x29 = nodeLo1 res ∧
          t.getReg .x30 = BitVec.ofNat 64 (nodeHiBit res) ∧
          RegsPreserved runChainClob s t ∧
          MemEqOutside hashBufRange s t ∧
          c = ⟨21 * (steps + 1), (23 + ORACLE_QUERY_RISCV_CYCLES) * (steps + 1), steps + 1, steps + 1⟩) := by
  intro steps
  induction steps with
  | zero =>
    intro start hbound nd s hpc hx5 hx7 hx10 hx11 hx12 hx13 hx14 hx16 hx28 hx29 hx30 hm8 hm32 hm40 hm48 hm56
    have h1 := runChain_step_safe hcode kind layer idx1 idx2 word1 useStep1 start 0 hbound nd s hpc hx5 hx7 hx10 hx11 hx12 hx13 hx14 hx16 hx28 hx29 hx30 hm8 hm32 hm40 hm48 hm56
    simp only [chainIdeal, bind_pure]
    refine (h1.map (fun ans => if useStep1 = true ∧ start = 0 then step1NodeOf ans else chainNodeOf ans)).conseq (by omega) ?_
    rintro t res c ⟨ans, ⟨htpc, _, _, _, _, _, _, _, _, h28, h29, h30, _, _, _, _, _, hreg, hmem, rfl⟩, rfl⟩ _
    refine ⟨htpc, h28, h29, h30, hreg, hmem, by simp⟩
  | succ k ih =>
    intro start hbound nd s hpc hx5 hx7 hx10 hx11 hx12 hx13 hx14 hx16 hx28 hx29 hx30 hm8 hm32 hm40 hm48 hm56
    have h1 := runChain_step_safe hcode kind layer idx1 idx2 word1 useStep1 start (k + 1) hbound nd s hpc hx5 hx7 hx10 hx11 hx12 hx13 hx14 hx16 hx28 hx29 hx30 hm8 hm32 hm40 hm48 hm56
    change SafeSimRun image s (hQuery _ >>= fun ans => chainIdeal kind layer idx1 idx2 word1 useStep1 (start + 1) (k + 1) _) _ _
    have hbind := h1.bind
      (ideal₂ := fun ans => chainIdeal kind layer idx1 idx2 word1 useStep1 (start + 1) (k + 1)
        (if useStep1 = true ∧ start = 0 then step1NodeOf ans else chainNodeOf ans))
      (m₂ := 21 * (k + 1))
      (P₂ := fun u2 _ _ t res c =>
        t.pc = base + BitVec.ofNat 64 (4 * 15) ∧
        t.getReg .x28 = nodeLo0 res ∧ t.getReg .x29 = nodeLo1 res ∧ t.getReg .x30 = BitVec.ofNat 64 (nodeHiBit res) ∧
        RegsPreserved runChainClob u2 t ∧ MemEqOutside hashBufRange u2 t ∧
        c = ⟨21 * (k + 1), (23 + ORACLE_QUERY_RISCV_CYCLES) * (k + 1), k + 1, k + 1⟩)
      fun u2 ans c1 hP1 _ => by
      obtain ⟨upc, u5, u7, u10, u11, u12, u13, u14, u16, u28, u29, u30, um8, um32, um40, um48, um56, _, _, _⟩ := hP1
      exact ih (start + 1) (by omega) _ u2 (by simpa using upc) u5 u7 u10 u11 u12 u13 (by simpa [HI_A] using u14) u16 u28 u29 u30 um8 um32 um40 um48 um56
    refine hbind.conseq (by omega) ?_
    rintro t res c ⟨u2, ans, c1, c2, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hreg1, hmem1, rfl⟩, _,
      ⟨htpc, h28, h29, h30, hreg2, hmem2, rfl⟩, _, rfl⟩ _
    refine ⟨htpc, h28, h29, h30, hreg1.trans hreg2 (fun _ h => h) (fun _ h => h), hmem1.trans hmem2, ?_⟩
    simp only [ExecCost.add]; congr 1 <;> ring

theorem runChain_spec_safe {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_run_chainV) (s : MachineState) (hpc : s.pc = base)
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
    (ha7 : if useStep1 = true then s.getReg .x17 ≠ 0#64 else s.getReg .x17 = 0#64) :
    SafeSimRun image s (chainIdeal kind layer idx1 idx2 word1 useStep1 start steps nd)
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
  have hobl0 : rcSym0.res.obligsSafe s := by simp [Result.obligsSafe, rcSym0.res, Oblig.allSafe]
  have hst0 := symRun_safe_reloc rcSym0 rcIndep0 hsub0 s hpc hobl0
  set u0 := rcSym0.res.st.toState s (rcSym0.res.pc.eval s + (base - 0x1000#64)) with hu0
  cases steps with
  | zero =>
    have hu0pc : u0.pc = base + BitVec.ofNat 64 (4 * 18) := by
      simp only [hu0, SymState.toState_pc, rcSym0.res, E.eval, CmpOp.eval, ha6, ↓reduceIte]
      exact bv_reloc_eq base _ _ rfl
    have hret := SafeSteps.of_ret hcode 18 rfl u0 hu0pc
    have hregs0 : RegsPreserved runChainClob s u0 := SymState.regsPreserved rcPres0 s _
    refine (SafeSimRun.of_steps_val nd (hst0.trans hret)).conseq (by simp [rcSym0.res]) ?_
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
    have hmem0 : ∀ a, u0.getMem a = s.getMem a := SymState.memEq_of_nil rcMemNil0 s _
    have hu0_regs : ∀ r, u0.getReg r = s.getReg r := fun r =>
      SymState.regsPreserved rcPres0All s _ r (by simp)
    have hsubMem : CodeAt image (base + BitVec.ofNat 64 (4 * 1)) rcBlkMem := by
      simpa [rcBlkMem] using CodeAt.sub hcode 1 5 (by decide)
    have hoblMem : rcSymMem.res.obligsSafe u0 := by
      simp [Result.obligsSafe, rcSymMem.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, hu0_regs, hx3]; decide
    have hstMem := symRun_safe_reloc rcSymMem rcIndepMem hsubMem u0 hu0pc hoblMem
    set um := rcSymMem.res.st.toState u0 (rcSymMem.res.pc.eval u0 + ((base + BitVec.ofNat 64 (4 * 1)) - 0x1000#64)) with hum
    have humpc : um.pc = base + BitVec.ofNat 64 (4 * 6) := by
      simp only [hum, SymState.toState_pc, rcSymMem.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
    have hum_regs : ∀ r, um.getReg r = s.getReg r := fun r =>
      (SymState.regsPreserved rcPresMemAll u0 _ r (by simp)).trans (hu0_regs r)
    have hmem1 : MemEqOutside hashBufRange u0 um := by
      apply SymState.memEqOutside u0 _
      intro kv hkv a ha
      have h0 := ha (0x1000, 0x1060) (by simp [hashBufRange])
      simp only [rcSymMem.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl | rfl | rfl | rfl | rfl <;>
        (intro heq; have := congrArg BitVec.toNat heq; simp [Addr.eval, E.eval, hu0_regs, hx3] at this; omega)
    have hf_jal : fetch image um = some (.base (.JAL .x31 52#21)) := by
      rw [CodeAt.fetch_at hcode 6 0x03400fef#32 rfl um humpc, decode_jal_x31_52]
    have hstJal := SafeSteps.of_jal hf_jal
    set uj := (um.setReg .x31 (um.pc + 4#64)).setPC (um.pc + signExtend21 52#21) with huj
    have hujpc : uj.pc = base + BitVec.ofNat 64 (4 * 19) := by
      change um.pc + signExtend21 52#21 = _; rw [humpc, BitVec.add_assoc]; rfl
    have huj_31 : uj.getReg .x31 = base + BitVec.ofNat 64 (4 * 7) := by
      rw [huj, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), humpc, BitVec.add_assoc]; rfl
    have huj_r : ∀ r : Reg, r ≠ .x31 → uj.getReg r = s.getReg r := fun r hr => by
      rw [huj, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hr), hum_regs]
    have huj_m : ∀ a, uj.getMem a = um.getMem a := fun a => by
      rw [huj, MachineState.getMem_setPC, MachineState.getMem_setReg]
    obtain ⟨us, hstSet, huspc, hus5, hus7, hus11, hus12, hus13, hus14, hus28, hus29, hus30, hregsSet, hmemSet⟩ :=
      rcSetup_spec_safe hcode uj hujpc (by rw [huj_r .x3 (by decide), hx3]) kind layer idx1 idx2 start (by omega)
        (by rw [huj_r .x13 (by decide), ha3]) (by rw [huj_r .x15 (by decide), ha5])
    have huspc' : us.pc = base + BitVec.ofNat 64 (4 * 7) := by
      rw [huspc, huj_31, base_add_al hcode 7 (by decide)]
    have hsubPost : CodeAt image (base + BitVec.ofNat 64 (4 * 7)) rcBlkPostSet := by
      simpa [rcBlkPostSet] using CodeAt.sub hcode 7 2 (by decide)
    have hstPost := symRun_safe_reloc rcSymPostSet rcIndepPostSet hsubPost us huspc' (by simp [Result.obligsSafe, rcSymPostSet.res, Oblig.allSafe])
    set u1 := rcSymPostSet.res.st.toState us (rcSymPostSet.res.pc.eval us + ((base + BitVec.ofNat 64 (4 * 7)) - 0x1000#64)) with hu1
    have hregsPost : RegsPreserved [.x10] us u1 := SymState.regsPreserved rcPresPostSet us _
    have hmemPost : ∀ a, u1.getMem a = us.getMem a := SymState.memEq_of_nil rcMemNilPostSet us _
    have hus_15 : us.getReg .x15 = BitVec.ofNat 64 start := by rw [hregsSet .x15 (by decide), huj_r .x15 (by decide), ha5]
    have hus_17 : if useStep1 = true then us.getReg .x17 ≠ 0#64 else us.getReg .x17 = 0#64 := by rw [hregsSet .x17 (by decide), huj_r .x17 (by decide)]; exact ha7
    have hreach11 : ∃ u2 : MachineState, ∃ k11 cyc11 : Nat,
        k11 ≤ 2 ∧ cyc11 ≤ 2 ∧
        SafeSteps image u1 k11 cyc11 u2 ∧
        u2.pc = base + BitVec.ofNat 64 (4 * 11) ∧
        u2.getReg .x14 = BitVec.ofNat 64 (if useStep1 = true ∧ start = 0 then HI_1 else HI_A) ∧
        RegsPreserved [.x14] u1 u2 ∧
        (∀ a, u2.getMem a = u1.getMem a) := by
      by_cases hstZero : start = 0
      · subst hstZero
        have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 9) := by
          simp only [hu1, SymState.toState_pc, rcSymPostSet.res, E.eval, CmpOp.eval, hus_15, ↓reduceIte]
          exact bv_reloc_off base _ _ _ rfl
        have hsubChk7 : CodeAt image (base + BitVec.ofNat 64 (4 * 9)) rcBlkChk7 := by
          simpa [rcBlkChk7] using CodeAt.sub hcode 9 1 (by decide)
        have hstChk7 := symRun_safe_reloc rcSymChk7 rcIndepChk7 hsubChk7 u1 hu1pc
          (by simp [Result.obligsSafe, rcSymChk7.res, Oblig.allSafe])
        set u1a := rcSymChk7.res.st.toState u1 _ with hu1a
        have hu1_17 : if useStep1 = true then u1.getReg .x17 ≠ 0#64 else u1.getReg .x17 = 0#64 := by
          rw [hregsPost .x17 (by decide)]; exact hus_17
        cases useStep1 with
        | false =>
          replace hu1_17 : u1.getReg .x17 = 0#64 := by simpa using hu1_17
          refine ⟨u1a, 1, 1, by omega, by omega, hstChk7, ?_, ?_, ?_, SymState.memEq_of_nil rcMemNilChk7 u1 _⟩
          · simp only [hu1a, SymState.toState_pc, rcSymChk7.res, E.eval, CmpOp.eval, hu1_17, ↓reduceIte]
            exact bv_reloc_off base _ _ _ rfl
          · rw [SymState.regsPreserved rcPresChk7All u1 _ .x14 (by simp), hregsPost .x14 (by decide), hus14]; rfl
          · intro r _; exact SymState.regsPreserved rcPresChk7All u1 _ r (by simp)
        | true =>
          replace hu1_17 : (u1.getReg .x17 == 0#64) = false := by simpa using hu1_17
          have hu1apc : u1a.pc = base + BitVec.ofNat 64 (4 * 10) := by
            simp only [hu1a, SymState.toState_pc, rcSymChk7.res, E.eval, CmpOp.eval, hu1_17]
            exact bv_reloc_off base _ _ _ rfl
          have hsubSet241 : CodeAt image (base + BitVec.ofNat 64 (4 * 10)) rcBlkSet241 := by
            simpa [rcBlkSet241] using CodeAt.sub hcode 10 1 (by decide)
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
      · have hstNe : BitVec.ofNat 64 start ≠ 0#64 := by
          intro h; have := congrArg BitVec.toNat h
          rw [bv_ofNat_toNat_of_lt (by omega)] at this; simp at this; exact hstZero this
        have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 11) := by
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
    have hloop := runChain_loop_safe hcode kind layer idx1 idx2 word1 useStep1 k start hbound nd u2 hu2pc
      (by rw [hu2_of_us .x5 (by decide) (by decide), hus5])
      (by rw [hu2_of_us .x7 (by decide) (by decide), hus7])
      (by rw [hu2_regs .x10 (by decide)]; simp [hu1, rcSymPostSet.res, RegFile.get, E.eval, hregsSet .x3 (by decide), huj_r .x3 (by decide), hx3, ADDR_HBUF])
      (by rw [hu2_of_us .x11 (by decide) (by decide), hus11])
      (by rw [hu2_of_us .x12 (by decide) (by decide), hus12])
      (by rw [hu2_of_us .x13 (by decide) (by decide), hus13])
      hu2_14
      (by rw [hu2_of_us .x16 (by decide) (by decide), hregsSet .x16 (by decide), huj_r .x16 (by decide), ha6])
      (by rw [hu2_of_us .x28 (by decide) (by decide), hus28, huj_r .x10 (by decide), ha0])
      (by rw [hu2_of_us .x29 (by decide) (by decide), hus29, huj_r .x11 (by decide), ha1])
      (by rw [hu2_of_us .x30 (by decide) (by decide), hus30, huj_r .x12 (by decide), ha2])
      (by rw [hmem_u2_um]; simp [hum, SymState.toState_getMem, rcSymMem.res, memEval, Addr.eval, E.eval, hu0_regs, hx3, ha4, ADDR_HBUF])
      (by rw [hmem_u2_um]; simp [hum, SymState.toState_getMem, rcSymMem.res, memEval, Addr.eval, E.eval, hu0_regs, hx3, ADDR_HBUF])
      (by rw [hmem_u2_um]; simp [hum, SymState.toState_getMem, rcSymMem.res, memEval, Addr.eval, E.eval, hu0_regs, hx3, ADDR_HBUF])
      (by rw [hmem_u2_um]; simp [hum, SymState.toState_getMem, rcSymMem.res, memEval, Addr.eval, E.eval, hu0_regs, hx3, ADDR_HBUF])
      (by rw [hmem_u2_um]; simp [hum, SymState.toState_getMem, rcSymMem.res, memEval, Addr.eval, E.eval, hu0_regs, hx3, ADDR_HBUF])
    have hpre := hst0.trans (hstMem.trans (hstJal.trans (hstSet.trans (hstPost.trans hst11))))
    have hsubFin : CodeAt image (base + BitVec.ofNat 64 (4 * 15)) rcBlkFin := by
      simpa [rcBlkFin] using CodeAt.sub hcode 15 3 (by decide)
    have hcomb := (SafeSimRun.steps_then hpre hloop).then_steps
      (f := fun t =>
        let u := rcSymFin.res.st.toState t (rcSymFin.res.pc.eval t + ((base + BitVec.ofNat 64 (4 * 15)) - 0x1000#64))
        u.setPC (u.getReg .x1 &&& ~~~1#64))
      (k := rcSymFin.res.steps + 1) (cyc := rcSymFin.res.cycles + 1) (fun t res c hP _ => by
        obtain ⟨c', ⟨htpc, _⟩, _, _⟩ := hP
        have hstFin := symRun_safe_reloc rcSymFin rcIndepFin hsubFin t htpc
          (by simp [Result.obligsSafe, rcSymFin.res, Oblig.allSafe])
        set u := rcSymFin.res.st.toState t _ with hu
        have hupc : u.pc = base + BitVec.ofNat 64 (4 * 18) := by
          simp only [hu, SymState.toState_pc, rcSymFin.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
        exact hstFin.trans (SafeSteps.of_ret hcode 18 rfl u hupc))
    refine hcomb.conseq (by simp [rcSym0.res, rcSymMem.res, rcSymPostSet.res, rcSymFin.res]; omega) ?_
    rintro t res c ⟨v, c1, ⟨c2, ⟨hvpc, hv28, hv29, hv30, hvRegs, hvMem, rfl⟩, _, rfl⟩, _, rfl, rfl⟩ _
    have hregPre : RegsPreserved runChainClob s u2 := by
      intro r hr
      have h10 : r ≠ .x10 := by intro h; subst h; simp [runChainClob] at hr
      have h14 : r ≠ .x14 := by intro h; subst h; simp [runChainClob] at hr
      have h31 : r ≠ .x31 := by intro h; subst h; simp [runChainClob] at hr
      rw [hu2_of_us r h10 h14, hregsSet r (fun h => hr ((by decide : ∀ x, x ∈ rcSetupClob → x ∈ runChainClob) r h)), huj_r r h31]
    set pcFin := rcSymFin.res.pc.eval v + ((base + BitVec.ofNat 64 (4 * 15)) - 0x1000#64)
    have hregFin : RegsPreserved runChainClob v (rcSymFin.res.st.toState v pcFin) :=
      SymState.regsPreserved rcPresFin v pcFin
    have hregAll : RegsPreserved runChainClob s (rcSymFin.res.st.toState v pcFin) :=
      hregPre.trans (hvRegs.trans hregFin (fun _ h => h) (fun _ h => h)) (fun _ h => h) (fun _ h => h)
    have hmemPre : MemEqOutside hashBufRange s u2 := fun a ha => by
      rw [hmem_u2_um, hmem1 a ha, hmem0]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · change (rcSymFin.res.st.toState v pcFin).getReg .x1 &&& ~~~1#64 = _
      rw [hregAll .x1 (by decide)]
    · simp [rcSymFin.res, RegFile.get, E.eval, hv28]
    · simp [rcSymFin.res, RegFile.get, E.eval, hv29]
    · simp [rcSymFin.res, RegFile.get, E.eval, hv30]
    · intro r hr; rw [MachineState.getReg_setPC]; exact hregAll r hr
    · intro a ha; rw [MachineState.getMem_setPC, SymState.memEq_of_nil rcMemNilFin]; exact (hmemPre.trans hvMem) a ha
    · simp [ExecCost.add, rcSym0.res, rcSymMem.res, rcSymPostSet.res, rcSymFin.res]; omega
    · simp [ExecCost.add, rcSym0.res, rcSymMem.res, rcSymPostSet.res, rcSymFin.res]; omega
    · simp [ExecCost.add]
    · simp [ExecCost.add]

/-! ### Exact 128/64-bit Division (`CODE_divmod_128_64`, 14 insns, `0 < d < 2^63`) -/

theorem runChain_spec {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_run_chainV) (s : MachineState) (hpc : s.pc = base)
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
    (ha7 : if useStep1 = true then s.getReg .x17 ≠ 0#64 else s.getReg .x17 = 0#64) :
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
        c.calls = steps) :=
  (runChain_spec_safe hcode s hpc hx3 kind layer idx1 idx2 word1 start steps useStep1 nd hbound ha0 ha1 ha2 ha3 ha4 ha5 ha6 ha7).toSimRun


private def dm128Init : List (BitVec 32) := CODE_dm128W.take 2
private def dm128Pre  : List (BitVec 32) := (CODE_dm128W.drop 2).take 5
private def dm128Sub  : List (BitVec 32) := (CODE_dm128W.drop 7).take 2
private def dm128Tail : List (BitVec 32) := (CODE_dm128W.drop 9).take 2
private def dm128Fin  : List (BitVec 32) := (CODE_dm128W.drop 11).take 1

shrincs_block dm128InitSym := symRun {} dm128Init 0x1000#64 8
shrincs_block dm128PreSym  := symRun {} dm128Pre  0x1000#64 10
shrincs_block dm128SubSym  := symRun {} dm128Sub  0x1000#64 6
shrincs_block dm128TailSym := symRun {} dm128Tail 0x1000#64 6
shrincs_block dm128FinSym  := symRun {} dm128Fin  0x1000#64 6

private theorem dm128IndepInit : allPcIndep dm128Init = true := rfl
private theorem dm128IndepPre  : allPcIndep dm128Pre  = true := rfl
private theorem dm128IndepSub  : allPcIndep dm128Sub  = true := rfl
private theorem dm128IndepTail : allPcIndep dm128Tail = true := rfl
private theorem dm128IndepFin  : allPcIndep dm128Fin  = true := rfl

def divmod128Clob : List Reg := [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x28]
def divmod128LoopClob : List Reg := [.x5, .x6, .x7, .x10, .x28]

private theorem dm128PresInit : regFilePreserved divmod128Clob dm128InitSym.res.st.regs = true := rfl
private theorem dm128PresPre  : regFilePreserved divmod128LoopClob dm128PreSym.res.st.regs = true := rfl
private theorem dm128PresSub  : regFilePreserved divmod128LoopClob dm128SubSym.res.st.regs = true := rfl
private theorem dm128PresTail : regFilePreserved divmod128LoopClob dm128TailSym.res.st.regs = true := rfl
private theorem dm128PresFin  : regFilePreserved divmod128Clob dm128FinSym.res.st.regs = true := rfl
private theorem dm128MemInit  : dm128InitSym.res.st.mem = [] := rfl
private theorem dm128MemPre   : dm128PreSym.res.st.mem  = [] := rfl
private theorem dm128MemSub   : dm128SubSym.res.st.mem  = [] := rfl
private theorem dm128MemTail  : dm128TailSym.res.st.mem = [] := rfl
private theorem dm128MemFin   : dm128FinSym.res.st.mem  = [] := rfl

private theorem dm128_loop {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_dm128W) (d : Nat) (hd0 : 0 < d) (hd63 : d < 2 ^ 63) :
    ∀ (rem : Nat) (_hrem63 : rem ≤ 63) (r q hiB : Nat) (s : MachineState),
      r < d → q < 2 ^ (63 - rem) → hiB < 2 ^ (rem + 1) →
      s.pc = base + BitVec.ofNat 64 (4 * 2) →
      s.getReg .x5 = BitVec.ofNat 64 r →
      s.getReg .x7 = BitVec.ofNat 64 (rem + 1) →
      s.getReg .x10 = BitVec.ofNat 64 (hiB * 2 ^ (63 - rem) + q) →
      s.getReg .x12 = BitVec.ofNat 64 d →
      let val := r * 2 ^ (rem + 1) + hiB
      let qFin := q * 2 ^ (rem + 1) + val / d
      let rFin := val % d
      ∃ t : MachineState, ∃ k cyc : Nat,
        k ≤ 9 * (rem + 1) ∧ cyc ≤ 9 * (rem + 1) ∧
        Steps image s k cyc t ∧
        t.pc = base + BitVec.ofNat 64 (4 * 11) ∧
        t.getReg .x5 = BitVec.ofNat 64 rFin ∧
        t.getReg .x10 = BitVec.ofNat 64 qFin ∧
        RegsPreserved divmod128LoopClob s t ∧
        (∀ a, t.getMem a = s.getMem a) := by
  intro rem
  induction rem with
  | zero =>
    intro _ r q hiB s hrd hqlt hhiB hpc hx5 hx7 hx10 hx12
    have hd64 : d < 2 ^ 64 := by omega
    have hx10_lt : hiB * 2 ^ 63 + q < 2 ^ 64 := by omega
    have hbit_eq : (BitVec.ofNat 64 (hiB * 2 ^ 63 + q) >>> 63) = BitVec.ofNat 64 hiB := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, bv_ofNat_toNat_of_lt hx10_lt,
        bv_ofNat_toNat_of_lt (by omega : hiB < 2 ^ 64), Nat.mul_comm hiB _, Nat.mul_add_div (by decide),
        Nat.div_eq_of_lt hqlt, Nat.add_zero]
    have hshl_eq : (BitVec.ofNat 64 (hiB * 2 ^ 63 + q) <<< 1) = BitVec.ofNat 64 (2 * q) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, bv_ofNat_toNat_of_lt hx10_lt,
        bv_ofNat_toNat_of_lt (by omega : 2 * q < 2 ^ 64)]
      have h1 : (hiB * 2 ^ 63 + q) * 2 = 2 * q + hiB * 2 ^ 64 := by ring
      rw [pow_one, h1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    have hr1_lt : 2 * r + hiB < 2 ^ 64 := by omega
    have hr1_bv : (BitVec.ofNat 64 r <<< 1) ||| BitVec.ofNat 64 hiB = BitVec.ofNat 64 (2 * r + hiB) := by
      rw [BitVec.or_comm, bv_or_shift_eq_add (by omega) (by decide) (by omega)]; congr 1; ring
    have hsubPre : CodeAt image (base + BitVec.ofNat 64 (4 * 2)) dm128Pre := by
      simpa [dm128Pre] using CodeAt.sub hcode 2 5 (by decide)
    have hstPre := symRun_reloc dm128PreSym dm128IndepPre hsubPre s hpc
      (by simp [Result.obligs, dm128PreSym.res, Oblig.all])
    set u1 := dm128PreSym.res.st.toState s _ with hu1
    have hreg1 := SymState.regsPreserved dm128PresPre s (dm128PreSym.res.pc.eval s + ((base + BitVec.ofNat 64 (4 * 2)) - 0x1000#64))
    have hmem1 := SymState.memEq_of_nil dm128MemPre s (dm128PreSym.res.pc.eval s + ((base + BitVec.ofNat 64 (4 * 2)) - 0x1000#64))
    set v := 2 * r + hiB
    have hv_eq : r * 2 ^ (0 + 1) + hiB = v := by simp [v]; ring
    have hu1_5 : u1.getReg .x5 = BitVec.ofNat 64 v := by
      simp only [hu1, SymState.toState_getReg, dm128PreSym.res, RegFile.get, E.eval, BinOp.eval, hx5, hx10,
        show (1#64 : Word).toNat % 64 = 1 from rfl, show (63#64 : Word).toNat % 64 = 63 from rfl, hbit_eq]
      exact hr1_bv
    have hu1_10 : u1.getReg .x10 = BitVec.ofNat 64 (2 * q) := by
      simp only [hu1, SymState.toState_getReg, dm128PreSym.res, RegFile.get, E.eval, BinOp.eval, hx10,
        show (1#64 : Word).toNat % 64 = 1 from rfl]
      exact hshl_eq
    have hu1_7 : u1.getReg .x7 = 1#64 := by simp [hu1, dm128PreSym.res, RegFile.get, E.eval, hx7]
    have hu1_12 : u1.getReg .x12 = BitVec.ofNat 64 d := by rw [hreg1 .x12 (by decide), hx12]
    have hsubTail : CodeAt image (base + BitVec.ofNat 64 (4 * 9)) dm128Tail := by
      simpa [dm128Tail] using CodeAt.sub hcode 9 2 (by decide)
    by_cases hvd : v < d
    · have hcmp : (BitVec.ofNat 64 v).ult (BitVec.ofNat 64 d) = true := by
        simp [BitVec.ult, bv_ofNat_toNat_of_lt hr1_lt, bv_ofNat_toNat_of_lt hd64, hvd]
      have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 9) := by
        simp only [hu1, SymState.toState_pc, dm128PreSym.res, E.eval, BinOp.eval, CmpOp.eval,
          hx5, hx10, hx12, show (1#64 : Word).toNat % 64 = 1 from rfl,
          show (63#64 : Word).toNat % 64 = 63 from rfl, hbit_eq, hr1_bv, hcmp, ↓reduceIte]
        exact bv_reloc_off base _ _ _ rfl
      have hstT := symRun_reloc dm128TailSym dm128IndepTail hsubTail u1 hu1pc
        (by simp [Result.obligs, dm128TailSym.res, Oblig.all])
      set u2 := dm128TailSym.res.st.toState u1 _ with hu2
      have hreg2 := SymState.regsPreserved dm128PresTail u1 (dm128TailSym.res.pc.eval u1 + ((base + BitVec.ofNat 64 (4 * 9)) - 0x1000#64))
      refine ⟨u2, 7, 7, by omega, by omega,
        Steps.of_eq (hstPre.trans hstT) (by simp [dm128PreSym.res, dm128TailSym.res])
          (by simp [dm128PreSym.res, dm128TailSym.res]), ?_, ?_, ?_,
        hreg1.trans hreg2 (fun _ h => h) (fun _ h => h),
        fun a => by rw [SymState.memEq_of_nil dm128MemTail, hmem1]⟩
      · simp only [hu2, SymState.toState_pc, dm128TailSym.res, E.eval, BinOp.eval, CmpOp.eval, hu1_7]
        exact bv_reloc_off base _ _ _ rfl
      · simp only [hu2, SymState.toState_getReg, dm128TailSym.res, RegFile.get, E.eval, hu1_5, hv_eq]
        rw [Nat.mod_eq_of_lt hvd]
      · simp only [hu2, SymState.toState_getReg, dm128TailSym.res, RegFile.get, E.eval, hu1_10, hv_eq]
        rw [Nat.div_eq_of_lt hvd, Nat.add_zero]; congr 1; ring
    · have hdv : d ≤ v := by omega
      have hcmp : (BitVec.ofNat 64 v).ult (BitVec.ofNat 64 d) = false := by
        simp [BitVec.ult, bv_ofNat_toNat_of_lt hr1_lt, bv_ofNat_toNat_of_lt hd64]; omega
      have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 7) := by
        simp only [hu1, SymState.toState_pc, dm128PreSym.res, E.eval, BinOp.eval, CmpOp.eval,
          hx5, hx10, hx12, show (1#64 : Word).toNat % 64 = 1 from rfl,
          show (63#64 : Word).toNat % 64 = 63 from rfl, hbit_eq, hr1_bv, hcmp, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_off base _ _ _ rfl
      have hsubS : CodeAt image (base + BitVec.ofNat 64 (4 * 7)) dm128Sub := by
        simpa [dm128Sub] using CodeAt.sub hcode 7 2 (by decide)
      have hstS := symRun_reloc dm128SubSym dm128IndepSub hsubS u1 hu1pc
        (by simp [Result.obligs, dm128SubSym.res, Oblig.all])
      set u1s := dm128SubSym.res.st.toState u1 _ with hu1s
      have hu1spc : u1s.pc = base + BitVec.ofNat 64 (4 * 9) := by
        simp only [hu1s, SymState.toState_pc, dm128SubSym.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
      have hstT := symRun_reloc dm128TailSym dm128IndepTail hsubTail u1s hu1spc
        (by simp [Result.obligs, dm128TailSym.res, Oblig.all])
      set u2 := dm128TailSym.res.st.toState u1s _ with hu2
      have hregS := SymState.regsPreserved dm128PresSub u1 (dm128SubSym.res.pc.eval u1 + ((base + BitVec.ofNat 64 (4 * 7)) - 0x1000#64))
      have hregT := SymState.regsPreserved dm128PresTail u1s (dm128TailSym.res.pc.eval u1s + ((base + BitVec.ofNat 64 (4 * 9)) - 0x1000#64))
      have hdiv1 : v / d = 1 := by
        have h1 : v = (v - d) + 1 * d := by omega
        rw [h1, Nat.add_mul_div_right _ _ hd0, Nat.div_eq_of_lt (by omega)]
      have hmod1 : v % d = v - d := by
        have h1 : v = (v - d) + d := by omega
        conv_lhs => rw [h1]; rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have hu1s_7 : u1s.getReg .x7 = 1#64 := by simp [hu1s, dm128SubSym.res, RegFile.get, E.eval, hu1_7]
      have hu1s_5 : u1s.getReg .x5 = BitVec.ofNat 64 (v - d) := by
        simp only [hu1s, SymState.toState_getReg, dm128SubSym.res, RegFile.get, E.eval, BinOp.eval, hu1_5, hu1_12]
        exact bv_ofNat_sub hdv hr1_lt
      have hu1s_10 : u1s.getReg .x10 = BitVec.ofNat 64 (2 * q + 1) := by
        simp only [hu1s, SymState.toState_getReg, dm128SubSym.res, RegFile.get, E.eval, BinOp.eval, hu1_10]
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_or, bv_ofNat_toNat_of_lt (by omega : 2 * q < 2 ^ 64),
          bv_ofNat_toNat_of_lt (by omega : 2 * q + 1 < 2 ^ 64)]
        have h1 : (1#64 : Word).toNat = 1 := rfl
        rw [h1, Nat.or_comm]
        have hor := nat_lor_eq_add_of_shift (a := 1) (b := q) (k := 1) (by decide)
        simp only [Nat.shiftLeft_eq, pow_one] at hor
        rw [Nat.mul_comm 2 _, hor, Nat.add_comm]
      refine ⟨u2, 9, 9, le_rfl, le_rfl,
        Steps.of_eq (hstPre.trans (hstS.trans hstT))
          (by simp [dm128PreSym.res, dm128SubSym.res, dm128TailSym.res])
          (by simp [dm128PreSym.res, dm128SubSym.res, dm128TailSym.res]), ?_, ?_, ?_,
        hreg1.trans (hregS.trans hregT (fun _ h => h) (fun _ h => h)) (fun _ h => h) (fun _ h => h),
        fun a => by rw [SymState.memEq_of_nil dm128MemTail, SymState.memEq_of_nil dm128MemSub, hmem1]⟩
      · simp only [hu2, SymState.toState_pc, dm128TailSym.res, E.eval, BinOp.eval, CmpOp.eval, hu1s_7]
        exact bv_reloc_off base _ _ _ rfl
      · simp only [hu2, SymState.toState_getReg, dm128TailSym.res, RegFile.get, E.eval, hu1s_5, hv_eq, hmod1]
      · simp only [hu2, SymState.toState_getReg, dm128TailSym.res, RegFile.get, E.eval, hu1s_10, hv_eq, hdiv1]
        congr 1; ring
  | succ rem ih =>
    intro hrem64 r q hiB s hrd hqlt hhiB hpc hx5 hx7 hx10 hx12
    have hd64 : d < 2 ^ 64 := by omega
    have hpow_split : 2 ^ (rem + 1) * 2 ^ (63 - (rem + 1)) = 2 ^ 63 := by rw [← pow_add]; congr 1; omega
    have hpow_64 : 2 ^ (rem + 2) * 2 ^ (63 - (rem + 1)) = 2 ^ 64 := by rw [← pow_add]; congr 1; omega
    have hpow_hi : 2 ^ (63 - rem) = 2 * 2 ^ (63 - (rem + 1)) := by
      rw [show 63 - rem = 1 + (63 - (rem + 1)) by omega, pow_add]; simp
    have hx10_lt : hiB * 2 ^ (63 - (rem + 1)) + q < 2 ^ 64 := by
      have h1 : (hiB + 1) * 2 ^ (63 - (rem + 1)) ≤ 2 ^ (rem + 2) * 2 ^ (63 - (rem + 1)) := Nat.mul_le_mul_right _ hhiB
      rw [hpow_64, Nat.add_mul, Nat.one_mul] at h1; omega
    set b := hiB / 2 ^ (rem + 1)
    set hiB' := hiB % 2 ^ (rem + 1)
    have hb_lt : b < 2 := Nat.div_lt_of_lt_mul (by rw [pow_succ] at hhiB; exact hhiB)
    have hhiB'_lt : hiB' < 2 ^ (rem + 1) := Nat.mod_lt _ (by positivity)
    have hhiB_eq : hiB = b * 2 ^ (rem + 1) + hiB' := by
      have := (Nat.div_add_mod hiB (2 ^ (rem + 1))).symm; rw [Nat.mul_comm] at this; exact this
    have hbit_eq : (BitVec.ofNat 64 (hiB * 2 ^ (63 - (rem + 1)) + q) >>> 63) = BitVec.ofNat 64 b := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, bv_ofNat_toNat_of_lt hx10_lt,
        bv_ofNat_toNat_of_lt (by omega : b < 2 ^ 64)]
      have hdecomp : hiB * 2 ^ (63 - (rem + 1)) + q = 2 ^ 63 * b + (hiB' * 2 ^ (63 - (rem + 1)) + q) := by
        rw [hhiB_eq]; calc
          (b * 2 ^ (rem + 1) + hiB') * 2 ^ (63 - (rem + 1)) + q
            = b * (2 ^ (rem + 1) * 2 ^ (63 - (rem + 1))) + (hiB' * 2 ^ (63 - (rem + 1)) + q) := by ring
          _ = 2 ^ 63 * b + (hiB' * 2 ^ (63 - (rem + 1)) + q) := by rw [hpow_split]; ring
      have hrem_lt : hiB' * 2 ^ (63 - (rem + 1)) + q < 2 ^ 63 := by
        have h1 : (hiB' + 1) * 2 ^ (63 - (rem + 1)) ≤ 2 ^ (rem + 1) * 2 ^ (63 - (rem + 1)) := Nat.mul_le_mul_right _ hhiB'_lt
        rw [hpow_split, Nat.add_mul, Nat.one_mul] at h1; omega
      rw [hdecomp, Nat.mul_add_div (by decide), Nat.div_eq_of_lt hrem_lt, Nat.add_zero]
    have hshl_lt : hiB' * 2 ^ (63 - rem) + 2 * q + 1 < 2 ^ 64 := by
      have h1 : (hiB' + 1) * 2 ^ (63 - rem) ≤ 2 ^ (rem + 1) * 2 ^ (63 - rem) := Nat.mul_le_mul_right _ hhiB'_lt
      have h2 : 2 ^ (rem + 1) * 2 ^ (63 - rem) = 2 ^ 64 := by rw [← pow_add]; congr 1; omega
      rw [h2, Nat.add_mul, Nat.one_mul] at h1; omega
    have hshl_eq : (BitVec.ofNat 64 (hiB * 2 ^ (63 - (rem + 1)) + q) <<< 1) =
        BitVec.ofNat 64 (hiB' * 2 ^ (63 - rem) + 2 * q) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, pow_one, bv_ofNat_toNat_of_lt hx10_lt,
        bv_ofNat_toNat_of_lt (by omega : hiB' * 2 ^ (63 - rem) + 2 * q < 2 ^ 64)]
      have h1 : (hiB * 2 ^ (63 - (rem + 1)) + q) * 2 = (hiB' * 2 ^ (63 - rem) + 2 * q) + b * 2 ^ 64 := by
        rw [hhiB_eq, hpow_hi]; calc
          ((b * 2 ^ (rem + 1) + hiB') * 2 ^ (63 - (rem + 1)) + q) * 2
            = hiB' * (2 * 2 ^ (63 - (rem + 1))) + 2 * q + b * (2 * (2 ^ (rem + 1) * 2 ^ (63 - (rem + 1)))) := by ring
          _ = hiB' * (2 * 2 ^ (63 - (rem + 1))) + 2 * q + b * 2 ^ 64 := by rw [hpow_split]; ring
      rw [h1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    have hr1_lt : 2 * r + b < 2 ^ 64 := by omega
    have hr1_bv : (BitVec.ofNat 64 r <<< 1) ||| BitVec.ofNat 64 b = BitVec.ofNat 64 (2 * r + b) := by
      rw [BitVec.or_comm, bv_or_shift_eq_add (by omega) (by decide) (by omega)]; congr 1; ring
    have hsubPre : CodeAt image (base + BitVec.ofNat 64 (4 * 2)) dm128Pre := by
      simpa [dm128Pre] using CodeAt.sub hcode 2 5 (by decide)
    have hstPre := symRun_reloc dm128PreSym dm128IndepPre hsubPre s hpc
      (by simp [Result.obligs, dm128PreSym.res, Oblig.all])
    set u1 := dm128PreSym.res.st.toState s _ with hu1
    have hreg1 := SymState.regsPreserved dm128PresPre s (dm128PreSym.res.pc.eval s + ((base + BitVec.ofNat 64 (4 * 2)) - 0x1000#64))
    have hmem1 := SymState.memEq_of_nil dm128MemPre s (dm128PreSym.res.pc.eval s + ((base + BitVec.ofNat 64 (4 * 2)) - 0x1000#64))
    set v := 2 * r + b
    have hu1_5 : u1.getReg .x5 = BitVec.ofNat 64 v := by
      simp only [hu1, SymState.toState_getReg, dm128PreSym.res, RegFile.get, E.eval, BinOp.eval, hx5, hx10,
        show (1#64 : Word).toNat % 64 = 1 from rfl, show (63#64 : Word).toNat % 64 = 63 from rfl, hbit_eq]
      exact hr1_bv
    have hu1_10 : u1.getReg .x10 = BitVec.ofNat 64 (hiB' * 2 ^ (63 - rem) + 2 * q) := by
      simp only [hu1, SymState.toState_getReg, dm128PreSym.res, RegFile.get, E.eval, BinOp.eval, hx10,
        show (1#64 : Word).toNat % 64 = 1 from rfl]
      exact hshl_eq
    have hu1_7 : u1.getReg .x7 = BitVec.ofNat 64 (rem + 2) := by simp [hu1, dm128PreSym.res, RegFile.get, E.eval, hx7]
    have hu1_12 : u1.getReg .x12 = BitVec.ofNat 64 d := by rw [hreg1 .x12 (by decide), hx12]
    have hstep_math :
        let r' := v % d
        let q' := 2 * q + v / d
        let val' := r' * 2 ^ (rem + 1) + hiB'
        let val  := r * 2 ^ (rem + 2) + hiB
        val' % d = val % d ∧ q' * 2 ^ (rem + 1) + val' / d = q * 2 ^ (rem + 2) + val / d := by
      intro r' q' val' val
      have hval_eq : val = (v / d) * 2 ^ (rem + 1) * d + val' := by
        simp only [val, val', r']
        have hvd := (Nat.div_add_mod v d).symm
        have hpow2 : (2 : Nat) ^ (rem + 2) = 2 * 2 ^ (rem + 1) := by rw [pow_succ]; ring
        rw [hpow2, hhiB_eq]
        have hvdef : 2 * r + b = v := rfl
        calc
          r * (2 * 2 ^ (rem + 1)) + (b * 2 ^ (rem + 1) + hiB')
            = (2 * r + b) * 2 ^ (rem + 1) + hiB' := by ring
          _ = (d * (v / d) + v % d) * 2 ^ (rem + 1) + hiB' := by rw [hvdef, ← hvd]
          _ = (v / d) * 2 ^ (rem + 1) * d + (v % d * 2 ^ (rem + 1) + hiB') := by ring
      refine ⟨?_, ?_⟩
      · rw [hval_eq, Nat.add_comm _ val', Nat.add_mul_mod_self_right]
      · rw [hval_eq, Nat.add_comm _ val', Nat.add_mul_div_right _ _ hd0]
        simp only [q']
        rw [show (2 : Nat) ^ (rem + 2) = 2 * 2 ^ (rem + 1) by rw [pow_succ]; ring]; ring
    have hreach10 : ∃ u1s : MachineState, ∃ k10 : Nat, k10 ≤ 2 ∧
        Steps image u1 k10 k10 u1s ∧
        u1s.pc = base + BitVec.ofNat 64 (4 * 9) ∧
        u1s.getReg .x5 = BitVec.ofNat 64 (v % d) ∧
        u1s.getReg .x10 = BitVec.ofNat 64 (hiB' * 2 ^ (63 - rem) + (2 * q + v / d)) ∧
        u1s.getReg .x7 = BitVec.ofNat 64 (rem + 2) ∧
        u1s.getReg .x12 = BitVec.ofNat 64 d ∧
        RegsPreserved divmod128LoopClob u1 u1s ∧ (∀ a, u1s.getMem a = u1.getMem a) := by
      by_cases hvd : v < d
      · have hcmp : (BitVec.ofNat 64 v).ult (BitVec.ofNat 64 d) = true := by
          simp [BitVec.ult, bv_ofNat_toNat_of_lt hr1_lt, bv_ofNat_toNat_of_lt hd64, hvd]
        have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 9) := by
          simp only [hu1, SymState.toState_pc, dm128PreSym.res, E.eval, BinOp.eval, CmpOp.eval,
            hx5, hx10, hx12, show (1#64 : Word).toNat % 64 = 1 from rfl,
            show (63#64 : Word).toNat % 64 = 63 from rfl, hbit_eq, hr1_bv, hcmp, ↓reduceIte]
          exact bv_reloc_off base _ _ _ rfl
        refine ⟨u1, 0, by omega, Steps.refl u1, hu1pc, ?_, ?_, hu1_7, hu1_12,
          RegsPreserved.refl _ _, fun _ => rfl⟩
        · rw [hu1_5, Nat.mod_eq_of_lt hvd]
        · rw [hu1_10, Nat.div_eq_of_lt hvd, Nat.add_zero]
      · have hdv : d ≤ v := by omega
        have hcmp : (BitVec.ofNat 64 v).ult (BitVec.ofNat 64 d) = false := by
          simp [BitVec.ult, bv_ofNat_toNat_of_lt hr1_lt, bv_ofNat_toNat_of_lt hd64]; omega
        have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 7) := by
          simp only [hu1, SymState.toState_pc, dm128PreSym.res, E.eval, BinOp.eval, CmpOp.eval,
            hx5, hx10, hx12, show (1#64 : Word).toNat % 64 = 1 from rfl,
            show (63#64 : Word).toNat % 64 = 63 from rfl, hbit_eq, hr1_bv, hcmp, Bool.false_eq_true, ↓reduceIte]
          exact bv_reloc_off base _ _ _ rfl
        have hsubS : CodeAt image (base + BitVec.ofNat 64 (4 * 7)) dm128Sub := by
          simpa [dm128Sub] using CodeAt.sub hcode 7 2 (by decide)
        have hstS := symRun_reloc dm128SubSym dm128IndepSub hsubS u1 hu1pc
          (by simp [Result.obligs, dm128SubSym.res, Oblig.all])
        set u1s := dm128SubSym.res.st.toState u1 _ with hu1s
        have hdiv1 : v / d = 1 := by
          have h1 : v = (v - d) + 1 * d := by omega
          rw [h1, Nat.add_mul_div_right _ _ hd0, Nat.div_eq_of_lt (by omega)]
        have hmod1 : v % d = v - d := by
          have h1 : v = (v - d) + d := by omega
          conv_lhs => rw [h1]; rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        refine ⟨u1s, 2, le_rfl, Steps.of_eq hstS rfl rfl, ?_, ?_, ?_, ?_, ?_,
          SymState.regsPreserved dm128PresSub u1 _, SymState.memEq_of_nil dm128MemSub u1 _⟩
        · simp only [hu1s, SymState.toState_pc, dm128SubSym.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
        · simp only [hu1s, SymState.toState_getReg, dm128SubSym.res, RegFile.get, E.eval, BinOp.eval,
            hu1_5, hu1_12, hmod1]
          exact bv_ofNat_sub hdv hr1_lt
        · simp only [hu1s, SymState.toState_getReg, dm128SubSym.res, RegFile.get, E.eval, BinOp.eval,
            hu1_10, hdiv1]
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_or, bv_ofNat_toNat_of_lt (by omega : hiB' * 2 ^ (63 - rem) + 2 * q < 2 ^ 64),
            bv_ofNat_toNat_of_lt (by omega : hiB' * 2 ^ (63 - rem) + (2 * q + 1) < 2 ^ 64)]
          have h1 : (1#64 : Word).toNat = 1 := rfl
          rw [h1, Nat.or_comm]
          have heven : hiB' * 2 ^ (63 - rem) + 2 * q = (hiB' * 2 ^ (63 - (rem + 1)) + q) * 2 := by
            rw [hpow_hi]; ring
          have hor := nat_lor_eq_add_of_shift (a := 1) (b := hiB' * 2 ^ (63 - (rem + 1)) + q) (k := 1) (by decide)
          simp only [Nat.shiftLeft_eq, pow_one] at hor
          rw [heven, hor, ← heven]; ring
        · simp [hu1s, dm128SubSym.res, RegFile.get, E.eval, hu1_7]
        · simp [hu1s, dm128SubSym.res, RegFile.get, E.eval, hu1_12]
    obtain ⟨u1s, k10, hk10, hst10, hu1spc, hu1s5, hu1s10, hu1s7, hu1s12, hreg10, hmem10⟩ := hreach10
    have hsubTail : CodeAt image (base + BitVec.ofNat 64 (4 * 9)) dm128Tail := by
      simpa [dm128Tail] using CodeAt.sub hcode 9 2 (by decide)
    have hstT := symRun_reloc dm128TailSym dm128IndepTail hsubTail u1s hu1spc
      (by simp [Result.obligs, dm128TailSym.res, Oblig.all])
    set u2 := dm128TailSym.res.st.toState u1s _ with hu2
    have hdec : BitVec.ofNat 64 (rem + 2) + 0xffffffffffffffff#64 = BitVec.ofNat 64 (rem + 1) :=
      bv_add_neg_one (by omega)
    have hne0 : BitVec.ofNat 64 (rem + 1) ≠ 0#64 := by
      intro h; have := congrArg BitVec.toNat h
      rw [bv_ofNat_toNat_of_lt (by omega)] at this; simp at this
    have hu2pc : u2.pc = base + BitVec.ofNat 64 (4 * 2) := by
      simp only [hu2, SymState.toState_pc, dm128TailSym.res, E.eval, BinOp.eval, CmpOp.eval,
        hu1s7, hdec, bne_iff_ne, if_pos hne0]
      exact bv_reloc_off base _ _ _ rfl
    have hq'_lt : 2 * q + v / d < 2 ^ (63 - rem) := by
      have hv2d : v < 2 * d := by omega
      have hdiv_le : v / d ≤ 1 := Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by omega))
      rw [hpow_hi]; omega
    obtain ⟨t, kT, cycT, hkT, hcycT, hstRest, htpc, ht5, ht10, hregT, hmemT⟩ :=
      ih (by omega) (v % d) (2 * q + v / d) hiB' u2 (Nat.mod_lt _ hd0) hq'_lt hhiB'_lt hu2pc
        (by simp [hu2, dm128TailSym.res, RegFile.get, E.eval, hu1s5])
        (by simp [hu2, dm128TailSym.res, RegFile.get, E.eval, BinOp.eval, hu1s7, hdec])
        (by simp [hu2, dm128TailSym.res, RegFile.get, E.eval, hu1s10])
        (by simp [hu2, dm128TailSym.res, RegFile.get, E.eval, hu1s12])
    have hregTail := SymState.regsPreserved dm128PresTail u1s (dm128TailSym.res.pc.eval u1s + ((base + BitVec.ofNat 64 (4 * 9)) - 0x1000#64))
    refine ⟨t, 5 + k10 + 2 + kT, 5 + k10 + 2 + cycT, by omega, by omega,
      Steps.of_eq (hstPre.trans (hst10.trans (hstT.trans hstRest)))
        (by simp [dm128PreSym.res, dm128TailSym.res]; omega)
        (by simp [dm128PreSym.res, dm128TailSym.res]; omega),
      htpc, by rw [ht5, hstep_math.1], by rw [ht10, hstep_math.2],
      hreg1.trans (hreg10.trans (hregTail.trans hregT (fun _ h => h) (fun _ h => h))
        (fun _ h => h) (fun _ h => h)) (fun _ h => h) (fun _ h => h),
      fun a => by rw [hmemT, SymState.memEq_of_nil dm128MemTail, hmem10, hmem1]⟩

theorem divmod128_64_specI {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_dm128W) (s : MachineState) (hpc : s.pc = base)
    (lo hi : Word) (d : Nat) (hd0 : 0 < d) (hd63 : d < 2 ^ 63)
    (ha0 : s.getReg .x10 = lo) (ha1 : s.getReg .x11 = hi) (ha2 : s.getReg .x12 = BitVec.ofNat 64 d) :
    let V : Nat := lo.toNat + hi.toNat * 2 ^ 64
    ∃ t : MachineState, ∃ k cyc : Nat,
      k ≤ 580 ∧ cyc ≤ 586 ∧
      Steps image s k cyc t ∧
      t.pc = base + BitVec.ofNat 64 (4 * 12) ∧
      t.getReg .x10 = BitVec.ofNat 64 ((V / d) % 2 ^ 64) ∧
      t.getReg .x12 = BitVec.ofNat 64 (V % d) ∧
      RegsPreserved divmod128Clob s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  intro V
  have hd64 : d < 2 ^ 64 := by omega
  have hdne : BitVec.ofNat 64 d ≠ 0#64 := by
    intro h; have := congrArg BitVec.toNat h; rw [bv_ofNat_toNat_of_lt hd64] at this; simp at this; omega
  have hsubI : CodeAt image base dm128Init := by
    simpa [dm128Init] using CodeAt.sub hcode 0 2 (by decide)
  have hstI := symRun_reloc dm128InitSym dm128IndepInit hsubI s hpc
    (by simp [Result.obligs, dm128InitSym.res, Oblig.all])
  set u1 := dm128InitSym.res.st.toState s _ with hu1
  have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 2) := by
    simp only [hu1, SymState.toState_pc, dm128InitSym.res, E.eval]; exact bv_reloc_eq base _ _ rfl
  have hreg1 := SymState.regsPreserved dm128PresInit s (dm128InitSym.res.pc.eval s + (base - 0x1000#64))
  have hmem1 := SymState.memEq_of_nil dm128MemInit s (dm128InitSym.res.pc.eval s + (base - 0x1000#64))
  have hu1_5 : u1.getReg .x5 = BitVec.ofNat 64 (hi.toNat % d) := by
    simp only [hu1, SymState.toState_getReg, dm128InitSym.res, RegFile.get, E.eval, BinOp.eval, ha1, ha2]
    apply BitVec.eq_of_toNat_eq
    rw [rv64_remu_toNat _ _ hdne, bv_ofNat_toNat_of_lt hd64, bv_ofNat_toNat_of_lt (by have := Nat.mod_lt hi.toNat hd0; omega)]
  have hu1_10 : u1.getReg .x10 = BitVec.ofNat 64 (lo.toNat * 2 ^ (63 - 63) + 0) := by
    simp [hu1, dm128InitSym.res, RegFile.get, E.eval, ha0]
  obtain ⟨u2, kL, cycL, hkL, hcycL, hstL, hu2pc, hu2_5, hu2_10, hregL, hmemL⟩ :=
    dm128_loop hcode d hd0 hd63 63 (by decide) (hi.toNat % d) 0 lo.toNat u1
      (Nat.mod_lt _ hd0) (by decide) lo.isLt hu1pc hu1_5
      (by simp [hu1, dm128InitSym.res, RegFile.get, E.eval]) hu1_10
      (by simp [hu1, dm128InitSym.res, RegFile.get, E.eval, ha2])
  have hVsplit : V = (hi.toNat / d) * 2 ^ 64 * d + ((hi.toNat % d) * 2 ^ 64 + lo.toNat) := by
    have hhi := (Nat.div_add_mod hi.toNat d).symm
    simp only [V]
    calc
      lo.toNat + hi.toNat * 2 ^ 64 = lo.toNat + (d * (hi.toNat / d) + hi.toNat % d) * 2 ^ 64 := by rw [← hhi]
      _ = (hi.toNat / d) * 2 ^ 64 * d + ((hi.toNat % d) * 2 ^ 64 + lo.toNat) := by ring
  have hval_lt : ((hi.toNat % d) * 2 ^ 64 + lo.toNat) / d < 2 ^ 64 := by
    apply Nat.div_lt_of_lt_mul
    have hmod : hi.toNat % d + 1 ≤ d := Nat.mod_lt _ hd0
    have hmul : (hi.toNat % d + 1) * 2 ^ 64 ≤ d * 2 ^ 64 := Nat.mul_le_mul_right _ hmod
    have := lo.isLt; linarith
  have hVdiv : V / d = (hi.toNat / d) * 2 ^ 64 + ((hi.toNat % d) * 2 ^ 64 + lo.toNat) / d := by
    rw [hVsplit, Nat.add_comm ((hi.toNat / d) * 2 ^ 64 * d), Nat.add_mul_div_right _ _ hd0, Nat.add_comm]
  have hVmod : V % d = ((hi.toNat % d) * 2 ^ 64 + lo.toNat) % d := by
    rw [hVsplit, Nat.add_comm ((hi.toNat / d) * 2 ^ 64 * d), Nat.add_mul_mod_self_right]
  have hqLo : (V / d) % 2 ^ 64 = ((hi.toNat % d) * 2 ^ 64 + lo.toNat) / d := by
    rw [hVdiv, Nat.add_comm ((hi.toNat / d) * 2 ^ 64), Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hval_lt]
  have hqHi : (V / d) / 2 ^ 64 = hi.toNat / d := by
    rw [hVdiv, Nat.add_comm ((hi.toNat / d) * 2 ^ 64), Nat.add_mul_div_right _ _ (by positivity),
      Nat.div_eq_of_lt hval_lt, Nat.zero_add]
  have hsubF : CodeAt image (base + BitVec.ofNat 64 (4 * 11)) dm128Fin := by
    simpa [dm128Fin] using CodeAt.sub hcode 11 1 (by decide)
  have hstF := symRun_reloc dm128FinSym dm128IndepFin hsubF u2 hu2pc
    (by simp [Result.obligs, dm128FinSym.res, Oblig.all])
  set u3 := dm128FinSym.res.st.toState u2 _ with hu3
  have hu3pc : u3.pc = base + BitVec.ofNat 64 (4 * 12) := by
    simp only [hu3, SymState.toState_pc, dm128FinSym.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
  have hregF := SymState.regsPreserved dm128PresFin u2 (dm128FinSym.res.pc.eval u2 + ((base + BitVec.ofNat 64 (4 * 11)) - 0x1000#64))
  have hregAll : RegsPreserved divmod128Clob s u3 :=
    hreg1.trans ((hregL.mono (by decide)).trans hregF (fun _ h => h) (fun _ h => h)) (fun _ h => h) (fun _ h => h)
  refine ⟨u3, dm128InitSym.res.steps + kL + dm128FinSym.res.steps,
    dm128InitSym.res.cycles + cycL + dm128FinSym.res.cycles,
    by simp [dm128InitSym.res, dm128FinSym.res]; omega,
    by simp [dm128InitSym.res, dm128FinSym.res]; omega,
    Steps.of_eq (hstI.trans (hstL.trans hstF)) (by omega) (by omega),
    hu3pc, ?_, ?_, hregAll, ?_⟩
  · rw [show u3.getReg .x10 = u2.getReg .x10 by simp [hu3, dm128FinSym.res, RegFile.get, E.eval], hu2_10, hqLo]; simp
  · rw [show u3.getReg .x12 = u2.getReg .x5 by simp [hu3, dm128FinSym.res, RegFile.get, E.eval], hu2_5, hVmod]
  · intro a; rw [SymState.memEq_of_nil dm128MemFin, hmemL, hmem1]

/-! ### Wave 2 Verify helpers: `houtCore_merkle`, `houtNodeRem`, `hash64CopyZero`, `vfMuladd128` -/

theorem houtCore_merkle_spec {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_hout_nodemV) (s : MachineState) (hpc : s.pc = base + 4#64)
    (hgp : s.getReg .x3 = 0x1000#64) (h5 : s.getReg .x5 = 8#64)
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
  obtain ⟨t, st, p, v0, v1, v2, hr, hm⟩ := houtCore_spec hcode s hpc hgp 8 h5 ans hm0 hm8 hm16
  obtain ⟨hp0, hp1, hp2⟩ := merkleNodeOf_parts ans
  have h8 : (BitVec.ofNat 64 8).toNat % 64 = 8 := rfl
  have h56 : (0#64 - BitVec.ofNat 64 8).toNat % 64 = 56 := rfl
  have hhi0 : (rv64_remu (ans.extractLsb' 128 64) 135#64) >>> 8 = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, rv64_remu_toNat _ _ (by decide)]
    have hlt : (ans.extractLsb' 128 64).toNat % (135#64 : Word).toNat < 256 :=
      lt_trans (Nat.mod_lt _ (by decide)) (by decide)
    simpa using Nat.div_eq_of_lt hlt
  refine ⟨t, st, p, v0.trans hp0.symm, ?_, ?_, hr, hm⟩
  · rw [v1, h8, h56]; exact hp1.symm
  · rw [v2, h8, hhi0, hp2]

private def hRemBlk : List (BitVec 32) := (CODE_hout_nodemV.drop 5).take 7
shrincs_block hRemSym := symRun {} hRemBlk 0x1000#64 16
private theorem hRemIndep : allPcIndep hRemBlk = true := rfl
private theorem hRemPres : regFilePreserved [.x6, .x7, .x11, .x12] hRemSym.res.st.regs = true := rfl
private theorem hRemMemNil : hRemSym.res.st.mem = [] := rfl

theorem houtNodeRem_specV {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_hout_nodemV) (s : MachineState)
    (hpc : s.pc = base + 20#64) (h5 : s.getReg .x5 = 7#64) (h7 : s.getReg .x7 = 135#64) :
    ∃ t : MachineState,
      Steps image s 8 11 t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10 = s.getReg .x10 ∧
      t.getReg .x11 = (((s.getReg .x11) <<< 7) >>> 7) ||| ((rv64_remu (s.getReg .x6) 135#64) <<< 57) ∧
      t.getReg .x12 = (rv64_remu (s.getReg .x6) 135#64) >>> 7 ∧
      RegsPreserved [.x6, .x7, .x11, .x12] s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have hsub : CodeAt image (base + 20#64) hRemBlk := by
    simpa [hRemBlk] using CodeAt.sub hcode 5 7 (by decide)
  have hst := symRun_reloc hRemSym hRemIndep hsub s hpc (by simp [Result.obligs, hRemSym.res, Oblig.all])
  set u := hRemSym.res.st.toState s (hRemSym.res.pc.eval s + ((base + 20#64) - 0x1000#64)) with hu
  have hupc : u.pc = base + BitVec.ofNat 64 (4 * 12) := by
    simp only [hu, SymState.toState_pc, hRemSym.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
  have hret := Steps.of_ret hcode 12 rfl u hupc
  have hregs : RegsPreserved [.x6, .x7, .x11, .x12] s u := SymState.regsPreserved hRemPres s _
  have hst7 : hRemSym.res.steps = 7 := rfl
  have hcy10 : hRemSym.res.cycles = 10 := rfl
  refine ⟨_, Steps.of_eq (hst.trans hret) (by rw [hst7]) (by rw [hcy10]), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change u.getReg .x1 &&& ~~~1#64 = _; rw [hregs .x1 (by decide)]
  · rw [MachineState.getReg_setPC]; exact hregs .x10 (by decide)
  · simp only [MachineState.getReg_setPC, hu, SymState.toState_getReg, hRemSym.res, RegFile.get, E.eval, BinOp.eval, h5, h7]
    rfl
  · simp only [MachineState.getReg_setPC, hu, SymState.toState_getReg, hRemSym.res, RegFile.get, E.eval, BinOp.eval, h5, h7]
    rfl
  · intro r hr; rw [MachineState.getReg_setPC]; exact hregs r hr
  · intro a; rw [MachineState.getMem_setPC]; exact SymState.memEq_of_nil hRemMemNil s _ a

private def hczInitBlk : List (BitVec 32) := CODE_hash64_copy_zero.take 2
private def hczLoopBlk : List (BitVec 32) := (CODE_hash64_copy_zero.drop 2).take 4
private def hczJmpBlk  : List (BitVec 32) := (CODE_hash64_copy_zero.drop 6).take 1
shrincs_block hczInitSym := symRun {} hczInitBlk 0x1000#64 6
shrincs_block hczLoopSym := symRun {} hczLoopBlk 0x1000#64 8
shrincs_block hczJmpSym  := symRun {} hczJmpBlk  0x1000#64 4

private theorem hczCopy_step {image : Image} {baseC : Word} (hcodeC : CodeAt image baseC CODE_hash64_copy_zero)
    (j : Nat) (hj : j < 4) (s : MachineState) (hpc : s.pc = baseC + 8#64)
    (h13 : s.getReg .x13 = BitVec.ofNat 64 (0x1000 + 8 * j)) (h14 : s.getReg .x14 = 0x1020#64) :
    ∃ t : MachineState,
      Steps image s 4 4 t ∧
      t.pc = baseC + (if j + 1 < 4 then 8#64 else 24#64) ∧
      t.getReg .x13 = BitVec.ofNat 64 (0x1000 + 8 * (j + 1)) ∧
      t.getReg .x14 = 0x1020#64 ∧
      RegsPreserved [.x13, .x16] s t ∧
      (∀ a, t.getMem a = if a = BitVec.ofNat 64 (0x1010 + 8 * j) then s.getMem (BitVec.ofNat 64 (0x1040 + 8 * j)) else s.getMem a) := by
  have hsub : CodeAt image (baseC + 8#64) hczLoopBlk := by
    simpa [hczLoopBlk] using CodeAt.sub hcodeC 2 4 (by decide)
  have hst := symRun_reloc hczLoopSym (by rfl) hsub s hpc (by
    simp only [Result.obligs, hczLoopSym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h13]
    interval_cases j <;> decide)
  set u := hczLoopSym.res.st.toState s (hczLoopSym.res.pc.eval s + ((baseC + 8#64) - 0x1000#64)) with hu
  refine ⟨u, Steps.of_eq hst rfl rfl, ?_, ?_, ?_, SymState.regsPreserved (by rfl) s _, ?_⟩
  · simp only [hu, SymState.toState_pc, hczLoopSym.res, E.eval, BinOp.eval, CmpOp.eval, h13, h14]
    interval_cases j <;> exact bv_reloc_off baseC _ _ _ rfl
  · simp only [hu, SymState.toState_getReg, hczLoopSym.res, RegFile.get, E.eval, BinOp.eval, h13]
    interval_cases j <;> rfl
  · simp only [hu, SymState.toState_getReg, hczLoopSym.res, RegFile.get, E.eval, h14]
  · intro a
    simp only [hu, SymState.toState_getMem, hczLoopSym.res, memEval, Addr.eval, E.eval, h13]
    interval_cases j <;> rfl

theorem hash64CopyZero_specV {image : Image} {baseM : Word}
    (hcodeM : CodeAt image baseM CODE_hash_merge_mV)
    (hcodeC : CodeAt image (baseM + 72#64) CODE_hash64_copy_zero)
    (s : MachineState) (hpc : s.pc = baseM + 72#64) (hgp : s.getReg .x3 = 0x1000#64)
    (w : Nat → Word)
    (hw0 : s.getMem 0x1000#64 = w 0) (hw1 : s.getMem 0x1008#64 = w 1)
    (ho : ∀ j < 4, s.getMem (ADDR_HOUT + BitVec.ofNat 64 (8 * j)) = w (2 + j))
    (hw6z : w 6 = 0#64) (hw7z : w 7 = 0#64) :
    SimRun image s (hQuery (mkQuery 1 le_rfl w)) 27
      (fun t ans c =>
        t.pc = s.getReg .x1 &&& ~~~1#64 ∧
        t.getReg .x5 = 0#64 ∧ t.getReg .x10 = ADDR_HBUF ∧ t.getReg .x11 = 64#64 ∧ t.getReg .x12 = ADDR_HOUT ∧
        t.getMem ADDR_HOUT = ans.extractLsb' 0 64 ∧
        t.getMem (ADDR_HOUT + 8#64) = ans.extractLsb' 64 64 ∧
        t.getMem (ADDR_HOUT + 16#64) = ans.extractLsb' 128 64 ∧
        t.getMem (ADDR_HOUT + 24#64) = ans.extractLsb' 192 64 ∧
        t.getMem 0x1008#64 = w 1 ∧
        RegsPreserved [.x5, .x10, .x11, .x12, .x13, .x14, .x16] s t ∧
        MemEqOutside hashBufRange s t ∧
        c = ⟨27, 26 + ORACLE_QUERY_RISCV_CYCLES, 1, 1⟩) := by
  set baseC := baseM + 72#64
  have hsubI : CodeAt image baseC hczInitBlk := by simpa [hczInitBlk] using CodeAt.sub hcodeC 0 2 (by decide)
  have stI := symRun_reloc hczInitSym (by rfl) hsubI s hpc (by simp [Result.obligs, hczInitSym.res, Oblig.all])
  set u0 := hczInitSym.res.st.toState s (hczInitSym.res.pc.eval s + (baseC - 0x1000#64)) with hu0
  have p0 : u0.pc = baseC + 8#64 := by simp only [hu0, SymState.toState_pc, hczInitSym.res, E.eval]; exact bv_reloc_eq baseC _ _ rfl
  have r0 : RegsPreserved [.x13, .x14] s u0 := SymState.regsPreserved (by rfl) s _
  have m0 : ∀ a, u0.getMem a = s.getMem a := SymState.memEq_of_nil (by rfl) s _
  have u0_13 : u0.getReg .x13 = 0x1000#64 := by simp [hu0, hczInitSym.res, RegFile.get, E.eval, hgp]
  have u0_14 : u0.getReg .x14 = 0x1020#64 := by simp [hu0, hczInitSym.res, RegFile.get, E.eval, BinOp.eval, hgp]
  obtain ⟨u1, st1, p1, u1_13, u1_14, r1, m1⟩ := hczCopy_step hcodeC 0 (by decide) u0 p0 u0_13 u0_14
  obtain ⟨u2, st2, p2, u2_13, u2_14, r2, m2⟩ := hczCopy_step hcodeC 1 (by decide) u1 p1 u1_13 u1_14
  obtain ⟨u3, st3, p3, u3_13, u3_14, r3, m3⟩ := hczCopy_step hcodeC 2 (by decide) u2 p2 u2_13 u2_14
  obtain ⟨u4, st4, p4, -, -, r4, m4⟩ := hczCopy_step hcodeC 3 (by decide) u3 p3 u3_13 u3_14
  have hsubJ : CodeAt image (baseC + 24#64) hczJmpBlk := by simpa [hczJmpBlk] using CodeAt.sub hcodeC 6 1 (by decide)
  have stJ := symRun_reloc hczJmpSym (by rfl) hsubJ u4 p4 (by simp [Result.obligs, hczJmpSym.res, Oblig.all])
  set u5 := hczJmpSym.res.st.toState u4 (hczJmpSym.res.pc.eval u4 + ((baseC + 24#64) - 0x1000#64)) with hu5
  have h96 : baseC + 24#64 = baseM + 96#64 := by simp [baseC, BitVec.add_assoc]
  have p5 : u5.pc = baseM + BitVec.ofNat 64 (4 * 10) := by
    simp only [hu5, SymState.toState_pc, hczJmpSym.res, E.eval, h96]; exact bv_reloc_off baseM _ _ _ rfl
  have r5 : RegsPreserved [] u4 u5 := SymState.regsPreserved (by rfl) u4 _
  have m5 : ∀ a, u5.getMem a = u4.getMem a := SymState.memEq_of_nil (by rfl) u4 _
  have rAll : RegsPreserved [.x13, .x14, .x16] s u5 := fun r hr => by
    have h1 : r ∉ ([Reg.x13, .x16] : List Reg) := fun h => hr (by simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢; rcases h with rfl | rfl <;> simp)
    have h0 : r ∉ ([Reg.x13, .x14] : List Reg) := fun h => hr (by simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢; rcases h with rfl | rfl <;> simp)
    rw [r5 r (by simp), r4 r h1, r3 r h1, r2 r h1, r1 r h1, r0 r h0]
  have mU5 : ∀ a, u5.getMem a =
      if a = 0x1028#64 then s.getMem 0x1058#64
      else if a = 0x1020#64 then s.getMem 0x1050#64
      else if a = 0x1018#64 then s.getMem 0x1048#64
      else if a = 0x1010#64 then s.getMem 0x1040#64
      else s.getMem a := fun a => by
    rw [m5, m4]
    by_cases h3 : a = 0x1028#64
    · subst h3; simp only [show BitVec.ofNat 64 (0x1010 + 8 * 3) = 0x1028#64 from rfl, ↓reduceIte, m3, m2, m1, m0]; rfl
    · rw [if_neg h3, if_neg (by simpa [show BitVec.ofNat 64 (0x1010 + 8 * 3) = 0x1028#64 from rfl] using h3), m3]
      by_cases h2 : a = 0x1020#64
      · subst h2; simp only [show BitVec.ofNat 64 (0x1010 + 8 * 2) = 0x1020#64 from rfl, ↓reduceIte, m2, m1, m0]; rfl
      · rw [if_neg h2, if_neg (by simpa [show BitVec.ofNat 64 (0x1010 + 8 * 2) = 0x1020#64 from rfl] using h2), m2]
        by_cases h1 : a = 0x1018#64
        · subst h1; simp only [show BitVec.ofNat 64 (0x1010 + 8 * 1) = 0x1018#64 from rfl, ↓reduceIte, m1, m0]; rfl
        · rw [if_neg h1, if_neg (by simpa [show BitVec.ofNat 64 (0x1010 + 8 * 1) = 0x1018#64 from rfl] using h1), m1]
          by_cases h0 : a = 0x1010#64
          · subst h0; simp only [show BitVec.ofNat 64 (0x1010 + 8 * 0) = 0x1010#64 from rfl, ↓reduceIte, m0]
          · rw [if_neg h0, if_neg (by simpa [show BitVec.ofNat 64 (0x1010 + 8 * 0) = 0x1010#64 from rfl] using h0), m0]
  have hsubZ : CodeAt image (baseM + BitVec.ofNat 64 (4 * 10)) h64ZBlkV := by
    simpa [h64ZBlkV] using CodeAt.sub hcodeM 10 2 (by decide)
  have u5gp : u5.getReg .x3 = 0x1000#64 := (rAll .x3 (by decide)).trans hgp
  have stZ := symRun_reloc h64ZSymV h64ZIndepV hsubZ u5 p5 (by
    simp only [Result.obligs, h64ZSymV.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, u5gp]; decide)
  set u6 := h64ZSymV.res.st.toState u5 (h64ZSymV.res.pc.eval u5 + ((baseM + BitVec.ofNat 64 (4 * 10)) - 0x1000#64)) with hu6
  have p6 : u6.pc = baseM + BitVec.ofNat 64 (4 * 12) := by
    simp only [hu6, SymState.toState_pc, h64ZSymV.res, E.eval]; exact bv_reloc_off baseM _ _ _ rfl
  have r6 : ∀ r, u6.getReg r = u5.getReg r := fun r => SymState.regsPreserved h64ZPresV u5 _ r (by simp)
  have hu6w : ∀ j < 8, u6.getMem (ADDR_HBUF + BitVec.ofNat 64 (8 * j)) = w j := by
    intro j hj
    interval_cases j
    · rw [← hw0]; simp only [hu6, SymState.toState_getMem, h64ZSymV.res, memEval, Addr.eval, E.eval, u5gp, ADDR_HBUF, mU5]; rfl
    · rw [← hw1]; simp only [hu6, SymState.toState_getMem, h64ZSymV.res, memEval, Addr.eval, E.eval, u5gp, ADDR_HBUF, mU5]; rfl
    · rw [← ho 0 (by decide)]; simp only [hu6, SymState.toState_getMem, h64ZSymV.res, memEval, Addr.eval, E.eval, u5gp, ADDR_HBUF, ADDR_HOUT, mU5]; rfl
    · rw [← ho 1 (by decide)]; simp only [hu6, SymState.toState_getMem, h64ZSymV.res, memEval, Addr.eval, E.eval, u5gp, ADDR_HBUF, ADDR_HOUT, mU5]; rfl
    · rw [← ho 2 (by decide)]; simp only [hu6, SymState.toState_getMem, h64ZSymV.res, memEval, Addr.eval, E.eval, u5gp, ADDR_HBUF, ADDR_HOUT, mU5]; rfl
    · rw [← ho 3 (by decide)]; simp only [hu6, SymState.toState_getMem, h64ZSymV.res, memEval, Addr.eval, E.eval, u5gp, ADDR_HBUF, ADDR_HOUT, mU5]; rfl
    · rw [hw6z]; simp only [hu6, SymState.toState_getMem, h64ZSymV.res, memEval, Addr.eval, E.eval, u5gp, ADDR_HBUF]; rfl
    · rw [hw7z]; simp only [hu6, SymState.toState_getMem, h64ZSymV.res, memEval, Addr.eval, E.eval, u5gp, ADDR_HBUF]; rfl
  have hmU6 : MemEqOutside hashBufRange s u6 := by
    intro a ha
    have h0 := ha (0x1000, 0x1060) (by simp [hashBufRange])
    have hn : ∀ v : Nat, 0x1010 ≤ v → v ≤ 0x1038 → a ≠ BitVec.ofNat 64 v := fun v h1 h2 heq => by
      have := congrArg BitVec.toNat heq; rw [bv_ofNat_toNat_of_lt (by omega)] at this; omega
    simp only [hu6, SymState.toState_getMem, h64ZSymV.res, memEval, Addr.eval, E.eval, u5gp, BitVec.reduceAdd, mU5]
    rw [if_neg (hn 0x1038 (by omega) (by omega)), if_neg (hn 0x1030 (by omega) (by omega)),
        if_neg (hn 0x1028 (by omega) (by omega)), if_neg (hn 0x1020 (by omega) (by omega)),
        if_neg (hn 0x1018 (by omega) (by omega)), if_neg (hn 0x1010 (by omega) (by omega))]
  have hh := hash64Go_specV hcodeM u6 p6 ((r6 .x3).trans u5gp) w hu6w
  have hpre := (((((stI.trans st1).trans st2).trans st3).trans st4).trans stJ).trans stZ
  refine (SimRun.steps_then hpre hh).conseq (by simp [hczInitSym.res, hczJmpSym.res, h64ZSymV.res]) ?_
  rintro t ans c ⟨c1, ⟨tpc, t5, t10, t11, t12, h0, h8, h16, h24, hreg, hmem, rfl⟩, _, rfl⟩ _
  refine ⟨by rw [tpc, r6 .x1, rAll .x1 (by decide)], t5, t10, t11, t12, h0, h8, h16, h24,
    (hmem _ (by decide)).trans (hu6w 1 (by decide)), ?_, ?_, ?_⟩
  · intro r hr
    exact (hreg r (fun h => hr (by simp [hash64GoClob] at h ⊢; tauto))).trans ((r6 r).trans (rAll r (fun h => hr (by simp at h ⊢; tauto))))
  · intro a ha
    have h0 := ha (0x1000, 0x1060) (by simp [hashBufRange])
    exact (hmem a fun rng hrng => by simp at hrng; subst hrng; omega).trans (hmU6 a ha)
  · simp only [ExecCost.add, hczInitSym.res, hczJmpSym.res, h64ZSymV.res]; congr 1 <;> omega

private theorem mulhu_toNatV (a b : Word) :
    (rv64_mulhu a b).toNat = (a.toNat * b.toNat) / 2 ^ 64 := by
  unfold rv64_mulhu
  rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_mul,
    BitVec.toNat_setWidth, BitVec.toNat_setWidth, Nat.shiftRight_eq_div_pow]
  have ha128 : a.toNat < 2 ^ 128 := lt_trans a.isLt (Nat.pow_lt_pow_right (by decide) (by decide))
  have hb128 : b.toNat < 2 ^ 128 := lt_trans b.isLt (Nat.pow_lt_pow_right (by decide) (by decide))
  rw [Nat.mod_eq_of_lt ha128, Nat.mod_eq_of_lt hb128]
  have h1 : a.toNat * b.toNat < 2 ^ 128 := by
    have ha := a.isLt; have hb := b.isLt
    have h128 : (2 : Nat) ^ 128 = 2 ^ 64 * 2 ^ 64 := by rw [← pow_add]
    rw [h128]; exact Nat.mul_lt_mul_of_lt_of_lt ha hb
  rw [Nat.mod_eq_of_lt h1]
  have h2 : a.toNat * b.toNat / 2 ^ 64 < 2 ^ 64 := by
    rw [Nat.div_lt_iff_lt_mul (by decide)]; exact h1
  exact Nat.mod_eq_of_lt h2

private def ma128Blk : List (BitVec 32) := CODE_vf_muladd128.take 7
shrincs_block ma128Sym := symRun {} ma128Blk 0x1000#64 16
private theorem ma128Indep : allPcIndep ma128Blk = true := rfl
private theorem ma128Pres : regFilePreserved [.x5, .x15, .x16] ma128Sym.res.st.regs = true := rfl
private theorem ma128MemNil : ma128Sym.res.st.mem = [] := rfl

theorem vfMuladd128_specV {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_vf_muladd128) (s : MachineState) (hpc : s.pc = base)
    (v m a : Nat) (hv : v < 2 ^ 128) (hm : m < 2 ^ 64) (ha : a < 2 ^ 64)
    (h15 : s.getReg .x15 = BitVec.ofNat 64 v)
    (h16 : s.getReg .x16 = BitVec.ofNat 64 (v / 2 ^ 64))
    (h17 : s.getReg .x17 = BitVec.ofNat 64 m)
    (h10 : s.getReg .x10 = BitVec.ofNat 64 a) :
    ∃ t : MachineState,
      Steps image s 8 17 t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x15 = BitVec.ofNat 64 (v * m + a) ∧
      t.getReg .x16 = BitVec.ofNat 64 ((v * m + a) / 2 ^ 64) ∧
      RegsPreserved [.x5, .x15, .x16] s t ∧
      (∀ addr, t.getMem addr = s.getMem addr) := by
  have hsub : CodeAt image base ma128Blk := by simpa [ma128Blk] using CodeAt.sub hcode 0 7 (by decide)
  have hst := symRun_reloc ma128Sym ma128Indep hsub s hpc (by simp [Result.obligs, ma128Sym.res, Oblig.all])
  set u := ma128Sym.res.st.toState s (ma128Sym.res.pc.eval s + (base - 0x1000#64)) with hu
  have hupc : u.pc = base + BitVec.ofNat 64 (4 * 7) := by
    simp only [hu, SymState.toState_pc, ma128Sym.res, E.eval]; exact bv_reloc_eq base _ _ rfl
  have hret := Steps.of_ret hcode 7 rfl u hupc
  have hregs : RegsPreserved [.x5, .x15, .x16] s u := SymState.regsPreserved ma128Pres s _
  have hlo : v % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (by decide)
  have hhi : v / 2 ^ 64 < 2 ^ 64 := by omega
  have hmul : v * m = (v % 2 ^ 64) * m + (v / 2 ^ 64) * m * 2 ^ 64 := by
    have := Nat.mod_add_div v (2 ^ 64); nlinarith
  have h15e : BitVec.ofNat 64 v * BitVec.ofNat 64 m + BitVec.ofNat 64 a = BitVec.ofNat 64 (v * m + a) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
    rw [← Nat.mul_mod, ← Nat.add_mod]
  have h16e : BitVec.ofNat 64 (v / 2 ^ 64) * BitVec.ofNat 64 m +
      rv64_mulhu (BitVec.ofNat 64 v) (BitVec.ofNat 64 m) +
      (if (BitVec.ofNat 64 v * BitVec.ofNat 64 m + BitVec.ofNat 64 a).ult (BitVec.ofNat 64 a) then 1#64 else 0#64) =
      BitVec.ofNat 64 ((v * m + a) / 2 ^ 64) := by
    have hmu : (rv64_mulhu (BitVec.ofNat 64 v) (BitVec.ofNat 64 m)).toNat = ((v % 2 ^ 64) * m) / 2 ^ 64 := by
      rw [mulhu_toNatV, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm]
    have hcar : (if (BitVec.ofNat 64 v * BitVec.ofNat 64 m + BitVec.ofNat 64 a).ult (BitVec.ofNat 64 a) then (1#64 : Word) else 0#64).toNat =
        (((v % 2 ^ 64) * m) % 2 ^ 64 + a) / 2 ^ 64 := by
      have hm1 : (BitVec.ofNat 64 v * BitVec.ofNat 64 m).toNat = ((v % 2 ^ 64) * m) % 2 ^ 64 := by
        rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm]
      have hm2 : (BitVec.ofNat 64 v * BitVec.ofNat 64 m + BitVec.ofNat 64 a).toNat = (((v % 2 ^ 64) * m) % 2 ^ 64 + a) % 2 ^ 64 := by
        rw [BitVec.toNat_add, hm1, bv_ofNat_toNat_of_lt ha]
      rw [BitVec.ult, hm2, bv_ofNat_toNat_of_lt ha]
      by_cases hc : ((v % 2 ^ 64) * m) % 2 ^ 64 + a < 2 ^ 64
      · rw [Nat.mod_eq_of_lt hc, decide_eq_false (by omega), if_neg (by decide), Nat.div_eq_of_lt hc]; rfl
      · have hlt : (((v % 2 ^ 64) * m) % 2 ^ 64 + a) % 2 ^ 64 < a := by omega
        rw [decide_eq_true hlt, if_pos rfl]
        have hlt2 : (((v % 2 ^ 64) * m) % 2 ^ 64 + a) < 2 * 2 ^ 64 := by omega
        have hdiv : (((v % 2 ^ 64) * m) % 2 ^ 64 + a) / 2 ^ 64 = 1 := by omega
        rw [hdiv]; rfl
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_mul, hmu, hcar,
        bv_ofNat_toNat_of_lt hhi, bv_ofNat_toNat_of_lt hm, BitVec.toNat_ofNat]
    have hdiv : (v * m + a) / 2 ^ 64 =
        (v / 2 ^ 64) * m + ((v % 2 ^ 64) * m) / 2 ^ 64 + (((v % 2 ^ 64) * m) % 2 ^ 64 + a) / 2 ^ 64 := by
      have hdm := Nat.div_add_mod ((v % 2 ^ 64) * m) (2 ^ 64)
      have hsplit : v * m + a = (((v / 2 ^ 64) * m + ((v % 2 ^ 64) * m) / 2 ^ 64) * 2 ^ 64) + (((v % 2 ^ 64) * m) % 2 ^ 64 + a) := by
        nlinarith
      rw [hsplit, Nat.add_comm _ (((v % 2 ^ 64) * m) % 2 ^ 64 + a), Nat.add_mul_div_right _ _ (by decide), Nat.add_comm]
    rw [hdiv]
    simp only [Nat.add_mod, Nat.mod_mod]
  have hst7 : ma128Sym.res.steps = 7 := rfl
  have hcy16 : ma128Sym.res.cycles = 16 := rfl
  refine ⟨_, Steps.of_eq (hst.trans hret) (by rw [hst7]) (by rw [hcy16]), ?_, ?_, ?_, ?_, ?_⟩
  · change u.getReg .x1 &&& ~~~1#64 = _; rw [hregs .x1 (by decide)]
  · simp only [MachineState.getReg_setPC, hu, SymState.toState_getReg, ma128Sym.res, RegFile.get, E.eval, BinOp.eval, h15, h17, h10]
    exact h15e
  · simp only [MachineState.getReg_setPC, hu, SymState.toState_getReg, ma128Sym.res, RegFile.get, E.eval, BinOp.eval, h15, h16, h17, h10]
    exact h16e
  · intro r hr; rw [MachineState.getReg_setPC]; exact hregs r hr
  · intro addr; rw [MachineState.getMem_setPC]; exact SymState.memEq_of_nil ma128MemNil s _ addr

end VerifyV

abbrev houtCore_chain_specV := @VerifyV.houtCore_chain_spec
abbrev houtCore_merkle_specV := @VerifyV.houtCore_merkle_spec
abbrev houtNodeRem_specV := @VerifyV.houtNodeRem_specV
abbrev houtNodeChain_specV := @VerifyV.houtNodeChain_spec
abbrev houtNodeM_specV := @VerifyV.houtNodeM_spec
abbrev houtNodeM_specV6 := @VerifyV.houtNodeM_spec6
abbrev hashMergeN_specV := @VerifyV.hashMergeN_specV
abbrev hashMergeN_specV_full := @VerifyV.hashMergeN_specV_full
abbrev hash64Go_specV := @VerifyV.hash64Go_specV
abbrev hash64ZeroGo_specV := @VerifyV.hash64ZeroGo_specV
abbrev hash64GoX10_specV := @VerifyV.hash64GoX10_specV
abbrev hash64CopyZero_specV := @VerifyV.hash64CopyZero_specV
abbrev vfMuladd128_specV := @VerifyV.vfMuladd128_specV
abbrev runChain_specV := @VerifyV.runChain_spec
abbrev divmod128Clob := VerifyV.divmod128Clob
abbrev divmod128_64_specI := @VerifyV.divmod128_64_specI

end ShrincsGolfCandidate.S2769.Machine
