import ShrincsGolfCandidate.M167_2832.Machine.Base

/-!
# `M167_2832` Core Leaf Hash & Chain Subroutine Specifications (`LeafHashSpecs.lean`)

Proved once via `CodeAt` and reused across `keygenImage`, `verifyImage`, and `signImage`:
1. `houtNodeC1_spec` — `hout_node_c1` (12 insns, 15 cyc): `chainNodeOf` (`132`) & `step1NodeOf` (`134`).
2. `houtNodeM_spec` — `hout_nodem` (13 insns, 16 cyc): `merkleNodeOf`.
3. `hashMergeM_spec` — `hash_merge_m` (20 insns, 19 + 128 cyc): `wireCircuit 1 ... [left, right]`.
4. `runChain_spec` — `run_chain` (45 insns): unified lockstep spec for `htChainM` and `bgsGuardChainM`.
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.LeafHashSpecs

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.Wire
open ShrincsGolfCandidate.M167_2832.Scheme
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.M167_2832.Machine.Images
open ShrincsGolfCandidate.M167_2832.Machine.AutoLayout
open ShrincsGolfCandidate.M167_2832.Machine.Base

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

/-! ### `packHdr0` & `hiMaskOf` bit-packing lemmas -/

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

/-! ### 1. `hout_node_c1` (12 insns: 11 body + 1 `ret`) -/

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

/-! ### 2. `hout_nodem_body` (12 insns at `hout_nodem + 4`: 11 body + 1 `ret`) -/

private def hmdBlk : List (BitVec 32) := CODE_hout_nodem_body.take 11
shrincs_block hmdSym := symRun {} hmdBlk 0x1000#64 20
private theorem hmdIndep : allPcIndep hmdBlk = true := rfl
private theorem hmdPres : regFilePreserved houtNodeC1Clob hmdSym.res.st.regs = true := rfl
private theorem hmdMemNil : hmdSym.res.st.mem = [] := rfl

/-- `hout_nodem` from its second word (`CODE_hout_nodem_body`), with `mHi e` in `t2` (`x7`). -/
theorem houtMod_spec {image : Image} {baseBody : Word}
    (hcode : CodeAt image baseBody CODE_hout_nodem_body) (s : MachineState) (hpc : s.pc = baseBody)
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
  have hsub : CodeAt image baseBody hmdBlk := by
    simpa [hmdBlk] using CodeAt.sub hcode 0 11 (by decide)
  have hobl : hmdSym.res.obligs s := by simp [Result.obligs, hmdSym.res, Oblig.all]
  have hst := symRun_reloc hmdSym hmdIndep hsub s hpc hobl
  set u := hmdSym.res.st.toState s (hmdSym.res.pc.eval s + (baseBody - 0x1000#64)) with hu
  have hupc : u.pc = baseBody + BitVec.ofNat 64 (4 * 11) := by
    simp only [hu, SymState.toState_pc, hmdSym.res, E.eval]; exact bv_reloc_eq baseBody _ _ rfl
  have hret := Steps.of_ret hcode 11 rfl u hupc
  have hregs : RegsPreserved houtNodeC1Clob s u := SymState.regsPreserved hmdPres s _
  obtain ⟨hp0, hp1, hp2⟩ := merkleNodeOf_parts e ans
  refine ⟨_, Steps.of_eq (hst.trans hret) rfl rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change u.getReg .x1 &&& ~~~1#64 = _; rw [hregs .x1 (by decide)]
  · simp [hu, hmdSym.res, RegFile.get, E.eval, ADDR_HOUT, hm0, hp0]
  · simp only [MachineState.getReg_setPC, hu, SymState.toState_getReg, hmdSym.res, RegFile.get,
      E.eval, BinOp.eval]
    change (((s.getMem (ADDR_HOUT + 8#64) <<< 16) >>> 16) |||
      ((rv64_remu (s.getMem (ADDR_HOUT + 16#64)) (s.getReg .x7)) <<< 48)) = _
    rw [hm8, hm16, h7]; exact hp1.symm
  · simp [hu, hmdSym.res, RegFile.get, E.eval, hp2]
  · intro r hr; rw [MachineState.getReg_setPC]; exact hregs r hr
  · intro a; rw [MachineState.getMem_setPC]; exact SymState.memEq_of_nil hmdMemNil s _ a

/-! ### 3. `hash_merge_m` (20 insns: 18 setup + 1 `ecall` + 1 `ret`) -/

private def hmmBlk : List (BitVec 32) := CODE_hash_merge_m.take 18
shrincs_block hmmSym := symRun {} hmmBlk 0x1000#64 24
private theorem hmmIndep : allPcIndep hmmBlk = true := rfl
def hashMergeMClob : List Reg := [.x5, .x6, .x7, .x10, .x11, .x12]
private theorem hmmPres : regFilePreserved hashMergeMClob hmmSym.res.st.regs = true := rfl
def hashBufRange : List (Nat × Nat) := [(0x1000, 0x1060)]

/-- `hash_merge_m`, also giving the registers and the header words that the second call (`repNodeM_spec`) starts from. -/
theorem hashMergeM_spec_buf {image : Image} {base : Word}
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
      have hpc2 : (writeHash u ans).pc = base + BitVec.ofNat 64 (4 * 19) := by
        rw [writeHash_pc, hupc, BitVec.add_assoc]; rfl
      exact Steps.of_ret hcode 19 rfl (writeHash u ans) hpc2)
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

/-! ### 4. `run_chain` (45 insns): unified `htChainM` & `bgsGuardChainM` runner -/

/-- Generic chain runner matching both `Scheme.htChainM` and `Scheme.bgsGuardChainM`. -/
def chainIdeal (kind layer idx1 idx2 word1 : Nat) (useStep1 : Bool) :
    Nat → Nat → Node → OracleComp HashSpec Node
  | _, 0, nd => pure nd
  | start, steps + 1, nd => do
      let ans ← hQuery (wireCircuit 1 le_rfl kind layer word1 idx1 idx2 start [nd])
      let nd' := if useStep1 = true ∧ start = 0 then step1NodeOf ans else chainNodeOf ans
      chainIdeal kind layer idx1 idx2 word1 useStep1 (start + 1) steps nd'

theorem chainIdeal_eq_htChainM (layer tree leaf ch : Nat) :
    ∀ steps start nd,
      chainIdeal KIND_F_HT layer leaf ch tree true start steps nd =
        htChainM layer tree leaf ch start steps nd := by
  intro steps
  induction steps with
  | zero => intro start nd; rfl
  | succ k ih =>
    intro start nd
    simp only [chainIdeal, htChainM, wireF, chainRed]
    congr 1; funext ans
    by_cases h0 : start = 0 <;> simp [h0, ih]

theorem chainIdeal_eq_bgsGuardChainM (pos ri owner depth nodeIdx : Nat) :
    ∀ steps start nd,
      chainIdeal KIND_BGS_GUARD ri nodeIdx depth (bgsWord1 pos 0 owner)
          (decide (ri = 11 ∧ depth = 2)) start steps nd =
        bgsGuardChainM pos ri owner depth nodeIdx start steps nd := by
  intro steps
  induction steps with
  | zero => intro start nd; rfl
  | succ k ih =>
    intro start nd
    simp only [chainIdeal, bgsGuardChainM, wireBgsGuard, bgsGuardRed]
    congr 1; funext ans
    rw [ih]; congr 1
    by_cases h1 : ri = 11 ∧ depth = 2 <;> by_cases h0 : start = 0 <;> simp [h1, h0]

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

private theorem runChain_loop {image : Image} {base : Word}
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
      simpa [rcBlkPre] using CodeAt.sub hcode 22 5 (by decide)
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
    have hhash := SimRun.of_hash hf_ec hu1_5 hv hq
    have hsubPost : CodeAt image (base + BitVec.ofNat 64 (4 * 28)) rcBlkPost := by
      simpa [rcBlkPost] using CodeAt.sub hcode 28 13 (by decide)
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
      simpa [rcBlkPre] using CodeAt.sub hcode 22 5 (by decide)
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
    have hhash := SimRun.of_hash hf_ec hu1_5 hv hq
    have hsubPost : CodeAt image (base + BitVec.ofNat 64 (4 * 28)) rcBlkPost := by
      simpa [rcBlkPost] using CodeAt.sub hcode 28 13 (by decide)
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
  cases steps with
  | zero =>
    have hu0pc : u0.pc = base + BitVec.ofNat 64 (4 * 44) := by
      simp only [hu0, SymState.toState_pc, rcSym0.res, E.eval, CmpOp.eval, ha6, ↓reduceIte]
      exact bv_reloc_eq base _ _ rfl
    have hret := Steps.of_ret hcode 44 rfl u0 hu0pc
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
      simpa [rcBlkSetup] using CodeAt.sub hcode 1 15 (by decide)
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
    -- Advance from u1 to pc = base + 4*18 (rc_init_w0), resolving the 2-way first-step radix check!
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
          simp only [hu1, SymState.toState_pc, rcSymSetup.res, E.eval, CmpOp.eval, hu0_regs, ha5, ↓reduceIte]
          exact bv_reloc_off base _ _ _ rfl
        have hsubChk7 : CodeAt image (base + BitVec.ofNat 64 (4 * 16)) rcBlkChk7 := by
          simpa [rcBlkChk7] using CodeAt.sub hcode 16 1 (by decide)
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
          have hu1apc : u1a.pc = base + BitVec.ofNat 64 (4 * 17) := by
            simp only [hu1a, SymState.toState_pc, rcSymChk7.res, E.eval, CmpOp.eval, hu1_17]
            exact bv_reloc_off base _ _ _ rfl
          have hsubSet241 : CodeAt image (base + BitVec.ofNat 64 (4 * 17)) rcBlkSet241 := by
            simpa [rcBlkSet241] using CodeAt.sub hcode 17 1 (by decide)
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
          simp only [hu1, SymState.toState_pc, rcSymSetup.res, E.eval, CmpOp.eval, hu0_regs, ha5,
            bne_iff_ne, if_pos hstNe]
          exact bv_reloc_off base _ _ _ rfl
        refine ⟨u1, 0, 0, by omega, by omega, Steps.refl u1, hu1pc, ?_, RegsPreserved.refl _ _, fun _ => rfl⟩
        simp [hu1, rcSymSetup.res, RegFile.get, E.eval, hstZero, HI_A]
    obtain ⟨u2, k18, cyc18, hk18, hcyc18, hst18, hu2pc, hu2_14, hu2_regs, hu2_mem⟩ := hreach18
    have hsubInitW0 : CodeAt image (base + BitVec.ofNat 64 (4 * 18)) rcBlkInitW0 := by
      simpa [rcBlkInitW0] using CodeAt.sub hcode 18 4 (by decide)
    have hstInitW0 := symRun_reloc rcSymInitW0 rcIndepInitW0 hsubInitW0 u2 hu2pc
      (by simp [Result.obligs, rcSymInitW0.res, Oblig.all])
    set u3 := rcSymInitW0.res.st.toState u2 _ with hu3
    have hu3pc : u3.pc = base + BitVec.ofNat 64 (4 * 22) := by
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
        exact hstFin.trans (Steps.of_ret hcode 44 rfl u hupc))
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

end ShrincsGolfCandidate.M167_2832.Machine.LeafHashSpecs

namespace ShrincsGolfCandidate.M167_2832.Machine.AutoLayout
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832 ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.M167_2832.Machine.Images ShrincsGolfCandidate.M167_2832.Machine.Base

private def e1FinLiBlk : List (BitVec 32) := CODE_e1_fin_li
shrincs_block e1FinLiSym := symRun {} e1FinLiBlk 0x1000#64 4
private theorem e1FinLiIndep : allPcIndep e1FinLiBlk = true := rfl
private theorem e1FinLiPres : regFilePreserved [.x7] e1FinLiSym.res.st.regs = true := rfl
private theorem e1FinLiMemNil : e1FinLiSym.res.st.mem = [] := rfl

private theorem jal_zero_step {image : Image} {s : MachineState} {off : BitVec 21}
    (hf : fetch image s = some (.base (.JAL .x0 off))) :
    Steps image s 1 1 (s.setPC (s.pc + signExtend21 off)) := by
  have hs : ordinaryStep s (.base (.JAL .x0 off)) = some (s.setPC (s.pc + signExtend21 off)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, MachineState.setReg]
  exact Steps.step hf hs (Steps.refl _)

private theorem e1Fin_of_inline {image : Image} {base hb : Word} {off : BitVec 21}
    (hli : CodeAt image base CODE_e1_fin_li)
    (hj : ∀ u : MachineState, u.pc = base + 8#64 → fetch image u = some (.base (.JAL .x0 off)))
    (htgt : base + 8#64 + signExtend21 off = hb) (s : MachineState) (hpc : s.pc = base) :
    ∃ t, Steps image s 3 3 t ∧
      t.pc = hb ∧ t.getReg .x7 = BitVec.ofNat 64 (mHi 1) ∧
      (∀ r : Reg, r ≠ .x7 → t.getReg r = s.getReg r) ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have hst1 := symRun_reloc e1FinLiSym e1FinLiIndep hli s hpc (by simp [Result.obligs, e1FinLiSym.res, Oblig.all])
  set u := e1FinLiSym.res.st.toState s (e1FinLiSym.res.pc.eval s + (base - 0x1000#64)) with hu
  have hupc : u.pc = base + 8#64 := by
    simp only [hu, SymState.toState_pc, e1FinLiSym.res, E.eval]; exact bv_reloc_eq base _ _ rfl
  have hst2 := jal_zero_step (hj u hupc)
  refine ⟨_, Steps.of_eq (hst1.trans hst2) rfl rfl, ?_, ?_, ?_, ?_⟩
  · change u.pc + signExtend21 off = hb; rw [hupc]; exact htgt
  · rw [MachineState.getReg_setPC]; simp only [hu, SymState.toState_getReg, e1FinLiSym.res, RegFile.get, E.eval]; decide
  · intro r hr; rw [MachineState.getReg_setPC]
    exact SymState.regsPreserved e1FinLiPres s _ r (by simp [hr])
  · intro a; rw [MachineState.getMem_setPC]; exact SymState.memEq_of_nil e1FinLiMemNil s _ a

private theorem e1Fin_of_tramp {image : Image} {base hb : Word} (fin : Word) {off1 off2 : BitVec 21}
    (hj1 : ∀ s : MachineState, s.pc = base → fetch image s = some (.base (.JAL .x0 off1)))
    (htgt1 : base + signExtend21 off1 = fin)
    (hli : CodeAt image fin CODE_e1_fin_li)
    (hj2 : ∀ u : MachineState, u.pc = fin + 8#64 → fetch image u = some (.base (.JAL .x0 off2)))
    (htgt2 : fin + 8#64 + signExtend21 off2 = hb) (s : MachineState) (hpc : s.pc = base) :
    ∃ st cyc t, st ≤ 4 ∧ cyc ≤ 4 ∧ Steps image s st cyc t ∧
      t.pc = hb ∧ t.getReg .x7 = BitVec.ofNat 64 (mHi 1) ∧
      (∀ r : Reg, r ≠ .x7 → t.getReg r = s.getReg r) ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have hst0 := jal_zero_step (hj1 s hpc)
  set s1 := s.setPC (s.pc + signExtend21 off1) with hs1
  have hs1pc : s1.pc = fin := by change s.pc + signExtend21 off1 = fin; rw [hpc]; exact htgt1
  obtain ⟨t, hst1, htpc, ht7, htr, htm⟩ := e1Fin_of_inline hli hj2 htgt2 s1 hs1pc
  refine ⟨4, 4, t, le_rfl, le_rfl, Steps.of_eq (hst0.trans hst1) rfl rfl, htpc, ht7, ?_, ?_⟩
  · intro r hr; rw [htr r hr, hs1, MachineState.getReg_setPC]
  · intro a; rw [htm a, hs1, MachineState.getMem_setPC]

theorem codeAt_KG_rep1 : Rep1At keygenImage KG_PC_rep_nodem_e1 :=
  ⟨by
      have h := CodeAt.sub codeAt_KG_rep_nodem_e1 0 19 (by decide)
      have he : (CODE_kg_rep_nodem_e1.drop 0).take 19 = CODE_rep_nodem_e1_body := by decide +kernel
      rw [he, show KG_PC_rep_nodem_e1 + BitVec.ofNat 64 (4 * 0) = KG_PC_rep_nodem_e1 from rfl] at h; exact h,
   0x1060#64, codeAt_KG_hout_nodem_body, fun s hs => by
    obtain ⟨t, hst, h1, h2, h3, h4⟩ := e1Fin_of_inline (hb := 0x1060#64)
      (off := RiscvZkvm.Interpreter.immJ 2443178095#32)
      (by
        have h := CodeAt.sub codeAt_KG_rep_nodem_e1 19 2 (by decide)
        have he : (CODE_kg_rep_nodem_e1.drop 19).take 2 = CODE_e1_fin_li := by decide +kernel
        rw [he] at h; exact h)
      (fun u hu => by
        rw [CodeAt.fetch_at codeAt_KG_rep_nodem_e1 21 2443178095#32 rfl u (by rw [hu]; decide)]; rfl)
      (by decide) s hs
    exact ⟨3, 3, t, by decide, by decide, hst, h1, h2, h3, h4⟩⟩

theorem codeAt_VF_rep1 : Rep1At verifyImage VF_PC_rep_nodem :=
  ⟨codeAt_VF_rep_body, 0x11a4#64, codeAt_VF_hout_nodem_body, fun s hs =>
    e1Fin_of_tramp (hb := 0x11a4#64) VF_PC_e1_fin
      (off1 := RiscvZkvm.Interpreter.immJ 1262485615#32)
      (off2 := RiscvZkvm.Interpreter.immJ 4052738159#32)
      (fun u hu => by
        rw [CodeAt.fetch_at codeAt_VF_rep_jmp 0 1262485615#32 rfl u (by rw [hu]; decide)]; rfl)
      (by decide)
      (by
        have h := CodeAt.sub codeAt_VF_e1_fin 0 2 (by decide)
        have he : (CODE_vf_e1_fin.drop 0).take 2 = CODE_e1_fin_li := by decide +kernel
        rw [he, show VF_PC_e1_fin + BitVec.ofNat 64 (4 * 0) = VF_PC_e1_fin from rfl] at h; exact h)
      (fun u hu => by
        rw [CodeAt.fetch_at codeAt_VF_e1_fin 2 4052738159#32 rfl u hu]; rfl)
      (by decide) s hs⟩

theorem codeAt_SG_rep1 : Rep1At signImage SG_PC_rep_nodem :=
  ⟨codeAt_SG_rep_body, 0x130c#64, codeAt_SG_hout_nodem_body, fun s hs =>
    e1Fin_of_tramp (hb := 0x130c#64) SG_PC_e1_fin
      (off1 := RiscvZkvm.Interpreter.immJ 1405091951#32)
      (off2 := RiscvZkvm.Interpreter.immJ 3311390831#32)
      (fun u hu => by
        rw [CodeAt.fetch_at codeAt_SG_rep_jmp 0 1405091951#32 rfl u (by rw [hu]; decide)]; rfl)
      (by decide)
      (by
        have h := CodeAt.sub codeAt_SG_e1_fin 0 2 (by decide)
        have he : (CODE_sg_e1_fin.drop 0).take 2 = CODE_e1_fin_li := by decide +kernel
        rw [he, show SG_PC_e1_fin + BitVec.ofNat 64 (4 * 0) = SG_PC_e1_fin from rfl] at h; exact h)
      (fun u hu => by
        rw [CodeAt.fetch_at codeAt_SG_e1_fin 2 3311390831#32 rfl u hu]; rfl)
      (by decide) s hs⟩

theorem codeAt_KG_rep2 : Rep2At keygenImage KG_PC_rep_nodem_e2 :=
  ⟨by
      have h := CodeAt.sub codeAt_KG_rep_nodem_e2 0 35 (by decide)
      have he : (CODE_kg_rep_nodem_e2.drop 0).take 35 = CODE_rep_nodem_e2_body := by decide +kernel
      rw [he, show KG_PC_rep_nodem_e2 + BitVec.ofNat 64 (4 * 0) = KG_PC_rep_nodem_e2 from rfl] at h; exact h,
   0x1060#64, codeAt_KG_hout_nodem_body, fun s hs => ⟨RiscvZkvm.Interpreter.immJ 2292183151#32,
    by rw [CodeAt.fetch_at codeAt_KG_rep_nodem_e2 35 2292183151#32 rfl s hs]; rfl,
    by rw [hs]; decide⟩⟩

theorem codeAt_VF_rep2 : Rep2At verifyImage VF_PC_rep_nodem_e2 :=
  ⟨by
      have h := CodeAt.sub codeAt_VF_rep_nodem_e2 0 35 (by decide)
      have he : (CODE_vf_rep_nodem_e2.drop 0).take 35 = CODE_rep_nodem_e2_body := by decide +kernel
      rw [he, show VF_PC_rep_nodem_e2 + BitVec.ofNat 64 (4 * 0) = VF_PC_rep_nodem_e2 from rfl] at h; exact h,
   0x11a4#64, codeAt_VF_hout_nodem_body, fun s hs => ⟨RiscvZkvm.Interpreter.immJ 3901743215#32,
    by rw [CodeAt.fetch_at codeAt_VF_rep_nodem_e2 35 3901743215#32 rfl s hs]; rfl,
    by rw [hs]; decide⟩⟩

theorem codeAt_SG_rep2 : Rep2At signImage SG_PC_rep_nodem_e2 :=
  ⟨by
      have h := CodeAt.sub codeAt_SG_rep_nodem_e2 0 35 (by decide)
      have he : (CODE_sg_rep_nodem_e2.drop 0).take 35 = CODE_rep_nodem_e2_body := by decide +kernel
      rw [he, show SG_PC_rep_nodem_e2 + BitVec.ofNat 64 (4 * 0) = SG_PC_rep_nodem_e2 from rfl] at h; exact h,
   0x130c#64, codeAt_SG_hout_nodem_body, fun s hs => ⟨RiscvZkvm.Interpreter.immJ 3160395887#32,
    by rw [CodeAt.fetch_at codeAt_SG_rep_nodem_e2 35 3160395887#32 rfl s hs]; rfl,
    by rw [hs]; decide⟩⟩

end ShrincsGolfCandidate.M167_2832.Machine.AutoLayout
