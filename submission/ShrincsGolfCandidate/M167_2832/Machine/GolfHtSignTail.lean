import ShrincsGolfCandidate.M167_2832.Machine.GolfHtSignGrind

/-!
# Compact HT Sign Tail Routines (`GolfHtSignTail.lean`)

Pure-`Steps` proofs for the compact tail routines of `CODE_golf_ht_sign` (`165` insns):
1. `ghs_split_chains_spec` (`112..129`): single-branch `sc_loop` calling `copy_node`.
2. `ghs_auth_l012_spec` (`130..145`): `auth_common` + `ca_loop` + `layer_loop` back-edge.
3. `ghs_auth_l3_spec` (`130..133`, `146..155`): `auth_common` + `l3_auth_loop` + `a0 = -1`.
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.GolfHtSignTail

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.WotsCode
open ShrincsGolfCandidate.M167_2832.Scheme
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.M167_2832.Machine.Images
open ShrincsGolfCandidate.M167_2832.Machine.AutoLayout
open ShrincsGolfCandidate.M167_2832.Machine.Base
open ShrincsGolfCandidate.M167_2832.Machine.Rodata
open ShrincsGolfCandidate.M167_2832.Machine.MemPreds
open ShrincsGolfCandidate.M167_2832.Machine.HtLeafChain
open ShrincsGolfCandidate.M167_2832.Machine.SgUnrankCwProof
open ShrincsGolfCandidate.M167_2832.Machine.SgBgsCommon
open ShrincsGolfCandidate.M167_2832.Machine.SgBgsSignR11
open ShrincsGolfCandidate.M167_2832.Machine.SgHtLeafSkipProof
open ShrincsGolfCandidate.M167_2832.Machine.SgHtSubtreeBase
open ShrincsGolfCandidate.M167_2832.Machine.SgHtSignGrind
open ShrincsGolfCandidate.M167_2832.Machine.GolfHtSignHelpers
open ShrincsGolfCandidate.M167_2832.Machine.GolfHtSignGrind

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

/-! ### Symbolic Basic Blocks (`112..155`) -/

private def ghsScInitBlk   : List (BitVec 32) := (CODE_golf_ht_sign.drop 112).take 8
private def ghsScChkBlk    : List (BitVec 32) := (CODE_golf_ht_sign.drop 120).take 3
private def ghsScEqBlk     : List (BitVec 32) := (CODE_golf_ht_sign.drop 123).take 4
private def ghsScNextBlk   : List (BitVec 32) := (CODE_golf_ht_sign.drop 128).take 2
private def ghsAuthComBlk  : List (BitVec 32) := (CODE_golf_ht_sign.drop 130).take 4
private def ghsCaInitBlk   : List (BitVec 32) := (CODE_golf_ht_sign.drop 134).take 2
private def ghsCaTopBlk    : List (BitVec 32) := (CODE_golf_ht_sign.drop 136).take 2
private def ghsCaLast1Blk  : List (BitVec 32) := (CODE_golf_ht_sign.drop 138).take 2
private def ghsCaLast2Blk  : List (BitVec 32) := (CODE_golf_ht_sign.drop 140).take 1
private def ghsCaBackBlk   : List (BitVec 32) := (CODE_golf_ht_sign.drop 142).take 1
private def ghsLoopNextBlk : List (BitVec 32) := (CODE_golf_ht_sign.drop 143).take 2
private def ghsL3AInitBlk  : List (BitVec 32) := (CODE_golf_ht_sign.drop 146).take 3
private def ghsL3APreBlk   : List (BitVec 32) := (CODE_golf_ht_sign.drop 149).take 3
private def ghsL3ANxtBlk   : List (BitVec 32) := (CODE_golf_ht_sign.drop 153).take 2
private def ghsOkRetBlk    : List (BitVec 32) := (CODE_golf_ht_sign.drop 155).take 1

shrincs_block ghsScInitSym   := symRun {} ghsScInitBlk   0x1000#64 12
shrincs_block ghsScChkSym    := symRun {} ghsScChkBlk    0x1000#64 6
shrincs_block ghsScEqSym     := symRun {} ghsScEqBlk     0x1000#64 8
shrincs_block ghsScNextSym   := symRun {} ghsScNextBlk   0x1000#64 5
shrincs_block ghsAuthComSym  := symRun {} ghsAuthComBlk  0x1000#64 8
shrincs_block ghsCaInitSym   := symRun {} ghsCaInitBlk   0x1000#64 5
shrincs_block ghsCaTopSym    := symRun {} ghsCaTopBlk    0x1000#64 5
shrincs_block ghsCaLast1Sym  := symRun {} ghsCaLast1Blk  0x1000#64 5
shrincs_block ghsCaLast2Sym  := symRun {} ghsCaLast2Blk  0x1000#64 4
shrincs_block ghsCaBackSym   := symRun {} ghsCaBackBlk   0x1000#64 4
shrincs_block ghsLoopNextSym := symRun {} ghsLoopNextBlk 0x1000#64 5
shrincs_block ghsL3AInitSym  := symRun {} ghsL3AInitBlk  0x1000#64 6
shrincs_block ghsL3APreSym   := symRun {} ghsL3APreBlk   0x1000#64 6
shrincs_block ghsL3ANxtSym   := symRun {} ghsL3ANxtBlk   0x1000#64 5
shrincs_block ghsOkRetSym    := symRun {} ghsOkRetBlk    0x1000#64 4

private theorem ghsIndepScInit   : allPcIndep ghsScInitBlk   = true := rfl
private theorem ghsIndepScChk    : allPcIndep ghsScChkBlk    = true := rfl
private theorem ghsIndepScEq     : allPcIndep ghsScEqBlk     = true := rfl
private theorem ghsIndepScNext   : allPcIndep ghsScNextBlk   = true := rfl
private theorem ghsIndepAuthCom  : allPcIndep ghsAuthComBlk  = true := rfl
private theorem ghsIndepCaInit   : allPcIndep ghsCaInitBlk   = true := rfl
private theorem ghsIndepCaTop    : allPcIndep ghsCaTopBlk    = true := rfl
private theorem ghsIndepCaLast1  : allPcIndep ghsCaLast1Blk  = true := rfl
private theorem ghsIndepCaLast2  : allPcIndep ghsCaLast2Blk  = true := rfl
private theorem ghsIndepCaBack   : allPcIndep ghsCaBackBlk   = true := rfl
private theorem ghsIndepLoopNext : allPcIndep ghsLoopNextBlk = true := rfl
private theorem ghsIndepL3AInit  : allPcIndep ghsL3AInitBlk  = true := rfl
private theorem ghsIndepL3APre   : allPcIndep ghsL3APreBlk   = true := rfl
private theorem ghsIndepL3ANxt   : allPcIndep ghsL3ANxtBlk   = true := rfl
private theorem ghsIndepOkRet    : allPcIndep ghsOkRetBlk    = true := rfl

private theorem ghsPresScInit   : regFilePreserved [.x5, .x7, .x28, .x29, .x30] ghsScInitSym.res.st.regs = true := rfl
private theorem ghsPresScChk    : regFilePreserved [.x6, .x29] ghsScChkSym.res.st.regs = true := rfl
private theorem ghsPresScEq     : regFilePreserved [.x6, .x29] ghsScEqSym.res.st.regs = true := rfl
private theorem ghsPresScNext   : regFilePreserved [.x28] ghsScNextSym.res.st.regs = true := rfl
private theorem ghsPresAuthCom  : regFilePreserved [.x5, .x6] ghsAuthComSym.res.st.regs = true := rfl
private theorem ghsPresCaInit   : regFilePreserved [.x5] ghsCaInitSym.res.st.regs = true := rfl
private theorem ghsPresCaTop    : regFilePreserved [.x9] ghsCaTopSym.res.st.regs = true := rfl
private theorem ghsPresCaLast1  : regFilePreserved [.x5] ghsCaLast1Sym.res.st.regs = true := rfl
private theorem ghsPresCaLast2  : regFilePreserved [.x5] ghsCaLast2Sym.res.st.regs = true := rfl
private theorem ghsPresCaBack   : regFilePreserved [] ghsCaBackSym.res.st.regs = true := rfl
private theorem ghsPresLoopNext : regFilePreserved [.x20, .x27] ghsLoopNextSym.res.st.regs = true := rfl
private theorem ghsPresL3AInit  : regFilePreserved [.x7, .x29] ghsL3AInitSym.res.st.regs = true := rfl
private theorem ghsPresL3APre   : regFilePreserved [.x5] ghsL3APreSym.res.st.regs = true := rfl
private theorem ghsPresL3ANxt   : regFilePreserved [.x7] ghsL3ANxtSym.res.st.regs = true := rfl
private theorem ghsPresOkRet    : regFilePreserved [.x10] ghsOkRetSym.res.st.regs = true := rfl

private theorem ghsMemScInit   : ghsScInitSym.res.st.mem   = [] := rfl
private theorem ghsMemScChk    : ghsScChkSym.res.st.mem    = [] := rfl
private theorem ghsMemScEq     : ghsScEqSym.res.st.mem     = [] := rfl
private theorem ghsMemScNext   : ghsScNextSym.res.st.mem   = [] := rfl
private theorem ghsMemAuthCom  : ghsAuthComSym.res.st.mem  = [] := rfl
private theorem ghsMemCaInit   : ghsCaInitSym.res.st.mem   = [] := rfl
private theorem ghsMemCaTop    : ghsCaTopSym.res.st.mem    = [] := rfl
private theorem ghsMemCaLast1  : ghsCaLast1Sym.res.st.mem  = [] := rfl
private theorem ghsMemCaLast2  : ghsCaLast2Sym.res.st.mem  = [] := rfl
private theorem ghsMemCaBack   : ghsCaBackSym.res.st.mem   = [] := rfl
private theorem ghsMemLoopNext : ghsLoopNextSym.res.st.mem = [] := rfl
private theorem ghsMemL3AInit  : ghsL3AInitSym.res.st.mem  = [] := rfl
private theorem ghsMemL3APre   : ghsL3APreSym.res.st.mem   = [] := rfl
private theorem ghsMemL3ANxt   : ghsL3ANxtSym.res.st.mem   = [] := rfl
private theorem ghsMemOkRet    : ghsOkRetSym.res.st.mem    = [] := rfl

/-! ### Arithmetic & List Helpers -/

private def ghsSplitPrefix (chs : List Node) (s1i c : Nat) : List Node :=
  ((chs.take c).zipIdx).filterMap (fun (nd, i) => if i = s1i then none else some nd)

private theorem ghsSplitPrefix_zero (chs : List Node) (s1i : Nat) : ghsSplitPrefix chs s1i 0 = [] := rfl

private theorem ghsSplitPrefix_full (ly : Nat) (wdigs : WotsDigits) (chs : List Node) (hlen : chs.length = htL ly) :
    ghsSplitPrefix chs (step1Idx ly wdigs) (htL ly) = (splitStep1Chain ly wdigs chs).2 := by
  unfold ghsSplitPrefix splitStep1Chain; rw [← hlen, List.take_length]

private theorem ghsSplitPrefix_succ {chs : List Node} {s1i c : Nat} (hc : c < chs.length) :
    ghsSplitPrefix chs s1i (c + 1) =
      if c = s1i then ghsSplitPrefix chs s1i c else ghsSplitPrefix chs s1i c ++ [chs.getD c 0] := by
  unfold ghsSplitPrefix
  rw [List.take_succ_eq_append_getElem hc, List.zipIdx_append, List.filterMap_append,
    List.length_take_of_le (Nat.le_of_lt hc)]
  simp only [Nat.zero_add, List.zipIdx_cons, List.zipIdx_nil, List.filterMap_cons, List.filterMap_nil]
  by_cases hEq : c = s1i
  · simp [hEq]
  · simp [hEq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc]

private theorem ghsSplitPrefix_length {chs : List Node} {s1i c : Nat} (hc : c ≤ chs.length) :
    (ghsSplitPrefix chs s1i c).length = if c ≤ s1i then c else c - 1 := by
  induction c with
  | zero => simp [ghsSplitPrefix_zero]
  | succ c' ih =>
    rw [ghsSplitPrefix_succ (by omega)]
    by_cases hEq : c' = s1i
    · rw [if_pos hEq, ih (by omega), if_pos (by omega), if_neg (by omega)]; omega
    · rw [if_neg hEq, List.length_append, List.length_singleton, ih (by omega)]
      by_cases hlt : c' < s1i
      · rw [if_pos (by omega), if_pos (by omega)]
      · rw [if_neg (by omega), if_neg (by omega)]; omega

private theorem ghs_xor_one_lt_even {x m : Nat} (hxm : x < 2 * m) : x ^^^ 1 < 2 * m := by
  have h : x ^^^ 1 = if x % 2 = 0 then x + 1 else x - 1 := by
    apply Nat.eq_of_testBit_eq; intro k
    cases k with
    | zero =>
      simp only [Nat.testBit_xor, Nat.testBit_zero]
      by_cases hp : x % 2 = 0 <;> (simp [hp, Nat.testBit, Nat.shiftRight_zero, Nat.and_one_is_mod]; omega)
    | succ k' =>
      have h1 : (1 : Nat).testBit (k' + 1) = false := Nat.testBit_lt_two_pow (Nat.one_lt_two_pow (by omega))
      rw [Nat.testBit_xor, h1, Bool.xor_false, Nat.testBit_succ]
      by_cases hp : x % 2 = 0
      · rw [if_pos hp, Nat.testBit_succ, show (x + 1) / 2 = x / 2 by omega]
      · rw [if_neg hp, Nat.testBit_succ, show (x - 1) / 2 = x / 2 by omega]
  rw [h]; split_ifs <;> omega

private theorem ghs_bv_xor_one (x : Nat) :
    BitVec.ofNat 64 x ^^^ 1#64 = BitVec.ofNat 64 (x ^^^ 1) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and, Nat.testBit_xor]

private theorem ghs_narr_toNat (idx : Nat) (hidx : idx < 200) :
    (ADDR_NARR + BitVec.ofNat 64 (32 * idx)).toNat = 0x2000 + 32 * idx := by
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_NARR]; omega

private theorem ghs_chains_toNat (idx : Nat) (hidx : idx < 32) :
    (ADDR_SG_CHAINS + BitVec.ofNat 64 (32 * idx)).toNat = 0x5c800 + 32 * idx := by
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_SG_CHAINS]; omega

private theorem ghs_auth_toNat (idx : Nat) (hidx : idx < 16) :
    (ADDR_SG_AUTH + BitVec.ofNat 64 (32 * idx)).toNat = 0x5c600 + 32 * idx := by
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_SG_AUTH]; omega

/-! ### Part 1: `ghs_split_chains_spec` (`112..129`) -/

private theorem ghs_sc_go_step {image : Image} (hc : GolfHtSignCode image)
    (L c : Nat) (src dst : Word) (nd : Node)
    (hcLt : c < L) (hL : L ≤ 22)
    (hs8 : src.toNat % 8 = 0) (hsHi : src.toNat + 24 ≤ MEMORY_BYTES)
    (hd8 : dst.toNat % 8 = 0) (hdHi : dst.toNat + 24 ≤ MEMORY_BYTES)
    (s : MachineState) (hpc : s.pc = SG_PC_ht_sign + 0x1fc#64)
    (h5 : s.getReg .x5 = src) (h6 : s.getReg .x6 = dst)
    (h25 : s.getReg .x25 = BitVec.ofNat 64 L) (h28 : s.getReg .x28 = BitVec.ofNat 64 c)
    (hnd : NodeAt s src nd) :
    ∃ t : MachineState,
      Steps image s 14 14 t ∧
      t.pc = SG_PC_ht_sign + (if c + 1 < L then 0x1e0#64 else 0x208#64) ∧
      t.getReg .x5 = src + 32#64 ∧
      t.getReg .x28 = BitVec.ofNat 64 (c + 1) ∧
      RegsPreserved [.x1, .x5, .x6, .x10, .x11, .x12, .x28, .x31] s t ∧
      MemEqOutside [(dst.toNat, dst.toNat + 24)] s t ∧
      NodeAt t dst nd := by
  have hjal := ghs_jal_t6 hc.hs 127 0x07c00fef#32 0x7c#21 rfl rfl s hpc
  set s1 := (s.setReg .x31 (s.pc + 4#64)).setPC (s.pc + signExtend21 0x7c#21)
  have hs1pc : s1.pc = SG_PC_ht_sign + 0x278#64 := by dsimp only [s1, MachineState.setPC]; rw [hpc]; decide
  have hs1_31 : s1.getReg .x31 = SG_PC_ht_sign + 0x200#64 := by
    dsimp only [s1]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hpc]; decide
  have hs1m : ∀ a, s1.getMem a = s.getMem a := fun a => by
    dsimp only [s1]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg]
  obtain ⟨s2, hstCp, hs2pc, hs2_5, _, hs2pr, hs2m, hs2nd⟩ :=
    ghs_copyNode_spec hc.hts hc.hs src dst nd hs8 hsHi hd8 hdHi s1 hs1pc
      (by dsimp only [s1]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), h5])
      (by dsimp only [s1]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), h6])
      ⟨(hs1m _).trans hnd.1, (hs1m _).trans hnd.2.1, (hs1m _).trans hnd.2.2⟩
  have hs2pc' : s2.pc = SG_PC_ht_sign + 0x200#64 := by rw [hs2pc, hs1_31]; decide
  have hs2_25 : s2.getReg .x25 = BitVec.ofNat 64 L := by
    rw [hs2pr .x25 (by decide)]; dsimp only [s1]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), h25]
  have hs2_28 : s2.getReg .x28 = BitVec.ofNat 64 c := by
    rw [hs2pr .x28 (by decide)]; dsimp only [s1]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), h28]
  have hstN := symRun_reloc ghsScNextSym ghsIndepScNext (CodeAt.sub hc.hs 128 2 (by decide)) s2 hs2pc' (by trivial)
  set s3 := ghsScNextSym.res.st.toState s2 (ghsScNextSym.res.pc.eval s2 + ((SG_PC_ht_sign + 0x200#64) - 0x1000#64))
  have hs3pr : RegsPreserved [.x28] s2 s3 := regsPreserved_of_sym ghsPresScNext s2 _
  have hs3m : ∀ a, s3.getMem a = s2.getMem a := SymState.memEq_of_nil ghsMemScNext s2 _
  have hc1_bv : BitVec.ofNat 64 c + 1#64 = BitVec.ofNat 64 (c + 1) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  refine ⟨s3, Steps.of_eq ((hjal.trans hstCp).trans hstN) (by simp [ghsScNextSym.res]) (by simp [ghsScNextSym.res]),
    ?_,
    (hs3pr .x5 (by decide)).trans hs2_5,
    by simp only [s3, SymState.toState_getReg, ghsScNextSym.res, RegFile.get, E.eval, BinOp.eval, hs2_28, hc1_bv],
    fun r hr => by
      have h31 : r ≠ .x31 := by revert hr; cases r <;> decide
      have h28 : r ≠ .x28 := by revert hr; cases r <;> decide
      have hcp : r ∉ [.x1, .x5, .x6, .x10, .x11, .x12] := by revert hr; cases r <;> decide
      rw [hs3pr r (by simp [h28]), hs2pr r hcp]; dsimp only [s1]
      rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ h31.symm],
    fun a ha => by rw [hs3m a, hs2m a ha, hs1m a],
    ⟨(hs3m _).trans hs2nd.1, (hs3m _).trans hs2nd.2.1, (hs3m _).trans hs2nd.2.2⟩⟩
  rw [SymState.toState_pc]; dsimp only [ghsScNextSym.res]
  by_cases hlt : c + 1 < L
  · rw [if_pos hlt, sgEval_ite_true (by
      dsimp only [CmpOp.eval, E.eval, BinOp.eval]; rw [hs2_28, hs2_25, hc1_bv]
      simp [BitVec.ult, bv_ofNat_toNat_of_lt (by omega : c + 1 < 2 ^ 64), bv_ofNat_toNat_of_lt (by omega : L < 2 ^ 64)]; omega)]
    dsimp only [E.eval]; exact bv_reloc_off SG_PC_ht_sign 0x200#64 0xfe0#64 0x1e0#64 (by decide)
  · rw [if_neg hlt, sgEval_ite_false (by
      dsimp only [CmpOp.eval, E.eval, BinOp.eval]; rw [hs2_28, hs2_25, hc1_bv]
      simp [BitVec.ult, bv_ofNat_toNat_of_lt (by omega : c + 1 < 2 ^ 64), bv_ofNat_toNat_of_lt (by omega : L < 2 ^ 64)]; omega)]
    dsimp only [E.eval]; exact bv_reloc_off SG_PC_ht_sign 0x200#64 0x1008#64 0x208#64 (by decide)

private theorem ghs_sc_loop {image : Image} (hc : GolfHtSignCode image)
    (ly L s1i dstOff : Nat) (chs : List Node)
    (hly : ly < 4) (hL : 1 ≤ L ∧ L ≤ 22) (hs1i : s1i < L)
    (hdst : 5 ≤ dstOff ∧ dstOff + L ≤ 180) (hchsLen : chs.length = L) :
    ∀ (rem c : Nat), c + rem = L →
      ∀ (s : MachineState),
        s.pc = SG_PC_ht_sign + (if rem = 0 then 0x208#64 else 0x1e0#64) →
        s.getReg .x5  = ADDR_SG_CHAINS + BitVec.ofNat 64 (32 * c) →
        s.getReg .x7  = BitVec.ofNat 64 s1i →
        s.getReg .x20 = BitVec.ofNat 64 ly →
        s.getReg .x25 = BitVec.ofNat 64 L →
        s.getReg .x28 = BitVec.ofNat 64 c →
        s.getReg .x29 = ADDR_NARR + BitVec.ofNat 64 (32 * (dstOff + (ghsSplitPrefix chs s1i c).length)) →
        s.getReg .x30 = ADDR_NARR →
        SgChainsInMem s chs →
        NodeArrayAt s (ADDR_NARR + BitVec.ofNat 64 (32 * dstOff)) (ghsSplitPrefix chs s1i c).length (ghsSplitPrefix chs s1i c) →
        (s1i < c → NodeAt s (ADDR_NARR + BitVec.ofNat 64 (32 * (1 + ly))) (chs.getD s1i 0)) →
        ∃ st t,
          Steps image s st st t ∧
          st ≤ 17 * rem + (if c ≤ s1i then 4 else 0) ∧
          t.pc = SG_PC_ht_sign + 0x208#64 ∧
          RegsPreserved [.x1, .x5, .x6, .x10, .x11, .x12, .x28, .x29, .x31] s t ∧
          MemEqOutside [(0x2000 + 32 * (1 + ly), 0x2000 + 32 * (1 + ly) + 24),
                        (0x2000 + 32 * (dstOff + (ghsSplitPrefix chs s1i c).length), 0x2000 + 32 * (dstOff + (L - 1)))] s t ∧
          NodeAt t (ADDR_NARR + BitVec.ofNat 64 (32 * (1 + ly))) (chs.getD s1i 0) ∧
          NodeArrayAt t (ADDR_NARR + BitVec.ofNat 64 (32 * dstOff)) (L - 1) (ghsSplitPrefix chs s1i L) := by
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  intro rem
  induction rem with
  | zero =>
    intro c hsum s hpc _ _ _ _ _ _ _ _ hacc hs1
    have hcL : c = L := by omega
    subst c
    simp only [↓reduceIte, Nat.mul_zero] at hpc ⊢
    have hlen : (ghsSplitPrefix chs s1i L).length = L - 1 := by
      rw [ghsSplitPrefix_length (by omega), if_neg (by omega)]
    rw [hlen] at hacc
    exact ⟨0, s, Steps.refl s, by omega, hpc, RegsPreserved.refl _ _, fun _ _ => rfl, hs1 (by omega), hacc⟩
  | succ rem' ih =>
    intro c hsum s hpc h5 h7 h20 h25 h28 h29 h30 hchs hacc hs1
    simp only [Nat.succ_ne_zero, ↓reduceIte] at hpc
    have hcLt : c < L := by omega
    have hprefLen : (ghsSplitPrefix chs s1i c).length = if c ≤ s1i then c else c - 1 := ghsSplitPrefix_length (by omega)
    set wLen := (ghsSplitPrefix chs s1i c).length with hwLen
    have hwLenLe : wLen ≤ L := by rw [hprefLen]; split_ifs <;> omega
    have hstChk := symRun_reloc ghsScChkSym ghsIndepScChk (CodeAt.sub hc.hs 120 3 (by decide)) s hpc (by trivial)
    set s1 := ghsScChkSym.res.st.toState s (ghsScChkSym.res.pc.eval s + ((SG_PC_ht_sign + 0x1e0#64) - 0x1000#64))
    have hs1pr : RegsPreserved [.x6, .x29] s s1 := regsPreserved_of_sym ghsPresScChk s _
    have hs1m : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil ghsMemScChk s _
    have hs1_6 : s1.getReg .x6 = ADDR_NARR + BitVec.ofNat 64 (32 * (dstOff + wLen)) := by
      simp only [s1, SymState.toState_getReg, ghsScChkSym.res, RegFile.get, E.eval, h29]
    have hs1_29 : s1.getReg .x29 = ADDR_NARR + BitVec.ofNat 64 (32 * (dstOff + (wLen + 1))) := by
      simp only [s1, SymState.toState_getReg, ghsScChkSym.res, RegFile.get, E.eval, BinOp.eval, h29]
      rw [BitVec.add_assoc, bv_ofNat_add, show 32 * (dstOff + wLen) + 32 = 32 * (dstOff + (wLen + 1)) by omega]
    have hsrcN : (ADDR_SG_CHAINS + BitVec.ofNat 64 (32 * c)).toNat = 0x5c800 + 32 * c := ghs_chains_toNat c (by omega)
    have hnextSrc : ADDR_SG_CHAINS + BitVec.ofNat 64 (32 * c) + 32#64 = ADDR_SG_CHAINS + BitVec.ofNat 64 (32 * (c + 1)) := by
      rw [BitVec.add_assoc, bv_ofNat_add, show 32 * c + 32 = 32 * (c + 1) by omega]
    have hbaseN : (ADDR_NARR + BitVec.ofNat 64 (32 * dstOff)).toNat = 0x2000 + 32 * dstOff := ghs_narr_toNat dstOff (by omega)
    by_cases hEq : c = s1i
    · -- `c = s1i`: `bne` NOT taken -> `123..126` sets `t4` back and `t1 = NARR[1+ly]`
      have hs1pc : s1.pc = SG_PC_ht_sign + 0x1ec#64 := by
        rw [SymState.toState_pc]; dsimp only [ghsScChkSym.res]
        rw [sgEval_ite_false (by dsimp only [CmpOp.eval, E.eval]; rw [h28, h7, hEq]; simp)]
        dsimp only [E.eval]; exact bv_reloc_off SG_PC_ht_sign 0x1e0#64 0x100c#64 0x1ec#64 (by decide)
      have hstEq := symRun_reloc ghsScEqSym ghsIndepScEq (CodeAt.sub hc.hs 123 4 (by decide)) s1 hs1pc (by trivial)
      set s2 := ghsScEqSym.res.st.toState s1 (ghsScEqSym.res.pc.eval s1 + ((SG_PC_ht_sign + 0x1ec#64) - 0x1000#64))
      have hs2pc : s2.pc = SG_PC_ht_sign + 0x1fc#64 := by
        rw [SymState.toState_pc]; dsimp only [ghsScEqSym.res, E.eval]
        exact bv_reloc_off SG_PC_ht_sign 0x1ec#64 0x1010#64 0x1fc#64 (by decide)
      have hs2pr : RegsPreserved [.x6, .x29] s1 s2 := regsPreserved_of_sym ghsPresScEq s1 _
      have hs2m : ∀ a, s2.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil ghsMemScEq s1 _ a).trans (hs1m a)
      have hs2_29 : s2.getReg .x29 = ADDR_NARR + BitVec.ofNat 64 (32 * (dstOff + wLen)) := by
        simp only [s2, SymState.toState_getReg, ghsScEqSym.res, RegFile.get, E.eval, BinOp.eval, hs1_29]
        have hm32 : (0xffffffffffffffe0#64 : Word).toNat = 2 ^ 64 - 32 := rfl
        have hnarr : ADDR_NARR.toNat = 0x2000 := rfl
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add, hm32, hnarr,
          bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]; omega
      have hs2_6 : s2.getReg .x6 = ADDR_NARR + BitVec.ofNat 64 (32 * (1 + ly)) := by
        simp only [s2, SymState.toState_getReg, ghsScEqSym.res, RegFile.get, E.eval, BinOp.eval,
          hs1pr .x20 (by decide), hs1pr .x30 (by decide), h20, h30]
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, ADDR_NARR, Nat.shiftLeft_eq]
        rw [show 2 ^ (5 % 2 ^ 64 % 64) = 32 from rfl]; omega
      have hdstN : (ADDR_NARR + BitVec.ofNat 64 (32 * (1 + ly))).toNat = 0x2000 + 32 * (1 + ly) := ghs_narr_toNat (1 + ly) (by omega)
      obtain ⟨s3, hstGo, hs3pc, hs3_5, hs3_28, hs3pr, hs3m, hs3nd⟩ :=
        ghs_sc_go_step hc L c (ADDR_SG_CHAINS + BitVec.ofNat 64 (32 * c)) (ADDR_NARR + BitVec.ofNat 64 (32 * (1 + ly)))
          (chs.getD c 0) hcLt hL.2 (by rw [hsrcN]; omega) (by rw [hsrcN]; omega)
          (by rw [hdstN]; omega) (by rw [hdstN]; omega) s2 hs2pc
          ((hs2pr .x5 (by decide)).trans ((hs1pr .x5 (by decide)).trans h5)) hs2_6
          ((hs2pr .x25 (by decide)).trans ((hs1pr .x25 (by decide)).trans h25))
          ((hs2pr .x28 (by decide)).trans ((hs1pr .x28 (by decide)).trans h28))
          ⟨(hs2m _).trans (hchs c (by omega)).1, (hs2m _).trans (hchs c (by omega)).2.1, (hs2m _).trans (hchs c (by omega)).2.2⟩
      have hspEq : ghsSplitPrefix chs s1i (c + 1) = ghsSplitPrefix chs s1i c := by
        rw [ghsSplitPrefix_succ (by omega), if_pos hEq]
      have hs3m_s : MemEqOutside [(0x2000 + 32 * (1 + ly), 0x2000 + 32 * (1 + ly) + 24)] s s3 := fun a ha => by
        rw [hs3m a (by simpa [hdstN] using ha), hs2m a]
      have hs3pc' : s3.pc = SG_PC_ht_sign + (if rem' = 0 then 0x208#64 else 0x1e0#64) := by
        rw [hs3pc]; by_cases hr0 : rem' = 0
        · rw [if_neg (by omega), if_pos hr0]
        · rw [if_pos (by omega), if_neg hr0]
      have hs3pr_s : RegsPreserved [.x1, .x5, .x6, .x10, .x11, .x12, .x28, .x29, .x31] s s3 :=
        ((hs1pr.sgWeaken (by decide)).sgComp (hs2pr.sgWeaken (by decide))).sgComp (hs3pr.sgWeaken (by decide))
      obtain ⟨stR, t, hstR, hstRLe, htpc, htpr, htm, htS1, htArr⟩ :=
        ih (c + 1) (by omega) s3 hs3pc' (hs3_5.trans hnextSrc)
          ((hs3pr_s .x7 (by decide)).trans h7) ((hs3pr_s .x20 (by decide)).trans h20)
          ((hs3pr_s .x25 (by decide)).trans h25) hs3_28
          (by rw [hspEq, hs3pr .x29 (by decide), hs2_29])
          ((hs3pr_s .x30 (by decide)).trans h30)
          (fun j hj => (hchs j hj).of_memEqOutside hs3m_s
            (fun r hr => by simp at hr; subst hr; right; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_SG_CHAINS]; omega)
            (fun r hr => by simp at hr; subst hr; right; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_SG_CHAINS]; omega)
            (fun r hr => by simp at hr; subst hr; right; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_SG_CHAINS]; omega))
          (by rw [hspEq]; exact hacc.of_memEqOutside hs3m_s (by rw [hbaseN]; omega) (fun r hr => by simp at hr; subst hr; rw [hbaseN]; omega))
          (fun _ => by rw [← hEq]; exact hs3nd)
      refine ⟨_, t, ((hstChk.trans hstEq).trans hstGo).trans hstR,
        by dsimp only [ghsScChkSym.res, ghsScEqSym.res]; rw [if_neg (by omega)] at hstRLe; rw [if_pos (by omega)]; omega,
        htpc, hs3pr_s.sgComp htpr, ?_, htS1, htArr⟩
      rw [hspEq] at htm
      exact (hs3m_s.sgWeaken (fun r hr => by simp at hr; subst hr; exact ⟨_, List.mem_cons_self .., le_rfl, le_rfl⟩)).trans htm
    · -- `c ≠ s1i`: `bne` TAKEN -> directly to `sc_go` (`+0x1fc`) with `t1 = NARR[dstOff + wLen]`
      have hne_bv : BitVec.ofNat 64 c ≠ BitVec.ofNat 64 s1i := by
        intro h; have := congrArg BitVec.toNat h
        rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this; exact hEq this
      have hs1pc : s1.pc = SG_PC_ht_sign + 0x1fc#64 := by
        rw [SymState.toState_pc]; dsimp only [ghsScChkSym.res]
        rw [sgEval_ite_true (by dsimp only [CmpOp.eval, E.eval]; rw [h28, h7]; simp [hne_bv])]
        dsimp only [E.eval]; exact bv_reloc_off SG_PC_ht_sign 0x1e0#64 0x101c#64 0x1fc#64 (by decide)
      have hwLen_lt : wLen < L - 1 := by rw [hprefLen]; split_ifs <;> omega
      have hdstN : (ADDR_NARR + BitVec.ofNat 64 (32 * (dstOff + wLen))).toNat = 0x2000 + 32 * (dstOff + wLen) :=
        ghs_narr_toNat (dstOff + wLen) (by omega)
      obtain ⟨s2, hstGo, hs2pc, hs2_5, hs2_28, hs2pr, hs2m, hs2nd⟩ :=
        ghs_sc_go_step hc L c (ADDR_SG_CHAINS + BitVec.ofNat 64 (32 * c)) (ADDR_NARR + BitVec.ofNat 64 (32 * (dstOff + wLen)))
          (chs.getD c 0) hcLt hL.2 (by rw [hsrcN]; omega) (by rw [hsrcN]; omega)
          (by rw [hdstN]; omega) (by rw [hdstN]; omega) s1 hs1pc
          ((hs1pr .x5 (by decide)).trans h5) hs1_6
          ((hs1pr .x25 (by decide)).trans h25) ((hs1pr .x28 (by decide)).trans h28)
          ⟨(hs1m _).trans (hchs c (by omega)).1, (hs1m _).trans (hchs c (by omega)).2.1, (hs1m _).trans (hchs c (by omega)).2.2⟩
      have hspSucc : ghsSplitPrefix chs s1i (c + 1) = ghsSplitPrefix chs s1i c ++ [chs.getD c 0] := by
        rw [ghsSplitPrefix_succ (by omega), if_neg hEq]
      have hlenSucc : (ghsSplitPrefix chs s1i (c + 1)).length = wLen + 1 := by
        rw [hspSucc, List.length_append, List.length_singleton]
      have hs2m_s : MemEqOutside [(0x2000 + 32 * (dstOff + wLen), 0x2000 + 32 * (dstOff + wLen) + 24)] s s2 := fun a ha => by
        rw [hs2m a (by simpa [hdstN] using ha), hs1m a]
      have hs2pc' : s2.pc = SG_PC_ht_sign + (if rem' = 0 then 0x208#64 else 0x1e0#64) := by
        rw [hs2pc]; by_cases hr0 : rem' = 0
        · rw [if_neg (by omega), if_pos hr0]
        · rw [if_pos (by omega), if_neg hr0]
      have hs2pr_s : RegsPreserved [.x1, .x5, .x6, .x10, .x11, .x12, .x28, .x29, .x31] s s2 :=
        (hs1pr.sgWeaken (by decide)).sgComp (hs2pr.sgWeaken (by decide))
      have hacc2 : NodeArrayAt s2 (ADDR_NARR + BitVec.ofNat 64 (32 * dstOff)) (wLen + 1) (ghsSplitPrefix chs s1i c ++ [chs.getD c 0]) :=
        nodeArrayAt_append
          (hacc.of_memEqOutside hs2m_s (by rw [hbaseN]; omega) (fun r hr => by simp at hr; subst hr; rw [hbaseN]; omega))
          (nodeArrayAt_singleton (by
            rw [BitVec.add_assoc, bv_ofNat_add, show 32 * dstOff + 32 * wLen = 32 * (dstOff + wLen) by omega]; exact hs2nd))
      have hlyN : (ADDR_NARR + BitVec.ofNat 64 (32 * (1 + ly))).toNat = 0x2000 + 32 * (1 + ly) := ghs_narr_toNat (1 + ly) (by omega)
      obtain ⟨stR, t, hstR, hstRLe, htpc, htpr, htm, htS1, htArr⟩ :=
        ih (c + 1) (by omega) s2 hs2pc' (hs2_5.trans hnextSrc)
          ((hs2pr_s .x7 (by decide)).trans h7) ((hs2pr_s .x20 (by decide)).trans h20)
          ((hs2pr_s .x25 (by decide)).trans h25) hs2_28
          (by rw [hlenSucc, hs2pr .x29 (by decide), hs1_29])
          ((hs2pr_s .x30 (by decide)).trans h30)
          (fun j hj => (hchs j hj).of_memEqOutside hs2m_s
            (fun r hr => by simp at hr; subst hr; right; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_SG_CHAINS]; omega)
            (fun r hr => by simp at hr; subst hr; right; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_SG_CHAINS]; omega)
            (fun r hr => by simp at hr; subst hr; right; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_SG_CHAINS]; omega))
          (by rw [hlenSucc, hspSucc]; exact hacc2)
          (fun hs1lt => (hs1 (by omega)).of_memEqOutside hs2m_s
            (fun r hr => by simp at hr; subst hr; left; rw [hlyN]; omega)
            (fun r hr => by simp at hr; subst hr; left; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_NARR]; omega)
            (fun r hr => by simp at hr; subst hr; left; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_NARR]; omega))
      refine ⟨_, t, (hstChk.trans hstGo).trans hstR,
        by dsimp only [ghsScChkSym.res]; by_cases hlt : c ≤ s1i
           · rw [if_pos hlt]; rw [if_pos (by omega)] at hstRLe; omega
           · rw [if_neg hlt]; rw [if_neg (by omega)] at hstRLe; omega,
        htpc, hs2pr_s.sgComp htpr, ?_, htS1, htArr⟩
      rw [hlenSucc] at htm
      exact (hs2m_s.sgWeaken (fun r hr => by
          simp at hr; subst hr; exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), le_rfl, by omega⟩)).trans
        (htm.sgWeaken (fun r hr => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl
          · exact ⟨_, List.mem_cons_self .., le_rfl, le_rfl⟩
          · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), by omega, le_rfl⟩))

theorem ghs_split_chains_spec {image : Image} (hc : GolfHtSignCode image)
    (ly : Nat) (wdigs : WotsDigits) (chs : List Node)
    (hly : ly < 4) (hchsLen : chs.length = htL ly)
    (s : MachineState) (hpc : s.pc = SG_PC_ht_sign + 0x1c0#64)
    (hro : RodataAt s)
    (hs1i : s.getMem (ADDR_WOTS_DIGS + 176#64) = BitVec.ofNat 64 (step1Idx ly wdigs))
    (hchs : SgChainsInMem s chs)
    (h19 : s.getReg .x19 = 0x1000#64)
    (h20 : s.getReg .x20 = BitVec.ofNat 64 ly)
    (h25 : s.getReg .x25 = BitVec.ofNat 64 (htL ly))
    (h27 : s.getReg .x27 = DATA_BASE + BitVec.ofNat 64 (128 * ly)) :
    let (s1Nd, restChs) := splitStep1Chain ly wdigs chs
    ∃ st t,
      Steps image s st st t ∧
      st ≤ 12 + 17 * htL ly ∧
      t.pc = SG_PC_ht_sign + 0x208#64 ∧
      t.getReg .x30 = ADDR_NARR ∧
      RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x28, .x29, .x30, .x31] s t ∧
      MemEqOutside [(0x2000 + 32 * (1 + ly), 0x2000 + 32 * (1 + ly) + 24),
                    (0x2000 + 32 * htChainNarrOff ly, 0x2000 + 32 * (htChainNarrOff ly + htL ly - 1))] s t ∧
      NodeAt t (ADDR_NARR + BitVec.ofNat 64 (32 * (1 + ly))) s1Nd ∧
      NodeArrayAt t (ADDR_NARR + BitVec.ofNat 64 (32 * htChainNarrOff ly)) (htL ly - 1) restChs := by
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  have hroLo : RODATA_LO = 0xfffbf0 := rfl
  set s1i := step1Idx ly wdigs
  have hs1iLt : s1i < htL ly := step1Idx_lt ly wdigs
  have hL : 1 ≤ htL ly ∧ htL ly ≤ 22 := by
    rcases (show ly = 0 ∨ ly = 1 ∨ ly = 2 ∨ ly = 3 by omega) with rfl | rfl | rfl | rfl <;> decide
  have hdst : 5 ≤ htChainNarrOff ly ∧ htChainNarrOff ly + htL ly ≤ 180 := by
    rcases (show ly = 0 ∨ ly = 1 ∨ ly = 2 ∨ ly = 3 by omega) with rfl | rfl | rfl | rfl <;> decide
  have hmeta := hro.htMeta ly hly
  have hm112 : (DATA_BASE + BitVec.ofNat 64 (128 * ly) + 112#64).toNat = RODATA_LO + 128 * ly + 112 := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, DATA_BASE, RODATA_LO]; omega
  have hstI := symRun_reloc ghsScInitSym ghsIndepScInit (CodeAt.sub hc.hs 112 8 (by decide)) s hpc
    (by simp only [Result.obligs, Oblig.all, ghsScInitSym.res, Oblig.holds, Addr.eval, E.eval, h19, h27]
        exact ⟨bgsAccessValid8 (by rw [hm112]; omega) (by rw [hm112]; omega), by decide⟩)
  set s1 := ghsScInitSym.res.st.toState s (ghsScInitSym.res.pc.eval s + ((SG_PC_ht_sign + 0x1c0#64) - 0x1000#64))
  have hs1pc : s1.pc = SG_PC_ht_sign + 0x1e0#64 := by
    rw [SymState.toState_pc]; dsimp only [ghsScInitSym.res, E.eval]
    exact bv_reloc_off SG_PC_ht_sign 0x1c0#64 0x1020#64 0x1e0#64 (by decide)
  have hs1pr : RegsPreserved [.x5, .x7, .x28, .x29, .x30] s s1 := regsPreserved_of_sym ghsPresScInit s _
  have hs1m : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil ghsMemScInit s _
  have hs1_5 : s1.getReg .x5 = ADDR_SG_CHAINS + BitVec.ofNat 64 (32 * 0) := by
    simp only [s1, SymState.toState_getReg, ghsScInitSym.res, RegFile.get, E.eval, BinOp.eval]; decide
  have hs1_7 : s1.getReg .x7 = BitVec.ofNat 64 s1i := by
    simp only [s1, SymState.toState_getReg, ghsScInitSym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval, h19]
    rw [show (0x1000#64 + 784#64 : Word) = ADDR_WOTS_DIGS + 176#64 from by decide]; exact hs1i
  have hs1_29 : s1.getReg .x29 = ADDR_NARR + BitVec.ofNat 64 (32 * (htChainNarrOff ly + 0)) := by
    simp only [s1, SymState.toState_getReg, ghsScInitSym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval, h27,
      hmeta.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, ADDR_NARR, Nat.shiftLeft_eq]
    rw [show 2 ^ (5 % 2 ^ 64 % 64) = 32 from rfl]; omega
  have hs1_30 : s1.getReg .x30 = ADDR_NARR := by
    simp only [s1, SymState.toState_getReg, ghsScInitSym.res, RegFile.get, E.eval, ADDR_NARR]
  obtain ⟨stL, t, hstL, hstLLe, htpc, htpr, htm, htS1, htArr⟩ :=
    ghs_sc_loop hc ly (htL ly) s1i (htChainNarrOff ly) chs hly hL hs1iLt hdst hchsLen (htL ly) 0 (by omega) s1
      (by rw [if_neg (by omega)]; exact hs1pc) hs1_5 hs1_7
      ((hs1pr .x20 (by decide)).trans h20) ((hs1pr .x25 (by decide)).trans h25)
      (by simp only [s1, SymState.toState_getReg, ghsScInitSym.res, RegFile.get, E.eval])
      (by simpa [ghsSplitPrefix_zero] using hs1_29) hs1_30
      (fun j hj => ⟨(hs1m _).trans (hchs j hj).1, (hs1m _).trans (hchs j hj).2.1, (hs1m _).trans (hchs j hj).2.2⟩)
      ⟨rfl, fun j hj => by simp [ghsSplitPrefix_zero] at hj⟩ (fun h => by omega)
  rw [ghsSplitPrefix_full ly wdigs chs hchsLen] at htArr
  simp only [ghsSplitPrefix_zero, List.length_nil, Nat.add_zero] at htm
  refine ⟨_, t, hstI.trans hstL,
    by dsimp only [ghsScInitSym.res]; rw [if_pos (Nat.zero_le _)] at hstLLe; omega,
    htpc, (htpr .x30 (by decide)).trans hs1_30,
    (hs1pr.sgWeaken (by decide)).sgComp (htpr.sgWeaken (by decide)),
    fun a ha => by
      rw [htm a (fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · exact ha _ (List.mem_cons_self ..)
        · have h1 := ha _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)); dsimp only at h1 ⊢; omega), hs1m a],
    htS1, htArr⟩

/-! ### Part 2: `ghs_auth_l012_spec` (`130..145`) -/

private theorem ghs_ca_loop {image : Image} (hc : GolfHtSignCode image)
    (h1 dstOff lf half : Nat) (subAuth : List Node) (lTop rTop : Node) (sp176 : Word)
    (hh1 : 2 ≤ h1 ∧ h1 ≤ 9) (hdst : dstOff + h1 ≤ 180)
    (hsubLen : subAuth.length = h1) (hlf : lf < 2 ^ 10) (hhalf : half < 2 ^ 10)
    (hsp8 : sp176.toNat % 8 = 0) (hspLo : 0x100000 ≤ sp176.toNat) (hspHi : sp176.toNat + 176 ≤ RODATA_LO) :
    let topAuth := if lf < half then rTop else lTop
    ∀ (k : Nat), k < h1 →
      ∀ (s : MachineState),
        let j := h1 - 1 - k
        s.pc = SG_PC_ht_sign + 0x220#64 →
        s.getReg .x2  = sp176 →
        s.getReg .x5  = ADDR_SG_AUTH + BitVec.ofNat 64 (32 * (1 + j)) →
        s.getReg .x6  = ADDR_NARR + BitVec.ofNat 64 (32 * (dstOff + j)) →
        s.getReg .x9  = BitVec.ofNat 64 (k + 1) →
        s.getReg .x18 = BitVec.ofNat 64 half →
        s.getReg .x22 = BitVec.ofNat 64 lf →
        NodeArrayAt s ADDR_SG_AUTH h1 subAuth →
        ghsCurPair s sp176 lTop rTop →
        NodeArrayAt s (ADDR_NARR + BitVec.ofNat 64 (32 * dstOff)) j ((subAuth.drop 1).take j) →
        ∃ st t,
          Steps image s st st t ∧
          st ≤ 18 + 15 * k ∧
          t.pc = SG_PC_ht_sign + 0x23c#64 ∧
          RegsPreserved [.x1, .x5, .x6, .x9, .x10, .x11, .x12, .x31] s t ∧
          MemEqOutside [(0x2000 + 32 * (dstOff + j), 0x2000 + 32 * (dstOff + h1))] s t ∧
          NodeArrayAt t (ADDR_NARR + BitVec.ofNat 64 (32 * dstOff)) h1 ((subAuth ++ [topAuth]).drop 1) := by
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  have hroLo : RODATA_LO = 0xfffbf0 := rfl
  have hbaseN : (ADDR_NARR + BitVec.ofNat 64 (32 * dstOff)).toNat = 0x2000 + 32 * dstOff := ghs_narr_toNat dstOff (by omega)
  intro topAuth k
  induction k with
  | zero =>
    intro _ s j hpc hsp h5 h6 h9 h18 h22 _ hcur hacc
    have hjEq : j = h1 - 1 := by omega
    have hstTop := symRun_reloc ghsCaTopSym ghsIndepCaTop (CodeAt.sub hc.hs 136 2 (by decide)) s hpc (by trivial)
    set s1 := ghsCaTopSym.res.st.toState s (ghsCaTopSym.res.pc.eval s + ((SG_PC_ht_sign + 0x220#64) - 0x1000#64))
    have hs1pc : s1.pc = SG_PC_ht_sign + 0x228#64 := by
      rw [SymState.toState_pc]; dsimp only [ghsCaTopSym.res]
      rw [sgEval_ite_false (by dsimp only [CmpOp.eval, E.eval, BinOp.eval]; rw [h9]; decide)]
      dsimp only [E.eval]; exact bv_reloc_off SG_PC_ht_sign 0x220#64 0x1008#64 0x228#64 (by decide)
    have hs1_9 : s1.getReg .x9 = 0#64 := by
      simp only [s1, SymState.toState_getReg, ghsCaTopSym.res, RegFile.get, E.eval, BinOp.eval, h9]; decide
    have hs1pr : RegsPreserved [.x9] s s1 := regsPreserved_of_sym ghsPresCaTop s _
    have hs1m : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil ghsMemCaTop s _
    have hstL1 := symRun_reloc ghsCaLast1Sym ghsIndepCaLast1 (CodeAt.sub hc.hs 138 2 (by decide)) s1 hs1pc (by trivial)
    set s2 := ghsCaLast1Sym.res.st.toState s1 (ghsCaLast1Sym.res.pc.eval s1 + ((SG_PC_ht_sign + 0x228#64) - 0x1000#64))
    have hs2pr : RegsPreserved [.x5] s1 s2 := regsPreserved_of_sym ghsPresCaLast1 s1 _
    have hs2m : ∀ a, s2.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil ghsMemCaLast1 s1 _ a).trans (hs1m a)
    have hsel : ∃ stSel s3, Steps image s2 stSel stSel s3 ∧ stSel ≤ 1 ∧
        s3.pc = SG_PC_ht_sign + 0x234#64 ∧
        s3.getReg .x5 = (if lf < half then sp176 else sp176 + 32#64) ∧
        RegsPreserved [.x5] s2 s3 ∧ (∀ a, s3.getMem a = s.getMem a) := by
      by_cases hlt : lf < half
      · refine ⟨0, s2, Steps.refl s2, by omega, ?_, ?_, RegsPreserved.refl _ _, hs2m⟩
        · rw [SymState.toState_pc]; dsimp only [ghsCaLast1Sym.res]
          rw [sgEval_ite_true (by
            dsimp only [CmpOp.eval, E.eval]; rw [hs1pr .x22 (by decide), hs1pr .x18 (by decide), h22, h18]
            simp [BitVec.ult, bv_ofNat_toNat_of_lt (by omega : lf < 2 ^ 64), bv_ofNat_toNat_of_lt (by omega : half < 2 ^ 64)]; omega)]
          dsimp only [E.eval]; exact bv_reloc_off SG_PC_ht_sign 0x228#64 0x100c#64 0x234#64 (by decide)
        · rw [if_pos hlt]; simp only [s2, SymState.toState_getReg, ghsCaLast1Sym.res, RegFile.get, E.eval, hs1pr .x2 (by decide), hsp]
      · have hs2pc : s2.pc = SG_PC_ht_sign + 0x230#64 := by
          rw [SymState.toState_pc]; dsimp only [ghsCaLast1Sym.res]
          rw [sgEval_ite_false (by
            dsimp only [CmpOp.eval, E.eval]; rw [hs1pr .x22 (by decide), hs1pr .x18 (by decide), h22, h18]
            simp [BitVec.ult, bv_ofNat_toNat_of_lt (by omega : lf < 2 ^ 64), bv_ofNat_toNat_of_lt (by omega : half < 2 ^ 64)]; omega)]
          dsimp only [E.eval]; exact bv_reloc_off SG_PC_ht_sign 0x228#64 0x1008#64 0x230#64 (by decide)
        have hstL2 := symRun_reloc ghsCaLast2Sym ghsIndepCaLast2 (CodeAt.sub hc.hs 140 1 (by decide)) s2 hs2pc (by trivial)
        set s3 := ghsCaLast2Sym.res.st.toState s2 (ghsCaLast2Sym.res.pc.eval s2 + ((SG_PC_ht_sign + 0x230#64) - 0x1000#64))
        refine ⟨1, s3, Steps.of_eq hstL2 (by simp [ghsCaLast2Sym.res]) (by simp [ghsCaLast2Sym.res]), le_rfl, ?_, ?_,
          regsPreserved_of_sym ghsPresCaLast2 s2 _, fun a => (SymState.memEq_of_nil ghsMemCaLast2 s2 _ a).trans (hs2m a)⟩
        · rw [SymState.toState_pc]; dsimp only [ghsCaLast2Sym.res, E.eval]
          exact bv_reloc_off SG_PC_ht_sign 0x230#64 0x1004#64 0x234#64 (by decide)
        · rw [if_neg hlt]; simp only [s3, SymState.toState_getReg, ghsCaLast2Sym.res, RegFile.get, E.eval, BinOp.eval,
            hs2pr .x2 (by decide), hs1pr .x2 (by decide), hsp]
    obtain ⟨stSel, s3, hstSel, hstSelLe, hs3pc, hs3_5, hs3pr, hs3m⟩ := hsel
    set srcW : Word := if lf < half then sp176 else sp176 + 32#64
    have hsrc8 : srcW.toNat % 8 = 0 ∧ srcW.toNat + 24 ≤ MEMORY_BYTES := by
      by_cases hlt : lf < half
      · simp only [srcW, hlt, ↓reduceIte]; omega
      · simp only [srcW, hlt, ↓reduceIte]
        have h32 : (sp176 + 32#64).toNat = sp176.toNat + 32 := by
          rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [h32]; omega
    have hsrcNd : NodeAt s3 srcW topAuth := by
      by_cases hlt : lf < half
      · simp only [srcW, topAuth, hlt, ↓reduceIte]
        exact ⟨(hs3m _).trans hcur.2.1, (hs3m _).trans hcur.2.2.1, (hs3m _).trans hcur.2.2.2⟩
      · simp only [srcW, topAuth, hlt, ↓reduceIte]
        exact ⟨(hs3m _).trans hcur.1.1, (hs3m _).trans hcur.1.2.1, (hs3m _).trans hcur.1.2.2⟩
    have hdstN : (ADDR_NARR + BitVec.ofNat 64 (32 * (dstOff + j))).toNat = 0x2000 + 32 * (dstOff + j) :=
      ghs_narr_toNat (dstOff + j) (by omega)
    have hjal := ghs_jal_t6 hc.hs 141 0x04400fef#32 0x44#21 rfl rfl s3 hs3pc
    set s4 := (s3.setReg .x31 (s3.pc + 4#64)).setPC (s3.pc + signExtend21 0x44#21)
    have hs4pc : s4.pc = SG_PC_ht_sign + 0x278#64 := by dsimp only [s4, MachineState.setPC]; rw [hs3pc]; decide
    have hs4_31 : s4.getReg .x31 = SG_PC_ht_sign + 0x238#64 := by
      dsimp only [s4]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hs3pc]; decide
    have hs4m : ∀ a, s4.getMem a = s3.getMem a := fun a => by dsimp only [s4]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg]
    obtain ⟨s5, hstCp, hs5pc, _, _, hs5pr, hs5m, hs5nd⟩ :=
      ghs_copyNode_spec hc.hts hc.hs srcW (ADDR_NARR + BitVec.ofNat 64 (32 * (dstOff + j))) topAuth
        hsrc8.1 hsrc8.2 (by rw [hdstN]; omega) (by rw [hdstN]; omega) s4 hs4pc
        (by dsimp only [s4]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs3_5])
        (by dsimp only [s4]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
              hs3pr .x6 (by decide), hs2pr .x6 (by decide), hs1pr .x6 (by decide), h6])
        ⟨(hs4m _).trans hsrcNd.1, (hs4m _).trans hsrcNd.2.1, (hs4m _).trans hsrcNd.2.2⟩
    have hs5pc' : s5.pc = SG_PC_ht_sign + 0x238#64 := by rw [hs5pc, hs4_31]; decide
    have hs5_9 : s5.getReg .x9 = 0#64 := by
      rw [hs5pr .x9 (by decide)]; dsimp only [s4]
      rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
        hs3pr .x9 (by decide), hs2pr .x9 (by decide), hs1_9]
    have hstBk := symRun_reloc ghsCaBackSym ghsIndepCaBack (CodeAt.sub hc.hs 142 1 (by decide)) s5 hs5pc' (by trivial)
    set s6 := ghsCaBackSym.res.st.toState s5 (ghsCaBackSym.res.pc.eval s5 + ((SG_PC_ht_sign + 0x238#64) - 0x1000#64))
    have hs6pr : RegsPreserved [] s5 s6 := regsPreserved_of_sym ghsPresCaBack s5 _
    have hs6m : ∀ a, s6.getMem a = s5.getMem a := SymState.memEq_of_nil ghsMemCaBack s5 _
    have hs6m_s : MemEqOutside [(0x2000 + 32 * (dstOff + j), 0x2000 + 32 * (dstOff + h1))] s s6 := fun a ha => by
      rw [hs6m a, hs5m a (fun r hr => by
        simp at hr; subst hr
        have h0 := ha _ (List.mem_cons_self ..); dsimp only at h0 ⊢; omega),
        hs4m a, hs3m a]
    have hdropEq : (subAuth ++ [topAuth]).drop 1 = subAuth.drop 1 ++ [topAuth] := by
      rw [List.drop_append_of_le_length (by omega)]
    have htakeEq : (subAuth.drop 1).take j = subAuth.drop 1 :=
      List.take_of_length_le (by simp [hsubLen, hjEq])
    rw [htakeEq] at hacc
    have hacc6 : NodeArrayAt s6 (ADDR_NARR + BitVec.ofNat 64 (32 * dstOff)) h1 ((subAuth ++ [topAuth]).drop 1) := by
      rw [hdropEq, show h1 = j + 1 by omega]
      refine nodeArrayAt_append
        (hacc.of_memEqOutside hs6m_s (by rw [hbaseN]; omega) (fun r hr => by simp at hr; subst hr; rw [hbaseN]; omega))
        (nodeArrayAt_singleton (by
          rw [BitVec.add_assoc, bv_ofNat_add, show 32 * dstOff + 32 * j = 32 * (dstOff + j) by omega]
          exact ⟨(hs6m _).trans hs5nd.1, (hs6m _).trans hs5nd.2.1, (hs6m _).trans hs5nd.2.2⟩))
    refine ⟨_, s6, ((((hstTop.trans hstL1).trans hstSel).trans hjal).trans hstCp).trans hstBk,
      by dsimp only [ghsCaTopSym.res, ghsCaLast1Sym.res, ghsCaBackSym.res]; omega,
      ?_, ?_, hs6m_s, hacc6⟩
    · rw [SymState.toState_pc]; dsimp only [ghsCaBackSym.res]
      rw [sgEval_ite_false (by dsimp only [CmpOp.eval, E.eval]; rw [hs5_9]; decide)]
      dsimp only [E.eval]; exact bv_reloc_off SG_PC_ht_sign 0x238#64 0x1004#64 0x23c#64 (by decide)
    · intro r hr
      have h31 : r ≠ .x31 := by revert hr; cases r <;> decide
      have h5' : r ≠ .x5 := by revert hr; cases r <;> decide
      have h9' : r ≠ .x9 := by revert hr; cases r <;> decide
      have hcp : r ∉ [.x1, .x5, .x6, .x10, .x11, .x12] := by revert hr; cases r <;> decide
      rw [hs6pr r (by simp), hs5pr r hcp]; dsimp only [s4]
      rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ h31.symm,
        hs3pr r (by simp [h5']), hs2pr r (by simp [h5']), hs1pr r (by simp [h9'])]
  | succ k' ih =>
    intro hkLt s j hpc hsp h5 h6 h9 h18 h22 hauth hcur hacc
    have hjLt : 1 + j < h1 := by omega
    have hdec : BitVec.ofNat 64 (k' + 1 + 1) + 0xffffffffffffffff#64 = BitVec.ofNat 64 (k' + 1) := by
      have hm1 : (0xffffffffffffffff#64 : Word).toNat = 2 ^ 64 - 1 := rfl
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, hm1, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]; omega
    have hne0 : BitVec.ofNat 64 (k' + 1) ≠ 0#64 := by
      intro h; have := congrArg BitVec.toNat h; rw [bv_ofNat_toNat_of_lt (by omega)] at this; simp at this
    have hstTop := symRun_reloc ghsCaTopSym ghsIndepCaTop (CodeAt.sub hc.hs 136 2 (by decide)) s hpc (by trivial)
    set s1 := ghsCaTopSym.res.st.toState s (ghsCaTopSym.res.pc.eval s + ((SG_PC_ht_sign + 0x220#64) - 0x1000#64))
    have hs1pc : s1.pc = SG_PC_ht_sign + 0x234#64 := by
      rw [SymState.toState_pc]; dsimp only [ghsCaTopSym.res]
      rw [sgEval_ite_true (by dsimp only [CmpOp.eval, E.eval, BinOp.eval]; rw [h9, hdec]; simp [hne0])]
      dsimp only [E.eval]; exact bv_reloc_off SG_PC_ht_sign 0x220#64 0x1014#64 0x234#64 (by decide)
    have hs1_9 : s1.getReg .x9 = BitVec.ofNat 64 (k' + 1) := by
      simp only [s1, SymState.toState_getReg, ghsCaTopSym.res, RegFile.get, E.eval, BinOp.eval, h9, hdec]
    have hs1pr : RegsPreserved [.x9] s s1 := regsPreserved_of_sym ghsPresCaTop s _
    have hs1m : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil ghsMemCaTop s _
    have hsrcN : (ADDR_SG_AUTH + BitVec.ofNat 64 (32 * (1 + j))).toNat = 0x5c600 + 32 * (1 + j) :=
      ghs_auth_toNat (1 + j) (by omega)
    have hdstN : (ADDR_NARR + BitVec.ofNat 64 (32 * (dstOff + j))).toNat = 0x2000 + 32 * (dstOff + j) :=
      ghs_narr_toNat (dstOff + j) (by omega)
    have hndSrc := hauth.2 (1 + j) hjLt
    have hjal := ghs_jal_t6 hc.hs 141 0x04400fef#32 0x44#21 rfl rfl s1 hs1pc
    set s2 := (s1.setReg .x31 (s1.pc + 4#64)).setPC (s1.pc + signExtend21 0x44#21)
    have hs2pc : s2.pc = SG_PC_ht_sign + 0x278#64 := by dsimp only [s2, MachineState.setPC]; rw [hs1pc]; decide
    have hs2_31 : s2.getReg .x31 = SG_PC_ht_sign + 0x238#64 := by
      dsimp only [s2]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hs1pc]; decide
    have hs2m : ∀ a, s2.getMem a = s.getMem a := fun a => by dsimp only [s2]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hs1m]
    obtain ⟨s3, hstCp, hs3pc, hs3_5, hs3_6, hs3pr, hs3m, hs3nd⟩ :=
      ghs_copyNode_spec hc.hts hc.hs (ADDR_SG_AUTH + BitVec.ofNat 64 (32 * (1 + j)))
        (ADDR_NARR + BitVec.ofNat 64 (32 * (dstOff + j))) (subAuth.getD (1 + j) 0)
        (by rw [hsrcN]; omega) (by rw [hsrcN]; omega) (by rw [hdstN]; omega) (by rw [hdstN]; omega)
        s2 hs2pc
        (by dsimp only [s2]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs1pr .x5 (by decide), h5])
        (by dsimp only [s2]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs1pr .x6 (by decide), h6])
        ⟨(hs2m _).trans hndSrc.1, (hs2m _).trans hndSrc.2.1, (hs2m _).trans hndSrc.2.2⟩
    have hs3pc' : s3.pc = SG_PC_ht_sign + 0x238#64 := by rw [hs3pc, hs2_31]; decide
    have hs3_9 : s3.getReg .x9 = BitVec.ofNat 64 (k' + 1) := by
      rw [hs3pr .x9 (by decide)]; dsimp only [s2]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs1_9]
    have hstBk := symRun_reloc ghsCaBackSym ghsIndepCaBack (CodeAt.sub hc.hs 142 1 (by decide)) s3 hs3pc' (by trivial)
    set s4 := ghsCaBackSym.res.st.toState s3 (ghsCaBackSym.res.pc.eval s3 + ((SG_PC_ht_sign + 0x238#64) - 0x1000#64))
    have hs4pc : s4.pc = SG_PC_ht_sign + 0x220#64 := by
      rw [SymState.toState_pc]; dsimp only [ghsCaBackSym.res]
      rw [sgEval_ite_true (by dsimp only [CmpOp.eval, E.eval]; rw [hs3_9]; simp [hne0])]
      dsimp only [E.eval]; exact bv_reloc_off SG_PC_ht_sign 0x238#64 0xfe8#64 0x220#64 (by decide)
    have hs4pr : RegsPreserved [] s3 s4 := regsPreserved_of_sym ghsPresCaBack s3 _
    have hs4m : ∀ a, s4.getMem a = s3.getMem a := SymState.memEq_of_nil ghsMemCaBack s3 _
    have hs4m_s : MemEqOutside [(0x2000 + 32 * (dstOff + j), 0x2000 + 32 * (dstOff + j) + 24)] s s4 := fun a ha => by
      rw [hs4m a, hs3m a (by simpa [hdstN] using ha), hs2m a]
    have hs4pr_s : RegsPreserved [.x1, .x5, .x6, .x9, .x10, .x11, .x12, .x31] s s4 := fun r hr => by
      have h31 : r ≠ .x31 := by revert hr; cases r <;> decide
      have h9' : r ≠ .x9 := by revert hr; cases r <;> decide
      have hcp : r ∉ [.x1, .x5, .x6, .x10, .x11, .x12] := by revert hr; cases r <;> decide
      rw [hs4pr r (by simp), hs3pr r hcp]; dsimp only [s2]
      rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ h31.symm, hs1pr r (by simp [h9'])]
    have hjNext : h1 - 1 - k' = j + 1 := by omega
    have htakeEq : (subAuth.drop 1).take (j + 1) = (subAuth.drop 1).take j ++ [subAuth.getD (1 + j) 0] := by
      rw [List.take_succ_eq_append_getElem (by simp [hsubLen]; omega)]
      congr 1; simp [List.getD_eq_getElem?_getD, show subAuth[1 + j]? = some subAuth[1 + j] from List.getElem?_eq_getElem (by omega), Nat.add_comm]
    have hacc4 : NodeArrayAt s4 (ADDR_NARR + BitVec.ofNat 64 (32 * dstOff)) (j + 1) ((subAuth.drop 1).take (j + 1)) := by
      rw [htakeEq]
      refine nodeArrayAt_append
        (hacc.of_memEqOutside hs4m_s (by rw [hbaseN]; omega) (fun r hr => by simp at hr; subst hr; rw [hbaseN]; omega))
        (nodeArrayAt_singleton (by
          rw [BitVec.add_assoc, bv_ofNat_add, show 32 * dstOff + 32 * j = 32 * (dstOff + j) by omega]
          exact ⟨(hs4m _).trans hs3nd.1, (hs4m _).trans hs3nd.2.1, (hs4m _).trans hs3nd.2.2⟩))
    have hspOff : ∀ off : Nat, off ≤ 48 → (sp176 + BitVec.ofNat 64 off).toNat = sp176.toNat + off := fun off ho => by
      rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    have hspOut : ∀ off : Nat, off ≤ 48 → ∀ r ∈ [(0x2000 + 32 * (dstOff + j), 0x2000 + 32 * (dstOff + j) + 24)],
        (sp176 + BitVec.ofNat 64 off).toNat < r.1 ∨ r.2 ≤ (sp176 + BitVec.ofNat 64 off).toNat := fun off ho r hr => by
      simp at hr; subst hr; right; rw [hspOff off ho]; omega
    have h40 : sp176 + 32#64 + 8#64 = sp176 + 40#64 := by bv_omega
    have h48 : sp176 + 32#64 + 16#64 = sp176 + 48#64 := by bv_omega
    have hcur4 : ghsCurPair s4 sp176 lTop rTop :=
      ⟨⟨(hs4m_s _ (hspOut 32 (by omega))).trans hcur.1.1,
        by rw [h40]; exact (hs4m_s _ (hspOut 40 (by omega))).trans (by rw [← h40]; exact hcur.1.2.1),
        by rw [h48]; exact (hs4m_s _ (hspOut 48 (by omega))).trans (by rw [← h48]; exact hcur.1.2.2)⟩,
       ⟨(hs4m_s sp176 (by simpa using hspOut 0 (by omega))).trans hcur.2.1,
        (hs4m_s _ (hspOut 8 (by omega))).trans hcur.2.2.1,
        (hs4m_s _ (hspOut 16 (by omega))).trans hcur.2.2.2⟩⟩
    obtain ⟨stR, t, hstR, hstRLe, htpc, htpr, htm, htArr⟩ :=
      ih (by omega) s4 hs4pc ((hs4pr_s .x2 (by decide)).trans hsp)
        (by rw [hs4pr .x5 (by simp), hs3_5, BitVec.add_assoc, bv_ofNat_add, hjNext, show 32 * (1 + j) + 32 = 32 * (1 + (j + 1)) by omega])
        (by rw [hs4pr .x6 (by simp), hs3_6, BitVec.add_assoc, bv_ofNat_add, hjNext, show 32 * (dstOff + j) + 32 = 32 * (dstOff + (j + 1)) by omega])
        ((hs4pr .x9 (by simp)).trans hs3_9)
        ((hs4pr_s .x18 (by decide)).trans h18) ((hs4pr_s .x22 (by decide)).trans h22)
        (hauth.of_memEqOutside hs4m_s (by simp [ADDR_SG_AUTH]; omega) (fun r hr => by simp at hr; subst hr; left; simp [ADDR_SG_AUTH]; omega))
        hcur4 (by rw [hjNext]; exact hacc4)
    refine ⟨_, t, (((hstTop.trans hjal).trans hstCp).trans hstBk).trans hstR,
      by dsimp only [ghsCaTopSym.res, ghsCaBackSym.res]; omega, htpc, hs4pr_s.sgComp htpr, ?_, htArr⟩
    rw [hjNext] at htm
    exact (hs4m_s.sgWeaken (fun r hr => by simp at hr; subst hr; exact ⟨_, List.mem_cons_self .., le_rfl, by omega⟩)).trans
      (htm.sgWeaken (fun r hr => by simp at hr; subst hr; exact ⟨_, List.mem_cons_self .., by omega, le_rfl⟩))

theorem ghs_auth_l012_spec {image : Image} (hc : GolfHtSignCode image)
    (ly lf : Nat) (subAuth : List Node) (lTop rTop : Node) (sp176 : Word)
    (hly : ly < 3) (hlf : lf < 2 ^ htHeight ly)
    (hsubLen : subAuth.length = htHeight ly - 1)
    (hsp8 : sp176.toNat % 8 = 0) (hspLo : 0x100000 ≤ sp176.toNat) (hspHi : sp176.toNat + 176 ≤ RODATA_LO)
    (s : MachineState) (hpc : s.pc = SG_PC_ht_sign + 0x208#64)
    (hro : RodataAt s) (hsp : s.getReg .x2 = sp176)
    (h9 : s.getReg .x9 = BitVec.ofNat 64 (htHeight ly - 1))
    (h18 : s.getReg .x18 = BitVec.ofNat 64 (2 ^ (htHeight ly - 1)))
    (h20 : s.getReg .x20 = BitVec.ofNat 64 ly)
    (h22 : s.getReg .x22 = BitVec.ofNat 64 lf)
    (h25 : s.getReg .x25 = BitVec.ofNat 64 (htL ly))
    (h27 : s.getReg .x27 = DATA_BASE + BitVec.ofNat 64 (128 * ly))
    (h30 : s.getReg .x30 = ADDR_NARR)
    (hauth : NodeArrayAt s ADDR_SG_AUTH (htHeight ly - 1) subAuth)
    (hcur : ghsCurPair s sp176 lTop rTop) :
    let layerAuth := subAuth ++ [if lf < 2 ^ (htHeight ly - 1) then rTop else lTop]
    ∃ st t,
      Steps image s st st t ∧
      st ≤ 180 ∧
      t.pc = SG_PC_ht_sign + 0x60#64 ∧
      t.getReg .x20 = BitVec.ofNat 64 (ly + 1) ∧
      t.getReg .x27 = DATA_BASE + BitVec.ofNat 64 (128 * (ly + 1)) ∧
      RegsPreserved [.x1, .x5, .x6, .x9, .x10, .x11, .x12, .x20, .x27, .x31] s t ∧
      MemEqOutside [(0x2000 + 32 * htMerkleNarrOff ly, 0x2000 + 32 * (htMerkleNarrOff ly + htHeight ly - 1))] s t ∧
      NodeArrayAt t (ADDR_NARR + BitVec.ofNat 64 (32 * htMerkleNarrOff ly)) (htHeight ly - 1) (layerAuth.drop 1) := by
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  have hroLo : RODATA_LO = 0xfffbf0 := rfl
  set h1 := htHeight ly - 1
  set half := 2 ^ h1
  have hh1 : 2 ≤ h1 ∧ h1 ≤ 9 ∧ half < 2 ^ 10 ∧ 2 ^ htHeight ly ≤ 2 ^ 10 := by
    rcases (show ly = 0 ∨ ly = 1 ∨ ly = 2 by omega) with rfl | rfl | rfl <;> decide
  have hdst : htMerkleNarrOff ly + h1 ≤ 180 := by
    rcases (show ly = 0 ∨ ly = 1 ∨ ly = 2 by omega) with rfl | rfl | rfl <;> decide
  have hmeta := hro.htMeta ly (by omega)
  have hm120 : (DATA_BASE + BitVec.ofNat 64 (128 * ly) + 120#64).toNat = RODATA_LO + 128 * ly + 120 := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, DATA_BASE, RODATA_LO]; omega
  have hstCom := symRun_reloc ghsAuthComSym ghsIndepAuthCom (CodeAt.sub hc.hs 130 4 (by decide)) s hpc
    (by simp only [Result.obligs, Oblig.all, ghsAuthComSym.res, Oblig.holds, Addr.eval, E.eval, h27]
        exact bgsAccessValid8 (by rw [hm120]; omega) (by rw [hm120]; omega))
  set s1 := ghsAuthComSym.res.st.toState s (ghsAuthComSym.res.pc.eval s + ((SG_PC_ht_sign + 0x208#64) - 0x1000#64))
  have hs1pc : s1.pc = SG_PC_ht_sign + 0x218#64 := by
    rw [SymState.toState_pc]; dsimp only [ghsAuthComSym.res]
    rw [sgEval_ite_false (by dsimp only [CmpOp.eval, E.eval]; rw [h25, h9]; exact ghs_l012_h_lt_htL ly hly)]
    dsimp only [E.eval]; exact bv_reloc_off SG_PC_ht_sign 0x208#64 0x1010#64 0x218#64 (by decide)
  have hs1pr : RegsPreserved [.x5, .x6] s s1 := regsPreserved_of_sym ghsPresAuthCom s _
  have hs1m : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil ghsMemAuthCom s _
  have hs1_6 : s1.getReg .x6 = ADDR_NARR + BitVec.ofNat 64 (32 * (htMerkleNarrOff ly + 0)) := by
    simp only [s1, SymState.toState_getReg, ghsAuthComSym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval,
      h27, h30, hmeta.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, ADDR_NARR, Nat.shiftLeft_eq]
    rw [show 2 ^ (5 % 2 ^ 64 % 64) = 32 from rfl]; omega
  have hstCi := symRun_reloc ghsCaInitSym ghsIndepCaInit (CodeAt.sub hc.hs 134 2 (by decide)) s1 hs1pc (by trivial)
  set s2 := ghsCaInitSym.res.st.toState s1 (ghsCaInitSym.res.pc.eval s1 + ((SG_PC_ht_sign + 0x218#64) - 0x1000#64))
  have hs2pc : s2.pc = SG_PC_ht_sign + 0x220#64 := by
    rw [SymState.toState_pc]; dsimp only [ghsCaInitSym.res, E.eval]
    exact bv_reloc_off SG_PC_ht_sign 0x218#64 0x1008#64 0x220#64 (by decide)
  have hs2pr : RegsPreserved [.x5] s1 s2 := regsPreserved_of_sym ghsPresCaInit s1 _
  have hs2m : ∀ a, s2.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil ghsMemCaInit s1 _ a).trans (hs1m a)
  obtain ⟨stL, s3, hstL, hstLLe, hs3pc, hs3pr, hs3m, hs3Arr⟩ :=
    ghs_ca_loop hc h1 (htMerkleNarrOff ly) lf half subAuth lTop rTop sp176 ⟨hh1.1, hh1.2.1⟩ hdst hsubLen
      (by omega) hh1.2.2.1 hsp8 hspLo hspHi (h1 - 1) (by omega) s2 hs2pc
      ((hs2pr .x2 (by decide)).trans ((hs1pr .x2 (by decide)).trans hsp))
      (by simp only [s2, SymState.toState_getReg, ghsCaInitSym.res, RegFile.get, E.eval, BinOp.eval]
          rw [show h1 - 1 - (h1 - 1) = 0 by omega]; decide)
      (by rw [show h1 - 1 - (h1 - 1) = 0 by omega]; exact (hs2pr .x6 (by decide)).trans hs1_6)
      (by rw [show h1 - 1 + 1 = h1 by omega]; exact (hs2pr .x9 (by decide)).trans ((hs1pr .x9 (by decide)).trans h9))
      ((hs2pr .x18 (by decide)).trans ((hs1pr .x18 (by decide)).trans h18))
      ((hs2pr .x22 (by decide)).trans ((hs1pr .x22 (by decide)).trans h22))
      (hauth.of_memEqOutside (ranges := []) (fun a _ => hs2m a) (by simp [ADDR_SG_AUTH]; omega) (by simp))
      ⟨⟨(hs2m _).trans hcur.1.1, (hs2m _).trans hcur.1.2.1, (hs2m _).trans hcur.1.2.2⟩,
       ⟨(hs2m _).trans hcur.2.1, (hs2m _).trans hcur.2.2.1, (hs2m _).trans hcur.2.2.2⟩⟩
      (by rw [show h1 - 1 - (h1 - 1) = 0 by omega]; exact ⟨rfl, fun j hj => by omega⟩)
  have hstNx := symRun_reloc ghsLoopNextSym ghsIndepLoopNext (CodeAt.sub hc.hs 143 2 (by decide)) s3 hs3pc (by trivial)
  set s4 := ghsLoopNextSym.res.st.toState s3 (ghsLoopNextSym.res.pc.eval s3 + ((SG_PC_ht_sign + 0x23c#64) - 0x1000#64))
  have hs4pc : s4.pc = SG_PC_ht_sign + BitVec.ofNat 64 (4 * 145) := by
    rw [SymState.toState_pc]; dsimp only [ghsLoopNextSym.res, E.eval]
    exact bv_reloc_off SG_PC_ht_sign 0x23c#64 0x1008#64 (BitVec.ofNat 64 (4 * 145)) (by decide)
  have hj := hts_j hc.hs 145 0xe1dff06f#32 0x1ffe1c#21 rfl rfl s4 hs4pc
  have hs4pr : RegsPreserved [.x20, .x27] s3 s4 := regsPreserved_of_sym ghsPresLoopNext s3 _
  have hs4m : ∀ a, s4.getMem a = s3.getMem a := SymState.memEq_of_nil ghsMemLoopNext s3 _
  have hs3_20 : s3.getReg .x20 = BitVec.ofNat 64 ly :=
    (hs3pr .x20 (by decide)).trans ((hs2pr .x20 (by decide)).trans ((hs1pr .x20 (by decide)).trans h20))
  have hs3_27 : s3.getReg .x27 = DATA_BASE + BitVec.ofNat 64 (128 * ly) :=
    (hs3pr .x27 (by decide)).trans ((hs2pr .x27 (by decide)).trans ((hs1pr .x27 (by decide)).trans h27))
  refine ⟨_, s4.setPC (s4.pc + signExtend21 0x1ffe1c#21),
    (((hstCom.trans hstCi).trans hstL).trans hstNx).trans hj,
    by dsimp only [ghsAuthComSym.res, ghsCaInitSym.res, ghsLoopNextSym.res]; omega,
    by dsimp only [MachineState.setPC]; rw [hs4pc]; decide,
    by simp only [MachineState.getReg_setPC, s4, SymState.toState_getReg, ghsLoopNextSym.res, RegFile.get, E.eval, BinOp.eval, hs3_20]
       apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega,
    by simp only [MachineState.getReg_setPC, s4, SymState.toState_getReg, ghsLoopNextSym.res, RegFile.get, E.eval, BinOp.eval, hs3_27]
       rw [BitVec.add_assoc, bv_ofNat_add, show 128 * ly + 128 = 128 * (ly + 1) by omega],
    fun r hr => by
      rw [MachineState.getReg_setPC, hs4pr r (by revert hr; cases r <;> decide),
        hs3pr r (by revert hr; cases r <;> decide), hs2pr r (by revert hr; cases r <;> decide),
        hs1pr r (by revert hr; cases r <;> decide)],
    fun a ha => by
      rw [MachineState.getMem_setPC, hs4m a, hs3m a (fun r hr => by
        simp at hr; subst hr
        have h0 := ha _ (List.mem_cons_self ..); dsimp only at h0 ⊢; omega), hs2m a],
    hs3Arr.of_memEqOutside (ranges := []) (fun a _ => by rw [MachineState.getMem_setPC, hs4m a]) (by rw [ghs_narr_toNat _ (by omega)]; omega) (by simp)⟩

/-! ### Part 3: `ghs_auth_l3_spec` (`130..133`, `146..155`) -/

private theorem ghs_l3_auth_loop {image : Image} (hc : GolfHtSignCode image)
    (l3Heap : L3Heap) (lf : Nat) (hlf : lf < 512) :
    ∀ (k : Nat), k < 7 →
      ∀ (s : MachineState),
        let j := 6 - k
        s.pc = SG_PC_ht_sign + 0x254#64 →
        L3HeapInMem s l3Heap →
        s.getReg .x6  = ADDR_NARR + BitVec.ofNat 64 (32 * (164 + j)) →
        s.getReg .x7  = BitVec.ofNat 64 (2 ^ (8 - j) + lf / 2 ^ (1 + j)) →
        s.getReg .x20 = 3#64 →
        s.getReg .x29 = ADDR_L3_HEAP →
        NodeArrayAt s (ADDR_NARR + BitVec.ofNat 64 (32 * 164)) j ((l3Heap.authMid lf).take j) →
        ∃ t : MachineState,
          Steps image s (17 * (k + 1)) (17 * (k + 1)) t ∧
          t.pc = SG_PC_ht_sign + 0x26c#64 ∧
          RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x31] s t ∧
          MemEqOutside [(0x2000 + 32 * (164 + j), 0x2000 + 32 * 171)] s t ∧
          NodeArrayAt t (ADDR_NARR + BitVec.ofNat 64 (32 * 164)) 7 (l3Heap.authMid lf) := by
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  intro k
  induction k with
  | zero =>
    intro _ s j hpc hl3 h6 h7 h20 h29 hacc
    have hidx_xor : (4 + lf / 128) ^^^ 1 = 4 + ((lf / 128) ^^^ 1) := by
      rcases (show lf / 128 = 0 ∨ lf / 128 = 1 ∨ lf / 128 = 2 ∨ lf / 128 = 3 by omega) with h | h | h | h <;> rw [h] <;> decide
    have hidx_lt : 4 + ((lf / 128) ^^^ 1) < 8 := by
      rcases (show lf / 128 = 0 ∨ lf / 128 = 1 ∨ lf / 128 = 2 ∨ lf / 128 = 3 by omega) with h | h | h | h <;> rw [h] <;> decide
    have hsrcEq : ADDR_L3_HEAP + (BitVec.ofNat 64 ((4 + lf / 128) ^^^ 1) <<< 5) =
        ADDR_L3_HEAP + BitVec.ofNat 64 (32 * (2 ^ (9 - 7) + ((lf / 2 ^ 7) ^^^ 1))) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, ADDR_L3_HEAP, Nat.shiftLeft_eq]
      rw [show (2 ^ (9 - 7) : Nat) = 4 from rfl, show (2 ^ 7 : Nat) = 128 from rfl, hidx_xor]; omega
    have hsrcN : (ADDR_L3_HEAP + BitVec.ofNat 64 (32 * (2 ^ (9 - 7) + ((lf / 2 ^ 7) ^^^ 1)))).toNat =
        0x50000 + 32 * (4 + ((lf / 128) ^^^ 1)) := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_L3_HEAP]
      rw [show (2 ^ (9 - 7) : Nat) = 4 from rfl, show (2 ^ 7 : Nat) = 128 from rfl]; omega
    have hdstN : (ADDR_NARR + BitVec.ofNat 64 (32 * (164 + 6))).toNat = 0x2000 + 32 * 170 := by decide
    have hstPre := symRun_reloc ghsL3APreSym ghsIndepL3APre (CodeAt.sub hc.hs 149 3 (by decide)) s hpc (by trivial)
    set s1 := ghsL3APreSym.res.st.toState s (ghsL3APreSym.res.pc.eval s + ((SG_PC_ht_sign + 0x254#64) - 0x1000#64))
    have hs1pc : s1.pc = SG_PC_ht_sign + 0x260#64 := by
      rw [SymState.toState_pc]; dsimp only [ghsL3APreSym.res, E.eval]
      exact bv_reloc_off SG_PC_ht_sign 0x254#64 0x100c#64 0x260#64 (by decide)
    have hs1pr : RegsPreserved [.x5] s s1 := regsPreserved_of_sym ghsPresL3APre s _
    have hs1m : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil ghsMemL3APre s _
    have hs1_5 : s1.getReg .x5 = ADDR_L3_HEAP + BitVec.ofNat 64 (32 * (2 ^ (9 - 7) + ((lf / 2 ^ 7) ^^^ 1))) := by
      simp only [s1, SymState.toState_getReg, ghsL3APreSym.res, RegFile.get, E.eval, BinOp.eval, h7, h29]
      rw [show (5#64 : Word).toNat % 64 = 5 from rfl, show 8 - j = 2 from rfl, show 1 + j = 7 from rfl,
        show (2 ^ 2 : Nat) = 4 from rfl, show (2 ^ 7 : Nat) = 128 from rfl, ghs_bv_xor_one]
      exact hsrcEq
    have hndSrc := (hl3.2 7 (by decide)).2 ((lf / 2 ^ 7) ^^^ 1) (by
      rw [show (2 ^ (9 - 7) : Nat) = 4 from rfl, show (2 ^ 7 : Nat) = 128 from rfl]; omega)
    have hjal := ghs_jal_t6 hc.hs 152 0x01800fef#32 0x18#21 rfl rfl s1 hs1pc
    set s2 := (s1.setReg .x31 (s1.pc + 4#64)).setPC (s1.pc + signExtend21 0x18#21)
    have hs2pc : s2.pc = SG_PC_ht_sign + 0x278#64 := by dsimp only [s2, MachineState.setPC]; rw [hs1pc]; decide
    have hs2_31 : s2.getReg .x31 = SG_PC_ht_sign + 0x264#64 := by
      dsimp only [s2]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hs1pc]; decide
    have hs2m : ∀ a, s2.getMem a = s.getMem a := fun a => by dsimp only [s2]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hs1m]
    obtain ⟨s3, hstCp, hs3pc, _, _, hs3pr, hs3m, hs3nd⟩ :=
      ghs_copyNode_spec hc.hts hc.hs _ (ADDR_NARR + BitVec.ofNat 64 (32 * (164 + 6))) _
        (by rw [hsrcN]; omega) (by rw [hsrcN]; omega) (by decide) (by decide) s2 hs2pc
        (by dsimp only [s2]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs1_5])
        (by dsimp only [s2]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs1pr .x6 (by decide), h6])
        ⟨(hs2m _).trans hndSrc.1, (hs2m _).trans hndSrc.2.1, (hs2m _).trans hndSrc.2.2⟩
    have hs3pc' : s3.pc = SG_PC_ht_sign + 0x264#64 := by rw [hs3pc, hs2_31]; decide
    have hs3_7 : s3.getReg .x7 = BitVec.ofNat 64 (4 + lf / 128) := by
      rw [hs3pr .x7 (by decide)]; dsimp only [s2]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
        hs1pr .x7 (by decide), h7]; rfl
    have hs3_20 : s3.getReg .x20 = 3#64 := by
      rw [hs3pr .x20 (by decide)]; dsimp only [s2]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
        hs1pr .x20 (by decide), h20]
    have hstNxt := symRun_reloc ghsL3ANxtSym ghsIndepL3ANxt (CodeAt.sub hc.hs 153 2 (by decide)) s3 hs3pc' (by trivial)
    set s4 := ghsL3ANxtSym.res.st.toState s3 (ghsL3ANxtSym.res.pc.eval s3 + ((SG_PC_ht_sign + 0x264#64) - 0x1000#64))
    have hs4pr : RegsPreserved [.x7] s3 s4 := regsPreserved_of_sym ghsPresL3ANxt s3 _
    have hs4m : ∀ a, s4.getMem a = s3.getMem a := SymState.memEq_of_nil ghsMemL3ANxt s3 _
    have hsrli : BitVec.ofNat 64 (4 + lf / 128) >>> ((1#64 : Word).toNat % 64) = BitVec.ofNat 64 (2 + lf / 256) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
      rw [show 2 ^ (1 % 2 ^ 64 % 64) = 2 from rfl]; omega
    have hs4m_s : MemEqOutside [(0x2000 + 32 * (164 + 6), 0x2000 + 32 * 171)] s s4 := fun a ha => by
      rw [hs4m a, hs3m a (fun r hr => by simp at hr; subst hr; have h0 := ha _ (List.mem_cons_self ..); dsimp only at h0 ⊢; omega), hs2m a]
    have htakeEq : l3Heap.authMid lf = (l3Heap.authMid lf).take 6 ++ [(l3Heap.level 7).getD ((lf / 2 ^ 7) ^^^ 1) 0] := by
      have h7eq : (l3Heap.authMid lf).take 7 = l3Heap.authMid lf := List.take_of_length_le (by simp [L3Heap.authMid])
      rw [← h7eq, List.take_succ_eq_append_getElem (by simp [L3Heap.authMid])]
      simp [L3Heap.authMid]
    refine ⟨s4, Steps.of_eq (((hstPre.trans hjal).trans hstCp).trans hstNxt)
      (by simp [ghsL3APreSym.res, ghsL3ANxtSym.res]) (by simp [ghsL3APreSym.res, ghsL3ANxtSym.res]),
      ?_, ?_, hs4m_s, ?_⟩
    · rw [SymState.toState_pc]; dsimp only [ghsL3ANxtSym.res]
      rw [sgEval_ite_false (by
        dsimp only [CmpOp.eval, E.eval, BinOp.eval]; rw [hs3_7, hs3_20, hsrli]
        simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_false_iff_not]; omega)]
      dsimp only [E.eval]; exact bv_reloc_off SG_PC_ht_sign 0x264#64 0x1008#64 0x26c#64 (by decide)
    · intro r hr
      have h31 : r ≠ .x31 := by revert hr; cases r <;> decide
      have h7' : r ≠ .x7 := by revert hr; cases r <;> decide
      have h5' : r ≠ .x5 := by revert hr; cases r <;> decide
      have hcp : r ∉ [.x1, .x5, .x6, .x10, .x11, .x12] := by revert hr; cases r <;> decide
      rw [hs4pr r (by simp [h7']), hs3pr r hcp]; dsimp only [s2]
      rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ h31.symm, hs1pr r (by simp [h5'])]
    · rw [htakeEq]
      exact nodeArrayAt_append
        (hacc.of_memEqOutside hs4m_s (by simp [ADDR_NARR]; omega) (fun r hr => by simp at hr; subst hr; right; simp [ADDR_NARR]; omega))
        (nodeArrayAt_singleton (by
          rw [BitVec.add_assoc, bv_ofNat_add, show 32 * 164 + 32 * 6 = 32 * (164 + 6) by omega]
          exact ⟨(hs4m _).trans hs3nd.1, (hs4m _).trans hs3nd.2.1, (hs4m _).trans hs3nd.2.2⟩))
  | succ k' ih =>
    intro hkLt s j hpc hl3 h6 h7 h20 h29 hacc
    set lv := j + 1
    have hj6 : j < 6 := by omega
    have hpow_eq : 8 - j = 9 - lv := by omega
    have hdiv_lt : lf / 2 ^ lv < 2 ^ (9 - lv) := by
      apply Nat.div_lt_of_lt_mul; rw [← pow_add, show lv + (9 - lv) = 9 by omega]; exact hlf
    have hpow_even : 2 ^ (9 - lv) = 2 * 2 ^ (8 - lv) := by rw [← Nat.pow_succ']; congr 1; omega
    have hidx_xor : (2 ^ (9 - lv) + lf / 2 ^ lv) ^^^ 1 = 2 ^ (9 - lv) + ((lf / 2 ^ lv) ^^^ 1) := by
      apply Nat.eq_of_testBit_eq; intro b
      cases b with
      | zero =>
        rw [Nat.testBit_xor, hpow_even, Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero,
          Nat.mul_add_mod, Nat.mul_add_mod, ← Nat.testBit_zero, ← Nat.testBit_zero, ← Nat.testBit_zero, ← Nat.testBit_xor]
      | succ b' =>
        have h1 : (1 : Nat).testBit (b' + 1) = false := Nat.testBit_lt_two_pow (Nat.one_lt_two_pow (by omega))
        have hdiv1 : (lf / 2 ^ lv ^^^ 1) / 2 = (lf / 2 ^ lv) / 2 := by
          apply Nat.eq_of_testBit_eq; intro m
          rw [← Nat.testBit_succ, ← Nat.testBit_succ, Nat.testBit_xor,
            Nat.testBit_lt_two_pow (Nat.one_lt_two_pow (by omega) : 1 < 2 ^ (m + 1)), Bool.xor_false]
        rw [Nat.testBit_xor, h1, Bool.xor_false, Nat.testBit_succ, Nat.testBit_succ,
          hpow_even, Nat.mul_add_div (by decide), Nat.mul_add_div (by decide), hdiv1]
    have hpow_le256 : 2 ^ (9 - lv) ≤ 256 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 9 - lv ≤ 8)
    have hxor_lt : (lf / 2 ^ lv) ^^^ 1 < 2 ^ (9 - lv) := by rw [hpow_even] at hdiv_lt ⊢; exact ghs_xor_one_lt_even hdiv_lt
    have hidx_lt512 : 2 ^ (9 - lv) + ((lf / 2 ^ lv) ^^^ 1) < 512 := by omega
    have hsrcN : (ADDR_L3_HEAP + BitVec.ofNat 64 (32 * (2 ^ (9 - lv) + ((lf / 2 ^ lv) ^^^ 1)))).toNat =
        0x50000 + 32 * (2 ^ (9 - lv) + ((lf / 2 ^ lv) ^^^ 1)) := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_L3_HEAP]; omega
    have hdstN : (ADDR_NARR + BitVec.ofNat 64 (32 * (164 + j))).toNat = 0x2000 + 32 * (164 + j) :=
      ghs_narr_toNat (164 + j) (by omega)
    have hstPre := symRun_reloc ghsL3APreSym ghsIndepL3APre (CodeAt.sub hc.hs 149 3 (by decide)) s hpc (by trivial)
    set s1 := ghsL3APreSym.res.st.toState s (ghsL3APreSym.res.pc.eval s + ((SG_PC_ht_sign + 0x254#64) - 0x1000#64))
    have hs1pc : s1.pc = SG_PC_ht_sign + 0x260#64 := by
      rw [SymState.toState_pc]; dsimp only [ghsL3APreSym.res, E.eval]
      exact bv_reloc_off SG_PC_ht_sign 0x254#64 0x100c#64 0x260#64 (by decide)
    have hs1pr : RegsPreserved [.x5] s s1 := regsPreserved_of_sym ghsPresL3APre s _
    have hs1m : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil ghsMemL3APre s _
    have hs1_5 : s1.getReg .x5 = ADDR_L3_HEAP + BitVec.ofNat 64 (32 * (2 ^ (9 - lv) + ((lf / 2 ^ lv) ^^^ 1))) := by
      simp only [s1, SymState.toState_getReg, ghsL3APreSym.res, RegFile.get, E.eval, BinOp.eval, h7, h29]
      rw [show (5#64 : Word).toNat % 64 = 5 from rfl, hpow_eq, show 1 + j = lv by omega, ghs_bv_xor_one, hidx_xor]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, ADDR_L3_HEAP, Nat.shiftLeft_eq]; omega
    have hndSrc := (hl3.2 lv (by omega)).2 ((lf / 2 ^ lv) ^^^ 1) hxor_lt
    have hjal := ghs_jal_t6 hc.hs 152 0x01800fef#32 0x18#21 rfl rfl s1 hs1pc
    set s2 := (s1.setReg .x31 (s1.pc + 4#64)).setPC (s1.pc + signExtend21 0x18#21)
    have hs2pc : s2.pc = SG_PC_ht_sign + 0x278#64 := by dsimp only [s2, MachineState.setPC]; rw [hs1pc]; decide
    have hs2_31 : s2.getReg .x31 = SG_PC_ht_sign + 0x264#64 := by
      dsimp only [s2]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hs1pc]; decide
    have hs2m : ∀ a, s2.getMem a = s.getMem a := fun a => by dsimp only [s2]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hs1m]
    obtain ⟨s3, hstCp, hs3pc, _, hs3_6, hs3pr, hs3m, hs3nd⟩ :=
      ghs_copyNode_spec hc.hts hc.hs _ (ADDR_NARR + BitVec.ofNat 64 (32 * (164 + j))) _
        (by rw [hsrcN]; omega) (by rw [hsrcN]; omega) (by rw [hdstN]; omega) (by rw [hdstN]; omega) s2 hs2pc
        (by dsimp only [s2]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs1_5])
        (by dsimp only [s2]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs1pr .x6 (by decide), h6])
        ⟨(hs2m _).trans hndSrc.1, (hs2m _).trans hndSrc.2.1, (hs2m _).trans hndSrc.2.2⟩
    have hs3pc' : s3.pc = SG_PC_ht_sign + 0x264#64 := by rw [hs3pc, hs2_31]; decide
    have hs3_7 : s3.getReg .x7 = BitVec.ofNat 64 (2 ^ (9 - lv) + lf / 2 ^ lv) := by
      rw [hs3pr .x7 (by decide)]; dsimp only [s2]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
        hs1pr .x7 (by decide), h7, hpow_eq, show 1 + j = lv by omega]
    have hs3_20 : s3.getReg .x20 = 3#64 := by
      rw [hs3pr .x20 (by decide)]; dsimp only [s2]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
        hs1pr .x20 (by decide), h20]
    have hstNxt := symRun_reloc ghsL3ANxtSym ghsIndepL3ANxt (CodeAt.sub hc.hs 153 2 (by decide)) s3 hs3pc' (by trivial)
    set s4 := ghsL3ANxtSym.res.st.toState s3 (ghsL3ANxtSym.res.pc.eval s3 + ((SG_PC_ht_sign + 0x264#64) - 0x1000#64))
    have hs4pr : RegsPreserved [.x7] s3 s4 := regsPreserved_of_sym ghsPresL3ANxt s3 _
    have hs4m : ∀ a, s4.getMem a = s3.getMem a := SymState.memEq_of_nil ghsMemL3ANxt s3 _
    have hjNext : 6 - k' = j + 1 := by omega
    have hpow8_ge4 : 4 ≤ 2 ^ (8 - lv) := by
      have : 2 ^ 2 ≤ 2 ^ (8 - lv) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 ≤ 8 - lv)
      omega
    have hpow8_le128 : 2 ^ (8 - lv) ≤ 128 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 8 - lv ≤ 7)
    have hsrli : BitVec.ofNat 64 (2 ^ (9 - lv) + lf / 2 ^ lv) >>> ((1#64 : Word).toNat % 64) =
        BitVec.ofNat 64 (2 ^ (8 - (6 - k')) + lf / 2 ^ (1 + (6 - k'))) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight, show (1#64 : Word).toNat % 64 = 1 from rfl,
        bv_ofNat_toNat_of_lt (by omega), Nat.shiftRight_eq_div_pow, Nat.pow_one,
        hpow_even, Nat.mul_add_div (by decide), Nat.div_div_eq_div_mul, ← Nat.pow_succ,
        show 8 - (6 - k') = 8 - lv by omega, show 1 + (6 - k') = lv + 1 by omega,
        bv_ofNat_toNat_of_lt (by have := Nat.div_le_self lf (2 ^ (lv + 1)); omega)]
    have hs4pc : s4.pc = SG_PC_ht_sign + 0x254#64 := by
      rw [SymState.toState_pc]; dsimp only [ghsL3ANxtSym.res]
      rw [sgEval_ite_true (by
        have hle : 2 ^ (8 - (6 - k')) + lf / 2 ^ (1 + (6 - k')) < 2 ^ 64 := by
          rw [show 8 - (6 - k') = 8 - lv by omega]; have := Nat.div_le_self lf (2 ^ (1 + (6 - k'))); omega
        dsimp only [CmpOp.eval, E.eval, BinOp.eval]; rw [hs3_7, hs3_20, hsrli]
        simp only [BitVec.ult, show (3#64 : Word).toNat = 3 from rfl, bv_ofNat_toNat_of_lt hle, decide_eq_true_eq]
        rw [show 8 - (6 - k') = 8 - lv by omega]
        exact lt_of_lt_of_le (by omega) (Nat.le_add_right _ _))]
      dsimp only [E.eval]; exact bv_reloc_off SG_PC_ht_sign 0x264#64 0xff0#64 0x254#64 (by decide)
    have hs4m_s : MemEqOutside [(0x2000 + 32 * (164 + j), 0x2000 + 32 * (164 + j) + 24)] s s4 := fun a ha => by
      rw [hs4m a, hs3m a (by simpa [hdstN] using ha), hs2m a]
    have hs4pr_s : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x31] s s4 := fun r hr => by
      have h31 : r ≠ .x31 := by revert hr; cases r <;> decide
      have h7' : r ≠ .x7 := by revert hr; cases r <;> decide
      have h5' : r ≠ .x5 := by revert hr; cases r <;> decide
      have hcp : r ∉ [.x1, .x5, .x6, .x10, .x11, .x12] := by revert hr; cases r <;> decide
      rw [hs4pr r (by simp [h7']), hs3pr r hcp]; dsimp only [s2]
      rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ h31.symm, hs1pr r (by simp [h5'])]
    have htakeEq : (l3Heap.authMid lf).take (j + 1) = (l3Heap.authMid lf).take j ++ [(l3Heap.level lv).getD ((lf / 2 ^ lv) ^^^ 1) 0] := by
      rw [List.take_succ_eq_append_getElem (by simp [L3Heap.authMid]; omega)]; simp [L3Heap.authMid, lv]
    have hacc4 : NodeArrayAt s4 (ADDR_NARR + BitVec.ofNat 64 (32 * 164)) (j + 1) ((l3Heap.authMid lf).take (j + 1)) := by
      rw [htakeEq]
      refine nodeArrayAt_append
        (hacc.of_memEqOutside hs4m_s (by simp [ADDR_NARR]; omega) (fun r hr => by simp at hr; subst hr; right; simp [ADDR_NARR]; omega))
        (nodeArrayAt_singleton (by
          rw [BitVec.add_assoc, bv_ofNat_add, show 32 * 164 + 32 * j = 32 * (164 + j) by omega]
          exact ⟨(hs4m _).trans hs3nd.1, (hs4m _).trans hs3nd.2.1, (hs4m _).trans hs3nd.2.2⟩))
    have hl3_4 : L3HeapInMem s4 l3Heap := ⟨hl3.1, fun lv' hlv' => ⟨(hl3.2 lv' hlv').1, fun idx hidx =>
      ((hl3.2 lv' hlv').2 idx hidx).of_memEqOutside hs4m_s
        (fun r hr => by simp at hr; subst hr; right; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_L3_HEAP]; have : 2 ^ (9 - lv') ≤ 512 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 9 - lv' ≤ 9); omega)
        (fun r hr => by simp at hr; subst hr; right; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_L3_HEAP]; have : 2 ^ (9 - lv') ≤ 512 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 9 - lv' ≤ 9); omega)
        (fun r hr => by simp at hr; subst hr; right; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_L3_HEAP]; have : 2 ^ (9 - lv') ≤ 512 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 9 - lv' ≤ 9); omega)⟩⟩
    obtain ⟨t, hstR, htpc, htpr, htm, htArr⟩ :=
      ih (by omega) s4 hs4pc hl3_4
        (by rw [hs4pr .x6 (by decide), hs3_6, BitVec.add_assoc, bv_ofNat_add, hjNext, show 32 * (164 + j) + 32 = 32 * (164 + (j + 1)) by omega])
        (by simp only [s4, SymState.toState_getReg, ghsL3ANxtSym.res, RegFile.get, E.eval, BinOp.eval, hs3_7, hsrli])
        ((hs4pr_s .x20 (by decide)).trans h20) ((hs4pr_s .x29 (by decide)).trans h29)
        (by rw [hjNext]; exact hacc4)
    refine ⟨t, Steps.of_eq ((((hstPre.trans hjal).trans hstCp).trans hstNxt).trans hstR)
      (by simp [ghsL3APreSym.res, ghsL3ANxtSym.res]; omega) (by simp [ghsL3APreSym.res, ghsL3ANxtSym.res]; omega),
      htpc, hs4pr_s.sgComp htpr, ?_, htArr⟩
    rw [hjNext] at htm
    exact (hs4m_s.sgWeaken (fun r hr => by simp at hr; subst hr; exact ⟨_, List.mem_cons_self .., le_rfl, by omega⟩)).trans
      (htm.sgWeaken (fun r hr => by simp at hr; subst hr; exact ⟨_, List.mem_cons_self .., by omega, le_rfl⟩))

theorem ghs_auth_l3_spec {image : Image} (hc : GolfHtSignCode image)
    (l3Heap : L3Heap) (lf : Nat) (hlf : lf < 512)
    (s : MachineState) (hpc : s.pc = SG_PC_ht_sign + 0x208#64)
    (hro : RodataAt s) (hl3 : L3HeapInMem s l3Heap)
    (h9Gt : htL 3 < (s.getReg .x9).toNat)
    (h20 : s.getReg .x20 = 3#64)
    (h22 : s.getReg .x22 = BitVec.ofNat 64 lf)
    (h25 : s.getReg .x25 = 22#64)
    (h27 : s.getReg .x27 = DATA_BASE + BitVec.ofNat 64 (128 * 3))
    (h30 : s.getReg .x30 = ADDR_NARR) :
    ∃ t : MachineState,
      Steps image s 127 127 t ∧
      t.pc = SG_PC_ht_sign + 0x270#64 ∧
      t.getReg .x10 = 0xffffffffffffffff#64 ∧
      RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x29, .x31] s t ∧
      MemEqOutside [(0x2000 + 32 * 164, 0x2000 + 32 * 171)] s t ∧
      NodeArrayAt t (ADDR_NARR + BitVec.ofNat 64 (32 * 164)) 7 (l3Heap.authMid lf) := by
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  have hroLo : RODATA_LO = 0xfffbf0 := rfl
  have hmeta := hro.htMeta 3 (by decide)
  have hm120 : (DATA_BASE + BitVec.ofNat 64 (128 * 3) + 120#64).toNat = RODATA_LO + 128 * 3 + 120 := by decide
  have hstCom := symRun_reloc ghsAuthComSym ghsIndepAuthCom (CodeAt.sub hc.hs 130 4 (by decide)) s hpc
    (by simp only [Result.obligs, Oblig.all, ghsAuthComSym.res, Oblig.holds, Addr.eval, E.eval, h27]
        exact bgsAccessValid8 (by rw [hm120]; omega) (by rw [hm120]; omega))
  set s1 := ghsAuthComSym.res.st.toState s (ghsAuthComSym.res.pc.eval s + ((SG_PC_ht_sign + 0x208#64) - 0x1000#64))
  have hs1pc : s1.pc = SG_PC_ht_sign + 0x248#64 := by
    rw [SymState.toState_pc]; dsimp only [ghsAuthComSym.res]
    rw [sgEval_ite_true (by
      dsimp only [CmpOp.eval, E.eval]; rw [h25]
      simp only [BitVec.ult, decide_eq_true_eq]; change 22 < (s.getReg .x9).toNat; exact h9Gt)]
    dsimp only [E.eval]; exact bv_reloc_off SG_PC_ht_sign 0x208#64 0x1040#64 0x248#64 (by decide)
  have hs1pr : RegsPreserved [.x5, .x6] s s1 := regsPreserved_of_sym ghsPresAuthCom s _
  have hs1m : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil ghsMemAuthCom s _
  have hs1_6 : s1.getReg .x6 = ADDR_NARR + BitVec.ofNat 64 (32 * (164 + 0)) := by
    simp only [s1, SymState.toState_getReg, ghsAuthComSym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval,
      h27, h30, hmeta.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]; decide
  have hstI := symRun_reloc ghsL3AInitSym ghsIndepL3AInit (CodeAt.sub hc.hs 146 3 (by decide)) s1 hs1pc (by trivial)
  set s2 := ghsL3AInitSym.res.st.toState s1 (ghsL3AInitSym.res.pc.eval s1 + ((SG_PC_ht_sign + 0x248#64) - 0x1000#64))
  have hs2pc : s2.pc = SG_PC_ht_sign + 0x254#64 := by
    rw [SymState.toState_pc]; dsimp only [ghsL3AInitSym.res, E.eval]
    exact bv_reloc_off SG_PC_ht_sign 0x248#64 0x100c#64 0x254#64 (by decide)
  have hs2pr : RegsPreserved [.x7, .x29] s1 s2 := regsPreserved_of_sym ghsPresL3AInit s1 _
  have hs2m : ∀ a, s2.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil ghsMemL3AInit s1 _ a).trans (hs1m a)
  have hl3_2 : L3HeapInMem s2 l3Heap := ⟨hl3.1, fun lv hlv => ⟨(hl3.2 lv hlv).1, fun idx hidx =>
    ⟨(hs2m _).trans ((hl3.2 lv hlv).2 idx hidx).1,
     (hs2m _).trans ((hl3.2 lv hlv).2 idx hidx).2.1,
     (hs2m _).trans ((hl3.2 lv hlv).2 idx hidx).2.2⟩⟩⟩
  obtain ⟨s3, hstL, hs3pc, hs3pr, hs3m, hs3Arr⟩ :=
    ghs_l3_auth_loop hc l3Heap lf hlf 6 (by decide) s2 hs2pc hl3_2
      ((hs2pr .x6 (by decide)).trans hs1_6)
      (by simp only [s2, SymState.toState_getReg, ghsL3AInitSym.res, RegFile.get, E.eval, BinOp.eval, hs1pr .x22 (by decide), h22]
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_ushiftRight, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
          rw [show 2 ^ (1 % 2 ^ 64 % 64) = 2 from rfl]; omega)
      ((hs2pr .x20 (by decide)).trans ((hs1pr .x20 (by decide)).trans h20))
      (by simp only [s2, SymState.toState_getReg, ghsL3AInitSym.res, RegFile.get, E.eval, ADDR_L3_HEAP])
      ⟨rfl, fun j hj => by omega⟩
  have hstOk := symRun_reloc ghsOkRetSym ghsIndepOkRet (CodeAt.sub hc.hs 155 1 (by decide)) s3 hs3pc (by trivial)
  set s4 := ghsOkRetSym.res.st.toState s3 (ghsOkRetSym.res.pc.eval s3 + ((SG_PC_ht_sign + 0x26c#64) - 0x1000#64))
  have hs4pr : RegsPreserved [.x10] s3 s4 := regsPreserved_of_sym ghsPresOkRet s3 _
  have hs4m : ∀ a, s4.getMem a = s3.getMem a := SymState.memEq_of_nil ghsMemOkRet s3 _
  refine ⟨s4, Steps.of_eq (((hstCom.trans hstI).trans hstL).trans hstOk)
    (by simp [ghsAuthComSym.res, ghsL3AInitSym.res, ghsOkRetSym.res])
    (by simp [ghsAuthComSym.res, ghsL3AInitSym.res, ghsOkRetSym.res]),
    by rw [SymState.toState_pc]; dsimp only [ghsOkRetSym.res, E.eval]
       exact bv_reloc_off SG_PC_ht_sign 0x26c#64 0x1004#64 0x270#64 (by decide),
    by simp only [s4, SymState.toState_getReg, ghsOkRetSym.res, RegFile.get, E.eval],
    (((hs1pr.sgWeaken (by decide)).sgComp (hs2pr.sgWeaken (by decide))).sgComp (hs3pr.sgWeaken (by decide))).sgComp (hs4pr.sgWeaken (by decide)),
    fun a ha => by rw [hs4m a, hs3m a ha, hs2m a],
    hs3Arr.of_memEqOutside (ranges := []) (fun a _ => hs4m a) (by simp [ADDR_NARR]; omega) (by simp)⟩

end ShrincsGolfCandidate.M167_2832.Machine.GolfHtSignTail
