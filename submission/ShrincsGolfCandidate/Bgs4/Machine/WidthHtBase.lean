import ShrincsGolfCandidate.Bgs4.Machine.WidthBaseCycle
import ShrincsGolfCandidate.Bgs4.Machine.WidthRouteInputs
import ShrincsGolfCandidate.Bgs4.Machine.WidthVerifyNodes
namespace ShrincsGolfCandidate.Bgs4.Machine.WidthHt
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open Wire Codebook Scheme Rv Images Base TablesAndCtrs SigMem CodebookHelpers VerTree Security.FiniteTable
set_option maxRecDepth 12000
set_option maxHeartbeats 1000000
def verifyTopCode := WidthOriginalCycle.verifyTopCode

def SP_INIT : Word := BitVec.ofNat 64 MEMORY_BYTES

theorem sp_init_toNat : SP_INIT.toNat = MEMORY_BYTES := by decide

theorem sp_init_al : SP_INIT.toNat % 8 = 0 := by decide

theorem sp_init_hi : SP_INIT.toNat ≤ MEMORY_BYTES := by decide

theorem bv_ofNat_toNat_small {n : Nat} (hn : n < 0x10000000) :
    (BitVec.ofNat 64 n).toNat = n :=
  bv_ofNat_toNat_of_lt (lt_trans hn (by decide))

theorem nodeHiBit_lt2 (nd : Node) : nodeHiBit nd < 2 := by
  unfold nodeHiBit; split <;> decide

theorem bv_and_two_pow_sub_one {remPos hl : Nat} (hrem : remPos < 2 ^ 37) (hhl : hl ≤ 16) :
    (BitVec.ofNat 64 remPos &&& ((1#64 <<< hl) + 0xffffffffffffffff#64)) =
      BitVec.ofNat 64 (remPos % 2 ^ hl) := by
  have hpow : 1 ≤ 2 ^ hl := Nat.one_le_pow hl 2 (by decide)
  have hpow_lt : 2 ^ hl < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by omega)
  have hmask : (1#64 <<< hl) + 0xffffffffffffffff#64 = BitVec.ofNat 64 (2 ^ hl - 1) := by
    rw [show (1#64 : Word) = BitVec.ofNat 64 1 by rfl, bv_ofNat_shl, Nat.one_mul]
    have h1 := bv_ofNat_add_neg1 (n := 2 ^ hl - 1) (by omega)
    rwa [Nat.sub_add_cancel hpow] at h1
  rw [hmask]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, bv_ofNat_toNat_of_lt (lt_trans hrem (by decide)),
      bv_ofNat_toNat_of_lt (by omega), Nat.and_two_pow_sub_one_eq_mod,
      bv_ofNat_toNat_of_lt (lt_trans (Nat.mod_lt _ (by omega)) hpow_lt)]

theorem pack_wireHWots_w0 (l leaf ctrL : Nat) (curRoot : Node)
    (hl : l < 16) (hlf : leaf < 4096) (hc : ctrL < 2 ^ 24) :
    ((((4#64 ||| (BitVec.ofNat 64 l <<< 8)) ||| (BitVec.ofNat 64 leaf <<< 12)) |||
        (BitVec.ofNat 64 ctrL <<< 24)) ||| (BitVec.ofNat 64 (nodeHiBit curRoot) <<< 48)) =
      BitVec.ofNat 64 (TAG_H_WOTS + (l % 16) * 2 ^ 8 + (leaf % 4096) * 2 ^ 12 +
        (ctrL % 2 ^ 24) * 2 ^ 24 + nodeHiBit curRoot * 2 ^ 48) := by
  have hb := nodeHiBit_lt2 curRoot
  rw [show (4#64 : Word) = BitVec.ofNat 64 4 by rfl]
  rw [bv_or_shift_eq_add (by decide : 4 < 2 ^ 8) (by decide) (by omega)]
  have ha2 : 4 + l * 2 ^ 8 < 2 ^ 12 := by omega
  rw [bv_or_shift_eq_add ha2 (by decide) (by omega)]
  have ha3 : 4 + l * 2 ^ 8 + leaf * 2 ^ 12 < 2 ^ 24 := by omega
  have hb3 : ctrL * 2 ^ 24 < 2 ^ 64 := by
    calc ctrL * 2 ^ 24 ≤ (2 ^ 24 - 1) * 2 ^ 24 := Nat.mul_le_mul_right _ (Nat.le_pred_of_lt hc)
      _ < 2 ^ 64 := by norm_num
  rw [bv_or_shift_eq_add ha3 (by decide) hb3]
  have ha4 : 4 + l * 2 ^ 8 + leaf * 2 ^ 12 + ctrL * 2 ^ 24 < 2 ^ 48 := by
    calc 4 + l * 2 ^ 8 + leaf * 2 ^ 12 + ctrL * 2 ^ 24
        ≤ 4 + 15 * 2 ^ 8 + 4095 * 2 ^ 12 + (2 ^ 24 - 1) * 2 ^ 24 := by gcongr <;> omega
      _ < 2 ^ 48 := by norm_num
  have hb4 : nodeHiBit curRoot * 2 ^ 48 < 2 ^ 64 := by
    calc nodeHiBit curRoot * 2 ^ 48 ≤ 1 * 2 ^ 48 := Nat.mul_le_mul_right _ (by omega)
      _ < 2 ^ 64 := by norm_num
  rw [bv_or_shift_eq_add ha4 (by decide) hb4]
  rw [show TAG_H_WOTS = 4 by rfl, Nat.mod_eq_of_lt hl, Nat.mod_eq_of_lt hlf, Nat.mod_eq_of_lt hc]

def vrBlkHtInit     : List (BitVec 32) := (verifyTopCode.drop 254).take 2

def vrBlkHtAddr     : List (BitVec 32) := (verifyTopCode.drop 256).take 16

def vrBlkHtHdr      : List (BitVec 32) := (verifyTopCode.drop 272).take 23

def vrBlkHtCallDw   : List (BitVec 32) := (verifyTopCode.drop 296).take 1

def vrBlkHtChk      : List (BitVec 32) := (verifyTopCode.drop 298).take 1

def vrBlkHtCallVt   : List (BitVec 32) := (verifyTopCode.drop 299).take 4

def vrBlkHtPost     : List (BitVec 32) := (verifyTopCode.drop 304).take 7

shrincs_block vrSymHtInit     := symRun {} vrBlkHtInit     0x1000#64 8

shrincs_block vrSymHtAddr     := symRun {} vrBlkHtAddr     0x1000#64 22

shrincs_block vrSymHtHdr      := symRun {} vrBlkHtHdr      0x1000#64 28

shrincs_block vrSymHtCallDw   := symRun {} vrBlkHtCallDw   0x1000#64 8

shrincs_block vrSymHtChk      := symRun {} vrBlkHtChk      0x1000#64 8

shrincs_block vrSymHtCallVt   := symRun {} vrBlkHtCallVt   0x1000#64 10

shrincs_block vrSymHtPost     := symRun {} vrBlkHtPost     0x1000#64 12

theorem vrIndepHtInit     : allPcIndep vrBlkHtInit     = true := rfl

theorem vrIndepHtAddr     : allPcIndep vrBlkHtAddr     = true := rfl

theorem vrIndepHtHdr      : allPcIndep vrBlkHtHdr      = true := rfl

theorem vrIndepHtCallDw   : allPcIndep vrBlkHtCallDw   = true := rfl

theorem vrIndepHtChk      : allPcIndep vrBlkHtChk      = true := rfl

theorem vrIndepHtCallVt   : allPcIndep vrBlkHtCallVt   = true := rfl

theorem vrIndepHtPost     : allPcIndep vrBlkHtPost     = true := rfl

theorem vrPresHtInit     : regFilePreserved [.x3, .x21] vrSymHtInit.res.st.regs = true := rfl

theorem vrPresHtAddr     : regFilePreserved [.x5, .x6, .x7, .x18, .x19, .x20, .x26] vrSymHtAddr.res.st.regs = true := rfl

theorem vrPresHtHdr      : regFilePreserved [.x5, .x6, .x10, .x11, .x12, .x28] vrSymHtHdr.res.st.regs = true := rfl

theorem vrPresHtCallDw   : regFilePreserved [.x10] vrSymHtCallDw.res.st.regs = true := rfl

theorem vrPresHtChk      : regFilePreserved [] vrSymHtChk.res.st.regs = true := rfl

theorem vrPresHtCallVt   : regFilePreserved [.x9, .x24, .x25] vrSymHtCallVt.res.st.regs = true := rfl

theorem vrPresHtPost     : regFilePreserved [.x3, .x4, .x5, .x23, .x24, .x25] vrSymHtPost.res.st.regs = true := rfl

theorem vrMemNilHtInit     : vrSymHtInit.res.st.mem = [] := rfl

theorem vrMemNilHtAddr     : vrSymHtAddr.res.st.mem = [] := rfl

theorem vrMemNilHtCallDw   : vrSymHtCallDw.res.st.mem = [] := rfl

theorem vrMemNilHtChk      : vrSymHtChk.res.st.mem = [] := rfl

theorem vrMemNilHtCallVt   : vrSymHtCallVt.res.st.mem = [] := rfl

theorem vrMemNilHtPost     : vrSymHtPost.res.st.mem = [] := rfl

theorem decode_jal_hvt : decodeInstruction 0x6d8000ef#32 = some (.base (.JAL .x1 0x6d8#21)) := rfl

theorem writeHash_memEqOutside_hout (s : MachineState) (mAns : BitVec 256)
    (hs12 : s.getReg .x12 = ADDR_HOUT) :
    MemEqOutside [(0x1200, 0x1220)] s (writeHash s mAns) := by
  apply writeHash_memEqOutside s mAns
  intro k hk addr haddr
  rw [hs12]
  have ha := haddr (0x1200, 0x1220) List.mem_cons_self
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl <;> intro heq <;> rw [heq] at ha <;> revert ha <;> decide

theorem sliceNodes_len (nodes : Fin TOTAL_NODES → Node) (start len : Nat) :
    (sliceNodes nodes start len).length = len := by
  simp [sliceNodes]

theorem sliceNodes_getElem (nodes : Fin TOTAL_NODES → Node) (start len : Nat)
    (hbound : start + len ≤ TOTAL_NODES) (j : Nat) (hj : j < (sliceNodes nodes start len).length) :
    (sliceNodes nodes start len)[j] = nodes ⟨start + j, by rw [sliceNodes_len] at hj; omega⟩ := by
  have hj' : j < len := by rw [sliceNodes_len] at hj; exact hj
  simp [sliceNodes, show start + j < TOTAL_NODES by omega]

theorem regs_jal (s : MachineState) (v p : Word) :
    RegsPreserved [.x1] s ((s.setReg .x1 v).setPC p) :=
  (setReg_regsPreserved (by decide) s _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)

theorem htSigBase_step (l : Nat) (hl : l < D_LAYERS) :
    htSigBase l + htL l + htHeight l = htSigBase (l + 1) := by
  unfold D_LAYERS at hl
  interval_cases l <;> rfl

theorem htSigBase_bound (l : Nat) (hl : l < D_LAYERS) :
    htSigBase l + htL l + htHeight l ≤ TOTAL_NODES := by
  unfold D_LAYERS at hl
  interval_cases l <;> decide

theorem htAddr_obligs (s : MachineState) (l : Nat) (hl : l < D_LAYERS)
    (hs3 : s.getReg .x3 = BitVec.ofNat 64 l) : vrSymHtAddr.res.obligs s := by
  unfold D_LAYERS at hl
  simp only [Result.obligs, vrSymHtAddr.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs3]
  interval_cases l <;> decide

theorem htAddr_facts (s : MachineState) (l remPos : Nat) (hl : l < D_LAYERS)
    (hrem : remPos < 2 ^ 37)
    (hs3 : s.getReg .x3 = BitVec.ofNat 64 l) (hs4 : s.getReg .x4 = BitVec.ofNat 64 remPos)
    (hpar : HtParamsTableAt s) (pc : Word) :
    (vrSymHtAddr.res.st.toState s pc).getReg .x26 = ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) ∧
    (vrSymHtAddr.res.st.toState s pc).getReg .x19 = BitVec.ofNat 64 (htHeight l) ∧
    (vrSymHtAddr.res.st.toState s pc).getReg .x20 = BitVec.ofNat 64 (remPos % 2 ^ htHeight l) ∧
    (vrSymHtAddr.res.st.toState s pc).getReg .x18 = BitVec.ofNat 64 (remPos / 2 ^ htHeight l) ∧
    (vrSymHtAddr.res.st.toState s pc).getReg .x7 =
      s.getMem (BitVec.ofNat 64 (0x1350 + 8 * (l + 1))) := by
  unfold D_LAYERS at hl
  have haddr : BitVec.ofNat 64 l <<< 7 + 11264#64 = ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) := by
    interval_cases l <;> decide
  have hcaddr : (BitVec.ofNat 64 l + 1#64) <<< 3 + 4944#64 = BitVec.ofNat 64 (0x1350 + 8 * (l + 1)) := by
    interval_cases l <;> decide
  have hh : s.getMem (ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l)) = BitVec.ofNat 64 (htHeight l) :=
    (hpar l hl).1
  have hhl : htHeight l ≤ 10 := by interval_cases l <;> decide
  have hmod : (BitVec.ofNat 64 (htHeight l)).toNat % 64 = htHeight l := by
    rw [bv_ofNat_toNat_small (by omega)]; omega
  have hsh7 : (7#64 : Word).toNat % 64 = 7 := rfl
  have hsh3 : (3#64 : Word).toNat % 64 = 3 := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [SymState.toState_getReg, vrSymHtAddr.res, RegFile.get, E.eval, BinOp.eval, hs3, hsh7,
      haddr]
  · simp only [SymState.toState_getReg, vrSymHtAddr.res, RegFile.get, E.eval, BinOp.eval, hs3, hsh7,
      haddr, hh]
  · simp only [SymState.toState_getReg, vrSymHtAddr.res, RegFile.get, E.eval, BinOp.eval, hs3, hs4,
      hsh7, haddr, hh, hmod]
    exact bv_and_two_pow_sub_one hrem (by omega)
  · simp only [SymState.toState_getReg, vrSymHtAddr.res, RegFile.get, E.eval, BinOp.eval, hs3, hs4,
      hsh7, haddr, hh, hmod]
    exact bv_ofNat_shr (lt_trans hrem (by decide))
  · simp only [SymState.toState_getReg, vrSymHtAddr.res, RegFile.get, E.eval, BinOp.eval, hs3, hsh3,
      hcaddr]

theorem htHdr_facts (s : MachineState) (l leaf ctrL tree : Nat) (curRoot : Node)
    (hl : l < 16) (hlf : leaf < 4096) (hc : ctrL < 2 ^ 24)
    (hs3 : s.getReg .x3 = BitVec.ofNat 64 l) (hs20 : s.getReg .x20 = BitVec.ofNat 64 leaf)
    (hs7 : s.getReg .x7 = BitVec.ofNat 64 ctrL)
    (hs25 : s.getReg .x25 = BitVec.ofNat 64 (nodeHiBit curRoot))
    (hs18 : s.getReg .x18 = BitVec.ofNat 64 tree) (hs23 : s.getReg .x23 = nodeLo0 curRoot)
    (hs24 : s.getReg .x24 = nodeLo1 curRoot) (pc : Word) :
    hashInput (vrSymHtHdr.res.st.toState s pc) = wireHWots l tree leaf ctrL curRoot ∧
    hashArgumentsValid (vrSymHtHdr.res.st.toState s pc) = true ∧
    (vrSymHtHdr.res.st.toState s pc).getReg .x5 = 0#64 ∧
    (vrSymHtHdr.res.st.toState s pc).getReg .x12 = ADDR_HOUT ∧
    MemEqOutside [(0x1000, 0x1040)] s (vrSymHtHdr.res.st.toState s pc) := by
  have h10 : (vrSymHtHdr.res.st.toState s pc).getReg .x10 = ADDR_HBUF := by
    simp [vrSymHtHdr.res, RegFile.get, E.eval, ADDR_HBUF]
  have h11 : (vrSymHtHdr.res.st.toState s pc).getReg .x11 = BitVec.ofNat 64 (64 * 1) := by
    simp [vrSymHtHdr.res, RegFile.get, E.eval]
  have h12 : (vrSymHtHdr.res.st.toState s pc).getReg .x12 = ADDR_HOUT := by
    simp [vrSymHtHdr.res, RegFile.get, E.eval, ADDR_HOUT]
  refine ⟨?_, hashArgumentsValid_of _ ADDR_HBUF ADDR_HOUT 1 h10 h11 h12 le_rfl (by decide) (by decide)
      (by decide) (by decide), by simp [vrSymHtHdr.res, RegFile.get, E.eval], h12, ?_⟩
  · rw [hashInput_eq_mkQuery _ ADDR_HBUF 1 le_rfl h10 h11 (by decide) (by decide)]
    unfold wireHWots
    apply mkQuery_congr; intro j hj
    have hcases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
    have hsh8 : (8#64 : Word).toNat % 64 = 8 := rfl
    have hsh12 : (12#64 : Word).toNat % 64 = 12 := rfl
    have hsh24 : (24#64 : Word).toNat % 64 = 24 := rfl
    have hsh48 : (48#64 : Word).toNat % 64 = 48 := rfl
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 0) = 0x1000#64 by decide]
      simp only [SymState.toState_getMem, vrSymHtHdr.res, memEval, Addr.eval, E.eval, BinOp.eval,
        BitVec.reduceEq, hs3, hs20, hs7, hs25, hsh8, hsh12, hsh24, hsh48, ↓reduceIte]
      exact pack_wireHWots_w0 l leaf ctrL curRoot hl hlf hc
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 1) = 0x1008#64 by decide]
      simp only [SymState.toState_getMem, vrSymHtHdr.res, memEval, Addr.eval, E.eval,
        BitVec.reduceEq, Nat.reduceEqDiff, hs18, ↓reduceIte]
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 2) = 0x1010#64 by decide]
      simp only [SymState.toState_getMem, vrSymHtHdr.res, memEval, Addr.eval, E.eval,
        BitVec.reduceEq, Nat.reduceEqDiff, hs23, ↓reduceIte]
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 3) = 0x1018#64 by decide]
      simp only [SymState.toState_getMem, vrSymHtHdr.res, memEval, Addr.eval, E.eval,
        BitVec.reduceEq, Nat.reduceEqDiff, hs24, ↓reduceIte]
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 4) = 0x1020#64 by decide]
      simp only [SymState.toState_getMem, vrSymHtHdr.res, memEval, Addr.eval, E.eval,
        BitVec.reduceEq, Nat.reduceEqDiff, ↓reduceIte]
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 5) = 0x1028#64 by decide]
      simp only [SymState.toState_getMem, vrSymHtHdr.res, memEval, Addr.eval, E.eval,
        BitVec.reduceEq, Nat.reduceEqDiff, ↓reduceIte]
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 6) = 0x1030#64 by decide]
      simp only [SymState.toState_getMem, vrSymHtHdr.res, memEval, Addr.eval, E.eval,
        BitVec.reduceEq, Nat.reduceEqDiff, ↓reduceIte]
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 7) = 0x1038#64 by decide]
      simp only [SymState.toState_getMem, vrSymHtHdr.res, memEval, Addr.eval, E.eval,
        BitVec.reduceEq, Nat.reduceEqDiff, ↓reduceIte]
  · apply SymState.memEqOutside
    intro kv hkv a ha
    have ha' := ha (0x1000, 0x1040) List.mem_cons_self
    simp only [vrSymHtHdr.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (intro heq; simp only [Addr.eval] at heq; rw [heq] at ha'; revert ha'; decide)

theorem htCallVt_facts (s : MachineState) (l : Nat) (hl : l < D_LAYERS)
    (hs3 : s.getReg .x3 = BitVec.ofNat 64 l)
    (hs26 : s.getReg .x26 = ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l))
    (hpar : HtParamsTableAt s) (pc : Word) :
    vrSymHtCallVt.res.obligs s ∧
    (vrSymHtCallVt.res.st.toState s pc).getReg .x9 = BitVec.ofNat 64 l ∧
    (vrSymHtCallVt.res.st.toState s pc).getReg .x24 = BitVec.ofNat 64 (htL l) ∧
    (vrSymHtCallVt.res.st.toState s pc).getReg .x25 = BitVec.ofNat 64 (htW l - 1) := by
  unfold D_LAYERS at hl
  obtain ⟨_, hL, hW, -⟩ := hpar l hl
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [Result.obligs, vrSymHtCallVt.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs26]
    interval_cases l <;> decide
  · simp only [SymState.toState_getReg, vrSymHtCallVt.res, RegFile.get, E.eval, hs3]
  · simp only [SymState.toState_getReg, vrSymHtCallVt.res, RegFile.get, E.eval, BinOp.eval, hs26, hL]
  · simp only [SymState.toState_getReg, vrSymHtCallVt.res, RegFile.get, E.eval, BinOp.eval, hs26, hW]
    have hw1 : 1 ≤ htW l := by interval_cases l <;> decide
    have h := bv_ofNat_add_neg1 (n := htW l - 1) (by interval_cases l <;> decide)
    rwa [Nat.sub_add_cancel hw1] at h

theorem codeHtInit : CodeAt WidthImages.verifyImage (0x1000#64+BitVec.ofNat 64 (4*254)) vrBlkHtInit :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide)

theorem codeHtAddr : CodeAt WidthImages.verifyImage (0x1000#64+BitVec.ofNat 64 (4*256)) vrBlkHtAddr :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide)

theorem codeHtHdr : CodeAt WidthImages.verifyImage (0x1000#64+BitVec.ofNat 64 (4*272)) vrBlkHtHdr :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide)

theorem codeHtCallDw : CodeAt WidthImages.verifyImage (0x1000#64+BitVec.ofNat 64 (4*296)) vrBlkHtCallDw :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide)

theorem codeHtChk : CodeAt WidthImages.verifyImage (0x1000#64+BitVec.ofNat 64 (4*298)) vrBlkHtChk :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide)

theorem codeHtCallVt : CodeAt WidthImages.verifyImage (0x1000#64+BitVec.ofNat 64 (4*299)) vrBlkHtCallVt :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide)

theorem codeHtPost : CodeAt WidthImages.verifyImage (0x1000#64+BitVec.ofNat 64 (4*304)) vrBlkHtPost :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide)

end ShrincsGolfCandidate.Bgs4.Machine.WidthHt
