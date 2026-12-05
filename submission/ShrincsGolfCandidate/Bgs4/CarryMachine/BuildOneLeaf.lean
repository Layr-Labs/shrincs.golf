import ShrincsGolfCandidate.Bgs4.CarryMachine.CodeAt
import ShrincsGolfCandidate.Bgs4.Machine.BuildTreeLeaf

/-!
# `W9A-2892` signer helper: `ht_build_one_leaf` (`BuildOneLeaf.lean`)

Lockstep simulation of `ht_build_one_leaf` (`signCode[1640..1749)`, `SG_PC_ht_build_one_leaf = 0x29a0#64`,
109 instructions) against `Scheme.sibLeafM skSeed layer tree leaf` (`= leafM skSeed layer tree leaf none`).
-/

namespace ShrincsGolfCandidate.Bgs4.CarryMachine.BuildOneLeaf

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Wire
open ShrincsGolfCandidate.Bgs4.Scheme
open ShrincsGolfCandidate.Bgs4.Machine.Rv
open ShrincsGolfCandidate.Bgs4.CarryMachine.Images
open ShrincsGolfCandidate.Bgs4.Machine.Base
open ShrincsGolfCandidate.Bgs4.Machine.BuildTree

open ShrincsGolfCandidate.Bgs4.CarryMachine.CodeAt

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! ### 1. Code slices and symbolic blocks -/

private abbrev HBOL : Word := Machine.AutoLayout.SG_PC_ht_build_one_leaf

/-- Literal `signCode[1640..1749)` (`ht_build_one_leaf`, 109 insns). -/
def hbolCode : List (BitVec 32) := [
  0xfe010113#32, 0x00113023#32, 0x01813423#32, 0x01913823#32, 0x00100893#32, 0x00000c13#32, 0x00000c93#32, 0x001c7293#32,
  0x08029a63#32, 0x00001337#32, 0x00100293#32, 0x00c49393#32, 0x0072e2b3#32, 0x010b1393#32, 0x0072e2b3#32, 0x001c5393#32,
  0x01c39393#32, 0x0072e2b3#32, 0x00533023#32, 0x01233423#32, 0x01003383#32, 0x01803e03#32, 0x00733823#32, 0x01c33c23#32,
  0x02033023#32, 0x02033423#32, 0x02033823#32, 0x02033c23#32, 0x00000293#32, 0x00001537#32, 0x04000593#32, 0x00001637#32,
  0x20060613#32, 0x00000073#32, 0x00001337#32, 0x20030313#32, 0x00033703#32, 0x00833783#32, 0x01033383#32, 0x01833e03#32,
  0x00003337#32, 0xa0030313#32, 0x00733023#32, 0x01c33423#32, 0x0140006f#32, 0x00003337#32, 0xa0030313#32, 0x00033703#32,
  0x00833783#32, 0x00000813#32, 0x00c49513#32, 0x010b1393#32, 0x00756533#32, 0x01cc1393#32, 0x00756533#32, 0x00090593#32,
  0x00000613#32, 0x000d8693#32, 0xa38ff0ef#32, 0x000032b7#32, 0x80028293#32, 0x004c1313#32, 0x006282b3#32, 0x00e2b023#32,
  0x00f2b423#32, 0x01881333#32, 0x006cecb3#32, 0x001c0c13#32, 0xf1ac46e3#32, 0x00001337#32, 0x10000293#32, 0x00c49393#32,
  0x0072e2b3#32, 0x010b1393#32, 0x0072e2b3#32, 0x028c9393#32, 0x0072e2b3#32, 0x00533023#32, 0x01233423#32, 0x000033b7#32,
  0x80038393#32, 0x01030e13#32, 0x004d1e93#32, 0x0003bf03#32, 0x01ee3023#32, 0x00838393#32, 0x008e0e13#32, 0xff8e8e93#32,
  0xfe0e96e3#32, 0x004d1593#32, 0x04f58593#32, 0xfc05f593#32, 0x00b30eb3#32, 0x01de7863#32, 0x000e3023#32, 0x008e0e13#32,
  0xffde6ce3#32, 0x00000293#32, 0x00001537#32, 0x00001637#32, 0x20060613#32, 0x00000073#32, 0x03800513#32, 0xa24ff0ef#32,
  0x00013083#32, 0x00813c03#32, 0x01013c83#32, 0x02010113#32, 0x00008067#32]

theorem hbolCode_len : hbolCode.length = 109 := rfl

/-- `hbolCode[r, r + n)`. -/
def hbolSlice (r n : Nat) : List (BitVec 32) := (hbolCode.drop r).take n

theorem hbolBase_eq : HBOL = 0x29a0#64 := rfl
theorem hbolBase_al : HBOL.toNat % 4 = 0 := by decide

set_option maxRecDepth 8000 in
private theorem hbolCode_take_eq :
    (signImage.code.drop ((HBOL.toNat - 0x1000) / 4)).take hbolCode.length = hbolCode := by
  change (signCode.drop 1640).take 109 = hbolCode
  rfl

theorem hbol_codeAt_all : CodeAt signImage HBOL hbolCode :=
  CodeAt.of_take (by decide) (by decide) (by rw [hbolCode_len]; decide) hbolCode_take_eq

theorem hbol_sub (r n : Nat) (hr : r + n ≤ 109) :
    CodeAt signImage (HBOL + BitVec.ofNat 64 (4 * r)) (hbolSlice r n) :=
  CodeAt.sub hbol_codeAt_all r n (by rw [hbolCode_len]; exact hr)

theorem hbol_eq_par : hbolSlice 7 2 = hbtBlkChainPar := rfl
theorem hbol_eq_prfPre : hbolSlice 9 24 = hbtBlkPrfPre := rfl
theorem hbol_eq_prfPost : hbolSlice 34 11 = hbtBlkPrfPost := rfl
theorem hbol_eq_odd : hbolSlice 45 4 = hbtBlkOddSeed := rfl
theorem hbol_eq_wlHdr : hbolSlice 69 14 = hbtBlkLeafHdr := rfl
theorem hbol_eq_cp : hbolSlice 83 6 = hbtBlkLeafCp := rfl
theorem hbol_eq_zpSet : hbolSlice 89 5 = hbtBlkLeafZpSet := rfl
theorem hbol_eq_zp : hbolSlice 94 3 = hbtBlkLeafZp := rfl
theorem hbol_eq_wlPre : hbolSlice 97 4 = hbtBlkLeafPre := rfl
theorem hbol_eq_red56 : hbolSlice 102 1 = hbtBlkRed56 := rfl

shrincs_block hbolSymPro := symRun {} (hbolSlice 0 7) 0x1000#64 12
shrincs_block hbolSymChainPre := symRun {} (hbolSlice 49 9) 0x1000#64 14
shrincs_block hbolSymChainPost := symRun {} (hbolSlice 59 10) 0x1000#64 14
shrincs_block hbolSymEpi := symRun {} (hbolSlice 104 4) 0x1000#64 8

theorem hbolIndepPro : allPcIndep (hbolSlice 0 7) = true := rfl
theorem hbolIndepChainPre : allPcIndep (hbolSlice 49 9) = true := rfl
theorem hbolIndepChainPost : allPcIndep (hbolSlice 59 10) = true := rfl
theorem hbolIndepEpi : allPcIndep (hbolSlice 104 4) = true := rfl

theorem hbolPresPro : regFilePreserved [.x2, .x17, .x24, .x25] hbolSymPro.res.st.regs = true := rfl
theorem hbolPresChainPre : regFilePreserved [.x7, .x10, .x11, .x12, .x13, .x16] hbolSymChainPre.res.st.regs = true := rfl
theorem hbolPresChainPost : regFilePreserved [.x5, .x6, .x24, .x25] hbolSymChainPost.res.st.regs = true := rfl
theorem hbolPresEpi : regFilePreserved [.x1, .x2, .x24, .x25] hbolSymEpi.res.st.regs = true := rfl

theorem hbolMemNilChainPre : hbolSymChainPre.res.st.mem = [] := rfl
theorem hbolMemNilEpi : hbolSymEpi.res.st.mem = [] := rfl

theorem hbolCallRC (s : MachineState) (hpc : s.pc = HBOL + BitVec.ofNat 64 (4 * 58)) :
    Steps signImage s 1 1 ((s.setReg .x1 (HBOL + BitVec.ofNat 64 (4 * 59))).setPC Machine.AutoLayout.SG_PC_run_chain) :=
  jal_step_of_word (w := 0xa38ff0ef#32) (off := 0x1ff238#21)
    (CodeAt.fetch_at hbol_codeAt_all 58 0xa38ff0ef#32 rfl s hpc)
    rfl hpc (by decide) (by decide)

theorem hbolCallHR (s : MachineState) (hpc : s.pc = HBOL + BitVec.ofNat 64 (4 * 103)) :
    Steps signImage s 1 1 ((s.setReg .x1 (HBOL + BitVec.ofNat 64 (4 * 104))).setPC Machine.AutoLayout.SG_PC_hout_red) :=
  jal_step_of_word (w := 0xa24ff0ef#32) (off := 0x1ff224#21)
    (CodeAt.fetch_at hbol_codeAt_all 103 0xa24ff0ef#32 rfl s hpc)
    rfl hpc (by decide) (by decide)

theorem hbolEcallPrf (s : MachineState) (hpc : s.pc = HBOL + BitVec.ofNat 64 (4 * 33)) :
    fetch signImage s = some (.base .ECALL) := by
  rw [CodeAt.fetch_at hbol_codeAt_all 33 0x00000073#32 rfl s hpc, decode_ecall]

theorem hbolEcallWl (s : MachineState) (hpc : s.pc = HBOL + BitVec.ofNat 64 (4 * 101)) :
    fetch signImage s = some (.base .ECALL) := by
  rw [CodeAt.fetch_at hbol_codeAt_all 101 0x00000073#32 rfl s hpc, decode_ecall]

/-! ### 2. Stack arithmetic helpers -/

private theorem bv_reloc_back (b : Word) (base delta : Nat) (h : delta ≤ base) (h2 : 4 * delta < 2 ^ 64) :
    (0x1000#64 + BitVec.ofNat 64 (2 ^ 64 - 4 * delta)) + (b + BitVec.ofNat 64 (4 * base) - 0x1000#64) =
      b + BitVec.ofNat 64 (4 * (base - delta)) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

private theorem bv_reloc_self (b : Word) (base : Nat) :
    0x1000#64 + (b + BitVec.ofNat 64 (4 * base) - 0x1000#64) = b + BitVec.ofNat 64 (4 * base) := by
  have := bv_reloc_idx b base 0; simpa using this

private theorem bv_add_neg_toNat {sp c : Word} {k : Nat} (hc : c.toNat = 2 ^ 64 - k) (h : k ≤ sp.toNat) (hk : k ≤ 32) :
    (sp + c).toNat = sp.toNat - k := by
  rw [BitVec.toNat_add, hc]; omega

private theorem bv_add_neg32_add32 (sp : Word) : (sp + 0xffffffffffffffe0#64) + 32#64 = sp := by
  rw [BitVec.add_assoc, show (0xffffffffffffffe0#64 : Word) + 32#64 = 0#64 by decide, BitVec.add_zero]

/-! ### 3. PRF & odd-seed steps (rel 7 → rel 49) -/

private theorem hbolPrfStep_spec (skSeed : BitVec 128) (layer tree leaf pair : Nat)
    (hl : layer < 16) (hlf : leaf < 4096) (hp : pair < 16)
    (s : MachineState) (hpc : s.pc = HBOL + BitVec.ofNat 64 (4 * 7))
    (hs1 : s.getReg .x9 = BitVec.ofNat 64 layer)
    (hs2 : s.getReg .x18 = BitVec.ofNat 64 tree)
    (hs6 : s.getReg .x22 = BitVec.ofNat 64 leaf)
    (hs8 : s.getReg .x24 = BitVec.ofNat 64 (2 * pair))
    (hsk0 : s.getMem 16#64 = skSeed.extractLsb' 0 64)
    (hsk1 : s.getMem 24#64 = skSeed.extractLsb' 64 64) :
    SimRun signImage s (hQuery (wirePrfHt layer tree leaf pair skSeed)) 38
      (fun t ans cost =>
        t.pc = HBOL + BitVec.ofNat 64 (4 * 49) ∧
        t.getReg .x14 = nodeLo0 (seedNode (ans.extractLsb' 0 128)) ∧
        t.getReg .x15 = nodeLo1 (seedNode (ans.extractLsb' 0 128)) ∧
        t.getMem ADDR_ODD_SEED = nodeLo0 (seedNode (ans.extractLsb' 128 128)) ∧
        t.getMem (ADDR_ODD_SEED + 8#64) = nodeLo1 (seedNode (ans.extractLsb' 128 128)) ∧
        RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x14, .x15, .x28] s t ∧
        MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220), (0x2a00, 0x2a10)] s t ∧
        cost = ⟨38, 167, 1, 1⟩) := by
  have hsubPar : CodeAt signImage (HBOL + BitVec.ofNat 64 (4 * 7)) hbtBlkChainPar := by
    rw [← hbol_eq_par]; exact hbol_sub 7 2 (by decide)
  have hsubPre : CodeAt signImage (HBOL + BitVec.ofNat 64 (4 * 9)) hbtBlkPrfPre := by
    rw [← hbol_eq_prfPre]; exact hbol_sub 9 24 (by decide)
  have hsubPost : CodeAt signImage (HBOL + BitVec.ofNat 64 (4 * 34)) hbtBlkPrfPost := by
    rw [← hbol_eq_prfPost]; exact hbol_sub 34 11 (by decide)
  have hstPar := symRun_reloc hbtSymChainPar hbtIndepChainPar hsubPar s hpc trivial
  set s1 := hbtSymChainPar.res.st.toState s (hbtSymChainPar.res.pc.eval s + (HBOL + BitVec.ofNat 64 (4 * 7) - 0x1000#64))
  have heven : (BitVec.ofNat 64 (2 * pair) &&& 1#64) = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, bv_ofNat_toNat_small (by omega)]
    change (2 * pair &&& 1) = 0; rw [Nat.and_one_is_mod]; omega
  have hpc1 : s1.pc = HBOL + BitVec.ofNat 64 (4 * 9) := by
    simp only [s1, SymState.toState_pc, hbtSymChainPar.res, E.eval, CmpOp.eval, BinOp.eval,
      hs8, heven, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    exact bv_reloc_idx HBOL 7 2
  have hregsPar : RegsPreserved [.x5] s s1 := SymState.regsPreserved hbtPresChainPar s _
  have hmemPar : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil hbtMemNilChainPar s _
  have hstPre := symRun_reloc hbtSymPrfPre hbtIndepPrfPre hsubPre s1 hpc1
    (by simp [Result.obligs, hbtSymPrfPre.res, Oblig.all, Oblig.holds, Addr.eval, E.eval])
  set s2 := hbtSymPrfPre.res.st.toState s1 (hbtSymPrfPre.res.pc.eval s1 + (HBOL + BitVec.ofNat 64 (4 * 9) - 0x1000#64))
  have hpc2 : s2.pc = HBOL + BitVec.ofNat 64 (4 * 33) := by
    simp only [s2, SymState.toState_pc, hbtSymPrfPre.res, E.eval]; exact bv_reloc_idx HBOL 9 24
  have hregsPre : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x28] s1 s2 :=
    SymState.regsPreserved hbtPresPrfPre s1 _
  have hmemPre : MemEqOutside [(0x1000, 0x1040)] s1 s2 := by
    apply SymState.memEqOutside s1 _
    intro kv hkv a ha
    have h1 := ha (0x1000, 0x1040) (by simp)
    simp only [hbtSymPrfPre.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (simp only [Addr.eval, E.eval, BinOp.eval]; intro heq; rw [heq] at h1; simp at h1)
  have hfEc := hbolEcallPrf s2 hpc2
  have hs2_5 : s2.getReg .x5 = 0#64 := by simp [s2, hbtSymPrfPre.res, RegFile.get, E.eval]
  have hs2_10 : s2.getReg .x10 = ADDR_HBUF := by simp [s2, hbtSymPrfPre.res, RegFile.get, E.eval, ADDR_HBUF]
  have hs2_11 : s2.getReg .x11 = BitVec.ofNat 64 (64 * 1) := by simp [s2, hbtSymPrfPre.res, RegFile.get, E.eval]
  have hs2_12 : s2.getReg .x12 = ADDR_HOUT := by simp [s2, hbtSymPrfPre.res, RegFile.get, E.eval, ADDR_HOUT]
  have hval : hashArgumentsValid s2 = true :=
    hashArgumentsValid_of s2 ADDR_HBUF ADDR_HOUT 1 hs2_10 hs2_11 hs2_12 le_rfl
      (by decide) (by decide) (by decide) (by decide)
  have hs1_9 : s1.getReg .x9 = BitVec.ofNat 64 layer := by rw [hregsPar .x9 (by decide), hs1]
  have hs1_18 : s1.getReg .x18 = BitVec.ofNat 64 tree := by rw [hregsPar .x18 (by decide), hs2]
  have hs1_22 : s1.getReg .x22 = BitVec.ofNat 64 leaf := by rw [hregsPar .x22 (by decide), hs6]
  have hs1_24 : s1.getReg .x24 = BitVec.ofNat 64 (2 * pair) := by rw [hregsPar .x24 (by decide), hs8]
  have hq : hashInput s2 = wirePrfHt layer tree leaf pair skSeed := by
    rw [hashInput_eq_mkQuery s2 ADDR_HBUF 1 le_rfl hs2_10 hs2_11 (by decide) (by decide)]
    unfold wirePrfHt wirePrf
    apply mkQuery_congr; intro j hj
    have hcases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [s2, SymState.toState_getMem, hbtSymPrfPre.res, memEval, Addr.eval, E.eval, BinOp.eval,
        hs1_9, hs1_22, hs1_24]
      rw [show (ADDR_HBUF + BitVec.ofNat 64 (8 * 0)) = 0x1000#64 by decide]
      simp only [show (0x1000#64 : Word) ≠ 0x1038#64 by decide, show (0x1000#64 : Word) ≠ 0x1030#64 by decide,
        show (0x1000#64 : Word) ≠ 0x1028#64 by decide, show (0x1000#64 : Word) ≠ 0x1020#64 by decide,
        show (0x1000#64 : Word) ≠ 0x1018#64 by decide, show (0x1000#64 : Word) ≠ 0x1010#64 by decide,
        show (0x1000#64 : Word) ≠ 0x1008#64 by decide, ↓reduceIte]
      have hsh1 : (1#64 : Word).toNat % 64 = 1 := rfl
      have hsh12 : (12#64 : Word).toNat % 64 = 12 := rfl
      have hsh16 : (16#64 : Word).toNat % 64 = 16 := rfl
      have hsh28 : (28#64 : Word).toNat % 64 = 28 := rfl
      rw [hsh1, hsh12, hsh16, hsh28, bv_ofNat_shr (by omega), show 2 * pair / 2 ^ 1 = pair by omega]
      exact packHdr0_prfHt layer leaf pair hl hlf (by omega)
    · simp [s2, SymState.toState_getMem, hbtSymPrfPre.res, memEval, Addr.eval, E.eval, BinOp.eval, ADDR_HBUF, hs1_18]
    · simp [s2, SymState.toState_getMem, hbtSymPrfPre.res, memEval, Addr.eval, E.eval, BinOp.eval, ADDR_HBUF, hmemPar, hsk0]
    · simp [s2, SymState.toState_getMem, hbtSymPrfPre.res, memEval, Addr.eval, E.eval, BinOp.eval, ADDR_HBUF, hmemPar, hsk1]
    · simp [s2, SymState.toState_getMem, hbtSymPrfPre.res, memEval, Addr.eval, E.eval, BinOp.eval, ADDR_HBUF]
    · simp [s2, SymState.toState_getMem, hbtSymPrfPre.res, memEval, Addr.eval, E.eval, BinOp.eval, ADDR_HBUF]
    · simp [s2, SymState.toState_getMem, hbtSymPrfPre.res, memEval, Addr.eval, E.eval, BinOp.eval, ADDR_HBUF]
    · simp [s2, SymState.toState_getMem, hbtSymPrfPre.res, memEval, Addr.eval, E.eval, BinOp.eval, ADDR_HBUF]
  have hPreHash := SimRun.steps_then (Steps.of_eq (hstPar.trans hstPre) rfl rfl : Steps signImage s 26 26 s2)
    (SimRun.of_hash hfEc hs2_5 hval hq)
  rw [← bind_pure (hQuery (wirePrfHt layer tree leaf pair skSeed))]
  refine (SimRun.bind (ideal₂ := fun a => pure a) (m₂ := 11)
    (P₂ := fun _ ans _ t a' c₂ =>
      a' = ans ∧
      t.pc = HBOL + BitVec.ofNat 64 (4 * 49) ∧
      t.getReg .x14 = nodeLo0 (seedNode (ans.extractLsb' 0 128)) ∧
      t.getReg .x15 = nodeLo1 (seedNode (ans.extractLsb' 0 128)) ∧
      t.getMem ADDR_ODD_SEED = nodeLo0 (seedNode (ans.extractLsb' 128 128)) ∧
      t.getMem (ADDR_ODD_SEED + 8#64) = nodeLo1 (seedNode (ans.extractLsb' 128 128)) ∧
      RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x14, .x15, .x28] s t ∧
      MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220), (0x2a00, 0x2a10)] s t ∧
      c₂ = ⟨11, 11, 0, 0⟩)
    hPreHash (fun sHash ans _ ⟨_, ⟨hsH_eq, _⟩, _, _⟩ _ => by
      subst hsH_eq
      have hpcH : (writeHash s2 ans).pc = HBOL + BitVec.ofNat 64 (4 * 34) := by
        rw [writeHash_pc, hpc2, BitVec.add_assoc, show BitVec.ofNat 64 (4 * 33) + 4#64 = BitVec.ofNat 64 (4 * 34) by decide]
      have hoblPost : hbtSymPrfPost.res.obligs (writeHash s2 ans) := by
        simp [Result.obligs, hbtSymPrfPost.res, Oblig.all, Oblig.holds, Addr.eval, E.eval]
      have hstPost : Steps signImage (writeHash s2 ans) 11 11 _ :=
        Steps.of_eq (symRun_reloc hbtSymPrfPost hbtIndepPrfPost hsubPost (writeHash s2 ans) hpcH hoblPost) rfl rfl
      have hw := writeHash_getMem_words s2 ans
      rw [hs2_12] at hw
      refine (SimRun.of_steps_val ans hstPost).conseq le_rfl ?_
      rintro t a' c₂ ⟨rfl, ha', rfl⟩ _
      set pcPost := hbtSymPrfPost.res.pc.eval (writeHash s2 ans) + (HBOL + BitVec.ofNat 64 (4 * 34) - 0x1000#64)
      have hregsPost : RegsPreserved [.x6, .x7, .x14, .x15, .x28] (writeHash s2 ans) (hbtSymPrfPost.res.st.toState (writeHash s2 ans) pcPost) :=
        SymState.regsPreserved hbtPresPrfPost (writeHash s2 ans) pcPost
      have hmemPost : MemEqOutside [(0x2a00, 0x2a10)] (writeHash s2 ans) (hbtSymPrfPost.res.st.toState (writeHash s2 ans) pcPost) := by
        apply SymState.memEqOutside (writeHash s2 ans) pcPost
        intro kv hkv a ha
        have h1 := ha (0x2a00, 0x2a10) (by simp)
        simp only [hbtSymPrfPost.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
        rcases hkv with rfl | rfl <;>
          (simp only [Addr.eval, E.eval, BinOp.eval]; intro heq; rw [heq] at h1; simp at h1)
      refine ⟨ha', ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
      · simp only [SymState.toState_pc, hbtSymPrfPost.res, E.eval]; exact bv_reloc_idx HBOL 34 15
      · simp only [SymState.toState_getReg, hbtSymPrfPost.res, RegFile.get, E.eval, BinOp.eval]
        rw [show (0x1200#64 : Word) = ADDR_HOUT from rfl, hw.1, nodeLo0_seedNode_lo]
      · simp only [SymState.toState_getReg, hbtSymPrfPost.res, RegFile.get, E.eval, BinOp.eval]
        rw [show (0x1208#64 : Word) = ADDR_HOUT + 8#64 by decide, hw.2.1, nodeLo1_seedNode_lo]
      · simp only [SymState.toState_getMem, hbtSymPrfPost.res, memEval, Addr.eval, E.eval, BinOp.eval, ADDR_ODD_SEED]
        have hne : (0x2a00#64 : Word) ≠ 0x2a08#64 := by decide
        simp only [hne, ↓reduceIte]
        rw [show (0x1210#64 : Word) = ADDR_HOUT + 16#64 by decide, hw.2.2.1, nodeLo0_seedNode_hi]
      · simp only [SymState.toState_getMem, hbtSymPrfPost.res, memEval, Addr.eval, E.eval, BinOp.eval, ADDR_ODD_SEED,
          show (0x2a00#64 + 8#64 : Word) = 0x2a08#64 by decide, ↓reduceIte]
        rw [show (0x1218#64 : Word) = ADDR_HOUT + 24#64 by decide, hw.2.2.2, nodeLo1_seedNode_hi]
      · exact (((hregsPar.mono (by decide)).trans (hregsPre.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
          (writeHash_regsPreserved _ s2 ans) (fun _ h => h) (fun _ h => h)).trans (hregsPost.mono (by decide)) (fun _ h => h) (fun _ h => h)
      · intro a ha
        have h1 : (hbtSymPrfPost.res.st.toState (writeHash s2 ans) pcPost).getMem a = (writeHash s2 ans).getMem a :=
          hmemPost a (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rw [hr]; exact ha (0x2a00, 0x2a10) (by simp))
        have h2 : (writeHash s2 ans).getMem a = s2.getMem a :=
          writeHash_memEqOutside (ranges := [(0x1200, 0x1220)]) s2 ans (fun k hk addr haddr => by
            have h0 := haddr (0x1200, 0x1220) (by simp)
            rw [hs2_12]; simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
            rcases hk with rfl | rfl | rfl | rfl <;> (intro heq; rw [heq] at h0; revert h0; decide)) a
            (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rw [hr]; exact ha (0x1200, 0x1220) (by simp))
        have h3 : s2.getMem a = s1.getMem a := hmemPre a (fun r hr => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rw [hr]; exact ha (0x1000, 0x1040) (by simp))
        rw [h1, h2, h3, hmemPar])).conseq (m₂ := 38) (by omega) ?_
  rintro t a c ⟨sHash, ans, c1, c2, ⟨c1', ⟨_, rfl⟩, _, rfl⟩, _,
    ⟨rfl, hpcT, h14, h15, hodd0, hodd1, hregs, hmem, rfl⟩, _, rfl⟩ _
  exact ⟨hpcT, h14, h15, hodd0, hodd1, hregs, hmem, by
    simp only [ExecCost.add, wirePrfHt, wirePrf, mkQuery_blocks, ORACLE_QUERY_RISCV_CYCLES]⟩

private theorem hbolOddStep_spec (pair : Nat) (sd : Node) (hp : pair < 16)
    (s : MachineState) (hpc : s.pc = HBOL + BitVec.ofNat 64 (4 * 7))
    (hs8 : s.getReg .x24 = BitVec.ofNat 64 (2 * pair + 1))
    (hodd0 : s.getMem ADDR_ODD_SEED = nodeLo0 sd)
    (hodd1 : s.getMem (ADDR_ODD_SEED + 8#64) = nodeLo1 sd) :
    ∃ t : MachineState,
      Steps signImage s 6 6 t ∧
      t.pc = HBOL + BitVec.ofNat 64 (4 * 49) ∧
      t.getReg .x14 = nodeLo0 sd ∧
      t.getReg .x15 = nodeLo1 sd ∧
      RegsPreserved [.x5, .x6, .x14, .x15] s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have hsubPar : CodeAt signImage (HBOL + BitVec.ofNat 64 (4 * 7)) hbtBlkChainPar := by
    rw [← hbol_eq_par]; exact hbol_sub 7 2 (by decide)
  have hsubOdd : CodeAt signImage (HBOL + BitVec.ofNat 64 (4 * 45)) hbtBlkOddSeed := by
    rw [← hbol_eq_odd]; exact hbol_sub 45 4 (by decide)
  have hstPar := symRun_reloc hbtSymChainPar hbtIndepChainPar hsubPar s hpc trivial
  set s1 := hbtSymChainPar.res.st.toState s (hbtSymChainPar.res.pc.eval s + (HBOL + BitVec.ofNat 64 (4 * 7) - 0x1000#64))
  have hodd : (BitVec.ofNat 64 (2 * pair + 1) &&& 1#64) ≠ 0#64 := by
    intro h; have h1 := congrArg BitVec.toNat h
    rw [BitVec.toNat_and, bv_ofNat_toNat_small (by omega)] at h1
    change (2 * pair + 1 &&& 1) = 0 at h1; rw [Nat.and_one_is_mod] at h1; omega
  have hpc1 : s1.pc = HBOL + BitVec.ofNat 64 (4 * 45) := by
    simp only [s1, SymState.toState_pc, hbtSymChainPar.res, E.eval, CmpOp.eval, BinOp.eval,
      hs8, bne_iff_ne]
    rw [if_pos hodd]
    exact bv_reloc_idx HBOL 7 38
  have hregsPar : RegsPreserved [.x5] s s1 := SymState.regsPreserved hbtPresChainPar s _
  have hmemPar : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil hbtMemNilChainPar s _
  have hoblOdd : hbtSymOddSeed.res.obligs s1 := by
    simp [Result.obligs, hbtSymOddSeed.res, Oblig.all, Oblig.holds, Addr.eval, E.eval]
  have hstOdd := symRun_reloc hbtSymOddSeed hbtIndepOddSeed hsubOdd s1 hpc1 hoblOdd
  refine ⟨_, Steps.of_eq (hstPar.trans hstOdd) rfl rfl, ?_, ?_, ?_,
    hregsPar.trans (SymState.regsPreserved hbtPresOddSeed s1 _) (by decide) (by decide),
    fun a => (SymState.memEq_of_nil hbtMemNilOddSeed s1 _ a).trans (hmemPar a)⟩
  · simp only [SymState.toState_pc, hbtSymOddSeed.res, E.eval]; exact bv_reloc_idx HBOL 45 4
  · simp only [SymState.toState_getReg, hbtSymOddSeed.res, RegFile.get, E.eval, BinOp.eval]
    rw [hmemPar, show (0x2a00#64 : Word) = ADDR_ODD_SEED from rfl, hodd0]
  · simp only [SymState.toState_getReg, hbtSymOddSeed.res, RegFile.get, E.eval, BinOp.eval]
    rw [hmemPar, show (0x2a08#64 : Word) = ADDR_ODD_SEED + 8#64 by decide, hodd1]

/-! ### 4. Chain body + chain done (rel 49 → rel 7 or rel 69) -/

private theorem hbolChainStep_spec (layer tree leaf ci maxStep L : Nat) (ends : List Node) (sd : Node)
    (hl : layer < 16) (hlf : leaf < 4096) (hci : ci < L) (hL : L ≤ 24) (hms : maxStep ≤ 79)
    (hlen : ends.length = ci) (hsd_hi : nodeHi sd = false)
    (s : MachineState) (hpc : s.pc = HBOL + BitVec.ofNat 64 (4 * 49))
    (hs1 : s.getReg .x9 = BitVec.ofNat 64 layer)
    (hs2 : s.getReg .x18 = BitVec.ofNat 64 tree)
    (hs6 : s.getReg .x22 = BitVec.ofNat 64 leaf)
    (hs8 : s.getReg .x24 = BitVec.ofNat 64 ci)
    (hs9 : s.getReg .x25 = BitVec.ofNat 64 (hiMaskOf ends.reverse))
    (hs10 : s.getReg .x26 = BitVec.ofNat 64 L)
    (hs11 : s.getReg .x27 = BitVec.ofNat 64 maxStep)
    (ha4 : s.getReg .x14 = nodeLo0 sd)
    (ha5 : s.getReg .x15 = nodeLo1 sd)
    (ha7 : s.getReg .x17 = 1#64) :
    SimRun signImage s (chainM layer tree leaf ci 0 maxStep sd) 2200
      (fun t e cost =>
        t.pc = (if ci + 1 < L then HBOL + BitVec.ofNat 64 (4 * 7) else HBOL + BitVec.ofNat 64 (4 * 69)) ∧
        t.getReg .x24 = BitVec.ofNat 64 (ci + 1) ∧
        t.getReg .x25 = BitVec.ofNat 64 (hiMaskOf (e :: ends).reverse) ∧
        t.getMem (ADDR_EBUF + BitVec.ofNat 64 (16 * ci)) = nodeLo0 e ∧
        t.getMem (ADDR_EBUF + BitVec.ofNat 64 (16 * ci + 8)) = nodeLo1 e ∧
        RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x24, .x25, .x28, .x29, .x30, .x31] s t ∧
        MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220), (0x2800 + 16 * ci, 0x2800 + 16 * ci + 16)] s t ∧
        cost.steps ≤ 2200 ∧ cost.cycles ≤ 12700) := by
  have hsubPre := hbol_sub 49 9 (by decide)
  have hsubPost := hbol_sub 59 10 (by decide)
  have hstPre := symRun_reloc hbolSymChainPre hbolIndepChainPre hsubPre s hpc trivial
  set s1 := hbolSymChainPre.res.st.toState s (hbolSymChainPre.res.pc.eval s + (HBOL + BitVec.ofNat 64 (4 * 49) - 0x1000#64))
  have hpc1 : s1.pc = HBOL + BitVec.ofNat 64 (4 * 58) := by
    simp only [s1, SymState.toState_pc, hbolSymChainPre.res, E.eval]; exact bv_reloc_idx HBOL 49 9
  have hregsPre : RegsPreserved [.x7, .x10, .x11, .x12, .x13, .x16] s s1 :=
    SymState.regsPreserved hbolPresChainPre s _
  have hmemPre : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil hbolMemNilChainPre s _
  have hstJal := hbolCallRC s1 hpc1
  set s2 := (s1.setReg .x1 (HBOL + BitVec.ofNat 64 (4 * 59))).setPC Machine.AutoLayout.SG_PC_run_chain
  have hregs12 : RegsPreserved [.x1] s1 s2 :=
    (setReg_regsPreserved (by decide) s1 _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
  have ha0 : s2.getReg .x10 = packHdr0 TAG_CIRCUIT KIND_F_HT layer leaf ci 0 0 := by
    rw [hregs12 .x10 (by decide)]
    simp only [s1, SymState.toState_getReg, hbolSymChainPre.res, RegFile.get, E.eval, BinOp.eval, hs1, hs6, hs8]
    have hsh12 : (12#64 : Word).toNat % 64 = 12 := rfl
    have hsh16 : (16#64 : Word).toNat % 64 = 16 := rfl
    have hsh28 : (28#64 : Word).toNat % 64 = 28 := rfl
    rw [hsh12, hsh16, hsh28]
    exact packHdr0_F_ht layer leaf ci hl hlf (by omega)
  have ha1 : s2.getReg .x11 = BitVec.ofNat 64 tree := by
    rw [hregs12 .x11 (by decide)]
    simp only [s1, SymState.toState_getReg, hbolSymChainPre.res, RegFile.get, E.eval, BinOp.eval, hs2]
  have ha2 : s2.getReg .x12 = BitVec.ofNat 64 0 := by
    rw [hregs12 .x12 (by decide)]
    simp only [s1, SymState.toState_getReg, hbolSymChainPre.res, RegFile.get, E.eval, BinOp.eval]
  have ha3 : s2.getReg .x13 = BitVec.ofNat 64 maxStep := by
    rw [hregs12 .x13 (by decide)]
    simp only [s1, SymState.toState_getReg, hbolSymChainPre.res, RegFile.get, E.eval, BinOp.eval, hs11]
  have ha4' : s2.getReg .x14 = nodeLo0 sd := by rw [hregs12 .x14 (by decide), hregsPre .x14 (by decide), ha4]
  have ha5' : s2.getReg .x15 = nodeLo1 sd := by rw [hregs12 .x15 (by decide), hregsPre .x15 (by decide), ha5]
  have ha6' : s2.getReg .x16 = BitVec.ofNat 64 (nodeHiBit sd) := by
    rw [hregs12 .x16 (by decide)]
    simp only [s1, SymState.toState_getReg, hbolSymChainPre.res, RegFile.get, E.eval, BinOp.eval,
      nodeHiBit, hsd_hi]; decide
  have ha7' : s2.getReg .x17 = BitVec.ofNat 64 1 := by
    rw [hregs12 .x17 (by decide), hregsPre .x17 (by decide), ha7]
  have hrc := runChain_spec CarryMachine.CodeAt.codeAt_runChain_sign KIND_F_HT layer tree leaf ci 1 0 maxStep sd
    (by decide) hl hlf (by omega) (by decide) (by omega) s2 rfl ha0 ha1 ha2 ha3 ha4' ha5' ha6' ha7'
  rw [chainWireM_F] at hrc
  have hrc' := SimRun.steps_then (Steps.of_eq (hstPre.trans hstJal) rfl rfl : Steps signImage s 10 10 s2) hrc
  rw [← bind_pure (chainM layer tree leaf ci 0 maxStep sd)]
  refine (SimRun.bind (ideal₂ := fun e => pure e) (m₂ := 10)
    (P₂ := fun _ e _ t e' c₂ =>
      e' = e ∧
      t.pc = (if ci + 1 < L then HBOL + BitVec.ofNat 64 (4 * 7) else HBOL + BitVec.ofNat 64 (4 * 69)) ∧
      t.getReg .x24 = BitVec.ofNat 64 (ci + 1) ∧
      t.getReg .x25 = BitVec.ofNat 64 (hiMaskOf (e :: ends).reverse) ∧
      t.getMem (ADDR_EBUF + BitVec.ofNat 64 (16 * ci)) = nodeLo0 e ∧
      t.getMem (ADDR_EBUF + BitVec.ofNat 64 (16 * ci + 8)) = nodeLo1 e ∧
      RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x24, .x25, .x28, .x29, .x30, .x31] s t ∧
      MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220), (0x2800 + 16 * ci, 0x2800 + 16 * ci + 16)] s t ∧
      c₂ = ⟨10, 10, 0, 0⟩)
    hrc' (fun s3 e c1 ⟨c1', ⟨hpc3, h14, h15, h16, hregsRC, hmemRC, hcRC⟩, _, _⟩ _ => by
      have hpc3' : s3.pc = HBOL + BitVec.ofNat 64 (4 * 59) := by
        rw [hpc3]; change ((s1.setReg .x1 _).setPC _).getReg .x1 &&& ~~~1#64 = _
        rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)]
        exact bv_add_align4 HBOL hbolBase_al 59
      have hs8' : s3.getReg .x24 = BitVec.ofNat 64 ci := by
        rw [hregsRC .x24 (by decide), hregs12 .x24 (by decide), hregsPre .x24 (by decide), hs8]
      have hs9' : s3.getReg .x25 = BitVec.ofNat 64 (hiMaskOf ends.reverse) := by
        rw [hregsRC .x25 (by decide), hregs12 .x25 (by decide), hregsPre .x25 (by decide), hs9]
      have hs10' : s3.getReg .x26 = BitVec.ofNat 64 L := by
        rw [hregsRC .x26 (by decide), hregs12 .x26 (by decide), hregsPre .x26 (by decide), hs10]
      have hsh4 : (4#64 : Word).toNat % 64 = 4 := rfl
      have haddr0 : BitVec.ofNat 64 ci <<< 4 + 0x2800#64 = ADDR_EBUF + BitVec.ofNat 64 (16 * ci) := by
        rw [bv_ofNat_shl, BitVec.add_comm, show ADDR_EBUF = 0x2800#64 from rfl]; congr 2; omega
      have haddr8 : BitVec.ofNat 64 ci <<< 4 + 0x2808#64 = ADDR_EBUF + BitVec.ofNat 64 (16 * ci + 8) := by
        rw [show (0x2808#64 : Word) = 0x2800#64 + 8#64 by decide, ← BitVec.add_assoc, haddr0,
          BitVec.add_assoc, show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add]
      have h0_nat : (ADDR_EBUF + BitVec.ofNat 64 (16 * ci)).toNat = 0x2800 + 16 * ci := by
        simp only [ADDR_EBUF, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      have h8_nat : (ADDR_EBUF + BitVec.ofNat 64 (16 * ci + 8)).toNat = 0x2800 + 16 * ci + 8 := by
        simp only [ADDR_EBUF, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      have hobl : hbolSymChainPost.res.obligs s3 := by
        simp only [Result.obligs, hbolSymChainPost.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
          hs8', hsh4, haddr0, haddr8]
        refine ⟨accessValid_of_nat _ 8 (by rw [h8_nat]; unfold MEMORY_BYTES; omega) (by rw [h8_nat]; omega),
          accessValid_of_nat _ 8 (by rw [h0_nat]; unfold MEMORY_BYTES; omega) (by rw [h0_nat]; omega)⟩
      have hstPost : Steps signImage s3 10 10 _ := Steps.of_eq (symRun_reloc hbolSymChainPost hbolIndepChainPost hsubPost s3 hpc3' hobl) rfl rfl
      refine (SimRun.of_steps_val e hstPost).conseq le_rfl ?_
      rintro t e' c₂ ⟨rfl, ha', rfl⟩ _
      set pcPost := hbolSymChainPost.res.pc.eval s3 + (HBOL + BitVec.ofNat 64 (4 * 59) - 0x1000#64)
      have hregsPost : RegsPreserved [.x5, .x6, .x24, .x25] s3 (hbolSymChainPost.res.st.toState s3 pcPost) :=
        SymState.regsPreserved hbolPresChainPost s3 pcPost
      have hmemPost : MemEqOutside [(0x2800 + 16 * ci, 0x2800 + 16 * ci + 16)] s3
          (hbolSymChainPost.res.st.toState s3 pcPost) := by
        apply SymState.memEqOutside s3 pcPost
        intro kv hkv a ha
        have h1 := ha (0x2800 + 16 * ci, 0x2800 + 16 * ci + 16) (by simp)
        simp only [hbolSymChainPost.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
        rcases hkv with rfl | rfl
        · simp only [Addr.eval, E.eval, BinOp.eval, hs8', hsh4, haddr8]; intro heq; rw [heq, h8_nat] at h1; omega
        · simp only [Addr.eval, E.eval, BinOp.eval, hs8', hsh4, haddr0]; intro heq; rw [heq, h0_nat] at h1; omega
      refine ⟨ha', ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
      · have hslt : BitVec.slt (BitVec.ofNat 64 ci + 1#64) (BitVec.ofNat 64 L) = decide (ci + 1 < L) := by
          rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
          exact bv_ofNat_slt_small (by omega) (by omega)
        simp only [SymState.toState_pc, pcPost, hbolSymChainPost.res, E.eval, CmpOp.eval, BinOp.eval, hs8', hs10', hslt]
        by_cases hlt : ci + 1 < L
        · simp only [hlt, decide_true, ↓reduceIte]
          exact bv_reloc_back HBOL 59 52 (by decide) (by decide)
        · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
          exact bv_reloc_idx HBOL 59 10
      · simp only [SymState.toState_getReg, hbolSymChainPost.res, RegFile.get, E.eval, BinOp.eval, hs8']
        rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
      · simp only [SymState.toState_getReg, hbolSymChainPost.res, RegFile.get, E.eval, BinOp.eval, hs9', h16, hs8']
        have hmod : (BitVec.ofNat 64 ci).toNat % 64 = ci := by rw [bv_ofNat_toNat_small (by omega)]; omega
        rw [hmod]
        have hlt_m : hiMaskOf ends.reverse < 2 ^ ci := by
          have := hiMaskOf_lt_pow ends.reverse; rwa [List.length_reverse, hlen] at this
        have hb_lt : nodeHiBit e * 2 ^ ci < 2 ^ 64 := by
          have hb : nodeHiBit e ≤ 1 := by unfold nodeHiBit; split <;> decide
          calc nodeHiBit e * 2 ^ ci ≤ 1 * 2 ^ 23 := Nat.mul_le_mul hb (Nat.pow_le_pow_right (by decide) (by omega))
            _ < 2 ^ 64 := by norm_num
        rw [bv_or_shift_eq_add hlt_m (by omega) hb_lt, List.reverse_cons, hiMaskOf_append_singleton,
          List.length_reverse, hlen]
      · simp only [SymState.toState_getMem, hbolSymChainPost.res, memEval, Addr.eval, E.eval, BinOp.eval,
          hs8', hsh4, haddr0, haddr8, h14]
        have hne : ADDR_EBUF + BitVec.ofNat 64 (16 * ci) ≠ ADDR_EBUF + BitVec.ofNat 64 (16 * ci + 8) := by
          intro heq; have := congrArg BitVec.toNat heq; rw [h0_nat, h8_nat] at this; omega
        simp only [hne, ↓reduceIte]
      · simp only [SymState.toState_getMem, hbolSymChainPost.res, memEval, Addr.eval, E.eval, BinOp.eval,
          hs8', hsh4, haddr8, h15, ↓reduceIte]
      · exact (((hregsPre.mono (by decide)).trans (hregs12.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
          (hregsRC.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
          (hregsPost.mono (by decide)) (fun _ h => h) (fun _ h => h)
      · intro a ha
        have h1 : (hbolSymChainPost.res.st.toState s3 pcPost).getMem a = s3.getMem a := hmemPost a (fun r hr => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rw [hr]; exact ha (0x2800 + 16 * ci, 0x2800 + 16 * ci + 16) (by simp))
        have h2 : s3.getMem a = s2.getMem a := hmemRC a (fun r hr => by
          simp only [runChainMem, List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl
          · exact ha (0x1000, 0x1040) (by simp)
          · exact ha (0x1200, 0x1220) (by simp))
        rw [h1, h2]; exact hmemPre a)).conseq (m₂ := 2200) (by omega) ?_
  rintro t e c ⟨s3, e0, c1, c2, ⟨c1', ⟨_, _, _, _, _, _, hcRC⟩, _, rfl⟩, _,
    ⟨rfl, hpcT, h24, h25, heb0, heb1, hregs, hmem, rfl⟩, _, rfl⟩ _
  have ⟨hstRC, hcyRC⟩ := runChain_bounds 1 0 maxStep c1' hcRC
  exact ⟨hpcT, h24, h25, heb0, heb1, hregs, hmem,
    by simp only [ExecCost.add]; omega, by simp only [ExecCost.add]; omega⟩

/-! ### 5. Pair loop simulating `leafM.goPairs ... none` -/

private theorem hbolPairLoop_spec (skSeed : BitVec 128) (layer tree leaf L maxStep : Nat)
    (hl : layer < 16) (hlf : leaf < 4096) (hL : L ≤ 24) (hL_eq : L = htL layer)
    (hms : maxStep ≤ 79) :
    ∀ (rem pair : Nat) (ends : List Node) (saved : List Node) (s : MachineState),
      2 * pair ≤ L → rem = (L + 1) / 2 - pair →
      ends.length = 2 * pair →
      s.pc = (if 2 * pair < L then HBOL + BitVec.ofNat 64 (4 * 7) else HBOL + BitVec.ofNat 64 (4 * 69)) →
      s.getReg .x9 = BitVec.ofNat 64 layer →
      s.getReg .x18 = BitVec.ofNat 64 tree →
      s.getReg .x22 = BitVec.ofNat 64 leaf →
      s.getReg .x24 = BitVec.ofNat 64 (2 * pair) →
      s.getReg .x25 = BitVec.ofNat 64 (hiMaskOf ends.reverse) →
      s.getReg .x26 = BitVec.ofNat 64 L →
      s.getReg .x27 = BitVec.ofNat 64 maxStep →
      s.getReg .x17 = 1#64 →
      s.getMem 16#64 = skSeed.extractLsb' 0 64 →
      s.getMem 24#64 = skSeed.extractLsb' 64 64 →
      (∀ i < 2 * pair, s.getMem (ADDR_EBUF + BitVec.ofNat 64 (16 * i)) = nodeLo0 (ends.reverse.getD i 0) ∧
        s.getMem (ADDR_EBUF + BitVec.ofNat 64 (16 * i + 8)) = nodeLo1 (ends.reverse.getD i 0)) →
      SimRun signImage s (leafM.goPairs skSeed layer tree leaf none L maxStep pair rem ends saved)
        (4500 * rem)
        (fun t res cost =>
          t.pc = HBOL + BitVec.ofNat 64 (4 * 69) ∧
          res.1.length = L ∧
          t.getReg .x25 = BitVec.ofNat 64 (hiMaskOf res.1) ∧
          (∀ i < L, t.getMem (ADDR_EBUF + BitVec.ofNat 64 (16 * i)) = nodeLo0 (res.1.getD i 0) ∧
            t.getMem (ADDR_EBUF + BitVec.ofNat 64 (16 * i + 8)) = nodeLo1 (res.1.getD i 0)) ∧
          RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x24, .x25, .x28, .x29, .x30, .x31] s t ∧
          MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220), (0x2800, 0x2980), (0x2a00, 0x2a10)] s t ∧
          cost.steps ≤ 4500 * rem ∧ cost.cycles ≤ 26000 * rem) := by
  intro rem
  induction rem with
  | zero =>
    intro pair ends saved s hpair hrem_eq hlen hpc _ _ _ _ hs9 _ _ _ _ _ hebuf
    have heq : 2 * pair = L := by omega
    rw [if_neg (by omega)] at hpc
    unfold leafM.goPairs
    refine (SimRun.of_steps_val (ends.reverse, saved.reverse) (Steps.refl s)).conseq (m₂ := 4500 * 0) (by omega) ?_
    rintro t res c ⟨rfl, rfl, rfl⟩ _
    exact ⟨hpc, by rw [List.length_reverse, hlen, heq], hs9, fun i hi => hebuf i (by omega),
      RegsPreserved.refl _ _, MemEqOutside.refl _ _, by omega, by omega⟩
  | succ rem ih =>
    intro pair ends saved s hpair hrem_eq hlen hpc hs1 hs2 hs6 hs8 hs9 hs10 hs11 ha7 hsk0 hsk1 hebuf
    have hlt : 2 * pair < L := by omega
    rw [if_pos hlt] at hpc
    have hp16 : pair < 16 := by omega
    have hprf := hbolPrfStep_spec skSeed layer tree leaf pair hl hlf hp16 s hpc hs1 hs2 hs6 hs8 hsk0 hsk1
    unfold leafM.goPairs
    refine (SimRun.bind hprf (fun s1 ans c0 ⟨hpc1, h14, h15, hodd0, hodd1, hregsP, hmemP, hc0⟩ _ => by
      have hc0_step := hbolChainStep_spec layer tree leaf (2 * pair) maxStep L ends
        (seedNode (ans.extractLsb' 0 128)) hl hlf hlt hL hms hlen (nodeHi_seedNode _) s1 hpc1
        (by rw [hregsP .x9 (by decide), hs1]) (by rw [hregsP .x18 (by decide), hs2])
        (by rw [hregsP .x22 (by decide), hs6]) (by rw [hregsP .x24 (by decide), hs8])
        (by rw [hregsP .x25 (by decide), hs9]) (by rw [hregsP .x26 (by decide), hs10])
        (by rw [hregsP .x27 (by decide), hs11]) h14 h15 (by rw [hregsP .x17 (by decide), ha7])
      simp only [chainWithSave, bind_assoc, pure_bind]
      refine SimRun.bind (m₂ := 6 + 2200 + 4500 * rem)
        (P₂ := fun _ _ _ t (res : List Node × List Node) c =>
          t.pc = HBOL + BitVec.ofNat 64 (4 * 69) ∧
          res.1.length = L ∧
          t.getReg .x25 = BitVec.ofNat 64 (hiMaskOf res.1) ∧
          (∀ i < L, t.getMem (ADDR_EBUF + BitVec.ofNat 64 (16 * i)) = nodeLo0 (res.1.getD i 0) ∧
            t.getMem (ADDR_EBUF + BitVec.ofNat 64 (16 * i + 8)) = nodeLo1 (res.1.getD i 0)) ∧
          RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x24, .x25, .x28, .x29, .x30, .x31] s t ∧
          MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220), (0x2800, 0x2980), (0x2a00, 0x2a10)] s t ∧
          c.steps ≤ 6 + 2200 + 4500 * rem ∧ c.cycles ≤ 6 + 12700 + 26000 * rem)
        hc0_step (fun s2 e0 c1 ⟨hpc2, hs8_2, hs9_2, heb0_0, heb0_1, hregs0, hmem0, hst0, hcy0⟩ _ => by
        have hmemP0 : MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220), (0x2800, 0x2980), (0x2a00, 0x2a10)] s s2 := by
          intro a ha
          have hm0 : s2.getMem a = s1.getMem a := hmem0 a (fun r hr => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl | rfl | rfl
            · exact ha (0x1000, 0x1040) (by simp)
            · exact ha (0x1200, 0x1220) (by simp)
            · rcases ha (0x2800, 0x2980) (by simp) with h | h <;> [left; right] <;> omega)
          have hmP : s1.getMem a = s.getMem a := hmemP a (fun r hr => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl | rfl | rfl
            · exact ha (0x1000, 0x1040) (by simp)
            · exact ha (0x1200, 0x1220) (by simp)
            · exact ha (0x2a00, 0x2a10) (by simp))
          rw [hm0, hmP]
        have hregsP0 : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x24, .x25, .x28, .x29, .x30, .x31] s s2 :=
          (hregsP.mono (by decide)).trans hregs0 (fun _ h => h) (fun _ h => h)
        have hebuf2 : ∀ i < 2 * pair + 1,
            s2.getMem (ADDR_EBUF + BitVec.ofNat 64 (16 * i)) = nodeLo0 ((e0 :: ends).reverse.getD i 0) ∧
            s2.getMem (ADDR_EBUF + BitVec.ofNat 64 (16 * i + 8)) = nodeLo1 ((e0 :: ends).reverse.getD i 0) := by
          intro i hi
          rw [List.reverse_cons]
          by_cases hie : i = 2 * pair
          · subst hie
            simp [List.getD_eq_getElem?_getD, List.getElem?_append_right, hlen]
            exact ⟨heb0_0, heb0_1⟩
          · have hilt : i < 2 * pair := by omega
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [List.length_reverse, hlen]; exact hilt), ← List.getD_eq_getElem?_getD]
            have ha0 : (ADDR_EBUF + BitVec.ofNat 64 (16 * i)).toNat = 0x2800 + 16 * i := by
              simp only [ADDR_EBUF, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
            have ha8 : (ADDR_EBUF + BitVec.ofNat 64 (16 * i + 8)).toNat = 0x2800 + 16 * i + 8 := by
              simp only [ADDR_EBUF, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
            rw [hmem0 _ (fun r hr => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                rcases hr with rfl | rfl | rfl <;> (rw [ha0]; omega)),
              hmemP _ (fun r hr => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                rcases hr with rfl | rfl | rfl <;> (rw [ha0]; omega)),
              hmem0 _ (fun r hr => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                rcases hr with rfl | rfl | rfl <;> (rw [ha8]; omega)),
              hmemP _ (fun r hr => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                rcases hr with rfl | rfl | rfl <;> (rw [ha8]; omega))]
            exact hebuf i hilt
        by_cases hlt1 : 2 * pair + 1 < L
        · rw [if_pos hlt1] at hpc2
          simp only [hlt1, ↓reduceIte]
          have hodd0_2 : s2.getMem ADDR_ODD_SEED = nodeLo0 (seedNode (ans.extractLsb' 128 128)) := by
            rw [hmem0 ADDR_ODD_SEED (fun r hr => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
              rcases hr with rfl | rfl | rfl <;> (simp only [ADDR_ODD_SEED, BitVec.toNat_ofNat]; omega))]
            exact hodd0
          have hodd1_2 : s2.getMem (ADDR_ODD_SEED + 8#64) = nodeLo1 (seedNode (ans.extractLsb' 128 128)) := by
            rw [hmem0 (ADDR_ODD_SEED + 8#64) (fun r hr => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
              rcases hr with rfl | rfl | rfl <;> (simp only [ADDR_ODD_SEED, BitVec.toNat_add, BitVec.toNat_ofNat]; omega))]
            exact hodd1
          obtain ⟨s3, hstOdd, hpc3, h14_3, h15_3, hregsOdd, hmemOdd⟩ :=
            hbolOddStep_spec pair (seedNode (ans.extractLsb' 128 128)) hp16 s2 hpc2 hs8_2 hodd0_2 hodd1_2
          have hc1_step := hbolChainStep_spec layer tree leaf (2 * pair + 1) maxStep L (e0 :: ends)
            (seedNode (ans.extractLsb' 128 128)) hl hlf hlt1 hL hms (by simp [hlen]) (nodeHi_seedNode _) s3 hpc3
            (by rw [hregsOdd .x9 (by decide), hregsP0 .x9 (by decide), hs1])
            (by rw [hregsOdd .x18 (by decide), hregsP0 .x18 (by decide), hs2])
            (by rw [hregsOdd .x22 (by decide), hregsP0 .x22 (by decide), hs6])
            (by rw [hregsOdd .x24 (by decide), hs8_2])
            (by rw [hregsOdd .x25 (by decide), hs9_2])
            (by rw [hregsOdd .x26 (by decide), hregsP0 .x26 (by decide), hs10])
            (by rw [hregsOdd .x27 (by decide), hregsP0 .x27 (by decide), hs11])
            h14_3 h15_3 (by rw [hregsOdd .x17 (by decide), hregsP0 .x17 (by decide), ha7])
          refine (SimRun.bind (m₂ := 4500 * rem)
            (P₂ := fun _ _ _ t (res : List Node × List Node) c =>
              t.pc = HBOL + BitVec.ofNat 64 (4 * 69) ∧
              res.1.length = L ∧
              t.getReg .x25 = BitVec.ofNat 64 (hiMaskOf res.1) ∧
              (∀ i < L, t.getMem (ADDR_EBUF + BitVec.ofNat 64 (16 * i)) = nodeLo0 (res.1.getD i 0) ∧
                t.getMem (ADDR_EBUF + BitVec.ofNat 64 (16 * i + 8)) = nodeLo1 (res.1.getD i 0)) ∧
              RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x24, .x25, .x28, .x29, .x30, .x31] s t ∧
              MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220), (0x2800, 0x2980), (0x2a00, 0x2a10)] s t ∧
              c.steps ≤ 4500 * rem ∧ c.cycles ≤ 26000 * rem)
            (SimRun.steps_then hstOdd hc1_step) (fun s4 e1 c2 ⟨c2', ⟨hpc4, hs8_4, hs9_4, heb1_0, heb1_1, hregs1, hmem1, hst1, hcy1⟩, _, hc2⟩ _ => by
            have hregsP1 : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x24, .x25, .x28, .x29, .x30, .x31] s s4 :=
              hregsP0.trans ((hregsOdd.mono (by decide)).trans hregs1 (fun _ h => h) (fun _ h => h)) (fun _ h => h) (fun _ h => h)
            have hmemP1 : MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220), (0x2800, 0x2980), (0x2a00, 0x2a10)] s s4 := by
              intro a ha
              rw [hmem1 a (fun r hr => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                rcases hr with rfl | rfl | rfl
                · exact ha (0x1000, 0x1040) (by simp)
                · exact ha (0x1200, 0x1220) (by simp)
                · rcases ha (0x2800, 0x2980) (by simp) with h | h <;> [left; right] <;> omega),
                hmemOdd a, hmemP0 a ha]
            have hebuf4 : ∀ i < 2 * (pair + 1),
                s4.getMem (ADDR_EBUF + BitVec.ofNat 64 (16 * i)) = nodeLo0 ((e1 :: e0 :: ends).reverse.getD i 0) ∧
                s4.getMem (ADDR_EBUF + BitVec.ofNat 64 (16 * i + 8)) = nodeLo1 ((e1 :: e0 :: ends).reverse.getD i 0) := by
              intro i hi
              rw [List.reverse_cons]
              by_cases hie : i = 2 * pair + 1
              · subst hie
                simp [List.getD_eq_getElem?_getD, List.getElem?_append_right, hlen]
                exact ⟨heb1_0, heb1_1⟩
              · have hilt : i < 2 * pair + 1 := by omega
                rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [hlen]; omega), ← List.getD_eq_getElem?_getD]
                have ha0 : (ADDR_EBUF + BitVec.ofNat 64 (16 * i)).toNat = 0x2800 + 16 * i := by
                  simp only [ADDR_EBUF, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
                have ha8 : (ADDR_EBUF + BitVec.ofNat 64 (16 * i + 8)).toNat = 0x2800 + 16 * i + 8 := by
                  simp only [ADDR_EBUF, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
                rw [hmem1 _ (fun r hr => by
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                    rcases hr with rfl | rfl | rfl <;> (rw [ha0]; omega)),
                  hmemOdd,
                  hmem1 _ (fun r hr => by
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                    rcases hr with rfl | rfl | rfl <;> (rw [ha8]; omega)),
                  hmemOdd]
                exact hebuf2 i hilt
            have hih := ih (pair + 1) (e1 :: e0 :: ends) saved s4 (by omega) (by omega)
              (by simp [hlen]; omega)
              (by rwa [show 2 * pair + 1 + 1 = 2 * (pair + 1) by omega] at hpc4)
              (by rw [hregsP1 .x9 (by decide), hs1]) (by rw [hregsP1 .x18 (by decide), hs2])
              (by rw [hregsP1 .x22 (by decide), hs6])
              (by rwa [show 2 * pair + 1 + 1 = 2 * (pair + 1) by omega] at hs8_4)
              hs9_4 (by rw [hregsP1 .x26 (by decide), hs10]) (by rw [hregsP1 .x27 (by decide), hs11])
              (by rw [hregsP1 .x17 (by decide), ha7])
              (by rw [hmemP1 16#64 (by decide)]; exact hsk0)
              (by rw [hmemP1 24#64 (by decide)]; exact hsk1) hebuf4
            exact hih.conseq le_rfl (fun t res c3 ⟨htpc, hlen', h25, heb', hregsI, hmemI, hstI, hcyI⟩ _ =>
              ⟨htpc, hlen', h25, heb', hregsP1.trans hregsI (fun _ h => h) (fun _ h => h),
               fun a ha => (hmemI a ha).trans (hmemP1 a ha), hstI, hcyI⟩))).conseq (by omega)
            (by rintro t res c ⟨s4, e1, c2, c3, ⟨c2', ⟨_, _, _, _, _, _, _, hst1, hcy1⟩, _, rfl⟩, _,
                  ⟨htpc, hlen', h25, heb', hregs, hmem, hstI, hcyI⟩, _, rfl⟩ _
                exact ⟨htpc, hlen', h25, heb', hregs, hmem,
                  by simp only [ExecCost.add]; omega, by simp only [ExecCost.add]; omega⟩)
        · rw [if_neg hlt1] at hpc2
          simp only [hlt1, ↓reduceIte]
          have hrem0 : rem = 0 := by omega
          subst hrem0
          unfold leafM.goPairs
          refine (SimRun.of_steps_val ((e0 :: ends).reverse, saved.reverse) (Steps.refl s2)).conseq (by omega) ?_
          rintro t res c ⟨rfl, rfl, rfl⟩ _
          exact ⟨hpc2, by rw [List.length_reverse, List.length_cons, hlen]; omega, hs9_2, fun i hi => hebuf2 i (by omega),
            hregsP0, hmemP0, by simp, by simp⟩))).conseq (by omega) ?_
    rintro t res c ⟨s1, ans, c0, c1, ⟨_, _, _, _, _, _, _, rfl⟩, _,
      ⟨s2, e0, c1a, c1b, ⟨_, _, _, _, _, _, _, hst0, hcy0⟩, _,
        ⟨htpc, hlen', h25, heb', hregs, hmem, hstR, hcyR⟩, _, rfl⟩, _, rfl⟩ _
    exact ⟨htpc, hlen', h25, heb', hregs, hmem,
      by simp only [ExecCost.add]; omega, by simp only [ExecCost.add]; omega⟩

/-! ### 6. WOTS leaf compression (rel 69 → rel 104) -/

private theorem hbolCopyLoop_spec :
    ∀ (rem done : Nat) (s : MachineState),
      1 ≤ rem → done + rem ≤ 48 →
      s.pc = HBOL + BitVec.ofNat 64 (4 * 83) →
      s.getReg .x7 = ADDR_EBUF + BitVec.ofNat 64 (8 * done) →
      s.getReg .x28 = ADDR_HBUF + BitVec.ofNat 64 (16 + 8 * done) →
      s.getReg .x29 = BitVec.ofNat 64 (8 * rem) →
      ∃ t : MachineState,
        Steps signImage s (6 * rem) (6 * rem) t ∧
        t.pc = HBOL + BitVec.ofNat 64 (4 * 89) ∧
        t.getReg .x28 = ADDR_HBUF + BitVec.ofNat 64 (16 + 8 * (done + rem)) ∧
        (∀ j < rem, t.getMem (ADDR_HBUF + BitVec.ofNat 64 (16 + 8 * (done + j))) =
          s.getMem (ADDR_EBUF + BitVec.ofNat 64 (8 * (done + j)))) ∧
        RegsPreserved [.x7, .x28, .x29, .x30] s t ∧
        MemEqOutside [(0x1010 + 8 * done, 0x1010 + 8 * (done + rem))] s t := by
  intro rem
  induction rem with
  | zero => intro _ _ h; omega
  | succ rem ih =>
    intro done s _ hle hpc hx7 hx28 hx29
    have hsub : CodeAt signImage (HBOL + BitVec.ofNat 64 (4 * 83)) hbtBlkLeafCp := by
      rw [← hbol_eq_cp]; exact hbol_sub 83 6 (by decide)
    have hsrc_nat : (ADDR_EBUF + BitVec.ofNat 64 (8 * done)).toNat = 0x2800 + 8 * done := by
      simp only [ADDR_EBUF, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hdst_nat : (ADDR_HBUF + BitVec.ofNat 64 (16 + 8 * done)).toNat = 0x1010 + 8 * done := by
      simp only [ADDR_HBUF, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hobl : hbtSymLeafCp.res.obligs s := by
      simp only [Result.obligs, hbtSymLeafCp.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
        hx7, hx28, BitVec.add_zero]
      exact ⟨accessValid_of_nat _ 8 (by rw [hdst_nat]; unfold MEMORY_BYTES; omega) (by rw [hdst_nat]; omega),
        accessValid_of_nat _ 8 (by rw [hsrc_nat]; unfold MEMORY_BYTES; omega) (by rw [hsrc_nat]; omega)⟩
    have hst : Steps signImage s 6 6 _ := Steps.of_eq (symRun_reloc hbtSymLeafCp hbtIndepLeafCp hsub s hpc hobl) rfl rfl
    set s1 := hbtSymLeafCp.res.st.toState s (hbtSymLeafCp.res.pc.eval s + (HBOL + BitVec.ofNat 64 (4 * 83) - 0x1000#64))
    have hregs1 : RegsPreserved [.x7, .x28, .x29, .x30] s s1 := SymState.regsPreserved hbtPresLeafCp s _
    have hmem1 : MemEqOutside [(0x1010 + 8 * done, 0x1010 + 8 * done + 8)] s s1 := by
      apply SymState.memEqOutside s _
      intro kv hkv a ha
      have h1 := ha (0x1010 + 8 * done, 0x1010 + 8 * done + 8) (by simp)
      simp only [hbtSymLeafCp.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      subst hkv; simp only [Addr.eval, E.eval, BinOp.eval, hx28, BitVec.add_zero]
      intro heq; rw [heq, hdst_nat] at h1; omega
    have hwr : s1.getMem (ADDR_HBUF + BitVec.ofNat 64 (16 + 8 * done)) =
        s.getMem (ADDR_EBUF + BitVec.ofNat 64 (8 * done)) := by
      simp only [s1, SymState.toState_getMem, hbtSymLeafCp.res, memEval, Addr.eval, E.eval, BinOp.eval,
        hx7, hx28, BitVec.add_zero, ↓reduceIte]
    have hx7_1 : s1.getReg .x7 = ADDR_EBUF + BitVec.ofNat 64 (8 * (done + 1)) := by
      simp only [s1, SymState.toState_getReg, hbtSymLeafCp.res, RegFile.get, E.eval, BinOp.eval, hx7]
      rw [BitVec.add_assoc, show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add, show 8 * done + 8 = 8 * (done + 1) by omega]
    have hx28_1 : s1.getReg .x28 = ADDR_HBUF + BitVec.ofNat 64 (16 + 8 * (done + 1)) := by
      simp only [s1, SymState.toState_getReg, hbtSymLeafCp.res, RegFile.get, E.eval, BinOp.eval, hx28]
      rw [BitVec.add_assoc, show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add, show 16 + 8 * done + 8 = 16 + 8 * (done + 1) by omega]
    have hsub8 : BitVec.ofNat 64 (8 * (rem + 1)) + 0xfffffffffffffff8#64 = BitVec.ofNat 64 (8 * rem) := by
      have := bv_ofNat_add_neg8 (n := 8 * (rem + 1)) (by omega) (by omega)
      simpa [show 8 * (rem + 1) - 8 = 8 * rem by omega] using this
    have hx29_1 : s1.getReg .x29 = BitVec.ofNat 64 (8 * rem) := by
      simp only [s1, SymState.toState_getReg, hbtSymLeafCp.res, RegFile.get, E.eval, BinOp.eval, hx29, hsub8]
    cases rem with
    | zero =>
      have hpc1 : s1.pc = HBOL + BitVec.ofNat 64 (4 * 89) := by
        simp only [s1, SymState.toState_pc, hbtSymLeafCp.res, E.eval, CmpOp.eval, BinOp.eval, hx29, hsub8,
          bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_idx HBOL 83 6
      refine ⟨s1, hst, hpc1, hx28_1, fun j hj => by
        have hj0 : j = 0 := by omega
        subst hj0; simpa using hwr, hregs1, hmem1⟩
    | succ rem' =>
      have hne0 : BitVec.ofNat 64 (8 * (rem' + 1)) ≠ 0#64 := by
        intro h; have := congrArg BitVec.toNat h
        rw [bv_ofNat_toNat_small (by omega)] at this; change 8 * (rem' + 1) = 0 at this; omega
      have hpc1 : s1.pc = HBOL + BitVec.ofNat 64 (4 * 83) := by
        simp only [s1, SymState.toState_pc, hbtSymLeafCp.res, E.eval, CmpOp.eval, BinOp.eval, hx29, hsub8, bne_iff_ne]
        rw [if_pos hne0]
        exact bv_reloc_self HBOL 83
      obtain ⟨t, hst2, hpc2, hx28_2, hwr2, hregs2, hmem2⟩ :=
        ih (done + 1) s1 (by omega) (by omega) hpc1 hx7_1 hx28_1 hx29_1
      refine ⟨t, Steps.of_eq (hst.trans hst2) (by omega) (by omega), hpc2,
        by rw [show done + (rem' + 1 + 1) = done + 1 + (rem' + 1) by omega]; exact hx28_2,
        fun j hj => ?_, hregs1.trans hregs2 (fun _ h => h) (fun _ h => h), ?_⟩
      · by_cases hj0 : j = 0
        · subst hj0
          have hmem2_0 : t.getMem (ADDR_HBUF + BitVec.ofNat 64 (16 + 8 * done)) =
              s1.getMem (ADDR_HBUF + BitVec.ofNat 64 (16 + 8 * done)) :=
            hmem2 _ (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rw [hr]; left; rw [hdst_nat]; omega)
          simpa [hmem2_0] using hwr
        · have hj' : j - 1 < rem' + 1 := by omega
          have h := hwr2 (j - 1) hj'
          rw [show done + 1 + (j - 1) = done + j by omega] at h
          have hsrc_eq : s1.getMem (ADDR_EBUF + BitVec.ofNat 64 (8 * (done + j))) =
              s.getMem (ADDR_EBUF + BitVec.ofNat 64 (8 * (done + j))) :=
            hmem1 _ (fun r hr => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rw [hr]; right; simp only [ADDR_EBUF, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
          rw [h, hsrc_eq]
      · intro a ha
        have h2 : t.getMem a = s1.getMem a := hmem2 a (fun r hr => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rw [hr]
          rcases ha (0x1010 + 8 * done, 0x1010 + 8 * (done + (rem' + 1 + 1))) (by simp) with h | h <;> [left; right] <;> omega)
        have h1 : s1.getMem a = s.getMem a := hmem1 a (fun r hr => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rw [hr]
          rcases ha (0x1010 + 8 * done, 0x1010 + 8 * (done + (rem' + 1 + 1))) (by simp) with h | h <;> [left; right] <;> omega)
        rw [h2, h1]

private theorem hbolZeroPadLoop_spec (W : Nat) (hW : W ≤ 56) :
    ∀ (rem done : Nat) (s : MachineState),
      1 ≤ rem → done + rem + 2 = W →
      s.pc = HBOL + BitVec.ofNat 64 (4 * 94) →
      s.getReg .x28 = ADDR_HBUF + BitVec.ofNat 64 (16 + 8 * done) →
      s.getReg .x29 = BitVec.ofNat 64 (0x1000 + 8 * W) →
      ∃ t : MachineState,
        Steps signImage s (3 * rem) (3 * rem) t ∧
        t.pc = HBOL + BitVec.ofNat 64 (4 * 97) ∧
        (∀ j < rem, t.getMem (ADDR_HBUF + BitVec.ofNat 64 (16 + 8 * (done + j))) = 0#64) ∧
        RegsPreserved [.x28] s t ∧
        MemEqOutside [(0x1010 + 8 * done, 0x1000 + 8 * W)] s t := by
  intro rem
  induction rem with
  | zero => intro _ _ h; omega
  | succ rem ih =>
    intro done s _ hsum hpc hx28 hx29
    have hsub : CodeAt signImage (HBOL + BitVec.ofNat 64 (4 * 94)) hbtBlkLeafZp := by
      rw [← hbol_eq_zp]; exact hbol_sub 94 3 (by decide)
    have hdst_nat : (ADDR_HBUF + BitVec.ofNat 64 (16 + 8 * done)).toNat = 0x1010 + 8 * done := by
      simp only [ADDR_HBUF, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hobl : hbtSymLeafZp.res.obligs s := by
      simp only [Result.obligs, hbtSymLeafZp.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
        hx28, BitVec.add_zero]
      exact accessValid_of_nat _ 8 (by rw [hdst_nat]; unfold MEMORY_BYTES; omega) (by rw [hdst_nat]; omega)
    have hst : Steps signImage s 3 3 _ := Steps.of_eq (symRun_reloc hbtSymLeafZp hbtIndepLeafZp hsub s hpc hobl) rfl rfl
    set s1 := hbtSymLeafZp.res.st.toState s (hbtSymLeafZp.res.pc.eval s + (HBOL + BitVec.ofNat 64 (4 * 94) - 0x1000#64))
    have hregs1 : RegsPreserved [.x28] s s1 := SymState.regsPreserved hbtPresLeafZp s _
    have hmem1 : MemEqOutside [(0x1010 + 8 * done, 0x1010 + 8 * done + 8)] s s1 := by
      apply SymState.memEqOutside s _
      intro kv hkv a ha
      have h1 := ha (0x1010 + 8 * done, 0x1010 + 8 * done + 8) (by simp)
      simp only [hbtSymLeafZp.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      subst hkv; simp only [Addr.eval, E.eval, BinOp.eval, hx28, BitVec.add_zero]
      intro heq; rw [heq, hdst_nat] at h1; omega
    have hwr : s1.getMem (ADDR_HBUF + BitVec.ofNat 64 (16 + 8 * done)) = 0#64 := by
      simp only [s1, SymState.toState_getMem, hbtSymLeafZp.res, memEval, Addr.eval, E.eval, BinOp.eval,
        hx28, BitVec.add_zero, ↓reduceIte]
    have hx28_1 : s1.getReg .x28 = ADDR_HBUF + BitVec.ofNat 64 (16 + 8 * (done + 1)) := by
      simp only [s1, SymState.toState_getReg, hbtSymLeafZp.res, RegFile.get, E.eval, BinOp.eval, hx28]
      rw [BitVec.add_assoc, show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add, show 16 + 8 * done + 8 = 16 + 8 * (done + 1) by omega]
    have hcmp : BitVec.ult (ADDR_HBUF + BitVec.ofNat 64 (16 + 8 * done) + 8#64) (BitVec.ofNat 64 (0x1000 + 8 * W)) =
        decide (0 < rem) := by
      rw [BitVec.ult, BitVec.toNat_add, hdst_nat, show (8#64 : Word).toNat = 8 from rfl, BitVec.toNat_ofNat]
      simp only [Nat.mod_eq_of_lt (show 0x1010 + 8 * done + 8 < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt (show 0x1000 + 8 * W < 2 ^ 64 by omega)]
      by_cases hr : 0 < rem <;> simp [hr] <;> omega
    cases rem with
    | zero =>
      have hpc1 : s1.pc = HBOL + BitVec.ofNat 64 (4 * 97) := by
        simp only [s1, SymState.toState_pc, hbtSymLeafZp.res, E.eval, CmpOp.eval, BinOp.eval, hx28, hx29, hcmp,
          Nat.lt_irrefl, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_idx HBOL 94 3
      refine ⟨s1, hst, hpc1, fun j hj => by rw [show j = 0 by omega]; simpa using hwr,
        hregs1, fun a ha => hmem1 a (fun r hr => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rw [hr]
          rcases ha (0x1010 + 8 * done, 0x1000 + 8 * W) (by simp) with h | h <;> [left; right] <;> omega)⟩
    | succ rem' =>
      have hpc1 : s1.pc = HBOL + BitVec.ofNat 64 (4 * 94) := by
        simp only [s1, SymState.toState_pc, hbtSymLeafZp.res, E.eval, CmpOp.eval, BinOp.eval, hx28, hx29, hcmp,
          Nat.zero_lt_succ, decide_true, ↓reduceIte]
        exact bv_reloc_self HBOL 94
      obtain ⟨t, hst2, hpc2, hwr2, hregs2, hmem2⟩ :=
        ih (done + 1) s1 (by omega) (by omega) hpc1 hx28_1 (by rw [hregs1 .x29 (by decide), hx29])
      refine ⟨t, Steps.of_eq (hst.trans hst2) (by omega) (by omega), hpc2, fun j hj => ?_,
        hregs1.trans hregs2 (fun _ h => h) (fun _ h => h), fun a ha => ?_⟩
      · by_cases hj0 : j = 0
        · subst hj0
          have hmem2_0 : t.getMem (ADDR_HBUF + BitVec.ofNat 64 (16 + 8 * done)) =
              s1.getMem (ADDR_HBUF + BitVec.ofNat 64 (16 + 8 * done)) :=
            hmem2 _ (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rw [hr]; left; rw [hdst_nat]; omega)
          simpa [hmem2_0] using hwr
        · have h := hwr2 (j - 1) (by omega)
          rwa [show done + 1 + (j - 1) = done + j by omega] at h
      · have h2 : t.getMem a = s1.getMem a := hmem2 a (fun r hr => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rw [hr]
          rcases ha (0x1010 + 8 * done, 0x1000 + 8 * W) (by simp) with h | h <;> [left; right] <;> omega)
        have h1 : s1.getMem a = s.getMem a := hmem1 a (fun r hr => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rw [hr]
          rcases ha (0x1010 + 8 * done, 0x1000 + 8 * W) (by simp) with h | h <;> [left; right] <;> omega)
        rw [h2, h1]

private theorem hbolLeafHash_spec (layer tree leaf L : Nat) (ends : List Node)
    (hl : layer < 16) (hlf : leaf < 4096) (hL1 : 1 ≤ L) (hL2 : L ≤ 24) (hlen : ends.length = L)
    (hblks : (16 * L + 79) / 64 = htWotsLeafBlocks layer)
    (s : MachineState) (hpc : s.pc = HBOL + BitVec.ofNat 64 (4 * 69))
    (hs1 : s.getReg .x9 = BitVec.ofNat 64 layer)
    (hs2 : s.getReg .x18 = BitVec.ofNat 64 tree)
    (hs6 : s.getReg .x22 = BitVec.ofNat 64 leaf)
    (hs9 : s.getReg .x25 = BitVec.ofNat 64 (hiMaskOf ends))
    (hs10 : s.getReg .x26 = BitVec.ofNat 64 L)
    (hebuf : ∀ i < L, s.getMem (ADDR_EBUF + BitVec.ofNat 64 (16 * i)) = nodeLo0 (ends.getD i 0) ∧
      s.getMem (ADDR_EBUF + BitVec.ofNat 64 (16 * i + 8)) = nodeLo1 (ends.getD i 0)) :
    SimRun signImage s (hQuery (wireWotsLeaf layer tree leaf ends)) 450
      (fun t ans cost =>
        t.pc = HBOL + BitVec.ofNat 64 (4 * 104) ∧
        t.getReg .x14 = nodeLo0 (merkleNodeOf ans) ∧
        t.getReg .x15 = nodeLo1 (merkleNodeOf ans) ∧
        t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit (merkleNodeOf ans)) ∧
        RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x14, .x15, .x16, .x28, .x29, .x30] s t ∧
        MemEqOutside [(0x1000, 0x11c0), (0x1200, 0x1220)] s t ∧
        cost.steps ≤ 450 ∧ cost.cycles ≤ 1300) := by
  have hsubHdr : CodeAt signImage (HBOL + BitVec.ofNat 64 (4 * 69)) hbtBlkLeafHdr := by
    rw [← hbol_eq_wlHdr]; exact hbol_sub 69 14 (by decide)
  have hsubZpSet : CodeAt signImage (HBOL + BitVec.ofNat 64 (4 * 89)) hbtBlkLeafZpSet := by
    rw [← hbol_eq_zpSet]; exact hbol_sub 89 5 (by decide)
  have hsubPre : CodeAt signImage (HBOL + BitVec.ofNat 64 (4 * 97)) hbtBlkLeafPre := by
    rw [← hbol_eq_wlPre]; exact hbol_sub 97 4 (by decide)
  have hsubRed : CodeAt signImage (HBOL + BitVec.ofNat 64 (4 * 102)) hbtBlkRed56 := by
    rw [← hbol_eq_red56]; exact hbol_sub 102 1 (by decide)
  have hB1 : 1 ≤ htWotsLeafBlocks layer := by rw [← hblks]; omega
  have hB7 : htWotsLeafBlocks layer ≤ 7 := by rw [← hblks]; omega
  -- 1. Header
  have hstHdr := symRun_reloc hbtSymLeafHdr hbtIndepLeafHdr hsubHdr s hpc
    (by simp [Result.obligs, hbtSymLeafHdr.res, Oblig.all, Oblig.holds, Addr.eval, E.eval])
  set s1 := hbtSymLeafHdr.res.st.toState s (hbtSymLeafHdr.res.pc.eval s + (HBOL + BitVec.ofNat 64 (4 * 69) - 0x1000#64))
  have hpc1 : s1.pc = HBOL + BitVec.ofNat 64 (4 * 83) := by
    simp only [s1, SymState.toState_pc, hbtSymLeafHdr.res, E.eval]; exact bv_reloc_idx HBOL 69 14
  have hregsHdr : RegsPreserved [.x5, .x6, .x7, .x28, .x29] s s1 := SymState.regsPreserved hbtPresLeafHdr s _
  have hmemHdr : MemEqOutside [(0x1000, 0x1010)] s s1 := by
    apply SymState.memEqOutside s _
    intro kv hkv a ha
    have h1 := ha (0x1000, 0x1010) (by simp)
    simp only [hbtSymLeafHdr.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl <;> (simp only [Addr.eval, E.eval, BinOp.eval]; intro heq; rw [heq] at h1; simp at h1)
  have hw0 : s1.getMem ADDR_HBUF = packHdr0 TAG_CIRCUIT KIND_WOTS_LEAF layer leaf 0 0 (hiMaskOf ends) := by
    simp only [s1, SymState.toState_getMem, hbtSymLeafHdr.res, memEval, Addr.eval, E.eval, BinOp.eval,
      hs1, hs6, hs9, ADDR_HBUF]
    simp only [show (0x1000#64 : Word) ≠ 0x1008#64 by decide, ↓reduceIte]
    have hsh12 : (12#64 : Word).toNat % 64 = 12 := rfl
    have hsh16 : (16#64 : Word).toNat % 64 = 16 := rfl
    have hsh40 : (40#64 : Word).toNat % 64 = 40 := rfl
    rw [hsh12, hsh16, hsh40]
    exact packHdr0_wotsLeaf layer leaf ends hl hlf (by omega)
  have hw1 : s1.getMem (ADDR_HBUF + BitVec.ofNat 64 8) = BitVec.ofNat 64 tree := by
    simp [s1, SymState.toState_getMem, hbtSymLeafHdr.res, memEval, Addr.eval, E.eval, BinOp.eval, ADDR_HBUF, hs2]
  -- 2. Copy loop
  have hx7_1 : s1.getReg .x7 = ADDR_EBUF + BitVec.ofNat 64 (8 * 0) := by
    simp [s1, hbtSymLeafHdr.res, RegFile.get, E.eval, ADDR_EBUF]
  have hx28_1 : s1.getReg .x28 = ADDR_HBUF + BitVec.ofNat 64 (16 + 8 * 0) := by
    simp [s1, hbtSymLeafHdr.res, RegFile.get, E.eval, BinOp.eval, ADDR_HBUF]
  have hx29_1 : s1.getReg .x29 = BitVec.ofNat 64 (8 * (2 * L)) := by
    simp only [s1, SymState.toState_getReg, hbtSymLeafHdr.res, RegFile.get, E.eval, BinOp.eval, hs10]
    have hsh4 : (4#64 : Word).toNat % 64 = 4 := rfl
    rw [hsh4, bv_ofNat_shl, show L * 2 ^ 4 = 8 * (2 * L) by omega]
  obtain ⟨s2, hstCp, hpc2, hx28_2, hwrCp, hregsCp, hmemCp⟩ :=
    hbolCopyLoop_spec (2 * L) 0 s1 (by omega) (by omega) hpc1 hx7_1 hx28_1 hx29_1
  -- 3. Zero-pad setup + loop
  have hstZpSet := symRun_reloc hbtSymLeafZpSet hbtIndepLeafZpSet hsubZpSet s2 hpc2 trivial
  set s3 := hbtSymLeafZpSet.res.st.toState s2 (hbtSymLeafZpSet.res.pc.eval s2 + (HBOL + BitVec.ofNat 64 (4 * 89) - 0x1000#64))
  have hregsZpSet : RegsPreserved [.x11, .x29] s2 s3 := SymState.regsPreserved hbtPresLeafZpSet s2 _
  have hmemZpSet : ∀ a, s3.getMem a = s2.getMem a := SymState.memEq_of_nil hbtMemNilLeafZpSet s2 _
  set W := 8 * htWotsLeafBlocks layer with hWdef
  have hW_le : W ≤ 56 := by omega
  have hW_ge : 2 * L + 2 ≤ W := by rw [hWdef, ← hblks]; omega
  have hs10_2 : s2.getReg .x26 = BitVec.ofNat 64 L := by
    rw [hregsCp .x26 (by decide), hregsHdr .x26 (by decide), hs10]
  have hs6_2 : s2.getReg .x6 = 0x1000#64 := by
    rw [hregsCp .x6 (by decide)]; simp [s1, hbtSymLeafHdr.res, RegFile.get, E.eval]
  have ha1_3 : s3.getReg .x11 = BitVec.ofNat 64 (64 * htWotsLeafBlocks layer) := by
    simp only [s3, SymState.toState_getReg, hbtSymLeafZpSet.res, RegFile.get, E.eval, BinOp.eval, hs10_2]
    rw [← hblks]; exact leafLenWord_eq L hL2
  have hW_add : (0x1000#64 : Word) + BitVec.ofNat 64 (64 * htWotsLeafBlocks layer) = BitVec.ofNat 64 (0x1000 + 8 * W) := by
    rw [show (0x1000#64 : Word) = BitVec.ofNat 64 0x1000 from rfl, bv_ofNat_add, show 0x1000 + 64 * htWotsLeafBlocks layer = 0x1000 + 8 * W by omega]
  have hlenW : (BitVec.ofNat 64 L <<< ((4#64 : Word).toNat % 64) + 79#64 &&& 18446744073709551552#64) =
      BitVec.ofNat 64 (64 * htWotsLeafBlocks layer) := by
    rw [show ((4#64 : Word).toNat % 64) = 4 from rfl, ← hblks]; exact leafLenWord_eq L hL2
  have hx29_3 : s3.getReg .x29 = BitVec.ofNat 64 (0x1000 + 8 * W) := by
    simp only [s3, SymState.toState_getReg, hbtSymLeafZpSet.res, RegFile.get, E.eval, BinOp.eval, hs10_2, hs6_2,
      hlenW, hW_add]
  have hx28_3 : s3.getReg .x28 = ADDR_HBUF + BitVec.ofNat 64 (16 + 8 * (2 * L)) := by
    rw [hregsZpSet .x28 (by decide)]; simpa using hx28_2
  have hzp_done : ∃ (kZ : Nat) (s4 : MachineState),
      kZ ≤ 21 ∧ Steps signImage s3 kZ kZ s4 ∧
      s4.pc = HBOL + BitVec.ofNat 64 (4 * 97) ∧
      (∀ j, 2 * L + 2 ≤ j → j < W → s4.getMem (ADDR_HBUF + BitVec.ofNat 64 (8 * j)) = 0#64) ∧
      RegsPreserved [.x28] s3 s4 ∧
      MemEqOutside [(0x1010 + 16 * L, 0x1000 + 8 * W)] s3 s4 := by
    have hge_cmp : (!(ADDR_HBUF + BitVec.ofNat 64 (16 + 8 * (2 * L))).ult (BitVec.ofNat 64 (0x1000 + 8 * W))) =
        decide (W ≤ 2 * L + 2) := by
      rw [BitVec.ult, show (ADDR_HBUF + BitVec.ofNat 64 (16 + 8 * (2 * L))).toNat = 0x1010 + 16 * L by
        simp only [ADDR_HBUF, BitVec.toNat_add, BitVec.toNat_ofNat]; omega,
        bv_ofNat_toNat_small (by omega)]
      by_cases h : W ≤ 2 * L + 2 <;> simp [h] <;> omega
    by_cases hrem : W ≤ 2 * L + 2
    · have hpc3 : s3.pc = HBOL + BitVec.ofNat 64 (4 * 97) := by
        simp only [s3, SymState.toState_pc, hbtSymLeafZpSet.res, E.eval, CmpOp.eval, BinOp.eval,
          hs10_2, hs6_2, hlenW, hW_add,
          show s2.getReg .x28 = ADDR_HBUF + BitVec.ofNat 64 (16 + 8 * (2 * L)) by simpa using hx28_2,
          hge_cmp, hrem, decide_true, ↓reduceIte]
        exact bv_reloc_idx HBOL 89 8
      exact ⟨0, s3, by omega, Steps.refl s3, hpc3, fun j h1 h2 => by omega,
        RegsPreserved.refl _ _, MemEqOutside.refl _ _⟩
    · have hpc3 : s3.pc = HBOL + BitVec.ofNat 64 (4 * 94) := by
        simp only [s3, SymState.toState_pc, hbtSymLeafZpSet.res, E.eval, CmpOp.eval, BinOp.eval,
          hs10_2, hs6_2, hlenW, hW_add,
          show s2.getReg .x28 = ADDR_HBUF + BitVec.ofNat 64 (16 + 8 * (2 * L)) by simpa using hx28_2,
          hge_cmp, hrem, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_idx HBOL 89 5
      obtain ⟨s4, hstZ, hpc4, hwrZ, hregsZ, hmemZ⟩ :=
        hbolZeroPadLoop_spec W hW_le (W - (2 * L + 2)) (2 * L) s3 (by omega) (by omega) hpc3 hx28_3 hx29_3
      refine ⟨3 * (W - (2 * L + 2)), s4, by omega, hstZ, hpc4, fun j hj1 hj2 => ?_, hregsZ, ?_⟩
      · have h := hwrZ (j - (2 * L + 2)) (by omega)
        rwa [show 16 + 8 * (2 * L + (j - (2 * L + 2))) = 8 * j by omega] at h
      · simpa [show 8 * (2 * L) = 16 * L by omega] using hmemZ
  obtain ⟨kZ, s4, hkZ, hstZ, hpc4, hwrZ, hregsZ, hmemZ⟩ := hzp_done
  -- 4. Pre-ecall
  have hstPre := symRun_reloc hbtSymLeafPre hbtIndepLeafPre hsubPre s4 hpc4 trivial
  set s5 := hbtSymLeafPre.res.st.toState s4 (hbtSymLeafPre.res.pc.eval s4 + (HBOL + BitVec.ofNat 64 (4 * 97) - 0x1000#64))
  have hpc5 : s5.pc = HBOL + BitVec.ofNat 64 (4 * 101) := by
    simp only [s5, SymState.toState_pc, hbtSymLeafPre.res, E.eval]; exact bv_reloc_idx HBOL 97 4
  have hregsPre : RegsPreserved [.x5, .x10, .x12] s4 s5 := SymState.regsPreserved hbtPresLeafPre s4 _
  have hmemPre : ∀ a, s5.getMem a = s4.getMem a := SymState.memEq_of_nil hbtMemNilLeafPre s4 _
  have hfEc := hbolEcallWl s5 hpc5
  have hs5_5 : s5.getReg .x5 = 0#64 := by simp [s5, hbtSymLeafPre.res, RegFile.get, E.eval]
  have hs5_10 : s5.getReg .x10 = ADDR_HBUF := by simp [s5, hbtSymLeafPre.res, RegFile.get, E.eval, ADDR_HBUF]
  have hs5_11 : s5.getReg .x11 = BitVec.ofNat 64 (64 * htWotsLeafBlocks layer) := by
    rw [hregsPre .x11 (by decide), hregsZ .x11 (by decide), ha1_3]
  have hs5_12 : s5.getReg .x12 = ADDR_HOUT := by simp [s5, hbtSymLeafPre.res, RegFile.get, E.eval, ADDR_HOUT]
  have hHBUF : ADDR_HBUF.toNat = 0x1000 := rfl
  have hval : hashArgumentsValid s5 = true :=
    hashArgumentsValid_of s5 ADDR_HBUF ADDR_HOUT (htWotsLeafBlocks layer) hs5_10 hs5_11 hs5_12 hB1
      (by decide) (by rw [hHBUF]; unfold MEMORY_BYTES; omega) (by decide) (by decide)
  have hq : hashInput s5 = wireWotsLeaf layer tree leaf ends := by
    rw [hashInput_eq_mkQuery s5 ADDR_HBUF (htWotsLeafBlocks layer) hB1 hs5_10 hs5_11 (by decide)
      (by rw [hHBUF]; omega)]
    unfold wireWotsLeaf wireCircuit
    apply mkQuery_congr; intro w hw
    rw [hmemPre]
    by_cases hw0 : w = 0
    · subst hw0; simp only [Nat.mul_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, ↓reduceIte]
      rw [hmemZ _ (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rw [hr]; left; simp [ADDR_HBUF]; omega), hmemZpSet,
        hmemCp _ (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rw [hr]; left; simp [ADDR_HBUF]), hw0]
    · by_cases hw1' : w = 1
      · subst hw1'; simp only [hw0, ↓reduceIte]
        rw [hmemZ _ (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rw [hr]; left; simp [ADDR_HBUF]; omega), hmemZpSet,
          hmemCp _ (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rw [hr]; left; simp [ADDR_HBUF]), hw1]
      · simp only [hw0, hw1', ↓reduceIte, nodesPayloadWord]
        by_cases hlt : w < 2 + 2 * L
        · have hj : w - 2 < 2 * L := by omega
          have hi : (w - 2) / 2 < L := by omega
          rw [hmemZ _ (fun r hr => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rw [hr]; left; simp only [ADDR_HBUF, BitVec.toNat_add, BitVec.toNat_ofNat]; omega),
            hmemZpSet]
          have hcp := hwrCp (w - 2) hj
          rw [show 16 + 8 * (0 + (w - 2)) = 8 * w by omega, Nat.zero_add] at hcp
          rw [hcp, hmemHdr _ (fun r hr => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rw [hr]; right; simp only [ADDR_EBUF, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)]
          have he := hebuf ((w - 2) / 2) hi
          have hget : ends[(w - 2) / 2]? = some (ends.getD ((w - 2) / 2) 0) := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
          rw [hget]
          by_cases hev : (w - 2) % 2 = 0
          · simp only [hev, ↓reduceIte]
            rw [show 8 * (w - 2) = 16 * ((w - 2) / 2) by omega, he.1]
          · simp only [hev, ↓reduceIte]
            rw [show 8 * (w - 2) = 16 * ((w - 2) / 2) + 8 by omega, he.2]
        · rw [hwrZ w (by omega) hw, List.getElem?_eq_none (by omega)]; rfl
  have hst05 : Steps signImage s (14 + 6 * (2 * L) + 5 + kZ + 4) (14 + 6 * (2 * L) + 5 + kZ + 4) s5 :=
    Steps.of_eq ((((hstHdr.trans hstCp).trans hstZpSet).trans hstZ).trans hstPre) rfl rfl
  -- 5. Hash + hout_red(56) via `hbtHashRed56_spec`!
  have hhr := hbtHashRed56_spec hbolBase_al 101 CarryMachine.CodeAt.codeAt_houtRed_sign hsubRed hbolCallHR
    s5 hpc5 hfEc hs5_5 hval hq hs5_12
  refine (SimRun.steps_then hst05 hhr).conseq (m₂ := 450) (by omega) ?_
  rintro t ans c ⟨c1, ⟨htpc, h14, h15, h16, _, hregsHR, hmemHR, hstHR, hcyHR⟩, _, rfl⟩ _
  have hblks_q : (wireWotsLeaf layer tree leaf ends).blocks ≤ 7 := by
    unfold wireWotsLeaf wireCircuit; rw [mkQuery_blocks]; omega
  refine ⟨htpc, h14, h15, h16, ?_, ?_, ?_, ?_⟩
  · have hregs05 : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x28, .x29, .x30] s s5 :=
      ((((hregsHdr.mono (by decide)).trans (hregsCp.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
        (hregsZpSet.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
        (hregsZ.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
        (hregsPre.mono (by decide)) (fun _ h => h) (fun _ h => h)
    exact (hregs05.mono (by decide)).trans (hregsHR.mono (by decide)) (fun _ h => h) (fun _ h => h)
  · intro a ha
    rw [hmemHR a (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rw [hr]; exact ha (0x1200, 0x1220) (by simp)),
      hmemPre a,
      hmemZ a (fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rw [hr]
        rcases ha (0x1000, 0x11c0) (by simp) with h | h <;> [left; right] <;> omega),
      hmemZpSet a,
      hmemCp a (fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rw [hr]
        rcases ha (0x1000, 0x11c0) (by simp) with h | h <;> [left; right] <;> omega),
      hmemHdr a (fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rw [hr]
        rcases ha (0x1000, 0x11c0) (by simp) with h | h <;> [left; right] <;> omega)]
  · simp only [ExecCost.add]; omega
  · simp only [ExecCost.add, ORACLE_QUERY_RISCV_CYCLES] at hcyHR ⊢; omega

/-! ### 7. Full `ht_build_one_leaf` specification -/

private theorem hbolPro_spec (sp : Word) (hsp_al : sp.toNat % 8 = 0)
    (hsp_lo : 0x6000 ≤ sp.toNat - 32) (hsp_hi : sp.toNat ≤ MEMORY_BYTES)
    (s : MachineState) (hpc : s.pc = Machine.AutoLayout.SG_PC_ht_build_one_leaf) (hsp : s.getReg .x2 = sp) :
    ∃ s1 : MachineState,
      Steps signImage s 7 7 s1 ∧
      s1.pc = HBOL + BitVec.ofNat 64 (4 * 7) ∧
      s1.getReg .x2 = sp + 0xffffffffffffffe0#64 ∧
      s1.getReg .x17 = 1#64 ∧
      s1.getReg .x24 = 0#64 ∧
      s1.getReg .x25 = 0#64 ∧
      s1.getMem (sp + 0xffffffffffffffe0#64) = s.getReg .x1 ∧
      s1.getMem (sp + 0xffffffffffffffe8#64) = s.getReg .x24 ∧
      s1.getMem (sp + 0xfffffffffffffff0#64) = s.getReg .x25 ∧
      RegsPreserved [.x2, .x17, .x24, .x25] s s1 ∧
      MemEqOutside [(sp.toNat - 32, sp.toNat)] s s1 := by
  have hsp32 : (sp + 0xffffffffffffffe0#64).toNat = sp.toNat - 32 := bv_add_neg_toNat (k := 32) rfl (by omega) (by omega)
  have hsp24 : (sp + 0xffffffffffffffe8#64).toNat = sp.toNat - 24 := bv_add_neg_toNat (k := 24) rfl (by omega) (by omega)
  have hsp16 : (sp + 0xfffffffffffffff0#64).toNat = sp.toNat - 16 := bv_add_neg_toNat (k := 16) rfl (by omega) (by omega)
  have hsp1_8 : (sp + 0xffffffffffffffe0#64) + 8#64 = sp + 0xffffffffffffffe8#64 := by
    rw [BitVec.add_assoc, show (0xffffffffffffffe0#64 : Word) + 8#64 = 0xffffffffffffffe8#64 by decide]
  have hsp1_16 : (sp + 0xffffffffffffffe0#64) + 16#64 = sp + 0xfffffffffffffff0#64 := by
    rw [BitVec.add_assoc, show (0xffffffffffffffe0#64 : Word) + 16#64 = 0xfffffffffffffff0#64 by decide]
  have hsubPro := hbol_sub 0 7 (by decide)
  have hoblPro : hbolSymPro.res.obligs s := by
    simp only [Result.obligs, hbolSymPro.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hsp,
      hsp1_8, hsp1_16, BitVec.add_zero]
    refine ⟨accessValid_of_nat _ 8 (by rw [hsp16]; omega) (by rw [hsp16]; omega),
      accessValid_of_nat _ 8 (by rw [hsp24]; omega) (by rw [hsp24]; omega),
      accessValid_of_nat _ 8 (by rw [hsp32]; omega) (by rw [hsp32]; omega)⟩
  have hstPro : Steps signImage s 7 7 _ :=
    Steps.of_eq (symRun_reloc hbolSymPro hbolIndepPro hsubPro s (by simpa using hpc) hoblPro) rfl rfl
  refine ⟨_, hstPro, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, SymState.regsPreserved hbolPresPro s _, ?_⟩
  · simp only [SymState.toState_pc, hbolSymPro.res, E.eval]; exact bv_reloc_idx HBOL 0 7
  · simp only [SymState.toState_getReg, hbolSymPro.res, RegFile.get, E.eval, BinOp.eval, hsp]
  · simp [hbolSymPro.res, RegFile.get, E.eval]
  · simp [hbolSymPro.res, RegFile.get, E.eval]
  · simp [hbolSymPro.res, RegFile.get, E.eval]
  · rw [SymState.toState_getMem]; dsimp only [hbolSymPro.res, memEval]
    have ha16 : Addr.eval s ⟨some (.reg .x2), 0xfffffffffffffff0#64⟩ = sp + 0xfffffffffffffff0#64 := by
      dsimp only [Addr.eval, E.eval]; rw [hsp]
    have ha24 : Addr.eval s ⟨some (.reg .x2), 0xffffffffffffffe8#64⟩ = sp + 0xffffffffffffffe8#64 := by
      dsimp only [Addr.eval, E.eval]; rw [hsp]
    have ha32 : Addr.eval s ⟨some (.reg .x2), 0xffffffffffffffe0#64⟩ = sp + 0xffffffffffffffe0#64 := by
      dsimp only [Addr.eval, E.eval]; rw [hsp]
    rw [ha16, ha24, ha32]
    have hne1 : sp + 0xffffffffffffffe0#64 ≠ sp + 0xfffffffffffffff0#64 := by
      intro h; have := congrArg BitVec.toNat h; rw [hsp32, hsp16] at this; omega
    have hne2 : sp + 0xffffffffffffffe0#64 ≠ sp + 0xffffffffffffffe8#64 := by
      intro h; have := congrArg BitVec.toNat h; rw [hsp32, hsp24] at this; omega
    rw [if_neg hne1, if_neg hne2, if_pos rfl]; rfl
  · rw [SymState.toState_getMem]; dsimp only [hbolSymPro.res, memEval]
    have ha16 : Addr.eval s ⟨some (.reg .x2), 0xfffffffffffffff0#64⟩ = sp + 0xfffffffffffffff0#64 := by
      dsimp only [Addr.eval, E.eval]; rw [hsp]
    have ha24 : Addr.eval s ⟨some (.reg .x2), 0xffffffffffffffe8#64⟩ = sp + 0xffffffffffffffe8#64 := by
      dsimp only [Addr.eval, E.eval]; rw [hsp]
    rw [ha16, ha24]
    have hne1 : sp + 0xffffffffffffffe8#64 ≠ sp + 0xfffffffffffffff0#64 := by
      intro h; have := congrArg BitVec.toNat h; rw [hsp24, hsp16] at this; omega
    rw [if_neg hne1, if_pos rfl]; rfl
  · rw [SymState.toState_getMem]; dsimp only [hbolSymPro.res, memEval]
    have ha16 : Addr.eval s ⟨some (.reg .x2), 0xfffffffffffffff0#64⟩ = sp + 0xfffffffffffffff0#64 := by
      dsimp only [Addr.eval, E.eval]; rw [hsp]
    rw [ha16, if_pos rfl]; rfl
  · apply SymState.memEqOutside s _
    intro kv hkv a ha
    have h1 := ha (sp.toNat - 32, sp.toNat) (by simp)
    simp only [hbolSymPro.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl
    · simp only [Addr.eval, E.eval, BinOp.eval, hsp, hsp1_16]; intro heq; rw [heq, hsp16] at h1; omega
    · simp only [Addr.eval, E.eval, BinOp.eval, hsp, hsp1_8]; intro heq; rw [heq, hsp24] at h1; omega
    · simp only [Addr.eval, E.eval, BinOp.eval, hsp, BitVec.add_zero]; intro heq; rw [heq, hsp32] at h1; omega

private theorem hbolEpi_spec (sp ra s8 s9 : Word) (hsp_al : sp.toNat % 8 = 0)
    (hsp_lo : 0x6000 ≤ sp.toNat - 32) (hsp_hi : sp.toNat ≤ MEMORY_BYTES)
    (s3 : MachineState) (hpc3 : s3.pc = HBOL + BitVec.ofNat 64 (4 * 104))
    (hsp3 : s3.getReg .x2 = sp + 0xffffffffffffffe0#64)
    (hm0 : s3.getMem (sp + 0xffffffffffffffe0#64) = ra)
    (hm8 : s3.getMem (sp + 0xffffffffffffffe8#64) = s8)
    (hm16 : s3.getMem (sp + 0xfffffffffffffff0#64) = s9) :
    ∃ t : MachineState,
      Steps signImage s3 5 5 t ∧
      t.pc = ra &&& ~~~1#64 ∧
      t.getReg .x1 = ra ∧
      t.getReg .x2 = sp ∧
      t.getReg .x24 = s8 ∧
      t.getReg .x25 = s9 ∧
      RegsPreserved [.x1, .x2, .x24, .x25] s3 t ∧
      (∀ a, t.getMem a = s3.getMem a) := by
  have hsp32 : (sp + 0xffffffffffffffe0#64).toNat = sp.toNat - 32 := bv_add_neg_toNat (k := 32) rfl (by omega) (by omega)
  have hsp24 : (sp + 0xffffffffffffffe8#64).toNat = sp.toNat - 24 := bv_add_neg_toNat (k := 24) rfl (by omega) (by omega)
  have hsp16 : (sp + 0xfffffffffffffff0#64).toNat = sp.toNat - 16 := bv_add_neg_toNat (k := 16) rfl (by omega) (by omega)
  have hsp3_8 : (sp + 0xffffffffffffffe0#64) + 8#64 = sp + 0xffffffffffffffe8#64 := by
    rw [BitVec.add_assoc, show (0xffffffffffffffe0#64 : Word) + 8#64 = 0xffffffffffffffe8#64 by decide]
  have hsp3_16 : (sp + 0xffffffffffffffe0#64) + 16#64 = sp + 0xfffffffffffffff0#64 := by
    rw [BitVec.add_assoc, show (0xffffffffffffffe0#64 : Word) + 16#64 = 0xfffffffffffffff0#64 by decide]
  have hsubEpi := hbol_sub 104 4 (by decide)
  have hoblEpi : hbolSymEpi.res.obligs s3 := by
    simp only [Result.obligs, hbolSymEpi.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
      hsp3, hsp3_8, hsp3_16, BitVec.add_zero]
    refine ⟨accessValid_of_nat _ 8 (by rw [hsp16]; omega) (by rw [hsp16]; omega),
      accessValid_of_nat _ 8 (by rw [hsp24]; omega) (by rw [hsp24]; omega),
      accessValid_of_nat _ 8 (by rw [hsp32]; omega) (by rw [hsp32]; omega)⟩
  have hstEpi : Steps signImage s3 4 4 _ :=
    Steps.of_eq (symRun_reloc hbolSymEpi hbolIndepEpi hsubEpi s3 hpc3 hoblEpi) rfl rfl
  set s4 := hbolSymEpi.res.st.toState s3 (hbolSymEpi.res.pc.eval s3 + (HBOL + BitVec.ofNat 64 (4 * 104) - 0x1000#64))
  have hpc4 : s4.pc = HBOL + BitVec.ofNat 64 (4 * 108) := by
    simp only [s4, SymState.toState_pc, hbolSymEpi.res, E.eval]; exact bv_reloc_idx HBOL 104 4
  have hregsEpi : RegsPreserved [.x1, .x2, .x24, .x25] s3 s4 := SymState.regsPreserved hbolPresEpi s3 _
  have hmemEpi : ∀ a, s4.getMem a = s3.getMem a := SymState.memEq_of_nil hbolMemNilEpi s3 _
  have hstRet : Steps signImage s4 1 1 (s4.setPC (s4.getReg .x1 &&& ~~~1#64)) :=
    Steps.of_ret hbol_codeAt_all 108 rfl s4 hpc4
  have hra4 : s4.getReg .x1 = ra := by
    simp only [s4, SymState.toState_getReg, hbolSymEpi.res, RegFile.get, E.eval, BinOp.eval, hsp3, BitVec.add_zero, hm0]
  have hs8_4 : s4.getReg .x24 = s8 := by
    simp only [s4, SymState.toState_getReg, hbolSymEpi.res, RegFile.get, E.eval, BinOp.eval, hsp3, hsp3_8, hm8]
  have hs9_4 : s4.getReg .x25 = s9 := by
    simp only [s4, SymState.toState_getReg, hbolSymEpi.res, RegFile.get, E.eval, BinOp.eval, hsp3, hsp3_16, hm16]
  have hsp4 : s4.getReg .x2 = sp := by
    simp only [s4, SymState.toState_getReg, hbolSymEpi.res, RegFile.get, E.eval, BinOp.eval, hsp3, bv_add_neg32_add32]
  refine ⟨s4.setPC (s4.getReg .x1 &&& ~~~1#64), Steps.of_eq (hstEpi.trans hstRet) rfl rfl,
    by simp only [MachineState.setPC, hra4],
    by simp only [MachineState.getReg_setPC, hra4],
    by simp only [MachineState.getReg_setPC, hsp4],
    by simp only [MachineState.getReg_setPC, hs8_4],
    by simp only [MachineState.getReg_setPC, hs9_4],
    fun r hr => by simp only [MachineState.getReg_setPC]; exact hregsEpi r hr,
    fun a => by simp only [MachineState.getMem_setPC]; exact hmemEpi a⟩

/-- `ht_build_one_leaf` (`SG_PC_ht_build_one_leaf = 0x29a0#64`) lockstep-simulates
    `Scheme.sibLeafM skSeed layer tree leaf`, returning `merkleNodeOf res.1` in `(a4, a5, a6)` and
    preserving every callee-saved register (`ra, sp, gp, tp, s0..s11`) and all memory outside
    `HBUF / HOUT / EBUF / ODD_SEED / [sp - 32, sp)`. -/
theorem htBuildOneLeaf_spec (skSeed : BitVec 128) (layer tree leaf : Nat) (sp : Word)
    (hl : layer < D_LAYERS) (hlf : leaf < 4096)
    (hsp_al : sp.toNat % 8 = 0) (hsp_lo : 0x6000 ≤ sp.toNat - 32) (hsp_hi : sp.toNat ≤ MEMORY_BYTES)
    (s : MachineState) (hpc : s.pc = Machine.AutoLayout.SG_PC_ht_build_one_leaf)
    (hsp : s.getReg .x2 = sp)
    (hs1 : s.getReg .x9 = BitVec.ofNat 64 layer)
    (hs2 : s.getReg .x18 = BitVec.ofNat 64 tree)
    (hs6 : s.getReg .x22 = BitVec.ofNat 64 leaf)
    (hs10 : s.getReg .x26 = BitVec.ofNat 64 (htL layer))
    (hs11 : s.getReg .x27 = BitVec.ofNat 64 (htW layer - 1))
    (hsk0 : s.getMem 16#64 = skSeed.extractLsb' 0 64)
    (hsk1 : s.getMem 24#64 = skSeed.extractLsb' 64 64) :
    SimRun signImage s (sibLeafM skSeed layer tree leaf) 55000
      (fun t res cost =>
        t.pc = s.getReg .x1 &&& ~~~1#64 ∧
        t.getReg .x14 = nodeLo0 (merkleNodeOf res.1) ∧
        t.getReg .x15 = nodeLo1 (merkleNodeOf res.1) ∧
        t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit (merkleNodeOf res.1)) ∧
        RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x28, .x29, .x30, .x31] s t ∧
        MemEqOutside [(0x1000, 0x11c0), (0x1200, 0x1220), (0x2800, 0x2980), (0x2a00, 0x2a10),
          (sp.toNat - 32, sp.toNat)] s t ∧
        cost.steps ≤ 55000 ∧ cost.cycles ≤ 320000) := by
  have hl16 : layer < 16 := by unfold D_LAYERS at hl; omega
  have hL1 : 1 ≤ htL layer := by
    have hcases : layer = 0 ∨ layer = 1 ∨ layer = 2 ∨ layer = 3 := by unfold D_LAYERS at hl; omega
    rcases hcases with rfl | rfl | rfl | rfl <;> decide
  have hL2 : htL layer ≤ 24 := by
    have hcases : layer = 0 ∨ layer = 1 ∨ layer = 2 ∨ layer = 3 := by unfold D_LAYERS at hl; omega
    rcases hcases with rfl | rfl | rfl | rfl <;> decide
  have hms : htW layer - 1 ≤ 79 := by
    have hcases : layer = 0 ∨ layer = 1 ∨ layer = 2 ∨ layer = 3 := by unfold D_LAYERS at hl; omega
    rcases hcases with rfl | rfl | rfl | rfl <;> decide
  have hsp32 : (sp + 0xffffffffffffffe0#64).toNat = sp.toNat - 32 := bv_add_neg_toNat (k := 32) rfl (by omega) (by omega)
  have hsp24 : (sp + 0xffffffffffffffe8#64).toNat = sp.toNat - 24 := bv_add_neg_toNat (k := 24) rfl (by omega) (by omega)
  have hsp16 : (sp + 0xfffffffffffffff0#64).toNat = sp.toNat - 16 := bv_add_neg_toNat (k := 16) rfl (by omega) (by omega)
  obtain ⟨s1, hstPro, hpc1, hsp1, ha7_1, hs8_1, hs9_1, hra_st, hs8_st, hs9_st, hregsPro, hmemPro⟩ :=
    hbolPro_spec sp hsp_al hsp_lo hsp_hi s hpc hsp
  have hpairs := hbolPairLoop_spec skSeed layer tree leaf (htL layer) (htW layer - 1) hl16 hlf hL2 rfl hms
    ((htL layer + 1) / 2) 0 [] [] s1 (by omega) (by omega) rfl
    (by rw [if_pos (by omega)]; exact hpc1)
    (by rw [hregsPro .x9 (by decide), hs1]) (by rw [hregsPro .x18 (by decide), hs2])
    (by rw [hregsPro .x22 (by decide), hs6]) hs8_1 (by simpa [hiMaskOf] using hs9_1)
    (by rw [hregsPro .x26 (by decide), hs10]) (by rw [hregsPro .x27 (by decide), hs11]) ha7_1
    (by rw [hmemPro 16#64 (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rw [hr]; left; change 16 < sp.toNat - 32; omega)]; exact hsk0)
    (by rw [hmemPro 24#64 (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rw [hr]; left; change 24 < sp.toNat - 32; omega)]; exact hsk1)
    (fun i hi => by omega)
  rw [sibLeafM_def]
  unfold leafM
  dsimp only
  refine (SimRun.bind (m₂ := 455)
    (P₂ := fun _ _ _ t (res : BitVec 256 × List Node) c =>
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x14 = nodeLo0 (merkleNodeOf res.1) ∧
      t.getReg .x15 = nodeLo1 (merkleNodeOf res.1) ∧
      t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit (merkleNodeOf res.1)) ∧
      RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x28, .x29, .x30, .x31] s t ∧
      MemEqOutside [(0x1000, 0x11c0), (0x1200, 0x1220), (0x2800, 0x2980), (0x2a00, 0x2a10),
        (sp.toNat - 32, sp.toNat)] s t ∧
      c.steps ≤ 455 ∧ c.cycles ≤ 1305)
    (SimRun.steps_then hstPro hpairs)
    (fun s2 pRes c1 ⟨c1', ⟨hpc2, hlen1, hs9_2, hebuf2, hregsP, hmemP, hstP, hcyP⟩, _, _⟩ _ => by
      have hlh := hbolLeafHash_spec layer tree leaf (htL layer) pRes.1 hl16 hlf hL1 hL2 hlen1
        (htWotsLeafBlocks_eq_div layer) s2 hpc2
        (by rw [hregsP .x9 (by decide), hregsPro .x9 (by decide), hs1])
        (by rw [hregsP .x18 (by decide), hregsPro .x18 (by decide), hs2])
        (by rw [hregsP .x22 (by decide), hregsPro .x22 (by decide), hs6])
        hs9_2 (by rw [hregsP .x26 (by decide), hregsPro .x26 (by decide), hs10]) hebuf2
      refine (SimRun.bind (ideal₂ := fun a => pure (a, pRes.2)) (m₂ := 5)
        (P₂ := fun _ ans _ t res c₂ =>
          res = (ans, pRes.2) ∧
          t.pc = s.getReg .x1 &&& ~~~1#64 ∧
          t.getReg .x14 = nodeLo0 (merkleNodeOf ans) ∧
          t.getReg .x15 = nodeLo1 (merkleNodeOf ans) ∧
          t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit (merkleNodeOf ans)) ∧
          RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x28, .x29, .x30, .x31] s t ∧
          MemEqOutside [(0x1000, 0x11c0), (0x1200, 0x1220), (0x2800, 0x2980), (0x2a00, 0x2a10),
            (sp.toNat - 32, sp.toNat)] s t ∧
          c₂ = ⟨5, 5, 0, 0⟩)
        hlh (fun s3 ans c2 ⟨hpc3, h14, h15, h16, hregsL, hmemL, hstL, hcyL⟩ _ => by
          have hst_preserved : ∀ a : Word, sp.toNat - 32 ≤ a.toNat → a.toNat < sp.toNat → s3.getMem a = s1.getMem a := by
            intro a ha1 ha2
            rw [hmemL a (fun r hr => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                rcases hr with rfl | rfl <;> (right; omega)),
              hmemP a (fun r hr => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                rcases hr with rfl | rfl | rfl | rfl <;> (right; omega))]
          obtain ⟨t0, hstEpi, hpct, hrat, hspt, hs8t, hs9t, hregsEpi, hmemEpi⟩ :=
            hbolEpi_spec sp (s.getReg .x1) (s.getReg .x24) (s.getReg .x25) hsp_al hsp_lo hsp_hi s3 hpc3
              (by rw [hregsL .x2 (by decide), hregsP .x2 (by decide), hsp1])
              (by rw [hst_preserved _ (by rw [hsp32]) (by rw [hsp32]; omega), hra_st])
              (by rw [hst_preserved _ (by rw [hsp24]; omega) (by rw [hsp24]; omega), hs8_st])
              (by rw [hst_preserved _ (by rw [hsp16]; omega) (by rw [hsp16]; omega), hs9_st])
          refine (SimRun.of_steps_val (ans, pRes.2) hstEpi).conseq le_rfl ?_
          rintro t res c₂ ⟨rfl, rfl, rfl⟩ _
          refine ⟨rfl, hpct, by rw [hregsEpi .x14 (by decide), h14], by rw [hregsEpi .x15 (by decide), h15],
            by rw [hregsEpi .x16 (by decide), h16], ?_, ?_, rfl⟩
          · intro r hr
            by_cases hr1 : r = .x1
            · subst hr1; exact hrat
            by_cases hr2 : r = .x2
            · subst hr2; exact hspt.trans hsp.symm
            by_cases hr24 : r = .x24
            · subst hr24; exact hs8t
            by_cases hr25 : r = .x25
            · subst hr25; exact hs9t
            have hregsAll : RegsPreserved [.x1, .x2, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x24, .x25, .x28, .x29, .x30, .x31] s t :=
              (((hregsPro.mono (by decide)).trans (hregsP.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
                (hregsL.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
                (hregsEpi.mono (by decide)) (fun _ h => h) (fun _ h => h)
            exact hregsAll r (by
              intro h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h
              rcases h with rfl | rfl | h'
              · exact hr1 rfl
              · exact hr2 rfl
              · rcases h' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                all_goals first | exact hr24 rfl | exact hr25 rfl | (apply hr; decide))
          · intro a ha
            rw [hmemEpi a,
              hmemL a (fun r hr => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                rcases hr with rfl | rfl
                · exact ha (0x1000, 0x11c0) (by simp)
                · exact ha (0x1200, 0x1220) (by simp)),
              hmemP a (fun r hr => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                rcases hr with rfl | rfl | rfl | rfl
                · rcases ha (0x1000, 0x11c0) (by simp) with h | h <;> [left; right] <;> omega
                · exact ha (0x1200, 0x1220) (by simp)
                · exact ha (0x2800, 0x2980) (by simp)
                · exact ha (0x2a00, 0x2a10) (by simp)),
              hmemPro a (fun r hr => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rw [hr]; exact ha (sp.toNat - 32, sp.toNat) (by simp))])).conseq (by omega)
          (by rintro t res c ⟨s3, ans, c2a, c2b, ⟨_, _, _, _, _, _, hstL, hcyL⟩, _,
                ⟨rfl, hpcT, h14, h15, h16, hregs, hmem, rfl⟩, _, rfl⟩ _
              exact ⟨hpcT, h14, h15, h16, hregs, hmem,
                by simp only [ExecCost.add]; omega, by simp only [ExecCost.add]; omega⟩))).conseq (m₂ := 55000) (by omega) ?_
  rintro t res c ⟨s2, pRes, c1, c2, ⟨c1', ⟨_, _, _, _, _, _, hstP, hcyP⟩, _, rfl⟩, _,
    ⟨hpcT, h14, h15, h16, hregs, hmem, hst2, hcy2⟩, _, rfl⟩ _
  exact ⟨hpcT, h14, h15, h16, hregs, hmem,
    by simp only [ExecCost.add]; omega, by simp only [ExecCost.add]; omega⟩

end ShrincsGolfCandidate.Bgs4.CarryMachine.BuildOneLeaf
