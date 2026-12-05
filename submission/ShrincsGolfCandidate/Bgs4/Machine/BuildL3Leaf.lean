import ShrincsGolfCandidate.Bgs4.Machine.SignAddresses
import ShrincsGolfCandidate.Bgs4.Machine.BuildL3Cache

/-!
# Wave 9B Layer-3 Target-Leaf Signer (`BuildL3Leaf.lean`)

Proves `htSignL3Leaf_spec` for `ht_sign_l3_leaf` (`signCode[2013..2109)`, 96 words at
`AutoLayout.SG_PC_ht_sign_l3_leaf = 0x2f74`):
1. Runs the 11 pairs of WOTS chains (`22` chains, `42 - vf ci` steps each = `532` hash blocks),
   lockstep-simulating `Scheme.leafSkipM skSeed 3 0 leaf vf` and writing each revealed node into
   `NARR[chainIdxNat 3 ob s1 ci]`.
2. Copies `auth[3][0..8]` directly from `L3_CACHE[(1 << (9 - h)) + ((leaf >> h) ^ 1)]` into
   `NARR[ab + h]` (`0` hash blocks, `171` RV64IM steps/cycles).
-/

namespace ShrincsGolfCandidate.Bgs4.Machine.BuildL3Leaf

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Wire
open ShrincsGolfCandidate.Bgs4.Scheme
open ShrincsGolfCandidate.Bgs4.Machine.Rv
open ShrincsGolfCandidate.Bgs4.Machine.Images
open ShrincsGolfCandidate.Bgs4.Machine.SignBase
open ShrincsGolfCandidate.Bgs4.Machine.SignAddresses
open ShrincsGolfCandidate.Bgs4.Machine.SignBuildTree
open ShrincsGolfCandidate.Bgs4.Machine.BuildL3Cache

set_option maxRecDepth 4000
set_option linter.unusedSimpArgs false

/-! ### 1. Code slice and symbolic blocks -/

/-- Literal 96-word code of `ht_sign_l3_leaf` (`signCode[2013..2109)` at `0x2f74`). -/
def hsl3Code : List (BitVec 32) := [
  0xfe010113#32, 0x00113023#32, 0x01613423#32, 0x01813823#32, 0x01913c23#32, 0x00100893#32,
  0x000a0b13#32, 0x00000c13#32, 0x001c7293#32, 0x08029a63#32, 0x00001337#32, 0x00100293#32,
  0x00c49393#32, 0x0072e2b3#32, 0x010b1393#32, 0x0072e2b3#32, 0x001c5393#32, 0x01c39393#32,
  0x0072e2b3#32, 0x00533023#32, 0x01233423#32, 0x01003383#32, 0x01803e03#32, 0x00733823#32,
  0x01c33c23#32, 0x02033023#32, 0x02033423#32, 0x02033823#32, 0x02033c23#32, 0x00000293#32,
  0x00001537#32, 0x04000593#32, 0x00001637#32, 0x20060613#32, 0x00000073#32, 0x00001337#32,
  0x20030313#32, 0x00033703#32, 0x00833783#32, 0x01033383#32, 0x01833e03#32, 0x00003337#32,
  0xa0030313#32, 0x00733023#32, 0x01c33423#32, 0x0140006f#32, 0x00003337#32, 0xa0030313#32,
  0x00033703#32, 0x00833783#32, 0x00000813#32, 0x00c49513#32, 0x010b1393#32, 0x00756533#32,
  0x01cc1393#32, 0x00756533#32, 0x00090593#32, 0x000012b7#32, 0x30028293#32, 0x018282b3#32,
  0x0002c303#32, 0x406d86b3#32, 0x00000613#32, 0xff1fe0ef#32, 0x000012b7#32, 0x38028293#32,
  0x0002b283#32, 0x00848513#32, 0x005c0863#32, 0x0182b333#32, 0x406c0533#32, 0x01550533#32,
  0x8a8ff0ef#32, 0x001c0c13#32, 0xefac4ce3#32, 0x00000c13#32, 0x00900c93#32, 0x200a0e13#32,
  0x001e4313#32, 0x00531313#32, 0x000802b7#32, 0x006282b3#32, 0x0002b703#32, 0x0082b783#32,
  0x0102b803#32, 0x01840533#32, 0x870ff0ef#32, 0x001c0c13#32, 0x001e5e13#32, 0xfd9c4ae3#32,
  0x00013083#32, 0x00813b03#32, 0x01013c03#32, 0x01813c83#32, 0x02010113#32, 0x00008067#32]

abbrev HSL3 : Word := AutoLayout.SG_PC_ht_sign_l3_leaf

theorem hsl3Code_len : hsl3Code.length = 96 := rfl

private theorem hsl3Code_eq_auto : AutoLayout.SG_CODE_ht_sign_l3_leaf = hsl3Code := rfl

theorem codeAt_hsl3 : CodeAt signImage HSL3 hsl3Code := by
  simpa [HSL3, hsl3Code_eq_auto] using AutoLayout.codeAt_SG_ht_sign_l3_leaf

private theorem hsl3Sub (i len : Nat) (h : i + len ≤ 96) :
    CodeAt signImage (HSL3 + BitVec.ofNat 64 (4 * i)) ((hsl3Code.drop i).take len) :=
  CodeAt.sub codeAt_hsl3 i len (by rw [hsl3Code_len]; exact h)

def hsl3BlkPro : List (BitVec 32) := (hsl3Code.drop 0).take 8
def hsl3BlkPar : List (BitVec 32) := (hsl3Code.drop 8).take 2
def hsl3BlkPrfPre : List (BitVec 32) := (hsl3Code.drop 10).take 24
def hsl3BlkPrfPost : List (BitVec 32) := (hsl3Code.drop 35).take 11
def hsl3BlkOdd : List (BitVec 32) := (hsl3Code.drop 46).take 4
def hsl3BlkChPrepA : List (BitVec 32) := (hsl3Code.drop 50).take 10
def hsl3BlkChPrepB : List (BitVec 32) := (hsl3Code.drop 61).take 2
def hsl3BlkIdxA : List (BitVec 32) := (hsl3Code.drop 64).take 5
def hsl3BlkIdxB : List (BitVec 32) := (hsl3Code.drop 69).take 3
def hsl3BlkChNext : List (BitVec 32) := (hsl3Code.drop 73).take 2
def hsl3BlkAuthInit : List (BitVec 32) := (hsl3Code.drop 75).take 3
def hsl3BlkAuthLoad : List (BitVec 32) := (hsl3Code.drop 78).take 8
def hsl3BlkAuthNext : List (BitVec 32) := (hsl3Code.drop 87).take 3
def hsl3BlkEpi : List (BitVec 32) := (hsl3Code.drop 90).take 5

shrincs_block hsl3SymPro := symRun {} hsl3BlkPro 0x1000#64 12
shrincs_block hsl3SymPar := symRun {} hsl3BlkPar 0x1000#64 4
shrincs_block hsl3SymPrfPre := symRun {} hsl3BlkPrfPre 0x1000#64 32
shrincs_block hsl3SymPrfPost := symRun {} hsl3BlkPrfPost 0x1000#64 16
shrincs_block hsl3SymOdd := symRun {} hsl3BlkOdd 0x1000#64 8
shrincs_block hsl3SymChPrepA := symRun {} hsl3BlkChPrepA 0x1000#64 12
shrincs_block hsl3SymChPrepB := symRun {} hsl3BlkChPrepB 0x1000#64 4
shrincs_block hsl3SymIdxA := symRun {} hsl3BlkIdxA 0x1000#64 8
shrincs_block hsl3SymIdxB := symRun {} hsl3BlkIdxB 0x1000#64 8
shrincs_block hsl3SymChNext := symRun {} hsl3BlkChNext 0x1000#64 4
shrincs_block hsl3SymAuthInit := symRun {} hsl3BlkAuthInit 0x1000#64 4
shrincs_block hsl3SymAuthLoad := symRun {} hsl3BlkAuthLoad 0x1000#64 20
shrincs_block hsl3SymAuthNext := symRun {} hsl3BlkAuthNext 0x1000#64 4
shrincs_block hsl3SymEpi := symRun {} hsl3BlkEpi 0x1000#64 8

private theorem hsl3IndepPro : allPcIndep hsl3BlkPro = true := rfl
private theorem hsl3IndepPar : allPcIndep hsl3BlkPar = true := rfl
private theorem hsl3IndepPrfPre : allPcIndep hsl3BlkPrfPre = true := rfl
private theorem hsl3IndepPrfPost : allPcIndep hsl3BlkPrfPost = true := rfl
private theorem hsl3IndepOdd : allPcIndep hsl3BlkOdd = true := rfl
private theorem hsl3IndepChPrepA : allPcIndep hsl3BlkChPrepA = true := rfl
private theorem hsl3IndepChPrepB : allPcIndep hsl3BlkChPrepB = true := rfl
private theorem hsl3IndepIdxA : allPcIndep hsl3BlkIdxA = true := rfl
private theorem hsl3IndepIdxB : allPcIndep hsl3BlkIdxB = true := rfl
private theorem hsl3IndepChNext : allPcIndep hsl3BlkChNext = true := rfl
private theorem hsl3IndepAuthInit : allPcIndep hsl3BlkAuthInit = true := rfl
private theorem hsl3IndepAuthLoad : allPcIndep hsl3BlkAuthLoad = true := rfl
private theorem hsl3IndepAuthNext : allPcIndep hsl3BlkAuthNext = true := rfl
private theorem hsl3IndepEpi : allPcIndep hsl3BlkEpi = true := rfl

private theorem hsl3PresPro : regFilePreserved [.x2, .x17, .x22, .x24] hsl3SymPro.res.st.regs = true := by decide
private theorem hsl3PresPar : regFilePreserved [.x5] hsl3SymPar.res.st.regs = true := by decide
private theorem hsl3PresPrfPre : regFilePreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x28] hsl3SymPrfPre.res.st.regs = true := by decide
private theorem hsl3PresPrfPost : regFilePreserved [.x6, .x7, .x14, .x15, .x28] hsl3SymPrfPost.res.st.regs = true := by decide
private theorem hsl3PresOdd : regFilePreserved [.x6, .x14, .x15] hsl3SymOdd.res.st.regs = true := by decide
private theorem hsl3PresChPrepA : regFilePreserved [.x5, .x7, .x10, .x11, .x16] hsl3SymChPrepA.res.st.regs = true := by decide
private theorem hsl3PresChPrepB : regFilePreserved [.x12, .x13] hsl3SymChPrepB.res.st.regs = true := by decide
private theorem hsl3PresIdxA : regFilePreserved [.x5, .x10] hsl3SymIdxA.res.st.regs = true := by decide
private theorem hsl3PresIdxB : regFilePreserved [.x6, .x10] hsl3SymIdxB.res.st.regs = true := by decide
private theorem hsl3PresChNext : regFilePreserved [.x24] hsl3SymChNext.res.st.regs = true := by decide
private theorem hsl3PresAuthInit : regFilePreserved [.x24, .x25, .x28] hsl3SymAuthInit.res.st.regs = true := by decide
private theorem hsl3PresAuthLoad : regFilePreserved [.x5, .x6, .x10, .x14, .x15, .x16] hsl3SymAuthLoad.res.st.regs = true := by decide
private theorem hsl3PresAuthNext : regFilePreserved [.x24, .x28] hsl3SymAuthNext.res.st.regs = true := by decide
private theorem hsl3PresEpi : regFilePreserved [.x1, .x2, .x22, .x24, .x25] hsl3SymEpi.res.st.regs = true := by decide

private theorem hsl3MemNilPar : hsl3SymPar.res.st.mem = [] := rfl
private theorem hsl3MemNilOdd : hsl3SymOdd.res.st.mem = [] := rfl
private theorem hsl3MemNilChPrepA : hsl3SymChPrepA.res.st.mem = [] := rfl
private theorem hsl3MemNilChPrepB : hsl3SymChPrepB.res.st.mem = [] := rfl
private theorem hsl3MemNilIdxA : hsl3SymIdxA.res.st.mem = [] := rfl
private theorem hsl3MemNilIdxB : hsl3SymIdxB.res.st.mem = [] := rfl
private theorem hsl3MemNilChNext : hsl3SymChNext.res.st.mem = [] := rfl
private theorem hsl3MemNilAuthInit : hsl3SymAuthInit.res.st.mem = [] := rfl
private theorem hsl3MemNilAuthLoad : hsl3SymAuthLoad.res.st.mem = [] := rfl
private theorem hsl3MemNilAuthNext : hsl3SymAuthNext.res.st.mem = [] := rfl
private theorem hsl3MemNilEpi : hsl3SymEpi.res.st.mem = [] := rfl

private theorem hsl3Code_34 : hsl3Code[34]? = some 0x00000073#32 := rfl
private theorem hsl3Code_60 : hsl3Code[60]? = some 0x0002c303#32 := rfl
private theorem hsl3Code_63 : hsl3Code[63]? = some 0xff1fe0ef#32 := rfl
private theorem hsl3Code_72 : hsl3Code[72]? = some 0x8a8ff0ef#32 := rfl
private theorem hsl3Code_86 : hsl3Code[86]? = some 0x870ff0ef#32 := rfl
private theorem hsl3Code_95 : hsl3Code[95]? = some 0x00008067#32 := rfl

private theorem hsl3CallRC (s : MachineState) (hpc : s.pc = HSL3 + BitVec.ofNat 64 (4 * 63)) :
    Steps signImage s 1 1 ((s.setReg .x1 (HSL3 + BitVec.ofNat 64 (4 * 64))).setPC AutoLayout.SG_PC_run_chain) :=
  jal_step_of_word (w := 0xff1fe0ef#32) (off := 0x1feff0#21)
    (CodeAt.fetch_at codeAt_hsl3 63 _ hsl3Code_63 s hpc) rfl hpc (by decide) (by decide)

private theorem hsl3CallWsn1 (s : MachineState) (hpc : s.pc = HSL3 + BitVec.ofNat 64 (4 * 72)) :
    Steps signImage s 1 1 ((s.setReg .x1 (HSL3 + BitVec.ofNat 64 (4 * 73))).setPC AutoLayout.SG_PC_write_sig_node) :=
  jal_step_of_word (w := 0x8a8ff0ef#32) (off := 0x1ff0a8#21)
    (CodeAt.fetch_at codeAt_hsl3 72 _ hsl3Code_72 s hpc) rfl hpc (by decide) (by decide)

private theorem hsl3CallWsn2 (s : MachineState) (hpc : s.pc = HSL3 + BitVec.ofNat 64 (4 * 86)) :
    Steps signImage s 1 1 ((s.setReg .x1 (HSL3 + BitVec.ofNat 64 (4 * 87))).setPC AutoLayout.SG_PC_write_sig_node) :=
  jal_step_of_word (w := 0x870ff0ef#32) (off := 0x1ff070#21)
    (CodeAt.fetch_at codeAt_hsl3 86 _ hsl3Code_86 s hpc) rfl hpc (by decide) (by decide)

/-- Clobber list of `ht_sign_l3_leaf` (preserves `sp, s0..s5, s6, s7, s8, s9, s10, s11, gp, tp`). -/
def hsl3Clob : List Reg :=
  [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x28, .x29, .x30, .x31]

/-- Body clobber list inside `ht_sign_l3_leaf` (updates `s8 = .x24`; preserves `a7 = .x17` and `s9 = .x25`). -/
def hsl3BodyClob : List Reg :=
  [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x24, .x28, .x29, .x30, .x31]

private theorem mem_hsl3BodyClob_imp {r : Reg} (h : r ∈ hsl3BodyClob) (h24 : r ≠ .x24) : r ∈ hsl3Clob := by
  cases r <;> simp_all [hsl3BodyClob, hsl3Clob]

private theorem nodeHi_seedNode_false (x : BitVec 128) : nodeHi (seedNode x) = false := by
  unfold nodeHi seedNode mkNode; rw [BitVec.getLsbD_append]; simp

/-! ### 2. Single chain body (`rel 50` → `rel 8` or `rel 75`) -/

private theorem packHdr0_F_l3 (leaf ci : Nat) (hlf : leaf < 512) (hci : ci < 22) :
    ((3#64 : Word) <<< 12 ||| BitVec.ofNat 64 leaf <<< 16 ||| BitVec.ofNat 64 ci <<< 28) =
      packHdr0 TAG_CIRCUIT KIND_F_HT 3 leaf ci 0 0 :=
  packHdr0_F_ht 3 leaf ci (by decide) (by omega) (by omega)

private theorem packHdr0_PrfHt_l3 (leaf pair : Nat) (hlf : leaf < 512) (hp : pair < 11) :
    ((1#64 : Word) ||| (3#64 : Word) <<< 12 ||| BitVec.ofNat 64 leaf <<< 16 |||
      (BitVec.ofNat 64 (2 * pair) >>> 1) <<< 28) =
      packHdr0 TAG_PRF 0 3 leaf pair 0 0 := by
  have hshr : BitVec.ofNat 64 (2 * pair) >>> 1 = BitVec.ofNat 64 pair := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, bv_ofNat_toNat_small (by omega), bv_ofNat_toNat_small (by omega)]
    omega
  rw [hshr]
  exact packHdr0_prfHt 3 leaf pair (by decide) (by omega) (by omega)

private theorem getByte_eq_of_getMem {s t : MachineState} {a : Word}
    (h : t.getMem (alignToDword a) = s.getMem (alignToDword a)) : t.getByte a = s.getByte a := by
  unfold MachineState.getByte; rw [h]

/-- Execute one chain body (`rel 50..74`): runs `chainM 3 0 leaf ci 0 (42 - vf ci) sd`,
    saves the revealed node at `NARR[chainIdxNat 3 ob s1 ci]`, increments `s8` (`ci → ci + 1`),
    and branches to `rel 8` (`ci + 1 < 22`) or falls through to `rel 75` (`ci = 21`). -/
theorem hsl3ChainBody_spec
    (leaf ci ob s1 : Nat) (vf : Nat → Nat) (sd : Node)
    (hlf : leaf < 512) (hci : ci < 22) (hvf : vf ci ≤ 42)
    (hob : ob < 2 ^ 32) (hs1_lt : s1 < 22)
    (hidx_lt : chainIdxNat 3 ob s1 ci < N_NARR) (hsd_hi : nodeHi sd = false)
    (s : MachineState) (hpc : s.pc = HSL3 + BitVec.ofNat 64 (4 * 50))
    (hx9 : s.getReg .x9 = 3#64) (hx18 : s.getReg .x18 = 0#64)
    (hx21 : s.getReg .x21 = BitVec.ofNat 64 ob) (hx22 : s.getReg .x22 = BitVec.ofNat 64 leaf)
    (hx24 : s.getReg .x24 = BitVec.ofNat 64 ci)
    (hx26 : s.getReg .x26 = 22#64) (hx27 : s.getReg .x27 = 42#64) (hx17 : s.getReg .x17 = 1#64)
    (hx14 : s.getReg .x14 = nodeLo0 sd) (hx15 : s.getReg .x15 = nodeLo1 sd)
    (hdig : (s.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci)).toNat = vf ci)
    (hs1m : s.getMem (ADDR_CTRS + 48#64) = BitVec.ofNat 64 s1) :
    SimRun signImage s (chainM 3 0 leaf ci 0 (42 - vf ci) sd) 1150
      (fun t mid cost =>
        t.pc = HSL3 + BitVec.ofNat 64 (4 * (if ci + 1 < 22 then 8 else 75)) ∧
        t.getReg .x24 = BitVec.ofNat 64 (ci + 1) ∧
        NarrAt t (chainIdxNat 3 ob s1 ci) mid ∧
        NarrEqExcept (fun j => j = chainIdxNat 3 ob s1 ci) s t ∧
        HighMemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220)] s t ∧
        RegsPreserved hsl3BodyClob s t ∧
        cost.steps ≤ 1150 ∧ cost.cycles ≤ 7000) := by
  have hsubPrepA := hsl3Sub 50 10 (by decide)
  have hstPrepA := symRun_reloc hsl3SymChPrepA hsl3IndepChPrepA hsubPrepA s hpc trivial
  set sA := hsl3SymChPrepA.res.st.toState s (hsl3SymChPrepA.res.pc.eval s + (HSL3 + BitVec.ofNat 64 (4 * 50) - 0x1000#64))
  have hpcA : sA.pc = HSL3 + BitVec.ofNat 64 (4 * 60) := by
    simp only [sA, SymState.toState_pc, hsl3SymChPrepA.res, E.eval]; exact bv_reloc_idx HSL3 50 10
  have hregsA : RegsPreserved [.x5, .x7, .x10, .x11, .x16] s sA := SymState.regsPreserved hsl3PresChPrepA s _
  have hmemA : ∀ a, sA.getMem a = s.getMem a := SymState.memEq_of_nil hsl3MemNilChPrepA s _
  have hsA_5 : sA.getReg .x5 = ADDR_DIGITS + BitVec.ofNat 64 ci := by
    simp only [sA, SymState.toState_getReg, hsl3SymChPrepA.res, RegFile.get, E.eval, BinOp.eval, hx24]
    rw [BitVec.add_comm]; rfl
  have hdig_nat : (ADDR_DIGITS + BitVec.ofNat 64 ci).toNat = 0x1300 + ci := by
    rw [BitVec.toNat_add, show ADDR_DIGITS.toNat = 0x1300 by decide, bv_ofNat_toNat_small (by omega)]
    exact Nat.mod_eq_of_lt (by omega)
  have hfLbu : fetch signImage sA = some (.base (.LBU .x6 .x5 0#12)) := by
    rw [CodeAt.fetch_at codeAt_hsl3 60 _ hsl3Code_60 sA hpcA]; rfl
  have hvLbu : accessValid (sA.getReg .x5 + signExtend12 0#12) 1 = true := by
    rw [hsA_5, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
    exact accessValid_of_nat _ 1 (by rw [hdig_nat]; unfold MEMORY_BYTES; omega) (by rw [hdig_nat]; omega)
  have hstLbu := Steps.of_lbu hfLbu hvLbu
  set sB := (sA.setReg .x6 ((sA.getByte (sA.getReg .x5 + signExtend12 0#12)).zeroExtend 64)).setPC (sA.pc + 4#64)
  have hpcB : sB.pc = HSL3 + BitVec.ofNat 64 (4 * 61) := by
    change sA.pc + 4#64 = _; rw [hpcA, BitVec.add_assoc]; congr 1
  have hregsB : RegsPreserved [.x6] sA sB :=
    (setReg_regsPreserved (by decide) sA _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
  have hmemB : ∀ a, sB.getMem a = sA.getMem a := fun a => by
    rw [MachineState.getMem_setPC, MachineState.getMem_setReg]
  have hsB_6 : sB.getReg .x6 = BitVec.ofNat 64 (vf ci) := by
    rw [show sB.getReg .x6 = (sA.getByte (sA.getReg .x5 + signExtend12 0#12)).zeroExtend 64 from by
      rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)]]
    rw [hsA_5, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero,
      show sA.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci) = s.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci) from by
        unfold MachineState.getByte; rw [hmemA]]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, hdig, bv_ofNat_toNat_small (by omega), Nat.mod_eq_of_lt (by omega)]
  have hsubPrepB := hsl3Sub 61 2 (by decide)
  have hstPrepB := symRun_reloc hsl3SymChPrepB hsl3IndepChPrepB hsubPrepB sB hpcB trivial
  set s1' := hsl3SymChPrepB.res.st.toState sB (hsl3SymChPrepB.res.pc.eval sB + (HSL3 + BitVec.ofNat 64 (4 * 61) - 0x1000#64))
  have hpc1 : s1'.pc = HSL3 + BitVec.ofNat 64 (4 * 63) := by
    simp only [s1', SymState.toState_pc, hsl3SymChPrepB.res, E.eval]; exact bv_reloc_idx HSL3 61 2
  have hregsPrepB : RegsPreserved [.x12, .x13] sB s1' := SymState.regsPreserved hsl3PresChPrepB sB _
  have hmemPrepB : ∀ a, s1'.getMem a = sB.getMem a := SymState.memEq_of_nil hsl3MemNilChPrepB sB _
  have hregsPrep : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x16] s s1' :=
    ((hregsA.mono (by decide) : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x16] s sA).trans
      (hregsB.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
      (hregsPrepB.mono (by decide)) (fun _ h => h) (fun _ h => h)
  have hmemPrep : ∀ a, s1'.getMem a = s.getMem a := fun a => (hmemPrepB a).trans ((hmemB a).trans (hmemA a))
  have hstCall1 := hsl3CallRC s1' hpc1
  set s2 := (s1'.setReg .x1 (HSL3 + BitVec.ofNat 64 (4 * 64))).setPC AutoLayout.SG_PC_run_chain
  have hregs12 : RegsPreserved [.x1] s1' s2 :=
    (setReg_regsPreserved (by decide) s1' _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
  have hmem12 : ∀ a, s2.getMem a = s1'.getMem a := fun a => by
    rw [MachineState.getMem_setPC, MachineState.getMem_setReg]
  have ha0_eq : s2.getReg .x10 = packHdr0 TAG_CIRCUIT KIND_F_HT 3 leaf ci 0 0 := by
    rw [hregs12 .x10 (by decide), hregsPrepB .x10 (by decide), hregsB .x10 (by decide)]
    simp only [sA, SymState.toState_getReg, hsl3SymChPrepA.res, RegFile.get, E.eval, BinOp.eval, hx9, hx22, hx24]
    exact packHdr0_F_l3 leaf ci hlf hci
  have ha3_eq : s2.getReg .x13 = BitVec.ofNat 64 (42 - vf ci) := by
    rw [hregs12 .x13 (by decide)]
    simp only [s1', SymState.toState_getReg, hsl3SymChPrepB.res, RegFile.get, E.eval, BinOp.eval,
      hsB_6, hregsB .x27 (by decide), hregsA .x27 (by decide), hx27]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, show (42#64 : Word).toNat = 42 from rfl,
      bv_ofNat_toNat_small (by omega), bv_ofNat_toNat_small (by omega)]
    have : 2 ^ 64 - vf ci + 42 = 2 ^ 64 + (42 - vf ci) := by omega
    rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  have hsd_hi0 : nodeHiBit sd = 0 := by unfold nodeHiBit; simp [hsd_hi]
  have hrc := runChain_spec codeAt_runChain_sign KIND_F_HT 3 0 leaf ci 1 0 (42 - vf ci) sd
    (by decide) (by decide) (by omega) (by omega) (by decide) (by omega) s2 rfl
    ha0_eq
    (by rw [hregs12 .x11 (by decide), hregsPrepB .x11 (by decide), hregsB .x11 (by decide)]
        simp [sA, hsl3SymChPrepA.res, RegFile.get, E.eval, hx18])
    (by rw [hregs12 .x12 (by decide)]; simp [s1', hsl3SymChPrepB.res, RegFile.get, E.eval])
    ha3_eq
    (by rw [hregs12 .x14 (by decide), hregsPrep .x14 (by decide), hx14])
    (by rw [hregs12 .x15 (by decide), hregsPrep .x15 (by decide), hx15])
    (by rw [hregs12 .x16 (by decide), hregsPrepB .x16 (by decide), hregsB .x16 (by decide), hsd_hi0]
        simp [sA, hsl3SymChPrepA.res, RegFile.get, E.eval])
    (by rw [hregs12 .x17 (by decide), hregsPrep .x17 (by decide), hx17])
  rw [chainWireM_F] at hrc
  have hst02 : Steps signImage s 14 14 s2 := Steps.of_eq (((hstPrepA.trans hstLbu).trans hstPrepB).trans hstCall1) rfl rfl
  have hregs02 : RegsPreserved hsl3BodyClob s s2 :=
    hregsPrep.trans hregs12 (by decide) (by decide)
  have hmem02 : ∀ a, s2.getMem a = s.getMem a := fun a => (hmem12 a).trans (hmemPrep a)
  rw [← bind_pure (chainM 3 0 leaf ci 0 (42 - vf ci) sd)]
  refine (SimRun.steps_then hst02 (SimRun.bind (ideal₂ := fun mid => pure mid) (m₂ := 19)
    (P₂ := fun _ mid _ t mid' c =>
      mid' = mid ∧
      t.pc = HSL3 + BitVec.ofNat 64 (4 * (if ci + 1 < 22 then 8 else 75)) ∧
      t.getReg .x24 = BitVec.ofNat 64 (ci + 1) ∧
      NarrAt t (chainIdxNat 3 ob s1 ci) mid ∧
      NarrEqExcept (fun j => j = chainIdxNat 3 ob s1 ci) s t ∧
      HighMemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220)] s t ∧
      RegsPreserved hsl3BodyClob s t ∧
      c.steps ≤ 19 ∧ c.cycles ≤ 19)
    hrc (fun u mid cRC ⟨hu_pc, hu_14, hu_15, hu_16, hregsRC, hmemRC, _⟩ _ => by
      have hu_pc' : u.pc = HSL3 + BitVec.ofNat 64 (4 * 64) := by
        rw [hu_pc, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)]
        decide
      have hsubIdxA := hsl3Sub 64 5 (by decide)
      have hoblIdxA : hsl3SymIdxA.res.obligs u := by
        simp [Result.obligs, hsl3SymIdxA.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval]
      have hstIdxA := symRun_reloc hsl3SymIdxA hsl3IndepIdxA hsubIdxA u hu_pc' hoblIdxA
      set u1 := hsl3SymIdxA.res.st.toState u (hsl3SymIdxA.res.pc.eval u + (HSL3 + BitVec.ofNat 64 (4 * 64) - 0x1000#64))
      have hregsIdxA : RegsPreserved [.x5, .x10] u u1 := SymState.regsPreserved hsl3PresIdxA u _
      have hmemIdxA : ∀ a, u1.getMem a = u.getMem a := SymState.memEq_of_nil hsl3MemNilIdxA u _
      have hu_s1m : u.getMem 0x1380#64 = BitVec.ofNat 64 s1 := by
        rw [hmemRC 0x1380#64 (fun r hr => by simp only [runChainMem, List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> decide), hmem02]
        exact hs1m
      have hu_24 : u.getReg .x24 = BitVec.ofNat 64 ci := by
        rw [hregsRC .x24 (by decide), hregs12 .x24 (by decide), hregsPrep .x24 (by decide), hx24]
      have hu_9 : u.getReg .x9 = 3#64 := by
        rw [hregsRC .x9 (by decide), hregs02 .x9 (by decide), hx9]
      have hu_21 : u.getReg .x21 = BitVec.ofNat 64 ob := by
        rw [hregsRC .x21 (by decide), hregs02 .x21 (by decide), hx21]
      -- Compute `u2` at `rel 72` with `a0 = chainIdxNat 3 ob s1 ci`
      have hidx_reach : ∃ (kIdx : Nat) (u2 : MachineState),
          Steps signImage u kIdx kIdx u2 ∧ kIdx ≤ 8 ∧
          u2.pc = HSL3 + BitVec.ofNat 64 (4 * 72) ∧
          u2.getReg .x10 = BitVec.ofNat 64 (chainIdxNat 3 ob s1 ci) ∧
          RegsPreserved [.x5, .x6, .x10] u u2 ∧
          (∀ a, u2.getMem a = u.getMem a) := by
        by_cases heq : ci = s1
        · refine ⟨5, u1, Steps.of_eq hstIdxA rfl rfl, by omega, ?_, ?_, hregsIdxA.mono (by decide), hmemIdxA⟩
          · simp only [u1, SymState.toState_pc, hsl3SymIdxA.res, E.eval, CmpOp.eval, Addr.eval,
              hu_24, hu_s1m, heq, beq_self_eq_true, ↓reduceIte]
            exact bv_reloc_idx HSL3 64 8
          · simp only [u1, SymState.toState_getReg, hsl3SymIdxA.res, RegFile.get, E.eval, BinOp.eval, hu_9]
            unfold chainIdxNat; rw [if_pos heq]; decide
        · have hne : BitVec.ofNat 64 ci ≠ BitVec.ofNat 64 s1 := fun h => heq (by
            have := congrArg BitVec.toNat h
            rw [bv_ofNat_toNat_small (by omega), bv_ofNat_toNat_small (by omega)] at this; exact this)
          have hpc_u1 : u1.pc = HSL3 + BitVec.ofNat 64 (4 * 69) := by
            simp only [u1, SymState.toState_pc, hsl3SymIdxA.res, E.eval, CmpOp.eval, Addr.eval,
              hu_24, hu_s1m, beq_iff_eq.not.mpr hne, Bool.false_eq_true, ↓reduceIte]
            exact bv_reloc_idx HSL3 64 5
          have hsubIdxB := hsl3Sub 69 3 (by decide)
          have hstIdxB := symRun_reloc hsl3SymIdxB hsl3IndepIdxB hsubIdxB u1 hpc_u1 trivial
          set u2 := hsl3SymIdxB.res.st.toState u1 (hsl3SymIdxB.res.pc.eval u1 + (HSL3 + BitVec.ofNat 64 (4 * 69) - 0x1000#64))
          have hregsIdxB : RegsPreserved [.x6, .x10] u1 u2 := SymState.regsPreserved hsl3PresIdxB u1 _
          have hmemIdxB : ∀ a, u2.getMem a = u1.getMem a := SymState.memEq_of_nil hsl3MemNilIdxB u1 _
          refine ⟨8, u2, Steps.of_eq (hstIdxA.trans hstIdxB) rfl rfl, by omega, ?_, ?_,
            hregsIdxA.trans hregsIdxB (by decide) (by decide), fun a => (hmemIdxB a).trans (hmemIdxA a)⟩
          · simp only [u2, SymState.toState_pc, hsl3SymIdxB.res, E.eval]; exact bv_reloc_idx HSL3 69 3
          · have hu1_5 : u1.getReg .x5 = BitVec.ofNat 64 s1 := by
              simp [u1, hsl3SymIdxA.res, RegFile.get, E.eval, Addr.eval, hu_s1m]
            have hu1_24 : u1.getReg .x24 = BitVec.ofNat 64 ci := (hregsIdxA .x24 (by decide)).trans hu_24
            have hu1_21 : u1.getReg .x21 = BitVec.ofNat 64 ob := (hregsIdxA .x21 (by decide)).trans hu_21
            simp only [u2, SymState.toState_getReg, hsl3SymIdxB.res, RegFile.get, E.eval, BinOp.eval,
              hu1_5, hu1_24, hu1_21]
            unfold chainIdxNat; rw [if_neg heq]
            apply BitVec.eq_of_toNat_eq
            have hlt_eq : (BitVec.ult (BitVec.ofNat 64 s1) (BitVec.ofNat 64 ci)) = decide (s1 < ci) := by
              simp only [BitVec.ult, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (show s1 < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show ci < 2 ^ 64 by omega)]
            rw [hlt_eq]
            by_cases hlt : s1 < ci
            · simp only [hlt, decide_true, ↓reduceIte]
              rw [BitVec.toNat_add, BitVec.toNat_sub, show (1 : Word).toNat = 1 from rfl,
                BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (show ci < 2 ^ 64 by omega),
                Nat.mod_eq_of_lt (show ob < 2 ^ 64 by omega),
                Nat.mod_eq_of_lt (show ob + ci - 1 < 2 ^ 64 by omega)]
              have : (2 ^ 64 - 1 + ci) % 2 ^ 64 = ci - 1 := by
                have h1 : 2 ^ 64 - 1 + ci = 2 ^ 64 + (ci - 1) := by omega
                rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
              rw [this, Nat.mod_eq_of_lt (by omega)]; omega
            · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
              rw [BitVec.toNat_add, BitVec.toNat_sub, show (0 : Word).toNat = 0 from rfl,
                BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (show ci < 2 ^ 64 by omega),
                Nat.mod_eq_of_lt (show ob < 2 ^ 64 by omega),
                Nat.mod_eq_of_lt (show ob + ci - 0 < 2 ^ 64 by omega)]
              have : (2 ^ 64 - 0 + ci) % 2 ^ 64 = ci := by
                rw [Nat.sub_zero, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
              rw [this, Nat.mod_eq_of_lt (by omega)]; omega
      obtain ⟨kIdx, u2, hstIdx, hkIdx, hu2_pc, hu2_10, hregsIdx, hmemIdx⟩ := hidx_reach
      have hstCall2 := hsl3CallWsn1 u2 hu2_pc
      set u3 := (u2.setReg .x1 (HSL3 + BitVec.ofNat 64 (4 * 73))).setPC AutoLayout.SG_PC_write_sig_node
      have hregs23 : RegsPreserved [.x1] u2 u3 :=
        (setReg_regsPreserved (by decide) u2 _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
      have hmem23 : ∀ a, u3.getMem a = u2.getMem a := fun a => by
        rw [MachineState.getMem_setPC, MachineState.getMem_setReg]
      obtain ⟨u4, hstWsn, hu4_pc, hw0, hw8, hw16, hwOther, hregsWsn⟩ :=
        writeSigNode_spec codeAt_writeSigNode_sign u3 rfl (chainIdxNat 3 ob s1 ci) hidx_lt
          (by rw [hregs23 .x10 (by decide), hu2_10])
      have hu4_pc' : u4.pc = HSL3 + BitVec.ofNat 64 (4 * 73) := by
        rw [hu4_pc, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)]
        decide
      have hsubNext := hsl3Sub 73 2 (by decide)
      have hstNext := symRun_reloc hsl3SymChNext hsl3IndepChNext hsubNext u4 hu4_pc' trivial
      set t := hsl3SymChNext.res.st.toState u4 (hsl3SymChNext.res.pc.eval u4 + (HSL3 + BitVec.ofNat 64 (4 * 73) - 0x1000#64))
      have hregsNext : RegsPreserved [.x24] u4 t := SymState.regsPreserved hsl3PresChNext u4 _
      have hmemNext : ∀ a, t.getMem a = u4.getMem a := SymState.memEq_of_nil hsl3MemNilChNext u4 _
      have hu4_24 : u4.getReg .x24 = BitVec.ofNat 64 ci := by
        rw [hregsWsn .x24 (by decide), hregs23 .x24 (by decide), hregsIdx .x24 (by decide), hu_24]
      have hu4_26 : u4.getReg .x26 = 22#64 := by
        rw [hregsWsn .x26 (by decide), hregs23 .x26 (by decide), hregsIdx .x26 (by decide),
          hregsRC .x26 (by decide), hregs02 .x26 (by decide), hx26]
      have ht_24 : t.getReg .x24 = BitVec.ofNat 64 (ci + 1) := by
        simp only [t, SymState.toState_getReg, hsl3SymChNext.res, RegFile.get, E.eval, BinOp.eval, hu4_24]
        rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
      have ht_pc : t.pc = HSL3 + BitVec.ofNat 64 (4 * (if ci + 1 < 22 then 8 else 75)) := by
        simp only [t, SymState.toState_pc, hsl3SymChNext.res, E.eval, CmpOp.eval, BinOp.eval, hu4_24, hu4_26]
        rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
        have hslt : BitVec.slt (BitVec.ofNat 64 (ci + 1)) 22#64 = decide (ci + 1 < 22) := by
          simp only [BitVec.slt, BitVec.toInt, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (show ci + 1 < 2 ^ 64 by omega), show (22#64 : Word).toNat = 22 from rfl]
          have h1 : 2 * (ci + 1) < 2 ^ 64 := by omega
          simp only [h1, ↓reduceIte, show (2 * 22 < 2 ^ 64) by decide]
          exact decide_eq_decide.mpr Int.ofNat_lt
        rw [hslt]
        by_cases hlt : ci + 1 < 22
        · simp only [hlt, decide_true, ↓reduceIte]
          simpa using bv_reloc_sub HSL3 73 65 (by decide) (by decide)
        · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
          exact bv_reloc_idx HSL3 73 2
      have hnarr_t : NarrAt t (chainIdxNat 3 ob s1 ci) mid := by
        refine ⟨?_, ?_, ?_⟩
        · rw [hmemNext, hw0, hregs23 .x14 (by decide), hregsIdx .x14 (by decide), hu_14]
        · rw [hmemNext, hw8, hregs23 .x15 (by decide), hregsIdx .x15 (by decide), hu_15]
        · rw [hmemNext, hw16, hregs23 .x16 (by decide), hregsIdx .x16 (by decide), hu_16]
      have hmem_s_u3 : ∀ a : Word, (a.toNat < 0x1000 ∨ (0x1040 ≤ a.toNat ∧ a.toNat < 0x1200) ∨ 0x1220 ≤ a.toNat) →
          u3.getMem a = s.getMem a := fun a ha => by
        rw [hmem23, hmemIdx, hmemRC a (fun r hr => by simp only [runChainMem, List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> omega), hmem02]
      have hnarr_eq : NarrEqExcept (fun j => j = chainIdxNat 3 ob s1 ci) s t := fun a ha1 _ hout => by
        have hout' := hout (chainIdxNat 3 ob s1 ci) rfl
        have hne_off : ∀ off ≤ 16, a ≠ narrW (chainIdxNat 3 ob s1 ci) off := fun off hoff heq => by
          have := SignBase.narrW_toNat (idx := chainIdxNat 3 ob s1 ci) (k := off) hidx_lt (by omega)
          rw [heq] at hout'; omega
        rw [hmemNext, hwOther a (hne_off 0 (by omega)) (hne_off 8 (by omega)) (hne_off 16 (by omega)),
          hmem_s_u3 a (by omega)]
      have hhigh_t : HighMemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220)] s t := fun a ha hout => by
        have hnot_narr : ∀ off ≤ 16, a ≠ narrW (chainIdxNat 3 ob s1 ci) off := fun off hoff heq => by
          have htn := SignBase.narrW_toNat (idx := chainIdxNat 3 ob s1 ci) (k := off) hidx_lt (by omega)
          rw [heq] at ha; unfold N_NARR at hidx_lt; omega
        rw [hmemNext, hwOther a (hnot_narr 0 (by omega)) (hnot_narr 8 (by omega)) (hnot_narr 16 (by omega)),
          hmem23, hmemIdx, hmemRC a hout, hmem02]
      have hregs_u_t : RegsPreserved hsl3BodyClob u t :=
        (((hregsIdx.mono (by decide) : RegsPreserved hsl3BodyClob u u2).trans
          (hregs23.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
          (hregsWsn.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
          (hregsNext.mono (by decide)) (fun _ h => h) (fun _ h => h)
      have hregs_s_t : RegsPreserved hsl3BodyClob s t :=
        (hregs02.trans hregsRC (by decide) (by decide)).trans hregs_u_t (fun _ h => h) (fun _ h => h)
      have hst_n : hsl3SymChNext.res.steps = 2 := rfl
      have hcy_n : hsl3SymChNext.res.cycles = 2 := rfl
      refine (SimRun.of_steps_val mid (Steps.of_eq (((hstIdx.trans hstCall2).trans hstWsn).trans hstNext) rfl rfl)).conseq
        (m₂ := 19) (by rw [hst_n]; omega) ?_
      rintro _ sv1 _ ⟨rfl, hsv1, rfl⟩ _; rw [hsv1]
      exact ⟨rfl, ht_pc, ht_24, hnarr_t, hnarr_eq, hhigh_t, hregs_s_t, by simp [hst_n]; omega, by simp [hcy_n]; omega⟩))).conseq
    (m₂ := 1150) (by omega) ?_
  rintro t mid c ⟨c1, ⟨_, mid0, cRC, cPost, ⟨_, _, _, _, _, _, hcRC⟩, _,
    ⟨rfl, ht_pc, ht_24, hnarr_t, hnarr_eq, hhigh_t, hregs_t, hstP, hcyP⟩, _, rfl⟩, _, rfl⟩ _
  have ⟨hstRC, hcyRC⟩ := runChain_bounds 1 0 (42 - vf ci) cRC hcRC
  exact ⟨ht_pc, ht_24, hnarr_t, hnarr_eq, hhigh_t, hregs_t,
    by simp only [ExecCost.add]; omega, by simp only [ExecCost.add]; omega⟩

/-! ### 3. Pairs loop (`rel 8` → `rel 75`, lockstep-simulating `leafSkipM.goPairs`) -/

/-- Execute one pair `(2*pair, 2*pair + 1)` from `rel 8` (`s8 = 2 * pair`):
    PRF `wirePrfHt 3 0 leaf pair skSeed` + chain `2*pair` + chain `2*pair + 1`. -/
theorem hsl3PairStep_spec
    (skSeed : BitVec 128) (leaf pair ob s1 : Nat) (vf : Nat → Nat)
    (hlf : leaf < 512) (hp : pair < 11) (hob : ob < 2 ^ 32) (hs1_lt : s1 < 22)
    (hvf : ∀ ci < 22, vf ci ≤ 42)
    (hidx_lt : ∀ ci < 22, chainIdxNat 3 ob s1 ci < N_NARR)
    (hidx_inj : ∀ a b, a < 22 → b < 22 → chainIdxNat 3 ob s1 a = chainIdxNat 3 ob s1 b → a = b)
    (s : MachineState) (hpc : s.pc = HSL3 + BitVec.ofNat 64 (4 * 8))
    (hx9 : s.getReg .x9 = 3#64) (hx18 : s.getReg .x18 = 0#64)
    (hx21 : s.getReg .x21 = BitVec.ofNat 64 ob) (hx22 : s.getReg .x22 = BitVec.ofNat 64 leaf)
    (hx24 : s.getReg .x24 = BitVec.ofNat 64 (2 * pair))
    (hx26 : s.getReg .x26 = 22#64) (hx27 : s.getReg .x27 = 42#64) (hx17 : s.getReg .x17 = 1#64)
    (hsk0 : s.getMem 16#64 = skSeed.extractLsb' 0 64)
    (hsk1 : s.getMem 24#64 = skSeed.extractLsb' 64 64)
    (hdigs : ∀ ci < 22, (s.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci)).toNat = vf ci)
    (hs1m : s.getMem (ADDR_CTRS + 48#64) = BitVec.ofNat 64 s1) :
    SimRun signImage s
      (do
        let ans ← hQuery (wirePrfHt 3 0 leaf pair skSeed)
        let s0 := seedNode (ans.extractLsb' 0 128)
        let s1' := seedNode (ans.extractLsb' 128 128)
        let m0 ← chainM 3 0 leaf (2 * pair) 0 (42 - vf (2 * pair)) s0
        let m1 ← chainM 3 0 leaf (2 * pair + 1) 0 (42 - vf (2 * pair + 1)) s1'
        pure (m0, m1))
      2400
      (fun t res cost =>
        t.pc = HSL3 + BitVec.ofNat 64 (4 * (if pair + 1 < 11 then 8 else 75)) ∧
        t.getReg .x24 = BitVec.ofNat 64 (2 * (pair + 1)) ∧
        NarrAt t (chainIdxNat 3 ob s1 (2 * pair)) res.1 ∧
        NarrAt t (chainIdxNat 3 ob s1 (2 * pair + 1)) res.2 ∧
        NarrEqExcept (fun j => j = chainIdxNat 3 ob s1 (2 * pair) ∨ j = chainIdxNat 3 ob s1 (2 * pair + 1)) s t ∧
        HighMemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220), (0x2a00, 0x2a10)] s t ∧
        RegsPreserved hsl3BodyClob s t ∧
        cost.steps ≤ 2400 ∧ cost.cycles ≤ 14400) := by
  -- 1. Parity check (even) + PRF setup + ECALL + PRF post
  have hsubPar := hsl3Sub 8 2 (by decide)
  have hstPar0 := symRun_reloc hsl3SymPar hsl3IndepPar hsubPar s hpc trivial
  set s1' := hsl3SymPar.res.st.toState s (hsl3SymPar.res.pc.eval s + (HSL3 + BitVec.ofNat 64 (4 * 8) - 0x1000#64))
  have hpar0 : (BitVec.ofNat 64 (2 * pair) &&& 1#64) = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, bv_ofNat_toNat_small (by omega), show (1#64 : Word).toNat = 1 from rfl,
      show (0#64 : Word).toNat = 0 from rfl, Nat.and_one_is_mod]; omega
  have hpc1 : s1'.pc = HSL3 + BitVec.ofNat 64 (4 * 10) := by
    simp only [s1', SymState.toState_pc, hsl3SymPar.res, E.eval, CmpOp.eval, BinOp.eval, hx24, hpar0,
      bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    exact bv_reloc_idx HSL3 8 2
  have hregsPar0 : RegsPreserved [.x5] s s1' := SymState.regsPreserved hsl3PresPar s _
  have hmemPar0 : ∀ a, s1'.getMem a = s.getMem a := SymState.memEq_of_nil hsl3MemNilPar s _
  have hsubPre := hsl3Sub 10 24 (by decide)
  have hoblPre : hsl3SymPrfPre.res.obligs s1' := by
    simp [Result.obligs, hsl3SymPrfPre.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval]
  have hstPre := symRun_reloc hsl3SymPrfPre hsl3IndepPrfPre hsubPre s1' hpc1 hoblPre
  set s2 := hsl3SymPrfPre.res.st.toState s1' (hsl3SymPrfPre.res.pc.eval s1' + (HSL3 + BitVec.ofNat 64 (4 * 10) - 0x1000#64))
  have hpc2 : s2.pc = HSL3 + BitVec.ofNat 64 (4 * 34) := by
    simp only [s2, SymState.toState_pc, hsl3SymPrfPre.res, E.eval]; exact bv_reloc_idx HSL3 10 24
  have hregsPre : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x28] s1' s2 :=
    SymState.regsPreserved hsl3PresPrfPre s1' _
  have hmemPre : MemEqOutside [(0x1000, 0x1040)] s1' s2 := by
    apply SymState.memEqOutside s1' _
    intro kv hkv a ha; have h1 := ha (0x1000, 0x1040) (by simp)
    simp only [hsl3SymPrfPre.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (simp only [Addr.eval, E.eval, BinOp.eval]; intro heq; rw [heq] at h1; simp at h1)
  have hfEc : fetch signImage s2 = some (.base .ECALL) := by
    rw [CodeAt.fetch_at codeAt_hsl3 34 _ hsl3Code_34 s2 hpc2, decode_ecall]
  have hs2_5 : s2.getReg .x5 = 0#64 := by simp [s2, hsl3SymPrfPre.res, RegFile.get, E.eval]
  have hs2_10 : s2.getReg .x10 = ADDR_HBUF := by simp [s2, hsl3SymPrfPre.res, RegFile.get, E.eval, ADDR_HBUF]
  have hs2_11 : s2.getReg .x11 = BitVec.ofNat 64 (64 * 1) := by simp [s2, hsl3SymPrfPre.res, RegFile.get, E.eval]
  have hs2_12 : s2.getReg .x12 = ADDR_HOUT := by simp [s2, hsl3SymPrfPre.res, RegFile.get, E.eval, ADDR_HOUT]
  have hval : hashArgumentsValid s2 = true :=
    hashArgumentsValid_of s2 ADDR_HBUF ADDR_HOUT 1 hs2_10 hs2_11 hs2_12 le_rfl
      (by decide) (by decide) (by decide) (by decide)
  have hq : hashInput s2 = wirePrfHt 3 0 leaf pair skSeed := by
    rw [hashInput_eq_mkQuery s2 ADDR_HBUF 1 le_rfl hs2_10 hs2_11 (by decide) (by decide)]
    unfold wirePrfHt wirePrf
    apply mkQuery_congr; intro j hj
    have hcases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [s2, SymState.toState_getMem, hsl3SymPrfPre.res, memEval, Addr.eval, E.eval, BinOp.eval,
        hregsPar0 .x9 (by decide), hx9, hregsPar0 .x22 (by decide), hx22, hregsPar0 .x24 (by decide), hx24]
      rw [show (ADDR_HBUF + BitVec.ofNat 64 (8 * 0)) = 0x1000#64 by decide]
      simp only [show (0x1000#64 : Word) ≠ 0x1038#64 by decide, show (0x1000#64 : Word) ≠ 0x1030#64 by decide,
        show (0x1000#64 : Word) ≠ 0x1028#64 by decide, show (0x1000#64 : Word) ≠ 0x1020#64 by decide,
        show (0x1000#64 : Word) ≠ 0x1018#64 by decide, show (0x1000#64 : Word) ≠ 0x1010#64 by decide,
        show (0x1000#64 : Word) ≠ 0x1008#64 by decide, ↓reduceIte]
      exact packHdr0_PrfHt_l3 leaf pair hlf hp
    · simp [s2, SymState.toState_getMem, hsl3SymPrfPre.res, memEval, Addr.eval, E.eval, BinOp.eval,
        ADDR_HBUF, hregsPar0 .x18 (by decide), hx18]
    · simp [s2, SymState.toState_getMem, hsl3SymPrfPre.res, memEval, Addr.eval, E.eval, BinOp.eval,
        ADDR_HBUF, hmemPar0, hsk0]
    · simp [s2, SymState.toState_getMem, hsl3SymPrfPre.res, memEval, Addr.eval, E.eval, BinOp.eval,
        ADDR_HBUF, hmemPar0, hsk1]
    · simp [s2, SymState.toState_getMem, hsl3SymPrfPre.res, memEval, Addr.eval, E.eval, BinOp.eval, ADDR_HBUF]
    · simp [s2, SymState.toState_getMem, hsl3SymPrfPre.res, memEval, Addr.eval, E.eval, BinOp.eval, ADDR_HBUF]
    · simp [s2, SymState.toState_getMem, hsl3SymPrfPre.res, memEval, Addr.eval, E.eval, BinOp.eval, ADDR_HBUF]
    · simp [s2, SymState.toState_getMem, hsl3SymPrfPre.res, memEval, Addr.eval, E.eval, BinOp.eval, ADDR_HBUF]
  have hst02 : Steps signImage s 26 26 s2 := Steps.of_eq (hstPar0.trans hstPre) rfl rfl
  have hregs02 : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x28] s s2 := hregsPar0.trans hregsPre (by decide) (by decide)
  have hmem02 : MemEqOutside [(0x1000, 0x1040)] s s2 := fun a ha => (hmemPre a ha).trans (hmemPar0 a)
  have hPreHash := SimRun.steps_then hst02 (SimRun.of_hash hfEc hs2_5 hval hq)
  refine (SimRun.bind (m₂ := 2350)
    (P₂ := fun _ ans _ t res c =>
      t.pc = HSL3 + BitVec.ofNat 64 (4 * (if pair + 1 < 11 then 8 else 75)) ∧
      t.getReg .x24 = BitVec.ofNat 64 (2 * (pair + 1)) ∧
      NarrAt t (chainIdxNat 3 ob s1 (2 * pair)) res.1 ∧
      NarrAt t (chainIdxNat 3 ob s1 (2 * pair + 1)) res.2 ∧
      NarrEqExcept (fun j => j = chainIdxNat 3 ob s1 (2 * pair) ∨ j = chainIdxNat 3 ob s1 (2 * pair + 1)) s t ∧
      HighMemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220), (0x2a00, 0x2a10)] s t ∧
      RegsPreserved hsl3BodyClob s t ∧
      c.steps ≤ 2350 ∧ c.cycles ≤ 14200)
    hPreHash (fun sH ans cH ⟨_, ⟨hsH_eq, _⟩, _, _⟩ _ => by
      subst hsH_eq
      have hpcH : (writeHash s2 ans).pc = HSL3 + BitVec.ofNat 64 (4 * 35) := by
        rw [writeHash_pc, hpc2, BitVec.add_assoc, show BitVec.ofNat 64 (4 * 34) + 4#64 = BitVec.ofNat 64 (4 * 35) by decide]
      have hsubPost := hsl3Sub 35 11 (by decide)
      have hoblPost : hsl3SymPrfPost.res.obligs (writeHash s2 ans) := by
        simp [Result.obligs, hsl3SymPrfPost.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval]
      have hstPost := symRun_reloc hsl3SymPrfPost hsl3IndepPrfPost hsubPost (writeHash s2 ans) hpcH hoblPost
      set s3 := hsl3SymPrfPost.res.st.toState (writeHash s2 ans)
        (hsl3SymPrfPost.res.pc.eval (writeHash s2 ans) + (HSL3 + BitVec.ofNat 64 (4 * 35) - 0x1000#64))
      have hpc3 : s3.pc = HSL3 + BitVec.ofNat 64 (4 * 50) := by
        simp only [s3, SymState.toState_pc, hsl3SymPrfPost.res, E.eval]; exact bv_reloc_idx HSL3 35 15
      have hregsPost : RegsPreserved [.x6, .x7, .x14, .x15, .x28] (writeHash s2 ans) s3 :=
        SymState.regsPreserved hsl3PresPrfPost (writeHash s2 ans) _
      have hmemPost : MemEqOutside [(0x2a00, 0x2a10)] (writeHash s2 ans) s3 := by
        apply SymState.memEqOutside (writeHash s2 ans) _
        intro kv hkv a ha; have h1 := ha (0x2a00, 0x2a10) (by simp)
        simp only [hsl3SymPrfPost.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
        rcases hkv with rfl | rfl <;> (simp only [Addr.eval, E.eval, BinOp.eval]; intro heq; rw [heq] at h1; simp at h1)
      have hw := writeHash_getMem_words s2 ans; rw [hs2_12] at hw
      have hs3_14 : s3.getReg .x14 = nodeLo0 (seedNode (ans.extractLsb' 0 128)) := by
        simp only [s3, SymState.toState_getReg, hsl3SymPrfPost.res, RegFile.get, E.eval, Addr.eval, BinOp.eval]
        rw [show (0x1200#64 : Word) = ADDR_HOUT from rfl, hw.1, nodeLo0_seedNode_lo]
      have hs3_15 : s3.getReg .x15 = nodeLo1 (seedNode (ans.extractLsb' 0 128)) := by
        simp only [s3, SymState.toState_getReg, hsl3SymPrfPost.res, RegFile.get, E.eval, Addr.eval, BinOp.eval]
        rw [show (0x1208#64 : Word) = ADDR_HOUT + 8#64 by decide, hw.2.1, nodeLo1_seedNode_lo]
      have hs3_odd0 : s3.getMem ADDR_ODD_SEED = nodeLo0 (seedNode (ans.extractLsb' 128 128)) := by
        simp only [s3, SymState.toState_getMem, hsl3SymPrfPost.res, memEval, Addr.eval, E.eval, BinOp.eval, ADDR_ODD_SEED]
        simp only [show (0x2a00#64 : Word) ≠ 0x2a08#64 by decide, ↓reduceIte]
        rw [show (0x1210#64 : Word) = ADDR_HOUT + 16#64 by decide, hw.2.2.1, nodeLo0_seedNode_hi]
      have hs3_odd8 : s3.getMem (ADDR_ODD_SEED + 8#64) = nodeLo1 (seedNode (ans.extractLsb' 128 128)) := by
        simp only [s3, SymState.toState_getMem, hsl3SymPrfPost.res, memEval, Addr.eval, E.eval, BinOp.eval, ADDR_ODD_SEED,
          show (0x2a00#64 : Word) + 8#64 = 0x2a08#64 by decide, ↓reduceIte]
        rw [show (0x1218#64 : Word) = ADDR_HOUT + 24#64 by decide, hw.2.2.2, nodeLo1_seedNode_hi]
      have hregs_s_3 : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x14, .x15, .x28] s s3 :=
        (hregs02.trans (writeHash_regsPreserved [] s2 ans) (by decide) (by simp)).trans
          hregsPost (fun _ h => h) (by decide)
      have hmem_s_3 : MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220), (0x2a00, 0x2a10)] s s3 := fun a ha => by
        rw [hmemPost a (fun r hr => by simp at hr; rw [hr]; exact ha _ (by simp)),
          writeHash_getMem_ne s2 ans a
            (by intro h; rw [h, hs2_12] at ha; have := ha (0x1200, 0x1220) (by simp); simp [ADDR_HOUT] at this)
            (by intro h; rw [h, hs2_12] at ha; have := ha (0x1200, 0x1220) (by simp); simp [ADDR_HOUT] at this)
            (by intro h; rw [h, hs2_12] at ha; have := ha (0x1200, 0x1220) (by simp); simp [ADDR_HOUT] at this)
            (by intro h; rw [h, hs2_12] at ha; have := ha (0x1200, 0x1220) (by simp); simp [ADDR_HOUT] at this),
          hmem02 a (fun r hr => by simp at hr; rw [hr]; exact ha _ (by simp))]
      have hdig_s3 : ∀ ci < 22, (s3.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci)).toNat = vf ci := fun ci hci => by
        rw [← hdigs ci hci, getByte_eq_of_getMem]; apply hmem_s_3; intro r hr
        have ha : (alignToDword (ADDR_DIGITS + BitVec.ofNat 64 ci)).toNat = 0x1300 + (ci / 8) * 8 := by
          rw [alignToDword_toNat, BitVec.toNat_add, show ADDR_DIGITS.toNat = 0x1300 by decide,
            bv_ofNat_toNat_small (by omega), Nat.mod_eq_of_lt (by omega)]; omega
        rw [ha]; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl <;> omega
      have hs3_s1m : s3.getMem (ADDR_CTRS + 48#64) = BitVec.ofNat 64 s1 := by
        rw [hmem_s_3 (ADDR_CTRS + 48#64) (fun r hr => by simp at hr; rcases hr with rfl | rfl | rfl <;> decide), hs1m]
      -- 2. Even chain `2 * pair`
      have hch0 := hsl3ChainBody_spec leaf (2 * pair) ob s1 vf (seedNode (ans.extractLsb' 0 128))
        hlf (by omega) (hvf _ (by omega)) hob hs1_lt (hidx_lt _ (by omega)) (nodeHi_seedNode_false _)
        s3 hpc3 (by rw [hregs_s_3 .x9 (by decide), hx9]) (by rw [hregs_s_3 .x18 (by decide), hx18])
        (by rw [hregs_s_3 .x21 (by decide), hx21]) (by rw [hregs_s_3 .x22 (by decide), hx22])
        (by rw [hregs_s_3 .x24 (by decide), hx24]) (by rw [hregs_s_3 .x26 (by decide), hx26])
        (by rw [hregs_s_3 .x27 (by decide), hx27]) (by rw [hregs_s_3 .x17 (by decide), hx17])
        hs3_14 hs3_15 (hdig_s3 _ (by omega)) hs3_s1m
      refine (SimRun.steps_then hstPost (SimRun.bind (m₂ := 1180)
        (P₂ := fun _ m0 _ t res c =>
          res.1 = m0 ∧
          t.pc = HSL3 + BitVec.ofNat 64 (4 * (if pair + 1 < 11 then 8 else 75)) ∧
          t.getReg .x24 = BitVec.ofNat 64 (2 * (pair + 1)) ∧
          NarrAt t (chainIdxNat 3 ob s1 (2 * pair)) res.1 ∧
          NarrAt t (chainIdxNat 3 ob s1 (2 * pair + 1)) res.2 ∧
          NarrEqExcept (fun j => j = chainIdxNat 3 ob s1 (2 * pair) ∨ j = chainIdxNat 3 ob s1 (2 * pair + 1)) s t ∧
          HighMemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220), (0x2a00, 0x2a10)] s t ∧
          RegsPreserved hsl3BodyClob s t ∧
          c.steps ≤ 1180 ∧ c.cycles ≤ 7100)
        hch0 (fun u1 m0 c0 ⟨hu1_pc, hu1_24, hu1_n0, hu1_neq, hu1_high, hregsC0, _, _⟩ _ => by
          have hu1_pc8 : u1.pc = HSL3 + BitVec.ofNat 64 (4 * 8) := by
            rw [hu1_pc, if_pos (by omega)]
          -- 3. Parity check (odd) + load odd seed from `0x2a00`
          have hstPar1 := symRun_reloc hsl3SymPar hsl3IndepPar hsubPar u1 hu1_pc8 trivial
          set u2 := hsl3SymPar.res.st.toState u1 (hsl3SymPar.res.pc.eval u1 + (HSL3 + BitVec.ofNat 64 (4 * 8) - 0x1000#64))
          have hpar1 : (BitVec.ofNat 64 (2 * pair + 1) &&& 1#64) ≠ 0#64 := by
            intro h; have := congrArg BitVec.toNat h
            rw [BitVec.toNat_and, bv_ofNat_toNat_small (by omega), show (1#64 : Word).toNat = 1 from rfl,
              show (0#64 : Word).toNat = 0 from rfl, Nat.and_one_is_mod] at this; omega
          have hu2_pc : u2.pc = HSL3 + BitVec.ofNat 64 (4 * 46) := by
            simp only [u2, SymState.toState_pc, hsl3SymPar.res, E.eval, CmpOp.eval, BinOp.eval, hu1_24,
              bne_iff_ne.mpr hpar1, ↓reduceIte]
            exact bv_reloc_idx HSL3 8 38
          have hregsPar1 : RegsPreserved [.x5] u1 u2 := SymState.regsPreserved hsl3PresPar u1 _
          have hmemPar1 : ∀ a, u2.getMem a = u1.getMem a := SymState.memEq_of_nil hsl3MemNilPar u1 _
          have hsubOdd := hsl3Sub 46 4 (by decide)
          have hoblOdd : hsl3SymOdd.res.obligs u2 := by
            simp [Result.obligs, hsl3SymOdd.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval]
          have hstOdd := symRun_reloc hsl3SymOdd hsl3IndepOdd hsubOdd u2 hu2_pc hoblOdd
          set u3 := hsl3SymOdd.res.st.toState u2 (hsl3SymOdd.res.pc.eval u2 + (HSL3 + BitVec.ofNat 64 (4 * 46) - 0x1000#64))
          have hu3_pc : u3.pc = HSL3 + BitVec.ofNat 64 (4 * 50) := by
            simp only [u3, SymState.toState_pc, hsl3SymOdd.res, E.eval]; exact bv_reloc_idx HSL3 46 4
          have hregsOdd : RegsPreserved [.x6, .x14, .x15] u2 u3 := SymState.regsPreserved hsl3PresOdd u2 _
          have hmemOdd : ∀ a, u3.getMem a = u2.getMem a := SymState.memEq_of_nil hsl3MemNilOdd u2 _
          have hmem_1_3 : ∀ a, u3.getMem a = u1.getMem a := fun a => (hmemOdd a).trans (hmemPar1 a)
          have hregs_1_3 : RegsPreserved [.x5, .x6, .x14, .x15] u1 u3 := hregsPar1.trans hregsOdd (by decide) (by decide)
          have hregs_s_u3 : RegsPreserved hsl3BodyClob s u3 :=
            (hregs_s_3.trans hregsC0 (by decide) (fun _ h => h)).trans hregs_1_3 (fun _ h => h) (by decide)
          have hu3_14 : u3.getReg .x14 = nodeLo0 (seedNode (ans.extractLsb' 128 128)) := by
            simp only [u3, SymState.toState_getReg, hsl3SymOdd.res, RegFile.get, E.eval, Addr.eval, BinOp.eval]
            rw [hmemPar1, hu1_high 0x2a00#64 (by decide) (fun r hr => by simp at hr; rcases hr with rfl | rfl <;> decide)]
            exact hs3_odd0
          have hu3_15 : u3.getReg .x15 = nodeLo1 (seedNode (ans.extractLsb' 128 128)) := by
            simp only [u3, SymState.toState_getReg, hsl3SymOdd.res, RegFile.get, E.eval, Addr.eval, BinOp.eval]
            rw [hmemPar1, hu1_high 0x2a08#64 (by decide) (fun r hr => by simp at hr; rcases hr with rfl | rfl <;> decide)]
            exact hs3_odd8
          have hdig_u3 : (u3.getByte (ADDR_DIGITS + BitVec.ofNat 64 (2 * pair + 1))).toNat = vf (2 * pair + 1) := by
            rw [← hdig_s3 (2 * pair + 1) (by omega), getByte_eq_of_getMem (s := s3) (t := u3) (by
              rw [hmem_1_3]
              have ha : (alignToDword (ADDR_DIGITS + BitVec.ofNat 64 (2 * pair + 1))).toNat =
                  0x1300 + ((2 * pair + 1) / 8) * 8 := by
                rw [alignToDword_toNat, BitVec.toNat_add, show ADDR_DIGITS.toNat = 0x1300 by decide,
                  bv_ofNat_toNat_small (by omega), Nat.mod_eq_of_lt (by omega)]; omega
              exact hu1_high _ (by omega) (fun r hr => by simp at hr; rcases hr with rfl | rfl <;> omega))]
          have hu3_s1m : u3.getMem (ADDR_CTRS + 48#64) = BitVec.ofNat 64 s1 := by
            rw [hmem_1_3, hu1_high (ADDR_CTRS + 48#64) (by decide) (fun r hr => by simp at hr; rcases hr with rfl | rfl <;> decide), hs3_s1m]
          -- 4. Odd chain `2 * pair + 1`
          have hch1 := hsl3ChainBody_spec leaf (2 * pair + 1) ob s1 vf (seedNode (ans.extractLsb' 128 128))
            hlf (by omega) (hvf _ (by omega)) hob hs1_lt (hidx_lt _ (by omega)) (nodeHi_seedNode_false _)
            u3 hu3_pc (by rw [hregs_s_u3 .x9 (by decide), hx9]) (by rw [hregs_s_u3 .x18 (by decide), hx18])
            (by rw [hregs_s_u3 .x21 (by decide), hx21]) (by rw [hregs_s_u3 .x22 (by decide), hx22])
            (by rw [hregs_1_3 .x24 (by decide), hu1_24]) (by rw [hregs_s_u3 .x26 (by decide), hx26])
            (by rw [hregs_s_u3 .x27 (by decide), hx27]) (by rw [hregs_s_u3 .x17 (by decide), hx17])
            hu3_14 hu3_15 hdig_u3 hu3_s1m
          have hst13 : Steps signImage u1 6 6 u3 := Steps.of_eq (hstPar1.trans hstOdd) rfl rfl
          refine (SimRun.steps_then hst13 (SimRun.bind (ideal₂ := fun m1 => pure (m0, m1)) (m₂ := 0)
            (P₂ := fun u m1 _ t res c =>
              t = u ∧ res = (m0, m1) ∧ c = ⟨0, 0, 0, 0⟩)
            hch1 (fun t m1 _ _ _ => SimRun.of_steps_val (m0, m1) (Steps.refl t)))).conseq
            (m₂ := 1180) (by omega) ?_
          rintro t res c ⟨c1, ⟨u4, m1, cCh1, c0', ⟨hu4_pc, hu4_24, hu4_n1, hu4_neq, hu4_high, hregsC1, hstC1, hcyC1⟩, _,
            ⟨rfl, rfl, rfl⟩, _, rfl⟩, _, rfl⟩ _
          have hne_01 : chainIdxNat 3 ob s1 (2 * pair) ≠ chainIdxNat 3 ob s1 (2 * pair + 1) := fun h => by
            have := hidx_inj (2 * pair) (2 * pair + 1) (by omega) (by omega) h; omega
          have hn0_3 : NarrAt u3 (chainIdxNat 3 ob s1 (2 * pair)) m0 :=
            ⟨(hmem_1_3 _).trans hu1_n0.1, (hmem_1_3 _).trans hu1_n0.2.1, (hmem_1_3 _).trans hu1_n0.2.2⟩
          have hn0_t : NarrAt t (chainIdxNat 3 ob s1 (2 * pair)) m0 :=
            hu4_neq.narrAt (hidx_lt _ (by omega)) hne_01 hn0_3
          have hn_s_4 : NarrEqExcept (fun j => j = chainIdxNat 3 ob s1 (2 * pair) ∨ j = chainIdxNat 3 ob s1 (2 * pair + 1)) s t :=
            ((NarrEqExcept.of_memEqOutside hmem_s_3 (fun r hr => by simp at hr; rcases hr with rfl | rfl | rfl <;> left <;> omega)).trans
              (hu1_neq.mono (fun _ h => Or.inl h))).trans
              ((NarrEqExcept.of_eq hmem_1_3).trans (hu4_neq.mono (fun _ h => Or.inr h)))
          have hhigh_s_3 : HighMemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220), (0x2a00, 0x2a10)] s s3 :=
            HighMemEqOutside.of_memEqOutside hmem_s_3
          have hhigh_3_1 : HighMemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220), (0x2a00, 0x2a10)] s3 u1 :=
            hu1_high.mono (fun r hr => by simp at hr; rcases hr with rfl | rfl <;> exact ⟨_, by simp, le_rfl, le_rfl⟩)
          have hhigh_1_3 : HighMemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220), (0x2a00, 0x2a10)] u1 u3 :=
            HighMemEqOutside.of_eq hmem_1_3
          have hhigh_3_4 : HighMemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220), (0x2a00, 0x2a10)] u3 t :=
            hu4_high.mono (fun r hr => by simp at hr; rcases hr with rfl | rfl <;> exact ⟨_, by simp, le_rfl, le_rfl⟩)
          have hbr_eq : (if 2 * pair + 1 + 1 < 22 then 8 else 75) = (if pair + 1 < 11 then 8 else 75) := by
            split_ifs <;> omega
          exact ⟨rfl, by rw [hu4_pc, hbr_eq], by rw [hu4_24, show 2 * pair + 1 + 1 = 2 * (pair + 1) by omega],
            hn0_t, hu4_n1, hn_s_4, ((hhigh_s_3.trans hhigh_3_1).trans hhigh_1_3).trans hhigh_3_4,
            hregs_s_u3.trans hregsC1 (fun _ h => h) (fun _ h => h),
            by simp only [ExecCost.add]; omega, by simp only [ExecCost.add]; omega⟩))).conseq
        (m₂ := 2350) (by show hsl3SymPrfPost.res.steps + (1150 + 1180) ≤ 2350; rw [show hsl3SymPrfPost.res.steps = 11 from rfl]; omega) ?_
      rintro t res c ⟨c1, ⟨_, m0, c0, c2, ⟨_, _, _, _, _, _, hst0, hcy0⟩, _,
        ⟨rfl, ht_pc, ht_24, hn0, hn1, hneq, hhigh, hregs, hst2, hcy2⟩, _, rfl⟩, _, rfl⟩ _
      have hst_pp : hsl3SymPrfPost.res.steps = 11 := rfl
      have hcy_pp : hsl3SymPrfPost.res.cycles = 11 := rfl
      exact ⟨ht_pc, ht_24, hn0, hn1, hneq, hhigh, hregs,
        by simp only [ExecCost.add, hst_pp]; omega, by simp only [ExecCost.add, hcy_pp]; omega⟩)).conseq
    (m₂ := 2400) (by omega) ?_
  rintro t res c ⟨_, ans, cH, c2, ⟨c0, ⟨_, rfl⟩, _, rfl⟩, _,
    ⟨ht_pc, ht_24, hn0, hn1, hneq, hhigh, hregs, hst2, hcy2⟩, _, rfl⟩ _
  exact ⟨ht_pc, ht_24, hn0, hn1, hneq, hhigh, hregs,
    by simp only [ExecCost.add]; omega,
    by simp only [ExecCost.add, blocks_wirePrfHt, ORACLE_QUERY_RISCV_CYCLES]; omega⟩

/-- Induction over `rem` remaining pairs (`pair + rem = 11`), simulating `leafSkipM.goPairs`. -/
theorem hsl3Pairs_spec
    (skSeed : BitVec 128) (leaf ob s1 : Nat) (vf : Nat → Nat)
    (hlf : leaf < 512) (hob : ob < 2 ^ 32) (hs1_lt : s1 < 22)
    (hvf : ∀ ci < 22, vf ci ≤ 42)
    (hidx_lt : ∀ ci < 22, chainIdxNat 3 ob s1 ci < N_NARR)
    (hidx_inj : ∀ a b, a < 22 → b < 22 → chainIdxNat 3 ob s1 a = chainIdxNat 3 ob s1 b → a = b) :
    ∀ (rem pair : Nat) (saved : List Node) (s : MachineState),
      pair + rem = 11 → saved.length = 2 * pair →
      s.pc = HSL3 + BitVec.ofNat 64 (4 * (if rem = 0 then 75 else 8)) →
      s.getReg .x9 = 3#64 → s.getReg .x18 = 0#64 →
      s.getReg .x21 = BitVec.ofNat 64 ob → s.getReg .x22 = BitVec.ofNat 64 leaf →
      s.getReg .x24 = BitVec.ofNat 64 (2 * pair) →
      s.getReg .x26 = 22#64 → s.getReg .x27 = 42#64 → s.getReg .x17 = 1#64 →
      s.getMem 16#64 = skSeed.extractLsb' 0 64 →
      s.getMem 24#64 = skSeed.extractLsb' 64 64 →
      (∀ ci < 22, (s.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci)).toNat = vf ci) →
      s.getMem (ADDR_CTRS + 48#64) = BitVec.ofNat 64 s1 →
      (∀ ci < 2 * pair, NarrAt s (chainIdxNat 3 ob s1 ci) (saved.reverse.getD ci 0)) →
      SimRun signImage s (leafSkipM.goPairs skSeed 3 0 leaf vf 22 42 pair rem saved) (2400 * rem)
        (fun t res cost =>
          t.pc = HSL3 + BitVec.ofNat 64 (4 * 75) ∧
          res.length = 22 ∧
          (∀ ci < 22, NarrAt t (chainIdxNat 3 ob s1 ci) (res.getD ci 0)) ∧
          NarrEqExcept (fun j => ∃ ci, 2 * pair ≤ ci ∧ ci < 22 ∧ j = chainIdxNat 3 ob s1 ci) s t ∧
          HighMemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220), (0x2a00, 0x2a10)] s t ∧
          RegsPreserved hsl3BodyClob s t ∧
          cost.steps ≤ 2400 * rem ∧ cost.cycles ≤ 14400 * rem) := by
  intro rem
  induction rem with
  | zero =>
      intro pair saved s hpr hslen hpc _ _ _ _ _ _ _ _ _ _ _ _ hacc
      unfold leafSkipM.goPairs
      refine (SimRun.of_steps_val saved.reverse (Steps.refl s)).conseq le_rfl ?_
      rintro _ sv1 _ ⟨rfl, hsv1, rfl⟩ _; rw [hsv1]
      exact ⟨by simpa using hpc, by simp [hslen]; omega, fun ci hci => hacc ci (by omega),
        NarrEqExcept.refl _ _, HighMemEqOutside.of_eq (fun _ => rfl),
        fun _ _ => rfl, by simp, by simp⟩
  | succ rem ih =>
      intro pair saved s hpr hslen hpc hx9 hx18 hx21 hx22 hx24 hx26 hx27 hx17 hsk0 hsk1 hdigs hs1m hacc
      have hp : pair < 11 := by omega
      have hpc8 : s.pc = HSL3 + BitVec.ofNat 64 (4 * 8) := by simpa using hpc
      have h2p1 : 2 * pair + 1 < 22 := by omega
      -- Match the `if 2 * pair + 1 < 22` branch and compose `hsl3PairStep_spec` with `ih`
      have hcomp : leafSkipM.goPairs skSeed 3 0 leaf vf 22 42 pair (rem + 1) saved =
          (do
            let ans ← hQuery (wirePrfHt 3 0 leaf pair skSeed)
            let s0 := seedNode (ans.extractLsb' 0 128)
            let s1' := seedNode (ans.extractLsb' 128 128)
            let m0 ← chainM 3 0 leaf (2 * pair) 0 (42 - vf (2 * pair)) s0
            let m1 ← chainM 3 0 leaf (2 * pair + 1) 0 (42 - vf (2 * pair + 1)) s1'
            pure (m0, m1)) >>=
          fun res => leafSkipM.goPairs skSeed 3 0 leaf vf 22 42 (pair + 1) rem (res.2 :: res.1 :: saved) := by
        conv_lhs => unfold leafSkipM.goPairs
        simp only [h2p1, ↓reduceIte, bind_assoc, pure_bind]
      rw [hcomp]
      have hstep := hsl3PairStep_spec skSeed leaf pair ob s1 vf hlf hp hob hs1_lt hvf hidx_lt hidx_inj
        s hpc8 hx9 hx18 hx21 hx22 hx24 hx26 hx27 hx17 hsk0 hsk1 hdigs hs1m
      refine (SimRun.bind (m₂ := 2400 * rem)
        (P₂ := fun _ _ _ t res c =>
          t.pc = HSL3 + BitVec.ofNat 64 (4 * 75) ∧
          res.length = 22 ∧
          (∀ ci < 22, NarrAt t (chainIdxNat 3 ob s1 ci) (res.getD ci 0)) ∧
          NarrEqExcept (fun j => ∃ ci, 2 * pair ≤ ci ∧ ci < 22 ∧ j = chainIdxNat 3 ob s1 ci) s t ∧
          HighMemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220), (0x2a00, 0x2a10)] s t ∧
          RegsPreserved hsl3BodyClob s t ∧
          c.steps ≤ 2400 * rem ∧ c.cycles ≤ 14400 * rem)
        hstep (fun u res c1 ⟨hu_pc, hu_24, hn0, hn1, hneq, hhigh, hregs, _, _⟩ _ => by
          have hpc_u : u.pc = HSL3 + BitVec.ofNat 64 (4 * (if rem = 0 then 75 else 8)) := by
            rw [hu_pc]; congr 1; congr 1; congr 1; split_ifs <;> omega
          have hsk0_u : u.getMem 16#64 = skSeed.extractLsb' 0 64 := by
            rw [hhigh 16#64 (by decide) (fun r hr => by simp at hr; rcases hr with rfl | rfl | rfl <;> decide), hsk0]
          have hsk1_u : u.getMem 24#64 = skSeed.extractLsb' 64 64 := by
            rw [hhigh 24#64 (by decide) (fun r hr => by simp at hr; rcases hr with rfl | rfl | rfl <;> decide), hsk1]
          have hdigs_u : ∀ ci < 22, (u.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci)).toNat = vf ci := fun ci hci => by
            rw [← hdigs ci hci, getByte_eq_of_getMem]
            have ha : (alignToDword (ADDR_DIGITS + BitVec.ofNat 64 ci)).toNat = 0x1300 + (ci / 8) * 8 := by
              rw [alignToDword_toNat, BitVec.toNat_add, show ADDR_DIGITS.toNat = 0x1300 by decide,
                bv_ofNat_toNat_small (by omega), Nat.mod_eq_of_lt (by omega)]; omega
            exact hhigh _ (by omega) (fun r hr => by simp at hr; rcases hr with rfl | rfl | rfl <;> omega)
          have hs1m_u : u.getMem (ADDR_CTRS + 48#64) = BitVec.ofNat 64 s1 := by
            rw [hhigh (ADDR_CTRS + 48#64) (by decide) (fun r hr => by simp at hr; rcases hr with rfl | rfl | rfl <;> decide), hs1m]
          have hacc_u : ∀ ci < 2 * (pair + 1), NarrAt u (chainIdxNat 3 ob s1 ci) ((res.2 :: res.1 :: saved).reverse.getD ci 0) := by
            intro ci hci
            have hrev : (res.2 :: res.1 :: saved).reverse = (saved.reverse ++ [res.1]) ++ [res.2] := by simp
            rw [hrev, getD_append_sing, List.length_append, List.length_reverse, List.length_singleton, hslen]
            by_cases hlast : ci = 2 * pair + 1
            · subst hlast
              rw [if_neg (by omega), if_pos (by omega)]; exact hn1
            · rw [if_pos (by omega), getD_append_sing, List.length_reverse, hslen]
              by_cases hpen : ci = 2 * pair
              · subst hpen
                rw [if_neg (by omega), if_pos rfl]; exact hn0
              · rw [if_pos (by omega)]
                have hne : ¬ (chainIdxNat 3 ob s1 ci = chainIdxNat 3 ob s1 (2 * pair) ∨
                    chainIdxNat 3 ob s1 ci = chainIdxNat 3 ob s1 (2 * pair + 1)) := by
                  rintro (h | h)
                  · exact hpen (hidx_inj ci (2 * pair) (by omega) (by omega) h)
                  · exact hlast (hidx_inj ci (2 * pair + 1) (by omega) (by omega) h)
                exact hneq.narrAt (hidx_lt ci (by omega)) hne (hacc ci (by omega))
          have htail := ih (pair + 1) (res.2 :: res.1 :: saved) u (by omega) (by simp [hslen]; omega) hpc_u
            (by rw [hregs .x9 (by decide), hx9]) (by rw [hregs .x18 (by decide), hx18])
            (by rw [hregs .x21 (by decide), hx21]) (by rw [hregs .x22 (by decide), hx22])
            hu_24 (by rw [hregs .x26 (by decide), hx26]) (by rw [hregs .x27 (by decide), hx27])
            (by rw [hregs .x17 (by decide), hx17]) hsk0_u hsk1_u hdigs_u hs1m_u hacc_u
          refine htail.conseq le_rfl ?_
          rintro t res' c2 ⟨ht_pc, hlen, hn_all, hneq2, hhigh2, hregs2, hst2, hcy2⟩ _
          exact ⟨ht_pc, hlen, hn_all,
            (hneq.mono (fun j hj => by rcases hj with rfl | rfl; exact ⟨2 * pair, le_rfl, by omega, rfl⟩; exact ⟨2 * pair + 1, by omega, by omega, rfl⟩)).trans
              (hneq2.mono (fun j ⟨ci, hlo, hhi, hj⟩ => ⟨ci, by omega, hhi, hj⟩)),
            hhigh.trans hhigh2, hregs.trans hregs2 (fun _ h => h) (fun _ h => h), hst2, hcy2⟩)).conseq
        (m₂ := 2400 * (rem + 1)) (by omega) ?_
      rintro t res c ⟨_, _, c1, c2, ⟨_, _, _, _, _, _, _, hst1, hcy1⟩, _,
        ⟨ht_pc, hlen, hn_all, hneq, hhigh, hregs, hst2, hcy2⟩, _, rfl⟩ _
      exact ⟨ht_pc, hlen, hn_all, hneq, hhigh, hregs,
        by simp only [ExecCost.add]; omega, by simp only [ExecCost.add]; omega⟩

/-! ### 4. `auth[3][0..8]` copy loop (`rel 78` → `rel 90`, 0 hashes) -/

/-- At every authentication level, flipping the low bit of the heap index selects
    the sibling because the level base is even. -/
private theorem sibling_heap_index (leaf h : Nat) (hh : h < 9) :
    ((512 + leaf) / 2 ^ h) ^^^ 1 = 2 ^ (9 - h) + ((leaf / 2 ^ h) ^^^ 1) := by
  have hm : 512 = 2 ^ h * 2 ^ (9 - h) := by
    rw [← Nat.pow_add, show h + (9 - h) = 9 by omega]
  have he : 2 ^ (9 - h) % 2 = 0 := by
    rw [show 9 - h = (8 - h) + 1 by omega, pow_succ]
    omega
  rw [hm, Nat.mul_add_div (Nat.two_pow_pos h)]
  let j := leaf / 2 ^ h
  let base := 2 ^ (9 - h)
  change (base + j) ^^^ 1 = base + (j ^^^ 1)
  change base % 2 = 0 at he
  by_cases hj : j % 2 = 0
  · have hsum : (base + j) ^^^ 1 = base + j + 1 := by
      rw [show base + j = 2 * ((base + j) / 2) by omega, two_mul_xor_one]
    have hj' : j ^^^ 1 = j + 1 := by
      rw [show j = 2 * (j / 2) by omega, two_mul_xor_one]
    rw [hsum, hj']; omega
  · have hsum : (base + j) ^^^ 1 = 2 * ((base + j) / 2) := by
      conv_lhs => rw [show base + j = 2 * ((base + j) / 2) + 1 by omega, two_mul_add_one_xor_one]
    have hj' : j ^^^ 1 = 2 * (j / 2) := by
      conv_lhs => rw [show j = 2 * (j / 2) + 1 by omega, two_mul_add_one_xor_one]
    rw [hsum, hj']; omega

/-- Copy `auth[3][h..8]` from `L3_CACHE` into `NARR[ab + h .. ab + 8]` in `19 * rem` steps/cycles. -/
theorem hsl3AuthLoop_spec
    (l3Cache : MerkleTree) (leaf ab : Nat) (hlf : leaf < 512) (hab : ab + 9 ≤ N_NARR) :
    ∀ (rem h : Nat) (s : MachineState),
      h + rem = 9 →
      s.pc = HSL3 + BitVec.ofNat 64 (4 * (if rem = 0 then 90 else 78)) →
      s.getReg .x8 = BitVec.ofNat 64 ab →
      s.getReg .x20 = BitVec.ofNat 64 leaf →
      s.getReg .x24 = BitVec.ofNat 64 h →
      s.getReg .x25 = 9#64 →
      s.getReg .x28 = BitVec.ofNat 64 ((512 + leaf) / 2 ^ h) →
      L3CacheAt s l3Cache →
      ∃ t : MachineState,
        Steps signImage s (19 * rem) (19 * rem) t ∧
        t.pc = HSL3 + BitVec.ofNat 64 (4 * 90) ∧
        (∀ j, h ≤ j → j < 9 → NarrAt t (ab + j) ((l3Cache.authPath 9 leaf).getD j 0)) ∧
        NarrEqExcept (fun idx => ∃ j, h ≤ j ∧ j < 9 ∧ idx = ab + j) s t ∧
        HighMemEqOutside [] s t ∧
        RegsPreserved hsl3BodyClob s t := by
  intro rem
  induction rem with
  | zero =>
      intro h s hhr hpc _ _ _ _ _ _
      exact ⟨s, Steps.refl s, by simpa using hpc, fun j hj1 hj2 => by omega,
        NarrEqExcept.refl _ _, HighMemEqOutside.of_eq (fun _ => rfl), fun _ _ => rfl⟩
  | succ rem ih =>
      intro h s hhr hpc hx8 hx20 hx24 hx25 hx28 hcache
      have hh : h < 9 := by omega
      have hpc78 : s.pc = HSL3 + BitVec.ofNat 64 (4 * 78) := by simpa using hpc
      have hsubLoad := hsl3Sub 78 8 (by decide)
      -- Address arithmetic for `L3_CACHE[(1 << (9 - h)) + ((leaf >> h) ^ 1)]`
      have h2pow_le : 2 ^ (9 - h) ≤ 512 := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (show 9 - h ≤ 9 by omega)
      have hdiv_lt : leaf / 2 ^ h < 2 ^ (9 - h) := by
        rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos h), ← Nat.pow_add, show 9 - h + h = 9 by omega]; exact hlf
      have hsib_lt : (leaf / 2 ^ h) ^^^ 1 < 2 ^ (9 - h) := by
        have h1 : (leaf / 2 ^ h) / 2 < 2 ^ (8 - h) := by
          rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 2)]
          have : 2 ^ (8 - h) * 2 = 2 ^ (9 - h) := by rw [← pow_succ, show 8 - h + 1 = 9 - h by omega]
          omega
        by_cases hpar : (leaf / 2 ^ h) % 2 = 0
        · rw [show leaf / 2 ^ h = 2 * ((leaf / 2 ^ h) / 2) by omega, two_mul_xor_one]
          have : 2 ^ (9 - h) = 2 * 2 ^ (8 - h) := by rw [show 9 - h = (8 - h) + 1 by omega, pow_succ, Nat.mul_comm]
          omega
        · rw [show leaf / 2 ^ h = 2 * ((leaf / 2 ^ h) / 2) + 1 by omega, two_mul_add_one_xor_one]
          omega
      have hslot_lt : 2 ^ (9 - h) + ((leaf / 2 ^ h) ^^^ 1) < 1024 := by omega
      have hsh5 : (BitVec.ofNat 64 ((512 + leaf) / 2 ^ h) ^^^ 1#64) <<< ((5#64 : Word).toNat % 64) =
          BitVec.ofNat 64 (32 * (2 ^ (9 - h) + ((leaf / 2 ^ h) ^^^ 1))) := by
        rw [bv_ofNat_xor_one, sibling_heap_index leaf h hh, show (5#64 : Word).toNat % 64 = 5 from rfl, bv_ofNat_shl]
        congr 1; omega
      set a0 := ADDR_L3_CACHE + BitVec.ofNat 64 (32 * (2 ^ (9 - h) + ((leaf / 2 ^ h) ^^^ 1))) with ha0_def
      have ha0_eq : (524288#64 : Word) + BitVec.ofNat 64 (32 * (2 ^ (9 - h) + ((leaf / 2 ^ h) ^^^ 1))) = a0 := rfl
      have ha0_eqc : BitVec.ofNat 64 (32 * (2 ^ (9 - h) + ((leaf / 2 ^ h) ^^^ 1))) + 524288#64 = a0 := by rw [ha0_def, BitVec.add_comm]; rfl
      have ha0_eq8 : BitVec.ofNat 64 (32 * (2 ^ (9 - h) + ((leaf / 2 ^ h) ^^^ 1))) + 524296#64 = a0 + 8#64 := by rw [ha0_def, BitVec.add_comm ADDR_L3_CACHE, BitVec.add_assoc]; rfl
      have ha0_eq16 : BitVec.ofNat 64 (32 * (2 ^ (9 - h) + ((leaf / 2 ^ h) ^^^ 1))) + 524304#64 = a0 + 16#64 := by rw [ha0_def, BitVec.add_comm ADDR_L3_CACHE, BitVec.add_assoc]; rfl
      have ha0_nat : a0.toNat = l3SlotAddrNat h ((leaf / 2 ^ h) ^^^ 1) := by
        simpa [ha0_def, BitVec.add_zero] using l3SlotAddr_toNat (by omega) hsib_lt (off := 0) (by omega)
      have ha8_nat : (a0 + 8#64).toNat = l3SlotAddrNat h ((leaf / 2 ^ h) ^^^ 1) + 8 := by
        simpa [ha0_def] using l3SlotAddr_toNat (by omega) hsib_lt (off := 8) (by omega)
      have ha16_nat : (a0 + 16#64).toNat = l3SlotAddrNat h ((leaf / 2 ^ h) ^^^ 1) + 16 := by
        simpa [ha0_def] using l3SlotAddr_toNat (by omega) hsib_lt (off := 16) (by omega)
      have hin0 := l3SlotAddr_in_cache (by omega) hsib_lt (off := 0) (by omega)
      have hin8 := l3SlotAddr_in_cache (by omega) hsib_lt (off := 8) (by omega)
      have hin16 := l3SlotAddr_in_cache (by omega) hsib_lt (off := 16) (by omega)
      have hoblLoad : hsl3SymAuthLoad.res.obligs s := by
        simp only [Result.obligs, hsl3SymAuthLoad.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
          hx28, hsh5, ha0_eq, ha0_eqc, ha0_eq8, ha0_eq16, BitVec.add_zero]
        exact ⟨accessValid_of_nat _ 8 (by rw [ha16_nat]; unfold MEMORY_BYTES; omega)
            (by rw [ha16_nat]; unfold l3SlotAddrNat; omega),
          accessValid_of_nat _ 8 (by rw [ha8_nat]; unfold MEMORY_BYTES; omega)
            (by rw [ha8_nat]; unfold l3SlotAddrNat; omega),
          accessValid_of_nat _ 8 (by rw [ha0_nat]; unfold MEMORY_BYTES; omega)
            (by rw [ha0_nat]; unfold l3SlotAddrNat; omega)⟩
      have hstLoad := symRun_reloc hsl3SymAuthLoad hsl3IndepAuthLoad hsubLoad s hpc78 hoblLoad
      set s1 := hsl3SymAuthLoad.res.st.toState s (hsl3SymAuthLoad.res.pc.eval s + (HSL3 + BitVec.ofNat 64 (4 * 78) - 0x1000#64))
      have hpc1 : s1.pc = HSL3 + BitVec.ofNat 64 (4 * 86) := by
        simp only [s1, SymState.toState_pc, hsl3SymAuthLoad.res, E.eval]; exact bv_reloc_idx HSL3 78 8
      have hregsLoad : RegsPreserved [.x5, .x6, .x10, .x14, .x15, .x16] s s1 :=
        SymState.regsPreserved hsl3PresAuthLoad s _
      have hmemLoad : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil hsl3MemNilAuthLoad s _
      have hslot := hcache.authPath_slot hlf hh
      have hs1_14 : s1.getReg .x14 = nodeLo0 ((l3Cache.authPath 9 leaf).getD h 0) := by
        simp only [s1, SymState.toState_getReg, hsl3SymAuthLoad.res, RegFile.get, E.eval, Addr.eval, BinOp.eval,
          hx28, hsh5, ha0_eq, ha0_eqc, ha0_eq8, ha0_eq16, BitVec.add_zero]
        exact hslot.1
      have hs1_15 : s1.getReg .x15 = nodeLo1 ((l3Cache.authPath 9 leaf).getD h 0) := by
        simp only [s1, SymState.toState_getReg, hsl3SymAuthLoad.res, RegFile.get, E.eval, Addr.eval, BinOp.eval,
          hx28, hsh5, ha0_eq, ha0_eqc, ha0_eq8, ha0_eq16]
        exact hslot.2.1
      have hs1_16 : s1.getReg .x16 = BitVec.ofNat 64 (nodeHiBit ((l3Cache.authPath 9 leaf).getD h 0)) := by
        simp only [s1, SymState.toState_getReg, hsl3SymAuthLoad.res, RegFile.get, E.eval, Addr.eval, BinOp.eval,
          hx28, hsh5, ha0_eq, ha0_eqc, ha0_eq8, ha0_eq16]
        exact hslot.2.2
      have hs1_10 : s1.getReg .x10 = BitVec.ofNat 64 (ab + h) := by
        simp only [s1, SymState.toState_getReg, hsl3SymAuthLoad.res, RegFile.get, E.eval, BinOp.eval, hx8, hx24]
        exact bv_ofNat_add ab h
      have hstCall := hsl3CallWsn2 s1 hpc1
      set s2 := (s1.setReg .x1 (HSL3 + BitVec.ofNat 64 (4 * 87))).setPC AutoLayout.SG_PC_write_sig_node
      have hregs12 : RegsPreserved [.x1] s1 s2 :=
        (setReg_regsPreserved (by decide) s1 _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
      have hmem12 : ∀ a, s2.getMem a = s1.getMem a := fun a => by
        rw [MachineState.getMem_setPC, MachineState.getMem_setReg]
      obtain ⟨s3, hstWsn, hs3_pc, hw0, hw8, hw16, hwOther, hregsWsn⟩ :=
        writeSigNode_spec codeAt_writeSigNode_sign s2 rfl (ab + h) (by omega)
          (by rw [hregs12 .x10 (by decide), hs1_10])
      have hs3_pc' : s3.pc = HSL3 + BitVec.ofNat 64 (4 * 87) := by
        rw [hs3_pc, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)]
        decide
      have hsubNext := hsl3Sub 87 3 (by decide)
      have hstNext := symRun_reloc hsl3SymAuthNext hsl3IndepAuthNext hsubNext s3 hs3_pc' trivial
      set s4 := hsl3SymAuthNext.res.st.toState s3 (hsl3SymAuthNext.res.pc.eval s3 + (HSL3 + BitVec.ofNat 64 (4 * 87) - 0x1000#64))
      have hregsNext : RegsPreserved [.x24, .x28] s3 s4 := SymState.regsPreserved hsl3PresAuthNext s3 _
      have hmemNext : ∀ a, s4.getMem a = s3.getMem a := SymState.memEq_of_nil hsl3MemNilAuthNext s3 _
      have hs3_24 : s3.getReg .x24 = BitVec.ofNat 64 h := by
        rw [hregsWsn .x24 (by decide), hregs12 .x24 (by decide), hregsLoad .x24 (by decide), hx24]
      have hs3_25 : s3.getReg .x25 = 9#64 := by
        rw [hregsWsn .x25 (by decide), hregs12 .x25 (by decide), hregsLoad .x25 (by decide), hx25]
      have hs4_24 : s4.getReg .x24 = BitVec.ofNat 64 (h + 1) := by
        simp only [s4, SymState.toState_getReg, hsl3SymAuthNext.res, RegFile.get, E.eval, BinOp.eval, hs3_24]
        rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
      have hs3_28 : s3.getReg .x28 = BitVec.ofNat 64 ((512 + leaf) / 2 ^ h) := by
        rw [hregsWsn .x28 (by decide), hregs12 .x28 (by decide), hregsLoad .x28 (by decide), hx28]
      have hs4_28 : s4.getReg .x28 = BitVec.ofNat 64 ((512 + leaf) / 2 ^ (h + 1)) := by
        simp only [s4, SymState.toState_getReg, hsl3SymAuthNext.res, RegFile.get, E.eval, BinOp.eval, hs3_28]
        have hbound := Nat.div_le_self (512 + leaf) (2 ^ h)
        have hbound' := Nat.div_le_self (512 + leaf) (2 ^ (h + 1))
        apply BitVec.eq_of_toNat_eq
        have htn : (BitVec.ofNat 64 ((512 + leaf) / 2 ^ (h + 1))).toNat = (512 + leaf) / 2 ^ (h + 1) :=
          bv_ofNat_toNat_small (by omega)
        rw [htn, BitVec.toNat_ushiftRight, bv_ofNat_toNat_small (by omega), Nat.shiftRight_eq_div_pow,
          Nat.div_div_eq_div_mul, show (1#64 : Word).toNat % 64 = 1 from rfl, pow_one,
          Nat.pow_succ 2 h]
      have hs4_pc : s4.pc = HSL3 + BitVec.ofNat 64 (4 * (if rem = 0 then 90 else 78)) := by
        simp only [s4, SymState.toState_pc, hsl3SymAuthNext.res, E.eval, CmpOp.eval, BinOp.eval, hs3_24, hs3_25]
        rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
        have hslt : BitVec.slt (BitVec.ofNat 64 (h + 1)) 9#64 = decide (h + 1 < 9) := by
          simp only [BitVec.slt, BitVec.toInt, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (show h + 1 < 2 ^ 64 by omega), show (9#64 : Word).toNat = 9 from rfl]
          have h1 : 2 * (h + 1) < 2 ^ 64 := by omega
          simp only [h1, ↓reduceIte, show (2 * 9 < 2 ^ 64) by decide]
          exact decide_eq_decide.mpr Int.ofNat_lt
        rw [hslt]
        by_cases hr0 : rem = 0
        · have hf : decide (h + 1 < 9) = false := by simp; omega
          simp only [hr0, ↓reduceIte, hf, Bool.false_eq_true]
          exact bv_reloc_idx HSL3 87 3
        · have ht : decide (h + 1 < 9) = true := by simp; omega
          simp only [hr0, ↓reduceIte, ht]
          simpa using bv_reloc_sub HSL3 87 9 (by decide) (by decide)
      have hstStep : Steps signImage s 19 19 s4 :=
        Steps.of_eq (((hstLoad.trans hstCall).trans hstWsn).trans hstNext) rfl rfl
      have hregsStep : RegsPreserved hsl3BodyClob s s4 :=
        (((hregsLoad.mono (by decide) : RegsPreserved hsl3BodyClob s s1).trans
          (hregs12.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
          (hregsWsn.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
          (hregsNext.mono (by decide)) (fun _ h => h) (fun _ h => h)
      have hhighStep : HighMemEqOutside [] s s4 := fun a ha _ => by
        have hnot_narr : ∀ off ≤ 16, a ≠ narrW (ab + h) off := fun off hoff heq => by
          have htn := SignBase.narrW_toNat (idx := ab + h) (k := off) (by omega) (by omega)
          rw [heq] at ha; unfold N_NARR at hab; omega
        rw [hmemNext, hwOther a (hnot_narr 0 (by omega)) (hnot_narr 8 (by omega)) (hnot_narr 16 (by omega)),
          hmem12, hmemLoad]
      have hnarrStep : NarrAt s4 (ab + h) ((l3Cache.authPath 9 leaf).getD h 0) :=
        ⟨by rw [hmemNext, hw0, hregs12 .x14 (by decide), hs1_14],
          by rw [hmemNext, hw8, hregs12 .x15 (by decide), hs1_15],
          by rw [hmemNext, hw16, hregs12 .x16 (by decide), hs1_16]⟩
      have hnarrEqStep : NarrEqExcept (fun idx => idx = ab + h) s s4 := fun a _ _ hout => by
        have hout' := hout (ab + h) rfl
        have hne_off : ∀ off ≤ 16, a ≠ narrW (ab + h) off := fun off hoff heq => by
          have := SignBase.narrW_toNat (idx := ab + h) (k := off) (by omega) (by omega)
          rw [heq] at hout'; omega
        rw [hmemNext, hwOther a (hne_off 0 (by omega)) (hne_off 8 (by omega)) (hne_off 16 (by omega)), hmem12, hmemLoad]
      have hcache4 : L3CacheAt s4 l3Cache :=
        SubtreeCacheAt.of_eqExcept le_rfl (by decide) hcache (L3CacheEqExcept.of_highMem_nil hhighStep)
          (fun _ _ _ hf => hf)
      obtain ⟨t, hstTail, ht_pc, hnTail, hneqTail, hhighTail, hregsTail⟩ :=
        ih (h + 1) s4 (by omega) hs4_pc
          (by rw [hregsStep .x8 (by decide), hx8]) (by rw [hregsStep .x20 (by decide), hx20])
          hs4_24 (by rw [hregsStep .x25 (by decide), hx25]) hs4_28 hcache4
      refine ⟨t, Steps.of_eq (hstStep.trans hstTail) (by omega) (by omega), ht_pc, ?_,
        (hnarrEqStep.mono (fun _ heq => ⟨h, le_rfl, hh, heq⟩)).trans (hneqTail.mono (fun _ ⟨j, hj1, hj2, hj⟩ => ⟨j, by omega, hj2, hj⟩)),
        hhighStep.trans hhighTail, hregsStep.trans hregsTail (fun _ h => h) (fun _ h => h)⟩
      intro j hj1 hj2
      by_cases hjeq : j = h
      · subst hjeq
        exact hneqTail.narrAt (by omega) (fun ⟨j', hj', _, heq'⟩ => by omega) hnarrStep
      · exact hnTail j (by omega) hj2

/-! ### 5. Complete specification `htSignL3Leaf_spec` -/

/-- Complete specification of `ht_sign_l3_leaf` (`signImage` at `AutoLayout.SG_PC_ht_sign_l3_leaf = 0x2f74`):
    lockstep-simulates `leafSkipM skSeed 3 0 leaf vf` (`532` hash blocks), writes all 22 revealed WOTS
    nodes into `NARR[chainIdxNat 3 ob s1 ci]`, and copies `auth[3][0..8]` from `L3CacheAt s l3Cache`
    into `NARR[ab + 0 .. ab + 8]` (`0` hash blocks). -/
theorem htSignL3Leaf_spec
    (skSeed : BitVec 128) (l3Cache : MerkleTree) (leaf ob ab s1 : Nat) (vf : Nat → Nat)
    (hlf : leaf < 512) (hob : ob < 2 ^ 32) (hs1_lt : s1 < 22)
    (h11_ob : 11 < ob) (hob_ab : ob + 21 ≤ ab) (hab_N : ab + 9 ≤ N_NARR)
    (hvf : ∀ ci < 22, vf ci ≤ 42)
    (s : MachineState) (hpc : s.pc = HSL3)
    (hsp_al : (s.getReg .x2).toNat % 8 = 0)
    (hsp_lo : 0x88000 ≤ (s.getReg .x2).toNat - 32)
    (hsp_hi : (s.getReg .x2).toNat ≤ MEMORY_BYTES)
    (hx8 : s.getReg .x8 = BitVec.ofNat 64 ab)
    (hx9 : s.getReg .x9 = 3#64)
    (hx18 : s.getReg .x18 = 0#64)
    (hx20 : s.getReg .x20 = BitVec.ofNat 64 leaf)
    (hx21 : s.getReg .x21 = BitVec.ofNat 64 ob)
    (hx26 : s.getReg .x26 = 22#64)
    (hx27 : s.getReg .x27 = 42#64)
    (hsk0 : s.getMem 16#64 = skSeed.extractLsb' 0 64)
    (hsk1 : s.getMem 24#64 = skSeed.extractLsb' 64 64)
    (hdigs : ∀ ci < 22, (s.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci)).toNat = vf ci)
    (hs1m : s.getMem (ADDR_CTRS + 48#64) = BitVec.ofNat 64 s1)
    (hcache : L3CacheAt s l3Cache) :
    SimRun signImage s (leafSkipM skSeed 3 0 leaf vf) 27000
      (fun t sv cost =>
        t.pc = s.getReg .x1 &&& ~~~1#64 ∧
        t.getReg .x2 = s.getReg .x2 ∧
        sv.length = 22 ∧
        (∀ ci < 22, NarrAt t (chainIdxNat 3 ob s1 ci) (sv.getD ci 0)) ∧
        (∀ h < 9, NarrAt t (ab + h) ((l3Cache.authPath 9 leaf).getD h 0)) ∧
        NarrEqExcept (fun j => (∃ ci < 22, j = chainIdxNat 3 ob s1 ci) ∨ (∃ h < 9, j = ab + h)) s t ∧
        HighMemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220), (0x2a00, 0x2a10),
          ((s.getReg .x2).toNat - 32, (s.getReg .x2).toNat)] s t ∧
        RegsPreserved hsl3Clob s t ∧
        cost.steps ≤ 27000 ∧ cost.cycles ≤ 160000) := by
  set sp := s.getReg .x2 with hsp_def
  have hsp_sub_nat : ∀ k : Nat, k ≤ 32 → (sp - 32#64 + BitVec.ofNat 64 k).toNat = sp.toNat - 32 + k := fun k hk => by
    have h32 : (sp - 32#64).toNat = sp.toNat - 32 := by
      rw [BitVec.toNat_sub, show (32#64 : Word).toNat = 32 from rfl]; unfold MEMORY_BYTES at hsp_hi; omega
    rw [BitVec.toNat_add, h32, bv_ofNat_toNat_small (by omega)]
    unfold MEMORY_BYTES at hsp_hi; exact Nat.mod_eq_of_lt (by omega)
  have hidx_lt : ∀ ci < 22, chainIdxNat 3 ob s1 ci < N_NARR := fun ci hci => by
    unfold chainIdxNat; split_ifs <;> omega
  have hidx_inj : ∀ a b, a < 22 → b < 22 → chainIdxNat 3 ob s1 a = chainIdxNat 3 ob s1 b → a = b := fun a b ha hb heq => by
    unfold chainIdxNat at heq; split_ifs at heq <;> omega
  have hidx_ne_auth : ∀ ci < 22, ∀ h < 9, chainIdxNat 3 ob s1 ci ≠ ab + h := fun ci hci h hh => by
    unfold chainIdxNat; split_ifs <;> omega
  -- 1. Prologue `[0..8)`
  have hsubPro := hsl3Sub 0 8 (by decide)
  have hoblPro : hsl3SymPro.res.obligs s := by
    simp only [Result.obligs, hsl3SymPro.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, ← hsp_def]
    have hsub32 : sp + 0xffffffffffffffe0#64 = sp - 32#64 := by
      rw [show (0xffffffffffffffe0#64 : Word) = -32#64 by decide, BitVec.add_neg_eq_sub]
    have h0 := hsp_sub_nat 0 (by omega); simp only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, Nat.add_zero] at h0
    have h8 := hsp_sub_nat 8 (by omega)
    have h16 := hsp_sub_nat 16 (by omega)
    have h24 := hsp_sub_nat 24 (by omega)
    have heq8 : sp + 0xffffffffffffffe8#64 = sp - 32#64 + 8#64 := by
      rw [← hsub32, BitVec.add_assoc]; congr 1
    have heq16 : sp + 0xfffffffffffffff0#64 = sp - 32#64 + 16#64 := by
      rw [← hsub32, BitVec.add_assoc]; congr 1
    have heq24 : sp + 0xfffffffffffffff8#64 = sp - 32#64 + 24#64 := by
      rw [← hsub32, BitVec.add_assoc]; congr 1
    rw [hsub32, heq8, heq16, heq24]
    exact ⟨accessValid_of_nat _ 8 (by rw [h24]; omega) (by rw [h24]; omega),
      accessValid_of_nat _ 8 (by rw [h16]; omega) (by rw [h16]; omega),
      accessValid_of_nat _ 8 (by rw [h8]; omega) (by rw [h8]; omega),
      accessValid_of_nat _ 8 (by rw [h0]; omega) (by rw [h0]; omega)⟩
  have hstPro := symRun_reloc hsl3SymPro hsl3IndepPro hsubPro s (by simpa using hpc) hoblPro
  set s1' := hsl3SymPro.res.st.toState s (hsl3SymPro.res.pc.eval s + (HSL3 + BitVec.ofNat 64 (4 * 0) - 0x1000#64))
  have hpc1 : s1'.pc = HSL3 + BitVec.ofNat 64 (4 * 8) := by
    simp only [s1', SymState.toState_pc, hsl3SymPro.res, E.eval]; simpa using bv_reloc_idx HSL3 0 8
  have hregsPro : RegsPreserved [.x2, .x17, .x22, .x24] s s1' := SymState.regsPreserved hsl3PresPro s _
  have hsub32 : sp + 0xffffffffffffffe0#64 = sp - 32#64 := by
    rw [show (0xffffffffffffffe0#64 : Word) = -32#64 by decide, BitVec.add_neg_eq_sub]
  have hmemPro : MemEqOutside [(sp.toNat - 32, sp.toNat)] s s1' := by
    apply SymState.memEqOutside s _
    intro kv hkv a ha; have h1 := ha (sp.toNat - 32, sp.toNat) (by simp)
    simp only [hsl3SymPro.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    have h0 := hsp_sub_nat 0 (by omega); simp only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, Nat.add_zero] at h0
    have h8 := hsp_sub_nat 8 (by omega)
    have h16 := hsp_sub_nat 16 (by omega)
    have h24 := hsp_sub_nat 24 (by omega)
    have heq8 : sp + 0xffffffffffffffe8#64 = sp - 32#64 + 8#64 := by rw [← hsub32, BitVec.add_assoc]; congr 1
    have heq16 : sp + 0xfffffffffffffff0#64 = sp - 32#64 + 16#64 := by rw [← hsub32, BitVec.add_assoc]; congr 1
    have heq24 : sp + 0xfffffffffffffff8#64 = sp - 32#64 + 24#64 := by rw [← hsub32, BitVec.add_assoc]; congr 1
    rcases hkv with rfl | rfl | rfl | rfl <;>
      (simp only [Addr.eval, E.eval, BinOp.eval, ← hsp_def, hsub32, heq8, heq16, heq24]; intro heq; rw [heq] at h1)
    · rw [h24] at h1; omega
    · rw [h16] at h1; omega
    · rw [h8] at h1; omega
    · rw [h0] at h1; omega
  have hs1_2 : s1'.getReg .x2 = sp - 32#64 := by
    simp only [s1', SymState.toState_getReg, hsl3SymPro.res, RegFile.get, E.eval, BinOp.eval, ← hsp_def, hsub32]
  have hs1_17 : s1'.getReg .x17 = 1#64 := by simp [s1', hsl3SymPro.res, RegFile.get, E.eval]
  have hs1_22 : s1'.getReg .x22 = BitVec.ofNat 64 leaf := by
    simp [s1', hsl3SymPro.res, RegFile.get, E.eval, hx20]
  have hs1_24 : s1'.getReg .x24 = 0#64 := by simp [s1', hsl3SymPro.res, RegFile.get, E.eval]
  have hstk_saved :
      s1'.getMem (sp - 32#64) = s.getReg .x1 ∧
      s1'.getMem (sp - 32#64 + 8#64) = s.getReg .x22 ∧
      s1'.getMem (sp - 32#64 + 16#64) = s.getReg .x24 ∧
      s1'.getMem (sp - 32#64 + 24#64) = s.getReg .x25 := by
    have h0 := hsp_sub_nat 0 (by omega); simp only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, Nat.add_zero] at h0
    have h8 := hsp_sub_nat 8 (by omega)
    have h16 := hsp_sub_nat 16 (by omega)
    have h24 := hsp_sub_nat 24 (by omega)
    have heq8 : sp + 0xffffffffffffffe8#64 = sp - 32#64 + 8#64 := by rw [← hsub32, BitVec.add_assoc]; congr 1
    have heq16 : sp + 0xfffffffffffffff0#64 = sp - 32#64 + 16#64 := by rw [← hsub32, BitVec.add_assoc]; congr 1
    have heq24 : sp + 0xfffffffffffffff8#64 = sp - 32#64 + 24#64 := by rw [← hsub32, BitVec.add_assoc]; congr 1
    have hne : ∀ i j : Nat, i ≤ 24 → j ≤ 24 → i ≠ j → sp - 32#64 + BitVec.ofNat 64 i ≠ sp - 32#64 + BitVec.ofNat 64 j :=
      fun i j hi hj hij heq => hij (by
        have := congrArg BitVec.toNat heq; rw [hsp_sub_nat i (by omega), hsp_sub_nat j (by omega)] at this; omega)
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [s1', SymState.toState_getMem, hsl3SymPro.res, memEval, Addr.eval, E.eval, BinOp.eval, ← hsp_def,
        hsub32, heq8, heq16, heq24]
      have h0_24 : sp - 32#64 ≠ sp - 32#64 + 24#64 := by simpa using hne 0 24 (by omega) (by omega) (by omega)
      have h0_16 : sp - 32#64 ≠ sp - 32#64 + 16#64 := by simpa using hne 0 16 (by omega) (by omega) (by omega)
      have h0_8 : sp - 32#64 ≠ sp - 32#64 + 8#64 := by simpa using hne 0 8 (by omega) (by omega) (by omega)
      simp only [h0_24, h0_16, h0_8, ↓reduceIte]
    · simp only [s1', SymState.toState_getMem, hsl3SymPro.res, memEval, Addr.eval, E.eval, BinOp.eval, ← hsp_def,
        hsub32, heq8, heq16, heq24]
      have h8_24 : sp - 32#64 + 8#64 ≠ sp - 32#64 + 24#64 := hne 8 24 (by omega) (by omega) (by omega)
      have h8_16 : sp - 32#64 + 8#64 ≠ sp - 32#64 + 16#64 := hne 8 16 (by omega) (by omega) (by omega)
      simp only [h8_24, h8_16, ↓reduceIte]
    · simp only [s1', SymState.toState_getMem, hsl3SymPro.res, memEval, Addr.eval, E.eval, BinOp.eval, ← hsp_def,
        hsub32, heq8, heq16, heq24]
      have h16_24 : sp - 32#64 + 16#64 ≠ sp - 32#64 + 24#64 := hne 16 24 (by omega) (by omega) (by omega)
      simp only [h16_24, ↓reduceIte]
    · simp only [s1', SymState.toState_getMem, hsl3SymPro.res, memEval, Addr.eval, E.eval, BinOp.eval, ← hsp_def,
        hsub32, heq8, heq16, heq24, ↓reduceIte]
  -- 2. Pairs loop (`rem = 11`, simulating `leafSkipM skSeed 3 0 leaf vf`)
  have hlow1 : ∀ a : Word, a.toNat < 0x88000 → s1'.getMem a = s.getMem a := fun a ha =>
    hmemPro a (fun r hr => by simp at hr; rw [hr]; left; omega)
  have hdigs1 : ∀ ci < 22, (s1'.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci)).toNat = vf ci := fun ci hci => by
    rw [← hdigs ci hci, getByte_eq_of_getMem]
    have ha : (alignToDword (ADDR_DIGITS + BitVec.ofNat 64 ci)).toNat < 0x88000 := by
      rw [alignToDword_toNat, BitVec.toNat_add, show ADDR_DIGITS.toNat = 0x1300 by decide,
        bv_ofNat_toNat_small (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    exact hlow1 _ ha
  have hpairs := hsl3Pairs_spec skSeed leaf ob s1 vf hlf hob hs1_lt hvf hidx_lt hidx_inj
    11 0 [] s1' rfl rfl (by simpa using hpc1)
    (by rw [hregsPro .x9 (by decide), hx9]) (by rw [hregsPro .x18 (by decide), hx18])
    (by rw [hregsPro .x21 (by decide), hx21]) hs1_22 (by simpa using hs1_24)
    (by rw [hregsPro .x26 (by decide), hx26]) (by rw [hregsPro .x27 (by decide), hx27]) hs1_17
    (by rw [hlow1 16#64 (by decide), hsk0]) (by rw [hlow1 24#64 (by decide), hsk1])
    hdigs1 (by rw [hlow1 (ADDR_CTRS + 48#64) (by decide), hs1m]) (fun _ h => by omega)
  -- 3. Auth copy loop + epilogue
  have hls_eq : leafSkipM skSeed 3 0 leaf vf = leafSkipM.goPairs skSeed 3 0 leaf vf 22 42 0 11 [] := rfl
  rw [hls_eq, ← bind_pure (leafSkipM.goPairs skSeed 3 0 leaf vf 22 42 0 11 [])]
  refine (SimRun.steps_then hstPro (SimRun.bind (ideal₂ := fun sv => pure sv) (m₂ := 180)
    (P₂ := fun _ sv _ t sv' c =>
      sv' = sv ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x2 = sp ∧
      sv.length = 22 ∧
      (∀ ci < 22, NarrAt t (chainIdxNat 3 ob s1 ci) (sv.getD ci 0)) ∧
      (∀ h < 9, NarrAt t (ab + h) ((l3Cache.authPath 9 leaf).getD h 0)) ∧
      NarrEqExcept (fun j => (∃ ci < 22, j = chainIdxNat 3 ob s1 ci) ∨ (∃ h < 9, j = ab + h)) s t ∧
      HighMemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220), (0x2a00, 0x2a10), (sp.toNat - 32, sp.toNat)] s t ∧
      RegsPreserved hsl3Clob s t ∧
      c.steps = 180 ∧ c.cycles = 180)
    hpairs (fun s2 sv cP ⟨hs2_pc, hlen, hn_ch, hneq_ch, hhigh_ch, hregs_ch, _, _⟩ _ => by
      have hsubAI := hsl3Sub 75 3 (by decide)
      have hstAI := symRun_reloc hsl3SymAuthInit hsl3IndepAuthInit hsubAI s2 hs2_pc trivial
      set s3 := hsl3SymAuthInit.res.st.toState s2 (hsl3SymAuthInit.res.pc.eval s2 + (HSL3 + BitVec.ofNat 64 (4 * 75) - 0x1000#64))
      have hpc3 : s3.pc = HSL3 + BitVec.ofNat 64 (4 * 78) := by
        simp only [s3, SymState.toState_pc, hsl3SymAuthInit.res, E.eval]; exact bv_reloc_idx HSL3 75 3
      have hregsAI : RegsPreserved [.x24, .x25, .x28] s2 s3 := SymState.regsPreserved hsl3PresAuthInit s2 _
      have hmemAI : ∀ a, s3.getMem a = s2.getMem a := SymState.memEq_of_nil hsl3MemNilAuthInit s2 _
      have hhigh_s_3 : HighMemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220), (0x2a00, 0x2a10), (sp.toNat - 32, sp.toNat)] s s3 :=
        ((HighMemEqOutside.of_memEqOutside hmemPro).mono (fun r hr => by simp at hr; rw [hr]; exact ⟨_, by simp, le_rfl, le_rfl⟩)).trans
          ((hhigh_ch.mono (fun r hr => by simp at hr; rcases hr with rfl | rfl | rfl <;> exact ⟨_, by simp, le_rfl, le_rfl⟩)).trans
            (HighMemEqOutside.of_eq hmemAI))
      have hcache3 : L3CacheAt s3 l3Cache :=
        SubtreeCacheAt.of_eqExcept le_rfl (by decide) hcache (fun h idx hh hidx _ off hoff => by
          have hoff16 : off ≤ 16 := by simp at hoff; rcases hoff with rfl | rfl | rfl <;> omega
          have htn := l3SlotAddr_toNat hh hidx hoff16
          have hin := l3SlotAddr_in_cache hh hidx hoff16
          exact hhigh_s_3 _ (by omega) (fun r hr => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl | rfl | rfl | rfl <;> omega))
          (fun _ _ _ hf => hf)
      obtain ⟨s4, hstAuth, hs4_pc, hn_auth, hneq_auth, hhigh_auth, hregs_auth⟩ :=
        hsl3AuthLoop_spec l3Cache leaf ab hlf hab_N 9 0 s3 rfl (by simpa using hpc3)
          (by rw [hregsAI .x8 (by decide), hregs_ch .x8 (by decide), hregsPro .x8 (by decide), hx8])
          (by rw [hregsAI .x20 (by decide), hregs_ch .x20 (by decide), hregsPro .x20 (by decide), hx20])
          (by simp [s3, hsl3SymAuthInit.res, RegFile.get, E.eval])
          (by simp [s3, hsl3SymAuthInit.res, RegFile.get, E.eval])
          (by
            have hs2_20 : s2.getReg .x20 = BitVec.ofNat 64 leaf := by
              rw [hregs_ch .x20 (by decide), hregsPro .x20 (by decide), hx20]
            simp only [s3, SymState.toState_getReg, hsl3SymAuthInit.res, RegFile.get, E.eval, BinOp.eval,
              hs2_20, pow_zero, Nat.div_one]
            rw [show (512#64 : Word) = BitVec.ofNat 64 512 from rfl, bv_ofNat_add, Nat.add_comm]) hcache3
      have hsubEpi := hsl3Sub 90 5 (by decide)
      have hs4_2 : s4.getReg .x2 = sp - 32#64 := by
        rw [hregs_auth .x2 (by decide), hregsAI .x2 (by decide), hregs_ch .x2 (by decide), hs1_2]
      have hoblEpi : hsl3SymEpi.res.obligs s4 := by
        simp only [Result.obligs, hsl3SymEpi.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hs4_2, BitVec.add_zero]
        have h0 := hsp_sub_nat 0 (by omega); simp only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, Nat.add_zero] at h0
        have h8 := hsp_sub_nat 8 (by omega); have h16 := hsp_sub_nat 16 (by omega); have h24 := hsp_sub_nat 24 (by omega)
        exact ⟨accessValid_of_nat _ 8 (by rw [h24]; omega) (by rw [h24]; omega),
          accessValid_of_nat _ 8 (by rw [h16]; omega) (by rw [h16]; omega),
          accessValid_of_nat _ 8 (by rw [h8]; omega) (by rw [h8]; omega),
          accessValid_of_nat _ 8 (by rw [h0]; omega) (by rw [h0]; omega)⟩
      have hstEpi := symRun_reloc hsl3SymEpi hsl3IndepEpi hsubEpi s4 hs4_pc hoblEpi
      set s5 := hsl3SymEpi.res.st.toState s4 (hsl3SymEpi.res.pc.eval s4 + (HSL3 + BitVec.ofNat 64 (4 * 90) - 0x1000#64))
      have hpc5 : s5.pc = HSL3 + BitVec.ofNat 64 (4 * 95) := by
        simp only [s5, SymState.toState_pc, hsl3SymEpi.res, E.eval]; exact bv_reloc_idx HSL3 90 5
      have hregsEpi : RegsPreserved [.x1, .x2, .x22, .x24, .x25] s4 s5 := SymState.regsPreserved hsl3PresEpi s4 _
      have hmemEpi : ∀ a, s5.getMem a = s4.getMem a := SymState.memEq_of_nil hsl3MemNilEpi s4 _
      have hstRet := Steps.of_ret codeAt_hsl3 95 hsl3Code_95 s5 hpc5
      set t := s5.setPC (s5.getReg .x1 &&& ~~~1#64)
      have hmem_4_t : ∀ a, t.getMem a = s4.getMem a := fun a => by rw [MachineState.getMem_setPC, hmemEpi]
      have hstk_4 : ∀ off ≤ 24, s4.getMem (sp - 32#64 + BitVec.ofNat 64 off) = s1'.getMem (sp - 32#64 + BitVec.ofNat 64 off) :=
        fun off hoff => by
          have htn := hsp_sub_nat off (by omega)
          rw [hhigh_auth _ (by omega) (fun _ h => nomatch h), hmemAI,
            hhigh_ch _ (by omega) (fun r hr => by simp at hr; rcases hr with rfl | rfl | rfl <;> omega)]
      have hs5_1 : s5.getReg .x1 = s.getReg .x1 := by
        simp only [s5, SymState.toState_getReg, hsl3SymEpi.res, RegFile.get, E.eval, Addr.eval, BinOp.eval, hs4_2, BitVec.add_zero]
        have h0 : s4.getMem (sp - 32#64) = s1'.getMem (sp - 32#64) := by simpa [BitVec.add_zero] using hstk_4 0 (by omega)
        exact h0.trans hstk_saved.1
      have hs5_2 : s5.getReg .x2 = sp := by
        simp only [s5, SymState.toState_getReg, hsl3SymEpi.res, RegFile.get, E.eval, BinOp.eval, hs4_2]
        rw [BitVec.sub_add_cancel]
      have hs5_22 : s5.getReg .x22 = s.getReg .x22 := by
        simp only [s5, SymState.toState_getReg, hsl3SymEpi.res, RegFile.get, E.eval, Addr.eval, BinOp.eval, hs4_2]
        exact (hstk_4 8 (by omega)).trans hstk_saved.2.1
      have hs5_24 : s5.getReg .x24 = s.getReg .x24 := by
        simp only [s5, SymState.toState_getReg, hsl3SymEpi.res, RegFile.get, E.eval, Addr.eval, BinOp.eval, hs4_2]
        exact (hstk_4 16 (by omega)).trans hstk_saved.2.2.1
      have hs5_25 : s5.getReg .x25 = s.getReg .x25 := by
        simp only [s5, SymState.toState_getReg, hsl3SymEpi.res, RegFile.get, E.eval, Addr.eval, BinOp.eval, hs4_2]
        exact (hstk_4 24 (by omega)).trans hstk_saved.2.2.2
      have hstTail : Steps signImage s2 180 180 t :=
        Steps.of_eq (((hstAI.trans hstAuth).trans hstEpi).trans hstRet) rfl rfl
      refine (SimRun.of_steps_val sv hstTail).conseq (m₂ := 180) le_rfl ?_
      rintro _ sv1 _ ⟨rfl, hsv1, rfl⟩ _; rw [hsv1]
      refine ⟨rfl, by rw [show t.pc = s5.getReg .x1 &&& ~~~1#64 from rfl, hs5_1],
        by rw [show t.getReg .x2 = s5.getReg .x2 from MachineState.getReg_setPC, hs5_2], hlen, ?_, ?_, ?_, ?_, ?_, rfl, rfl⟩
      · intro ci hci
        have hch3 : NarrAt s3 (chainIdxNat 3 ob s1 ci) (sv.getD ci 0) :=
          ⟨(hmemAI _).trans (hn_ch ci hci).1, (hmemAI _).trans (hn_ch ci hci).2.1, (hmemAI _).trans (hn_ch ci hci).2.2⟩
        have hch4 : NarrAt s4 (chainIdxNat 3 ob s1 ci) (sv.getD ci 0) :=
          hneq_auth.narrAt (hidx_lt ci hci) (fun ⟨h, _, hh, heq'⟩ => hidx_ne_auth ci hci h hh heq') hch3
        exact ⟨(hmem_4_t _).trans hch4.1, (hmem_4_t _).trans hch4.2.1, (hmem_4_t _).trans hch4.2.2⟩
      · intro h hh
        have ha := hn_auth h (Nat.zero_le h) hh
        exact ⟨(hmem_4_t _).trans ha.1, (hmem_4_t _).trans ha.2.1, (hmem_4_t _).trans ha.2.2⟩
      · exact ((NarrEqExcept.of_memEqOutside hmemPro (fun r hr => by simp at hr; rw [hr]; right; omega)).trans
          (hneq_ch.mono (fun _ ⟨ci, _, hci, hj⟩ => Or.inl ⟨ci, hci, hj⟩))).trans
          ((NarrEqExcept.of_eq hmemAI).trans ((hneq_auth.mono (fun _ ⟨h, _, hh, hj⟩ => Or.inr ⟨h, hh, hj⟩)).trans
            (NarrEqExcept.of_eq hmem_4_t)))
      · exact (hhigh_s_3.trans (hhigh_auth.mono (fun _ h => nomatch h))).trans (HighMemEqOutside.of_eq hmem_4_t)
      · intro r hr
        rw [show t.getReg r = s5.getReg r from MachineState.getReg_setPC]
        by_cases hr2 : r = .x2
        · subst hr2; exact hs5_2
        · by_cases hr22 : r = .x22
          · subst hr22; exact hs5_22
          · by_cases hr24 : r = .x24
            · subst hr24; exact hs5_24
            · by_cases hr25 : r = .x25
              · subst hr25; exact hs5_25
              · have hr1 : r ≠ .x1 := fun heq => by subst heq; exact hr (by decide)
                have hr_epi : r ∉ ([.x1, .x2, .x22, .x24, .x25] : List Reg) := by
                  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨hr1, hr2, hr22, hr24, hr25⟩
                have hr_body : r ∉ hsl3BodyClob := fun h => hr (mem_hsl3BodyClob_imp h hr24)
                have hr_ai : r ∉ ([.x24, .x25, .x28] : List Reg) := by
                  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
                  exact ⟨hr24, hr25, fun heq => by subst heq; exact hr (by decide)⟩
                have hr_pro : r ∉ ([.x2, .x17, .x22, .x24] : List Reg) := by
                  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
                  exact ⟨hr2, fun heq => by subst heq; exact hr (by decide), hr22, hr24⟩
                rw [hregsEpi r hr_epi, hregs_auth r hr_body, hregsAI r hr_ai, hregs_ch r hr_body, hregsPro r hr_pro]))).conseq
    (m₂ := 27000) (by rw [show hsl3SymPro.res.steps = 8 from rfl]; omega) ?_
  rintro t sv c ⟨c1, ⟨_, sv0, cP, cT, ⟨_, _, _, _, _, _, hstP, hcyP⟩, _,
    ⟨rfl, ht_pc, ht_2, hlen, hn_ch, hn_auth, hneq, hhigh, hregs, hstT, hcyT⟩, _, rfl⟩, _, rfl⟩ _
  have hst_pro : hsl3SymPro.res.steps = 8 := rfl
  have hcy_pro : hsl3SymPro.res.cycles = 8 := rfl
  exact ⟨ht_pc, ht_2, hlen, hn_ch, hn_auth, hneq, hhigh, hregs,
    by simp only [ExecCost.add, hst_pro]; omega, by simp only [ExecCost.add, hcy_pro]; omega⟩

end ShrincsGolfCandidate.Bgs4.Machine.BuildL3Leaf
