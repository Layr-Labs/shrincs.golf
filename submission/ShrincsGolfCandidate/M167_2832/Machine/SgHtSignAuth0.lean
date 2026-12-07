import ShrincsGolfCandidate.M167_2832.Machine.HtLeafProof
import ShrincsGolfCandidate.M167_2832.Machine.SgHtSignGrind

/-!
# `M167_2832` HT Sign `auth0` & `H_wots` Setup Shard (`SgHtSignAuth0.lean`)

Proves:
- `hs_auth0_post_spec` (`57..99` of `CODE_ht_sign`): stores `ADDR_AUTH0`, runs `divmod_128_64`
  (`auth0Strip`), stores `ADDR_CARRY_REM[1+ly]`, fills `HWotsHbufTail`, builds `hWotsBaseHdr`,
  and hoists `K_T_lim, T_carry` to `sp192+152, sp192+160`.
- `hs_auth0_prep_spec` (`21..99` of `CODE_ht_sign`): loads `HT_META[ly]` and `ADDR_POS`,
  computes `auth0` from `L3_HEAP` (`ly = 3`) or `ht_leaf` (`ly < 3`), and runs `hs_auth0_post_spec`.
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.SgHtSignAuth0

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.Wire
open ShrincsGolfCandidate.M167_2832.WotsCode
open ShrincsGolfCandidate.M167_2832.Scheme
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.M167_2832.Machine.Images
open ShrincsGolfCandidate.M167_2832.Machine.AutoLayout
open ShrincsGolfCandidate.M167_2832.Machine.Base
open ShrincsGolfCandidate.M167_2832.Machine.Rodata
open ShrincsGolfCandidate.M167_2832.Machine.LeafHashSpecs
open ShrincsGolfCandidate.M167_2832.Machine.LeafMathSpecs
open ShrincsGolfCandidate.M167_2832.Machine.MemPreds
open ShrincsGolfCandidate.M167_2832.Machine.HtLeafChain
open ShrincsGolfCandidate.M167_2832.Machine.HtLeafProof
open ShrincsGolfCandidate.M167_2832.Machine.SgUnrankCwProof
open ShrincsGolfCandidate.M167_2832.Machine.SgBgsCommon
open ShrincsGolfCandidate.M167_2832.Machine.SgBgsSignR11
open ShrincsGolfCandidate.M167_2832.Machine.SgHtLeafSkipProof
open ShrincsGolfCandidate.M167_2832.Machine.SgHtSignGrind

set_option maxRecDepth 12000
set_option linter.unusedSimpArgs false

/-! ### Symbolic Blocks (`21..99`) -/

private def hsPrep0A   : List (BitVec 32) := (CODE_ht_sign.drop 21).take 10
private def hsPrep0B   : List (BitVec 32) := (CODE_ht_sign.drop 31).take 10
private def hsAuthL3   : List (BitVec 32) := (CODE_ht_sign.drop 41).take 7
private def hsAuthLeaf : List (BitVec 32) := (CODE_ht_sign.drop 49).take 6
private def hsAuthSt1  : List (BitVec 32) := (CODE_ht_sign.drop 56).take 4
private def hsAuthSt2  : List (BitVec 32) := (CODE_ht_sign.drop 60).take 1
private def hsPostDm1  : List (BitVec 32) := (CODE_ht_sign.drop 62).take 6
private def hsPostDm2  : List (BitVec 32) := (CODE_ht_sign.drop 68).take 6
private def hsHbufSet1 : List (BitVec 32) := (CODE_ht_sign.drop 74).take 17
private def hsHbufSet2 : List (BitVec 32) := (CODE_ht_sign.drop 91).take 3
private def hsHbufSet3 : List (BitVec 32) := (CODE_ht_sign.drop 94).take 2

shrincs_block hsPrep0ASym   := symRun {} hsPrep0A   0x1000#64 15
shrincs_block hsPrep0BSym   := symRun {} hsPrep0B   0x1000#64 15
shrincs_block hsAuthL3Sym   := symRun {} hsAuthL3   0x1000#64 10
shrincs_block hsAuthLeafSym := symRun {} hsAuthLeaf 0x1000#64 10
shrincs_block hsAuthSt1Sym  := symRun {} hsAuthSt1  0x1000#64 8
shrincs_block hsAuthSt2Sym  := symRun {} hsAuthSt2  0x1000#64 4
shrincs_block hsPostDm1Sym  := symRun {} hsPostDm1  0x1000#64 10
shrincs_block hsPostDm2Sym  := symRun {} hsPostDm2  0x1000#64 10
shrincs_block hsHbufSet1Sym := symRun {} hsHbufSet1 0x1000#64 22
shrincs_block hsHbufSet2Sym := symRun {} hsHbufSet2 0x1000#64 6
shrincs_block hsHbufSet3Sym := symRun {} hsHbufSet3 0x1000#64 5

private theorem hsIndepPrep0A   : allPcIndep hsPrep0A   = true := rfl
private theorem hsIndepPrep0B   : allPcIndep hsPrep0B   = true := rfl
private theorem hsIndepAuthL3   : allPcIndep hsAuthL3   = true := rfl
private theorem hsIndepAuthLeaf : allPcIndep hsAuthLeaf = true := rfl
private theorem hsIndepAuthSt1  : allPcIndep hsAuthSt1  = true := rfl
private theorem hsIndepAuthSt2  : allPcIndep hsAuthSt2  = true := rfl
private theorem hsIndepPostDm1  : allPcIndep hsPostDm1  = true := rfl
private theorem hsIndepPostDm2  : allPcIndep hsPostDm2  = true := rfl
private theorem hsIndepHbufSet1 : allPcIndep hsHbufSet1 = true := rfl
private theorem hsIndepHbufSet2 : allPcIndep hsHbufSet2 = true := rfl
private theorem hsIndepHbufSet3 : allPcIndep hsHbufSet3 = true := rfl

private theorem hsPresPrep0A   : regFilePreserved [.x5, .x6, .x7, .x21, .x27, .x28] hsPrep0ASym.res.st.regs = true := rfl
private theorem hsPresPrep0B   : regFilePreserved [.x5, .x7, .x22, .x23, .x24, .x25, .x26] hsPrep0BSym.res.st.regs = true := rfl
private theorem hsPresAuthL3   : regFilePreserved [.x5, .x6, .x10, .x11, .x12] hsAuthL3Sym.res.st.regs = true := rfl
private theorem hsPresAuthLeaf : regFilePreserved [.x10, .x11, .x12, .x13, .x14, .x15] hsAuthLeafSym.res.st.regs = true := rfl
private theorem hsPresAuthSt1  : regFilePreserved [.x5] hsAuthSt1Sym.res.st.regs = true := rfl
private theorem hsPresAuthSt2  : regFilePreserved [.x12] hsAuthSt2Sym.res.st.regs = true := rfl
private theorem hsPresPostDm1  : regFilePreserved [.x5, .x6, .x8] hsPostDm1Sym.res.st.regs = true := rfl
private theorem hsPresPostDm2  : regFilePreserved [.x6, .x7, .x28, .x29, .x30, .x31] hsPostDm2Sym.res.st.regs = true := rfl
private theorem hsPresHbufSet1 : regFilePreserved [.x5, .x9, .x10, .x18] hsHbufSet1Sym.res.st.regs = true := rfl
private theorem hsPresHbufSet2 : regFilePreserved [.x5, .x19] hsHbufSet2Sym.res.st.regs = true := rfl
private theorem hsPresHbufSet3 : regFilePreserved [.x5] hsHbufSet3Sym.res.st.regs = true := rfl

private theorem hsMemPrep0A   : hsPrep0ASym.res.st.mem = [] := rfl
private theorem hsMemPrep0B   : hsPrep0BSym.res.st.mem = [] := rfl
private theorem hsMemAuthL3   : hsAuthL3Sym.res.st.mem = [] := rfl
private theorem hsMemAuthLeaf : hsAuthLeafSym.res.st.mem = [] := rfl
private theorem hsMemAuthSt2  : hsAuthSt2Sym.res.st.mem = [] := rfl
private theorem hsMemPostDm2  : hsPostDm2Sym.res.st.mem = [] := rfl

/-! ### BitVec & GoodDigest Arithmetic Lemmas -/

theorem gd_htLeafAt_lt (gd : GoodDigest) {ly : Nat} (hly : ly < 4) : gd.htLeafAt ly < htN ly := by
  rcases (show ly = 0 ∨ ly = 1 ∨ ly = 2 ∨ ly = 3 by omega) with rfl | rfl | rfl | rfl
  · exact gd.lf0.isLt
  · exact gd.lf1.isLt
  · exact gd.lf2.isLt
  · exact gd.lf3.isLt

theorem gd_posNat_lt (gd : GoodDigest) : gd.posNat < 2 ^ 38 := by
  unfold GoodDigest.posNat GoodDigest.htPos htPosToNat; dsimp only
  have h0 : gd.lf0.val < 992 := gd.lf0.isLt
  have h1 : gd.lf1.val < 992 := gd.lf1.isLt
  have h2 : gd.lf2.val < 512 := gd.lf2.isLt
  have h3 : gd.lf3.val < 416 := gd.lf3.isLt
  omega

theorem xor_one_lt_even {x m : Nat} (hxm : x < 2 * m) : x ^^^ 1 < 2 * m := by
  have h : x ^^^ 1 = if x % 2 = 0 then x + 1 else x - 1 := by
    apply Nat.eq_of_testBit_eq; intro k
    cases k with
    | zero =>
      simp only [Nat.testBit_xor, Nat.testBit_zero]
      by_cases hp : x % 2 = 0
      · simp [hp, Nat.testBit, Nat.shiftRight_zero, Nat.and_one_is_mod]; omega
      · simp [hp, Nat.testBit, Nat.shiftRight_zero, Nat.and_one_is_mod]; omega
    | succ k' =>
      have h1 : (1 : Nat).testBit (k' + 1) = false :=
        Nat.testBit_lt_two_pow (Nat.one_lt_two_pow (by omega))
      rw [Nat.testBit_xor, h1, Bool.xor_false, Nat.testBit_succ]
      by_cases hp : x % 2 = 0
      · rw [if_pos hp, Nat.testBit_succ, show (x + 1) / 2 = x / 2 by omega]
      · rw [if_neg hp, Nat.testBit_succ, show (x - 1) / 2 = x / 2 by omega]
  rw [h]; split_ifs <;> omega

theorem xor_one_ne (x : Nat) : x ^^^ 1 ≠ x := by
  intro h; have := congrArg (·.testBit 0) h; simp at this; omega

theorem bv_xor_one (x : Nat) (hx : x < 2 ^ 63) :
    BitVec.ofNat 64 x ^^^ 1#64 = BitVec.ofNat 64 (x ^^^ 1) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and, Nat.testBit_xor]

theorem gd_sib_lt (gd : GoodDigest) {ly : Nat} (hly : ly < 4) : (gd.htLeafAt ly) ^^^ 1 < htN ly := by
  have h := gd_htLeafAt_lt gd hly
  have hev : htN ly = 2 * (htN ly / 2) := by
    rcases (show ly = 0 ∨ ly = 1 ∨ ly = 2 ∨ ly = 3 by omega) with rfl | rfl | rfl | rfl <;> decide
  rw [hev] at h ⊢; exact xor_one_lt_even h

theorem node_lo_combine (nd : Node) (hlt : nd.toNat < 2 ^ 128) :
    (nodeLo0 nd).toNat + (nodeLo1 nd).toNat * 2 ^ 64 = nd.toNat := by
  unfold nodeLo0 nodeLo1
  simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_zero]
  rw [Nat.shiftRight_eq_div_pow]
  have hmod : (nd.toNat / 2 ^ 64) % 2 ^ 64 = nd.toNat / 2 ^ 64 :=
    Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (by rw [show (2 : Nat) ^ 64 * 2 ^ 64 = 2 ^ 128 from by decide]; exact hlt))
  rw [hmod, Nat.mul_comm]; exact Nat.mod_add_div nd.toNat (2 ^ 64)

theorem merkleNodeOf_lt128 (raw : BitVec 256) : (merkleNodeOf raw).toNat < 2 ^ 128 := by
  have h := inMerkle_merkleNodeOf raw
  unfold InMerkle MERKLE_RADIX HI_A LO_A at h; omega

theorem hWotsBaseHdr_build (ly lf : Nat) (curL curR : Node) (hly : ly < 4) (hlf : lf < 1024) :
    ((((4#64 ||| (BitVec.ofNat 64 ly <<< 8)) ||| (BitVec.ofNat 64 lf <<< 12)) |||
      (BitVec.ofNat 64 (nodeHiBit curL) <<< 48)) ||| (BitVec.ofNat 64 (nodeHiBit curR) <<< 49)) =
    hWotsBaseHdr ly lf curL curR := by
  have hbL := nodeHiBit_lt2 curL; have hbR := nodeHiBit_lt2 curR
  have hsum : TAG_H_WOTS + ly * 2 ^ 8 + lf * 2 ^ 12 + nodeHiBit curL * 2 ^ 48 + nodeHiBit curR * 2 ^ 49 =
      ((4 + ly * 2 ^ 8) + lf * 2 ^ 12) + (nodeHiBit curL + nodeHiBit curR * 2) * 2 ^ 48 := by
    unfold TAG_H_WOTS; ring
  unfold hWotsBaseHdr; rw [hsum]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and]
  have hsplit : ∀ (j u v s : Nat), u < 2 ^ s → (u + v * 2 ^ s).testBit j =
      if j < s then u.testBit j else v.testBit (j - s) := by
    intro j u v s hu
    by_cases his : j < s
    · simp only [his, ↓reduceIte]
      have hd : (u + v * 2 ^ s) / 2 ^ j = u / 2 ^ j + v * 2 ^ (s - j) := by
        rw [show (2 : Nat) ^ s = 2 ^ (s - j) * 2 ^ j by rw [← pow_add]; congr 1; omega,
          ← Nat.mul_assoc, Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide))]
      have h2m : v * 2 ^ (s - j) = 2 * (v * 2 ^ (s - j - 1)) := by
        rw [show (2 : Nat) ^ (s - j) = 2 * 2 ^ (s - j - 1) by rw [← Nat.pow_succ']; congr 1; omega]; ring
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow, hd, h2m, Nat.testBit, Nat.shiftRight_eq_div_pow,
        Nat.and_comm 1, Nat.and_comm 1, Nat.and_one_is_mod, Nat.and_one_is_mod, Nat.add_mul_mod_self_left]
    · simp only [his, ↓reduceIte]
      have hd : (u + v * 2 ^ s) / 2 ^ j = v / 2 ^ (j - s) := by
        rw [show (2 : Nat) ^ j = 2 ^ s * 2 ^ (j - s) by rw [← pow_add]; congr 1; omega,
          ← Nat.div_div_eq_div_mul, Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide)),
          Nat.div_eq_of_lt hu, Nat.zero_add]
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow, hd, Nat.testBit, Nat.shiftRight_eq_div_pow]
  have h0_lt : (4 + ly * 2 ^ 8) + lf * 2 ^ 12 < 2 ^ 48 := by omega
  have h1_lt : 4 + ly * 2 ^ 8 < 2 ^ 12 := by omega
  have h2_lt : 4 < 2 ^ 8 := by decide
  have h3_lt : nodeHiBit curL < 2 ^ 1 := by omega
  rw [hsplit i _ _ 48 h0_lt, hsplit i _ _ 12 h1_lt, hsplit i _ _ 8 h2_lt,
      show nodeHiBit curL + nodeHiBit curR * 2 = nodeHiBit curL + nodeHiBit curR * 2 ^ 1 by ring,
      hsplit (i - 48) _ _ 1 h3_lt]
  have hbit0 : ∀ (x k : Nat), x < 2 ^ k → x.testBit k = false := fun x k hx => by
    rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hx]; rfl
  have hbitGe : ∀ (x m k : Nat), x < 2 ^ m → m ≤ k → x.testBit k = false := fun x m k hx hmk => by
    rw [Nat.testBit, Nat.shiftRight_eq_div_pow,
      Nat.div_eq_of_lt (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) hmk))]; rfl
  by_cases h8 : i < 8
  · simp [h8, show i < 12 by omega, show i < 48 by omega, show ¬ (8 ≤ i) by omega,
      show ¬ (12 ≤ i) by omega, show ¬ (48 ≤ i) by omega, show ¬ (49 ≤ i) by omega]
  · by_cases h12 : i < 12
    · have h4 : (4 : Nat).testBit i = false := hbitGe 4 8 i (by decide) (by omega)
      simp [h8, h12, show i < 48 by omega, show 8 ≤ i by omega, show i - 8 < 64 by omega,
        show ¬ (12 ≤ i) by omega, show ¬ (48 ≤ i) by omega, show ¬ (49 ≤ i) by omega, h4]
    · by_cases h48 : i < 48
      · have h4 : (4 : Nat).testBit i = false := hbitGe 4 8 i (by decide) (by omega)
        have hlyb : ly.testBit (i - 8) = false := hbitGe ly 4 (i - 8) (by omega) (by omega)
        simp [h8, h12, h48, show 8 ≤ i by omega, show 12 ≤ i by omega, show i - 12 < 64 by omega,
          show ¬ (48 ≤ i) by omega, show ¬ (49 ≤ i) by omega, h4, hlyb]
      · by_cases h49 : i = 48
        · subst h49
          have h4 : (4 : Nat).testBit 48 = false := by decide
          have hlyb : ly.testBit 40 = false := hbitGe ly 4 40 (by omega) (by omega)
          have hlfb : lf.testBit 36 = false := hbitGe lf 10 36 (by omega) (by omega)
          simp [h4, hlyb, hlfb]
        · have h4 : (4 : Nat).testBit i = false := hbitGe 4 8 i (by decide) (by omega)
          have hlyb : ly.testBit (i - 8) = false := hbitGe ly 4 (i - 8) (by omega) (by omega)
          have hlfb : lf.testBit (i - 12) = false := hbitGe lf 10 (i - 12) (by omega) (by omega)
          have hLb : (nodeHiBit curL).testBit (i - 48) = false := hbitGe _ 1 (i - 48) (by omega) (by omega)
          have hsub : i - 48 - 1 = i - 49 := by omega
          simp [h8, h12, h48, show ¬ (i - 48 < 1) by omega, show 8 ≤ i by omega, show 12 ≤ i by omega,
            show 48 ≤ i by omega, show 49 ≤ i by omega, show i - 49 < 64 by omega, h4, hlyb, hlfb, hLb, hsub]

/-! ### Part 1: `hs_auth0_post_spec` (`57..99`, pure `Steps`) -/

def hsAuth0PostRange (ly : Nat) (sp192 : Word) : List (Nat × Nat) :=
  [(0x1008, 0x1040), (0x10a0 + 16 * ly, 0x10b0 + 16 * ly), (0x1360, 0x1378),
   (sp192.toNat + 152, sp192.toNat + 168)]

theorem hs_auth0_post_spec {image : Image} (hc : HtSignCode image)
    (ly tree lf : Nat) (auth0 curL curR : Node) (sp192 : Word)
    (hly : ly < 4) (hlf : lf < 1024) (hauthLt : auth0.toNat < 2 ^ 128)
    (hsp8 : sp192.toNat % 8 = 0) (hspLo : 0x100000 ≤ sp192.toNat) (hspHi : sp192.toNat + 192 ≤ RODATA_LO)
    (s : MachineState)
    (hpc : s.pc = SG_PC_ht_sign + 0xe0#64)
    (hro : RodataAt s)
    (hsp : s.getReg .x2 = sp192)
    (ha0 : s.getReg .x10 = nodeLo0 auth0)
    (ha1 : s.getReg .x11 = nodeLo1 auth0)
    (ha2 : s.getReg .x12 = BitVec.ofNat 64 (nodeHiBit auth0))
    (h20 : s.getReg .x20 = BitVec.ofNat 64 ly)
    (h21 : s.getReg .x21 = BitVec.ofNat 64 tree)
    (h22 : s.getReg .x22 = BitVec.ofNat 64 lf)
    (h27 : s.getReg .x27 = DATA_BASE + BitVec.ofNat 64 (128 * ly))
    (hcurL : s.getMem (sp192 + 104#64) = nodeLo0 curL ∧ s.getMem (sp192 + 112#64) = nodeLo1 curL ∧
             s.getMem (sp192 + 120#64) = BitVec.ofNat 64 (nodeHiBit curL))
    (hcurR : s.getMem (sp192 + 128#64) = nodeLo0 curR ∧ s.getMem (sp192 + 136#64) = nodeLo1 curR ∧
             s.getMem (sp192 + 144#64) = BitVec.ofNat 64 (nodeHiBit curR)) :
    let (a0Rem, targetT) := auth0Strip ly auth0
    ∃ st cyc t,
      Steps image s st cyc t ∧
      st ≤ 700 ∧ cyc ≤ 700 ∧
      t.pc = SG_PC_ht_sign + 0x180#64 ∧
      t.getReg .x8 = BitVec.ofNat 64 targetT ∧
      t.getReg .x9 = hWotsBaseHdr ly lf curL curR ∧
      t.getReg .x18 = 0#64 ∧
      t.getReg .x19 = BitVec.ofNat 64 (htMaxCtr ly) ∧
      RegsPreserved (.x8 :: .x9 :: .x18 :: .x19 :: callerClob) s t ∧
      MemEqOutside (hsAuth0PostRange ly sp192) s t ∧
      NodeAt t ADDR_AUTH0 auth0 ∧
      t.getMem (ADDR_CARRY_REM + BitVec.ofNat 64 (16 + 16 * ly)) = BitVec.ofNat 64 (a0Rem % 2 ^ 64) ∧
      t.getMem (ADDR_CARRY_REM + BitVec.ofNat 64 (16 + 16 * ly) + 8#64) = BitVec.ofNat 64 (a0Rem / 2 ^ 64) ∧
      HWotsHbufTail t tree curL curR ∧
      t.getMem (sp192 + 152#64) = BitVec.ofNat 64 (K_HIT_144 * htCarryT ly) ∧
      t.getMem (sp192 + 160#64) = BitVec.ofNat 64 (htCarryT ly) := by
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  have hroLo : RODATA_LO = 0xfffbf0 := rfl
  set base := SG_PC_ht_sign
  have hspOff : ∀ off : Nat, off ≤ 160 → (sp192 + BitVec.ofNat 64 off).toNat = sp192.toNat + off := fun off ho => by
    rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hmetaOff : ∀ off : Nat, off ≤ 120 → (DATA_BASE + BitVec.ofNat 64 (128 * ly) + BitVec.ofNat 64 off).toNat = RODATA_LO + 128 * ly + off :=
    fun off ho => by simp only [BitVec.toNat_add, BitVec.toNat_ofNat, DATA_BASE, RODATA_LO]; omega
  have hmeta := hro.htMeta ly hly
  have hTpos : 0 < htCarryT ly := htCarryT_pos ly
  have hT63 : htCarryT ly < 2 ^ 63 := by
    rcases (show ly = 0 ∨ ly = 1 ∨ ly = 2 ∨ ly = 3 by omega) with rfl | rfl | rfl | rfl <;> decide
  -- 1. Store ADDR_AUTH0 (`57..61`) + load T_carry (`62`), call `divmod_128_64` (`63`)
  have hstSt1 := symRun_reloc hsAuthSt1Sym hsIndepAuthSt1 (CodeAt.sub hc.hs 56 4 (by decide)) s hpc (by trivial)
  set s1a := hsAuthSt1Sym.res.st.toState s (hsAuthSt1Sym.res.pc.eval s + ((base + 0xe0#64) - 0x1000#64))
  have hs1apc : s1a.pc = base + 0xf0#64 := by
    rw [SymState.toState_pc]; dsimp only [hsAuthSt1Sym.res, E.eval]
    exact bv_reloc_off base 0xe0#64 0x1010#64 0xf0#64 (by decide)
  have hs1apr : RegsPreserved [.x5] s s1a := regsPreserved_of_sym hsPresAuthSt1 s _
  have hs1am : MemEqOutside [(0x1360, 0x1378)] s s1a := by
    apply SymState.memEqOutside; intro kv hkv a ha; dsimp only [hsAuthSt1Sym.res] at hkv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl <;> (
      intro heq; have := congrArg BitVec.toNat heq; dsimp only [Addr.eval] at this; simp at this
      have h0 := ha (0x1360, 0x1378) (List.mem_cons_self ..); omega)
  have hs1a_auth0 : NodeAt s1a ADDR_AUTH0 auth0 := by
    refine ⟨?_, ?_, ?_⟩
    · rw [SymState.toState_getMem]; dsimp only [hsAuthSt1Sym.res, memEval, Addr.eval]
      simp only [ADDR_AUTH0, BitVec.reduceEq, ↓reduceIte]; exact ha0
    · rw [SymState.toState_getMem]; dsimp only [hsAuthSt1Sym.res, memEval, Addr.eval]
      simp only [ADDR_AUTH0, BitVec.reduceEq, ↓reduceIte]; exact ha1
    · rw [SymState.toState_getMem]; dsimp only [hsAuthSt1Sym.res, memEval, Addr.eval]
      simp only [ADDR_AUTH0, BitVec.reduceEq, ↓reduceIte]; exact ha2
  have hs1a_27 : s1a.getReg .x27 = DATA_BASE + BitVec.ofNat 64 (128 * ly) := (hs1apr .x27 (by simp)).trans h27
  have hstSt2 := symRun_reloc hsAuthSt2Sym hsIndepAuthSt2 (CodeAt.sub hc.hs 60 1 (by decide)) s1a hs1apc
    (by dsimp only [Result.obligs, Oblig.all, hsAuthSt2Sym.res, Oblig.holds, Addr.eval, E.eval]
        rw [hs1a_27]; exact bgsAccessValid8 (by rw [hmetaOff 48 (by omega)]; omega) (by rw [hmetaOff 48 (by omega)]; omega))
  set s1 := hsAuthSt2Sym.res.st.toState s1a (hsAuthSt2Sym.res.pc.eval s1a + ((base + 0xf0#64) - 0x1000#64))
  have hs1pc : s1.pc = base + 0xf4#64 := by
    rw [SymState.toState_pc]; dsimp only [hsAuthSt2Sym.res, E.eval]
    exact bv_reloc_off base 0xf0#64 0x1004#64 0xf4#64 (by decide)
  have hs1pr2 : RegsPreserved [.x12] s1a s1 := regsPreserved_of_sym hsPresAuthSt2 s1a _
  have hs1pr : RegsPreserved [.x5, .x12] s s1 :=
    (hs1apr.sgWeaken (by decide)).sgComp (hs1pr2.sgWeaken (by decide))
  have hs1m2 : ∀ a, s1.getMem a = s1a.getMem a := SymState.memEq_of_nil hsMemAuthSt2 s1a _
  have hs1m : MemEqOutside [(0x1360, 0x1378)] s s1 := fun a ha => (hs1m2 a).trans (hs1am a ha)
  have hs1_auth0 : NodeAt s1 ADDR_AUTH0 auth0 :=
    ⟨(hs1m2 _).trans hs1a_auth0.1, (hs1m2 _).trans hs1a_auth0.2.1, (hs1m2 _).trans hs1a_auth0.2.2⟩
  have hjal := sg_jal hc.hs 61 0xd91fe0ef#32 0x1fed90#21 rfl rfl s1 hs1pc
  set s2 := (s1.setReg .x1 (s1.pc + 4#64)).setPC (s1.pc + signExtend21 0x1fed90#21)
  have hs2pc : s2.pc = SG_PC_divmod_128_64 := by dsimp only [s2, MachineState.setPC]; rw [hs1pc]; decide
  have hs2_ra : s2.getReg .x1 = base + 0xf8#64 := by
    dsimp only [s2]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hs1pc]; decide
  obtain ⟨s3, kDm, cycDm, hkDm, hcycDm, hstDm, hs3pc, hs3_10, hs3_11, hs3_12, hs3pr2, hs3m2⟩ :=
    divmod128_64_spec hc.dm128 s2 hs2pc (nodeLo0 auth0) (nodeLo1 auth0) (htCarryT ly) hTpos hT63
      (by dsimp only [s2]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs1pr .x10 (by simp), ha0])
      (by dsimp only [s2]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs1pr .x11 (by simp), ha1])
      (by dsimp only [s2]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
            SymState.toState_getReg]; dsimp only [hsAuthSt2Sym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval]
          rw [hs1a_27, hs1am _ (fun r hr => by simp at hr; subst hr; right; rw [hmetaOff 48 (by omega)]; omega)]
          exact hmeta.2.2.2.2.2.2.1)
  have hV_eq : (nodeLo0 auth0).toNat + (nodeLo1 auth0).toNat * 2 ^ 64 = auth0.toNat := node_lo_combine auth0 hauthLt
  rw [hV_eq] at hs3_10 hs3_11 hs3_12
  have hs3pc' : s3.pc = base + 0xf8#64 := by rw [hs3pc, hs2_ra]; decide
  have hs3pr_s : RegsPreserved callerClob s s3 := fun r hr => by
    have hne1 : r ≠ .x1 := fun h => hr (h ▸ by decide)
    have hdm : r ∉ divmod128Clob := by revert hr; cases r <;> decide
    have hst : r ∉ [.x5, .x12] := by revert hr; cases r <;> decide
    rw [hs3pr2 r hdm]; dsimp only [s2]
    rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hne1.symm, hs1pr r hst]
  have hs3m_s : MemEqOutside [(0x1360, 0x1378)] s s3 := fun a ha => by
    rw [hs3m2 a]; dsimp only [s2]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hs1m a ha]
  have hs3_2 : s3.getReg .x2 = sp192 := (hs3pr_s .x2 (by decide)).trans hsp
  have hs3_20 : s3.getReg .x20 = BitVec.ofNat 64 ly := (hs3pr_s .x20 (by decide)).trans h20
  -- 2. Store carryRem[1 + ly], set s0 = targetT (`64..70`), load curL/curR (`71..76`)
  have hcr0 : (BitVec.ofNat 64 ly <<< 4) + 0x10a0#64 = ADDR_CARRY_REM + BitVec.ofNat 64 (16 + 16 * ly) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, ADDR_CARRY_REM, Nat.shiftLeft_eq]; omega
  have hcr8 : (BitVec.ofNat 64 ly <<< 4) + 0x10a8#64 = ADDR_CARRY_REM + BitVec.ofNat 64 (16 + 16 * ly) + 8#64 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, ADDR_CARRY_REM, Nat.shiftLeft_eq]; omega
  have hcr0_n : (ADDR_CARRY_REM + BitVec.ofNat 64 (16 + 16 * ly)).toNat = 0x10a0 + 16 * ly := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_CARRY_REM]; omega
  have hcr8_n : (ADDR_CARRY_REM + BitVec.ofNat 64 (16 + 16 * ly) + 8#64).toNat = 0x10a0 + 16 * ly + 8 := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_CARRY_REM]; omega
  have hstPost1 := symRun_reloc hsPostDm1Sym hsIndepPostDm1 (CodeAt.sub hc.hs 62 6 (by decide)) s3 hs3pc'
    (by dsimp only [Result.obligs, Oblig.all, hsPostDm1Sym.res, Oblig.holds, Addr.eval, E.eval, BinOp.eval]
        rw [show (4#64 : Word).toNat % 64 = 4 from rfl, hs3_20, hcr0, hcr8]
        exact ⟨bgsAccessValid8 (by rw [hcr8_n]; omega) (by rw [hcr8_n]; omega),
               bgsAccessValid8 (by rw [hcr0_n]; omega) (by rw [hcr0_n]; omega)⟩)
  set s4a := hsPostDm1Sym.res.st.toState s3 (hsPostDm1Sym.res.pc.eval s3 + ((base + 0xf8#64) - 0x1000#64))
  have hs4apc : s4a.pc = base + 0x110#64 := by
    rw [SymState.toState_pc]; dsimp only [hsPostDm1Sym.res, E.eval]
    exact bv_reloc_off base 0xf8#64 0x1018#64 0x110#64 (by decide)
  have hs4apr3 : RegsPreserved [.x5, .x6, .x8] s3 s4a := regsPreserved_of_sym hsPresPostDm1 s3 _
  have hs4am3 : MemEqOutside [(0x10a0 + 16 * ly, 0x10b0 + 16 * ly)] s3 s4a := by
    apply SymState.memEqOutside; intro kv hkv a ha; dsimp only [hsPostDm1Sym.res] at hkv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl <;> (
      dsimp only [Addr.eval, E.eval, BinOp.eval]; rw [show (4#64 : Word).toNat % 64 = 4 from rfl, hs3_20]
      (first | rw [hcr8] | rw [hcr0]); intro heq; subst heq
      rcases ha _ (List.mem_cons_self ..) with h | h <;> (
        dsimp only at h; (first | rw [hcr8_n] at h | rw [hcr0_n] at h); omega))
  have hs4a_2 : s4a.getReg .x2 = sp192 := (hs4apr3 .x2 (by simp)).trans hs3_2
  have hs4a_8 : s4a.getReg .x8 = BitVec.ofNat 64 (auth0.toNat % htCarryT ly) := by
    rw [SymState.toState_getReg]; dsimp only [hsPostDm1Sym.res, RegFile.get, E.eval]; exact hs3_12
  have hs4a_cr : s4a.getMem (ADDR_CARRY_REM + BitVec.ofNat 64 (16 + 16 * ly)) = BitVec.ofNat 64 (auth0.toNat / htCarryT ly % 2 ^ 64) ∧
      s4a.getMem (ADDR_CARRY_REM + BitVec.ofNat 64 (16 + 16 * ly) + 8#64) = BitVec.ofNat 64 (auth0.toNat / htCarryT ly / 2 ^ 64) := by
    have hne := sg_bv_add_ne (ADDR_CARRY_REM + BitVec.ofNat 64 (16 + 16 * ly))
    refine ⟨?_, ?_⟩
    · rw [SymState.toState_getMem]; dsimp only [hsPostDm1Sym.res]
      rw [sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval, BinOp.eval]; rw [show (4#64 : Word).toNat % 64 = 4 from rfl, hs3_20, hcr8]
                                have h := hne 0#64 8#64 (by decide); simpa using h),
          sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval, BinOp.eval]; rw [show (4#64 : Word).toNat % 64 = 4 from rfl, hs3_20, hcr0])]
      exact hs3_10
    · rw [SymState.toState_getMem]; dsimp only [hsPostDm1Sym.res]
      rw [sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval, BinOp.eval]; rw [show (4#64 : Word).toNat % 64 = 4 from rfl, hs3_20, hcr8])]
      exact hs3_11
  have hstPost2 := symRun_reloc hsPostDm2Sym hsIndepPostDm2 (CodeAt.sub hc.hs 68 6 (by decide)) s4a hs4apc
    (by dsimp only [Result.obligs, Oblig.all, hsPostDm2Sym.res, Oblig.holds, Addr.eval, E.eval]
        rw [hs4a_2]
        exact ⟨bgsAccessValid8 (by rw [hspOff 144 (by omega)]; omega) (by rw [hspOff 144 (by omega)]; omega),
               bgsAccessValid8 (by rw [hspOff 136 (by omega)]; omega) (by rw [hspOff 136 (by omega)]; omega),
               bgsAccessValid8 (by rw [hspOff 128 (by omega)]; omega) (by rw [hspOff 128 (by omega)]; omega),
               bgsAccessValid8 (by rw [hspOff 120 (by omega)]; omega) (by rw [hspOff 120 (by omega)]; omega),
               bgsAccessValid8 (by rw [hspOff 112 (by omega)]; omega) (by rw [hspOff 112 (by omega)]; omega),
               bgsAccessValid8 (by rw [hspOff 104 (by omega)]; omega) (by rw [hspOff 104 (by omega)]; omega)⟩)
  set s4 := hsPostDm2Sym.res.st.toState s4a (hsPostDm2Sym.res.pc.eval s4a + ((base + 0x110#64) - 0x1000#64))
  have hs4pc : s4.pc = base + 0x128#64 := by
    rw [SymState.toState_pc]; dsimp only [hsPostDm2Sym.res, E.eval]
    exact bv_reloc_off base 0x110#64 0x1018#64 0x128#64 (by decide)
  have hs4pr_a : RegsPreserved [.x6, .x7, .x28, .x29, .x30, .x31] s4a s4 := regsPreserved_of_sym hsPresPostDm2 s4a _
  have hs4pr3 : RegsPreserved [.x5, .x6, .x7, .x8, .x28, .x29, .x30, .x31] s3 s4 :=
    (hs4apr3.sgWeaken (by decide)).sgComp (hs4pr_a.sgWeaken (by decide))
  have hs4m_a : ∀ a, s4.getMem a = s4a.getMem a := SymState.memEq_of_nil hsMemPostDm2 s4a _
  have hs4m3 : MemEqOutside [(0x10a0 + 16 * ly, 0x10b0 + 16 * ly)] s3 s4 := fun a ha => (hs4m_a a).trans (hs4am3 a ha)
  have hs4a_sp_cur : ∀ off : Nat, 104 ≤ off → off ≤ 144 → s4a.getMem (sp192 + BitVec.ofNat 64 off) = s.getMem (sp192 + BitVec.ofNat 64 off) :=
    fun off h1 h2 =>
      (hs4am3 _ (fun r hr => by simp at hr; subst hr; right; rw [hspOff off (by omega)]; omega)).trans
        (hs3m_s _ (fun r hr => by simp at hr; subst hr; right; rw [hspOff off (by omega)]; omega))
  have hs4_cr : s4.getMem (ADDR_CARRY_REM + BitVec.ofNat 64 (16 + 16 * ly)) = BitVec.ofNat 64 (auth0.toNat / htCarryT ly % 2 ^ 64) ∧
      s4.getMem (ADDR_CARRY_REM + BitVec.ofNat 64 (16 + 16 * ly) + 8#64) = BitVec.ofNat 64 (auth0.toNat / htCarryT ly / 2 ^ 64) :=
    ⟨(hs4m_a _).trans hs4a_cr.1, (hs4m_a _).trans hs4a_cr.2⟩
  have hs4_cur : s4.getReg .x6 = nodeLo0 curL ∧ s4.getReg .x7 = nodeLo1 curL ∧
      s4.getReg .x28 = BitVec.ofNat 64 (nodeHiBit curL) ∧
      s4.getReg .x29 = nodeLo0 curR ∧ s4.getReg .x30 = nodeLo1 curR ∧
      s4.getReg .x31 = BitVec.ofNat 64 (nodeHiBit curR) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (
      rw [SymState.toState_getReg]; dsimp only [hsPostDm2Sym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval]
      rw [hs4a_2, hs4a_sp_cur _ (by omega) (by omega)]
      first | exact hcurL.1 | exact hcurL.2.1 | exact hcurL.2.2 | exact hcurR.1 | exact hcurR.2.1 | exact hcurR.2.2)
  have hs4_2 : s4.getReg .x2 = sp192 := (hs4pr3 .x2 (by simp)).trans hs3_2
  have hs4_20 : s4.getReg .x20 = BitVec.ofNat 64 ly := (hs4pr3 .x20 (by simp)).trans hs3_20
  have hs4_21 : s4.getReg .x21 = BitVec.ofNat 64 tree := (hs4pr3 .x21 (by simp)).trans ((hs3pr_s .x21 (by decide)).trans h21)
  have hs4_22 : s4.getReg .x22 = BitVec.ofNat 64 lf := (hs4pr3 .x22 (by simp)).trans ((hs3pr_s .x22 (by decide)).trans h22)
  have hs4_27 : s4.getReg .x27 = DATA_BASE + BitVec.ofNat 64 (128 * ly) := (hs4pr3 .x27 (by simp)).trans ((hs3pr_s .x27 (by decide)).trans h27)
  have hro4 : RodataAt s4 := (hro.of_memEqOutside hs3m_s (fun r hr => by simp at hr; subst hr; omega)).of_memEqOutside hs4m3
    (fun r hr => by simp at hr; subst hr; omega)
  -- 3. Fill HBUF[8..56], build s1 = hWotsBaseHdr, set s2 = 0 (`77..94`), then hoist s3, sp+152 (`95..97`), sp+160 (`98..99`)
  have hstH1 := symRun_reloc hsHbufSet1Sym hsIndepHbufSet1 (CodeAt.sub hc.hs 74 17 (by decide)) s4 hs4pc (by trivial)
  set s5 := hsHbufSet1Sym.res.st.toState s4 (hsHbufSet1Sym.res.pc.eval s4 + ((base + 0x128#64) - 0x1000#64))
  have hs5pc : s5.pc = base + 0x16c#64 := by
    rw [SymState.toState_pc]; dsimp only [hsHbufSet1Sym.res, E.eval]
    exact bv_reloc_off base 0x128#64 0x1044#64 0x16c#64 (by decide)
  have hs5pr4 : RegsPreserved [.x5, .x9, .x10, .x18] s4 s5 := regsPreserved_of_sym hsPresHbufSet1 s4 _
  have hs5m4 : MemEqOutside [(0x1008, 0x1040)] s4 s5 := by
    apply SymState.memEqOutside; intro kv hkv a ha; dsimp only [hsHbufSet1Sym.res] at hkv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (
      intro heq; have := congrArg BitVec.toNat heq; dsimp only [Addr.eval] at this; simp at this
      have h0 := ha (0x1008, 0x1040) (List.mem_cons_self ..); omega)
  have hs5_2 : s5.getReg .x2 = sp192 := (hs5pr4 .x2 (by simp)).trans hs4_2
  have hs5_27 : s5.getReg .x27 = DATA_BASE + BitVec.ofNat 64 (128 * ly) := (hs5pr4 .x27 (by simp)).trans hs4_27
  have hro5 : RodataAt s5 := hro4.of_memEqOutside hs5m4 (fun r hr => by simp at hr; subst hr; omega)
  have hmeta5 := hro5.htMeta ly hly
  have hs5_tail : HWotsHbufTail s5 tree curL curR := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [SymState.toState_getMem]; dsimp only [hsHbufSet1Sym.res, memEval, Addr.eval]
      simp only [ADDR_HBUF, BitVec.reduceEq, ↓reduceIte]; exact hs4_21
    · rw [SymState.toState_getMem]; dsimp only [hsHbufSet1Sym.res, memEval, Addr.eval]
      simp only [ADDR_HBUF, BitVec.reduceEq, ↓reduceIte]; exact hs4_cur.1
    · rw [SymState.toState_getMem]; dsimp only [hsHbufSet1Sym.res, memEval, Addr.eval]
      simp only [ADDR_HBUF, BitVec.reduceEq, ↓reduceIte]; exact hs4_cur.2.1
    · rw [SymState.toState_getMem]; dsimp only [hsHbufSet1Sym.res, memEval, Addr.eval]
      simp only [ADDR_HBUF, BitVec.reduceEq, ↓reduceIte]; exact hs4_cur.2.2.2.1
    · rw [SymState.toState_getMem]; dsimp only [hsHbufSet1Sym.res, memEval, Addr.eval]
      simp only [ADDR_HBUF, BitVec.reduceEq, ↓reduceIte]; exact hs4_cur.2.2.2.2.1
    · rw [SymState.toState_getMem]; dsimp only [hsHbufSet1Sym.res, memEval, Addr.eval]
      simp only [ADDR_HBUF, BitVec.reduceEq, ↓reduceIte]; rfl
    · rw [SymState.toState_getMem]; dsimp only [hsHbufSet1Sym.res, memEval, Addr.eval]
      simp only [ADDR_HBUF, BitVec.reduceEq, ↓reduceIte]; rfl
  have hstH2 := symRun_reloc hsHbufSet2Sym hsIndepHbufSet2 (CodeAt.sub hc.hs 91 3 (by decide)) s5 hs5pc
    (by dsimp only [Result.obligs, Oblig.all, hsHbufSet2Sym.res, Oblig.holds, Addr.eval, E.eval]
        rw [hs5_2, hs5_27]
        exact ⟨bgsAccessValid8 (by rw [hspOff 152 (by omega)]; omega) (by rw [hspOff 152 (by omega)]; omega),
               bgsAccessValid8 (by rw [hmetaOff 64 (by omega)]; omega) (by rw [hmetaOff 64 (by omega)]; omega),
               bgsAccessValid8 (by rw [hmetaOff 56 (by omega)]; omega) (by rw [hmetaOff 56 (by omega)]; omega)⟩)
  set s6 := hsHbufSet2Sym.res.st.toState s5 (hsHbufSet2Sym.res.pc.eval s5 + ((base + 0x16c#64) - 0x1000#64))
  have hs6pc : s6.pc = base + 0x178#64 := by
    rw [SymState.toState_pc]; dsimp only [hsHbufSet2Sym.res, E.eval]
    exact bv_reloc_off base 0x16c#64 0x100c#64 0x178#64 (by decide)
  have hs6pr5 : RegsPreserved [.x5, .x19] s5 s6 := regsPreserved_of_sym hsPresHbufSet2 s5 _
  have hs6m5 : MemEqOutside [(sp192.toNat + 152, sp192.toNat + 160)] s5 s6 := by
    apply SymState.memEqOutside; intro kv hkv a ha; dsimp only [hsHbufSet2Sym.res] at hkv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hkv; subst hkv
    dsimp only [Addr.eval, E.eval]; rw [hs5_2]; intro heq; subst heq
    rcases ha _ (List.mem_cons_self ..) with h | h <;> (dsimp only at h; rw [hspOff 152 (by omega)] at h; omega)
  have hs6_2 : s6.getReg .x2 = sp192 := (hs6pr5 .x2 (by simp)).trans hs5_2
  have hs6_27 : s6.getReg .x27 = DATA_BASE + BitVec.ofNat 64 (128 * ly) := (hs6pr5 .x27 (by simp)).trans hs5_27
  have hro6 : RodataAt s6 := hro5.of_memEqOutside hs6m5 (fun r hr => by simp at hr; subst hr; omega)
  have hmeta6 := hro6.htMeta ly hly
  have hs6_m152 : s6.getMem (sp192 + 152#64) = BitVec.ofNat 64 (K_HIT_144 * htCarryT ly) := by
    rw [SymState.toState_getMem]; dsimp only [hsHbufSet2Sym.res]
    rw [sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval]; rw [hs5_2])]
    dsimp only [E.eval, Addr.eval]; rw [hs5_27]; exact hmeta5.2.2.2.2.2.2.2.2.1
  have hstH3 := symRun_reloc hsHbufSet3Sym hsIndepHbufSet3 (CodeAt.sub hc.hs 94 2 (by decide)) s6 hs6pc
    (by dsimp only [Result.obligs, Oblig.all, hsHbufSet3Sym.res, Oblig.holds, Addr.eval, E.eval]
        rw [hs6_2, hs6_27]
        exact ⟨bgsAccessValid8 (by rw [hspOff 160 (by omega)]; omega) (by rw [hspOff 160 (by omega)]; omega),
               bgsAccessValid8 (by rw [hmetaOff 48 (by omega)]; omega) (by rw [hmetaOff 48 (by omega)]; omega)⟩)
  set t := hsHbufSet3Sym.res.st.toState s6 (hsHbufSet3Sym.res.pc.eval s6 + ((base + 0x178#64) - 0x1000#64))
  have htpc : t.pc = base + 0x180#64 := by
    rw [SymState.toState_pc]; dsimp only [hsHbufSet3Sym.res, E.eval]
    exact bv_reloc_off base 0x178#64 0x1008#64 0x180#64 (by decide)
  have htpr6 : RegsPreserved [.x5] s6 t := regsPreserved_of_sym hsPresHbufSet3 s6 _
  have htm6 : MemEqOutside [(sp192.toNat + 160, sp192.toNat + 168)] s6 t := by
    apply SymState.memEqOutside; intro kv hkv a ha; dsimp only [hsHbufSet3Sym.res] at hkv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hkv; subst hkv
    dsimp only [Addr.eval, E.eval]; rw [hs6_2]; intro heq; subst heq
    rcases ha _ (List.mem_cons_self ..) with h | h <;> (dsimp only at h; rw [hspOff 160 (by omega)] at h; omega)
  have htm4 : MemEqOutside [(0x1008, 0x1040), (sp192.toNat + 152, sp192.toNat + 168)] s4 t :=
    (hs5m4.sgWeaken (fun r hr => by simp at hr; subst hr; exact ⟨(0x1008, 0x1040), by simp, le_rfl, le_rfl⟩)).trans
    ((hs6m5.sgWeaken (fun r hr => by simp at hr; subst hr; exact ⟨(sp192.toNat + 152, sp192.toNat + 168), by simp, le_rfl, by omega⟩)).trans
      (htm6.sgWeaken (fun r hr => by simp at hr; subst hr; exact ⟨(sp192.toNat + 152, sp192.toNat + 168), by simp, by omega, le_rfl⟩)))
  have htm_s : MemEqOutside (hsAuth0PostRange ly sp192) s t :=
    (hs3m_s.sgWeaken (fun r hr => by simp at hr; subst hr; exact ⟨(0x1360, 0x1378), by simp [hsAuth0PostRange], le_rfl, le_rfl⟩)).trans
    ((hs4m3.sgWeaken (fun r hr => by simp at hr; subst hr; exact ⟨(0x10a0 + 16 * ly, 0x10b0 + 16 * ly), by simp [hsAuth0PostRange], le_rfl, le_rfl⟩)).trans
      (htm4.sgWeaken (fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · exact ⟨(0x1008, 0x1040), by simp [hsAuth0PostRange], le_rfl, le_rfl⟩
        · exact ⟨(sp192.toNat + 152, sp192.toNat + 168), by simp [hsAuth0PostRange], le_rfl, le_rfl⟩)))
  have htail_t : ∀ off : Nat, 8 ≤ off → off ≤ 56 → t.getMem (ADDR_HBUF + BitVec.ofNat 64 off) = s5.getMem (ADDR_HBUF + BitVec.ofNat 64 off) :=
    fun off h1 h2 =>
      (htm6 _ (fun r hr => by simp at hr; subst hr; left; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_HBUF]; omega)).trans
      (hs6m5 _ (fun r hr => by simp at hr; subst hr; left; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_HBUF]; omega))
  refine ⟨_, _, t, ((((((hstSt1.trans hstSt2).trans hjal).trans hstDm).trans (hstPost1.trans hstPost2)).trans hstH1).trans hstH2).trans hstH3,
    by dsimp only [hsAuthSt1Sym.res, hsAuthSt2Sym.res, hsPostDm1Sym.res, hsPostDm2Sym.res, hsHbufSet1Sym.res, hsHbufSet2Sym.res, hsHbufSet3Sym.res]; omega,
    by dsimp only [hsAuthSt1Sym.res, hsAuthSt2Sym.res, hsPostDm1Sym.res, hsPostDm2Sym.res, hsHbufSet1Sym.res, hsHbufSet2Sym.res, hsHbufSet3Sym.res]; omega,
    htpc, ?_, ?_, ?_, ?_, ?_, htm_s, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [htpr6 .x8 (by simp), hs6pr5 .x8 (by simp), hs5pr4 .x8 (by simp), hs4pr_a .x8 (by simp)]; exact hs4a_8
  · rw [htpr6 .x9 (by simp), hs6pr5 .x9 (by simp), SymState.toState_getReg]
    dsimp only [hsHbufSet1Sym.res, RegFile.get, E.eval, BinOp.eval]
    rw [show (8#64 : Word).toNat % 64 = 8 from rfl, sg_sh_12,
      show (48#64 : Word).toNat % 64 = 48 from rfl, show (49#64 : Word).toNat % 64 = 49 from rfl,
      hs4_20, hs4_22, hs4_cur.2.2.1, hs4_cur.2.2.2.2.2, BitVec.or_comm (BitVec.ofNat 64 ly <<< 8) (4#64 : Word)]
    exact hWotsBaseHdr_build ly lf curL curR hly hlf
  · rw [htpr6 .x18 (by simp), hs6pr5 .x18 (by simp), SymState.toState_getReg]; rfl
  · rw [htpr6 .x19 (by simp), SymState.toState_getReg]
    dsimp only [hsHbufSet2Sym.res, RegFile.get, E.eval, Addr.eval]; rw [hs5_27]; exact hmeta5.2.2.2.2.2.2.2.1
  · intro r hr
    have h6 : r ∉ [.x5] := by revert hr; cases r <;> decide
    have h5 : r ∉ [.x5, .x19] := by revert hr; cases r <;> decide
    have h4 : r ∉ [.x5, .x9, .x10, .x18] := by revert hr; cases r <;> decide
    have h3 : r ∉ [.x5, .x6, .x7, .x8, .x28, .x29, .x30, .x31] := by revert hr; cases r <;> decide
    have hcc : r ∉ callerClob := by revert hr; cases r <;> decide
    rw [htpr6 r h6, hs6pr5 r h5, hs5pr4 r h4, hs4pr3 r h3, hs3pr_s r hcc]
  · have ha3 : NodeAt s3 ADDR_AUTH0 auth0 :=
      ⟨(hs3m2 _).trans (by dsimp only [s2]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg]; exact hs1_auth0.1),
       (hs3m2 _).trans (by dsimp only [s2]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg]; exact hs1_auth0.2.1),
       (hs3m2 _).trans (by dsimp only [s2]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg]; exact hs1_auth0.2.2)⟩
    have ha4 : NodeAt s4 ADDR_AUTH0 auth0 := ha3.of_memEqOutside hs4m3
      (fun r hr => by simp at hr; subst hr; right; simp [ADDR_AUTH0]; omega)
      (fun r hr => by simp at hr; subst hr; right; simp [ADDR_AUTH0]; omega)
      (fun r hr => by simp at hr; subst hr; right; simp [ADDR_AUTH0]; omega)
    exact ha4.of_memEqOutside htm4
      (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl; right; decide; left; simp [ADDR_AUTH0]; omega)
      (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl; right; decide; left; simp [ADDR_AUTH0]; omega)
      (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl; right; decide; left; simp [ADDR_AUTH0]; omega)
  · exact (htm4 _ (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> (rw [hcr0_n]; omega))).trans hs4_cr.1
  · exact (htm4 _ (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> (rw [hcr8_n]; omega))).trans hs4_cr.2
  · exact ⟨(htail_t 8 (by omega) (by omega)).trans hs5_tail.1,
           (htail_t 16 (by omega) (by omega)).trans hs5_tail.2.1,
           (htail_t 24 (by omega) (by omega)).trans hs5_tail.2.2.1,
           (htail_t 32 (by omega) (by omega)).trans hs5_tail.2.2.2.1,
           (htail_t 40 (by omega) (by omega)).trans hs5_tail.2.2.2.2.1,
           (htail_t 48 (by omega) (by omega)).trans hs5_tail.2.2.2.2.2.1,
           (htail_t 56 (by omega) (by omega)).trans hs5_tail.2.2.2.2.2.2⟩
  · exact (htm6 _ (fun r hr => by simp at hr; subst hr; left; rw [hspOff 152 (by omega)]; omega)).trans hs6_m152
  · rw [SymState.toState_getMem]; dsimp only [hsHbufSet3Sym.res]
    rw [sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval]; rw [hs6_2])]
    dsimp only [E.eval, Addr.eval]; rw [hs6_27]; exact hmeta6.2.2.2.2.2.2.1

/-! ### Part 2: `hs_auth0_prep_spec` (`21..99`, `SimRun`) -/

def hsAuth0PrepRange (ly : Nat) (sp192 : Word) : List (Nat × Nat) :=
  [(0x1000, 0x1060), (0x10a0 + 16 * ly, 0x10b0 + 16 * ly), (0x1360, 0x1378),
   (0x1600, 0x1780), (sp192.toNat - 128, sp192.toNat), (sp192.toNat + 152, sp192.toNat + 168)]

def hsAuth0Clob : List Reg :=
  .x8 :: .x9 :: .x18 :: .x19 :: .x21 :: .x22 :: .x23 :: .x24 :: .x25 :: .x26 :: .x27 :: callerClob

private theorem hs_metaAddr (ly : Nat) (hly : ly < 4) :
    (BitVec.ofNat 64 ly <<< 7) + 0xfffbf0#64 = DATA_BASE + BitVec.ofNat 64 (128 * ly) := by
  rcases (show ly = 0 ∨ ly = 1 ∨ ly = 2 ∨ ly = 3 by omega) with rfl | rfl | rfl | rfl <;> decide

private theorem hs_meta16 (ly : Nat) (hly : ly < 4) :
    (BitVec.ofNat 64 ly <<< 7) + 0xfffc00#64 = DATA_BASE + BitVec.ofNat 64 (128 * ly) + 16#64 := by
  rcases (show ly = 0 ∨ ly = 1 ∨ ly = 2 ∨ ly = 3 by omega) with rfl | rfl | rfl | rfl <;> decide

private theorem hs_metaN (ly : Nat) (hly : ly < 4) (off : Nat) (ho : off ≤ 120) :
    (DATA_BASE + BitVec.ofNat 64 (128 * ly) + BitVec.ofNat 64 off).toNat = RODATA_LO + 128 * ly + off := by
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, DATA_BASE, RODATA_LO]; omega

private theorem hs_posLf (ly : Nat) (hly : ly < 4) :
    0x1000#64 + (BitVec.ofNat 64 ly <<< 3) + 232#64 = ADDR_POS + BitVec.ofNat 64 (8 + 8 * ly) := by
  rcases (show ly = 0 ∨ ly = 1 ∨ ly = 2 ∨ ly = 3 by omega) with rfl | rfl | rfl | rfl <;> decide

private theorem hs_posLfN (ly : Nat) (hly : ly < 4) :
    (ADDR_POS + BitVec.ofNat 64 (8 + 8 * ly)).toNat = 0x10e8 + 8 * ly := by
  rcases (show ly = 0 ∨ ly = 1 ∨ ly = 2 ∨ ly = 3 by omega) with rfl | rfl | rfl | rfl <;> decide

private theorem hs_W_dec (ly : Nat) (hly : ly < 4) :
    BitVec.ofNat 64 (htW ly) + 0xffffffffffffffff#64 = BitVec.ofNat 64 (htW ly - 1) := by
  rcases (show ly = 0 ∨ ly = 1 ∨ ly = 2 ∨ ly = 3 by omega) with rfl | rfl | rfl | rfl <;> decide

private theorem hs_prep0A_spec {image : Image} (hc : HtSignCode image)
    (gd : GoodDigest) (carry : Word) (ly : Nat) (hly : ly < 4)
    (s : MachineState) (hpc : s.pc = SG_PC_ht_sign + 0x54#64)
    (hro : RodataAt s) (hgd : DecodedHMsgAt s gd carry)
    (h20 : s.getReg .x20 = BitVec.ofNat 64 ly) :
    ∃ s1a, Steps image s 10 10 s1a ∧
      s1a.pc = SG_PC_ht_sign + 0x7c#64 ∧
      s1a.getReg .x5 = 0x1000#64 ∧
      s1a.getReg .x21 = BitVec.ofNat 64 (htTree ly gd.posNat) ∧
      s1a.getReg .x27 = DATA_BASE + BitVec.ofNat 64 (128 * ly) ∧
      RegsPreserved [.x5, .x6, .x7, .x21, .x27, .x28] s s1a ∧
      (∀ a, s1a.getMem a = s.getMem a) := by
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  have hroLo : RODATA_LO = 0xfffbf0 := rfl
  set base := SG_PC_ht_sign
  set tree := htTree ly gd.posNat
  have hposLt : gd.posNat < 2 ^ 38 := gd_posNat_lt gd
  have hstA := symRun_reloc hsPrep0ASym hsIndepPrep0A (CodeAt.sub hc.hs 21 10 (by decide)) s hpc
    (by dsimp only [Result.obligs, Oblig.all, hsPrep0ASym.res, Oblig.holds, Addr.eval, E.eval, BinOp.eval]
        rw [show (7#64 : Word).toNat % 64 = 7 from rfl, h20, hs_metaAddr ly hly, hs_meta16 ly hly]
        refine ⟨bgsAccessValid8 (by rw [hs_metaN ly hly 16 (by omega)]; omega) (by rw [hs_metaN ly hly 16 (by omega)]; omega),
                bgsAccessValid8 (by have := hs_metaN ly hly 0 (by omega); simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero, Nat.add_zero] at this; omega)
                                (by have := hs_metaN ly hly 0 (by omega); simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero, Nat.add_zero] at this; omega)⟩)
  set s1a := hsPrep0ASym.res.st.toState s (hsPrep0ASym.res.pc.eval s + ((base + 0x54#64) - 0x1000#64))
  have hsh_lt : htHeight ly + htBitOffset ly < 64 := by
    rcases (show ly = 0 ∨ ly = 1 ∨ ly = 2 ∨ ly = 3 by omega) with rfl | rfl | rfl | rfl <;> decide
  have htree_eq : BitVec.ofNat 64 gd.posNat >>> ((BitVec.ofNat 64 (htHeight ly) + BitVec.ofNat 64 (htBitOffset ly)).toNat % 64) =
      BitVec.ofNat 64 tree := by
    apply BitVec.eq_of_toNat_eq
    unfold tree htTree
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_add,
      bv_ofNat_toNat_of_lt (by omega : gd.posNat < 2 ^ 64),
      bv_ofNat_toNat_of_lt (by omega : htHeight ly < 2 ^ 64),
      bv_ofNat_toNat_of_lt (by omega : htBitOffset ly < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : htHeight ly + htBitOffset ly < 2 ^ 64),
      Nat.mod_eq_of_lt hsh_lt, Nat.shiftRight_eq_div_pow,
      bv_ofNat_toNat_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)), Nat.add_comm]
  refine ⟨s1a, Steps.of_eq hstA (by dsimp only [hsPrep0ASym.res]) (by dsimp only [hsPrep0ASym.res]), ?_, ?_, ?_, ?_,
    regsPreserved_of_sym hsPresPrep0A s _, SymState.memEq_of_nil hsMemPrep0A s _⟩
  · rw [SymState.toState_pc]; dsimp only [hsPrep0ASym.res, E.eval]
    exact bv_reloc_off base 0x54#64 0x1028#64 0x7c#64 (by decide)
  · rw [SymState.toState_getReg]; rfl
  · have hmeta := hro.htMeta ly hly
    rw [SymState.toState_getReg]; dsimp only [hsPrep0ASym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval]
    rw [show (7#64 : Word).toNat % 64 = 7 from rfl, h20, hs_metaAddr ly hly, hs_meta16 ly hly,
      show (0x10e0#64 : Word) = ADDR_POS from rfl, hgd.1, hmeta.1, hmeta.2.2.1]; exact htree_eq
  · rw [SymState.toState_getReg]; dsimp only [hsPrep0ASym.res, RegFile.get, E.eval, BinOp.eval]
    rw [show (7#64 : Word).toNat % 64 = 7 from rfl, h20]; exact hs_metaAddr ly hly

private theorem hs_prep0_spec {image : Image} (hc : HtSignCode image)
    (gd : GoodDigest) (carry : Word) (ly : Nat) (hly : ly < 4)
    (s : MachineState) (hpc : s.pc = SG_PC_ht_sign + 0x54#64)
    (hro : RodataAt s) (hgd : DecodedHMsgAt s gd carry)
    (h20 : s.getReg .x20 = BitVec.ofNat 64 ly) :
    ∃ s1, Steps image s 20 20 s1 ∧
      s1.pc = (if ly = 3 then SG_PC_ht_sign + 0xa4#64 else SG_PC_ht_sign + 0xc4#64) ∧
      s1.getReg .x21 = BitVec.ofNat 64 (htTree ly gd.posNat) ∧
      s1.getReg .x22 = BitVec.ofNat 64 (gd.htLeafAt ly) ∧
      s1.getReg .x23 = BitVec.ofNat 64 (gd.htLeafAt ly ^^^ 1) ∧
      s1.getReg .x24 = BitVec.ofNat 64 (htN ly) ∧
      s1.getReg .x25 = BitVec.ofNat 64 (htL ly) ∧
      s1.getReg .x26 = BitVec.ofNat 64 (htW ly - 1) ∧
      s1.getReg .x27 = DATA_BASE + BitVec.ofNat 64 (128 * ly) ∧
      RegsPreserved [.x5, .x6, .x7, .x21, .x22, .x23, .x24, .x25, .x26, .x27, .x28] s s1 ∧
      (∀ a, s1.getMem a = s.getMem a) := by
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  have hroLo : RODATA_LO = 0xfffbf0 := rfl
  set base := SG_PC_ht_sign
  set lf := gd.htLeafAt ly
  have hlfLt : lf < htN ly := gd_htLeafAt_lt gd hly
  have hN_le : htN ly ≤ 992 := by rcases (show ly = 0 ∨ ly = 1 ∨ ly = 2 ∨ ly = 3 by omega) with rfl | rfl | rfl | rfl <;> decide
  obtain ⟨s1a, hstA, hs1apc, hs1a_5, hs1a_21, hs1a_27, hs1apr, hs1am⟩ :=
    hs_prep0A_spec hc gd carry ly hly s hpc hro hgd h20
  have hs1a_20 : s1a.getReg .x20 = BitVec.ofNat 64 ly := (hs1apr .x20 (by simp)).trans h20
  have hstB := symRun_reloc hsPrep0BSym hsIndepPrep0B (CodeAt.sub hc.hs 31 10 (by decide)) s1a hs1apc
    (by dsimp only [Result.obligs, Oblig.all, hsPrep0BSym.res, Oblig.holds, Addr.eval, E.eval, BinOp.eval]
        rw [sg_sh_3, hs1a_5, hs1a_20, hs1a_27, hs_posLf ly hly]
        refine ⟨bgsAccessValid8 (by rw [hs_metaN ly hly 32 (by omega)]; omega) (by rw [hs_metaN ly hly 32 (by omega)]; omega),
                bgsAccessValid8 (by rw [hs_metaN ly hly 24 (by omega)]; omega) (by rw [hs_metaN ly hly 24 (by omega)]; omega),
                bgsAccessValid8 (by rw [hs_metaN ly hly 8 (by omega)]; omega) (by rw [hs_metaN ly hly 8 (by omega)]; omega),
                bgsAccessValid8 (by rw [hs_posLfN ly hly]; omega) (by rw [hs_posLfN ly hly]; omega)⟩)
  set s1 := hsPrep0BSym.res.st.toState s1a (hsPrep0BSym.res.pc.eval s1a + ((base + 0x7c#64) - 0x1000#64))
  have hs1prB : RegsPreserved [.x5, .x7, .x22, .x23, .x24, .x25, .x26] s1a s1 := regsPreserved_of_sym hsPresPrep0B s1a _
  have hs1mB : ∀ a, s1.getMem a = s1a.getMem a := SymState.memEq_of_nil hsMemPrep0B s1a _
  refine ⟨s1, Steps.of_eq (hstA.trans hstB) (by dsimp only [hsPrep0BSym.res]) (by dsimp only [hsPrep0BSym.res]), ?_,
    (hs1prB .x21 (by simp)).trans hs1a_21, ?_, ?_, ?_, ?_, ?_,
    (hs1prB .x27 (by simp)).trans hs1a_27,
    (hs1apr.sgWeaken (by decide)).sgComp (hs1prB.sgWeaken (by decide)),
    fun a => (hs1mB a).trans (hs1am a)⟩
  · by_cases hly3 : ly = 3
    · rw [if_pos hly3, SymState.toState_pc]; dsimp only [hsPrep0BSym.res]
      rw [sgEval_ite_false (by dsimp only [CmpOp.eval, E.eval]; rw [hs1a_20, hly3]; decide)]
      dsimp only [E.eval]; exact bv_reloc_off base 0x7c#64 0x1028#64 0xa4#64 (by decide)
    · rw [if_neg hly3, SymState.toState_pc]; dsimp only [hsPrep0BSym.res]
      have hne3 : BitVec.ofNat 64 ly ≠ 3#64 := by
        intro h; have := congrArg BitVec.toNat h
        rw [bv_ofNat_toNat_of_lt (by omega), show (3#64 : Word).toNat = 3 from rfl] at this; exact hly3 this
      rw [sgEval_ite_true (by dsimp only [CmpOp.eval, E.eval]; rw [hs1a_20]; simp [hne3])]
      dsimp only [E.eval]; exact bv_reloc_off base 0x7c#64 0x1048#64 0xc4#64 (by decide)
  · rw [SymState.toState_getReg]; dsimp only [hsPrep0BSym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval]
    rw [sg_sh_3, hs1a_5, hs1a_20, hs_posLf ly hly, hs1am]; exact hgd.2.1 ly hly
  · rw [SymState.toState_getReg]; dsimp only [hsPrep0BSym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval]
    rw [sg_sh_3, hs1a_5, hs1a_20, hs_posLf ly hly, hs1am, hgd.2.1 ly hly]; exact bv_xor_one lf (by omega)
  · have hmeta := hro.htMeta ly hly
    rw [SymState.toState_getReg]; dsimp only [hsPrep0BSym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval]
    rw [hs1a_27, hs1am]; exact hmeta.2.1
  · have hmeta := hro.htMeta ly hly
    rw [SymState.toState_getReg]; dsimp only [hsPrep0BSym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval]
    rw [hs1a_27, hs1am]; exact hmeta.2.2.2.1
  · have hmeta := hro.htMeta ly hly
    rw [SymState.toState_getReg]; dsimp only [hsPrep0BSym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval]
    rw [hs1a_27, hs1am, hmeta.2.2.2.2.1]; exact hs_W_dec ly hly

private theorem hs_auth0_l3_step {image : Image} (hc : HtSignCode image)
    (l3Heap : L3Heap) (lf : Nat) (hlf : lf < 512)
    (s1 : MachineState) (hpc : s1.pc = SG_PC_ht_sign + 0xa4#64)
    (hl3 : L3HeapInMem s1 l3Heap) (h23 : s1.getReg .x23 = BitVec.ofNat 64 (lf ^^^ 1)) :
    ∃ s3, Steps image s1 8 8 s3 ∧
      s3.pc = SG_PC_ht_sign + 0xe0#64 ∧
      s3.getReg .x10 = nodeLo0 (l3Heap.auth0 lf) ∧
      s3.getReg .x11 = nodeLo1 (l3Heap.auth0 lf) ∧
      s3.getReg .x12 = BitVec.ofNat 64 (nodeHiBit (l3Heap.auth0 lf)) ∧
      RegsPreserved [.x5, .x6, .x10, .x11, .x12] s1 s3 ∧
      (∀ a, s3.getMem a = s1.getMem a) := by
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  set base := SG_PC_ht_sign
  set sib := lf ^^^ 1
  have hsib512 : sib < 512 := Nat.xor_lt_two_pow hlf (by decide : 1 < 2 ^ 9)
  have hl3Addr : ∀ off : Nat, off ≤ 16 →
      ((BitVec.ofNat 64 sib + 512#64) <<< 5) + BitVec.ofNat 64 (0x50000 + off) =
        ADDR_L3_HEAP + BitVec.ofNat 64 (32 * (2 ^ (9 - 0) + sib)) + BitVec.ofNat 64 off := by
    intro off ho; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, ADDR_L3_HEAP, Nat.shiftLeft_eq]; omega
  have hl3Addr0 : ((BitVec.ofNat 64 sib + 512#64) <<< 5) + 0x50000#64 = ADDR_L3_HEAP + BitVec.ofNat 64 (32 * (2 ^ (9 - 0) + sib)) := by
    have h := hl3Addr 0 (by omega); rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h; exact h
  have hl3N : ∀ off : Nat, off ≤ 16 → (ADDR_L3_HEAP + BitVec.ofNat 64 (32 * (2 ^ (9 - 0) + sib)) + BitVec.ofNat 64 off).toNat = 0x50000 + 32 * (512 + sib) + off :=
    fun off ho => by simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_L3_HEAP]; omega
  have hstL3 := symRun_reloc hsAuthL3Sym hsIndepAuthL3 (CodeAt.sub hc.hs 41 7 (by decide)) s1 hpc
    (by dsimp only [Result.obligs, Oblig.all, hsAuthL3Sym.res, Oblig.holds, Addr.eval, E.eval, BinOp.eval]
        rw [sg_sh_5, h23, hl3Addr 16 (by omega), hl3Addr 8 (by omega), hl3Addr0]
        refine ⟨bgsAccessValid8 (by rw [hl3N 16 (by omega)]; omega) (by rw [hl3N 16 (by omega)]; omega),
                bgsAccessValid8 (by rw [hl3N 8 (by omega)]; omega) (by rw [hl3N 8 (by omega)]; omega),
                bgsAccessValid8 (by have := hl3N 0 (by omega); rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, Nat.add_zero] at this; omega)
                                (by have := hl3N 0 (by omega); rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, Nat.add_zero] at this; omega)⟩)
  set s2 := hsAuthL3Sym.res.st.toState s1 (hsAuthL3Sym.res.pc.eval s1 + ((base + 0xa4#64) - 0x1000#64))
  have hs2pc : s2.pc = base + 0xc0#64 := by
    rw [SymState.toState_pc]; dsimp only [hsAuthL3Sym.res, E.eval]
    exact bv_reloc_off base 0xa4#64 0x101c#64 0xc0#64 (by decide)
  have hj := Steps.of_j (by rw [CodeAt.fetch_at hc.hs 48 0x0200006f#32 rfl s2 (by rw [hs2pc])]; rfl)
  set s3 := s2.setPC (s2.pc + signExtend21 0x20#21)
  have hl3Nd : NodeAt s1 (ADDR_L3_HEAP + BitVec.ofNat 64 (32 * (2 ^ (9 - 0) + sib))) (l3Heap.auth0 lf) :=
    (hl3.2 0 (by decide)).2 sib hsib512
  refine ⟨s3, hstL3.trans hj, by dsimp only [s3, MachineState.setPC]; rw [hs2pc]; decide, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [s3]; rw [MachineState.getReg_setPC, SymState.toState_getReg]
    dsimp only [hsAuthL3Sym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval]
    rw [sg_sh_5, h23, hl3Addr0]; exact hl3Nd.1
  · dsimp only [s3]; rw [MachineState.getReg_setPC, SymState.toState_getReg]
    dsimp only [hsAuthL3Sym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval]
    rw [sg_sh_5, h23, hl3Addr 8 (by omega)]; exact hl3Nd.2.1
  · dsimp only [s3]; rw [MachineState.getReg_setPC, SymState.toState_getReg]
    dsimp only [hsAuthL3Sym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval]
    rw [sg_sh_5, h23, hl3Addr 16 (by omega)]; exact hl3Nd.2.2
  · intro r hr; dsimp only [s3]; rw [MachineState.getReg_setPC]; exact regsPreserved_of_sym hsPresAuthL3 s1 _ r hr
  · intro a; dsimp only [s3]; rw [MachineState.getMem_setPC]; exact SymState.memEq_of_nil hsMemAuthL3 s1 _ a

private theorem hs_auth0_leaf_arg {image : Image} (hc : HtSignCode image)
    (s1 : MachineState) (hpc : s1.pc = SG_PC_ht_sign + 0xc4#64) :
    ∃ s3, Steps image s1 7 7 s3 ∧
      s3.pc = SG_PC_hout_nodem + 0x12c#64 ∧
      s3.getReg .x1 = SG_PC_ht_sign + 0xe0#64 ∧
      s3.getReg .x10 = s1.getReg .x20 ∧ s3.getReg .x11 = s1.getReg .x21 ∧
      s3.getReg .x12 = s1.getReg .x23 ∧ s3.getReg .x13 = 0#64 ∧
      s3.getReg .x14 = s1.getReg .x25 ∧ s3.getReg .x15 = s1.getReg .x26 ∧
      RegsPreserved [.x1, .x10, .x11, .x12, .x13, .x14, .x15] s1 s3 ∧
      (∀ a, s3.getMem a = s1.getMem a) := by
  set base := SG_PC_ht_sign
  have hstArg := symRun_reloc hsAuthLeafSym hsIndepAuthLeaf (CodeAt.sub hc.hs 49 6 (by decide)) s1 hpc (by trivial)
  set s2 := hsAuthLeafSym.res.st.toState s1 (hsAuthLeafSym.res.pc.eval s1 + ((base + 0xc4#64) - 0x1000#64))
  have hs2pc : s2.pc = base + 0xdc#64 := by
    rw [SymState.toState_pc]; dsimp only [hsAuthLeafSym.res, E.eval]
    exact bv_reloc_off base 0xc4#64 0x1018#64 0xdc#64 (by decide)
  have hjal := sg_jal hc.hs 55 0x901fe0ef#32 0x1fe900#21 rfl rfl s2 hs2pc
  set s3 := (s2.setReg .x1 (s2.pc + 4#64)).setPC (s2.pc + signExtend21 0x1fe900#21)
  have hs2pr := regsPreserved_of_sym hsPresAuthLeaf s1 (hsAuthLeafSym.res.pc.eval s1 + ((base + 0xc4#64) - 0x1000#64))
  refine ⟨s3, hstArg.trans hjal,
    by dsimp only [s3, MachineState.setPC]; rw [hs2pc]; decide,
    by dsimp only [s3]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hs2pc]; decide,
    by dsimp only [s3]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), SymState.toState_getReg]; rfl,
    by dsimp only [s3]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), SymState.toState_getReg]; rfl,
    by dsimp only [s3]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), SymState.toState_getReg]; rfl,
    by dsimp only [s3]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), SymState.toState_getReg]; rfl,
    by dsimp only [s3]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), SymState.toState_getReg]; rfl,
    by dsimp only [s3]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), SymState.toState_getReg]; rfl,
    fun r hr => by
      have hne1 : r ≠ .x1 := fun h => hr (h ▸ by simp)
      have h2 : r ∉ [.x10, .x11, .x12, .x13, .x14, .x15] := fun h => hr (by simp [h])
      dsimp only [s3]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hne1.symm, hs2pr r h2],
    fun a => by dsimp only [s3]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg]; exact SymState.memEq_of_nil hsMemAuthLeaf s1 _ a⟩

theorem hs_auth0_prep_spec {image : Image} (hc : HtSignCode image)
    (skSeed : BitVec 128) (l3Heap : L3Heap) (gd : GoodDigest) (carry : Word)
    (ly : Nat) (curL curR : Node) (sp192 : Word)
    (hly : ly < 4)
    (hL3Lt : ∀ j < 512, ((l3Heap.level 0).getD j 0).toNat < 2 ^ 128)
    (hsp8 : sp192.toNat % 8 = 0) (hspLo : 0x100000 + 128 ≤ sp192.toNat) (hspHi : sp192.toNat + 192 ≤ RODATA_LO)
    (s : MachineState)
    (hpc : s.pc = SG_PC_ht_sign + 0x54#64)
    (hro : RodataAt s)
    (hsk : SkSeedInMem s skSeed)
    (hl3 : L3HeapInMem s l3Heap)
    (hgd : DecodedHMsgAt s gd carry)
    (hsp : s.getReg .x2 = sp192)
    (h20 : s.getReg .x20 = BitVec.ofNat 64 ly)
    (hcurL : s.getMem (sp192 + 104#64) = nodeLo0 curL ∧ s.getMem (sp192 + 112#64) = nodeLo1 curL ∧
             s.getMem (sp192 + 120#64) = BitVec.ofNat 64 (nodeHiBit curL))
    (hcurR : s.getMem (sp192 + 128#64) = nodeLo0 curR ∧ s.getMem (sp192 + 136#64) = nodeLo1 curR ∧
             s.getMem (sp192 + 144#64) = BitVec.ofNat 64 (nodeHiBit curR)) :
    let tree := htTree ly gd.posNat
    let lf := gd.htLeafAt ly
    let sib := lf ^^^ 1
    SimRun image s
      (if ly = 3 then pure (l3Heap.auth0 lf)
       else do let (raw, _) ← htLeafM skSeed ly tree sib none; pure (merkleNodeOf raw))
      26500
      (fun t auth0 c =>
        let (a0Rem, targetT) := auth0Strip ly auth0
        t.pc = SG_PC_ht_sign + 0x180#64 ∧
        auth0.toNat < 2 ^ 128 ∧
        t.getReg .x8 = BitVec.ofNat 64 targetT ∧
        t.getReg .x9 = hWotsBaseHdr ly lf curL curR ∧
        t.getReg .x18 = 0#64 ∧
        t.getReg .x19 = BitVec.ofNat 64 (htMaxCtr ly) ∧
        t.getReg .x21 = BitVec.ofNat 64 tree ∧
        t.getReg .x22 = BitVec.ofNat 64 lf ∧
        t.getReg .x23 = BitVec.ofNat 64 sib ∧
        t.getReg .x24 = BitVec.ofNat 64 (htN ly) ∧
        t.getReg .x25 = BitVec.ofNat 64 (htL ly) ∧
        t.getReg .x26 = BitVec.ofNat 64 (htW ly - 1) ∧
        t.getReg .x27 = DATA_BASE + BitVec.ofNat 64 (128 * ly) ∧
        RegsPreserved hsAuth0Clob s t ∧
        MemEqOutside (hsAuth0PrepRange ly sp192) s t ∧
        NodeAt t ADDR_AUTH0 auth0 ∧
        t.getMem (ADDR_CARRY_REM + BitVec.ofNat 64 (16 + 16 * ly)) = BitVec.ofNat 64 (a0Rem % 2 ^ 64) ∧
        t.getMem (ADDR_CARRY_REM + BitVec.ofNat 64 (16 + 16 * ly) + 8#64) = BitVec.ofNat 64 (a0Rem / 2 ^ 64) ∧
        HWotsHbufTail t tree curL curR ∧
        t.getMem (sp192 + 152#64) = BitVec.ofNat 64 (K_HIT_144 * htCarryT ly) ∧
        t.getMem (sp192 + 160#64) = BitVec.ofNat 64 (htCarryT ly) ∧
        c.steps ≤ 26500 ∧
        c.cycles ≤ 186000) := by
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  have hroLo : RODATA_LO = 0xfffbf0 := rfl
  set base := SG_PC_ht_sign
  set tree := htTree ly gd.posNat
  set lf := gd.htLeafAt ly
  set sib := lf ^^^ 1
  have hlfLt : lf < htN ly := gd_htLeafAt_lt gd hly
  have hN_le : htN ly ≤ 992 := by rcases (show ly = 0 ∨ ly = 1 ∨ ly = 2 ∨ ly = 3 by omega) with rfl | rfl | rfl | rfl <;> decide
  have hlf1024 : lf < 1024 := by omega
  have hsibLt : sib < htN ly := gd_sib_lt gd hly
  obtain ⟨s1, hstP0, hs1pc, hs1_21, hs1_22, hs1_23, hs1_24, hs1_25, hs1_26, hs1_27, hs1pr, hs1m⟩ :=
    hs_prep0_spec hc gd carry ly hly s hpc hro hgd h20
  dsimp only
  by_cases hly3 : ly = 3
  · rw [if_pos hly3]
    rw [if_pos hly3] at hs1pc
    have hlf512 : lf < 512 := by rw [hly3] at hlfLt; exact lt_trans hlfLt (by decide)
    have hsib512 : sib < 512 := by rw [hly3] at hsibLt; exact lt_trans hsibLt (by decide)
    have hl3_s1 : L3HeapInMem s1 l3Heap :=
      ⟨hl3.1, fun d hd => ⟨(hl3.2 d hd).1, fun j hj =>
        let h := (hl3.2 d hd).2 j hj
        ⟨(hs1m _).trans h.1, (hs1m _).trans h.2.1, (hs1m _).trans h.2.2⟩⟩⟩
    obtain ⟨s3, hstL3, hs3pc, hs3_10, hs3_11, hs3_12, hs3pr1, hs3m1⟩ :=
      hs_auth0_l3_step hc l3Heap lf hlf512 s1 hs1pc hl3_s1 hs1_23
    have hs3m : ∀ a, s3.getMem a = s.getMem a := fun a => (hs3m1 a).trans (hs1m a)
    have hauthLt : (l3Heap.auth0 lf).toNat < 2 ^ 128 := hL3Lt sib hsib512
    obtain ⟨stP, cycP, t, hstPost, hstPLe, hcycPLe, htpc, ht8, ht9, ht18, ht19, htpr3, htm3,
      htAuth0, htCr0, htCr8, htTail, ht152, ht160⟩ :=
      hs_auth0_post_spec hc ly tree lf (l3Heap.auth0 lf) curL curR sp192 hly hlf1024 hauthLt
        hsp8 (by omega) hspHi s3 hs3pc
        (hro.of_memEqOutside (ranges := []) (fun a _ => hs3m a) (by simp))
        ((hs3pr1 .x2 (by simp)).trans ((hs1pr .x2 (by simp)).trans hsp))
        hs3_10 hs3_11 hs3_12
        ((hs3pr1 .x20 (by simp)).trans ((hs1pr .x20 (by simp)).trans h20))
        ((hs3pr1 .x21 (by simp)).trans hs1_21)
        ((hs3pr1 .x22 (by simp)).trans hs1_22)
        ((hs3pr1 .x27 (by simp)).trans hs1_27)
        ⟨(hs3m _).trans hcurL.1, (hs3m _).trans hcurL.2.1, (hs3m _).trans hcurL.2.2⟩
        ⟨(hs3m _).trans hcurR.1, (hs3m _).trans hcurR.2.1, (hs3m _).trans hcurR.2.2⟩
    refine (SimRun.of_steps_val (l3Heap.auth0 lf) ((hstP0.trans hstL3).trans hstPost)).conseq (by omega) ?_
    rintro t' _ _ ⟨ht'eq, rfl, rfl⟩ _
    rw [ht'eq]
    have htm_s : MemEqOutside (hsAuth0PrepRange ly sp192) s t := fun a ha => by
      rw [htm3 a (fun r hr => by
        simp only [hsAuth0PostRange, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl
        · have := ha (0x1000, 0x1060) (by simp [hsAuth0PrepRange]); omega
        · exact ha (0x10a0 + 16 * ly, 0x10b0 + 16 * ly) (by simp [hsAuth0PrepRange])
        · exact ha (0x1360, 0x1378) (by simp [hsAuth0PrepRange])
        · exact ha (sp192.toNat + 152, sp192.toNat + 168) (by simp [hsAuth0PrepRange])), hs3m a]
    refine ⟨htpc, hauthLt, ht8, ht9, ht18, ht19,
      (htpr3 .x21 (by decide)).trans ((hs3pr1 .x21 (by simp)).trans hs1_21),
      (htpr3 .x22 (by decide)).trans ((hs3pr1 .x22 (by simp)).trans hs1_22),
      (htpr3 .x23 (by decide)).trans ((hs3pr1 .x23 (by simp)).trans hs1_23),
      (htpr3 .x24 (by decide)).trans ((hs3pr1 .x24 (by simp)).trans hs1_24),
      (htpr3 .x25 (by decide)).trans ((hs3pr1 .x25 (by simp)).trans hs1_25),
      (htpr3 .x26 (by decide)).trans ((hs3pr1 .x26 (by simp)).trans hs1_26),
      (htpr3 .x27 (by decide)).trans ((hs3pr1 .x27 (by simp)).trans hs1_27),
      ?_, htm_s, htAuth0, htCr0, htCr8, htTail, ht152, ht160, by dsimp only; omega, by dsimp only; omega⟩
    intro r hr
    have h1 : r ∉ (.x8 :: .x9 :: .x18 :: .x19 :: callerClob) := by revert hr; cases r <;> decide
    have h2 : r ∉ [.x5, .x6, .x10, .x11, .x12] := by revert hr; cases r <;> decide
    have h3 : r ∉ [.x5, .x6, .x7, .x21, .x22, .x23, .x24, .x25, .x26, .x27, .x28] := by revert hr; cases r <;> decide
    rw [htpr3 r h1, hs3pr1 r h2, hs1pr r h3]
  · rw [if_neg hly3]
    rw [if_neg hly3] at hs1pc
    obtain ⟨s3, hstArg, hs3pc, hs3_ra, hs3_10, hs3_11, hs3_12, hs3_13, hs3_14, hs3_15, hs3pr1, hs3m1⟩ :=
      hs_auth0_leaf_arg hc s1 hs1pc
    have hs3m : ∀ a, s3.getMem a = s.getMem a := fun a => (hs3m1 a).trans (hs1m a)
    have hhl := htLeaf_spec hc.htl skSeed ly tree sib none hly (by omega) sp192 hsp8 (by omega) (by omega) s3 hs3pc
      ((hs3pr1 .x2 (by simp)).trans ((hs1pr .x2 (by simp)).trans hsp))
      (hs3_10.trans ((hs1pr .x20 (by simp)).trans h20))
      (hs3_11.trans hs1_21) (hs3_12.trans hs1_23) hs3_13
      (hs3_14.trans hs1_25) (hs3_15.trans hs1_26)
      ⟨(hs3m _).trans hsk.1, (hs3m _).trans hsk.2⟩ (fun _ h => by cases h)
    have hrunL := SimRun.steps_then (hstP0.trans hstArg) hhl
    have hW_le : htW ly - 1 ≤ 53 := by
      rcases (show ly = 0 ∨ ly = 1 ∨ ly = 2 ∨ ly = 3 by omega) with rfl | rfl | rfl | rfl <;> decide
    have hspOff : ∀ off : Nat, off ≤ 160 → (sp192 + BitVec.ofNat 64 off).toNat = sp192.toNat + off := fun off ho => by
      rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    have hbind := hrunL.bind
      (ideal₂ := fun p => pure (merkleNodeOf p.1))
      (m₂ := 700)
      (P₂ := fun _ p _ t auth0 c2 =>
        auth0 = merkleNodeOf p.1 ∧
        let (a0Rem, targetT) := auth0Strip ly auth0
        t.pc = base + 0x180#64 ∧
        auth0.toNat < 2 ^ 128 ∧
        t.getReg .x8 = BitVec.ofNat 64 targetT ∧
        t.getReg .x9 = hWotsBaseHdr ly lf curL curR ∧
        t.getReg .x18 = 0#64 ∧
        t.getReg .x19 = BitVec.ofNat 64 (htMaxCtr ly) ∧
        t.getReg .x21 = BitVec.ofNat 64 tree ∧
        t.getReg .x22 = BitVec.ofNat 64 lf ∧
        t.getReg .x23 = BitVec.ofNat 64 sib ∧
        t.getReg .x24 = BitVec.ofNat 64 (htN ly) ∧
        t.getReg .x25 = BitVec.ofNat 64 (htL ly) ∧
        t.getReg .x26 = BitVec.ofNat 64 (htW ly - 1) ∧
        t.getReg .x27 = DATA_BASE + BitVec.ofNat 64 (128 * ly) ∧
        RegsPreserved hsAuth0Clob s t ∧
        MemEqOutside (hsAuth0PrepRange ly sp192) s t ∧
        NodeAt t ADDR_AUTH0 auth0 ∧
        t.getMem (ADDR_CARRY_REM + BitVec.ofNat 64 (16 + 16 * ly)) = BitVec.ofNat 64 (a0Rem % 2 ^ 64) ∧
        t.getMem (ADDR_CARRY_REM + BitVec.ofNat 64 (16 + 16 * ly) + 8#64) = BitVec.ofNat 64 (a0Rem / 2 ^ 64) ∧
        HWotsHbufTail t tree curL curR ∧
        t.getMem (sp192 + 152#64) = BitVec.ofNat 64 (K_HIT_144 * htCarryT ly) ∧
        t.getMem (sp192 + 160#64) = BitVec.ofNat 64 (htCarryT ly) ∧
        c2.steps ≤ 700 ∧ c2.cycles ≤ 700)
      (fun s4 p _ hP4 _ => by
        obtain ⟨c4', ⟨hs4pc, h4_10, h4_11, h4_12, _, _, _, _, _, _, hs4pr3, hs4m3, _, _, _, _⟩, _, rfl⟩ := hP4
        have hs4pc' : s4.pc = base + 0xe0#64 := by rw [hs4pc, hs3_ra]; decide
        have hs4m_s : MemEqOutside (htlRange sp192 false) s s4 := fun a ha => (hs4m3 a ha).trans (hs3m a)
        have hs4_r : ∀ r, r ∉ callerClob → s4.getReg r = s1.getReg r := fun r hr => by
          have h2 : r ∉ [.x1, .x10, .x11, .x12, .x13, .x14, .x15] := by revert hr; cases r <;> decide
          rw [hs4pr3 r hr, hs3pr1 r h2]
        have hs4_cur : ∀ off : Nat, 104 ≤ off → off ≤ 144 → s4.getMem (sp192 + BitVec.ofNat 64 off) = s.getMem (sp192 + BitVec.ofNat 64 off) :=
          fun off h1 h2 => hs4m_s _ (fun r hr => by
            simp only [htlRange, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl | rfl | rfl <;> (right; rw [hspOff off (by omega)]; omega))
        have hauthLt : (merkleNodeOf p.1).toNat < 2 ^ 128 := merkleNodeOf_lt128 p.1
        obtain ⟨stP, cycP, t, hstPost, hstPLe, hcycPLe, htpc, ht8, ht9, ht18, ht19, htpr4, htm4,
          htAuth0, htCr0, htCr8, htTail, ht152, ht160⟩ :=
          hs_auth0_post_spec hc ly tree lf (merkleNodeOf p.1) curL curR sp192 hly hlf1024 hauthLt
            hsp8 (by omega) hspHi s4 hs4pc'
            (hro.of_memEqOutside hs4m_s (fun r hr => by
              simp only [htlRange, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hr
              rcases hr with rfl | rfl | rfl <;> omega))
            ((hs4_r .x2 (by decide)).trans ((hs1pr .x2 (by simp)).trans hsp))
            h4_10 h4_11 h4_12
            ((hs4_r .x20 (by decide)).trans ((hs1pr .x20 (by simp)).trans h20))
            ((hs4_r .x21 (by decide)).trans hs1_21)
            ((hs4_r .x22 (by decide)).trans hs1_22)
            ((hs4_r .x27 (by decide)).trans hs1_27)
            ⟨(hs4_cur 104 (by omega) (by omega)).trans hcurL.1, (hs4_cur 112 (by omega) (by omega)).trans hcurL.2.1, (hs4_cur 120 (by omega) (by omega)).trans hcurL.2.2⟩
            ⟨(hs4_cur 128 (by omega) (by omega)).trans hcurR.1, (hs4_cur 136 (by omega) (by omega)).trans hcurR.2.1, (hs4_cur 144 (by omega) (by omega)).trans hcurR.2.2⟩
        refine (SimRun.of_steps_val (merkleNodeOf p.1) hstPost).conseq hstPLe ?_
        rintro t' _ _ ⟨ht'eq, rfl, rfl⟩ _
        rw [ht'eq]
        have htm_s : MemEqOutside (hsAuth0PrepRange ly sp192) s t :=
          (hs4m_s.sgWeaken (fun r hr => by
            simp only [htlRange, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl | rfl | rfl
            · exact ⟨(0x1000, 0x1060), by simp [hsAuth0PrepRange], le_rfl, le_rfl⟩
            · exact ⟨(0x1600, 0x1780), by simp [hsAuth0PrepRange], le_rfl, le_rfl⟩
            · exact ⟨(sp192.toNat - 128, sp192.toNat), by simp [hsAuth0PrepRange], le_rfl, le_rfl⟩)).trans
          (htm4.sgWeaken (fun r hr => by
            simp only [hsAuth0PostRange, List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl | rfl | rfl | rfl
            · exact ⟨(0x1000, 0x1060), List.mem_cons_self .., by omega, by omega⟩
            · exact ⟨(0x10a0 + 16 * ly, 0x10b0 + 16 * ly), List.mem_cons_of_mem _ (List.mem_cons_self ..), le_rfl, le_rfl⟩
            · exact ⟨(0x1360, 0x1378), List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)), le_rfl, le_rfl⟩
            · exact ⟨(sp192.toNat + 152, sp192.toNat + 168), List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))), le_rfl, le_rfl⟩))
        refine ⟨rfl, htpc, hauthLt, ht8, ht9, ht18, ht19,
          (htpr4 .x21 (by decide)).trans ((hs4_r .x21 (by decide)).trans hs1_21),
          (htpr4 .x22 (by decide)).trans ((hs4_r .x22 (by decide)).trans hs1_22),
          (htpr4 .x23 (by decide)).trans ((hs4_r .x23 (by decide)).trans hs1_23),
          (htpr4 .x24 (by decide)).trans ((hs4_r .x24 (by decide)).trans hs1_24),
          (htpr4 .x25 (by decide)).trans ((hs4_r .x25 (by decide)).trans hs1_25),
          (htpr4 .x26 (by decide)).trans ((hs4_r .x26 (by decide)).trans hs1_26),
          (htpr4 .x27 (by decide)).trans ((hs4_r .x27 (by decide)).trans hs1_27),
          ?_, htm_s, htAuth0, htCr0, htCr8, htTail, ht152, ht160, hstPLe, hcycPLe⟩
        intro r hr
        have h1 : r ∉ (.x8 :: .x9 :: .x18 :: .x19 :: callerClob) := by revert hr; cases r <;> decide
        have h2 : r ∉ callerClob := by revert hr; cases r <;> decide
        have h3 : r ∉ [.x5, .x6, .x7, .x21, .x22, .x23, .x24, .x25, .x26, .x27, .x28] := by revert hr; cases r <;> decide
        rw [htpr4 r h1, hs4_r r h2, hs1pr r h3])
    apply hbind.conseq
    · omega
    · rintro t auth0 c ⟨_, p, c1, c2, ⟨c1', ⟨_, _, _, _, _, _, _, _, _, _, _, _, hst1, hcyc1, _, _⟩, _, rfl⟩, _,
        ⟨_, htpc, hauthLt, ht8, ht9, ht18, ht19, ht21, ht22, ht23, ht24, ht25, ht26, ht27,
         htpr, htm, htAuth0, htCr0, htCr8, htTail, ht152, ht160, hst2, hcyc2⟩, _, rfl⟩ _
      have hblks : 11 * (1 + 2 * (htW ly - 1)) + 21 ≤ 1198 := by omega
      have hmul : (11 * (1 + 2 * (htW ly - 1)) + 21) * ORACLE_QUERY_RISCV_CYCLES ≤ 1198 * 130 := by
        rw [show ORACLE_QUERY_RISCV_CYCLES = 130 from rfl]; exact Nat.mul_le_mul_right 130 hblks
      exact ⟨htpc, hauthLt, ht8, ht9, ht18, ht19, ht21, ht22, ht23, ht24, ht25, ht26, ht27,
        htpr, htm, htAuth0, htCr0, htCr8, htTail, ht152, ht160,
        by dsimp only [ExecCost.add] at *; omega,
        by dsimp only [ExecCost.add, ORACLE_QUERY_RISCV_CYCLES] at *; omega⟩

end ShrincsGolfCandidate.M167_2832.Machine.SgHtSignAuth0
