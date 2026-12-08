import ShrincsGolfCandidate.M167_2832.Machine.HtLeafProof
import ShrincsGolfCandidate.M167_2832.Machine.SgHs2Grind

/-!
# `M167_2832` HT Sign `auth0` & `H_wots` Setup Shard (`SgHs2Auth0.lean`)

Proves:
- `hs_auth0_post_spec` (`43..75` of `CODE_ht_sign2`): stores `ADDR_AUTH0`, runs `divmod_128_64`
  (`auth0Strip`), stores `ADDR_CARRY_REM[1+ly]`, fills `HWotsHbufTail`, builds `hWotsBaseHdr`,
  hoists `K_T_lim` to `sp192+152` and sets the skip budget `sp192+168 = SKIP_K`.
- `hs_auth0_prep_spec` (`11..75` of `CODE_ht_sign2`): loads `HT_META[ly]` and `ADDR_POS`,
  computes `auth0` from `L3_HEAP` (`ly = 3`) or `ht_leaf` (`ly < 3`), and runs `hs_auth0_post_spec`.
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.SgHs2Auth0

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
open ShrincsGolfCandidate.M167_2832.Machine.SgHs2Grind
open ShrincsGolfCandidate.M167_2832.Machine.SgHs2Code
open ShrincsGolfCandidate.M167_2832.Machine.SgMilli

set_option maxRecDepth 12000
set_option linter.unusedSimpArgs false

/-! ### Symbolic Blocks (`11..75` of `CODE_ht_sign2`) -/

private def hsPrep0A   : List (BitVec 32) := (CODE_ht_sign2.drop 11).take 7
private def hsPrep0B   : List (BitVec 32) := (CODE_ht_sign2.drop 18).take 10
private def hsAuthL3   : List (BitVec 32) := (CODE_ht_sign2.drop 28).take 7
private def hsAuthLeaf : List (BitVec 32) := (CODE_ht_sign2.drop 36).take 6
private def hsPostA    : List (BitVec 32) := (CODE_ht_sign2.drop 43).take 2
private def hsPostB    : List (BitVec 32) := (CODE_ht_sign2.drop 46).take 1
private def hsPostC    : List (BitVec 32) := (CODE_ht_sign2.drop 48).take 10
private def hsPostD    : List (BitVec 32) := (CODE_ht_sign2.drop 59).take 3
private def hsPostE1   : List (BitVec 32) := (CODE_ht_sign2.drop 63).take 3
private def hsPostE2   : List (BitVec 32) := (CODE_ht_sign2.drop 66).take 10

shrincs_block hsPrep0ASym   := symRun {} hsPrep0A   0x1000#64 10
shrincs_block hsPrep0BSym   := symRun {} hsPrep0B   0x1000#64 13
shrincs_block hsAuthL3Sym   := symRun {} hsAuthL3   0x1000#64 10
shrincs_block hsAuthLeafSym := symRun {} hsAuthLeaf 0x1000#64 10
shrincs_block hsPostASym    := symRun {} hsPostA    0x1000#64 5
shrincs_block hsPostBSym    := symRun {} hsPostB    0x1000#64 4
shrincs_block hsPostCSym    := symRun {} hsPostC    0x1000#64 13
shrincs_block hsPostDSym    := symRun {} hsPostD    0x1000#64 6
shrincs_block hsPostE1Sym   := symRun {} hsPostE1   0x1000#64 6
shrincs_block hsPostE2Sym   := symRun {} hsPostE2   0x1000#64 13

private theorem hsIndepPrep0A   : allPcIndep hsPrep0A   = true := rfl
private theorem hsIndepPrep0B   : allPcIndep hsPrep0B   = true := rfl
private theorem hsIndepAuthL3   : allPcIndep hsAuthL3   = true := rfl
private theorem hsIndepAuthLeaf : allPcIndep hsAuthLeaf = true := rfl
private theorem hsIndepPostA    : allPcIndep hsPostA    = true := rfl
private theorem hsIndepPostB    : allPcIndep hsPostB    = true := rfl
private theorem hsIndepPostC    : allPcIndep hsPostC    = true := rfl
private theorem hsIndepPostD    : allPcIndep hsPostD    = true := rfl
private theorem hsIndepPostE1   : allPcIndep hsPostE1   = true := rfl
private theorem hsIndepPostE2   : allPcIndep hsPostE2   = true := rfl

private theorem hsPresPrep0A   : regFilePreserved [.x5, .x6, .x7, .x21, .x27, .x28] hsPrep0ASym.res.st.regs = true := rfl
private theorem hsPresPrep0B   : regFilePreserved [.x5, .x7, .x22, .x23, .x24, .x25, .x26] hsPrep0BSym.res.st.regs = true := rfl
private theorem hsPresAuthL3   : regFilePreserved [.x5, .x6, .x10, .x11, .x12] hsAuthL3Sym.res.st.regs = true := rfl
private theorem hsPresAuthLeaf : regFilePreserved [.x10, .x11, .x12, .x13, .x14, .x15] hsAuthLeafSym.res.st.regs = true := rfl
private theorem hsPresPostA    : regFilePreserved [.x5] hsPostASym.res.st.regs = true := rfl
private theorem hsPresPostB    : regFilePreserved [.x12] hsPostBSym.res.st.regs = true := rfl
private theorem hsPresPostC    : regFilePreserved [.x5, .x6, .x8] hsPostCSym.res.st.regs = true := rfl
private theorem hsPresPostD    : regFilePreserved [.x5, .x6, .x28] hsPostDSym.res.st.regs = true := rfl
private theorem hsPresPostE1   : regFilePreserved [.x29] hsPostE1Sym.res.st.regs = true := rfl
private theorem hsPresPostE2   : regFilePreserved [.x5, .x9, .x18, .x19] hsPostE2Sym.res.st.regs = true := rfl

private theorem hsMemPrep0A   : hsPrep0ASym.res.st.mem = [] := rfl
private theorem hsMemPrep0B   : hsPrep0BSym.res.st.mem = [] := rfl
private theorem hsMemAuthL3   : hsAuthL3Sym.res.st.mem = [] := rfl
private theorem hsMemAuthLeaf : hsAuthLeafSym.res.st.mem = [] := rfl
private theorem hsMemPostA    : hsPostASym.res.st.mem = [] := rfl
private theorem hsMemPostB    : hsPostBSym.res.st.mem = [] := rfl
private theorem hsMemPostD    : hsPostDSym.res.st.mem = [] := rfl

/-! ### BitVec & GoodDigest Arithmetic Lemmas -/

theorem gd_htLeafAt_lt (gd : GoodDigest) {ly : Nat} (hly : ly < 4) : gd.htLeafAt ly < htN ly := by
  rcases (show ly = 0 ∨ ly = 1 ∨ ly = 2 ∨ ly = 3 by omega) with rfl | rfl | rfl | rfl
  · exact gd.lf0.isLt
  · exact gd.lf1.isLt
  · exact gd.lf2.isLt
  · exact gd.lf3.isLt

theorem gd_posNat_lt (gd : GoodDigest) : gd.posNat < 2 ^ 38 := by
  unfold GoodDigest.posNat GoodDigest.htPos htPosToNat; dsimp only
  have h0 : gd.lf0.val < 960 := gd.lf0.isLt
  have h1 : gd.lf1.val < 960 := gd.lf1.isLt
  have h2 : gd.lf2.val < 512 := gd.lf2.isLt
  have h3 : gd.lf3.val < 422 := gd.lf3.isLt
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

theorem merkleNodeOf_lt128 (e : Nat) (raw : BitVec 256) : (merkleNodeOf e raw).toNat < 2 ^ 128 := by
  exact lt_trans (inMerkle_merkleNodeOf e raw) (merkleRadix_lt e)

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

/-- The compact header build `((lf << 4) + ly) << 8 | 4` equals the old OR chain. -/
theorem hs2_hdr_eq (ly lf : Nat) (hly : ly < 4) (hlf : lf < 1024) :
    (((BitVec.ofNat 64 lf <<< 4) + BitVec.ofNat 64 ly) <<< 8) ||| 4#64 =
      (4#64 ||| (BitVec.ofNat 64 ly <<< 8)) ||| (BitVec.ofNat 64 lf <<< 12) := by
  have hm : (BitVec.ofNat 64 lf <<< 4) + BitVec.ofNat 64 ly = BitVec.ofNat 64 (ly + lf * 2 ^ 4) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega
  rw [hm]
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
  have hbitGe : ∀ (x m k : Nat), x < 2 ^ m → m ≤ k → x.testBit k = false := fun x m k hx hmk => by
    rw [Nat.testBit, Nat.shiftRight_eq_div_pow,
      Nat.div_eq_of_lt (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) hmk))]; rfl
  rw [hsplit (i - 8) ly lf 4 (by omega)]
  by_cases h8 : i < 8
  · simp [h8, show i < 12 by omega, show ¬ (8 ≤ i) by omega, show ¬ (12 ≤ i) by omega]
  · have h4 : (4 : Nat).testBit i = false := hbitGe 4 8 i (by decide) (by omega)
    by_cases h12 : i < 12
    · simp [h8, h12, show 8 ≤ i by omega, show i - 8 < 4 by omega, show i - 8 < 64 by omega,
        show ¬ (12 ≤ i) by omega, h4]
    · have hlyb : ly.testBit (i - 8) = false := hbitGe ly 4 (i - 8) (by omega) (by omega)
      simp [h8, h12, show 8 ≤ i by omega, show 12 ≤ i by omega, show ¬ (i - 8 < 4) by omega,
        show i - 8 - 4 = i - 12 by omega, show i - 12 < 64 by omega, show i - 8 < 64 by omega, h4, hlyb]

/-! ### Calls of the copy helpers (`jal t6, st3` / `jal t6, cp3`) -/

theorem hs2_helperAt {image : Image} (hs : CodeAt image SG_PC_ht_sign CODE_ht_sign2) :
    CodeAt image (SG_PC_ht_sign + 0x2b8#64) HS2_HELPER :=
  CodeAt.sub hs 174 16 (by decide)

/-- The shared `st3` (field `st3` of `HtLeafCode`) seen from the helper base `SG_PC_ht_sign + 0x2b8`. -/
theorem hs2_st3At {image : Image} (h : CodeAt image (SG_PC_hout_nodem + 0x1b5c#64) SgShared.CODE_st3) :
    CodeAt image (SG_PC_ht_sign + 0x2b8#64 + 0x3f0#64) SgShared.CODE_st3 := by
  rw [show SG_PC_ht_sign + 0x2b8#64 + 0x3f0#64 = SG_PC_hout_nodem + 0x1b5c#64 by decide]; exact h

theorem hs2_call_st3 {image : Image} (hs : CodeAt image SG_PC_ht_sign CODE_ht_sign2)
    (hst3 : CodeAt image (SG_PC_hout_nodem + 0x1b5c#64) SgShared.CODE_st3)
    (idx : Nat) (w : BitVec 32) (off : BitVec 21)
    (hw : CODE_ht_sign2[idx]? = some w) (hdec : decodeInstruction w = some (.base (.JAL .x31 off)))
    (htgt : SG_PC_ht_sign + BitVec.ofNat 64 (4 * idx) + signExtend21 off = SG_PC_ht_sign + 0x2b8#64 + 56#64)
    (hret : (SG_PC_ht_sign + BitVec.ofNat 64 (4 * idx) + 4#64) &&& ~~~1#64 =
      SG_PC_ht_sign + BitVec.ofNat 64 (4 * idx + 4))
    (s : MachineState) (hpc : s.pc = SG_PC_ht_sign + BitVec.ofNat 64 (4 * idx))
    (dst : Word) (nd : Node)
    (h5 : s.getReg .x5 = dst) (h10 : s.getReg .x10 = nodeLo0 nd) (h11 : s.getReg .x11 = nodeLo1 nd)
    (h12 : s.getReg .x12 = BitVec.ofNat 64 (nodeHiBit nd))
    (hhi : dst.toNat + 24 ≤ MEMORY_BYTES) (hal : dst.toNat % 8 = 0) :
    ∃ t, Steps image s 7 7 t ∧ t.pc = SG_PC_ht_sign + BitVec.ofNat 64 (4 * idx + 4) ∧
      RegsPreserved [.x29, .x31] s t ∧
      MemEqOutside [(dst.toNat, dst.toNat + 24)] s t ∧ NodeAt t dst nd := by
  have hj := Steps.of_jal' (rd := .x31) (off := off) (by rw [CodeAt.fetch_at hs idx w hw s hpc, hdec])
  have hr1 : ∀ r, r ≠ .x31 →
      ((s.setReg .x31 (s.pc + 4#64)).setPC (s.pc + signExtend21 off)).getReg r = s.getReg r :=
    fun r hr => by rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hr)]
  obtain ⟨t, hst, htpc, htr, htm, hnd⟩ := hs2_st3_node (hs2_helperAt hs) (hs2_st3At hst3) _
    (by dsimp only [MachineState.setPC]; rw [hpc, htgt]) dst nd
    ((hr1 .x5 (by decide)).trans h5) ((hr1 .x10 (by decide)).trans h10) ((hr1 .x11 (by decide)).trans h11)
    ((hr1 .x12 (by decide)).trans h12) hhi hal
  refine ⟨t, Steps.of_eq (hj.trans hst) rfl rfl, ?_, ?_, ?_, hnd⟩
  · rw [htpc, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hpc]; exact hret
  · intro r hr; rw [htr r (by revert hr; cases r <;> decide)]; exact hr1 r (by rintro rfl; exact hr (by decide))
  · intro a ha; rw [htm a ha, MachineState.getMem_setPC, MachineState.getMem_setReg]

theorem hs2_call_cp3 {image : Image} (hs : CodeAt image SG_PC_ht_sign CODE_ht_sign2)
    (hst3 : CodeAt image (SG_PC_hout_nodem + 0x1b5c#64) SgShared.CODE_st3)
    (idx : Nat) (w : BitVec 32) (off : BitVec 21)
    (hw : CODE_ht_sign2[idx]? = some w) (hdec : decodeInstruction w = some (.base (.JAL .x31 off)))
    (htgt : SG_PC_ht_sign + BitVec.ofNat 64 (4 * idx) + signExtend21 off = SG_PC_ht_sign + 0x2b8#64 + 44#64)
    (hret : (SG_PC_ht_sign + BitVec.ofNat 64 (4 * idx) + 4#64) &&& ~~~1#64 =
      SG_PC_ht_sign + BitVec.ofNat 64 (4 * idx + 4))
    (s : MachineState) (hpc : s.pc = SG_PC_ht_sign + BitVec.ofNat 64 (4 * idx))
    (srcA dst v0 v1 v2 : Word)
    (h5 : s.getReg .x5 = dst) (h6 : s.getReg .x6 = srcA)
    (hm0 : s.getMem srcA = v0) (hm8 : s.getMem (srcA + 8#64) = v1) (hm16 : s.getMem (srcA + 16#64) = v2)
    (hsHi : srcA.toNat + 24 ≤ MEMORY_BYTES) (hsAl : srcA.toNat % 8 = 0)
    (hdHi : dst.toNat + 24 ≤ MEMORY_BYTES) (hdAl : dst.toNat % 8 = 0) :
    ∃ t, Steps image s 10 10 t ∧ t.pc = SG_PC_ht_sign + BitVec.ofNat 64 (4 * idx + 4) ∧
      RegsPreserved [.x10, .x11, .x12, .x29, .x31] s t ∧
      t.getReg .x10 = v0 ∧ t.getReg .x11 = v1 ∧ t.getReg .x12 = v2 ∧
      MemEqOutside [(dst.toNat, dst.toNat + 24)] s t ∧
      t.getMem dst = v0 ∧ t.getMem (dst + 8#64) = v1 ∧ t.getMem (dst + 16#64) = v2 := by
  have hj := Steps.of_jal' (rd := .x31) (off := off) (by rw [CodeAt.fetch_at hs idx w hw s hpc, hdec])
  have hr1 : ∀ r, r ≠ .x31 →
      ((s.setReg .x31 (s.pc + 4#64)).setPC (s.pc + signExtend21 off)).getReg r = s.getReg r :=
    fun r hr => by rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hr)]
  have hm1 : ∀ a, ((s.setReg .x31 (s.pc + 4#64)).setPC (s.pc + signExtend21 off)).getMem a = s.getMem a :=
    fun a => by rw [MachineState.getMem_setPC, MachineState.getMem_setReg]
  obtain ⟨t, hst, htpc, htr, ht10, ht11, ht12, htm, hd0, hd8, hd16⟩ := hs2_cp3_spec (hs2_helperAt hs) (hs2_st3At hst3) _
    (by dsimp only [MachineState.setPC]; rw [hpc, htgt]) srcA dst v0 v1 v2
    ((hr1 .x5 (by decide)).trans h5) ((hr1 .x6 (by decide)).trans h6)
    ((hm1 _).trans hm0) ((hm1 _).trans hm8) ((hm1 _).trans hm16) hsHi hsAl hdHi hdAl
  refine ⟨t, Steps.of_eq (hj.trans hst) rfl rfl, ?_, ?_, ht10, ht11, ht12, ?_, hd0, hd8, hd16⟩
  · rw [htpc, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hpc]; exact hret
  · intro r hr; rw [htr r (by revert hr; cases r <;> decide)]; exact hr1 r (by rintro rfl; exact hr (by decide))
  · intro a ha; rw [htm a ha, hm1]

/-! ### Part 1: `hs_auth0_post_spec` (`43..75`, pure `Steps`) -/

def hsAuth0PostRange (ly : Nat) (sp192 : Word) : List (Nat × Nat) :=
  [(0x1008, 0x1040), (0x10a0 + 16 * ly, 0x10b0 + 16 * ly), (0x1360, 0x1378),
   (sp192.toNat + 152, sp192.toNat + 176)]

theorem hs_auth0_post_spec {image : Image} (hc : HtSign2Code image)
    (ly tree lf : Nat) (auth0 curL curR : Node) (sp192 : Word)
    (hly : ly < 4) (hlf : lf < 1024) (hauthLt : auth0.toNat < 2 ^ 128)
    (hsp8 : sp192.toNat % 8 = 0) (hspLo : 0x100000 ≤ sp192.toNat) (hspHi : sp192.toNat + 192 ≤ RODATA_LO)
    (s : MachineState)
    (hpc : s.pc = SG_PC_ht_sign + 0xac#64)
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
      st ≤ 716 ∧ cyc ≤ 716 ∧
      t.pc = SG_PC_ht_sign + 0x130#64 ∧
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
      t.getMem (sp192 + 168#64) = BitVec.ofNat 64 WotsSkip.SKIP_K := by
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  have hroLo : RODATA_LO = 0xfff700 := rfl
  set base := SG_PC_ht_sign
  have hspOff : ∀ off : Nat, off ≤ 168 → (sp192 + BitVec.ofNat 64 off).toNat = sp192.toNat + off := fun off ho => by
    rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hmetaOff : ∀ off : Nat, off ≤ 120 → (DATA_BASE + BitVec.ofNat 64 (128 * ly) + BitVec.ofNat 64 off).toNat = RODATA_LO + 128 * ly + off :=
    fun off ho => by simp only [BitVec.toNat_add, BitVec.toNat_ofNat, DATA_BASE, RODATA_LO]; omega
  have hmeta := hro.htMeta ly hly
  have hTpos : 0 < htCarryT ly := htCarryT_pos ly
  have hT63 : htCarryT ly < 2 ^ 63 := by
    rcases (show ly = 0 ∨ ly = 1 ∨ ly = 2 ∨ ly = 3 by omega) with rfl | rfl | rfl | rfl <;> decide
  have hHb : ∀ off : Nat, off ≤ 56 → (ADDR_HBUF + BitVec.ofNat 64 off).toNat = 0x1000 + off :=
    fun off ho => by simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_HBUF]; omega
  have hHbN16 : (ADDR_HBUF + 16#64).toNat = 0x1010 := hHb 16 (by omega)
  have hHbN32 : (ADDR_HBUF + 32#64).toNat = 0x1020 := hHb 32 (by omega)
  -- 1. `t0 = ADDR_AUTH0` (`43..44`), `jal t6, st3` (`45`)
  have hstA := symRun_reloc hsPostASym hsIndepPostA (CodeAt.sub hc.hs 43 2 (by decide)) s hpc (by trivial)
  set sA := hsPostASym.res.st.toState s (hsPostASym.res.pc.eval s + ((base + 0xac#64) - 0x1000#64))
  have hsApc : sA.pc = base + BitVec.ofNat 64 (4 * 45) := by
    rw [SymState.toState_pc]; dsimp only [hsPostASym.res, E.eval]
    exact bv_reloc_off base 0xac#64 0x1008#64 (BitVec.ofNat 64 (4 * 45)) (by decide)
  have hsApr : RegsPreserved [.x5] s sA := regsPreserved_of_sym hsPresPostA s _
  have hsAm : ∀ a, sA.getMem a = s.getMem a := SymState.memEq_of_nil hsMemPostA s _
  obtain ⟨sB, hstB, hsBpc, hsBpr, hsBm, hsBauth⟩ :=
    hs2_call_st3 hc.hs hc.htl.st3 45 0x23c00fef#32 0x23c#21 rfl rfl (by decide) (by decide) sA hsApc ADDR_AUTH0 auth0
      (by rw [SymState.toState_getReg]; rfl)
      ((hsApr .x10 (by decide)).trans ha0) ((hsApr .x11 (by decide)).trans ha1) ((hsApr .x12 (by decide)).trans ha2)
      (by decide) (by decide)
  have hsBm_s : MemEqOutside [(0x1360, 0x1378)] s sB := fun a ha => (hsBm a ha).trans (hsAm a)
  have hsBpr_s : RegsPreserved [.x5, .x29, .x31] s sB := fun r hr =>
    (hsBpr r (by revert hr; cases r <;> decide)).trans (hsApr r (by revert hr; cases r <;> decide))
  have hsB_27 : sB.getReg .x27 = DATA_BASE + BitVec.ofNat 64 (128 * ly) := (hsBpr_s .x27 (by decide)).trans h27
  -- 2. `ld a2, 48(s11)` (`46`), `jal divmod_128_64` (`47`)
  have hsBpc' : sB.pc = base + 0xb8#64 := by rw [hsBpc]
  have hstC := symRun_reloc hsPostBSym hsIndepPostB (CodeAt.sub hc.hs 46 1 (by decide)) sB hsBpc'
    (by dsimp only [Result.obligs, Oblig.all, hsPostBSym.res, Oblig.holds, Addr.eval, E.eval]
        rw [hsB_27]; exact bgsAccessValid8 (by rw [hmetaOff 48 (by omega)]; omega) (by rw [hmetaOff 48 (by omega)]; omega))
  set sC := hsPostBSym.res.st.toState sB (hsPostBSym.res.pc.eval sB + ((base + 0xb8#64) - 0x1000#64))
  have hsCpc : sC.pc = base + 0xbc#64 := by
    rw [SymState.toState_pc]; dsimp only [hsPostBSym.res, E.eval]
    exact bv_reloc_off base 0xb8#64 0x1004#64 0xbc#64 (by decide)
  have hsCpr : RegsPreserved [.x12] sB sC := regsPreserved_of_sym hsPresPostB sB _
  have hsCm : ∀ a, sC.getMem a = sB.getMem a := SymState.memEq_of_nil hsMemPostB sB _
  have hsC_12 : sC.getReg .x12 = BitVec.ofNat 64 (htCarryT ly) := by
    rw [SymState.toState_getReg]; dsimp only [hsPostBSym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval]
    rw [hsB_27, hsBm_s _ (fun r hr => by simp at hr; subst hr; right; rw [hmetaOff 48 (by omega)]; omega)]
    exact hmeta.2.2.2.2.2.2.1
  have hjal := sg_jal hc.hs 47 0xf79fe0ef#32 0x1fef78#21 rfl rfl sC hsCpc
  set sD := (sC.setReg .x1 (sC.pc + 4#64)).setPC (sC.pc + signExtend21 0x1fef78#21)
  have hsDpc : sD.pc = SG_PC_divmod_128_64 := by dsimp only [sD, MachineState.setPC]; rw [hsCpc]; decide
  have hsD_ra : sD.getReg .x1 = base + 0xc0#64 := by
    dsimp only [sD]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hsCpc]; decide
  have hsD_r : ∀ r, r ≠ .x1 → sD.getReg r = sC.getReg r := fun r hr => by
    dsimp only [sD]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hr)]
  obtain ⟨sE, kDm, cycDm, hkDm, hcycDm, hstDm, hsEpc, hsE_10, hsE_11, hsE_12, hsEprD, hsEmD⟩ :=
    divmod128_64_spec hc.dm128 sD hsDpc (nodeLo0 auth0) (nodeLo1 auth0) (htCarryT ly) hTpos hT63
      ((hsD_r .x10 (by decide)).trans ((hsCpr .x10 (by decide)).trans ((hsBpr_s .x10 (by decide)).trans ha0)))
      ((hsD_r .x11 (by decide)).trans ((hsCpr .x11 (by decide)).trans ((hsBpr_s .x11 (by decide)).trans ha1)))
      ((hsD_r .x12 (by decide)).trans hsC_12)
  have hV_eq : (nodeLo0 auth0).toNat + (nodeLo1 auth0).toNat * 2 ^ 64 = auth0.toNat := node_lo_combine auth0 hauthLt
  rw [hV_eq] at hsE_10 hsE_11 hsE_12
  have hsEpc' : sE.pc = base + 0xc0#64 := by rw [hsEpc, hsD_ra]; decide
  have hsEpr_s : RegsPreserved callerClob s sE := fun r hr => by
    have hne1 : r ≠ .x1 := fun h => hr (h ▸ by decide)
    have hdm : r ∉ divmod128Clob := by revert hr; cases r <;> decide
    rw [hsEprD r hdm, hsD_r r hne1, hsCpr r (by revert hr; cases r <;> decide),
      hsBpr_s r (by revert hr; cases r <;> decide)]
  have hsEm_s : MemEqOutside [(0x1360, 0x1378)] s sE := fun a ha => by
    rw [hsEmD a]; dsimp only [sD]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hsCm a, hsBm_s a ha]
  have hsE_2 : sE.getReg .x2 = sp192 := (hsEpr_s .x2 (by decide)).trans hsp
  have hsE_20 : sE.getReg .x20 = BitVec.ofNat 64 ly := (hsEpr_s .x20 (by decide)).trans h20
  have hsE_21 : sE.getReg .x21 = BitVec.ofNat 64 tree := (hsEpr_s .x21 (by decide)).trans h21
  have hsE_auth : NodeAt sE ADDR_AUTH0 auth0 :=
    ⟨(hsEmD _).trans (by dsimp only [sD]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hsCm]; exact hsBauth.1),
     (hsEmD _).trans (by dsimp only [sD]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hsCm]; exact hsBauth.2.1),
     (hsEmD _).trans (by dsimp only [sD]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hsCm]; exact hsBauth.2.2)⟩
  -- 3. Store carryRem[1 + ly], `s0 = targetT`, `HBUF[8] = tree`, `t0 = HBUF + 16`, `t1 = sp + 104` (`48..57`)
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
  have hstPC := symRun_reloc hsPostCSym hsIndepPostC (CodeAt.sub hc.hs 48 10 (by decide)) sE hsEpc'
    (by dsimp only [Result.obligs, Oblig.all, hsPostCSym.res, Oblig.holds, Addr.eval, E.eval, BinOp.eval]
        rw [show (4#64 : Word).toNat % 64 = 4 from rfl, hsE_20, hcr0, hcr8]
        exact ⟨bgsAccessValid8 (by rw [hcr8_n]; omega) (by rw [hcr8_n]; omega),
               bgsAccessValid8 (by rw [hcr0_n]; omega) (by rw [hcr0_n]; omega)⟩)
  set sF := hsPostCSym.res.st.toState sE (hsPostCSym.res.pc.eval sE + ((base + 0xc0#64) - 0x1000#64))
  have hsFpc : sF.pc = base + BitVec.ofNat 64 (4 * 58) := by
    rw [SymState.toState_pc]; dsimp only [hsPostCSym.res, E.eval]
    exact bv_reloc_off base 0xc0#64 0x1028#64 (BitVec.ofNat 64 (4 * 58)) (by decide)
  have hsFpr : RegsPreserved [.x5, .x6, .x8] sE sF := regsPreserved_of_sym hsPresPostC sE _
  have hsFm : MemEqOutside [(0x1008, 0x1010), (0x10a0 + 16 * ly, 0x10b0 + 16 * ly)] sE sF := by
    apply SymState.memEqOutside; intro kv hkv a ha; dsimp only [hsPostCSym.res] at hkv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl
    · intro heq; have := congrArg BitVec.toNat heq; dsimp only [Addr.eval] at this; simp at this
      have h0 := ha (0x1008, 0x1010) (List.mem_cons_self ..); omega
    · dsimp only [Addr.eval, E.eval, BinOp.eval]; rw [show (4#64 : Word).toNat % 64 = 4 from rfl, hsE_20, hcr8]
      intro heq; subst heq
      rcases ha _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)) with h | h <;> (dsimp only at h; rw [hcr8_n] at h; omega)
    · dsimp only [Addr.eval, E.eval, BinOp.eval]; rw [show (4#64 : Word).toNat % 64 = 4 from rfl, hsE_20, hcr0]
      intro heq; subst heq
      rcases ha _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)) with h | h <;> (dsimp only at h; rw [hcr0_n] at h; omega)
  have hne := sg_bv_add_ne (ADDR_CARRY_REM + BitVec.ofNat 64 (16 + 16 * ly))
  have hsF_cr : sF.getMem (ADDR_CARRY_REM + BitVec.ofNat 64 (16 + 16 * ly)) = BitVec.ofNat 64 (auth0.toNat / htCarryT ly % 2 ^ 64) ∧
      sF.getMem (ADDR_CARRY_REM + BitVec.ofNat 64 (16 + 16 * ly) + 8#64) = BitVec.ofNat 64 (auth0.toNat / htCarryT ly / 2 ^ 64) := by
    refine ⟨?_, ?_⟩
    · rw [SymState.toState_getMem]; dsimp only [hsPostCSym.res]
      rw [sgMemEval_cons_ne (by dsimp only [Addr.eval]; intro h; have := congrArg BitVec.toNat h; rw [hcr0_n] at this; simp only [BitVec.toNat_ofNat] at this; omega),
          sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval, BinOp.eval]; rw [show (4#64 : Word).toNat % 64 = 4 from rfl, hsE_20, hcr8]
                                have h := hne 0#64 8#64 (by decide); simpa using h),
          sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval, BinOp.eval]; rw [show (4#64 : Word).toNat % 64 = 4 from rfl, hsE_20, hcr0])]
      exact hsE_10
    · rw [SymState.toState_getMem]; dsimp only [hsPostCSym.res]
      rw [sgMemEval_cons_ne (by dsimp only [Addr.eval]; intro h; have := congrArg BitVec.toNat h; rw [hcr8_n] at this; simp only [BitVec.toNat_ofNat] at this; omega),
          sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval, BinOp.eval]; rw [show (4#64 : Word).toNat % 64 = 4 from rfl, hsE_20, hcr8])]
      exact hsE_11
  have hsF_tree : sF.getMem (ADDR_HBUF + 8#64) = BitVec.ofNat 64 tree := by
    rw [SymState.toState_getMem]; dsimp only [hsPostCSym.res]
    rw [sgMemEval_cons_eq (by dsimp only [Addr.eval]; decide)]; dsimp only [E.eval]; exact hsE_21
  have hsF_5 : sF.getReg .x5 = ADDR_HBUF + 16#64 := by rw [SymState.toState_getReg]; first | rfl | decide
  have hsF_6 : sF.getReg .x6 = sp192 + 104#64 := by
    rw [SymState.toState_getReg]; dsimp only [hsPostCSym.res, RegFile.get, E.eval, BinOp.eval]; rw [hsE_2]
  have hsF_8 : sF.getReg .x8 = BitVec.ofNat 64 (auth0.toNat % htCarryT ly) := by
    rw [SymState.toState_getReg]; dsimp only [hsPostCSym.res, RegFile.get, E.eval]; exact hsE_12
  have hsF_2 : sF.getReg .x2 = sp192 := (hsFpr .x2 (by decide)).trans hsE_2
  have hsF_cur : ∀ off : Nat, 104 ≤ off → off ≤ 144 →
      sF.getMem (sp192 + BitVec.ofNat 64 off) = s.getMem (sp192 + BitVec.ofNat 64 off) := fun off h1 h2 =>
    (hsFm _ (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl <;> (right; rw [hspOff off (by omega)]; omega))).trans
      (hsEm_s _ (fun r hr => by simp at hr; subst hr; right; rw [hspOff off (by omega)]; omega))
  -- 4. `jal t6, cp3` (`58`): `HBUF[16..32] = curL`
  obtain ⟨sG, hstG, hsGpc, hsGpr, hsG_10, hsG_11, hsG_12, hsGm, hsG0, hsG8, hsG16⟩ :=
    hs2_call_cp3 hc.hs hc.htl.st3 58 0x1fc00fef#32 0x1fc#21 rfl rfl (by decide) (by decide) sF hsFpc
      (sp192 + 104#64) (ADDR_HBUF + 16#64) (nodeLo0 curL) (nodeLo1 curL) (BitVec.ofNat 64 (nodeHiBit curL)) hsF_5 hsF_6
      ((hsF_cur 104 (by omega) (by omega)).trans hcurL.1)
      (by rw [BitVec.add_assoc, show (104#64 : Word) + 8#64 = BitVec.ofNat 64 112 from rfl]
          exact (hsF_cur 112 (by omega) (by omega)).trans hcurL.2.1)
      (by rw [BitVec.add_assoc, show (104#64 : Word) + 16#64 = BitVec.ofNat 64 120 from rfl]
          exact (hsF_cur 120 (by omega) (by omega)).trans hcurL.2.2)
      (by rw [hspOff 104 (by omega)]; omega) (by rw [hspOff 104 (by omega)]; omega)
      (by decide) (by decide)
  -- 5. `t3 = hiL << 48`, `t0 = HBUF + 32`, `t1 = sp + 128` (`59..61`), `jal t6, cp3` (`62`)
  have hsGpc' : sG.pc = base + 0xec#64 := by rw [hsGpc]
  have hstD := symRun_reloc hsPostDSym hsIndepPostD (CodeAt.sub hc.hs 59 3 (by decide)) sG hsGpc' (by trivial)
  set sH := hsPostDSym.res.st.toState sG (hsPostDSym.res.pc.eval sG + ((base + 0xec#64) - 0x1000#64))
  have hsHpc : sH.pc = base + BitVec.ofNat 64 (4 * 62) := by
    rw [SymState.toState_pc]; dsimp only [hsPostDSym.res, E.eval]
    exact bv_reloc_off base 0xec#64 0x100c#64 (BitVec.ofNat 64 (4 * 62)) (by decide)
  have hsHpr : RegsPreserved [.x5, .x6, .x28] sG sH := regsPreserved_of_sym hsPresPostD sG _
  have hsHm : ∀ a, sH.getMem a = sG.getMem a := SymState.memEq_of_nil hsMemPostD sG _
  have hsG_5 : sG.getReg .x5 = ADDR_HBUF + 16#64 := (hsGpr .x5 (by decide)).trans hsF_5
  have hsG_2 : sG.getReg .x2 = sp192 := (hsGpr .x2 (by decide)).trans hsF_2
  have hsH_5 : sH.getReg .x5 = ADDR_HBUF + 32#64 := by
    rw [SymState.toState_getReg]; dsimp only [hsPostDSym.res, RegFile.get, E.eval, BinOp.eval]; rw [hsG_5]; first | rfl | decide
  have hsH_6 : sH.getReg .x6 = sp192 + 128#64 := by
    rw [SymState.toState_getReg]; dsimp only [hsPostDSym.res, RegFile.get, E.eval, BinOp.eval]; rw [hsG_2]
  have hsH_28 : sH.getReg .x28 = BitVec.ofNat 64 (nodeHiBit curL) <<< 48 := by
    rw [SymState.toState_getReg]; dsimp only [hsPostDSym.res, RegFile.get, E.eval, BinOp.eval]
    rw [hsG_12, show (48#64 : Word).toNat % 64 = 48 from rfl]
  have hsG_curR : ∀ off : Nat, 128 ≤ off → off ≤ 144 →
      sG.getMem (sp192 + BitVec.ofNat 64 off) = s.getMem (sp192 + BitVec.ofNat 64 off) := fun off h1 h2 =>
    (hsGm _ (fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr; right; dsimp only; rw [hspOff off (by omega), hHbN16]; omega)).trans
      (hsF_cur off (by omega) h2)
  obtain ⟨sI, hstI, hsIpc, hsIpr, hsI_10, hsI_11, hsI_12, hsIm, hsI0, hsI8, hsI16⟩ :=
    hs2_call_cp3 hc.hs hc.htl.st3 62 0x1ec00fef#32 0x1ec#21 rfl rfl (by decide) (by decide) sH hsHpc
      (sp192 + 128#64) (ADDR_HBUF + 32#64) (nodeLo0 curR) (nodeLo1 curR) (BitVec.ofNat 64 (nodeHiBit curR)) hsH_5 hsH_6
      ((hsHm _).trans ((hsG_curR 128 (by omega) (by omega)).trans hcurR.1))
      (by rw [hsHm, BitVec.add_assoc, show (128#64 : Word) + 8#64 = BitVec.ofNat 64 136 from rfl]
          exact (hsG_curR 136 (by omega) (by omega)).trans hcurR.2.1)
      (by rw [hsHm, BitVec.add_assoc, show (128#64 : Word) + 16#64 = BitVec.ofNat 64 144 from rfl]
          exact (hsG_curR 144 (by omega) (by omega)).trans hcurR.2.2)
      (by rw [hspOff 128 (by omega)]; omega) (by rw [hspOff 128 (by omega)]; omega)
      (by decide) (by decide)
  -- 6. `t4 = hiR << 49`, `HBUF[48..56] = 0` (`63..65`)
  have hsIpc' : sI.pc = base + 0xfc#64 := by rw [hsIpc]
  have hsI_5 : sI.getReg .x5 = ADDR_HBUF + 32#64 := (hsIpr .x5 (by decide)).trans hsH_5
  have hstE1 := symRun_reloc hsPostE1Sym hsIndepPostE1 (CodeAt.sub hc.hs 63 3 (by decide)) sI hsIpc'
    (by dsimp only [Result.obligs, Oblig.all, hsPostE1Sym.res, Oblig.holds, Addr.eval, E.eval]
        rw [hsI_5]
        exact ⟨bgsAccessValid8 (by decide) (by decide), bgsAccessValid8 (by decide) (by decide)⟩)
  set sJ := hsPostE1Sym.res.st.toState sI (hsPostE1Sym.res.pc.eval sI + ((base + 0xfc#64) - 0x1000#64))
  have hsJpc : sJ.pc = base + 0x108#64 := by
    rw [SymState.toState_pc]; dsimp only [hsPostE1Sym.res, E.eval]
    exact bv_reloc_off base 0xfc#64 0x100c#64 0x108#64 (by decide)
  have hsJpr : RegsPreserved [.x29] sI sJ := regsPreserved_of_sym hsPresPostE1 sI _
  have hsJm : MemEqOutside [(0x1030, 0x1040)] sI sJ := by
    apply SymState.memEqOutside; intro kv hkv a ha; dsimp only [hsPostE1Sym.res] at hkv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl <;> (
      dsimp only [Addr.eval, E.eval]; rw [hsI_5]; intro heq; subst heq
      have h0 := ha (0x1030, 0x1040) (List.mem_cons_self ..); exact absurd h0 (by decide))
  have hsJ_z48 : sJ.getMem (ADDR_HBUF + 48#64) = 0#64 := by
    rw [SymState.toState_getMem]; dsimp only [hsPostE1Sym.res]
    rw [sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [hsI_5]; decide),
        sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval]; rw [hsI_5]; decide)]; rfl
  have hsJ_z56 : sJ.getMem (ADDR_HBUF + 56#64) = 0#64 := by
    rw [SymState.toState_getMem]; dsimp only [hsPostE1Sym.res]
    rw [sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval]; rw [hsI_5]; decide)]; rfl
  have hsJ_29 : sJ.getReg .x29 = BitVec.ofNat 64 (nodeHiBit curR) <<< 49 := by
    rw [SymState.toState_getReg]; dsimp only [hsPostE1Sym.res, RegFile.get, E.eval, BinOp.eval]
    rw [hsI_12, show (49#64 : Word).toNat % 64 = 49 from rfl]
  -- Register and memory chain `s → sJ`
  have hsJpr_s : RegsPreserved (.x8 :: callerClob) s sJ := fun r hr => by
    have h1 : r ∉ [.x29] := by revert hr; cases r <;> decide
    have h2 : r ∉ [.x10, .x11, .x12, .x29, .x31] := by revert hr; cases r <;> decide
    have h3 : r ∉ [.x5, .x6, .x28] := by revert hr; cases r <;> decide
    have h4 : r ∉ [.x5, .x6, .x8] := by revert hr; cases r <;> decide
    have h5 : r ∉ callerClob := by revert hr; cases r <;> decide
    rw [hsJpr r h1, hsIpr r h2, hsHpr r h3, hsGpr r h2, hsFpr r h4, hsEpr_s r h5]
  have hsJ_x : ∀ r, r ∉ (.x8 :: callerClob) → sJ.getReg r = s.getReg r := hsJpr_s
  have hsJm_F : MemEqOutside [(0x1010, 0x1040)] sF sJ := fun a ha => by
    have hlo := ha (0x1010, 0x1040) (List.mem_cons_self ..)
    dsimp only at hlo
    rw [hsJm a (fun r hr => by simp only [List.mem_singleton] at hr; subst hr; dsimp only; omega),
      hsIm a (fun r hr => by simp only [List.mem_singleton] at hr; subst hr; dsimp only; rw [hHbN32]; omega),
      hsHm a, hsGm a (fun r hr => by simp only [List.mem_singleton] at hr; subst hr; dsimp only; rw [hHbN16]; omega)]
  have hsJm_s : MemEqOutside [(0x1008, 0x1040), (0x10a0 + 16 * ly, 0x10b0 + 16 * ly), (0x1360, 0x1378)] s sJ :=
    fun a ha => by
      have h1 := ha (0x1008, 0x1040) (List.mem_cons_self ..)
      have h2 := ha (0x10a0 + 16 * ly, 0x10b0 + 16 * ly) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      have h3 := ha (0x1360, 0x1378) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
      dsimp only at h1 h2 h3
      rw [hsJm_F a (fun r hr => by simp only [List.mem_singleton] at hr; subst hr; dsimp only; omega),
        hsFm a (fun r hr => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl <;> (dsimp only; omega)),
        hsEm_s a (fun r hr => by simp only [List.mem_singleton] at hr; subst hr; dsimp only; omega)]
  have hroJ : RodataAt sJ := hro.of_memEqOutside hsJm_s (fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> omega)
  have hmetaJ := hroJ.htMeta ly hly
  have hsJ_2 : sJ.getReg .x2 = sp192 := (hsJ_x .x2 (by decide)).trans hsp
  have hsJ_27 : sJ.getReg .x27 = DATA_BASE + BitVec.ofNat 64 (128 * ly) := (hsJ_x .x27 (by decide)).trans h27
  -- 7. Header `s1`, `s2 = 0`, `s3 = maxCtr`, skip budget `sp + 168 = SKIP_K` (`66..75`)
  have hstE2 := symRun_reloc hsPostE2Sym hsIndepPostE2 (CodeAt.sub hc.hs 66 10 (by decide)) sJ hsJpc
    (by dsimp only [Result.obligs, Oblig.all, hsPostE2Sym.res, Oblig.holds, Addr.eval, E.eval]
        rw [hsJ_2, hsJ_27]
        exact ⟨bgsAccessValid8 (by rw [hspOff 168 (by omega)]; omega) (by rw [hspOff 168 (by omega)]; omega),
               bgsAccessValid8 (by rw [hmetaOff 56 (by omega)]; omega) (by rw [hmetaOff 56 (by omega)]; omega)⟩)
  set t := hsPostE2Sym.res.st.toState sJ (hsPostE2Sym.res.pc.eval sJ + ((base + 0x108#64) - 0x1000#64))
  have htpc : t.pc = base + 0x130#64 := by
    rw [SymState.toState_pc]; dsimp only [hsPostE2Sym.res, E.eval]
    exact bv_reloc_off base 0x108#64 0x1028#64 0x130#64 (by decide)
  have htpr : RegsPreserved [.x5, .x9, .x18, .x19] sJ t := regsPreserved_of_sym hsPresPostE2 sJ _
  have htm : MemEqOutside [(sp192.toNat + 168, sp192.toNat + 176)] sJ t := by
    apply SymState.memEqOutside; intro kv hkv a ha; dsimp only [hsPostE2Sym.res] at hkv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hkv; subst hkv
    dsimp only [Addr.eval, E.eval]; rw [hsJ_2]; intro heq; subst heq
    rcases ha _ (List.mem_cons_self ..) with h | h <;> (dsimp only at h; rw [hspOff 168 (by omega)] at h; omega)
  have htm_J : ∀ a : Word, a.toNat < 0x2000 → t.getMem a = sJ.getMem a := fun a ha =>
    htm a (fun r hr => by simp only [List.mem_singleton] at hr; subst hr; left; dsimp only; omega)
  refine ⟨_, _, t, (((((((((hstA.trans hstB).trans hstC).trans hjal).trans hstDm).trans hstPC).trans hstG).trans hstD).trans
      hstI).trans hstE1).trans hstE2,
    by dsimp only [hsPostASym.res, hsPostBSym.res, hsPostCSym.res, hsPostDSym.res, hsPostE1Sym.res, hsPostE2Sym.res]; omega,
    by dsimp only [hsPostASym.res, hsPostBSym.res, hsPostCSym.res, hsPostDSym.res, hsPostE1Sym.res, hsPostE2Sym.res]; omega,
    htpc, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- x8
    rw [htpr .x8 (by decide), hsJpr .x8 (by decide), hsIpr .x8 (by decide), hsHpr .x8 (by decide),
      hsGpr .x8 (by decide)]; exact hsF_8
  · -- x9
    rw [SymState.toState_getReg]; dsimp only [hsPostE2Sym.res, RegFile.get, E.eval, BinOp.eval]
    rw [show (4#64 : Word).toNat % 64 = 4 from rfl, show (8#64 : Word).toNat % 64 = 8 from rfl,
      (hsJ_x .x22 (by decide)).trans h22, (hsJ_x .x20 (by decide)).trans h20,
      hsJpr .x28 (by decide), hsIpr .x28 (by decide), hsH_28, hsJ_29, hs2_hdr_eq ly lf hly hlf]
    exact hWotsBaseHdr_build ly lf curL curR hly hlf
  · rw [SymState.toState_getReg]; rfl
  · rw [SymState.toState_getReg]
    dsimp only [hsPostE2Sym.res, RegFile.get, E.eval, Addr.eval]; rw [hsJ_27]; exact hmetaJ.2.2.2.2.2.2.2.1
  · intro r hr
    have h0 : r ∉ [.x5, .x9, .x18, .x19] := by revert hr; cases r <;> decide
    have h1 : r ∉ [.x29] := by revert hr; cases r <;> decide
    have h2 : r ∉ [.x10, .x11, .x12, .x29, .x31] := by revert hr; cases r <;> decide
    have h3 : r ∉ [.x5, .x6, .x28] := by revert hr; cases r <;> decide
    have h4 : r ∉ [.x5, .x6, .x8] := by revert hr; cases r <;> decide
    have h5 : r ∉ callerClob := by revert hr; cases r <;> decide
    rw [htpr r h0, hsJpr r h1, hsIpr r h2, hsHpr r h3, hsGpr r h2, hsFpr r h4, hsEpr_s r h5]
  · intro a ha
    have h4 := ha (sp192.toNat + 152, sp192.toNat + 176) (by simp [hsAuth0PostRange])
    dsimp only at h4
    rw [htm a (fun r hr => by simp only [List.mem_singleton] at hr; subst hr; dsimp only; omega)]
    exact hsJm_s a (fun r hr => ha r (by
      simp only [hsAuth0PostRange, List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
      rcases hr with h | h | h <;> simp [h]))
  · -- auth0
    have hJ : ∀ off : Nat, off ≤ 16 → sJ.getMem (ADDR_AUTH0 + BitVec.ofNat 64 off) = sE.getMem (ADDR_AUTH0 + BitVec.ofNat 64 off) :=
      fun off ho => by
        have hN : (ADDR_AUTH0 + BitVec.ofNat 64 off).toNat = 0x1360 + off := by
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_AUTH0]; omega
        rw [hsJm_F _ (fun r hr => by simp only [List.mem_singleton] at hr; subst hr; rw [hN]; dsimp only; omega),
          hsFm _ (fun r hr => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl | rfl <;> (rw [hN]; dsimp only; omega))]
    have hN : ∀ off : Nat, off ≤ 16 → (ADDR_AUTH0 + BitVec.ofNat 64 off).toNat = 0x1360 + off := fun off ho => by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_AUTH0]; omega
    refine ⟨?_, ?_, ?_⟩
    · rw [htm_J _ (by rw [show (ADDR_AUTH0 : Word).toNat = 0x1360 from rfl]; omega)]
      have := hJ 0 (by omega); rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
      rw [this]; exact hsE_auth.1
    · rw [htm_J _ (by rw [hN 8 (by omega)]; omega), hJ 8 (by omega)]; exact hsE_auth.2.1
    · rw [htm_J _ (by rw [hN 16 (by omega)]; omega), hJ 16 (by omega)]; exact hsE_auth.2.2
  · rw [htm_J _ (by rw [hcr0_n]; omega), hsJm_F _ (fun r hr => by simp only [List.mem_singleton] at hr; subst hr; rw [hcr0_n]; dsimp only; omega)]
    exact hsF_cr.1
  · rw [htm_J _ (by rw [hcr8_n]; omega), hsJm_F _ (fun r hr => by simp only [List.mem_singleton] at hr; subst hr; rw [hcr8_n]; dsimp only; omega)]
    exact hsF_cr.2
  · -- HWotsHbufTail
    have hI_F : ∀ off : Nat, 16 ≤ off → off < 32 →
        sI.getMem (ADDR_HBUF + BitVec.ofNat 64 off) = sG.getMem (ADDR_HBUF + BitVec.ofNat 64 off) := fun off h1 h2 => by
      rw [hsIm _ (fun r hr => by simp only [List.mem_singleton] at hr; subst hr; left; dsimp only; rw [hHb off (by omega), hHbN32]; omega), hsHm]
    have hJ_I : ∀ off : Nat, off < 48 →
        sJ.getMem (ADDR_HBUF + BitVec.ofNat 64 off) = sI.getMem (ADDR_HBUF + BitVec.ofNat 64 off) := fun off h1 =>
      hsJm _ (fun r hr => by simp only [List.mem_singleton] at hr; subst hr; left; dsimp only; rw [hHb off (by omega)]; omega)
    have ht_J : ∀ off : Nat, off ≤ 56 → t.getMem (ADDR_HBUF + BitVec.ofNat 64 off) = sJ.getMem (ADDR_HBUF + BitVec.ofNat 64 off) :=
      fun off ho => htm_J _ (by rw [hHb off ho]; omega)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [ht_J 8 (by omega), hJ_I 8 (by omega),
        hsIm _ (fun r hr => by simp only [List.mem_singleton] at hr; subst hr; left; dsimp only; rw [hHb 8 (by omega), hHbN32]; omega), hsHm,
        hsGm _ (fun r hr => by simp only [List.mem_singleton] at hr; subst hr; left; dsimp only; rw [hHb 8 (by omega), hHbN16]; omega)]
      exact hsF_tree
    · rw [ht_J 16 (by omega), hJ_I 16 (by omega), hI_F 16 (by omega) (by omega)]
      exact hsG0
    · rw [ht_J 24 (by omega), hJ_I 24 (by omega), hI_F 24 (by omega) (by omega)]
      rw [show (ADDR_HBUF + BitVec.ofNat 64 24) = ADDR_HBUF + 16#64 + 8#64 by rw [BitVec.add_assoc]; rfl]; exact hsG8
    · rw [ht_J 32 (by omega), hJ_I 32 (by omega)]
      exact hsI0
    · rw [ht_J 40 (by omega), hJ_I 40 (by omega)]
      rw [show (ADDR_HBUF + BitVec.ofNat 64 40) = ADDR_HBUF + 32#64 + 8#64 by rw [BitVec.add_assoc]; rfl]; exact hsI8
    · rw [ht_J 48 (by omega)]; exact hsJ_z48
    · rw [ht_J 56 (by omega)]; exact hsJ_z56
  · rw [SymState.toState_getMem]; dsimp only [hsPostE2Sym.res]
    rw [sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval]; rw [hsJ_2])]
    rfl

/-! ### Part 2: `hs_auth0_prep_spec` (`21..99`, `SimRun`) -/

def hsAuth0PrepRange (ly : Nat) (sp192 : Word) : List (Nat × Nat) :=
  [(0x1000, 0x1060), (0x10a0 + 16 * ly, 0x10b0 + 16 * ly), (0x1360, 0x1378),
   (0x1600, 0x1780), (sp192.toNat - 128, sp192.toNat), (sp192.toNat + 152, sp192.toNat + 176)]

def hsAuth0Clob : List Reg :=
  .x8 :: .x9 :: .x18 :: .x19 :: .x21 :: .x22 :: .x23 :: .x24 :: .x25 :: .x26 :: .x27 :: callerClob

private theorem hs_metaAddr (ly : Nat) (hly : ly < 4) :
    (BitVec.ofNat 64 ly <<< 7) + 0xfff700#64 = DATA_BASE + BitVec.ofNat 64 (128 * ly) := by
  rcases (show ly = 0 ∨ ly = 1 ∨ ly = 2 ∨ ly = 3 by omega) with rfl | rfl | rfl | rfl <;> decide

private theorem hs_meta16 (ly : Nat) (hly : ly < 4) :
    (BitVec.ofNat 64 ly <<< 7) + 0xfff710#64 = DATA_BASE + BitVec.ofNat 64 (128 * ly) + 16#64 := by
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

private theorem hs_leafBnd (ly : Nat) (hly : ly < 3) :
    htL ly * (379 + 19 * (htW ly - 1)) ≤ 31900 ∧
    htL ly * (379 + (21 + ORACLE_QUERY_RISCV_CYCLES) * (htW ly - 1)) ≤ 200860 := by
  rcases (show ly = 0 ∨ ly = 1 ∨ ly = 2 by omega) with rfl | rfl | rfl <;> decide

private theorem hs_W_dec (ly : Nat) (hly : ly < 4) :
    BitVec.ofNat 64 (htW ly) + 0xffffffffffffffff#64 = BitVec.ofNat 64 (htW ly - 1) := by
  rcases (show ly = 0 ∨ ly = 1 ∨ ly = 2 ∨ ly = 3 by omega) with rfl | rfl | rfl | rfl <;> decide

private theorem hs_prep0A_spec {image : Image} (hc : HtSign2Code image)
    (gd : GoodDigest) (carry : Word) (ly : Nat) (hly : ly < 4)
    (s : MachineState) (hpc : s.pc = SG_PC_ht_sign + 0x2c#64)
    (hro : RodataAt s) (hgd : DecodedHMsgAt s gd carry)
    (h27 : s.getReg .x27 + 128#64 = DATA_BASE + BitVec.ofNat 64 (128 * ly)) :
    ∃ s1a, Steps image s 7 7 s1a ∧
      s1a.pc = SG_PC_ht_sign + 0x48#64 ∧
      s1a.getReg .x5 = 0x1000#64 ∧
      s1a.getReg .x21 = BitVec.ofNat 64 (htTree ly gd.posNat) ∧
      s1a.getReg .x27 = DATA_BASE + BitVec.ofNat 64 (128 * ly) ∧
      RegsPreserved [.x5, .x6, .x7, .x21, .x27, .x28] s s1a ∧
      (∀ a, s1a.getMem a = s.getMem a) := by
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  have hroLo : RODATA_LO = 0xfff700 := rfl
  set base := SG_PC_ht_sign
  set tree := htTree ly gd.posNat
  have hposLt : gd.posNat < 2 ^ 38 := gd_posNat_lt gd
  have h27_16 : s.getReg .x27 + 144#64 = DATA_BASE + BitVec.ofNat 64 (128 * ly) + 16#64 := by
    rw [show (144#64 : Word) = 128#64 + 16#64 from rfl, ← BitVec.add_assoc, h27]
  have hstA := symRun_reloc hsPrep0ASym hsIndepPrep0A (CodeAt.sub hc.hs 11 7 (by decide)) s hpc
    (by dsimp only [Result.obligs, Oblig.all, hsPrep0ASym.res, Oblig.holds, Addr.eval, E.eval, BinOp.eval]
        rw [h27_16, h27]
        refine ⟨bgsAccessValid8 (by rw [hs_metaN ly hly 16 (by omega)]; omega) (by rw [hs_metaN ly hly 16 (by omega)]; omega),
                bgsAccessValid8 (by have := hs_metaN ly hly 0 (by omega); simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero, Nat.add_zero] at this; omega)
                                (by have := hs_metaN ly hly 0 (by omega); simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero, Nat.add_zero] at this; omega)⟩)
  set s1a := hsPrep0ASym.res.st.toState s (hsPrep0ASym.res.pc.eval s + ((base + 0x2c#64) - 0x1000#64))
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
    exact bv_reloc_off base 0x2c#64 0x101c#64 0x48#64 (by decide)
  · rw [SymState.toState_getReg]; rfl
  · have hmeta := hro.htMeta ly hly
    rw [SymState.toState_getReg]; dsimp only [hsPrep0ASym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval]
    rw [h27_16, h27, show (0x10e0#64 : Word) = ADDR_POS from rfl, hgd.1, hmeta.1, hmeta.2.2.1]; exact htree_eq
  · rw [SymState.toState_getReg]; dsimp only [hsPrep0ASym.res, RegFile.get, E.eval, BinOp.eval]
    exact h27

private theorem hs_prep0_spec {image : Image} (hc : HtSign2Code image)
    (gd : GoodDigest) (carry : Word) (ly : Nat) (hly : ly < 4)
    (s : MachineState) (hpc : s.pc = SG_PC_ht_sign + 0x2c#64)
    (hro : RodataAt s) (hgd : DecodedHMsgAt s gd carry)
    (h20 : s.getReg .x20 = BitVec.ofNat 64 ly)
    (h27 : s.getReg .x27 + 128#64 = DATA_BASE + BitVec.ofNat 64 (128 * ly)) :
    ∃ s1, Steps image s 17 17 s1 ∧
      s1.pc = (if ly = 3 then SG_PC_ht_sign + 0x70#64 else SG_PC_ht_sign + 0x90#64) ∧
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
  have hroLo : RODATA_LO = 0xfff700 := rfl
  set base := SG_PC_ht_sign
  set lf := gd.htLeafAt ly
  have hlfLt : lf < htN ly := gd_htLeafAt_lt gd hly
  have hN_le : htN ly ≤ 992 := by rcases (show ly = 0 ∨ ly = 1 ∨ ly = 2 ∨ ly = 3 by omega) with rfl | rfl | rfl | rfl <;> decide
  obtain ⟨s1a, hstA, hs1apc, hs1a_5, hs1a_21, hs1a_27, hs1apr, hs1am⟩ :=
    hs_prep0A_spec hc gd carry ly hly s hpc hro hgd h27
  have hs1a_20 : s1a.getReg .x20 = BitVec.ofNat 64 ly := (hs1apr .x20 (by simp)).trans h20
  have hstB := symRun_reloc hsPrep0BSym hsIndepPrep0B (CodeAt.sub hc.hs 18 10 (by decide)) s1a hs1apc
    (by dsimp only [Result.obligs, Oblig.all, hsPrep0BSym.res, Oblig.holds, Addr.eval, E.eval, BinOp.eval]
        rw [sg_sh_3, hs1a_5, hs1a_20, hs1a_27, hs_posLf ly hly]
        refine ⟨bgsAccessValid8 (by rw [hs_metaN ly hly 32 (by omega)]; omega) (by rw [hs_metaN ly hly 32 (by omega)]; omega),
                bgsAccessValid8 (by rw [hs_metaN ly hly 24 (by omega)]; omega) (by rw [hs_metaN ly hly 24 (by omega)]; omega),
                bgsAccessValid8 (by rw [hs_metaN ly hly 8 (by omega)]; omega) (by rw [hs_metaN ly hly 8 (by omega)]; omega),
                bgsAccessValid8 (by rw [hs_posLfN ly hly]; omega) (by rw [hs_posLfN ly hly]; omega)⟩)
  set s1 := hsPrep0BSym.res.st.toState s1a (hsPrep0BSym.res.pc.eval s1a + ((base + 0x48#64) - 0x1000#64))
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
      dsimp only [E.eval]; exact bv_reloc_off base 0x48#64 0x1028#64 0x70#64 (by decide)
    · rw [if_neg hly3, SymState.toState_pc]; dsimp only [hsPrep0BSym.res]
      have hne3 : BitVec.ofNat 64 ly ≠ 3#64 := by
        intro h; have := congrArg BitVec.toNat h
        rw [bv_ofNat_toNat_of_lt (by omega), show (3#64 : Word).toNat = 3 from rfl] at this; exact hly3 this
      rw [sgEval_ite_true (by dsimp only [CmpOp.eval, E.eval]; rw [hs1a_20]; simp [hne3])]
      dsimp only [E.eval]; exact bv_reloc_off base 0x48#64 0x1048#64 0x90#64 (by decide)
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

private theorem hs_auth0_l3_step {image : Image} (hc : HtSign2Code image)
    (l3Heap : L3Heap) (lf : Nat) (hlf : lf < 512)
    (s1 : MachineState) (hpc : s1.pc = SG_PC_ht_sign + 0x70#64)
    (hl3 : L3HeapInMem s1 l3Heap) (h23 : s1.getReg .x23 = BitVec.ofNat 64 (lf ^^^ 1)) :
    ∃ s3, Steps image s1 8 8 s3 ∧
      s3.pc = SG_PC_ht_sign + 0xac#64 ∧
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
  have hstL3 := symRun_reloc hsAuthL3Sym hsIndepAuthL3 (CodeAt.sub hc.hs 28 7 (by decide)) s1 hpc
    (by dsimp only [Result.obligs, Oblig.all, hsAuthL3Sym.res, Oblig.holds, Addr.eval, E.eval, BinOp.eval]
        rw [sg_sh_5, h23, hl3Addr 16 (by omega), hl3Addr 8 (by omega), hl3Addr0]
        refine ⟨bgsAccessValid8 (by rw [hl3N 16 (by omega)]; omega) (by rw [hl3N 16 (by omega)]; omega),
                bgsAccessValid8 (by rw [hl3N 8 (by omega)]; omega) (by rw [hl3N 8 (by omega)]; omega),
                bgsAccessValid8 (by have := hl3N 0 (by omega); rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, Nat.add_zero] at this; omega)
                                (by have := hl3N 0 (by omega); rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, Nat.add_zero] at this; omega)⟩)
  set s2 := hsAuthL3Sym.res.st.toState s1 (hsAuthL3Sym.res.pc.eval s1 + ((base + 0x70#64) - 0x1000#64))
  have hs2pc : s2.pc = base + 0x8c#64 := by
    rw [SymState.toState_pc]; dsimp only [hsAuthL3Sym.res, E.eval]
    exact bv_reloc_off base 0x70#64 0x101c#64 0x8c#64 (by decide)
  have hj := Steps.of_j (by rw [CodeAt.fetch_at hc.hs 35 0x0200006f#32 rfl s2 (by rw [hs2pc])]; rfl)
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

private theorem hs_auth0_leaf_arg {image : Image} (hc : HtSign2Code image)
    (s1 : MachineState) (hpc : s1.pc = SG_PC_ht_sign + 0x90#64) :
    ∃ s3, Steps image s1 7 7 s3 ∧
      s3.pc = SG_PC_hout_nodem + 0x138#64 ∧
      s3.getReg .x1 = SG_PC_ht_sign + 0xac#64 ∧
      s3.getReg .x10 = s1.getReg .x20 ∧ s3.getReg .x11 = s1.getReg .x21 ∧
      s3.getReg .x12 = s1.getReg .x23 ∧ s3.getReg .x13 = 0#64 ∧
      s3.getReg .x14 = s1.getReg .x25 ∧ s3.getReg .x15 = s1.getReg .x26 ∧
      RegsPreserved [.x1, .x10, .x11, .x12, .x13, .x14, .x15] s1 s3 ∧
      (∀ a, s3.getMem a = s1.getMem a) := by
  set base := SG_PC_ht_sign
  have hstArg := symRun_reloc hsAuthLeafSym hsIndepAuthLeaf (CodeAt.sub hc.hs 36 6 (by decide)) s1 hpc (by trivial)
  set s2 := hsAuthLeafSym.res.st.toState s1 (hsAuthLeafSym.res.pc.eval s1 + ((base + 0x90#64) - 0x1000#64))
  have hs2pc : s2.pc = base + 0xa8#64 := by
    rw [SymState.toState_pc]; dsimp only [hsAuthLeafSym.res, E.eval]
    exact bv_reloc_off base 0x90#64 0x1018#64 0xa8#64 (by decide)
  have hjal := sg_jal hc.hs 42 0xbddfe0ef#32 0x1febdc#21 rfl rfl s2 hs2pc
  set s3 := (s2.setReg .x1 (s2.pc + 4#64)).setPC (s2.pc + signExtend21 0x1febdc#21)
  have hs2pr := regsPreserved_of_sym hsPresAuthLeaf s1 (hsAuthLeafSym.res.pc.eval s1 + ((base + 0x90#64) - 0x1000#64))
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

theorem hs_auth0_prep_spec {image : Image} (hc : HtSign2Code image)
    (skSeed : BitVec 128) (l3Heap : L3Heap) (gd : GoodDigest) (carry : Word)
    (ly : Nat) (curL curR : Node) (sp192 : Word)
    (hly : ly < 4)
    (hL3Lt : ∀ j < 512, ((l3Heap.level 0).getD j 0).toNat < 2 ^ 128)
    (hsp8 : sp192.toNat % 8 = 0) (hspLo : 0x100000 + 128 ≤ sp192.toNat) (hspHi : sp192.toNat + 192 ≤ RODATA_LO)
    (s : MachineState)
    (hpc : s.pc = SG_PC_ht_sign + 0x2c#64)
    (hro : RodataAt s)
    (hsk : SkSeedInMem s skSeed)
    (hl3 : L3HeapInMem s l3Heap)
    (hgd : DecodedHMsgAt s gd carry)
    (hsp : s.getReg .x2 = sp192)
    (h20 : s.getReg .x20 = BitVec.ofNat 64 ly)
    (h27 : s.getReg .x27 + 128#64 = DATA_BASE + BitVec.ofNat 64 (128 * ly))
    (hcurL : s.getMem (sp192 + 104#64) = nodeLo0 curL ∧ s.getMem (sp192 + 112#64) = nodeLo1 curL ∧
             s.getMem (sp192 + 120#64) = BitVec.ofNat 64 (nodeHiBit curL))
    (hcurR : s.getMem (sp192 + 128#64) = nodeLo0 curR ∧ s.getMem (sp192 + 136#64) = nodeLo1 curR ∧
             s.getMem (sp192 + 144#64) = BitVec.ofNat 64 (nodeHiBit curR)) :
    let tree := htTree ly gd.posNat
    let lf := gd.htLeafAt ly
    let sib := lf ^^^ 1
    SimRun image s
      (if ly = 3 then pure (l3Heap.auth0 lf)
       else do let (raw, _) ← htLeafM skSeed ly tree sib none; pure (merkleNodeOf (htLeafExtra ly) raw))
      34000
      (fun t auth0 c =>
        let (a0Rem, targetT) := auth0Strip ly auth0
        t.pc = SG_PC_ht_sign + 0x130#64 ∧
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
        t.getMem (sp192 + 168#64) = BitVec.ofNat 64 WotsSkip.SKIP_K ∧
        c.steps ≤ 34000 ∧
        c.cycles ≤ 222600) := by
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  have hroLo : RODATA_LO = 0xfff700 := rfl
  set base := SG_PC_ht_sign
  set tree := htTree ly gd.posNat
  set lf := gd.htLeafAt ly
  set sib := lf ^^^ 1
  have hlfLt : lf < htN ly := gd_htLeafAt_lt gd hly
  have hN_le : htN ly ≤ 992 := by rcases (show ly = 0 ∨ ly = 1 ∨ ly = 2 ∨ ly = 3 by omega) with rfl | rfl | rfl | rfl <;> decide
  have hlf1024 : lf < 1024 := by omega
  have hsibLt : sib < htN ly := gd_sib_lt gd hly
  obtain ⟨s1, hstP0, hs1pc, hs1_21, hs1_22, hs1_23, hs1_24, hs1_25, hs1_26, hs1_27, hs1pr, hs1m⟩ :=
    hs_prep0_spec hc gd carry ly hly s hpc hro hgd h20 h27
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
      htAuth0, htCr0, htCr8, htTail, ht160⟩ :=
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
        · exact ha (sp192.toNat + 152, sp192.toNat + 176) (by simp [hsAuth0PrepRange])), hs3m a]
    refine ⟨htpc, hauthLt, ht8, ht9, ht18, ht19,
      (htpr3 .x21 (by decide)).trans ((hs3pr1 .x21 (by simp)).trans hs1_21),
      (htpr3 .x22 (by decide)).trans ((hs3pr1 .x22 (by simp)).trans hs1_22),
      (htpr3 .x23 (by decide)).trans ((hs3pr1 .x23 (by simp)).trans hs1_23),
      (htpr3 .x24 (by decide)).trans ((hs3pr1 .x24 (by simp)).trans hs1_24),
      (htpr3 .x25 (by decide)).trans ((hs3pr1 .x25 (by simp)).trans hs1_25),
      (htpr3 .x26 (by decide)).trans ((hs3pr1 .x26 (by simp)).trans hs1_26),
      (htpr3 .x27 (by decide)).trans ((hs3pr1 .x27 (by simp)).trans hs1_27),
      ?_, htm_s, htAuth0, htCr0, htCr8, htTail, ht160, by dsimp only; omega, by dsimp only; omega⟩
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
    have hW_le : htW ly - 1 ≤ 64 := by
      rcases (show ly = 0 ∨ ly = 1 ∨ ly = 2 ∨ ly = 3 by omega) with rfl | rfl | rfl | rfl <;> decide
    obtain ⟨hLs, hLc⟩ := hs_leafBnd ly (by omega)
    have hO : ORACLE_QUERY_RISCV_CYCLES = 130 := rfl
    have hspOff : ∀ off : Nat, off ≤ 168 → (sp192 + BitVec.ofNat 64 off).toNat = sp192.toNat + off := fun off ho => by
      rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    have hbind := hrunL.bind
      (ideal₂ := fun p => pure (merkleNodeOf (htLeafExtra ly) p.1))
      (m₂ := 716)
      (P₂ := fun _ p _ t auth0 c2 =>
        auth0 = merkleNodeOf (htLeafExtra ly) p.1 ∧
        let (a0Rem, targetT) := auth0Strip ly auth0
        t.pc = base + 0x130#64 ∧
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
        t.getMem (sp192 + 168#64) = BitVec.ofNat 64 WotsSkip.SKIP_K ∧
        c2.steps ≤ 716 ∧ c2.cycles ≤ 716)
      (fun s4 p _ hP4 _ => by
        obtain ⟨c4', ⟨hs4pc, h4_10, h4_11, h4_12, _, _, hs4pr3, hs4m3, _, _, _, _⟩, _, rfl⟩ := hP4
        have hs4pc' : s4.pc = base + 0xac#64 := by rw [hs4pc, hs3_ra]; decide
        have hs4m_s : MemEqOutside (htlRange sp192 false) s s4 := fun a ha => (hs4m3 a ha).trans (hs3m a)
        have hs4_r : ∀ r, r ∉ callerClob → s4.getReg r = s1.getReg r := fun r hr => by
          have h2 : r ∉ [.x1, .x10, .x11, .x12, .x13, .x14, .x15] := by revert hr; cases r <;> decide
          rw [hs4pr3 r hr, hs3pr1 r h2]
        have hs4_cur : ∀ off : Nat, 104 ≤ off → off ≤ 144 → s4.getMem (sp192 + BitVec.ofNat 64 off) = s.getMem (sp192 + BitVec.ofNat 64 off) :=
          fun off h1 h2 => hs4m_s _ (fun r hr => by
            simp only [htlRange, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl | rfl | rfl <;> (right; rw [hspOff off (by omega)]; omega))
        have hauthLt : (merkleNodeOf (htLeafExtra ly) p.1).toNat < 2 ^ 128 := merkleNodeOf_lt128 _ p.1
        obtain ⟨stP, cycP, t, hstPost, hstPLe, hcycPLe, htpc, ht8, ht9, ht18, ht19, htpr4, htm4,
          htAuth0, htCr0, htCr8, htTail, ht160⟩ :=
          hs_auth0_post_spec hc ly tree lf (merkleNodeOf (htLeafExtra ly) p.1) curL curR sp192 hly hlf1024 hauthLt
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
        refine (SimRun.of_steps_val (merkleNodeOf (htLeafExtra ly) p.1) hstPost).conseq hstPLe ?_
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
            · exact ⟨(sp192.toNat + 152, sp192.toNat + 176), List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))), le_rfl, le_rfl⟩))
        refine ⟨rfl, htpc, hauthLt, ht8, ht9, ht18, ht19,
          (htpr4 .x21 (by decide)).trans ((hs4_r .x21 (by decide)).trans hs1_21),
          (htpr4 .x22 (by decide)).trans ((hs4_r .x22 (by decide)).trans hs1_22),
          (htpr4 .x23 (by decide)).trans ((hs4_r .x23 (by decide)).trans hs1_23),
          (htpr4 .x24 (by decide)).trans ((hs4_r .x24 (by decide)).trans hs1_24),
          (htpr4 .x25 (by decide)).trans ((hs4_r .x25 (by decide)).trans hs1_25),
          (htpr4 .x26 (by decide)).trans ((hs4_r .x26 (by decide)).trans hs1_26),
          (htpr4 .x27 (by decide)).trans ((hs4_r .x27 (by decide)).trans hs1_27),
          ?_, htm_s, htAuth0, htCr0, htCr8, htTail, ht160, hstPLe, hcycPLe⟩
        intro r hr
        have h1 : r ∉ (.x8 :: .x9 :: .x18 :: .x19 :: callerClob) := by revert hr; cases r <;> decide
        have h2 : r ∉ callerClob := by revert hr; cases r <;> decide
        have h3 : r ∉ [.x5, .x6, .x7, .x21, .x22, .x23, .x24, .x25, .x26, .x27, .x28] := by revert hr; cases r <;> decide
        rw [htpr4 r h1, hs4_r r h2, hs1pr r h3])
    apply hbind.conseq
    · omega
    · rintro t auth0 c ⟨_, p, c1, c2, ⟨c1', ⟨_, _, _, _, _, _, _, _, hst1, hcyc1, _, _⟩, _, rfl⟩, _,
        ⟨_, htpc, hauthLt, ht8, ht9, ht18, ht19, ht21, ht22, ht23, ht24, ht25, ht26, ht27,
         htpr, htm, htAuth0, htCr0, htCr8, htTail, ht160, hst2, hcyc2⟩, _, rfl⟩ _
      have he := Nat.mul_le_mul_right ORACLE_QUERY_RISCV_CYCLES (Nat.add_le_add_left (HtPadLeafProof.htLeafExtra_le ly) 8)
      exact ⟨htpc, hauthLt, ht8, ht9, ht18, ht19, ht21, ht22, ht23, ht24, ht25, ht26, ht27,
        htpr, htm, htAuth0, htCr0, htCr8, htTail, ht160,
        by dsimp only [ExecCost.add] at *; omega,
        by dsimp only [ExecCost.add] at *; omega⟩

end ShrincsGolfCandidate.M167_2832.Machine.SgHs2Auth0
