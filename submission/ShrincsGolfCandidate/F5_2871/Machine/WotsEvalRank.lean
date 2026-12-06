import ShrincsGolfCandidate.F5_2871.Machine.CommonHelpers
import ShrincsGolfCandidate.F5_2871.Machine.WotsRankCode

/-!
# F5_2871 a1 (n2868, n2850: all four layers): the rank path of `wots_eval_digest` (`WotsEvalRank.lean`)

`WOTS_RANK_CODE` (102 words, position-independent, word 0 of `WOTS_EVAL_BLOCK`, right before tt's
`UNRANKL_CODE`, which therefore starts at word 102). Entered with `a0 = l`, `a1 = checkTarget`, `a2 = target` and
the digest answer at `ADDR_HOUT`:

```
[0..10]   merkleWords: t3 = lo, t4 = hi (dadon's Radix-19 11-word prefix)
[11..13]  t5 = 2 ; bltu a0, t5 -> [31] ; bne a0, t5 -> [48]
[14..30]  layer 2: a5 = T = 40393, a6 = N lo, a7 = N hi ; j [64]
[31..47]  layers 0·1: a5 = T = 46611, a6 = N lo, a7 = N hi ; j [64]
[48..63]  layer 3: a5 = T = 33093, a6 = N lo, a7 = N hi
[64..79]  v = lo + 2^64 hi: a3 = (v / T) / 2^64, a4 = (v / T) % 2^64, t6 = v % T ; bltu a3, a7 -> [82]
[80..81]  bne a3, a7 -> FAIL ; bgeu a4, a6 -> FAIL                (r < N, 128-bit)
[82..83]  beq a1, zero -> [84] ; bne t6, a2 -> FAIL               (target test)
[84..91]  save s0, ra, a2, c at 0x15e0..0x15f8 ; a1 = r lo ; a2 = r hi ; jal ra, wots_unrank (word 102)
[92..98]  restore s0, ra, a2 ; a1 = c ; a0 = 1 ; ret
[99..101] FAIL: a0 = 0 ; a1 = 0 ; ret
```

`wotsEvalRank_spec` is stated against an abstract unranker contract `hunr` (mver's `wotsUnrank_spec`, frozen_a1 §5),
an abstract memory precondition `Pre` (`DpTablesAt`) and an abstract digit predicate `Dig` (the digits at
`ADDR_WOTS_DIG`), so it builds independently of `Machine/UnrankL.lean`.
-/

namespace ShrincsGolfCandidate.F5_2871.Machine.WotsEvalRank

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 BigOperators
open ShrincsGolfCandidate.F5_2871.Requests
open ShrincsGolfCandidate.F5_2871.Digits
open ShrincsGolfCandidate.F5_2871.Machine.Rv
open ShrincsGolfCandidate.F5_2871.Machine.Images
open ShrincsGolfCandidate.F5_2871.Machine.AutoLayout
open ShrincsGolfCandidate.F5_2871.Machine.Base
open ShrincsGolfCandidate.F5_2871.Machine.CommonSub
open ShrincsGolfCandidate.F5_2871.Machine.WotsRankCode

set_option maxRecDepth 8000
set_option exponentiation.threshold 4096
set_option linter.unusedSimpArgs false

/-! ### Code and constants -/

theorem WOTS_RANK_CODE_length : WOTS_RANK_CODE.length = 102 := rfl

/-- Rank-decode carry modulus (`htT` in DigitsCarry; n2850: every layer). -/
def rankT (l : Fin 4) : Nat := if l.val < 2 then 46611 else if l.val = 2 then 40393 else 33093

theorem rankT_cases (l : Fin 4) : rankT l = 46611 ∨ rankT l = 40393 ∨ rankT l = 33093 := by
  unfold rankT; split
  · exact Or.inl rfl
  · split
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)

/-- `wots_eval_digest`'s clobbers (= `wotsEvalClob` of WotsEvalProof, which imports this file). -/
def rankEvalClob : List Reg :=
  [.x5, .x6, .x7, .x10, .x11, .x13, .x14, .x15, .x16, .x17, .x28, .x29, .x30, .x31]

/-- Clobbers of `wots_unrank` (frozen_a1 §5, `wotsUnrankClob`). -/
def rankUnrankClob : List Reg :=
  [.x1, .x5, .x6, .x7, .x8, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x28, .x29, .x30, .x31]

/-- The digest value `lo + 2^64·hi` (`rankV` in DigitsCarry). -/
def rankVal (lo hi : BitVec 64) : Nat := lo.toNat + 2 ^ 64 * hi.toNat

/-- Rank-path acceptance. -/
def rankAcc (l : Fin 4) (lo hi : BitVec 64) (checkTarget : Bool) (target : Nat) : Bool :=
  decide (rankVal lo hi / rankT l < layerCount l) && (!checkTarget || decide (rankVal lo hi % rankT l = target))

/-! ### Basic blocks -/

private def rkBlkA : List (BitVec 32) := WOTS_RANK_CODE.take 13
private def rkBlkB : List (BitVec 32) := (WOTS_RANK_CODE.drop 13).take 1
private def rkBlkL2 : List (BitVec 32) := (WOTS_RANK_CODE.drop 14).take 17
private def rkBlkL01 : List (BitVec 32) := (WOTS_RANK_CODE.drop 31).take 17
private def rkBlkL3 : List (BitVec 32) := (WOTS_RANK_CODE.drop 48).take 16
private def rkBlkDiv : List (BitVec 32) := (WOTS_RANK_CODE.drop 64).take 16
private def rkBlkC2 : List (BitVec 32) := (WOTS_RANK_CODE.drop 80).take 1
private def rkBlkC3 : List (BitVec 32) := (WOTS_RANK_CODE.drop 81).take 1
private def rkBlkOk : List (BitVec 32) := (WOTS_RANK_CODE.drop 82).take 1
private def rkBlkTg : List (BitVec 32) := (WOTS_RANK_CODE.drop 83).take 1
private def rkBlkAcc : List (BitVec 32) := (WOTS_RANK_CODE.drop 84).take 7
private def rkBlkPost : List (BitVec 32) := (WOTS_RANK_CODE.drop 92).take 6
private def rkBlkFail : List (BitVec 32) := (WOTS_RANK_CODE.drop 99).take 2

shrincs_block rkSymA := symRun {} rkBlkA 0x1000#64 20
shrincs_block rkSymB := symRun {} rkBlkB 0x1000#64 4
shrincs_block rkSymL2 := symRun {} rkBlkL2 0x1000#64 20
shrincs_block rkSymL01 := symRun {} rkBlkL01 0x1000#64 20
shrincs_block rkSymL3 := symRun {} rkBlkL3 0x1000#64 20
shrincs_block rkSymDiv := symRun {} rkBlkDiv 0x1000#64 20
shrincs_block rkSymC2 := symRun {} rkBlkC2 0x1000#64 4
shrincs_block rkSymC3 := symRun {} rkBlkC3 0x1000#64 4
shrincs_block rkSymOk := symRun {} rkBlkOk 0x1000#64 4
shrincs_block rkSymTg := symRun {} rkBlkTg 0x1000#64 4
shrincs_block rkSymAcc := symRun {} rkBlkAcc 0x1000#64 10
shrincs_block rkSymPost := symRun {} rkBlkPost 0x1000#64 8
shrincs_block rkSymFail := symRun {} rkBlkFail 0x1000#64 4

private theorem rkIndepA : allPcIndep rkBlkA = true := by decide
private theorem rkIndepB : allPcIndep rkBlkB = true := by decide
private theorem rkIndepL2 : allPcIndep rkBlkL2 = true := by decide
private theorem rkIndepL01 : allPcIndep rkBlkL01 = true := by decide
private theorem rkIndepL3 : allPcIndep rkBlkL3 = true := by decide
private theorem rkIndepDiv : allPcIndep rkBlkDiv = true := by decide
private theorem rkIndepC2 : allPcIndep rkBlkC2 = true := by decide
private theorem rkIndepC3 : allPcIndep rkBlkC3 = true := by decide
private theorem rkIndepOk : allPcIndep rkBlkOk = true := by decide
private theorem rkIndepTg : allPcIndep rkBlkTg = true := by decide
private theorem rkIndepAcc : allPcIndep rkBlkAcc = true := by decide
private theorem rkIndepPost : allPcIndep rkBlkPost = true := by decide
private theorem rkIndepFail : allPcIndep rkBlkFail = true := by decide

private theorem rkMemNilA : rkSymA.res.st.mem = [] := rfl
private theorem rkMemNilB : rkSymB.res.st.mem = [] := rfl
private theorem rkMemNilL2 : rkSymL2.res.st.mem = [] := rfl
private theorem rkMemNilL01 : rkSymL01.res.st.mem = [] := rfl
private theorem rkMemNilL3 : rkSymL3.res.st.mem = [] := rfl
private theorem rkMemNilDiv : rkSymDiv.res.st.mem = [] := rfl
private theorem rkMemNilC2 : rkSymC2.res.st.mem = [] := rfl
private theorem rkMemNilC3 : rkSymC3.res.st.mem = [] := rfl
private theorem rkMemNilOk : rkSymOk.res.st.mem = [] := rfl
private theorem rkMemNilTg : rkSymTg.res.st.mem = [] := rfl
private theorem rkMemNilPost : rkSymPost.res.st.mem = [] := rfl
private theorem rkMemNilFail : rkSymFail.res.st.mem = [] := rfl

/-! ### Arithmetic -/

/-- The three-step 32-bit-chunk division of `v = lo + 2^64·hi` by `T < 2^16`. -/
private theorem rank_chain (T : Nat) (hT : T = 46611 ∨ T = 40393 ∨ T = 33093) (lo hi : Nat) (hlo : lo < 2 ^ 64)
    (hhi : hi < 2 ^ 64) :
    hi % T * 2 ^ 32 + lo / 2 ^ 32 < 2 ^ 64 ∧
    (hi % T * 2 ^ 32 + lo / 2 ^ 32) / T < 2 ^ 32 ∧
    (hi % T * 2 ^ 32 + lo / 2 ^ 32) % T * 2 ^ 32 + lo % 2 ^ 32 < 2 ^ 64 ∧
    ((hi % T * 2 ^ 32 + lo / 2 ^ 32) % T * 2 ^ 32 + lo % 2 ^ 32) / T < 2 ^ 32 ∧
    (lo + 2 ^ 64 * hi) % T = ((hi % T * 2 ^ 32 + lo / 2 ^ 32) % T * 2 ^ 32 + lo % 2 ^ 32) % T ∧
    (lo + 2 ^ 64 * hi) / T / 2 ^ 64 = hi / T ∧
    (lo + 2 ^ 64 * hi) / T % 2 ^ 64 =
      (hi % T * 2 ^ 32 + lo / 2 ^ 32) / T * 2 ^ 32 +
        ((hi % T * 2 ^ 32 + lo / 2 ^ 32) % T * 2 ^ 32 + lo % 2 ^ 32) / T := by
  have h32 : (2 : Nat) ^ 32 = 4294967296 := by norm_num
  have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := by norm_num
  rw [h32, h64] at *
  rcases hT with rfl | rfl | rfl <;> omega

private theorem rank_lt_iff (qh rlo Nn : Nat) (hrlo : rlo < 2 ^ 64) :
    qh * 2 ^ 64 + rlo < Nn ↔ (qh < Nn / 2 ^ 64 ∨ (qh = Nn / 2 ^ 64 ∧ rlo < Nn % 2 ^ 64)) := by
  have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := by norm_num
  rw [h64] at *
  omega

private theorem bv_ushr32_eq (b : Word) : b >>> 32 = BitVec.ofNat 64 (b.toNat / 2 ^ 32) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.div_le_self _ _) b.isLt)]

private theorem bv_lo32_eq (b : Word) : (b <<< 32) >>> 32 = BitVec.ofNat 64 (b.toNat % 2 ^ 32) := by
  apply BitVec.eq_of_toNat_eq
  rw [bv_shl_shr_toNat b 32 (by decide), BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (lt_trans (Nat.mod_lt _ (by decide)) (by decide))]

/-- `(a << 32) | b` for `a < 2^32`, `b < 2^32`. -/
private theorem bv_shl32_or (a b : Nat) (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    (BitVec.ofNat 64 a <<< 32) ||| BitVec.ofNat 64 b = BitVec.ofNat 64 (a * 2 ^ 32 + b) := by
  rw [BitVec.or_comm, bv_or_shift_eq_add hb (by decide) (by
    have : a * 2 ^ 32 < 2 ^ 32 * 2 ^ 32 := Nat.mul_lt_mul_of_pos_right ha (by decide)
    simpa using this.trans_le (by norm_num))]
  congr 1; omega

private theorem bv_and_not1_of_even {w : Word} (h : w.toNat % 2 = 0) : w &&& ~~~1#64 = w := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_one, hi, decide_true, Bool.true_and]
  by_cases hi0 : i = 0
  · subst hi0
    have hw0 : w.getLsbD 0 = false := by
      rw [BitVec.getLsbD, Nat.testBit_zero]
      exact decide_eq_false (by omega)
    rw [hw0]; simp
  · simp [hi0]

private theorem bv_ne_ofNat {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (BitVec.ofNat 64 a != BitVec.ofNat 64 b) = !decide (a = b) := by
  by_cases hab : a = b
  · subst hab; simp
  · have : BitVec.ofNat 64 a ≠ BitVec.ofNat 64 b := fun h => hab (by
      have := congrArg BitVec.toNat h
      rwa [bv_ofNat_toNat_of_lt ha, bv_ofNat_toNat_of_lt hb] at this)
    simp [this, hab]

private theorem bv_ult_ofNat {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (BitVec.ofNat 64 a).ult (BitVec.ofNat 64 b) = decide (a < b) := by
  rw [bv_ult_eq, bv_ofNat_toNat_of_lt ha, bv_ofNat_toNat_of_lt hb]

private theorem bv_uge_ofNat {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (!(BitVec.ofNat 64 a).ult (BitVec.ofNat 64 b)) = decide (b ≤ a) := by
  rw [bv_uge_eq, bv_ofNat_toNat_of_lt ha, bv_ofNat_toNat_of_lt hb]

theorem layerCount_lt (l : Fin 4) : layerCount l < 2 ^ 128 := by fin_cases l <;> decide

/-- Every register outside `wotsEvalClob` other than `x1`, `x8`, `x12` is outside `rankUnrankClob`. -/
private theorem reg_not_unrankClob (r : Reg) (hr : r ∉ rankEvalClob) (h1 : r ≠ .x1) (h8 : r ≠ .x8)
    (h12 : r ≠ .x12) : r ∉ rankUnrankClob := by
  cases r <;> simp_all [rankEvalClob, rankUnrankClob]

/-! ### Head: blocks `[0..49]` (merkleWords and the layer constants) -/

/-- n2851: Radix-19 `merkleWords` hi, in the shape the header computes (local copies of dadon b2fc7259's
    `Base.quintOf_rv64` / `loNodeM_hi_rv64`, so this file does not depend on who ports `Base`). -/
private theorem rk_quintOf19 (a : BitVec 256) :
    rv64_remu (a.extractLsb' 128 64) 19#64 = quint64 (quintOf a) := by
  apply BitVec.eq_of_toNat_eq
  rw [rv64_remu_toNat _ _ (by decide), show (19#64 : Word).toNat = 19 from rfl]
  simp only [quint64, quintOf, BitVec.toNat_ofNat]
  have h : (a.extractLsb' 128 64).toNat % 19 < 19 := Nat.mod_lt _ (by decide)
  rw [Nat.mod_eq_of_lt (by omega : (a.extractLsb' 128 64).toNat % 19 < 2 ^ 64)]

private theorem rk_hi59 (a : BitVec 256) :
    ((a.extractLsb' 64 64) <<< 5) >>> 5 = (loNodeM a).2.1.zeroExtend 64 := by
  rw [bv_shl_shr_eq_zext (by decide)]
  congr 1
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [loNodeM, BitVec.getLsbD_extractLsb', hi, show i < 64 by omega]

private theorem rk_head {image : Image} {base : Word} (hcode : CodeAt image base WOTS_RANK_CODE)
    (l : Fin 4) (s : MachineState) (hpc : s.pc = base) (ans : BitVec 256)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 l.val)
    (hm0 : s.getMem ADDR_HOUT = ans.extractLsb' 0 64)
    (hm1 : s.getMem (ADDR_HOUT + 8#64) = ans.extractLsb' 64 64)
    (hm2 : s.getMem (ADDR_HOUT + 16#64) = ans.extractLsb' 128 64)
    (hm3 : s.getMem (ADDR_HOUT + 24#64) = ans.extractLsb' 192 64) :
    ∃ k c u, k ≤ 34 ∧ c ≤ 43 ∧ Steps image s k c u ∧
      u.pc = base + BitVec.ofNat 64 (4 * 64) ∧
      u.getReg .x28 = (merkleWords ans).1 ∧ u.getReg .x29 = (merkleWords ans).2 ∧
      u.getReg .x15 = BitVec.ofNat 64 (rankT l) ∧
      u.getReg .x16 = BitVec.ofNat 64 (layerCount l % 2 ^ 64) ∧
      u.getReg .x17 = BitVec.ofNat 64 (layerCount l / 2 ^ 64) ∧
      RegsPreserved [.x5, .x6, .x7, .x15, .x16, .x17, .x28, .x29, .x30] s u ∧
      (∀ a, u.getMem a = s.getMem a) := by
  have hsubA : CodeAt image base rkBlkA := by simpa [rkBlkA] using CodeAt.sub hcode 0 13 (by decide)
  have hstA := symRun_reloc rkSymA rkIndepA hsubA s hpc (by simp [Result.obligs, rkSymA.res, Oblig.all])
  set s1 := rkSymA.res.st.toState s (rkSymA.res.pc.eval s + (base - 0x1000#64)) with hs1
  have hregA : RegsPreserved [.x5, .x6, .x7, .x28, .x29, .x30] s s1 := SymState.regsPreserved (by decide) s _
  have hmemA : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil rkMemNilA s _
  have hw2_eq : ((ans.extractLsb' 64 64 <<< 5) >>> 5) ||| (rv64_remu (ans.extractLsb' 128 64) 19#64 <<< 59) =
        (merkleWords ans).2 := by
    rw [rk_hi59, rk_quintOf19]; rfl
  have hs1_28 : s1.getReg .x28 = (merkleWords ans).1 := by
    simp only [hs1, SymState.toState_getReg, rkSymA.res, RegFile.get, E.eval, BinOp.eval, Addr.eval,
      show (0x1040#64 : Word) = ADDR_HOUT from rfl, hm0]
    rfl
  have hs1_29 : s1.getReg .x29 = (merkleWords ans).2 := by
    simp only [hs1, SymState.toState_getReg, rkSymA.res, RegFile.get, E.eval, BinOp.eval, Addr.eval,
      show (0x1048#64 : Word) = ADDR_HOUT + 8#64 from rfl,
      show (0x1050#64 : Word) = ADDR_HOUT + 16#64 from rfl,
      show (0x1058#64 : Word) = ADDR_HOUT + 24#64 from rfl,
      hm1, hm2, show (5#64 : Word).toNat % 64 = 5 from rfl,
      show (59#64 : Word).toNat % 64 = 59 from rfl, hw2_eq]
  have hcase : l.val < 2 ∨ l.val = 2 ∨ l.val = 3 := by have := l.isLt; omega
  rcases hcase with hl01 | hl2 | hl3
  · -- layers 0·1: `bltu a0, t5` taken → `[31]`
    have hlt : (BitVec.ofNat 64 l.val).ult 2#64 = true := by
      have : l.val = 0 ∨ l.val = 1 := by omega
      rcases this with h | h <;> rw [h] <;> decide
    have hs1_pc : s1.pc = base + BitVec.ofNat 64 (4 * 31) := by
      simp only [hs1, SymState.toState_pc, rkSymA.res, E.eval, CmpOp.eval, ha0, hlt, ↓reduceIte]
      exact bv_reloc_eq base _ _ rfl
    have hsubL : CodeAt image (base + BitVec.ofNat 64 (4 * 31)) rkBlkL01 := CodeAt.sub hcode 31 17 (by decide)
    have hstL := symRun_reloc rkSymL01 rkIndepL01 hsubL s1 hs1_pc (by simp [Result.obligs, rkSymL01.res, Oblig.all])
    set u := rkSymL01.res.st.toState s1 (rkSymL01.res.pc.eval s1 + ((base + BitVec.ofNat 64 (4 * 31)) - 0x1000#64))
      with hu
    have hregL : RegsPreserved [.x15, .x16, .x17] s1 u := SymState.regsPreserved (by decide) s1 _
    have hmemL : ∀ a, u.getMem a = s1.getMem a := SymState.memEq_of_nil rkMemNilL01 s1 _
    have hT : rankT l = 46611 := by unfold rankT; rw [if_pos hl01]
    have hN : layerCount l = 4334582276418487762772776163631932 := by
      have : l.val = 0 ∨ l.val = 1 := by omega
      rcases this with h | h
      · rw [show l = ⟨0, by decide⟩ from Fin.ext h]; rfl
      · rw [show l = ⟨1, by decide⟩ from Fin.ext h]; rfl
    refine ⟨_, _, u, by simp [rkSymA.res, rkSymL01.res], by simp [rkSymA.res, rkSymL01.res],
      hstA.trans hstL, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun a => by rw [hmemL a, hmemA a]⟩
    · simp only [hu, SymState.toState_pc, rkSymL01.res, E.eval]
      exact bv_reloc_off base _ _ _ rfl
    · rw [hregL .x28 (by decide), hs1_28]
    · rw [hregL .x29 (by decide), hs1_29]
    · simp only [hu, SymState.toState_getReg, rkSymL01.res, RegFile.get, E.eval]
      rw [hT]
    · simp only [hu, SymState.toState_getReg, rkSymL01.res, RegFile.get, E.eval]
      rw [hN]; decide
    · simp only [hu, SymState.toState_getReg, rkSymL01.res, RegFile.get, E.eval]
      rw [hN]; decide
    · intro r hr
      rw [hregL r (fun hm => hr (reg_mem_of_subset rfl hm)), hregA r (fun hm => hr (reg_mem_of_subset rfl hm))]
  all_goals
    have hge : ¬ (BitVec.ofNat 64 l.val).ult 2#64 = true := by
      rcases (show l.val = 2 ∨ l.val = 3 by omega) with h | h <;> rw [h] <;> decide
    have hs1_pc : s1.pc = base + BitVec.ofNat 64 (4 * 13) := by
      simp only [hs1, SymState.toState_pc, rkSymA.res, E.eval, CmpOp.eval, ha0]
      rw [if_neg hge]
      exact bv_reloc_eq base _ _ rfl
    have hsubB : CodeAt image (base + BitVec.ofNat 64 (4 * 13)) rkBlkB := CodeAt.sub hcode 13 1 (by decide)
    have hstB := symRun_reloc rkSymB rkIndepB hsubB s1 hs1_pc (by simp [Result.obligs, rkSymB.res, Oblig.all])
    set s2 := rkSymB.res.st.toState s1 (rkSymB.res.pc.eval s1 + ((base + BitVec.ofNat 64 (4 * 13)) - 0x1000#64))
      with hs2
    have hregB : RegsPreserved [] s1 s2 := SymState.regsPreserved (by decide) s1 _
    have hmemB : ∀ a, s2.getMem a = s1.getMem a := SymState.memEq_of_nil rkMemNilB s1 _
    have hs1_30 : s1.getReg .x30 = 2#64 := by
      simp only [hs1, SymState.toState_getReg, rkSymA.res, RegFile.get, E.eval]
    have hs1_10 : s1.getReg .x10 = BitVec.ofNat 64 l.val := by rw [hregA .x10 (by decide), ha0]
  · -- layer 2: `bne a0, t5` not taken → `[14]`
    have hl' : l = ⟨2, by decide⟩ := Fin.ext hl2
    have hs2_pc : s2.pc = base + BitVec.ofNat 64 (4 * 14) := by
      simp only [hs2, SymState.toState_pc, rkSymB.res, E.eval, CmpOp.eval, hs1_10, hs1_30, hl2,
        show ((BitVec.ofNat 64 2 : Word) != 2#64) = false from rfl, Bool.false_eq_true, ↓reduceIte]
      exact bv_reloc_off base _ _ _ rfl
    have hsubL : CodeAt image (base + BitVec.ofNat 64 (4 * 14)) rkBlkL2 := CodeAt.sub hcode 14 17 (by decide)
    have hstL := symRun_reloc rkSymL2 rkIndepL2 hsubL s2 hs2_pc (by simp [Result.obligs, rkSymL2.res, Oblig.all])
    set u := rkSymL2.res.st.toState s2 (rkSymL2.res.pc.eval s2 + ((base + BitVec.ofNat 64 (4 * 14)) - 0x1000#64))
      with hu
    have hregL : RegsPreserved [.x15, .x16, .x17] s2 u := SymState.regsPreserved (by decide) s2 _
    have hmemL : ∀ a, u.getMem a = s2.getMem a := SymState.memEq_of_nil rkMemNilL2 s2 _
    refine ⟨_, _, u, by simp [rkSymA.res, rkSymB.res, rkSymL2.res], by simp [rkSymA.res, rkSymB.res, rkSymL2.res],
      (hstA.trans hstB).trans hstL, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun a => by rw [hmemL a, hmemB a, hmemA a]⟩
    · simp only [hu, SymState.toState_pc, rkSymL2.res, E.eval]
      exact bv_reloc_off base _ _ _ rfl
    · rw [hregL .x28 (by decide), hregB .x28 (by decide), hs1_28]
    · rw [hregL .x29 (by decide), hregB .x29 (by decide), hs1_29]
    · simp only [hu, SymState.toState_getReg, rkSymL2.res, RegFile.get, E.eval]
      rw [hl']; decide
    · simp only [hu, SymState.toState_getReg, rkSymL2.res, RegFile.get, E.eval]
      rw [hl']; decide
    · simp only [hu, SymState.toState_getReg, rkSymL2.res, RegFile.get, E.eval]
      rw [hl']; decide
    · intro r hr
      rw [hregL r (fun hm => hr (reg_mem_of_subset rfl hm)), hregB r (by simp),
        hregA r (fun hm => hr (reg_mem_of_subset rfl hm))]
  · -- layer 3: `bne a0, t5` taken → `[48]`
    have hl' : l = ⟨3, by decide⟩ := Fin.ext hl3
    have hs2_pc : s2.pc = base + BitVec.ofNat 64 (4 * 48) := by
      simp only [hs2, SymState.toState_pc, rkSymB.res, E.eval, CmpOp.eval, hs1_10, hs1_30, hl3,
        show ((BitVec.ofNat 64 3 : Word) != 2#64) = true from rfl, ↓reduceIte]
      exact bv_reloc_off base _ _ _ rfl
    have hsubL : CodeAt image (base + BitVec.ofNat 64 (4 * 48)) rkBlkL3 := CodeAt.sub hcode 48 16 (by decide)
    have hstL := symRun_reloc rkSymL3 rkIndepL3 hsubL s2 hs2_pc (by simp [Result.obligs, rkSymL3.res, Oblig.all])
    set u := rkSymL3.res.st.toState s2 (rkSymL3.res.pc.eval s2 + ((base + BitVec.ofNat 64 (4 * 48)) - 0x1000#64))
      with hu
    have hregL : RegsPreserved [.x15, .x16, .x17] s2 u := SymState.regsPreserved (by decide) s2 _
    have hmemL : ∀ a, u.getMem a = s2.getMem a := SymState.memEq_of_nil rkMemNilL3 s2 _
    refine ⟨_, _, u, by simp [rkSymA.res, rkSymB.res, rkSymL3.res], by simp [rkSymA.res, rkSymB.res, rkSymL3.res],
      (hstA.trans hstB).trans hstL, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun a => by rw [hmemL a, hmemB a, hmemA a]⟩
    · simp only [hu, SymState.toState_pc, rkSymL3.res, E.eval]
      exact bv_reloc_off base _ _ _ rfl
    · rw [hregL .x28 (by decide), hregB .x28 (by decide), hs1_28]
    · rw [hregL .x29 (by decide), hregB .x29 (by decide), hs1_29]
    · simp only [hu, SymState.toState_getReg, rkSymL3.res, RegFile.get, E.eval]
      rw [hl']; decide
    · simp only [hu, SymState.toState_getReg, rkSymL3.res, RegFile.get, E.eval]
      rw [hl']; decide
    · simp only [hu, SymState.toState_getReg, rkSymL3.res, RegFile.get, E.eval]
      rw [hl']; decide
    · intro r hr
      rw [hregL r (fun hm => hr (reg_mem_of_subset rfl hm)), hregB r (by simp),
        hregA r (fun hm => hr (reg_mem_of_subset rfl hm))]

/-! ### Division block `[64..79]` -/

private theorem rk_div {image : Image} {base : Word} (hcode : CodeAt image base WOTS_RANK_CODE)
    (u : MachineState) (hpc : u.pc = base + BitVec.ofNat 64 (4 * 64))
    (T Nn : Nat) (hT : T = 46611 ∨ T = 40393 ∨ T = 33093) (hN : Nn < 2 ^ 128) (lo hi : Word)
    (h28 : u.getReg .x28 = lo) (h29 : u.getReg .x29 = hi)
    (h15 : u.getReg .x15 = BitVec.ofNat 64 T)
    (h17 : u.getReg .x17 = BitVec.ofNat 64 (Nn / 2 ^ 64)) :
    ∃ t, Steps image u rkSymDiv.res.steps rkSymDiv.res.cycles t ∧
      t.getReg .x13 = BitVec.ofNat 64 ((lo.toNat + 2 ^ 64 * hi.toNat) / T / 2 ^ 64) ∧
      t.getReg .x14 = BitVec.ofNat 64 ((lo.toNat + 2 ^ 64 * hi.toNat) / T % 2 ^ 64) ∧
      t.getReg .x31 = BitVec.ofNat 64 ((lo.toNat + 2 ^ 64 * hi.toNat) % T) ∧
      t.pc = (if (lo.toNat + 2 ^ 64 * hi.toNat) / T / 2 ^ 64 < Nn / 2 ^ 64
        then base + BitVec.ofNat 64 (4 * 82) else base + BitVec.ofNat 64 (4 * 80)) ∧
      RegsPreserved [.x6, .x7, .x13, .x14, .x31] u t ∧ (∀ a, t.getMem a = u.getMem a) := by
  have hTpos : 0 < T := by rcases hT with rfl | rfl | rfl <;> decide
  have hT64 : T < 2 ^ 64 := by rcases hT with rfl | rfl | rfl <;> decide
  obtain ⟨hx64, hxq, hy64, hyq, hmod, hdiv1, hdiv2⟩ := rank_chain T hT lo.toNat hi.toNat lo.isLt hi.isLt
  have hsub : CodeAt image (base + BitVec.ofNat 64 (4 * 64)) rkBlkDiv := CodeAt.sub hcode 64 16 (by decide)
  have hst := symRun_reloc rkSymDiv rkIndepDiv hsub u hpc (by simp [Result.obligs, rkSymDiv.res, Oblig.all])
  set t := rkSymDiv.res.st.toState u (rkSymDiv.res.pc.eval u + ((base + BitVec.ofNat 64 (4 * 64)) - 0x1000#64))
    with ht
  have hreg : RegsPreserved [.x6, .x7, .x13, .x14, .x31] u t := SymState.regsPreserved (by decide) u _
  have hmem : ∀ a, t.getMem a = u.getMem a := SymState.memEq_of_nil rkMemNilDiv u _
  have hsh32 : (32#64 : Word).toNat % 64 = 32 := rfl
  -- the arithmetic chain, word by word
  have hqh : rv64_divu hi (BitVec.ofNat 64 T) = BitVec.ofNat 64 (hi.toNat / T) := by
    apply BitVec.eq_of_toNat_eq
    rw [rv64_divu_toNat _ _ (by rw [bv_ofNat_toNat_of_lt hT64]; omega), bv_ofNat_toNat_of_lt hT64,
      bv_ofNat_toNat_of_lt (lt_of_le_of_lt (Nat.div_le_self _ _) hi.isLt)]
  have hr1 : rv64_remu hi (BitVec.ofNat 64 T) = BitVec.ofNat 64 (hi.toNat % T) := by
    apply BitVec.eq_of_toNat_eq
    rw [rv64_remu_toNat _ _ (by rw [bv_ofNat_toNat_of_lt hT64]; omega), bv_ofNat_toNat_of_lt hT64,
      bv_ofNat_toNat_of_lt (lt_trans (Nat.mod_lt _ hTpos) hT64)]
  have hr1lt : hi.toNat % T < 2 ^ 32 := lt_of_lt_of_le (Nat.mod_lt _ hTpos) (by rcases hT with rfl | rfl | rfl <;> decide)
  have hlo_hi32 : lo.toNat / 2 ^ 32 < 2 ^ 32 := by have := lo.isLt; omega
  have hX : (BitVec.ofNat 64 (hi.toNat % T) <<< 32) ||| (lo >>> 32) =
      BitVec.ofNat 64 (hi.toNat % T * 2 ^ 32 + lo.toNat / 2 ^ 32) := by
    rw [bv_ushr32_eq]; exact bv_shl32_or _ _ hr1lt hlo_hi32
  have hqm : rv64_divu (BitVec.ofNat 64 (hi.toNat % T * 2 ^ 32 + lo.toNat / 2 ^ 32)) (BitVec.ofNat 64 T) =
      BitVec.ofNat 64 ((hi.toNat % T * 2 ^ 32 + lo.toNat / 2 ^ 32) / T) :=
    rv64_divu_ofNat _ _ hx64 hTpos hT64
  have hr2 : rv64_remu (BitVec.ofNat 64 (hi.toNat % T * 2 ^ 32 + lo.toNat / 2 ^ 32)) (BitVec.ofNat 64 T) =
      BitVec.ofNat 64 ((hi.toNat % T * 2 ^ 32 + lo.toNat / 2 ^ 32) % T) :=
    rv64_remu_ofNat _ _ hx64 hTpos hT64
  have hr2lt : (hi.toNat % T * 2 ^ 32 + lo.toNat / 2 ^ 32) % T < 2 ^ 32 :=
    lt_of_lt_of_le (Nat.mod_lt _ hTpos) (by rcases hT with rfl | rfl | rfl <;> decide)
  have hY : (BitVec.ofNat 64 ((hi.toNat % T * 2 ^ 32 + lo.toNat / 2 ^ 32) % T) <<< 32) ||| ((lo <<< 32) >>> 32) =
      BitVec.ofNat 64 ((hi.toNat % T * 2 ^ 32 + lo.toNat / 2 ^ 32) % T * 2 ^ 32 + lo.toNat % 2 ^ 32) := by
    rw [bv_lo32_eq]; exact bv_shl32_or _ _ hr2lt (Nat.mod_lt _ (by decide))
  have hql : rv64_divu (BitVec.ofNat 64 ((hi.toNat % T * 2 ^ 32 + lo.toNat / 2 ^ 32) % T * 2 ^ 32 +
      lo.toNat % 2 ^ 32)) (BitVec.ofNat 64 T) =
      BitVec.ofNat 64 (((hi.toNat % T * 2 ^ 32 + lo.toNat / 2 ^ 32) % T * 2 ^ 32 + lo.toNat % 2 ^ 32) / T) :=
    rv64_divu_ofNat _ _ hy64 hTpos hT64
  have hc : rv64_remu (BitVec.ofNat 64 ((hi.toNat % T * 2 ^ 32 + lo.toNat / 2 ^ 32) % T * 2 ^ 32 +
      lo.toNat % 2 ^ 32)) (BitVec.ofNat 64 T) =
      BitVec.ofNat 64 (((hi.toNat % T * 2 ^ 32 + lo.toNat / 2 ^ 32) % T * 2 ^ 32 + lo.toNat % 2 ^ 32) % T) :=
    rv64_remu_ofNat _ _ hy64 hTpos hT64
  have hrlo : (BitVec.ofNat 64 ((hi.toNat % T * 2 ^ 32 + lo.toNat / 2 ^ 32) / T) <<< 32) |||
      BitVec.ofNat 64 (((hi.toNat % T * 2 ^ 32 + lo.toNat / 2 ^ 32) % T * 2 ^ 32 + lo.toNat % 2 ^ 32) / T) =
      BitVec.ofNat 64 ((hi.toNat % T * 2 ^ 32 + lo.toNat / 2 ^ 32) / T * 2 ^ 32 +
        ((hi.toNat % T * 2 ^ 32 + lo.toNat / 2 ^ 32) % T * 2 ^ 32 + lo.toNat % 2 ^ 32) / T) :=
    bv_shl32_or _ _ hxq hyq
  have hqh_lt : hi.toNat / T < 2 ^ 64 := lt_of_le_of_lt (Nat.div_le_self _ _) hi.isLt
  have hNh_lt : Nn / 2 ^ 64 < 2 ^ 64 := by
    have : Nn / 2 ^ 64 < 2 ^ 128 / 2 ^ 64 := Nat.div_lt_div_of_lt_of_dvd (by norm_num) hN
    simpa using this
  refine ⟨t, hst, ?_, ?_, ?_, ?_, hreg, hmem⟩
  · simp only [ht, SymState.toState_getReg, rkSymDiv.res, RegFile.get, E.eval, BinOp.eval, h29, h15, hqh]
    rw [hdiv1]
  · simp only [ht, SymState.toState_getReg, rkSymDiv.res, RegFile.get, E.eval, BinOp.eval, h28, h29, h15,
      hsh32, hr1, hX, hqm, hr2, hY, hql, hrlo]
    rw [hdiv2]
  · simp only [ht, SymState.toState_getReg, rkSymDiv.res, RegFile.get, E.eval, BinOp.eval, h28, h29, h15,
      hsh32, hr1, hX, hr2, hY, hc]
    rw [hmod]
  · simp only [ht, SymState.toState_pc, rkSymDiv.res, E.eval, BinOp.eval, CmpOp.eval, h29, h15, h17, hqh,
      bv_ult_ofNat hqh_lt hNh_lt]
    rw [hdiv1]
    by_cases hlt : hi.toNat / T < Nn / 2 ^ 64
    · simp only [hlt, decide_true, ↓reduceIte]; exact bv_reloc_off base _ _ _ rfl
    · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]; exact bv_reloc_off base _ _ _ rfl

/-! ### Exits: FAIL `[99..101]` and ACC + call + POST `[84..98]` -/

private theorem rk_fail {image : Image} {base : Word} (hcode : CodeAt image base WOTS_RANK_CODE)
    (u : MachineState) (hpc : u.pc = base + BitVec.ofNat 64 (4 * 99)) :
    ∃ t, Steps image u 3 3 t ∧ t.pc = u.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10 = 0#64 ∧ t.getReg .x11 = 0#64 ∧
      RegsPreserved [.x10, .x11] u t ∧ (∀ a, t.getMem a = u.getMem a) := by
  have hsub : CodeAt image (base + BitVec.ofNat 64 (4 * 99)) rkBlkFail := CodeAt.sub hcode 99 2 (by decide)
  have hst := symRun_reloc rkSymFail rkIndepFail hsub u hpc (by simp [Result.obligs, rkSymFail.res, Oblig.all])
  set u1 := rkSymFail.res.st.toState u (rkSymFail.res.pc.eval u + ((base + BitVec.ofNat 64 (4 * 99)) - 0x1000#64))
    with hu1
  have hu1_pc : u1.pc = base + BitVec.ofNat 64 (4 * 101) := by
    simp only [hu1, SymState.toState_pc, rkSymFail.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
  have hreg : RegsPreserved [.x10, .x11] u u1 := SymState.regsPreserved (by decide) u _
  have hmem : ∀ a, u1.getMem a = u.getMem a := SymState.memEq_of_nil rkMemNilFail u _
  have hret := Steps.of_ret hcode 101 rfl u1 hu1_pc
  refine ⟨u1.setPC (u1.getReg .x1 &&& ~~~1#64), Steps.of_eq (hst.trans hret) rfl rfl,
    by change u1.getReg .x1 &&& ~~~1#64 = _; rw [hreg .x1 (by decide)],
    by rw [MachineState.getReg_setPC]; simp [hu1, rkSymFail.res, RegFile.get, E.eval],
    by rw [MachineState.getReg_setPC]; simp [hu1, rkSymFail.res, RegFile.get, E.eval],
    fun r hr => by rw [MachineState.getReg_setPC, hreg r hr],
    fun a => by rw [MachineState.getMem_setPC, hmem a]⟩

private theorem rk_acc {image : Image} {base : Word} (hcode : CodeAt image base WOTS_RANK_CODE)
    (Pre : MachineState → Prop)
    (hPre : ∀ u v : MachineState,
      (∀ a : Word, (a.toNat < 0x15E0 ∨ 0x1600 ≤ a.toNat) → v.getMem a = u.getMem a) → Pre u → Pre v)
    (Dig : Nat → MachineState → Prop)
    (hDig : ∀ r (u v : MachineState), (∀ a, v.getMem a = u.getMem a) → Dig r u → Dig r v)
    (US UC : Nat) (l : Fin 4)
    (hunr : ∀ (r : Nat) (u : MachineState), r < layerCount l → Pre u →
        u.pc = base + BitVec.ofNat 64 (4 * 102) →
        u.getReg .x10 = BitVec.ofNat 64 l.val →
        u.getReg .x11 = BitVec.ofNat 64 (r % 2 ^ 64) →
        u.getReg .x12 = BitVec.ofNat 64 (r / 2 ^ 64) →
        ∃ st cyc t, st ≤ US ∧ cyc ≤ UC ∧ Steps image u st cyc t ∧
          t.pc = u.getReg .x1 &&& ~~~1#64 ∧ Dig r t ∧
          RegsPreserved rankUnrankClob u t ∧ MemEqOutside [(0x1500, 0x15B0)] u t)
    (r c : Nat) (hr : r < layerCount l)
    (u : MachineState) (hpc : u.pc = base + BitVec.ofNat 64 (4 * 84)) (hpre : Pre u)
    (hu10 : u.getReg .x10 = BitVec.ofNat 64 l.val)
    (hu13 : u.getReg .x13 = BitVec.ofNat 64 (r / 2 ^ 64))
    (hu14 : u.getReg .x14 = BitVec.ofNat 64 (r % 2 ^ 64))
    (hu31 : u.getReg .x31 = BitVec.ofNat 64 c) :
    ∃ st cyc t, st ≤ 15 + US ∧ cyc ≤ 15 + UC ∧ Steps image u st cyc t ∧
      t.pc = u.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10 = 1#64 ∧ t.getReg .x11 = BitVec.ofNat 64 c ∧ Dig r t ∧
      t.getReg .x1 = u.getReg .x1 ∧ t.getReg .x8 = u.getReg .x8 ∧ t.getReg .x12 = u.getReg .x12 ∧
      (∀ reg, reg ∉ rankUnrankClob → t.getReg reg = u.getReg reg) ∧
      (∀ a : Word, (a.toNat < 0x1500 ∨ 0x1600 ≤ a.toNat) → t.getMem a = u.getMem a) := by
  have hbase4 : base.toNat % 4 = 0 := hcode.2.1
  have hbaseLt : base.toNat + 4 * WOTS_RANK_CODE.length < 2 ^ 64 := hcode.2.2.1
  rw [WOTS_RANK_CODE_length] at hbaseLt
  -- ACC block [84..90]
  have hsubA : CodeAt image (base + BitVec.ofNat 64 (4 * 84)) rkBlkAcc := CodeAt.sub hcode 84 7 (by decide)
  have hstA := symRun_reloc rkSymAcc rkIndepAcc hsubA u hpc (by simp [Result.obligs, rkSymAcc.res, Oblig.all])
  set u1 := rkSymAcc.res.st.toState u (rkSymAcc.res.pc.eval u + ((base + BitVec.ofNat 64 (4 * 84)) - 0x1000#64))
    with hu1
  have hu1_pc : u1.pc = base + BitVec.ofNat 64 (4 * 91) := by
    simp only [hu1, SymState.toState_pc, rkSymAcc.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
  have hregA : RegsPreserved [.x5, .x11, .x12] u u1 := SymState.regsPreserved (by decide) u _
  have hu1_11 : u1.getReg .x11 = BitVec.ofNat 64 (r % 2 ^ 64) := by
    simp only [hu1, SymState.toState_getReg, rkSymAcc.res, RegFile.get, E.eval, hu14]
  have hu1_12 : u1.getReg .x12 = BitVec.ofNat 64 (r / 2 ^ 64) := by
    simp only [hu1, SymState.toState_getReg, rkSymAcc.res, RegFile.get, E.eval, hu13]
  have hu1_m0 : u1.getMem 0x15e0#64 = u.getReg .x8 := by
    simp (config := { decide := true }) [hu1, rkSymAcc.res, memEval, Addr.eval, E.eval, RegFile.get]
  have hu1_m1 : u1.getMem 0x15e8#64 = u.getReg .x1 := by
    simp (config := { decide := true }) [hu1, rkSymAcc.res, memEval, Addr.eval, E.eval, RegFile.get]
  have hu1_m2 : u1.getMem 0x15f0#64 = u.getReg .x12 := by
    simp (config := { decide := true }) [hu1, rkSymAcc.res, memEval, Addr.eval, E.eval, RegFile.get]
  have hu1_m3 : u1.getMem 0x15f8#64 = u.getReg .x31 := by
    simp (config := { decide := true }) [hu1, rkSymAcc.res, memEval, Addr.eval, E.eval, RegFile.get]
  have hmemA : ∀ a : Word, (a.toNat < 0x15E0 ∨ 0x1600 ≤ a.toNat) → u1.getMem a = u.getMem a := by
    intro a ha
    rw [hu1, SymState.toState_getMem]
    apply memEval_eq_of_ne
    intro kv hkv
    simp only [rkSymAcc.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl <;>
      (intro heq; have := congrArg BitVec.toNat heq; simp [Addr.eval] at this; omega)
  -- [91] jal ra, wots_unrank
  have hfJ : fetch image u1 = some (.base (.JAL .x1 (44#21))) := by
    rw [CodeAt.fetch_at hcode 91 0x02c000ef#32 rfl u1 hu1_pc]; rfl
  have hstJ := Steps.of_jal_ra hfJ
  set u2 := (u1.setReg .x1 (u1.pc + 4#64)).setPC (u1.pc + signExtend21 (44#21)) with hu2
  have hu2_pc : u2.pc = base + BitVec.ofNat 64 (4 * 102) := by
    change u1.pc + signExtend21 (44#21) = _
    rw [hu1_pc, BitVec.add_assoc]; congr 1
  have hu2_ra : u2.getReg .x1 = base + BitVec.ofNat 64 (4 * 92) := by
    rw [hu2, jal_getReg_x1, hu1_pc, BitVec.add_assoc]; congr 1
  have hu2_reg : ∀ reg, reg ≠ .x1 → u2.getReg reg = u1.getReg reg := fun reg h => jal_getReg_ne _ _ _ h
  have hu2_mem : ∀ a, u2.getMem a = u1.getMem a := fun a => jal_getMem _ _ _ a
  have hpre2 : Pre u2 := hPre u u2 (fun a ha => by rw [hu2_mem, hmemA a ha]) hpre
  obtain ⟨stU, cycU, u3, hstU_le, hcycU_le, hstU, hu3_pc, hdig3, hregU, hmemU⟩ :=
    hunr r u2 hr hpre2 hu2_pc
      (by rw [hu2_reg .x10 (by decide), hregA .x10 (by decide), hu10])
      (by rw [hu2_reg .x11 (by decide), hu1_11])
      (by rw [hu2_reg .x12 (by decide), hu1_12])
  have hret78 : (base + BitVec.ofNat 64 (4 * 92)) &&& ~~~1#64 = base + BitVec.ofNat 64 (4 * 92) := by
    apply bv_and_not1_of_even
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hu3_pc' : u3.pc = base + BitVec.ofNat 64 (4 * 92) := by rw [hu3_pc, hu2_ra, hret78]
  have hmem3 : ∀ a : Word, (a.toNat < 0x1500 ∨ 0x15B0 ≤ a.toNat) → u3.getMem a = u2.getMem a :=
    fun a ha => hmemU a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; exact ha)
  -- POST block [92..97]
  have hsubP : CodeAt image (base + BitVec.ofNat 64 (4 * 92)) rkBlkPost := CodeAt.sub hcode 92 6 (by decide)
  have hstP := symRun_reloc rkSymPost rkIndepPost hsubP u3 hu3_pc' (by simp [Result.obligs, rkSymPost.res, Oblig.all])
  set u4 := rkSymPost.res.st.toState u3 (rkSymPost.res.pc.eval u3 + ((base + BitVec.ofNat 64 (4 * 92)) - 0x1000#64))
    with hu4
  have hu4_pc : u4.pc = base + BitVec.ofNat 64 (4 * 98) := by
    simp only [hu4, SymState.toState_pc, rkSymPost.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
  have hregP : RegsPreserved [.x1, .x5, .x8, .x10, .x11, .x12] u3 u4 := SymState.regsPreserved (by decide) u3 _
  have hmemP : ∀ a, u4.getMem a = u3.getMem a := SymState.memEq_of_nil rkMemNilPost u3 _
  have hslot : ∀ a : Word, 0x15E0 ≤ a.toNat → a.toNat < 0x1600 → u3.getMem a = u1.getMem a := fun a h1 h2 => by
    rw [hmem3 a (Or.inr (by omega)), hu2_mem]
  have hu4_8 : u4.getReg .x8 = u.getReg .x8 := by
    simp only [hu4, SymState.toState_getReg, rkSymPost.res, RegFile.get, E.eval, Addr.eval]
    rw [hslot _ (by decide) (by decide), hu1_m0]
  have hu4_1 : u4.getReg .x1 = u.getReg .x1 := by
    simp only [hu4, SymState.toState_getReg, rkSymPost.res, RegFile.get, E.eval, Addr.eval]
    rw [hslot _ (by decide) (by decide), hu1_m1]
  have hu4_12 : u4.getReg .x12 = u.getReg .x12 := by
    simp only [hu4, SymState.toState_getReg, rkSymPost.res, RegFile.get, E.eval, Addr.eval]
    rw [hslot _ (by decide) (by decide), hu1_m2]
  have hu4_11 : u4.getReg .x11 = BitVec.ofNat 64 c := by
    simp only [hu4, SymState.toState_getReg, rkSymPost.res, RegFile.get, E.eval, Addr.eval]
    rw [hslot _ (by decide) (by decide), hu1_m3, hu31]
  have hu4_10 : u4.getReg .x10 = 1#64 := by
    simp only [hu4, SymState.toState_getReg, rkSymPost.res, RegFile.get, E.eval]
  -- [84] ret
  have hret := Steps.of_ret hcode 98 rfl u4 hu4_pc
  refine ⟨_, _, u4.setPC (u4.getReg .x1 &&& ~~~1#64),
    by simp only [rkSymAcc.res, rkSymPost.res]; omega,
    by simp only [rkSymAcc.res, rkSymPost.res]; omega,
    (((hstA.trans hstJ).trans hstU).trans hstP).trans hret,
    by change u4.getReg .x1 &&& ~~~1#64 = _; rw [hu4_1],
    by rw [MachineState.getReg_setPC, hu4_10],
    by rw [MachineState.getReg_setPC, hu4_11],
    hDig r u3 _ (fun a => by rw [MachineState.getMem_setPC, hmemP a]) hdig3,
    by rw [MachineState.getReg_setPC, hu4_1],
    by rw [MachineState.getReg_setPC, hu4_8],
    by rw [MachineState.getReg_setPC, hu4_12],
    fun reg hreg => ?_, fun a ha => ?_⟩
  · have hne1 : reg ≠ .x1 := fun h => hreg (by subst h; decide)
    rw [MachineState.getReg_setPC, hregP reg (fun hm => hreg (reg_mem_of_subset rfl hm)),
      hregU reg hreg, hu2_reg reg hne1, hregA reg (fun hm => hreg (reg_mem_of_subset rfl hm))]
  · rw [MachineState.getMem_setPC, hmemP a, hmem3 a (by omega), hu2_mem, hmemA a (by omega)]

/-! ### Main: the rank path against an abstract unranker contract -/

theorem wotsEvalRank_spec {image : Image} {base : Word}
    (hcode : CodeAt image base WOTS_RANK_CODE)
    (Pre : MachineState → Prop)
    (hPre : ∀ u v : MachineState,
      (∀ a : Word, (a.toNat < 0x15E0 ∨ 0x1600 ≤ a.toNat) → v.getMem a = u.getMem a) → Pre u → Pre v)
    (Dig : Nat → MachineState → Prop)
    (hDig : ∀ r (u v : MachineState), (∀ a, v.getMem a = u.getMem a) → Dig r u → Dig r v)
    (US UC : Nat) (l : Fin 4)
    (hunr : ∀ (r : Nat) (u : MachineState), r < layerCount l → Pre u →
        u.pc = base + BitVec.ofNat 64 (4 * 102) →
        u.getReg .x10 = BitVec.ofNat 64 l.val →
        u.getReg .x11 = BitVec.ofNat 64 (r % 2 ^ 64) →
        u.getReg .x12 = BitVec.ofNat 64 (r / 2 ^ 64) →
        ∃ st cyc t, st ≤ US ∧ cyc ≤ UC ∧ Steps image u st cyc t ∧
          t.pc = u.getReg .x1 &&& ~~~1#64 ∧ Dig r t ∧
          RegsPreserved rankUnrankClob u t ∧ MemEqOutside [(0x1500, 0x15B0)] u t)
    (s : MachineState) (hpc : s.pc = base) (hpre : Pre s)
    (checkTarget : Bool) (target : Nat) (htgt : target < 2 ^ 64) (ans : BitVec 256)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 l.val)
    (ha1 : s.getReg .x11 = if checkTarget then 1#64 else 0#64)
    (ha2 : s.getReg .x12 = BitVec.ofNat 64 target)
    (hm0 : s.getMem ADDR_HOUT = ans.extractLsb' 0 64)
    (hm1 : s.getMem (ADDR_HOUT + 8#64) = ans.extractLsb' 64 64)
    (hm2 : s.getMem (ADDR_HOUT + 16#64) = ans.extractLsb' 128 64)
    (hm3 : s.getMem (ADDR_HOUT + 24#64) = ans.extractLsb' 192 64) :
    let w := merkleWords ans
    let acc := rankAcc l w.1 w.2 checkTarget target
    ∃ st cyc t,
      st ≤ 70 + (if acc = true then US else 0) ∧
      cyc ≤ 100 + (if acc = true then UC else 0) ∧
      Steps image s st cyc t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10 = (if acc then 1#64 else 0#64) ∧
      t.getReg .x11 = (if acc then BitVec.ofNat 64 (rankVal w.1 w.2 % rankT l) else 0#64) ∧
      (acc = true → Dig (rankVal w.1 w.2 / rankT l) t) ∧
      RegsPreserved rankEvalClob s t ∧
      MemEqOutside [(0x1500, 0x1600)] s t := by
  intro w acc
  obtain ⟨k1, c1, u, hk1, hc1, hst1, hu_pc, hu28, hu29, hu15, hu16, hu17, hreg1, hmem1⟩ :=
    rk_head hcode l s hpc ans ha0 hm0 hm1 hm2 hm3
  have hT := rankT_cases l
  have hTpos : 0 < rankT l := by rcases hT with h | h | h <;> rw [h] <;> decide
  have hN := layerCount_lt l
  obtain ⟨u2, hst2, hu2_13, hu2_14, hu2_31, hu2_pc, hreg2, hmem2⟩ :=
    rk_div hcode u hu_pc (rankT l) (layerCount l) hT hN w.1 w.2 hu28 hu29 hu15 hu17
  obtain ⟨v, hvdef⟩ : ∃ v, v = w.1.toNat + 2 ^ 64 * w.2.toNat := ⟨_, rfl⟩
  rw [← hvdef] at hu2_13 hu2_14 hu2_31 hu2_pc
  have hvR : rankVal w.1 w.2 = v := hvdef.symm
  have hv_lt : v < 2 ^ 128 := by
    have h1 := w.1.isLt; have h2 := w.2.isLt; rw [hvdef]
    calc w.1.toNat + 2 ^ 64 * w.2.toNat < 2 ^ 64 + 2 ^ 64 * w.2.toNat := by omega
      _ = 2 ^ 64 * (w.2.toNat + 1) := by ring
      _ ≤ 2 ^ 64 * 2 ^ 64 := Nat.mul_le_mul_left _ (by omega)
      _ = 2 ^ 128 := by norm_num
  have hqh_lt : v / rankT l / 2 ^ 64 < 2 ^ 64 := by
    have : v / rankT l ≤ v := Nat.div_le_self _ _
    have : v / rankT l / 2 ^ 64 ≤ v / 2 ^ 64 := Nat.div_le_div_right this
    have : v / 2 ^ 64 < 2 ^ 64 := by
      rw [Nat.div_lt_iff_lt_mul (by norm_num)]; calc v < 2 ^ 128 := hv_lt
        _ = 2 ^ 64 * 2 ^ 64 := by norm_num
    omega
  have hrlo_lt : v / rankT l % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (by norm_num)
  have hNh_lt : layerCount l / 2 ^ 64 < 2 ^ 64 := by
    rw [Nat.div_lt_iff_lt_mul (by norm_num)]; calc layerCount l < 2 ^ 128 := hN
      _ = 2 ^ 64 * 2 ^ 64 := by norm_num
  have hNl_lt : layerCount l % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (by norm_num)
  have hc_lt : v % rankT l < 2 ^ 64 := lt_of_lt_of_le (Nat.mod_lt _ hTpos) (by rcases hT with h | h | h <;> rw [h] <;> decide)
  have hvalid_iff : v / rankT l < layerCount l ↔ (v / rankT l / 2 ^ 64 < layerCount l / 2 ^ 64 ∨
      (v / rankT l / 2 ^ 64 = layerCount l / 2 ^ 64 ∧ v / rankT l % 2 ^ 64 < layerCount l % 2 ^ 64)) := by
    have h := rank_lt_iff (v / rankT l / 2 ^ 64) (v / rankT l % 2 ^ 64) (layerCount l) hrlo_lt
    rwa [Nat.div_add_mod'] at h
  -- registers at u2 (= s's except the head/div clobbers)
  have hu2_eq : ∀ reg, reg ∉ [.x5, .x6, .x7, .x13, .x14, .x15, .x16, .x17, .x28, .x29, .x30, .x31] →
      u2.getReg reg = s.getReg reg := fun reg hreg => by
    rw [hreg2 reg (fun hm => hreg (reg_mem_of_subset rfl hm)), hreg1 reg (fun hm => hreg (reg_mem_of_subset rfl hm))]
  have hu2_16 : u2.getReg .x16 = BitVec.ofNat 64 (layerCount l % 2 ^ 64) := by rw [hreg2 .x16 (by decide), hu16]
  have hu2_17 : u2.getReg .x17 = BitVec.ofNat 64 (layerCount l / 2 ^ 64) := by rw [hreg2 .x17 (by decide), hu17]
  -- validity branches [79..81]
  obtain ⟨u5, k5, c5, hst5, hk5, hc5, hu5_pc, hreg5, hmem5⟩ : ∃ u5 k5 c5, Steps image u2 k5 c5 u5 ∧ k5 ≤ 2 ∧
      c5 ≤ 2 ∧ u5.pc = (if v / rankT l < layerCount l then base + BitVec.ofNat 64 (4 * 82)
        else base + BitVec.ofNat 64 (4 * 99)) ∧
      RegsPreserved [] u2 u5 ∧ (∀ a, u5.getMem a = u2.getMem a) := by
    by_cases hA : v / rankT l / 2 ^ 64 < layerCount l / 2 ^ 64
    · refine ⟨u2, 0, 0, Steps.refl u2, by omega, by omega, ?_, RegsPreserved.refl _ _, fun _ => rfl⟩
      rw [hu2_pc, if_pos hA, if_pos (hvalid_iff.mpr (Or.inl hA))]
    · rw [if_neg hA] at hu2_pc
      have hsubC2 : CodeAt image (base + BitVec.ofNat 64 (4 * 80)) rkBlkC2 := CodeAt.sub hcode 80 1 (by decide)
      have hstC2 := symRun_reloc rkSymC2 rkIndepC2 hsubC2 u2 hu2_pc
        (by simp [Result.obligs, rkSymC2.res, Oblig.all])
      set u3 := rkSymC2.res.st.toState u2 (rkSymC2.res.pc.eval u2 + ((base + BitVec.ofNat 64 (4 * 80)) - 0x1000#64))
        with hu3
      have hreg3 : RegsPreserved [] u2 u3 := SymState.regsPreserved (by decide) u2 _
      have hmem3 : ∀ a, u3.getMem a = u2.getMem a := SymState.memEq_of_nil rkMemNilC2 u2 _
      by_cases hB : v / rankT l / 2 ^ 64 = layerCount l / 2 ^ 64
      · have hu3_pc : u3.pc = base + BitVec.ofNat 64 (4 * 81) := by
          simp only [hu3, SymState.toState_pc, rkSymC2.res, E.eval, CmpOp.eval, hu2_13, hu2_17,
            bv_ne_ofNat hqh_lt hNh_lt, hB, decide_true, Bool.not_true, bne_self_eq_false, Bool.false_eq_true,
            ↓reduceIte]
          exact bv_reloc_off base _ _ _ rfl
        have hsubC3 : CodeAt image (base + BitVec.ofNat 64 (4 * 81)) rkBlkC3 := CodeAt.sub hcode 81 1 (by decide)
        have hstC3 := symRun_reloc rkSymC3 rkIndepC3 hsubC3 u3 hu3_pc
          (by simp [Result.obligs, rkSymC3.res, Oblig.all])
        set u4 := rkSymC3.res.st.toState u3 (rkSymC3.res.pc.eval u3 + ((base + BitVec.ofNat 64 (4 * 81)) - 0x1000#64))
          with hu4
        have hreg4 : RegsPreserved [] u3 u4 := SymState.regsPreserved (by decide) u3 _
        have hmem4 : ∀ a, u4.getMem a = u3.getMem a := SymState.memEq_of_nil rkMemNilC3 u3 _
        refine ⟨u4, _, _, hstC2.trans hstC3, by simp [rkSymC2.res, rkSymC3.res], by simp [rkSymC2.res, rkSymC3.res],
          ?_, fun r _ => by rw [hreg4 r (by simp), hreg3 r (by simp)], fun a => by rw [hmem4 a, hmem3 a]⟩
        have hu3_14 : u3.getReg .x14 = BitVec.ofNat 64 (v / rankT l % 2 ^ 64) := by rw [hreg3 .x14 (by simp), hu2_14]
        have hu3_16 : u3.getReg .x16 = BitVec.ofNat 64 (layerCount l % 2 ^ 64) := by rw [hreg3 .x16 (by simp), hu2_16]
        by_cases hC : v / rankT l % 2 ^ 64 < layerCount l % 2 ^ 64
        · have hval : v / rankT l < layerCount l := hvalid_iff.mpr (Or.inr ⟨hB, hC⟩)
          rw [if_pos hval]
          simp only [hu4, SymState.toState_pc, rkSymC3.res, E.eval, CmpOp.eval, hu3_14, hu3_16,
            bv_uge_ofNat hrlo_lt hNl_lt, show ¬ (layerCount l % 2 ^ 64 ≤ v / rankT l % 2 ^ 64) by omega,
            decide_false, Bool.false_eq_true, ↓reduceIte]
          exact bv_reloc_off base _ _ _ rfl
        · have hval : ¬ v / rankT l < layerCount l := fun h => by
            rcases hvalid_iff.mp h with h1 | ⟨_, h2⟩
            · exact hA h1
            · exact hC h2
          rw [if_neg hval]
          simp only [hu4, SymState.toState_pc, rkSymC3.res, E.eval, CmpOp.eval, hu3_14, hu3_16,
            bv_uge_ofNat hrlo_lt hNl_lt, show layerCount l % 2 ^ 64 ≤ v / rankT l % 2 ^ 64 by omega,
            decide_true, ↓reduceIte]
          exact bv_reloc_off base _ _ _ rfl
      · have hval : ¬ v / rankT l < layerCount l := fun h => by
          rcases hvalid_iff.mp h with h1 | ⟨h2, _⟩
          · exact hA h1
          · exact hB h2
        refine ⟨u3, _, _, hstC2, by simp [rkSymC2.res], by simp [rkSymC2.res], ?_, hreg3, hmem3⟩
        rw [if_neg hval]
        simp only [hu3, SymState.toState_pc, rkSymC2.res, E.eval, CmpOp.eval, hu2_13, hu2_17,
          bv_ne_ofNat hqh_lt hNh_lt, hB, decide_false, Bool.not_false, ↓reduceIte]
        exact bv_reloc_off base _ _ _ rfl
  have hu5_eq : ∀ reg, u5.getReg reg = u2.getReg reg := fun reg => hreg5 reg (by simp)
  -- fail exit shared by both failing cases
  have hfinFail : ∀ (u7 : MachineState) (k7 c7 : Nat), u7.pc = base + BitVec.ofNat 64 (4 * 99) →
      Steps image s k7 c7 u7 → k7 ≤ 54 → c7 ≤ 81 → (∀ reg, u7.getReg reg = u2.getReg reg) →
      (∀ a, u7.getMem a = s.getMem a) → acc = false →
      ∃ st cyc t,
        st ≤ 70 + (if acc = true then US else 0) ∧
        cyc ≤ 100 + (if acc = true then UC else 0) ∧
        Steps image s st cyc t ∧
        t.pc = s.getReg .x1 &&& ~~~1#64 ∧
        t.getReg .x10 = (if acc then 1#64 else 0#64) ∧
        t.getReg .x11 = (if acc then BitVec.ofNat 64 (rankVal w.1 w.2 % rankT l) else 0#64) ∧
        (acc = true → Dig (rankVal w.1 w.2 / rankT l) t) ∧
        RegsPreserved rankEvalClob s t ∧
        MemEqOutside [(0x1500, 0x1600)] s t := by
    intro u7 k7 c7 hu7_pc hst7 hk7 hc7 hu7_eq hmem7 haccF
    obtain ⟨t, hstF, htpc, ht10, ht11, hregF, hmemF⟩ := rk_fail hcode u7 hu7_pc
    refine ⟨_, _, t, by rw [haccF]; simp; omega, by rw [haccF]; simp; omega, hst7.trans hstF, ?_,
      by rw [haccF, ht10]; rfl, by rw [haccF, ht11]; rfl, fun h => absurd (haccF.symm.trans h) Bool.false_ne_true,
      fun reg hreg => ?_, fun a _ => by rw [hmemF a, hmem7 a]⟩
    · rw [htpc, hu7_eq .x1, hu2_eq .x1 (by decide)]
    · rw [hregF reg (fun hm => hreg (reg_mem_of_subset rfl hm)), hu7_eq reg,
        hu2_eq reg (fun hm => hreg (reg_mem_of_subset rfl hm))]
  by_cases hval : v / rankT l < layerCount l
  · rw [if_pos hval] at hu5_pc
    -- target test [82..83]
    obtain ⟨u6, k6, c6, hst6, hk6, hc6, hu6_pc, hreg6, hmem6⟩ : ∃ u6 k6 c6, Steps image u5 k6 c6 u6 ∧ k6 ≤ 2 ∧
        c6 ≤ 2 ∧ u6.pc = (if (!checkTarget || decide (v % rankT l = target)) = true
          then base + BitVec.ofNat 64 (4 * 84) else base + BitVec.ofNat 64 (4 * 99)) ∧
        RegsPreserved [] u5 u6 ∧ (∀ a, u6.getMem a = u5.getMem a) := by
      have hsubOk : CodeAt image (base + BitVec.ofNat 64 (4 * 82)) rkBlkOk := CodeAt.sub hcode 82 1 (by decide)
      have hstOk := symRun_reloc rkSymOk rkIndepOk hsubOk u5 hu5_pc
        (by simp [Result.obligs, rkSymOk.res, Oblig.all])
      set u3 := rkSymOk.res.st.toState u5 (rkSymOk.res.pc.eval u5 + ((base + BitVec.ofNat 64 (4 * 82)) - 0x1000#64))
        with hu3
      have hreg3 : RegsPreserved [] u5 u3 := SymState.regsPreserved (by decide) u5 _
      have hmem3 : ∀ a, u3.getMem a = u5.getMem a := SymState.memEq_of_nil rkMemNilOk u5 _
      have hu5_11 : u5.getReg .x11 = if checkTarget then 1#64 else 0#64 := by
        rw [hu5_eq, hu2_eq .x11 (by decide), ha1]
      cases checkTarget with
      | false =>
        refine ⟨u3, _, _, hstOk, by simp [rkSymOk.res], by simp [rkSymOk.res], ?_, hreg3, hmem3⟩
        simp only [Bool.not_false, Bool.true_or, ↓reduceIte]
        simp only [hu3, SymState.toState_pc, rkSymOk.res, E.eval, CmpOp.eval, hu5_11, Bool.false_eq_true,
          ↓reduceIte, beq_self_eq_true]
        exact bv_reloc_off base _ _ _ rfl
      | true =>
        have hu3_pc : u3.pc = base + BitVec.ofNat 64 (4 * 83) := by
          simp only [hu3, SymState.toState_pc, rkSymOk.res, E.eval, CmpOp.eval, hu5_11, ↓reduceIte,
            show ((1#64 : Word) == 0#64) = false from rfl, Bool.false_eq_true]
          exact bv_reloc_off base _ _ _ rfl
        have hsubTg : CodeAt image (base + BitVec.ofNat 64 (4 * 83)) rkBlkTg := CodeAt.sub hcode 83 1 (by decide)
        have hstTg := symRun_reloc rkSymTg rkIndepTg hsubTg u3 hu3_pc
          (by simp [Result.obligs, rkSymTg.res, Oblig.all])
        set u4 := rkSymTg.res.st.toState u3 (rkSymTg.res.pc.eval u3 + ((base + BitVec.ofNat 64 (4 * 83)) - 0x1000#64))
          with hu4
        have hreg4 : RegsPreserved [] u3 u4 := SymState.regsPreserved (by decide) u3 _
        have hmem4 : ∀ a, u4.getMem a = u3.getMem a := SymState.memEq_of_nil rkMemNilTg u3 _
        have hu3_31 : u3.getReg .x31 = BitVec.ofNat 64 (v % rankT l) := by
          rw [hreg3 .x31 (by simp), hu5_eq, hu2_31]
        have hu3_12 : u3.getReg .x12 = BitVec.ofNat 64 target := by
          rw [hreg3 .x12 (by simp), hu5_eq, hu2_eq .x12 (by decide), ha2]
        refine ⟨u4, _, _, hstOk.trans hstTg, by simp [rkSymOk.res, rkSymTg.res], by simp [rkSymOk.res, rkSymTg.res],
          ?_, fun r _ => by rw [hreg4 r (by simp), hreg3 r (by simp)], fun a => by rw [hmem4 a, hmem3 a]⟩
        simp only [hu4, SymState.toState_pc, rkSymTg.res, E.eval, CmpOp.eval, hu3_31, hu3_12,
          bv_ne_ofNat hc_lt htgt, Bool.not_true, Bool.false_or]
        by_cases hct : v % rankT l = target
        · simp only [hct, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          exact bv_reloc_off base _ _ _ rfl
        · simp only [hct, decide_false, Bool.not_false, ↓reduceIte, Bool.false_eq_true]
          exact bv_reloc_off base _ _ _ rfl
    have hu6_eq : ∀ reg, u6.getReg reg = u2.getReg reg := fun reg => by rw [hreg6 reg (by simp), hu5_eq]
    by_cases htg : (!checkTarget || decide (v % rankT l = target)) = true
    · -- accept
      have haccT : acc = true := by
        simp only [acc, rankAcc, hvR, hval, decide_true, Bool.true_and]; exact htg
      rw [if_pos htg] at hu6_pc
      have hpre6 : Pre u6 := hPre s u6 (fun a _ => by rw [hmem6 a, hmem5 a, hmem2 a, hmem1 a]) hpre
      obtain ⟨stA, cycA, t, hstA_le, hcycA_le, hstA, htpc, ht10, ht11, hdigT, ht1, ht8, ht12, hregT, hmemT⟩ :=
        rk_acc hcode Pre hPre Dig hDig US UC l hunr (v / rankT l) (v % rankT l) hval u6 hu6_pc hpre6
          (by rw [hu6_eq, hu2_eq .x10 (by decide), ha0])
          (by rw [hu6_eq, hu2_13])
          (by rw [hu6_eq, hu2_14])
          (by rw [hu6_eq, hu2_31])
      refine ⟨_, _, t, ?_, ?_, (((hst1.trans hst2).trans hst5).trans hst6).trans hstA, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [haccT]; simp only [rkSymDiv.res, ↓reduceIte]; omega
      · rw [haccT]; simp only [rkSymDiv.res, ↓reduceIte]; omega
      · rw [htpc, hu6_eq, hu2_eq .x1 (by decide)]
      · rw [haccT, ht10]; rfl
      · rw [haccT, ht11, hvR]; rfl
      · intro _; rw [hvR]; exact hdigT
      · intro reg hreg
        by_cases h1 : reg = .x1
        · subst h1; rw [ht1, hu6_eq, hu2_eq .x1 (by decide)]
        by_cases h8 : reg = .x8
        · subst h8; rw [ht8, hu6_eq, hu2_eq .x8 (by decide)]
        by_cases h12 : reg = .x12
        · subst h12; rw [ht12, hu6_eq, hu2_eq .x12 (by decide)]
        rw [hregT reg (reg_not_unrankClob reg hreg h1 h8 h12), hu6_eq,
          hu2_eq reg (fun hm => hreg (reg_mem_of_subset rfl hm))]
      · intro a ha
        have ha' := ha (0x1500, 0x1600) (by simp)
        rw [hmemT a ha', hmem6 a, hmem5 a, hmem2 a, hmem1 a]
    · -- target mismatch
      have haccF : acc = false := by
        simp only [acc, rankAcc, hvR, hval, decide_true, Bool.true_and]; simpa using htg
      rw [if_neg htg] at hu6_pc
      exact hfinFail u6 _ _ hu6_pc (((hst1.trans hst2).trans hst5).trans hst6)
        (by simp only [rkSymDiv.res]; omega) (by simp only [rkSymDiv.res]; omega) hu6_eq
        (fun a => by rw [hmem6 a, hmem5 a, hmem2 a, hmem1 a]) haccF
  · -- invalid
    have haccF : acc = false := by simp [acc, rankAcc, hvR, hval]
    rw [if_neg hval] at hu5_pc
    exact hfinFail u5 _ _ hu5_pc ((hst1.trans hst2).trans hst5)
      (by simp only [rkSymDiv.res]; omega) (by simp only [rkSymDiv.res]; omega) hu5_eq
      (fun a => by rw [hmem5 a, hmem2 a, hmem1 a]) haccF

end ShrincsGolfCandidate.F5_2871.Machine.WotsEvalRank
