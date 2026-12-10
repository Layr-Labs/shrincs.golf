import ShrincsGolfCandidate.M167_2832.Machine.Base
import ShrincsGolfCandidate.M167_2832.Machine.Rodata
import ShrincsGolfCandidate.M167_2832.Machine.MemPreds
import ShrincsGolfCandidate.M167_2832.HMsgCode
import ShrincsGolfCandidate.M167_2832.BgsCode

/-!
# `M167_2832` Sign HMsg & BGS Unranker Specifications (`SgHMsgProof.lean`)

Proves exact RV64IM semantics for the three HMsg / BGS-codebook leaf subroutines:
1. `unrankCw_spec` (`unrank_cw`, 32 insns) — matches `BgsCode.unrankRec` for shapes `0, 1, 2`.
2. `checkHMsg_spec` (`check_hmsg`, 40 insns) — matches `hMsgCond`, `hMsgGateVal % HMSG_T_MSG`,
   `lf3`, `lf2`.
3. `decodeHMsgFields_spec` (`decode_hmsg_fields`, 109 insns) — populates `ADDR_POS..ADDR_BGS_RK`
   matching `mkGoodDigestOfAns`.
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.SgUnrankCwProof

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.BgsCode
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.M167_2832.Machine.Images
open ShrincsGolfCandidate.M167_2832.Machine.AutoLayout
open ShrincsGolfCandidate.M167_2832.Machine.Base
open ShrincsGolfCandidate.M167_2832.Machine.Rodata
open ShrincsGolfCandidate.M167_2832.Machine.MemPreds

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

/-! ### Reusable Symbolic-State & Memory Helpers for `Sg*` Proofs -/

theorem regsPreserved_of_sym {clob : List Reg} {st : SymState}
    (h : regFilePreserved clob st.regs = true) (s : MachineState) (pc : Word) :
    RegsPreserved clob s (st.toState s pc) :=
  SymState.regsPreserved h s pc

theorem memEqOutside_of_sym_empty {st : SymState}
    (h : st.mem = []) (s : MachineState) (pc : Word) :
    MemEqOutside [] s (st.toState s pc) := fun a _ =>
  SymState.memEq_of_nil h s pc a

theorem _root_.ShrincsGolfCandidate.M167_2832.Machine.Base.RegsPreserved.sgComp
    {c : List Reg} {s t u : MachineState}
    (h1 : RegsPreserved c s t) (h2 : RegsPreserved c t u) : RegsPreserved c s u :=
  h1.trans h2 (fun _ h => h) (fun _ h => h)

theorem _root_.ShrincsGolfCandidate.M167_2832.Machine.Base.RegsPreserved.sgWeaken
    {c1 c2 : List Reg} {s t : MachineState}
    (h : RegsPreserved c1 s t) (hsub : ∀ r ∈ c1, r ∈ c2) : RegsPreserved c2 s t :=
  h.mono hsub

theorem _root_.ShrincsGolfCandidate.M167_2832.Machine.Base.MemEqOutside.sgWeaken
    {r1 r2 : List (Nat × Nat)} {s t : MachineState}
    (h : MemEqOutside r1 s t)
    (hsub : ∀ rng1 ∈ r1, ∃ rng2 ∈ r2, rng2.1 ≤ rng1.1 ∧ rng1.2 ≤ rng2.2) :
    MemEqOutside r2 s t := by
  refine h.mono fun a ha rng1 hrng1 => ?_
  obtain ⟨rng2, hrng2, hlo, hhi⟩ := hsub rng1 hrng1
  rcases ha rng2 hrng2 with hlt | hge
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)

theorem sgMemEval_cons_eq {s : MachineState} {a : Word} {k : Addr} {v : E} {m : SymMem}
    (h : a = k.eval s) : memEval s ((k, v) :: m) a = v.eval s := by
  simp [memEval, h]

theorem sgMemEval_cons_ne {s : MachineState} {a : Word} {k : Addr} {v : E} {m : SymMem}
    (h : a ≠ k.eval s) : memEval s ((k, v) :: m) a = memEval s m a := by
  simp [memEval, h]


theorem sgEval_ite_true {s : MachineState} {op : CmpOp} {x y a b : E}
    (h : op.eval (x.eval s) (y.eval s) = true) :
    (E.ite op x y a b).eval s = a.eval s := by
  simp [E.eval, h]

theorem sgEval_ite_false {s : MachineState} {op : CmpOp} {x y a b : E}
    (h : op.eval (x.eval s) (y.eval s) = false) :
    (E.ite op x y a b).eval s = b.eval s := by
  simp [E.eval, h]

theorem sgMemEq_nil_weaken {r : List (Nat × Nat)} {s t : MachineState}
    (h : MemEqOutside [] s t) : MemEqOutside r s t := fun a _ => h a (by simp)

private theorem bgsShape_cap_lt (sh : Nat) (hsh : sh < 3) (i : Nat) (hi : i < (bgsShapeOf sh).m) :
    (bgsShapeOf sh).caps ⟨i, hi⟩ < 256 := by
  have hi4 : i < 4 := by
    rcases sh with _ | _ | _ | k
    · simpa [bgsShapeOf, shape0] using hi
    · simpa [bgsShapeOf, shapeM] using hi
    · have : i < 3 := by simpa [bgsShapeOf, shapeL] using hi
      omega
    · omega
  have hchk : ∀ (si : Fin 3) (j : Fin 4) (hj : j.val < (bgsShapeOf si.val).m),
      (bgsShapeOf si.val).caps ⟨j.val, hj⟩ < 256 := by decide
  exact hchk ⟨sh, hsh⟩ ⟨i, hi4⟩ hi


theorem sh_3  : ((3#64 : Word).toNat % 64) = 3 := rfl
theorem sh_4  : ((4#64 : Word).toNat % 64) = 4 := rfl
theorem sh_5  : ((5#64 : Word).toNat % 64) = 5 := rfl
theorem sh_10 : ((10#64 : Word).toNat % 64) = 10 := rfl
theorem sh_19 : ((19#64 : Word).toNat % 64) = 19 := rfl
theorem sh_20 : ((20#64 : Word).toNat % 64) = 20 := rfl
theorem sh_24 : ((24#64 : Word).toNat % 64) = 24 := rfl
theorem sh_28 : ((28#64 : Word).toNat % 64) = 28 := rfl
theorem sh_29 : ((29#64 : Word).toNat % 64) = 29 := rfl

theorem bv_ult_iff (x y : Word) : BitVec.ult x y = true ↔ x.toNat < y.toNat := by
  simp [BitVec.ult]

theorem bv_not_ult_iff (x y : Word) : (!BitVec.ult x y) = true ↔ y.toNat ≤ x.toNat := by
  simp [BitVec.ult]

/-! ### Shared Memory Predicates & BitVec Helpers -/

/-- `ADDR_HOUT[0..31]` holds the 4 little-endian 64-bit words of `ans : BitVec 256`. -/
def HOutAt (s : MachineState) (ans : BitVec 256) : Prop :=
  s.getMem ADDR_HOUT = hMsgW0 ans ∧
  s.getMem (ADDR_HOUT + 8#64) = hMsgW1 ans ∧
  s.getMem (ADDR_HOUT + 16#64) = hMsgW2 ans ∧
  s.getMem (ADDR_HOUT + 24#64) = hMsgW3 ans

theorem HOutAt.of_writeHash {s : MachineState} (ha2 : s.getReg .x12 = ADDR_HOUT) (ans : BitVec 256) :
    HOutAt (writeHash s ans) ans := by
  have hw := writeHash_getMem_words s ans
  rw [ha2] at hw
  exact hw

theorem HOutAt.of_memEqOutside {ranges : List (Nat × Nat)} {s t : MachineState} {ans : BitVec 256}
    (h : HOutAt s ans) (hm : MemEqOutside ranges s t)
    (hdisj : ∀ rng ∈ ranges, rng.2 ≤ 0x1040 ∨ 0x1060 ≤ rng.1) : HOutAt t ans := by
  have hget : ∀ off : Word, off.toNat < 32 → t.getMem (ADDR_HOUT + off) = s.getMem (ADDR_HOUT + off) := by
    intro off hoff
    apply hm; intro rng hrng
    have ha : (ADDR_HOUT + off).toNat = 0x1040 + off.toNat := by
      rw [BitVec.toNat_add, show ADDR_HOUT.toNat = 0x1040 from rfl, Nat.mod_eq_of_lt (by omega)]
    rcases hdisj rng hrng with h1 | h2
    · exact Or.inr (by omega)
    · exact Or.inl (by omega)
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h0 := hget 0#64 (by decide); simp only [BitVec.add_zero] at h0; rw [h0, h.1]
  · rw [hget 8#64 (by decide), h.2.1]
  · rw [hget 16#64 (by decide), h.2.2.1]
  · rw [hget 24#64 (by decide), h.2.2.2]

/-- Contiguous memory footprint `[0x10e0, 0x1240)` written by `decode_hmsg_fields`. -/
abbrev hmsgFieldsRange : Nat × Nat := (0x10e0, 0x1240)

/-- Full decoded `H_msg` fields stored at `ADDR_POS .. ADDR_BGS_RK + 88`. -/
def DecodedHMsgAt (s : MachineState) (gd : GoodDigest) (carry : Word) : Prop :=
  s.getMem ADDR_POS = BitVec.ofNat 64 gd.posNat ∧
  (∀ l < 4, s.getMem (ADDR_POS + BitVec.ofNat 64 (8 + 8 * l)) = BitVec.ofNat 64 (gd.htLeafAt l)) ∧
  s.getMem (ADDR_POS + 40#64) = carry ∧
  s.getMem ADDR_UINIT = BitVec.ofNat 64 gd.uInit.val ∧
  (∀ r < 12, s.getMem (ADDR_LEAVES + BitVec.ofNat 64 (8 * r)) = BitVec.ofNat 64 (gd.leaf r)) ∧
  (∀ r < 12, s.getMem (ADDR_OWNERS + BitVec.ofNat 64 (8 * r)) = BitVec.ofNat 64 (gd.owner r)) ∧
  (∀ r < 12, s.getMem (ADDR_BGS_RK + BitVec.ofNat 64 (8 * r)) = BitVec.ofNat 64 (gd.rank r))

theorem DecodedHMsgAt.of_memEqOutside {ranges : List (Nat × Nat)} {s t : MachineState}
    {gd : GoodDigest} {carry : Word}
    (h : DecodedHMsgAt s gd carry) (hm : MemEqOutside ranges s t)
    (hdisj : ∀ rng ∈ ranges, rng.2 ≤ 0x10e0 ∨ 0x1240 ≤ rng.1) : DecodedHMsgAt t gd carry := by
  have hget : ∀ a : Word, 0x10e0 ≤ a.toNat → a.toNat < 0x1240 → t.getMem a = s.getMem a := by
    intro a hlo hhi
    apply hm; intro rng hrng
    rcases hdisj rng hrng with h1 | h2
    · exact Or.inr (by omega)
    · exact Or.inl (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hget ADDR_POS (by decide) (by decide), h.1]
  · intro l hl
    rw [hget _ (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_POS]; omega)
      (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_POS]; omega), h.2.1 l hl]
  · rw [hget _ (by decide) (by decide), h.2.2.1]
  · rw [hget ADDR_UINIT (by decide) (by decide), h.2.2.2.1]
  · intro r hr
    rw [hget _ (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_LEAVES]; omega)
      (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_LEAVES]; omega), h.2.2.2.2.1 r hr]
  · intro r hr
    rw [hget _ (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_OWNERS]; omega)
      (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_OWNERS]; omega), h.2.2.2.2.2.1 r hr]
  · intro r hr
    rw [hget _ (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_BGS_RK]; omega)
      (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_BGS_RK]; omega), h.2.2.2.2.2.2 r hr]

theorem bv_and_mask_toNat (x : Word) (k : Nat) (hk : k < 64) :
    (x &&& BitVec.ofNat 64 (2 ^ k - 1)).toNat = x.toNat % 2 ^ k := by
  rw [BitVec.toNat_and, bv_ofNat_toNat_of_lt (by
    have : 2 ^ k ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) (by omega)
    have : 0 < 2 ^ k := Nat.pow_pos (by decide); omega)]
  exact Nat.and_two_pow_sub_one_eq_mod x.toNat k

theorem bv_shr_toNat (x : Word) (k : Nat) :
    (x >>> k).toNat = x.toNat / 2 ^ k := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

private theorem bv_byte_zext (b : BitVec 8) :
    b.zeroExtend 64 = BitVec.ofNat 64 b.toNat := by
  apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]

private theorem bv_ofNat_mod_64 {n : Nat} (hn : n < 256) :
    (BitVec.ofNat 8 n).zeroExtend 64 = BitVec.ofNat 64 n := by
  rw [bv_byte_zext, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]

private theorem accessValid_rodata {n : Nat} (hn : n < 1040) :
    accessValid (DATA_BASE + BitVec.ofNat 64 n) 1 = true := by
  apply accessValid_of_nat _ 1
  · rw [rodata_addr_toNat n hn]; unfold RODATA_LO MEMORY_BYTES; omega
  · exact Nat.mod_one _

/-! ============================================================================
    SECTION 1: `unrank_cw` (32 insns) — Exact match to `BgsCode.unrankRec`
    ============================================================================ -/

private def ucwPro0  : List (BitVec 32) := CODE_unrank_cw.take 4
private def ucwPro1  : List (BitVec 32) := (CODE_unrank_cw.drop 7).take 3
private def ucwIHead : List (BitVec 32) := (CODE_unrank_cw.drop 10).take 1
private def ucwLimBr : List (BitVec 32) := (CODE_unrank_cw.drop 12).take 1
private def ucwLimMv : List (BitVec 32) := (CODE_unrank_cw.drop 13).take 1
private def ucwIRow  : List (BitVec 32) := (CODE_unrank_cw.drop 14).take 4
private def ucwDAddr : List (BitVec 32) := (CODE_unrank_cw.drop 18).take 2
private def ucwDBr   : List (BitVec 32) := (CODE_unrank_cw.drop 21).take 1
private def ucwDNext : List (BitVec 32) := (CODE_unrank_cw.drop 22).take 3
private def ucwPick  : List (BitVec 32) := (CODE_unrank_cw.drop 25).take 6

shrincs_block ucwPro0Sym  := symRun {} ucwPro0  0x1000#64 8
shrincs_block ucwPro1Sym  := symRun {} ucwPro1  0x1000#64 8
shrincs_block ucwIHeadSym := symRun {} ucwIHead 0x1000#64 4
shrincs_block ucwLimBrSym := symRun {} ucwLimBr 0x1000#64 4
shrincs_block ucwLimMvSym := symRun {} ucwLimMv 0x1000#64 4
shrincs_block ucwIRowSym  := symRun {} ucwIRow  0x1000#64 8
shrincs_block ucwDAddrSym := symRun {} ucwDAddr 0x1000#64 6
shrincs_block ucwDBrSym   := symRun {} ucwDBr   0x1000#64 4
shrincs_block ucwDNextSym := symRun {} ucwDNext 0x1000#64 6
shrincs_block ucwPickSym  := symRun {} ucwPick  0x1000#64 10

private theorem ucwIndep0 : allPcIndep ucwPro0 = true := rfl
private theorem ucwIndep1 : allPcIndep ucwPro1 = true := rfl
private theorem ucwIndep2 : allPcIndep ucwIHead = true := rfl
private theorem ucwIndep3 : allPcIndep ucwLimBr = true := rfl
private theorem ucwIndep4 : allPcIndep ucwLimMv = true := rfl
private theorem ucwIndep5 : allPcIndep ucwIRow = true := rfl
private theorem ucwIndep6 : allPcIndep ucwDAddr = true := rfl
private theorem ucwIndep7 : allPcIndep ucwDBr = true := rfl
private theorem ucwIndep8 : allPcIndep ucwDNext = true := rfl
private theorem ucwIndep9 : allPcIndep ucwPick = true := rfl

def unrankCwClob : List Reg :=
  [.x5, .x6, .x7, .x11, .x13, .x14, .x15, .x16, .x17, .x28, .x29, .x30, .x31]

theorem unrankCwClob_sub_callerClob : ∀ r, r ∈ unrankCwClob → r ∈ callerClob := by
  have h : ∀ x ∈ unrankCwClob, x ∈ callerClob := by decide
  exact h

private theorem ucwPres0 : regFilePreserved unrankCwClob ucwPro0Sym.res.st.regs = true := rfl
private theorem ucwPres1 : regFilePreserved unrankCwClob ucwPro1Sym.res.st.regs = true := rfl
private theorem ucwPres9 : regFilePreserved unrankCwClob ucwPickSym.res.st.regs = true := rfl

private theorem ucwMem0 : ucwPro0Sym.res.st.mem = [] := rfl
private theorem ucwMem1 : ucwPro1Sym.res.st.mem = [] := rfl
private theorem ucwMem2 : ucwIHeadSym.res.st.mem = [] := rfl
private theorem ucwMem3 : ucwLimBrSym.res.st.mem = [] := rfl
private theorem ucwMem4 : ucwLimMvSym.res.st.mem = [] := rfl
private theorem ucwMem5 : ucwIRowSym.res.st.mem = [] := rfl
private theorem ucwMem6 : ucwDAddrSym.res.st.mem = [] := rfl
private theorem ucwMem7 : ucwDBrSym.res.st.mem = [] := rfl
private theorem ucwMem8 : ucwDNextSym.res.st.mem = [] := rfl

private theorem bgsShape_bounds (sh : Nat) (hsh : sh < 3) :
    (bgsShapeOf sh).m ≤ 4 ∧ (bgsShapeOf sh).E ≤ 21 ∧ bgsSwRowOf sh ≤ 8 ∧
    (bgsShapeOf sh).N = BgsCode.sw (bgsShapeOf sh) 0 (bgsShapeOf sh).E ∧
    (bgsShapeOf sh).N < 403 := by
  rcases sh with _ | _ | _ | k
  · exact ⟨by decide, by decide, by decide, sw_shape0.symm, by decide⟩
  · exact ⟨by decide, by decide, by decide, sw_shapeM.symm, by decide⟩
  · exact ⟨by decide, by decide, by decide, sw_shapeL.symm, by decide⟩
  · omega

/-- Inner digit search loop (`ucw_d_loop`, indices `18..24`), matching `BgsCode.unrankDigit`. -/
private theorem ucw_d_loop {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_unrank_cw)
    (sh i rem lim : Nat) (hsh : sh < 3) (hi : i < (bgsShapeOf sh).m)
    (hrem : rem ≤ (bgsShapeOf sh).E) (hlim : lim = min ((bgsShapeOf sh).caps ⟨i, hi⟩) rem) :
    ∀ (fuel d rk : Nat) (_hdf : d + fuel = lim + 1)
      (_hrk : rk < ∑ k ∈ Finset.range fuel, BgsCode.sw (bgsShapeOf sh) (i + 1) (rem - (d + k)))
      (s : MachineState),
      s.pc = base + 0x48#64 →
      RodataAt s →
      s.getReg .x7 = BitVec.ofNat 64 lim →
      s.getReg .x11 = BitVec.ofNat 64 rk →
      s.getReg .x14 = BitVec.ofNat 64 rem →
      s.getReg .x28 = DATA_BASE + RO_SW_BASE + BitVec.ofNat 64 (32 * (bgsSwRowOf sh + i)) →
      s.getReg .x29 = BitVec.ofNat 64 d →
      ∃ st cyc t, Steps image s st cyc t ∧
        cyc ≤ 7 * fuel ∧
        t.pc = base + 0x64#64 ∧
        RegsPreserved [.x11, .x29, .x30, .x31] s t ∧
        MemEqOutside [] s t ∧
        t.getReg .x29 = BitVec.ofNat 64 (BgsCode.unrankDigit (bgsShapeOf sh) i rem rk d fuel).1 ∧
        t.getReg .x11 = BitVec.ofNat 64 (BgsCode.unrankDigit (bgsShapeOf sh) i rem rk d fuel).2 := by
  intro fuel
  have hshB := bgsShape_bounds sh hsh
  have hlim_le : lim ≤ rem := by omega
  induction fuel with
  | zero => intro d rk _ hrk; simp at hrk
  | succ fuel ih =>
    intro d rk hdf hrk s hpc hro h7 h11 h14 h28 h29
    have hd_le : d ≤ lim := by omega
    have hrem_d : rem - d ≤ (bgsShapeOf sh).E := by omega
    have hcnt_lt : BgsCode.sw (bgsShapeOf sh) (i + 1) (rem - d) < 256 :=
      bgsSw_lt_256 sh hsh i hi (rem - d) hrem_d
    have hrk_sum : rk < BgsCode.sw (bgsShapeOf sh) (i + 1) (rem - d) +
        ∑ k ∈ Finset.range fuel, BgsCode.sw (bgsShapeOf sh) (i + 1) (rem - (d + 1 + k)) := by
      rw [Finset.sum_range_succ'] at hrk; simp only [Nat.add_zero] at hrk
      have hshf : (∑ k ∈ Finset.range fuel, BgsCode.sw (bgsShapeOf sh) (i + 1) (rem - (d + (k + 1)))) =
          ∑ k ∈ Finset.range fuel, BgsCode.sw (bgsShapeOf sh) (i + 1) (rem - (d + 1 + k)) := by
        apply Finset.sum_congr rfl; intro k _; rw [show d + (k + 1) = d + 1 + k by omega]
      rw [hshf] at hrk; omega
    have hrk_lt64 : rk < 2 ^ 64 := by
      have hsub_le : ∑ k ∈ Finset.range (fuel + 1), BgsCode.sw (bgsShapeOf sh) (i + 1) (rem - (d + k)) ≤
          256 * (fuel + 1) := by
        calc ∑ k ∈ Finset.range (fuel + 1), BgsCode.sw (bgsShapeOf sh) (i + 1) (rem - (d + k))
            ≤ ∑ _k ∈ Finset.range (fuel + 1), 256 := by
              apply Finset.sum_le_sum; intro k _
              exact le_of_lt (bgsSw_lt_256 sh hsh i hi _ (by omega))
          _ = (fuel + 1) * 256 := by simp
          _ = 256 * (fuel + 1) := Nat.mul_comm _ _
      omega
    -- Step 1: 18..19 (sub t5, a4, t4; add t5, t3, t5)
    have hblk6 := symRun_reloc ucwDAddrSym ucwIndep6 (CodeAt.sub hcode 18 2 (by decide)) s hpc
      (by trivial)
    set s1 := ucwDAddrSym.res.st.toState s (ucwDAddrSym.res.pc.eval s + ((base + 0x48#64) - 0x1000#64))
    have hs1_pc : s1.pc = base + 0x50#64 := by
      rw [SymState.toState_pc]; dsimp only [ucwDAddrSym.res, E.eval]
      exact bv_reloc_off base 0x48#64 0x1008#64 0x50#64 (by decide)
    have hs1_mem : MemEqOutside [] s s1 := memEqOutside_of_sym_empty ucwMem6 s _
    have hs1_ro : RodataAt s1 := hro.of_memEqOutside hs1_mem (by simp)
    have hs1_pres : RegsPreserved [.x11, .x29, .x30, .x31] s s1 :=
      regsPreserved_of_sym (by rfl : regFilePreserved [.x11, .x29, .x30, .x31] ucwDAddrSym.res.st.regs = true) s _
    have hs1_30 : s1.getReg .x30 =
        DATA_BASE + RO_SW_BASE + BitVec.ofNat 64 (32 * (bgsSwRowOf sh + i) + (rem - d)) := by
      rw [SymState.toState_getReg]; dsimp only [ucwDAddrSym.res, RegFile.get, E.eval, BinOp.eval]
      rw [h28, h14, h29, bv_ofNat_sub (by omega) (by omega)]
      try rw [BitVec.add_comm (BitVec.ofNat 64 (rem - d))]
      rw [BitVec.add_assoc (DATA_BASE + RO_SW_BASE), bv_ofNat_add, bv_ofNat_add]
    -- Step 2: insn 20 (lbu t6, 0(t5))
    have hf20 : fetch image s1 = some (.base (.LBU .x31 .x30 0#12)) := by
      have hw := CodeAt.fetch_at hcode 20 (CODE_unrank_cw.getD 20 0#32) (by decide) s1 hs1_pc
      have hd : decodeInstruction (CODE_unrank_cw.getD 20 0#32) = some (.base (.LBU .x31 .x30 0#12)) := rfl
      rw [hw, hd]
    have hv20 : accessValid (s1.getReg .x30 + signExtend12 0#12) 1 = true := by
      have haddr : s1.getReg .x30 + signExtend12 0#12 =
          DATA_BASE + BitVec.ofNat 64 (0x260 + 32 * (bgsSwRowOf sh + i) + (rem - d)) := by
        rw [hs1_30, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero, BitVec.add_assoc]
        congr 1; change BitVec.ofNat 64 0x260 + BitVec.ofNat 64 _ = _
        rw [bv_ofNat_add]; congr 1; omega
      rw [haddr]; exact accessValid_rodata (by omega)
    have hstep20 := Steps.of_lbu hf20 hv20
    set s2 := (s1.setReg .x31 ((s1.getByte (s1.getReg .x30 + signExtend12 0#12)).zeroExtend 64)).setPC (s1.pc + 4#64)
    have hs2_pc : s2.pc = base + 0x54#64 := by
      change s1.pc + 4#64 = base + 0x54#64; rw [hs1_pc, BitVec.add_assoc]; rfl
    have hs2_31 : s2.getReg .x31 = BitVec.ofNat 64 (BgsCode.sw (bgsShapeOf sh) (i + 1) (rem - d)) := by
      dsimp only [s2]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide),
        hs1_30, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero,
        hs1_ro.swByte sh hsh i hi (rem - d) hrem_d, bv_ofNat_mod_64 hcnt_lt]
    have hs2_mem : MemEqOutside [] s1 s2 := fun a _ => by
      dsimp only [s2]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg]
    have hs2_pres : RegsPreserved [.x11, .x29, .x30, .x31] s1 s2 := by
      intro r hr; dsimp only [s2]
      rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by intro h; subst h; exact hr (by simp))]
    have hs2_11 : s2.getReg .x11 = BitVec.ofNat 64 rk := by
      dsimp only [s2]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
        SymState.toState_getReg]; dsimp only [ucwDAddrSym.res, RegFile.get, E.eval]; exact h11
    have hs2_29 : s2.getReg .x29 = BitVec.ofNat 64 d := by
      dsimp only [s2]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
        SymState.toState_getReg]; dsimp only [ucwDAddrSym.res, RegFile.get, E.eval]; exact h29
    -- Step 3: insn 21 (bltu a1, t6, ucw_pick = +16)
    have hblk7 := symRun_reloc ucwDBrSym ucwIndep7 (CodeAt.sub hcode 21 1 (by decide)) s2 hs2_pc
      (by trivial)
    set s3 := ucwDBrSym.res.st.toState s2 (ucwDBrSym.res.pc.eval s2 + ((base + 0x54#64) - 0x1000#64))
    have hs3_mem : MemEqOutside [] s2 s3 := memEqOutside_of_sym_empty ucwMem7 s2 _
    have hs3_pres : RegsPreserved [.x11, .x29, .x30, .x31] s2 s3 :=
      regsPreserved_of_sym (by rfl : regFilePreserved [.x11, .x29, .x30, .x31] ucwDBrSym.res.st.regs = true) s2 _
    have hs2_lt_iff : BitVec.ult (s2.getReg .x11) (s2.getReg .x31) = true ↔
        rk < BgsCode.sw (bgsShapeOf sh) (i + 1) (rem - d) := by
      rw [bv_ult_iff, hs2_11, hs2_31, bv_ofNat_toNat_of_lt hrk_lt64, bv_ofNat_toNat_of_lt (by omega)]
    by_cases hlt : rk < BgsCode.sw (bgsShapeOf sh) (i + 1) (rem - d)
    · -- Branch taken to ucw_pick (base + 0x64)
      have hs3_pc : s3.pc = base + 0x64#64 := by
        rw [SymState.toState_pc]; dsimp only [ucwDBrSym.res]
        rw [sgEval_ite_true (by dsimp only [CmpOp.eval, E.eval]; exact hs2_lt_iff.mpr hlt)]; dsimp only [E.eval]
        exact bv_reloc_off base 0x54#64 0x1010#64 0x64#64 (by decide)
      refine ⟨4, 4, s3, hblk6.trans (hstep20.trans hblk7), by omega, hs3_pc,
        hs1_pres.sgComp (hs2_pres.sgComp hs3_pres),
        (hs1_mem.trans hs2_mem).trans hs3_mem, ?_, ?_⟩
      · unfold BgsCode.unrankDigit; rw [if_pos hlt]
        rw [SymState.toState_getReg]; dsimp only [ucwDBrSym.res, RegFile.get, E.eval]; exact hs2_29
      · unfold BgsCode.unrankDigit; rw [if_pos hlt]
        rw [SymState.toState_getReg]; dsimp only [ucwDBrSym.res, RegFile.get, E.eval]; exact hs2_11
    · -- Branch not taken -> insns 22..24
      have hfuel_pos : 0 < fuel := by
        by_contra h0; push Not at h0
        have hf0 : fuel = 0 := by omega
        subst hf0; simp at hrk_sum; omega
      have hs3_pc : s3.pc = base + 0x58#64 := by
        rw [SymState.toState_pc]; dsimp only [ucwDBrSym.res]
        rw [sgEval_ite_false (Bool.eq_false_iff.mpr (by dsimp only [CmpOp.eval, E.eval]; exact mt hs2_lt_iff.mp hlt))]; dsimp only [E.eval]
        exact bv_reloc_off base 0x54#64 0x1004#64 0x58#64 (by decide)
      have hblk8 := symRun_reloc ucwDNextSym ucwIndep8 (CodeAt.sub hcode 22 3 (by decide)) s3 hs3_pc
        (by trivial)
      set s4 := ucwDNextSym.res.st.toState s3 (ucwDNextSym.res.pc.eval s3 + ((base + 0x58#64) - 0x1000#64))
      have hs4_mem : MemEqOutside [] s3 s4 := memEqOutside_of_sym_empty ucwMem8 s3 _
      have hs4_pres : RegsPreserved [.x11, .x29, .x30, .x31] s3 s4 :=
        regsPreserved_of_sym (by rfl : regFilePreserved [.x11, .x29, .x30, .x31] ucwDNextSym.res.st.regs = true) s3 _
      have hpres_all := hs1_pres.sgComp (hs2_pres.sgComp (hs3_pres.sgComp hs4_pres))
      have hmem_all := ((hs1_mem.trans hs2_mem).trans hs3_mem).trans hs4_mem
      have hs3_7 : s3.getReg .x7 = BitVec.ofNat 64 lim := (hs1_pres.sgComp (hs2_pres.sgComp hs3_pres)) .x7 (by simp) |>.trans h7
      have hs3_29 : s3.getReg .x29 = BitVec.ofNat 64 d := by
        rw [SymState.toState_getReg]; dsimp only [ucwDBrSym.res, RegFile.get, E.eval]; exact hs2_29
      have hs3_11 : s3.getReg .x11 = BitVec.ofNat 64 rk := by
        rw [SymState.toState_getReg]; dsimp only [ucwDBrSym.res, RegFile.get, E.eval]; exact hs2_11
      have hs3_31 : s3.getReg .x31 = BitVec.ofNat 64 (BgsCode.sw (bgsShapeOf sh) (i + 1) (rem - d)) := by
        rw [SymState.toState_getReg]; dsimp only [ucwDBrSym.res, RegFile.get, E.eval]; exact hs2_31
      have hs4_pc : s4.pc = base + 0x48#64 := by
        rw [SymState.toState_pc]; dsimp only [ucwDNextSym.res]
        rw [sgEval_ite_true (by
          dsimp only [CmpOp.eval, E.eval, BinOp.eval]
          rw [bv_not_ult_iff, hs3_7, hs3_29, show (1#64 : Word) = BitVec.ofNat 64 1 from rfl,
            bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]; omega)]
        dsimp only [E.eval]
        exact bv_reloc_off base 0x58#64 0xff0#64 0x48#64 (by decide)
      have hs4_11 : s4.getReg .x11 = BitVec.ofNat 64 (rk - BgsCode.sw (bgsShapeOf sh) (i + 1) (rem - d)) := by
        rw [SymState.toState_getReg]; dsimp only [ucwDNextSym.res, RegFile.get, E.eval, BinOp.eval]
        rw [hs3_11, hs3_31, bv_ofNat_sub (by omega) hrk_lt64]
      have hs4_29 : s4.getReg .x29 = BitVec.ofNat 64 (d + 1) := by
        rw [SymState.toState_getReg]; dsimp only [ucwDNextSym.res, RegFile.get, E.eval, BinOp.eval]
        rw [hs3_29, show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
      obtain ⟨st', cyc', t, hsteps', hcyc', htpc, htpres, htmem, ht29, ht11⟩ :=
        ih (d + 1) (rk - BgsCode.sw (bgsShapeOf sh) (i + 1) (rem - d)) (by omega) (by omega) s4
          hs4_pc (hro.of_memEqOutside hmem_all (by simp))
          (hpres_all .x7 (by simp) |>.trans h7) hs4_11
          (hpres_all .x14 (by simp) |>.trans h14)
          (hpres_all .x28 (by simp) |>.trans h28) hs4_29
      refine ⟨7 + st', 7 + cyc', t,
        (hblk6.trans (hstep20.trans (hblk7.trans hblk8))).trans hsteps', by omega, htpc,
        hpres_all.sgComp htpres, hmem_all.trans htmem, ?_, ?_⟩
      · unfold BgsCode.unrankDigit; rw [if_neg hlt]; exact ht29
      · unfold BgsCode.unrankDigit; rw [if_neg hlt]; exact ht11

/-- Outer coordinate loop (`ucw_i_loop`, indices `10..30`), matching `BgsCode.unrankRec`. -/
private theorem ucw_i_loop {image : Image} {base outPtr : Word}
    (hcode : CodeAt image base CODE_unrank_cw)
    (sh : Nat) (hsh : sh < 3)
    (hout8 : outPtr.toNat % 8 = 0)
    (houtHi : outPtr.toNat + 8 * (bgsShapeOf sh).m ≤ RODATA_LO) :
    ∀ (k : Nat) (_hk : k ≤ (bgsShapeOf sh).m) (rem rk : Nat)
      (_hrem : rem ≤ (bgsShapeOf sh).E)
      (_hrk : rk < BgsCode.sw (bgsShapeOf sh) ((bgsShapeOf sh).m - k) rem)
      (s : MachineState),
      0 < k →
      s.pc = base + 0x28#64 →
      RodataAt s →
      s.getReg .x5 = DATA_BASE + RO_BGS_META + BitVec.ofNat 64 (8 * sh) →
      s.getReg .x11 = BitVec.ofNat 64 rk →
      s.getReg .x12 = outPtr →
      s.getReg .x13 = BitVec.ofNat 64 (bgsShapeOf sh).m →
      s.getReg .x14 = BitVec.ofNat 64 rem →
      s.getReg .x15 = BitVec.ofNat 64 (bgsSwRowOf sh) →
      s.getReg .x16 = DATA_BASE + RO_SW_BASE →
      s.getReg .x17 = BitVec.ofNat 64 ((bgsShapeOf sh).m - k) →
      ∃ st cyc t, Steps image s st cyc t ∧
        cyc ≤ 170 * k ∧
        t.pc = base + 0x7c#64 ∧
        RegsPreserved unrankCwClob s t ∧
        MemEqOutside [(outPtr.toNat + 8 * ((bgsShapeOf sh).m - k), outPtr.toNat + 8 * (bgsShapeOf sh).m)] s t ∧
        ∀ j < k, t.getMem (outPtr + BitVec.ofNat 64 (8 * ((bgsShapeOf sh).m - k + j))) =
          BitVec.ofNat 64 ((BgsCode.unrankRec (bgsShapeOf sh) ((bgsShapeOf sh).m - k) rem rk).getD j 0) := by
  intro k
  have hshB := bgsShape_bounds sh hsh
  induction k with
  | zero => intro _ _ _ _ _ _ hk0; omega
  | succ k ih =>
    intro hk rem rk hrem hrk s _ hpc hro h5 h11 h12 h13 h14 h15 h16 h17
    set i := (bgsShapeOf sh).m - (k + 1)
    have hi : i < (bgsShapeOf sh).m := by omega
    -- Step 1: insn 10 (add t1, t0, a7)
    have hblk2 := symRun_reloc ucwIHeadSym ucwIndep2 (CodeAt.sub hcode 10 1 (by decide)) s hpc
      (by trivial)
    set s1 := ucwIHeadSym.res.st.toState s (ucwIHeadSym.res.pc.eval s + ((base + 0x28#64) - 0x1000#64))
    have hs1_pc : s1.pc = base + 0x2c#64 := by
      rw [SymState.toState_pc]; dsimp only [ucwIHeadSym.res, E.eval]
      exact bv_reloc_off base 0x28#64 0x1004#64 0x2c#64 (by decide)
    have hs1_mem : MemEqOutside [] s s1 := memEqOutside_of_sym_empty ucwMem2 s _
    have hs1_ro : RodataAt s1 := hro.of_memEqOutside hs1_mem (by simp)
    have hs1_6 : s1.getReg .x6 = DATA_BASE + RO_BGS_META + BitVec.ofNat 64 (8 * sh + i) := by
      rw [SymState.toState_getReg]; dsimp only [ucwIHeadSym.res, RegFile.get, E.eval, BinOp.eval]
      rw [h5, h17]; try rw [BitVec.add_comm (BitVec.ofNat 64 i)]
      rw [BitVec.add_assoc, bv_ofNat_add, bv_ofNat_add]
    -- Step 2: insn 11 (lbu t2, 0(t1)) -> cap = caps[i]
    have hf11 : fetch image s1 = some (.base (.LBU .x7 .x6 0#12)) := by
      have hw := CodeAt.fetch_at hcode 11 (CODE_unrank_cw.getD 11 0#32) (by decide) s1 hs1_pc
      have hd : decodeInstruction (CODE_unrank_cw.getD 11 0#32) = some (.base (.LBU .x7 .x6 0#12)) := rfl
      rw [hw, hd]
    have hv11 : accessValid (s1.getReg .x6 + signExtend12 0#12) 1 = true := by
      have haddr : s1.getReg .x6 + signExtend12 0#12 = DATA_BASE + BitVec.ofNat 64 (0x240 + 8 * sh + i) := by
        rw [hs1_6, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero, BitVec.add_assoc]
        congr 1; change BitVec.ofNat 64 0x240 + BitVec.ofNat 64 _ = _
        rw [bv_ofNat_add]; congr 1; omega
      rw [haddr]; exact accessValid_rodata (by omega)
    have hstep11 := Steps.of_lbu hf11 hv11
    set s2 := (s1.setReg .x7 ((s1.getByte (s1.getReg .x6 + signExtend12 0#12)).zeroExtend 64)).setPC (s1.pc + 4#64)
    have hcap_lt : (bgsShapeOf sh).caps ⟨i, hi⟩ < 256 := bgsShape_cap_lt sh hsh i hi
    have hs2_pc : s2.pc = base + 0x30#64 := by
      change s1.pc + 4#64 = base + 0x30#64; rw [hs1_pc, BitVec.add_assoc]; rfl
    have hs2_7 : s2.getReg .x7 = BitVec.ofNat 64 ((bgsShapeOf sh).caps ⟨i, hi⟩) := by
      dsimp only [s2]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide),
        hs1_6, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero,
        hs1_ro.bgsMeta_cap sh hsh i hi, bv_ofNat_mod_64 hcap_lt]
    have hs2_mem : MemEqOutside [] s s2 := hs1_mem.trans fun a _ => by
      dsimp only [s2]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg]
    have hs2_pres : RegsPreserved [.x6, .x7] s s2 := by
      have hp1 : regFilePreserved [.x6, .x7] ucwIHeadSym.res.st.regs = true := rfl
      refine (regsPreserved_of_sym hp1 s (ucwIHeadSym.res.pc.eval s + ((base + 0x28#64) - 0x1000#64))).sgComp fun r hr => ?_
      dsimp only [s2]; rw [MachineState.getReg_setPC,
        MachineState.getReg_setReg_ne _ _ _ _ (by intro h; subst h; exact hr (by simp))]
    -- Step 3: insns 12..13 -> lim = min(cap, rem) in x7 at pc = base + 0x38
    set lim := min ((bgsShapeOf sh).caps ⟨i, hi⟩) rem
    have hlim_steps : ∃ stL cycL s3, Steps image s2 stL cycL s3 ∧ cycL ≤ 2 ∧
        s3.pc = base + 0x38#64 ∧ RegsPreserved [.x7] s2 s3 ∧ MemEqOutside [] s2 s3 ∧
        s3.getReg .x7 = BitVec.ofNat 64 lim := by
      have hblk3 := symRun_reloc ucwLimBrSym ucwIndep3 (CodeAt.sub hcode 12 1 (by decide)) s2 hs2_pc
        (by trivial)
      set s2' := ucwLimBrSym.res.st.toState s2 (ucwLimBrSym.res.pc.eval s2 + ((base + 0x30#64) - 0x1000#64))
      have hs2_14 : s2.getReg .x14 = BitVec.ofNat 64 rem := hs2_pres .x14 (by simp) |>.trans h14
      have hlt_iff : BitVec.ult (s2.getReg .x7) (s2.getReg .x14) = true ↔ (bgsShapeOf sh).caps ⟨i, hi⟩ < rem := by
        rw [bv_ult_iff, hs2_7, hs2_14, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
      by_cases hcr : (bgsShapeOf sh).caps ⟨i, hi⟩ < rem
      · refine ⟨1, 1, s2', hblk3, by omega, ?_,
          regsPreserved_of_sym (by rfl : regFilePreserved [.x7] ucwLimBrSym.res.st.regs = true) s2 _,
          memEqOutside_of_sym_empty ucwMem3 s2 _, ?_⟩
        · rw [SymState.toState_pc]; dsimp only [ucwLimBrSym.res]
          rw [sgEval_ite_true (by dsimp only [CmpOp.eval, E.eval]; exact hlt_iff.mpr hcr)]; dsimp only [E.eval]
          exact bv_reloc_off base 0x30#64 0x1008#64 0x38#64 (by decide)
        · rw [SymState.toState_getReg]; dsimp only [ucwLimBrSym.res, RegFile.get, E.eval]
          rw [hs2_7]; congr 1; omega
      · have hs2'_pc : s2'.pc = base + 0x34#64 := by
          rw [SymState.toState_pc]; dsimp only [ucwLimBrSym.res]
          rw [sgEval_ite_false (Bool.eq_false_iff.mpr (by dsimp only [CmpOp.eval, E.eval]; exact mt hlt_iff.mp hcr))]; dsimp only [E.eval]
          exact bv_reloc_off base 0x30#64 0x1004#64 0x34#64 (by decide)
        have hblk4 := symRun_reloc ucwLimMvSym ucwIndep4 (CodeAt.sub hcode 13 1 (by decide)) s2' hs2'_pc
          (by trivial)
        set s3 := ucwLimMvSym.res.st.toState s2' (ucwLimMvSym.res.pc.eval s2' + ((base + 0x34#64) - 0x1000#64))
        refine ⟨2, 2, s3, hblk3.trans hblk4, by omega,
          by rw [SymState.toState_pc]; dsimp only [ucwLimMvSym.res, E.eval]
             exact bv_reloc_off base 0x34#64 0x1004#64 0x38#64 (by decide),
          (regsPreserved_of_sym (by rfl : regFilePreserved [.x7] ucwLimBrSym.res.st.regs = true) s2 _).sgComp
            (regsPreserved_of_sym (by rfl : regFilePreserved [.x7] ucwLimMvSym.res.st.regs = true) s2' _),
          (memEqOutside_of_sym_empty ucwMem3 s2 _).trans (memEqOutside_of_sym_empty ucwMem4 s2' _), ?_⟩
        rw [SymState.toState_getReg]; dsimp only [ucwLimMvSym.res, RegFile.get, E.eval]
        have : s2'.getReg .x14 = BitVec.ofNat 64 rem := by
          rw [SymState.toState_getReg]; dsimp only [ucwLimBrSym.res, RegFile.get, E.eval]; exact hs2_14
        rw [this]; congr 1; omega
    obtain ⟨stL, cycL, s3, hstepsL, hcycL, hs3_pc, hs3_presL, hs3_memL, hs3_7⟩ := hlim_steps
    -- Step 4: insns 14..17 (ucwIRow)
    have hblk5 := symRun_reloc ucwIRowSym ucwIndep5 (CodeAt.sub hcode 14 4 (by decide)) s3 hs3_pc
      (by trivial)
    set s4 := ucwIRowSym.res.st.toState s3 (ucwIRowSym.res.pc.eval s3 + ((base + 0x38#64) - 0x1000#64))
    have hs4_pc : s4.pc = base + 0x48#64 := by
      rw [SymState.toState_pc]; dsimp only [ucwIRowSym.res, E.eval]
      exact bv_reloc_off base 0x38#64 0x1010#64 0x48#64 (by decide)
    have hs4_mem : MemEqOutside [] s s4 := (hs2_mem.trans hs3_memL).trans (memEqOutside_of_sym_empty ucwMem5 s3 _)
    have hs4_pres : RegsPreserved [.x6, .x7, .x28, .x29] s s4 := by
      have hp3 : RegsPreserved [.x6, .x7, .x28, .x29] s s3 :=
        (hs2_pres.sgWeaken (by decide)).sgComp
        (hs3_presL.sgWeaken (by decide))
      exact hp3.sgComp (regsPreserved_of_sym (by rfl : regFilePreserved [.x6, .x7, .x28, .x29] ucwIRowSym.res.st.regs = true) s3 _)
    have hs4_28 : s4.getReg .x28 = DATA_BASE + RO_SW_BASE + BitVec.ofNat 64 (32 * (bgsSwRowOf sh + i)) := by
      rw [SymState.toState_getReg]; dsimp only [ucwIRowSym.res, RegFile.get, E.eval, BinOp.eval]; rw [sh_5]
      have hs3_16 : s3.getReg .x16 = DATA_BASE + RO_SW_BASE := hs3_presL .x16 (by simp) |>.trans (hs2_pres .x16 (by simp) |>.trans h16)
      have hs3_15 : s3.getReg .x15 = BitVec.ofNat 64 (bgsSwRowOf sh) := hs3_presL .x15 (by simp) |>.trans (hs2_pres .x15 (by simp) |>.trans h15)
      have hs3_17 : s3.getReg .x17 = BitVec.ofNat 64 i := hs3_presL .x17 (by simp) |>.trans (hs2_pres .x17 (by simp) |>.trans h17)
      rw [hs3_16, hs3_15, hs3_17]
      try rw [BitVec.add_comm (BitVec.ofNat 64 i)]
      rw [bv_ofNat_add, bv_ofNat_add]
      try rw [BitVec.add_comm ((BitVec.ofNat 64 (bgsSwRowOf sh + i)) <<< 5)]
      congr 1; apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_shiftLeft, bv_ofNat_toNat_of_lt (by omega), Nat.shiftLeft_eq,
        bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    -- Step 5: inner d-loop (18..24)
    have hrk_sw := hrk; rw [BgsCode.sw_lt (bgsShapeOf sh) hi rem] at hrk_sw
    obtain ⟨stD, cycD, s5, hstepsD, hcycD, hs5_pc, hs5_presD, hs5_memD, hs5_29, hs5_11⟩ :=
      ucw_d_loop hcode sh i rem lim hsh hi hrem rfl (lim + 1) 0 rk (by omega)
        (by simpa [Nat.zero_add] using hrk_sw) s4 hs4_pc
        (hro.of_memEqOutside hs4_mem (by simp))
        (by rw [SymState.toState_getReg]; dsimp only [ucwIRowSym.res, RegFile.get, E.eval]; exact hs3_7)
        (hs4_pres .x11 (by simp) |>.trans h11)
        (hs4_pres .x14 (by simp) |>.trans h14)
        hs4_28 rfl
    set p := BgsCode.unrankDigit (bgsShapeOf sh) i rem rk 0 (lim + 1)
    have hp_spec : p.1 ≤ lim ∧ p.2 < BgsCode.sw (bgsShapeOf sh) (i + 1) (rem - p.1) := by
      have hgen : ∀ (f d r : Nat), d + f = lim + 1 →
          r < ∑ t ∈ Finset.range f, BgsCode.sw (bgsShapeOf sh) (i + 1) (rem - (d + t)) →
          let q := BgsCode.unrankDigit (bgsShapeOf sh) i rem r d f
          q.1 ≤ lim ∧ q.2 < BgsCode.sw (bgsShapeOf sh) (i + 1) (rem - q.1) := by
        intro f; induction f with
        | zero => intro d r _ hr; simp at hr
        | succ f ihf =>
          intro d r hdf hr
          rw [Finset.sum_range_succ'] at hr; simp only [Nat.add_zero] at hr
          unfold BgsCode.unrankDigit
          by_cases hlt : r < BgsCode.sw (bgsShapeOf sh) (i + 1) (rem - d)
          · rw [if_pos hlt]; exact ⟨by omega, hlt⟩
          · rw [if_neg hlt]
            have hshf : (∑ t ∈ Finset.range f, BgsCode.sw (bgsShapeOf sh) (i + 1) (rem - (d + (t + 1)))) =
                ∑ t ∈ Finset.range f, BgsCode.sw (bgsShapeOf sh) (i + 1) (rem - (d + 1 + t)) := by
              apply Finset.sum_congr rfl; intro t _; rw [show d + (t + 1) = d + 1 + t by omega]
            exact ihf (d + 1) (r - BgsCode.sw (bgsShapeOf sh) (i + 1) (rem - d)) (by omega) (by omega)
      exact hgen (lim + 1) 0 rk (by omega) (by simpa [Nat.zero_add] using hrk_sw)
    have hp1_le : p.1 ≤ rem := le_trans hp_spec.1 (min_le_right _ _)
    have hp2_lt : p.2 < BgsCode.sw (bgsShapeOf sh) (i + 1) (rem - p.1) := hp_spec.2
    -- Step 6: insns 25..30 (ucwPick)
    have hs5_pres : RegsPreserved [.x6, .x7, .x11, .x28, .x29, .x30, .x31] s s5 :=
      (hs4_pres.sgWeaken (by decide)).sgComp
      (hs5_presD.sgWeaken (by decide))
    have hs5_12 : s5.getReg .x12 = outPtr := hs5_pres .x12 (by simp) |>.trans h12
    have hs5_13 : s5.getReg .x13 = BitVec.ofNat 64 (bgsShapeOf sh).m := hs5_pres .x13 (by simp) |>.trans h13
    have hs5_14 : s5.getReg .x14 = BitVec.ofNat 64 rem := hs5_pres .x14 (by simp) |>.trans h14
    have hs5_17 : s5.getReg .x17 = BitVec.ofNat 64 i := hs5_pres .x17 (by simp) |>.trans h17
    have haddr_i : s5.getReg .x12 + (s5.getReg .x17 <<< 3) = outPtr + BitVec.ofNat 64 (8 * i) := by
      rw [hs5_12, hs5_17]; congr 1; apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_shiftLeft, bv_ofNat_toNat_of_lt (by omega), Nat.shiftLeft_eq,
        bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    have haddr_i_nat : (outPtr + BitVec.ofNat 64 (8 * i)).toNat = outPtr.toNat + 8 * i := by
      rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by unfold RODATA_LO at houtHi; omega)]
    have hblk9 := symRun_reloc ucwPickSym ucwIndep9 (CodeAt.sub hcode 25 6 (by decide)) s5 hs5_pc
      (by
        dsimp only [Result.obligs, Oblig.all, ucwPickSym.res, Oblig.holds, Addr.eval, E.eval, BinOp.eval]
        rw [BitVec.add_zero, sh_3, haddr_i]; refine accessValid_of_nat _ 8 ?_ ?_
        · rw [haddr_i_nat]; unfold RODATA_LO at houtHi; unfold MEMORY_BYTES; omega
        · rw [haddr_i_nat]; omega)
    set s6 := ucwPickSym.res.st.toState s5 (ucwPickSym.res.pc.eval s5 + ((base + 0x64#64) - 0x1000#64))
    have hs6_mem5 : MemEqOutside [(outPtr.toNat + 8 * i, outPtr.toNat + 8 * i + 8)] s5 s6 := by
      apply SymState.memEqOutside
      intro kv hkv a ha
      dsimp only [ucwPickSym.res] at hkv
      rcases List.mem_singleton.mp hkv with rfl
      dsimp only [Addr.eval, E.eval, BinOp.eval]
      rw [BitVec.add_zero, sh_3, haddr_i]
      intro heq; have hnat := congrArg BitVec.toNat heq; rw [haddr_i_nat] at hnat
      rcases ha _ (List.mem_cons_self ..) with h1 | h2 <;> omega
    have hs6_get_i : s6.getMem (outPtr + BitVec.ofNat 64 (8 * i)) = BitVec.ofNat 64 p.1 := by
      rw [SymState.toState_getMem]; dsimp only [ucwPickSym.res]
      rw [sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval, BinOp.eval]; rw [BitVec.add_zero, sh_3, haddr_i])]
      exact hs5_29
    have hs6_mem : MemEqOutside [(outPtr.toNat + 8 * i, outPtr.toNat + 8 * i + 8)] s s6 :=
      ((hs4_mem.trans hs5_memD).sgWeaken (by intro _ h; simp at h)).trans hs6_mem5
    have hs6_pres : RegsPreserved unrankCwClob s s6 :=
      (hs5_pres.sgWeaken (by decide)).sgComp
      (regsPreserved_of_sym ucwPres9 s5 _)
    have hunf : BgsCode.unrankRec (bgsShapeOf sh) i rem rk =
        p.1 :: BgsCode.unrankRec (bgsShapeOf sh) (i + 1) (rem - p.1) p.2 := by
      conv_lhs => rw [BgsCode.unrankRec, dif_pos hi]
    have hsteps_iter : Steps image s (1 + 1 + stL + 4 + stD + 6) (1 + 1 + cycL + 4 + cycD + 6) s6 :=
      ((((hblk2.trans hstep11).trans hstepsL).trans hblk5).trans hstepsD).trans hblk9
    have hs5_17_lt : BitVec.ult (s5.getReg .x17 + 1#64) (s5.getReg .x13) = true ↔ i + 1 < (bgsShapeOf sh).m := by
      rw [bv_ult_iff, hs5_17, hs5_13, show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add,
        bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
    cases k with
    | zero =>
      have hs6_pc : s6.pc = base + 0x7c#64 := by
        rw [SymState.toState_pc]; dsimp only [ucwPickSym.res]
        rw [sgEval_ite_false (Bool.eq_false_iff.mpr (by dsimp only [CmpOp.eval, E.eval, BinOp.eval]; exact mt hs5_17_lt.mp (by omega)))]; dsimp only [E.eval]
        exact bv_reloc_off base 0x64#64 0x1018#64 0x7c#64 (by decide)
      refine ⟨_, _, s6, hsteps_iter, by omega, hs6_pc, hs6_pres, ?_, ?_⟩
      · exact hs6_mem.sgWeaken (by intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng; exact ⟨_, List.mem_cons_self .., by omega, by omega⟩)
      · intro j hj; have hj0 : j = 0 := by omega
        subst hj0
        simp only [Nat.add_zero, hunf, List.getD_cons_zero]; exact hs6_get_i
    | succ k' =>
      have hs6_pc : s6.pc = base + 0x28#64 := by
        rw [SymState.toState_pc]; dsimp only [ucwPickSym.res]
        rw [sgEval_ite_true (by dsimp only [CmpOp.eval, E.eval, BinOp.eval]; exact hs5_17_lt.mpr (by omega))]; dsimp only [E.eval]
        exact bv_reloc_off base 0x64#64 0xfc4#64 0x28#64 (by decide)
      have hi1 : (bgsShapeOf sh).m - (k' + 1) = i + 1 := by omega
      have hs6_14 : s6.getReg .x14 = BitVec.ofNat 64 (rem - p.1) := by
        rw [SymState.toState_getReg]; dsimp only [ucwPickSym.res, RegFile.get, E.eval, BinOp.eval]
        rw [hs5_14, hs5_29, bv_ofNat_sub hp1_le (by omega)]
      have hs6_17 : s6.getReg .x17 = BitVec.ofNat 64 (i + 1) := by
        rw [SymState.toState_getReg]; dsimp only [ucwPickSym.res, RegFile.get, E.eval, BinOp.eval]
        rw [hs5_17, show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
      have hs6_ro : RodataAt s6 := hro.of_memEqOutside hs6_mem (by
        intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng
        change outPtr.toNat + 8 * i + 8 ≤ RODATA_LO; omega)
      have hs6_5 : s6.getReg .x5 = DATA_BASE + RO_BGS_META + BitVec.ofNat 64 (8 * sh) := by
        rw [SymState.toState_getReg]; dsimp only [ucwPickSym.res, RegFile.get, E.eval]
        exact hs5_pres .x5 (by simp) |>.trans h5
      have hs6_11 : s6.getReg .x11 = BitVec.ofNat 64 p.2 := by
        rw [SymState.toState_getReg]; dsimp only [ucwPickSym.res, RegFile.get, E.eval]; exact hs5_11
      have hs6_12 : s6.getReg .x12 = outPtr := by
        rw [SymState.toState_getReg]; dsimp only [ucwPickSym.res, RegFile.get, E.eval]; exact hs5_12
      have hs6_13 : s6.getReg .x13 = BitVec.ofNat 64 (bgsShapeOf sh).m := by
        rw [SymState.toState_getReg]; dsimp only [ucwPickSym.res, RegFile.get, E.eval]; exact hs5_13
      have hs6_15 : s6.getReg .x15 = BitVec.ofNat 64 (bgsSwRowOf sh) := by
        rw [SymState.toState_getReg]; dsimp only [ucwPickSym.res, RegFile.get, E.eval]
        exact hs5_pres .x15 (by simp) |>.trans h15
      have hs6_16 : s6.getReg .x16 = DATA_BASE + RO_SW_BASE := by
        rw [SymState.toState_getReg]; dsimp only [ucwPickSym.res, RegFile.get, E.eval]
        exact hs5_pres .x16 (by simp) |>.trans h16
      obtain ⟨stR, cycR, t, hstepsR, hcycR, htpc, htpres, htmem, htget⟩ :=
        ih (by omega) (rem - p.1) p.2 (by omega) (by rw [hi1]; exact hp2_lt) s6 (by omega) hs6_pc hs6_ro
          hs6_5 hs6_11 hs6_12 hs6_13 hs6_14 hs6_15 hs6_16 (by rw [hi1]; exact hs6_17)
      refine ⟨_, _, t, hsteps_iter.trans hstepsR, by omega, htpc, hs6_pres.sgComp htpres, ?_, ?_⟩
      · refine (hs6_mem.sgWeaken ?_).trans (htmem.sgWeaken ?_)
        · intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng
          exact ⟨_, List.mem_cons_self .., by omega, by omega⟩
        · intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng
          exact ⟨_, List.mem_cons_self .., by omega, by omega⟩
      · intro j hj
        cases j with
        | zero =>
          simp only [Nat.add_zero, hunf, List.getD_cons_zero]
          have hpres_i : t.getMem (outPtr + BitVec.ofNat 64 (8 * i)) =
              s6.getMem (outPtr + BitVec.ofNat 64 (8 * i)) := by
            apply htmem; intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng
            rw [haddr_i_nat]; left; omega
          rw [hpres_i, hs6_get_i]
        | succ j' =>
          simp only [hunf, List.getD_cons_succ]
          have hj_eq : i + (j' + 1) = (bgsShapeOf sh).m - (k' + 1) + j' := by omega
          rw [hj_eq, ← hi1]; exact htget j' (by omega)

/-- Full specification of `unrank_cw` (`CODE_unrank_cw`, 32 insns). -/
theorem unrankCw_spec {image : Image} {base outPtr : Word}
    (hcode : CodeAt image base CODE_unrank_cw)
    (sh rk : Nat) (hsh : sh < 3) (hrk : rk < (bgsShapeOf sh).N)
    (hout8 : outPtr.toNat % 8 = 0)
    (houtHi : outPtr.toNat + 8 * (bgsShapeOf sh).m ≤ RODATA_LO)
    (s : MachineState) (hpc : s.pc = base) (hro : RodataAt s)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 sh)
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 rk)
    (ha2 : s.getReg .x12 = outPtr) :
    ∃ st cyc t, Steps image s st cyc t ∧
      cyc ≤ 700 ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      RegsPreserved unrankCwClob s t ∧
      MemEqOutside [(outPtr.toNat, outPtr.toNat + 8 * (bgsShapeOf sh).m)] s t ∧
      ∀ i < (bgsShapeOf sh).m, t.getMem (outPtr + BitVec.ofNat 64 (8 * i)) =
        BitVec.ofNat 64 ((BgsCode.unrankRec (bgsShapeOf sh) 0 (bgsShapeOf sh).E rk).getD i 0) := by
  have hshB := bgsShape_bounds sh hsh
  have hm_pos : 0 < (bgsShapeOf sh).m := by
    rcases sh with _ | _ | _ | k <;> simp [bgsShapeOf, shape0, shapeM, shapeL]
  -- 0..3: ucwPro0
  have hblk0 := symRun_reloc ucwPro0Sym ucwIndep0 (CodeAt.sub hcode 0 4 (by decide)) s
    (by rw [hpc]; simp) (by trivial)
  set s1 := ucwPro0Sym.res.st.toState s (ucwPro0Sym.res.pc.eval s + ((base + 0#64) - 0x1000#64))
  have hs1_pc : s1.pc = base + 0x10#64 := by
    rw [SymState.toState_pc]; dsimp only [ucwPro0Sym.res, E.eval]
    rw [BitVec.add_zero]; exact bv_reloc_pc0 base 0x10#64
  have hs1_mem : MemEqOutside [] s s1 := memEqOutside_of_sym_empty ucwMem0 s _
  have hs1_ro : RodataAt s1 := hro.of_memEqOutside hs1_mem (by simp)
  have hs1_5 : s1.getReg .x5 = DATA_BASE + RO_BGS_META + BitVec.ofNat 64 (8 * sh) := by
    rw [SymState.toState_getReg]; dsimp only [ucwPro0Sym.res, RegFile.get, E.eval, BinOp.eval]; rw [sh_3]
    rw [ha0, BitVec.add_comm]; congr 1
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, bv_ofNat_toNat_of_lt (by omega), Nat.shiftLeft_eq,
      bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have hfields := hs1_ro.bgsMeta_fields sh hsh
  -- insn 4: lbu a3, 4(t0)
  have hf4 : fetch image s1 = some (.base (.LBU .x13 .x5 4#12)) := by
    have hw := CodeAt.fetch_at hcode 4 (CODE_unrank_cw.getD 4 0#32) (by decide) s1 hs1_pc
    have hd : decodeInstruction (CODE_unrank_cw.getD 4 0#32) = some (.base (.LBU .x13 .x5 4#12)) := rfl
    rw [hw, hd]
  have hv4 : accessValid (s1.getReg .x5 + signExtend12 4#12) 1 = true := by
    have ha : s1.getReg .x5 + signExtend12 4#12 = DATA_BASE + BitVec.ofNat 64 (0x240 + 8 * sh + 4) := by
      rw [hs1_5, show signExtend12 4#12 = BitVec.ofNat 64 4 from rfl,
        show RO_BGS_META = BitVec.ofNat 64 0x240 from rfl,
        BitVec.add_assoc, BitVec.add_assoc, bv_ofNat_add, bv_ofNat_add, Nat.add_assoc]
    rw [ha]; exact accessValid_rodata (by omega)
  have hstep4 := Steps.of_lbu hf4 hv4
  set s2 := (s1.setReg .x13 ((s1.getByte (s1.getReg .x5 + signExtend12 4#12)).zeroExtend 64)).setPC (s1.pc + 4#64)
  -- insn 5: lbu a4, 5(t0)
  have hs2_pc : s2.pc = base + 0x14#64 := by change s1.pc + 4#64 = _; rw [hs1_pc, BitVec.add_assoc]; rfl
  have hs2_5 : s2.getReg .x5 = DATA_BASE + RO_BGS_META + BitVec.ofNat 64 (8 * sh) := by
    dsimp only [s2]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]; exact hs1_5
  have hf5 : fetch image s2 = some (.base (.LBU .x14 .x5 5#12)) := by
    have hw := CodeAt.fetch_at hcode 5 (CODE_unrank_cw.getD 5 0#32) (by decide) s2 hs2_pc
    have hd : decodeInstruction (CODE_unrank_cw.getD 5 0#32) = some (.base (.LBU .x14 .x5 5#12)) := rfl
    rw [hw, hd]
  have hv5 : accessValid (s2.getReg .x5 + signExtend12 5#12) 1 = true := by
    have ha : s2.getReg .x5 + signExtend12 5#12 = DATA_BASE + BitVec.ofNat 64 (0x240 + 8 * sh + 5) := by
      rw [hs2_5, show signExtend12 5#12 = BitVec.ofNat 64 5 from rfl,
        show RO_BGS_META = BitVec.ofNat 64 0x240 from rfl,
        BitVec.add_assoc, BitVec.add_assoc, bv_ofNat_add, bv_ofNat_add, Nat.add_assoc]
    rw [ha]; exact accessValid_rodata (by omega)
  have hstep5 := Steps.of_lbu hf5 hv5
  set s3 := (s2.setReg .x14 ((s2.getByte (s2.getReg .x5 + signExtend12 5#12)).zeroExtend 64)).setPC (s2.pc + 4#64)
  -- insn 6: lbu a5, 6(t0)
  have hs3_pc : s3.pc = base + 0x18#64 := by change s2.pc + 4#64 = _; rw [hs2_pc, BitVec.add_assoc]; rfl
  have hs3_5 : s3.getReg .x5 = DATA_BASE + RO_BGS_META + BitVec.ofNat 64 (8 * sh) := by
    dsimp only [s3]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]; exact hs2_5
  have hf6 : fetch image s3 = some (.base (.LBU .x15 .x5 6#12)) := by
    have hw := CodeAt.fetch_at hcode 6 (CODE_unrank_cw.getD 6 0#32) (by decide) s3 hs3_pc
    have hd : decodeInstruction (CODE_unrank_cw.getD 6 0#32) = some (.base (.LBU .x15 .x5 6#12)) := rfl
    rw [hw, hd]
  have hv6 : accessValid (s3.getReg .x5 + signExtend12 6#12) 1 = true := by
    have ha : s3.getReg .x5 + signExtend12 6#12 = DATA_BASE + BitVec.ofNat 64 (0x240 + 8 * sh + 6) := by
      rw [hs3_5, show signExtend12 6#12 = BitVec.ofNat 64 6 from rfl,
        show RO_BGS_META = BitVec.ofNat 64 0x240 from rfl,
        BitVec.add_assoc, BitVec.add_assoc, bv_ofNat_add, bv_ofNat_add, Nat.add_assoc]
    rw [ha]; exact accessValid_rodata (by omega)
  have hstep6 := Steps.of_lbu hf6 hv6
  set s4 := (s3.setReg .x15 ((s3.getByte (s3.getReg .x5 + signExtend12 6#12)).zeroExtend 64)).setPC (s3.pc + 4#64)
  have hs4_pc : s4.pc = base + 0x1c#64 := by change s3.pc + 4#64 = _; rw [hs3_pc, BitVec.add_assoc]; rfl
  -- 7..9: ucwPro1
  have hblk1 := symRun_reloc ucwPro1Sym ucwIndep1 (CodeAt.sub hcode 7 3 (by decide)) s4 hs4_pc
    (by trivial)
  set s5 := ucwPro1Sym.res.st.toState s4 (ucwPro1Sym.res.pc.eval s4 + ((base + 0x1c#64) - 0x1000#64))
  have hs5_pc : s5.pc = base + 0x28#64 := by
    rw [SymState.toState_pc]; dsimp only [ucwPro1Sym.res, E.eval]
    exact bv_reloc_off base 0x1c#64 0x100c#64 0x28#64 (by decide)
  have hmem_pro : MemEqOutside [] s s5 := by
    refine hs1_mem.trans (fun a _ => ?_)
    rw [memEqOutside_of_sym_empty ucwMem1 s4 _ a (by simp)]
    dsimp only [s4, s3, s2]
    simp only [MachineState.getMem_setPC, MachineState.getMem_setReg]
  have hpres_lbus : RegsPreserved unrankCwClob s1 s4 := by
    intro r hr
    have h13 : Reg.x13 ≠ r := fun h => hr (by subst h; simp [unrankCwClob])
    have h14 : Reg.x14 ≠ r := fun h => hr (by subst h; simp [unrankCwClob])
    have h15 : Reg.x15 ≠ r := fun h => hr (by subst h; simp [unrankCwClob])
    dsimp only [s4, s3, s2]
    rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ h15,
      MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ h14,
      MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ h13]
  have hpres_pro : RegsPreserved unrankCwClob s s5 :=
    ((regsPreserved_of_sym ucwPres0 s _).sgComp hpres_lbus).sgComp (regsPreserved_of_sym ucwPres1 s4 _)
  have hs5_5 : s5.getReg .x5 = DATA_BASE + RO_BGS_META + BitVec.ofNat 64 (8 * sh) := by
    rw [SymState.toState_getReg]; dsimp only [ucwPro1Sym.res, RegFile.get, E.eval, s4]
    rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]; exact hs3_5
  have hs5_13 : s5.getReg .x13 = BitVec.ofNat 64 (bgsShapeOf sh).m := by
    rw [SymState.toState_getReg]; dsimp only [ucwPro1Sym.res, RegFile.get, E.eval, s4, s3, s2]
    rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
      MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
      MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide),
      hs1_5, show signExtend12 4#12 = 4#64 from rfl, hfields.1, bv_ofNat_mod_64 (by omega)]
  have hs5_14 : s5.getReg .x14 = BitVec.ofNat 64 (bgsShapeOf sh).E := by
    rw [SymState.toState_getReg]; dsimp only [ucwPro1Sym.res, RegFile.get, E.eval, s4, s3]
    rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
      MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide),
      hs2_5, show signExtend12 5#12 = 5#64 from rfl]
    have hgb : s2.getByte (DATA_BASE + RO_BGS_META + BitVec.ofNat 64 (8 * sh) + 5#64) =
        s1.getByte (DATA_BASE + RO_BGS_META + BitVec.ofNat 64 (8 * sh) + 5#64) := by
      unfold MachineState.getByte; dsimp only [s2]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg]
    rw [hgb, hfields.2.1, bv_ofNat_mod_64 (by omega)]
  have hs5_15 : s5.getReg .x15 = BitVec.ofNat 64 (bgsSwRowOf sh) := by
    rw [SymState.toState_getReg]; dsimp only [ucwPro1Sym.res, RegFile.get, E.eval, s4]
    rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide),
      hs3_5, show signExtend12 6#12 = 6#64 from rfl]
    have hgb : s3.getByte (DATA_BASE + RO_BGS_META + BitVec.ofNat 64 (8 * sh) + 6#64) =
        s1.getByte (DATA_BASE + RO_BGS_META + BitVec.ofNat 64 (8 * sh) + 6#64) := by
      unfold MachineState.getByte; dsimp only [s3, s2]
      rw [MachineState.getMem_setPC, MachineState.getMem_setReg, MachineState.getMem_setPC, MachineState.getMem_setReg]
    rw [hgb, hfields.2.2, bv_ofNat_mod_64 (by omega)]
  have hs5_16 : s5.getReg .x16 = DATA_BASE + RO_SW_BASE := by
    rw [SymState.toState_getReg]; dsimp only [ucwPro1Sym.res, RegFile.get, E.eval]; decide
  have hs5_17 : s5.getReg .x17 = BitVec.ofNat 64 ((bgsShapeOf sh).m - (bgsShapeOf sh).m) := by
    rw [Nat.sub_self]; rfl
  have hs5_11 : s5.getReg .x11 = BitVec.ofNat 64 rk := by
    rw [SymState.toState_getReg]; dsimp only [ucwPro1Sym.res, RegFile.get, E.eval, s4, s3, s2]
    rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
      MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
      MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
    rw [SymState.toState_getReg]; dsimp only [ucwPro0Sym.res, RegFile.get, E.eval]; exact ha1
  have hs5_12 : s5.getReg .x12 = outPtr := hpres_pro .x12 (by simp [unrankCwClob]) |>.trans ha2
  -- Outer loop (10..30)
  obtain ⟨stL, cycL, s6, hstepsL, hcycL, hs6_pc, hs6_pres, hs6_mem, hs6_get⟩ :=
    ucw_i_loop hcode sh hsh hout8 houtHi (bgsShapeOf sh).m le_rfl (bgsShapeOf sh).E rk le_rfl
      (by rw [Nat.sub_self, ← hshB.2.2.2.1]; exact hrk) s5 hm_pos hs5_pc
      (hro.of_memEqOutside hmem_pro (by simp)) hs5_5 hs5_11 hs5_12 hs5_13 hs5_14 hs5_15 hs5_16 hs5_17
  -- insn 31: ret
  have hret := Steps.of_ret hcode 31 rfl s6 hs6_pc
  set t := s6.setPC (s6.getReg .x1 &&& ~~~1#64)
  have hpres_all : RegsPreserved unrankCwClob s t :=
    (hpres_pro.sgComp hs6_pres).sgComp fun _ _ => rfl
  have hmem_all : MemEqOutside [(outPtr.toNat, outPtr.toNat + 8 * (bgsShapeOf sh).m)] s t := by
    simp only [Nat.sub_self, Nat.mul_zero, Nat.add_zero] at hs6_mem
    exact ((hmem_pro.sgWeaken (by intro _ h; simp at h)).trans hs6_mem).trans fun _ _ => rfl
  refine ⟨_, _, t, (((((hblk0.trans hstep4).trans hstep5).trans hstep6).trans hblk1).trans hstepsL).trans hret,
    by dsimp only [ucwPro0Sym.res, ucwPro1Sym.res]; omega, ?_, hpres_all, hmem_all, ?_⟩
  · change s6.getReg .x1 &&& ~~~1#64 = s.getReg .x1 &&& ~~~1#64
    rw [(hpres_pro.sgComp hs6_pres) .x1 (by simp [unrankCwClob])]
  · intro i hi
    have hi' := hs6_get i hi
    simp only [Nat.sub_self, Nat.zero_add] at hi'
    exact hi'


end ShrincsGolfCandidate.M167_2832.Machine.SgUnrankCwProof
