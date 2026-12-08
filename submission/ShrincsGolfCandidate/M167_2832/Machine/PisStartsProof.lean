import ShrincsGolfCandidate.M167_2832.Machine.MemPreds
import ShrincsGolfCandidate.M167_2832.Machine.SgHdrHash
import ShrincsGolfCandidate.M167_2832.Pis2Seed

/-!
# `M167_2832` PIS-2 Chain-Start Routine (`PisStartsProof.lean`)

Proves `pisStarts_spec` for `CODE_pis_starts` (69 insns, shared block, `baseHnm + 0x324`):
two `wirePrfHt` queries (pairs `0`, `1`; answers written to `0x1040` and `0x1020`), the
answer-0 copy to `0x1000..0x1020`, then for `c = 0 .. L - 1` the Horner evaluation of
`pisStart a0 a1 a2 a3 c` (`Pis2Seed`) by shift / xor, stored at `dst + c * 2^sh`.
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.PisStartsProof

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.Wire
open ShrincsGolfCandidate.M167_2832.WotsCode
open ShrincsGolfCandidate.M167_2832.Scheme
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.M167_2832.Machine.Images
open ShrincsGolfCandidate.M167_2832.Machine.AutoLayout
open ShrincsGolfCandidate.M167_2832.Machine.Base
open ShrincsGolfCandidate.M167_2832.Machine.LeafHashSpecs
open ShrincsGolfCandidate.M167_2832.Machine.MemPreds

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

/-- Registers `pis_starts` may change: all temporaries and argument registers (not `ra`, `sp`, `s*`). -/
def pisStartsClob : List Reg :=
  [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x28, .x29, .x30, .x31]

def PIS_STEPS (L : Nat) : Nat := 38 + 264 * L
def PIS_CYCLES (L : Nat) : Nat := 36 + 264 * L + 2 * ORACLE_QUERY_RISCV_CYCLES

/-- Chain starts `0 .. L - 1` of the leaf with PRF answers `p0`, `p1`, at stride `2^sh` from `dst`. -/
def PisStartsInMem (s : MachineState) (dst sh : Nat) (p0 p1 : BitVec 256) (L : Nat) : Prop :=
  ∀ k < L,
    s.getMem (BitVec.ofNat 64 (dst + k * 2 ^ sh)) = nodeLo0 (seedNode (pisStartOf p0 p1 k)) ∧
    s.getMem (BitVec.ofNat 64 (dst + k * 2 ^ sh + 8)) = nodeLo1 (seedNode (pisStartOf p0 p1 k))

/-- The two PRF queries of a PIS-2 leaf (ideal side of `pis_starts`). -/
def pisPrfPairM (skSeed : BitVec 128) (layer tree lf : Nat) :
    OracleComp HashSpec (BitVec 256 × BitVec 256) := do
  let p0 ← hQuery (wirePrfHt layer tree lf 0 skSeed)
  let p1 ← hQuery (wirePrfHt layer tree lf 1 skSeed)
  pure (p0, p1)

/-! ### `GF(2^128)` word lemmas (low / high 64-bit halves) -/

private theorem gfMulX_lo_t (v : BitVec 128) (h : v.getLsbD 127 = true) :
    (gfMulX v).extractLsb' 0 64 = (v.extractLsb' 0 64 <<< 1) ^^^ 135#64 := by
  unfold gfMulX
  rw [if_pos h]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have h128 : i < 128 := by omega
  have h63 : i - 1 < 64 := by omega
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat,
    h128, h63, hi, decide_true, Bool.true_and, Nat.zero_add]

private theorem gfMulX_lo_f (v : BitVec 128) (h : v.getLsbD 127 = false) :
    (gfMulX v).extractLsb' 0 64 = v.extractLsb' 0 64 <<< 1 := by
  unfold gfMulX
  rw [h]
  simp only [Bool.false_eq_true, ↓reduceIte, BitVec.xor_zero]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have h128 : i < 128 := by omega
  have h63 : i - 1 < 64 := by omega
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_shiftLeft,
    h128, h63, hi, decide_true, Bool.true_and, Nat.zero_add]

private theorem hi_shr63_t (v : BitVec 128) (h : v.getLsbD 127 = true) :
    v.extractLsb' 64 64 >>> 63 = 1#64 := by
  ext i hi
  simp only [BitVec.getElem_ushiftRight, BitVec.getElem_extractLsb', BitVec.getElem_one]
  rcases Nat.eq_zero_or_pos i with rfl | hpos
  · simpa using h
  · have h1 : ¬ (63 + i < 64) := by omega
    simp [h1]; omega

private theorem hi_shr63_f (v : BitVec 128) (h : v.getLsbD 127 = false) :
    v.extractLsb' 64 64 >>> 63 = 0#64 := by
  ext i hi
  simp only [BitVec.getElem_ushiftRight, BitVec.getElem_extractLsb', BitVec.getElem_zero]
  rcases Nat.eq_zero_or_pos i with rfl | hpos
  · simpa using h
  · have h1 : ¬ (63 + i < 64) := by omega
    simp [h1]

/-- Low word of `x * v`: shift left by one, reduce by `0x87` when bit 127 was set. -/
theorem gfMulX_lo (v : BitVec 128) : (gfMulX v).extractLsb' 0 64 =
    (v.extractLsb' 0 64 <<< 1) ^^^ ((0#64 - (v.extractLsb' 64 64 >>> 63)) &&& 135#64) := by
  cases h : v.getLsbD 127
  · rw [gfMulX_lo_f v h, hi_shr63_f v h]; simp
  · rw [gfMulX_lo_t v h, hi_shr63_t v h]; rfl

/-- High word of `x * v`: two-word shift left by one. -/
theorem gfMulX_hi (v : BitVec 128) : (gfMulX v).extractLsb' 64 64 =
    (v.extractLsb' 64 64 <<< 1) ||| (v.extractLsb' 0 64 >>> 63) := by
  unfold gfMulX
  ext i hi
  have hc : (if v.getLsbD 127 = true then 135#128 else 0#128).getLsbD (64 + i) = false := by
    split
    · simp only [BitVec.getLsbD_ofNat]
      have : Nat.testBit 135 (64 + i) = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : 135 < 2 ^ 64)
          (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [this]
    · simp
  simp only [BitVec.getElem_extractLsb', BitVec.getElem_xor, BitVec.getElem_shiftLeft, BitVec.getElem_or,
    BitVec.getElem_ushiftRight, BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft, hc]
  rcases Nat.eq_zero_or_pos i with rfl | hpos
  · simp
  · have h1 : 64 + (i - 1) = 63 + i := by omega
    have h2 : ¬ (63 + i < 64) := by omega
    have h3 : 64 + i < 128 := by omega
    have h4 : i ≠ 0 := by omega
    simp [h1, h2, h3, h4]

theorem xor128_lo (a b : BitVec 128) :
    (a ^^^ b).extractLsb' 0 64 = a.extractLsb' 0 64 ^^^ b.extractLsb' 0 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [BitVec.getLsbD_extractLsb', BitVec.getLsbD_xor, hi]

theorem xor128_hi (a b : BitVec 128) :
    (a ^^^ b).extractLsb' 64 64 = a.extractLsb' 64 64 ^^^ b.extractLsb' 64 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [BitVec.getLsbD_extractLsb', BitVec.getLsbD_xor, hi]

/-! ### Small word helpers -/

private theorem bv_and_one (b : Nat) : BitVec.ofNat 64 b &&& 1#64 = BitVec.ofNat 64 (b % 2) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.and_one_is_mod, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2 ^ 64),
    Nat.mod_eq_of_lt (lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (by decide) : b % 2 < 2 ^ 64)]

private theorem bv_shr_one (b : Nat) (hb : b < 2 ^ 64) :
    BitVec.ofNat 64 b >>> 1 = BitVec.ofNat 64 (b / 2) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb,
    Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (by omega)]

private theorem bv_ofNat_ne {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (hne : a ≠ b) :
    BitVec.ofNat 64 a ≠ BitVec.ofNat 64 b := fun h => by
  have := congrArg BitVec.toNat h
  rw [bv_ofNat_toNat_of_lt ha, bv_ofNat_toNat_of_lt hb] at this; exact hne this

/-! ### Basic blocks and symbolic witnesses -/

private def psA  : List (BitVec 32) := CODE_pis_starts.take 5
private def psB  : List (BitVec 32) := (CODE_pis_starts.drop 6).take 4
private def psC  : List (BitVec 32) := (CODE_pis_starts.drop 11).take 9
private def psD  : List (BitVec 32) := (CODE_pis_starts.drop 20).take 3
private def psE  : List (BitVec 32) := (CODE_pis_starts.drop 23).take 4
private def psR1 : List (BitVec 32) := (CODE_pis_starts.drop 27).take 2
private def psR2 : List (BitVec 32) := (CODE_pis_starts.drop 29).take 13
private def psR3 : List (BitVec 32) := (CODE_pis_starts.drop 31).take 11
private def psH  : List (BitVec 32) := (CODE_pis_starts.drop 42).take 6
private def psO  : List (BitVec 32) := (CODE_pis_starts.drop 48).take 6

shrincs_block psASym  := symRun {} psA  0x1000#64 8
shrincs_block psBSym  := symRun {} psB  0x1000#64 8
shrincs_block psCSym  := symRun {} psC  0x1000#64 12
shrincs_block psDSym  := symRun {} psD  0x1000#64 6
shrincs_block psESym  := symRun {} psE  0x1000#64 6
shrincs_block psR1Sym := symRun {} psR1 0x1000#64 4
shrincs_block psR2Sym := symRun {} psR2 0x1000#64 16
shrincs_block psR3Sym := symRun {} psR3 0x1000#64 14
shrincs_block psHSym  := symRun {} psH  0x1000#64 8
shrincs_block psOSym  := symRun {} psO  0x1000#64 8

private theorem psIndepA  : allPcIndep psA  = true := rfl
private theorem psIndepB  : allPcIndep psB  = true := rfl
private theorem psIndepC  : allPcIndep psC  = true := rfl
private theorem psIndepD  : allPcIndep psD  = true := rfl
private theorem psIndepE  : allPcIndep psE  = true := rfl
private theorem psIndepR1 : allPcIndep psR1 = true := rfl
private theorem psIndepR2 : allPcIndep psR2 = true := rfl
private theorem psIndepR3 : allPcIndep psR3 = true := rfl
private theorem psIndepH  : allPcIndep psH  = true := rfl
private theorem psIndepO  : allPcIndep psO  = true := rfl

/-- Registers changed by one round of the bit loop. -/
def pisBitClob : List Reg := [.x5, .x6, .x7, .x10, .x11, .x28, .x29, .x31]
/-- Registers changed by the Horner loop. -/
def pisLoopClob : List Reg := [.x5, .x6, .x7, .x10, .x11, .x28, .x29, .x30, .x31]
/-- Registers changed by one outer iteration (adds the chain counter `a7`). -/
def pisIterClob : List Reg := [.x5, .x6, .x7, .x10, .x11, .x17, .x28, .x29, .x30, .x31]

private theorem psPresA  : regFilePreserved pisStartsClob psASym.res.st.regs  = true := rfl
private theorem psPresB  : regFilePreserved pisStartsClob psBSym.res.st.regs  = true := rfl
private theorem psPresC  : regFilePreserved pisStartsClob psCSym.res.st.regs  = true := rfl
private theorem psPresD  : regFilePreserved pisLoopClob   psDSym.res.st.regs  = true := rfl
private theorem psPresE  : regFilePreserved pisLoopClob   psESym.res.st.regs  = true := rfl
private theorem psPresR1 : regFilePreserved pisBitClob    psR1Sym.res.st.regs = true := rfl
private theorem psPresR2 : regFilePreserved pisBitClob    psR2Sym.res.st.regs = true := rfl
private theorem psPresR3 : regFilePreserved pisBitClob    psR3Sym.res.st.regs = true := rfl
private theorem psPresH  : regFilePreserved pisLoopClob   psHSym.res.st.regs  = true := rfl
private theorem psPresO  : regFilePreserved pisIterClob   psOSym.res.st.regs  = true := rfl

private theorem psMemD  : psDSym.res.st.mem  = [] := rfl
private theorem psMemE  : psESym.res.st.mem  = [] := rfl
private theorem psMemR1 : psR1Sym.res.st.mem = [] := rfl
private theorem psMemR2 : psR2Sym.res.st.mem = [] := rfl
private theorem psMemR3 : psR3Sym.res.st.mem = [] := rfl
private theorem psMemH  : psHSym.res.st.mem  = [] := rfl

private theorem psPresR1x : regFilePreserved [.x5] psR1Sym.res.st.regs = true := rfl
private theorem psPresR3x : regFilePreserved [.x5, .x10, .x11, .x28, .x29, .x31] psR3Sym.res.st.regs = true := rfl

private theorem bv_ofNat_bne_zero {n : Nat} (hn : n < 2 ^ 64) :
    (BitVec.ofNat 64 n != 0#64) = !decide (n = 0) := by
  by_cases h : n = 0
  · subst h; rfl
  · have hne : BitVec.ofNat 64 n ≠ BitVec.ofNat 64 0 := bv_ofNat_ne hn (by decide) h
    simp [hne, h]

/-! ### One round of the bit loop (idx `41..55`) -/

private theorem pis_round {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_pis_starts) (s : MachineState)
    (hpc : s.pc = base + BitVec.ofNat 64 (4 * 27))
    (r acc : BitVec 128) (bits n : Nat) (hbits : bits < 2 ^ 64) (hn : n + 1 < 2 ^ 64)
    (h6 : s.getReg .x6 = r.extractLsb' 0 64) (h7 : s.getReg .x7 = r.extractLsb' 64 64)
    (h10 : s.getReg .x10 = acc.extractLsb' 0 64) (h11 : s.getReg .x11 = acc.extractLsb' 64 64)
    (h28 : s.getReg .x28 = BitVec.ofNat 64 bits) (h29 : s.getReg .x29 = BitVec.ofNat 64 (n + 1)) :
    ∃ k t, Steps image s k k t ∧ k ≤ 15 ∧
      t.pc = base + BitVec.ofNat 64 (4 * (if n = 0 then 42 else 27)) ∧
      t.getReg .x6 = (r ^^^ (if bits % 2 = 1 then acc else 0#128)).extractLsb' 0 64 ∧
      t.getReg .x7 = (r ^^^ (if bits % 2 = 1 then acc else 0#128)).extractLsb' 64 64 ∧
      t.getReg .x10 = (gfMulX acc).extractLsb' 0 64 ∧
      t.getReg .x11 = (gfMulX acc).extractLsb' 64 64 ∧
      t.getReg .x28 = BitVec.ofNat 64 (bits / 2) ∧
      t.getReg .x29 = BitVec.ofNat 64 n ∧
      RegsPreserved pisBitClob s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have hsub1 : CodeAt image (base + BitVec.ofNat 64 (4 * 27)) psR1 := by
    simpa [psR1] using CodeAt.sub hcode 27 2 (by decide)
  have hst1 := symRun_reloc psR1Sym psIndepR1 hsub1 s hpc
    (by simp [Result.obligs, psR1Sym.res, Oblig.all])
  set u1 := psR1Sym.res.st.toState s
    (psR1Sym.res.pc.eval s + ((base + BitVec.ofNat 64 (4 * 27)) - 0x1000#64)) with hu1
  have hreg1 : RegsPreserved pisBitClob s u1 := SymState.regsPreserved psPresR1 s _
  have hmem1 : ∀ a, u1.getMem a = s.getMem a := SymState.memEq_of_nil psMemR1 s _
  have hx1 : ∀ x : Reg, x ≠ .x5 → u1.getReg x = s.getReg x := fun x hx =>
    SymState.regsPreserved psPresR1x s _ x (by simp [hx])
  have hpcN : ∀ (off : Word), ∀ hoff : Word,
      (if (BitVec.ofNat 64 n != 0#64) = true then off else hoff) =
        (if n = 0 then hoff else off) := by
    intro off hoff
    rw [bv_ofNat_bne_zero (by omega)]
    by_cases h0 : n = 0 <;> simp [h0]
  have hk29 : s.getReg .x29 + 18446744073709551615#64 = BitVec.ofNat 64 n := by
    rw [h29]; exact bv_add_neg_one hn
  by_cases hb : bits % 2 = 1
  · have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 29) := by
      have hc : (BitVec.ofNat 64 bits &&& 1#64 == 0#64) = false := by
        rw [bv_and_one, hb]; decide
      simp only [hu1, SymState.toState_pc, psR1Sym.res, E.eval, BinOp.eval, CmpOp.eval, h28, hc,
        Bool.false_eq_true, ↓reduceIte]
      exact bv_reloc_off base _ _ _ rfl
    have hsub2 : CodeAt image (base + BitVec.ofNat 64 (4 * 29)) psR2 := by
      simpa [psR2] using CodeAt.sub hcode 29 13 (by decide)
    have hst2 := symRun_reloc psR2Sym psIndepR2 hsub2 u1 hu1pc
      (by simp [Result.obligs, psR2Sym.res, Oblig.all])
    set t := psR2Sym.res.st.toState u1
      (psR2Sym.res.pc.eval u1 + ((base + BitVec.ofNat 64 (4 * 29)) - 0x1000#64)) with ht
    have hreg2 : RegsPreserved pisBitClob u1 t := SymState.regsPreserved psPresR2 u1 _
    have hmem2 : ∀ a, t.getMem a = u1.getMem a := SymState.memEq_of_nil psMemR2 u1 _
    refine ⟨15, t, Steps.of_eq (hst1.trans hst2) rfl rfl, le_refl _, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      hreg1.trans hreg2 (fun _ h => h) (fun _ h => h), fun a => (hmem2 a).trans (hmem1 a)⟩
    · simp only [ht, SymState.toState_pc, psR2Sym.res, E.eval, BinOp.eval, CmpOp.eval,
        hx1 .x29 (by decide), hk29, hpcN]
      by_cases h0 : n = 0
      · simp only [h0, ↓reduceIte]; exact bv_reloc_off base _ _ _ rfl
      · simp only [h0, ↓reduceIte]; exact bv_reloc_off base _ _ _ rfl
    · simp only [ht, SymState.toState_getReg, psR2Sym.res, RegFile.get, E.eval, BinOp.eval,
        hx1 .x6 (by decide), hx1 .x10 (by decide), h6, h10, if_pos hb, xor128_lo]
    · simp only [ht, SymState.toState_getReg, psR2Sym.res, RegFile.get, E.eval, BinOp.eval,
        hx1 .x7 (by decide), hx1 .x11 (by decide), h7, h11, if_pos hb, xor128_hi]
    · simp only [ht, SymState.toState_getReg, psR2Sym.res, RegFile.get, E.eval, BinOp.eval,
        hx1 .x10 (by decide), hx1 .x11 (by decide), h10, h11, gfMulX_lo]
      rfl
    · simp only [ht, SymState.toState_getReg, psR2Sym.res, RegFile.get, E.eval, BinOp.eval,
        hx1 .x10 (by decide), hx1 .x11 (by decide), h10, h11, gfMulX_hi]
      rfl
    · simp only [ht, SymState.toState_getReg, psR2Sym.res, RegFile.get, E.eval, BinOp.eval,
        hx1 .x28 (by decide), h28]
      exact bv_shr_one bits hbits
    · simp only [ht, SymState.toState_getReg, psR2Sym.res, RegFile.get, E.eval, BinOp.eval,
        hx1 .x29 (by decide), hk29]
  · have hb0 : bits % 2 = 0 := by omega
    have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 31) := by
      have hc : (BitVec.ofNat 64 bits &&& 1#64 == 0#64) = true := by
        rw [bv_and_one, hb0]; decide
      simp only [hu1, SymState.toState_pc, psR1Sym.res, E.eval, BinOp.eval, CmpOp.eval, h28, hc,
        ↓reduceIte]
      exact bv_reloc_off base _ _ _ rfl
    have hsub3 : CodeAt image (base + BitVec.ofNat 64 (4 * 31)) psR3 := by
      simpa [psR3] using CodeAt.sub hcode 31 11 (by decide)
    have hst3 := symRun_reloc psR3Sym psIndepR3 hsub3 u1 hu1pc
      (by simp [Result.obligs, psR3Sym.res, Oblig.all])
    set t := psR3Sym.res.st.toState u1
      (psR3Sym.res.pc.eval u1 + ((base + BitVec.ofNat 64 (4 * 31)) - 0x1000#64)) with ht
    have hreg3 : RegsPreserved pisBitClob u1 t := SymState.regsPreserved psPresR3 u1 _
    have hx3 : ∀ x : Reg, x ∉ [.x5, .x10, .x11, .x28, .x29, .x31] → t.getReg x = u1.getReg x :=
      fun x hx => SymState.regsPreserved psPresR3x u1 _ x hx
    have hmem3 : ∀ a, t.getMem a = u1.getMem a := SymState.memEq_of_nil psMemR3 u1 _
    refine ⟨13, t, Steps.of_eq (hst1.trans hst3) rfl rfl, by decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      hreg1.trans hreg3 (fun _ h => h) (fun _ h => h), fun a => (hmem3 a).trans (hmem1 a)⟩
    · simp only [ht, SymState.toState_pc, psR3Sym.res, E.eval, BinOp.eval, CmpOp.eval,
        hx1 .x29 (by decide), hk29, hpcN]
      by_cases h0 : n = 0
      · simp only [h0, ↓reduceIte]; exact bv_reloc_off base _ _ _ rfl
      · simp only [h0, ↓reduceIte]; exact bv_reloc_off base _ _ _ rfl
    · rw [hx3 .x6 (by decide), hx1 .x6 (by decide), h6, if_neg hb, BitVec.xor_zero]
    · rw [hx3 .x7 (by decide), hx1 .x7 (by decide), h7, if_neg hb, BitVec.xor_zero]
    · simp only [ht, SymState.toState_getReg, psR3Sym.res, RegFile.get, E.eval, BinOp.eval,
        hx1 .x10 (by decide), hx1 .x11 (by decide), h10, h11, gfMulX_lo]
      rfl
    · simp only [ht, SymState.toState_getReg, psR3Sym.res, RegFile.get, E.eval, BinOp.eval,
        hx1 .x10 (by decide), hx1 .x11 (by decide), h10, h11, gfMulX_hi]
      rfl
    · simp only [ht, SymState.toState_getReg, psR3Sym.res, RegFile.get, E.eval, BinOp.eval,
        hx1 .x28 (by decide), h28]
      exact bv_shr_one bits hbits
    · simp only [ht, SymState.toState_getReg, psR3Sym.res, RegFile.get, E.eval, BinOp.eval,
        hx1 .x29 (by decide), hk29]

/-! ### The bit loop (idx `41..55`, `n + 1` rounds): `r ^^^ gfMulSmall (n + 1) acc bits` -/

private theorem pis_bits {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_pis_starts) :
    ∀ (n : Nat) (s : MachineState) (r acc : BitVec 128) (bits : Nat),
      n + 1 < 2 ^ 64 → bits < 2 ^ 64 →
      s.pc = base + BitVec.ofNat 64 (4 * 27) →
      s.getReg .x6 = r.extractLsb' 0 64 → s.getReg .x7 = r.extractLsb' 64 64 →
      s.getReg .x10 = acc.extractLsb' 0 64 → s.getReg .x11 = acc.extractLsb' 64 64 →
      s.getReg .x28 = BitVec.ofNat 64 bits → s.getReg .x29 = BitVec.ofNat 64 (n + 1) →
      ∃ k t, Steps image s k k t ∧ k ≤ 15 * (n + 1) ∧
        t.pc = base + BitVec.ofNat 64 (4 * 42) ∧
        t.getReg .x6 = (r ^^^ gfMulSmall (n + 1) acc bits).extractLsb' 0 64 ∧
        t.getReg .x7 = (r ^^^ gfMulSmall (n + 1) acc bits).extractLsb' 64 64 ∧
        RegsPreserved pisBitClob s t ∧
        (∀ a, t.getMem a = s.getMem a) := by
  intro n
  induction n with
  | zero =>
    intro s r acc bits hn hbits hpc h6 h7 h10 h11 h28 h29
    obtain ⟨k, t, hst, hk, htpc, ht6, ht7, _, _, _, _, hreg, hmem⟩ :=
      pis_round hcode s hpc r acc bits 0 hbits hn h6 h7 h10 h11 h28 h29
    have hg : gfMulSmall (0 + 1) acc bits = (if bits % 2 = 1 then acc else 0#128) := by
      simp [gfMulSmall]
    refine ⟨k, t, hst, by omega, by simpa using htpc, ?_, ?_, hreg, hmem⟩
    · rw [hg]; exact ht6
    · rw [hg]; exact ht7
  | succ m ih =>
    intro s r acc bits hn hbits hpc h6 h7 h10 h11 h28 h29
    obtain ⟨k1, u, hst1, hk1, hupc, hu6, hu7, hu10, hu11, hu28, hu29, hreg1, hmem1⟩ :=
      pis_round hcode s hpc r acc bits (m + 1) hbits hn h6 h7 h10 h11 h28 h29
    have hupc' : u.pc = base + BitVec.ofNat 64 (4 * 27) := by simpa using hupc
    obtain ⟨k2, t, hst2, hk2, htpc, ht6, ht7, hreg2, hmem2⟩ :=
      ih u (r ^^^ (if bits % 2 = 1 then acc else 0#128)) (gfMulX acc) (bits / 2)
        (by omega) (by omega) hupc' hu6 hu7 hu10 hu11 hu28 hu29
    have hg : gfMulSmall (m + 1 + 1) acc bits =
        (if bits % 2 = 1 then acc else 0#128) ^^^ gfMulSmall (m + 1) (gfMulX acc) (bits / 2) := rfl
    refine ⟨k1 + k2, t, hst1.trans hst2, by omega, htpc, ?_, ?_,
      hreg1.trans hreg2 (fun _ h => h) (fun _ h => h), fun a => (hmem2 a).trans (hmem1 a)⟩
    · rw [hg, ← BitVec.xor_assoc]; exact ht6
    · rw [hg, ← BitVec.xor_assoc]; exact ht7

/-! ### One Horner step (idx `37..61`): `acc ← gfMulSmall 5 acc c ^^^ coef` -/

private theorem pis_valid8 (p : Word) (off : Nat) (hp8 : p.toNat % 8 = 0) (hoff : off % 8 = 0)
    (hpHi : p.toNat + off + 8 ≤ 2 ^ 24) : accessValid (p + BitVec.ofNat 64 off) 8 = true := by
  have hlt : p.toNat + off < 2 ^ 64 := by omega
  have h : (p + BitVec.ofNat 64 off).toNat = p.toNat + off := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
      Nat.mod_eq_of_lt hlt]
  apply accessValid_of_nat
  · rw [h]; exact hpHi
  · rw [h]; omega

private theorem psPresEx : regFilePreserved [.x6, .x7, .x28, .x29] psESym.res.st.regs = true := rfl
private theorem psPresHx : regFilePreserved [.x5, .x10, .x11, .x30] psHSym.res.st.regs = true := rfl

private theorem pis_horner {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_pis_starts) (s : MachineState)
    (hpc : s.pc = base + BitVec.ofNat 64 (4 * 23))
    (acc coef : BitVec 128) (c : Nat) (hc : c < 2 ^ 64) (p : Word)
    (hp8 : p.toNat % 8 = 0) (hpHi : p.toNat + 16 ≤ 2 ^ 24)
    (h10 : s.getReg .x10 = acc.extractLsb' 0 64) (h11 : s.getReg .x11 = acc.extractLsb' 64 64)
    (h17 : s.getReg .x17 = BitVec.ofNat 64 c) (h30 : s.getReg .x30 = p)
    (hm0 : s.getMem p = coef.extractLsb' 0 64)
    (hm8 : s.getMem (p + 8#64) = coef.extractLsb' 64 64) :
    ∃ k t, Steps image s k k t ∧ k ≤ 85 ∧
      t.pc = base + BitVec.ofNat 64
        (4 * (if BitVec.ult (p + 18446744073709551600#64) (s.getReg .x16) then 48 else 23)) ∧
      t.getReg .x10 = (gfMulSmall 5 acc c ^^^ coef).extractLsb' 0 64 ∧
      t.getReg .x11 = (gfMulSmall 5 acc c ^^^ coef).extractLsb' 64 64 ∧
      t.getReg .x30 = p + 18446744073709551600#64 ∧
      RegsPreserved pisLoopClob s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  -- block E (idx 37..40): r = 0, bits = c, count = 5
  have hsubE : CodeAt image (base + BitVec.ofNat 64 (4 * 23)) psE := by
    simpa [psE] using CodeAt.sub hcode 23 4 (by decide)
  have hstE := symRun_reloc psESym psIndepE hsubE s hpc
    (by simp [Result.obligs, psESym.res, Oblig.all])
  set u1 := psESym.res.st.toState s
    (psESym.res.pc.eval s + ((base + BitVec.ofNat 64 (4 * 23)) - 0x1000#64)) with hu1
  have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 27) := by
    simp only [hu1, SymState.toState_pc, psESym.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
  have hregE : RegsPreserved pisLoopClob s u1 := SymState.regsPreserved psPresE s _
  have hxE : ∀ x : Reg, x ∉ [.x6, .x7, .x28, .x29] → u1.getReg x = s.getReg x :=
    fun x hx => SymState.regsPreserved psPresEx s _ x hx
  have hmemE : ∀ a, u1.getMem a = s.getMem a := SymState.memEq_of_nil psMemE s _
  -- bit loop: 5 rounds
  obtain ⟨kb, t1, hstB, hkb, ht1pc, ht1_6, ht1_7, hregB, hmemB⟩ :=
    pis_bits hcode 4 u1 0#128 acc c (by decide) hc hu1pc
      (by simp [hu1, psESym.res, RegFile.get, E.eval])
      (by simp [hu1, psESym.res, RegFile.get, E.eval])
      (by rw [hxE .x10 (by decide), h10])
      (by rw [hxE .x11 (by decide), h11])
      (by simp [hu1, psESym.res, RegFile.get, E.eval, h17])
      (by simp [hu1, psESym.res, RegFile.get, E.eval])
  have ht1r : ∀ x : Reg, x ∉ pisBitClob → x ∉ [.x6, .x7, .x28, .x29] → t1.getReg x = s.getReg x :=
    fun x hx1 hx2 => (hregB x hx1).trans (hxE x hx2)
  have ht1_30 : t1.getReg .x30 = p := by rw [ht1r .x30 (by decide) (by decide), h30]
  have ht1_16 : t1.getReg .x16 = s.getReg .x16 := ht1r .x16 (by decide) (by decide)
  have ht1m : ∀ a, t1.getMem a = s.getMem a := fun a => (hmemB a).trans (hmemE a)
  -- block H (idx 56..61): acc = r ^^^ coef, p -= 16, loop test
  have hsubH : CodeAt image (base + BitVec.ofNat 64 (4 * 42)) psH := by
    simpa [psH] using CodeAt.sub hcode 42 6 (by decide)
  have hstH := symRun_reloc psHSym psIndepH hsubH t1 ht1pc
    (by
      simp only [Result.obligs, psHSym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, ht1_30]
      exact ⟨pis_valid8 p 8 hp8 (by decide) (by omega), pis_valid8 p 0 hp8 (by decide) (by omega)⟩)
  set t := psHSym.res.st.toState t1
    (psHSym.res.pc.eval t1 + ((base + BitVec.ofNat 64 (4 * 42)) - 0x1000#64)) with ht
  have hregH : RegsPreserved pisLoopClob t1 t := SymState.regsPreserved psPresH t1 _
  have hmemH : ∀ a, t.getMem a = t1.getMem a := SymState.memEq_of_nil psMemH t1 _
  have hg0 : (0#128 ^^^ gfMulSmall (4 + 1) acc c) = gfMulSmall 5 acc c := BitVec.zero_xor
  refine ⟨_, t, Steps.of_eq (hstE.trans (hstB.trans hstH)) rfl rfl, ?_, ?_, ?_, ?_, ?_,
    hregE.trans ((hregB.mono (by decide)).trans hregH (fun _ h => h) (fun _ h => h))
      (fun _ h => h) (fun _ h => h),
    fun a => (hmemH a).trans (ht1m a)⟩
  · simp only [psESym.res, psHSym.res]; omega
  · simp only [ht, SymState.toState_pc, psHSym.res, E.eval, BinOp.eval, CmpOp.eval, ht1_30, ht1_16]
    cases hlt : BitVec.ult (p + 18446744073709551600#64) (s.getReg .x16)
    · simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true]; exact bv_reloc_off base _ _ _ rfl
    · simp only [Bool.not_true, ↓reduceIte, Bool.false_eq_true]; exact bv_reloc_off base _ _ _ rfl
  · simp only [ht, SymState.toState_getReg, psHSym.res, RegFile.get, E.eval, BinOp.eval, ht1_30]
    rw [ht1_6, ht1m, hm0, hg0, xor128_lo]
  · simp only [ht, SymState.toState_getReg, psHSym.res, RegFile.get, E.eval, BinOp.eval, ht1_30]
    rw [ht1_7, ht1m, hm8, hg0, xor128_hi]
  · simp only [ht, SymState.toState_getReg, psHSym.res, RegFile.get, E.eval, BinOp.eval, ht1_30]

/-! ### One chain (idx `34..67`): Horner over the four coefficients, store at `dst + c * 2^sh` -/

/-- The four `GF(2^128)` coefficients at `0x1000 + 16 * j` (low word first). -/
def CoefsInMem (s : MachineState) (a0 a1 a2 a3 : BitVec 128) : Prop :=
  s.getMem 0x1000#64 = a0.extractLsb' 0 64 ∧ s.getMem 0x1008#64 = a0.extractLsb' 64 64 ∧
  s.getMem 0x1010#64 = a1.extractLsb' 0 64 ∧ s.getMem 0x1018#64 = a1.extractLsb' 64 64 ∧
  s.getMem 0x1020#64 = a2.extractLsb' 0 64 ∧ s.getMem 0x1028#64 = a2.extractLsb' 64 64 ∧
  s.getMem 0x1030#64 = a3.extractLsb' 0 64 ∧ s.getMem 0x1038#64 = a3.extractLsb' 64 64

private theorem pis_shl_add (x k c : Nat) (hk : k < 64) (hlt : 2 ^ k * x + c < 2 ^ 64) :
    (BitVec.ofNat 64 x <<< ((BitVec.ofNat 64 k).toNat % 64)) + BitVec.ofNat 64 c =
      BitVec.ofNat 64 (c + 2 ^ k * x) := by
  have hk0 : (BitVec.ofNat 64 k).toNat % 64 = k := by
    rw [bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt hk]
  rw [hk0]
  apply BitVec.eq_of_toNat_eq
  have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
  have h2 : x ≤ x * 2 ^ k := Nat.le_mul_of_pos_right x h1
  have hcomm : x * 2 ^ k = 2 ^ k * x := Nat.mul_comm x (2 ^ k)
  rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, bv_ofNat_toNat_of_lt (by omega),
    bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega),
    Nat.shiftLeft_eq, hcomm, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

private theorem bv_ult_ofNat {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    BitVec.ult (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = decide (a < b) := by
  simp [BitVec.ult, bv_ofNat_toNat_of_lt ha, bv_ofNat_toNat_of_lt hb]

private theorem psPresDx : regFilePreserved [.x10, .x11, .x30] psDSym.res.st.regs = true := rfl
private theorem psPresOx : regFilePreserved [.x5, .x17] psOSym.res.st.regs = true := rfl

private theorem pis_outer_iter {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_pis_starts) (s : MachineState)
    (hpc : s.pc = base + BitVec.ofNat 64 (4 * 20))
    (a0 a1 a2 a3 : BitVec 128) (c L dst sh : Nat) (hcL : c < L) (hL : L ≤ 22)
    (hsh : sh = 4 ∨ sh = 5) (hdst8 : dst % 8 = 0) (hdstHi : dst + L * 2 ^ sh ≤ 0xfffd30)
    (h13 : s.getReg .x13 = BitVec.ofNat 64 L) (h14 : s.getReg .x14 = BitVec.ofNat 64 dst)
    (h15 : s.getReg .x15 = BitVec.ofNat 64 sh) (h16 : s.getReg .x16 = 0x1000#64)
    (h17 : s.getReg .x17 = BitVec.ofNat 64 c) (hco : CoefsInMem s a0 a1 a2 a3) :
    ∃ k t, Steps image s k k t ∧ k ≤ 264 ∧
      t.pc = base + BitVec.ofNat 64 (4 * (if c + 1 < L then 20 else 54)) ∧
      t.getReg .x17 = BitVec.ofNat 64 (c + 1) ∧
      t.getMem (BitVec.ofNat 64 (dst + c * 2 ^ sh)) = (pisStart a0 a1 a2 a3 c).extractLsb' 0 64 ∧
      t.getMem (BitVec.ofNat 64 (dst + c * 2 ^ sh + 8)) =
        (pisStart a0 a1 a2 a3 c).extractLsb' 64 64 ∧
      (∀ a, a ≠ BitVec.ofNat 64 (dst + c * 2 ^ sh) → a ≠ BitVec.ofNat 64 (dst + c * 2 ^ sh + 8) →
        t.getMem a = s.getMem a) ∧
      RegsPreserved pisIterClob s t := by
  obtain ⟨hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7⟩ := hco
  have hS16 : 16 ≤ 2 ^ sh := by rcases hsh with rfl | rfl <;> decide
  have h8S : 8 ∣ 2 ^ sh := by rcases hsh with rfl | rfl <;> decide
  have hsh64 : sh < 64 := by rcases hsh with rfl | rfl <;> decide
  have hSle : c * 2 ^ sh + 2 ^ sh ≤ L * 2 ^ sh := by
    have := Nat.mul_le_mul_right (2 ^ sh) (show c + 1 ≤ L by omega)
    rwa [Nat.add_mul, Nat.one_mul] at this
  have hq8 : (c * 2 ^ sh) % 8 = 0 := Nat.mod_eq_zero_of_dvd (Dvd.dvd.mul_left h8S c)
  have hcl : c < 2 ^ 64 := by omega
  -- block D (idx 34..36): acc = a3, p = 0x1020
  have hsubD : CodeAt image (base + BitVec.ofNat 64 (4 * 20)) psD := by
    simpa [psD] using CodeAt.sub hcode 20 3 (by decide)
  have hstD := symRun_reloc psDSym psIndepD hsubD s hpc
    (by simp only [Result.obligs, psDSym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h16]; decide)
  set u1 := psDSym.res.st.toState s
    (psDSym.res.pc.eval s + ((base + BitVec.ofNat 64 (4 * 20)) - 0x1000#64)) with hu1
  have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 23) := by
    simp only [hu1, SymState.toState_pc, psDSym.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
  have hregD : RegsPreserved pisLoopClob s u1 := SymState.regsPreserved psPresD s _
  have hxD : ∀ x : Reg, x ∉ [.x10, .x11, .x30] → u1.getReg x = s.getReg x :=
    fun x hx => SymState.regsPreserved psPresDx s _ x hx
  have hmemD : ∀ a, u1.getMem a = s.getMem a := SymState.memEq_of_nil psMemD s _
  have hu1_10 : u1.getReg .x10 = a3.extractLsb' 0 64 := by
    simp only [hu1, SymState.toState_getReg, psDSym.res, RegFile.get, E.eval, BinOp.eval, h16]
    exact hc6
  have hu1_11 : u1.getReg .x11 = a3.extractLsb' 64 64 := by
    simp only [hu1, SymState.toState_getReg, psDSym.res, RegFile.get, E.eval, BinOp.eval, h16]
    exact hc7
  have hu1_30 : u1.getReg .x30 = 0x1020#64 := by
    simp only [hu1, SymState.toState_getReg, psDSym.res, RegFile.get, E.eval, BinOp.eval, h16]; rfl
  have hu1_16 : u1.getReg .x16 = 0x1000#64 := by rw [hxD .x16 (by decide), h16]
  -- Horner, p = 0x1020 (coefficient a2)
  obtain ⟨k1, t1, hst1, hk1, ht1pc, ht1_10, ht1_11, ht1_30, hreg1, hmem1⟩ :=
    pis_horner hcode u1 hu1pc a3 a2 c hcl 0x1020#64 (by decide) (by decide) hu1_10 hu1_11
      (by rw [hxD .x17 (by decide), h17]) hu1_30 (by rw [hmemD]; exact hc4)
      (by rw [hmemD]; exact hc5)
  have ht1pc' : t1.pc = base + BitVec.ofNat 64 (4 * 23) := by rw [ht1pc, hu1_16]; rfl
  have ht1r : ∀ x : Reg, x ∉ pisLoopClob → x ∉ [.x10, .x11, .x30] → t1.getReg x = s.getReg x :=
    fun x hx1 hx2 => (hreg1 x hx1).trans (hxD x hx2)
  -- Horner, p = 0x1010 (coefficient a1)
  obtain ⟨k2, t2, hst2, hk2, ht2pc, ht2_10, ht2_11, ht2_30, hreg2, hmem2⟩ :=
    pis_horner hcode t1 ht1pc' (gfMulSmall 5 a3 c ^^^ a2) a1 c hcl 0x1010#64 (by decide) (by decide)
      ht1_10 ht1_11 (by rw [ht1r .x17 (by decide) (by decide), h17]) (by rw [ht1_30]; rfl)
      (by rw [hmem1, hmemD]; exact hc2) (by rw [hmem1, hmemD]; exact hc3)
  have ht2pc' : t2.pc = base + BitVec.ofNat 64 (4 * 23) := by
    rw [ht2pc, hreg1 .x16 (by decide), hu1_16]; rfl
  have ht2r : ∀ x : Reg, x ∉ pisLoopClob → x ∉ [.x10, .x11, .x30] → t2.getReg x = s.getReg x :=
    fun x hx1 hx2 => (hreg2 x hx1).trans (ht1r x hx1 hx2)
  -- Horner, p = 0x1000 (coefficient a0)
  obtain ⟨k3, t3, hst3, hk3, ht3pc, ht3_10, ht3_11, ht3_30, hreg3, hmem3⟩ :=
    pis_horner hcode t2 ht2pc' (gfMulSmall 5 (gfMulSmall 5 a3 c ^^^ a2) c ^^^ a1) a0 c hcl 0x1000#64
      (by decide) (by decide) ht2_10 ht2_11 (by rw [ht2r .x17 (by decide) (by decide), h17])
      (by rw [ht2_30]; rfl)
      (by rw [hmem2, hmem1, hmemD]; exact hc0) (by rw [hmem2, hmem1, hmemD]; exact hc1)
  have ht3pc' : t3.pc = base + BitVec.ofNat 64 (4 * 48) := by
    rw [ht3pc, hreg2 .x16 (by decide), hreg1 .x16 (by decide), hu1_16]; rfl
  have ht3r : ∀ x : Reg, x ∉ pisLoopClob → x ∉ [.x10, .x11, .x30] → t3.getReg x = s.getReg x :=
    fun x hx1 hx2 => (hreg3 x hx1).trans (ht2r x hx1 hx2)
  have ht3m : ∀ a, t3.getMem a = s.getMem a := fun a =>
    (hmem3 a).trans ((hmem2 a).trans ((hmem1 a).trans (hmemD a)))
  have ht3_13 : t3.getReg .x13 = BitVec.ofNat 64 L := by rw [ht3r .x13 (by decide) (by decide), h13]
  have ht3_14 : t3.getReg .x14 = BitVec.ofNat 64 dst := by rw [ht3r .x14 (by decide) (by decide), h14]
  have ht3_15 : t3.getReg .x15 = BitVec.ofNat 64 sh := by rw [ht3r .x15 (by decide) (by decide), h15]
  have ht3_17 : t3.getReg .x17 = BitVec.ofNat 64 c := by rw [ht3r .x17 (by decide) (by decide), h17]
  -- the slot address
  have hslot : (t3.getReg .x17 <<< ((t3.getReg .x15).toNat % 64)) + t3.getReg .x14 =
      BitVec.ofNat 64 (dst + c * 2 ^ sh) := by
    rw [ht3_17, ht3_15, ht3_14, pis_shl_add c sh dst hsh64 (by rw [Nat.mul_comm]; omega),
      Nat.mul_comm (2 ^ sh) c]
  have hslot8 : BitVec.ofNat 64 (dst + c * 2 ^ sh) + 8#64 = BitVec.ofNat 64 (dst + c * 2 ^ sh + 8) :=
    bv_ofNat_add _ _
  have hslot0 : BitVec.ofNat 64 (dst + c * 2 ^ sh) + 0#64 = BitVec.ofNat 64 (dst + c * 2 ^ sh) :=
    BitVec.add_zero _
  have hne8 : BitVec.ofNat 64 (dst + c * 2 ^ sh) ≠ BitVec.ofNat 64 (dst + c * 2 ^ sh + 8) :=
    bv_ofNat_ne (by omega) (by omega) (by omega)
  -- block O (idx 62..67): store, `c += 1`, loop test
  have hsubO : CodeAt image (base + BitVec.ofNat 64 (4 * 48)) psO := by
    simpa [psO] using CodeAt.sub hcode 48 6 (by decide)
  have hpv : (BitVec.ofNat 64 (dst + c * 2 ^ sh)).toNat = dst + c * 2 ^ sh :=
    bv_ofNat_toNat_of_lt (by omega)
  have hstO := symRun_reloc psOSym psIndepO hsubO t3 ht3pc'
    (by
      simp only [Result.obligs, psOSym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hslot]
      exact ⟨pis_valid8 _ 8 (by rw [hpv]; omega) (by decide) (by rw [hpv]; omega),
        pis_valid8 _ 0 (by rw [hpv]; omega) (by decide) (by rw [hpv]; omega)⟩)
  set t := psOSym.res.st.toState t3
    (psOSym.res.pc.eval t3 + ((base + BitVec.ofNat 64 (4 * 48)) - 0x1000#64)) with ht
  have hregO : RegsPreserved pisIterClob t3 t := SymState.regsPreserved psPresO t3 _
  have hmemO : ∀ a, t.getMem a = if a = BitVec.ofNat 64 (dst + c * 2 ^ sh + 8) then t3.getReg .x11
      else if a = BitVec.ofNat 64 (dst + c * 2 ^ sh) then t3.getReg .x10 else t3.getMem a := by
    intro a
    simp only [ht, SymState.toState_getMem, psOSym.res, memEval, Addr.eval, E.eval, BinOp.eval, hslot,
      hslot8, hslot0]
  have hpis : gfMulSmall 5 (gfMulSmall 5 (gfMulSmall 5 a3 c ^^^ a2) c ^^^ a1) c ^^^ a0 =
      pisStart a0 a1 a2 a3 c := rfl
  refine ⟨_, t, Steps.of_eq (hstD.trans (hst1.trans (hst2.trans (hst3.trans hstO)))) rfl rfl,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [psDSym.res, psOSym.res]; omega
  · simp only [ht, SymState.toState_pc, psOSym.res, E.eval, BinOp.eval, CmpOp.eval, ht3_17, ht3_13,
      bv_ofNat_add, bv_ult_ofNat (show c + 1 < 2 ^ 64 by omega) (show L < 2 ^ 64 by omega)]
    by_cases hlt : c + 1 < L
    · simp only [hlt, decide_true, ↓reduceIte]; exact bv_reloc_off base _ _ _ rfl
    · simp only [hlt, decide_false, ↓reduceIte, Bool.false_eq_true]; exact bv_reloc_off base _ _ _ rfl
  · simp only [ht, SymState.toState_getReg, psOSym.res, RegFile.get, E.eval, BinOp.eval, ht3_17]
    exact bv_ofNat_add c 1
  · rw [hmemO, if_neg hne8, if_pos rfl, ht3_10, hpis]
  · rw [hmemO, if_pos rfl, ht3_11, hpis]
  · intro a ha1 ha2
    rw [hmemO, if_neg ha2, if_neg ha1, ht3m]
  · exact hregD.trans (hreg1.trans (hreg2.trans (hreg3.trans hregO (by decide) (fun _ h => h))
      (by decide) (fun _ h => h)) (by decide) (fun _ h => h)) (by decide) (fun _ h => h)

/-! ### The chain loop (idx `34..67`, chains `c .. L - 1`) -/

private theorem pis_outer_loop {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_pis_starts) (a0 a1 a2 a3 : BitVec 128) (L dst sh : Nat)
    (hL : L ≤ 22) (hsh : sh = 4 ∨ sh = 5) (hdst8 : dst % 8 = 0) (hdstLo : 0x1060 ≤ dst)
    (hdstHi : dst + L * 2 ^ sh ≤ 0xfffd30) :
    ∀ (n c : Nat) (s : MachineState), c + (n + 1) = L →
      s.pc = base + BitVec.ofNat 64 (4 * 20) →
      s.getReg .x13 = BitVec.ofNat 64 L → s.getReg .x14 = BitVec.ofNat 64 dst →
      s.getReg .x15 = BitVec.ofNat 64 sh → s.getReg .x16 = 0x1000#64 →
      s.getReg .x17 = BitVec.ofNat 64 c → CoefsInMem s a0 a1 a2 a3 →
      ∃ k t, Steps image s k k t ∧ k ≤ 264 * (n + 1) ∧
        t.pc = base + BitVec.ofNat 64 (4 * 54) ∧
        (∀ j, c ≤ j → j < L →
          t.getMem (BitVec.ofNat 64 (dst + j * 2 ^ sh)) = (pisStart a0 a1 a2 a3 j).extractLsb' 0 64 ∧
          t.getMem (BitVec.ofNat 64 (dst + j * 2 ^ sh + 8)) =
            (pisStart a0 a1 a2 a3 j).extractLsb' 64 64) ∧
        MemEqOutside [(dst + c * 2 ^ sh, dst + L * 2 ^ sh)] s t ∧
        RegsPreserved pisIterClob s t := by
  have hS16 : 16 ≤ 2 ^ sh := by rcases hsh with rfl | rfl <;> decide
  intro n
  induction n with
  | zero =>
    intro c s hcn hpc h13 h14 h15 h16 h17 hco
    have hcL : c < L := by omega
    obtain ⟨k, t, hst, hk, htpc, _, ht0, ht8, hfr, hreg⟩ :=
      pis_outer_iter hcode s hpc a0 a1 a2 a3 c L dst sh hcL hL hsh hdst8 hdstHi
        h13 h14 h15 h16 h17 hco
    have hSle : c * 2 ^ sh + 2 ^ sh ≤ L * 2 ^ sh := by
      have := Nat.mul_le_mul_right (2 ^ sh) (show c + 1 ≤ L by omega)
      rwa [Nat.add_mul, Nat.one_mul] at this
    refine ⟨k, t, hst, by omega, ?_, ?_, ?_, hreg⟩
    · rw [htpc, if_neg (by omega)]
    · intro j hj1 hj2
      have hjc : j = c := by omega
      subst hjc
      exact ⟨ht0, ht8⟩
    · intro a ha
      have h1 := ha (dst + c * 2 ^ sh, dst + L * 2 ^ sh) (by simp)
      apply hfr
      · intro heq; rw [heq, bv_ofNat_toNat_of_lt (by omega)] at h1; omega
      · intro heq; rw [heq, bv_ofNat_toNat_of_lt (by omega)] at h1; omega
  | succ m ih =>
    intro c s hcn hpc h13 h14 h15 h16 h17 hco
    have hcL : c < L := by omega
    have hSle : (c + 1) * 2 ^ sh + 2 ^ sh ≤ L * 2 ^ sh := by
      have := Nat.mul_le_mul_right (2 ^ sh) (show c + 1 + 1 ≤ L by omega)
      rwa [Nat.add_mul (c + 1) 1, Nat.one_mul] at this
    have hcS : (c + 1) * 2 ^ sh = c * 2 ^ sh + 2 ^ sh := by rw [Nat.add_mul, Nat.one_mul]
    obtain ⟨k1, u, hst1, hk1, hupc, hu17, hu0, hu8, hfr1, hreg1⟩ :=
      pis_outer_iter hcode s hpc a0 a1 a2 a3 c L dst sh hcL hL hsh hdst8 hdstHi
        h13 h14 h15 h16 h17 hco
    have hupc' : u.pc = base + BitVec.ofNat 64 (4 * 20) := by rw [hupc, if_pos (by omega)]
    have hslotNe : ∀ a : Nat, a < 0x1060 → BitVec.ofNat 64 a ≠ BitVec.ofNat 64 (dst + c * 2 ^ sh) ∧
        BitVec.ofNat 64 a ≠ BitVec.ofNat 64 (dst + c * 2 ^ sh + 8) := fun a ha =>
      ⟨bv_ofNat_ne (by omega) (by omega) (by omega), bv_ofNat_ne (by omega) (by omega) (by omega)⟩
    have hcoU : CoefsInMem u a0 a1 a2 a3 := by
      obtain ⟨hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7⟩ := hco
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hfr1 _ (hslotNe 0x1000 (by decide)).1 (hslotNe 0x1000 (by decide)).2]; exact hc0
      · rw [hfr1 _ (hslotNe 0x1008 (by decide)).1 (hslotNe 0x1008 (by decide)).2]; exact hc1
      · rw [hfr1 _ (hslotNe 0x1010 (by decide)).1 (hslotNe 0x1010 (by decide)).2]; exact hc2
      · rw [hfr1 _ (hslotNe 0x1018 (by decide)).1 (hslotNe 0x1018 (by decide)).2]; exact hc3
      · rw [hfr1 _ (hslotNe 0x1020 (by decide)).1 (hslotNe 0x1020 (by decide)).2]; exact hc4
      · rw [hfr1 _ (hslotNe 0x1028 (by decide)).1 (hslotNe 0x1028 (by decide)).2]; exact hc5
      · rw [hfr1 _ (hslotNe 0x1030 (by decide)).1 (hslotNe 0x1030 (by decide)).2]; exact hc6
      · rw [hfr1 _ (hslotNe 0x1038 (by decide)).1 (hslotNe 0x1038 (by decide)).2]; exact hc7
    obtain ⟨k2, t, hst2, hk2, htpc, hslots, hfr2, hreg2⟩ :=
      ih (c + 1) u (by omega) hupc' (by rw [hreg1 .x13 (by decide), h13])
        (by rw [hreg1 .x14 (by decide), h14]) (by rw [hreg1 .x15 (by decide), h15])
        (by rw [hreg1 .x16 (by decide), h16]) hu17 hcoU
    have hout : ∀ a : Nat, a < dst + (c + 1) * 2 ^ sh → a < 2 ^ 64 →
        u.getMem (BitVec.ofNat 64 a) = t.getMem (BitVec.ofNat 64 a) := fun a ha ha64 => by
      refine (hfr2 _ ?_).symm
      intro rng hrng
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
      subst hrng
      left; rw [bv_ofNat_toNat_of_lt ha64]; exact ha
    refine ⟨k1 + k2, t, hst1.trans hst2, by omega, htpc, ?_, ?_,
      hreg1.trans hreg2 (fun _ h => h) (fun _ h => h)⟩
    · intro j hj1 hj2
      rcases Nat.eq_or_lt_of_le hj1 with hjc | hjc
      · subst hjc
        refine ⟨?_, ?_⟩
        · rw [← hout _ (by omega) (by omega)]; exact hu0
        · rw [← hout _ (by omega) (by omega)]; exact hu8
      · exact hslots j hjc hj2
    · intro a ha
      have h1 := ha (dst + c * 2 ^ sh, dst + L * 2 ^ sh) (by simp)
      have hne0 : a ≠ BitVec.ofNat 64 (dst + c * 2 ^ sh) := by
        intro heq; rw [heq, bv_ofNat_toNat_of_lt (by omega)] at h1; omega
      have hne8 : a ≠ BitVec.ofNat 64 (dst + c * 2 ^ sh + 8) := by
        intro heq; rw [heq, bv_ofNat_toNat_of_lt (by omega)] at h1; omega
      rw [← hfr1 a hne0 hne8]
      apply hfr2
      intro rng hrng
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
      subst hrng
      dsimp only
      omega

/-! ### Prefix helpers: PRF headers, coefficient halves, frames -/

private theorem pis_hdr0 (layer lf : Nat) (hly : layer < 16) (hlf : lf < 4096) :
    ((BitVec.ofNat 64 layer <<< 12) ||| (BitVec.ofNat 64 lf <<< 16)) ||| 1#64 =
      packHdr0 TAG_PRF 0 layer lf 0 0 0 := by
  rw [← packHdr0_prfHt layer lf 0 hly hlf (by decide),
    show (BitVec.ofNat 64 0 <<< 28 : Word) = 0#64 from by decide, BitVec.or_zero,
    BitVec.or_comm ((BitVec.ofNat 64 layer <<< 12) ||| (BitVec.ofNat 64 lf <<< 16)) 1#64,
    BitVec.or_assoc]

private theorem pis_hdr1 (layer lf : Nat) (hly : layer < 16) (hlf : lf < 4096) :
    packHdr0 TAG_PRF 0 layer lf 0 0 0 ||| 268435456#64 = packHdr0 TAG_PRF 0 layer lf 1 0 0 := by
  rw [← packHdr0_prfHt layer lf 0 hly hlf (by decide), ← packHdr0_prfHt layer lf 1 hly hlf (by decide),
    show (BitVec.ofNat 64 0 <<< 28 : Word) = 0#64 from by decide, BitVec.or_zero,
    show (BitVec.ofNat 64 1 <<< 28 : Word) = 268435456#64 from by decide]

private theorem memEqOutside_sub {r₁ r₂ : List (Nat × Nat)} {s t : MachineState}
    (h : MemEqOutside r₁ s t) (hsub : ∀ rng ∈ r₁, rng ∈ r₂) : MemEqOutside r₂ s t :=
  h.mono (fun _ ha rng hrng => ha rng (hsub rng hrng))

private theorem ext128_lo_lo (p : BitVec 256) :
    (p.extractLsb' 0 128).extractLsb' 0 64 = p.extractLsb' 0 64 :=
  (seedNode_parts _).1.symm.trans (seedNode_extract256_lo p).1
private theorem ext128_lo_hi (p : BitVec 256) :
    (p.extractLsb' 0 128).extractLsb' 64 64 = p.extractLsb' 64 64 :=
  (seedNode_parts _).2.1.symm.trans (seedNode_extract256_lo p).2.1
private theorem ext128_hi_lo (p : BitVec 256) :
    (p.extractLsb' 128 128).extractLsb' 0 64 = p.extractLsb' 128 64 :=
  (seedNode_parts _).1.symm.trans (seedNode_extract256_hi p).1
private theorem ext128_hi_hi (p : BitVec 256) :
    (p.extractLsb' 128 128).extractLsb' 64 64 = p.extractLsb' 192 64 :=
  (seedNode_parts _).2.1.symm.trans (seedNode_extract256_hi p).2.1

private theorem psPresAx : regFilePreserved [.x6, .x7, .x16] psASym.res.st.regs = true := rfl
private theorem psMemA : psASym.res.st.mem = [] := rfl
private theorem psPresBx : regFilePreserved [.x6, .x7, .x12] psBSym.res.st.regs = true := rfl
private theorem psPresCx : regFilePreserved [.x6, .x17] psCSym.res.st.regs = true := rfl

theorem pisStarts_spec {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_pis_starts) (hh : CodeAt image (base + 0x18ac#64) SgHdrHash.CODE_hdr_hash)
    (s : MachineState) (hpc : s.pc = base)
    (skSeed : BitVec 128) (layer tree lf L dst sh : Nat)
    (hly : layer < 4) (hlf : lf < 4096) (hL1 : 1 ≤ L) (hL : L ≤ 22) (hsh : sh = 4 ∨ sh = 5)
    (hdst8 : dst % 8 = 0) (hdstLo : 0x1060 ≤ dst) (hdstHi : dst + L * 2 ^ sh ≤ 0xfffd30)
    (hsk : SkSeedInMem s skSeed)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 layer)
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 tree)
    (ha2 : s.getReg .x12 = BitVec.ofNat 64 lf)
    (ha3 : s.getReg .x13 = BitVec.ofNat 64 L)
    (ha4 : s.getReg .x14 = BitVec.ofNat 64 dst)
    (ha5 : s.getReg .x15 = BitVec.ofNat 64 sh) :
    SimRun image s (pisPrfPairM skSeed layer tree lf) (PIS_STEPS L)
      (fun t res c =>
        t.pc = s.getReg .x1 &&& ~~~1#64 ∧
        PisStartsInMem t dst sh res.1 res.2 L ∧
        RegsPreserved pisStartsClob s t ∧
        MemEqOutside [(0x1000, 0x1060), (dst, dst + L * 2 ^ sh)] s t ∧
        c.steps ≤ PIS_STEPS L ∧
        c.cycles ≤ PIS_CYCLES L ∧
        c.blocks = 2 ∧
        c.calls = 2) := by
  have hrng : ∀ rng ∈ [(0x1000, 0x1060)], rng ∈ [(0x1000, 0x1060), (dst, dst + L * 2 ^ sh)] := by
    intro rng h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢; exact Or.inl h
  -- 1. block A (idx 0..4): header in `t1`, `a6 = 0x1000`; `jal t6, hdr_hash` (idx 5) and the helper up to its `ecall`
  have hsubA : CodeAt image base psA := by
    simpa [psA] using CodeAt.sub hcode 0 5 (by decide)
  have hstA := symRun_reloc psASym psIndepA hsubA s hpc
    (by simp [Result.obligs, psASym.res, Oblig.all])
  set u0 := psASym.res.st.toState s (psASym.res.pc.eval s + (base - 0x1000#64)) with hu0
  have hu0pc : u0.pc = base + BitVec.ofNat 64 (4 * 5) := by
    simp only [hu0, SymState.toState_pc, psASym.res, E.eval]; exact bv_reloc_eq base _ _ rfl
  have hreg0 : RegsPreserved [.x6, .x7, .x16] s u0 := SymState.regsPreserved psPresAx s _
  have hmem0 : ∀ a, u0.getMem a = s.getMem a := SymState.memEq_of_nil psMemA s _
  have hu0_6 : u0.getReg .x6 = packHdr0 TAG_PRF 0 layer lf 0 0 0 := by
    simp only [hu0, SymState.toState_getReg, psASym.res, RegFile.get, E.eval, BinOp.eval, ha0, ha2]
    exact pis_hdr0 layer lf (by omega) hlf
  have hu0_16 : u0.getReg .x16 = 0x1000#64 := by simp [hu0, psASym.res, RegFile.get, E.eval]
  have hjal : fetch image u0 = some (.base (.JAL .x31 0x1898#21)) := by
    rw [CodeAt.fetch_at hcode 5 0x09901fef#32 rfl u0 hu0pc]; rfl
  have hto : u0.pc + signExtend21 0x1898#21 = base + 0x18ac#64 := by
    rw [hu0pc, BitVec.add_assoc]; exact congrArg (base + ·) (by decide)
  obtain ⟨u1h, hstC, hu1hpc, hu1h_31, hregC, hmemC, hu1h_5, hu1h_10, hu1h_11, hu1h_12,
    hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hf1h, hv1h⟩ := SgHdrHash.hdrHash_call hh u0 hjal hto
  -- the state the old block reached at its `ecall` (idx 19): the helper's state with that `pc`
  set u1 := u1h.setPC (base + BitVec.ofNat 64 (4 * 5)) with hu1
  have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 5) := rfl
  have hu1r : ∀ r, u1.getReg r = u1h.getReg r := fun r => by rw [hu1, MachineState.getReg_setPC]
  have hu1mem : ∀ a, u1.getMem a = u1h.getMem a := fun a => by rw [hu1, MachineState.getMem_setPC]
  have hxA : ∀ x : Reg, x ∉ [.x5, .x6, .x7, .x10, .x11, .x12, .x16, .x31] → u1.getReg x = s.getReg x :=
    fun x hx => by
      have h' : ∀ l : List Reg, (∀ y ∈ l, y ∈ [Reg.x5, .x6, .x7, .x10, .x11, .x12, .x16, .x31]) → x ∉ l :=
        fun l hl h => hx (hl x h)
      rw [hu1r, hregC x (h' _ (by decide)), hreg0 x (h' _ (by decide))]
  have hregA : RegsPreserved pisStartsClob s u1 := fun x hx =>
    hxA x (fun h => hx ((show ∀ y ∈ [Reg.x5, .x6, .x7, .x10, .x11, .x12, .x16, .x31], y ∈ pisStartsClob
      from by decide) x h))
  have hmemA : MemEqOutside [(0x1000, 0x1060)] s u1 := fun a ha => by
    have h0 := ha (0x1000, 0x1060) (by simp)
    rw [hu1mem, hmemC a (fun r hr => by simp at hr; subst hr; dsimp only; omega), hmem0]
  have hu1_5  : u1.getReg .x5  = 0#64 := (hu1r _).trans hu1h_5
  have hu1_10 : u1.getReg .x10 = 0x1000#64 := (hu1r _).trans hu1h_10
  have hu1_11 : u1.getReg .x11 = 64#64 := (hu1r _).trans hu1h_11
  have hu1_12 : u1.getReg .x12 = 0x1040#64 := (hu1r _).trans hu1h_12
  have hu1_16 : u1.getReg .x16 = 0x1000#64 := by rw [hu1r, hregC .x16 (by decide), hu0_16]
  have hu1_6 : u1.getReg .x6 = packHdr0 TAG_PRF 0 layer lf 0 0 0 := by
    rw [hu1r, hregC .x6 (by decide), hu0_6]
  have hu1m : ∀ j : Nat, 1 ≤ j → j < 8 →
      u1.getMem (0x1000#64 + BitVec.ofNat 64 (8 * j)) =
        (if j = 1 then BitVec.ofNat 64 tree else if j = 2 then skSeed.extractLsb' 0 64
          else if j = 3 then skSeed.extractLsb' 64 64 else 0) := by
    intro j hj1 hj8
    rcases (show j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hu1mem, show 0x1000#64 + BitVec.ofNat 64 (8 * 1) = 0x1008#64 from by decide, hm1,
        hreg0 .x11 (by decide), ha1]; simp
    · rw [hu1mem, show 0x1000#64 + BitVec.ofNat 64 (8 * 2) = 0x1010#64 from by decide, hm2, hmem0, hsk.1]; simp
    · rw [hu1mem, show 0x1000#64 + BitVec.ofNat 64 (8 * 3) = 0x1018#64 from by decide, hm3, hmem0, hsk.2]; simp
    · rw [hu1mem, show 0x1000#64 + BitVec.ofNat 64 (8 * 4) = 0x1020#64 from by decide, hm4]; simp
    · rw [hu1mem, show 0x1000#64 + BitVec.ofNat 64 (8 * 5) = 0x1028#64 from by decide, hm5]; simp
    · rw [hu1mem, show 0x1000#64 + BitVec.ofNat 64 (8 * 6) = 0x1030#64 from by decide, hm6]; simp
    · rw [hu1mem, show 0x1000#64 + BitVec.ofNat 64 (8 * 7) = 0x1038#64 from by decide, hm7]; simp
  have hq1 : hashInput u1h = wirePrfHt layer tree lf 0 skSeed := by
    unfold wirePrfHt wirePrf
    apply hashInput_eq_mkQuery u1h ADDR_HBUF 1 le_rfl _ hu1h_10 hu1h_11 (by decide) (by decide)
    intro j hj
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 0) = 0x1000#64 from by decide, hm0, hu0_6]; simp
    · have h := hu1m j hj0 (by omega)
      rw [hu1mem] at h
      rw [show ADDR_HBUF = 0x1000#64 from rfl, h]
      have hj0' : j ≠ 0 := by omega
      simp only [hj0', ↓reduceIte]
  -- after the hash: `jalr x0, 0(t6)` back to idx 6 (block B)
  have hjj : ∀ a, Steps image (writeHash u1h a) 1 1 (writeHash u1 a) := fun a => by
    have hw0pc : (writeHash u1h a).pc = base + 0x18ac#64 + BitVec.ofNat 64 (4 * 15) := by
      rw [writeHash_pc, hu1hpc]; exact SgMilli.milli_pc_next _ 14
    have h1 := SgHdrHash.hdrHash_ret hh (writeHash u1h a) hw0pc
    have hx : (writeHash u1h a).getReg .x31 &&& ~~~1#64 = base + BitVec.ofNat 64 (4 * 6) := by
      rw [writeHash_getReg, hu1h_31, hu0pc, SgMilli.milli_pc_next base 5]
      exact bv_ret_align hcode 6
    have heq : (writeHash u1h a).setPC ((writeHash u1h a).getReg .x31 &&& ~~~1#64) = writeHash u1 a := by
      rw [hx, hu1, SgHdrHash.writeHash_setPC, BitVec.add_assoc]
      exact congrArg (fun p => (writeHash u1h a).setPC (base + p)) (by decide)
    rw [← heq]; exact h1
  have hA := SimRun.steps_then (hstA.trans hstC)
    (MemPreds.SimRun.then_exists_steps (SimRun.of_hash hf1h hu1h_5 hv1h hq1) (k := 1)
      (Q := fun t a c => t = writeHash u1 a ∧
        c = ExecCost.add ⟨1, ORACLE_QUERY_RISCV_CYCLES * (wirePrfHt layer tree lf 0 skSeed).blocks,
          (wirePrfHt layer tree lf 0 skSeed).blocks, 1⟩ ⟨1, 1, 0, 0⟩)
      (fun t a c hP _ => by
        obtain ⟨rfl, rfl⟩ := hP
        exact ⟨_, 1, 1, le_rfl, hjj a, rfl, rfl⟩))
  have hw1ne : ∀ (ans : BitVec 256) (a : Word), a ≠ 0x1040#64 → a ≠ 0x1040#64 + 8#64 →
      a ≠ 0x1040#64 + 16#64 → a ≠ 0x1040#64 + 24#64 →
      (writeHash u1 ans).getMem a = u1.getMem a := fun ans a h0 h1 h2 h3 =>
    writeHash_getMem_ne u1 ans a (by rw [hu1_12]; exact h0) (by rw [hu1_12]; exact h1)
      (by rw [hu1_12]; exact h2) (by rw [hu1_12]; exact h3)
  have hout1 : ∀ a : Word, (∀ rng ∈ [(0x1000, 0x1060)], a.toNat < rng.1 ∨ rng.2 ≤ a.toNat) →
      ∀ ans : BitVec 256, (writeHash u1 ans).getMem a = u1.getMem a := by
    intro a ha ans
    have h0 := ha (0x1000, 0x1060) (by simp)
    apply hw1ne
    all_goals (intro heq; have := congrArg BitVec.toNat heq; simp at this; omega)
  unfold pisPrfPairM
  refine (hA.bind
    (ideal₂ := fun p0 => hQuery (wirePrfHt layer tree lf 1 skSeed) >>= fun p1 => pure (p0, p1))
    (m₂ := 15 + 264 * L)
    (P₂ := fun _ _ _ t res c =>
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧ PisStartsInMem t dst sh res.1 res.2 L ∧
      RegsPreserved pisStartsClob s t ∧
      MemEqOutside [(0x1000, 0x1060), (dst, dst + L * 2 ^ sh)] s t ∧
      c.steps ≤ 15 + 264 * L ∧ c.cycles ≤ 14 + 264 * L + ORACLE_QUERY_RISCV_CYCLES ∧
      c.blocks = 1 ∧ c.calls = 1)
    (fun w p0 c1 hP1 _ => ?inner)).conseq ?hm ?himp
  case hm => simp only [psASym.res, PIS_STEPS]; omega
  case himp =>
    rintro t res c ⟨w, p0, c1, c2, ⟨c', ⟨rfl, rfl⟩, _, rfl⟩, _,
      ⟨htpc, hmem, hreg, hframe, hs, hcy, hb, hc⟩, _, rfl⟩ _
    refine ⟨htpc, hmem, hreg, hframe, ?_, ?_, ?_, ?_⟩ <;>
      simp only [ExecCost.add, psASym.res, wirePrfHt, wirePrf, mkQuery_blocks, PIS_STEPS, PIS_CYCLES] <;>
      omega
  case inner =>
    obtain ⟨c', ⟨rfl, rfl⟩, _, rfl⟩ := hP1
    -- 2. block B (idx 20..23): header of pair 1, output to 0x1020
    have hwpc : (writeHash u1 p0).pc = base + BitVec.ofNat 64 (4 * 6) := by
      rw [writeHash_pc, hu1pc, BitVec.add_assoc]; rfl
    have hw0 := writeHash_getMem_words u1 p0
    rw [hu1_12] at hw0
    have hsubB : CodeAt image (base + BitVec.ofNat 64 (4 * 6)) psB := by
      simpa [psB] using CodeAt.sub hcode 6 4 (by decide)
    have hstB := symRun_reloc psBSym psIndepB hsubB (writeHash u1 p0) hwpc
      (by simp only [Result.obligs, psBSym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
            writeHash_getReg, hu1_16]; decide)
    set u2 := psBSym.res.st.toState (writeHash u1 p0)
      (psBSym.res.pc.eval (writeHash u1 p0) + ((base + BitVec.ofNat 64 (4 * 6)) - 0x1000#64)) with hu2
    have hu2pc : u2.pc = base + BitVec.ofNat 64 (4 * 10) := by
      simp only [hu2, SymState.toState_pc, psBSym.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
    have hregB : RegsPreserved pisStartsClob (writeHash u1 p0) u2 := SymState.regsPreserved psPresB _ _
    have hxB : ∀ x : Reg, x ∉ [.x6, .x7, .x12] → u2.getReg x = u1.getReg x := fun x hx => by
      rw [SymState.regsPreserved psPresBx _ _ x hx, writeHash_getReg]
    have hu2_12 : u2.getReg .x12 = 0x1020#64 := by
      simp [hu2, psBSym.res, RegFile.get, E.eval, BinOp.eval, writeHash_getReg, hu1_16]
    have hu2_5 : u2.getReg .x5 = 0#64 := by rw [hxB .x5 (by decide), hu1_5]
    have hu2_10 : u2.getReg .x10 = 0x1000#64 := by rw [hxB .x10 (by decide), hu1_10]
    have hu2_11 : u2.getReg .x11 = 64#64 := by rw [hxB .x11 (by decide), hu1_11]
    have hu2_16 : u2.getReg .x16 = 0x1000#64 := by rw [hxB .x16 (by decide), hu1_16]
    have hu2m : ∀ a, a ≠ 0x1000#64 → u2.getMem a = (writeHash u1 p0).getMem a := fun a ha => by
      simp only [hu2, SymState.toState_getMem, psBSym.res, memEval, Addr.eval, E.eval,
        writeHash_getReg, hu1_16, BitVec.add_zero, ha, ↓reduceIte]
    have hu2m0 : u2.getMem 0x1000#64 = packHdr0 TAG_PRF 0 layer lf 1 0 0 := by
      simp only [hu2, SymState.toState_getMem, psBSym.res, memEval, Addr.eval, E.eval, BinOp.eval,
        writeHash_getReg, hu1_16, hu1_6, BitVec.add_zero, ↓reduceIte]
      exact pis_hdr1 layer lf (by omega) hlf
    have hu2w : ∀ j : Nat, 1 ≤ j → j < 8 →
        u2.getMem (0x1000#64 + BitVec.ofNat 64 (8 * j)) = u1.getMem (0x1000#64 + BitVec.ofNat 64 (8 * j)) := by
      intro j hj1 hj8
      rcases (show j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 by omega) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact (hu2m _ (by decide)).trans (hw1ne p0 _ (by decide) (by decide) (by decide) (by decide))
    have hf2 : fetch image u2 = some (.base .ECALL) := by
      rw [CodeAt.fetch_at hcode 10 0x00000073#32 rfl u2 hu2pc, decode_ecall]
    have hv2 : hashArgumentsValid u2 = true :=
      hashArgumentsValid_of u2 0x1000#64 0x1020#64 1 hu2_10 hu2_11 hu2_12 le_rfl
        (by decide) (by decide) (by decide) (by decide)
    have hq2 : hashInput u2 = wirePrfHt layer tree lf 1 skSeed := by
      unfold wirePrfHt wirePrf
      apply hashInput_eq_mkQuery u2 0x1000#64 1 le_rfl _ hu2_10 hu2_11 (by decide) (by decide)
      intro j hj
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · simpa using hu2m0
      · rw [hu2w j hj0 (by omega), hu1m j hj0 (by omega)]
        have hj0' : j ≠ 0 := by omega
        simp only [hj0', ↓reduceIte]
    have hB := SimRun.steps_then hstB (SimRun.of_hash hf2 hu2_5 hv2 hq2)
    refine (hB.bind (ideal₂ := fun p1 => pure (p0, p1)) (m₂ := 10 + 264 * L)
      (P₂ := fun _ _ _ t res c =>
        t.pc = s.getReg .x1 &&& ~~~1#64 ∧ PisStartsInMem t dst sh res.1 res.2 L ∧
        RegsPreserved pisStartsClob s t ∧
        MemEqOutside [(0x1000, 0x1060), (dst, dst + L * 2 ^ sh)] s t ∧
        c.steps ≤ 10 + 264 * L ∧ c.cycles ≤ 10 + 264 * L ∧ c.blocks = 0 ∧ c.calls = 0)
      (fun w2 p1 c3 hP3 _ => ?inner2)).conseq ?hm2 ?himp2
    case hm2 => simp only [psBSym.res]; omega
    case himp2 =>
      rintro t res c ⟨w2, p1, c3, c4, ⟨c', ⟨rfl, rfl⟩, _, rfl⟩, _,
        ⟨htpc, hmem, hreg, hframe, hs, hcy, hb, hc⟩, _, rfl⟩ _
      refine ⟨htpc, hmem, hreg, hframe, ?_, ?_, ?_, ?_⟩ <;>
        simp only [ExecCost.add, psBSym.res, wirePrfHt, wirePrf, mkQuery_blocks] <;> omega
    case inner2 =>
      obtain ⟨c', ⟨rfl, rfl⟩, _, rfl⟩ := hP3
      -- 3. block C (idx 25..33): copy answer 0 to 0x1000..0x1020, chain counter 0
      have hw2pc : (writeHash u2 p1).pc = base + BitVec.ofNat 64 (4 * 11) := by
        rw [writeHash_pc, hu2pc, BitVec.add_assoc]; rfl
      have hw2 := writeHash_getMem_words u2 p1
      rw [hu2_12] at hw2
      simp only [BitVec.reduceAdd] at hw0 hw2
      have hw2ne : ∀ a : Word, a ≠ 0x1020#64 → a ≠ 0x1020#64 + 8#64 → a ≠ 0x1020#64 + 16#64 →
          a ≠ 0x1020#64 + 24#64 →
          (writeHash u2 p1).getMem a = u2.getMem a := fun a h0 h1 h2 h3 =>
        writeHash_getMem_ne u2 p1 a (by rw [hu2_12]; exact h0) (by rw [hu2_12]; exact h1)
          (by rw [hu2_12]; exact h2) (by rw [hu2_12]; exact h3)
      have hsubC : CodeAt image (base + BitVec.ofNat 64 (4 * 11)) psC := by
        simpa [psC] using CodeAt.sub hcode 11 9 (by decide)
      have hstC := symRun_reloc psCSym psIndepC hsubC (writeHash u2 p1) hw2pc
        (by simp only [Result.obligs, psCSym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
              writeHash_getReg, hu2_16]; decide)
      set u3 := psCSym.res.st.toState (writeHash u2 p1)
        (psCSym.res.pc.eval (writeHash u2 p1) + ((base + BitVec.ofNat 64 (4 * 11)) - 0x1000#64)) with hu3
      have hu3pc : u3.pc = base + BitVec.ofNat 64 (4 * 20) := by
        simp only [hu3, SymState.toState_pc, psCSym.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
      have hregC : RegsPreserved pisStartsClob (writeHash u2 p1) u3 := SymState.regsPreserved psPresC _ _
      have hxC : ∀ x : Reg, x ∉ [.x6, .x17] → u3.getReg x = u2.getReg x := fun x hx => by
        rw [SymState.regsPreserved psPresCx _ _ x hx, writeHash_getReg]
      have hu3_17 : u3.getReg .x17 = BitVec.ofNat 64 0 := by
        simp [hu3, psCSym.res, RegFile.get, E.eval]
      have hu3_13 : u3.getReg .x13 = BitVec.ofNat 64 L := by
        rw [hxC .x13 (by decide), hxB .x13 (by decide), hxA .x13 (by decide), ha3]
      have hu3_14 : u3.getReg .x14 = BitVec.ofNat 64 dst := by
        rw [hxC .x14 (by decide), hxB .x14 (by decide), hxA .x14 (by decide), ha4]
      have hu3_15 : u3.getReg .x15 = BitVec.ofNat 64 sh := by
        rw [hxC .x15 (by decide), hxB .x15 (by decide), hxA .x15 (by decide), ha5]
      have hu3_16 : u3.getReg .x16 = 0x1000#64 := by rw [hxC .x16 (by decide), hu2_16]
      have hu3_1 : u3.getReg .x1 = s.getReg .x1 := by
        rw [hxC .x1 (by decide), hxB .x1 (by decide), hxA .x1 (by decide)]
      have hu3m : ∀ a : Word, a ≠ 0x1000#64 → a ≠ 0x1008#64 → a ≠ 0x1010#64 → a ≠ 0x1018#64 →
          u3.getMem a = (writeHash u2 p1).getMem a := fun a h0 h1 h2 h3 => by
        simp only [hu3, SymState.toState_getMem, psCSym.res, memEval, Addr.eval, E.eval,
          writeHash_getReg, hu2_16, BitVec.reduceAdd, BitVec.add_zero, h0, h1, h2, h3, ↓reduceIte]
      have hcp : ∀ off : Nat, off < 4 →
          u3.getMem (BitVec.ofNat 64 (0x1000 + 8 * off)) = (writeHash u2 p1).getMem (BitVec.ofNat 64 (0x1040 + 8 * off)) := by
        intro off hoff
        rcases (show off = 0 ∨ off = 1 ∨ off = 2 ∨ off = 3 by omega) with rfl | rfl | rfl | rfl <;>
          simp only [hu3, SymState.toState_getMem, psCSym.res, memEval, Addr.eval, E.eval, BinOp.eval,
            writeHash_getReg, hu2_16, BitVec.reduceAdd, BitVec.add_zero, BitVec.reduceEq, ↓reduceIte,
            Nat.reduceMul, Nat.reduceAdd, BitVec.ofNat_eq_ofNat]
      have hp0w : ∀ off : Nat, off < 4 →
          (writeHash u2 p1).getMem (BitVec.ofNat 64 (0x1040 + 8 * off)) = p0.extractLsb' (64 * off) 64 := by
        intro off hoff
        rcases (show off = 0 ∨ off = 1 ∨ off = 2 ∨ off = 3 by omega) with rfl | rfl | rfl | rfl
        · rw [hw2ne _ (by decide) (by decide) (by decide) (by decide), hu2m _ (by decide)]; exact hw0.1
        · rw [hw2ne _ (by decide) (by decide) (by decide) (by decide), hu2m _ (by decide)]; exact hw0.2.1
        · rw [hw2ne _ (by decide) (by decide) (by decide) (by decide), hu2m _ (by decide)]; exact hw0.2.2.1
        · rw [hw2ne _ (by decide) (by decide) (by decide) (by decide), hu2m _ (by decide)]; exact hw0.2.2.2
      have hcoU : CoefsInMem u3 (p0.extractLsb' 0 128) (p0.extractLsb' 128 128)
          (p1.extractLsb' 0 128) (p1.extractLsb' 128 128) := by
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [ext128_lo_lo]; exact (hcp 0 (by decide)).trans (hp0w 0 (by decide))
        · rw [ext128_lo_hi]; exact (hcp 1 (by decide)).trans (hp0w 1 (by decide))
        · rw [ext128_hi_lo]; exact (hcp 2 (by decide)).trans (hp0w 2 (by decide))
        · rw [ext128_hi_hi]; exact (hcp 3 (by decide)).trans (hp0w 3 (by decide))
        · rw [ext128_lo_lo, hu3m _ (by decide) (by decide) (by decide) (by decide)]; exact hw2.1
        · rw [ext128_lo_hi, hu3m _ (by decide) (by decide) (by decide) (by decide)]; exact hw2.2.1
        · rw [ext128_hi_lo, hu3m _ (by decide) (by decide) (by decide) (by decide)]; exact hw2.2.2.1
        · rw [ext128_hi_hi, hu3m _ (by decide) (by decide) (by decide) (by decide)]; exact hw2.2.2.2
      -- 4. the chain loop (idx 34..67) and `ret` (idx 68)
      obtain ⟨k, t', hstL, hk, ht'pc, hslots, hfrL, hregL⟩ :=
        pis_outer_loop hcode (p0.extractLsb' 0 128) (p0.extractLsb' 128 128) (p1.extractLsb' 0 128)
          (p1.extractLsb' 128 128) L dst sh hL hsh hdst8 hdstLo hdstHi (L - 1) 0 u3 (by omega) hu3pc
          hu3_13 hu3_14 hu3_15 hu3_16 hu3_17 hcoU
      have hret := Steps.of_ret hcode 54 rfl t' ht'pc
      refine (SimRun.of_steps_val (p0, p1) (hstC.trans (hstL.trans hret))).conseq
        (by simp only [psCSym.res]; omega) ?_
      rintro t res c ⟨rfl, rfl, rfl⟩ _
      have hregT : RegsPreserved pisStartsClob s t' :=
        hregA.trans ((writeHash_regsPreserved pisStartsClob u1 p0).trans (hregB.trans
          ((writeHash_regsPreserved pisStartsClob u2 p1).trans (hregC.trans hregL
            (fun _ h => h) (by decide)) (fun _ h => h) (fun _ h => h))
          (fun _ h => h) (fun _ h => h)) (fun _ h => h) (fun _ h => h)) (fun _ h => h) (fun _ h => h)
      have hfr1 : MemEqOutside [(0x1000, 0x1060), (dst, dst + L * 2 ^ sh)] s u1 := memEqOutside_sub hmemA hrng
      have hfr2 : MemEqOutside [(0x1000, 0x1060), (dst, dst + L * 2 ^ sh)] u1 (writeHash u1 p0) :=
        fun a ha => hout1 a (fun rng hr => ha rng (hrng rng hr)) p0
      have hfr3 : MemEqOutside [(0x1000, 0x1060), (dst, dst + L * 2 ^ sh)] (writeHash u1 p0) u2 := by
        intro a ha
        have h0 := ha (0x1000, 0x1060) (by simp)
        apply hu2m
        intro heq; have := congrArg BitVec.toNat heq; simp at this; omega
      have hfr4 : MemEqOutside [(0x1000, 0x1060), (dst, dst + L * 2 ^ sh)] u2 (writeHash u2 p1) := by
        intro a ha
        have h0 := ha (0x1000, 0x1060) (by simp)
        apply hw2ne
        all_goals (intro heq; have := congrArg BitVec.toNat heq; simp at this; omega)
      have hfr5 : MemEqOutside [(0x1000, 0x1060), (dst, dst + L * 2 ^ sh)] (writeHash u2 p1) u3 := by
        intro a ha
        have h0 := ha (0x1000, 0x1060) (by simp)
        apply hu3m
        all_goals (intro heq; have := congrArg BitVec.toNat heq; simp at this; omega)
      have hfr6 : MemEqOutside [(0x1000, 0x1060), (dst, dst + L * 2 ^ sh)] u3 t' := by
        intro a ha
        apply hfrL
        intro rng hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        subst hr
        have h1 := ha (dst, dst + L * 2 ^ sh) (by simp)
        simpa using h1
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl⟩
      · show t'.getReg .x1 &&& ~~~1#64 = s.getReg .x1 &&& ~~~1#64
        rw [hregT .x1 (by decide)]
      · intro j hj
        obtain ⟨h0, h8⟩ := hslots j (Nat.zero_le _) hj
        rw [MachineState.getMem_setPC, MachineState.getMem_setPC]
        exact ⟨h0.trans (seedNode_parts _).1.symm, h8.trans (seedNode_parts _).2.1.symm⟩
      · intro r hr
        rw [MachineState.getReg_setPC]; exact hregT r hr
      · intro a ha
        rw [MachineState.getMem_setPC]
        exact ((((hfr1.trans hfr2).trans hfr3).trans hfr4).trans hfr5 |>.trans hfr6) a ha
      · show psCSym.res.steps + (k + 1) ≤ 10 + 264 * L
        simp only [psCSym.res]; omega
      · show psCSym.res.cycles + (k + 1) ≤ 10 + 264 * L
        simp only [psCSym.res]; omega
end ShrincsGolfCandidate.M167_2832.Machine.PisStartsProof
