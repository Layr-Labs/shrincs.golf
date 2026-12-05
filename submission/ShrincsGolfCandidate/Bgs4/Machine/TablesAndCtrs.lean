import ShrincsGolfCandidate.Bgs4.Machine.Base

/-!
# `S = 2,899 B` `init_tables` (`TablesAndCtrs.lean`)

EXT-7 port of the Wave D `TablesAndCtrs.lean` onto the `2,899 B` images.
`initTables_spec`: `init_tables` (`91` insns, shared between `signImage` and `verifyImage`, `91` steps, `106` cycles)
writes `ADDR_CCAP[0..6] = [3, 4, 5, 6, 7, 7, 8]` and the per-layer `HT_PARAMS[l]` (stride `128 B`) for the
layers `(h, n, L, w, V) = (9,512,20,65,524), (9,512,20,65,524), (10,1024,22,43,402), (9,416,22,43,402)`:
`+0 h`, `+8 L`, `+16 w`, `+24 V`, `+32 (489·W1) mod 2^64` (`mul`), `+40 LIMHI = ⌊489·W1 / 2^64⌋` (`35, 35, 24,
24`), `+48 W0 = w^L0`, `+56 W1 = w^L1`, `+64` PR counter radix (`htMaxCtr`), `+72 OB_l = 13 + htOthBase l`
(`61, 80, 99, 120`), `+80 N_l = htN l` (`512, 512, 1024, 416`), `+104 AB_l = 141 + htAuthBase l`
(`144, 153, 162, 172`). The D180 select-table frame lemmas (`SelTableAt.*`) live in `Base.lean`.
-/

namespace ShrincsGolfCandidate.Bgs4.Machine.TablesAndCtrs

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Machine.Rv
open ShrincsGolfCandidate.Bgs4.Machine.Images
open ShrincsGolfCandidate.Bgs4.Machine.Base


/-! ### `init_tables` (`91` insns) -/

/-- `ADDR_CCAP[0..6]` holds `bgsCap j` (`[3, 4, 5, 6, 7, 7, 8]`). -/
def CCapTableAt (s : MachineState) : Prop :=
  ∀ j < 7, s.getByte (ADDR_CCAP + BitVec.ofNat 64 j) = BitVec.ofNat 8 (bgsCap j)

/-- `ADDR_HT_PARAMS[l]` (`stride = 128 B`, `l = 0..3`) holds the `12` layer parameters (`+32` is the low
    word of `489·W1`: `BitVec.ofNat 64` truncates). -/
def HtParamsTableAt (s : MachineState) : Prop :=
  ∀ l < 4,
    let b := ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l)
    s.getMem b = BitVec.ofNat 64 (htHeight l) ∧
    s.getMem (b + 8#64) = BitVec.ofNat 64 (htL l) ∧
    s.getMem (b + 16#64) = BitVec.ofNat 64 (htW l) ∧
    s.getMem (b + 24#64) = BitVec.ofNat 64 (htV l) ∧
    s.getMem (b + 32#64) = BitVec.ofNat 64 (WOTS_HIT_K * htW1 l) ∧
    s.getMem (b + 40#64) = BitVec.ofNat 64 (WOTS_HIT_K * htW1 l / 2 ^ 64) ∧
    s.getMem (b + 48#64) = BitVec.ofNat 64 (htW0 l) ∧
    s.getMem (b + 56#64) = BitVec.ofNat 64 (htW1 l) ∧
    s.getMem (b + 64#64) = BitVec.ofNat 64 (htMaxCtr l) ∧
    s.getMem (b + 72#64) = BitVec.ofNat 64 (13 + htOthBase l) ∧
    s.getMem (b + 80#64) = BitVec.ofNat 64 (htN l) ∧
    s.getMem (b + 104#64) = BitVec.ofNat 64 (141 + htAuthBase l)

/-- Registers clobbered by `init_tables`. -/
def initTablesClob : List Reg := [.x5, .x6, .x7]

/-- Memory ranges modified by `init_tables`: `ADDR_CCAP[0..8)` and `ADDR_HT_PARAMS[0..512)`. -/
def initTablesMem : List (Nat × Nat) := [(0x1320, 0x1328), (0x2c00, 0x2e00)]

set_option maxRecDepth 100000 in
/-- Words `0..89`: `C_CAP` as one `sd` of `0x0008070706050403` at `0x1000 + 800`, then the `HT_PARAMS`
    writes (`lui t0, 0x3`, then `48` stores at `t0 - 1024 + 128·l + k`). Word `90` is `ret`. -/
private def itBlk : List (BitVec 32) := (initTablesCode.drop 0).take 90

set_option maxRecDepth 100000 in
shrincs_block itSym := symRun {} itBlk 0x1000#64 98

set_option maxRecDepth 100000 in
private theorem itIndep : allPcIndep itBlk = true := rfl
set_option maxRecDepth 100000 in
private theorem itPres : regFilePreserved initTablesClob itSym.res.st.regs = true := rfl

set_option maxRecDepth 100000 in
private theorem itObl (s : MachineState) : itSym.res.obligs s := by
  simp [Result.obligs, itSym.res, Oblig.all]

set_option maxRecDepth 100000 in
private theorem itOut (s : MachineState) (pc : Word) :
    MemEqOutside initTablesMem s (itSym.res.st.toState s pc) := by
  intro a ha
  have h1 := ha (0x2c00, 0x2e00) (by simp [initTablesMem])
  have h2 := ha (0x1320, 0x1328) (by simp [initTablesMem])
  simp only [SymState.toState_getMem, itSym.res, memEval, Addr.eval, E.eval]
  have hne : ∀ c : Word, 0x2c00 ≤ c.toNat → c.toNat < 0x2e00 → a ≠ c := fun c hlo hhi h => by
    rw [h] at h1; omega
  have hne2 : a ≠ 0x1320#64 := fun h => by rw [h] at h2; simp at h2
  simp [hne2, hne 0x2c00#64 (by decide) (by decide), hne 0x2c08#64 (by decide) (by decide), hne 0x2c10#64 (by decide) (by decide), hne 0x2c18#64 (by decide) (by decide), hne 0x2c20#64 (by decide) (by decide), hne 0x2c28#64 (by decide) (by decide), hne 0x2c30#64 (by decide) (by decide), hne 0x2c38#64 (by decide) (by decide), hne 0x2c40#64 (by decide) (by decide), hne 0x2c48#64 (by decide) (by decide), hne 0x2c50#64 (by decide) (by decide), hne 0x2c68#64 (by decide) (by decide), hne 0x2c80#64 (by decide) (by decide), hne 0x2c88#64 (by decide) (by decide), hne 0x2c90#64 (by decide) (by decide), hne 0x2c98#64 (by decide) (by decide), hne 0x2ca0#64 (by decide) (by decide), hne 0x2ca8#64 (by decide) (by decide), hne 0x2cb0#64 (by decide) (by decide), hne 0x2cb8#64 (by decide) (by decide), hne 0x2cc0#64 (by decide) (by decide), hne 0x2cc8#64 (by decide) (by decide), hne 0x2cd0#64 (by decide) (by decide), hne 0x2ce8#64 (by decide) (by decide), hne 0x2d00#64 (by decide) (by decide), hne 0x2d08#64 (by decide) (by decide), hne 0x2d10#64 (by decide) (by decide), hne 0x2d18#64 (by decide) (by decide), hne 0x2d20#64 (by decide) (by decide), hne 0x2d28#64 (by decide) (by decide), hne 0x2d30#64 (by decide) (by decide), hne 0x2d38#64 (by decide) (by decide), hne 0x2d40#64 (by decide) (by decide), hne 0x2d48#64 (by decide) (by decide), hne 0x2d50#64 (by decide) (by decide), hne 0x2d68#64 (by decide) (by decide), hne 0x2d80#64 (by decide) (by decide), hne 0x2d88#64 (by decide) (by decide), hne 0x2d90#64 (by decide) (by decide), hne 0x2d98#64 (by decide) (by decide), hne 0x2da0#64 (by decide) (by decide), hne 0x2da8#64 (by decide) (by decide), hne 0x2db0#64 (by decide) (by decide), hne 0x2db8#64 (by decide) (by decide), hne 0x2dc0#64 (by decide) (by decide), hne 0x2dc8#64 (by decide) (by decide), hne 0x2dd0#64 (by decide) (by decide), hne 0x2de8#64 (by decide) (by decide)]

set_option maxRecDepth 100000 in
private theorem itCcapMem (s : MachineState) (pc : Word) :
    (itSym.res.st.toState s pc).getMem 0x1320#64 = 0x0008070706050403#64 := by
  simp only [SymState.toState_getMem, itSym.res, memEval, Addr.eval, E.eval]
  simp

private theorem ccap_align : ∀ j < 8, alignToDword (ADDR_CCAP + BitVec.ofNat 64 j) = 0x1320#64 := by decide

private theorem ccap_vals : ∀ j < 7,
    extractByte 0x0008070706050403#64 (byteOffset (ADDR_CCAP + BitVec.ofNat 64 j)) = BitVec.ofNat 8 (bgsCap j) := by
  decide

private theorem ccap_of_mem (t : MachineState) (h : t.getMem 0x1320#64 = 0x0008070706050403#64) :
    CCapTableAt t := by
  intro j hj
  unfold MachineState.getByte
  rw [ccap_align j (by omega), h]
  exact ccap_vals j hj

set_option maxRecDepth 100000 in
private theorem itValsL0 (s : MachineState) (pc : Word) :
    let t := itSym.res.st.toState s pc
    let b := ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * 0)
    t.getMem b = BitVec.ofNat 64 (htHeight 0) ∧
    t.getMem (b + 8#64) = BitVec.ofNat 64 (htL 0) ∧
    t.getMem (b + 16#64) = BitVec.ofNat 64 (htW 0) ∧
    t.getMem (b + 24#64) = BitVec.ofNat 64 (htV 0) ∧
    t.getMem (b + 32#64) = BitVec.ofNat 64 (WOTS_HIT_K * htW1 0) ∧
    t.getMem (b + 40#64) = BitVec.ofNat 64 (WOTS_HIT_K * htW1 0 / 2 ^ 64) ∧
    t.getMem (b + 48#64) = BitVec.ofNat 64 (htW0 0) ∧
    t.getMem (b + 56#64) = BitVec.ofNat 64 (htW1 0) ∧
    t.getMem (b + 64#64) = BitVec.ofNat 64 (htMaxCtr 0) ∧
    t.getMem (b + 72#64) = BitVec.ofNat 64 (13 + htOthBase 0) ∧
    t.getMem (b + 80#64) = BitVec.ofNat 64 (htN 0) ∧
    t.getMem (b + 104#64) = BitVec.ofNat 64 (141 + htAuthBase 0) := by
  simp only [SymState.toState_getMem, itSym.res, memEval, Addr.eval, E.eval, ADDR_HT_PARAMS]
  simp [htHeight, htL, htW, htV, htW0, htW1, htL0, htL1, htMaxCtr, htRadix, htOthBase, htAuthBase, htN,
    WOTS_HIT_K]

set_option maxRecDepth 100000 in
private theorem itValsL1 (s : MachineState) (pc : Word) :
    let t := itSym.res.st.toState s pc
    let b := ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * 1)
    t.getMem b = BitVec.ofNat 64 (htHeight 1) ∧
    t.getMem (b + 8#64) = BitVec.ofNat 64 (htL 1) ∧
    t.getMem (b + 16#64) = BitVec.ofNat 64 (htW 1) ∧
    t.getMem (b + 24#64) = BitVec.ofNat 64 (htV 1) ∧
    t.getMem (b + 32#64) = BitVec.ofNat 64 (WOTS_HIT_K * htW1 1) ∧
    t.getMem (b + 40#64) = BitVec.ofNat 64 (WOTS_HIT_K * htW1 1 / 2 ^ 64) ∧
    t.getMem (b + 48#64) = BitVec.ofNat 64 (htW0 1) ∧
    t.getMem (b + 56#64) = BitVec.ofNat 64 (htW1 1) ∧
    t.getMem (b + 64#64) = BitVec.ofNat 64 (htMaxCtr 1) ∧
    t.getMem (b + 72#64) = BitVec.ofNat 64 (13 + htOthBase 1) ∧
    t.getMem (b + 80#64) = BitVec.ofNat 64 (htN 1) ∧
    t.getMem (b + 104#64) = BitVec.ofNat 64 (141 + htAuthBase 1) := by
  simp only [SymState.toState_getMem, itSym.res, memEval, Addr.eval, E.eval, ADDR_HT_PARAMS]
  simp [htHeight, htL, htW, htV, htW0, htW1, htL0, htL1, htMaxCtr, htRadix, htOthBase, htAuthBase, htN,
    WOTS_HIT_K]

set_option maxRecDepth 100000 in
private theorem itValsL2 (s : MachineState) (pc : Word) :
    let t := itSym.res.st.toState s pc
    let b := ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * 2)
    t.getMem b = BitVec.ofNat 64 (htHeight 2) ∧
    t.getMem (b + 8#64) = BitVec.ofNat 64 (htL 2) ∧
    t.getMem (b + 16#64) = BitVec.ofNat 64 (htW 2) ∧
    t.getMem (b + 24#64) = BitVec.ofNat 64 (htV 2) ∧
    t.getMem (b + 32#64) = BitVec.ofNat 64 (WOTS_HIT_K * htW1 2) ∧
    t.getMem (b + 40#64) = BitVec.ofNat 64 (WOTS_HIT_K * htW1 2 / 2 ^ 64) ∧
    t.getMem (b + 48#64) = BitVec.ofNat 64 (htW0 2) ∧
    t.getMem (b + 56#64) = BitVec.ofNat 64 (htW1 2) ∧
    t.getMem (b + 64#64) = BitVec.ofNat 64 (htMaxCtr 2) ∧
    t.getMem (b + 72#64) = BitVec.ofNat 64 (13 + htOthBase 2) ∧
    t.getMem (b + 80#64) = BitVec.ofNat 64 (htN 2) ∧
    t.getMem (b + 104#64) = BitVec.ofNat 64 (141 + htAuthBase 2) := by
  simp only [SymState.toState_getMem, itSym.res, memEval, Addr.eval, E.eval, ADDR_HT_PARAMS]
  simp [htHeight, htL, htW, htV, htW0, htW1, htL0, htL1, htMaxCtr, htRadix, htOthBase, htAuthBase, htN,
    WOTS_HIT_K]

set_option maxRecDepth 100000 in
private theorem itValsL3 (s : MachineState) (pc : Word) :
    let t := itSym.res.st.toState s pc
    let b := ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * 3)
    t.getMem b = BitVec.ofNat 64 (htHeight 3) ∧
    t.getMem (b + 8#64) = BitVec.ofNat 64 (htL 3) ∧
    t.getMem (b + 16#64) = BitVec.ofNat 64 (htW 3) ∧
    t.getMem (b + 24#64) = BitVec.ofNat 64 (htV 3) ∧
    t.getMem (b + 32#64) = BitVec.ofNat 64 (WOTS_HIT_K * htW1 3) ∧
    t.getMem (b + 40#64) = BitVec.ofNat 64 (WOTS_HIT_K * htW1 3 / 2 ^ 64) ∧
    t.getMem (b + 48#64) = BitVec.ofNat 64 (htW0 3) ∧
    t.getMem (b + 56#64) = BitVec.ofNat 64 (htW1 3) ∧
    t.getMem (b + 64#64) = BitVec.ofNat 64 (htMaxCtr 3) ∧
    t.getMem (b + 72#64) = BitVec.ofNat 64 (13 + htOthBase 3) ∧
    t.getMem (b + 80#64) = BitVec.ofNat 64 (htN 3) ∧
    t.getMem (b + 104#64) = BitVec.ofNat 64 (141 + htAuthBase 3) := by
  simp only [SymState.toState_getMem, itSym.res, memEval, Addr.eval, E.eval, ADDR_HT_PARAMS]
  simp [htHeight, htL, htW, htV, htW0, htW1, htL0, htL1, htMaxCtr, htRadix, htOthBase, htAuthBase, htN,
    WOTS_HIT_K]

set_option maxRecDepth 100000 in
theorem initTables_spec {image : Image} {base : Word}
    (hcode : CodeAt image base initTablesCode)
    (s : MachineState) (hpc : s.pc = base) :
    ∃ t : MachineState,
      Steps image s 91 106 t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      CCapTableAt t ∧
      HtParamsTableAt t ∧
      RegsPreserved initTablesClob s t ∧
      MemEqOutside initTablesMem s t := by
  have hsub : CodeAt image base itBlk := by
    simpa [itBlk] using CodeAt.sub hcode 0 90 (by decide)
  have hret_code : initTablesCode[90]? = some 0x00008067#32 := rfl
  have hst := symRun_reloc itSym itIndep hsub s hpc (itObl s)
  set s8 := itSym.res.st.toState s (itSym.res.pc.eval s + (base - 0x1000#64))
  have hs8_pc : s8.pc = base + BitVec.ofNat 64 (4 * 90) := by
    simp only [s8, SymState.toState_pc, itSym.res, E.eval]; exact bv_reloc_pc0 base 0x168#64
  have hstRet := Steps.of_ret hcode 90 hret_code s8 hs8_pc
  set t := s8.setPC (s8.getReg .x1 &&& ~~~1#64)
  have hsteps_all : Steps image s 91 106 t := Steps.of_eq (hst.trans hstRet) rfl rfl
  have hregs_s8 : RegsPreserved initTablesClob s s8 := SymState.regsPreserved itPres s _
  have hm_all : MemEqOutside initTablesMem s t :=
    (itOut s _).trans (setPC_memEqOutside initTablesMem s8 _)
  refine ⟨t, hsteps_all, ?_, ?_, ?_,
    hregs_s8.trans (setPC_regsPreserved [] s8 _) (fun _ h => h) (by simp), hm_all⟩
  · change s8.getReg .x1 &&& ~~~1#64 = _; rw [hregs_s8 .x1 (by decide)]
  · apply ccap_of_mem
    have hv := itCcapMem s (itSym.res.pc.eval s + (base - 0x1000#64))
    simpa only [t, MachineState.getMem_setPC] using hv
  · intro l hl
    have hcases : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by omega
    rcases hcases with rfl | rfl | rfl | rfl
    · have hv := itValsL0 s (itSym.res.pc.eval s + (base - 0x1000#64))
      simpa only [t, MachineState.getMem_setPC] using hv
    · have hv := itValsL1 s (itSym.res.pc.eval s + (base - 0x1000#64))
      simpa only [t, MachineState.getMem_setPC] using hv
    · have hv := itValsL2 s (itSym.res.pc.eval s + (base - 0x1000#64))
      simpa only [t, MachineState.getMem_setPC] using hv
    · have hv := itValsL3 s (itSym.res.pc.eval s + (base - 0x1000#64))
      simpa only [t, MachineState.getMem_setPC] using hv


/-! ### `Nat.testBit` helpers (shared with `CodebookHelpers` / `SigMem`) -/

theorem testBit_add_mul_two_pow {a b k i : Nat} (ha : a < 2 ^ k) :
    (a + b * 2 ^ k).testBit i = if i < k then a.testBit i else b.testBit (i - k) := by
  rw [← nat_lor_eq_add_of_shift ha, Nat.testBit_or, Nat.testBit_shiftLeft]
  by_cases hik : i < k
  · rw [if_pos hik, decide_eq_false (by omega), Bool.false_and, Bool.or_false]
  · rw [if_neg hik, decide_eq_true (by omega), Bool.true_and,
      Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by omega))),
      Bool.false_or]

theorem testBit_of_lt_two_pow {x k i : Nat} (hx : x < 2 ^ k) (hi : k ≤ i) : x.testBit i = false :=
  Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) hi))

end ShrincsGolfCandidate.Bgs4.Machine.TablesAndCtrs
