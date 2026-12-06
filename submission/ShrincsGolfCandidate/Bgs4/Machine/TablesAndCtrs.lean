import ShrincsGolfCandidate.Bgs4.Machine.Base

/-!
# `S = 2,883 B` `init_tables` (`TablesAndCtrs.lean`)

Port of `TablesAndCtrs.lean` onto the `9L5` (`S = 2,883 B`) images.
`initTables_spec`: `init_tables` (`93` insns, shared between `signImage` and `verifyImage`, `93` steps, `108` cycles: five `mul`s at `4` cycles)
writes `ADDR_CCAP[0..5] = [5, 6, 7, 6, 5, 8]` and the per-layer `HT_PARAMS[l]` (stride `128 B`) for the
layers `(h, n, L, w, V) = (9,512,20,65,521), (9,512,20,65,521), (10,1024,22,43,402), (9,418,22,43,402)`:
`+0 h`, `+8 L`, `+16 w`, `+24 V`, `+32 (474·W1) mod 2^64`, `+40 LIMHI = ⌊474·W1 / 2^64⌋` (`34, 34, 23,
23`), `+48 W0 = w^L0`, `+56 W1 = w^L1`, `+64` PR counter radix (`htMaxCtr`), `+72 OB_l = 14 + htOthBase l`
(`59, 78, 97, 118`), `+80 N_l = htN l` (`512, 512, 1024, 418`), `+104 AB_l = 139 + htAuthBase l`
(`143, 152, 161, 171`). The `9L5` select-table frame lemmas (`SelTableAt.*`) live in `Base.lean`.
-/

namespace ShrincsGolfCandidate.Bgs4.Machine.TablesAndCtrs

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Machine.Rv
open ShrincsGolfCandidate.Bgs4.Machine.Images
open ShrincsGolfCandidate.Bgs4.Machine.Base

/-! ### `init_tables` (`93` insns) -/

/-- `ADDR_CCAP[0..5]` holds `bgsCap j` (`[5, 6, 7, 6, 5, 8]`). -/
def CCapTableAt (s : MachineState) : Prop :=
  ∀ j < 6, s.getByte (ADDR_CCAP + BitVec.ofNat 64 j) = BitVec.ofNat 8 (bgsCap j)

/-- `ADDR_HT_PARAMS[l]` (`stride = 128 B`, `l = 0..3`) holds the `12` layer parameters (`+32` is the low
    word of `474·W1`: `BitVec.ofNat 64` truncates). -/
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
    s.getMem (b + 72#64) = BitVec.ofNat 64 (14 + htOthBase l) ∧
    s.getMem (b + 80#64) = BitVec.ofNat 64 (htN l) ∧
    s.getMem (b + 104#64) = BitVec.ofNat 64 (139 + htAuthBase l)

/-- Registers clobbered by `init_tables`. -/
def initTablesClob : List Reg := [.x5, .x6, .x7, .x28, .x29, .x30, .x31]

/-- Memory ranges modified by `init_tables`: `ADDR_CCAP[0..8)` and `ADDR_HT_PARAMS[0..512)`. -/
def initTablesMem : List (Nat × Nat) := [(0x1320, 0x1328), (0x2c00, 0x2e00)]

-- Block A (`8` insns): `C_CAP` as one dword `0x0000080506070605` stored at `ADDR_CCAP`.
private def itBlkA : List (BitVec 32) := (initTablesCode.drop 0).take 8
-- Block B (`84` insns): `t2 = 0x3000`; every `HT_PARAMS` field is built in a register (`lui/addi`, and
-- `mul` for `65^10`, `43^11` and `474·W1`) and stored with `sd` at `t2 - 1024 + 128 l + k`.
set_option maxRecDepth 100000 in
private def itBlkB : List (BitVec 32) := (initTablesCode.drop 8).take 84

set_option maxRecDepth 100000 in
shrincs_block itSymA := symRun {} itBlkA 0x1000#64 16
set_option maxRecDepth 100000 in
shrincs_block itSymB := symRun {} itBlkB 0x1000#64 100

set_option maxRecDepth 100000 in
private theorem itIndepA : allPcIndep itBlkA = true := rfl
set_option maxRecDepth 100000 in
private theorem itIndepB : allPcIndep itBlkB = true := rfl
set_option maxRecDepth 100000 in
private theorem itPresA : regFilePreserved initTablesClob itSymA.res.st.regs = true := rfl
set_option maxRecDepth 100000 in
private theorem itPresB : regFilePreserved initTablesClob itSymB.res.st.regs = true := rfl

/-- Every memory write in a symbolic block has a constant address inside `[lo, hi)`. -/
private def memWritesIn (lo hi : Nat) (writes : List (Addr × E)) : Bool :=
  writes.all fun (a, _) => match a.base with
    | none => decide (lo ≤ a.off.toNat ∧ a.off.toNat < hi)
    | some _ => false

private theorem memEval_outside_of_memWritesIn {lo hi : Nat} {writes : List (Addr × E)}
    (h : memWritesIn lo hi writes = true) (s : MachineState) (a : Word)
    (hout : a.toNat < lo ∨ hi ≤ a.toNat) :
    memEval s writes a = s.getMem a := by
  induction writes with
  | nil => rfl
  | cons p tl ih =>
    rcases p with ⟨ae, ve⟩
    simp only [memWritesIn, List.all_cons, Bool.and_eq_true] at h
    rcases ae with ⟨base, off⟩
    cases base with
    | none =>
      simp only [decide_eq_true_eq] at h
      have hne : a ≠ off := by intro heq; rw [heq] at hout; omega
      simp [memEval, Addr.eval, hne]
      exact ih h.2
    | some _ => simp at h

set_option maxRecDepth 100000 in
private theorem itOblA (s : MachineState) : itSymA.res.obligs s := by
  simp [Result.obligs, itSymA.res, Oblig.all]
set_option maxRecDepth 100000 in
private theorem itOblB (s : MachineState) : itSymB.res.obligs s := by
  simp [Result.obligs, itSymB.res, Oblig.all]

set_option maxRecDepth 100000 in
private theorem itInA : memWritesIn 0x1320 0x1328 itSymA.res.st.mem = true := rfl
set_option maxRecDepth 100000 in
private theorem itInB : memWritesIn 0x2c00 0x2e00 itSymB.res.st.mem = true := rfl

set_option maxRecDepth 100000 in
private theorem itCcapWord (s : MachineState) (pc : Word) :
    (itSymA.res.st.toState s pc).getMem 0x1320#64 = 0x0000080506070605#64 := by
  simp [SymState.toState_getMem, itSymA.res, memEval, Addr.eval, E.eval, BinOp.eval]

private theorem itOutB (s : MachineState) (pc : Word) (a : Word) (h : a.toNat < 0x2c00 ∨ 0x2e00 ≤ a.toNat) :
    (itSymB.res.st.toState s pc).getMem a = s.getMem a := by
  rw [SymState.toState_getMem]; exact memEval_outside_of_memWritesIn itInB s a h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private theorem itVals (s : MachineState) (pc : Word) : ∀ l < 4,
    let t := itSymB.res.st.toState s pc
    let b := ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l)
    t.getMem b = BitVec.ofNat 64 (htHeight l) ∧
    t.getMem (b + 8#64) = BitVec.ofNat 64 (htL l) ∧
    t.getMem (b + 16#64) = BitVec.ofNat 64 (htW l) ∧
    t.getMem (b + 24#64) = BitVec.ofNat 64 (htV l) ∧
    t.getMem (b + 32#64) = BitVec.ofNat 64 (WOTS_HIT_K * htW1 l) ∧
    t.getMem (b + 40#64) = BitVec.ofNat 64 (WOTS_HIT_K * htW1 l / 2 ^ 64) ∧
    t.getMem (b + 48#64) = BitVec.ofNat 64 (htW0 l) ∧
    t.getMem (b + 56#64) = BitVec.ofNat 64 (htW1 l) ∧
    t.getMem (b + 64#64) = BitVec.ofNat 64 (htMaxCtr l) ∧
    t.getMem (b + 72#64) = BitVec.ofNat 64 (14 + htOthBase l) ∧
    t.getMem (b + 80#64) = BitVec.ofNat 64 (htN l) ∧
    t.getMem (b + 104#64) = BitVec.ofNat 64 (139 + htAuthBase l) := by
  intro l hl
  have hl4 : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by omega
  rcases hl4 with rfl | rfl | rfl | rfl <;>
  · simp only [SymState.toState_getMem, itSymB.res, memEval, Addr.eval, E.eval, BinOp.eval, ADDR_HT_PARAMS]
    simp [htHeight, htL, htW, htV, htW0, htW1, htL0, htL1, htMaxCtr, htRadix, htOthBase, htAuthBase, htN,
      WOTS_HIT_K]

set_option maxRecDepth 100000 in
/-- **`init_tables` specification** (shared between `sign` and `verify`):
    `93` steps, fills `CCapTableAt` and `HtParamsTableAt`, clobbers `t0..t6`, touches only `initTablesMem`. -/
theorem initTables_spec {image : Image} {base : Word}
    (hcode : CodeAt image base initTablesCode)
    (s : MachineState) (hpc : s.pc = base) :
    ∃ t : MachineState,
      Steps image s 93 108 t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      CCapTableAt t ∧
      HtParamsTableAt t ∧
      RegsPreserved initTablesClob s t ∧
      MemEqOutside initTablesMem s t := by
  have hsubA : CodeAt image base itBlkA := by
    simpa [itBlkA] using CodeAt.sub hcode 0 8 (by decide)
  have hsubB : CodeAt image (base + BitVec.ofNat 64 (4 * 8)) itBlkB := by
    simpa [itBlkB] using CodeAt.sub hcode 8 84 (by decide)
  have hret_code : initTablesCode[92]? = some 0x00008067#32 := rfl
  have hstA := symRun_reloc itSymA itIndepA hsubA s hpc (itOblA s)
  set s7 := itSymA.res.st.toState s (itSymA.res.pc.eval s + (base - 0x1000#64)) with hs7d
  have hs7_pc : s7.pc = base + BitVec.ofNat 64 (4 * 8) := by
    simp only [s7, SymState.toState_pc, itSymA.res, E.eval]; exact bv_reloc_pc0 base 0x20#64
  have hr7 : RegsPreserved initTablesClob s s7 := SymState.regsPreserved itPresA s _
  have hstB := symRun_reloc itSymB itIndepB hsubB s7 hs7_pc (itOblB s7)
  set s10 := itSymB.res.st.toState s7 (itSymB.res.pc.eval s7 + (base + BitVec.ofNat 64 (4 * 8) - 0x1000#64))
  have hs10_pc : s10.pc = base + BitVec.ofNat 64 (4 * 92) := by
    simp only [s10, SymState.toState_pc, itSymB.res, E.eval]
    exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 8)) 0x150#64
  have hstRet := Steps.of_ret hcode 92 hret_code s10 hs10_pc
  set t := s10.setPC (s10.getReg .x1 &&& ~~~1#64)
  have hsteps_all : Steps image s 93 108 t :=
    Steps.of_eq ((hstA.trans hstB).trans hstRet) rfl rfl
  have hregs_s10 : RegsPreserved initTablesClob s s10 :=
    hr7.trans (SymState.regsPreserved itPresB s7 _) (fun _ h => h) (fun _ h => h)
  have hm_ccap : ∀ a : Word, (a.toNat < 0x1320 ∨ 0x1328 ≤ a.toNat) → s7.getMem a = s.getMem a := by
    intro a ha
    simp only [s7, SymState.toState_getMem]
    exact memEval_outside_of_memWritesIn itInA s a ha
  have hmem_all : MemEqOutside initTablesMem s t := by
    intro a ha
    have h1 : a.toNat < 0x1320 ∨ 0x1328 ≤ a.toNat := ha (0x1320, 0x1328) (by simp [initTablesMem])
    have h2 : a.toNat < 0x2c00 ∨ 0x2e00 ≤ a.toNat := ha (0x2c00, 0x2e00) (by simp [initTablesMem])
    dsimp only [t]
    rw [MachineState.getMem_setPC, itOutB s7 _ a h2, hm_ccap a h1]
  have hccap_t : CCapTableAt t := by
    have hw := itCcapWord s (itSymA.res.pc.eval s + (base - 0x1000#64))
    intro j hj
    have hcases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
    unfold MachineState.getByte
    dsimp only [t]
    rw [MachineState.getMem_setPC]
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl <;>
      (rw [show alignToDword (ADDR_CCAP + BitVec.ofNat 64 _) = 0x1320#64 by decide,
        itOutB s7 _ _ (by decide)]; rw [← hs7d] at hw; rw [hw]; decide)
  have hht_t : HtParamsTableAt t := by
    intro l hl
    dsimp only [t]; simp only [MachineState.getMem_setPC]
    exact itVals s7 _ l hl
  refine ⟨t, hsteps_all, ?_, hccap_t, hht_t, ?_, hmem_all⟩
  · change s10.getReg .x1 &&& ~~~1#64 = _; rw [hregs_s10 .x1 (by decide)]
  · intro r hr; dsimp only [t]; rw [MachineState.getReg_setPC]; exact hregs_s10 r hr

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
