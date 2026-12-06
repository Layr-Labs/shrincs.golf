import ShrincsGolfCandidate.Bgs4.Machine.Base

/-!
# `S = 2,883 B` `init_tables` (`TablesAndCtrs.lean`)

`initTables_spec`: `init_tables` (`34` insns, shared between `signImage` and `verifyImage`, `136` steps, `136` cycles)
copies the `192`-B literal block at `0xffff38 = 2^24 - 200` (`LitsAt`: the image data after the `600`-B gamma
stream, `litWord k`) into `ADDR_CCAP[0..5] = [5, 6, 7, 6, 5, 8]` and the per-layer `HT_PARAMS[l]` (stride `128 B`)
for the layers `(h, n, L, w, V) = (9,512,20,65,521), (9,512,20,65,521), (10,1024,22,43,402), (9,418,22,43,402)`:
`+0 h`, `+8 L`, `+16 w`, `+24 V`, `+32 (474·W1) mod 2^64`, `+40 LIMHI = ⌊474·W1 / 2^64⌋` (`34, 34, 23,
23`), `+48 W0 = w^L0`, `+56 W1 = w^L1`, `+64` PR counter radix (`htMaxCtr`), `+72 OB_l = 14 + htOthBase l`
(`59, 78, 97, 118`), `+80 N_l = htN l` (`512, 512, 1024, 418`), `+104 AB_l = 139 + htAuthBase l`
(`143, 152, 161, 171`).

Code: an `11`-iteration loop copies literal dwords `2f, 2f+1` (fields `f` of rows `0` and `2`) into field `f` of
rows `0, 1` and `2, 3` until the zero sentinel `litWord 22`; `8` `li/sd` pairs patch the `+104` dwords and the
fields where rows `1` / `3` differ (`r1.f9`, `r3.f0`, `r3.f9`, `r3.f10`); the last literal is the `C_CAP` dword.
The `9L5` select-table frame lemmas (`SelTableAt.*`) live in `Base.lean`.
-/

namespace ShrincsGolfCandidate.Bgs4.Machine.TablesAndCtrs

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Machine.Rv
open ShrincsGolfCandidate.Bgs4.Machine.Images
open ShrincsGolfCandidate.Bgs4.Machine.Base

/-! ### `init_tables` (`34` insns + the `192`-B literal block) -/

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
def initTablesClob : List Reg := [.x5, .x6, .x7]

/-- Memory ranges modified by `init_tables`: `ADDR_CCAP[0..8)` and `ADDR_HT_PARAMS[0..512)`. -/
def initTablesMem : List (Nat × Nat) := [(0x1320, 0x1328), (0x2c00, 0x2e00)]

/-! #### The literal block (`192` B at `0xffff38 = 2^24 - 200`, right after the `600`-B gamma stream) -/

/-- Field `f` (the dword at `+8f`, `f = 0..10`) of `HT_PARAMS` row `l`. -/
def htF (l f : Nat) : Nat :=
  match f with
  | 0 => htHeight l
  | 1 => htL l
  | 2 => htW l
  | 3 => htV l
  | 4 => WOTS_HIT_K * htW1 l
  | 5 => WOTS_HIT_K * htW1 l / 2 ^ 64
  | 6 => htW0 l
  | 7 => htW1 l
  | 8 => htMaxCtr l
  | 9 => 14 + htOthBase l
  | _ => htN l

/-- Literal dword `k` (at `0xffff38 + 8k`): for `k < 22` field `k / 2` of row `0` (even `k`) or of row `2`
    (odd `k`); `k = 22` the zero sentinel; `k = 23` the `C_CAP` dword `05 06 07 06 05 08 00 00`. -/
def litWord (k : Nat) : Word :=
  if k < 22 then BitVec.ofNat 64 (htF (2 * (k % 2)) (k / 2))
  else if k = 22 then 0#64 else 0x0000080506070605#64

/-- The literal block is in memory at `0xffff38`. -/
def LitsAt (s : MachineState) : Prop :=
  ∀ k < 24, s.getMem (BitVec.ofNat 64 (0xffff38 + 8 * k)) = litWord k

/-- The `192` literal bytes `initLitsData` are the dwords `litWord k`. -/
theorem lits_chunks : ∀ k < 24, bytesToWordLE ((initLitsData.drop (8 * k)).take 8) = litWord k := by
  decide +kernel

theorem LitsAt.of_frame {s t : MachineState} (h : LitsAt s)
    (hm : ∀ a : Word, (a.toNat < 0x2c00 ∨ 0x2e00 ≤ a.toNat) → t.getMem a = s.getMem a) : LitsAt t := by
  intro k hk
  rw [hm _ (Or.inr (by rw [BitVec.toNat_ofNat]; omega))]
  exact h k hk

/-- Dword `k` of a loaded byte stream is its `k`-th 8-byte chunk (the last one zero-padded). -/
theorem getMem_writeBytesAsWords_chunk :
    ∀ (k : Nat) (bs : List (BitVec 8)) (base : Word) (s : MachineState),
      8 * k < bs.length → base.toNat + bs.length + 8 < 2 ^ 64 →
      (s.writeBytesAsWords base bs).getMem (base + BitVec.ofNat 64 (8 * k)) =
        bytesToWordLE ((bs.drop (8 * k)).take 8) := by
  intro k
  induction k with
  | zero =>
    intro bs base s hk hbound
    cases bs with
    | nil => simp at hk
    | cons b bs' =>
      rw [MachineState.writeBytesAsWords]
      rw [show BitVec.ofNat 64 (8 * 0) = 0#64 from rfl, BitVec.add_zero]
      rw [getMem_writeBytesAsWords_ne]
      · rw [MachineState.getMem_setMem_eq]; rfl
      · intro k hk
        simp only [List.length_drop, List.length_cons] at hk hbound
        intro heq
        have h1 := congrArg BitVec.toNat heq
        have hklt : 8 + 8 * k < bs'.length + 1 + 8 := by omega
        have hsum : base.toNat + 8 + 8 * k < 2 ^ 64 := by omega
        rw [BitVec.add_assoc, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat,
          show (8 : Word).toNat = 8 from rfl] at h1
        have h8k : 8 * k < 2 ^ 64 := by omega
        rw [Nat.mod_eq_of_lt h8k, Nat.mod_eq_of_lt (by omega : 8 + 8 * k < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega)] at h1
        omega
  | succ k ih =>
    intro bs base s hk hbound
    cases bs with
    | nil => simp at hk
    | cons b bs' =>
      rw [MachineState.writeBytesAsWords]
      simp only [List.length_cons] at hk hbound
      have hbase8 : (base + 8).toNat = base.toNat + 8 := by
        rw [BitVec.toNat_add, show (8 : Word).toNat = 8 from rfl]; omega
      have haddr : base + BitVec.ofNat 64 (8 * (k + 1)) = (base + 8) + BitVec.ofNat 64 (8 * k) := by
        rw [BitVec.add_assoc]; congr 1
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, show (8 : Word).toNat = 8 from rfl,
          Nat.mod_eq_of_lt (by omega : 8 * (k + 1) < 2 ^ 64), Nat.mod_eq_of_lt (by omega : 8 * k < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : 8 + 8 * k < 2 ^ 64)]
        omega
      have hdd : ((b :: bs').drop 8).drop (8 * k) = (b :: bs').drop (8 * (k + 1)) := by
        rw [List.drop_drop]; congr 1; omega
      rw [haddr, ih ((b :: bs').drop 8) (base + 8) _
        (by simp only [List.length_drop, List.length_cons]; omega)
        (by rw [hbase8]; simp only [List.length_drop, List.length_cons]; omega), hdd]

private theorem imageData_lit_chunks :
    ∀ k < 24, bytesToWordLE ((imageData.drop (8 * (79 + k))).take 8) = litWord k := by
  decide +kernel

/-- Loading `imageData` at `SEL_BASE` puts the literal block at `0xffff38`. -/
theorem LitsAt.of_writeBytesAsWords (s : MachineState) : LitsAt (s.writeBytesAsWords SEL_BASE imageData) := by
  intro k hk
  have he : BitVec.ofNat 64 (0xffff38 + 8 * k) = SEL_BASE + BitVec.ofNat 64 (8 * (79 + k)) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, show SEL_BASE.toNat = 0xfffcc0 from rfl]
    omega
  rw [he, getMem_writeBytesAsWords_chunk (79 + k) imageData SEL_BASE s
    (by rw [imageData_length]; omega) (by rw [imageData_length]; decide)]
  exact imageData_lit_chunks k hk

theorem LitsAt.setReg {s : MachineState} (h : LitsAt s) (r : Reg) (v : Word) : LitsAt (s.setReg r v) := by
  intro k hk; rw [MachineState.getMem_setReg]; exact h k hk

theorem LitsAt.setPC {s : MachineState} (h : LitsAt s) (p : Word) : LitsAt (s.setPC p) := by
  intro k hk; rw [MachineState.getMem_setPC]; exact h k hk

/-- Loading an input buffer that ends at or below `0xfffcc0` keeps the literal block. -/
theorem LitsAt.writeBytesAsWords_below {s : MachineState} (h : LitsAt s)
    (base : Word) (bs : List (BitVec 8)) (hb : base.toNat + bs.length ≤ 0xfffcc0) :
    LitsAt (s.writeBytesAsWords base bs) := by
  intro k hk
  rw [getMem_writeBytesAsWords_ne s base bs _ fun j hj heq => ?_]
  · exact h k hk
  have h1 := congrArg BitVec.toNat heq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 8 * j < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : 0xffff38 + 8 * k < 2 ^ 64)] at h1
  omega

private theorem litWord_ne_zero : ∀ i < 11, litWord (2 * i) ≠ 0#64 := by decide +kernel

/-- After the copy loop, cell `(r, f)` holds `litWord (2f + r/2)`: the row-`r` field unless the tail patches it
    (`r = 1, f = 9` and `r = 3, f ∈ {0, 9, 10}`). -/
private def litCellOk (r f : Nat) : Bool :=
  (r == 1 && f == 9) || (r == 3 && (f == 0 || f == 9 || f == 10)) ||
    litWord (2 * f + r / 2) == BitVec.ofNat 64 (htF r f)

private theorem litCellOk_all : ∀ r < 4, ∀ f < 11, litCellOk r f = true := by decide +kernel

private theorem litWord_cell : ∀ r < 4, ∀ f < 11, ¬ (r = 1 ∧ f = 9) → ¬ (r = 3 ∧ (f = 0 ∨ f = 9 ∨ f = 10)) →
    litWord (2 * f + r / 2) = BitVec.ofNat 64 (htF r f) := by
  intro r hr f hf h1 h2
  have h := litCellOk_all r hr f hf
  simp only [litCellOk, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with (h | h) | h
  · exact absurd h h1
  · exfalso; omega
  · exact h

/-- Cells `f < i` of the four rows hold their loop values. -/
private def RowsDone (i : Nat) (s : MachineState) : Prop :=
  ∀ f < i, ∀ r < 4, s.getMem (BitVec.ofNat 64 (0x2c00 + 128 * r + 8 * f)) = litWord (2 * f + r / 2)

private theorem av8 (n c : Nat) (h1 : n + c + 8 ≤ 2 ^ 24) (h2 : (n + c) % 8 = 0) :
    accessValid (BitVec.ofNat 64 n + BitVec.ofNat 64 c) 8 = true := by
  rw [bv_ofNat_add]
  apply accessValid_of_nat
  · rw [BitVec.toNat_ofNat]; unfold MEMORY_BYTES; omega
  · rw [BitVec.toNat_ofNat]; omega

private theorem rp_tr {c₁ c₂ : List Reg} {s t u : MachineState}
    (h₁ : RegsPreserved c₁ s t) (h₂ : RegsPreserved c₂ t u)
    (hc₁ : ∀ r ∈ c₁, r ∈ initTablesClob := by decide) (hc₂ : ∀ r ∈ c₂, r ∈ initTablesClob := by decide) :
    RegsPreserved initTablesClob s u := h₁.trans h₂ hc₁ hc₂

/-! #### Basic blocks

    `0..3` prologue (`t0 = 0xffff38`, `t1 = 0x2c00`); `4..5` `ld t2, 0(t0); beqz t2, +36`; `6..7` two `sd`;
    `8..13` `ld t2, 8(t0)`, two `sd`, `t0 += 16`, `t1 += 8`, `j 4`; `14..29` the `8` patches; `30..32` the
    `C_CAP` dword; `33` `ret`. -/

set_option maxRecDepth 100000 in
private def itBlkPro : List (BitVec 32) := (initTablesCode.drop 0).take 4
set_option maxRecDepth 100000 in
private def itBlkA : List (BitVec 32) := (initTablesCode.drop 4).take 2
set_option maxRecDepth 100000 in
private def itBlkB1 : List (BitVec 32) := (initTablesCode.drop 6).take 2
set_option maxRecDepth 100000 in
private def itBlkB2 : List (BitVec 32) := (initTablesCode.drop 8).take 6
set_option maxRecDepth 100000 in
private def itBlkT1 : List (BitVec 32) := (initTablesCode.drop 14).take 16
set_option maxRecDepth 100000 in
private def itBlkT2 : List (BitVec 32) := (initTablesCode.drop 30).take 3

set_option maxRecDepth 100000 in
shrincs_block itSymPro := symRun {} itBlkPro 0x1000#64 6
set_option maxRecDepth 100000 in
shrincs_block itSymA := symRun {} itBlkA 0x1000#64 4
set_option maxRecDepth 100000 in
shrincs_block itSymB1 := symRun {} itBlkB1 0x1000#64 4
set_option maxRecDepth 100000 in
shrincs_block itSymB2 := symRun {} itBlkB2 0x1000#64 8
set_option maxRecDepth 100000 in
shrincs_block itSymT1 := symRun {} itBlkT1 0x1000#64 18
set_option maxRecDepth 100000 in
shrincs_block itSymT2 := symRun {} itBlkT2 0x1000#64 5

set_option maxRecDepth 100000 in
private theorem itIndepPro : allPcIndep itBlkPro = true := rfl
set_option maxRecDepth 100000 in
private theorem itIndepA : allPcIndep itBlkA = true := rfl
set_option maxRecDepth 100000 in
private theorem itIndepB1 : allPcIndep itBlkB1 = true := rfl
set_option maxRecDepth 100000 in
private theorem itIndepB2 : allPcIndep itBlkB2 = true := rfl
set_option maxRecDepth 100000 in
private theorem itIndepT1 : allPcIndep itBlkT1 = true := rfl
set_option maxRecDepth 100000 in
private theorem itIndepT2 : allPcIndep itBlkT2 = true := rfl

private theorem itPresPro : regFilePreserved [.x5, .x6] itSymPro.res.st.regs = true := rfl
private theorem itPresA : regFilePreserved [.x7] itSymA.res.st.regs = true := rfl
private theorem itPresB1 : regFilePreserved [] itSymB1.res.st.regs = true := rfl
private theorem itPresB2 : regFilePreserved [.x5, .x6, .x7] itSymB2.res.st.regs = true := rfl
private theorem itPresT1 : regFilePreserved [.x7] itSymT1.res.st.regs = true := rfl
private theorem itPresT2 : regFilePreserved [.x6, .x7] itSymT2.res.st.regs = true := rfl
private theorem itMemPro : itSymPro.res.st.mem = [] := rfl
private theorem itMemA : itSymA.res.st.mem = [] := rfl

/-! #### The copy loop -/

/-- `ld t2, 0(t0); beqz t2, it_end` with `t0 = 0xffff38 + 16i`. -/
private theorem it_A {image : Image} {base : Word} (hcode : CodeAt image base initTablesCode)
    (i : Nat) (hi : i < 12) (u : MachineState) (hpc : u.pc = base + 16#64)
    (h5 : u.getReg .x5 = BitVec.ofNat 64 (0xffff38 + 16 * i)) (hl : LitsAt u) :
    ∃ w : MachineState, Steps image u 2 2 w ∧
      w.pc = (if litWord (2 * i) = 0#64 then base + 56#64 else base + 24#64) ∧
      w.getReg .x7 = litWord (2 * i) ∧ RegsPreserved [.x7] u w ∧ (∀ a, w.getMem a = u.getMem a) := by
  have hv : u.getMem (BitVec.ofNat 64 (0xffff38 + 16 * i)) = litWord (2 * i) := by
    rw [show 0xffff38 + 16 * i = 0xffff38 + 8 * (2 * i) by omega]; exact hl (2 * i) (by omega)
  have hsub : CodeAt image (base + 16#64) itBlkA := CodeAt.sub hcode 4 2 (by decide)
  have hobl : itSymA.res.obligs u := by
    simp only [Result.obligs, itSymA.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h5]
    exact av8 _ _ (by omega) (by omega)
  refine ⟨_, Steps.of_eq (symRun_reloc itSymA itIndepA hsub u hpc hobl) rfl rfl, ?_, ?_,
    SymState.regsPreserved itPresA u _, SymState.memEq_of_nil itMemA u _⟩
  · simp only [SymState.toState_pc, itSymA.res, E.eval, CmpOp.eval, h5, hv]
    by_cases hz : litWord (2 * i) = 0#64 <;> simp [hz] <;> bv_omega
  · simp only [SymState.toState_getReg, itSymA.res, RegFile.get, E.eval, h5, hv]

/-- `sd t2, 0(t1); sd t2, 128(t1)` with `t1 = 0x2c00 + 8i`. -/
private theorem it_B1 {image : Image} {base : Word} (hcode : CodeAt image base initTablesCode)
    (i : Nat) (hi : i < 11) (u : MachineState) (hpc : u.pc = base + 24#64)
    (h6 : u.getReg .x6 = BitVec.ofNat 64 (0x2c00 + 8 * i)) :
    ∃ w : MachineState, Steps image u 2 2 w ∧ w.pc = base + 32#64 ∧ RegsPreserved [] u w ∧
      (∀ a : Word, w.getMem a =
        if a.toNat = 0x2c00 + 8 * i ∨ a.toNat = 0x2c80 + 8 * i then u.getReg .x7 else u.getMem a) := by
  have hsub : CodeAt image (base + 24#64) itBlkB1 := CodeAt.sub hcode 6 2 (by decide)
  have hobl : itSymB1.res.obligs u := by
    simp only [Result.obligs, itSymB1.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h6]
    repeat' apply And.intro
    all_goals exact av8 _ _ (by omega) (by omega)
  refine ⟨_, Steps.of_eq (symRun_reloc itSymB1 itIndepB1 hsub u hpc hobl) rfl rfl, ?_,
    SymState.regsPreserved itPresB1 u _, ?_⟩
  · simp only [SymState.toState_pc, itSymB1.res, E.eval]; bv_omega
  · intro a
    simp only [SymState.toState_getMem, itSymB1.res, memEval, Addr.eval, E.eval, h6]
    split_ifs <;> first | rfl | (exfalso; bv_omega)

/-- `ld t2, 8(t0); sd t2, 256(t1); sd t2, 384(t1); addi t0, t0, 16; addi t1, t1, 8; j it_loop`. -/
private theorem it_B2 {image : Image} {base : Word} (hcode : CodeAt image base initTablesCode)
    (i : Nat) (hi : i < 11) (u : MachineState) (hpc : u.pc = base + 32#64)
    (h5 : u.getReg .x5 = BitVec.ofNat 64 (0xffff38 + 16 * i))
    (h6 : u.getReg .x6 = BitVec.ofNat 64 (0x2c00 + 8 * i)) :
    ∃ w : MachineState, Steps image u 6 6 w ∧ w.pc = base + 16#64 ∧ RegsPreserved [.x5, .x6, .x7] u w ∧
      w.getReg .x5 = BitVec.ofNat 64 (0xffff38 + 16 * (i + 1)) ∧
      w.getReg .x6 = BitVec.ofNat 64 (0x2c00 + 8 * (i + 1)) ∧
      (∀ a : Word, w.getMem a =
        if a.toNat = 0x2d00 + 8 * i ∨ a.toNat = 0x2d80 + 8 * i then
          u.getMem (BitVec.ofNat 64 (0xffff38 + 16 * i) + 8#64) else u.getMem a) := by
  have hsub : CodeAt image (base + 32#64) itBlkB2 := CodeAt.sub hcode 8 6 (by decide)
  have hobl : itSymB2.res.obligs u := by
    simp only [Result.obligs, itSymB2.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h5, h6]
    repeat' apply And.intro
    all_goals exact av8 _ _ (by omega) (by omega)
  refine ⟨_, Steps.of_eq (symRun_reloc itSymB2 itIndepB2 hsub u hpc hobl) rfl rfl, ?_,
    SymState.regsPreserved itPresB2 u _, ?_, ?_, ?_⟩
  · simp only [SymState.toState_pc, itSymB2.res, E.eval]; bv_omega
  · simp only [SymState.toState_getReg, itSymB2.res, RegFile.get, E.eval, BinOp.eval, h5, bv_ofNat_add]
    congr 1
  · simp only [SymState.toState_getReg, itSymB2.res, RegFile.get, E.eval, BinOp.eval, h6, bv_ofNat_add]
    congr 1
  · intro a
    simp only [SymState.toState_getMem, itSymB2.res, memEval, Addr.eval, E.eval, BinOp.eval, h5, h6]
    split_ifs <;> first | rfl | (exfalso; bv_omega)

/-- One loop iteration (`10` steps): copies literal dwords `2i` and `2i+1` into field `i` of rows `0, 1` and
    `2, 3`. -/
private theorem it_iter {image : Image} {base : Word} (hcode : CodeAt image base initTablesCode)
    (i : Nat) (hi : i < 11) (u : MachineState) (hpc : u.pc = base + 16#64)
    (h5 : u.getReg .x5 = BitVec.ofNat 64 (0xffff38 + 16 * i))
    (h6 : u.getReg .x6 = BitVec.ofNat 64 (0x2c00 + 8 * i)) (hl : LitsAt u) :
    ∃ w : MachineState, Steps image u 10 10 w ∧ w.pc = base + 16#64 ∧
      w.getReg .x5 = BitVec.ofNat 64 (0xffff38 + 16 * (i + 1)) ∧
      w.getReg .x6 = BitVec.ofNat 64 (0x2c00 + 8 * (i + 1)) ∧
      RegsPreserved initTablesClob u w ∧
      (∀ r < 4, w.getMem (BitVec.ofNat 64 (0x2c00 + 128 * r + 8 * i)) = litWord (2 * i + r / 2)) ∧
      (∀ a : Word, (∀ r < 4, a.toNat ≠ 0x2c00 + 128 * r + 8 * i) → w.getMem a = u.getMem a) := by
  obtain ⟨u1, hst1, hpc1, h17, hr1, hm1⟩ := it_A hcode i (by omega) u hpc h5 hl
  rw [if_neg (litWord_ne_zero i hi)] at hpc1
  have h15 : u1.getReg .x5 = BitVec.ofNat 64 (0xffff38 + 16 * i) := by rw [hr1 .x5 (by decide), h5]
  have h16 : u1.getReg .x6 = BitVec.ofNat 64 (0x2c00 + 8 * i) := by rw [hr1 .x6 (by decide), h6]
  obtain ⟨u2, hst2, hpc2, hr2, hm2⟩ := it_B1 hcode i hi u1 hpc1 h16
  have h25 : u2.getReg .x5 = BitVec.ofNat 64 (0xffff38 + 16 * i) := by rw [hr2 .x5 (by simp), h15]
  have h26 : u2.getReg .x6 = BitVec.ofNat 64 (0x2c00 + 8 * i) := by rw [hr2 .x6 (by simp), h16]
  obtain ⟨w, hst3, hpc3, hr3, hw5, hw6, hm3⟩ := it_B2 hcode i hi u2 hpc2 h25 h26
  have hv1 : u2.getMem (BitVec.ofNat 64 (0xffff38 + 16 * i) + 8#64) = litWord (2 * i + 1) := by
    have e : BitVec.ofNat 64 (0xffff38 + 16 * i) + 8#64 = BitVec.ofNat 64 (0xffff38 + 8 * (2 * i + 1)) := by
      rw [bv_ofNat_add]; congr 1; omega
    rw [e, hm2, if_neg (by rw [BitVec.toNat_ofNat]; omega), hm1]
    exact hl (2 * i + 1) (by omega)
  refine ⟨w, Steps.of_eq ((hst1.trans hst2).trans hst3) rfl rfl, hpc3, hw5, hw6, rp_tr (rp_tr hr1 hr2) hr3,
    ?_, ?_⟩
  · intro r hr
    rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3) with rfl | rfl | rfl | rfl
    · show w.getMem _ = litWord (2 * i)
      rw [hm3, if_neg (by rw [BitVec.toNat_ofNat]; omega), hm2, if_pos (by rw [BitVec.toNat_ofNat]; omega), h17]
    · show w.getMem _ = litWord (2 * i)
      rw [hm3, if_neg (by rw [BitVec.toNat_ofNat]; omega), hm2, if_pos (by rw [BitVec.toNat_ofNat]; omega), h17]
    · show w.getMem _ = litWord (2 * i + 1)
      rw [hm3, if_pos (by rw [BitVec.toNat_ofNat]; omega), hv1]
    · show w.getMem _ = litWord (2 * i + 1)
      rw [hm3, if_pos (by rw [BitVec.toNat_ofNat]; omega), hv1]
  · intro a ha
    have h0 := ha 0 (by omega); have h1 := ha 1 (by omega)
    have h2 := ha 2 (by omega); have h3 := ha 3 (by omega)
    rw [hm3, if_neg (by omega), hm2, if_neg (by omega), hm1]

/-- The loop from iteration `i` to the sentinel (`11 - i` iterations). -/
private theorem it_loop {image : Image} {base : Word} (hcode : CodeAt image base initTablesCode) :
    ∀ (n i : Nat), i + n = 11 → ∀ (u : MachineState), u.pc = base + 16#64 →
      u.getReg .x5 = BitVec.ofNat 64 (0xffff38 + 16 * i) →
      u.getReg .x6 = BitVec.ofNat 64 (0x2c00 + 8 * i) → LitsAt u → RowsDone i u →
      ∃ w : MachineState, Steps image u (10 * n) (10 * n) w ∧ w.pc = base + 16#64 ∧
        w.getReg .x5 = BitVec.ofNat 64 (0xffff38 + 16 * 11) ∧
        w.getReg .x6 = BitVec.ofNat 64 (0x2c00 + 8 * 11) ∧
        RegsPreserved initTablesClob u w ∧ RowsDone 11 w ∧
        (∀ a : Word, (a.toNat < 0x2c00 ∨ 0x2e00 ≤ a.toNat) → w.getMem a = u.getMem a) := by
  intro n
  induction n with
  | zero =>
    intro i hi u hpc h5 h6 _ hd
    have e : i = 11 := by omega
    subst e
    exact ⟨u, Steps.of_eq (Steps.refl _) (by omega) (by omega), hpc, h5, h6, RegsPreserved.refl _ _, hd,
      fun _ _ => rfl⟩
  | succ n ih =>
    intro i hi u hpc h5 h6 hl hd
    obtain ⟨w, hst, hpcw, hw5, hw6, hrw, hcells, hfw⟩ := it_iter hcode i (by omega) u hpc h5 h6 hl
    have hfw' : ∀ a : Word, (a.toNat < 0x2c00 ∨ 0x2e00 ≤ a.toNat) → w.getMem a = u.getMem a :=
      fun a ha => hfw a (fun r hr => by omega)
    have hdw : RowsDone (i + 1) w := by
      intro f hf r hr
      by_cases hfi : f = i
      · subst hfi; exact hcells r hr
      · rw [hfw _ (fun r' hr' => by rw [BitVec.toNat_ofNat]; omega)]
        exact hd f (by omega) r hr
    obtain ⟨v, hst2, hpcv, hv5, hv6, hrv, hdv, hfv⟩ :=
      ih (i + 1) (by omega) w hpcw hw5 hw6 (hl.of_frame hfw') hdw
    exact ⟨v, Steps.of_eq (hst.trans hst2) (by omega) (by omega), hpcv, hv5, hv6, rp_tr hrw hrv, hdv,
      fun a ha => (hfv a ha).trans (hfw' a ha)⟩

/-! #### The tail: patches and `C_CAP` -/

set_option maxHeartbeats 800000 in
/-- The `8` `li t2, v; sd t2, off(t1)` patches with `t1 = 0x2c58`. -/
private theorem it_T1 {image : Image} {base : Word} (hcode : CodeAt image base initTablesCode)
    (u : MachineState) (hpc : u.pc = base + 56#64) (h6 : u.getReg .x6 = 0x2c58#64) :
    ∃ w : MachineState, Steps image u 16 16 w ∧ w.pc = base + 120#64 ∧ RegsPreserved [.x7] u w ∧
      (∀ a : Word, a.toNat ≠ 0x2c68 → a.toNat ≠ 0x2ce8 → a.toNat ≠ 0x2cc8 → a.toNat ≠ 0x2d68 →
        a.toNat ≠ 0x2de8 → a.toNat ≠ 0x2d80 → a.toNat ≠ 0x2dc8 → a.toNat ≠ 0x2dd0 → w.getMem a = u.getMem a) ∧
      w.getMem 0x2c68#64 = 143#64 ∧ w.getMem 0x2ce8#64 = 152#64 ∧ w.getMem 0x2cc8#64 = 78#64 ∧
      w.getMem 0x2d68#64 = 161#64 ∧ w.getMem 0x2de8#64 = 171#64 ∧ w.getMem 0x2d80#64 = 9#64 ∧
      w.getMem 0x2dc8#64 = 118#64 ∧ w.getMem 0x2dd0#64 = 418#64 := by
  have hsub : CodeAt image (base + 56#64) itBlkT1 := CodeAt.sub hcode 14 16 (by decide)
  have hobl : itSymT1.res.obligs u := by
    simp only [Result.obligs, itSymT1.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h6]
    decide
  refine ⟨_, Steps.of_eq (symRun_reloc itSymT1 itIndepT1 hsub u hpc hobl) rfl rfl, ?_,
    SymState.regsPreserved itPresT1 u _, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [SymState.toState_pc, itSymT1.res, E.eval]; bv_omega
  · intro a h1 h2 h3 h4 h5 h6' h7 h8
    simp only [SymState.toState_getMem, itSymT1.res, memEval, Addr.eval, E.eval, h6]
    split_ifs <;> first | rfl | (exfalso; bv_omega)
  all_goals
    simp only [SymState.toState_getMem, itSymT1.res, memEval, Addr.eval, E.eval, h6]
    repeat (first | rw [if_pos (by decide)] | rw [if_neg (by decide)])

/-- `ld t2, 8(t0); lui t1, 1; sd t2, 800(t1)` with `t0 = 0xffffe8`: `C_CAP[0..8) = litWord 23`. -/
private theorem it_T2 {image : Image} {base : Word} (hcode : CodeAt image base initTablesCode)
    (u : MachineState) (hpc : u.pc = base + 120#64) (h5 : u.getReg .x5 = 0xffffe8#64) :
    ∃ w : MachineState, Steps image u 3 3 w ∧ w.pc = base + BitVec.ofNat 64 (4 * 33) ∧
      RegsPreserved [.x6, .x7] u w ∧ w.getMem 0x1320#64 = u.getMem 0xfffff0#64 ∧
      (∀ a : Word, a ≠ 0x1320#64 → w.getMem a = u.getMem a) := by
  have hsub : CodeAt image (base + 120#64) itBlkT2 := CodeAt.sub hcode 30 3 (by decide)
  have hobl : itSymT2.res.obligs u := by
    simp only [Result.obligs, itSymT2.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h5]
    decide
  refine ⟨_, Steps.of_eq (symRun_reloc itSymT2 itIndepT2 hsub u hpc hobl) rfl rfl, ?_,
    SymState.regsPreserved itPresT2 u _, ?_, ?_⟩
  · simp only [SymState.toState_pc, itSymT2.res, E.eval]; bv_omega
  · simp only [SymState.toState_getMem, itSymT2.res, memEval, Addr.eval, E.eval, BinOp.eval, h5] <;>
      (try split_ifs) <;> first | rfl | (exfalso; bv_omega) | (congr 1; bv_omega)
  · intro a ha
    simp only [SymState.toState_getMem, itSymT2.res, memEval, Addr.eval, E.eval, BinOp.eval, h5]
    split_ifs <;> first | rfl | (exfalso; bv_omega)

/-- `HT_PARAMS` row `l` from its `11` fields and its `+104` dword. -/
private theorem row_of (t : MachineState) (l : Nat)
    (hF : ∀ f < 11, t.getMem (BitVec.ofNat 64 (0x2c00 + 128 * l + 8 * f)) = BitVec.ofNat 64 (htF l f))
    (hA : t.getMem (BitVec.ofNat 64 (0x2c00 + 128 * l + 8 * 13)) = BitVec.ofNat 64 (139 + htAuthBase l)) :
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
  have e : ∀ c f, c = 8 * f → ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) + BitVec.ofNat 64 c =
      BitVec.ofNat 64 (0x2c00 + 128 * l + 8 * f) := by
    intro c f hc; subst hc
    rw [show ADDR_HT_PARAMS = BitVec.ofNat 64 0x2c00 from rfl, bv_ofNat_add, bv_ofNat_add]
  have e0 : ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) = BitVec.ofNat 64 (0x2c00 + 128 * l + 8 * 0) := by
    rw [show ADDR_HT_PARAMS = BitVec.ofNat 64 0x2c00 from rfl, bv_ofNat_add]
    simp only [Nat.mul_zero, Nat.add_zero]
  intro b
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (congrArg t.getMem e0).trans (hF 0 (by omega))
  · exact (congrArg t.getMem (e 8 1 rfl)).trans (hF 1 (by omega))
  · exact (congrArg t.getMem (e 16 2 rfl)).trans (hF 2 (by omega))
  · exact (congrArg t.getMem (e 24 3 rfl)).trans (hF 3 (by omega))
  · exact (congrArg t.getMem (e 32 4 rfl)).trans (hF 4 (by omega))
  · exact (congrArg t.getMem (e 40 5 rfl)).trans (hF 5 (by omega))
  · exact (congrArg t.getMem (e 48 6 rfl)).trans (hF 6 (by omega))
  · exact (congrArg t.getMem (e 56 7 rfl)).trans (hF 7 (by omega))
  · exact (congrArg t.getMem (e 64 8 rfl)).trans (hF 8 (by omega))
  · exact (congrArg t.getMem (e 72 9 rfl)).trans (hF 9 (by omega))
  · exact (congrArg t.getMem (e 80 10 rfl)).trans (hF 10 (by omega))
  · exact (congrArg t.getMem (e 104 13 rfl)).trans hA

set_option maxRecDepth 100000 in
/-- **`init_tables`** (`34` insns, `136` steps = cycles): from the literal block, writes `C_CAP[0..5]` and
    `HT_PARAMS[0..3]`. -/
theorem initTables_spec {image : Image} {base : Word}
    (hcode : CodeAt image base initTablesCode)
    (s : MachineState) (hpc : s.pc = base) (hlits : LitsAt s) :
    ∃ t : MachineState,
      Steps image s 136 136 t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      CCapTableAt t ∧
      HtParamsTableAt t ∧
      RegsPreserved initTablesClob s t ∧
      MemEqOutside initTablesMem s t := by
  -- prologue: `t0 = 0xffff38`, `t1 = 0x2c00`
  have hsubP : CodeAt image base itBlkPro := by simpa [itBlkPro] using CodeAt.sub hcode 0 4 (by decide)
  have hstP := symRun_reloc itSymPro itIndepPro hsubP s hpc trivial
  set s0 := itSymPro.res.st.toState s (itSymPro.res.pc.eval s + (base - 0x1000#64)) with hs0
  have hs0_pc : s0.pc = base + 16#64 := by
    simp only [hs0, SymState.toState_pc, itSymPro.res, E.eval]; bv_omega
  have hs0_5 : s0.getReg .x5 = BitVec.ofNat 64 (0xffff38 + 16 * 0) := by
    simp only [hs0, SymState.toState_getReg, itSymPro.res, RegFile.get, E.eval] <;> rfl
  have hs0_6 : s0.getReg .x6 = BitVec.ofNat 64 (0x2c00 + 8 * 0) := by
    simp only [hs0, SymState.toState_getReg, itSymPro.res, RegFile.get, E.eval] <;> rfl
  have hr0 : RegsPreserved [.x5, .x6] s s0 := SymState.regsPreserved itPresPro s _
  have hm0 : ∀ a, s0.getMem a = s.getMem a := SymState.memEq_of_nil itMemPro s _
  have hl0 : LitsAt s0 := fun k hk => by rw [hm0]; exact hlits k hk
  have hd0 : RowsDone 0 s0 := fun f hf => absurd hf (Nat.not_lt_zero _)
  -- the copy loop (`11` iterations)
  obtain ⟨s1, hst1, hs1_pc, hs1_5, hs1_6, hr1, hd1, hf1⟩ :=
    it_loop hcode 11 0 rfl s0 hs0_pc hs0_5 hs0_6 hl0 hd0
  have hl1 : LitsAt s1 := hl0.of_frame hf1
  -- the sentinel: `beqz` to `it_end`
  obtain ⟨s2, hst2, hs2_pc, _, hr2, hm2⟩ := it_A hcode 11 (by omega) s1 hs1_pc hs1_5 hl1
  rw [if_pos (by decide)] at hs2_pc
  have hs2_6 : s2.getReg .x6 = 0x2c58#64 := by rw [hr2 .x6 (by decide), hs1_6] <;> rfl
  have hs2_5 : s2.getReg .x5 = 0xffffe8#64 := by rw [hr2 .x5 (by decide), hs1_5] <;> rfl
  -- the patches and `C_CAP`
  obtain ⟨s3, hst3, hs3_pc, hr3, hf3, hv3a, hv3b, hv3c, hv3d, hv3e, hv3f, hv3g, hv3h⟩ :=
    it_T1 hcode s2 hs2_pc hs2_6
  have hs3_5 : s3.getReg .x5 = 0xffffe8#64 := by rw [hr3 .x5 (by decide), hs2_5]
  have hl3 : s3.getMem 0xfffff0#64 = litWord 23 := by
    rw [hf3 0xfffff0#64 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), hm2]
    exact hl1 23 (by omega)
  obtain ⟨s4, hst4, hs4_pc, hr4, hv4, hf4⟩ := it_T2 hcode s3 hs3_pc hs3_5
  rw [hl3] at hv4
  have hst5 := Steps.of_ret hcode 33 rfl s4 hs4_pc
  have hregs4 : RegsPreserved initTablesClob s s4 := rp_tr (rp_tr (rp_tr (rp_tr hr0 hr1) hr2) hr3) hr4
  obtain ⟨t, hteq⟩ : ∃ t, t = s4.setPC (s4.getReg .x1 &&& ~~~1#64) := ⟨_, rfl⟩
  have hcell : ∀ a : Word, a.toNat ≠ 0x1320 → t.getMem a = s3.getMem a := by
    intro a ha
    rw [hteq, MachineState.getMem_setPC, hf4 a (fun h => by rw [h] at ha; exact ha rfl)]
  have hloopcell : ∀ l < 4, ∀ f < 11, ¬ (l = 1 ∧ f = 9) → ¬ (l = 3 ∧ (f = 0 ∨ f = 9 ∨ f = 10)) →
      t.getMem (BitVec.ofNat 64 (0x2c00 + 128 * l + 8 * f)) = BitVec.ofNat 64 (htF l f) := by
    intro l hl f hf h1 h2
    have hN : (BitVec.ofNat 64 (0x2c00 + 128 * l + 8 * f)).toNat = 0x2c00 + 128 * l + 8 * f := by
      rw [BitVec.toNat_ofNat]; omega
    rw [hcell _ (by rw [hN]; omega),
      hf3 (BitVec.ofNat 64 (0x2c00 + 128 * l + 8 * f)) (by rw [hN]; omega) (by rw [hN]; omega)
        (by rw [hN]; omega) (by rw [hN]; omega) (by rw [hN]; omega) (by rw [hN]; omega) (by rw [hN]; omega)
        (by rw [hN]; omega),
      hm2, hd1 f hf l hl]
    exact litWord_cell l hl f hf h1 h2
  refine ⟨t, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hteq]
    exact Steps.of_eq (((((hstP.trans hst1).trans hst2).trans hst3).trans hst4).trans hst5) rfl rfl
  · rw [hteq]; change s4.getReg .x1 &&& ~~~1#64 = _; rw [hregs4 .x1 (by decide)]
  · intro j hj
    have hc : t.getMem 0x1320#64 = 0x0000080506070605#64 := by
      rw [hteq, MachineState.getMem_setPC, hv4] <;> decide
    have hal : alignToDword (ADDR_CCAP + BitVec.ofNat 64 j) = 0x1320#64 := by
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5) with rfl | rfl | rfl | rfl | rfl | rfl <;>
        decide
    unfold MachineState.getByte
    rw [hal, hc]
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5) with rfl | rfl | rfl | rfl | rfl | rfl <;>
      decide
  · intro l hl
    have hF : ∀ f < 11, t.getMem (BitVec.ofNat 64 (0x2c00 + 128 * l + 8 * f)) = BitVec.ofNat 64 (htF l f) := by
      intro f hf
      by_cases h1 : l = 1 ∧ f = 9
      · obtain ⟨rfl, rfl⟩ := h1
        exact (hcell _ (by decide)).trans (hv3c.trans (by decide))
      by_cases h2 : l = 3 ∧ (f = 0 ∨ f = 9 ∨ f = 10)
      · obtain ⟨rfl, rfl | rfl | rfl⟩ := h2
        · exact (hcell _ (by decide)).trans (hv3f.trans (by decide))
        · exact (hcell _ (by decide)).trans (hv3g.trans (by decide))
        · exact (hcell _ (by decide)).trans (hv3h.trans (by decide))
      exact hloopcell l hl f hf h1 h2
    have hA : t.getMem (BitVec.ofNat 64 (0x2c00 + 128 * l + 8 * 13)) = BitVec.ofNat 64 (139 + htAuthBase l) := by
      rcases (by omega : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3) with rfl | rfl | rfl | rfl
      · exact (hcell _ (by decide)).trans (hv3a.trans (by decide))
      · exact (hcell _ (by decide)).trans (hv3b.trans (by decide))
      · exact (hcell _ (by decide)).trans (hv3d.trans (by decide))
      · exact (hcell _ (by decide)).trans (hv3e.trans (by decide))
    exact row_of t l hF hA
  · rw [hteq]; exact rp_tr hregs4 (setPC_regsPreserved [] s4 _)
  · intro a ha
    have hA := ha (0x1320, 0x1328) (by simp [initTablesMem])
    have hB := ha (0x2c00, 0x2e00) (by simp [initTablesMem])
    simp only at hA hB
    have hN : a.toNat ≠ 0x1320 := by omega
    rw [hcell a hN, hf3 a (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
      hm2, hf1 a hB, hm0]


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
