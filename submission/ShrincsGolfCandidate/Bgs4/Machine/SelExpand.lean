import ShrincsGolfCandidate.Bgs4.Codebook
import ShrincsGolfCandidate.Bgs4.Machine.Base

/-!
# `sel_expand`: rebuild the D180 select table from the PCW keep mask (`SelExpand.lean`)

The sign and verify images carry the `851`-B PCW keep bitmap `pcwMaskData` as data in place of the `4,600`-B
select table. An `18`-instruction bit-serial loop, run once at entry, writes halfword `k` of the table (the
position of the `(k+1)`-th set bit of `pcwMask`, `= d180Sel k`) at `0xffe800 + 2k` and sets `sp = 0xffe800`:

    lui  t1, 0xfff ; addi t1, t1, -2048 ; li t0, 0 ; addi t6, sp, 856
    se_dw:   ld t2, 0(sp) ; addi sp, sp, 8
    se_bit:  andi t5, t2, 1 ; beqz t5, se_skip ; sh t0, 0(t1) ; addi t1, t1, 2
    se_skip: srli t2, t2, 1 ; addi t0, t0, 1 ; bnez t2, se_bit
             addi t0, t0, 63 ; andi t0, t0, -64 ; bne sp, t6, se_dw
             lui sp, 0xfff ; addi sp, sp, -2048

`selExpand_spec` is generic in the image, the code address and the mask address `mb` (the entry `sp`): it only
needs the `107` mask dwords `mdw j` at `mb + 8j`, so more data may follow the mask.

Model: `seList f y r` lists `r + p` for the set bits `p` of `y` (LSB first, `f` = fuel), `sePre j` the table
written after `j` dwords; `sePre_eq` (`decide +kernel`) says `sePre 107` is the select table.
-/

namespace ShrincsGolfCandidate.Bgs4.Machine.SelExpand

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Codebook
open ShrincsGolfCandidate.Bgs4.Machine.Rv
open ShrincsGolfCandidate.Bgs4.Machine.Base

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

/-! ### Code and constants -/

def selExpandCode : List (BitVec 32) := [
  0x00fff337#32, 0x80030313#32, 0x00000293#32, 0x35810f93#32, 0x00013383#32, 0x00810113#32,
  0x0013ff13#32, 0x000f0663#32, 0x00531023#32, 0x00230313#32, 0x0013d393#32, 0x00128293#32,
  0xfe0394e3#32, 0x03f28293#32, 0xfc02f293#32, 0xfdf11ae3#32, 0x00fff137#32, 0x80010113#32]

theorem selExpandCode_len : selExpandCode.length = 18 := rfl

/-- The table base `0xffe800` (`= SEL_BASE`). -/
def TB : Word := 0xffe800#64
def TB_LO : Nat := 0xffe800
theorem TB_toNat : TB.toNat = TB_LO := rfl

/-- Mask dword `j` (little-endian bits `64j .. 64j+63` of `pcwMask`). -/
def mdw (j : Nat) : Nat := (pcwMask >>> (64 * j)) % 2 ^ 64

/-! ### Functional model -/

/-- The entry the bit-0 test of `y` writes (`[r]` if bit `0` is set). -/
def bitL (y r : Nat) : List Nat := if y % 2 = 1 then [r] else []

/-- Values written by the inner loop on `y` at bit position `r` (fuel `f`). -/
def seList : Nat → Nat → Nat → List Nat
  | 0, _, _ => []
  | f + 1, y, r => bitL y r ++ (if y / 2 = 0 then [] else seList f (y / 2) (r + 1))

/-- Inner-loop iterations. -/
def seIt : Nat → Nat → Nat
  | 0, _ => 0
  | f + 1, y => 1 + (if y / 2 = 0 then 0 else seIt f (y / 2))

/-- Inner-loop steps (`5` per clear bit, `7` per set bit). -/
def seIn : Nat → Nat → Nat
  | 0, _ => 0
  | f + 1, y => (5 + 2 * (y % 2)) + (if y / 2 = 0 then 0 else seIn f (y / 2))

/-- The table after `j` mask dwords. -/
def sePre : Nat → List Nat
  | 0 => []
  | j + 1 => sePre j ++ seList 64 (mdw j) (64 * j)

/-- Steps of `n` outer iterations from dword `j`. -/
def seOut (j : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => (5 + seIn 64 (mdw j)) + seOut (j + 1) n

set_option maxRecDepth 100000 in
/-- **The data fact**: the set-bit positions of `pcwMask`, dword by dword, are the D180 select table. -/
theorem sePre_eq : sePre 107 = (List.range 2300).map d180SelN := by decide +kernel

theorem seOut_val : seOut 0 107 = 31955 := by decide +kernel

/-- Total `sel_expand` steps (= cycles). -/
def SE_STEPS : Nat := 31961

theorem sePre_len_mono (j : Nat) : ∀ n, (sePre j).length ≤ (sePre (j + n)).length
  | 0 => le_refl _
  | n + 1 => by
    rw [← Nat.add_assoc]
    simp only [sePre, List.length_append]
    exact le_trans (sePre_len_mono j n) (Nat.le_add_right _ _)

theorem sePre_len_107 : (sePre 107).length = 2300 := by rw [sePre_eq]; simp

theorem sePre_len_le {j : Nat} (hj : j ≤ 107) : (sePre j).length ≤ 2300 := by
  have h := sePre_len_mono j (107 - j)
  rw [show j + (107 - j) = 107 by omega, sePre_len_107] at h
  exact h

theorem seIt_bounds : ∀ f y, 1 ≤ seIt (f + 1) y ∧ seIt (f + 1) y ≤ f + 1
  | 0, y => by simp [seIt]
  | f + 1, y => by
    have ih := seIt_bounds f (y / 2)
    have e : seIt (f + 1 + 1) y = 1 + (if y / 2 = 0 then 0 else seIt (f + 1) (y / 2)) := rfl
    rw [e]
    split_ifs <;> omega

theorem bitL_len_le (y r : Nat) : (bitL y r).length ≤ 1 := by
  unfold bitL; split_ifs <;> simp

theorem bitL_len (y r : Nat) : (bitL y r).length = y % 2 := by
  unfold bitL; split_ifs with h <;> simp <;> omega

/-! ### The table predicate -/

/-- The halfwords at `TB + 2k` hold the list `L`. -/
def TabAt (L : List Nat) (s : MachineState) : Prop :=
  ∀ k < L.length, (s.getHalfword (TB + BitVec.ofNat 64 (2 * k))).toNat = L.getD k 0

theorem TabAt.of_memEq {L : List Nat} {s t : MachineState} (h : TabAt L s)
    (hm : ∀ a, t.getMem a = s.getMem a) : TabAt L t := by
  intro k hk; unfold MachineState.getHalfword; rw [hm]; exact h k hk

theorem TabAt.nil (s : MachineState) : TabAt [] s := fun k hk => by simp at hk

theorem tb_addr_toNat (k : Nat) (hk : k < 2300) : (TB + BitVec.ofNat 64 (2 * k)).toNat = TB_LO + 2 * k := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, TB_toNat, TB_LO]; omega

private theorem getD_app_left {L l : List Nat} {k : Nat} (hk : k < L.length) :
    (L ++ l).getD k 0 = L.getD k 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hk]

private theorem getD_app_single (L : List Nat) (r : Nat) : (L ++ [r]).getD L.length 0 = r := by
  simp [List.getD_eq_getElem?_getD]

theorem TabAt.set {L : List Nat} {s : MachineState} (h : TabAt L s) (r : Nat) (hr : r < 2 ^ 16)
    (hn : L.length < 2300) :
    TabAt (L ++ [r]) (s.setHalfword (TB + BitVec.ofNat 64 (2 * L.length)) ((BitVec.ofNat 64 r).truncate 16)) := by
  intro k hk
  simp only [List.length_append, List.length_singleton] at hk
  by_cases hkn : k = L.length
  · subst hkn
    rw [getHalfword_setHalfword_eq, bv_truncate16_ofNat_toNat hr, getD_app_single]
  · have hk' : k < L.length := by omega
    rw [getHalfword_setHalfword_ne _ _ _ _
      (by rw [tb_addr_toNat _ hn]; unfold TB_LO; omega)
      (by rw [tb_addr_toNat _ (by omega)]; unfold TB_LO; omega)
      (fun heq => by
        have := congrArg BitVec.toNat heq
        rw [tb_addr_toNat _ (by omega), tb_addr_toNat _ hn] at this
        omega)]
    rw [h k hk', getD_app_left hk']

theorem frame_setHalfword {s : MachineState} (n : Nat) (hn : n < 2300) (v : BitVec 16) (a : Word)
    (ha : a.toNat < TB_LO ∨ TB_LO + 4600 ≤ a.toNat) :
    (s.setHalfword (TB + BitVec.ofNat 64 (2 * n)) v).getMem a = s.getMem a := by
  apply getMem_setHalfword_ne
  intro heq
  have := congrArg BitVec.toNat heq
  rw [alignToDword_toNat, tb_addr_toNat n hn] at this
  unfold TB_LO at this ha; omega

/-! ### Bit-vector helpers -/

private theorem bv_and1 {y : Nat} (hy : y < 2 ^ 64) :
    BitVec.ofNat 64 y &&& 1#64 = BitVec.ofNat 64 (y % 2) := by
  apply BitVec.eq_of_toNat_eq
  have h1 : (1#64 : Word).toNat = 1 := rfl
  rw [BitVec.toNat_and, h1, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hy, Nat.and_one_is_mod,
    Nat.mod_eq_of_lt (by omega : y % 2 < 2 ^ 64)]

private theorem bv_shr1 {y : Nat} (hy : y < 2 ^ 64) :
    BitVec.ofNat 64 y >>> 1 = BitVec.ofNat 64 (y / 2) := by
  rw [bv_ofNat_shr hy, pow_one]

private def andChk (x : Nat) : Bool :=
  (BitVec.ofNat 64 x &&& 0xffffffffffffffc0#64) == BitVec.ofNat 64 (x / 64 * 64)

private theorem allBelow_andChk : allBelow andChk 0 13 = true := by decide +kernel

private theorem bv_and_m64 {x : Nat} (hx : x < 2 ^ 13) :
    BitVec.ofNat 64 x &&& 0xffffffffffffffc0#64 = BitVec.ofNat 64 (x / 64 * 64) := by
  have h := allBelow_spec andChk 13 0 allBelow_andChk x hx
  rw [Nat.zero_add] at h
  simpa [andChk] using h

/-- Single step for `ld rd, off(rs1)`. -/
theorem Steps.of_ld' {image : Image} {s : MachineState} {rd rs1 : Reg} {off : BitVec 12}
    (hf : fetch image s = some (.base (.LD rd rs1 off)))
    (hv : accessValid (s.getReg rs1 + signExtend12 off) 8 = true) :
    Steps image s 1 1 ((s.setReg rd (s.getMem (s.getReg rs1 + signExtend12 off))).setPC (s.pc + 4#64)) := by
  have hs : ordinaryStep s (.base (.LD rd rs1 off)) =
      some ((s.setReg rd (s.getMem (s.getReg rs1 + signExtend12 off))).setPC (s.pc + 4#64)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, hv, execInstrBr]
  exact Steps.step hf hs (Steps.refl _)

private theorem decode_ld_x7_x2 : decodeInstruction 0x00013383#32 = some (.base (.LD .x7 .x2 0#12)) := rfl
private theorem decode_sh_x6_x5 : decodeInstruction 0x00531023#32 = some (.base (.SH .x6 .x5 0#12)) := rfl
private theorem hse0 : signExtend12 0#12 = 0#64 := rfl

/-! ### Basic blocks -/

private def seBlkPro  : List (BitVec 32) := (selExpandCode.drop 0).take 4
private def seBlkSp   : List (BitVec 32) := (selExpandCode.drop 5).take 1
private def seBlkA    : List (BitVec 32) := (selExpandCode.drop 6).take 2
private def seBlkSet  : List (BitVec 32) := (selExpandCode.drop 9).take 4
private def seBlkSkip : List (BitVec 32) := (selExpandCode.drop 10).take 3
private def seBlkRnd  : List (BitVec 32) := (selExpandCode.drop 13).take 3
private def seBlkEpi  : List (BitVec 32) := (selExpandCode.drop 16).take 2

shrincs_block seSymPro := symRun {} seBlkPro 0x1000#64 6
shrincs_block seSymSp := symRun {} seBlkSp 0x1000#64 3
shrincs_block seSymA := symRun {} seBlkA 0x1000#64 4
shrincs_block seSymSet := symRun {} seBlkSet 0x1000#64 6
shrincs_block seSymSkip := symRun {} seBlkSkip 0x1000#64 5
shrincs_block seSymRnd := symRun {} seBlkRnd 0x1000#64 5
shrincs_block seSymEpi := symRun {} seBlkEpi 0x1000#64 4

private theorem seIndepPro : allPcIndep seBlkPro = true := rfl
private theorem seIndepSp : allPcIndep seBlkSp = true := rfl
private theorem seIndepA : allPcIndep seBlkA = true := rfl
private theorem seIndepSet : allPcIndep seBlkSet = true := rfl
private theorem seIndepSkip : allPcIndep seBlkSkip = true := rfl
private theorem seIndepRnd : allPcIndep seBlkRnd = true := rfl
private theorem seIndepEpi : allPcIndep seBlkEpi = true := rfl

private theorem sePresPro : regFilePreserved [.x5, .x6, .x31] seSymPro.res.st.regs = true := rfl
private theorem sePresSp : regFilePreserved [.x2] seSymSp.res.st.regs = true := rfl
private theorem sePresA : regFilePreserved [.x30] seSymA.res.st.regs = true := rfl
private theorem sePresSet : regFilePreserved [.x5, .x6, .x7] seSymSet.res.st.regs = true := rfl
private theorem sePresSkip : regFilePreserved [.x5, .x7] seSymSkip.res.st.regs = true := rfl
private theorem sePresRnd : regFilePreserved [.x5] seSymRnd.res.st.regs = true := rfl
private theorem sePresEpi : regFilePreserved [.x2] seSymEpi.res.st.regs = true := rfl

private theorem seMemPro : seSymPro.res.st.mem = [] := rfl
private theorem seMemSp : seSymSp.res.st.mem = [] := rfl
private theorem seMemA : seSymA.res.st.mem = [] := rfl
private theorem seMemSet : seSymSet.res.st.mem = [] := rfl
private theorem seMemSkip : seSymSkip.res.st.mem = [] := rfl
private theorem seMemRnd : seSymRnd.res.st.mem = [] := rfl
private theorem seMemEpi : seSymEpi.res.st.mem = [] := rfl

private theorem regs_trans_same {c : List Reg} {s t u : MachineState}
    (h₁ : RegsPreserved c s t) (h₂ : RegsPreserved c t u) : RegsPreserved c s u :=
  h₁.trans h₂ (fun _ h => h) (fun _ h => h)

/-! ### One inner iteration (`se_bit .. bnez`) -/

private theorem se_iter {image : Image} {base : Word} (hcode : CodeAt image base selExpandCode)
    (y r : Nat) (L : List Nat) (u : MachineState)
    (hy : y < 2 ^ 64) (hr : r < 2 ^ 16) (hL : L.length + y % 2 ≤ 2300)
    (hpc : u.pc = base + 24#64) (h7 : u.getReg .x7 = BitVec.ofNat 64 y)
    (h5 : u.getReg .x5 = BitVec.ofNat 64 r) (h6 : u.getReg .x6 = TB + BitVec.ofNat 64 (2 * L.length))
    (htab : TabAt L u) :
    ∃ w : MachineState, Steps image u (5 + 2 * (y % 2)) (5 + 2 * (y % 2)) w ∧
      w.pc = (if y / 2 = 0 then base + 52#64 else base + 24#64) ∧
      w.getReg .x7 = BitVec.ofNat 64 (y / 2) ∧ w.getReg .x5 = BitVec.ofNat 64 (r + 1) ∧
      w.getReg .x6 = TB + BitVec.ofNat 64 (2 * (L ++ bitL y r).length) ∧
      RegsPreserved [.x5, .x6, .x7, .x30] u w ∧ TabAt (L ++ bitL y r) w ∧
      (∀ a : Word, (a.toNat < TB_LO ∨ TB_LO + 4600 ≤ a.toNat) → w.getMem a = u.getMem a) := by
  -- andi t5, t2, 1 ; beqz t5, se_skip
  have hsubA : CodeAt image (base + 24#64) seBlkA := CodeAt.sub hcode 6 2 (by decide)
  have hstA := symRun_reloc seSymA seIndepA hsubA u hpc trivial
  set u1 := seSymA.res.st.toState u (seSymA.res.pc.eval u + (base + 24#64 - 0x1000#64)) with hu1
  have hrA : RegsPreserved [.x30] u u1 := SymState.regsPreserved sePresA u _
  have hmA : ∀ a, u1.getMem a = u.getMem a := SymState.memEq_of_nil seMemA u _
  have hu1_7 : u1.getReg .x7 = BitVec.ofNat 64 y := by rw [hrA .x7 (by decide), h7]
  have hu1_5 : u1.getReg .x5 = BitVec.ofNat 64 r := by rw [hrA .x5 (by decide), h5]
  have hu1_6 : u1.getReg .x6 = TB + BitVec.ofNat 64 (2 * L.length) := by rw [hrA .x6 (by decide), h6]
  have hpc1 : u1.pc = (if y % 2 = 1 then base + 32#64 else base + 40#64) := by
    simp only [hu1, SymState.toState_pc, seSymA.res, E.eval, CmpOp.eval, BinOp.eval, h7, bv_and1 hy]
    rcases Nat.mod_two_eq_zero_or_one y with hb | hb
    · rw [hb]
      have : (BitVec.ofNat 64 0 == 0#64) = true := by decide
      simp only [this, if_true, if_neg (show ¬ (0 = 1) by decide)]
      bv_omega
    · rw [hb]
      have : (BitVec.ofNat 64 1 == 0#64) = false := by decide
      simp only [this, Bool.false_eq_true, if_false, if_true]
      bv_omega
  have hy2 : y / 2 < 2 ^ 64 := lt_of_le_of_lt (Nat.div_le_self _ _) hy
  rcases Nat.mod_two_eq_zero_or_one y with hb | hb
  · -- bit clear: srli t2 ; addi t0 ; bnez t2
    have hbit : bitL y r = [] := by unfold bitL; rw [if_neg (by omega)]
    have hpc1' : u1.pc = base + 40#64 := by rw [hpc1, if_neg (by omega)]
    have hsubK : CodeAt image (base + 40#64) seBlkSkip := CodeAt.sub hcode 10 3 (by decide)
    have hstK := symRun_reloc seSymSkip seIndepSkip hsubK u1 hpc1' trivial
    set w := seSymSkip.res.st.toState u1 (seSymSkip.res.pc.eval u1 + (base + 40#64 - 0x1000#64)) with hw
    have hrK : RegsPreserved [.x5, .x7] u1 w := SymState.regsPreserved sePresSkip u1 _
    have hmK : ∀ a, w.getMem a = u1.getMem a := SymState.memEq_of_nil seMemSkip u1 _
    have hw7 : w.getReg .x7 = BitVec.ofNat 64 (y / 2) := by
      simp only [hw, SymState.toState_getReg, seSymSkip.res, RegFile.get, E.eval, BinOp.eval, hu1_7]
      rw [show ((1#64 : Word).toNat % 64) = 1 from rfl, bv_shr1 hy]
    refine ⟨w, Steps.of_eq (hstA.trans hstK) (by rw [hb]; rfl) (by rw [hb]; rfl), ?_, hw7, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [hw, SymState.toState_pc, seSymSkip.res, E.eval, CmpOp.eval, BinOp.eval, hu1_7]
      rw [show ((1#64 : Word).toNat % 64) = 1 from rfl, bv_shr1 hy]
      by_cases h0 : y / 2 = 0
      · rw [h0, if_pos rfl]
        have : (BitVec.ofNat 64 0 != 0#64) = false := by decide
        simp only [this, Bool.false_eq_true, if_false]
        bv_omega
      · rw [if_neg h0]
        have hne : (BitVec.ofNat 64 (y / 2) != 0#64) = true := by
          rw [bne_iff_ne]; intro h; apply h0
          have := congrArg BitVec.toNat h; rwa [bv_ofNat_toNat_of_lt hy2] at this
        simp only [hne, if_true]
        bv_omega
    · simp only [hw, SymState.toState_getReg, seSymSkip.res, RegFile.get, E.eval, BinOp.eval, hu1_5]
      bv_omega
    · rw [hrK .x6 (by decide), hu1_6, hbit, List.append_nil]
    · exact regs_trans_same (hrA.mono (by decide)) (hrK.mono (by decide))
    · rw [hbit, List.append_nil]; exact (htab.of_memEq hmA).of_memEq hmK
    · intro a ha; rw [hmK, hmA]
  · -- bit set: sh t0, 0(t1) ; addi t1 ; srli t2 ; addi t0 ; bnez t2
    have hbit : bitL y r = [r] := by unfold bitL; rw [if_pos hb]
    have hpc1' : u1.pc = base + 32#64 := by rw [hpc1, if_pos hb]
    have hn : L.length < 2300 := by omega
    have hsh_code : selExpandCode[8]? = some 0x00531023#32 := rfl
    have hf2 : fetch image u1 = some (.base (.SH .x6 .x5 0#12)) := by
      rw [CodeAt.fetch_at hcode 8 _ hsh_code u1 (by rw [hpc1']), decode_sh_x6_x5]
    have hv2 : accessValid (u1.getReg .x6 + signExtend12 0#12) 2 = true := by
      rw [hu1_6, hse0, BitVec.add_zero]
      apply accessValid_of_nat
      · rw [tb_addr_toNat _ hn]; unfold TB_LO MEMORY_BYTES; omega
      · rw [tb_addr_toNat _ hn]; unfold TB_LO; omega
    have hst2 := Steps.of_sh hf2 hv2
    set u2 := (u1.setHalfword (u1.getReg .x6 + signExtend12 0#12) ((u1.getReg .x5).truncate 16)).setPC
      (u1.pc + 4#64) with hu2
    have hu2_eq : u2 = (u1.setHalfword (TB + BitVec.ofNat 64 (2 * L.length))
        ((BitVec.ofNat 64 r).truncate 16)).setPC (u1.pc + 4#64) := by
      rw [hu2, hu1_6, hu1_5, hse0, BitVec.add_zero]
    have hpc2 : u2.pc = base + 36#64 := by
      rw [hu2_eq]; show u1.pc + 4#64 = _; rw [hpc1']; bv_omega
    have hr2 : RegsPreserved [] u1 u2 :=
      (setHalfword_regsPreserved [] u1 _ _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
    have htab2 : TabAt (L ++ [r]) u2 := by
      rw [hu2_eq]
      exact (TabAt.set (htab.of_memEq hmA) r hr hn).of_memEq (fun a => MachineState.getMem_setPC)
    have hm2 : ∀ a : Word, (a.toNat < TB_LO ∨ TB_LO + 4600 ≤ a.toNat) → u2.getMem a = u1.getMem a := by
      intro a ha
      rw [hu2_eq, MachineState.getMem_setPC, frame_setHalfword L.length hn _ a ha]
    have hu2_7 : u2.getReg .x7 = BitVec.ofNat 64 y := by rw [hr2 .x7 (by simp), hu1_7]
    have hu2_5 : u2.getReg .x5 = BitVec.ofNat 64 r := by rw [hr2 .x5 (by simp), hu1_5]
    have hu2_6 : u2.getReg .x6 = TB + BitVec.ofNat 64 (2 * L.length) := by rw [hr2 .x6 (by simp), hu1_6]
    have hsubS : CodeAt image (base + 36#64) seBlkSet := CodeAt.sub hcode 9 4 (by decide)
    have hstS := symRun_reloc seSymSet seIndepSet hsubS u2 hpc2 trivial
    set w := seSymSet.res.st.toState u2 (seSymSet.res.pc.eval u2 + (base + 36#64 - 0x1000#64)) with hw
    have hrS : RegsPreserved [.x5, .x6, .x7] u2 w := SymState.regsPreserved sePresSet u2 _
    have hmS : ∀ a, w.getMem a = u2.getMem a := SymState.memEq_of_nil seMemSet u2 _
    have hw7 : w.getReg .x7 = BitVec.ofNat 64 (y / 2) := by
      simp only [hw, SymState.toState_getReg, seSymSet.res, RegFile.get, E.eval, BinOp.eval, hu2_7]
      rw [show ((1#64 : Word).toNat % 64) = 1 from rfl, bv_shr1 hy]
    refine ⟨w, Steps.of_eq ((hstA.trans hst2).trans hstS) (by rw [hb]; rfl) (by rw [hb]; rfl), ?_, hw7, ?_, ?_,
      ?_, ?_, ?_⟩
    · simp only [hw, SymState.toState_pc, seSymSet.res, E.eval, CmpOp.eval, BinOp.eval, hu2_7]
      rw [show ((1#64 : Word).toNat % 64) = 1 from rfl, bv_shr1 hy]
      by_cases h0 : y / 2 = 0
      · rw [h0, if_pos rfl]
        have : (BitVec.ofNat 64 0 != 0#64) = false := by decide
        simp only [this, Bool.false_eq_true, if_false]
        bv_omega
      · rw [if_neg h0]
        have hne : (BitVec.ofNat 64 (y / 2) != 0#64) = true := by
          rw [bne_iff_ne]; intro h; apply h0
          have := congrArg BitVec.toNat h; rwa [bv_ofNat_toNat_of_lt hy2] at this
        simp only [hne, if_true]
        bv_omega
    · simp only [hw, SymState.toState_getReg, seSymSet.res, RegFile.get, E.eval, BinOp.eval, hu2_5]
      bv_omega
    · simp only [hw, SymState.toState_getReg, seSymSet.res, RegFile.get, E.eval, BinOp.eval, hu2_6]
      rw [hbit, List.length_append, List.length_singleton]
      bv_omega
    · exact regs_trans_same (regs_trans_same (hrA.mono (by decide)) (hr2.mono (by simp))) (hrS.mono (by decide))
    · rw [hbit]; exact htab2.of_memEq hmS
    · intro a ha; rw [hmS, hm2 a ha, hmA]

/-! ### The inner loop -/

private theorem se_inner {image : Image} {base : Word} (hcode : CodeAt image base selExpandCode) :
    ∀ (f y r : Nat) (L : List Nat) (u : MachineState),
      y < 2 ^ (f + 1) → f + 1 ≤ 64 → r + (f + 1) ≤ 2 ^ 16 →
      L.length + (seList (f + 1) y r).length ≤ 2300 →
      u.pc = base + 24#64 → u.getReg .x7 = BitVec.ofNat 64 y → u.getReg .x5 = BitVec.ofNat 64 r →
      u.getReg .x6 = TB + BitVec.ofNat 64 (2 * L.length) → TabAt L u →
      ∃ w : MachineState, Steps image u (seIn (f + 1) y) (seIn (f + 1) y) w ∧ w.pc = base + 52#64 ∧
        w.getReg .x5 = BitVec.ofNat 64 (r + seIt (f + 1) y) ∧
        w.getReg .x6 = TB + BitVec.ofNat 64 (2 * (L ++ seList (f + 1) y r).length) ∧
        RegsPreserved [.x5, .x6, .x7, .x30] u w ∧ TabAt (L ++ seList (f + 1) y r) w ∧
        (∀ a : Word, (a.toNat < TB_LO ∨ TB_LO + 4600 ≤ a.toNat) → w.getMem a = u.getMem a) := by
  intro f
  induction f with
  | zero =>
    intro y r L u hy hf hr hL hpc h7 h5 h6 htab
    have hy2 : y / 2 = 0 := by omega
    have hlist : seList (0 + 1) y r = bitL y r := by simp [seList, hy2]
    rw [hlist] at hL ⊢
    obtain ⟨w, hst, hpcw, _, hw5, hw6, hrw, htw, hmw⟩ :=
      se_iter hcode y r L u (by omega) (by omega) (by rw [← bitL_len y r]; omega) hpc h7 h5 h6 htab
    refine ⟨w, Steps.of_eq hst (by simp [seIn, hy2]) (by simp [seIn, hy2]), by rw [hpcw, if_pos hy2], ?_, hw6,
      hrw, htw, hmw⟩
    rw [hw5]; simp [seIt, hy2]
  | succ f ih =>
    intro y r L u hy hf hr hL hpc h7 h5 h6 htab
    have hL1 : L.length + y % 2 ≤ 2300 := by
      have : (bitL y r).length ≤ (seList (f + 1 + 1) y r).length := by
        simp only [seList, List.length_append]; omega
      rw [bitL_len] at this; omega
    obtain ⟨w, hst, hpcw, hw7, hw5, hw6, hrw, htw, hmw⟩ :=
      se_iter hcode y r L u (lt_of_lt_of_le hy (Nat.pow_le_pow_right (by decide) hf)) (by omega) hL1 hpc h7 h5 h6
        htab
    by_cases hy2 : y / 2 = 0
    · have hlist : seList (f + 1 + 1) y r = bitL y r := by simp [seList, hy2]
      rw [hlist]
      refine ⟨w, Steps.of_eq hst (by simp [seIn, hy2]) (by simp [seIn, hy2]), by rw [hpcw, if_pos hy2], ?_, hw6,
        hrw, htw, hmw⟩
      rw [hw5]; simp [seIt, hy2]
    · have hlist : seList (f + 1 + 1) y r = bitL y r ++ seList (f + 1) (y / 2) (r + 1) := by simp [seList, hy2]
      rw [if_neg hy2] at hpcw
      have hy' : y / 2 < 2 ^ (f + 1) := by
        rw [Nat.div_lt_iff_lt_mul (by decide)]; rw [pow_succ] at hy; exact hy
      have hL' : (L ++ bitL y r).length + (seList (f + 1) (y / 2) (r + 1)).length ≤ 2300 := by
        rw [hlist, List.length_append] at hL; rw [List.length_append]; omega
      obtain ⟨w2, hst2, hpc2, hw25, hw26, hrw2, htw2, hmw2⟩ :=
        ih (y / 2) (r + 1) (L ++ bitL y r) w hy' (by omega) (by omega) hL' hpcw hw7 hw5 hw6 htw
      rw [hlist, ← List.append_assoc]
      refine ⟨w2, Steps.of_eq (hst.trans hst2) (by simp [seIn, hy2]) (by simp [seIn, hy2]), hpc2, ?_, hw26,
        regs_trans_same hrw hrw2, htw2, fun a ha => (hmw2 a ha).trans (hmw a ha)⟩
      have e : seIt (f + 1 + 1) y = 1 + (if y / 2 = 0 then 0 else seIt (f + 1) (y / 2)) := rfl
      rw [hw25, e, if_neg hy2]; congr 1; omega

/-! ### One outer iteration (`se_dw .. bne`) -/

private theorem se_dword {image : Image} {base : Word} (hcode : CodeAt image base selExpandCode)
    (mb : Word) (hmb : mb.toNat + 856 ≤ MEMORY_BYTES) (hmb8 : mb.toNat % 8 = 0)
    (j : Nat) (hj : j < 107) (hlen : (sePre (j + 1)).length ≤ 2300)
    (u : MachineState) (hpc : u.pc = base + 16#64)
    (h2 : u.getReg .x2 = mb + BitVec.ofNat 64 (8 * j)) (h5 : u.getReg .x5 = BitVec.ofNat 64 (64 * j))
    (h6 : u.getReg .x6 = TB + BitVec.ofNat 64 (2 * (sePre j).length)) (h31 : u.getReg .x31 = mb + 856#64)
    (hm : u.getMem (mb + BitVec.ofNat 64 (8 * j)) = BitVec.ofNat 64 (mdw j)) (htab : TabAt (sePre j) u) :
    ∃ w : MachineState, Steps image u (5 + seIn 64 (mdw j)) (5 + seIn 64 (mdw j)) w ∧
      w.pc = (if j + 1 = 107 then base + 64#64 else base + 16#64) ∧
      w.getReg .x2 = mb + BitVec.ofNat 64 (8 * (j + 1)) ∧ w.getReg .x5 = BitVec.ofNat 64 (64 * (j + 1)) ∧
      w.getReg .x6 = TB + BitVec.ofNat 64 (2 * (sePre (j + 1)).length) ∧ w.getReg .x31 = mb + 856#64 ∧
      RegsPreserved [.x2, .x5, .x6, .x7, .x30] u w ∧ TabAt (sePre (j + 1)) w ∧
      (∀ a : Word, (a.toNat < TB_LO ∨ TB_LO + 4600 ≤ a.toNat) → w.getMem a = u.getMem a) := by
  have hmbj : (mb + BitVec.ofNat 64 (8 * j)).toNat = mb.toNat + 8 * j := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; unfold MEMORY_BYTES at hmb; omega
  -- ld t2, 0(sp)
  have hld_code : selExpandCode[4]? = some 0x00013383#32 := rfl
  have hf1 : fetch image u = some (.base (.LD .x7 .x2 0#12)) := by
    rw [CodeAt.fetch_at hcode 4 _ hld_code u (by rw [hpc]), decode_ld_x7_x2]
  have hv1 : accessValid (u.getReg .x2 + signExtend12 0#12) 8 = true := by
    rw [h2, hse0, BitVec.add_zero]
    apply accessValid_of_nat
    · rw [hmbj]; omega
    · rw [hmbj]; omega
  have hst1 := Steps.of_ld' hf1 hv1
  set u1 := (u.setReg .x7 (u.getMem (u.getReg .x2 + signExtend12 0#12))).setPC (u.pc + 4#64) with hu1
  have hr1 : RegsPreserved [.x7] u u1 :=
    (setReg_regsPreserved (by decide) u _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
  have hm1 : ∀ a, u1.getMem a = u.getMem a := fun a => by
    rw [hu1, MachineState.getMem_setPC, MachineState.getMem_setReg]
  have hu1_7 : u1.getReg .x7 = BitVec.ofNat 64 (mdw j) := by
    rw [hu1, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), h2, hse0, BitVec.add_zero, hm]
  have hpc1 : u1.pc = base + 20#64 := by rw [hu1]; show u.pc + 4#64 = _; rw [hpc]; bv_omega
  -- addi sp, sp, 8
  have hsubP : CodeAt image (base + 20#64) seBlkSp := CodeAt.sub hcode 5 1 (by decide)
  have hstP := symRun_reloc seSymSp seIndepSp hsubP u1 hpc1 trivial
  set u2 := seSymSp.res.st.toState u1 (seSymSp.res.pc.eval u1 + (base + 20#64 - 0x1000#64)) with hu2
  have hr2 : RegsPreserved [.x2] u1 u2 := SymState.regsPreserved sePresSp u1 _
  have hm2 : ∀ a, u2.getMem a = u1.getMem a := SymState.memEq_of_nil seMemSp u1 _
  have hpc2 : u2.pc = base + 24#64 := by
    simp only [hu2, SymState.toState_pc, seSymSp.res, E.eval]; bv_omega
  have hu2_2 : u2.getReg .x2 = mb + BitVec.ofNat 64 (8 * (j + 1)) := by
    simp only [hu2, SymState.toState_getReg, seSymSp.res, RegFile.get, E.eval, BinOp.eval]
    rw [hr1 .x2 (by decide), h2]
    rw [BitVec.add_assoc]; congr 1; bv_omega
  -- the inner loop on `mdw j`
  have hy : mdw j < 2 ^ (63 + 1) := Nat.mod_lt _ (by decide)
  have hL : (sePre j).length + (seList (63 + 1) (mdw j) (64 * j)).length ≤ 2300 := by
    simp only [sePre, List.length_append] at hlen; exact hlen
  obtain ⟨u3, hst3, hpc3, hu3_5, hu3_6, hr3, htab3, hm3⟩ :=
    se_inner hcode 63 (mdw j) (64 * j) (sePre j) u2 hy (by omega) (by omega) hL hpc2
      (by rw [hr2 .x7 (by decide), hu1_7]) (by rw [hr2 .x5 (by decide), hr1 .x5 (by decide), h5])
      (by rw [hr2 .x6 (by decide), hr1 .x6 (by decide), h6])
      ((htab.of_memEq hm1).of_memEq hm2)
  have hu3_2 : u3.getReg .x2 = mb + BitVec.ofNat 64 (8 * (j + 1)) := by rw [hr3 .x2 (by decide), hu2_2]
  have hu3_31 : u3.getReg .x31 = mb + 856#64 := by
    rw [hr3 .x31 (by decide), hr2 .x31 (by decide), hr1 .x31 (by decide), h31]
  -- addi t0, t0, 63 ; andi t0, t0, -64 ; bne sp, t6, se_dw
  have hsubR : CodeAt image (base + 52#64) seBlkRnd := CodeAt.sub hcode 13 3 (by decide)
  have hstR := symRun_reloc seSymRnd seIndepRnd hsubR u3 hpc3 trivial
  set w := seSymRnd.res.st.toState u3 (seSymRnd.res.pc.eval u3 + (base + 52#64 - 0x1000#64)) with hw
  have hrR : RegsPreserved [.x5] u3 w := SymState.regsPreserved sePresRnd u3 _
  have hmR : ∀ a, w.getMem a = u3.getMem a := SymState.memEq_of_nil seMemRnd u3 _
  have hit := seIt_bounds 63 (mdw j)
  refine ⟨w, Steps.of_eq (((hst1.trans hstP).trans hst3).trans hstR)
    (by simp only [seSymSp.res, seSymRnd.res, show (63 + 1 : Nat) = 64 from rfl]; omega)
    (by simp only [seSymSp.res, seSymRnd.res, show (63 + 1 : Nat) = 64 from rfl]; omega), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [hw, SymState.toState_pc, seSymRnd.res, E.eval, CmpOp.eval, BinOp.eval, hu3_2, hu3_31]
    by_cases hj1 : j + 1 = 107
    · rw [if_pos hj1, hj1]
      have : (mb + BitVec.ofNat 64 (8 * 107) != mb + 856#64) = false := by
        rw [show BitVec.ofNat 64 (8 * 107) = 856#64 from rfl]; simp
      simp only [this, Bool.false_eq_true, if_false]
      bv_omega
    · rw [if_neg hj1]
      have : (mb + BitVec.ofNat 64 (8 * (j + 1)) != mb + 856#64) = true := by
        rw [bne_iff_ne]; intro h
        have h' := congrArg BitVec.toNat h
        rw [BitVec.toNat_add, BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega),
          show (856#64 : Word).toNat = 856 from rfl] at h'
        unfold MEMORY_BYTES at hmb
        omega
      simp only [this, if_true]
      bv_omega
  · rw [hrR .x2 (by decide), hu3_2]
  · simp only [hw, SymState.toState_getReg, seSymRnd.res, RegFile.get, E.eval, BinOp.eval, hu3_5]
    rw [show (BitVec.ofNat 64 (64 * j + seIt (63 + 1) (mdw j)) + 63#64) =
      BitVec.ofNat 64 (64 * j + seIt (63 + 1) (mdw j) + 63) from bv_ofNat_add _ _]
    rw [bv_and_m64 (by omega)]
    congr 1; omega
  · rw [hrR .x6 (by decide), hu3_6]; rfl
  · rw [hrR .x31 (by decide), hu3_31]
  · exact regs_trans_same (regs_trans_same (regs_trans_same (hr1.mono (by decide)) (hr2.mono (by decide)))
      (hr3.mono (by decide))) (hrR.mono (by decide))
  · exact htab3.of_memEq hmR
  · intro a ha; rw [hmR, hm3 a ha, hm2, hm1]

/-! ### The outer loop -/

private theorem se_outer {image : Image} {base : Word} (hcode : CodeAt image base selExpandCode)
    (mb : Word) (hmb : mb.toNat + 856 ≤ MEMORY_BYTES) (hmb8 : mb.toNat % 8 = 0) (hmb_lo : TB_LO + 4600 ≤ mb.toNat)
    (s₀ : MachineState) (hmask : ∀ j < 107, s₀.getMem (mb + BitVec.ofNat 64 (8 * j)) = BitVec.ofNat 64 (mdw j)) :
    ∀ n j, j + n = 107 → 0 < n → ∀ u : MachineState, u.pc = base + 16#64 →
      u.getReg .x2 = mb + BitVec.ofNat 64 (8 * j) → u.getReg .x5 = BitVec.ofNat 64 (64 * j) →
      u.getReg .x6 = TB + BitVec.ofNat 64 (2 * (sePre j).length) → u.getReg .x31 = mb + 856#64 →
      TabAt (sePre j) u →
      (∀ a : Word, (a.toNat < TB_LO ∨ TB_LO + 4600 ≤ a.toNat) → u.getMem a = s₀.getMem a) →
      ∃ w : MachineState, Steps image u (seOut j n) (seOut j n) w ∧ w.pc = base + 64#64 ∧
        RegsPreserved [.x2, .x5, .x6, .x7, .x30] u w ∧ TabAt (sePre 107) w ∧
        (∀ a : Word, (a.toNat < TB_LO ∨ TB_LO + 4600 ≤ a.toNat) → w.getMem a = s₀.getMem a) := by
  intro n
  induction n with
  | zero => intro j _ h; omega
  | succ n ih =>
    intro j hjn _ u hpc h2 h5 h6 h31 htab hmem
    have hj : j < 107 := by omega
    have hmj : u.getMem (mb + BitVec.ofNat 64 (8 * j)) = BitVec.ofNat 64 (mdw j) := by
      rw [hmem _ (Or.inr (by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat]; unfold MEMORY_BYTES at hmb; omega))]
      exact hmask j hj
    obtain ⟨w, hst, hpcw, hw2, hw5, hw6, hw31, hrw, htw, hmw⟩ :=
      se_dword hcode mb hmb hmb8 j hj (sePre_len_le (by omega)) u hpc h2 h5 h6 h31 hmj htab
    by_cases hj1 : j + 1 = 107
    · have hn0 : n = 0 := by omega
      subst hn0
      rw [if_pos hj1] at hpcw
      rw [← hj1]
      refine ⟨w, Steps.of_eq hst (by simp [seOut]) (by simp [seOut]), hpcw, hrw, htw,
        fun a ha => (hmw a ha).trans (hmem a ha)⟩
    · rw [if_neg hj1] at hpcw
      obtain ⟨w2, hst2, hpc2, hrw2, htw2, hmw2⟩ :=
        ih (j + 1) (by omega) (by omega) w hpcw hw2 hw5 hw6 hw31 htw (fun a ha => (hmw a ha).trans (hmem a ha))
      exact ⟨w2, Steps.of_eq (hst.trans hst2) (by simp [seOut]) (by simp [seOut]), hpc2, regs_trans_same hrw hrw2,
        htw2, hmw2⟩

/-! ### `sel_expand` spec -/

/-- **`sel_expand`**: with the `107` mask dwords `mdw j` at `mb + 8j` (`mb = sp`, 8-aligned, above the table), the
    `18` instructions run `31,961` steps (= cycles), leave `d180Sel k` at `TB + 2k` for every `k < 2300`, set
    `sp = TB`, clobber only `sp, t0, t1, t2, t5, t6`, and write no memory outside `[TB, TB + 4600)`. -/
theorem selExpand_spec {image : Image} {base : Word} (hcode : CodeAt image base selExpandCode)
    (s : MachineState) (hpc : s.pc = base) (mb : Word) (hsp : s.getReg .x2 = mb)
    (hmb : mb.toNat + 856 ≤ MEMORY_BYTES) (hmb8 : mb.toNat % 8 = 0) (hmb_lo : TB_LO + 4600 ≤ mb.toNat)
    (hmask : ∀ j < 107, s.getMem (mb + BitVec.ofNat 64 (8 * j)) = BitVec.ofNat 64 (mdw j)) :
    ∃ t : MachineState, Steps image s SE_STEPS SE_STEPS t ∧ t.pc = base + 72#64 ∧ t.getReg .x2 = TB ∧
      (∀ k < 2300, (t.getHalfword (TB + BitVec.ofNat 64 (2 * k))).toNat = d180Sel k) ∧
      RegsPreserved [.x2, .x5, .x6, .x7, .x30, .x31] s t ∧
      (∀ a : Word, (a.toNat < TB_LO ∨ TB_LO + 4600 ≤ a.toNat) → t.getMem a = s.getMem a) := by
  -- prologue
  have hsub0 : CodeAt image base seBlkPro := by
    have := CodeAt.sub hcode 0 4 (by decide); simpa [seBlkPro] using this
  have hst0 := symRun_reloc seSymPro seIndepPro hsub0 s hpc trivial
  set u := seSymPro.res.st.toState s (seSymPro.res.pc.eval s + (base - 0x1000#64)) with hu
  have hr0 : RegsPreserved [.x5, .x6, .x31] s u := SymState.regsPreserved sePresPro s _
  have hm0 : ∀ a, u.getMem a = s.getMem a := SymState.memEq_of_nil seMemPro s _
  have hupc : u.pc = base + 16#64 := by
    simp only [hu, SymState.toState_pc, seSymPro.res, E.eval]; bv_omega
  have hu2 : u.getReg .x2 = mb + BitVec.ofNat 64 (8 * 0) := by
    rw [hr0 .x2 (by decide), hsp]; simp
  have hu5 : u.getReg .x5 = BitVec.ofNat 64 (64 * 0) := by
    simp only [hu, SymState.toState_getReg, seSymPro.res, RegFile.get, E.eval] <;> rfl
  have hu6 : u.getReg .x6 = TB + BitVec.ofNat 64 (2 * (sePre 0).length) := by
    simp only [hu, SymState.toState_getReg, seSymPro.res, RegFile.get, E.eval]; rfl
  have hu31 : u.getReg .x31 = mb + 856#64 := by
    simp only [hu, SymState.toState_getReg, seSymPro.res, RegFile.get, E.eval, BinOp.eval, hsp]
  obtain ⟨w, hstL, hpcL, hrL, htabL, hmL⟩ :=
    se_outer hcode mb hmb hmb8 hmb_lo s hmask 107 0 rfl (by decide) u hupc hu2 hu5 hu6 hu31 (TabAt.nil u)
      (fun a _ => hm0 a)
  -- epilogue
  have hsubE : CodeAt image (base + 64#64) seBlkEpi := CodeAt.sub hcode 16 2 (by decide)
  have hstE := symRun_reloc seSymEpi seIndepEpi hsubE w hpcL trivial
  set t := seSymEpi.res.st.toState w (seSymEpi.res.pc.eval w + (base + 64#64 - 0x1000#64)) with ht
  have hrE : RegsPreserved [.x2] w t := SymState.regsPreserved sePresEpi w _
  have hmE : ∀ a, t.getMem a = w.getMem a := SymState.memEq_of_nil seMemEpi w _
  refine ⟨t, Steps.of_eq (((hst0.trans hstL).trans hstE)) (by rw [seOut_val]; rfl) (by rw [seOut_val]; rfl),
    ?_, ?_, ?_, ?_, ?_⟩
  · simp only [ht, SymState.toState_pc, seSymEpi.res, E.eval]; bv_omega
  · simp only [ht, SymState.toState_getReg, seSymEpi.res, RegFile.get, E.eval]; rfl
  · intro k hk
    have htab : TabAt (sePre 107) t := htabL.of_memEq hmE
    rw [htab k (by rw [sePre_len_107]; exact hk), sePre_eq, d180SelByte_eq k hk]
    simp [List.getD_eq_getElem?_getD, hk]
  · exact regs_trans_same (regs_trans_same (hr0.mono (by decide)) (hrL.mono (by decide))) (hrE.mono (by decide))
  · intro a ha; rw [hmE, hmL a ha]

/-! ### The `SELX` trampoline and the loaded mask -/

/-- Single step for `j off` (`jal x0, off`). -/
private theorem step_j0 {image : Image} {s : MachineState} {off : BitVec 21}
    (hf : fetch image s = some (.base (.JAL .x0 off))) :
    Steps image s 1 1 (s.setPC (s.pc + signExtend21 off)) := by
  have hs : ordinaryStep s (.base (.JAL .x0 off)) = some (s.setPC (s.pc + signExtend21 off)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr]; rfl
  exact Steps.step hf hs (Steps.refl _)

/-- **`SELX`** (`sel_expand` followed by `j init_tables`, the word `wj` at `sx + 72`): `31,962` steps (= cycles)
    from `sx` to the jump target `it`, with the select table at `SEL_BASE = TB` (`SelTableAt`), `sp = TB`, only
    `sp, t0, t1, t2, t5, t6` clobbered and no memory written outside `[TB, TB + 4600)`. -/
theorem selx_spec {image : Image} {sx : Word} (wj : BitVec 32) (off : BitVec 21) (it : Word)
    (hcode : CodeAt image sx (selExpandCode ++ [wj]))
    (hdec : decodeInstruction wj = some (.base (.JAL .x0 off)))
    (hit : sx + 72#64 + signExtend21 off = it)
    (s : MachineState) (hpc : s.pc = sx) (mb : Word) (hsp : s.getReg .x2 = mb)
    (hmb : mb.toNat + 856 ≤ MEMORY_BYTES) (hmb8 : mb.toNat % 8 = 0) (hmb_lo : TB_LO + 4600 ≤ mb.toNat)
    (hmask : ∀ j < 107, s.getMem (mb + BitVec.ofNat 64 (8 * j)) = BitVec.ofNat 64 (mdw j)) :
    ∃ t : MachineState, Steps image s (SE_STEPS + 1) (SE_STEPS + 1) t ∧ t.pc = it ∧ t.getReg .x2 = TB ∧
      SelTableAt t ∧ RegsPreserved [.x2, .x5, .x6, .x7, .x30, .x31] s t ∧
      (∀ a : Word, (a.toNat < TB_LO ∨ TB_LO + 4600 ≤ a.toNat) → t.getMem a = s.getMem a) := by
  obtain ⟨h1, h2, h3, h4⟩ := hcode
  have hc1 : CodeAt image sx selExpandCode :=
    ⟨h1, h2, by simp only [List.length_append, List.length_singleton, selExpandCode_len] at h3 ⊢; omega,
      (List.prefix_append _ _).trans h4⟩
  obtain ⟨u, hst, hpcu, hspu, htab, hregs, hmem⟩ := selExpand_spec hc1 s hpc mb hsp hmb hmb8 hmb_lo hmask
  have hf : fetch image u = some (.base (.JAL .x0 off)) := by
    rw [CodeAt.fetch_at ⟨h1, h2, h3, h4⟩ 18 wj (by simp [selExpandCode]) u (by rw [hpcu] <;> rfl), hdec]
  refine ⟨u.setPC (u.pc + signExtend21 off), hst.trans (step_j0 hf), ?_, ?_, ?_, ?_, ?_⟩
  · show u.pc + signExtend21 off = it
    rw [hpcu]; exact hit
  · rw [MachineState.getReg_setPC]; exact hspu
  · intro k hk
    unfold MachineState.getHalfword
    rw [MachineState.getMem_setPC]
    exact htab k hk
  · intro r hr; rw [MachineState.getReg_setPC]; exact hregs r hr
  · intro a ha; rw [MachineState.getMem_setPC]; exact hmem a ha

/-- Dword `k` of a loaded byte stream is its `k`-th 8-byte chunk (the last one zero-padded). -/
theorem getMem_wbaw_chunk :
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

/-- The `107` loaded mask dwords are the `mdw j`. -/
theorem pcwMask_chunks : ∀ j < 107,
    bytesToWordLE ((pcwMaskData.drop (8 * j)).take 8) = BitVec.ofNat 64 (mdw j) := by
  decide +kernel

/-- `pcwMaskData` loaded at `mb` holds `mdw j` at `mb + 8j`. -/
theorem mask_loaded (s : MachineState) (mb : Word) (hmb : mb.toNat + 851 + 8 < 2 ^ 64) :
    ∀ j < 107, (s.writeBytesAsWords mb pcwMaskData).getMem (mb + BitVec.ofNat 64 (8 * j)) =
      BitVec.ofNat 64 (mdw j) := by
  intro j hj
  rw [getMem_wbaw_chunk j pcwMaskData mb s (by rw [pcwMaskData_length]; omega)
    (by rw [pcwMaskData_length]; exact hmb)]
  exact pcwMask_chunks j hj

/-- A later `writeBytesAsWords` that ends (with its zero-padded last dword) below `a` leaves `a` alone. -/
theorem getMem_wbaw_above (s : MachineState) (base : Word) (bs : List (BitVec 8)) (a : Word)
    (hb : base.toNat + bs.length + 8 ≤ a.toNat) :
    (s.writeBytesAsWords base bs).getMem a = s.getMem a := by
  refine getMem_writeBytesAsWords_ne s base bs a fun k hk heq => ?_
  have h1 := congrArg BitVec.toNat heq
  have ha := a.isLt
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 8 * k < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : base.toNat + 8 * k < 2 ^ 64)] at h1
  omega

/-! ### A dword-aligned segment after a prefix -/

/-- Dword `k` of a segment loaded after a dword-aligned prefix. -/
theorem getMem_wbaw_seg (s : MachineState) (base : Word) (pre seg : List (BitVec 8)) (k : Nat)
    (hpre : pre.length % 8 = 0) (hk : 8 * k < seg.length)
    (hb : base.toNat + (pre ++ seg).length + 8 < 2 ^ 64) :
    (s.writeBytesAsWords base (pre ++ seg)).getMem (base + BitVec.ofNat 64 (pre.length + 8 * k)) =
      bytesToWordLE ((seg.drop (8 * k)).take 8) := by
  have h := getMem_wbaw_chunk (pre.length / 8 + k) (pre ++ seg) base s
    (by rw [List.length_append]; omega) hb
  rw [show 8 * (pre.length / 8 + k) = pre.length + 8 * k by omega, List.drop_length_add_append] at h
  exact h

end ShrincsGolfCandidate.Bgs4.Machine.SelExpand
