import ShrincsGolfCandidate.F5d.DenseEvalProof

/-!
# F5d · the count-table builder `cbuild`

The count tables `cnt (htW l) i j` (`i ≤ denseB l`, `j ≤ denseU l`) are no longer image data: they sit below the
image data base, in memory that the loader leaves zero, and a 25-word routine `cbuild` (`CODE_cbuild`, appended to
the sign and the verify image) writes them at run time, one layer per call (`jal t6, cbuild`), with the sliding-window
recurrence

  `n(i, j) = n(i, j - 1) + n(i - 1, j) - n(i - 1, j - w)`

(`cnt_slide`), row by row and only up to the last nonzero column `min (U, i (w - 1))` of each row (the rest of the row
stays zero, which is its count). The lagged read `n(i - 1, j - w)` with `j < w` lands in row `i - 2`'s zero tail, or for
`i = 1` in a zero pad of `8 w` bytes below the layer's block.

```
cbuild:  addi t0, zero, 1        # n(0, 0) = 1
         sd   t0, 0(a0)
         addi t1, a2, 8          # E = 8 i (w - 1) + 8 for i = 1
row:     add  t2, a0, a1         # p: row i
         sub  t3, a0, a3         # lag pointer: row i - 1, column -w
         addi t4, a0, 0          # q: row i - 1
         addi t5, t1, 0
         bgeu a1, t1, ok         # length min (E, S)
         addi t5, a1, 0
ok:      add  t5, t2, t5         # end
         addi a5, zero, 0        # acc
inner:   ld   a6, 0(t4)          # four entries per pass: all eight reads first
         ld   a7, 8(t4)
         ld   s2, 16(t4)
         ld   s3, 24(t4)
         ld   s4, 0(t3)
         ld   s5, 8(t3)
         ld   s6, 16(t3)
         ld   s7, 24(t3)
         add  a5, a5, a6
         sub  a5, a5, s4
         sd   a5, 0(t2)
         add  a5, a5, a7
         sub  a5, a5, s5
         sd   a5, 8(t2)
         add  a5, a5, s2
         sub  a5, a5, s6
         sd   a5, 16(t2)
         add  a5, a5, s3
         sub  a5, a5, s7
         sd   a5, 24(t2)
         addi t2, t2, 32
         addi t3, t3, 32
         addi t4, t4, 32
         bltu t2, t5, inner
         add  a0, a0, a1
         add  t1, t1, a2
         addi a4, a4, -1
         bne  a4, zero, row
         jalr zero, 0(t6)
```
Parameters: `a0` the layer's count base, `a1 = S = 8 (U + 1)`, `a2 = 8 (w - 1)`, `a3 = 8 w`, `a4 = R` (rows `1 .. R`).
A row is written in passes of four entries, so up to three entries past `min (i (w - 1), U)`: inside the row they are
the (zero) counts, since every read there is still a count of row `i - 1`; past the end of a full row (only the last
row of a layer is full) they land in a gap the layout leaves after the block.
-/

namespace ShrincsGolfCandidate.F5d.CountBuild

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 BigOperators
open ShrincsGolfCandidate.F5_2871.Digits
open ShrincsGolfCandidate.F5_2871.Machine.Rv
open ShrincsGolfCandidate.F5_2871.Machine.Images
open ShrincsGolfCandidate.F5_2871.Machine.AutoLayout
open ShrincsGolfCandidate.F5_2871.Machine.Base
open ShrincsGolfCandidate.F5d.DenseEval

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

/-! ### The recurrence -/

theorem cnt_slide (w i j : Nat) (hw : 1 ≤ w) :
    cnt w (i + 1) j + (if w ≤ j then cnt w i (j - w) else 0) =
      (if j = 0 then 0 else cnt w (i + 1) (j - 1)) + cnt w i j := by
  obtain ⟨w', rfl⟩ : ∃ w', w = w' + 1 := ⟨w - 1, by omega⟩
  rcases j with _ | j'
  · have e1 : cnt (w' + 1) (i + 1) 0 = cnt (w' + 1) i 0 := by
      rw [cnt_succ, Finset.sum_range_succ']; simp
    rw [e1]; simp
  · have e1 : cnt (w' + 1) (i + 1) (j' + 1) =
        (∑ d ∈ Finset.range w', if d ≤ j' then cnt (w' + 1) i (j' - d) else 0) + cnt (w' + 1) i (j' + 1) := by
      rw [cnt_succ, Finset.sum_range_succ']
      congr 1
      · apply Finset.sum_congr rfl
        intro d _
        by_cases h : d ≤ j'
        · rw [if_pos (by omega), if_pos h]; congr 1; omega
        · rw [if_neg (by omega), if_neg h]
    have e2 : cnt (w' + 1) (i + 1) j' =
        (∑ d ∈ Finset.range w', if d ≤ j' then cnt (w' + 1) i (j' - d) else 0) +
          (if w' ≤ j' then cnt (w' + 1) i (j' - w') else 0) := by
      rw [cnt_succ, Finset.sum_range_succ]
    rw [e1, if_neg (show ¬ (j' + 1 = 0) by omega), Nat.add_sub_cancel, e2]
    by_cases h : w' ≤ j'
    · rw [if_pos (show w' + 1 ≤ j' + 1 by omega), if_pos h, show j' + 1 - (w' + 1) = j' - w' by omega]; ring
    · rw [if_neg (show ¬ (w' + 1 ≤ j' + 1) by omega), if_neg h]; ring

/-- Row `i` is symmetric: `n(i, i (w - 1) - j) = n(i, j)`. -/
theorem cnt_symm (w : Nat) (hw : 1 ≤ w) : ∀ i j, j ≤ i * (w - 1) → cnt w i (i * (w - 1) - j) = cnt w i j
  | 0, j, h => by
    obtain rfl : j = 0 := by simpa using h
    simp
  | i + 1, j, h => by
    have hm : (i + 1) * (w - 1) = i * (w - 1) + (w - 1) := Nat.succ_mul i (w - 1)
    rw [cnt_succ, cnt_succ, ← Finset.sum_range_reflect]
    apply Finset.sum_congr rfl
    intro d hd
    have hdw : d < w := Finset.mem_range.mp hd
    by_cases h1 : d ≤ j
    · by_cases h2 : j - d ≤ i * (w - 1)
      · rw [if_pos (by omega), if_pos h1, ← cnt_symm w hw i (j - d) h2]; congr 1; omega
      · rw [if_neg (by omega), if_pos h1, cnt_eq_zero_of_lt (by omega)]
    · rw [if_pos (by omega), if_neg h1, cnt_eq_zero_of_lt (by omega)]

/-! ### Blocks -/

def cbBlk (i n : Nat) : List (BitVec 32) := (CODE_cbuild.drop i).take n

/-- `cbuild`'s words 3 .. 136 (the row loop) sit at `C + 12` at the end of the image; its first three words (the
init) sit in a stub elsewhere (`CbCode`). -/
theorem cbCode {image : Image} {C : Word} (hcode : CodeAt image (C + 12#64) (CODE_cbuild.drop 3)) (i n : Nat)
    (h : 3 ≤ i ∧ i + n ≤ 137) : CodeAt image (C + BitVec.ofNat 64 (4 * i)) (cbBlk i n) := by
  obtain ⟨h1, h2⟩ := h
  have hs := CodeAt.sub hcode (i - 3) n (by simp only [List.length_drop, show CODE_cbuild.length = 137 from rfl]; omega)
  rw [List.drop_drop, show 3 + (i - 3) = i by omega] at hs
  have ha : C + 12#64 + BitVec.ofNat 64 (4 * (i - 3)) = C + BitVec.ofNat 64 (4 * i) := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rw [ha] at hs; exact hs

/-- Where `cbuild` lives: the row loop (words 3 .. 136) at `C + 12`, and an init stub at `I`: words 0 .. 2, then
`jal zero` to the row loop. -/
def CbCode (image : Image) (C I : Word) : Prop :=
  CodeAt image (C + 12#64) (CODE_cbuild.drop 3) ∧ CodeAt image I (cbBlk 0 3) ∧
    ∃ off : BitVec 21, (∀ t : MachineState, t.pc = I + 12#64 → fetch image t = some (.base (.JAL .x0 off))) ∧
      I + 12#64 + signExtend21 off = C + BitVec.ofNat 64 (4 * 3)

shrincs_block cbSymI := symRun {} (cbBlk 0 3) 0x1000#64 5
shrincs_block cbSymA := symRun {} (cbBlk 3 8) 0x1000#64 10
shrincs_block cbSymG := symRun { noAlias := true } (cbBlk 11 84) 0x1000#64 86
shrincs_block cbSymS := symRun {} (cbBlk 95 2) 0x1000#64 4
shrincs_block cbSymMi := symRun { noAlias := true } (cbBlk 97 35) 0x1000#64 37
shrincs_block cbSymT := symRun {} (cbBlk 132 4) 0x1000#64 6

theorem cbIndepI : allPcIndep (cbBlk 0 3) = true := by decide
theorem cbIndepA : allPcIndep (cbBlk 3 8) = true := by decide
theorem cbIndepG : allPcIndep (cbBlk 11 84) = true := by decide
theorem cbIndepS : allPcIndep (cbBlk 95 2) = true := by decide
theorem cbIndepMi : allPcIndep (cbBlk 97 35) = true := by decide
theorem cbIndepT : allPcIndep (cbBlk 132 4) = true := by decide

/-- The registers `cbuild` writes (`t6`, the link, is only read). -/
def cbClob : List Reg :=
  [.x5, .x6, .x7, .x10, .x14, .x15, .x16, .x17, .x18, .x19, .x20, .x21, .x22, .x23, .x28, .x29, .x30]

/-- The registers one pass of the inner loop writes. -/
def cbGClob : List Reg := [.x7, .x15, .x16, .x17, .x18, .x19, .x20, .x21, .x22, .x23, .x28, .x29]

/-- The registers one row writes before its last four words. -/
def cbRowClob : List Reg := [.x7, .x15, .x16, .x17, .x18, .x19, .x20, .x21, .x22, .x23, .x28, .x29, .x30]

theorem cbGClob_sub : ∀ r ∈ cbGClob, r ∈ cbRowClob := by decide
theorem cbRowClob_sub : ∀ r ∈ cbRowClob, r ∈ cbClob := by decide
theorem cbT_sub : ∀ r ∈ ([.x6, .x10, .x14] : List Reg), r ∈ cbClob := by decide
/-- The registers one pass of the mirror loop writes. -/
def cbMClob : List Reg := [.x7, .x28, .x16, .x17, .x18, .x19, .x20, .x21, .x22, .x23]

theorem cbMClob_sub : ∀ r ∈ cbMClob, r ∈ cbRowClob := by decide
theorem cbS_sub : ∀ r ∈ ([.x7, .x28] : List Reg), r ∈ cbRowClob := by decide
theorem cbA_sub : ∀ r ∈ ([.x7, .x28, .x29, .x30, .x15] : List Reg), r ∈ cbRowClob := by decide
theorem cbI_sub : ∀ r ∈ ([.x5, .x6] : List Reg), r ∈ cbClob := by decide

theorem bv_acc_step {a b c d : Nat} (h : d + c = a + b) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b - BitVec.ofNat 64 c = BitVec.ofNat 64 d := by
  have h1 : BitVec.ofNat 64 d + BitVec.ofNat 64 c = BitVec.ofNat 64 a + BitVec.ofNat 64 b := by
    rw [bv_ofNat_add, bv_ofNat_add, h]
  rw [← h1, BitVec.add_sub_cancel]

theorem bv_ne_of_toNat_ne {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : a ≠ b) :
    BitVec.ofNat 64 a ≠ BitVec.ofNat 64 b := by
  intro he; have := congrArg BitVec.toNat he
  rw [bv_ofNat_toNat_of_lt ha, bv_ofNat_toNat_of_lt hb] at this; exact h this

/-! ### Layer constants -/

/-- Row stride of layer `l`'s count block. -/
def cbS (l : Fin 4) : Nat := 8 * (denseU l + 1)

theorem cbFacts (l : Fin 4) :
    2 ≤ htW l ∧ 8 * htW l ≤ denseCountBase l ∧ denseCountBase l + cbS l * (denseB l + 1) ≤ 2 ^ 24 ∧
      denseCountBase l % 8 = 0 ∧ (denseB l - 2) * (htW l - 1) + htW l ≤ denseU l ∧ cbS l < 2 ^ 20 ∧
      8 * (denseB l * (htW l - 1)) + 8 < 2 ^ 20 ∧ denseB l < 2 ^ 20 ∧ 2 ≤ denseB l ∧
      denseU l ≤ denseB l * (htW l - 1) ∧ 8 * htW l < 2 ^ 20 := by
  fin_cases l <;> decide

/-- `8 (E + 1)` for row `i` (`E = i (w - 1)` its top column): the value of `t1` at the row. -/
def cbEn (l : Fin 4) (i : Nat) : Nat := 8 * (i * (htW l - 1)) + 8

/-- Computed passes (of sixteen entries) of row `i`: the first `E / 2 + 16` entries or more. -/
def cbG (l : Fin 4) (i : Nat) : Nat := (cbEn l i / 16 + 31) / 16

/-- Mirror passes (of sixteen entries) of row `i`. -/
def cbMn (l : Fin 4) (i : Nat) : Nat := (cbEn l i - 8 * (cbEn l i / 16 + 16) + 127) / 128

/-- First byte past what rows `1 .. R` of layer `l` write. -/
def cbEnd (l : Fin 4) (R : Nat) : Nat := denseCountBase l + cbS l * (R + 1)

/-- The top column of the last row is `U` (so no row overruns), and `w ≥ 36`. -/
theorem cbFacts2 (l : Fin 4) :
    36 ≤ htW l ∧ denseU l = denseB l * (htW l - 1) ∧ 100 ≤ denseU l ∧ cbEnd l (denseB l) ≤ 2 ^ 24 := by
  fin_cases l <;> decide

theorem cbS_ge (l : Fin 4) : 128 ≤ cbS l := by fin_cases l <;> decide

/-- Rows `0 .. i - 1` of layer `l` hold their counts. -/
def CbDone (l : Fin 4) (u : MachineState) (i : Nat) : Prop :=
  ∀ i' < i, ∀ j ≤ denseU l,
    u.getMem (BitVec.ofNat 64 (denseCountBase l + cbS l * i' + 8 * j)) = BitVec.ofNat 64 (cnt (htW l) i' j)

/-- Rows `i .. R` of layer `l` are zero. -/
def CbZero (l : Fin 4) (u : MachineState) (i R : Nat) : Prop :=
  ∀ i', i ≤ i' → i' ≤ R → ∀ j ≤ denseU l,
    u.getMem (BitVec.ofNat 64 (denseCountBase l + cbS l * i' + 8 * j)) = 0#64

/-- The `8 w` bytes below layer `l`'s block are zero. -/
def CbPad (l : Fin 4) (u : MachineState) : Prop :=
  ∀ k < htW l, u.getMem (BitVec.ofNat 64 (denseCountBase l - 8 * (k + 1))) = 0#64

/-- Steps of one row. -/
def cbRowSteps (l : Fin 4) (i : Nat) : Nat := 14 + 84 * cbG l i + 35 * cbMn l i

/-- Steps of rows `i .. i + k - 1`. -/
def cbRowsSteps (l : Fin 4) : Nat → Nat → Nat
  | _, 0 => 0
  | i, k + 1 => cbRowSteps l i + cbRowsSteps l (i + 1) k


section
variable {image : Image} {C : Word} (hcode : CodeAt image (C + 12#64) (CODE_cbuild.drop 3))
include hcode

set_option maxHeartbeats 8000000 in
/-- One pass of the inner loop (words 11 to 94): sixteen entries, in four groups of four (loads first). -/
theorem cb_G (u : MachineState) (hpc : u.pc = C + BitVec.ofNat 64 (4 * 11)) (P Y Q En : Nat) (a : Word)
    (hP : P + 128 ≤ 2 ^ 24) (hP8 : P % 8 = 0) (hY : Y + 128 ≤ 2 ^ 24) (hY8 : Y % 8 = 0)
    (hQ : Q + 128 ≤ 2 ^ 24) (hQ8 : Q % 8 = 0) (hE : En < 2 ^ 64) (hQP : Q + 128 ≤ P) (hYP : Y + 128 ≤ P)
    (h7 : u.getReg .x7 = BitVec.ofNat 64 P) (h28 : u.getReg .x28 = BitVec.ofNat 64 Y)
    (h29 : u.getReg .x29 = BitVec.ofNat 64 Q) (h30 : u.getReg .x30 = BitVec.ofNat 64 En)
    (h15 : u.getReg .x15 = a) :
    let x0 := u.getMem (BitVec.ofNat 64 Q); let y0 := u.getMem (BitVec.ofNat 64 Y)
    let x1 := u.getMem (BitVec.ofNat 64 (Q + 8)); let y1 := u.getMem (BitVec.ofNat 64 (Y + 8))
    let x2 := u.getMem (BitVec.ofNat 64 (Q + 16)); let y2 := u.getMem (BitVec.ofNat 64 (Y + 16))
    let x3 := u.getMem (BitVec.ofNat 64 (Q + 24)); let y3 := u.getMem (BitVec.ofNat 64 (Y + 24))
    let x4 := u.getMem (BitVec.ofNat 64 (Q + 32)); let y4 := u.getMem (BitVec.ofNat 64 (Y + 32))
    let x5 := u.getMem (BitVec.ofNat 64 (Q + 40)); let y5 := u.getMem (BitVec.ofNat 64 (Y + 40))
    let x6 := u.getMem (BitVec.ofNat 64 (Q + 48)); let y6 := u.getMem (BitVec.ofNat 64 (Y + 48))
    let x7 := u.getMem (BitVec.ofNat 64 (Q + 56)); let y7 := u.getMem (BitVec.ofNat 64 (Y + 56))
    let x8 := u.getMem (BitVec.ofNat 64 (Q + 64)); let y8 := u.getMem (BitVec.ofNat 64 (Y + 64))
    let x9 := u.getMem (BitVec.ofNat 64 (Q + 72)); let y9 := u.getMem (BitVec.ofNat 64 (Y + 72))
    let x10 := u.getMem (BitVec.ofNat 64 (Q + 80)); let y10 := u.getMem (BitVec.ofNat 64 (Y + 80))
    let x11 := u.getMem (BitVec.ofNat 64 (Q + 88)); let y11 := u.getMem (BitVec.ofNat 64 (Y + 88))
    let x12 := u.getMem (BitVec.ofNat 64 (Q + 96)); let y12 := u.getMem (BitVec.ofNat 64 (Y + 96))
    let x13 := u.getMem (BitVec.ofNat 64 (Q + 104)); let y13 := u.getMem (BitVec.ofNat 64 (Y + 104))
    let x14 := u.getMem (BitVec.ofNat 64 (Q + 112)); let y14 := u.getMem (BitVec.ofNat 64 (Y + 112))
    let x15 := u.getMem (BitVec.ofNat 64 (Q + 120)); let y15 := u.getMem (BitVec.ofNat 64 (Y + 120))
    ∃ v, Steps image u 84 84 v ∧
      v.pc = (if P + 128 < En then C + BitVec.ofNat 64 (4 * 11) else C + BitVec.ofNat 64 (4 * 95)) ∧
      v.getReg .x7 = BitVec.ofNat 64 (P + 128) ∧ v.getReg .x28 = BitVec.ofNat 64 (Y + 128) ∧
      v.getReg .x29 = BitVec.ofNat 64 (Q + 128) ∧
      v.getReg .x15 = a + x0 - y0 + x1 - y1 + x2 - y2 + x3 - y3 + x4 - y4 + x5 - y5 + x6 - y6 + x7 - y7 + x8 - y8 + x9 - y9 + x10 - y10 + x11 - y11 + x12 - y12 + x13 - y13 + x14 - y14 + x15 - y15 ∧
      v.getMem (BitVec.ofNat 64 P) = a + x0 - y0 ∧
      v.getMem (BitVec.ofNat 64 (P + 8)) = a + x0 - y0 + x1 - y1 ∧
      v.getMem (BitVec.ofNat 64 (P + 16)) = a + x0 - y0 + x1 - y1 + x2 - y2 ∧
      v.getMem (BitVec.ofNat 64 (P + 24)) = a + x0 - y0 + x1 - y1 + x2 - y2 + x3 - y3 ∧
      v.getMem (BitVec.ofNat 64 (P + 32)) = a + x0 - y0 + x1 - y1 + x2 - y2 + x3 - y3 + x4 - y4 ∧
      v.getMem (BitVec.ofNat 64 (P + 40)) = a + x0 - y0 + x1 - y1 + x2 - y2 + x3 - y3 + x4 - y4 + x5 - y5 ∧
      v.getMem (BitVec.ofNat 64 (P + 48)) = a + x0 - y0 + x1 - y1 + x2 - y2 + x3 - y3 + x4 - y4 + x5 - y5 + x6 - y6 ∧
      v.getMem (BitVec.ofNat 64 (P + 56)) = a + x0 - y0 + x1 - y1 + x2 - y2 + x3 - y3 + x4 - y4 + x5 - y5 + x6 - y6 + x7 - y7 ∧
      v.getMem (BitVec.ofNat 64 (P + 64)) = a + x0 - y0 + x1 - y1 + x2 - y2 + x3 - y3 + x4 - y4 + x5 - y5 + x6 - y6 + x7 - y7 + x8 - y8 ∧
      v.getMem (BitVec.ofNat 64 (P + 72)) = a + x0 - y0 + x1 - y1 + x2 - y2 + x3 - y3 + x4 - y4 + x5 - y5 + x6 - y6 + x7 - y7 + x8 - y8 + x9 - y9 ∧
      v.getMem (BitVec.ofNat 64 (P + 80)) = a + x0 - y0 + x1 - y1 + x2 - y2 + x3 - y3 + x4 - y4 + x5 - y5 + x6 - y6 + x7 - y7 + x8 - y8 + x9 - y9 + x10 - y10 ∧
      v.getMem (BitVec.ofNat 64 (P + 88)) = a + x0 - y0 + x1 - y1 + x2 - y2 + x3 - y3 + x4 - y4 + x5 - y5 + x6 - y6 + x7 - y7 + x8 - y8 + x9 - y9 + x10 - y10 + x11 - y11 ∧
      v.getMem (BitVec.ofNat 64 (P + 96)) = a + x0 - y0 + x1 - y1 + x2 - y2 + x3 - y3 + x4 - y4 + x5 - y5 + x6 - y6 + x7 - y7 + x8 - y8 + x9 - y9 + x10 - y10 + x11 - y11 + x12 - y12 ∧
      v.getMem (BitVec.ofNat 64 (P + 104)) = a + x0 - y0 + x1 - y1 + x2 - y2 + x3 - y3 + x4 - y4 + x5 - y5 + x6 - y6 + x7 - y7 + x8 - y8 + x9 - y9 + x10 - y10 + x11 - y11 + x12 - y12 + x13 - y13 ∧
      v.getMem (BitVec.ofNat 64 (P + 112)) = a + x0 - y0 + x1 - y1 + x2 - y2 + x3 - y3 + x4 - y4 + x5 - y5 + x6 - y6 + x7 - y7 + x8 - y8 + x9 - y9 + x10 - y10 + x11 - y11 + x12 - y12 + x13 - y13 + x14 - y14 ∧
      v.getMem (BitVec.ofNat 64 (P + 120)) = a + x0 - y0 + x1 - y1 + x2 - y2 + x3 - y3 + x4 - y4 + x5 - y5 + x6 - y6 + x7 - y7 + x8 - y8 + x9 - y9 + x10 - y10 + x11 - y11 + x12 - y12 + x13 - y13 + x14 - y14 + x15 - y15 ∧
      (∀ b : Word, (b.toNat < P ∨ P + 128 ≤ b.toNat) → v.getMem b = u.getMem b) ∧
      RegsPreserved cbGClob u v := by
  intro x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15
  have eP8 : BitVec.ofNat 64 P + 8#64 = BitVec.ofNat 64 (P + 8) := bv_ofNat_add _ _
  have eP16 : BitVec.ofNat 64 P + 16#64 = BitVec.ofNat 64 (P + 16) := bv_ofNat_add _ _
  have eP24 : BitVec.ofNat 64 P + 24#64 = BitVec.ofNat 64 (P + 24) := bv_ofNat_add _ _
  have eP32 : BitVec.ofNat 64 P + 32#64 = BitVec.ofNat 64 (P + 32) := bv_ofNat_add _ _
  have eP40 : BitVec.ofNat 64 P + 40#64 = BitVec.ofNat 64 (P + 40) := bv_ofNat_add _ _
  have eP48 : BitVec.ofNat 64 P + 48#64 = BitVec.ofNat 64 (P + 48) := bv_ofNat_add _ _
  have eP56 : BitVec.ofNat 64 P + 56#64 = BitVec.ofNat 64 (P + 56) := bv_ofNat_add _ _
  have eP64 : BitVec.ofNat 64 P + 64#64 = BitVec.ofNat 64 (P + 64) := bv_ofNat_add _ _
  have eP72 : BitVec.ofNat 64 P + 72#64 = BitVec.ofNat 64 (P + 72) := bv_ofNat_add _ _
  have eP80 : BitVec.ofNat 64 P + 80#64 = BitVec.ofNat 64 (P + 80) := bv_ofNat_add _ _
  have eP88 : BitVec.ofNat 64 P + 88#64 = BitVec.ofNat 64 (P + 88) := bv_ofNat_add _ _
  have eP96 : BitVec.ofNat 64 P + 96#64 = BitVec.ofNat 64 (P + 96) := bv_ofNat_add _ _
  have eP104 : BitVec.ofNat 64 P + 104#64 = BitVec.ofNat 64 (P + 104) := bv_ofNat_add _ _
  have eP112 : BitVec.ofNat 64 P + 112#64 = BitVec.ofNat 64 (P + 112) := bv_ofNat_add _ _
  have eP120 : BitVec.ofNat 64 P + 120#64 = BitVec.ofNat 64 (P + 120) := bv_ofNat_add _ _
  have eP128 : BitVec.ofNat 64 P + 128#64 = BitVec.ofNat 64 (P + 128) := bv_ofNat_add _ _
  have eQ8 : BitVec.ofNat 64 Q + 8#64 = BitVec.ofNat 64 (Q + 8) := bv_ofNat_add _ _
  have eQ16 : BitVec.ofNat 64 Q + 16#64 = BitVec.ofNat 64 (Q + 16) := bv_ofNat_add _ _
  have eQ24 : BitVec.ofNat 64 Q + 24#64 = BitVec.ofNat 64 (Q + 24) := bv_ofNat_add _ _
  have eQ32 : BitVec.ofNat 64 Q + 32#64 = BitVec.ofNat 64 (Q + 32) := bv_ofNat_add _ _
  have eQ40 : BitVec.ofNat 64 Q + 40#64 = BitVec.ofNat 64 (Q + 40) := bv_ofNat_add _ _
  have eQ48 : BitVec.ofNat 64 Q + 48#64 = BitVec.ofNat 64 (Q + 48) := bv_ofNat_add _ _
  have eQ56 : BitVec.ofNat 64 Q + 56#64 = BitVec.ofNat 64 (Q + 56) := bv_ofNat_add _ _
  have eQ64 : BitVec.ofNat 64 Q + 64#64 = BitVec.ofNat 64 (Q + 64) := bv_ofNat_add _ _
  have eQ72 : BitVec.ofNat 64 Q + 72#64 = BitVec.ofNat 64 (Q + 72) := bv_ofNat_add _ _
  have eQ80 : BitVec.ofNat 64 Q + 80#64 = BitVec.ofNat 64 (Q + 80) := bv_ofNat_add _ _
  have eQ88 : BitVec.ofNat 64 Q + 88#64 = BitVec.ofNat 64 (Q + 88) := bv_ofNat_add _ _
  have eQ96 : BitVec.ofNat 64 Q + 96#64 = BitVec.ofNat 64 (Q + 96) := bv_ofNat_add _ _
  have eQ104 : BitVec.ofNat 64 Q + 104#64 = BitVec.ofNat 64 (Q + 104) := bv_ofNat_add _ _
  have eQ112 : BitVec.ofNat 64 Q + 112#64 = BitVec.ofNat 64 (Q + 112) := bv_ofNat_add _ _
  have eQ120 : BitVec.ofNat 64 Q + 120#64 = BitVec.ofNat 64 (Q + 120) := bv_ofNat_add _ _
  have eQ128 : BitVec.ofNat 64 Q + 128#64 = BitVec.ofNat 64 (Q + 128) := bv_ofNat_add _ _
  have eY8 : BitVec.ofNat 64 Y + 8#64 = BitVec.ofNat 64 (Y + 8) := bv_ofNat_add _ _
  have eY16 : BitVec.ofNat 64 Y + 16#64 = BitVec.ofNat 64 (Y + 16) := bv_ofNat_add _ _
  have eY24 : BitVec.ofNat 64 Y + 24#64 = BitVec.ofNat 64 (Y + 24) := bv_ofNat_add _ _
  have eY32 : BitVec.ofNat 64 Y + 32#64 = BitVec.ofNat 64 (Y + 32) := bv_ofNat_add _ _
  have eY40 : BitVec.ofNat 64 Y + 40#64 = BitVec.ofNat 64 (Y + 40) := bv_ofNat_add _ _
  have eY48 : BitVec.ofNat 64 Y + 48#64 = BitVec.ofNat 64 (Y + 48) := bv_ofNat_add _ _
  have eY56 : BitVec.ofNat 64 Y + 56#64 = BitVec.ofNat 64 (Y + 56) := bv_ofNat_add _ _
  have eY64 : BitVec.ofNat 64 Y + 64#64 = BitVec.ofNat 64 (Y + 64) := bv_ofNat_add _ _
  have eY72 : BitVec.ofNat 64 Y + 72#64 = BitVec.ofNat 64 (Y + 72) := bv_ofNat_add _ _
  have eY80 : BitVec.ofNat 64 Y + 80#64 = BitVec.ofNat 64 (Y + 80) := bv_ofNat_add _ _
  have eY88 : BitVec.ofNat 64 Y + 88#64 = BitVec.ofNat 64 (Y + 88) := bv_ofNat_add _ _
  have eY96 : BitVec.ofNat 64 Y + 96#64 = BitVec.ofNat 64 (Y + 96) := bv_ofNat_add _ _
  have eY104 : BitVec.ofNat 64 Y + 104#64 = BitVec.ofNat 64 (Y + 104) := bv_ofNat_add _ _
  have eY112 : BitVec.ofNat 64 Y + 112#64 = BitVec.ofNat 64 (Y + 112) := bv_ofNat_add _ _
  have eY120 : BitVec.ofNat 64 Y + 120#64 = BitVec.ofNat 64 (Y + 120) := bv_ofNat_add _ _
  have eY128 : BitVec.ofNat 64 Y + 128#64 = BitVec.ofNat 64 (Y + 128) := bv_ofNat_add _ _
  have hobl : cbSymG.res.obligs u := by
    simp only [Result.obligs, cbSymG.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h7, h28, h29,
      BitVec.add_zero, eP8, eP16, eP24, eP32, eP40, eP48, eP56, eP64, eP72, eP80, eP88, eP96, eP104, eP112, eP120, eQ8, eQ16, eQ24, eQ32, eQ40, eQ48, eQ56, eQ64, eQ72, eQ80, eQ88, eQ96, eQ104, eQ112, eQ120, eY8, eY16, eY24, eY32, eY40, eY48, eY56, eY64, eY72, eY80, eY88, eY96, eY104, eY112, eY120]
    and_intros
    all_goals first
      | (apply accessValid_of_nat <;> simp only [MEMORY_BYTES, BitVec.toNat_ofNat] <;> omega)
      | exact bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have hst := symRun_reloc cbSymG cbIndepG (cbCode hcode 11 84 (by decide)) u hpc hobl
  set v := cbSymG.res.st.toState u (cbSymG.res.pc.eval u + ((C + BitVec.ofNat 64 (4 * 11)) - 0x1000#64))
    with hv
  have n0_1 : BitVec.ofNat 64 P ≠ BitVec.ofNat 64 (P + 8) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n0_2 : BitVec.ofNat 64 P ≠ BitVec.ofNat 64 (P + 16) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n0_3 : BitVec.ofNat 64 P ≠ BitVec.ofNat 64 (P + 24) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n0_4 : BitVec.ofNat 64 P ≠ BitVec.ofNat 64 (P + 32) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n0_5 : BitVec.ofNat 64 P ≠ BitVec.ofNat 64 (P + 40) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n0_6 : BitVec.ofNat 64 P ≠ BitVec.ofNat 64 (P + 48) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n0_7 : BitVec.ofNat 64 P ≠ BitVec.ofNat 64 (P + 56) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n0_8 : BitVec.ofNat 64 P ≠ BitVec.ofNat 64 (P + 64) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n0_9 : BitVec.ofNat 64 P ≠ BitVec.ofNat 64 (P + 72) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n0_10 : BitVec.ofNat 64 P ≠ BitVec.ofNat 64 (P + 80) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n0_11 : BitVec.ofNat 64 P ≠ BitVec.ofNat 64 (P + 88) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n0_12 : BitVec.ofNat 64 P ≠ BitVec.ofNat 64 (P + 96) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n0_13 : BitVec.ofNat 64 P ≠ BitVec.ofNat 64 (P + 104) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n0_14 : BitVec.ofNat 64 P ≠ BitVec.ofNat 64 (P + 112) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n0_15 : BitVec.ofNat 64 P ≠ BitVec.ofNat 64 (P + 120) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n1_2 : BitVec.ofNat 64 (P + 8) ≠ BitVec.ofNat 64 (P + 16) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n1_3 : BitVec.ofNat 64 (P + 8) ≠ BitVec.ofNat 64 (P + 24) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n1_4 : BitVec.ofNat 64 (P + 8) ≠ BitVec.ofNat 64 (P + 32) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n1_5 : BitVec.ofNat 64 (P + 8) ≠ BitVec.ofNat 64 (P + 40) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n1_6 : BitVec.ofNat 64 (P + 8) ≠ BitVec.ofNat 64 (P + 48) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n1_7 : BitVec.ofNat 64 (P + 8) ≠ BitVec.ofNat 64 (P + 56) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n1_8 : BitVec.ofNat 64 (P + 8) ≠ BitVec.ofNat 64 (P + 64) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n1_9 : BitVec.ofNat 64 (P + 8) ≠ BitVec.ofNat 64 (P + 72) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n1_10 : BitVec.ofNat 64 (P + 8) ≠ BitVec.ofNat 64 (P + 80) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n1_11 : BitVec.ofNat 64 (P + 8) ≠ BitVec.ofNat 64 (P + 88) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n1_12 : BitVec.ofNat 64 (P + 8) ≠ BitVec.ofNat 64 (P + 96) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n1_13 : BitVec.ofNat 64 (P + 8) ≠ BitVec.ofNat 64 (P + 104) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n1_14 : BitVec.ofNat 64 (P + 8) ≠ BitVec.ofNat 64 (P + 112) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n1_15 : BitVec.ofNat 64 (P + 8) ≠ BitVec.ofNat 64 (P + 120) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n2_3 : BitVec.ofNat 64 (P + 16) ≠ BitVec.ofNat 64 (P + 24) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n2_4 : BitVec.ofNat 64 (P + 16) ≠ BitVec.ofNat 64 (P + 32) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n2_5 : BitVec.ofNat 64 (P + 16) ≠ BitVec.ofNat 64 (P + 40) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n2_6 : BitVec.ofNat 64 (P + 16) ≠ BitVec.ofNat 64 (P + 48) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n2_7 : BitVec.ofNat 64 (P + 16) ≠ BitVec.ofNat 64 (P + 56) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n2_8 : BitVec.ofNat 64 (P + 16) ≠ BitVec.ofNat 64 (P + 64) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n2_9 : BitVec.ofNat 64 (P + 16) ≠ BitVec.ofNat 64 (P + 72) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n2_10 : BitVec.ofNat 64 (P + 16) ≠ BitVec.ofNat 64 (P + 80) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n2_11 : BitVec.ofNat 64 (P + 16) ≠ BitVec.ofNat 64 (P + 88) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n2_12 : BitVec.ofNat 64 (P + 16) ≠ BitVec.ofNat 64 (P + 96) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n2_13 : BitVec.ofNat 64 (P + 16) ≠ BitVec.ofNat 64 (P + 104) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n2_14 : BitVec.ofNat 64 (P + 16) ≠ BitVec.ofNat 64 (P + 112) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n2_15 : BitVec.ofNat 64 (P + 16) ≠ BitVec.ofNat 64 (P + 120) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n3_4 : BitVec.ofNat 64 (P + 24) ≠ BitVec.ofNat 64 (P + 32) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n3_5 : BitVec.ofNat 64 (P + 24) ≠ BitVec.ofNat 64 (P + 40) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n3_6 : BitVec.ofNat 64 (P + 24) ≠ BitVec.ofNat 64 (P + 48) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n3_7 : BitVec.ofNat 64 (P + 24) ≠ BitVec.ofNat 64 (P + 56) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n3_8 : BitVec.ofNat 64 (P + 24) ≠ BitVec.ofNat 64 (P + 64) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n3_9 : BitVec.ofNat 64 (P + 24) ≠ BitVec.ofNat 64 (P + 72) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n3_10 : BitVec.ofNat 64 (P + 24) ≠ BitVec.ofNat 64 (P + 80) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n3_11 : BitVec.ofNat 64 (P + 24) ≠ BitVec.ofNat 64 (P + 88) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n3_12 : BitVec.ofNat 64 (P + 24) ≠ BitVec.ofNat 64 (P + 96) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n3_13 : BitVec.ofNat 64 (P + 24) ≠ BitVec.ofNat 64 (P + 104) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n3_14 : BitVec.ofNat 64 (P + 24) ≠ BitVec.ofNat 64 (P + 112) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n3_15 : BitVec.ofNat 64 (P + 24) ≠ BitVec.ofNat 64 (P + 120) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n4_5 : BitVec.ofNat 64 (P + 32) ≠ BitVec.ofNat 64 (P + 40) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n4_6 : BitVec.ofNat 64 (P + 32) ≠ BitVec.ofNat 64 (P + 48) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n4_7 : BitVec.ofNat 64 (P + 32) ≠ BitVec.ofNat 64 (P + 56) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n4_8 : BitVec.ofNat 64 (P + 32) ≠ BitVec.ofNat 64 (P + 64) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n4_9 : BitVec.ofNat 64 (P + 32) ≠ BitVec.ofNat 64 (P + 72) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n4_10 : BitVec.ofNat 64 (P + 32) ≠ BitVec.ofNat 64 (P + 80) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n4_11 : BitVec.ofNat 64 (P + 32) ≠ BitVec.ofNat 64 (P + 88) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n4_12 : BitVec.ofNat 64 (P + 32) ≠ BitVec.ofNat 64 (P + 96) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n4_13 : BitVec.ofNat 64 (P + 32) ≠ BitVec.ofNat 64 (P + 104) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n4_14 : BitVec.ofNat 64 (P + 32) ≠ BitVec.ofNat 64 (P + 112) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n4_15 : BitVec.ofNat 64 (P + 32) ≠ BitVec.ofNat 64 (P + 120) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n5_6 : BitVec.ofNat 64 (P + 40) ≠ BitVec.ofNat 64 (P + 48) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n5_7 : BitVec.ofNat 64 (P + 40) ≠ BitVec.ofNat 64 (P + 56) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n5_8 : BitVec.ofNat 64 (P + 40) ≠ BitVec.ofNat 64 (P + 64) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n5_9 : BitVec.ofNat 64 (P + 40) ≠ BitVec.ofNat 64 (P + 72) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n5_10 : BitVec.ofNat 64 (P + 40) ≠ BitVec.ofNat 64 (P + 80) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n5_11 : BitVec.ofNat 64 (P + 40) ≠ BitVec.ofNat 64 (P + 88) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n5_12 : BitVec.ofNat 64 (P + 40) ≠ BitVec.ofNat 64 (P + 96) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n5_13 : BitVec.ofNat 64 (P + 40) ≠ BitVec.ofNat 64 (P + 104) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n5_14 : BitVec.ofNat 64 (P + 40) ≠ BitVec.ofNat 64 (P + 112) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n5_15 : BitVec.ofNat 64 (P + 40) ≠ BitVec.ofNat 64 (P + 120) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n6_7 : BitVec.ofNat 64 (P + 48) ≠ BitVec.ofNat 64 (P + 56) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n6_8 : BitVec.ofNat 64 (P + 48) ≠ BitVec.ofNat 64 (P + 64) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n6_9 : BitVec.ofNat 64 (P + 48) ≠ BitVec.ofNat 64 (P + 72) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n6_10 : BitVec.ofNat 64 (P + 48) ≠ BitVec.ofNat 64 (P + 80) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n6_11 : BitVec.ofNat 64 (P + 48) ≠ BitVec.ofNat 64 (P + 88) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n6_12 : BitVec.ofNat 64 (P + 48) ≠ BitVec.ofNat 64 (P + 96) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n6_13 : BitVec.ofNat 64 (P + 48) ≠ BitVec.ofNat 64 (P + 104) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n6_14 : BitVec.ofNat 64 (P + 48) ≠ BitVec.ofNat 64 (P + 112) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n6_15 : BitVec.ofNat 64 (P + 48) ≠ BitVec.ofNat 64 (P + 120) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n7_8 : BitVec.ofNat 64 (P + 56) ≠ BitVec.ofNat 64 (P + 64) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n7_9 : BitVec.ofNat 64 (P + 56) ≠ BitVec.ofNat 64 (P + 72) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n7_10 : BitVec.ofNat 64 (P + 56) ≠ BitVec.ofNat 64 (P + 80) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n7_11 : BitVec.ofNat 64 (P + 56) ≠ BitVec.ofNat 64 (P + 88) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n7_12 : BitVec.ofNat 64 (P + 56) ≠ BitVec.ofNat 64 (P + 96) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n7_13 : BitVec.ofNat 64 (P + 56) ≠ BitVec.ofNat 64 (P + 104) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n7_14 : BitVec.ofNat 64 (P + 56) ≠ BitVec.ofNat 64 (P + 112) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n7_15 : BitVec.ofNat 64 (P + 56) ≠ BitVec.ofNat 64 (P + 120) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n8_9 : BitVec.ofNat 64 (P + 64) ≠ BitVec.ofNat 64 (P + 72) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n8_10 : BitVec.ofNat 64 (P + 64) ≠ BitVec.ofNat 64 (P + 80) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n8_11 : BitVec.ofNat 64 (P + 64) ≠ BitVec.ofNat 64 (P + 88) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n8_12 : BitVec.ofNat 64 (P + 64) ≠ BitVec.ofNat 64 (P + 96) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n8_13 : BitVec.ofNat 64 (P + 64) ≠ BitVec.ofNat 64 (P + 104) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n8_14 : BitVec.ofNat 64 (P + 64) ≠ BitVec.ofNat 64 (P + 112) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n8_15 : BitVec.ofNat 64 (P + 64) ≠ BitVec.ofNat 64 (P + 120) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n9_10 : BitVec.ofNat 64 (P + 72) ≠ BitVec.ofNat 64 (P + 80) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n9_11 : BitVec.ofNat 64 (P + 72) ≠ BitVec.ofNat 64 (P + 88) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n9_12 : BitVec.ofNat 64 (P + 72) ≠ BitVec.ofNat 64 (P + 96) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n9_13 : BitVec.ofNat 64 (P + 72) ≠ BitVec.ofNat 64 (P + 104) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n9_14 : BitVec.ofNat 64 (P + 72) ≠ BitVec.ofNat 64 (P + 112) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n9_15 : BitVec.ofNat 64 (P + 72) ≠ BitVec.ofNat 64 (P + 120) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n10_11 : BitVec.ofNat 64 (P + 80) ≠ BitVec.ofNat 64 (P + 88) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n10_12 : BitVec.ofNat 64 (P + 80) ≠ BitVec.ofNat 64 (P + 96) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n10_13 : BitVec.ofNat 64 (P + 80) ≠ BitVec.ofNat 64 (P + 104) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n10_14 : BitVec.ofNat 64 (P + 80) ≠ BitVec.ofNat 64 (P + 112) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n10_15 : BitVec.ofNat 64 (P + 80) ≠ BitVec.ofNat 64 (P + 120) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n11_12 : BitVec.ofNat 64 (P + 88) ≠ BitVec.ofNat 64 (P + 96) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n11_13 : BitVec.ofNat 64 (P + 88) ≠ BitVec.ofNat 64 (P + 104) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n11_14 : BitVec.ofNat 64 (P + 88) ≠ BitVec.ofNat 64 (P + 112) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n11_15 : BitVec.ofNat 64 (P + 88) ≠ BitVec.ofNat 64 (P + 120) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n12_13 : BitVec.ofNat 64 (P + 96) ≠ BitVec.ofNat 64 (P + 104) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n12_14 : BitVec.ofNat 64 (P + 96) ≠ BitVec.ofNat 64 (P + 112) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n12_15 : BitVec.ofNat 64 (P + 96) ≠ BitVec.ofNat 64 (P + 120) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n13_14 : BitVec.ofNat 64 (P + 104) ≠ BitVec.ofNat 64 (P + 112) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n13_15 : BitVec.ofNat 64 (P + 104) ≠ BitVec.ofNat 64 (P + 120) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n14_15 : BitVec.ofNat 64 (P + 112) ≠ BitVec.ofNat 64 (P + 120) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  refine ⟨v, Steps.of_eq hst rfl rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, SymState.regsPreserved (by decide) u _⟩
  · rw [hv]
    simp only [SymState.toState_pc, cbSymG.res]
    rw [E_eval_ite]
    refine pc_branch C _ _ _ ?_ 11 11 95 _ _ rfl rfl
    simp only [CmpOp.eval, E.eval, BinOp.eval, h7, h30, eP128]
    rw [bv_ofNat_ult (by omega) hE, decide_eq_true_eq]
  · rw [hv]; simp only [SymState.toState_getReg, cbSymG.res, RegFile.get, E.eval, BinOp.eval, h7, eP128]
  · rw [hv]; simp only [SymState.toState_getReg, cbSymG.res, RegFile.get, E.eval, BinOp.eval, h28, eY128]
  · rw [hv]; simp only [SymState.toState_getReg, cbSymG.res, RegFile.get, E.eval, BinOp.eval, h29, eQ128]
  · rw [hv]
    simp only [SymState.toState_getReg, cbSymG.res, RegFile.get, E.eval, BinOp.eval, h15, h28, h29,
      BitVec.add_zero, eQ8, eQ16, eQ24, eQ32, eQ40, eQ48, eQ56, eQ64, eQ72, eQ80, eQ88, eQ96, eQ104, eQ112, eQ120, eY8, eY16, eY24, eY32, eY40, eY48, eY56, eY64, eY72, eY80, eY88, eY96, eY104, eY112, eY120, x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14, y15]
  all_goals first
    | (intro b hb
       have m0 : b ≠ BitVec.ofNat 64 P := fun h => by rw [h, bv_ofNat_toNat_of_lt (by omega)] at hb; omega
       have m1 : b ≠ BitVec.ofNat 64 (P + 8) := fun h => by rw [h, bv_ofNat_toNat_of_lt (by omega)] at hb; omega
       have m2 : b ≠ BitVec.ofNat 64 (P + 16) := fun h => by rw [h, bv_ofNat_toNat_of_lt (by omega)] at hb; omega
       have m3 : b ≠ BitVec.ofNat 64 (P + 24) := fun h => by rw [h, bv_ofNat_toNat_of_lt (by omega)] at hb; omega
       have m4 : b ≠ BitVec.ofNat 64 (P + 32) := fun h => by rw [h, bv_ofNat_toNat_of_lt (by omega)] at hb; omega
       have m5 : b ≠ BitVec.ofNat 64 (P + 40) := fun h => by rw [h, bv_ofNat_toNat_of_lt (by omega)] at hb; omega
       have m6 : b ≠ BitVec.ofNat 64 (P + 48) := fun h => by rw [h, bv_ofNat_toNat_of_lt (by omega)] at hb; omega
       have m7 : b ≠ BitVec.ofNat 64 (P + 56) := fun h => by rw [h, bv_ofNat_toNat_of_lt (by omega)] at hb; omega
       have m8 : b ≠ BitVec.ofNat 64 (P + 64) := fun h => by rw [h, bv_ofNat_toNat_of_lt (by omega)] at hb; omega
       have m9 : b ≠ BitVec.ofNat 64 (P + 72) := fun h => by rw [h, bv_ofNat_toNat_of_lt (by omega)] at hb; omega
       have m10 : b ≠ BitVec.ofNat 64 (P + 80) := fun h => by rw [h, bv_ofNat_toNat_of_lt (by omega)] at hb; omega
       have m11 : b ≠ BitVec.ofNat 64 (P + 88) := fun h => by rw [h, bv_ofNat_toNat_of_lt (by omega)] at hb; omega
       have m12 : b ≠ BitVec.ofNat 64 (P + 96) := fun h => by rw [h, bv_ofNat_toNat_of_lt (by omega)] at hb; omega
       have m13 : b ≠ BitVec.ofNat 64 (P + 104) := fun h => by rw [h, bv_ofNat_toNat_of_lt (by omega)] at hb; omega
       have m14 : b ≠ BitVec.ofNat 64 (P + 112) := fun h => by rw [h, bv_ofNat_toNat_of_lt (by omega)] at hb; omega
       have m15 : b ≠ BitVec.ofNat 64 (P + 120) := fun h => by rw [h, bv_ofNat_toNat_of_lt (by omega)] at hb; omega
       rw [hv]
       simp only [SymState.toState_getMem, cbSymG.res, memEval, Addr.eval, E.eval, BinOp.eval, h7,
         BitVec.add_zero, eP8, eP16, eP24, eP32, eP40, eP48, eP56, eP64, eP72, eP80, eP88, eP96, eP104, eP112, eP120, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12, m13, m14, m15, ↓reduceIte])
    | (rw [hv]
       simp only [SymState.toState_getMem, cbSymG.res, memEval, Addr.eval, E.eval, BinOp.eval, h7, h15, h28, h29,
         BitVec.add_zero, eP8, eP16, eP24, eP32, eP40, eP48, eP56, eP64, eP72, eP80, eP88, eP96, eP104, eP112, eP120, eQ8, eQ16, eQ24, eQ32, eQ40, eQ48, eQ56, eQ64, eQ72, eQ80, eQ88, eQ96, eQ104, eQ112, eQ120, eY8, eY16, eY24, eY32, eY40, eY48, eY56, eY64, eY72, eY80, eY88, eY96, eY104, eY112, eY120, n0_1, n0_2, n0_3, n0_4, n0_5, n0_6, n0_7, n0_8, n0_9, n0_10, n0_11, n0_12, n0_13, n0_14, n0_15, n1_2, n1_3, n1_4, n1_5, n1_6, n1_7, n1_8, n1_9, n1_10, n1_11, n1_12, n1_13, n1_14, n1_15, n2_3, n2_4, n2_5, n2_6, n2_7, n2_8, n2_9, n2_10, n2_11, n2_12, n2_13, n2_14, n2_15, n3_4, n3_5, n3_6, n3_7, n3_8, n3_9, n3_10, n3_11, n3_12, n3_13, n3_14, n3_15, n4_5, n4_6, n4_7, n4_8, n4_9, n4_10, n4_11, n4_12, n4_13, n4_14, n4_15, n5_6, n5_7, n5_8, n5_9, n5_10, n5_11, n5_12, n5_13, n5_14, n5_15, n6_7, n6_8, n6_9, n6_10, n6_11, n6_12, n6_13, n6_14, n6_15, n7_8, n7_9, n7_10, n7_11, n7_12, n7_13, n7_14, n7_15, n8_9, n8_10, n8_11, n8_12, n8_13, n8_14, n8_15, n9_10, n9_11, n9_12, n9_13, n9_14, n9_15, n10_11, n10_12, n10_13, n10_14, n10_15, n11_12, n11_13, n11_14, n11_15, n12_13, n12_14, n12_15, n13_14, n13_15, n14_15, n0_1.symm, n0_2.symm, n0_3.symm, n0_4.symm, n0_5.symm, n0_6.symm, n0_7.symm, n0_8.symm, n0_9.symm, n0_10.symm, n0_11.symm, n0_12.symm, n0_13.symm, n0_14.symm, n0_15.symm, n1_2.symm, n1_3.symm, n1_4.symm, n1_5.symm, n1_6.symm, n1_7.symm, n1_8.symm, n1_9.symm, n1_10.symm, n1_11.symm, n1_12.symm, n1_13.symm, n1_14.symm, n1_15.symm, n2_3.symm, n2_4.symm, n2_5.symm, n2_6.symm, n2_7.symm, n2_8.symm, n2_9.symm, n2_10.symm, n2_11.symm, n2_12.symm, n2_13.symm, n2_14.symm, n2_15.symm, n3_4.symm, n3_5.symm, n3_6.symm, n3_7.symm, n3_8.symm, n3_9.symm, n3_10.symm, n3_11.symm, n3_12.symm, n3_13.symm, n3_14.symm, n3_15.symm, n4_5.symm, n4_6.symm, n4_7.symm, n4_8.symm, n4_9.symm, n4_10.symm, n4_11.symm, n4_12.symm, n4_13.symm, n4_14.symm, n4_15.symm, n5_6.symm, n5_7.symm, n5_8.symm, n5_9.symm, n5_10.symm, n5_11.symm, n5_12.symm, n5_13.symm, n5_14.symm, n5_15.symm, n6_7.symm, n6_8.symm, n6_9.symm, n6_10.symm, n6_11.symm, n6_12.symm, n6_13.symm, n6_14.symm, n6_15.symm, n7_8.symm, n7_9.symm, n7_10.symm, n7_11.symm, n7_12.symm, n7_13.symm, n7_14.symm, n7_15.symm, n8_9.symm, n8_10.symm, n8_11.symm, n8_12.symm, n8_13.symm, n8_14.symm, n8_15.symm, n9_10.symm, n9_11.symm, n9_12.symm, n9_13.symm, n9_14.symm, n9_15.symm, n10_11.symm, n10_12.symm, n10_13.symm, n10_14.symm, n10_15.symm, n11_12.symm, n11_13.symm, n11_14.symm, n11_15.symm, n12_13.symm, n12_14.symm, n12_15.symm, n13_14.symm, n13_15.symm, n14_15.symm, ↓reduceIte, x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14, y15])


set_option maxHeartbeats 4000000 in
/-- The inner loop: passes `t .. g - 1` of a row (`g = (n + 15) / 16`, `n` the row's length to the end pointer); the
first `N ≥ n` entries hold `T` (reads and recurrence given for them), the rest of the last pass is unconstrained. -/
theorem cb_inner_loop (P0 Q0 Y0 n N : Nat) (Xf Yf T : Nat → Nat)
    (hPn : P0 + 128 * ((n + 15) / 16) ≤ 2 ^ 24) (hP8 : P0 % 8 = 0) (hQ8 : Q0 % 8 = 0) (hY8 : Y0 % 8 = 0)
    (hQn : Q0 + 8 * N ≤ P0) (hYn : Y0 + 8 * N ≤ P0) (hQ0 : Q0 ≤ P0) (hY0 : Y0 ≤ P0)
    (hQP : Q0 + 128 ≤ P0) (hYP : Y0 + 128 ≤ P0)
    (hnN : n ≤ N) (hNg : N ≤ 16 * ((n + 15) / 16))
    (hrec : ∀ j < N, T j + Yf j = (if j = 0 then 0 else T (j - 1)) + Xf j) :
    ∀ k t (u : MachineState), t + k = (n + 15) / 16 → 1 ≤ k →
      u.pc = C + BitVec.ofNat 64 (4 * 11) →
      u.getReg .x7 = BitVec.ofNat 64 (P0 + 128 * t) → u.getReg .x28 = BitVec.ofNat 64 (Y0 + 128 * t) →
      u.getReg .x29 = BitVec.ofNat 64 (Q0 + 128 * t) → u.getReg .x30 = BitVec.ofNat 64 (P0 + 8 * n) →
      u.getReg .x15 = BitVec.ofNat 64 (if t = 0 then 0 else T (16 * t - 1)) →
      (∀ j' < N, u.getMem (BitVec.ofNat 64 (Q0 + 8 * j')) = BitVec.ofNat 64 (Xf j')) →
      (∀ j' < N, u.getMem (BitVec.ofNat 64 (Y0 + 8 * j')) = BitVec.ofNat 64 (Yf j')) →
      ∃ v, Steps image u (84 * k) (84 * k) v ∧ v.pc = C + BitVec.ofNat 64 (4 * 95) ∧
        (∀ j', 16 * t ≤ j' → j' < N → v.getMem (BitVec.ofNat 64 (P0 + 8 * j')) = BitVec.ofNat 64 (T j')) ∧
        (∀ a : Word, (a.toNat < P0 + 128 * t ∨ P0 + 128 * ((n + 15) / 16) ≤ a.toNat) → v.getMem a = u.getMem a) ∧
        RegsPreserved cbGClob u v := by
  intro k
  induction k with
  | zero => intro t u _ hk; omega
  | succ k ih =>
    intro t u htk _ hpc h7 h28 h29 h30 h15 hX hY
    obtain ⟨v, hst, hpcv, h7v, h28v, h29v, h15v, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9, hm10, hm11, hm12, hm13, hm14, hm15, hmo, hreg⟩ :=
      cb_G hcode u hpc (P0 + 128 * t) (Y0 + 128 * t) (Q0 + 128 * t) (P0 + 8 * n) _
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        h7 h28 h29 h30 h15
    have rX : ∀ m < 16, 16 * t + m < N → u.getMem (BitVec.ofNat 64 (Q0 + 128 * t + 8 * m)) =
        BitVec.ofNat 64 (Xf (16 * t + m)) := fun m _ hm => by
      rw [show Q0 + 128 * t + 8 * m = Q0 + 8 * (16 * t + m) by ring]; exact hX _ hm
    have rY : ∀ m < 16, 16 * t + m < N → u.getMem (BitVec.ofNat 64 (Y0 + 128 * t + 8 * m)) =
        BitVec.ofNat 64 (Yf (16 * t + m)) := fun m _ hm => by
      rw [show Y0 + 128 * t + 8 * m = Y0 + 8 * (16 * t + m) by ring]; exact hY _ hm
    have ht0 : 16 * t < N := by omega
    have s0 : BitVec.ofNat 64 (if t = 0 then 0 else T (16 * t - 1)) + u.getMem (BitVec.ofNat 64 (Q0 + 128 * t)) -
        u.getMem (BitVec.ofNat 64 (Y0 + 128 * t)) = BitVec.ofNat 64 (T (16 * t)) := by
      have e1 := rX 0 (by omega) (by omega); have e2 := rY 0 (by omega) (by omega)
      simp only [Nat.mul_zero, Nat.add_zero] at e1 e2
      rw [e1, e2]; apply bv_acc_step
      have := hrec (16 * t) ht0
      by_cases h : t = 0
      · subst h; simpa using this
      · rw [if_neg (by omega)] at this; rw [if_neg h]; exact this
    have ck : ∀ m, m < 15 → 16 * t + m + 1 < N →
        BitVec.ofNat 64 (T (16 * t + m)) + u.getMem (BitVec.ofNat 64 (Q0 + 128 * t + 8 * (m + 1))) -
          u.getMem (BitVec.ofNat 64 (Y0 + 128 * t + 8 * (m + 1))) = BitVec.ofNat 64 (T (16 * t + m + 1)) := by
      intro m h2 hm
      rw [rX (m + 1) (by omega) (by omega), rY (m + 1) (by omega) (by omega)]; apply bv_acc_step
      have := hrec (16 * t + (m + 1)) (by omega)
      rw [if_neg (by omega), show 16 * t + (m + 1) - 1 = 16 * t + m by omega] at this
      rw [show 16 * t + m + 1 = 16 * t + (m + 1) by omega]; exact this
    have c1 : 16 * t + 1 < N → BitVec.ofNat 64 (T (16 * t)) + u.getMem (BitVec.ofNat 64 (Q0 + 128 * t + 8)) -
        u.getMem (BitVec.ofNat 64 (Y0 + 128 * t + 8)) = BitVec.ofNat 64 (T (16 * t + 1)) := fun h => by
      have := ck 0 (by omega) (by omega); simpa using this
    have c2 : 16 * t + 2 < N → BitVec.ofNat 64 (T (16 * t + 1)) + u.getMem (BitVec.ofNat 64 (Q0 + 128 * t + 16)) -
        u.getMem (BitVec.ofNat 64 (Y0 + 128 * t + 16)) = BitVec.ofNat 64 (T (16 * t + 2)) := fun h => by
      have := ck 1 (by omega) (by omega); simpa using this
    have c3 : 16 * t + 3 < N → BitVec.ofNat 64 (T (16 * t + 2)) + u.getMem (BitVec.ofNat 64 (Q0 + 128 * t + 24)) -
        u.getMem (BitVec.ofNat 64 (Y0 + 128 * t + 24)) = BitVec.ofNat 64 (T (16 * t + 3)) := fun h => by
      have := ck 2 (by omega) (by omega); simpa using this
    have c4 : 16 * t + 4 < N → BitVec.ofNat 64 (T (16 * t + 3)) + u.getMem (BitVec.ofNat 64 (Q0 + 128 * t + 32)) -
        u.getMem (BitVec.ofNat 64 (Y0 + 128 * t + 32)) = BitVec.ofNat 64 (T (16 * t + 4)) := fun h => by
      have := ck 3 (by omega) (by omega); simpa using this
    have c5 : 16 * t + 5 < N → BitVec.ofNat 64 (T (16 * t + 4)) + u.getMem (BitVec.ofNat 64 (Q0 + 128 * t + 40)) -
        u.getMem (BitVec.ofNat 64 (Y0 + 128 * t + 40)) = BitVec.ofNat 64 (T (16 * t + 5)) := fun h => by
      have := ck 4 (by omega) (by omega); simpa using this
    have c6 : 16 * t + 6 < N → BitVec.ofNat 64 (T (16 * t + 5)) + u.getMem (BitVec.ofNat 64 (Q0 + 128 * t + 48)) -
        u.getMem (BitVec.ofNat 64 (Y0 + 128 * t + 48)) = BitVec.ofNat 64 (T (16 * t + 6)) := fun h => by
      have := ck 5 (by omega) (by omega); simpa using this
    have c7 : 16 * t + 7 < N → BitVec.ofNat 64 (T (16 * t + 6)) + u.getMem (BitVec.ofNat 64 (Q0 + 128 * t + 56)) -
        u.getMem (BitVec.ofNat 64 (Y0 + 128 * t + 56)) = BitVec.ofNat 64 (T (16 * t + 7)) := fun h => by
      have := ck 6 (by omega) (by omega); simpa using this
    have c8 : 16 * t + 8 < N → BitVec.ofNat 64 (T (16 * t + 7)) + u.getMem (BitVec.ofNat 64 (Q0 + 128 * t + 64)) -
        u.getMem (BitVec.ofNat 64 (Y0 + 128 * t + 64)) = BitVec.ofNat 64 (T (16 * t + 8)) := fun h => by
      have := ck 7 (by omega) (by omega); simpa using this
    have c9 : 16 * t + 9 < N → BitVec.ofNat 64 (T (16 * t + 8)) + u.getMem (BitVec.ofNat 64 (Q0 + 128 * t + 72)) -
        u.getMem (BitVec.ofNat 64 (Y0 + 128 * t + 72)) = BitVec.ofNat 64 (T (16 * t + 9)) := fun h => by
      have := ck 8 (by omega) (by omega); simpa using this
    have c10 : 16 * t + 10 < N → BitVec.ofNat 64 (T (16 * t + 9)) + u.getMem (BitVec.ofNat 64 (Q0 + 128 * t + 80)) -
        u.getMem (BitVec.ofNat 64 (Y0 + 128 * t + 80)) = BitVec.ofNat 64 (T (16 * t + 10)) := fun h => by
      have := ck 9 (by omega) (by omega); simpa using this
    have c11 : 16 * t + 11 < N → BitVec.ofNat 64 (T (16 * t + 10)) + u.getMem (BitVec.ofNat 64 (Q0 + 128 * t + 88)) -
        u.getMem (BitVec.ofNat 64 (Y0 + 128 * t + 88)) = BitVec.ofNat 64 (T (16 * t + 11)) := fun h => by
      have := ck 10 (by omega) (by omega); simpa using this
    have c12 : 16 * t + 12 < N → BitVec.ofNat 64 (T (16 * t + 11)) + u.getMem (BitVec.ofNat 64 (Q0 + 128 * t + 96)) -
        u.getMem (BitVec.ofNat 64 (Y0 + 128 * t + 96)) = BitVec.ofNat 64 (T (16 * t + 12)) := fun h => by
      have := ck 11 (by omega) (by omega); simpa using this
    have c13 : 16 * t + 13 < N → BitVec.ofNat 64 (T (16 * t + 12)) + u.getMem (BitVec.ofNat 64 (Q0 + 128 * t + 104)) -
        u.getMem (BitVec.ofNat 64 (Y0 + 128 * t + 104)) = BitVec.ofNat 64 (T (16 * t + 13)) := fun h => by
      have := ck 12 (by omega) (by omega); simpa using this
    have c14 : 16 * t + 14 < N → BitVec.ofNat 64 (T (16 * t + 13)) + u.getMem (BitVec.ofNat 64 (Q0 + 128 * t + 112)) -
        u.getMem (BitVec.ofNat 64 (Y0 + 128 * t + 112)) = BitVec.ofNat 64 (T (16 * t + 14)) := fun h => by
      have := ck 13 (by omega) (by omega); simpa using this
    have c15 : 16 * t + 15 < N → BitVec.ofNat 64 (T (16 * t + 14)) + u.getMem (BitVec.ofNat 64 (Q0 + 128 * t + 120)) -
        u.getMem (BitVec.ofNat 64 (Y0 + 128 * t + 120)) = BitVec.ofNat 64 (T (16 * t + 15)) := fun h => by
      have := ck 14 (by omega) (by omega); simpa using this
    have keepR : ∀ a : Word, a.toNat < P0 + 128 * t → v.getMem a = u.getMem a := fun a ha => hmo a (Or.inl ha)
    have keepX : ∀ j' < N, v.getMem (BitVec.ofNat 64 (Q0 + 8 * j')) = BitVec.ofNat 64 (Xf j') := fun j' hj' => by
      rw [keepR _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)]; exact hX j' hj'
    have keepY : ∀ j' < N, v.getMem (BitVec.ofNat 64 (Y0 + 8 * j')) = BitVec.ofNat 64 (Yf j') := fun j' hj' => by
      rw [keepR _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)]; exact hY j' hj'
    have hpass : ∀ j', 16 * t ≤ j' → j' < 16 * t + 16 → j' < N →
        v.getMem (BitVec.ofNat 64 (P0 + 8 * j')) = BitVec.ofNat 64 (T j') := by
      intro j' h1 h2 h3
      obtain ⟨m, rfl⟩ : ∃ m, j' = 16 * t + m := ⟨j' - 16 * t, by omega⟩
      have hm16 : m < 16 := by omega
      interval_cases m
      · rw [show P0 + 8 * (16 * t + 0) = P0 + 128 * t by ring, hm0, s0]; rfl
      · rw [show P0 + 8 * (16 * t + 1) = P0 + 128 * t + 8 by ring, hm1, s0, c1 h3]
      · rw [show P0 + 8 * (16 * t + 2) = P0 + 128 * t + 16 by ring, hm2, s0, c1 (by omega), c2 h3]
      · rw [show P0 + 8 * (16 * t + 3) = P0 + 128 * t + 24 by ring, hm3, s0, c1 (by omega), c2 (by omega), c3 h3]
      · rw [show P0 + 8 * (16 * t + 4) = P0 + 128 * t + 32 by ring, hm4, s0, c1 (by omega), c2 (by omega), c3 (by omega), c4 h3]
      · rw [show P0 + 8 * (16 * t + 5) = P0 + 128 * t + 40 by ring, hm5, s0, c1 (by omega), c2 (by omega), c3 (by omega), c4 (by omega), c5 h3]
      · rw [show P0 + 8 * (16 * t + 6) = P0 + 128 * t + 48 by ring, hm6, s0, c1 (by omega), c2 (by omega), c3 (by omega), c4 (by omega), c5 (by omega), c6 h3]
      · rw [show P0 + 8 * (16 * t + 7) = P0 + 128 * t + 56 by ring, hm7, s0, c1 (by omega), c2 (by omega), c3 (by omega), c4 (by omega), c5 (by omega), c6 (by omega), c7 h3]
      · rw [show P0 + 8 * (16 * t + 8) = P0 + 128 * t + 64 by ring, hm8, s0, c1 (by omega), c2 (by omega), c3 (by omega), c4 (by omega), c5 (by omega), c6 (by omega), c7 (by omega), c8 h3]
      · rw [show P0 + 8 * (16 * t + 9) = P0 + 128 * t + 72 by ring, hm9, s0, c1 (by omega), c2 (by omega), c3 (by omega), c4 (by omega), c5 (by omega), c6 (by omega), c7 (by omega), c8 (by omega), c9 h3]
      · rw [show P0 + 8 * (16 * t + 10) = P0 + 128 * t + 80 by ring, hm10, s0, c1 (by omega), c2 (by omega), c3 (by omega), c4 (by omega), c5 (by omega), c6 (by omega), c7 (by omega), c8 (by omega), c9 (by omega), c10 h3]
      · rw [show P0 + 8 * (16 * t + 11) = P0 + 128 * t + 88 by ring, hm11, s0, c1 (by omega), c2 (by omega), c3 (by omega), c4 (by omega), c5 (by omega), c6 (by omega), c7 (by omega), c8 (by omega), c9 (by omega), c10 (by omega), c11 h3]
      · rw [show P0 + 8 * (16 * t + 12) = P0 + 128 * t + 96 by ring, hm12, s0, c1 (by omega), c2 (by omega), c3 (by omega), c4 (by omega), c5 (by omega), c6 (by omega), c7 (by omega), c8 (by omega), c9 (by omega), c10 (by omega), c11 (by omega), c12 h3]
      · rw [show P0 + 8 * (16 * t + 13) = P0 + 128 * t + 104 by ring, hm13, s0, c1 (by omega), c2 (by omega), c3 (by omega), c4 (by omega), c5 (by omega), c6 (by omega), c7 (by omega), c8 (by omega), c9 (by omega), c10 (by omega), c11 (by omega), c12 (by omega), c13 h3]
      · rw [show P0 + 8 * (16 * t + 14) = P0 + 128 * t + 112 by ring, hm14, s0, c1 (by omega), c2 (by omega), c3 (by omega), c4 (by omega), c5 (by omega), c6 (by omega), c7 (by omega), c8 (by omega), c9 (by omega), c10 (by omega), c11 (by omega), c12 (by omega), c13 (by omega), c14 h3]
      · rw [show P0 + 8 * (16 * t + 15) = P0 + 128 * t + 120 by ring, hm15, s0, c1 (by omega), c2 (by omega), c3 (by omega), c4 (by omega), c5 (by omega), c6 (by omega), c7 (by omega), c8 (by omega), c9 (by omega), c10 (by omega), c11 (by omega), c12 (by omega), c13 (by omega), c14 (by omega), c15 h3]
    by_cases hlast : k = 0
    · subst hlast
      refine ⟨v, Steps.of_eq hst (by omega) (by omega), ?_, ?_, ?_, hreg⟩
      · rw [hpcv, if_neg (by omega)]
      · intro j' h1 h2; exact hpass j' h1 (by omega) h2
      · intro a ha; exact hmo a (by omega)
    · have hpcv' : v.pc = C + BitVec.ofNat 64 (4 * 11) := by rw [hpcv, if_pos (by omega)]
      have hacc : v.getReg .x15 = BitVec.ofNat 64 (if t + 1 = 0 then 0 else T (16 * (t + 1) - 1)) := by
        rw [h15v, if_neg (Nat.succ_ne_zero t), show 16 * (t + 1) - 1 = 16 * t + 15 by omega, s0, c1 (by omega), c2 (by omega), c3 (by omega), c4 (by omega), c5 (by omega), c6 (by omega), c7 (by omega), c8 (by omega), c9 (by omega), c10 (by omega), c11 (by omega), c12 (by omega), c13 (by omega), c14 (by omega), c15 (by omega)]
      obtain ⟨w, hst2, hpcw, hmw, hmow, hregw⟩ := ih (t + 1) v (by omega) (by omega) hpcv'
        (by rw [h7v]; congr 1) (by rw [h28v]; congr 1) (by rw [h29v]; congr 1)
        (by rw [hreg .x30 (by decide), h30]) hacc keepX keepY
      refine ⟨w, Steps.of_eq (hst.trans hst2) (by ring) (by ring), hpcw, ?_, ?_,
        hreg.trans hregw (fun _ h => h) (fun _ h => h)⟩
      · intro j' h1 h2
        by_cases hj : j' < 16 * t + 16
        · rw [hmow _ (Or.inl (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega))]
          exact hpass j' h1 hj h2
        · exact hmw j' (by omega) h2
      · intro a ha
        rw [hmow a (by omega)]
        exact hmo a (by omega)


set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
/-- One pass of the mirror loop (words 97 to 131): sixteen entries copied from `Rs` upward to `D - 8` downward. -/
theorem cb_Mi (u : MachineState) (hpc : u.pc = C + BitVec.ofNat 64 (4 * 97)) (Rs D Tn : Nat)
    (hRD : Rs + 256 ≤ D) (hD : D ≤ 2 ^ 24) (hR8 : Rs % 8 = 0) (hD8 : D % 8 = 0) (hT : Tn < 2 ^ 64)
    (h7 : u.getReg .x7 = BitVec.ofNat 64 Rs) (h28 : u.getReg .x28 = BitVec.ofNat 64 D)
    (h30 : u.getReg .x30 = BitVec.ofNat 64 Tn) :
    ∃ v, Steps image u 35 35 v ∧
      v.pc = (if Tn < D - 128 then C + BitVec.ofNat 64 (4 * 97) else C + BitVec.ofNat 64 (4 * 132)) ∧
      v.getReg .x7 = BitVec.ofNat 64 (Rs + 128) ∧ v.getReg .x28 = BitVec.ofNat 64 (D - 128) ∧
      (∀ k < 16, v.getMem (BitVec.ofNat 64 (D - 8 - 8 * k)) = u.getMem (BitVec.ofNat 64 (Rs + 8 * k))) ∧
      (∀ b : Word, (b.toNat < D - 128 ∨ D ≤ b.toNat) → v.getMem b = u.getMem b) ∧
      RegsPreserved cbMClob u v := by
  have eR8 : BitVec.ofNat 64 Rs + 8#64 = BitVec.ofNat 64 (Rs + 8) := bv_ofNat_add _ _
  have eR16 : BitVec.ofNat 64 Rs + 16#64 = BitVec.ofNat 64 (Rs + 16) := bv_ofNat_add _ _
  have eR24 : BitVec.ofNat 64 Rs + 24#64 = BitVec.ofNat 64 (Rs + 24) := bv_ofNat_add _ _
  have eR32 : BitVec.ofNat 64 Rs + 32#64 = BitVec.ofNat 64 (Rs + 32) := bv_ofNat_add _ _
  have eR40 : BitVec.ofNat 64 Rs + 40#64 = BitVec.ofNat 64 (Rs + 40) := bv_ofNat_add _ _
  have eR48 : BitVec.ofNat 64 Rs + 48#64 = BitVec.ofNat 64 (Rs + 48) := bv_ofNat_add _ _
  have eR56 : BitVec.ofNat 64 Rs + 56#64 = BitVec.ofNat 64 (Rs + 56) := bv_ofNat_add _ _
  have eR64 : BitVec.ofNat 64 Rs + 64#64 = BitVec.ofNat 64 (Rs + 64) := bv_ofNat_add _ _
  have eR72 : BitVec.ofNat 64 Rs + 72#64 = BitVec.ofNat 64 (Rs + 72) := bv_ofNat_add _ _
  have eR80 : BitVec.ofNat 64 Rs + 80#64 = BitVec.ofNat 64 (Rs + 80) := bv_ofNat_add _ _
  have eR88 : BitVec.ofNat 64 Rs + 88#64 = BitVec.ofNat 64 (Rs + 88) := bv_ofNat_add _ _
  have eR96 : BitVec.ofNat 64 Rs + 96#64 = BitVec.ofNat 64 (Rs + 96) := bv_ofNat_add _ _
  have eR104 : BitVec.ofNat 64 Rs + 104#64 = BitVec.ofNat 64 (Rs + 104) := bv_ofNat_add _ _
  have eR112 : BitVec.ofNat 64 Rs + 112#64 = BitVec.ofNat 64 (Rs + 112) := bv_ofNat_add _ _
  have eR120 : BitVec.ofNat 64 Rs + 120#64 = BitVec.ofNat 64 (Rs + 120) := bv_ofNat_add _ _
  have eR128 : BitVec.ofNat 64 Rs + 128#64 = BitVec.ofNat 64 (Rs + 128) := bv_ofNat_add _ _
  have eD8 : BitVec.ofNat 64 D + 18446744073709551608#64 = BitVec.ofNat 64 (D - 8) := by
    rw [show (18446744073709551608#64 : Word) = BitVec.ofNat 64 (2 ^ 64 - 8) by rfl, bv_ofNat_add]
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]; omega
  have eD16 : BitVec.ofNat 64 D + 18446744073709551600#64 = BitVec.ofNat 64 (D - 16) := by
    rw [show (18446744073709551600#64 : Word) = BitVec.ofNat 64 (2 ^ 64 - 16) by rfl, bv_ofNat_add]
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]; omega
  have eD24 : BitVec.ofNat 64 D + 18446744073709551592#64 = BitVec.ofNat 64 (D - 24) := by
    rw [show (18446744073709551592#64 : Word) = BitVec.ofNat 64 (2 ^ 64 - 24) by rfl, bv_ofNat_add]
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]; omega
  have eD32 : BitVec.ofNat 64 D + 18446744073709551584#64 = BitVec.ofNat 64 (D - 32) := by
    rw [show (18446744073709551584#64 : Word) = BitVec.ofNat 64 (2 ^ 64 - 32) by rfl, bv_ofNat_add]
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]; omega
  have eD40 : BitVec.ofNat 64 D + 18446744073709551576#64 = BitVec.ofNat 64 (D - 40) := by
    rw [show (18446744073709551576#64 : Word) = BitVec.ofNat 64 (2 ^ 64 - 40) by rfl, bv_ofNat_add]
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]; omega
  have eD48 : BitVec.ofNat 64 D + 18446744073709551568#64 = BitVec.ofNat 64 (D - 48) := by
    rw [show (18446744073709551568#64 : Word) = BitVec.ofNat 64 (2 ^ 64 - 48) by rfl, bv_ofNat_add]
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]; omega
  have eD56 : BitVec.ofNat 64 D + 18446744073709551560#64 = BitVec.ofNat 64 (D - 56) := by
    rw [show (18446744073709551560#64 : Word) = BitVec.ofNat 64 (2 ^ 64 - 56) by rfl, bv_ofNat_add]
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]; omega
  have eD64 : BitVec.ofNat 64 D + 18446744073709551552#64 = BitVec.ofNat 64 (D - 64) := by
    rw [show (18446744073709551552#64 : Word) = BitVec.ofNat 64 (2 ^ 64 - 64) by rfl, bv_ofNat_add]
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]; omega
  have eD72 : BitVec.ofNat 64 D + 18446744073709551544#64 = BitVec.ofNat 64 (D - 72) := by
    rw [show (18446744073709551544#64 : Word) = BitVec.ofNat 64 (2 ^ 64 - 72) by rfl, bv_ofNat_add]
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]; omega
  have eD80 : BitVec.ofNat 64 D + 18446744073709551536#64 = BitVec.ofNat 64 (D - 80) := by
    rw [show (18446744073709551536#64 : Word) = BitVec.ofNat 64 (2 ^ 64 - 80) by rfl, bv_ofNat_add]
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]; omega
  have eD88 : BitVec.ofNat 64 D + 18446744073709551528#64 = BitVec.ofNat 64 (D - 88) := by
    rw [show (18446744073709551528#64 : Word) = BitVec.ofNat 64 (2 ^ 64 - 88) by rfl, bv_ofNat_add]
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]; omega
  have eD96 : BitVec.ofNat 64 D + 18446744073709551520#64 = BitVec.ofNat 64 (D - 96) := by
    rw [show (18446744073709551520#64 : Word) = BitVec.ofNat 64 (2 ^ 64 - 96) by rfl, bv_ofNat_add]
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]; omega
  have eD104 : BitVec.ofNat 64 D + 18446744073709551512#64 = BitVec.ofNat 64 (D - 104) := by
    rw [show (18446744073709551512#64 : Word) = BitVec.ofNat 64 (2 ^ 64 - 104) by rfl, bv_ofNat_add]
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]; omega
  have eD112 : BitVec.ofNat 64 D + 18446744073709551504#64 = BitVec.ofNat 64 (D - 112) := by
    rw [show (18446744073709551504#64 : Word) = BitVec.ofNat 64 (2 ^ 64 - 112) by rfl, bv_ofNat_add]
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]; omega
  have eD120 : BitVec.ofNat 64 D + 18446744073709551496#64 = BitVec.ofNat 64 (D - 120) := by
    rw [show (18446744073709551496#64 : Word) = BitVec.ofNat 64 (2 ^ 64 - 120) by rfl, bv_ofNat_add]
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]; omega
  have eD128 : BitVec.ofNat 64 D + 18446744073709551488#64 = BitVec.ofNat 64 (D - 128) := by
    rw [show (18446744073709551488#64 : Word) = BitVec.ofNat 64 (2 ^ 64 - 128) by rfl, bv_ofNat_add]
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]; omega
  have hobl : cbSymMi.res.obligs u := by
    simp only [Result.obligs, cbSymMi.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h7, h28,
      BitVec.add_zero, eR8, eR16, eR24, eR32, eR40, eR48, eR56, eR64, eR72, eR80, eR88, eR96, eR104, eR112, eR120, eD8, eD16, eD24, eD32, eD40, eD48, eD56, eD64, eD72, eD80, eD88, eD96, eD104, eD112, eD120, eD128]
    and_intros
    all_goals first
      | (apply accessValid_of_nat <;> simp only [MEMORY_BYTES, BitVec.toNat_ofNat] <;> omega)
      | exact bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have hst := symRun_reloc cbSymMi cbIndepMi (cbCode hcode 97 35 (by decide)) u hpc hobl
  set v := cbSymMi.res.st.toState u (cbSymMi.res.pc.eval u + ((C + BitVec.ofNat 64 (4 * 97)) - 0x1000#64))
    with hv
  have n0_1 : BitVec.ofNat 64 (D - 8) ≠ BitVec.ofNat 64 (D - 16) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n0_2 : BitVec.ofNat 64 (D - 8) ≠ BitVec.ofNat 64 (D - 24) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n0_3 : BitVec.ofNat 64 (D - 8) ≠ BitVec.ofNat 64 (D - 32) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n0_4 : BitVec.ofNat 64 (D - 8) ≠ BitVec.ofNat 64 (D - 40) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n0_5 : BitVec.ofNat 64 (D - 8) ≠ BitVec.ofNat 64 (D - 48) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n0_6 : BitVec.ofNat 64 (D - 8) ≠ BitVec.ofNat 64 (D - 56) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n0_7 : BitVec.ofNat 64 (D - 8) ≠ BitVec.ofNat 64 (D - 64) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n0_8 : BitVec.ofNat 64 (D - 8) ≠ BitVec.ofNat 64 (D - 72) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n0_9 : BitVec.ofNat 64 (D - 8) ≠ BitVec.ofNat 64 (D - 80) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n0_10 : BitVec.ofNat 64 (D - 8) ≠ BitVec.ofNat 64 (D - 88) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n0_11 : BitVec.ofNat 64 (D - 8) ≠ BitVec.ofNat 64 (D - 96) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n0_12 : BitVec.ofNat 64 (D - 8) ≠ BitVec.ofNat 64 (D - 104) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n0_13 : BitVec.ofNat 64 (D - 8) ≠ BitVec.ofNat 64 (D - 112) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n0_14 : BitVec.ofNat 64 (D - 8) ≠ BitVec.ofNat 64 (D - 120) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n0_15 : BitVec.ofNat 64 (D - 8) ≠ BitVec.ofNat 64 (D - 128) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n1_2 : BitVec.ofNat 64 (D - 16) ≠ BitVec.ofNat 64 (D - 24) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n1_3 : BitVec.ofNat 64 (D - 16) ≠ BitVec.ofNat 64 (D - 32) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n1_4 : BitVec.ofNat 64 (D - 16) ≠ BitVec.ofNat 64 (D - 40) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n1_5 : BitVec.ofNat 64 (D - 16) ≠ BitVec.ofNat 64 (D - 48) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n1_6 : BitVec.ofNat 64 (D - 16) ≠ BitVec.ofNat 64 (D - 56) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n1_7 : BitVec.ofNat 64 (D - 16) ≠ BitVec.ofNat 64 (D - 64) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n1_8 : BitVec.ofNat 64 (D - 16) ≠ BitVec.ofNat 64 (D - 72) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n1_9 : BitVec.ofNat 64 (D - 16) ≠ BitVec.ofNat 64 (D - 80) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n1_10 : BitVec.ofNat 64 (D - 16) ≠ BitVec.ofNat 64 (D - 88) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n1_11 : BitVec.ofNat 64 (D - 16) ≠ BitVec.ofNat 64 (D - 96) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n1_12 : BitVec.ofNat 64 (D - 16) ≠ BitVec.ofNat 64 (D - 104) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n1_13 : BitVec.ofNat 64 (D - 16) ≠ BitVec.ofNat 64 (D - 112) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n1_14 : BitVec.ofNat 64 (D - 16) ≠ BitVec.ofNat 64 (D - 120) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n1_15 : BitVec.ofNat 64 (D - 16) ≠ BitVec.ofNat 64 (D - 128) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n2_3 : BitVec.ofNat 64 (D - 24) ≠ BitVec.ofNat 64 (D - 32) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n2_4 : BitVec.ofNat 64 (D - 24) ≠ BitVec.ofNat 64 (D - 40) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n2_5 : BitVec.ofNat 64 (D - 24) ≠ BitVec.ofNat 64 (D - 48) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n2_6 : BitVec.ofNat 64 (D - 24) ≠ BitVec.ofNat 64 (D - 56) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n2_7 : BitVec.ofNat 64 (D - 24) ≠ BitVec.ofNat 64 (D - 64) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n2_8 : BitVec.ofNat 64 (D - 24) ≠ BitVec.ofNat 64 (D - 72) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n2_9 : BitVec.ofNat 64 (D - 24) ≠ BitVec.ofNat 64 (D - 80) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n2_10 : BitVec.ofNat 64 (D - 24) ≠ BitVec.ofNat 64 (D - 88) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n2_11 : BitVec.ofNat 64 (D - 24) ≠ BitVec.ofNat 64 (D - 96) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n2_12 : BitVec.ofNat 64 (D - 24) ≠ BitVec.ofNat 64 (D - 104) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n2_13 : BitVec.ofNat 64 (D - 24) ≠ BitVec.ofNat 64 (D - 112) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n2_14 : BitVec.ofNat 64 (D - 24) ≠ BitVec.ofNat 64 (D - 120) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n2_15 : BitVec.ofNat 64 (D - 24) ≠ BitVec.ofNat 64 (D - 128) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n3_4 : BitVec.ofNat 64 (D - 32) ≠ BitVec.ofNat 64 (D - 40) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n3_5 : BitVec.ofNat 64 (D - 32) ≠ BitVec.ofNat 64 (D - 48) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n3_6 : BitVec.ofNat 64 (D - 32) ≠ BitVec.ofNat 64 (D - 56) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n3_7 : BitVec.ofNat 64 (D - 32) ≠ BitVec.ofNat 64 (D - 64) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n3_8 : BitVec.ofNat 64 (D - 32) ≠ BitVec.ofNat 64 (D - 72) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n3_9 : BitVec.ofNat 64 (D - 32) ≠ BitVec.ofNat 64 (D - 80) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n3_10 : BitVec.ofNat 64 (D - 32) ≠ BitVec.ofNat 64 (D - 88) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n3_11 : BitVec.ofNat 64 (D - 32) ≠ BitVec.ofNat 64 (D - 96) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n3_12 : BitVec.ofNat 64 (D - 32) ≠ BitVec.ofNat 64 (D - 104) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n3_13 : BitVec.ofNat 64 (D - 32) ≠ BitVec.ofNat 64 (D - 112) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n3_14 : BitVec.ofNat 64 (D - 32) ≠ BitVec.ofNat 64 (D - 120) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n3_15 : BitVec.ofNat 64 (D - 32) ≠ BitVec.ofNat 64 (D - 128) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n4_5 : BitVec.ofNat 64 (D - 40) ≠ BitVec.ofNat 64 (D - 48) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n4_6 : BitVec.ofNat 64 (D - 40) ≠ BitVec.ofNat 64 (D - 56) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n4_7 : BitVec.ofNat 64 (D - 40) ≠ BitVec.ofNat 64 (D - 64) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n4_8 : BitVec.ofNat 64 (D - 40) ≠ BitVec.ofNat 64 (D - 72) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n4_9 : BitVec.ofNat 64 (D - 40) ≠ BitVec.ofNat 64 (D - 80) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n4_10 : BitVec.ofNat 64 (D - 40) ≠ BitVec.ofNat 64 (D - 88) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n4_11 : BitVec.ofNat 64 (D - 40) ≠ BitVec.ofNat 64 (D - 96) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n4_12 : BitVec.ofNat 64 (D - 40) ≠ BitVec.ofNat 64 (D - 104) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n4_13 : BitVec.ofNat 64 (D - 40) ≠ BitVec.ofNat 64 (D - 112) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n4_14 : BitVec.ofNat 64 (D - 40) ≠ BitVec.ofNat 64 (D - 120) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n4_15 : BitVec.ofNat 64 (D - 40) ≠ BitVec.ofNat 64 (D - 128) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n5_6 : BitVec.ofNat 64 (D - 48) ≠ BitVec.ofNat 64 (D - 56) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n5_7 : BitVec.ofNat 64 (D - 48) ≠ BitVec.ofNat 64 (D - 64) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n5_8 : BitVec.ofNat 64 (D - 48) ≠ BitVec.ofNat 64 (D - 72) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n5_9 : BitVec.ofNat 64 (D - 48) ≠ BitVec.ofNat 64 (D - 80) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n5_10 : BitVec.ofNat 64 (D - 48) ≠ BitVec.ofNat 64 (D - 88) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n5_11 : BitVec.ofNat 64 (D - 48) ≠ BitVec.ofNat 64 (D - 96) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n5_12 : BitVec.ofNat 64 (D - 48) ≠ BitVec.ofNat 64 (D - 104) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n5_13 : BitVec.ofNat 64 (D - 48) ≠ BitVec.ofNat 64 (D - 112) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n5_14 : BitVec.ofNat 64 (D - 48) ≠ BitVec.ofNat 64 (D - 120) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n5_15 : BitVec.ofNat 64 (D - 48) ≠ BitVec.ofNat 64 (D - 128) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n6_7 : BitVec.ofNat 64 (D - 56) ≠ BitVec.ofNat 64 (D - 64) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n6_8 : BitVec.ofNat 64 (D - 56) ≠ BitVec.ofNat 64 (D - 72) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n6_9 : BitVec.ofNat 64 (D - 56) ≠ BitVec.ofNat 64 (D - 80) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n6_10 : BitVec.ofNat 64 (D - 56) ≠ BitVec.ofNat 64 (D - 88) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n6_11 : BitVec.ofNat 64 (D - 56) ≠ BitVec.ofNat 64 (D - 96) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n6_12 : BitVec.ofNat 64 (D - 56) ≠ BitVec.ofNat 64 (D - 104) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n6_13 : BitVec.ofNat 64 (D - 56) ≠ BitVec.ofNat 64 (D - 112) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n6_14 : BitVec.ofNat 64 (D - 56) ≠ BitVec.ofNat 64 (D - 120) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n6_15 : BitVec.ofNat 64 (D - 56) ≠ BitVec.ofNat 64 (D - 128) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n7_8 : BitVec.ofNat 64 (D - 64) ≠ BitVec.ofNat 64 (D - 72) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n7_9 : BitVec.ofNat 64 (D - 64) ≠ BitVec.ofNat 64 (D - 80) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n7_10 : BitVec.ofNat 64 (D - 64) ≠ BitVec.ofNat 64 (D - 88) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n7_11 : BitVec.ofNat 64 (D - 64) ≠ BitVec.ofNat 64 (D - 96) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n7_12 : BitVec.ofNat 64 (D - 64) ≠ BitVec.ofNat 64 (D - 104) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n7_13 : BitVec.ofNat 64 (D - 64) ≠ BitVec.ofNat 64 (D - 112) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n7_14 : BitVec.ofNat 64 (D - 64) ≠ BitVec.ofNat 64 (D - 120) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n7_15 : BitVec.ofNat 64 (D - 64) ≠ BitVec.ofNat 64 (D - 128) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n8_9 : BitVec.ofNat 64 (D - 72) ≠ BitVec.ofNat 64 (D - 80) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n8_10 : BitVec.ofNat 64 (D - 72) ≠ BitVec.ofNat 64 (D - 88) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n8_11 : BitVec.ofNat 64 (D - 72) ≠ BitVec.ofNat 64 (D - 96) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n8_12 : BitVec.ofNat 64 (D - 72) ≠ BitVec.ofNat 64 (D - 104) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n8_13 : BitVec.ofNat 64 (D - 72) ≠ BitVec.ofNat 64 (D - 112) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n8_14 : BitVec.ofNat 64 (D - 72) ≠ BitVec.ofNat 64 (D - 120) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n8_15 : BitVec.ofNat 64 (D - 72) ≠ BitVec.ofNat 64 (D - 128) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n9_10 : BitVec.ofNat 64 (D - 80) ≠ BitVec.ofNat 64 (D - 88) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n9_11 : BitVec.ofNat 64 (D - 80) ≠ BitVec.ofNat 64 (D - 96) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n9_12 : BitVec.ofNat 64 (D - 80) ≠ BitVec.ofNat 64 (D - 104) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n9_13 : BitVec.ofNat 64 (D - 80) ≠ BitVec.ofNat 64 (D - 112) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n9_14 : BitVec.ofNat 64 (D - 80) ≠ BitVec.ofNat 64 (D - 120) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n9_15 : BitVec.ofNat 64 (D - 80) ≠ BitVec.ofNat 64 (D - 128) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n10_11 : BitVec.ofNat 64 (D - 88) ≠ BitVec.ofNat 64 (D - 96) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n10_12 : BitVec.ofNat 64 (D - 88) ≠ BitVec.ofNat 64 (D - 104) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n10_13 : BitVec.ofNat 64 (D - 88) ≠ BitVec.ofNat 64 (D - 112) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n10_14 : BitVec.ofNat 64 (D - 88) ≠ BitVec.ofNat 64 (D - 120) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n10_15 : BitVec.ofNat 64 (D - 88) ≠ BitVec.ofNat 64 (D - 128) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n11_12 : BitVec.ofNat 64 (D - 96) ≠ BitVec.ofNat 64 (D - 104) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n11_13 : BitVec.ofNat 64 (D - 96) ≠ BitVec.ofNat 64 (D - 112) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n11_14 : BitVec.ofNat 64 (D - 96) ≠ BitVec.ofNat 64 (D - 120) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n11_15 : BitVec.ofNat 64 (D - 96) ≠ BitVec.ofNat 64 (D - 128) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n12_13 : BitVec.ofNat 64 (D - 104) ≠ BitVec.ofNat 64 (D - 112) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n12_14 : BitVec.ofNat 64 (D - 104) ≠ BitVec.ofNat 64 (D - 120) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n12_15 : BitVec.ofNat 64 (D - 104) ≠ BitVec.ofNat 64 (D - 128) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n13_14 : BitVec.ofNat 64 (D - 112) ≠ BitVec.ofNat 64 (D - 120) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n13_15 : BitVec.ofNat 64 (D - 112) ≠ BitVec.ofNat 64 (D - 128) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have n14_15 : BitVec.ofNat 64 (D - 120) ≠ BitVec.ofNat 64 (D - 128) := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have m0 : v.getMem (BitVec.ofNat 64 (D - 8)) = u.getMem (BitVec.ofNat 64 Rs) := by
    rw [hv]
    simp only [SymState.toState_getMem, cbSymMi.res, memEval, Addr.eval, E.eval, BinOp.eval, h7, h28,
      BitVec.add_zero, eR8, eR16, eR24, eR32, eR40, eR48, eR56, eR64, eR72, eR80, eR88, eR96, eR104, eR112, eR120, eD8, eD16, eD24, eD32, eD40, eD48, eD56, eD64, eD72, eD80, eD88, eD96, eD104, eD112, eD120, eD128, n0_1, n0_2, n0_3, n0_4, n0_5, n0_6, n0_7, n0_8, n0_9, n0_10, n0_11, n0_12, n0_13, n0_14, n0_15, n1_2, n1_3, n1_4, n1_5, n1_6, n1_7, n1_8, n1_9, n1_10, n1_11, n1_12, n1_13, n1_14, n1_15, n2_3, n2_4, n2_5, n2_6, n2_7, n2_8, n2_9, n2_10, n2_11, n2_12, n2_13, n2_14, n2_15, n3_4, n3_5, n3_6, n3_7, n3_8, n3_9, n3_10, n3_11, n3_12, n3_13, n3_14, n3_15, n4_5, n4_6, n4_7, n4_8, n4_9, n4_10, n4_11, n4_12, n4_13, n4_14, n4_15, n5_6, n5_7, n5_8, n5_9, n5_10, n5_11, n5_12, n5_13, n5_14, n5_15, n6_7, n6_8, n6_9, n6_10, n6_11, n6_12, n6_13, n6_14, n6_15, n7_8, n7_9, n7_10, n7_11, n7_12, n7_13, n7_14, n7_15, n8_9, n8_10, n8_11, n8_12, n8_13, n8_14, n8_15, n9_10, n9_11, n9_12, n9_13, n9_14, n9_15, n10_11, n10_12, n10_13, n10_14, n10_15, n11_12, n11_13, n11_14, n11_15, n12_13, n12_14, n12_15, n13_14, n13_15, n14_15, n0_1.symm, n0_2.symm, n0_3.symm, n0_4.symm, n0_5.symm, n0_6.symm, n0_7.symm, n0_8.symm, n0_9.symm, n0_10.symm, n0_11.symm, n0_12.symm, n0_13.symm, n0_14.symm, n0_15.symm, n1_2.symm, n1_3.symm, n1_4.symm, n1_5.symm, n1_6.symm, n1_7.symm, n1_8.symm, n1_9.symm, n1_10.symm, n1_11.symm, n1_12.symm, n1_13.symm, n1_14.symm, n1_15.symm, n2_3.symm, n2_4.symm, n2_5.symm, n2_6.symm, n2_7.symm, n2_8.symm, n2_9.symm, n2_10.symm, n2_11.symm, n2_12.symm, n2_13.symm, n2_14.symm, n2_15.symm, n3_4.symm, n3_5.symm, n3_6.symm, n3_7.symm, n3_8.symm, n3_9.symm, n3_10.symm, n3_11.symm, n3_12.symm, n3_13.symm, n3_14.symm, n3_15.symm, n4_5.symm, n4_6.symm, n4_7.symm, n4_8.symm, n4_9.symm, n4_10.symm, n4_11.symm, n4_12.symm, n4_13.symm, n4_14.symm, n4_15.symm, n5_6.symm, n5_7.symm, n5_8.symm, n5_9.symm, n5_10.symm, n5_11.symm, n5_12.symm, n5_13.symm, n5_14.symm, n5_15.symm, n6_7.symm, n6_8.symm, n6_9.symm, n6_10.symm, n6_11.symm, n6_12.symm, n6_13.symm, n6_14.symm, n6_15.symm, n7_8.symm, n7_9.symm, n7_10.symm, n7_11.symm, n7_12.symm, n7_13.symm, n7_14.symm, n7_15.symm, n8_9.symm, n8_10.symm, n8_11.symm, n8_12.symm, n8_13.symm, n8_14.symm, n8_15.symm, n9_10.symm, n9_11.symm, n9_12.symm, n9_13.symm, n9_14.symm, n9_15.symm, n10_11.symm, n10_12.symm, n10_13.symm, n10_14.symm, n10_15.symm, n11_12.symm, n11_13.symm, n11_14.symm, n11_15.symm, n12_13.symm, n12_14.symm, n12_15.symm, n13_14.symm, n13_15.symm, n14_15.symm, ↓reduceIte]
  have m1 : v.getMem (BitVec.ofNat 64 (D - 16)) = u.getMem (BitVec.ofNat 64 (Rs + 8)) := by
    rw [hv]
    simp only [SymState.toState_getMem, cbSymMi.res, memEval, Addr.eval, E.eval, BinOp.eval, h7, h28,
      BitVec.add_zero, eR8, eR16, eR24, eR32, eR40, eR48, eR56, eR64, eR72, eR80, eR88, eR96, eR104, eR112, eR120, eD8, eD16, eD24, eD32, eD40, eD48, eD56, eD64, eD72, eD80, eD88, eD96, eD104, eD112, eD120, eD128, n0_1, n0_2, n0_3, n0_4, n0_5, n0_6, n0_7, n0_8, n0_9, n0_10, n0_11, n0_12, n0_13, n0_14, n0_15, n1_2, n1_3, n1_4, n1_5, n1_6, n1_7, n1_8, n1_9, n1_10, n1_11, n1_12, n1_13, n1_14, n1_15, n2_3, n2_4, n2_5, n2_6, n2_7, n2_8, n2_9, n2_10, n2_11, n2_12, n2_13, n2_14, n2_15, n3_4, n3_5, n3_6, n3_7, n3_8, n3_9, n3_10, n3_11, n3_12, n3_13, n3_14, n3_15, n4_5, n4_6, n4_7, n4_8, n4_9, n4_10, n4_11, n4_12, n4_13, n4_14, n4_15, n5_6, n5_7, n5_8, n5_9, n5_10, n5_11, n5_12, n5_13, n5_14, n5_15, n6_7, n6_8, n6_9, n6_10, n6_11, n6_12, n6_13, n6_14, n6_15, n7_8, n7_9, n7_10, n7_11, n7_12, n7_13, n7_14, n7_15, n8_9, n8_10, n8_11, n8_12, n8_13, n8_14, n8_15, n9_10, n9_11, n9_12, n9_13, n9_14, n9_15, n10_11, n10_12, n10_13, n10_14, n10_15, n11_12, n11_13, n11_14, n11_15, n12_13, n12_14, n12_15, n13_14, n13_15, n14_15, n0_1.symm, n0_2.symm, n0_3.symm, n0_4.symm, n0_5.symm, n0_6.symm, n0_7.symm, n0_8.symm, n0_9.symm, n0_10.symm, n0_11.symm, n0_12.symm, n0_13.symm, n0_14.symm, n0_15.symm, n1_2.symm, n1_3.symm, n1_4.symm, n1_5.symm, n1_6.symm, n1_7.symm, n1_8.symm, n1_9.symm, n1_10.symm, n1_11.symm, n1_12.symm, n1_13.symm, n1_14.symm, n1_15.symm, n2_3.symm, n2_4.symm, n2_5.symm, n2_6.symm, n2_7.symm, n2_8.symm, n2_9.symm, n2_10.symm, n2_11.symm, n2_12.symm, n2_13.symm, n2_14.symm, n2_15.symm, n3_4.symm, n3_5.symm, n3_6.symm, n3_7.symm, n3_8.symm, n3_9.symm, n3_10.symm, n3_11.symm, n3_12.symm, n3_13.symm, n3_14.symm, n3_15.symm, n4_5.symm, n4_6.symm, n4_7.symm, n4_8.symm, n4_9.symm, n4_10.symm, n4_11.symm, n4_12.symm, n4_13.symm, n4_14.symm, n4_15.symm, n5_6.symm, n5_7.symm, n5_8.symm, n5_9.symm, n5_10.symm, n5_11.symm, n5_12.symm, n5_13.symm, n5_14.symm, n5_15.symm, n6_7.symm, n6_8.symm, n6_9.symm, n6_10.symm, n6_11.symm, n6_12.symm, n6_13.symm, n6_14.symm, n6_15.symm, n7_8.symm, n7_9.symm, n7_10.symm, n7_11.symm, n7_12.symm, n7_13.symm, n7_14.symm, n7_15.symm, n8_9.symm, n8_10.symm, n8_11.symm, n8_12.symm, n8_13.symm, n8_14.symm, n8_15.symm, n9_10.symm, n9_11.symm, n9_12.symm, n9_13.symm, n9_14.symm, n9_15.symm, n10_11.symm, n10_12.symm, n10_13.symm, n10_14.symm, n10_15.symm, n11_12.symm, n11_13.symm, n11_14.symm, n11_15.symm, n12_13.symm, n12_14.symm, n12_15.symm, n13_14.symm, n13_15.symm, n14_15.symm, ↓reduceIte]
  have m2 : v.getMem (BitVec.ofNat 64 (D - 24)) = u.getMem (BitVec.ofNat 64 (Rs + 16)) := by
    rw [hv]
    simp only [SymState.toState_getMem, cbSymMi.res, memEval, Addr.eval, E.eval, BinOp.eval, h7, h28,
      BitVec.add_zero, eR8, eR16, eR24, eR32, eR40, eR48, eR56, eR64, eR72, eR80, eR88, eR96, eR104, eR112, eR120, eD8, eD16, eD24, eD32, eD40, eD48, eD56, eD64, eD72, eD80, eD88, eD96, eD104, eD112, eD120, eD128, n0_1, n0_2, n0_3, n0_4, n0_5, n0_6, n0_7, n0_8, n0_9, n0_10, n0_11, n0_12, n0_13, n0_14, n0_15, n1_2, n1_3, n1_4, n1_5, n1_6, n1_7, n1_8, n1_9, n1_10, n1_11, n1_12, n1_13, n1_14, n1_15, n2_3, n2_4, n2_5, n2_6, n2_7, n2_8, n2_9, n2_10, n2_11, n2_12, n2_13, n2_14, n2_15, n3_4, n3_5, n3_6, n3_7, n3_8, n3_9, n3_10, n3_11, n3_12, n3_13, n3_14, n3_15, n4_5, n4_6, n4_7, n4_8, n4_9, n4_10, n4_11, n4_12, n4_13, n4_14, n4_15, n5_6, n5_7, n5_8, n5_9, n5_10, n5_11, n5_12, n5_13, n5_14, n5_15, n6_7, n6_8, n6_9, n6_10, n6_11, n6_12, n6_13, n6_14, n6_15, n7_8, n7_9, n7_10, n7_11, n7_12, n7_13, n7_14, n7_15, n8_9, n8_10, n8_11, n8_12, n8_13, n8_14, n8_15, n9_10, n9_11, n9_12, n9_13, n9_14, n9_15, n10_11, n10_12, n10_13, n10_14, n10_15, n11_12, n11_13, n11_14, n11_15, n12_13, n12_14, n12_15, n13_14, n13_15, n14_15, n0_1.symm, n0_2.symm, n0_3.symm, n0_4.symm, n0_5.symm, n0_6.symm, n0_7.symm, n0_8.symm, n0_9.symm, n0_10.symm, n0_11.symm, n0_12.symm, n0_13.symm, n0_14.symm, n0_15.symm, n1_2.symm, n1_3.symm, n1_4.symm, n1_5.symm, n1_6.symm, n1_7.symm, n1_8.symm, n1_9.symm, n1_10.symm, n1_11.symm, n1_12.symm, n1_13.symm, n1_14.symm, n1_15.symm, n2_3.symm, n2_4.symm, n2_5.symm, n2_6.symm, n2_7.symm, n2_8.symm, n2_9.symm, n2_10.symm, n2_11.symm, n2_12.symm, n2_13.symm, n2_14.symm, n2_15.symm, n3_4.symm, n3_5.symm, n3_6.symm, n3_7.symm, n3_8.symm, n3_9.symm, n3_10.symm, n3_11.symm, n3_12.symm, n3_13.symm, n3_14.symm, n3_15.symm, n4_5.symm, n4_6.symm, n4_7.symm, n4_8.symm, n4_9.symm, n4_10.symm, n4_11.symm, n4_12.symm, n4_13.symm, n4_14.symm, n4_15.symm, n5_6.symm, n5_7.symm, n5_8.symm, n5_9.symm, n5_10.symm, n5_11.symm, n5_12.symm, n5_13.symm, n5_14.symm, n5_15.symm, n6_7.symm, n6_8.symm, n6_9.symm, n6_10.symm, n6_11.symm, n6_12.symm, n6_13.symm, n6_14.symm, n6_15.symm, n7_8.symm, n7_9.symm, n7_10.symm, n7_11.symm, n7_12.symm, n7_13.symm, n7_14.symm, n7_15.symm, n8_9.symm, n8_10.symm, n8_11.symm, n8_12.symm, n8_13.symm, n8_14.symm, n8_15.symm, n9_10.symm, n9_11.symm, n9_12.symm, n9_13.symm, n9_14.symm, n9_15.symm, n10_11.symm, n10_12.symm, n10_13.symm, n10_14.symm, n10_15.symm, n11_12.symm, n11_13.symm, n11_14.symm, n11_15.symm, n12_13.symm, n12_14.symm, n12_15.symm, n13_14.symm, n13_15.symm, n14_15.symm, ↓reduceIte]
  have m3 : v.getMem (BitVec.ofNat 64 (D - 32)) = u.getMem (BitVec.ofNat 64 (Rs + 24)) := by
    rw [hv]
    simp only [SymState.toState_getMem, cbSymMi.res, memEval, Addr.eval, E.eval, BinOp.eval, h7, h28,
      BitVec.add_zero, eR8, eR16, eR24, eR32, eR40, eR48, eR56, eR64, eR72, eR80, eR88, eR96, eR104, eR112, eR120, eD8, eD16, eD24, eD32, eD40, eD48, eD56, eD64, eD72, eD80, eD88, eD96, eD104, eD112, eD120, eD128, n0_1, n0_2, n0_3, n0_4, n0_5, n0_6, n0_7, n0_8, n0_9, n0_10, n0_11, n0_12, n0_13, n0_14, n0_15, n1_2, n1_3, n1_4, n1_5, n1_6, n1_7, n1_8, n1_9, n1_10, n1_11, n1_12, n1_13, n1_14, n1_15, n2_3, n2_4, n2_5, n2_6, n2_7, n2_8, n2_9, n2_10, n2_11, n2_12, n2_13, n2_14, n2_15, n3_4, n3_5, n3_6, n3_7, n3_8, n3_9, n3_10, n3_11, n3_12, n3_13, n3_14, n3_15, n4_5, n4_6, n4_7, n4_8, n4_9, n4_10, n4_11, n4_12, n4_13, n4_14, n4_15, n5_6, n5_7, n5_8, n5_9, n5_10, n5_11, n5_12, n5_13, n5_14, n5_15, n6_7, n6_8, n6_9, n6_10, n6_11, n6_12, n6_13, n6_14, n6_15, n7_8, n7_9, n7_10, n7_11, n7_12, n7_13, n7_14, n7_15, n8_9, n8_10, n8_11, n8_12, n8_13, n8_14, n8_15, n9_10, n9_11, n9_12, n9_13, n9_14, n9_15, n10_11, n10_12, n10_13, n10_14, n10_15, n11_12, n11_13, n11_14, n11_15, n12_13, n12_14, n12_15, n13_14, n13_15, n14_15, n0_1.symm, n0_2.symm, n0_3.symm, n0_4.symm, n0_5.symm, n0_6.symm, n0_7.symm, n0_8.symm, n0_9.symm, n0_10.symm, n0_11.symm, n0_12.symm, n0_13.symm, n0_14.symm, n0_15.symm, n1_2.symm, n1_3.symm, n1_4.symm, n1_5.symm, n1_6.symm, n1_7.symm, n1_8.symm, n1_9.symm, n1_10.symm, n1_11.symm, n1_12.symm, n1_13.symm, n1_14.symm, n1_15.symm, n2_3.symm, n2_4.symm, n2_5.symm, n2_6.symm, n2_7.symm, n2_8.symm, n2_9.symm, n2_10.symm, n2_11.symm, n2_12.symm, n2_13.symm, n2_14.symm, n2_15.symm, n3_4.symm, n3_5.symm, n3_6.symm, n3_7.symm, n3_8.symm, n3_9.symm, n3_10.symm, n3_11.symm, n3_12.symm, n3_13.symm, n3_14.symm, n3_15.symm, n4_5.symm, n4_6.symm, n4_7.symm, n4_8.symm, n4_9.symm, n4_10.symm, n4_11.symm, n4_12.symm, n4_13.symm, n4_14.symm, n4_15.symm, n5_6.symm, n5_7.symm, n5_8.symm, n5_9.symm, n5_10.symm, n5_11.symm, n5_12.symm, n5_13.symm, n5_14.symm, n5_15.symm, n6_7.symm, n6_8.symm, n6_9.symm, n6_10.symm, n6_11.symm, n6_12.symm, n6_13.symm, n6_14.symm, n6_15.symm, n7_8.symm, n7_9.symm, n7_10.symm, n7_11.symm, n7_12.symm, n7_13.symm, n7_14.symm, n7_15.symm, n8_9.symm, n8_10.symm, n8_11.symm, n8_12.symm, n8_13.symm, n8_14.symm, n8_15.symm, n9_10.symm, n9_11.symm, n9_12.symm, n9_13.symm, n9_14.symm, n9_15.symm, n10_11.symm, n10_12.symm, n10_13.symm, n10_14.symm, n10_15.symm, n11_12.symm, n11_13.symm, n11_14.symm, n11_15.symm, n12_13.symm, n12_14.symm, n12_15.symm, n13_14.symm, n13_15.symm, n14_15.symm, ↓reduceIte]
  have m4 : v.getMem (BitVec.ofNat 64 (D - 40)) = u.getMem (BitVec.ofNat 64 (Rs + 32)) := by
    rw [hv]
    simp only [SymState.toState_getMem, cbSymMi.res, memEval, Addr.eval, E.eval, BinOp.eval, h7, h28,
      BitVec.add_zero, eR8, eR16, eR24, eR32, eR40, eR48, eR56, eR64, eR72, eR80, eR88, eR96, eR104, eR112, eR120, eD8, eD16, eD24, eD32, eD40, eD48, eD56, eD64, eD72, eD80, eD88, eD96, eD104, eD112, eD120, eD128, n0_1, n0_2, n0_3, n0_4, n0_5, n0_6, n0_7, n0_8, n0_9, n0_10, n0_11, n0_12, n0_13, n0_14, n0_15, n1_2, n1_3, n1_4, n1_5, n1_6, n1_7, n1_8, n1_9, n1_10, n1_11, n1_12, n1_13, n1_14, n1_15, n2_3, n2_4, n2_5, n2_6, n2_7, n2_8, n2_9, n2_10, n2_11, n2_12, n2_13, n2_14, n2_15, n3_4, n3_5, n3_6, n3_7, n3_8, n3_9, n3_10, n3_11, n3_12, n3_13, n3_14, n3_15, n4_5, n4_6, n4_7, n4_8, n4_9, n4_10, n4_11, n4_12, n4_13, n4_14, n4_15, n5_6, n5_7, n5_8, n5_9, n5_10, n5_11, n5_12, n5_13, n5_14, n5_15, n6_7, n6_8, n6_9, n6_10, n6_11, n6_12, n6_13, n6_14, n6_15, n7_8, n7_9, n7_10, n7_11, n7_12, n7_13, n7_14, n7_15, n8_9, n8_10, n8_11, n8_12, n8_13, n8_14, n8_15, n9_10, n9_11, n9_12, n9_13, n9_14, n9_15, n10_11, n10_12, n10_13, n10_14, n10_15, n11_12, n11_13, n11_14, n11_15, n12_13, n12_14, n12_15, n13_14, n13_15, n14_15, n0_1.symm, n0_2.symm, n0_3.symm, n0_4.symm, n0_5.symm, n0_6.symm, n0_7.symm, n0_8.symm, n0_9.symm, n0_10.symm, n0_11.symm, n0_12.symm, n0_13.symm, n0_14.symm, n0_15.symm, n1_2.symm, n1_3.symm, n1_4.symm, n1_5.symm, n1_6.symm, n1_7.symm, n1_8.symm, n1_9.symm, n1_10.symm, n1_11.symm, n1_12.symm, n1_13.symm, n1_14.symm, n1_15.symm, n2_3.symm, n2_4.symm, n2_5.symm, n2_6.symm, n2_7.symm, n2_8.symm, n2_9.symm, n2_10.symm, n2_11.symm, n2_12.symm, n2_13.symm, n2_14.symm, n2_15.symm, n3_4.symm, n3_5.symm, n3_6.symm, n3_7.symm, n3_8.symm, n3_9.symm, n3_10.symm, n3_11.symm, n3_12.symm, n3_13.symm, n3_14.symm, n3_15.symm, n4_5.symm, n4_6.symm, n4_7.symm, n4_8.symm, n4_9.symm, n4_10.symm, n4_11.symm, n4_12.symm, n4_13.symm, n4_14.symm, n4_15.symm, n5_6.symm, n5_7.symm, n5_8.symm, n5_9.symm, n5_10.symm, n5_11.symm, n5_12.symm, n5_13.symm, n5_14.symm, n5_15.symm, n6_7.symm, n6_8.symm, n6_9.symm, n6_10.symm, n6_11.symm, n6_12.symm, n6_13.symm, n6_14.symm, n6_15.symm, n7_8.symm, n7_9.symm, n7_10.symm, n7_11.symm, n7_12.symm, n7_13.symm, n7_14.symm, n7_15.symm, n8_9.symm, n8_10.symm, n8_11.symm, n8_12.symm, n8_13.symm, n8_14.symm, n8_15.symm, n9_10.symm, n9_11.symm, n9_12.symm, n9_13.symm, n9_14.symm, n9_15.symm, n10_11.symm, n10_12.symm, n10_13.symm, n10_14.symm, n10_15.symm, n11_12.symm, n11_13.symm, n11_14.symm, n11_15.symm, n12_13.symm, n12_14.symm, n12_15.symm, n13_14.symm, n13_15.symm, n14_15.symm, ↓reduceIte]
  have m5 : v.getMem (BitVec.ofNat 64 (D - 48)) = u.getMem (BitVec.ofNat 64 (Rs + 40)) := by
    rw [hv]
    simp only [SymState.toState_getMem, cbSymMi.res, memEval, Addr.eval, E.eval, BinOp.eval, h7, h28,
      BitVec.add_zero, eR8, eR16, eR24, eR32, eR40, eR48, eR56, eR64, eR72, eR80, eR88, eR96, eR104, eR112, eR120, eD8, eD16, eD24, eD32, eD40, eD48, eD56, eD64, eD72, eD80, eD88, eD96, eD104, eD112, eD120, eD128, n0_1, n0_2, n0_3, n0_4, n0_5, n0_6, n0_7, n0_8, n0_9, n0_10, n0_11, n0_12, n0_13, n0_14, n0_15, n1_2, n1_3, n1_4, n1_5, n1_6, n1_7, n1_8, n1_9, n1_10, n1_11, n1_12, n1_13, n1_14, n1_15, n2_3, n2_4, n2_5, n2_6, n2_7, n2_8, n2_9, n2_10, n2_11, n2_12, n2_13, n2_14, n2_15, n3_4, n3_5, n3_6, n3_7, n3_8, n3_9, n3_10, n3_11, n3_12, n3_13, n3_14, n3_15, n4_5, n4_6, n4_7, n4_8, n4_9, n4_10, n4_11, n4_12, n4_13, n4_14, n4_15, n5_6, n5_7, n5_8, n5_9, n5_10, n5_11, n5_12, n5_13, n5_14, n5_15, n6_7, n6_8, n6_9, n6_10, n6_11, n6_12, n6_13, n6_14, n6_15, n7_8, n7_9, n7_10, n7_11, n7_12, n7_13, n7_14, n7_15, n8_9, n8_10, n8_11, n8_12, n8_13, n8_14, n8_15, n9_10, n9_11, n9_12, n9_13, n9_14, n9_15, n10_11, n10_12, n10_13, n10_14, n10_15, n11_12, n11_13, n11_14, n11_15, n12_13, n12_14, n12_15, n13_14, n13_15, n14_15, n0_1.symm, n0_2.symm, n0_3.symm, n0_4.symm, n0_5.symm, n0_6.symm, n0_7.symm, n0_8.symm, n0_9.symm, n0_10.symm, n0_11.symm, n0_12.symm, n0_13.symm, n0_14.symm, n0_15.symm, n1_2.symm, n1_3.symm, n1_4.symm, n1_5.symm, n1_6.symm, n1_7.symm, n1_8.symm, n1_9.symm, n1_10.symm, n1_11.symm, n1_12.symm, n1_13.symm, n1_14.symm, n1_15.symm, n2_3.symm, n2_4.symm, n2_5.symm, n2_6.symm, n2_7.symm, n2_8.symm, n2_9.symm, n2_10.symm, n2_11.symm, n2_12.symm, n2_13.symm, n2_14.symm, n2_15.symm, n3_4.symm, n3_5.symm, n3_6.symm, n3_7.symm, n3_8.symm, n3_9.symm, n3_10.symm, n3_11.symm, n3_12.symm, n3_13.symm, n3_14.symm, n3_15.symm, n4_5.symm, n4_6.symm, n4_7.symm, n4_8.symm, n4_9.symm, n4_10.symm, n4_11.symm, n4_12.symm, n4_13.symm, n4_14.symm, n4_15.symm, n5_6.symm, n5_7.symm, n5_8.symm, n5_9.symm, n5_10.symm, n5_11.symm, n5_12.symm, n5_13.symm, n5_14.symm, n5_15.symm, n6_7.symm, n6_8.symm, n6_9.symm, n6_10.symm, n6_11.symm, n6_12.symm, n6_13.symm, n6_14.symm, n6_15.symm, n7_8.symm, n7_9.symm, n7_10.symm, n7_11.symm, n7_12.symm, n7_13.symm, n7_14.symm, n7_15.symm, n8_9.symm, n8_10.symm, n8_11.symm, n8_12.symm, n8_13.symm, n8_14.symm, n8_15.symm, n9_10.symm, n9_11.symm, n9_12.symm, n9_13.symm, n9_14.symm, n9_15.symm, n10_11.symm, n10_12.symm, n10_13.symm, n10_14.symm, n10_15.symm, n11_12.symm, n11_13.symm, n11_14.symm, n11_15.symm, n12_13.symm, n12_14.symm, n12_15.symm, n13_14.symm, n13_15.symm, n14_15.symm, ↓reduceIte]
  have m6 : v.getMem (BitVec.ofNat 64 (D - 56)) = u.getMem (BitVec.ofNat 64 (Rs + 48)) := by
    rw [hv]
    simp only [SymState.toState_getMem, cbSymMi.res, memEval, Addr.eval, E.eval, BinOp.eval, h7, h28,
      BitVec.add_zero, eR8, eR16, eR24, eR32, eR40, eR48, eR56, eR64, eR72, eR80, eR88, eR96, eR104, eR112, eR120, eD8, eD16, eD24, eD32, eD40, eD48, eD56, eD64, eD72, eD80, eD88, eD96, eD104, eD112, eD120, eD128, n0_1, n0_2, n0_3, n0_4, n0_5, n0_6, n0_7, n0_8, n0_9, n0_10, n0_11, n0_12, n0_13, n0_14, n0_15, n1_2, n1_3, n1_4, n1_5, n1_6, n1_7, n1_8, n1_9, n1_10, n1_11, n1_12, n1_13, n1_14, n1_15, n2_3, n2_4, n2_5, n2_6, n2_7, n2_8, n2_9, n2_10, n2_11, n2_12, n2_13, n2_14, n2_15, n3_4, n3_5, n3_6, n3_7, n3_8, n3_9, n3_10, n3_11, n3_12, n3_13, n3_14, n3_15, n4_5, n4_6, n4_7, n4_8, n4_9, n4_10, n4_11, n4_12, n4_13, n4_14, n4_15, n5_6, n5_7, n5_8, n5_9, n5_10, n5_11, n5_12, n5_13, n5_14, n5_15, n6_7, n6_8, n6_9, n6_10, n6_11, n6_12, n6_13, n6_14, n6_15, n7_8, n7_9, n7_10, n7_11, n7_12, n7_13, n7_14, n7_15, n8_9, n8_10, n8_11, n8_12, n8_13, n8_14, n8_15, n9_10, n9_11, n9_12, n9_13, n9_14, n9_15, n10_11, n10_12, n10_13, n10_14, n10_15, n11_12, n11_13, n11_14, n11_15, n12_13, n12_14, n12_15, n13_14, n13_15, n14_15, n0_1.symm, n0_2.symm, n0_3.symm, n0_4.symm, n0_5.symm, n0_6.symm, n0_7.symm, n0_8.symm, n0_9.symm, n0_10.symm, n0_11.symm, n0_12.symm, n0_13.symm, n0_14.symm, n0_15.symm, n1_2.symm, n1_3.symm, n1_4.symm, n1_5.symm, n1_6.symm, n1_7.symm, n1_8.symm, n1_9.symm, n1_10.symm, n1_11.symm, n1_12.symm, n1_13.symm, n1_14.symm, n1_15.symm, n2_3.symm, n2_4.symm, n2_5.symm, n2_6.symm, n2_7.symm, n2_8.symm, n2_9.symm, n2_10.symm, n2_11.symm, n2_12.symm, n2_13.symm, n2_14.symm, n2_15.symm, n3_4.symm, n3_5.symm, n3_6.symm, n3_7.symm, n3_8.symm, n3_9.symm, n3_10.symm, n3_11.symm, n3_12.symm, n3_13.symm, n3_14.symm, n3_15.symm, n4_5.symm, n4_6.symm, n4_7.symm, n4_8.symm, n4_9.symm, n4_10.symm, n4_11.symm, n4_12.symm, n4_13.symm, n4_14.symm, n4_15.symm, n5_6.symm, n5_7.symm, n5_8.symm, n5_9.symm, n5_10.symm, n5_11.symm, n5_12.symm, n5_13.symm, n5_14.symm, n5_15.symm, n6_7.symm, n6_8.symm, n6_9.symm, n6_10.symm, n6_11.symm, n6_12.symm, n6_13.symm, n6_14.symm, n6_15.symm, n7_8.symm, n7_9.symm, n7_10.symm, n7_11.symm, n7_12.symm, n7_13.symm, n7_14.symm, n7_15.symm, n8_9.symm, n8_10.symm, n8_11.symm, n8_12.symm, n8_13.symm, n8_14.symm, n8_15.symm, n9_10.symm, n9_11.symm, n9_12.symm, n9_13.symm, n9_14.symm, n9_15.symm, n10_11.symm, n10_12.symm, n10_13.symm, n10_14.symm, n10_15.symm, n11_12.symm, n11_13.symm, n11_14.symm, n11_15.symm, n12_13.symm, n12_14.symm, n12_15.symm, n13_14.symm, n13_15.symm, n14_15.symm, ↓reduceIte]
  have m7 : v.getMem (BitVec.ofNat 64 (D - 64)) = u.getMem (BitVec.ofNat 64 (Rs + 56)) := by
    rw [hv]
    simp only [SymState.toState_getMem, cbSymMi.res, memEval, Addr.eval, E.eval, BinOp.eval, h7, h28,
      BitVec.add_zero, eR8, eR16, eR24, eR32, eR40, eR48, eR56, eR64, eR72, eR80, eR88, eR96, eR104, eR112, eR120, eD8, eD16, eD24, eD32, eD40, eD48, eD56, eD64, eD72, eD80, eD88, eD96, eD104, eD112, eD120, eD128, n0_1, n0_2, n0_3, n0_4, n0_5, n0_6, n0_7, n0_8, n0_9, n0_10, n0_11, n0_12, n0_13, n0_14, n0_15, n1_2, n1_3, n1_4, n1_5, n1_6, n1_7, n1_8, n1_9, n1_10, n1_11, n1_12, n1_13, n1_14, n1_15, n2_3, n2_4, n2_5, n2_6, n2_7, n2_8, n2_9, n2_10, n2_11, n2_12, n2_13, n2_14, n2_15, n3_4, n3_5, n3_6, n3_7, n3_8, n3_9, n3_10, n3_11, n3_12, n3_13, n3_14, n3_15, n4_5, n4_6, n4_7, n4_8, n4_9, n4_10, n4_11, n4_12, n4_13, n4_14, n4_15, n5_6, n5_7, n5_8, n5_9, n5_10, n5_11, n5_12, n5_13, n5_14, n5_15, n6_7, n6_8, n6_9, n6_10, n6_11, n6_12, n6_13, n6_14, n6_15, n7_8, n7_9, n7_10, n7_11, n7_12, n7_13, n7_14, n7_15, n8_9, n8_10, n8_11, n8_12, n8_13, n8_14, n8_15, n9_10, n9_11, n9_12, n9_13, n9_14, n9_15, n10_11, n10_12, n10_13, n10_14, n10_15, n11_12, n11_13, n11_14, n11_15, n12_13, n12_14, n12_15, n13_14, n13_15, n14_15, n0_1.symm, n0_2.symm, n0_3.symm, n0_4.symm, n0_5.symm, n0_6.symm, n0_7.symm, n0_8.symm, n0_9.symm, n0_10.symm, n0_11.symm, n0_12.symm, n0_13.symm, n0_14.symm, n0_15.symm, n1_2.symm, n1_3.symm, n1_4.symm, n1_5.symm, n1_6.symm, n1_7.symm, n1_8.symm, n1_9.symm, n1_10.symm, n1_11.symm, n1_12.symm, n1_13.symm, n1_14.symm, n1_15.symm, n2_3.symm, n2_4.symm, n2_5.symm, n2_6.symm, n2_7.symm, n2_8.symm, n2_9.symm, n2_10.symm, n2_11.symm, n2_12.symm, n2_13.symm, n2_14.symm, n2_15.symm, n3_4.symm, n3_5.symm, n3_6.symm, n3_7.symm, n3_8.symm, n3_9.symm, n3_10.symm, n3_11.symm, n3_12.symm, n3_13.symm, n3_14.symm, n3_15.symm, n4_5.symm, n4_6.symm, n4_7.symm, n4_8.symm, n4_9.symm, n4_10.symm, n4_11.symm, n4_12.symm, n4_13.symm, n4_14.symm, n4_15.symm, n5_6.symm, n5_7.symm, n5_8.symm, n5_9.symm, n5_10.symm, n5_11.symm, n5_12.symm, n5_13.symm, n5_14.symm, n5_15.symm, n6_7.symm, n6_8.symm, n6_9.symm, n6_10.symm, n6_11.symm, n6_12.symm, n6_13.symm, n6_14.symm, n6_15.symm, n7_8.symm, n7_9.symm, n7_10.symm, n7_11.symm, n7_12.symm, n7_13.symm, n7_14.symm, n7_15.symm, n8_9.symm, n8_10.symm, n8_11.symm, n8_12.symm, n8_13.symm, n8_14.symm, n8_15.symm, n9_10.symm, n9_11.symm, n9_12.symm, n9_13.symm, n9_14.symm, n9_15.symm, n10_11.symm, n10_12.symm, n10_13.symm, n10_14.symm, n10_15.symm, n11_12.symm, n11_13.symm, n11_14.symm, n11_15.symm, n12_13.symm, n12_14.symm, n12_15.symm, n13_14.symm, n13_15.symm, n14_15.symm, ↓reduceIte]
  have m8 : v.getMem (BitVec.ofNat 64 (D - 72)) = u.getMem (BitVec.ofNat 64 (Rs + 64)) := by
    rw [hv]
    simp only [SymState.toState_getMem, cbSymMi.res, memEval, Addr.eval, E.eval, BinOp.eval, h7, h28,
      BitVec.add_zero, eR8, eR16, eR24, eR32, eR40, eR48, eR56, eR64, eR72, eR80, eR88, eR96, eR104, eR112, eR120, eD8, eD16, eD24, eD32, eD40, eD48, eD56, eD64, eD72, eD80, eD88, eD96, eD104, eD112, eD120, eD128, n0_1, n0_2, n0_3, n0_4, n0_5, n0_6, n0_7, n0_8, n0_9, n0_10, n0_11, n0_12, n0_13, n0_14, n0_15, n1_2, n1_3, n1_4, n1_5, n1_6, n1_7, n1_8, n1_9, n1_10, n1_11, n1_12, n1_13, n1_14, n1_15, n2_3, n2_4, n2_5, n2_6, n2_7, n2_8, n2_9, n2_10, n2_11, n2_12, n2_13, n2_14, n2_15, n3_4, n3_5, n3_6, n3_7, n3_8, n3_9, n3_10, n3_11, n3_12, n3_13, n3_14, n3_15, n4_5, n4_6, n4_7, n4_8, n4_9, n4_10, n4_11, n4_12, n4_13, n4_14, n4_15, n5_6, n5_7, n5_8, n5_9, n5_10, n5_11, n5_12, n5_13, n5_14, n5_15, n6_7, n6_8, n6_9, n6_10, n6_11, n6_12, n6_13, n6_14, n6_15, n7_8, n7_9, n7_10, n7_11, n7_12, n7_13, n7_14, n7_15, n8_9, n8_10, n8_11, n8_12, n8_13, n8_14, n8_15, n9_10, n9_11, n9_12, n9_13, n9_14, n9_15, n10_11, n10_12, n10_13, n10_14, n10_15, n11_12, n11_13, n11_14, n11_15, n12_13, n12_14, n12_15, n13_14, n13_15, n14_15, n0_1.symm, n0_2.symm, n0_3.symm, n0_4.symm, n0_5.symm, n0_6.symm, n0_7.symm, n0_8.symm, n0_9.symm, n0_10.symm, n0_11.symm, n0_12.symm, n0_13.symm, n0_14.symm, n0_15.symm, n1_2.symm, n1_3.symm, n1_4.symm, n1_5.symm, n1_6.symm, n1_7.symm, n1_8.symm, n1_9.symm, n1_10.symm, n1_11.symm, n1_12.symm, n1_13.symm, n1_14.symm, n1_15.symm, n2_3.symm, n2_4.symm, n2_5.symm, n2_6.symm, n2_7.symm, n2_8.symm, n2_9.symm, n2_10.symm, n2_11.symm, n2_12.symm, n2_13.symm, n2_14.symm, n2_15.symm, n3_4.symm, n3_5.symm, n3_6.symm, n3_7.symm, n3_8.symm, n3_9.symm, n3_10.symm, n3_11.symm, n3_12.symm, n3_13.symm, n3_14.symm, n3_15.symm, n4_5.symm, n4_6.symm, n4_7.symm, n4_8.symm, n4_9.symm, n4_10.symm, n4_11.symm, n4_12.symm, n4_13.symm, n4_14.symm, n4_15.symm, n5_6.symm, n5_7.symm, n5_8.symm, n5_9.symm, n5_10.symm, n5_11.symm, n5_12.symm, n5_13.symm, n5_14.symm, n5_15.symm, n6_7.symm, n6_8.symm, n6_9.symm, n6_10.symm, n6_11.symm, n6_12.symm, n6_13.symm, n6_14.symm, n6_15.symm, n7_8.symm, n7_9.symm, n7_10.symm, n7_11.symm, n7_12.symm, n7_13.symm, n7_14.symm, n7_15.symm, n8_9.symm, n8_10.symm, n8_11.symm, n8_12.symm, n8_13.symm, n8_14.symm, n8_15.symm, n9_10.symm, n9_11.symm, n9_12.symm, n9_13.symm, n9_14.symm, n9_15.symm, n10_11.symm, n10_12.symm, n10_13.symm, n10_14.symm, n10_15.symm, n11_12.symm, n11_13.symm, n11_14.symm, n11_15.symm, n12_13.symm, n12_14.symm, n12_15.symm, n13_14.symm, n13_15.symm, n14_15.symm, ↓reduceIte]
  have m9 : v.getMem (BitVec.ofNat 64 (D - 80)) = u.getMem (BitVec.ofNat 64 (Rs + 72)) := by
    rw [hv]
    simp only [SymState.toState_getMem, cbSymMi.res, memEval, Addr.eval, E.eval, BinOp.eval, h7, h28,
      BitVec.add_zero, eR8, eR16, eR24, eR32, eR40, eR48, eR56, eR64, eR72, eR80, eR88, eR96, eR104, eR112, eR120, eD8, eD16, eD24, eD32, eD40, eD48, eD56, eD64, eD72, eD80, eD88, eD96, eD104, eD112, eD120, eD128, n0_1, n0_2, n0_3, n0_4, n0_5, n0_6, n0_7, n0_8, n0_9, n0_10, n0_11, n0_12, n0_13, n0_14, n0_15, n1_2, n1_3, n1_4, n1_5, n1_6, n1_7, n1_8, n1_9, n1_10, n1_11, n1_12, n1_13, n1_14, n1_15, n2_3, n2_4, n2_5, n2_6, n2_7, n2_8, n2_9, n2_10, n2_11, n2_12, n2_13, n2_14, n2_15, n3_4, n3_5, n3_6, n3_7, n3_8, n3_9, n3_10, n3_11, n3_12, n3_13, n3_14, n3_15, n4_5, n4_6, n4_7, n4_8, n4_9, n4_10, n4_11, n4_12, n4_13, n4_14, n4_15, n5_6, n5_7, n5_8, n5_9, n5_10, n5_11, n5_12, n5_13, n5_14, n5_15, n6_7, n6_8, n6_9, n6_10, n6_11, n6_12, n6_13, n6_14, n6_15, n7_8, n7_9, n7_10, n7_11, n7_12, n7_13, n7_14, n7_15, n8_9, n8_10, n8_11, n8_12, n8_13, n8_14, n8_15, n9_10, n9_11, n9_12, n9_13, n9_14, n9_15, n10_11, n10_12, n10_13, n10_14, n10_15, n11_12, n11_13, n11_14, n11_15, n12_13, n12_14, n12_15, n13_14, n13_15, n14_15, n0_1.symm, n0_2.symm, n0_3.symm, n0_4.symm, n0_5.symm, n0_6.symm, n0_7.symm, n0_8.symm, n0_9.symm, n0_10.symm, n0_11.symm, n0_12.symm, n0_13.symm, n0_14.symm, n0_15.symm, n1_2.symm, n1_3.symm, n1_4.symm, n1_5.symm, n1_6.symm, n1_7.symm, n1_8.symm, n1_9.symm, n1_10.symm, n1_11.symm, n1_12.symm, n1_13.symm, n1_14.symm, n1_15.symm, n2_3.symm, n2_4.symm, n2_5.symm, n2_6.symm, n2_7.symm, n2_8.symm, n2_9.symm, n2_10.symm, n2_11.symm, n2_12.symm, n2_13.symm, n2_14.symm, n2_15.symm, n3_4.symm, n3_5.symm, n3_6.symm, n3_7.symm, n3_8.symm, n3_9.symm, n3_10.symm, n3_11.symm, n3_12.symm, n3_13.symm, n3_14.symm, n3_15.symm, n4_5.symm, n4_6.symm, n4_7.symm, n4_8.symm, n4_9.symm, n4_10.symm, n4_11.symm, n4_12.symm, n4_13.symm, n4_14.symm, n4_15.symm, n5_6.symm, n5_7.symm, n5_8.symm, n5_9.symm, n5_10.symm, n5_11.symm, n5_12.symm, n5_13.symm, n5_14.symm, n5_15.symm, n6_7.symm, n6_8.symm, n6_9.symm, n6_10.symm, n6_11.symm, n6_12.symm, n6_13.symm, n6_14.symm, n6_15.symm, n7_8.symm, n7_9.symm, n7_10.symm, n7_11.symm, n7_12.symm, n7_13.symm, n7_14.symm, n7_15.symm, n8_9.symm, n8_10.symm, n8_11.symm, n8_12.symm, n8_13.symm, n8_14.symm, n8_15.symm, n9_10.symm, n9_11.symm, n9_12.symm, n9_13.symm, n9_14.symm, n9_15.symm, n10_11.symm, n10_12.symm, n10_13.symm, n10_14.symm, n10_15.symm, n11_12.symm, n11_13.symm, n11_14.symm, n11_15.symm, n12_13.symm, n12_14.symm, n12_15.symm, n13_14.symm, n13_15.symm, n14_15.symm, ↓reduceIte]
  have m10 : v.getMem (BitVec.ofNat 64 (D - 88)) = u.getMem (BitVec.ofNat 64 (Rs + 80)) := by
    rw [hv]
    simp only [SymState.toState_getMem, cbSymMi.res, memEval, Addr.eval, E.eval, BinOp.eval, h7, h28,
      BitVec.add_zero, eR8, eR16, eR24, eR32, eR40, eR48, eR56, eR64, eR72, eR80, eR88, eR96, eR104, eR112, eR120, eD8, eD16, eD24, eD32, eD40, eD48, eD56, eD64, eD72, eD80, eD88, eD96, eD104, eD112, eD120, eD128, n0_1, n0_2, n0_3, n0_4, n0_5, n0_6, n0_7, n0_8, n0_9, n0_10, n0_11, n0_12, n0_13, n0_14, n0_15, n1_2, n1_3, n1_4, n1_5, n1_6, n1_7, n1_8, n1_9, n1_10, n1_11, n1_12, n1_13, n1_14, n1_15, n2_3, n2_4, n2_5, n2_6, n2_7, n2_8, n2_9, n2_10, n2_11, n2_12, n2_13, n2_14, n2_15, n3_4, n3_5, n3_6, n3_7, n3_8, n3_9, n3_10, n3_11, n3_12, n3_13, n3_14, n3_15, n4_5, n4_6, n4_7, n4_8, n4_9, n4_10, n4_11, n4_12, n4_13, n4_14, n4_15, n5_6, n5_7, n5_8, n5_9, n5_10, n5_11, n5_12, n5_13, n5_14, n5_15, n6_7, n6_8, n6_9, n6_10, n6_11, n6_12, n6_13, n6_14, n6_15, n7_8, n7_9, n7_10, n7_11, n7_12, n7_13, n7_14, n7_15, n8_9, n8_10, n8_11, n8_12, n8_13, n8_14, n8_15, n9_10, n9_11, n9_12, n9_13, n9_14, n9_15, n10_11, n10_12, n10_13, n10_14, n10_15, n11_12, n11_13, n11_14, n11_15, n12_13, n12_14, n12_15, n13_14, n13_15, n14_15, n0_1.symm, n0_2.symm, n0_3.symm, n0_4.symm, n0_5.symm, n0_6.symm, n0_7.symm, n0_8.symm, n0_9.symm, n0_10.symm, n0_11.symm, n0_12.symm, n0_13.symm, n0_14.symm, n0_15.symm, n1_2.symm, n1_3.symm, n1_4.symm, n1_5.symm, n1_6.symm, n1_7.symm, n1_8.symm, n1_9.symm, n1_10.symm, n1_11.symm, n1_12.symm, n1_13.symm, n1_14.symm, n1_15.symm, n2_3.symm, n2_4.symm, n2_5.symm, n2_6.symm, n2_7.symm, n2_8.symm, n2_9.symm, n2_10.symm, n2_11.symm, n2_12.symm, n2_13.symm, n2_14.symm, n2_15.symm, n3_4.symm, n3_5.symm, n3_6.symm, n3_7.symm, n3_8.symm, n3_9.symm, n3_10.symm, n3_11.symm, n3_12.symm, n3_13.symm, n3_14.symm, n3_15.symm, n4_5.symm, n4_6.symm, n4_7.symm, n4_8.symm, n4_9.symm, n4_10.symm, n4_11.symm, n4_12.symm, n4_13.symm, n4_14.symm, n4_15.symm, n5_6.symm, n5_7.symm, n5_8.symm, n5_9.symm, n5_10.symm, n5_11.symm, n5_12.symm, n5_13.symm, n5_14.symm, n5_15.symm, n6_7.symm, n6_8.symm, n6_9.symm, n6_10.symm, n6_11.symm, n6_12.symm, n6_13.symm, n6_14.symm, n6_15.symm, n7_8.symm, n7_9.symm, n7_10.symm, n7_11.symm, n7_12.symm, n7_13.symm, n7_14.symm, n7_15.symm, n8_9.symm, n8_10.symm, n8_11.symm, n8_12.symm, n8_13.symm, n8_14.symm, n8_15.symm, n9_10.symm, n9_11.symm, n9_12.symm, n9_13.symm, n9_14.symm, n9_15.symm, n10_11.symm, n10_12.symm, n10_13.symm, n10_14.symm, n10_15.symm, n11_12.symm, n11_13.symm, n11_14.symm, n11_15.symm, n12_13.symm, n12_14.symm, n12_15.symm, n13_14.symm, n13_15.symm, n14_15.symm, ↓reduceIte]
  have m11 : v.getMem (BitVec.ofNat 64 (D - 96)) = u.getMem (BitVec.ofNat 64 (Rs + 88)) := by
    rw [hv]
    simp only [SymState.toState_getMem, cbSymMi.res, memEval, Addr.eval, E.eval, BinOp.eval, h7, h28,
      BitVec.add_zero, eR8, eR16, eR24, eR32, eR40, eR48, eR56, eR64, eR72, eR80, eR88, eR96, eR104, eR112, eR120, eD8, eD16, eD24, eD32, eD40, eD48, eD56, eD64, eD72, eD80, eD88, eD96, eD104, eD112, eD120, eD128, n0_1, n0_2, n0_3, n0_4, n0_5, n0_6, n0_7, n0_8, n0_9, n0_10, n0_11, n0_12, n0_13, n0_14, n0_15, n1_2, n1_3, n1_4, n1_5, n1_6, n1_7, n1_8, n1_9, n1_10, n1_11, n1_12, n1_13, n1_14, n1_15, n2_3, n2_4, n2_5, n2_6, n2_7, n2_8, n2_9, n2_10, n2_11, n2_12, n2_13, n2_14, n2_15, n3_4, n3_5, n3_6, n3_7, n3_8, n3_9, n3_10, n3_11, n3_12, n3_13, n3_14, n3_15, n4_5, n4_6, n4_7, n4_8, n4_9, n4_10, n4_11, n4_12, n4_13, n4_14, n4_15, n5_6, n5_7, n5_8, n5_9, n5_10, n5_11, n5_12, n5_13, n5_14, n5_15, n6_7, n6_8, n6_9, n6_10, n6_11, n6_12, n6_13, n6_14, n6_15, n7_8, n7_9, n7_10, n7_11, n7_12, n7_13, n7_14, n7_15, n8_9, n8_10, n8_11, n8_12, n8_13, n8_14, n8_15, n9_10, n9_11, n9_12, n9_13, n9_14, n9_15, n10_11, n10_12, n10_13, n10_14, n10_15, n11_12, n11_13, n11_14, n11_15, n12_13, n12_14, n12_15, n13_14, n13_15, n14_15, n0_1.symm, n0_2.symm, n0_3.symm, n0_4.symm, n0_5.symm, n0_6.symm, n0_7.symm, n0_8.symm, n0_9.symm, n0_10.symm, n0_11.symm, n0_12.symm, n0_13.symm, n0_14.symm, n0_15.symm, n1_2.symm, n1_3.symm, n1_4.symm, n1_5.symm, n1_6.symm, n1_7.symm, n1_8.symm, n1_9.symm, n1_10.symm, n1_11.symm, n1_12.symm, n1_13.symm, n1_14.symm, n1_15.symm, n2_3.symm, n2_4.symm, n2_5.symm, n2_6.symm, n2_7.symm, n2_8.symm, n2_9.symm, n2_10.symm, n2_11.symm, n2_12.symm, n2_13.symm, n2_14.symm, n2_15.symm, n3_4.symm, n3_5.symm, n3_6.symm, n3_7.symm, n3_8.symm, n3_9.symm, n3_10.symm, n3_11.symm, n3_12.symm, n3_13.symm, n3_14.symm, n3_15.symm, n4_5.symm, n4_6.symm, n4_7.symm, n4_8.symm, n4_9.symm, n4_10.symm, n4_11.symm, n4_12.symm, n4_13.symm, n4_14.symm, n4_15.symm, n5_6.symm, n5_7.symm, n5_8.symm, n5_9.symm, n5_10.symm, n5_11.symm, n5_12.symm, n5_13.symm, n5_14.symm, n5_15.symm, n6_7.symm, n6_8.symm, n6_9.symm, n6_10.symm, n6_11.symm, n6_12.symm, n6_13.symm, n6_14.symm, n6_15.symm, n7_8.symm, n7_9.symm, n7_10.symm, n7_11.symm, n7_12.symm, n7_13.symm, n7_14.symm, n7_15.symm, n8_9.symm, n8_10.symm, n8_11.symm, n8_12.symm, n8_13.symm, n8_14.symm, n8_15.symm, n9_10.symm, n9_11.symm, n9_12.symm, n9_13.symm, n9_14.symm, n9_15.symm, n10_11.symm, n10_12.symm, n10_13.symm, n10_14.symm, n10_15.symm, n11_12.symm, n11_13.symm, n11_14.symm, n11_15.symm, n12_13.symm, n12_14.symm, n12_15.symm, n13_14.symm, n13_15.symm, n14_15.symm, ↓reduceIte]
  have m12 : v.getMem (BitVec.ofNat 64 (D - 104)) = u.getMem (BitVec.ofNat 64 (Rs + 96)) := by
    rw [hv]
    simp only [SymState.toState_getMem, cbSymMi.res, memEval, Addr.eval, E.eval, BinOp.eval, h7, h28,
      BitVec.add_zero, eR8, eR16, eR24, eR32, eR40, eR48, eR56, eR64, eR72, eR80, eR88, eR96, eR104, eR112, eR120, eD8, eD16, eD24, eD32, eD40, eD48, eD56, eD64, eD72, eD80, eD88, eD96, eD104, eD112, eD120, eD128, n0_1, n0_2, n0_3, n0_4, n0_5, n0_6, n0_7, n0_8, n0_9, n0_10, n0_11, n0_12, n0_13, n0_14, n0_15, n1_2, n1_3, n1_4, n1_5, n1_6, n1_7, n1_8, n1_9, n1_10, n1_11, n1_12, n1_13, n1_14, n1_15, n2_3, n2_4, n2_5, n2_6, n2_7, n2_8, n2_9, n2_10, n2_11, n2_12, n2_13, n2_14, n2_15, n3_4, n3_5, n3_6, n3_7, n3_8, n3_9, n3_10, n3_11, n3_12, n3_13, n3_14, n3_15, n4_5, n4_6, n4_7, n4_8, n4_9, n4_10, n4_11, n4_12, n4_13, n4_14, n4_15, n5_6, n5_7, n5_8, n5_9, n5_10, n5_11, n5_12, n5_13, n5_14, n5_15, n6_7, n6_8, n6_9, n6_10, n6_11, n6_12, n6_13, n6_14, n6_15, n7_8, n7_9, n7_10, n7_11, n7_12, n7_13, n7_14, n7_15, n8_9, n8_10, n8_11, n8_12, n8_13, n8_14, n8_15, n9_10, n9_11, n9_12, n9_13, n9_14, n9_15, n10_11, n10_12, n10_13, n10_14, n10_15, n11_12, n11_13, n11_14, n11_15, n12_13, n12_14, n12_15, n13_14, n13_15, n14_15, n0_1.symm, n0_2.symm, n0_3.symm, n0_4.symm, n0_5.symm, n0_6.symm, n0_7.symm, n0_8.symm, n0_9.symm, n0_10.symm, n0_11.symm, n0_12.symm, n0_13.symm, n0_14.symm, n0_15.symm, n1_2.symm, n1_3.symm, n1_4.symm, n1_5.symm, n1_6.symm, n1_7.symm, n1_8.symm, n1_9.symm, n1_10.symm, n1_11.symm, n1_12.symm, n1_13.symm, n1_14.symm, n1_15.symm, n2_3.symm, n2_4.symm, n2_5.symm, n2_6.symm, n2_7.symm, n2_8.symm, n2_9.symm, n2_10.symm, n2_11.symm, n2_12.symm, n2_13.symm, n2_14.symm, n2_15.symm, n3_4.symm, n3_5.symm, n3_6.symm, n3_7.symm, n3_8.symm, n3_9.symm, n3_10.symm, n3_11.symm, n3_12.symm, n3_13.symm, n3_14.symm, n3_15.symm, n4_5.symm, n4_6.symm, n4_7.symm, n4_8.symm, n4_9.symm, n4_10.symm, n4_11.symm, n4_12.symm, n4_13.symm, n4_14.symm, n4_15.symm, n5_6.symm, n5_7.symm, n5_8.symm, n5_9.symm, n5_10.symm, n5_11.symm, n5_12.symm, n5_13.symm, n5_14.symm, n5_15.symm, n6_7.symm, n6_8.symm, n6_9.symm, n6_10.symm, n6_11.symm, n6_12.symm, n6_13.symm, n6_14.symm, n6_15.symm, n7_8.symm, n7_9.symm, n7_10.symm, n7_11.symm, n7_12.symm, n7_13.symm, n7_14.symm, n7_15.symm, n8_9.symm, n8_10.symm, n8_11.symm, n8_12.symm, n8_13.symm, n8_14.symm, n8_15.symm, n9_10.symm, n9_11.symm, n9_12.symm, n9_13.symm, n9_14.symm, n9_15.symm, n10_11.symm, n10_12.symm, n10_13.symm, n10_14.symm, n10_15.symm, n11_12.symm, n11_13.symm, n11_14.symm, n11_15.symm, n12_13.symm, n12_14.symm, n12_15.symm, n13_14.symm, n13_15.symm, n14_15.symm, ↓reduceIte]
  have m13 : v.getMem (BitVec.ofNat 64 (D - 112)) = u.getMem (BitVec.ofNat 64 (Rs + 104)) := by
    rw [hv]
    simp only [SymState.toState_getMem, cbSymMi.res, memEval, Addr.eval, E.eval, BinOp.eval, h7, h28,
      BitVec.add_zero, eR8, eR16, eR24, eR32, eR40, eR48, eR56, eR64, eR72, eR80, eR88, eR96, eR104, eR112, eR120, eD8, eD16, eD24, eD32, eD40, eD48, eD56, eD64, eD72, eD80, eD88, eD96, eD104, eD112, eD120, eD128, n0_1, n0_2, n0_3, n0_4, n0_5, n0_6, n0_7, n0_8, n0_9, n0_10, n0_11, n0_12, n0_13, n0_14, n0_15, n1_2, n1_3, n1_4, n1_5, n1_6, n1_7, n1_8, n1_9, n1_10, n1_11, n1_12, n1_13, n1_14, n1_15, n2_3, n2_4, n2_5, n2_6, n2_7, n2_8, n2_9, n2_10, n2_11, n2_12, n2_13, n2_14, n2_15, n3_4, n3_5, n3_6, n3_7, n3_8, n3_9, n3_10, n3_11, n3_12, n3_13, n3_14, n3_15, n4_5, n4_6, n4_7, n4_8, n4_9, n4_10, n4_11, n4_12, n4_13, n4_14, n4_15, n5_6, n5_7, n5_8, n5_9, n5_10, n5_11, n5_12, n5_13, n5_14, n5_15, n6_7, n6_8, n6_9, n6_10, n6_11, n6_12, n6_13, n6_14, n6_15, n7_8, n7_9, n7_10, n7_11, n7_12, n7_13, n7_14, n7_15, n8_9, n8_10, n8_11, n8_12, n8_13, n8_14, n8_15, n9_10, n9_11, n9_12, n9_13, n9_14, n9_15, n10_11, n10_12, n10_13, n10_14, n10_15, n11_12, n11_13, n11_14, n11_15, n12_13, n12_14, n12_15, n13_14, n13_15, n14_15, n0_1.symm, n0_2.symm, n0_3.symm, n0_4.symm, n0_5.symm, n0_6.symm, n0_7.symm, n0_8.symm, n0_9.symm, n0_10.symm, n0_11.symm, n0_12.symm, n0_13.symm, n0_14.symm, n0_15.symm, n1_2.symm, n1_3.symm, n1_4.symm, n1_5.symm, n1_6.symm, n1_7.symm, n1_8.symm, n1_9.symm, n1_10.symm, n1_11.symm, n1_12.symm, n1_13.symm, n1_14.symm, n1_15.symm, n2_3.symm, n2_4.symm, n2_5.symm, n2_6.symm, n2_7.symm, n2_8.symm, n2_9.symm, n2_10.symm, n2_11.symm, n2_12.symm, n2_13.symm, n2_14.symm, n2_15.symm, n3_4.symm, n3_5.symm, n3_6.symm, n3_7.symm, n3_8.symm, n3_9.symm, n3_10.symm, n3_11.symm, n3_12.symm, n3_13.symm, n3_14.symm, n3_15.symm, n4_5.symm, n4_6.symm, n4_7.symm, n4_8.symm, n4_9.symm, n4_10.symm, n4_11.symm, n4_12.symm, n4_13.symm, n4_14.symm, n4_15.symm, n5_6.symm, n5_7.symm, n5_8.symm, n5_9.symm, n5_10.symm, n5_11.symm, n5_12.symm, n5_13.symm, n5_14.symm, n5_15.symm, n6_7.symm, n6_8.symm, n6_9.symm, n6_10.symm, n6_11.symm, n6_12.symm, n6_13.symm, n6_14.symm, n6_15.symm, n7_8.symm, n7_9.symm, n7_10.symm, n7_11.symm, n7_12.symm, n7_13.symm, n7_14.symm, n7_15.symm, n8_9.symm, n8_10.symm, n8_11.symm, n8_12.symm, n8_13.symm, n8_14.symm, n8_15.symm, n9_10.symm, n9_11.symm, n9_12.symm, n9_13.symm, n9_14.symm, n9_15.symm, n10_11.symm, n10_12.symm, n10_13.symm, n10_14.symm, n10_15.symm, n11_12.symm, n11_13.symm, n11_14.symm, n11_15.symm, n12_13.symm, n12_14.symm, n12_15.symm, n13_14.symm, n13_15.symm, n14_15.symm, ↓reduceIte]
  have m14 : v.getMem (BitVec.ofNat 64 (D - 120)) = u.getMem (BitVec.ofNat 64 (Rs + 112)) := by
    rw [hv]
    simp only [SymState.toState_getMem, cbSymMi.res, memEval, Addr.eval, E.eval, BinOp.eval, h7, h28,
      BitVec.add_zero, eR8, eR16, eR24, eR32, eR40, eR48, eR56, eR64, eR72, eR80, eR88, eR96, eR104, eR112, eR120, eD8, eD16, eD24, eD32, eD40, eD48, eD56, eD64, eD72, eD80, eD88, eD96, eD104, eD112, eD120, eD128, n0_1, n0_2, n0_3, n0_4, n0_5, n0_6, n0_7, n0_8, n0_9, n0_10, n0_11, n0_12, n0_13, n0_14, n0_15, n1_2, n1_3, n1_4, n1_5, n1_6, n1_7, n1_8, n1_9, n1_10, n1_11, n1_12, n1_13, n1_14, n1_15, n2_3, n2_4, n2_5, n2_6, n2_7, n2_8, n2_9, n2_10, n2_11, n2_12, n2_13, n2_14, n2_15, n3_4, n3_5, n3_6, n3_7, n3_8, n3_9, n3_10, n3_11, n3_12, n3_13, n3_14, n3_15, n4_5, n4_6, n4_7, n4_8, n4_9, n4_10, n4_11, n4_12, n4_13, n4_14, n4_15, n5_6, n5_7, n5_8, n5_9, n5_10, n5_11, n5_12, n5_13, n5_14, n5_15, n6_7, n6_8, n6_9, n6_10, n6_11, n6_12, n6_13, n6_14, n6_15, n7_8, n7_9, n7_10, n7_11, n7_12, n7_13, n7_14, n7_15, n8_9, n8_10, n8_11, n8_12, n8_13, n8_14, n8_15, n9_10, n9_11, n9_12, n9_13, n9_14, n9_15, n10_11, n10_12, n10_13, n10_14, n10_15, n11_12, n11_13, n11_14, n11_15, n12_13, n12_14, n12_15, n13_14, n13_15, n14_15, n0_1.symm, n0_2.symm, n0_3.symm, n0_4.symm, n0_5.symm, n0_6.symm, n0_7.symm, n0_8.symm, n0_9.symm, n0_10.symm, n0_11.symm, n0_12.symm, n0_13.symm, n0_14.symm, n0_15.symm, n1_2.symm, n1_3.symm, n1_4.symm, n1_5.symm, n1_6.symm, n1_7.symm, n1_8.symm, n1_9.symm, n1_10.symm, n1_11.symm, n1_12.symm, n1_13.symm, n1_14.symm, n1_15.symm, n2_3.symm, n2_4.symm, n2_5.symm, n2_6.symm, n2_7.symm, n2_8.symm, n2_9.symm, n2_10.symm, n2_11.symm, n2_12.symm, n2_13.symm, n2_14.symm, n2_15.symm, n3_4.symm, n3_5.symm, n3_6.symm, n3_7.symm, n3_8.symm, n3_9.symm, n3_10.symm, n3_11.symm, n3_12.symm, n3_13.symm, n3_14.symm, n3_15.symm, n4_5.symm, n4_6.symm, n4_7.symm, n4_8.symm, n4_9.symm, n4_10.symm, n4_11.symm, n4_12.symm, n4_13.symm, n4_14.symm, n4_15.symm, n5_6.symm, n5_7.symm, n5_8.symm, n5_9.symm, n5_10.symm, n5_11.symm, n5_12.symm, n5_13.symm, n5_14.symm, n5_15.symm, n6_7.symm, n6_8.symm, n6_9.symm, n6_10.symm, n6_11.symm, n6_12.symm, n6_13.symm, n6_14.symm, n6_15.symm, n7_8.symm, n7_9.symm, n7_10.symm, n7_11.symm, n7_12.symm, n7_13.symm, n7_14.symm, n7_15.symm, n8_9.symm, n8_10.symm, n8_11.symm, n8_12.symm, n8_13.symm, n8_14.symm, n8_15.symm, n9_10.symm, n9_11.symm, n9_12.symm, n9_13.symm, n9_14.symm, n9_15.symm, n10_11.symm, n10_12.symm, n10_13.symm, n10_14.symm, n10_15.symm, n11_12.symm, n11_13.symm, n11_14.symm, n11_15.symm, n12_13.symm, n12_14.symm, n12_15.symm, n13_14.symm, n13_15.symm, n14_15.symm, ↓reduceIte]
  have m15 : v.getMem (BitVec.ofNat 64 (D - 128)) = u.getMem (BitVec.ofNat 64 (Rs + 120)) := by
    rw [hv]
    simp only [SymState.toState_getMem, cbSymMi.res, memEval, Addr.eval, E.eval, BinOp.eval, h7, h28,
      BitVec.add_zero, eR8, eR16, eR24, eR32, eR40, eR48, eR56, eR64, eR72, eR80, eR88, eR96, eR104, eR112, eR120, eD8, eD16, eD24, eD32, eD40, eD48, eD56, eD64, eD72, eD80, eD88, eD96, eD104, eD112, eD120, eD128, n0_1, n0_2, n0_3, n0_4, n0_5, n0_6, n0_7, n0_8, n0_9, n0_10, n0_11, n0_12, n0_13, n0_14, n0_15, n1_2, n1_3, n1_4, n1_5, n1_6, n1_7, n1_8, n1_9, n1_10, n1_11, n1_12, n1_13, n1_14, n1_15, n2_3, n2_4, n2_5, n2_6, n2_7, n2_8, n2_9, n2_10, n2_11, n2_12, n2_13, n2_14, n2_15, n3_4, n3_5, n3_6, n3_7, n3_8, n3_9, n3_10, n3_11, n3_12, n3_13, n3_14, n3_15, n4_5, n4_6, n4_7, n4_8, n4_9, n4_10, n4_11, n4_12, n4_13, n4_14, n4_15, n5_6, n5_7, n5_8, n5_9, n5_10, n5_11, n5_12, n5_13, n5_14, n5_15, n6_7, n6_8, n6_9, n6_10, n6_11, n6_12, n6_13, n6_14, n6_15, n7_8, n7_9, n7_10, n7_11, n7_12, n7_13, n7_14, n7_15, n8_9, n8_10, n8_11, n8_12, n8_13, n8_14, n8_15, n9_10, n9_11, n9_12, n9_13, n9_14, n9_15, n10_11, n10_12, n10_13, n10_14, n10_15, n11_12, n11_13, n11_14, n11_15, n12_13, n12_14, n12_15, n13_14, n13_15, n14_15, n0_1.symm, n0_2.symm, n0_3.symm, n0_4.symm, n0_5.symm, n0_6.symm, n0_7.symm, n0_8.symm, n0_9.symm, n0_10.symm, n0_11.symm, n0_12.symm, n0_13.symm, n0_14.symm, n0_15.symm, n1_2.symm, n1_3.symm, n1_4.symm, n1_5.symm, n1_6.symm, n1_7.symm, n1_8.symm, n1_9.symm, n1_10.symm, n1_11.symm, n1_12.symm, n1_13.symm, n1_14.symm, n1_15.symm, n2_3.symm, n2_4.symm, n2_5.symm, n2_6.symm, n2_7.symm, n2_8.symm, n2_9.symm, n2_10.symm, n2_11.symm, n2_12.symm, n2_13.symm, n2_14.symm, n2_15.symm, n3_4.symm, n3_5.symm, n3_6.symm, n3_7.symm, n3_8.symm, n3_9.symm, n3_10.symm, n3_11.symm, n3_12.symm, n3_13.symm, n3_14.symm, n3_15.symm, n4_5.symm, n4_6.symm, n4_7.symm, n4_8.symm, n4_9.symm, n4_10.symm, n4_11.symm, n4_12.symm, n4_13.symm, n4_14.symm, n4_15.symm, n5_6.symm, n5_7.symm, n5_8.symm, n5_9.symm, n5_10.symm, n5_11.symm, n5_12.symm, n5_13.symm, n5_14.symm, n5_15.symm, n6_7.symm, n6_8.symm, n6_9.symm, n6_10.symm, n6_11.symm, n6_12.symm, n6_13.symm, n6_14.symm, n6_15.symm, n7_8.symm, n7_9.symm, n7_10.symm, n7_11.symm, n7_12.symm, n7_13.symm, n7_14.symm, n7_15.symm, n8_9.symm, n8_10.symm, n8_11.symm, n8_12.symm, n8_13.symm, n8_14.symm, n8_15.symm, n9_10.symm, n9_11.symm, n9_12.symm, n9_13.symm, n9_14.symm, n9_15.symm, n10_11.symm, n10_12.symm, n10_13.symm, n10_14.symm, n10_15.symm, n11_12.symm, n11_13.symm, n11_14.symm, n11_15.symm, n12_13.symm, n12_14.symm, n12_15.symm, n13_14.symm, n13_15.symm, n14_15.symm, ↓reduceIte]
  refine ⟨v, Steps.of_eq hst rfl rfl, ?_, ?_, ?_, ?_, ?_, SymState.regsPreserved (by decide) u _⟩
  · rw [hv]
    simp only [SymState.toState_pc, cbSymMi.res]
    rw [E_eval_ite]
    refine pc_branch C _ _ _ ?_ 97 97 132 _ _ rfl rfl
    simp only [CmpOp.eval, E.eval, BinOp.eval, h28, h30, eD128]
    rw [bv_ofNat_ult hT (by omega), decide_eq_true_eq]
  · rw [hv]; simp only [SymState.toState_getReg, cbSymMi.res, RegFile.get, E.eval, BinOp.eval, h7, eR128]
  · rw [hv]; simp only [SymState.toState_getReg, cbSymMi.res, RegFile.get, E.eval, BinOp.eval, h28, eD128]
  · intro k hk
    interval_cases k
    · rw [show D - 8 - 8 * 0 = D - 8 by omega, show Rs + 8 * 0 = Rs by omega]; exact m0
    · rw [show D - 8 - 8 * 1 = D - 16 by omega, show Rs + 8 * 1 = Rs + 8 by omega]; exact m1
    · rw [show D - 8 - 8 * 2 = D - 24 by omega, show Rs + 8 * 2 = Rs + 16 by omega]; exact m2
    · rw [show D - 8 - 8 * 3 = D - 32 by omega, show Rs + 8 * 3 = Rs + 24 by omega]; exact m3
    · rw [show D - 8 - 8 * 4 = D - 40 by omega, show Rs + 8 * 4 = Rs + 32 by omega]; exact m4
    · rw [show D - 8 - 8 * 5 = D - 48 by omega, show Rs + 8 * 5 = Rs + 40 by omega]; exact m5
    · rw [show D - 8 - 8 * 6 = D - 56 by omega, show Rs + 8 * 6 = Rs + 48 by omega]; exact m6
    · rw [show D - 8 - 8 * 7 = D - 64 by omega, show Rs + 8 * 7 = Rs + 56 by omega]; exact m7
    · rw [show D - 8 - 8 * 8 = D - 72 by omega, show Rs + 8 * 8 = Rs + 64 by omega]; exact m8
    · rw [show D - 8 - 8 * 9 = D - 80 by omega, show Rs + 8 * 9 = Rs + 72 by omega]; exact m9
    · rw [show D - 8 - 8 * 10 = D - 88 by omega, show Rs + 8 * 10 = Rs + 80 by omega]; exact m10
    · rw [show D - 8 - 8 * 11 = D - 96 by omega, show Rs + 8 * 11 = Rs + 88 by omega]; exact m11
    · rw [show D - 8 - 8 * 12 = D - 104 by omega, show Rs + 8 * 12 = Rs + 96 by omega]; exact m12
    · rw [show D - 8 - 8 * 13 = D - 112 by omega, show Rs + 8 * 13 = Rs + 104 by omega]; exact m13
    · rw [show D - 8 - 8 * 14 = D - 120 by omega, show Rs + 8 * 14 = Rs + 112 by omega]; exact m14
    · rw [show D - 8 - 8 * 15 = D - 128 by omega, show Rs + 8 * 15 = Rs + 120 by omega]; exact m15
  · intro b hb
    have b0 : b ≠ BitVec.ofNat 64 (D - 8) := fun h => by rw [h, bv_ofNat_toNat_of_lt (by omega)] at hb; omega
    have b1 : b ≠ BitVec.ofNat 64 (D - 16) := fun h => by rw [h, bv_ofNat_toNat_of_lt (by omega)] at hb; omega
    have b2 : b ≠ BitVec.ofNat 64 (D - 24) := fun h => by rw [h, bv_ofNat_toNat_of_lt (by omega)] at hb; omega
    have b3 : b ≠ BitVec.ofNat 64 (D - 32) := fun h => by rw [h, bv_ofNat_toNat_of_lt (by omega)] at hb; omega
    have b4 : b ≠ BitVec.ofNat 64 (D - 40) := fun h => by rw [h, bv_ofNat_toNat_of_lt (by omega)] at hb; omega
    have b5 : b ≠ BitVec.ofNat 64 (D - 48) := fun h => by rw [h, bv_ofNat_toNat_of_lt (by omega)] at hb; omega
    have b6 : b ≠ BitVec.ofNat 64 (D - 56) := fun h => by rw [h, bv_ofNat_toNat_of_lt (by omega)] at hb; omega
    have b7 : b ≠ BitVec.ofNat 64 (D - 64) := fun h => by rw [h, bv_ofNat_toNat_of_lt (by omega)] at hb; omega
    have b8 : b ≠ BitVec.ofNat 64 (D - 72) := fun h => by rw [h, bv_ofNat_toNat_of_lt (by omega)] at hb; omega
    have b9 : b ≠ BitVec.ofNat 64 (D - 80) := fun h => by rw [h, bv_ofNat_toNat_of_lt (by omega)] at hb; omega
    have b10 : b ≠ BitVec.ofNat 64 (D - 88) := fun h => by rw [h, bv_ofNat_toNat_of_lt (by omega)] at hb; omega
    have b11 : b ≠ BitVec.ofNat 64 (D - 96) := fun h => by rw [h, bv_ofNat_toNat_of_lt (by omega)] at hb; omega
    have b12 : b ≠ BitVec.ofNat 64 (D - 104) := fun h => by rw [h, bv_ofNat_toNat_of_lt (by omega)] at hb; omega
    have b13 : b ≠ BitVec.ofNat 64 (D - 112) := fun h => by rw [h, bv_ofNat_toNat_of_lt (by omega)] at hb; omega
    have b14 : b ≠ BitVec.ofNat 64 (D - 120) := fun h => by rw [h, bv_ofNat_toNat_of_lt (by omega)] at hb; omega
    have b15 : b ≠ BitVec.ofNat 64 (D - 128) := fun h => by rw [h, bv_ofNat_toNat_of_lt (by omega)] at hb; omega
    rw [hv]
    simp only [SymState.toState_getMem, cbSymMi.res, memEval, Addr.eval, E.eval, BinOp.eval, h28,
      BitVec.add_zero, eD8, eD16, eD24, eD32, eD40, eD48, eD56, eD64, eD72, eD80, eD88, eD96, eD104, eD112, eD120, eD128, b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, ↓reduceIte]


/-- The mirror loop: passes `t .. m - 1`, each copying sixteen entries from `Rs + 128 t` upward to
`D - 128 t - 8` downward. -/
theorem cb_mir_loop (Rs D Tn m : Nat)
    (hRD : Rs + 256 * m ≤ D) (hD : D ≤ 2 ^ 24) (hR8 : Rs % 8 = 0) (hD8 : D % 8 = 0) (hT : Tn < 2 ^ 64)
    (hlast : D - 128 * m ≤ Tn) (hmore : Tn + 128 * (m - 1) < D) :
    ∀ k t (u : MachineState), t + k = m → 1 ≤ k →
      u.pc = C + BitVec.ofNat 64 (4 * 97) →
      u.getReg .x7 = BitVec.ofNat 64 (Rs + 128 * t) → u.getReg .x28 = BitVec.ofNat 64 (D - 128 * t) →
      u.getReg .x30 = BitVec.ofNat 64 Tn →
      ∃ v, Steps image u (35 * k) (35 * k) v ∧ v.pc = C + BitVec.ofNat 64 (4 * 132) ∧
        (∀ q, 16 * t ≤ q → q < 16 * m →
          v.getMem (BitVec.ofNat 64 (D - 8 - 8 * q)) = u.getMem (BitVec.ofNat 64 (Rs + 8 * q))) ∧
        (∀ b : Word, (b.toNat < D - 128 * m ∨ D - 128 * t ≤ b.toNat) → v.getMem b = u.getMem b) ∧
        RegsPreserved cbMClob u v := by
  intro k
  induction k with
  | zero => intro t u _ hk; omega
  | succ k ih =>
    intro t u htk _ hpc h7 h28 h30
    obtain ⟨v, hst, hpcv, h7v, h28v, hmv, hmov, hreg⟩ :=
      cb_Mi hcode u hpc (Rs + 128 * t) (D - 128 * t) Tn (by omega) (by omega) (by omega) (by omega) hT h7 h28 h30
    by_cases hlast' : k = 0
    · subst hlast'
      refine ⟨v, Steps.of_eq hst (by omega) (by omega), ?_, ?_, ?_, hreg⟩
      · rw [hpcv, if_neg (by omega)]
      · intro q h1 h2
        have := hmv (q - 16 * t) (by omega)
        rw [show D - 128 * t - 8 - 8 * (q - 16 * t) = D - 8 - 8 * q by omega,
          show Rs + 128 * t + 8 * (q - 16 * t) = Rs + 8 * q by omega] at this
        exact this
      · intro b hb; exact hmov b (by omega)
    · have hpcv' : v.pc = C + BitVec.ofNat 64 (4 * 97) := by rw [hpcv, if_pos (by omega)]
      obtain ⟨w, hst2, hpcw, hmw, hmow, hregw⟩ := ih (t + 1) v (by omega) (by omega) hpcv'
        (by rw [h7v]; congr 1) (by rw [h28v, show D - 128 * t - 128 = D - 128 * (t + 1) by omega]) (by rw [hreg .x30 (by decide), h30])
      refine ⟨w, Steps.of_eq (hst.trans hst2) (by ring) (by ring), hpcw, ?_, ?_,
        hreg.trans hregw (fun _ h => h) (fun _ h => h)⟩
      · intro q h1 h2
        by_cases hq : q < 16 * t + 16
        · rw [hmow _ (Or.inr (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega))]
          have := hmv (q - 16 * t) (by omega)
          rw [show D - 128 * t - 8 - 8 * (q - 16 * t) = D - 8 - 8 * q by omega,
            show Rs + 128 * t + 8 * (q - 16 * t) = Rs + 8 * q by omega] at this
          exact this
        · rw [hmw q (by omega) h2]
          exact hmov _ (Or.inl (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega))
      · intro b hb
        rw [hmow b (by omega)]
        exact hmov b (by omega)

/-- One row: words 3 to 135, from `row` back to `row` (or on to the `jalr` when `a4` reaches zero). The first
`16 g` entries (`g = (En / 16 + 31) / 16` passes, `En = 8 (E + 1)`) are computed, then the top `16 m` entries
`E, E - 1, ...` are copied from entries `0, 1, ...` (the row is symmetric). -/
theorem cb_row (u : MachineState) (hpc : u.pc = C + BitVec.ofNat 64 (4 * 3))
    (A S W1 W8 En r : Nat) (Xf Yf T : Nat → Nat)
    (hS : S < 2 ^ 20) (hEn : En < 2 ^ 20) (hW1 : W1 < 2 ^ 20) (hW8 : W8 ≤ A) (hr : 1 ≤ r) (hr' : r < 2 ^ 20)
    (hAS : A + S + S ≤ 2 ^ 24) (hA8 : A % 8 = 0) (hW88 : W8 % 8 = 0) (hS8 : S % 8 = 0)
    (hEn8 : En % 8 = 0) (hE288 : 288 ≤ En) (hEnS : En ≤ S)
    (hNS : 8 * (16 * ((En / 16 + 31) / 16)) ≤ S)
    (hrec : ∀ j < 16 * ((En / 16 + 31) / 16), T j + Yf j = (if j = 0 then 0 else T (j - 1)) + Xf j)
    (hsym : ∀ q, q < En / 8 → T (En / 8 - 1 - q) = T q)
    (h10 : u.getReg .x10 = BitVec.ofNat 64 A) (h11 : u.getReg .x11 = BitVec.ofNat 64 S)
    (h12 : u.getReg .x12 = BitVec.ofNat 64 W1) (h13 : u.getReg .x13 = BitVec.ofNat 64 W8)
    (h6 : u.getReg .x6 = BitVec.ofNat 64 En) (h14 : u.getReg .x14 = BitVec.ofNat 64 r)
    (hX : ∀ j' < 16 * ((En / 16 + 31) / 16), u.getMem (BitVec.ofNat 64 (A + 8 * j')) = BitVec.ofNat 64 (Xf j'))
    (hY : ∀ j' < 16 * ((En / 16 + 31) / 16),
      u.getMem (BitVec.ofNat 64 (A - W8 + 8 * j')) = BitVec.ofNat 64 (Yf j')) :
    ∃ v, Steps image u (14 + 84 * ((En / 16 + 31) / 16) + 35 * ((En - 8 * (En / 16 + 16) + 127) / 128))
        (14 + 84 * ((En / 16 + 31) / 16) + 35 * ((En - 8 * (En / 16 + 16) + 127) / 128)) v ∧
      v.pc = (if r - 1 ≠ 0 then C + BitVec.ofNat 64 (4 * 3) else C + BitVec.ofNat 64 (4 * 136)) ∧
      v.getReg .x10 = BitVec.ofNat 64 (A + S) ∧ v.getReg .x6 = BitVec.ofNat 64 (En + W1) ∧
      v.getReg .x14 = BitVec.ofNat 64 (r - 1) ∧
      (∀ j', (j' < 16 * ((En / 16 + 31) / 16) ∨ j' < En / 8) →
        v.getMem (BitVec.ofNat 64 (A + S + 8 * j')) = BitVec.ofNat 64 (T j')) ∧
      (∀ a : Word, (a.toNat < A + S ∨ (A + S + 8 * (16 * ((En / 16 + 31) / 16)) ≤ a.toNat ∧ A + S + En ≤ a.toNat)) →
        v.getMem a = u.getMem a) ∧
      RegsPreserved cbClob u v := by
  set n := En / 16 + 16 with hn_def
  set g := (En / 16 + 31) / 16 with hg_def
  set N := 16 * g with hN_def
  set m := (En - 8 * n + 127) / 128 with hm_def
  have hgn : (n + 15) / 16 = g := by rw [hn_def, hg_def]
  -- words 3 to 10
  have hstA := symRun_reloc cbSymA cbIndepA (cbCode hcode 3 8 (by decide)) u hpc
    (by simp [Result.obligs, cbSymA.res, Oblig.all])
  set u1 := cbSymA.res.st.toState u (cbSymA.res.pc.eval u + ((C + BitVec.ofNat 64 (4 * 3)) - 0x1000#64))
    with hu1
  have hregA : RegsPreserved [.x7, .x28, .x29, .x30, .x15] u u1 := SymState.regsPreserved (by decide) u _
  have hmemA : ∀ a, u1.getMem a = u.getMem a := SymState.memEq_of_nil rfl u _
  have hpcA : u1.pc = C + BitVec.ofNat 64 (4 * 11) := by
    rw [hu1]; simp only [SymState.toState_pc, cbSymA.res, E.eval]; exact bv_reloc_off C _ _ _ rfl
  have h7a : u1.getReg .x7 = BitVec.ofNat 64 (A + S) := by
    rw [hu1]; simp only [SymState.toState_getReg, cbSymA.res, RegFile.get, E.eval, BinOp.eval, h10, h11, bv_ofNat_add]
  have h28a : u1.getReg .x28 = BitVec.ofNat 64 (A - W8) := by
    rw [hu1]; simp only [SymState.toState_getReg, cbSymA.res, RegFile.get, E.eval, BinOp.eval, h10, h13]
    exact bv_ofNat_sub hW8 (by omega)
  have h29a : u1.getReg .x29 = BitVec.ofNat 64 A := by
    rw [hu1]; simp only [SymState.toState_getReg, cbSymA.res, RegFile.get, E.eval, BinOp.eval, h10, BitVec.add_zero]
  have h30a : u1.getReg .x30 = BitVec.ofNat 64 (A + S + 8 * n) := by
    rw [hu1]; simp only [SymState.toState_getReg, cbSymA.res, RegFile.get, E.eval, BinOp.eval, h6, h10, h11]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
      Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
    norm_num
    omega
  have h15a : u1.getReg .x15 = 0#64 := by
    rw [hu1]; simp only [SymState.toState_getReg, cbSymA.res, RegFile.get, E.eval, BinOp.eval]
  -- the computed half
  obtain ⟨u3, hstN, h3pc, hm3, hmo3, hreg3⟩ :=
    cb_inner_loop hcode (A + S) A (A - W8) n N Xf Yf T (by rw [hgn]; omega) (by omega) hA8 (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by rw [hgn]) hrec g 0 u1 (by omega)
      (by omega) hpcA (by rw [h7a]; rfl) (by rw [h28a]; rfl) (by rw [h29a]; rfl) h30a (by rw [h15a]; rfl)
      (fun j' hj' => by rw [hmemA]; exact hX j' hj')
      (fun j' hj' => by rw [hmemA]; exact hY j' hj')
  try rw [hgn] at hmo3
  have hR3 : ∀ r', r' ∉ cbRowClob → u3.getReg r' = u.getReg r' := fun r' hr' => by
    rw [hreg3 r' (fun h => hr' (cbGClob_sub _ h)), hregA r' (fun h => hr' (cbA_sub _ h))]
  -- words 95, 96
  have hstS := symRun_reloc cbSymS cbIndepS (cbCode hcode 95 2 (by decide)) u3 h3pc
    (by simp [Result.obligs, cbSymS.res, Oblig.all])
  set u4 := cbSymS.res.st.toState u3 (cbSymS.res.pc.eval u3 + ((C + BitVec.ofNat 64 (4 * 95)) - 0x1000#64))
    with hu4
  have hregS : RegsPreserved [.x7, .x28] u3 u4 := SymState.regsPreserved (by decide) u3 _
  have hmemS : ∀ a, u4.getMem a = u3.getMem a := SymState.memEq_of_nil rfl u3 _
  have hpcS : u4.pc = C + BitVec.ofNat 64 (4 * 97) := by
    rw [hu4]; simp only [SymState.toState_pc, cbSymS.res, E.eval]; exact bv_reloc_off C _ _ _ rfl
  have h7s : u4.getReg .x7 = BitVec.ofNat 64 (A + S + 128 * 0) := by
    rw [show A + S + 128 * 0 = A + S by omega, hu4]; simp only [SymState.toState_getReg, cbSymS.res, RegFile.get, E.eval, BinOp.eval,
      hR3 .x10 (by decide), hR3 .x11 (by decide), h10, h11, bv_ofNat_add]
  have h28s : u4.getReg .x28 = BitVec.ofNat 64 (A + S + En - 128 * 0) := by
    rw [show A + S + En - 128 * 0 = A + S + En by omega, hu4]; simp only [SymState.toState_getReg, cbSymS.res, RegFile.get, E.eval, BinOp.eval,
      hR3 .x10 (by decide), hR3 .x11 (by decide), hR3 .x6 (by decide), h10, h11, h6, bv_ofNat_add]
  have h30s : u4.getReg .x30 = BitVec.ofNat 64 (A + S + 8 * n) := by
    rw [hregS .x30 (by decide), hreg3 .x30 (by decide), h30a]
  -- the mirrored half
  obtain ⟨u5, hstM, h5pc, hm5, hmo5, hreg5⟩ :=
    cb_mir_loop hcode (A + S) (A + S + En) (A + S + 8 * n) m (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) m 0 u4 (by omega) (by omega) hpcS h7s h28s h30s
  have hR5 : ∀ r', r' ∉ cbRowClob → u5.getReg r' = u.getReg r' := fun r' hr' => by
    rw [hreg5 r' (fun h => hr' (cbMClob_sub _ h)), hregS r' (fun h => hr' (cbS_sub _ h)), hR3 r' hr']
  -- words 132 to 135
  have hstT := symRun_reloc cbSymT cbIndepT (cbCode hcode 132 4 (by decide)) u5 h5pc
    (by simp [Result.obligs, cbSymT.res, Oblig.all])
  set v := cbSymT.res.st.toState u5 (cbSymT.res.pc.eval u5 + ((C + BitVec.ofNat 64 (4 * 132)) - 0x1000#64))
    with hv
  have hregT : RegsPreserved [.x6, .x10, .x14] u5 v := SymState.regsPreserved (by decide) u5 _
  have hmemT : ∀ a, v.getMem a = u5.getMem a := SymState.memEq_of_nil rfl u5 _
  refine ⟨v, Steps.of_eq (((hstA.trans hstN).trans hstS).trans (hstM.trans hstT))
    (by simp [cbSymA.res, cbSymS.res, cbSymT.res]; omega)
    (by simp [cbSymA.res, cbSymS.res, cbSymT.res]; omega), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hv]
    simp only [SymState.toState_pc, cbSymT.res]
    rw [E_eval_ite]
    refine pc_branch C _ _ _ ?_ 132 3 136 _ _ rfl rfl
    simp only [CmpOp.eval, E.eval, BinOp.eval]
    rw [bne_iff_ne, ne_eq]
    rw [hR5 .x14 (by decide), h14, show BitVec.ofNat 64 r + 18446744073709551615#64 = BitVec.ofNat 64 (r - 1) by
      rw [show (18446744073709551615#64 : Word) = BitVec.ofNat 64 (2 ^ 64 - 1) by rfl, bv_ofNat_add]
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]; omega]
    constructor
    · intro h h0; apply h; rw [h0]
    · intro h h0; apply h
      have := congrArg BitVec.toNat h0
      rw [bv_ofNat_toNat_of_lt (by omega)] at this; simpa using this
  · rw [hv]; simp only [SymState.toState_getReg, cbSymT.res, RegFile.get, E.eval, BinOp.eval,
      hR5 .x10 (by decide), hR5 .x11 (by decide), h10, h11, bv_ofNat_add]
  · rw [hv]; simp only [SymState.toState_getReg, cbSymT.res, RegFile.get, E.eval, BinOp.eval,
      hR5 .x6 (by decide), hR5 .x12 (by decide), h6, h12, bv_ofNat_add]
  · rw [hv]; simp only [SymState.toState_getReg, cbSymT.res, RegFile.get, E.eval, BinOp.eval,
      hR5 .x14 (by decide), h14]
    rw [show (18446744073709551615#64 : Word) = BitVec.ofNat 64 (2 ^ 64 - 1) by rfl, bv_ofNat_add]
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]; omega
  · intro j' hj'
    rw [hmemT]
    by_cases hmir : j' < En / 8 ∧ En / 8 - 1 - j' < 16 * m
    · obtain ⟨hj1, hj2⟩ := hmir
      have := hm5 (En / 8 - 1 - j') (by omega) hj2
      rw [show A + S + En - 8 - 8 * (En / 8 - 1 - j') = A + S + 8 * j' by omega] at this
      rw [this, hmemS, hm3 (En / 8 - 1 - j') (by omega) (by omega), hsym j' hj1]
    · rw [hmo5 _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega), hmemS]
      exact hm3 j' (by omega) (by omega)
  · intro a ha
    rw [hmemT, hmo5 a (by omega), hmemS, hmo3 a (by omega), hmemA]
  · intro r' hr'
    rw [hregT r' (fun h => hr' (cbT_sub _ h)), hR5 r' (fun h => hr' (cbRowClob_sub _ h))]

omit hcode in
theorem cbS_mul8 (l : Fin 4) (x : Nat) : cbS l * x % 8 = 0 := by
  rw [cbS, Nat.mul_assoc]; exact Nat.mul_mod_right 8 _

omit hcode in
theorem cbS_succ (l : Fin 4) (x : Nat) : cbS l * (x + 1) = cbS l * x + cbS l := Nat.mul_succ _ _

omit hcode in
theorem cbS_mono (l : Fin 4) {x y : Nat} (h : x ≤ y) : cbS l * x ≤ cbS l * y := Nat.mul_le_mul_left _ h

theorem cb_rows (l : Fin 4) (R : Nat) (hR : R ≤ denseB l) :
    ∀ k i (u : MachineState), i + k = R + 1 → 1 ≤ i → 1 ≤ k →
      u.pc = C + BitVec.ofNat 64 (4 * 3) →
      u.getReg .x10 = BitVec.ofNat 64 (denseCountBase l + cbS l * (i - 1)) →
      u.getReg .x11 = BitVec.ofNat 64 (cbS l) →
      u.getReg .x12 = BitVec.ofNat 64 (8 * (htW l - 1)) → u.getReg .x13 = BitVec.ofNat 64 (8 * htW l) →
      u.getReg .x6 = BitVec.ofNat 64 (8 * (i * (htW l - 1)) + 8) → u.getReg .x14 = BitVec.ofNat 64 k →
      CbDone l u i → CbZero l u i R → CbPad l u →
      ∃ v, Steps image u (cbRowsSteps l i k) (cbRowsSteps l i k) v ∧ v.pc = C + BitVec.ofNat 64 (4 * 136) ∧
        CbDone l v (R + 1) ∧
        (∀ a : Word, (a.toNat < denseCountBase l ∨ cbEnd l R ≤ a.toNat) → v.getMem a = u.getMem a) ∧
        RegsPreserved cbClob u v := by
  obtain ⟨hw2, hwB, hTop, hB8, hlag, hS20, hE20, hb20, hb2, hUb, hW20⟩ := cbFacts l
  obtain ⟨hF1, hF2, hF3, hF4⟩ := cbFacts2 l
  have hSdef : cbS l = 8 * (denseU l + 1) := rfl
  have hEndR : cbEnd l R = denseCountBase l + cbS l * (R + 1) := rfl
  intro k
  induction k with
  | zero => intro i u _ _ hk; omega
  | succ k ih =>
    intro i u hik hi1 _ hpc h10 h11 h12 h13 h6 h14 hD hZ hP
    have hiR : i ≤ R := by omega
    have hiB : i ≤ denseB l := by omega
    have hSi : cbS l * i = cbS l * (i - 1) + cbS l := by
      rw [← cbS_succ]; congr 1; omega
    have hSR : cbS l * i + cbS l ≤ cbS l * (R + 1) := by rw [← cbS_succ]; exact cbS_mono l (by omega)
    have hSR' : cbS l * (R + 1) ≤ cbS l * (denseB l + 1) := cbS_mono l (by omega)
    have hiw : i * (htW l - 1) ≤ denseB l * (htW l - 1) := Nat.mul_le_mul_right _ hiB
    have hiw1 : htW l - 1 ≤ i * (htW l - 1) := Nat.le_mul_of_pos_left _ (by omega)
    have hm1 := cbS_mul8 l (i - 1)
    have hEndF : cbEnd l (denseB l) = denseCountBase l + cbS l * (denseB l + 1) := rfl
    set En := 8 * (i * (htW l - 1)) + 8 with hEn_def
    set N := 16 * ((En / 16 + 31) / 16) with hNdef
    have hgdef : cbG l i = (En / 16 + 31) / 16 := rfl
    have hmdef : cbMn l i = (En - 8 * (En / 16 + 16) + 127) / 128 := rfl
    have hNU : N ≤ denseU l + 1 := by rw [hNdef]; omega
    -- the row
    obtain ⟨v, hst, hpcv, h10v, h6v, h14v, hmv, hmov, hregv⟩ :=
      cb_row hcode u hpc (denseCountBase l + cbS l * (i - 1)) (cbS l) (8 * (htW l - 1)) (8 * htW l)
        En (k + 1)
        (fun j => cnt (htW l) (i - 1) j) (fun j => if htW l ≤ j then cnt (htW l) (i - 1) (j - htW l) else 0)
        (fun j => cnt (htW l) i j)
        hS20 (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (fun j _ => by
          have := cnt_slide (htW l) (i - 1) j (by omega)
          rw [show i - 1 + 1 = i by omega] at this; exact this)
        (fun q hq => by
          show cnt (htW l) i (En / 8 - 1 - q) = cnt (htW l) i q
          have := cnt_symm (htW l) (by omega) i q (by omega)
          rw [show En / 8 - 1 - q = i * (htW l - 1) - q by omega]; exact this)
        h10 h11 h12 h13 h6 h14
        (fun j' hj' => hD (i - 1) (by omega) j' (by omega))
        (fun j' hj' => by
          have hjU : j' ≤ denseU l := by omega
          by_cases hwj : htW l ≤ j'
          · rw [if_pos hwj, show denseCountBase l + cbS l * (i - 1) - 8 * htW l + 8 * j' =
                denseCountBase l + cbS l * (i - 1) + 8 * (j' - htW l) by omega]
            exact hD (i - 1) (by omega) (j' - htW l) (by omega)
          · rw [if_neg hwj]
            by_cases hi2 : 2 ≤ i
            · have hS2 : cbS l * (i - 1) = cbS l * (i - 2) + cbS l := by
                rw [← cbS_succ]; congr 1; omega
              rw [show denseCountBase l + cbS l * (i - 1) - 8 * htW l + 8 * j' =
                  denseCountBase l + cbS l * (i - 2) + 8 * (denseU l + 1 + j' - htW l) by omega,
                hD (i - 2) (by omega) (denseU l + 1 + j' - htW l) (by omega)]
              have hle : (i - 2) * (htW l - 1) ≤ (denseB l - 2) * (htW l - 1) := Nat.mul_le_mul_right _ (by omega)
              rw [cnt_eq_zero_of_lt (by omega)]
            · have hi : i = 1 := by omega
              subst hi
              rw [show denseCountBase l + cbS l * (1 - 1) - 8 * htW l + 8 * j' =
                  denseCountBase l - 8 * ((htW l - 1 - j') + 1) by
                rw [Nat.sub_self, Nat.mul_zero]; omega]
              exact hP (htW l - 1 - j') (by omega))
    rw [← hgdef, ← hmdef] at hst
    -- the invariants after the row
    have hD' : CbDone l v (i + 1) := by
      intro i' hi' j hj
      by_cases hii : i' = i
      · subst hii
        by_cases hjn : j < N ∨ j < En / 8
        · rw [show denseCountBase l + cbS l * i' + 8 * j = denseCountBase l + cbS l * (i' - 1) + cbS l + 8 * j by
            omega]
          exact hmv j hjn
        · rw [hmov _ (Or.inr (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)),
            hZ i' le_rfl hiR j hj, cnt_eq_zero_of_lt (by omega)]
      · have hle : cbS l * i' ≤ cbS l * (i - 1) := cbS_mono l (by omega)
        rw [hmov _ (Or.inl (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega))]
        exact hD i' (by omega) j hj
    have hZ' : CbZero l v (i + 1) R := by
      intro i' h1 h2 j hj
      have hle : cbS l * (i + 1) ≤ cbS l * i' := cbS_mono l h1
      have hle2 : cbS l * i' ≤ cbS l * R := cbS_mono l h2
      have hR1 := cbS_succ l R
      have hi1' := cbS_succ l i
      rw [hmov _ (Or.inr (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega))]
      exact hZ i' (by omega) h2 j hj
    have hP' : CbPad l v := by
      intro k' hk'
      rw [hmov _ (Or.inl (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega))]
      exact hP k' hk'
    have hframe : ∀ a : Word, (a.toNat < denseCountBase l ∨ cbEnd l R ≤ a.toNat) →
        v.getMem a = u.getMem a := by
      intro a ha
      apply hmov; omega
    have hrow : cbRowSteps l i = 14 + 84 * cbG l i + 35 * cbMn l i := rfl
    by_cases hk0 : k = 0
    · subst hk0
      have hiR' : i = R := by omega
      refine ⟨v, Steps.of_eq hst (by simp only [cbRowsSteps, hrow]; omega)
          (by simp only [cbRowsSteps, hrow]; omega),
        by rw [hpcv, if_neg (by omega)], by rw [← hiR']; exact hD', hframe, hregv⟩
    · obtain ⟨t, hst2, hpct, hDt, hmot, hregt⟩ := ih (i + 1) v (by omega) (by omega) (by omega)
        (by rw [hpcv, if_pos (by omega)])
        (by rw [h10v]; congr 1; rw [show i + 1 - 1 = i by omega]; omega)
        (by rw [hregv .x11 (by decide), h11]) (by rw [hregv .x12 (by decide), h12])
        (by rw [hregv .x13 (by decide), h13])
        (by rw [h6v]; congr 1; rw [hEn_def, Nat.add_mul, Nat.one_mul]; omega)
        (by rw [h14v, Nat.add_sub_cancel]) hD' hZ' hP'
      refine ⟨t, Steps.of_eq (hst.trans hst2) (by simp only [cbRowsSteps, hrow])
          (by simp only [cbRowsSteps, hrow]),
        hpct, hDt, fun a ha => by rw [hmot a ha, hframe a ha],
        hregv.trans hregt (fun _ h => h) (fun _ h => h)⟩

/-- Steps of one `cbuild` call for layer `l` with rows `1 .. R`. -/
def cbLayerSteps (l : Fin 4) (R : Nat) : Nat := 3 + 1 + cbRowsSteps l 1 R + 1

/-- One `cbuild` call: from its first word with the layer's parameters to the return address in `t6`. -/
theorem cb_layer (l : Fin 4) (R : Nat) (hR1 : 1 ≤ R) (hR : R ≤ denseB l) (u : MachineState)
    {I : Word} (hcc : CbCode image C I) (hpc : u.pc = I)
    (h10 : u.getReg .x10 = BitVec.ofNat 64 (denseCountBase l)) (h11 : u.getReg .x11 = BitVec.ofNat 64 (cbS l))
    (h12 : u.getReg .x12 = BitVec.ofNat 64 (8 * (htW l - 1))) (h13 : u.getReg .x13 = BitVec.ofNat 64 (8 * htW l))
    (h14 : u.getReg .x14 = BitVec.ofNat 64 R)
    (hZ : CbZero l u 0 R) (hP : CbPad l u) :
    ∃ v, Steps image u (cbLayerSteps l R) (cbLayerSteps l R) v ∧ v.pc = u.getReg .x31 &&& ~~~1#64 ∧
      CbDone l v (R + 1) ∧
      (∀ a : Word, (a.toNat < denseCountBase l ∨ cbEnd l R ≤ a.toNat) → v.getMem a = u.getMem a) ∧
      RegsPreserved cbClob u v := by
  obtain ⟨hw2, hwB, hTop, hB8, hlag, hS20, hE20, hb20, hb2, hUb, hW20⟩ := cbFacts l
  have hSR' : cbS l * (R + 1) ≤ cbS l * (denseB l + 1) := cbS_mono l (by omega)
  have hS1 : cbS l * 1 = cbS l := Nat.mul_one _
  have hSR1 : cbS l * 1 ≤ cbS l * (R + 1) := cbS_mono l (by omega)
  have hSdef : cbS l = 8 * (denseU l + 1) := rfl
  have hEndB : denseCountBase l < cbEnd l R := by
    have h1 : cbS l * 1 ≤ cbS l * R := cbS_mono l hR1
    unfold cbEnd; omega
  -- words 0 to 2
  have hobl : cbSymI.res.obligs u := by
    simp only [Result.obligs, cbSymI.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h10, BitVec.add_zero]
    apply accessValid_of_nat <;> simp only [MEMORY_BYTES, BitVec.toNat_ofNat] <;> omega
  obtain ⟨-, hI, offI, hjI, hoffI⟩ := hcc
  have hstI := symRun_reloc cbSymI cbIndepI hI u hpc hobl
  set u1 := cbSymI.res.st.toState u (cbSymI.res.pc.eval u + (I - 0x1000#64)) with hu1
  have hregI : RegsPreserved [.x5, .x6] u u1 := SymState.regsPreserved (by decide) u _
  have hmI0 : u1.getMem (BitVec.ofNat 64 (denseCountBase l)) = 1#64 := by
    rw [hu1]; simp only [SymState.toState_getMem, cbSymI.res, memEval, Addr.eval, E.eval, BinOp.eval, h10,
      BitVec.add_zero, ↓reduceIte]
  have hmIo : ∀ a, a ≠ BitVec.ofNat 64 (denseCountBase l) → u1.getMem a = u.getMem a := by
    intro a ha
    rw [hu1]; simp only [SymState.toState_getMem, cbSymI.res, memEval, Addr.eval, E.eval, h10, BitVec.add_zero,
      ha, ↓reduceIte]
  have hu1pc0 : u1.pc = I + 12#64 := by
    rw [hu1]; simp only [SymState.toState_pc, cbSymI.res, E.eval]
    first | exact bv_reloc_pc0 I 12#64 | (rw [← bv_reloc_pc0 I 12#64]; rfl)
  have hu1_6 : u1.getReg .x6 = BitVec.ofNat 64 (8 * (1 * (htW l - 1)) + 8) := by
    rw [hu1]; simp only [SymState.toState_getReg, cbSymI.res, RegFile.get, E.eval, BinOp.eval, h12, bv_ofNat_add]
    congr 1; omega
  have hne0 : ∀ j, 0 < j → j ≤ denseU l →
      BitVec.ofNat 64 (denseCountBase l + cbS l * 0 + 8 * j) ≠ BitVec.ofNat 64 (denseCountBase l) := by
    intro j h1 h2; exact bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have hD1 : CbDone l u1 1 := by
    intro i' hi' j hj
    obtain rfl : i' = 0 := by omega
    rw [cnt_zero]
    by_cases hj0 : j = 0
    · subst hj0; rw [if_pos rfl, show denseCountBase l + cbS l * 0 + 8 * 0 = denseCountBase l by omega, hmI0]
    · rw [if_neg hj0, hmIo _ (hne0 j (by omega) hj), hZ 0 le_rfl (by omega) j hj]
  have hZ1 : CbZero l u1 1 R := by
    intro i' h1 h2 j hj
    have hle : cbS l * 1 ≤ cbS l * i' := cbS_mono l h1
    have hle2 : cbS l * i' ≤ cbS l * R := cbS_mono l h2
    have hRs := cbS_succ l R
    rw [hmIo _ (bv_ne_of_toNat_ne (by omega) (by omega) (by omega))]
    exact hZ i' (by omega) h2 j hj
  have hP1 : CbPad l u1 := by
    intro k hk
    rw [hmIo _ (bv_ne_of_toNat_ne (by omega) (by omega) (by omega))]
    exact hP k hk
  -- the stub's `jal zero` to the row loop
  have hstJI : Steps image u1 1 1 (u1.setPC (u1.pc + signExtend21 offI)) := Steps.of_jal_x (hjI u1 hu1pc0)
  set u1' := u1.setPC (u1.pc + signExtend21 offI) with hu1'
  have hu1pc : u1'.pc = C + BitVec.ofNat 64 (4 * 3) := by
    rw [hu1']; show u1.pc + signExtend21 offI = _; rw [hu1pc0, hoffI]
  have hg' : ∀ r, u1'.getReg r = u1.getReg r := fun r => by rw [hu1', MachineState.getReg_setPC]
  have hm' : ∀ a, u1'.getMem a = u1.getMem a := fun a => by rw [hu1', MachineState.getMem_setPC]
  obtain ⟨u2, hstR, hu2pc, hD2, hmo2, hreg2⟩ := cb_rows hcode l R hR R 1 u1' (by omega) le_rfl hR1 hu1pc
    (by rw [hg', hregI .x10 (by decide), h10]; simp)
    (by rw [hg', hregI .x11 (by decide), h11]) (by rw [hg', hregI .x12 (by decide), h12])
    (by rw [hg', hregI .x13 (by decide), h13]) (by rw [hg']; exact hu1_6) (by rw [hg', hregI .x14 (by decide), h14])
    (fun i' hi j hj => by rw [hm']; exact hD1 i' hi j hj) (fun i' h1 h2 j hj => by rw [hm']; exact hZ1 i' h1 h2 j hj)
    (fun k hk => by rw [hm']; exact hP1 k hk)
  -- word 136: `jalr zero, 0(t6)`
  have hf : fetch image u2 = some (.base (.JALR .x0 .x31 0#12)) := by
    rw [CodeAt.fetch_at (cbCode hcode 136 1 (by decide)) 0 0x000f8067#32 rfl u2
      (by rw [hu2pc]; exact (BitVec.add_zero _).symm)]; rfl
  have hstJ := Steps.of_jalr0 hf
  have h31 : u2.getReg .x31 = u.getReg .x31 := by
    rw [hreg2 .x31 (by decide), hg', hregI .x31 (by decide)]
  refine ⟨_, Steps.of_eq (((hstI.trans hstJI).trans hstR).trans hstJ) (by simp [cbSymI.res, cbLayerSteps])
      (by simp [cbSymI.res, cbLayerSteps]), ?_, ?_, ?_, ?_⟩
  · show u2.getReg .x31 &&& ~~~1#64 = _; rw [h31]
  · intro i' hi' j hj; rw [MachineState.getMem_setPC]; exact hD2 i' hi' j hj
  · intro a ha
    rw [MachineState.getMem_setPC, hmo2 a ha, hm']
    apply hmIo; intro h; rw [h, bv_ofNat_toNat_of_lt (by omega)] at ha; omega
  · intro r hr
    rw [MachineState.getReg_setPC, hreg2 r hr, hg', hregI r (fun h => hr (cbI_sub _ h))]

end

/-! ### The drivers: four parameter blocks and calls, then the callee -/

/-- `jal t6, cbuild` from `P`: the layer's rows, back at `P + 4`. -/
theorem cb_call {image : Image} {C I : Word} (hcode : CbCode image C I) (l : Fin 4) (R : Nat)
    (hR1 : 1 ≤ R) (hR : R ≤ denseB l) (u : MachineState) (P : Word) (off : BitVec 21) (hpc : u.pc = P)
    (hf : fetch image u = some (.base (.JAL .x31 off))) (hoff : P + signExtend21 off = I)
    (hal : (P + 4#64) &&& ~~~1#64 = P + 4#64)
    (h10 : u.getReg .x10 = BitVec.ofNat 64 (denseCountBase l)) (h11 : u.getReg .x11 = BitVec.ofNat 64 (cbS l))
    (h12 : u.getReg .x12 = BitVec.ofNat 64 (8 * (htW l - 1))) (h13 : u.getReg .x13 = BitVec.ofNat 64 (8 * htW l))
    (h14 : u.getReg .x14 = BitVec.ofNat 64 R) (hZ : CbZero l u 0 R) (hP : CbPad l u) :
    ∃ v, Steps image u (1 + cbLayerSteps l R) (1 + cbLayerSteps l R) v ∧ v.pc = P + 4#64 ∧
      CbDone l v (R + 1) ∧
      (∀ a : Word, (a.toNat < denseCountBase l ∨ cbEnd l R ≤ a.toNat) → v.getMem a = u.getMem a) ∧
      RegsPreserved (.x31 :: cbClob) u v := by
  have hst := Steps.of_jal_x hf
  set u1 := (u.setReg .x31 (u.pc + 4#64)).setPC (u.pc + signExtend21 off) with hu1
  have hg : ∀ r, r ≠ .x31 → u1.getReg r = u.getReg r := fun r hr => by
    rw [hu1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hr)]
  have hm : ∀ a, u1.getMem a = u.getMem a := fun a => by
    rw [hu1, MachineState.getMem_setPC, MachineState.getMem_setReg]
  obtain ⟨v, hstL, hpcv, hD, hmo, hreg⟩ := cb_layer hcode.1 l R hR1 hR u1 hcode (by rw [hu1]; show u.pc + _ = _; rw [hpc, hoff])
    (by rw [hg _ (by decide), h10]) (by rw [hg _ (by decide), h11]) (by rw [hg _ (by decide), h12])
    (by rw [hg _ (by decide), h13]) (by rw [hg _ (by decide), h14])
    (fun i' h1 h2 j hj => by rw [hm]; exact hZ i' h1 h2 j hj) (fun k hk => by rw [hm]; exact hP k hk)
  have h31 : u1.getReg .x31 = P + 4#64 := by
    rw [hu1, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hpc]
  refine ⟨v, Steps.of_eq (hst.trans hstL) rfl rfl, by rw [hpcv, h31, hal], hD,
    fun a ha => by rw [hmo a ha, hm], fun r hr => ?_⟩
  rw [hreg r (fun h => hr (List.mem_cons_of_mem _ h)), hg r (fun h => hr (by rw [h]; exact List.mem_cons_self))]

def drvBlkP0 : List (BitVec 32) := [0x00fc7537#32, 0x1d850513#32, 0x000015b7#32, 0xd2858593#32, 0x11800613#32, 0x12000693#32, 0x00c00713#32]
shrincs_block drvSymP0 := symRun {} drvBlkP0 0x1000#64 9
theorem drvIndepP0 : allPcIndep drvBlkP0 = true := by decide

theorem drv_P0 {image : Image} {P : Word} (hc : CodeAt image P drvBlkP0) (u : MachineState) (hpc : u.pc = P) :
    ∃ v, Steps image u 7 7 v ∧ v.pc = P + 28#64 ∧
      v.getReg .x10 = BitVec.ofNat 64 (denseCountBase 0) ∧ v.getReg .x11 = BitVec.ofNat 64 (cbS 0) ∧
      v.getReg .x12 = BitVec.ofNat 64 (8 * (htW 0 - 1)) ∧ v.getReg .x13 = BitVec.ofNat 64 (8 * htW 0) ∧
      v.getReg .x14 = BitVec.ofNat 64 12 ∧ (∀ a, v.getMem a = u.getMem a) ∧
      RegsPreserved [.x10, .x11, .x12, .x13, .x14] u v := by
  have hst := symRun_reloc drvSymP0 drvIndepP0 hc u hpc (by simp [Result.obligs, drvSymP0.res, Oblig.all])
  refine ⟨_, hst, ?_, ?_, ?_, ?_, ?_, ?_, SymState.memEq_of_nil rfl u _, SymState.regsPreserved (by decide) u _⟩
  · simp only [SymState.toState_pc, drvSymP0.res, E.eval]; first | exact bv_reloc_pc0 P 28#64 | (rw [← bv_reloc_pc0 P 28#64]; rfl)
  all_goals (simp only [SymState.toState_getReg, drvSymP0.res, RegFile.get, E.eval, BinOp.eval]; try decide)

def drvBlkP1 : List (BitVec 32) := [0x00fd2537#32, 0xe9050513#32, 0x000015b7#32, 0xe7858593#32, 0x15000613#32, 0x15800693#32, 0x00b00713#32]
shrincs_block drvSymP1 := symRun {} drvBlkP1 0x1000#64 9
theorem drvIndepP1 : allPcIndep drvBlkP1 = true := by decide

theorem drv_P1 {image : Image} {P : Word} (hc : CodeAt image P drvBlkP1) (u : MachineState) (hpc : u.pc = P) :
    ∃ v, Steps image u 7 7 v ∧ v.pc = P + 28#64 ∧
      v.getReg .x10 = BitVec.ofNat 64 (denseCountBase 1) ∧ v.getReg .x11 = BitVec.ofNat 64 (cbS 1) ∧
      v.getReg .x12 = BitVec.ofNat 64 (8 * (htW 1 - 1)) ∧ v.getReg .x13 = BitVec.ofNat 64 (8 * htW 1) ∧
      v.getReg .x14 = BitVec.ofNat 64 11 ∧ (∀ a, v.getMem a = u.getMem a) ∧
      RegsPreserved [.x10, .x11, .x12, .x13, .x14] u v := by
  have hst := symRun_reloc drvSymP1 drvIndepP1 hc u hpc (by simp [Result.obligs, drvSymP1.res, Oblig.all])
  refine ⟨_, hst, ?_, ?_, ?_, ?_, ?_, ?_, SymState.memEq_of_nil rfl u _, SymState.regsPreserved (by decide) u _⟩
  · simp only [SymState.toState_pc, drvSymP1.res, E.eval]; first | exact bv_reloc_pc0 P 28#64 | (rw [← bv_reloc_pc0 P 28#64]; rfl)
  all_goals (simp only [SymState.toState_getReg, drvSymP1.res, RegFile.get, E.eval, BinOp.eval]; try decide)

def drvBlkP2 : List (BitVec 32) := [0x00fdd537#32, 0xdd850513#32, 0x000015b7#32, 0x19058593#32, 0x19800613#32, 0x1a000693#32, 0x00b00713#32]
shrincs_block drvSymP2 := symRun {} drvBlkP2 0x1000#64 9
theorem drvIndepP2 : allPcIndep drvBlkP2 = true := by decide

theorem drv_P2 {image : Image} {P : Word} (hc : CodeAt image P drvBlkP2) (u : MachineState) (hpc : u.pc = P) :
    ∃ v, Steps image u 7 7 v ∧ v.pc = P + 28#64 ∧
      v.getReg .x10 = BitVec.ofNat 64 (denseCountBase 2) ∧ v.getReg .x11 = BitVec.ofNat 64 (cbS 2) ∧
      v.getReg .x12 = BitVec.ofNat 64 (8 * (htW 2 - 1)) ∧ v.getReg .x13 = BitVec.ofNat 64 (8 * htW 2) ∧
      v.getReg .x14 = BitVec.ofNat 64 11 ∧ (∀ a, v.getMem a = u.getMem a) ∧
      RegsPreserved [.x10, .x11, .x12, .x13, .x14] u v := by
  have hst := symRun_reloc drvSymP2 drvIndepP2 hc u hpc (by simp [Result.obligs, drvSymP2.res, Oblig.all])
  refine ⟨_, hst, ?_, ?_, ?_, ?_, ?_, ?_, SymState.memEq_of_nil rfl u _, SymState.regsPreserved (by decide) u _⟩
  · simp only [SymState.toState_pc, drvSymP2.res, E.eval]; first | exact bv_reloc_pc0 P 28#64 | (rw [← bv_reloc_pc0 P 28#64]; rfl)
  all_goals (simp only [SymState.toState_getReg, drvSymP2.res, RegFile.get, E.eval, BinOp.eval]; try decide)

def drvBlkP3 : List (BitVec 32) := [0x00fea537#32, 0x33050513#32, 0x000015b7#32, 0x54858593#32, 0x22000613#32, 0x22800693#32, 0x00a00713#32]
shrincs_block drvSymP3 := symRun {} drvBlkP3 0x1000#64 9
theorem drvIndepP3 : allPcIndep drvBlkP3 = true := by decide

theorem drv_P3 {image : Image} {P : Word} (hc : CodeAt image P drvBlkP3) (u : MachineState) (hpc : u.pc = P) :
    ∃ v, Steps image u 7 7 v ∧ v.pc = P + 28#64 ∧
      v.getReg .x10 = BitVec.ofNat 64 (denseCountBase 3) ∧ v.getReg .x11 = BitVec.ofNat 64 (cbS 3) ∧
      v.getReg .x12 = BitVec.ofNat 64 (8 * (htW 3 - 1)) ∧ v.getReg .x13 = BitVec.ofNat 64 (8 * htW 3) ∧
      v.getReg .x14 = BitVec.ofNat 64 10 ∧ (∀ a, v.getMem a = u.getMem a) ∧
      RegsPreserved [.x10, .x11, .x12, .x13, .x14] u v := by
  have hst := symRun_reloc drvSymP3 drvIndepP3 hc u hpc (by simp [Result.obligs, drvSymP3.res, Oblig.all])
  refine ⟨_, hst, ?_, ?_, ?_, ?_, ?_, ?_, SymState.memEq_of_nil rfl u _, SymState.regsPreserved (by decide) u _⟩
  · simp only [SymState.toState_pc, drvSymP3.res, E.eval]; first | exact bv_reloc_pc0 P 28#64 | (rw [← bv_reloc_pc0 P 28#64]; rfl)
  all_goals (simp only [SymState.toState_getReg, drvSymP3.res, RegFile.get, E.eval, BinOp.eval]; try decide)

def drvBlkC1 : List (BitVec 32) := [0x00fd2537#32, 0xe9050513#32, 0x15058593#32, 0x15000613#32, 0x15800693#32, 0x00b00713#32]
shrincs_block drvSymC1 := symRun {} drvBlkC1 0x1000#64 8
theorem drvIndepC1 : allPcIndep drvBlkC1 = true := by decide

/-- Layer 1's chained driver block: `a1` already holds layer 0's row stride (`cbuild` leaves `a1` alone), so one
`addi` moves it to layer 1's. -/
theorem drv_PC1 {image : Image} {P : Word} (hc : CodeAt image P drvBlkC1) (u : MachineState) (hpc : u.pc = P)
    (h11 : u.getReg .x11 = BitVec.ofNat 64 (cbS 0)) :
    ∃ v, Steps image u 6 6 v ∧ v.pc = P + 24#64 ∧
      v.getReg .x10 = BitVec.ofNat 64 (denseCountBase 1) ∧ v.getReg .x11 = BitVec.ofNat 64 (cbS 1) ∧
      v.getReg .x12 = BitVec.ofNat 64 (8 * (htW 1 - 1)) ∧ v.getReg .x13 = BitVec.ofNat 64 (8 * htW 1) ∧
      v.getReg .x14 = BitVec.ofNat 64 11 ∧ (∀ a, v.getMem a = u.getMem a) ∧
      RegsPreserved [.x10, .x11, .x12, .x13, .x14] u v := by
  have hst := symRun_reloc drvSymC1 drvIndepC1 hc u hpc (by simp [Result.obligs, drvSymC1.res, Oblig.all])
  refine ⟨_, hst, ?_, ?_, ?_, ?_, ?_, ?_, SymState.memEq_of_nil rfl u _, SymState.regsPreserved (by decide) u _⟩
  · simp only [SymState.toState_pc, drvSymC1.res, E.eval]; first | exact bv_reloc_pc0 P 24#64 | (rw [← bv_reloc_pc0 P 24#64]; rfl)
  all_goals (simp only [SymState.toState_getReg, drvSymC1.res, RegFile.get, E.eval, BinOp.eval]; try decide)
  all_goals (rw [h11]; decide)

def drvBlkC2 : List (BitVec 32) := [0x00fdd537#32, 0xdd850513#32, 0x31858593#32, 0x19800613#32, 0x1a000693#32, 0x00b00713#32]
shrincs_block drvSymC2 := symRun {} drvBlkC2 0x1000#64 8
theorem drvIndepC2 : allPcIndep drvBlkC2 = true := by decide

/-- Layer 2's chained driver block: `a1` already holds layer 1's row stride (`cbuild` leaves `a1` alone), so one
`addi` moves it to layer 2's. -/
theorem drv_PC2 {image : Image} {P : Word} (hc : CodeAt image P drvBlkC2) (u : MachineState) (hpc : u.pc = P)
    (h11 : u.getReg .x11 = BitVec.ofNat 64 (cbS 1)) :
    ∃ v, Steps image u 6 6 v ∧ v.pc = P + 24#64 ∧
      v.getReg .x10 = BitVec.ofNat 64 (denseCountBase 2) ∧ v.getReg .x11 = BitVec.ofNat 64 (cbS 2) ∧
      v.getReg .x12 = BitVec.ofNat 64 (8 * (htW 2 - 1)) ∧ v.getReg .x13 = BitVec.ofNat 64 (8 * htW 2) ∧
      v.getReg .x14 = BitVec.ofNat 64 11 ∧ (∀ a, v.getMem a = u.getMem a) ∧
      RegsPreserved [.x10, .x11, .x12, .x13, .x14] u v := by
  have hst := symRun_reloc drvSymC2 drvIndepC2 hc u hpc (by simp [Result.obligs, drvSymC2.res, Oblig.all])
  refine ⟨_, hst, ?_, ?_, ?_, ?_, ?_, ?_, SymState.memEq_of_nil rfl u _, SymState.regsPreserved (by decide) u _⟩
  · simp only [SymState.toState_pc, drvSymC2.res, E.eval]; first | exact bv_reloc_pc0 P 24#64 | (rw [← bv_reloc_pc0 P 24#64]; rfl)
  all_goals (simp only [SymState.toState_getReg, drvSymC2.res, RegFile.get, E.eval, BinOp.eval]; try decide)
  all_goals (rw [h11]; decide)

def drvBlkC3 : List (BitVec 32) := [0x00fea537#32, 0x33050513#32, 0x3b858593#32, 0x22000613#32, 0x22800693#32, 0x00a00713#32]
shrincs_block drvSymC3 := symRun {} drvBlkC3 0x1000#64 8
theorem drvIndepC3 : allPcIndep drvBlkC3 = true := by decide

/-- Layer 3's chained driver block: `a1` already holds layer 2's row stride (`cbuild` leaves `a1` alone), so one
`addi` moves it to layer 3's. -/
theorem drv_PC3 {image : Image} {P : Word} (hc : CodeAt image P drvBlkC3) (u : MachineState) (hpc : u.pc = P)
    (h11 : u.getReg .x11 = BitVec.ofNat 64 (cbS 2)) :
    ∃ v, Steps image u 6 6 v ∧ v.pc = P + 24#64 ∧
      v.getReg .x10 = BitVec.ofNat 64 (denseCountBase 3) ∧ v.getReg .x11 = BitVec.ofNat 64 (cbS 3) ∧
      v.getReg .x12 = BitVec.ofNat 64 (8 * (htW 3 - 1)) ∧ v.getReg .x13 = BitVec.ofNat 64 (8 * htW 3) ∧
      v.getReg .x14 = BitVec.ofNat 64 10 ∧ (∀ a, v.getMem a = u.getMem a) ∧
      RegsPreserved [.x10, .x11, .x12, .x13, .x14] u v := by
  have hst := symRun_reloc drvSymC3 drvIndepC3 hc u hpc (by simp [Result.obligs, drvSymC3.res, Oblig.all])
  refine ⟨_, hst, ?_, ?_, ?_, ?_, ?_, ?_, SymState.memEq_of_nil rfl u _, SymState.regsPreserved (by decide) u _⟩
  · simp only [SymState.toState_pc, drvSymC3.res, E.eval]; first | exact bv_reloc_pc0 P 24#64 | (rw [← bv_reloc_pc0 P 24#64]; rfl)
  all_goals (simp only [SymState.toState_getReg, drvSymC3.res, RegFile.get, E.eval, BinOp.eval]; try decide)
  all_goals (rw [h11]; decide)

/-! ### Chaining the four layers -/

theorem cbVals :
    denseCountBase 0 = 0xfc71d8 ∧ denseCountBase 1 = 0xfd1e90 ∧ denseCountBase 2 = 0xfdcdd8 ∧
    denseCountBase 3 = 0xfea330 ∧ cbS 0 = 3368 ∧ cbS 1 = 3704 ∧ cbS 2 = 4496 ∧ cbS 3 = 5448 ∧
    htW 0 = 36 ∧ htW 1 = 43 ∧ htW 2 = 52 ∧ htW 3 = 69 ∧
    denseU 0 = 420 ∧ denseU 1 = 462 ∧ denseU 2 = 561 ∧ denseU 3 = 680 ∧
    denseB 0 = 12 ∧ denseB 1 = 11 ∧ denseB 2 = 11 ∧ denseB 3 = 10 := by decide

theorem cbEndVals : cbEnd 0 12 = 0xfd1ce0 ∧ cbEnd 1 11 = 0xfdcc30 ∧ cbEnd 2 11 = 0xfea098 ∧
    cbEnd 3 10 = 0xff8d48 := by decide

def cbRegs : List Reg := [.x10, .x11, .x12, .x13, .x14] ++ .x31 :: cbClob

/-- One driver block plus its call: layer `l`'s rows `0 .. R`, from `Q` to `Q'`. -/
def CbLayerRun (image : Image) (l : Fin 4) (R : Nat) (Q Q' : Word) : Prop :=
  ∀ u : MachineState, u.pc = Q → CbZero l u 0 R → CbPad l u →
    ∃ v, Steps image u (8 + cbLayerSteps l R) (8 + cbLayerSteps l R) v ∧ v.pc = Q' ∧
      v.getReg .x11 = BitVec.ofNat 64 (cbS l) ∧ CbDone l v (R + 1) ∧
      (∀ a : Word, (a.toNat < denseCountBase l ∨ cbEnd l R ≤ a.toNat) → v.getMem a = u.getMem a) ∧
      RegsPreserved cbRegs u v

theorem drv_layer {image : Image} {C I P : Word} (hcode : CbCode image C I) (l : Fin 4) (R : Nat)
    (hR1 : 1 ≤ R) (hR : R ≤ denseB l)
    (hblk : ∀ u : MachineState, u.pc = P → ∃ v, Steps image u 7 7 v ∧ v.pc = P + 28#64 ∧
      v.getReg .x10 = BitVec.ofNat 64 (denseCountBase l) ∧ v.getReg .x11 = BitVec.ofNat 64 (cbS l) ∧
      v.getReg .x12 = BitVec.ofNat 64 (8 * (htW l - 1)) ∧ v.getReg .x13 = BitVec.ofNat 64 (8 * htW l) ∧
      v.getReg .x14 = BitVec.ofNat 64 R ∧ (∀ a, v.getMem a = u.getMem a) ∧
      RegsPreserved [.x10, .x11, .x12, .x13, .x14] u v)
    (off : BitVec 21) (hj : ∀ t : MachineState, t.pc = P + 28#64 → fetch image t = some (.base (.JAL .x31 off)))
    (hoff : P + 28#64 + signExtend21 off = I) (hal : (P + 28#64 + 4#64) &&& ~~~1#64 = P + 28#64 + 4#64) :
    CbLayerRun image l R P (P + 28#64 + 4#64) := by
  intro u hpc hZ hPd
  obtain ⟨v1, hs1, hpc1, h10, h11, h12, h13, h14, hm1, hr1⟩ := hblk u hpc
  have hZ1 : CbZero l v1 0 R := fun i' a b j hj => by rw [hm1]; exact hZ i' a b j hj
  have hP1 : CbPad l v1 := fun k hk => by rw [hm1]; exact hPd k hk
  obtain ⟨v, hs2, hpc2, hD, hfr, hr2⟩ := cb_call hcode l R hR1 hR v1 (P + 28#64) off hpc1 (hj v1 hpc1) hoff
    hal h10 h11 h12 h13 h14 hZ1 hP1
  refine ⟨v, Steps.of_eq (hs1.trans hs2) (by omega) (by omega), hpc2, by rw [hr2 .x11 (by decide), h11], hD,
    fun a ha => by rw [hfr a ha, hm1], fun r hr => ?_⟩
  rw [hr2 r (fun h => hr (by simp only [cbRegs, List.mem_append]; exact Or.inr h)),
    hr1 r (fun h => hr (by simp only [cbRegs, List.mem_append]; exact Or.inl h))]

/-- A chained driver block plus its call: as `CbLayerRun`, for a block that takes `a1` from the previous layer. -/
def CbLayerRunC (image : Image) (l : Fin 4) (R S0 : Nat) (Q Q' : Word) : Prop :=
  ∀ u : MachineState, u.pc = Q → u.getReg .x11 = BitVec.ofNat 64 S0 → CbZero l u 0 R → CbPad l u →
    ∃ v, Steps image u (7 + cbLayerSteps l R) (7 + cbLayerSteps l R) v ∧ v.pc = Q' ∧
      v.getReg .x11 = BitVec.ofNat 64 (cbS l) ∧ CbDone l v (R + 1) ∧
      (∀ a : Word, (a.toNat < denseCountBase l ∨ cbEnd l R ≤ a.toNat) → v.getMem a = u.getMem a) ∧
      RegsPreserved cbRegs u v

theorem drv_layerC {image : Image} {C I P : Word} (hcode : CbCode image C I) (l : Fin 4) (R S0 : Nat)
    (hR1 : 1 ≤ R) (hR : R ≤ denseB l)
    (hblk : ∀ u : MachineState, u.pc = P → u.getReg .x11 = BitVec.ofNat 64 S0 → ∃ v, Steps image u 6 6 v ∧
      v.pc = P + 24#64 ∧
      v.getReg .x10 = BitVec.ofNat 64 (denseCountBase l) ∧ v.getReg .x11 = BitVec.ofNat 64 (cbS l) ∧
      v.getReg .x12 = BitVec.ofNat 64 (8 * (htW l - 1)) ∧ v.getReg .x13 = BitVec.ofNat 64 (8 * htW l) ∧
      v.getReg .x14 = BitVec.ofNat 64 R ∧ (∀ a, v.getMem a = u.getMem a) ∧
      RegsPreserved [.x10, .x11, .x12, .x13, .x14] u v)
    (off : BitVec 21) (hj : ∀ t : MachineState, t.pc = P + 24#64 → fetch image t = some (.base (.JAL .x31 off)))
    (hoff : P + 24#64 + signExtend21 off = I) (hal : (P + 24#64 + 4#64) &&& ~~~1#64 = P + 24#64 + 4#64) :
    CbLayerRunC image l R S0 P (P + 24#64 + 4#64) := by
  intro u hpc hx hZ hPd
  obtain ⟨v1, hs1, hpc1, h10, h11, h12, h13, h14, hm1, hr1⟩ := hblk u hpc hx
  have hZ1 : CbZero l v1 0 R := fun i' a b j hj => by rw [hm1]; exact hZ i' a b j hj
  have hP1 : CbPad l v1 := fun k hk => by rw [hm1]; exact hPd k hk
  obtain ⟨v, hs2, hpc2, hD, hfr, hr2⟩ := cb_call hcode l R hR1 hR v1 (P + 24#64) off hpc1 (hj v1 hpc1) hoff
    hal h10 h11 h12 h13 h14 hZ1 hP1
  refine ⟨v, Steps.of_eq (hs1.trans hs2) (by omega) (by omega), hpc2, by rw [hr2 .x11 (by decide), h11], hD,
    fun a ha => by rw [hfr a ha, hm1], fun r hr => ?_⟩
  rw [hr2 r (fun h => hr (by simp only [cbRegs, List.mem_append]; exact Or.inr h)),
    hr1 r (fun h => hr (by simp only [cbRegs, List.mem_append]; exact Or.inl h))]

theorem cb_zero_of (l : Fin 4) (R : Nat) (hR : R ≤ denseB l) (u : MachineState)
    (hz : ∀ a : Word, denseCountBase l - 8 * htW l ≤ a.toNat → a.toNat < denseCountBase l + cbS l * (R + 1) →
      u.getMem a = 0) : CbZero l u 0 R ∧ CbPad l u := by
  obtain ⟨_, hw8, hend, _, _, _, _, _, _, _, _⟩ := cbFacts l
  have hS : cbS l = 8 * (denseU l + 1) := rfl
  have hm : cbS l * (R + 1) ≤ cbS l * (denseB l + 1) := cbS_mono l (by omega)
  constructor
  · intro i' _ hi j hj
    have h1 : cbS l * (i' + 1) ≤ cbS l * (R + 1) := cbS_mono l (by omega)
    have h2 := cbS_succ l i'
    have hlt : denseCountBase l + cbS l * i' + 8 * j < 2 ^ 64 := by omega
    apply hz <;> rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] <;> omega
  · intro k hk
    have hlt : denseCountBase l - 8 * (k + 1) < 2 ^ 64 := by omega
    have h0 := Nat.zero_le (cbS l)
    apply hz <;> rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] <;> omega

theorem cbDone_keep (l : Fin 4) (R : Nat) (hR : R ≤ denseB l) (u v : MachineState) (lo : Nat)
    (hD : CbDone l u (R + 1)) (hlo : denseCountBase l + cbS l * (R + 1) ≤ lo)
    (hf : ∀ a : Word, a.toNat < lo → v.getMem a = u.getMem a) : CbDone l v (R + 1) := by
  obtain ⟨_, _, hend, _, _, _, _, _, _, _, _⟩ := cbFacts l
  have hS : cbS l = 8 * (denseU l + 1) := rfl
  have hm : cbS l * (R + 1) ≤ cbS l * (denseB l + 1) := cbS_mono l (by omega)
  intro i' hi j hj
  have h1 : cbS l * (i' + 1) ≤ cbS l * (R + 1) := cbS_mono l (by omega)
  have h2 := cbS_succ l i'
  have hlt : denseCountBase l + cbS l * i' + 8 * j < 2 ^ 64 := by omega
  rw [hf _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; omega)]
  exact hD i' hi j hj

def cbChainSteps : Nat :=
  29 + cbLayerSteps 0 12 + cbLayerSteps 1 11 + cbLayerSteps 2 11 + cbLayerSteps 3 10

set_option maxRecDepth 100000 in
theorem cb_chain {image : Image} {Q0 Q1 Q2 Q3 Q4 : Word}
    (h0 : CbLayerRun image 0 12 Q0 Q1) (h1 : CbLayerRunC image 1 11 (cbS 0) Q1 Q2)
    (h2 : CbLayerRunC image 2 11 (cbS 1) Q2 Q3) (h3 : CbLayerRunC image 3 10 (cbS 2) Q3 Q4) (u : MachineState) (hpc : u.pc = Q0)
    (hz : ∀ a : Word, 0xfc70b8 ≤ a.toNat → a.toNat < 0xff8d48 → u.getMem a = 0) :
    ∃ v, Steps image u cbChainSteps cbChainSteps v ∧ v.pc = Q4 ∧
      CbDone 0 v (12 + 1) ∧ CbDone 1 v (11 + 1) ∧ CbDone 2 v (11 + 1) ∧ CbDone 3 v (10 + 1) ∧
      (∀ a : Word, (a.toNat < 0xfc71d8 ∨ 0xff8d80 ≤ a.toNat) → v.getMem a = u.getMem a) ∧
      RegsPreserved cbRegs u v := by
  obtain ⟨b0, b1, b2, b3, s0, s1, s2, s3, w0, w1, w2, w3, -, -, -, -, B0, B1, B2, B3⟩ := cbVals
  obtain ⟨e0, e1, e2, e3⟩ := cbEndVals
  have z0 := cb_zero_of 0 12 (by rw [B0]) u (fun a ha hb => hz a (by rw [b0, w0] at ha; omega)
    (by rw [b0, s0] at hb; omega))
  obtain ⟨u1, hs1, hp1, x1, D0, f1, r1⟩ := h0 u hpc z0.1 z0.2
  rw [b0, e0] at f1
  have z1 := cb_zero_of 1 11 (by rw [B1]) u1 (fun a ha hb => by
    rw [b1, w1] at ha; rw [b1, s1] at hb
    rw [f1 a (Or.inr (by omega))]; exact hz a (by omega) (by omega))
  obtain ⟨u2, hs2, hp2, x2, D1, f2, r2⟩ := h1 u1 hp1 x1 z1.1 z1.2
  rw [b1, e1] at f2
  have z2 := cb_zero_of 2 11 (by rw [B2]) u2 (fun a ha hb => by
    rw [b2, w2] at ha; rw [b2, s2] at hb
    rw [f2 a (Or.inr (by omega)), f1 a (Or.inr (by omega))]
    exact hz a (by omega) (by omega))
  obtain ⟨u3, hs3, hp3, x3, D2, f3, r3⟩ := h2 u2 hp2 x2 z2.1 z2.2
  rw [b2, e2] at f3
  have z3 := cb_zero_of 3 10 (by rw [B3]) u3 (fun a ha hb => by
    rw [b3, w3] at ha; rw [b3, s3] at hb
    rw [f3 a (Or.inr (by omega)), f2 a (Or.inr (by omega)), f1 a (Or.inr (by omega))]
    exact hz a (by omega) (by omega))
  obtain ⟨v, hs4, hp4, -, D3, f4, r4⟩ := h3 u3 hp3 x3 z3.1 z3.2
  rw [b3, e3] at f4
  refine ⟨v, Steps.of_eq (((hs1.trans hs2).trans hs3).trans hs4) (by unfold cbChainSteps; omega)
    (by unfold cbChainSteps; omega), hp4, ?_, ?_, ?_, D3, ?_, ?_⟩
  · refine cbDone_keep 0 12 (by rw [B0]) u3 v _ (cbDone_keep 0 12 (by rw [B0]) u2 u3 _
      (cbDone_keep 0 12 (by rw [B0]) u1 u2 _ D0 (le_refl _) (fun a ha => f2 a (Or.inl (by rw [b0, s0] at ha; omega))))
      (le_refl _) (fun a ha => f3 a (Or.inl (by rw [b0, s0] at ha; omega))))
      (le_refl _) (fun a ha => f4 a (Or.inl (by rw [b0, s0] at ha; omega)))
  · refine cbDone_keep 1 11 (by rw [B1]) u3 v _ (cbDone_keep 1 11 (by rw [B1]) u2 u3 _ D1
      (le_refl _) (fun a ha => f3 a (Or.inl (by rw [b1, s1] at ha; omega))))
      (le_refl _) (fun a ha => f4 a (Or.inl (by rw [b1, s1] at ha; omega)))
  · exact cbDone_keep 2 11 (by rw [B2]) u3 v _ D2 (le_refl _)
      (fun a ha => f4 a (Or.inl (by rw [b2, s2] at ha; omega)))
  · intro a ha
    rw [f4 a (by omega), f3 a (by omega), f2 a (by omega), f1 a (by omega)]
  · intro r hr; rw [r4 r hr, r3 r hr, r2 r hr, r1 r hr]

/-- The signImage's init stubs in the dead body of the old `wots_eval_digest` (word 404): `cbuild`'s first three
words and a jump to its row loop, then `sbuild`'s first two words and a jump to its loop. -/
def SG_CODE_pre : List (BitVec 32) := [0x00100293#32, 0x00553023#32, 0x00860313#32, 0x5b40106f#32, 0x00000293#32, 0x00000313#32, 0x7c00106f#32]
theorem codeAt_SG_pre : CodeAt signImage 0x1650#64 SG_CODE_pre := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 404).take 7 = SG_CODE_pre := by decide +kernel
  exact h ▸ List.take_prefix 7 (signImage.code.drop 404)

theorem cbCode_SG : CbCode signImage 0x2c04#64 0x1650#64 := by
  refine ⟨by rw [show (0x2c04#64 : Word) + 12#64 = 0x2c10#64 by decide]; rw [← CODE_cbuild_rows_eq]; exact codeAt_SG_cbuild, ?_,
    5556#21, fun t ht => ?_, by decide⟩
  · have h := CodeAt.sub codeAt_SG_pre 0 3 (by decide)
    rw [show (0x1650#64 : Word) + BitVec.ofNat 64 (4 * 0) = 0x1650#64 by decide,
      show (SG_CODE_pre.drop 0).take 3 = cbBlk 0 3 by decide] at h
    exact h
  · rw [CodeAt.fetch_at codeAt_SG_pre 3 0x5b40106f#32 rfl t (by rw [ht]; try rfl)]; rfl

theorem sg_layer0 : CbLayerRun signImage 0 12 0x1570#64 0x1590#64 :=
  drv_layer cbCode_SG 0 12 (by decide) (by decide)
    (fun u hu => drv_P0 (CodeAt.sub codeAt_SG_cb_drv 0 7 (by decide)) u (by rw [hu]; rfl))
    196#21
    (fun t ht => by rw [CodeAt.fetch_at codeAt_SG_cb_drv 7 0x0c400fef#32 rfl t (by rw [ht]; try rfl)]; rfl)
    (by decide) (by decide)

theorem sg_layer1 : CbLayerRunC signImage 1 11 (cbS 0) 0x1590#64 0x15ac#64 :=
  drv_layerC cbCode_SG 1 11 (cbS 0) (by decide) (by decide)
    (fun u hu hx => drv_PC1 (CodeAt.sub codeAt_SG_cb_drv 8 6 (by decide)) u (by rw [hu]; rfl) hx)
    168#21
    (fun t ht => by rw [CodeAt.fetch_at codeAt_SG_cb_drv 14 0x0a800fef#32 rfl t (by rw [ht]; try rfl)]; rfl)
    (by decide) (by decide)

theorem sg_layer2 : CbLayerRunC signImage 2 11 (cbS 1) 0x15ac#64 0x15c8#64 :=
  drv_layerC cbCode_SG 2 11 (cbS 1) (by decide) (by decide)
    (fun u hu hx => drv_PC2 (CodeAt.sub codeAt_SG_cb_drv 15 6 (by decide)) u (by rw [hu]; rfl) hx)
    140#21
    (fun t ht => by rw [CodeAt.fetch_at codeAt_SG_cb_drv 21 0x08c00fef#32 rfl t (by rw [ht]; try rfl)]; rfl)
    (by decide) (by decide)

theorem sg_layer3 : CbLayerRunC signImage 3 10 (cbS 2) 0x15c8#64 0x15e4#64 :=
  drv_layerC cbCode_SG 3 10 (cbS 2) (by decide) (by decide)
    (fun u hu hx => drv_PC3 (CodeAt.sub codeAt_SG_cb_drv 22 6 (by decide)) u (by rw [hu]; rfl) hx)
    112#21
    (fun t ht => by rw [CodeAt.fetch_at codeAt_SG_cb_drv 28 0x07000fef#32 rfl t (by rw [ht]; try rfl)]; rfl)
    (by decide) (by decide)

/-- The signImage's count-build driver: the four layers, then straight on into the split driver at `0x15e4`. -/
theorem sg_cb_run (u : MachineState) (hpc : u.pc = 0x1570#64)
    (hz : ∀ a : Word, 0xfc70b8 ≤ a.toNat → a.toNat < 0xff8d48 → u.getMem a = 0) :
    ∃ v, Steps signImage u cbChainSteps cbChainSteps v ∧ v.pc = 0x15e4#64 ∧
      CbDone 0 v (12 + 1) ∧ CbDone 1 v (11 + 1) ∧ CbDone 2 v (11 + 1) ∧ CbDone 3 v (10 + 1) ∧
      (∀ a : Word, (a.toNat < 0xfc71d8 ∨ 0xff8d80 ≤ a.toNat) → v.getMem a = u.getMem a) ∧
      RegsPreserved (.x0 :: cbRegs) u v := by
  obtain ⟨v, hs, hpcv, D0, D1, D2, D3, hf, hr⟩ := cb_chain
    sg_layer0 sg_layer1 sg_layer2 sg_layer3 u hpc hz
  exact ⟨v, hs, hpcv, D0, D1, D2, D3, hf, fun r hr' => hr r (fun h => hr' (List.mem_cons_of_mem _ h))⟩

/-- The verifyImage's init stubs in the dead body of the old `wots_eval_digest` (word 377): `cbuild`'s first three
words and a jump to its row loop, then `sbuild`'s first two words and a jump to its loop. -/
def VF_CODE_pre : List (BitVec 32) := [0x00100293#32, 0x00553023#32, 0x00860313#32, 0x7090006f#32, 0x00000293#32, 0x00000313#32, 0x1140106f#32]
theorem codeAt_VF_pre : CodeAt verifyImage 0x15e4#64 VF_CODE_pre := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 377).take 7 = VF_CODE_pre := by decide +kernel
  exact h ▸ List.take_prefix 7 (verifyImage.code.drop 377)

theorem cbCode_VF : CbCode verifyImage 0x24ec#64 0x15e4#64 := by
  refine ⟨by rw [show (0x24ec#64 : Word) + 12#64 = 0x24f8#64 by decide]; rw [← CODE_cbuild_rows_eq]; exact codeAt_VF_cbuild, ?_,
    3848#21, fun t ht => ?_, by decide⟩
  · have h := CodeAt.sub codeAt_VF_pre 0 3 (by decide)
    rw [show (0x15e4#64 : Word) + BitVec.ofNat 64 (4 * 0) = 0x15e4#64 by decide,
      show (VF_CODE_pre.drop 0).take 3 = cbBlk 0 3 by decide] at h
    exact h
  · rw [CodeAt.fetch_at codeAt_VF_pre 3 0x7090006f#32 rfl t (by rw [ht]; try rfl)]; rfl

theorem vf_layer0 : CbLayerRun verifyImage 0 12 0x1504#64 0x1524#64 :=
  drv_layer cbCode_VF 0 12 (by decide) (by decide)
    (fun u hu => drv_P0 (CodeAt.sub codeAt_VF_cb_drv 0 7 (by decide)) u (by rw [hu]; rfl))
    196#21
    (fun t ht => by rw [CodeAt.fetch_at codeAt_VF_cb_drv 7 0x0c400fef#32 rfl t (by rw [ht]; try rfl)]; rfl)
    (by decide) (by decide)

theorem vf_layer1 : CbLayerRunC verifyImage 1 11 (cbS 0) 0x1524#64 0x1540#64 :=
  drv_layerC cbCode_VF 1 11 (cbS 0) (by decide) (by decide)
    (fun u hu hx => drv_PC1 (CodeAt.sub codeAt_VF_cb_drv 8 6 (by decide)) u (by rw [hu]; rfl) hx)
    168#21
    (fun t ht => by rw [CodeAt.fetch_at codeAt_VF_cb_drv 14 0x0a800fef#32 rfl t (by rw [ht]; try rfl)]; rfl)
    (by decide) (by decide)

theorem vf_layer2 : CbLayerRunC verifyImage 2 11 (cbS 1) 0x1540#64 0x155c#64 :=
  drv_layerC cbCode_VF 2 11 (cbS 1) (by decide) (by decide)
    (fun u hu hx => drv_PC2 (CodeAt.sub codeAt_VF_cb_drv 15 6 (by decide)) u (by rw [hu]; rfl) hx)
    140#21
    (fun t ht => by rw [CodeAt.fetch_at codeAt_VF_cb_drv 21 0x08c00fef#32 rfl t (by rw [ht]; try rfl)]; rfl)
    (by decide) (by decide)

theorem vf_layer3 : CbLayerRunC verifyImage 3 10 (cbS 2) 0x155c#64 0x1578#64 :=
  drv_layerC cbCode_VF 3 10 (cbS 2) (by decide) (by decide)
    (fun u hu hx => drv_PC3 (CodeAt.sub codeAt_VF_cb_drv 22 6 (by decide)) u (by rw [hu]; rfl) hx)
    112#21
    (fun t ht => by rw [CodeAt.fetch_at codeAt_VF_cb_drv 28 0x07000fef#32 rfl t (by rw [ht]; try rfl)]; rfl)
    (by decide) (by decide)

/-- The verifyImage's count-build driver: the four layers, then straight on into the split driver at `0x1578`. -/
theorem vf_cb_run (u : MachineState) (hpc : u.pc = 0x1504#64)
    (hz : ∀ a : Word, 0xfc70b8 ≤ a.toNat → a.toNat < 0xff8d48 → u.getMem a = 0) :
    ∃ v, Steps verifyImage u cbChainSteps cbChainSteps v ∧ v.pc = 0x1578#64 ∧
      CbDone 0 v (12 + 1) ∧ CbDone 1 v (11 + 1) ∧ CbDone 2 v (11 + 1) ∧ CbDone 3 v (10 + 1) ∧
      (∀ a : Word, (a.toNat < 0xfc71d8 ∨ 0xff8d80 ≤ a.toNat) → v.getMem a = u.getMem a) ∧
      RegsPreserved (.x0 :: cbRegs) u v := by
  obtain ⟨v, hs, hpcv, D0, D1, D2, D3, hf, hr⟩ := cb_chain
    vf_layer0 vf_layer1 vf_layer2 vf_layer3 u hpc hz
  exact ⟨v, hs, hpcv, D0, D1, D2, D3, hf, fun r hr' => hr r (fun h => hr' (List.mem_cons_of_mem _ h))⟩

end ShrincsGolfCandidate.F5d.CountBuild
