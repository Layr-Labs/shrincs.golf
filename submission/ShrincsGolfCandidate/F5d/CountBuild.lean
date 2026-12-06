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
inner:   ld   a6, 0(t4)
         ld   a7, 0(t3)
         add  a5, a5, a6
         sub  a5, a5, a7
         sd   a5, 0(t2)
         addi t2, t2, 8
         addi t3, t3, 8
         addi t4, t4, 8
         bne  t2, t5, inner
         add  a0, a0, a1
         add  t1, t1, a2
         addi a4, a4, -1
         bne  a4, zero, row
         jalr zero, 0(t6)
```
Parameters: `a0` the layer's count base, `a1 = S = 8 (U + 1)`, `a2 = 8 (w - 1)`, `a3 = 8 w`, `a4 = R` (rows `1 .. R`).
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

/-! ### Blocks -/

def cbBlk (i n : Nat) : List (BitVec 32) := (CODE_cbuild.drop i).take n

theorem cbCode {image : Image} {C : Word} (hcode : CodeAt image C CODE_cbuild) (i n : Nat)
    (h : i + n ≤ 25) : CodeAt image (C + BitVec.ofNat 64 (4 * i)) (cbBlk i n) :=
  CodeAt.sub hcode i n (by simpa [show CODE_cbuild.length = 25 from rfl] using h)

shrincs_block cbSymI := symRun {} (cbBlk 0 3) 0x1000#64 5
shrincs_block cbSymA := symRun {} (cbBlk 3 5) 0x1000#64 7
shrincs_block cbSymM := symRun {} (cbBlk 8 1) 0x1000#64 3
shrincs_block cbSymB := symRun {} (cbBlk 9 2) 0x1000#64 4
shrincs_block cbSymN := symRun {} (cbBlk 11 9) 0x1000#64 11
shrincs_block cbSymT := symRun {} (cbBlk 20 4) 0x1000#64 6

theorem cbIndepI : allPcIndep (cbBlk 0 3) = true := by decide
theorem cbIndepA : allPcIndep (cbBlk 3 5) = true := by decide
theorem cbIndepM : allPcIndep (cbBlk 8 1) = true := by decide
theorem cbIndepB : allPcIndep (cbBlk 9 2) = true := by decide
theorem cbIndepN : allPcIndep (cbBlk 11 9) = true := by decide
theorem cbIndepT : allPcIndep (cbBlk 20 4) = true := by decide

/-- The registers `cbuild` writes (`t6`, the link, is only read). -/
def cbClob : List Reg := [.x5, .x6, .x7, .x10, .x14, .x15, .x16, .x17, .x28, .x29, .x30]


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

/-- Steps of one row (`n = min (i (w - 1) + 1) (U + 1)` entries). -/
def cbRowSteps (l : Fin 4) (i : Nat) : Nat :=
  11 + (if 8 * (i * (htW l - 1)) + 8 ≤ cbS l then 0 else 1) +
    9 * (min (8 * (i * (htW l - 1)) + 8) (cbS l) / 8)

/-- Steps of rows `i .. i + k - 1`. -/
def cbRowsSteps (l : Fin 4) : Nat → Nat → Nat
  | _, 0 => 0
  | i, k + 1 => cbRowSteps l i + cbRowsSteps l (i + 1) k


section
variable {image : Image} {C : Word} (hcode : CodeAt image C CODE_cbuild)
include hcode

/-- One inner step (words 11 to 19). -/
theorem cb_N (u : MachineState) (hpc : u.pc = C + BitVec.ofNat 64 (4 * 11)) (P Y Q En acc X Yv : Nat)
    (hP : P + 8 ≤ 2 ^ 24) (hP8 : P % 8 = 0) (hY : Y + 8 ≤ 2 ^ 24) (hY8 : Y % 8 = 0)
    (hQ : Q + 8 ≤ 2 ^ 24) (hQ8 : Q % 8 = 0) (hE : En < 2 ^ 64)
    (h7 : u.getReg .x7 = BitVec.ofNat 64 P) (h28 : u.getReg .x28 = BitVec.ofNat 64 Y)
    (h29 : u.getReg .x29 = BitVec.ofNat 64 Q) (h30 : u.getReg .x30 = BitVec.ofNat 64 En)
    (h15 : u.getReg .x15 = BitVec.ofNat 64 acc)
    (hmX : u.getMem (BitVec.ofNat 64 Q) = BitVec.ofNat 64 X)
    (hmY : u.getMem (BitVec.ofNat 64 Y) = BitVec.ofNat 64 Yv) :
    ∃ v, Steps image u 9 9 v ∧
      v.pc = (if P + 8 ≠ En then C + BitVec.ofNat 64 (4 * 11) else C + BitVec.ofNat 64 (4 * 20)) ∧
      v.getReg .x7 = BitVec.ofNat 64 (P + 8) ∧ v.getReg .x28 = BitVec.ofNat 64 (Y + 8) ∧
      v.getReg .x29 = BitVec.ofNat 64 (Q + 8) ∧
      v.getReg .x15 = BitVec.ofNat 64 acc + BitVec.ofNat 64 X - BitVec.ofNat 64 Yv ∧
      v.getMem (BitVec.ofNat 64 P) = BitVec.ofNat 64 acc + BitVec.ofNat 64 X - BitVec.ofNat 64 Yv ∧
      (∀ a, a ≠ BitVec.ofNat 64 P → v.getMem a = u.getMem a) ∧
      RegsPreserved [.x7, .x15, .x16, .x17, .x28, .x29] u v := by
  have hobl : cbSymN.res.obligs u := by
    simp only [Result.obligs, cbSymN.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h7, h28, h29,
      BitVec.add_zero]
    refine ⟨?_, ?_, ?_⟩ <;>
      (apply accessValid_of_nat <;> simp only [MEMORY_BYTES, BitVec.toNat_ofNat] <;> omega)
  have hst := symRun_reloc cbSymN cbIndepN (cbCode hcode 11 9 (by decide)) u hpc hobl
  set v := cbSymN.res.st.toState u (cbSymN.res.pc.eval u + ((C + BitVec.ofNat 64 (4 * 11)) - 0x1000#64))
    with hv
  have h15v : v.getReg .x15 = BitVec.ofNat 64 acc + BitVec.ofNat 64 X - BitVec.ofNat 64 Yv := by
    rw [hv]
    simp only [SymState.toState_getReg, cbSymN.res, RegFile.get, E.eval, BinOp.eval, h15, h28, h29,
      BitVec.add_zero, hmX, hmY]
  refine ⟨v, Steps.of_eq hst rfl rfl, ?_, ?_, ?_, ?_, h15v, ?_, ?_, SymState.regsPreserved (by decide) u _⟩
  · rw [hv]
    simp only [SymState.toState_pc, cbSymN.res]
    rw [E_eval_ite]
    refine pc_branch C _ _ _ ?_ 11 11 20 _ _ rfl rfl
    simp only [CmpOp.eval, E.eval, BinOp.eval, h7, h30, bv_ofNat_add]
    rw [bne_iff_ne, ne_eq]
    constructor
    · intro h hPE; exact h (by rw [hPE])
    · intro h heq; apply h
      have := congrArg BitVec.toNat heq
      rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt hE] at this; exact this
  · rw [hv]; simp only [SymState.toState_getReg, cbSymN.res, RegFile.get, E.eval, BinOp.eval, h7, bv_ofNat_add]
  · rw [hv]; simp only [SymState.toState_getReg, cbSymN.res, RegFile.get, E.eval, BinOp.eval, h28, bv_ofNat_add]
  · rw [hv]; simp only [SymState.toState_getReg, cbSymN.res, RegFile.get, E.eval, BinOp.eval, h29, bv_ofNat_add]
  · rw [hv]
    simp only [SymState.toState_getMem, cbSymN.res, memEval, Addr.eval, E.eval, BinOp.eval, h7, h15, h28, h29,
      BitVec.add_zero, hmX, hmY, ↓reduceIte]
  · intro a ha
    rw [hv]
    simp only [SymState.toState_getMem, cbSymN.res, memEval, Addr.eval, E.eval, h7, BitVec.add_zero, ha,
      ↓reduceIte]

/-- The inner loop: entries `j .. n - 1` of a row, `T j' = acc_{j'-1} + X j' - Y j'`. -/
theorem cb_inner_loop (P0 Q0 Y0 n : Nat) (Xf Yf T : Nat → Nat)
    (hPn : P0 + 8 * n ≤ 2 ^ 24) (hP8 : P0 % 8 = 0) (hQ8 : Q0 % 8 = 0) (hY8 : Y0 % 8 = 0)
    (hQn : Q0 + 8 * n ≤ P0) (hYn : Y0 + 8 * n ≤ P0)
    (hrec : ∀ j < n, T j + Yf j = (if j = 0 then 0 else T (j - 1)) + Xf j) :
    ∀ k j (u : MachineState), j + k = n → 1 ≤ k →
      u.pc = C + BitVec.ofNat 64 (4 * 11) →
      u.getReg .x7 = BitVec.ofNat 64 (P0 + 8 * j) → u.getReg .x28 = BitVec.ofNat 64 (Y0 + 8 * j) →
      u.getReg .x29 = BitVec.ofNat 64 (Q0 + 8 * j) → u.getReg .x30 = BitVec.ofNat 64 (P0 + 8 * n) →
      u.getReg .x15 = BitVec.ofNat 64 (if j = 0 then 0 else T (j - 1)) →
      (∀ j' < n, u.getMem (BitVec.ofNat 64 (Q0 + 8 * j')) = BitVec.ofNat 64 (Xf j')) →
      (∀ j' < n, u.getMem (BitVec.ofNat 64 (Y0 + 8 * j')) = BitVec.ofNat 64 (Yf j')) →
      ∃ v, Steps image u (9 * k) (9 * k) v ∧ v.pc = C + BitVec.ofNat 64 (4 * 20) ∧
        v.getReg .x7 = BitVec.ofNat 64 (P0 + 8 * n) ∧
        (∀ j', j ≤ j' → j' < n → v.getMem (BitVec.ofNat 64 (P0 + 8 * j')) = BitVec.ofNat 64 (T j')) ∧
        (∀ a : Word, (a.toNat < P0 + 8 * j ∨ P0 + 8 * n ≤ a.toNat) → v.getMem a = u.getMem a) ∧
        RegsPreserved [.x7, .x15, .x16, .x17, .x28, .x29] u v := by
  intro k
  induction k with
  | zero => intro j u _ hk; omega
  | succ k ih =>
    intro j u hjk _ hpc h7 h28 h29 h30 h15 hX hY
    obtain ⟨v, hst, hpcv, h7v, h28v, h29v, h15v, hmv, hmo, hreg⟩ :=
      cb_N hcode u hpc (P0 + 8 * j) (Y0 + 8 * j) (Q0 + 8 * j) (P0 + 8 * n)
        (if j = 0 then 0 else T (j - 1)) (Xf j) (Yf j) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) h7 h28 h29 h30 h15 (hX j (by omega)) (hY j (by omega))
    have hacc := bv_acc_step (hrec j (by omega))
    rw [hacc] at h15v hmv
    have hne : ∀ j', j' < n → BitVec.ofNat 64 (Q0 + 8 * j') ≠ BitVec.ofNat 64 (P0 + 8 * j) ∧
        BitVec.ofNat 64 (Y0 + 8 * j') ≠ BitVec.ofNat 64 (P0 + 8 * j) := by
      intro j' hj'
      exact ⟨bv_ne_of_toNat_ne (by omega) (by omega) (by omega), bv_ne_of_toNat_ne (by omega) (by omega) (by omega)⟩
    by_cases hlast : k = 0
    · subst hlast
      have hjn : j + 1 = n := by omega
      refine ⟨v, Steps.of_eq hst (by omega) (by omega), ?_, ?_, ?_, ?_, hreg⟩
      · rw [hpcv, if_neg (by omega)]
      · rw [h7v]; congr 1; omega
      · intro j' h1 h2
        rw [show j' = j by omega]; exact hmv
      · intro a ha
        apply hmo
        intro h; rw [h, bv_ofNat_toNat_of_lt (by omega)] at ha; omega
    · have hpcv' : v.pc = C + BitVec.ofNat 64 (4 * 11) := by rw [hpcv, if_pos (by omega)]
      obtain ⟨t, hst2, hpct, h7t, hmt, hmot, hregt⟩ := ih (j + 1) v (by omega) (by omega) hpcv'
        (by rw [h7v]; congr 1) (by rw [h28v]; congr 1) (by rw [h29v]; congr 1)
        (by rw [hreg .x30 (by decide), h30])
        (by rw [h15v, if_neg (by omega), Nat.add_sub_cancel])
        (fun j' hj' => by rw [hmo _ (hne j' hj').1]; exact hX j' hj')
        (fun j' hj' => by rw [hmo _ (hne j' hj').2]; exact hY j' hj')
      refine ⟨t, Steps.of_eq (hst.trans hst2) (by ring) (by ring), hpct, h7t, ?_, ?_,
        hreg.trans hregt (fun _ h => h) (fun _ h => h)⟩
      · intro j' h1 h2
        by_cases hj : j' = j
        · subst hj
          rw [hmot _ (Or.inl (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega))]; exact hmv
        · exact hmt j' (by omega) h2
      · intro a ha
        rw [hmot a (by omega)]
        apply hmo
        intro h; rw [h, bv_ofNat_toNat_of_lt (by omega)] at ha; omega

/-- One row: words 3 to 23, from `row` back to `row` (or on to the `jalr` when `a4` reaches zero). -/
theorem cb_row (u : MachineState) (hpc : u.pc = C + BitVec.ofNat 64 (4 * 3))
    (A S W1 W8 En r : Nat) (Xf Yf T : Nat → Nat)
    (hS : S < 2 ^ 20) (hEn : En < 2 ^ 20) (hW1 : W1 < 2 ^ 20) (hW8 : W8 ≤ A) (hr : 1 ≤ r) (hr' : r < 2 ^ 20)
    (hAS : A + S + 8 * (min En S / 8) ≤ 2 ^ 24) (hA8 : A % 8 = 0) (hW88 : W8 % 8 = 0) (hS8 : S % 8 = 0)
    (hEn8 : En % 8 = 0) (hn : 1 ≤ min En S / 8) (hSn : 8 * (min En S / 8) ≤ S)
    (hrec : ∀ j < min En S / 8, T j + Yf j = (if j = 0 then 0 else T (j - 1)) + Xf j)
    (h10 : u.getReg .x10 = BitVec.ofNat 64 A) (h11 : u.getReg .x11 = BitVec.ofNat 64 S)
    (h12 : u.getReg .x12 = BitVec.ofNat 64 W1) (h13 : u.getReg .x13 = BitVec.ofNat 64 W8)
    (h6 : u.getReg .x6 = BitVec.ofNat 64 En) (h14 : u.getReg .x14 = BitVec.ofNat 64 r)
    (hX : ∀ j' < min En S / 8, u.getMem (BitVec.ofNat 64 (A + 8 * j')) = BitVec.ofNat 64 (Xf j'))
    (hY : ∀ j' < min En S / 8, u.getMem (BitVec.ofNat 64 (A - W8 + 8 * j')) = BitVec.ofNat 64 (Yf j')) :
    ∃ v, Steps image u (11 + (if En ≤ S then 0 else 1) + 9 * (min En S / 8))
        (11 + (if En ≤ S then 0 else 1) + 9 * (min En S / 8)) v ∧
      v.pc = (if r - 1 ≠ 0 then C + BitVec.ofNat 64 (4 * 3) else C + BitVec.ofNat 64 (4 * 24)) ∧
      v.getReg .x10 = BitVec.ofNat 64 (A + S) ∧ v.getReg .x6 = BitVec.ofNat 64 (En + W1) ∧
      v.getReg .x14 = BitVec.ofNat 64 (r - 1) ∧
      (∀ j' < min En S / 8, v.getMem (BitVec.ofNat 64 (A + S + 8 * j')) = BitVec.ofNat 64 (T j')) ∧
      (∀ a : Word, (a.toNat < A + S ∨ A + S + 8 * (min En S / 8) ≤ a.toNat) → v.getMem a = u.getMem a) ∧
      RegsPreserved cbClob u v := by
  set n := min En S / 8 with hn_def
  -- words 3 to 7
  have hstA := symRun_reloc cbSymA cbIndepA (cbCode hcode 3 5 (by decide)) u hpc
    (by simp [Result.obligs, cbSymA.res, Oblig.all])
  set u1 := cbSymA.res.st.toState u (cbSymA.res.pc.eval u + ((C + BitVec.ofNat 64 (4 * 3)) - 0x1000#64))
    with hu1
  have hregA : RegsPreserved [.x7, .x28, .x29, .x30] u u1 := SymState.regsPreserved (by decide) u _
  have hmemA : ∀ a, u1.getMem a = u.getMem a := SymState.memEq_of_nil rfl u _
  have h7a : u1.getReg .x7 = BitVec.ofNat 64 (A + S) := by
    rw [hu1]; simp only [SymState.toState_getReg, cbSymA.res, RegFile.get, E.eval, BinOp.eval, h10, h11, bv_ofNat_add]
  have h28a : u1.getReg .x28 = BitVec.ofNat 64 (A - W8) := by
    rw [hu1]; simp only [SymState.toState_getReg, cbSymA.res, RegFile.get, E.eval, BinOp.eval, h10, h13]
    exact bv_ofNat_sub hW8 (by omega)
  have h29a : u1.getReg .x29 = BitVec.ofNat 64 A := by
    rw [hu1]; simp only [SymState.toState_getReg, cbSymA.res, RegFile.get, E.eval, BinOp.eval, h10, BitVec.add_zero]
  have h30a : u1.getReg .x30 = BitVec.ofNat 64 En := by
    rw [hu1]; simp only [SymState.toState_getReg, cbSymA.res, RegFile.get, E.eval, BinOp.eval, h6, BitVec.add_zero]
  have hpcA : u1.pc = (if En ≤ S then C + BitVec.ofNat 64 (4 * 9) else C + BitVec.ofNat 64 (4 * 8)) := by
    rw [hu1]
    simp only [SymState.toState_pc, cbSymA.res]
    rw [E_eval_ite]
    refine pc_branch C _ _ _ ?_ 3 9 8 _ _ rfl rfl
    simp only [CmpOp.eval, E.eval, h11, h6]
    rw [bv_ofNat_uge (by omega) (by omega), decide_eq_true_eq]
  -- words 8 (when `S < E`) and 9, 10: `t5 = p + 8 n`, `a5 = 0`
  have hmid : ∃ u2 k, Steps image u1 k k u2 ∧ k = 2 + (if En ≤ S then 0 else 1) ∧
      u2.pc = C + BitVec.ofNat 64 (4 * 11) ∧ u2.getReg .x30 = BitVec.ofNat 64 (A + S + 8 * n) ∧
      u2.getReg .x15 = 0#64 ∧ RegsPreserved [.x15, .x30] u1 u2 ∧ (∀ a, u2.getMem a = u1.getMem a) := by
    have hB : ∀ (w : MachineState), w.pc = C + BitVec.ofNat 64 (4 * 9) →
        w.getReg .x7 = BitVec.ofNat 64 (A + S) → w.getReg .x30 = BitVec.ofNat 64 (8 * n) →
        ∃ u2, Steps image w 2 2 u2 ∧ u2.pc = C + BitVec.ofNat 64 (4 * 11) ∧
          u2.getReg .x30 = BitVec.ofNat 64 (A + S + 8 * n) ∧ u2.getReg .x15 = 0#64 ∧
          RegsPreserved [.x15, .x30] w u2 ∧ (∀ a, u2.getMem a = w.getMem a) := by
      intro w hw hw7 hw30
      have hstB := symRun_reloc cbSymB cbIndepB (cbCode hcode 9 2 (by decide)) w hw
        (by simp [Result.obligs, cbSymB.res, Oblig.all])
      refine ⟨_, hstB, ?_, ?_, ?_, SymState.regsPreserved (by decide) w _, SymState.memEq_of_nil rfl w _⟩
      · simp only [SymState.toState_pc, cbSymB.res, E.eval]; exact bv_reloc_off C _ _ _ rfl
      · simp only [SymState.toState_getReg, cbSymB.res, RegFile.get, E.eval, BinOp.eval, hw7, hw30, bv_ofNat_add]
      · simp only [SymState.toState_getReg, cbSymB.res, RegFile.get, E.eval, BinOp.eval]
    by_cases hES : En ≤ S
    · rw [if_pos hES] at hpcA
      have hn8 : 8 * n = En := by rw [hn_def, min_eq_left hES]; omega
      obtain ⟨u2, hst2, h2pc, h230, h215, hreg2, hmem2⟩ := hB u1 hpcA h7a (by rw [h30a, hn8])
      exact ⟨u2, 2, hst2, by rw [if_pos hES], h2pc, h230, h215, hreg2, hmem2⟩
    · rw [if_neg hES] at hpcA
      have hn8 : 8 * n = S := by rw [hn_def, min_eq_right (by omega)]; omega
      have hstM := symRun_reloc cbSymM cbIndepM (cbCode hcode 8 1 (by decide)) u1 hpcA
        (by simp [Result.obligs, cbSymM.res, Oblig.all])
      set w := cbSymM.res.st.toState u1 (cbSymM.res.pc.eval u1 + ((C + BitVec.ofNat 64 (4 * 8)) - 0x1000#64))
        with hw
      have hwpc : w.pc = C + BitVec.ofNat 64 (4 * 9) := by
        rw [hw]; simp only [SymState.toState_pc, cbSymM.res, E.eval]; exact bv_reloc_off C _ _ _ rfl
      have hregM : RegsPreserved [.x30] u1 w := SymState.regsPreserved (by decide) u1 _
      obtain ⟨u2, hst2, h2pc, h230, h215, hreg2, hmem2⟩ := hB w hwpc
        (by rw [hregM .x7 (by decide), h7a])
        (by rw [hw]; simp only [SymState.toState_getReg, cbSymM.res, RegFile.get, E.eval, BinOp.eval,
              hregA .x11 (by decide), h11, BitVec.add_zero, hn8])
      refine ⟨u2, 3, Steps.of_eq (hstM.trans hst2) rfl rfl, by rw [if_neg hES], h2pc, h230, h215,
        hregM.trans hreg2 (by decide) (by decide), fun a => by rw [hmem2 a, SymState.memEq_of_nil rfl u1 _ a]⟩
  obtain ⟨u2, kM, hstM, hkM, h2pc, h230, h215, hreg2, hmem2⟩ := hmid
  -- the inner loop
  obtain ⟨u3, hstN, h3pc, h37, hm3, hmo3, hreg3⟩ :=
    cb_inner_loop hcode (A + S) A (A - W8) n Xf Yf T (by omega) (by omega) hA8 (by omega) (by omega) (by omega)
      hrec n 0 u2 (by omega) hn h2pc
      (by rw [hreg2 .x7 (by decide), h7a]; rfl) (by rw [hreg2 .x28 (by decide), h28a]; rfl)
      (by rw [hreg2 .x29 (by decide), h29a]; rfl) h230 (by rw [h215]; rfl)
      (fun j' hj' => by rw [hmem2, hmemA]; exact hX j' hj')
      (fun j' hj' => by rw [hmem2, hmemA]; exact hY j' hj')
  -- words 20 to 23
  have hstT := symRun_reloc cbSymT cbIndepT (cbCode hcode 20 4 (by decide)) u3 h3pc
    (by simp [Result.obligs, cbSymT.res, Oblig.all])
  set v := cbSymT.res.st.toState u3 (cbSymT.res.pc.eval u3 + ((C + BitVec.ofNat 64 (4 * 20)) - 0x1000#64))
    with hv
  have hregT : RegsPreserved [.x6, .x10, .x14] u3 v := SymState.regsPreserved (by decide) u3 _
  have hR : ∀ r', r' ∉ [.x7, .x15, .x16, .x17, .x28, .x29, .x30] →
      u3.getReg r' = u.getReg r' := fun r' hr' => by
    rw [hreg3 r' (fun h => hr' (by simp at h ⊢; tauto)), hreg2 r' (fun h => hr' (by simp at h ⊢; tauto)),
      hregA r' (fun h => hr' (by simp at h ⊢; tauto))]
  refine ⟨v, Steps.of_eq ((hstA.trans hstM).trans (hstN.trans hstT)) (by simp [cbSymA.res, cbSymT.res]; omega)
    (by simp [cbSymA.res, cbSymT.res]; omega), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hv]
    simp only [SymState.toState_pc, cbSymT.res]
    rw [E_eval_ite]
    refine pc_branch C _ _ _ ?_ 20 3 24 _ _ rfl rfl
    simp only [CmpOp.eval, E.eval, BinOp.eval]
    rw [bne_iff_ne, ne_eq]
    rw [hR .x14 (by decide), h14, show BitVec.ofNat 64 r + 18446744073709551615#64 = BitVec.ofNat 64 (r - 1) by
      rw [show (18446744073709551615#64 : Word) = BitVec.ofNat 64 (2 ^ 64 - 1) by rfl, bv_ofNat_add]
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]; omega]
    constructor
    · intro h h0; apply h; rw [h0]
    · intro h h0; apply h
      have := congrArg BitVec.toNat h0
      rw [bv_ofNat_toNat_of_lt (by omega)] at this; simpa using this
  · rw [hv]; simp only [SymState.toState_getReg, cbSymT.res, RegFile.get, E.eval, BinOp.eval,
      hR .x10 (by decide), hR .x11 (by decide), h10, h11, bv_ofNat_add]
  · rw [hv]; simp only [SymState.toState_getReg, cbSymT.res, RegFile.get, E.eval, BinOp.eval,
      hR .x6 (by decide), hR .x12 (by decide), h6, h12, bv_ofNat_add]
  · rw [hv]; simp only [SymState.toState_getReg, cbSymT.res, RegFile.get, E.eval, BinOp.eval,
      hR .x14 (by decide), h14]
    rw [show (18446744073709551615#64 : Word) = BitVec.ofNat 64 (2 ^ 64 - 1) by rfl, bv_ofNat_add]
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]; omega
  · intro j' hj'
    rw [hv, SymState.memEq_of_nil rfl u3 _]
    exact hm3 j' (by omega) hj'
  · intro a ha
    rw [hv, SymState.memEq_of_nil rfl u3 _, hmo3 a (by omega), hmem2, hmemA]
  · intro r' hr'
    rw [hregT r' (fun h => hr' (by simp [cbClob] at h ⊢; tauto)), hR r' (fun h => hr' (by simp [cbClob] at h ⊢; tauto))]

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
      ∃ v, Steps image u (cbRowsSteps l i k) (cbRowsSteps l i k) v ∧ v.pc = C + BitVec.ofNat 64 (4 * 24) ∧
        CbDone l v (R + 1) ∧
        (∀ a : Word, (a.toNat < denseCountBase l ∨ denseCountBase l + cbS l * (R + 1) ≤ a.toNat) →
          v.getMem a = u.getMem a) ∧
        RegsPreserved cbClob u v := by
  obtain ⟨hw2, hwB, hTop, hB8, hlag, hS20, hE20, hb20, hb2, hUb, hW20⟩ := cbFacts l
  have hSdef : cbS l = 8 * (denseU l + 1) := rfl
  intro k
  induction k with
  | zero => intro i u _ _ hk; omega
  | succ k ih =>
    intro i u hik hi1 _ hpc h10 h11 h12 h13 h6 h14 hD hZ hP
    have hn' : min (8 * (i * (htW l - 1)) + 8) (cbS l) / 8 = min (i * (htW l - 1) + 1) (denseU l + 1) := by
      rw [hSdef]; omega
    have hiR : i ≤ R := by omega
    have hiB : i ≤ denseB l := by omega
    have hSi : cbS l * i = cbS l * (i - 1) + cbS l := by
      rw [← cbS_succ]; congr 1; omega
    have hSR : cbS l * i + cbS l ≤ cbS l * (R + 1) := by rw [← cbS_succ]; exact cbS_mono l (by omega)
    have hSR' : cbS l * (R + 1) ≤ cbS l * (denseB l + 1) := cbS_mono l (by omega)
    have hiw : i * (htW l - 1) ≤ denseB l * (htW l - 1) := Nat.mul_le_mul_right _ hiB
    have hm1 := cbS_mul8 l (i - 1)
    -- the row
    obtain ⟨v, hst, hpcv, h10v, h6v, h14v, hmv, hmov, hregv⟩ :=
      cb_row hcode u hpc (denseCountBase l + cbS l * (i - 1)) (cbS l) (8 * (htW l - 1)) (8 * htW l)
        (8 * (i * (htW l - 1)) + 8) (k + 1)
        (fun j => cnt (htW l) (i - 1) j) (fun j => if htW l ≤ j then cnt (htW l) (i - 1) (j - htW l) else 0)
        (fun j => cnt (htW l) i j)
        hS20 (by omega) (by omega) (by omega) (by omega) (by omega)
        (by rw [hn']; omega) (by omega) (by omega) (by omega) (by omega) (by rw [hn']; omega)
        (by rw [hn']; omega)
        (fun j _ => by
          have := cnt_slide (htW l) (i - 1) j (by omega)
          rw [show i - 1 + 1 = i by omega] at this; exact this)
        h10 h11 h12 h13 h6 h14
        (fun j' hj' => by
          rw [hn'] at hj'
          exact hD (i - 1) (by omega) j' (by omega))
        (fun j' hj' => by
          rw [hn'] at hj'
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
    rw [hn'] at hmv hmov
    -- the invariants after the row
    have hD' : CbDone l v (i + 1) := by
      intro i' hi' j hj
      by_cases hii : i' = i
      · subst hii
        by_cases hjn : j < min (i' * (htW l - 1) + 1) (denseU l + 1)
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
    have hframe : ∀ a : Word, (a.toNat < denseCountBase l ∨ denseCountBase l + cbS l * (R + 1) ≤ a.toNat) →
        v.getMem a = u.getMem a := by
      intro a ha
      apply hmov; omega
    have hrow : cbRowSteps l i = 11 + (if 8 * (i * (htW l - 1)) + 8 ≤ cbS l then 0 else 1) +
        9 * min (i * (htW l - 1) + 1) (denseU l + 1) := by
      rw [cbRowSteps, hn']
    by_cases hk0 : k = 0
    · subst hk0
      have hiR' : i = R := by omega
      refine ⟨v, Steps.of_eq hst (by simp only [cbRowsSteps, hrow, hn']; omega)
          (by simp only [cbRowsSteps, hrow, hn']; omega),
        by rw [hpcv, if_neg (by omega)], by rw [← hiR']; exact hD', hframe, hregv⟩
    · obtain ⟨t, hst2, hpct, hDt, hmot, hregt⟩ := ih (i + 1) v (by omega) (by omega) (by omega)
        (by rw [hpcv, if_pos (by omega)])
        (by rw [h10v]; congr 1; rw [show i + 1 - 1 = i by omega]; omega)
        (by rw [hregv .x11 (by decide), h11]) (by rw [hregv .x12 (by decide), h12])
        (by rw [hregv .x13 (by decide), h13])
        (by rw [h6v]; congr 1; rw [Nat.add_mul, Nat.one_mul]; omega)
        (by rw [h14v, Nat.add_sub_cancel]) hD' hZ' hP'
      refine ⟨t, Steps.of_eq (hst.trans hst2) (by simp only [cbRowsSteps, hrow, hn'])
          (by simp only [cbRowsSteps, hrow, hn']),
        hpct, hDt, fun a ha => by rw [hmot a ha, hframe a ha],
        hregv.trans hregt (fun _ h => h) (fun _ h => h)⟩

/-- Steps of one `cbuild` call for layer `l` with rows `1 .. R`. -/
def cbLayerSteps (l : Fin 4) (R : Nat) : Nat := 3 + cbRowsSteps l 1 R + 1

/-- One `cbuild` call: from its first word with the layer's parameters to the return address in `t6`. -/
theorem cb_layer (l : Fin 4) (R : Nat) (hR1 : 1 ≤ R) (hR : R ≤ denseB l) (u : MachineState)
    (hpc : u.pc = C)
    (h10 : u.getReg .x10 = BitVec.ofNat 64 (denseCountBase l)) (h11 : u.getReg .x11 = BitVec.ofNat 64 (cbS l))
    (h12 : u.getReg .x12 = BitVec.ofNat 64 (8 * (htW l - 1))) (h13 : u.getReg .x13 = BitVec.ofNat 64 (8 * htW l))
    (h14 : u.getReg .x14 = BitVec.ofNat 64 R)
    (hZ : CbZero l u 0 R) (hP : CbPad l u) :
    ∃ v, Steps image u (cbLayerSteps l R) (cbLayerSteps l R) v ∧ v.pc = u.getReg .x31 &&& ~~~1#64 ∧
      CbDone l v (R + 1) ∧
      (∀ a : Word, (a.toNat < denseCountBase l ∨ denseCountBase l + cbS l * (R + 1) ≤ a.toNat) →
        v.getMem a = u.getMem a) ∧
      RegsPreserved cbClob u v := by
  obtain ⟨hw2, hwB, hTop, hB8, hlag, hS20, hE20, hb20, hb2, hUb, hW20⟩ := cbFacts l
  have hSR' : cbS l * (R + 1) ≤ cbS l * (denseB l + 1) := cbS_mono l (by omega)
  have hS1 : cbS l * 1 = cbS l := Nat.mul_one _
  have hSR1 : cbS l * 1 ≤ cbS l * (R + 1) := cbS_mono l (by omega)
  have hSdef : cbS l = 8 * (denseU l + 1) := rfl
  -- words 0 to 2
  have hobl : cbSymI.res.obligs u := by
    simp only [Result.obligs, cbSymI.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h10, BitVec.add_zero]
    apply accessValid_of_nat <;> simp only [MEMORY_BYTES, BitVec.toNat_ofNat] <;> omega
  have hstI := symRun_reloc cbSymI cbIndepI (cbCode hcode 0 3 (by decide)) u
    (by rw [hpc]; exact (BitVec.add_zero C).symm) hobl
  set u1 := cbSymI.res.st.toState u (cbSymI.res.pc.eval u + ((C + BitVec.ofNat 64 (4 * 0)) - 0x1000#64)) with hu1
  have hregI : RegsPreserved [.x5, .x6] u u1 := SymState.regsPreserved (by decide) u _
  have hmI0 : u1.getMem (BitVec.ofNat 64 (denseCountBase l)) = 1#64 := by
    rw [hu1]; simp only [SymState.toState_getMem, cbSymI.res, memEval, Addr.eval, E.eval, BinOp.eval, h10,
      BitVec.add_zero, ↓reduceIte]
  have hmIo : ∀ a, a ≠ BitVec.ofNat 64 (denseCountBase l) → u1.getMem a = u.getMem a := by
    intro a ha
    rw [hu1]; simp only [SymState.toState_getMem, cbSymI.res, memEval, Addr.eval, E.eval, h10, BitVec.add_zero,
      ha, ↓reduceIte]
  have hu1pc : u1.pc = C + BitVec.ofNat 64 (4 * 3) := by
    rw [hu1]; simp only [SymState.toState_pc, cbSymI.res, E.eval]; exact bv_reloc_off C _ _ _ rfl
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
  obtain ⟨u2, hstR, hu2pc, hD2, hmo2, hreg2⟩ := cb_rows hcode l R hR R 1 u1 (by omega) le_rfl hR1 hu1pc
    (by rw [hregI .x10 (by decide), h10]; simp)
    (by rw [hregI .x11 (by decide), h11]) (by rw [hregI .x12 (by decide), h12])
    (by rw [hregI .x13 (by decide), h13]) hu1_6 (by rw [hregI .x14 (by decide), h14]) hD1 hZ1 hP1
  -- word 24: `jalr zero, 0(t6)`
  have hf : fetch image u2 = some (.base (.JALR .x0 .x31 0#12)) := by
    rw [CodeAt.fetch_at hcode 24 0x000f8067#32 rfl u2 hu2pc]; rfl
  have hstJ := Steps.of_jalr0 hf
  have h31 : u2.getReg .x31 = u.getReg .x31 := by
    rw [hreg2 .x31 (by decide), hregI .x31 (by decide)]
  refine ⟨_, Steps.of_eq ((hstI.trans hstR).trans hstJ) (by simp [cbSymI.res, cbLayerSteps])
      (by simp [cbSymI.res, cbLayerSteps]), ?_, ?_, ?_, ?_⟩
  · show u2.getReg .x31 &&& ~~~1#64 = _; rw [h31]
  · intro i' hi' j hj; rw [MachineState.getMem_setPC]; exact hD2 i' hi' j hj
  · intro a ha
    rw [MachineState.getMem_setPC, hmo2 a ha]
    apply hmIo; intro h; rw [h, bv_ofNat_toNat_of_lt (by omega)] at ha; omega
  · intro r hr
    rw [MachineState.getReg_setPC, hreg2 r hr, hregI r (fun h => hr (by simp [cbClob] at h ⊢; tauto))]

end

/-! ### The drivers: four parameter blocks and calls, then the callee -/

/-- `jal t6, cbuild` from `P`: the layer's rows, back at `P + 4`. -/
theorem cb_call {image : Image} {C : Word} (hcode : CodeAt image C CODE_cbuild) (l : Fin 4) (R : Nat)
    (hR1 : 1 ≤ R) (hR : R ≤ denseB l) (u : MachineState) (P : Word) (off : BitVec 21) (hpc : u.pc = P)
    (hf : fetch image u = some (.base (.JAL .x31 off))) (hoff : P + signExtend21 off = C)
    (hal : (P + 4#64) &&& ~~~1#64 = P + 4#64)
    (h10 : u.getReg .x10 = BitVec.ofNat 64 (denseCountBase l)) (h11 : u.getReg .x11 = BitVec.ofNat 64 (cbS l))
    (h12 : u.getReg .x12 = BitVec.ofNat 64 (8 * (htW l - 1))) (h13 : u.getReg .x13 = BitVec.ofNat 64 (8 * htW l))
    (h14 : u.getReg .x14 = BitVec.ofNat 64 R) (hZ : CbZero l u 0 R) (hP : CbPad l u) :
    ∃ v, Steps image u (1 + cbLayerSteps l R) (1 + cbLayerSteps l R) v ∧ v.pc = P + 4#64 ∧
      CbDone l v (R + 1) ∧
      (∀ a : Word, (a.toNat < denseCountBase l ∨ denseCountBase l + cbS l * (R + 1) ≤ a.toNat) →
        v.getMem a = u.getMem a) ∧
      RegsPreserved (.x31 :: cbClob) u v := by
  have hst := Steps.of_jal_x hf
  set u1 := (u.setReg .x31 (u.pc + 4#64)).setPC (u.pc + signExtend21 off) with hu1
  have hg : ∀ r, r ≠ .x31 → u1.getReg r = u.getReg r := fun r hr => by
    rw [hu1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hr)]
  have hm : ∀ a, u1.getMem a = u.getMem a := fun a => by
    rw [hu1, MachineState.getMem_setPC, MachineState.getMem_setReg]
  obtain ⟨v, hstL, hpcv, hD, hmo, hreg⟩ := cb_layer hcode l R hR1 hR u1 (by rw [hu1]; show u.pc + _ = _; rw [hpc, hoff])
    (by rw [hg _ (by decide), h10]) (by rw [hg _ (by decide), h11]) (by rw [hg _ (by decide), h12])
    (by rw [hg _ (by decide), h13]) (by rw [hg _ (by decide), h14])
    (fun i' h1 h2 j hj => by rw [hm]; exact hZ i' h1 h2 j hj) (fun k hk => by rw [hm]; exact hP k hk)
  have h31 : u1.getReg .x31 = P + 4#64 := by
    rw [hu1, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hpc]
  refine ⟨v, Steps.of_eq (hst.trans hstL) rfl rfl, by rw [hpcv, h31, hal], hD,
    fun a ha => by rw [hmo a ha, hm], fun r hr => ?_⟩
  rw [hreg r (fun h => hr (List.mem_cons_of_mem _ h)), hg r (fun h => hr (by rw [h]; exact List.mem_cons_self))]

def drvBlkP0 : List (BitVec 32) := [0x00fc8537#32, 0xaf050513#32, 0x000015b7#32, 0xd2858593#32, 0x11800613#32, 0x12000693#32, 0x00c00713#32]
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

def drvBlkP1 : List (BitVec 32) := [0x00fd2537#32, 0x74850513#32, 0x000015b7#32, 0xe2058593#32, 0x14800613#32, 0x15000693#32, 0x00b00713#32]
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

def drvBlkP2 : List (BitVec 32) := [0x00fdd537#32, 0x26050513#32, 0x000015b7#32, 0x13858593#32, 0x19000613#32, 0x19800693#32, 0x00b00713#32]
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

def drvBlkP3s : List (BitVec 32) := [0x00fea537#32, 0x32850513#32, 0x000015b7#32, 0x54858593#32, 0x22000613#32, 0x22800693#32, 0x00a00713#32]
shrincs_block drvSymP3s := symRun {} drvBlkP3s 0x1000#64 9
theorem drvIndepP3s : allPcIndep drvBlkP3s = true := by decide

theorem drv_P3s {image : Image} {P : Word} (hc : CodeAt image P drvBlkP3s) (u : MachineState) (hpc : u.pc = P) :
    ∃ v, Steps image u 7 7 v ∧ v.pc = P + 28#64 ∧
      v.getReg .x10 = BitVec.ofNat 64 (denseCountBase 3) ∧ v.getReg .x11 = BitVec.ofNat 64 (cbS 3) ∧
      v.getReg .x12 = BitVec.ofNat 64 (8 * (htW 3 - 1)) ∧ v.getReg .x13 = BitVec.ofNat 64 (8 * htW 3) ∧
      v.getReg .x14 = BitVec.ofNat 64 10 ∧ (∀ a, v.getMem a = u.getMem a) ∧
      RegsPreserved [.x10, .x11, .x12, .x13, .x14] u v := by
  have hst := symRun_reloc drvSymP3s drvIndepP3s hc u hpc (by simp [Result.obligs, drvSymP3s.res, Oblig.all])
  refine ⟨_, hst, ?_, ?_, ?_, ?_, ?_, ?_, SymState.memEq_of_nil rfl u _, SymState.regsPreserved (by decide) u _⟩
  · simp only [SymState.toState_pc, drvSymP3s.res, E.eval]; first | exact bv_reloc_pc0 P 28#64 | (rw [← bv_reloc_pc0 P 28#64]; rfl)
  all_goals (simp only [SymState.toState_getReg, drvSymP3s.res, RegFile.get, E.eval, BinOp.eval]; try decide)

def drvBlkP3v : List (BitVec 32) := [0x00fea537#32, 0x32850513#32, 0x000015b7#32, 0x54858593#32, 0x22000613#32, 0x22800693#32, 0x00400713#32]
shrincs_block drvSymP3v := symRun {} drvBlkP3v 0x1000#64 9
theorem drvIndepP3v : allPcIndep drvBlkP3v = true := by decide

theorem drv_P3v {image : Image} {P : Word} (hc : CodeAt image P drvBlkP3v) (u : MachineState) (hpc : u.pc = P) :
    ∃ v, Steps image u 7 7 v ∧ v.pc = P + 28#64 ∧
      v.getReg .x10 = BitVec.ofNat 64 (denseCountBase 3) ∧ v.getReg .x11 = BitVec.ofNat 64 (cbS 3) ∧
      v.getReg .x12 = BitVec.ofNat 64 (8 * (htW 3 - 1)) ∧ v.getReg .x13 = BitVec.ofNat 64 (8 * htW 3) ∧
      v.getReg .x14 = BitVec.ofNat 64 4 ∧ (∀ a, v.getMem a = u.getMem a) ∧
      RegsPreserved [.x10, .x11, .x12, .x13, .x14] u v := by
  have hst := symRun_reloc drvSymP3v drvIndepP3v hc u hpc (by simp [Result.obligs, drvSymP3v.res, Oblig.all])
  refine ⟨_, hst, ?_, ?_, ?_, ?_, ?_, ?_, SymState.memEq_of_nil rfl u _, SymState.regsPreserved (by decide) u _⟩
  · simp only [SymState.toState_pc, drvSymP3v.res, E.eval]; first | exact bv_reloc_pc0 P 28#64 | (rw [← bv_reloc_pc0 P 28#64]; rfl)
  all_goals (simp only [SymState.toState_getReg, drvSymP3v.res, RegFile.get, E.eval, BinOp.eval]; try decide)

/-! ### Chaining the four layers -/

theorem cbVals :
    denseCountBase 0 = 0xfc7af0 ∧ denseCountBase 1 = 0xfd2748 ∧ denseCountBase 2 = 0xfdd260 ∧
    denseCountBase 3 = 0xfea328 ∧ cbS 0 = 3368 ∧ cbS 1 = 3616 ∧ cbS 2 = 4408 ∧ cbS 3 = 5448 ∧
    htW 0 = 36 ∧ htW 1 = 42 ∧ htW 2 = 51 ∧ htW 3 = 69 ∧
    denseU 0 = 420 ∧ denseU 1 = 451 ∧ denseU 2 = 550 ∧ denseU 3 = 680 ∧
    denseB 0 = 12 ∧ denseB 1 = 11 ∧ denseB 2 = 11 ∧ denseB 3 = 10 := by decide

def cbRegs : List Reg := [.x10, .x11, .x12, .x13, .x14] ++ .x31 :: cbClob

/-- One driver block plus its call: layer `l`'s rows `0 .. R`, from `Q` to `Q'`. -/
def CbLayerRun (image : Image) (l : Fin 4) (R : Nat) (Q Q' : Word) : Prop :=
  ∀ u : MachineState, u.pc = Q → CbZero l u 0 R → CbPad l u →
    ∃ v, Steps image u (8 + cbLayerSteps l R) (8 + cbLayerSteps l R) v ∧ v.pc = Q' ∧ CbDone l v (R + 1) ∧
      (∀ a : Word, (a.toNat < denseCountBase l ∨ denseCountBase l + cbS l * (R + 1) ≤ a.toNat) →
        v.getMem a = u.getMem a) ∧
      RegsPreserved cbRegs u v

theorem drv_layer {image : Image} {C P : Word} (hcode : CodeAt image C CODE_cbuild) (l : Fin 4) (R : Nat)
    (hR1 : 1 ≤ R) (hR : R ≤ denseB l)
    (hblk : ∀ u : MachineState, u.pc = P → ∃ v, Steps image u 7 7 v ∧ v.pc = P + 28#64 ∧
      v.getReg .x10 = BitVec.ofNat 64 (denseCountBase l) ∧ v.getReg .x11 = BitVec.ofNat 64 (cbS l) ∧
      v.getReg .x12 = BitVec.ofNat 64 (8 * (htW l - 1)) ∧ v.getReg .x13 = BitVec.ofNat 64 (8 * htW l) ∧
      v.getReg .x14 = BitVec.ofNat 64 R ∧ (∀ a, v.getMem a = u.getMem a) ∧
      RegsPreserved [.x10, .x11, .x12, .x13, .x14] u v)
    (off : BitVec 21) (hj : ∀ t : MachineState, t.pc = P + 28#64 → fetch image t = some (.base (.JAL .x31 off)))
    (hoff : P + 28#64 + signExtend21 off = C) (hal : (P + 28#64 + 4#64) &&& ~~~1#64 = P + 28#64 + 4#64) :
    CbLayerRun image l R P (P + 28#64 + 4#64) := by
  intro u hpc hZ hPd
  obtain ⟨v1, hs1, hpc1, h10, h11, h12, h13, h14, hm1, hr1⟩ := hblk u hpc
  have hZ1 : CbZero l v1 0 R := fun i' a b j hj => by rw [hm1]; exact hZ i' a b j hj
  have hP1 : CbPad l v1 := fun k hk => by rw [hm1]; exact hPd k hk
  obtain ⟨v, hs2, hpc2, hD, hfr, hr2⟩ := cb_call hcode l R hR1 hR v1 (P + 28#64) off hpc1 (hj v1 hpc1) hoff
    hal h10 h11 h12 h13 h14 hZ1 hP1
  refine ⟨v, Steps.of_eq (hs1.trans hs2) (by omega) (by omega), hpc2, hD, fun a ha => by rw [hfr a ha, hm1],
    fun r hr => ?_⟩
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

def cbChainSteps (R3 : Nat) : Nat :=
  32 + cbLayerSteps 0 12 + cbLayerSteps 1 11 + cbLayerSteps 2 11 + cbLayerSteps 3 R3

set_option maxRecDepth 100000 in
theorem cb_chain {image : Image} {Q0 Q1 Q2 Q3 Q4 : Word} {R3 : Nat} (hR3a : 1 ≤ R3) (hR3 : R3 ≤ 10)
    (h0 : CbLayerRun image 0 12 Q0 Q1) (h1 : CbLayerRun image 1 11 Q1 Q2) (h2 : CbLayerRun image 2 11 Q2 Q3)
    (h3 : CbLayerRun image 3 R3 Q3 Q4) (u : MachineState) (hpc : u.pc = Q0)
    (hz : ∀ a : Word, 0xfc79d0 ≤ a.toNat → a.toNat < 0xfea328 + 5448 * (R3 + 1) → u.getMem a = 0) :
    ∃ v, Steps image u (cbChainSteps R3) (cbChainSteps R3) v ∧ v.pc = Q4 ∧
      CbDone 0 v (12 + 1) ∧ CbDone 1 v (11 + 1) ∧ CbDone 2 v (11 + 1) ∧ CbDone 3 v (R3 + 1) ∧
      (∀ a : Word, (a.toNat < 0xfc7af0 ∨ 0xfea328 + 5448 * (R3 + 1) ≤ a.toNat) → v.getMem a = u.getMem a) ∧
      RegsPreserved cbRegs u v := by
  obtain ⟨b0, b1, b2, b3, s0, s1, s2, s3, w0, w1, w2, w3, -, -, -, -, B0, B1, B2, B3⟩ := cbVals
  have z0 := cb_zero_of 0 12 (by rw [B0]) u (fun a ha hb => hz a (by rw [b0, w0] at ha; omega)
    (by rw [b0, s0] at hb; omega))
  obtain ⟨u1, hs1, hp1, D0, f1, r1⟩ := h0 u hpc z0.1 z0.2
  have z1 := cb_zero_of 1 11 (by rw [B1]) u1 (fun a ha hb => by
    rw [b1, w1] at ha; rw [b1, s1] at hb
    rw [f1 a (Or.inr (by rw [b0, s0]; omega))]; exact hz a (by omega) (by omega))
  obtain ⟨u2, hs2, hp2, D1, f2, r2⟩ := h1 u1 hp1 z1.1 z1.2
  have z2 := cb_zero_of 2 11 (by rw [B2]) u2 (fun a ha hb => by
    rw [b2, w2] at ha; rw [b2, s2] at hb
    rw [f2 a (Or.inr (by rw [b1, s1]; omega)), f1 a (Or.inr (by rw [b0, s0]; omega))]
    exact hz a (by omega) (by omega))
  obtain ⟨u3, hs3, hp3, D2, f3, r3⟩ := h2 u2 hp2 z2.1 z2.2
  have z3 := cb_zero_of 3 R3 (by rw [B3]; exact hR3) u3 (fun a ha hb => by
    rw [b3, w3] at ha; rw [b3, s3] at hb
    rw [f3 a (Or.inr (by rw [b2, s2]; omega)), f2 a (Or.inr (by rw [b1, s1]; omega)),
      f1 a (Or.inr (by rw [b0, s0]; omega))]
    exact hz a (by omega) (by omega))
  obtain ⟨v, hs4, hp4, D3, f4, r4⟩ := h3 u3 hp3 z3.1 z3.2
  refine ⟨v, Steps.of_eq (((hs1.trans hs2).trans hs3).trans hs4) (by unfold cbChainSteps; omega)
    (by unfold cbChainSteps; omega), hp4, ?_, ?_, ?_, D3, ?_, ?_⟩
  · refine cbDone_keep 0 12 (by rw [B0]) u3 v _ (cbDone_keep 0 12 (by rw [B0]) u2 u3 _
      (cbDone_keep 0 12 (by rw [B0]) u1 u2 _ D0 (le_refl _) (fun a ha => f2 a (Or.inl (by rw [b1]; rw [b0, s0] at ha; omega))))
      (le_refl _) (fun a ha => f3 a (Or.inl (by rw [b2]; rw [b0, s0] at ha; omega))))
      (le_refl _) (fun a ha => f4 a (Or.inl (by rw [b3]; rw [b0, s0] at ha; omega)))
  · refine cbDone_keep 1 11 (by rw [B1]) u3 v _ (cbDone_keep 1 11 (by rw [B1]) u2 u3 _ D1
      (le_refl _) (fun a ha => f3 a (Or.inl (by rw [b2]; rw [b1, s1] at ha; omega))))
      (le_refl _) (fun a ha => f4 a (Or.inl (by rw [b3]; rw [b1, s1] at ha; omega)))
  · exact cbDone_keep 2 11 (by rw [B2]) u3 v _ D2 (le_refl _)
      (fun a ha => f4 a (Or.inl (by rw [b3]; rw [b2, s2] at ha; omega)))
  · intro a ha
    rw [b3, s3] at f4; rw [b2, s2] at f3; rw [b1, s1] at f2; rw [b0, s0] at f1
    rw [f4 a (by omega), f3 a (by omega), f2 a (by omega), f1 a (by omega)]
  · intro r hr; rw [r4 r hr, r3 r hr, r2 r hr, r1 r hr]

theorem sg_layer0 : CbLayerRun signImage 0 12 0x2c74#64 0x2c94#64 :=
  drv_layer codeAt_SG_cbuild 0 12 (by decide) (by decide)
    (fun u hu => drv_P0 (CodeAt.sub codeAt_SG_cb_drv 0 7 (by decide)) u (by rw [hu]; rfl))
    2097024#21
    (fun t ht => by rw [CodeAt.fetch_at codeAt_SG_cb_drv 7 0xf81fffef#32 rfl t (by rw [ht]; try rfl)]; rfl)
    (by decide) (by decide)

theorem sg_layer1 : CbLayerRun signImage 1 11 0x2c94#64 0x2cb4#64 :=
  drv_layer codeAt_SG_cbuild 1 11 (by decide) (by decide)
    (fun u hu => drv_P1 (CodeAt.sub codeAt_SG_cb_drv 8 7 (by decide)) u (by rw [hu]; rfl))
    2096992#21
    (fun t ht => by rw [CodeAt.fetch_at codeAt_SG_cb_drv 15 0xf61fffef#32 rfl t (by rw [ht]; try rfl)]; rfl)
    (by decide) (by decide)

theorem sg_layer2 : CbLayerRun signImage 2 11 0x2cb4#64 0x2cd4#64 :=
  drv_layer codeAt_SG_cbuild 2 11 (by decide) (by decide)
    (fun u hu => drv_P2 (CodeAt.sub codeAt_SG_cb_drv 16 7 (by decide)) u (by rw [hu]; rfl))
    2096960#21
    (fun t ht => by rw [CodeAt.fetch_at codeAt_SG_cb_drv 23 0xf41fffef#32 rfl t (by rw [ht]; try rfl)]; rfl)
    (by decide) (by decide)

theorem sg_layer3 : CbLayerRun signImage 3 10 0x2cd4#64 0x2cf4#64 :=
  drv_layer codeAt_SG_cbuild 3 10 (by decide) (by decide)
    (fun u hu => drv_P3s (CodeAt.sub codeAt_SG_cb_drv 24 7 (by decide)) u (by rw [hu]; rfl))
    2096928#21
    (fun t ht => by rw [CodeAt.fetch_at codeAt_SG_cb_drv 31 0xf21fffef#32 rfl t (by rw [ht]; try rfl)]; rfl)
    (by decide) (by decide)

theorem sg_cb_run (u : MachineState) (hpc : u.pc = 0x2c74#64)
    (hz : ∀ a : Word, 0xfc79d0 ≤ a.toNat → a.toNat < 0xfea328 + 5448 * (10 + 1) → u.getMem a = 0) :
    ∃ v, Steps signImage u (cbChainSteps 10 + 1) (cbChainSteps 10 + 1) v ∧ v.pc = 0x2730#64 ∧
      CbDone 0 v (12 + 1) ∧ CbDone 1 v (11 + 1) ∧ CbDone 2 v (11 + 1) ∧ CbDone 3 v (10 + 1) ∧
      (∀ a : Word, (a.toNat < 0xfc7af0 ∨ 0xfea328 + 5448 * (10 + 1) ≤ a.toNat) → v.getMem a = u.getMem a) ∧
      RegsPreserved (.x0 :: cbRegs) u v := by
  obtain ⟨v, hs, hpcv, D0, D1, D2, D3, hf, hr⟩ := cb_chain (by decide) (by decide)
    sg_layer0 sg_layer1 sg_layer2 sg_layer3 u hpc hz
  have hfj : fetch signImage v = some (.base (.JAL .x0 2095676#21)) := by
    rw [CodeAt.fetch_at codeAt_SG_cb_drv 32 0xa3dff06f#32 rfl v (by rw [hpcv]; rfl)]; rfl
  have hj := Steps.of_jal_x hfj
  refine ⟨_, hs.trans hj, by change v.pc + signExtend21 _ = _; rw [hpcv]; rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i' hi j hj'; rw [MachineState.getMem_setPC, MachineState.getMem_setReg]; exact D0 i' hi j hj'
  · intro i' hi j hj'; rw [MachineState.getMem_setPC, MachineState.getMem_setReg]; exact D1 i' hi j hj'
  · intro i' hi j hj'; rw [MachineState.getMem_setPC, MachineState.getMem_setReg]; exact D2 i' hi j hj'
  · intro i' hi j hj'; rw [MachineState.getMem_setPC, MachineState.getMem_setReg]; exact D3 i' hi j hj'
  · intro a ha; rw [MachineState.getMem_setPC, MachineState.getMem_setReg]; exact hf a ha
  · intro r hr'
    rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (fun h => hr' (by rw [← h]; exact List.mem_cons_self))]
    exact hr r (fun h => hr' (List.mem_cons_of_mem _ h))

theorem vf_layer0 : CbLayerRun verifyImage 0 12 0x255c#64 0x257c#64 :=
  drv_layer codeAt_VF_cbuild 0 12 (by decide) (by decide)
    (fun u hu => drv_P0 (CodeAt.sub codeAt_VF_cb_drv 0 7 (by decide)) u (by rw [hu]; rfl))
    2097024#21
    (fun t ht => by rw [CodeAt.fetch_at codeAt_VF_cb_drv 7 0xf81fffef#32 rfl t (by rw [ht]; try rfl)]; rfl)
    (by decide) (by decide)

theorem vf_layer1 : CbLayerRun verifyImage 1 11 0x257c#64 0x259c#64 :=
  drv_layer codeAt_VF_cbuild 1 11 (by decide) (by decide)
    (fun u hu => drv_P1 (CodeAt.sub codeAt_VF_cb_drv 8 7 (by decide)) u (by rw [hu]; rfl))
    2096992#21
    (fun t ht => by rw [CodeAt.fetch_at codeAt_VF_cb_drv 15 0xf61fffef#32 rfl t (by rw [ht]; try rfl)]; rfl)
    (by decide) (by decide)

theorem vf_layer2 : CbLayerRun verifyImage 2 11 0x259c#64 0x25bc#64 :=
  drv_layer codeAt_VF_cbuild 2 11 (by decide) (by decide)
    (fun u hu => drv_P2 (CodeAt.sub codeAt_VF_cb_drv 16 7 (by decide)) u (by rw [hu]; rfl))
    2096960#21
    (fun t ht => by rw [CodeAt.fetch_at codeAt_VF_cb_drv 23 0xf41fffef#32 rfl t (by rw [ht]; try rfl)]; rfl)
    (by decide) (by decide)

theorem vf_layer3 : CbLayerRun verifyImage 3 4 0x25bc#64 0x25dc#64 :=
  drv_layer codeAt_VF_cbuild 3 4 (by decide) (by decide)
    (fun u hu => drv_P3v (CodeAt.sub codeAt_VF_cb_drv 24 7 (by decide)) u (by rw [hu]; rfl))
    2096928#21
    (fun t ht => by rw [CodeAt.fetch_at codeAt_VF_cb_drv 31 0xf21fffef#32 rfl t (by rw [ht]; try rfl)]; rfl)
    (by decide) (by decide)

theorem vf_cb_run (u : MachineState) (hpc : u.pc = 0x255c#64)
    (hz : ∀ a : Word, 0xfc79d0 ≤ a.toNat → a.toNat < 0xfea328 + 5448 * (4 + 1) → u.getMem a = 0) :
    ∃ v, Steps verifyImage u (cbChainSteps 4 + 1) (cbChainSteps 4 + 1) v ∧ v.pc = 0x16c0#64 ∧
      CbDone 0 v (12 + 1) ∧ CbDone 1 v (11 + 1) ∧ CbDone 2 v (11 + 1) ∧ CbDone 3 v (4 + 1) ∧
      (∀ a : Word, (a.toNat < 0xfc7af0 ∨ 0xfea328 + 5448 * (4 + 1) ≤ a.toNat) → v.getMem a = u.getMem a) ∧
      RegsPreserved (.x0 :: cbRegs) u v := by
  obtain ⟨v, hs, hpcv, D0, D1, D2, D3, hf, hr⟩ := cb_chain (by decide) (by decide)
    vf_layer0 vf_layer1 vf_layer2 vf_layer3 u hpc hz
  have hfj : fetch verifyImage v = some (.base (.JAL .x0 2093284#21)) := by
    rw [CodeAt.fetch_at codeAt_VF_cb_drv 32 0x8e4ff06f#32 rfl v (by rw [hpcv]; rfl)]; rfl
  have hj := Steps.of_jal_x hfj
  refine ⟨_, hs.trans hj, by change v.pc + signExtend21 _ = _; rw [hpcv]; rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i' hi j hj'; rw [MachineState.getMem_setPC, MachineState.getMem_setReg]; exact D0 i' hi j hj'
  · intro i' hi j hj'; rw [MachineState.getMem_setPC, MachineState.getMem_setReg]; exact D1 i' hi j hj'
  · intro i' hi j hj'; rw [MachineState.getMem_setPC, MachineState.getMem_setReg]; exact D2 i' hi j hj'
  · intro i' hi j hj'; rw [MachineState.getMem_setPC, MachineState.getMem_setReg]; exact D3 i' hi j hj'
  · intro a ha; rw [MachineState.getMem_setPC, MachineState.getMem_setReg]; exact hf a ha
  · intro r hr'
    rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (fun h => hr' (by rw [← h]; exact List.mem_cons_self))]
    exact hr r (fun h => hr' (List.mem_cons_of_mem _ h))

end ShrincsGolfCandidate.F5d.CountBuild
