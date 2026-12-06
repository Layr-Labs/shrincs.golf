import ShrincsGolfCandidate.F5d.SplitBuild

/-!
# F5d · the sign image's table builders

The sign image has no cycle ceiling (only the global step limit), so it builds the count and split tables with
two small routines instead of the verify image's unrolled ones (`CountBuild.cbuild`, `SplitBuild.sbuild`). Both
are entered through the same stubs in the dead body of the old `wots_eval_digest` (word 404) and called by the same
drivers (`jal t6`), so only the callees differ.

**Flat count builder.** A layer's count block is `R + 1` rows of `D = U + 1` words. Seen as one flat array (with
the zero pad of `w` words below it), every entry of rows `1 .. R`, including each row's zero tail, satisfies

  `n[q] = n[q - 1] + n[q - D] - n[q - D - w]`

(`cnt_slide`; at a row's first column `n[q - 1]` is the previous row's last column, which is zero, and the lagged
read of row `i - 2` lands in its zero tail or, for `i = 1`, in the pad). So one loop over the whole block suffices:

```
stub:    addi t0, zero, 1        # n(0, 0) = 1
         sd   t0, 0(a0)
         add  t2, a0, a1         # p = row 1
         jal  zero, cbuildF
cbuildF: mul  t5, a1, a4         # end = p + S R
         add  t5, t5, t2
loop:    ld   a5, -8(t2)         # n[q - 1]
         sub  t4, t2, a1
         ld   a6, 0(t4)          # n[q - D]
         sub  t3, t4, a3
         ld   a7, 0(t3)          # n[q - D - w]
         add  a5, a5, a6
         sub  a5, a5, a7
         sd   a5, 0(t2)
         addi t2, t2, 8
         bne  t2, t5, loop
         jalr zero, 0(t6)
```

**One-entry split builder.** `sbuild1` accumulates one split prefix per iteration (as the original single-entry
builder), behind the stub `addi t0, zero, 0; addi t1, zero, 0; jal zero, sbuild1`.
-/

namespace ShrincsGolfCandidate.F5d.SignBuild

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 BigOperators
open ShrincsGolfCandidate.F5_2871.Digits
open ShrincsGolfCandidate.F5_2871.Machine.Rv
open ShrincsGolfCandidate.F5_2871.Machine.Images
open ShrincsGolfCandidate.F5_2871.Machine.AutoLayout
open ShrincsGolfCandidate.F5_2871.Machine.Base
open ShrincsGolfCandidate.F5d.DenseEval
open ShrincsGolfCandidate.F5d.CountBuild
open ShrincsGolfCandidate.F5d.SplitBuild

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

/-! ### The flat count builder -/

def cfBlk (i n : Nat) : List (BitVec 32) := (CODE_cbuildF.drop i).take n

theorem cfCode {image : Image} {C : Word} (hcode : CodeAt image C CODE_cbuildF) (i n : Nat)
    (h : i + n ≤ 13) : CodeAt image (C + BitVec.ofNat 64 (4 * i)) (cfBlk i n) :=
  CodeAt.sub hcode i n (by simpa [show CODE_cbuildF.length = 13 from rfl] using h)

/-- The stub's first three words. -/
def cfBlkI : List (BitVec 32) := [0x00100293#32, 0x00553023#32, 0x00b503b3#32]

shrincs_block cfSymI := symRun {} cfBlkI 0x1000#64 5
shrincs_block cfSymH := symRun {} (cfBlk 0 2) 0x1000#64 4
shrincs_block cfSymL := symRun {} (cfBlk 2 10) 0x1000#64 12

theorem cfIndepI : allPcIndep cfBlkI = true := by decide
theorem cfIndepH : allPcIndep (cfBlk 0 2) = true := by decide
theorem cfIndepL : allPcIndep (cfBlk 2 10) = true := by decide


section
variable {image : Image} {C : Word} (hcode : CodeAt image C CODE_cbuildF)
include hcode

/-- One loop iteration (words 2 to 11). -/
theorem cf_N (u : MachineState) (hpc : u.pc = C + BitVec.ofNat 64 (4 * 2)) (P S W En a b c : Nat)
    (hP : P + 8 ≤ 2 ^ 24) (hP8 : P % 8 = 0) (hS8 : S % 8 = 0) (hW8 : W % 8 = 0) (hPSW : S + W ≤ P) (hP8' : 8 ≤ P)
    (hE : En < 2 ^ 64)
    (h7 : u.getReg .x7 = BitVec.ofNat 64 P) (h11 : u.getReg .x11 = BitVec.ofNat 64 S)
    (h13 : u.getReg .x13 = BitVec.ofNat 64 W) (h30 : u.getReg .x30 = BitVec.ofNat 64 En)
    (hma : u.getMem (BitVec.ofNat 64 (P - 8)) = BitVec.ofNat 64 a)
    (hmb : u.getMem (BitVec.ofNat 64 (P - S)) = BitVec.ofNat 64 b)
    (hmc : u.getMem (BitVec.ofNat 64 (P - S - W)) = BitVec.ofNat 64 c) :
    ∃ v, Steps image u 10 10 v ∧
      v.pc = (if P + 8 ≠ En then C + BitVec.ofNat 64 (4 * 2) else C + BitVec.ofNat 64 (4 * 12)) ∧
      v.getReg .x7 = BitVec.ofNat 64 (P + 8) ∧
      v.getMem (BitVec.ofNat 64 P) = BitVec.ofNat 64 a + BitVec.ofNat 64 b - BitVec.ofNat 64 c ∧
      (∀ x, x ≠ BitVec.ofNat 64 P → v.getMem x = u.getMem x) ∧
      RegsPreserved [.x7, .x15, .x16, .x17, .x28, .x29] u v := by
  have e1 : BitVec.ofNat 64 P + 18446744073709551608#64 = BitVec.ofNat 64 (P - 8) := bv_add_m8 (by omega) (by omega)
  have e2 : BitVec.ofNat 64 P - BitVec.ofNat 64 S = BitVec.ofNat 64 (P - S) := bv_ofNat_sub (by omega) (by omega)
  have e3 : BitVec.ofNat 64 (P - S) - BitVec.ofNat 64 W = BitVec.ofNat 64 (P - S - W) :=
    bv_ofNat_sub (by omega) (by omega)
  have e8 : BitVec.ofNat 64 P + 8#64 = BitVec.ofNat 64 (P + 8) := bv_ofNat_add _ _
  have hobl : cfSymL.res.obligs u := by
    simp only [Result.obligs, cfSymL.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, h7, h11, h13,
      BitVec.add_zero, e1, e2, e3]
    and_intros
    all_goals (apply accessValid_of_nat <;> simp only [MEMORY_BYTES, BitVec.toNat_ofNat] <;> omega)
  have hst := symRun_reloc cfSymL cfIndepL (cfCode hcode 2 10 (by decide)) u hpc hobl
  set v := cfSymL.res.st.toState u (cfSymL.res.pc.eval u + ((C + BitVec.ofNat 64 (4 * 2)) - 0x1000#64))
    with hv
  refine ⟨v, Steps.of_eq hst rfl rfl, ?_, ?_, ?_, ?_, SymState.regsPreserved (by decide) u _⟩
  · rw [hv]
    simp only [SymState.toState_pc, cfSymL.res]
    rw [E_eval_ite]
    refine pc_branch C _ _ _ ?_ 2 2 12 _ _ rfl rfl
    simp only [CmpOp.eval, E.eval, BinOp.eval, h7, h30, e8]
    rw [bne_iff_ne, ne_eq]
    constructor
    · intro h hPE; exact h (by rw [hPE])
    · intro h heq; apply h
      have := congrArg BitVec.toNat heq
      rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt hE] at this; exact this
  · rw [hv]; simp only [SymState.toState_getReg, cfSymL.res, RegFile.get, E.eval, BinOp.eval, h7, e8]
  · rw [hv]
    simp only [SymState.toState_getMem, cfSymL.res, memEval, Addr.eval, E.eval, BinOp.eval, h7, h11, h13,
      BitVec.add_zero, e1, e2, e3, hma, hmb, hmc, ↓reduceIte]
  · intro x hx
    rw [hv]
    simp only [SymState.toState_getMem, cfSymL.res, memEval, Addr.eval, E.eval, h7, BitVec.add_zero, hx,
      ↓reduceIte]

/-- The loop from entry `q` to `q1` of a flat array at `B`: entry `q'` gets `V q'`. -/
theorem cf_loop (B D w q1 : Nat) (V : Nat → Nat)
    (hq1 : B + 8 * q1 ≤ 2 ^ 24) (hB8 : B % 8 = 0) (hD1 : 1 ≤ D)
    (hrec : ∀ q, D + w ≤ q → q < q1 → V q + V (q - D - w) = V (q - 1) + V (q - D)) :
    ∀ k q (u : MachineState), q + k = q1 → 1 ≤ k → D + w ≤ q →
      u.pc = C + BitVec.ofNat 64 (4 * 2) →
      u.getReg .x7 = BitVec.ofNat 64 (B + 8 * q) → u.getReg .x11 = BitVec.ofNat 64 (8 * D) →
      u.getReg .x13 = BitVec.ofNat 64 (8 * w) → u.getReg .x30 = BitVec.ofNat 64 (B + 8 * q1) →
      (∀ q' < q, u.getMem (BitVec.ofNat 64 (B + 8 * q')) = BitVec.ofNat 64 (V q')) →
      ∃ v, Steps image u (10 * k) (10 * k) v ∧ v.pc = C + BitVec.ofNat 64 (4 * 12) ∧
        (∀ q' < q1, v.getMem (BitVec.ofNat 64 (B + 8 * q')) = BitVec.ofNat 64 (V q')) ∧
        (∀ a : Word, (a.toNat < B + 8 * q ∨ B + 8 * q1 ≤ a.toNat) → v.getMem a = u.getMem a) ∧
        RegsPreserved [.x7, .x15, .x16, .x17, .x28, .x29] u v := by
  intro k
  induction k with
  | zero => intro q u _ hk; omega
  | succ k ih =>
    intro q u hqk _ hqD hpc h7 h11 h13 h30 hM
    obtain ⟨v, hst, hpcv, h7v, hmv, hmo, hreg⟩ :=
      cf_N hcode u hpc (B + 8 * q) (8 * D) (8 * w) (B + 8 * q1) (V (q - 1)) (V (q - D)) (V (q - D - w))
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) h7 h11 h13 h30
        (by rw [show B + 8 * q - 8 = B + 8 * (q - 1) by omega]; exact hM _ (by omega))
        (by rw [show B + 8 * q - 8 * D = B + 8 * (q - D) by omega]; exact hM _ (by omega))
        (by rw [show B + 8 * q - 8 * D - 8 * w = B + 8 * (q - D - w) by omega]; exact hM _ (by omega))
    rw [bv_acc_step (hrec q hqD (by omega))] at hmv
    by_cases hlast : k = 0
    · subst hlast
      refine ⟨v, Steps.of_eq hst (by omega) (by omega), by rw [hpcv, if_neg (by omega)], ?_, ?_, hreg⟩
      · intro q' hq'
        by_cases hqq : q' = q
        · subst hqq; exact hmv
        · rw [hmo _ (bv_ne_of_toNat_ne (by omega) (by omega) (by omega))]; exact hM q' (by omega)
      · intro a ha
        apply hmo
        intro h; rw [h, bv_ofNat_toNat_of_lt (by omega)] at ha; omega
    · have hpcv' : v.pc = C + BitVec.ofNat 64 (4 * 2) := by rw [hpcv, if_pos (by omega)]
      obtain ⟨t, hst2, hpct, hmt, hmot, hregt⟩ := ih (q + 1) v (by omega) (by omega) (by omega) hpcv'
        (by rw [h7v]; congr 1) (by rw [hreg .x11 (by decide), h11]) (by rw [hreg .x13 (by decide), h13])
        (by rw [hreg .x30 (by decide), h30])
        (fun q' hq' => by
          by_cases hqq : q' = q
          · subst hqq; exact hmv
          · rw [hmo _ (bv_ne_of_toNat_ne (by omega) (by omega) (by omega))]; exact hM q' (by omega))
      refine ⟨t, Steps.of_eq (hst.trans hst2) (by ring) (by ring), hpct, hmt, ?_,
        hreg.trans hregt (fun _ h => h) (fun _ h => h)⟩
      intro a ha
      rw [hmot a (by omega)]
      apply hmo
      intro h; rw [h, bv_ofNat_toNat_of_lt (by omega)] at ha; omega

end

/-! ### The flat entries and their recurrence -/

/-- Entry `q` of a layer's flat block, counted from the first word of its pad (`q < w`: the pad). -/
def flatV (w D q : Nat) : Nat := if q < w then 0 else cnt w ((q - w) / D) ((q - w) % D)

theorem flatV_eq (w D i j : Nat) (hj : j < D) : flatV w D (w + D * i + j) = cnt w i j := by
  have hD : 0 < D := by omega
  unfold flatV
  rw [if_neg (by omega), show w + D * i + j - w = j + D * i by omega, Nat.add_mul_div_left _ _ hD,
    Nat.div_eq_of_lt hj, Nat.zero_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]

theorem flatV_lt (w D q : Nat) (h : q < w) : flatV w D q = 0 := by unfold flatV; rw [if_pos h]

theorem flat_rec (w D b R q : Nat) (hw : 1 ≤ w) (hwD : w < D) (hRb : R ≤ b)
    (hlag : (b - 2) * (w - 1) + w ≤ D - 1) (hlast : (b - 1) * (w - 1) < D - 1)
    (h1 : D + w ≤ q) (h2 : q < w + D * (R + 1)) :
    flatV w D q + flatV w D (q - D - w) = flatV w D (q - 1) + flatV w D (q - D) := by
  have hD : 0 < D := by omega
  obtain ⟨i, j, hj, rfl⟩ : ∃ i j, j < D ∧ q = w + D * i + j :=
    ⟨(q - w) / D, (q - w) % D, Nat.mod_lt _ hD, by have := Nat.div_add_mod (q - w) D; omega⟩
  have hi1 : 1 ≤ i := by
    rcases Nat.eq_zero_or_pos i with h | h
    · subst h; rw [Nat.mul_zero] at h1; omega
    · exact h
  have hiR : i ≤ R := by
    by_contra hc
    have : D * (R + 1) ≤ D * i := Nat.mul_le_mul_left _ (by omega)
    omega
  obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
  have hm : D * (i' + 1) = D * i' + D := Nat.mul_succ _ _
  have hslide := cnt_slide w i' j hw
  rw [flatV_eq w D (i' + 1) j hj, show w + D * (i' + 1) + j - D = w + D * i' + j by omega, flatV_eq w D i' j hj]
  have hq1 : flatV w D (w + D * (i' + 1) + j - 1) = if j = 0 then 0 else cnt w (i' + 1) (j - 1) := by
    by_cases hj0 : j = 0
    · subst hj0
      rw [if_pos rfl, show w + D * (i' + 1) + 0 - 1 = w + D * i' + (D - 1) by omega, flatV_eq w D i' (D - 1) (by omega)]
      apply cnt_eq_zero_of_lt
      have : i' * (w - 1) ≤ (b - 1) * (w - 1) := Nat.mul_le_mul_right _ (by omega)
      omega
    · rw [if_neg hj0, show w + D * (i' + 1) + j - 1 = w + D * (i' + 1) + (j - 1) by omega,
        flatV_eq w D (i' + 1) (j - 1) (by omega)]
  have hq2 : flatV w D (w + D * i' + j - w) = if w ≤ j then cnt w i' (j - w) else 0 := by
    by_cases hwj : w ≤ j
    · rw [if_pos hwj, show w + D * i' + j - w = w + D * i' + (j - w) by omega,
        flatV_eq w D i' (j - w) (by omega)]
    · rw [if_neg hwj]
      by_cases hi0 : i' = 0
      · subst hi0
        exact flatV_lt w D _ (by rw [Nat.mul_zero]; omega)
      · obtain ⟨i'', rfl⟩ : ∃ i'', i' = i'' + 1 := ⟨i' - 1, by omega⟩
        have hm2 : D * (i'' + 1) = D * i'' + D := Nat.mul_succ _ _
        rw [show w + D * (i'' + 1) + j - w = w + D * i'' + (D + j - w) by omega,
          flatV_eq w D i'' (D + j - w) (by omega)]
        apply cnt_eq_zero_of_lt
        have : i'' * (w - 1) ≤ (b - 2) * (w - 1) := Nat.mul_le_mul_right _ (by omega)
        omega
  rw [hq1, hq2]; exact hslide

theorem cfFacts (l : Fin 4) : htW l < denseU l + 1 ∧ (denseB l - 1) * (htW l - 1) < denseU l := by
  fin_cases l <;> decide

/-! ### One layer -/

def cfLayerSteps (l : Fin 4) (R : Nat) : Nat := 3 + 1 + 2 + 10 * (R * (denseU l + 1)) + 1
def cfLayerCycles (l : Fin 4) (R : Nat) : Nat := 3 + 1 + 5 + 10 * (R * (denseU l + 1)) + 1

section
variable {image : Image} {C : Word} (hcode : CodeAt image C CODE_cbuildF)
include hcode

theorem cf_layer (l : Fin 4) (R : Nat) (hR1 : 1 ≤ R) (hR : R ≤ denseB l) (u : MachineState)
    {I : Word} (hI : CodeAt image I cfBlkI) (offI : BitVec 21)
    (hjI : ∀ t : MachineState, t.pc = I + 12#64 → fetch image t = some (.base (.JAL .x0 offI)))
    (hoffI : I + 12#64 + signExtend21 offI = C) (hpc : u.pc = I)
    (h10 : u.getReg .x10 = BitVec.ofNat 64 (denseCountBase l)) (h11 : u.getReg .x11 = BitVec.ofNat 64 (cbS l))
    (h13 : u.getReg .x13 = BitVec.ofNat 64 (8 * htW l))
    (h14 : u.getReg .x14 = BitVec.ofNat 64 R) (hZ : CbZero l u 0 R) (hP : CbPad l u) :
    ∃ v, Steps image u (cfLayerSteps l R) (cfLayerCycles l R) v ∧ v.pc = u.getReg .x31 &&& ~~~1#64 ∧
      CbDone l v (R + 1) ∧
      (∀ a : Word, (a.toNat < denseCountBase l ∨ cbEnd l R ≤ a.toNat) → v.getMem a = u.getMem a) ∧
      RegsPreserved cbClob u v := by
  obtain ⟨hw2, hwB, hTop, hB8, hlag, hS20, hE20, hb20, hb2, hUb, hW20⟩ := cbFacts l
  obtain ⟨hwD, hlast⟩ := cfFacts l
  have hSD : cbS l = 8 * (denseU l + 1) := rfl
  have hEnd : cbEnd l R = denseCountBase l + cbS l * (R + 1) := rfl
  have hSR : cbS l * (R + 1) ≤ cbS l * (denseB l + 1) := Nat.mul_le_mul_left _ (by omega)
  have hDR : (denseU l + 1) * (R + 1) = (denseU l + 1) * R + (denseU l + 1) := Nat.mul_succ _ _
  have hSRe : cbS l * (R + 1) = 8 * ((denseU l + 1) * R) + 8 * (denseU l + 1) := by
    rw [hSD, Nat.mul_assoc, hDR]; ring
  -- the stub's words 0 to 2
  have hobl : cfSymI.res.obligs u := by
    simp only [Result.obligs, cfSymI.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h10, BitVec.add_zero]
    apply accessValid_of_nat <;> simp only [MEMORY_BYTES, BitVec.toNat_ofNat] <;> omega
  have hstI := symRun_reloc cfSymI cfIndepI hI u hpc hobl
  set u1 := cfSymI.res.st.toState u (cfSymI.res.pc.eval u + (I - 0x1000#64)) with hu1
  have hregI : RegsPreserved [.x5, .x7] u u1 := SymState.regsPreserved (by decide) u _
  have hmI0 : u1.getMem (BitVec.ofNat 64 (denseCountBase l)) = 1#64 := by
    rw [hu1]; simp only [SymState.toState_getMem, cfSymI.res, memEval, Addr.eval, E.eval, BinOp.eval, h10,
      BitVec.add_zero, ↓reduceIte]
  have hmIo : ∀ a, a ≠ BitVec.ofNat 64 (denseCountBase l) → u1.getMem a = u.getMem a := by
    intro a ha
    rw [hu1]; simp only [SymState.toState_getMem, cfSymI.res, memEval, Addr.eval, E.eval, h10, BitVec.add_zero,
      ha, ↓reduceIte]
  have hu1pc0 : u1.pc = I + 12#64 := by
    rw [hu1]; simp only [SymState.toState_pc, cfSymI.res, E.eval]
    first | exact bv_reloc_pc0 I 12#64 | (rw [← bv_reloc_pc0 I 12#64]; rfl)
  have hu1_7 : u1.getReg .x7 = BitVec.ofNat 64 (denseCountBase l + cbS l) := by
    rw [hu1]; simp only [SymState.toState_getReg, cfSymI.res, RegFile.get, E.eval, BinOp.eval, h10, h11,
      bv_ofNat_add]
  -- the stub's `jal zero`
  have hstJI : Steps image u1 1 1 (u1.setPC (u1.pc + signExtend21 offI)) := Steps.of_jal_x (hjI u1 hu1pc0)
  set u2 := u1.setPC (u1.pc + signExtend21 offI) with hu2
  have hu2pc : u2.pc = C + BitVec.ofNat 64 (4 * 0) := by
    rw [hu2]; show u1.pc + signExtend21 offI = _; rw [hu1pc0, hoffI]; exact (BitVec.add_zero _).symm
  have hg2 : ∀ r, u2.getReg r = u1.getReg r := fun r => by rw [hu2, MachineState.getReg_setPC]
  have hm2 : ∀ a, u2.getMem a = u1.getMem a := fun a => by rw [hu2, MachineState.getMem_setPC]
  -- words 0, 1: the end pointer
  have hstH := symRun_reloc cfSymH cfIndepH (cfCode hcode 0 2 (by decide)) u2 hu2pc
    (by simp [Result.obligs, cfSymH.res, Oblig.all])
  set u3 := cfSymH.res.st.toState u2 (cfSymH.res.pc.eval u2 + ((C + BitVec.ofNat 64 (4 * 0)) - 0x1000#64))
    with hu3
  have hregH : RegsPreserved [.x30] u2 u3 := SymState.regsPreserved (by decide) u2 _
  have hmemH : ∀ a, u3.getMem a = u2.getMem a := SymState.memEq_of_nil rfl u2 _
  have hu3pc : u3.pc = C + BitVec.ofNat 64 (4 * 2) := by
    rw [hu3]; simp only [SymState.toState_pc, cfSymH.res, E.eval]; exact bv_reloc_off C _ _ _ rfl
  have hu3_30 : u3.getReg .x30 = BitVec.ofNat 64
      (denseCountBase l - 8 * htW l + 8 * (htW l + (denseU l + 1) * (R + 1))) := by
    rw [hu3]; simp only [SymState.toState_getReg, cfSymH.res, RegFile.get, E.eval, BinOp.eval, hg2,
      hregI .x11 (by decide), hregI .x14 (by decide), h11, h14, hu1_7, bv_ofNat_mul, bv_ofNat_add]
    congr 1
    have : cbS l * R = 8 * ((denseU l + 1) * R) := by rw [hSD, Nat.mul_assoc]
    omega
  have hr3 : ∀ r, r ≠ .x30 → r ≠ .x5 → r ≠ .x7 → u3.getReg r = u.getReg r := fun r h1 h2 h3 => by
    rw [hregH r (by simp [h1]), hg2, hregI r (by simp [h2, h3])]
  -- the loop
  obtain ⟨v4, hstL, hpc4, hm4, hmo4, hreg4⟩ := cf_loop hcode (denseCountBase l - 8 * htW l) (denseU l + 1) (htW l)
    (htW l + (denseU l + 1) * (R + 1)) (flatV (htW l) (denseU l + 1)) (by omega) (by omega) (by omega)
    (fun q h1 h2 => flat_rec (htW l) (denseU l + 1) (denseB l) R q (by omega) hwD hR (by omega) (by omega) h1 h2)
    (R * (denseU l + 1)) (htW l + (denseU l + 1)) u3 (by rw [Nat.mul_comm R]; omega) (Nat.mul_pos hR1 (by omega))
    (by omega) hu3pc
    (by rw [hregH .x7 (by decide), hg2, hu1_7]; congr 1; omega)
    (by rw [hr3 .x11 (by decide) (by decide) (by decide), h11]; rfl)
    (by rw [hr3 .x13 (by decide) (by decide) (by decide), h13])
    hu3_30
    (fun q' hq' => by
      rw [hmemH, hm2]
      by_cases hqw : q' < htW l
      · rw [flatV_lt _ _ _ hqw, show denseCountBase l - 8 * htW l + 8 * q' =
          denseCountBase l - 8 * (htW l - 1 - q' + 1) by omega,
          hmIo _ (bv_ne_of_toNat_ne (by omega) (by omega) (by omega)), hP (htW l - 1 - q') (by omega)]
      · have hq : q' = htW l + (denseU l + 1) * 0 + (q' - htW l) := by rw [Nat.mul_zero]; omega
        rw [hq, flatV_eq _ _ 0 _ (by omega), cnt_zero]
        by_cases hj0 : q' - htW l = 0
        · rw [if_pos hj0, hj0]
          simp only [Nat.mul_zero, Nat.add_zero]
          rw [show denseCountBase l - 8 * htW l + 8 * htW l = denseCountBase l by omega, hmI0]
          try rfl
        · rw [if_neg hj0, show denseCountBase l - 8 * htW l + 8 * (htW l + (denseU l + 1) * 0 + (q' - htW l)) =
              denseCountBase l + cbS l * 0 + 8 * (q' - htW l) by rw [Nat.mul_zero, Nat.mul_zero]; omega,
            hmIo _ (bv_ne_of_toNat_ne (by rw [Nat.mul_zero]; omega) (by omega) (by rw [Nat.mul_zero]; omega)),
            hZ 0 le_rfl (Nat.zero_le _) (q' - htW l) (by omega)])
  -- word 12: `jalr zero, 0(t6)`
  have hf : fetch image v4 = some (.base (.JALR .x0 .x31 0#12)) := by
    rw [CodeAt.fetch_at (cfCode hcode 12 1 (by decide)) 0 0x000f8067#32 rfl v4
      (by rw [hpc4]; exact (BitVec.add_zero _).symm)]; rfl
  have hstJ := Steps.of_jalr0 hf
  have h31 : v4.getReg .x31 = u.getReg .x31 := by
    rw [hreg4 .x31 (by decide), hr3 .x31 (by decide) (by decide) (by decide)]
  refine ⟨_, Steps.of_eq ((((hstI.trans hstJI).trans hstH).trans hstL).trans hstJ)
      (by simp [cfSymI.res, cfSymH.res, cfLayerSteps]) (by simp [cfSymI.res, cfSymH.res, cfLayerCycles]), ?_, ?_, ?_, ?_⟩
  · show v4.getReg .x31 &&& ~~~1#64 = _; rw [h31]
  · intro i' hi' j hj
    rw [MachineState.getMem_setPC]
    have hmi : (denseU l + 1) * (i' + 1) ≤ (denseU l + 1) * (R + 1) := Nat.mul_le_mul_left _ (by omega)
    have hmi' : (denseU l + 1) * (i' + 1) = (denseU l + 1) * i' + (denseU l + 1) := Nat.mul_succ _ _
    have hSi : cbS l * i' = 8 * ((denseU l + 1) * i') := by rw [hSD, Nat.mul_assoc]
    rw [show denseCountBase l + cbS l * i' + 8 * j =
        denseCountBase l - 8 * htW l + 8 * (htW l + (denseU l + 1) * i' + j) by omega,
      hm4 _ (by omega), flatV_eq _ _ _ _ (by omega)]
  · intro a ha
    rw [MachineState.getMem_setPC, hmo4 a (by rw [hEnd] at ha; omega), hmemH, hm2]
    apply hmIo
    intro h; rw [h, bv_ofNat_toNat_of_lt (by omega)] at ha; rw [hEnd] at ha; omega
  · intro r hr
    have sub : ∀ r ∈ ([.x7, .x15, .x16, .x17, .x28, .x29] : List Reg), r ∈ cbClob := by decide
    have m30 : Reg.x30 ∈ cbClob := by decide
    have m5 : Reg.x5 ∈ cbClob := by decide
    have m7 : Reg.x7 ∈ cbClob := by decide
    rw [MachineState.getReg_setPC, hreg4 r (fun h => hr (sub r h)),
      hr3 r (fun h => hr (h ▸ m30)) (fun h => hr (h ▸ m5)) (fun h => hr (h ▸ m7))]

end

theorem cfRoutine {image : Image} {C I : Word} (hcode : CodeAt image C CODE_cbuildF) (hI : CodeAt image I cfBlkI)
    (offI : BitVec 21) (hjI : ∀ t : MachineState, t.pc = I + 12#64 → fetch image t = some (.base (.JAL .x0 offI)))
    (hoffI : I + 12#64 + signExtend21 offI = C) : CbRoutine image I cfLayerSteps cfLayerCycles :=
  fun l R hR1 hR u hpc h10 h11 _ h13 h14 hZ hP =>
    cf_layer hcode l R hR1 hR u hI offI hjI hoffI hpc h10 h11 h13 h14 hZ hP

/-! ### The one-entry split builder -/

def s1Blk (i n : Nat) : List (BitVec 32) := (CODE_sbuild1.drop i).take n

theorem s1Code {image : Image} {C : Word} (hcode : CodeAt image C CODE_sbuild1) (i n : Nat)
    (h : i + n ≤ 16) : CodeAt image (C + BitVec.ofNat 64 (4 * i)) (s1Blk i n) :=
  CodeAt.sub hcode i n (by simpa [show CODE_sbuild1.length = 16 from rfl] using h)

shrincs_block s1SymN := symRun {} (s1Blk 0 15) 0x1000#64 17

theorem s1IndepN : allPcIndep (s1Blk 0 15) = true := by decide
theorem s1N_steps : s1SymN.res.steps = 15 := by decide
theorem s1N_cycles : s1SymN.res.cycles = 21 := by decide

section
variable {image : Image} {C : Word} (hcode : CodeAt image C CODE_sbuild1)
include hcode

/-- One loop iteration (words 0 to 14). -/
theorem s1_N (u : MachineState) (hpc : u.pc = C + BitVec.ofNat 64 (4 * 0)) (O Xp Yp r P X Y : Nat)
    (hO : O + 16 ≤ 2 ^ 24) (hO8 : O % 8 = 0) (hXp : Xp + 8 ≤ 2 ^ 24) (hXp8 : Xp % 8 = 0)
    (hYp : Yp + 8 ≤ 2 ^ 24) (hYp8 : Yp % 8 = 0) (hYp' : 8 ≤ Yp) (hr : 1 ≤ r) (hr' : r < 2 ^ 20)
    (hX : X < 2 ^ 64) (hY : Y < 2 ^ 64) (hP : P + X * Y < 2 ^ 128)
    (h10 : u.getReg .x10 = BitVec.ofNat 64 O) (h11 : u.getReg .x11 = BitVec.ofNat 64 Xp)
    (h12 : u.getReg .x12 = BitVec.ofNat 64 Yp) (h13 : u.getReg .x13 = BitVec.ofNat 64 r)
    (h5 : u.getReg .x5 = BitVec.ofNat 64 (P % 2 ^ 64)) (h6 : u.getReg .x6 = BitVec.ofNat 64 (P / 2 ^ 64))
    (hmX : u.getMem (BitVec.ofNat 64 Xp) = BitVec.ofNat 64 X)
    (hmY : u.getMem (BitVec.ofNat 64 Yp) = BitVec.ofNat 64 Y) :
    ∃ v, Steps image u 15 21 v ∧
      v.pc = (if r - 1 ≠ 0 then C + BitVec.ofNat 64 (4 * 0) else C + BitVec.ofNat 64 (4 * 15)) ∧
      v.getReg .x10 = BitVec.ofNat 64 (O + 16) ∧ v.getReg .x11 = BitVec.ofNat 64 (Xp + 8) ∧
      v.getReg .x12 = BitVec.ofNat 64 (Yp - 8) ∧ v.getReg .x13 = BitVec.ofNat 64 (r - 1) ∧
      v.getReg .x5 = BitVec.ofNat 64 ((P + X * Y) % 2 ^ 64) ∧
      v.getReg .x6 = BitVec.ofNat 64 ((P + X * Y) / 2 ^ 64) ∧
      v.getMem (BitVec.ofNat 64 O) = BitVec.ofNat 64 ((P + X * Y) % 2 ^ 64) ∧
      v.getMem (BitVec.ofNat 64 (O + 8)) = BitVec.ofNat 64 ((P + X * Y) / 2 ^ 64) ∧
      (∀ a, a ≠ BitVec.ofNat 64 O → a ≠ BitVec.ofNat 64 (O + 8) → v.getMem a = u.getMem a) ∧
      RegsPreserved sbClob u v := by
  obtain ⟨hlo, hhi⟩ := acc128 P X Y hX hY hP
  have hobl : s1SymN.res.obligs u := by
    simp only [Result.obligs, s1SymN.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h10, h11, h12,
      BitVec.add_zero]
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      first
      | (apply accessValid_of_nat <;> simp only [MEMORY_BYTES, BitVec.toNat_ofNat] <;> omega)
      | (rw [bv_ofNat_add]; apply accessValid_of_nat <;> simp only [MEMORY_BYTES, BitVec.toNat_ofNat] <;> omega)
  have hst := symRun_reloc s1SymN s1IndepN (s1Code hcode 0 15 (by decide)) u hpc hobl
  set v := s1SymN.res.st.toState u (s1SymN.res.pc.eval u + ((C + BitVec.ofNat 64 (4 * 0)) - 0x1000#64))
    with hv
  have hne : BitVec.ofNat 64 (O + 8) ≠ BitVec.ofNat 64 O := bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
  have e8 : BitVec.ofNat 64 O + 8#64 = BitVec.ofNat 64 (O + 8) := bv_ofNat_add _ _
  refine ⟨v, Steps.of_eq hst s1N_steps s1N_cycles, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    SymState.regsPreserved (by decide) u _⟩
  · rw [hv]
    simp only [SymState.toState_pc, s1SymN.res]
    rw [E_eval_ite]
    refine pc_branch C _ _ _ ?_ 0 0 15 _ _ rfl rfl
    simp only [CmpOp.eval, E.eval, BinOp.eval, h13]
    rw [bne_iff_ne, ne_eq, bv_add_m1 hr (by omega)]
    constructor
    · intro h h0; apply h; rw [h0]
    · intro h h0; apply h
      have := congrArg BitVec.toNat h0
      rw [bv_ofNat_toNat_of_lt (by omega)] at this; simpa using this
  · rw [hv]; simp only [SymState.toState_getReg, s1SymN.res, RegFile.get, E.eval, BinOp.eval, h10, bv_ofNat_add]
  · rw [hv]; simp only [SymState.toState_getReg, s1SymN.res, RegFile.get, E.eval, BinOp.eval, h11, bv_ofNat_add]
  · rw [hv]; simp only [SymState.toState_getReg, s1SymN.res, RegFile.get, E.eval, BinOp.eval, h12]
    exact bv_add_m8 hYp' (by omega)
  · rw [hv]; simp only [SymState.toState_getReg, s1SymN.res, RegFile.get, E.eval, BinOp.eval, h13]
    exact bv_add_m1 hr (by omega)
  · rw [hv]; simp only [SymState.toState_getReg, s1SymN.res, RegFile.get, E.eval, BinOp.eval, h5, h11, h12,
      BitVec.add_zero, hmX, hmY]
    exact hlo
  · rw [hv]; simp only [SymState.toState_getReg, s1SymN.res, RegFile.get, E.eval, BinOp.eval, h5, h6, h11, h12,
      BitVec.add_zero, hmX, hmY]
    exact hhi
  · rw [hv]
    simp only [SymState.toState_getMem, s1SymN.res, memEval, Addr.eval, E.eval, BinOp.eval, h5, h10, h11, h12,
      BitVec.add_zero, hmX, hmY, e8]
    rw [if_neg hne.symm, if_true]; exact hlo
  · rw [hv]
    simp only [SymState.toState_getMem, s1SymN.res, memEval, Addr.eval, E.eval, BinOp.eval, h5, h6, h10, h11, h12,
      BitVec.add_zero, hmX, hmY, e8]
    first | (rw [if_pos rfl]; exact hhi) | (rw [if_true]; exact hhi) | exact hhi
  · intro a h1 h2
    rw [hv]
    simp only [SymState.toState_getMem, s1SymN.res, memEval, Addr.eval, E.eval, BinOp.eval, h10, BitVec.add_zero, e8]
    rw [if_neg h2, if_neg h1]

/-- The loop: iterations `t .. n - 1`. -/
theorem s1_loop (O0 X0 Y0 n : Nat) (Xf Yf Q : Nat → Nat)
    (hO : O0 + 16 * n ≤ 2 ^ 24) (hO8 : O0 % 8 = 0) (hX0 : X0 + 8 * n ≤ O0) (hX8 : X0 % 8 = 0)
    (hY0 : Y0 + 8 ≤ O0) (hY8 : Y0 % 8 = 0) (hYn : 8 * n ≤ Y0) (hn : n < 2 ^ 20)
    (hXf : ∀ t < n, Xf t < 2 ^ 64) (hYf : ∀ t < n, Yf t < 2 ^ 64)
    (hQ : ∀ t < n, Q (t + 1) = Q t + Xf t * Yf t) (hQlt : ∀ t ≤ n, Q t < 2 ^ 128) :
    ∀ k t (u : MachineState), t + k = n → 1 ≤ k →
      u.pc = C + BitVec.ofNat 64 (4 * 0) →
      u.getReg .x10 = BitVec.ofNat 64 (O0 + 16 * t) → u.getReg .x11 = BitVec.ofNat 64 (X0 + 8 * t) →
      u.getReg .x12 = BitVec.ofNat 64 (Y0 - 8 * t) → u.getReg .x13 = BitVec.ofNat 64 k →
      u.getReg .x5 = BitVec.ofNat 64 (Q t % 2 ^ 64) → u.getReg .x6 = BitVec.ofNat 64 (Q t / 2 ^ 64) →
      (∀ t' < n, u.getMem (BitVec.ofNat 64 (X0 + 8 * t')) = BitVec.ofNat 64 (Xf t')) →
      (∀ t' < n, u.getMem (BitVec.ofNat 64 (Y0 - 8 * t')) = BitVec.ofNat 64 (Yf t')) →
      ∃ v, Steps image u (15 * k) (21 * k) v ∧ v.pc = C + BitVec.ofNat 64 (4 * 15) ∧
        v.getReg .x10 = BitVec.ofNat 64 (O0 + 16 * n) ∧
        (∀ t', t ≤ t' → t' < n →
          v.getMem (BitVec.ofNat 64 (O0 + 16 * t')) = BitVec.ofNat 64 (Q (t' + 1) % 2 ^ 64) ∧
          v.getMem (BitVec.ofNat 64 (O0 + 16 * t' + 8)) = BitVec.ofNat 64 (Q (t' + 1) / 2 ^ 64)) ∧
        (∀ a : Word, (a.toNat < O0 + 16 * t ∨ O0 + 16 * n ≤ a.toNat) → v.getMem a = u.getMem a) ∧
        RegsPreserved sbClob u v := by
  intro k
  induction k with
  | zero => intro t u _ hk; omega
  | succ k ih =>
    intro t u htk _ hpc h10 h11 h12 h13 h5 h6 hX hY
    have hP := hQ t (by omega)
    have hPlt := hQlt (t + 1) (by omega)
    rw [hP] at hPlt
    obtain ⟨v, hst, hpcv, h10v, h11v, h12v, h13v, h5v, h6v, hm0, hm8, hmo, hreg⟩ :=
      s1_N hcode u hpc (O0 + 16 * t) (X0 + 8 * t) (Y0 - 8 * t) (k + 1) (Q t) (Xf t) (Yf t)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (hXf t (by omega)) (hYf t (by omega)) hPlt h10 h11 h12 h13 h5 h6 (hX t (by omega)) (hY t (by omega))
    rw [← hP] at h5v h6v hm0 hm8
    have hneO : ∀ a : Word, (a.toNat < O0 + 16 * t ∨ O0 + 16 * n ≤ a.toNat) →
        a ≠ BitVec.ofNat 64 (O0 + 16 * t) ∧ a ≠ BitVec.ofNat 64 (O0 + 16 * t + 8) := by
      intro a ha
      constructor <;> (intro h; rw [h, bv_ofNat_toNat_of_lt (by omega)] at ha; omega)
    have hrd : ∀ t' < n, BitVec.ofNat 64 (X0 + 8 * t') ≠ BitVec.ofNat 64 (O0 + 16 * t) ∧
        BitVec.ofNat 64 (X0 + 8 * t') ≠ BitVec.ofNat 64 (O0 + 16 * t + 8) ∧
        BitVec.ofNat 64 (Y0 - 8 * t') ≠ BitVec.ofNat 64 (O0 + 16 * t) ∧
        BitVec.ofNat 64 (Y0 - 8 * t') ≠ BitVec.ofNat 64 (O0 + 16 * t + 8) := by
      intro t' ht'
      refine ⟨?_, ?_, ?_, ?_⟩ <;> exact bv_ne_of_toNat_ne (by omega) (by omega) (by omega)
    by_cases hlast : k = 0
    · subst hlast
      refine ⟨v, Steps.of_eq hst (by omega) (by omega), by rw [hpcv, if_neg (by omega)],
        by rw [h10v]; congr 1; omega, ?_, ?_, hreg⟩
      · intro t' h1 h2
        obtain rfl : t' = t := by omega
        exact ⟨hm0, hm8⟩
      · intro a ha; exact hmo a (hneO a ha).1 (hneO a ha).2
    · have hpcv' : v.pc = C + BitVec.ofNat 64 (4 * 0) := by rw [hpcv, if_pos (by omega)]
      obtain ⟨w, hst2, hpcw, h10w, hmw, hmow, hregw⟩ := ih (t + 1) v (by omega) (by omega) hpcv'
        (by rw [h10v]; congr 1) (by rw [h11v]; congr 1) (by rw [h12v]; congr 1; try omega)
        (by rw [h13v, Nat.add_sub_cancel]) h5v h6v
        (fun t' ht' => by rw [hmo _ (hrd t' ht').1 (hrd t' ht').2.1]; exact hX t' ht')
        (fun t' ht' => by rw [hmo _ (hrd t' ht').2.2.1 (hrd t' ht').2.2.2]; exact hY t' ht')
      refine ⟨w, Steps.of_eq (hst.trans hst2) (by ring) (by ring), hpcw, h10w, ?_, ?_,
        hreg.trans hregw (fun _ h => h) (fun _ h => h)⟩
      · intro t' h1 h2
        by_cases ht : t' = t
        · subst ht
          rw [hmow _ (Or.inl (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)),
            hmow _ (Or.inl (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega))]
          exact ⟨hm0, hm8⟩
        · exact hmw t' (by omega) h2
      · intro a ha
        rw [hmow a (by omega)]
        exact hmo a (hneO a ha).1 (hneO a ha).2

end

/-- Where `sbuild1` lives: its loop and return at `C`, and a stub at `I` (`sbuild`'s first two words, then
`jal zero` to the loop). -/
def SbCode1 (image : Image) (C I : Word) : Prop :=
  CodeAt image C CODE_sbuild1 ∧ CodeAt image I (sbBlk 0 2) ∧
    ∃ off : BitVec 21, (∀ t : MachineState, t.pc = I + 8#64 → fetch image t = some (.base (.JAL .x0 off))) ∧
      I + 8#64 + signExtend21 off = C + BitVec.ofNat 64 (4 * 0)

def s1LayerSteps (l : Fin 4) : Nat := 2 + 1 + 15 * sbN l + 1
def s1LayerCycles (l : Fin 4) : Nat := 2 + 1 + 21 * sbN l + 1

theorem s1_layer {image : Image} {C I : Word} (hcode : SbCode1 image C I) : SbRoutine image I s1LayerSteps s1LayerCycles := by
  intro l u hpc h10 h11 h12 h13 hD
  obtain ⟨hlh, hhs, hsU, hhU, hab, hcnt, hsb0, hsbE, hsb8, hn20, hnY, hcb8, hS, hev⟩ := sbFacts l
  obtain ⟨_, _, hTop, _, _, _, _, _, _, _, _⟩ := cbFacts l
  have hSa : cbS l * denseA l ≤ cbS l * denseB l := cbS_mono l hab
  have hSb : cbS l * (denseB l + 1) = cbS l * denseB l + cbS l := cbS_succ l _
  have hSa8 : (cbS l * denseA l) % 8 = 0 := by rw [hS, Nat.mul_assoc]; exact Nat.mul_mod_right _ _
  have hSb8 : (cbS l * denseB l) % 8 = 0 := by rw [hS, Nat.mul_assoc]; exact Nat.mul_mod_right _ _
  -- the stub
  obtain ⟨hrows, hI, offI, hjI, hoffI⟩ := hcode
  have hstI0 := symRun_reloc sbSymI sbIndepI hI u hpc (by simp [Result.obligs, sbSymI.res, Oblig.all])
  set u0 := sbSymI.res.st.toState u (sbSymI.res.pc.eval u + (I - 0x1000#64)) with hu0
  have hu0pc : u0.pc = I + 8#64 := by
    rw [hu0]; simp only [SymState.toState_pc, sbSymI.res, E.eval]
    first | exact bv_reloc_pc0 I 8#64 | (rw [← bv_reloc_pc0 I 8#64]; rfl)
  have hstJI : Steps image u0 1 1 (u0.setPC (u0.pc + signExtend21 offI)) := Steps.of_jal_x (hjI u0 hu0pc)
  have hstI := hstI0.trans hstJI
  set u1 := u0.setPC (u0.pc + signExtend21 offI) with hu1
  have hg1 : ∀ r, u1.getReg r = u0.getReg r := fun r => by rw [hu1, MachineState.getReg_setPC]
  have hregI : RegsPreserved [.x5, .x6] u u1 := fun r hr => by
    rw [hg1]; exact SymState.regsPreserved (by decide) u _ r hr
  have hmemI : ∀ a, u1.getMem a = u.getMem a := fun a => by
    rw [hu1, MachineState.getMem_setPC]; exact SymState.memEq_of_nil rfl u _ a
  have hu1pc : u1.pc = C + BitVec.ofNat 64 (4 * 0) := by
    rw [hu1]; show u0.pc + signExtend21 offI = _; rw [hu0pc, hoffI]
  have hu1_5 : u1.getReg .x5 = 0#64 := by
    rw [hg1, hu0]; simp only [SymState.toState_getReg, sbSymI.res, RegFile.get, E.eval, BinOp.eval]
  have hu1_6 : u1.getReg .x6 = 0#64 := by
    rw [hg1, hu0]; simp only [SymState.toState_getReg, sbSymI.res, RegFile.get, E.eval, BinOp.eval]
  set Q : Nat → Nat := fun t => splitBefore l (splitLo l + t) with hQdef
  have hQ0 : Q 0 = 0 := by rw [hQdef]; simp only [Nat.add_zero]; exact splitBefore_lo l
  have hn1 : 1 ≤ sbN l := by unfold sbN; omega
  obtain ⟨v, hstL, hpcv, h10v, hmv, hmov, hregv⟩ := s1_loop hrows (denseSplitBase l) (sbX l) (sbY l) (sbN l)
    (fun t => cnt (htW l) (denseA l) (splitLo l + t))
    (fun t => cnt (htW l) (denseB l) (htTargetSum l - (splitLo l + t))) Q
    (by unfold sbN; omega) hsb8 (by unfold sbX sbN; omega) (by unfold sbX; omega) (by unfold sbY; omega)
    (by unfold sbY; omega) (by unfold sbY sbN; omega) (by unfold sbN; omega)
    (fun t _ => cnt_lt_pow64 l hab _) (fun t _ => cnt_lt_pow64 l le_rfl _)
    (fun t ht => by
      rw [hQdef]; dsimp only
      rw [show splitLo l + (t + 1) = splitLo l + t + 1 by omega, ← splitPrefix_eq_splitBefore,
        splitPrefix_eq_add l (by unfold sbN at ht; omega)])
    (fun t _ => lt_of_le_of_lt (splitBefore_le_splitPrefix l _) (splitPrefix_lt_pow128 l _))
    (sbN l) 0 u1 (by omega) hn1 hu1pc
    (by rw [hregI .x10 (by decide), h10]; simp) (by rw [hregI .x11 (by decide), h11]; simp)
    (by rw [hregI .x12 (by decide), h12]; simp) (by rw [hregI .x13 (by decide), h13])
    (by rw [hu1_5, hQ0]; rfl) (by rw [hu1_6, hQ0]; rfl)
    (fun t' ht' => by
      rw [hmemI]
      have := hD (denseA l) (by omega) (splitLo l + t') (by unfold sbN at ht'; omega)
      rw [show sbX l + 8 * t' = denseCountBase l + cbS l * denseA l + 8 * (splitLo l + t') by unfold sbX; ring]
      exact this)
    (fun t' ht' => by
      rw [hmemI]
      have := hD (denseB l) (by omega) (htTargetSum l - (splitLo l + t')) (by unfold sbN at ht'; omega)
      rw [show sbY l - 8 * t' = denseCountBase l + cbS l * denseB l + 8 * (htTargetSum l - (splitLo l + t')) by
        unfold sbY; unfold sbN at ht'; omega]
      exact this)
  -- word 15: `jalr zero, 0(t6)`
  have hf : fetch image v = some (.base (.JALR .x0 .x31 0#12)) := by
    rw [CodeAt.fetch_at (s1Code hrows 15 1 (by decide)) 0 0x000f8067#32 rfl v
      (by rw [hpcv]; exact (BitVec.add_zero _).symm)]; rfl
  have hstJ := Steps.of_jalr0 hf
  have h31 : v.getReg .x31 = u.getReg .x31 := by
    rw [hregv .x31 (by decide), hregI .x31 (by decide)]
  refine ⟨_, Steps.of_eq ((hstI.trans hstL).trans hstJ) (by simp [sbSymI.res, s1LayerSteps])
      (by simp [sbSymI.res, s1LayerCycles]), ?_, ?_, ?_, ?_, ?_⟩
  · show v.getReg .x31 &&& ~~~1#64 = _; rw [h31]
  · rw [MachineState.getReg_setPC, h10v]
  · intro uu h1 h2
    obtain ⟨e0, e8⟩ := hmv (uu - splitLo l) (Nat.zero_le _) (by unfold sbN; omega)
    rw [MachineState.getMem_setPC, MachineState.getMem_setPC, e0, e8]
    have hq : Q (uu - splitLo l + 1) = splitPrefix l uu := by
      rw [hQdef]; dsimp only
      rw [show splitLo l + (uu - splitLo l + 1) = uu + 1 by omega]; rfl
    rw [hq]
    refine ⟨?_, rfl⟩
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]; omega
  · intro a ha
    rw [MachineState.getMem_setPC, hmov a (by omega), hmemI]
  · intro r hr
    have sub : ∀ r ∈ ([.x5, .x6] : List Reg), r ∈ sbClob := by decide
    rw [MachineState.getReg_setPC, hregv r hr, hregI r (fun h => hr (sub r h))]

/-! ### The sign image -/

/-- The sign image's stubs in the dead body of the old `wots_eval_digest` (word 404): the flat count builder's
first three words and a jump to the rest, then `sbuild`'s first two words and a jump to `sbuild1`. -/
def SG_CODE_pre : List (BitVec 32) := [0x00100293#32, 0x00553023#32, 0x00b503b3#32, 0x5b40106f#32, 0x00000293#32, 0x00000313#32, 0x5dc0106f#32]
theorem codeAt_SG_pre : CodeAt signImage 0x1650#64 SG_CODE_pre := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 404).take 7 = SG_CODE_pre := by decide +kernel
  exact h ▸ List.take_prefix 7 (signImage.code.drop 404)

theorem cfRoutine_SG : CbRoutine signImage 0x1650#64 cfLayerSteps cfLayerCycles := by
  refine cfRoutine codeAt_SG_cbuildF ?_ 5556#21 (fun t ht => ?_) (by decide)
  · have h := CodeAt.sub codeAt_SG_pre 0 3 (by decide)
    rw [show (0x1650#64 : Word) + BitVec.ofNat 64 (4 * 0) = 0x1650#64 by decide,
      show (SG_CODE_pre.drop 0).take 3 = cfBlkI by decide] at h
    exact h
  · rw [CodeAt.fetch_at codeAt_SG_pre 3 0x5b40106f#32 rfl t (by rw [ht]; try rfl)]; rfl

theorem s1Routine_SG : SbRoutine signImage 0x1660#64 s1LayerSteps s1LayerCycles := by
  refine s1_layer ⟨codeAt_SG_sbuild1, ?_, 5596#21, fun t ht => ?_, by decide⟩
  · have h := CodeAt.sub codeAt_SG_pre 4 2 (by decide)
    rw [show (0x1650#64 : Word) + BitVec.ofNat 64 (4 * 4) = 0x1660#64 by decide,
      show (SG_CODE_pre.drop 4).take 2 = sbBlk 0 2 by decide] at h
    exact h
  · rw [CodeAt.fetch_at codeAt_SG_pre 6 0x5dc0106f#32 rfl t (by rw [ht]; try rfl)]; rfl

theorem sg_layer0 : CbLayerRun signImage cfLayerSteps cfLayerCycles 0 12 0x1570#64 0x1590#64 :=
  drv_layer cfRoutine_SG 0 12 (by decide) (by decide)
    (fun u hu => drv_P0 (CodeAt.sub codeAt_SG_cb_drv 0 7 (by decide)) u (by rw [hu]; rfl))
    196#21
    (fun t ht => by rw [CodeAt.fetch_at codeAt_SG_cb_drv 7 0x0c400fef#32 rfl t (by rw [ht]; try rfl)]; rfl)
    (by decide) (by decide)

theorem sg_layer1 : CbLayerRunC signImage cfLayerSteps cfLayerCycles 1 11 (cbS 0) 0x1590#64 0x15ac#64 :=
  drv_layerC cfRoutine_SG 1 11 (cbS 0) (by decide) (by decide)
    (fun u hu hx => drv_PC1 (CodeAt.sub codeAt_SG_cb_drv 8 6 (by decide)) u (by rw [hu]; rfl) hx)
    168#21
    (fun t ht => by rw [CodeAt.fetch_at codeAt_SG_cb_drv 14 0x0a800fef#32 rfl t (by rw [ht]; try rfl)]; rfl)
    (by decide) (by decide)

theorem sg_layer2 : CbLayerRunC signImage cfLayerSteps cfLayerCycles 2 11 (cbS 1) 0x15ac#64 0x15c8#64 :=
  drv_layerC cfRoutine_SG 2 11 (cbS 1) (by decide) (by decide)
    (fun u hu hx => drv_PC2 (CodeAt.sub codeAt_SG_cb_drv 15 6 (by decide)) u (by rw [hu]; rfl) hx)
    140#21
    (fun t ht => by rw [CodeAt.fetch_at codeAt_SG_cb_drv 21 0x08c00fef#32 rfl t (by rw [ht]; try rfl)]; rfl)
    (by decide) (by decide)

theorem sg_layer3 : CbLayerRunC signImage cfLayerSteps cfLayerCycles 3 10 (cbS 2) 0x15c8#64 0x15e4#64 :=
  drv_layerC cfRoutine_SG 3 10 (cbS 2) (by decide) (by decide)
    (fun u hu hx => drv_PC3 (CodeAt.sub codeAt_SG_cb_drv 22 6 (by decide)) u (by rw [hu]; rfl) hx)
    112#21
    (fun t ht => by rw [CodeAt.fetch_at codeAt_SG_cb_drv 28 0x07000fef#32 rfl t (by rw [ht]; try rfl)]; rfl)
    (by decide) (by decide)

/-- The signImage's count-build driver: the four layers, then straight on into the split driver at `0x15e4`. -/
theorem sg_cb_run (u : MachineState) (hpc : u.pc = 0x1570#64)
    (hz : ∀ a : Word, 0xfc70b8 ≤ a.toNat → a.toNat < 0xff8d48 → u.getMem a = 0) :
    ∃ v, Steps signImage u (cbChainStepsF cfLayerSteps) (cbChainStepsF cfLayerCycles) v ∧ v.pc = 0x15e4#64 ∧
      CbDone 0 v (12 + 1) ∧ CbDone 1 v (11 + 1) ∧ CbDone 2 v (11 + 1) ∧ CbDone 3 v (10 + 1) ∧
      (∀ a : Word, (a.toNat < 0xfc71d8 ∨ 0xff8d80 ≤ a.toNat) → v.getMem a = u.getMem a) ∧
      RegsPreserved (.x0 :: cbRegs) u v := by
  obtain ⟨v, hs, hpcv, D0, D1, D2, D3, hf, hr⟩ := cb_chain
    sg_layer0 sg_layer1 sg_layer2 sg_layer3 u hpc hz
  exact ⟨v, hs, hpcv, D0, D1, D2, D3, hf, fun r hr' => hr r (fun h => hr' (List.mem_cons_of_mem _ h))⟩


theorem sg_sd0 : SbLayerRun signImage s1LayerSteps s1LayerCycles 0 0x15e4#64 0x1604#64 :=
  sd_layer s1Routine_SG 0
    (fun u hu => sd_P0 (CodeAt.sub codeAt_SG_sdrv 0 7 (by decide)) u (by rw [hu]; rfl))
    96#21
    (fun t ht => by rw [CodeAt.fetch_at codeAt_SG_sdrv 7 0x06000fef#32 rfl t (by rw [ht]; try rfl)]; rfl)
    (by decide) (by decide)

theorem sg_sd1 : SbLayerRunC signImage s1LayerSteps s1LayerCycles 1 0x1604#64 0x161c#64 :=
  sd_layerC s1Routine_SG 1
    (fun u hu => sd_PC1 (CodeAt.sub codeAt_SG_sdrv 8 5 (by decide)) u (by rw [hu]; rfl))
    72#21
    (fun t ht => by rw [CodeAt.fetch_at codeAt_SG_sdrv 13 0x04800fef#32 rfl t (by rw [ht]; try rfl)]; rfl)
    (by decide) (by decide)

theorem sg_sd2 : SbLayerRunC signImage s1LayerSteps s1LayerCycles 2 0x161c#64 0x1634#64 :=
  sd_layerC s1Routine_SG 2
    (fun u hu => sd_PC2 (CodeAt.sub codeAt_SG_sdrv 14 5 (by decide)) u (by rw [hu]; rfl))
    48#21
    (fun t ht => by rw [CodeAt.fetch_at codeAt_SG_sdrv 19 0x03000fef#32 rfl t (by rw [ht]; try rfl)]; rfl)
    (by decide) (by decide)

theorem sg_sd3 : SbLayerRunC signImage s1LayerSteps s1LayerCycles 3 0x1634#64 0x164c#64 :=
  sd_layerC s1Routine_SG 3
    (fun u hu => sd_PC3 (CodeAt.sub codeAt_SG_sdrv 20 5 (by decide)) u (by rw [hu]; rfl))
    24#21
    (fun t ht => by rw [CodeAt.fetch_at codeAt_SG_sdrv 25 0x01800fef#32 rfl t (by rw [ht]; try rfl)]; rfl)
    (by decide) (by decide)

set_option maxRecDepth 100000 in
theorem sg_sb_run (u : MachineState) (hpc : u.pc = 0x15e4#64)
    (D0 : CbDone 0 u (denseB 0 + 1)) (D1 : CbDone 1 u (denseB 1 + 1)) (D2 : CbDone 2 u (denseB 2 + 1))
    (D3 : CbDone 3 u (denseB 3 + 1)) :
    ∃ v, Steps signImage u (sbChainStepsF s1LayerSteps) (sbChainStepsF s1LayerCycles) v ∧ v.pc = 0x2730#64 ∧
      CbDone 0 v (denseB 0 + 1) ∧ CbDone 1 v (denseB 1 + 1) ∧ CbDone 2 v (denseB 2 + 1) ∧
      CbDone 3 v (denseB 3 + 1) ∧ SbDone 0 v ∧ SbDone 1 v ∧ SbDone 2 v ∧ SbDone 3 v ∧
      (∀ a : Word, (a.toNat < 0xff8d80 ∨ 0xfffa60 ≤ a.toNat) → v.getMem a = u.getMem a) ∧
      RegsPreserved (.x0 :: sbRegs) u v := by
  have F0 := sbFacts 0; have F1 := sbFacts 1; have F2 := sbFacts 2; have F3 := sbFacts 3
  have N : sbN 0 = 362 ∧ sbN 1 = 408 ∧ sbN 2 = 462 ∧ sbN 3 = 510 := by decide
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, B0, B1, B2, B3⟩ := sbVals
  obtain ⟨u1, hs1, hp1, x1, S0, f1, r1⟩ := sg_sd0 u hpc D0
  rw [sbBase_chain.1] at x1
  have D1' := cbDone_keep' 1 u u1 D1 (fun a ha => f1 a (Or.inl (by rw [B0]; omega)))
  obtain ⟨u2, hs2, hp2, x2, S1, f2, r2⟩ := sg_sd1 u1 hp1 x1 D1'
  rw [sbBase_chain.2.1] at x2
  have D2' := cbDone_keep' 2 u u2 D2 (fun a ha => by
    rw [f2 a (Or.inl (by rw [B1]; omega)), f1 a (Or.inl (by rw [B0]; omega))])
  obtain ⟨u3, hs3, hp3, x3, S2, f3, r3⟩ := sg_sd2 u2 hp2 x2 D2'
  rw [sbBase_chain.2.2] at x3
  have D3' := cbDone_keep' 3 u u3 D3 (fun a ha => by
    rw [f3 a (Or.inl (by rw [B2]; omega)), f2 a (Or.inl (by rw [B1]; omega)), f1 a (Or.inl (by rw [B0]; omega))])
  obtain ⟨u4, hs4, hp4, -, S3, f4, r4⟩ := sg_sd3 u3 hp3 x3 D3'
  rw [B0, N.1] at f1; rw [B1, N.2.1] at f2; rw [B2, N.2.2.1] at f3; rw [B3, N.2.2.2] at f4
  have hfr : ∀ a : Word, (a.toNat < 0xff8d80 ∨ 0xfffa60 ≤ a.toNat) → u4.getMem a = u.getMem a := by
    intro a ha
    rw [f4 a (by omega), f3 a (by omega), f2 a (by omega), f1 a (by omega)]
  have hfj : fetch signImage u4 = some (.base (.JAL .x0 4324#21)) := by
    rw [CodeAt.fetch_at codeAt_SG_sdrv 26 0x0e40106f#32 rfl u4 (by rw [hp4]; rfl)]; rfl
  have hj := Steps.of_jal_x hfj
  set w := (u4.setReg .x0 (u4.pc + 4#64)).setPC (u4.pc + signExtend21 4324#21) with hw
  have hmw : ∀ a, w.getMem a = u4.getMem a := fun a => by
    rw [hw, MachineState.getMem_setPC, MachineState.getMem_setReg]
  refine ⟨w, Steps.of_eq ((((hs1.trans hs2).trans hs3).trans hs4).trans hj)
      (by unfold sbChainStepsF; omega) (by unfold sbChainStepsF; omega),
    by rw [hw]; change u4.pc + signExtend21 _ = _; rw [hp4]; rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact cbDone_keep' 0 u w D0 (fun a ha => by rw [hmw]; exact hfr a (Or.inl ha))
  · exact cbDone_keep' 1 u w D1 (fun a ha => by rw [hmw]; exact hfr a (Or.inl ha))
  · exact cbDone_keep' 2 u w D2 (fun a ha => by rw [hmw]; exact hfr a (Or.inl ha))
  · exact cbDone_keep' 3 u w D3 (fun a ha => by rw [hmw]; exact hfr a (Or.inl ha))
  · exact sbDone_keep 0 u1 w S0 (fun a h1 h2 => by
      rw [B0] at h1; rw [B0, N.1] at h2; rw [hmw, f4 a (by omega), f3 a (by omega), f2 a (by omega)])
  · exact sbDone_keep 1 u2 w S1 (fun a h1 h2 => by
      rw [B1] at h1; rw [B1, N.2.1] at h2; rw [hmw, f4 a (by omega), f3 a (by omega)])
  · exact sbDone_keep 2 u3 w S2 (fun a h1 h2 => by
      rw [B2] at h1; rw [B2, N.2.2.1] at h2; rw [hmw, f4 a (by omega)])
  · exact sbDone_keep 3 u4 w S3 (fun a _ _ => hmw a)
  · intro a ha; rw [hmw]; exact hfr a ha
  · intro r hr'
    rw [hw, MachineState.getReg_setPC,
      MachineState.getReg_setReg_ne _ _ _ _ (fun h => hr' (by rw [← h]; exact List.mem_cons_self))]
    have hr : r ∉ sbRegs := fun h => hr' (List.mem_cons_of_mem _ h)
    rw [r4 r hr, r3 r hr, r2 r hr, r1 r hr]


end ShrincsGolfCandidate.F5d.SignBuild
