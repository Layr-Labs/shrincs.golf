import ShrincsGolfCandidate.M167_2832.OccDPBridge
import ShrincsGolfCandidate.M167_2832.VarDecomp

/-!
# `M167_2832` Complete Pure-Additive Occupancy & Second-Moment Closure (`OccComplete.lean`)

Combines:
1. Generic 4-way coordinate split `bgsSplitEquiv s` on `BgsChoice` (`Mid × Pre s × Suf s × Gap s`),
2. Exact suffix/prefix rank-tape bijections (`sufTapeEquiv`, `preTapeEquivFrom`; pure rearrangements
   of the rank fields, the only codeword equivalence left being the uniform terminal `rLWordEquiv`) feeding
   `OccDPBridge.{passSufRoot_bound, passPreRoot_bound, umean_forgeDirectFrom_0_le}`,
3. 100%-disjoint per-`r_max` break-up bound `umean_bu_cov_le ≤ buRow q / UNIT`,
4. First-moment (`umean_bgsCovered_le`) and deterministic `B6` pair-cover (`umean_bgsCovered_sq_le`) bounds,
5. `ProbComp` bridge (`sampleBgsChoice`, `bgsCoveredList`) + `VarDecomp` + `OccSummary160`,

exporting the two Zero-Concentration Pure-Additive moment theorems at `LOAD_R97 = 2^40 + 2^32 + 2^21`
for any surviving position count `m ≥ M_PR = 209,076,912,225`:
- `occ_mean_le`: `E[covDen] ≤ ENNReal.ofReal (MU_TOT_160 / 2^160)` (`≤ 2^-112.904` at the row)
- `occ_cov2_le`: `E[covDen²] ≤ ENNReal.ofReal (M2_B6_256 / 2^256)` (`≤ 2^-169.913` at the row)

The guardless local-table bounds enter only through `OccDPBridge.glLocal0` / `glLocalM`.
-/

namespace ShrincsGolfCandidate.M167_2832.OccComplete

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.BgsCode
open ShrincsGolfCandidate.M167_2832.OccOwner
open ShrincsGolfCandidate.M167_2832.OccLocalData0 (UNIT)
open ShrincsGolfCandidate.M167_2832.OccDP (Q_CUT rnd1 min_one_le_rnd1 diagVal prefVal)
open ShrincsGolfCandidate.M167_2832.OccSummary160
open ShrincsGolfCandidate.M167_2832.OccFirewall
open ShrincsGolfCandidate.M167_2832.OccDPBridge
open ShrincsGolfCandidate.M167_2832.VarDecomp
open ShrincsGolfCandidate.Fable.T1.NegAssoc (avg)
open scoped BigOperators ENNReal

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false

private theorem unit_pos_q : (0 : ℚ) < (UNIT : ℚ) := by
  change (0 : ℚ) < ((2 ^ 160 : Nat) : ℚ)
  rw [Nat.cast_pow]; exact pow_pos (by norm_num) 160

private theorem mul_div_unit_le_rnd1 {a b : Nat} (ha : a ≤ UNIT) (hb : b ≤ UNIT) :
    ((a : ℚ) / (UNIT : ℚ)) * ((b : ℚ) / (UNIT : ℚ)) ≤ (rnd1 (a * b) : ℚ) / (UNIT : ℚ) := by
  have ha1 : (a : ℚ) / (UNIT : ℚ) ≤ 1 := (div_le_one unit_pos_q).mpr (by exact_mod_cast ha)
  have hb1 : (b : ℚ) / (UNIT : ℚ) ≤ 1 := (div_le_one unit_pos_q).mpr (by exact_mod_cast hb)
  have h1 : ((a : ℚ) / (UNIT : ℚ)) * ((b : ℚ) / (UNIT : ℚ)) ≤ 1 := by
    calc _ ≤ 1 * 1 := mul_le_mul ha1 hb1 (div_nonneg (Nat.cast_nonneg _) unit_pos_q.le) zero_le_one
      _ = 1 := one_mul 1
  have h2 : ((a : ℚ) / (UNIT : ℚ)) * ((b : ℚ) / (UNIT : ℚ)) =
      ((a * b : Nat) : ℚ) / ((UNIT : ℚ) * (UNIT : ℚ)) := by
    rw [div_mul_div_comm, Nat.cast_mul]
  exact (le_min h1 h2.le).trans (min_one_le_rnd1 (a * b))

private theorem diagTbl_le_unit {q r : Nat} (hq : q ≤ Q_CUT) (hr : r = 0 ∨ (4 ≤ r ∧ r ≤ 10)) :
    diagTbl q r ≤ UNIT := by
  rw [diagTbl_eq_diagVal hq hr]
  exact OccDP.rootProjDef_le_unit _ _

private theorem prefTbl_le_unit {q k : Nat} (hq16 : 16 ≤ q) (hq : q ≤ Q_CUT)
    (hk2 : 2 ≤ k) (hk6 : k ≤ 6) : prefTbl q k ≤ UNIT := by
  rw [prefTbl_eq_prefVal hq16 hq hk2 hk6]
  exact OccDP.rootProjDef_le_unit _ _

/-! ### 1. Generic 4-Way Split of `BgsChoice` & Tape Bijections -/

abbrev MidBgs : Type := Nibble × Nibble

abbrev PreBgs (s : Fin 10) : Type :=
  Nibble × ({i : Fin 11 // i.val < s.val} → Nibble) ×
  BgsRank0 × ({i : Fin 10 // i.val < s.val} → BgsRankM)

abbrev SufBgs (s : Fin 10) : Type :=
  ({i : Fin 11 // s.val + 3 ≤ i.val} → Nibble) ×
  ({i : Fin 10 // s.val + 3 ≤ i.val} → BgsRankM) ×
  Fin 4 × Fin BGS_NL

abbrev GapBgs (s : Fin 10) : Type :=
  ({i : Fin 11 // i.val = s.val + 2} → Nibble) ×
  ({i : Fin 10 // s.val ≤ i.val ∧ i.val < s.val + 3} → BgsRankM)

instance : Nonempty BgsChoice :=
  ⟨⟨⟨0, by decide⟩, fun _ => ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, fun _ => ⟨0, by decide⟩, ⟨0, by decide⟩⟩⟩

instance (s : Fin 10) : Nonempty (PreBgs s) :=
  ⟨(⟨0, by decide⟩, fun _ => ⟨0, by decide⟩, ⟨0, by decide⟩, fun _ => ⟨0, by decide⟩)⟩

instance (s : Fin 10) : Nonempty (SufBgs s) :=
  ⟨(fun _ => ⟨0, by decide⟩, fun _ => ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩)⟩

instance (s : Fin 10) : Nonempty (GapBgs s) :=
  ⟨(fun _ => ⟨0, by decide⟩, fun _ => ⟨0, by decide⟩)⟩

def bgsSplitEquiv (s : Fin 10) :
    BgsChoice ≃ MidBgs × PreBgs s × SufBgs s × GapBgs s where
  toFun b :=
    ((b.leaves0 ⟨s.val, by omega⟩, b.leaves0 ⟨s.val + 1, by omega⟩),
     (b.uInit, fun i => b.leaves0 i.val, b.rk0, fun i => b.rkM i.val),
     (fun i => b.leaves0 i.val, fun i => b.rkM i.val, b.leaf11, b.rk11),
     (fun i => b.leaves0 i.val, fun i => b.rkM i.val))
  invFun x :=
    let ((ms0, ms1), (u, preL, r0, preR), (sufL, sufR, l11, r11), (gapL, gapR)) := x
    { uInit := u
      leaves0 := fun i =>
        if h1 : i.val < s.val then preL ⟨i, h1⟩
        else if h2 : i.val = s.val then ms0
        else if h3 : i.val = s.val + 1 then ms1
        else if h4 : i.val = s.val + 2 then gapL ⟨i, h4⟩
        else sufL ⟨i, by omega⟩
      leaf11 := l11
      rk0 := r0
      rkM := fun i =>
        if h1 : i.val < s.val then preR ⟨i, h1⟩
        else if h2 : i.val < s.val + 3 then gapR ⟨i, ⟨by omega, h2⟩⟩
        else sufR ⟨i, by omega⟩
      rk11 := r11 }
  left_inv b := by
    cases b with
    | mk u l0 l11 r0 rM r11 =>
      simp only [BgsChoice.mk.injEq, true_and, and_true]
      constructor
      · funext i
        by_cases h1 : i.val < s.val
        · simp [h1]
        · by_cases h2 : i.val = s.val
          · rw [dif_neg h1, dif_pos h2]; congr 1; exact Fin.ext h2.symm
          · by_cases h3 : i.val = s.val + 1
            · rw [dif_neg h1, dif_neg h2, dif_pos h3]; congr 1; exact Fin.ext h3.symm
            · by_cases h4 : i.val = s.val + 2
              · rw [dif_neg h1, dif_neg h2, dif_neg h3, dif_pos h4]
              · rw [dif_neg h1, dif_neg h2, dif_neg h3, dif_neg h4]
      · funext i
        by_cases h1 : i.val < s.val
        · simp [h1]
        · by_cases h2 : i.val < s.val + 3 <;> simp [h1, h2]
  right_inv x := by
    rcases x with ⟨⟨ms0, ms1⟩, ⟨u, preL, r0, preR⟩, ⟨sufL, sufR, l11, r11⟩, ⟨gapL, gapR⟩⟩
    refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext (Prod.ext rfl (Prod.ext ?_ (Prod.ext rfl ?_)))
      (Prod.ext (Prod.ext ?_ (Prod.ext ?_ rfl)) (Prod.ext ?_ ?_)))
    · simp
    · simp [show ¬ (s.val + 1 < s.val) by omega]
    · funext ⟨i, hi⟩; simp [hi]
    · funext ⟨i, hi⟩; simp [hi]
    · funext ⟨i, hi⟩
      simp [show ¬ (i.val < s.val) by omega, show ¬ (i.val = s.val) by omega,
        show ¬ (i.val = s.val + 1) by omega, show ¬ (i.val = s.val + 2) by omega]
    · funext ⟨i, hi⟩
      simp [show ¬ (i.val < s.val) by omega, show ¬ (i.val < s.val + 3) by omega]
    · funext ⟨i, hi⟩
      simp [hi]
    · funext ⟨i, hi⟩
      simp [show ¬ (i.val < s.val) by omega, hi.2]

section ClassicalComplete
attribute [local instance 10] Classical.propDecidable

/-- Exact recursive bijection between suffix coordinates `(leaves0 (11 - d)..10, rkM (10 - d)..9, leaf11, rk11)`
    and the rank tape `SufTape d` for `d ≤ 10` (middle ranks copied; terminal rank through `rLWordEquiv`). -/
noncomputable def sufTapeEquiv :
    ∀ (d : Nat) (_hd : d ≤ 10),
      (({i : Fin 11 // 11 - d ≤ i.val} → Nibble) ×
       ({i : Fin 10 // 10 - d ≤ i.val} → BgsRankM) × Fin 4 × Fin BGS_NL) ≃ SufTape d
  | 0, _ =>
    { toFun := fun ⟨_, _, l11, r11⟩ => (l11, rLWordEquiv r11)
      invFun := fun ⟨l11, w11⟩ =>
        (fun i => absurd i.property (by have := i.val.isLt; omega),
         fun i => absurd i.property (by have := i.val.isLt; omega),
         l11, rLWordEquiv.symm w11)
      left_inv := fun ⟨lf, rk, l11, r11⟩ => by
        refine Prod.ext (funext fun i => absurd i.property (by have := i.val.isLt; omega))
          (Prod.ext (funext fun i => absurd i.property (by have := i.val.isLt; omega))
            (Prod.ext rfl (Equiv.symm_apply_apply _ _)))
      right_inv := fun ⟨l11, w11⟩ => Prod.ext rfl (Equiv.apply_symm_apply _ _) }
  | d + 1, hd =>
    let ih := sufTapeEquiv d (by omega)
    { toFun := fun ⟨lf, rk, l11, r11⟩ =>
        ((lf ⟨⟨10 - d, by omega⟩, by dsimp; omega⟩,
          rk ⟨⟨9 - d, by omega⟩, by dsimp; omega⟩),
         ih (fun i => lf ⟨i.val, by have := i.property; omega⟩,
             fun i => rk ⟨i.val, by have := i.property; omega⟩, l11, r11))
      invFun := fun ⟨⟨l0, w0⟩, tail⟩ =>
        let (lf', rk', l11, r11) := ih.symm tail
        (fun i => if h : i.val.val = 10 - d then l0 else lf' ⟨i.val, by have := i.property; omega⟩,
         fun i => if h : i.val.val = 9 - d then w0 else rk' ⟨i.val, by have := i.property; omega⟩,
         l11, r11)
      left_inv := fun ⟨lf, rk, l11, r11⟩ => by
        have hih := ih.left_inv (fun i => lf ⟨i.val, by have := i.property; omega⟩,
          fun i => rk ⟨i.val, by have := i.property; omega⟩, l11, r11)
        set p := ih.symm (ih (fun i => lf ⟨i.val, by have := i.property; omega⟩,
          fun i => rk ⟨i.val, by have := i.property; omega⟩, l11, r11))
        have h1 : p.1 = fun i => lf ⟨i.val, by have := i.property; omega⟩ := congrArg Prod.fst hih
        have h2 : p.2.1 = fun i => rk ⟨i.val, by have := i.property; omega⟩ := congrArg (fun q => q.2.1) hih
        have h3 : p.2.2.1 = l11 := congrArg (fun q => q.2.2.1) hih
        have h4 : p.2.2.2 = r11 := congrArg (fun q => q.2.2.2) hih
        refine Prod.ext (funext fun ⟨i, hi⟩ => ?_) (Prod.ext (funext fun ⟨i, hi⟩ => ?_) (Prod.ext h3 h4))
        · dsimp only
          by_cases heq : i.val = 10 - d
          · rw [dif_pos heq]; congr 1; exact Subtype.ext (Fin.ext heq.symm)
          · rw [dif_neg heq, h1]
        · dsimp only
          by_cases heq : i.val = 9 - d
          · rw [dif_pos heq]; congr 1; exact Subtype.ext (Fin.ext heq.symm)
          · rw [dif_neg heq, h2]
      right_inv := fun ⟨⟨l0, w0⟩, tail⟩ => by
        refine Prod.ext (Prod.ext (by simp) (by simp)) ?_
        have heq : (fun i : {i : Fin 11 // 11 - d ≤ i.val} =>
              if h : i.val.val = 10 - d then l0 else (ih.symm tail).1 ⟨i.val, by have := i.property; omega⟩) =
            (ih.symm tail).1 := funext fun ⟨i, hi⟩ => by dsimp only; rw [dif_neg (by omega)]
        have heq2 : (fun i : {i : Fin 10 // 10 - d ≤ i.val} =>
              if h : i.val.val = 9 - d then w0 else (ih.symm tail).2.1 ⟨i.val, by have := i.property; omega⟩) =
            (ih.symm tail).2.1 := funext fun ⟨i, hi⟩ => by dsimp only; rw [dif_neg (by omega)]
        simp only [heq, heq2, Prod.mk.eta, Equiv.apply_symm_apply] }

/-- Exact bijection `SufBgs s ≃ Nibble × SufTape (11 - (s.val + 4))` for `s.val < 7`. -/
noncomputable def sufBgsEquiv (s : Fin 10) (hs7 : s.val < 7) :
    SufBgs s ≃ Nibble × SufTape (11 - (s.val + 4)) :=
  let d := 11 - (s.val + 4)
  let e1 : SufBgs s ≃ Nibble ×
      (({i : Fin 11 // 11 - d ≤ i.val} → Nibble) ×
       ({i : Fin 10 // 10 - d ≤ i.val} → BgsRankM) × Fin 4 × Fin BGS_NL) :=
    { toFun := fun ⟨lf, rk, l11, r11⟩ =>
        (lf ⟨⟨s.val + 3, by omega⟩, le_rfl⟩,
         (fun i => lf ⟨i.val, by have := i.property; omega⟩,
          fun i => rk ⟨i.val, by have := i.property; omega⟩, l11, r11))
      invFun := fun ⟨u, lf', rk', l11, r11⟩ =>
        (fun i => if h : i.val.val = s.val + 3 then u else lf' ⟨i.val, by have := i.property; omega⟩,
         fun i => rk' ⟨i.val, by have := i.property; omega⟩, l11, r11)
      left_inv := fun ⟨lf, rk, l11, r11⟩ => by
        refine Prod.ext (funext fun ⟨i, hi⟩ => ?_) (Prod.ext (funext fun ⟨i, hi⟩ => rfl) rfl)
        dsimp only
        by_cases h : i.val = s.val + 3
        · rw [dif_pos h]; congr 1; exact Subtype.ext (Fin.ext h.symm)
        · rw [dif_neg h]
      right_inv := fun ⟨u, lf', rk', l11, r11⟩ => by
        refine Prod.ext (by simp) (Prod.ext (funext fun ⟨i, hi⟩ => by dsimp only; rw [dif_neg (by omega)])
          (Prod.ext (funext fun ⟨i, hi⟩ => rfl) rfl)) }
  e1.trans (Equiv.prodCongr (Equiv.refl Nibble) (sufTapeEquiv d (by omega)))

/-- Exact recursive bijection between prefix mid-round coordinates `(leaves0 (start+1)..(start+len),
    rkM start..(start+len-1))` and `PreTape len`. -/
noncomputable def preTapeEquivFrom :
    ∀ (len start : Nat) (_hlen : start + len ≤ 10),
      (({i : Fin 11 // start + 1 ≤ i.val ∧ i.val ≤ start + len} → Nibble) ×
       ({i : Fin 10 // start ≤ i.val ∧ i.val < start + len} → BgsRankM)) ≃ PreTape len
  | 0, _, _ =>
    { toFun := fun _ => ()
      invFun := fun _ =>
        (fun i => absurd i.property (by omega), fun i => absurd i.property (by omega))
      left_inv := fun ⟨_, _⟩ => Prod.ext
        (funext fun i => absurd i.property (by omega))
        (funext fun i => absurd i.property (by omega))
      right_inv := fun _ => rfl }
  | len + 1, start, hlen =>
    let ih := preTapeEquivFrom len (start + 1) (by omega)
    { toFun := fun ⟨lf, rk⟩ =>
        ((lf ⟨⟨start + 1, by omega⟩, by dsimp; omega⟩,
          rk ⟨⟨start, by omega⟩, by dsimp; omega⟩),
         ih (fun i => lf ⟨i.val, by have := i.property; omega⟩,
             fun i => rk ⟨i.val, by have := i.property; omega⟩))
      invFun := fun ⟨⟨l0, w0⟩, tail⟩ =>
        (fun i => if h : i.val.val = start + 1 then l0 else (ih.symm tail).1 ⟨i.val, by have := i.property; omega⟩,
         fun i => if h : i.val.val = start then w0 else (ih.symm tail).2 ⟨i.val, by have := i.property; omega⟩)
      left_inv := fun ⟨lf, rk⟩ => by
        have hih := ih.left_inv (fun i => lf ⟨i.val, by have := i.property; omega⟩,
          fun i => rk ⟨i.val, by have := i.property; omega⟩)
        have h1 : (ih.symm (ih (fun i => lf ⟨i.val, by have := i.property; omega⟩,
            fun i => rk ⟨i.val, by have := i.property; omega⟩))).1 =
            fun i => lf ⟨i.val, by have := i.property; omega⟩ := congrArg Prod.fst hih
        have h2 : (ih.symm (ih (fun i => lf ⟨i.val, by have := i.property; omega⟩,
            fun i => rk ⟨i.val, by have := i.property; omega⟩))).2 =
            fun i => rk ⟨i.val, by have := i.property; omega⟩ := congrArg Prod.snd hih
        refine Prod.ext (funext fun ⟨i, hi⟩ => ?_) (funext fun ⟨i, hi⟩ => ?_)
        · dsimp only
          by_cases heq : i.val = start + 1
          · rw [dif_pos heq]; congr 1; exact Subtype.ext (Fin.ext heq.symm)
          · rw [dif_neg heq, h1]
        · dsimp only
          by_cases heq : i.val = start
          · rw [dif_pos heq]; congr 1; exact Subtype.ext (Fin.ext heq.symm)
          · rw [dif_neg heq, h2]
      right_inv := fun ⟨⟨l0, w0⟩, tail⟩ => by
        refine Prod.ext (Prod.ext (by simp) (by simp)) ?_
        have heq1 : (fun i : {i : Fin 11 // start + 1 + 1 ≤ i.val ∧ i.val ≤ start + 1 + len} =>
              if h : i.val.val = start + 1 then l0 else (ih.symm tail).1 ⟨i.val, by have := i.property; omega⟩) =
            (ih.symm tail).1 := funext fun ⟨i, hi⟩ => by dsimp only; rw [dif_neg (by omega)]
        have heq2 : (fun i : {i : Fin 10 // start + 1 ≤ i.val ∧ i.val < start + 1 + len} =>
              if h : i.val.val = start then w0 else (ih.symm tail).2 ⟨i.val, by have := i.property; omega⟩) =
            (ih.symm tail).2 := funext fun ⟨i, hi⟩ => by dsimp only; rw [dif_neg (by omega)]
        dsimp only
        rw [heq1, heq2, Prod.mk.eta, Equiv.apply_symm_apply] }

abbrev PreRest (s : Fin 10) (k : Nat) : Type :=
  ({i : Fin 11 // k < i.val ∧ i.val < s.val} → Nibble) ×
  ({i : Fin 10 // k ≤ i.val ∧ i.val < s.val} → BgsRankM)

instance (s : Fin 10) (k : Nat) : Nonempty (PreRest s k) :=
  ⟨(fun _ => ⟨0, by decide⟩, fun _ => ⟨0, by decide⟩)⟩

/-- Exact bijection `PreBgs s ≃ (Nibble × (Nibble × BgsRank0) × PreTape k) × PreRest s k`
    for `k < s.val` (a rearrangement of the rank fields). -/
noncomputable def preBgsEquiv (s : Fin 10) (k : Nat) (hk : k < s.val) :
    PreBgs s ≃ (Nibble × (Nibble × BgsRank0) × PreTape k) × PreRest s k :=
  let eL := preTapeEquivFrom k 0 (by omega)
  { toFun := fun ⟨u, lf, r0, rk⟩ =>
      ((u, (lf ⟨⟨0, by decide⟩, by dsimp; omega⟩, r0),
        eL (fun i => lf ⟨i.val, by have := i.property; omega⟩,
            fun i => rk ⟨i.val, by have := i.property; omega⟩)),
       (fun i => lf ⟨i.val, i.property.2⟩, fun i => rk ⟨i.val, i.property.2⟩))
    invFun := fun ⟨⟨u, ⟨l0, w0⟩, pt⟩, ⟨lfR, rkR⟩⟩ =>
      let (lfP, rkP) := eL.symm pt
      (u,
       fun i => if h0 : i.val.val = 0 then l0
                else if hk' : i.val.val ≤ k then lfP ⟨i.val, ⟨by omega, by omega⟩⟩
                else lfR ⟨i.val, ⟨by omega, i.property⟩⟩,
       w0,
       fun i => if hk' : i.val.val < k then rkP ⟨i.val, ⟨Nat.zero_le _, by omega⟩⟩
                else rkR ⟨i.val, ⟨by omega, i.property⟩⟩)
    left_inv := fun ⟨u, lf, r0, rk⟩ => by
      have hih := eL.left_inv (fun i => lf ⟨i.val, by have := i.property; omega⟩,
        fun i => rk ⟨i.val, by have := i.property; omega⟩)
      have h1 : (eL.symm (eL _)).1 = fun i => lf ⟨i.val, by have := i.property; omega⟩ := congrArg Prod.fst hih
      have h2 : (eL.symm (eL _)).2 = fun i => rk ⟨i.val, by have := i.property; omega⟩ := congrArg Prod.snd hih
      refine Prod.ext rfl (Prod.ext (funext fun ⟨i, hi⟩ => ?_)
        (Prod.ext rfl (funext fun ⟨i, hi⟩ => ?_)))
      · dsimp only
        by_cases h0 : i.val = 0
        · rw [dif_pos h0]; congr 1; exact Subtype.ext (Fin.ext h0.symm)
        · rw [dif_neg h0]
          by_cases hk' : i.val ≤ k
          · rw [dif_pos hk', h1]
          · rw [dif_neg hk']
      · dsimp only
        by_cases hk' : i.val < k
        · rw [dif_pos hk', h2]
        · rw [dif_neg hk']
    right_inv := fun ⟨⟨u, ⟨l0, w0⟩, pt⟩, ⟨lfR, rkR⟩⟩ => by
      refine Prod.ext (Prod.ext rfl (Prod.ext (Prod.ext (by simp) rfl) ?_))
        (Prod.ext (funext fun ⟨i, hi⟩ => by dsimp only; rw [dif_neg (by omega), dif_neg (by omega)])
          (funext fun ⟨i, hi⟩ => by dsimp only; rw [dif_neg (by omega)]))
      have heq1 : (fun i : {i : Fin 11 // 0 + 1 ≤ i.val ∧ i.val ≤ 0 + k} =>
            if h0 : i.val.val = 0 then l0
            else if hk' : i.val.val ≤ k then (eL.symm pt).1 ⟨i.val, ⟨by omega, by omega⟩⟩
            else lfR ⟨i.val, ⟨by omega, by have := i.property; omega⟩⟩) = (eL.symm pt).1 :=
        funext fun ⟨i, hi⟩ => by dsimp only; rw [dif_neg (by omega), dif_pos (by omega)]
      have heq2 : (fun i : {i : Fin 10 // 0 ≤ i.val ∧ i.val < 0 + k} =>
            if hk' : i.val.val < k then (eL.symm pt).2 ⟨i.val, ⟨Nat.zero_le _, by omega⟩⟩
            else rkR ⟨i.val, ⟨by omega, by have := i.property; omega⟩⟩) = (eL.symm pt).2 :=
        funext fun ⟨i, hi⟩ => by dsimp only; rw [dif_pos (by omega)]
      simp only [heq1, heq2, Prod.mk.eta, Equiv.apply_symm_apply] }

/-! ### 2. Marginal Bounds on `PreBgs s` and `SufBgs s` -/

/-- Suffix implication: `ForgeDirectFrom H t (s.val + 4)` implies `passSuf` on `sufBgsEquiv s`. -/
private theorem forgeDirectFrom_implies_passSuf {q : Nat} (s : Fin 10) (hs7 : s.val < 7)
    (H : Fin q → BgsChoice) (t : BgsChoice)
    (h : ForgeDirectFrom H t (s.val + 4)) :
    let eS := sufBgsEquiv s hs7
    let sp (b : BgsChoice) := eS (bgsSplitEquiv s b).2.2.1
    passSuf (11 - (s.val + 4))
      (fun i => Owner.initial (sp (H i)).1) (Owner.initial (sp t).1)
      (sp t).2 (fun i => (sp (H i)).2) := by
  intro eS sp
  have hrec : ∀ (d : Nat) (hd : d ≤ 10),
      (∀ r : Fin 11, 11 - d ≤ r.val → coveredGLDirect H t r) →
      covered11 H t →
      ∀ (p : Fin q → Owner) (ow : Owner),
        (d = 0 → p = (fun i => bgsOwner (H i) ⟨11, by decide⟩) ∧ ow = bgsOwner t ⟨11, by decide⟩) →
        (1 ≤ d → (∀ i, (p i).recent = (H i).leaves0 ⟨11 - d - 1, by omega⟩) ∧
                 ow.recent = t.leaves0 ⟨11 - d - 1, by omega⟩ ∧
                 (∀ i, bgsOwner (H i) ⟨11 - d, by unfold BGS_ROUNDS; omega⟩ = bgsOwner t ⟨11 - d, by unfold BGS_ROUNDS; omega⟩ → p i = ow)) →
        passSuf d p ow
          (sufTapeEquiv d hd
            (fun i => t.leaves0 i.val, fun i => t.rkM i.val, t.leaf11, t.rk11))
          (fun i => sufTapeEquiv d hd
            (fun j => (H i).leaves0 j.val, fun j => (H i).rkM j.val, (H i).leaf11, (H i).rk11)) := by
    intro d
    induction d with
    | zero =>
      intro _ _ h11 p ow h0 _
      obtain ⟨rfl, rfl⟩ := h0 rfl
      exact h11
    | succ d ih =>
      intro hd hgl h11 p ow _ h1
      obtain ⟨hrecH, hrecT, hsame⟩ := h1 (Nat.succ_pos d)
      have hr0_eq : 11 - (d + 1) = 10 - d := by omega
      have hidx10 : (⟨(⟨9 - d, by omega⟩ : Fin 10).val + 1, by omega⟩ : Fin 11) = ⟨10 - d, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      have hidx10R : (⟨(⟨9 - d, by omega⟩ : Fin 10).val + 1, by unfold BGS_ROUNDS; omega⟩ : Rounds) =
          ⟨10 - d, by unfold BGS_ROUNDS; omega⟩ := Fin.ext (by dsimp; omega)
      have hcov_r := coveredGLDirect_implies_covGLM H t ⟨9 - d, by omega⟩
        (by rw [hidx10]; exact hgl ⟨10 - d, by omega⟩ (by dsimp; omega))
      rw [hidx10, hidx10R] at hcov_r
      have hfirst : covGL (sh := shapeM) shapeM_m p ow
          (t.leaves0 ⟨10 - d, by omega⟩) (fun i => (H i).leaves0 ⟨10 - d, by omega⟩)
          (rkWordM (t.rkM ⟨9 - d, by omega⟩)) (fun i => rkWordM ((H i).rkM ⟨9 - d, by omega⟩)) := by
        rw [covGL_iff_full] at hcov_r ⊢
        intro dep
        rcases hcov_r dep with ⟨i, ho, hm⟩ | hcr
        · exact Or.inl ⟨i, hsame i (by simpa [hr0_eq] using ho), hm⟩
        · right; intro x hx
          obtain ⟨i, hi⟩ := hcr x hx
          refine ⟨i, ?_⟩
          rw [Owner.shift_eq] at hi ⊢
          have hri := bgsOwner_recent (H i) ⟨9 - d, by omega⟩
          have hrt := bgsOwner_recent t ⟨9 - d, by omega⟩
          have heq1 : (⟨9 - d + 1, by unfold BGS_ROUNDS; omega⟩ : Rounds) = ⟨10 - d, by unfold BGS_ROUNDS; omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [heq1] at hri hrt
          have heq2 : (⟨11 - (d + 1) - 1, by omega⟩ : Fin 11) = ⟨9 - d, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hrecH i, hrecT, heq2, ← hri, ← hrt]
          exact hi
      refine ⟨hfirst, ?_⟩
      refine ih (by omega) (fun r hr => hgl r (by omega)) h11
        (fun i => (p i).shift ((H i).leaves0 ⟨10 - d, by omega⟩))
        (ow.shift (t.leaves0 ⟨10 - d, by omega⟩)) ?_ ?_
      · intro hd0; subst hd0
        have heqH : ∀ i, (p i).shift ((H i).leaves0 ⟨10, by decide⟩) = bgsOwner (H i) ⟨11, by decide⟩ := fun i => by
          have h11s := bgsOwner_succ (H i) ⟨10, by decide⟩
          have h10r := bgsOwner_recent (H i) ⟨9, by decide⟩
          rw [h11s]; apply Owner.shift_eq.mpr; refine ⟨?_, rfl⟩
          rw [hrecH i]; exact h10r.symm
        have heqT : ow.shift (t.leaves0 ⟨10, by decide⟩) = bgsOwner t ⟨11, by decide⟩ := by
          have h11s := bgsOwner_succ t ⟨10, by decide⟩
          have h10r := bgsOwner_recent t ⟨9, by decide⟩
          rw [h11s]; apply Owner.shift_eq.mpr; refine ⟨?_, rfl⟩
          rw [hrecT]; exact h10r.symm
        exact ⟨funext heqH, heqT⟩
      · intro hd1
        have heq_sub : (⟨11 - d - 1, by omega⟩ : Fin 11) = ⟨10 - d, by omega⟩ := Fin.ext (by dsimp; omega)
        refine ⟨fun i => by rw [heq_sub]; rfl, by rw [heq_sub]; rfl, fun i ho => ?_⟩
        have hstepH := bgsOwner_succ (H i) ⟨10 - d, by omega⟩
        have hstepT := bgsOwner_succ t ⟨10 - d, by omega⟩
        have hrec1H := bgsOwner_recent (H i) ⟨9 - d, by omega⟩
        have hrec1T := bgsOwner_recent t ⟨9 - d, by omega⟩
        have heqR : (⟨10 - d + 1, by unfold BGS_ROUNDS; omega⟩ : Rounds) = ⟨11 - d, by unfold BGS_ROUNDS; omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [← heqR, hstepH, hstepT, Owner.shift_eq] at ho
        have heqR2 : (⟨9 - d + 1, by unfold BGS_ROUNDS; omega⟩ : Rounds) = ⟨10 - d, by unfold BGS_ROUNDS; omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [heqR2] at hrec1H hrec1T
        rw [Owner.shift_eq, hrecH i, hrecT]
        have heq3 : (⟨11 - (d + 1) - 1, by omega⟩ : Fin 11) = ⟨9 - d, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [heq3, ← hrec1H, ← hrec1T]
        exact ho
  have hd_pos : 1 ≤ 11 - (s.val + 4) := by omega
  have hr0_eq : 11 - (11 - (s.val + 4)) = s.val + 4 := by omega
  have hmain := hrec (11 - (s.val + 4)) (by omega)
    (fun r hr => h.1 r (by omega)) h.2
    (fun i => Owner.initial (sp (H i)).1) (Owner.initial (sp t).1)
    (fun h0 => absurd h0 (by omega))
    (fun _ => by
      have hidx : (⟨11 - (11 - (s.val + 4)) - 1, by omega⟩ : Fin 11) = ⟨s.val + 3, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      refine ⟨fun i => by rw [hidx]; rfl, by rw [hidx]; rfl, fun i ho => ?_⟩
      have hrecEq := congrArg Owner.recent ho
      have h1 := bgsOwner_recent (H i) ⟨s.val + 3, by omega⟩
      have h2 := bgsOwner_recent t ⟨s.val + 3, by omega⟩
      have hR : (⟨s.val + 3 + 1, by unfold BGS_ROUNDS; omega⟩ : Rounds) =
          ⟨11 - (11 - (s.val + 4)), by unfold BGS_ROUNDS; omega⟩ := Fin.ext (by dsimp; omega)
      rw [hR] at h1 h2
      rw [h1, h2] at hrecEq
      show Owner.initial ((H i).leaves0 ⟨s.val + 3, by omega⟩) = Owner.initial (t.leaves0 ⟨s.val + 3, by omega⟩)
      rw [hrecEq])
  exact hmain

/-- Prefix implication: `ForgePrefixDirect H t k` (`k < s.val`) implies round-0 + `passPre k` on `preBgsEquiv`. -/
private theorem forgePrefixDirect_implies_passPre {q : Nat} (s : Fin 10) (k : Nat) (hk : k < s.val)
    (H : Fin q → BgsChoice) (t : BgsChoice)
    (h : ForgePrefixDirect H t k) :
    let eP := preBgsEquiv s k hk
    let pp (b : BgsChoice) := (eP (bgsSplitEquiv s b).2.1).1
    covGL (sh := shape0) shape0_m
      (fun i => Owner.initial (pp (H i)).1) (Owner.initial (pp t).1)
      (pp t).2.1.1 (fun i => (pp (H i)).2.1.1)
      (rkWord0 (pp t).2.1.2) (fun i => rkWord0 (pp (H i)).2.1.2) ∧
    passPre k
      (fun i => (Owner.initial (pp (H i)).1).shift (pp (H i)).2.1.1)
      ((Owner.initial (pp t).1).shift (pp t).2.1.1)
      (pp t).2.2 (fun i => (pp (H i)).2.2) := by
  intro eP pp
  refine ⟨coveredGLDirect_implies_covGL0 H t (h ⟨0, by decide⟩ (Nat.zero_le _)), ?_⟩
  have hrec : ∀ (len start : Nat) (hlen : start + len ≤ k),
      passPre len
        (fun i => bgsOwner (H i) ⟨start + 1, by unfold BGS_ROUNDS; omega⟩)
        (bgsOwner t ⟨start + 1, by unfold BGS_ROUNDS; omega⟩)
        (preTapeEquivFrom len start (by omega)
          (fun i => t.leaves0 i.val, fun i => t.rkM i.val))
        (fun i => preTapeEquivFrom len start (by omega)
          (fun j => (H i).leaves0 j.val, fun j => (H i).rkM j.val)) := by
    intro len
    induction len with
    | zero => intro _ _; trivial
    | succ len ih =>
      intro start hlen
      have hstep := coveredGLDirect_implies_covGLM H t ⟨start, by omega⟩
        (h ⟨start + 1, by omega⟩ (by dsimp; omega))
      refine ⟨hstep, ?_⟩
      have hshH : (fun i => (bgsOwner (H i) ⟨start + 1, by unfold BGS_ROUNDS; omega⟩).shift
            ((H i).leaves0 ⟨start + 1, by omega⟩)) =
          (fun i => bgsOwner (H i) ⟨start + 1 + 1, by unfold BGS_ROUNDS; omega⟩) :=
        funext fun i => (bgsOwner_succ (H i) ⟨start + 1, by omega⟩).symm
      have hshT : (bgsOwner t ⟨start + 1, by unfold BGS_ROUNDS; omega⟩).shift
            (t.leaves0 ⟨start + 1, by omega⟩) =
          bgsOwner t ⟨start + 1 + 1, by unfold BGS_ROUNDS; omega⟩ :=
        (bgsOwner_succ t ⟨start + 1, by omega⟩).symm
      dsimp only [preTapeEquivFrom, Equiv.coe_fn_mk]
      rw [hshH, hshT]
      exact ih (start + 1) (by omega)
  exact hrec k 0 (by omega)

/-- Suffix marginal bound over `(SufBgs s)` for `s.val < 7`. -/
private theorem umean_suf_forge_le {q : Nat} (s : Fin 10) (hs7 : s.val < 7) :
    let eS := sufBgsEquiv s hs7
    umean (Fin q → SufBgs s) (fun Hs =>
      umean (SufBgs s) fun ts =>
        if passSuf (11 - (s.val + 4))
             (fun i => Owner.initial (eS (Hs i)).1) (Owner.initial (eS ts).1)
             (eS ts).2 (fun i => (eS (Hs i)).2)
        then (1 : ℚ) else 0) ≤
      (diagVal q (s.val + 4) : ℚ) / (UNIT : ℚ) := by
  intro eS
  let eH : (Fin q → SufBgs s) ≃ (Fin q → Nibble × SufTape (11 - (s.val + 4))) :=
    Equiv.arrowCongr (Equiv.refl (Fin q)) eS
  let G : (Nibble × SufTape (11 - (s.val + 4))) → (Fin q → Nibble × SufTape (11 - (s.val + 4))) → ℚ :=
    fun x h =>
      if passSuf (11 - (s.val + 4)) (fun i => Owner.initial (h i).1) (Owner.initial x.1)
           x.2 (fun i => (h i).2) then (1 : ℚ) else 0
  rw [umean_comm]
  change umean (SufBgs s) (fun ts => umean (Fin q → SufBgs s) fun Hs => G (eS ts) (eH Hs)) ≤ _
  rw [umean_equiv eS (fun x => umean (Fin q → SufBgs s) fun Hs => G x (eH Hs))]
  rw [umean_congr fun x => umean_equiv eH (G x)]
  simpa only [Fintype.card_fin] using passSufRoot_bound (I := Fin q) glLocalM (r0 := s.val + 4) (by omega) (by omega)

/-- Prefix marginal bound for `ForgePrefixDirect` over `PreBgs s` for `k < s.val`. -/
private theorem umean_pre_forge_le {q : Nat} (s : Fin 10) (k : Nat) (hk : k < s.val) :
    let eP := preBgsEquiv s k hk
    umean (Fin q → PreBgs s) (fun Hp =>
      umean (PreBgs s) fun tp =>
        if covGL (sh := shape0) shape0_m
             (fun i => Owner.initial (eP (Hp i)).1.1) (Owner.initial (eP tp).1.1)
             (eP tp).1.2.1.1 (fun i => (eP (Hp i)).1.2.1.1)
             (rkWord0 (eP tp).1.2.1.2) (fun i => rkWord0 (eP (Hp i)).1.2.1.2) ∧
           passPre k
             (fun i => (Owner.initial (eP (Hp i)).1.1).shift (eP (Hp i)).1.2.1.1)
             ((Owner.initial (eP tp).1.1).shift (eP tp).1.2.1.1)
             (eP tp).1.2.2 (fun i => (eP (Hp i)).1.2.2)
        then (1 : ℚ) else 0) ≤
      (prefVal q k : ℚ) / (UNIT : ℚ) := by
  intro eP
  let A := Nibble × (Nibble × BgsRank0) × PreTape k
  let eH : (Fin q → PreBgs s) ≃ (Fin q → A) × (Fin q → PreRest s k) :=
    (Equiv.arrowCongr (Equiv.refl (Fin q)) eP).trans (funProdEquiv (Fin q) A (PreRest s k))
  let G : A → (Fin q → A) → ℚ := fun x h =>
    if covGL (sh := shape0) shape0_m (fun i => Owner.initial (h i).1) (Owner.initial x.1)
         x.2.1.1 (fun i => (h i).2.1.1) (rkWord0 x.2.1.2) (fun i => rkWord0 (h i).2.1.2) ∧
       passPre k (fun i => (Owner.initial (h i).1).shift (h i).2.1.1)
         ((Owner.initial x.1).shift x.2.1.1) x.2.2 (fun i => (h i).2.2)
    then (1 : ℚ) else 0
  rw [umean_comm]
  change umean (PreBgs s) (fun tp => umean (Fin q → PreBgs s) fun Hp => G (eP tp).1 (eH Hp).1) ≤ _
  rw [umean_equiv eP (fun x => umean (Fin q → PreBgs s) fun Hp => G x.1 (eH Hp).1),
    umean_prod_fst (A := A) (B := PreRest s k) (f := fun x => umean (Fin q → PreBgs s) fun Hp => G x (eH Hp).1)]
  have hinner : ∀ x : A, umean (Fin q → PreBgs s) (fun Hp => G x (eH Hp).1) = umean (Fin q → A) (G x) := fun x => by
    rw [umean_equiv eH (fun p => G x p.1), umean_prod_fst]
  simp_rw [hinner]
  simpa only [Fintype.card_fin] using passPreRoot_bound (I := Fin q) glLocal0 glLocalM k

/-- Prefix marginal bound for `CascAt` over `PreBgs s` given fixed `m : Fin q → MidBgs` with `PairSurj`. -/
private theorem umean_pre_casc_le {q : Nat} (hq : q ≤ Q_CUT) (s : Fin 10) (hs : 1 ≤ s.val)
    (m : Fin q → MidBgs) (hps : PairSurj (fun i => (m i).1) (fun i => (m i).2)) :
    let a := fun i => (m i).1
    let b := fun i => (m i).2
    umean (Fin q → PreBgs s) (fun Hp =>
      if ∃ x : Nibble, 16 - (satSetPair a b).card ≤
          ((remSetPair a b).filter fun i => (Hp i).2.1 ⟨⟨s.val - 1, by omega⟩, by dsimp; omega⟩ = x).card
      then (1 : ℚ) else 0) ≤
      (pCascUb q : ℚ) / (UNIT : ℚ) := by
  intro a b
  let idx : {i : Fin 11 // i.val < s.val} := ⟨⟨s.val - 1, by omega⟩, by dsimp; omega⟩
  let RestL := {j : {i : Fin 11 // i.val < s.val} // j ≠ idx} → Nibble
  let eL : ({i : Fin 11 // i.val < s.val} → Nibble) ≃ Nibble × RestL :=
    { toFun := fun f => (f idx, fun j => f j.val)
      invFun := fun ⟨v, r⟩ j => if h : j = idx then v else r ⟨j, h⟩
      left_inv := fun f => by funext j; by_cases h : j = idx <;> simp [h]
      right_inv := fun ⟨v, r⟩ => Prod.ext (by simp) (by funext ⟨j, hj⟩; simp [hj]) }
  let eOne : PreBgs s ≃ Nibble × (Nibble × RestL × BgsRank0 × ({i : Fin 10 // i.val < s.val} → BgsRankM)) :=
    { toFun := fun ⟨u, lf, r0, rk⟩ => ((eL lf).1, (u, (eL lf).2, r0, rk))
      invFun := fun ⟨v, u, rL, r0, rk⟩ => (u, eL.symm (v, rL), r0, rk)
      left_inv := fun ⟨u, lf, r0, rk⟩ => by simp
      right_inv := fun ⟨v, u, rL, r0, rk⟩ => by simp }
  let eH := (Equiv.arrowCongr (Equiv.refl (Fin q)) eOne).trans (funProdEquiv (Fin q) _ _)
  let F : (Fin q → Nibble) → ℚ := fun v =>
    if ∃ x : Nibble, 16 - (satSetPair a b).card ≤ ((remSetPair a b).filter fun i => v i = x).card
    then (1 : ℚ) else 0
  have : Nonempty (Fin q → Nibble × RestL × BgsRank0 × ({i : Fin 10 // i.val < s.val} → BgsRankM)) :=
    ⟨fun _ => (⟨0, by decide⟩, fun _ => ⟨0, by decide⟩, ⟨0, by decide⟩, fun _ => ⟨0, by decide⟩)⟩
  change umean (Fin q → PreBgs s) (fun Hp => F (eH Hp).1) ≤ _
  rw [umean_equiv eH (fun p => F p.1), umean_prod_fst]
  exact umean_casc_cond_le hq a b hps

/-- Prefix marginal bound for `PS H j` (`j.val + 1 < s.val`) over `PreBgs s`. -/
private theorem umean_pre_ps_le {q : Nat} (s : Fin 10) (j : Fin 10) (hj : j.val + 1 < s.val) :
    umean (Fin q → PreBgs s) (fun Hp =>
      if PairSurj (fun i => (Hp i).2.1 ⟨⟨j.val, by omega⟩, by dsimp; omega⟩)
                  (fun i => (Hp i).2.1 ⟨⟨j.val + 1, by omega⟩, by dsimp; omega⟩)
      then (1 : ℚ) else 0) ≤
      (p16Ub q : ℚ) / (UNIT : ℚ) := by
  let i0 : {i : Fin 11 // i.val < s.val} := ⟨⟨j.val, by omega⟩, by dsimp; omega⟩
  let i1 : {i : Fin 11 // i.val < s.val} := ⟨⟨j.val + 1, by omega⟩, by dsimp; omega⟩
  have hne : i0 ≠ i1 := fun h => by
    have := congrArg (fun x : {i : Fin 11 // i.val < s.val} => x.val.val) h
    dsimp [i0, i1] at this; omega
  let RestL := {x : {i : Fin 11 // i.val < s.val} // x ≠ i0 ∧ x ≠ i1} → Nibble
  let eL : ({i : Fin 11 // i.val < s.val} → Nibble) ≃ (Nibble × Nibble) × RestL :=
    { toFun := fun f => ((f i0, f i1), fun x => f x.val)
      invFun := fun ⟨⟨a, b⟩, r⟩ x => if h0 : x = i0 then a else if h1 : x = i1 then b else r ⟨x, ⟨h0, h1⟩⟩
      left_inv := fun f => by
        funext x; dsimp only; by_cases h0 : x = i0
        · rw [dif_pos h0, h0]
        · by_cases h1 : x = i1
          · rw [dif_neg h0, dif_pos h1, h1]
          · rw [dif_neg h0, dif_neg h1]
      right_inv := fun ⟨⟨a, b⟩, r⟩ => Prod.ext (Prod.ext (by simp) (by simp [hne.symm]))
        (by funext ⟨x, h0, h1⟩; simp [h0, h1]) }
  let eOne : PreBgs s ≃ (Nibble × Nibble) × (Nibble × RestL × BgsRank0 × ({i : Fin 10 // i.val < s.val} → BgsRankM)) :=
    { toFun := fun ⟨u, lf, r0, rk⟩ => ((eL lf).1, (u, (eL lf).2, r0, rk))
      invFun := fun ⟨ab, u, rL, r0, rk⟩ => (u, eL.symm (ab, rL), r0, rk)
      left_inv := fun ⟨u, lf, r0, rk⟩ => by simp
      right_inv := fun ⟨ab, u, rL, r0, rk⟩ => by simp }
  let eH := (Equiv.arrowCongr (Equiv.refl (Fin q)) eOne).trans
    ((funProdEquiv (Fin q) _ _).trans
      (Equiv.prodCongr (funProdEquiv (Fin q) Nibble Nibble) (Equiv.refl _)))
  let F : ((Fin q → Nibble) × (Fin q → Nibble)) → ℚ := fun p => if PairSurj p.1 p.2 then (1 : ℚ) else 0
  have : Nonempty (Fin q → Nibble × RestL × BgsRank0 × ({i : Fin 10 // i.val < s.val} → BgsRankM)) :=
    ⟨fun _ => (⟨0, by decide⟩, fun _ => ⟨0, by decide⟩, ⟨0, by decide⟩, fun _ => ⟨0, by decide⟩)⟩
  change umean (Fin q → PreBgs s) (fun Hp => F (eH Hp).1) ≤ _
  rw [umean_equiv eH (fun p => F p.1), umean_prod_fst]
  exact umean_pairSurj_le_p16Ub

/-- Safe prefix `PairSurj` predicate at index `j : Fin 10` on `PreBgs s`. -/
private def psPre {q : Nat} (s : Fin 10) (Hp : Fin q → PreBgs s) (j : Fin 10) : Prop :=
  if hj : j.val + 1 < s.val then
    PairSurj (fun i => (Hp i).2.1 ⟨⟨j.val, by omega⟩, by dsimp; omega⟩)
             (fun i => (Hp i).2.1 ⟨⟨j.val + 1, by omega⟩, by dsimp; omega⟩)
  else False

/-- Combined prefix clause bound for fixed `m : Fin q → MidBgs` satisfying `PairSurj` (`3 ≤ s.val`, `k < s.val`). -/
private theorem umean_pre_union_le {q : Nat} (hq16 : 16 ≤ q) (hq : q ≤ Q_CUT)
    (s : Fin 10) (hs3 : 3 ≤ s.val) (k : Nat) (hk2 : 2 ≤ k) (hk6 : k ≤ 6) (hks : k < s.val)
    (m : Fin q → MidBgs) (hps : PairSurj (fun i => (m i).1) (fun i => (m i).2)) :
    let a := fun i => (m i).1
    let b := fun i => (m i).2
    let eP := preBgsEquiv s k hks
    umean (Fin q → PreBgs s) (fun Hp => umean (PreBgs s) fun tp =>
      if (∃ x : Nibble, 16 - (satSetPair a b).card ≤
            ((remSetPair a b).filter fun i => (Hp i).2.1 ⟨⟨s.val - 1, by omega⟩, by dsimp; omega⟩ = x).card) ∨
         (∃ j : Fin 10, psPre s Hp j) ∨
         (covGL (sh := shape0) shape0_m
            (fun i => Owner.initial (eP (Hp i)).1.1) (Owner.initial (eP tp).1.1)
            (eP tp).1.2.1.1 (fun i => (eP (Hp i)).1.2.1.1)
            (rkWord0 (eP tp).1.2.1.2) (fun i => rkWord0 (eP (Hp i)).1.2.1.2) ∧
          passPre k
            (fun i => (Owner.initial (eP (Hp i)).1.1).shift (eP (Hp i)).1.2.1.1)
            ((Owner.initial (eP tp).1.1).shift (eP tp).1.2.1.1)
            (eP tp).1.2.2 (fun i => (eP (Hp i)).1.2.2))
      then (1 : ℚ) else 0) ≤
    ((min UNIT (pCascUb q + (s.val - 1) * p16Ub q + prefTbl q k) : Nat) : ℚ) / (UNIT : ℚ) := by
  intro a b eP
  let P1 (Hp : Fin q → PreBgs s) : Prop :=
    ∃ x : Nibble, 16 - (satSetPair a b).card ≤
      ((remSetPair a b).filter fun i => (Hp i).2.1 ⟨⟨s.val - 1, by omega⟩, by dsimp; omega⟩ = x).card
  let P3 (Hp : Fin q → PreBgs s) (tp : PreBgs s) : Prop :=
    covGL (sh := shape0) shape0_m
      (fun i => Owner.initial (eP (Hp i)).1.1) (Owner.initial (eP tp).1.1)
      (eP tp).1.2.1.1 (fun i => (eP (Hp i)).1.2.1.1)
      (rkWord0 (eP tp).1.2.1.2) (fun i => rkWord0 (eP (Hp i)).1.2.1.2) ∧
    passPre k
      (fun i => (Owner.initial (eP (Hp i)).1.1).shift (eP (Hp i)).1.2.1.1)
      ((Owner.initial (eP tp).1.1).shift (eP tp).1.2.1.1)
      (eP tp).1.2.2 (fun i => (eP (Hp i)).1.2.2)
  let P (Hp : Fin q → PreBgs s) (tp : PreBgs s) : Prop :=
    P1 Hp ∨ (∃ j : Fin 10, psPre s Hp j) ∨ P3 Hp tp
  change umean (Fin q → PreBgs s) (fun Hp => umean (PreBgs s) fun tp => if P Hp tp then (1 : ℚ) else 0) ≤ _
  have hle1 : umean (Fin q → PreBgs s) (fun Hp => umean (PreBgs s) fun tp =>
      if P Hp tp then (1 : ℚ) else 0) ≤ 1 :=
    (umean_mono fun Hp => umean_le_one_of_ind _).trans_eq (umean_const _ _)
  let S_j : Finset (Fin 10) := Finset.univ.filter fun j => j.val + 1 < s.val
  have hcard_Sj : S_j.card = s.val - 1 := by
    have hbij : S_j.card = (Finset.univ : Finset (Fin (s.val - 1))).card := by
      refine Finset.card_bij (fun j hj => ⟨j.val, by have := (Finset.mem_filter.mp hj).2; omega⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun x _ y _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun j _ => ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, Fin.ext rfl⟩)
    simpa using hbij
  have hpt : ∀ (Hp : Fin q → PreBgs s) (tp : PreBgs s),
      (if P Hp tp then (1 : ℚ) else 0) ≤
      (if P1 Hp then (1 : ℚ) else 0) +
      (∑ j ∈ S_j, if psPre s Hp j then (1 : ℚ) else 0) +
      (if P3 Hp tp then (1 : ℚ) else 0) := by
    intro Hp tp
    have hnn_sum : (0 : ℚ) ≤ ∑ j ∈ S_j, if psPre s Hp j then (1 : ℚ) else 0 :=
      Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
    have hnn1 : (0 : ℚ) ≤ if P1 Hp then (1 : ℚ) else 0 := by split_ifs <;> norm_num
    have hnn3 : (0 : ℚ) ≤ if P3 Hp tp then (1 : ℚ) else 0 := by split_ifs <;> norm_num
    by_cases hall : P Hp tp
    · rw [if_pos hall]
      rcases hall with hc | ⟨j, hpsj⟩ | hf
      · rw [if_pos hc]; linarith
      · have hj : j.val + 1 < s.val := by
          unfold psPre at hpsj; by_contra hno; rw [dif_neg hno] at hpsj; exact hpsj
        have hjmem : j ∈ S_j := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
        let g : Fin 10 → ℚ := fun j' => if psPre s Hp j' then (1 : ℚ) else 0
        have h1le : (1 : ℚ) ≤ ∑ j' ∈ S_j, g j' := by
          have hgj : g j = 1 := if_pos hpsj
          exact hgj.symm.le.trans (Finset.single_le_sum (fun j' _ => by dsimp only [g]; split_ifs <;> norm_num) hjmem)
        change (1 : ℚ) ≤ _ + (∑ j' ∈ S_j, g j') + _
        linarith
      · rw [if_pos hf]; linarith
    · rw [if_neg hall]; linarith
  have hsum_bd : umean (Fin q → PreBgs s) (fun Hp => umean (PreBgs s) fun tp =>
        if P Hp tp then (1 : ℚ) else 0) ≤
      ((pCascUb q + (s.val - 1) * p16Ub q + prefTbl q k : Nat) : ℚ) / (UNIT : ℚ) := by
    refine (umean_mono fun Hp => umean_mono fun tp => hpt Hp tp).trans ?_
    simp_rw [umean_add, umean_const (PreBgs s), umean_sum]
    have hcasc := umean_pre_casc_le hq s (by omega) m hps
    have hps_sum : ∑ j ∈ S_j, umean (Fin q → PreBgs s) (fun Hp =>
        if psPre s Hp j then (1 : ℚ) else 0) ≤ ((s.val - 1 : Nat) : ℚ) * ((p16Ub q : ℚ) / (UNIT : ℚ)) := by
      calc _ ≤ ∑ _j ∈ S_j, ((p16Ub q : ℚ) / (UNIT : ℚ)) := by
              refine Finset.sum_le_sum fun j hj => ?_
              have hjlt : j.val + 1 < s.val := (Finset.mem_filter.mp hj).2
              have hcongr : umean (Fin q → PreBgs s) (fun Hp => if psPre s Hp j then (1 : ℚ) else 0) =
                  umean (Fin q → PreBgs s) (fun Hp =>
                    if PairSurj (fun i => (Hp i).2.1 ⟨⟨j.val, by omega⟩, by dsimp; omega⟩)
                                (fun i => (Hp i).2.1 ⟨⟨j.val + 1, by omega⟩, by dsimp; omega⟩)
                    then (1 : ℚ) else 0) :=
                umean_congr fun Hp => by unfold psPre; rw [dif_pos hjlt]
              rw [hcongr]
              exact umean_pre_ps_le s j hjlt
        _ = (S_j.card : ℚ) * ((p16Ub q : ℚ) / (UNIT : ℚ)) := by simp [Finset.sum_const, nsmul_eq_mul]
        _ = ((s.val - 1 : Nat) : ℚ) * ((p16Ub q : ℚ) / (UNIT : ℚ)) := by rw [hcard_Sj]
    have hpref := umean_pre_forge_le (q := q) s k hks
    rw [← prefTbl_eq_prefVal hq16 hq hk2 hk6] at hpref
    have hcomb := add_le_add (add_le_add hcasc hps_sum) hpref
    refine hcomb.trans (le_of_eq ?_)
    push_cast; ring
  by_cases hcap : UNIT ≤ pCascUb q + (s.val - 1) * p16Ub q + prefTbl q k
  · rw [Nat.min_eq_left hcap, div_self unit_pos_q.ne']; exact hle1
  · rw [Nat.min_eq_right (Nat.le_of_not_ge hcap)]; exact hsum_bd

/-! ### 3. Per-`r_max` (`s : Fin 10`) Break-Up Term Bounds & `umean_bu_cov_le` -/

/-- The `s`-th break-up branch of `bgsCovered_partition_disjoint`. -/
def BUBranch {q : Nat} (H : Fin q → BgsChoice) (t : BgsChoice) (s : Fin 10) : Prop :=
  PS H s ∧
    if hs3 : s.val < 3 then
      ForgeDirectFrom H t (s.val + 4)
    else if hs7 : s.val < 7 then
      (CascAt H s (by omega) ∨ (∃ j : Fin 10, j.val + 1 < s.val ∧ PS H j) ∨
        ForgePrefixDirect H t (s.val - 1)) ∧
      ForgeDirectFrom H t (s.val + 4)
    else
      CascAt H s (by omega) ∨ (∃ j : Fin 10, j.val + 1 < s.val ∧ PS H j) ∨
        ForgePrefixDirect H t 6

/-- Exact `Nat` numerator of term `s : Fin 10` in `buRow q`. -/
private def buTerm (q : Nat) (s : Fin 10) : Nat :=
  let p := p16Ub q
  let pc := pCascUb q
  if s.val < 3 then
    rnd1 (p * diagTbl q (s.val + 4))
  else if s.val < 7 then
    rnd1 (p * rnd1 (min UNIT (pc + (s.val - 1) * p + prefTbl q (s.val - 1)) * diagTbl q (s.val + 4)))
  else
    rnd1 (p * min UNIT (pc + (s.val - 1) * p + prefTbl q 6))

private theorem buRow_eq_min_sum {q : Nat} (hq16 : 16 ≤ q) :
    buRow q = min UNIT (∑ s : Fin 10, buTerm q s) := by
  unfold buRow
  rw [if_neg (by omega)]
  dsimp only
  congr 1
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_succ, Fin.sum_univ_one]
  simp only [buTerm, Fin.val_zero, Fin.val_succ, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte]
  ac_rfl

/-- Master per-`s` break-up bound: `Pr[BUBranch H t s] ≤ buTerm q s / UNIT`. -/
private theorem umean_buBranch_le {q : Nat} (hq16 : 16 ≤ q) (hq : q ≤ Q_CUT) (s : Fin 10) :
    umean (Fin q → BgsChoice) (fun H => umean BgsChoice fun t =>
      if BUBranch H t s then (1 : ℚ) else 0) ≤ (buTerm q s : ℚ) / (UNIT : ℚ) := by
  -- Split both `H` and `t` along `bgsSplitEquiv s : BgsChoice ≃ Mid × Pre s × Suf s × Gap s`.
  let eB := bgsSplitEquiv s
  let eH : (Fin q → BgsChoice) ≃
      (Fin q → MidBgs) × (Fin q → PreBgs s) × (Fin q → SufBgs s) × (Fin q → GapBgs s) :=
    (Equiv.arrowCongr (Equiv.refl (Fin q)) eB).trans
      ((funProdEquiv (Fin q) _ _).trans
        (Equiv.prodCongr (Equiv.refl _)
          ((funProdEquiv (Fin q) _ _).trans
            (Equiv.prodCongr (Equiv.refl _) (funProdEquiv (Fin q) _ _)))))
  have heq_t_all : ∀ tm tp ts tg, bgsSplitEquiv s (eB.symm (tm, tp, ts, tg)) = (tm, tp, ts, tg) :=
    fun tm tp ts tg => eB.apply_symm_apply _
  have heq_H_all : ∀ m hp hs hg (i : Fin q), bgsSplitEquiv s (eH.symm (m, hp, hs, hg) i) = (m i, hp i, hs i, hg i) :=
    fun m hp hs hg i => eB.apply_symm_apply (m i, hp i, hs i, hg i)
  have hmid_ps : ∀ m : Fin q → MidBgs, ∀ hp hs hg,
      PS (eH.symm (m, hp, hs, hg)) s ↔ PairSurj (fun i => (m i).1) (fun i => (m i).2) := by
    intro m hp hs hg; unfold PS
    have h1 : (fun i => (eH.symm (m, hp, hs, hg) i).leaves0 ⟨s.val, by omega⟩) = fun i => (m i).1 :=
      funext fun i => congrArg (fun z => z.1.1) (heq_H_all m hp hs hg i)
    have h2 : (fun i => (eH.symm (m, hp, hs, hg) i).leaves0 ⟨s.val + 1, by omega⟩) = fun i => (m i).2 :=
      funext fun i => congrArg (fun z => z.1.2) (heq_H_all m hp hs hg i)
    rw [h1, h2]
  have hmid_bd : umean (Fin q → MidBgs) (fun m => if PairSurj (fun i => (m i).1) (fun i => (m i).2) then (1 : ℚ) else 0) ≤
      (p16Ub q : ℚ) / (UNIT : ℚ) := by
    rw [← umean_equiv (funProdEquiv (Fin q) Nibble Nibble).symm]
    exact umean_pairSurj_le_p16Ub
  have hre_all : umean (Fin q → BgsChoice) (fun H => umean BgsChoice fun t => if BUBranch H t s then (1 : ℚ) else 0) =
      umean (Fin q → MidBgs) fun m =>
        umean (Fin q → PreBgs s) fun hp =>
          umean (Fin q → SufBgs s) fun hs =>
            umean (Fin q → GapBgs s) fun hg =>
              umean MidBgs fun tm =>
                umean (PreBgs s) fun tp =>
                  umean (SufBgs s) fun ts =>
                    umean (GapBgs s) fun tg =>
                      if BUBranch (eH.symm (m, hp, hs, hg)) (eB.symm (tm, tp, ts, tg)) s then (1 : ℚ) else 0 := by
    rw [← umean_equiv eH.symm, umean_prod]; apply umean_congr; intro m
    rw [umean_prod]; apply umean_congr; intro hp
    rw [umean_prod]; apply umean_congr; intro hs
    apply umean_congr; intro hg
    rw [← umean_equiv eB.symm, umean_prod]; apply umean_congr; intro tm
    rw [umean_prod]; apply umean_congr; intro tp
    rw [umean_prod]
  rw [hre_all]
  by_cases hs3 : s.val < 3
  · -- Case `s ∈ 0..2`: `PS H s ∧ ForgeDirectFrom H t (s + 4)`
    have hs7 : s.val < 7 := by omega
    let eS := sufBgsEquiv s hs7
    have hpt : ∀ m hp hs hg tm tp ts tg,
        (if BUBranch (eH.symm (m, hp, hs, hg)) (eB.symm (tm, tp, ts, tg)) s then (1 : ℚ) else 0) ≤
        (if PairSurj (fun i => (m i).1) (fun i => (m i).2) then (1 : ℚ) else 0) *
        (if passSuf (11 - (s.val + 4)) (fun i => Owner.initial (eS (hs i)).1) (Owner.initial (eS ts).1)
              (eS ts).2 (fun i => (eS (hs i)).2) then (1 : ℚ) else 0) := by
      intro m hp hs hg tm tp ts tg
      by_cases hb : BUBranch (eH.symm (m, hp, hs, hg)) (eB.symm (tm, tp, ts, tg)) s
      · rw [if_pos hb]
        unfold BUBranch at hb; rw [dif_pos hs3] at hb
        have hps := (hmid_ps m hp hs hg).mp hb.1
        have hsuf := forgeDirectFrom_implies_passSuf s hs7 _ _ hb.2
        dsimp only at hsuf
        rw [heq_t_all tm tp ts tg] at hsuf
        simp_rw [heq_H_all m hp hs hg] at hsuf
        rw [if_pos hps, if_pos hsuf, one_mul]
      · rw [if_neg hb]; exact mul_nonneg (by split_ifs <;> norm_num) (by split_ifs <;> norm_num)
    refine (umean_mono fun m => umean_mono fun hp => umean_mono fun hs => umean_mono fun hg =>
      umean_mono fun tm => umean_mono fun tp => umean_mono fun ts => umean_mono fun tg =>
        hpt m hp hs hg tm tp ts tg).trans ?_
    simp_rw [umean_const (GapBgs s), umean_const (PreBgs s), umean_const MidBgs,
      umean_const (Fin q → GapBgs s), umean_const (Fin q → PreBgs s), umean_mul_left, umean_mul_right]
    have hsuf_bd := umean_suf_forge_le (q := q) s hs7
    rw [← diagTbl_eq_diagVal hq (Or.inr ⟨by omega, by omega⟩)] at hsuf_bd
    have hmul := mul_le_mul hmid_bd hsuf_bd
      (umean_nonneg fun _ => umean_nonneg fun _ => by split_ifs <;> norm_num)
      (div_nonneg (Nat.cast_nonneg _) unit_pos_q.le)
    refine hmul.trans ?_
    unfold buTerm; rw [if_pos hs3]
    exact mul_div_unit_le_rnd1 (p16Ub_le_unit q) (diagTbl_le_unit hq (Or.inr ⟨by omega, by omega⟩))
  · by_cases hs7 : s.val < 7
    · -- Case `s ∈ 3..6`: `PS H s ∧ (Casc ∨ ∃ j, PS j ∨ Pre (s-1)) ∧ Suf (s+4)`
      let k := s.val - 1
      have hks : k < s.val := by omega
      let eP := preBgsEquiv s k hks
      let eS := sufBgsEquiv s hs7
      let Ppre (m : Fin q → MidBgs) (hp : Fin q → PreBgs s) (tp : PreBgs s) : Prop :=
        (∃ x : Nibble, 16 - (satSetPair (fun i => (m i).1) (fun i => (m i).2)).card ≤
          ((remSetPair (fun i => (m i).1) (fun i => (m i).2)).filter fun i =>
            (hp i).2.1 ⟨⟨s.val - 1, by omega⟩, by dsimp; omega⟩ = x).card) ∨
        (∃ j : Fin 10, psPre s hp j) ∨
        (covGL (sh := shape0) shape0_m
          (fun i => Owner.initial (eP (hp i)).1.1) (Owner.initial (eP tp).1.1)
          (eP tp).1.2.1.1 (fun i => (eP (hp i)).1.2.1.1)
          (rkWord0 (eP tp).1.2.1.2) (fun i => rkWord0 (eP (hp i)).1.2.1.2) ∧
         passPre k
          (fun i => (Owner.initial (eP (hp i)).1.1).shift (eP (hp i)).1.2.1.1)
          ((Owner.initial (eP tp).1.1).shift (eP tp).1.2.1.1)
          (eP tp).1.2.2 (fun i => (eP (hp i)).1.2.2))
      let Psuf (hs : Fin q → SufBgs s) (ts : SufBgs s) : Prop :=
        passSuf (11 - (s.val + 4)) (fun i => Owner.initial (eS (hs i)).1) (Owner.initial (eS ts).1)
          (eS ts).2 (fun i => (eS (hs i)).2)
      have hpt : ∀ m hp hs hg tm tp ts tg,
          (if BUBranch (eH.symm (m, hp, hs, hg)) (eB.symm (tm, tp, ts, tg)) s then (1 : ℚ) else 0) ≤
          (if PairSurj (fun i => (m i).1) (fun i => (m i).2) then (1 : ℚ) else 0) *
          ((if Ppre m hp tp then (1 : ℚ) else 0) * (if Psuf hs ts then (1 : ℚ) else 0)) := by
        intro m hp hs hg tm tp ts tg
        by_cases hb : BUBranch (eH.symm (m, hp, hs, hg)) (eB.symm (tm, tp, ts, tg)) s
        · rw [if_pos hb]
          unfold BUBranch at hb; rw [dif_neg hs3, dif_pos hs7] at hb
          have hps := (hmid_ps m hp hs hg).mp hb.1
          have hlf_pre : ∀ (i : Fin q) (idx : Fin 11) (hidx : idx.val < s.val),
              (eH.symm (m, hp, hs, hg) i).leaves0 idx = (hp i).2.1 ⟨idx, hidx⟩ := fun i idx hidx =>
            congrArg (fun z => z.2.1.2.1 ⟨idx, hidx⟩) (heq_H_all m hp hs hg i)
          have hlf_s : ∀ i : Fin q, (eH.symm (m, hp, hs, hg) i).leaves0 ⟨s.val, by omega⟩ = (m i).1 := fun i =>
            congrArg (fun z => z.1.1) (heq_H_all m hp hs hg i)
          have hlf_s1 : ∀ i : Fin q, (eH.symm (m, hp, hs, hg) i).leaves0 ⟨s.val + 1, by omega⟩ = (m i).2 := fun i =>
            congrArg (fun z => z.1.2) (heq_H_all m hp hs hg i)
          have hpp : Ppre m hp tp := by
            rcases hb.2.1 with hc | ⟨j, hj, hpsj⟩ | hpre
            · left
              obtain ⟨x, hx⟩ := hc
              refine ⟨x, ?_⟩
              have hsat_eq : satSet (eH.symm (m, hp, hs, hg)) s =
                  satSetPair (fun i => (m i).1) (fun i => (m i).2) := by
                ext y; simp [satSet, satSetPair, hlf_s, hlf_s1]
              rw [← hsat_eq]
              refine hx.trans_eq (congrArg Finset.card ?_)
              ext i; simp [remSetPair, hsat_eq, hlf_s, hlf_pre i ⟨s.val - 1, by omega⟩ (by dsimp; omega)]
            · right; left
              refine ⟨j, ?_⟩
              unfold psPre; rw [dif_pos hj]
              unfold PS at hpsj
              have h1 : (fun i => (eH.symm (m, hp, hs, hg) i).leaves0 ⟨j.val, by omega⟩) =
                  fun i => (hp i).2.1 ⟨⟨j.val, by omega⟩, by dsimp; omega⟩ := funext fun i => hlf_pre i _ _
              have h2 : (fun i => (eH.symm (m, hp, hs, hg) i).leaves0 ⟨j.val + 1, by omega⟩) =
                  fun i => (hp i).2.1 ⟨⟨j.val + 1, by omega⟩, by dsimp; omega⟩ := funext fun i => hlf_pre i _ _
              rwa [h1, h2] at hpsj
            · right; right
              have hpf := forgePrefixDirect_implies_passPre s k hks _ _ hpre
              dsimp only at hpf
              rw [heq_t_all tm tp ts tg] at hpf
              simp_rw [heq_H_all m hp hs hg] at hpf
              exact hpf
          have hss : Psuf hs ts := by
            have hsf := forgeDirectFrom_implies_passSuf s hs7 _ _ hb.2.2
            dsimp only at hsf
            rw [heq_t_all tm tp ts tg] at hsf
            simp_rw [heq_H_all m hp hs hg] at hsf
            exact hsf
          rw [if_pos hps, if_pos hpp, if_pos hss]; norm_num
        · rw [if_neg hb]
          exact mul_nonneg (by split_ifs <;> norm_num)
            (mul_nonneg (by split_ifs <;> norm_num) (by split_ifs <;> norm_num))
      refine (umean_mono fun m => umean_mono fun hp => umean_mono fun hs => umean_mono fun hg =>
        umean_mono fun tm => umean_mono fun tp => umean_mono fun ts => umean_mono fun tg =>
          hpt m hp hs hg tm tp ts tg).trans ?_
      simp_rw [umean_const (GapBgs s), umean_const MidBgs, umean_const (Fin q → GapBgs s)]
      have hfactor : ∀ m : Fin q → MidBgs,
          (umean (Fin q → PreBgs s) fun hp => umean (Fin q → SufBgs s) fun hs =>
            umean (PreBgs s) fun tp => umean (SufBgs s) fun ts =>
              (if PairSurj (fun i => (m i).1) (fun i => (m i).2) then (1 : ℚ) else 0) *
              ((if Ppre m hp tp then (1 : ℚ) else 0) * (if Psuf hs ts then (1 : ℚ) else 0))) =
          (if PairSurj (fun i => (m i).1) (fun i => (m i).2) then (1 : ℚ) else 0) *
          ((umean (Fin q → PreBgs s) fun hp => umean (PreBgs s) fun tp => if Ppre m hp tp then (1 : ℚ) else 0) *
           (umean (Fin q → SufBgs s) fun hs => umean (SufBgs s) fun ts => if Psuf hs ts then (1 : ℚ) else 0)) := by
        intro m
        simp_rw [umean_mul_left, umean_mul_right]
        rw [umean_comm]
        simp_rw [umean_mul_right, umean_mul_left]
      simp_rw [hfactor]
      have hper : ∀ m : Fin q → MidBgs,
          (if PairSurj (fun i => (m i).1) (fun i => (m i).2) then (1 : ℚ) else 0) *
          ((umean (Fin q → PreBgs s) fun hp => umean (PreBgs s) fun tp => if Ppre m hp tp then (1 : ℚ) else 0) *
           (umean (Fin q → SufBgs s) fun hs => umean (SufBgs s) fun ts => if Psuf hs ts then (1 : ℚ) else 0)) ≤
          (if PairSurj (fun i => (m i).1) (fun i => (m i).2) then (1 : ℚ) else 0) *
          ((rnd1 (min UNIT (pCascUb q + (s.val - 1) * p16Ub q + prefTbl q k) * diagTbl q (s.val + 4)) : ℚ) / (UNIT : ℚ)) := by
        intro m
        by_cases hps : PairSurj (fun i => (m i).1) (fun i => (m i).2)
        · rw [if_pos hps, one_mul, one_mul]
          have hpre_bd := umean_pre_union_le hq16 hq s (by omega) k (by omega) (by omega) hks m hps
          have hsuf_bd := umean_suf_forge_le (q := q) s hs7
          rw [← diagTbl_eq_diagVal hq (Or.inr ⟨by omega, by omega⟩)] at hsuf_bd
          exact (mul_le_mul hpre_bd hsuf_bd
            (umean_nonneg fun _ => umean_nonneg fun _ => by split_ifs <;> norm_num)
            (div_nonneg (Nat.cast_nonneg _) unit_pos_q.le)).trans
            (mul_div_unit_le_rnd1 (min_le_left _ _) (diagTbl_le_unit hq (Or.inr ⟨by omega, by omega⟩)))
        · rw [if_neg hps, zero_mul, zero_mul]
      refine (umean_mono hper).trans ?_
      rw [umean_mul_right]
      refine (mul_le_mul_of_nonneg_right hmid_bd (div_nonneg (Nat.cast_nonneg _) unit_pos_q.le)).trans ?_
      unfold buTerm; rw [if_neg hs3, if_pos hs7]
      exact mul_div_unit_le_rnd1 (p16Ub_le_unit q) (OccDP.rnd1_le_unit _)
    · -- Case `s ∈ 7..9`: `PS H s ∧ (Casc ∨ ∃ j, PS j ∨ Pre 6)`
      have hks : 6 < s.val := by omega
      let eP := preBgsEquiv s 6 hks
      let Ppre (m : Fin q → MidBgs) (hp : Fin q → PreBgs s) (tp : PreBgs s) : Prop :=
        (∃ x : Nibble, 16 - (satSetPair (fun i => (m i).1) (fun i => (m i).2)).card ≤
          ((remSetPair (fun i => (m i).1) (fun i => (m i).2)).filter fun i =>
            (hp i).2.1 ⟨⟨s.val - 1, by omega⟩, by dsimp; omega⟩ = x).card) ∨
        (∃ j : Fin 10, psPre s hp j) ∨
        (covGL (sh := shape0) shape0_m
          (fun i => Owner.initial (eP (hp i)).1.1) (Owner.initial (eP tp).1.1)
          (eP tp).1.2.1.1 (fun i => (eP (hp i)).1.2.1.1)
          (rkWord0 (eP tp).1.2.1.2) (fun i => rkWord0 (eP (hp i)).1.2.1.2) ∧
         passPre 6
          (fun i => (Owner.initial (eP (hp i)).1.1).shift (eP (hp i)).1.2.1.1)
          ((Owner.initial (eP tp).1.1).shift (eP tp).1.2.1.1)
          (eP tp).1.2.2 (fun i => (eP (hp i)).1.2.2))
      have hpt : ∀ m hp hs hg tm tp ts tg,
          (if BUBranch (eH.symm (m, hp, hs, hg)) (eB.symm (tm, tp, ts, tg)) s then (1 : ℚ) else 0) ≤
          (if PairSurj (fun i => (m i).1) (fun i => (m i).2) then (1 : ℚ) else 0) *
          (if Ppre m hp tp then (1 : ℚ) else 0) := by
        intro m hp hs hg tm tp ts tg
        by_cases hb : BUBranch (eH.symm (m, hp, hs, hg)) (eB.symm (tm, tp, ts, tg)) s
        · rw [if_pos hb]
          unfold BUBranch at hb; rw [dif_neg hs3, dif_neg hs7] at hb
          have hps := (hmid_ps m hp hs hg).mp hb.1
          have hlf_pre : ∀ (i : Fin q) (idx : Fin 11) (hidx : idx.val < s.val),
              (eH.symm (m, hp, hs, hg) i).leaves0 idx = (hp i).2.1 ⟨idx, hidx⟩ := fun i idx hidx =>
            congrArg (fun z => z.2.1.2.1 ⟨idx, hidx⟩) (heq_H_all m hp hs hg i)
          have hlf_s : ∀ i : Fin q, (eH.symm (m, hp, hs, hg) i).leaves0 ⟨s.val, by omega⟩ = (m i).1 := fun i =>
            congrArg (fun z => z.1.1) (heq_H_all m hp hs hg i)
          have hlf_s1 : ∀ i : Fin q, (eH.symm (m, hp, hs, hg) i).leaves0 ⟨s.val + 1, by omega⟩ = (m i).2 := fun i =>
            congrArg (fun z => z.1.2) (heq_H_all m hp hs hg i)
          have hpp : Ppre m hp tp := by
            rcases hb.2 with hc | ⟨j, hj, hpsj⟩ | hpre
            · left
              obtain ⟨x, hx⟩ := hc
              refine ⟨x, ?_⟩
              have hsat_eq : satSet (eH.symm (m, hp, hs, hg)) s =
                  satSetPair (fun i => (m i).1) (fun i => (m i).2) := by
                ext y; simp [satSet, satSetPair, hlf_s, hlf_s1]
              rw [← hsat_eq]
              refine hx.trans_eq (congrArg Finset.card ?_)
              ext i; simp [remSetPair, hsat_eq, hlf_s, hlf_pre i ⟨s.val - 1, by omega⟩ (by dsimp; omega)]
            · right; left
              refine ⟨j, ?_⟩
              unfold psPre; rw [dif_pos hj]
              unfold PS at hpsj
              have h1 : (fun i => (eH.symm (m, hp, hs, hg) i).leaves0 ⟨j.val, by omega⟩) =
                  fun i => (hp i).2.1 ⟨⟨j.val, by omega⟩, by dsimp; omega⟩ := funext fun i => hlf_pre i _ _
              have h2 : (fun i => (eH.symm (m, hp, hs, hg) i).leaves0 ⟨j.val + 1, by omega⟩) =
                  fun i => (hp i).2.1 ⟨⟨j.val + 1, by omega⟩, by dsimp; omega⟩ := funext fun i => hlf_pre i _ _
              rwa [h1, h2] at hpsj
            · right; right
              have hpf := forgePrefixDirect_implies_passPre s 6 hks _ _ hpre
              dsimp only at hpf
              rw [heq_t_all tm tp ts tg] at hpf
              simp_rw [heq_H_all m hp hs hg] at hpf
              exact hpf
          rw [if_pos hps, if_pos hpp, one_mul]
        · rw [if_neg hb]; exact mul_nonneg (by split_ifs <;> norm_num) (by split_ifs <;> norm_num)
      refine (umean_mono fun m => umean_mono fun hp => umean_mono fun hs => umean_mono fun hg =>
        umean_mono fun tm => umean_mono fun tp => umean_mono fun ts => umean_mono fun tg =>
          hpt m hp hs hg tm tp ts tg).trans ?_
      simp_rw [umean_const (GapBgs s), umean_const (SufBgs s), umean_const MidBgs,
        umean_const (Fin q → GapBgs s), umean_const (Fin q → SufBgs s), umean_mul_left]
      have hper : ∀ m : Fin q → MidBgs,
          (if PairSurj (fun i => (m i).1) (fun i => (m i).2) then (1 : ℚ) else 0) *
          (umean (Fin q → PreBgs s) fun hp => umean (PreBgs s) fun tp => if Ppre m hp tp then (1 : ℚ) else 0) ≤
          (if PairSurj (fun i => (m i).1) (fun i => (m i).2) then (1 : ℚ) else 0) *
          (((min UNIT (pCascUb q + (s.val - 1) * p16Ub q + prefTbl q 6) : Nat) : ℚ) / (UNIT : ℚ)) := by
        intro m
        by_cases hps : PairSurj (fun i => (m i).1) (fun i => (m i).2)
        · rw [if_pos hps, one_mul, one_mul]
          exact umean_pre_union_le hq16 hq s (by omega) 6 (by decide) le_rfl hks m hps
        · rw [if_neg hps, zero_mul, zero_mul]
      refine (umean_mono hper).trans ?_
      rw [umean_mul_right]
      refine (mul_le_mul_of_nonneg_right hmid_bd (div_nonneg (Nat.cast_nonneg _) unit_pos_q.le)).trans ?_
      unfold buTerm; rw [if_neg hs3, if_neg hs7]
      exact mul_div_unit_le_rnd1 (p16Ub_le_unit q) (min_le_left _ _)

/-- Break-up coverage probability `Pr[BU H ∧ bgsCovered H t] ≤ buRow q / UNIT` for all `q ≤ Q_CUT`. -/
theorem umean_bu_cov_le {q : Nat} (hq : q ≤ Q_CUT) :
    umean (Fin q → BgsChoice) (fun H =>
      umean BgsChoice fun t => if BU H ∧ bgsCovered H t then (1 : ℚ) else 0) ≤
      (buRow q : ℚ) / (UNIT : ℚ) := by
  by_cases hq16 : q < 16
  · have hnoBU : ∀ (H : Fin q → BgsChoice), ¬ BU H := by
      rintro H ⟨s, x, hx⟩
      have hmem : x ∈ satSet H s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
      have hk1 : 1 ≤ (satSet H s).card := Finset.card_pos.mpr ⟨x, hmem⟩
      have h16 := satSet_card_mul16_le H s
      have hle : (Finset.univ.filter fun i : Fin q => (H i).leaves0 ⟨s.val, by omega⟩ ∈ satSet H s).card ≤ q := by
        simpa using Finset.card_le_univ (Finset.univ.filter fun i : Fin q => (H i).leaves0 ⟨s.val, by omega⟩ ∈ satSet H s)
      omega
    have hz : umean (Fin q → BgsChoice) (fun H =>
        umean BgsChoice fun t => if BU H ∧ bgsCovered H t then (1 : ℚ) else 0) = 0 := by
      rw [umean_congr (g := fun _ => (0 : ℚ)) fun H => by
        rw [umean_congr (g := fun _ => (0 : ℚ)) fun t => if_neg (fun h => hnoBU H h.1), umean_const],
        umean_const]
    rw [hz]; exact div_nonneg (Nat.cast_nonneg _) unit_pos_q.le
  · have hge16 : 16 ≤ q := by omega
    have hle1 : umean (Fin q → BgsChoice) (fun H =>
        umean BgsChoice fun t => if BU H ∧ bgsCovered H t then (1 : ℚ) else 0) ≤ 1 :=
      (umean_mono fun H => umean_le_one_of_ind _).trans_eq (umean_const _ _)
    have hpt : ∀ (H : Fin q → BgsChoice) (t : BgsChoice),
        (if BU H ∧ bgsCovered H t then (1 : ℚ) else 0) ≤
        ∑ s : Fin 10, if BUBranch H t s then (1 : ℚ) else 0 := by
      intro H t
      by_cases h : BU H ∧ bgsCovered H t
      · rw [if_pos h]
        rcases bgsCovered_partition_disjoint H t h.2 with ⟨hn, _⟩ | ⟨s, hs⟩
        · exact absurd h.1 hn
        · let g : Fin 10 → ℚ := fun s' => if BUBranch H t s' then (1 : ℚ) else 0
          have hbu_s : BUBranch H t s := ⟨hs.1, hs.2⟩
          have hgs : (1 : ℚ) = g s := by dsimp only [g]; rw [if_pos hbu_s]
          exact hgs.le.trans (Finset.single_le_sum (fun s' _ => by dsimp only [g]; split_ifs <;> norm_num) (Finset.mem_univ s))
      · rw [if_neg h]; exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
    have hsum_le : umean (Fin q → BgsChoice) (fun H =>
          umean BgsChoice fun t => if BU H ∧ bgsCovered H t then (1 : ℚ) else 0) ≤
        ((∑ s : Fin 10, buTerm q s : Nat) : ℚ) / (UNIT : ℚ) := by
      refine (umean_mono fun H => umean_mono fun t => hpt H t).trans ?_
      simp_rw [umean_sum]
      rw [Nat.cast_sum, Finset.sum_div]
      exact Finset.sum_le_sum fun s _ => umean_buBranch_le hge16 hq s
    rw [buRow_eq_min_sum hge16]
    by_cases hcap : UNIT ≤ ∑ s : Fin 10, buTerm q s
    · rw [Nat.min_eq_left hcap, div_self unit_pos_q.ne']; exact hle1
    · rw [Nat.min_eq_right (Nat.le_of_not_ge hcap)]; exact hsum_le

/-! ### 4. First-Moment and Deterministic `B6` Pair-Cover Bounds -/

/-- Exact first-moment coverage bound for `q ≤ Q_CUT`. -/
theorem umean_bgsCovered_le {q : Nat} (hq : q ≤ Q_CUT) :
    umean (Fin q → BgsChoice) (fun H =>
      umean BgsChoice fun t => if bgsCovered H t then (1 : ℚ) else 0) ≤
      ((diagTbl q 0 : ℚ) + (buRow q : ℚ)) / (UNIT : ℚ) := by
  have hpt : ∀ (H : Fin q → BgsChoice) (t : BgsChoice),
      (if bgsCovered H t then (1 : ℚ) else 0) ≤
      (if ForgeDirectFrom H t 0 then (1 : ℚ) else 0) + (if BU H ∧ bgsCovered H t then (1 : ℚ) else 0) := by
    intro H t
    by_cases hc : bgsCovered H t
    · rw [if_pos hc]
      by_cases hbu : BU H
      · have hboth : BU H ∧ bgsCovered H t := ⟨hbu, hc⟩
        rw [if_pos hboth]
        linarith [show (0 : ℚ) ≤ if ForgeDirectFrom H t 0 then 1 else 0 by split_ifs <;> norm_num]
      · rcases bgsCovered_partition_disjoint H t hc with ⟨_, hf⟩ | ⟨s, hs, _⟩
        · rw [if_pos hf]; linarith [show (0 : ℚ) ≤ if BU H ∧ bgsCovered H t then 1 else 0 by split_ifs <;> norm_num]
        · exact absurd ⟨s, hs⟩ hbu
    · rw [if_neg hc]; linarith [show (0 : ℚ) ≤ if ForgeDirectFrom H t 0 then 1 else 0 by split_ifs <;> norm_num,
        show (0 : ℚ) ≤ if BU H ∧ bgsCovered H t then 1 else 0 by split_ifs <;> norm_num]
  refine (umean_mono fun H => umean_mono fun t => hpt H t).trans ?_
  simp_rw [umean_add]
  rw [add_div]
  have h0 := umean_forgeDirectFrom_0_le glLocal0 glLocalM q
  rw [← diagTbl_eq_diagVal hq (Or.inl rfl)] at h0
  exact add_le_add h0 (umean_bu_cov_le hq)

/-- Deterministic `B6` pair-cover bound for `q ≤ Q_CUT`:
    `E_H[p(H)²] ≤ B6(q) · (diagTbl q 0 / UNIT) + buRow q / UNIT`. -/
theorem umean_bgsCovered_sq_le {q : Nat} (hq : q ≤ Q_CUT) :
    umean (Fin q → BgsChoice) (fun H =>
      (umean BgsChoice fun t => if bgsCovered H t then (1 : ℚ) else 0) ^ 2) ≤
      (((min 256 (q + 16 * (q / 15)) : Nat) : ℚ) ^ 5 * ((min 256 q : Nat) : ℚ) / (256 : ℚ) ^ 6) *
        ((diagTbl q 0 : ℚ) / (UNIT : ℚ)) + (buRow q : ℚ) / (UNIT : ℚ) := by
  let B6 : ℚ := ((min 256 (q + 16 * (q / 15)) : Nat) : ℚ) ^ 5 * ((min 256 q : Nat) : ℚ) / (256 : ℚ) ^ 6
  have hB6_nn : 0 ≤ B6 := by dsimp only [B6]; positivity
  have hper : ∀ H : Fin q → BgsChoice,
      (umean BgsChoice fun t => if bgsCovered H t then (1 : ℚ) else 0) ^ 2 ≤
      B6 * (umean BgsChoice fun t => if ForgeDirectFrom H t 0 then (1 : ℚ) else 0) +
      (umean BgsChoice fun t => if BU H ∧ bgsCovered H t then (1 : ℚ) else 0) := by
    intro H
    let pH := umean BgsChoice fun t => if bgsCovered H t then (1 : ℚ) else 0
    have hp0 : 0 ≤ pH := umean_nonneg fun _ => by split_ifs <;> norm_num
    have hp1 : pH ≤ 1 := umean_le_one_of_ind _
    by_cases hbu : BU H
    · have heq : umean BgsChoice (fun t => if BU H ∧ bgsCovered H t then (1 : ℚ) else 0) = pH :=
        umean_congr fun t => by simp [hbu]
      have hsq : pH ^ 2 ≤ pH := by nlinarith
      have hnn : 0 ≤ B6 * umean BgsChoice (fun t => if ForgeDirectFrom H t 0 then (1 : ℚ) else 0) :=
        mul_nonneg hB6_nn (umean_nonneg fun _ => by split_ifs <;> norm_num)
      rw [heq]; linarith
    · have hle_dir : pH ≤ umean BgsChoice fun t => if ForgeDirectFrom H t 0 then (1 : ℚ) else 0 := by
        refine umean_mono fun t => ?_
        by_cases hc : bgsCovered H t
        · rw [if_pos hc]
          rcases bgsCovered_partition_disjoint H t hc with ⟨_, hf⟩ | ⟨s, hs, _⟩
          · rw [if_pos hf]
          · exact absurd ⟨s, hs⟩ hbu
        · rw [if_neg hc]; split_ifs <;> norm_num
      have hle_B6 : pH ≤ B6 := hle_dir.trans (umean_forgeDirect0_le_B6 H)
      have hsq : pH ^ 2 ≤ B6 * (umean BgsChoice fun t => if ForgeDirectFrom H t 0 then (1 : ℚ) else 0) := by
        rw [sq]; exact mul_le_mul hle_B6 hle_dir hp0 hB6_nn
      have hnn : 0 ≤ umean BgsChoice (fun t => if BU H ∧ bgsCovered H t then (1 : ℚ) else 0) :=
        umean_nonneg fun _ => by split_ifs <;> norm_num
      linarith
  refine (umean_mono hper).trans ?_
  rw [umean_add, umean_mul_left]
  have h0 := umean_forgeDirectFrom_0_le glLocal0 glLocalM q
  rw [← diagTbl_eq_diagVal hq (Or.inl rfl)] at h0
  exact add_le_add (mul_le_mul_of_nonneg_left h0 hB6_nn) (umean_bu_cov_le hq)

/-! ### 5. List Coverage Predicate `bgsCoveredList`, `sampleBgsChoice`, & Final Moment Theorems -/

/-- List-indexed backward owner knowledge on a history `hist : List BgsChoice`. -/
def KnownRevList (hist : List BgsChoice) : Nat → Owner → Prop
  | 0, ow => ∃ h ∈ hist, bgsOwner h ⟨11, by decide⟩ = ow
  | k + 1, ow =>
    if hlt : k + 1 ≤ 11 then
      (∃ h ∈ hist, bgsOwner h ⟨11 - (k + 1), by unfold BGS_ROUNDS; omega⟩ = ow) ∨
      (∀ y : Nibble, KnownRevList hist k (ow.shift y))
    else False

def KnownList (hist : List BgsChoice) (r : Rounds) (ow : Owner) : Prop :=
  KnownRevList hist (11 - r.val) ow

/-- Physical BGS coverage of `t : BgsChoice` by a same-position history `hist : List BgsChoice`. -/
def bgsCoveredList (hist : List BgsChoice) (t : BgsChoice) : Prop :=
  (∀ (r : Fin 11) (d : Fin 4),
    (∃ h ∈ hist,
      bgsOwner h ⟨r.val, by unfold BGS_ROUNDS; omega⟩ = bgsOwner t ⟨r.val, by unfold BGS_ROUNDS; omega⟩ ∧
      priorMeetsGL (t.leaves0 r) (bgsWordGL t r) (h.leaves0 r) (bgsWordGL h r) d) ∨
    (∀ x : Nibble, inSibBlock d (t.leaves0 r) x →
      KnownList hist ⟨r.val + 1, by unfold BGS_ROUNDS; omega⟩
        ((bgsOwner t ⟨r.val, by unfold BGS_ROUNDS; omega⟩).shift x))) ∧
  (∀ j : Fin 3, ∃ h ∈ hist,
    bgsOwner h ⟨11, by decide⟩ = bgsOwner t ⟨11, by decide⟩ ∧
    priorMeetsLGT t.leaf11 (bgsWordL t) h.leaf11 (bgsWordL h) j)

theorem knownRevList_mono {l1 l2 : List BgsChoice} (hsub : ∀ y ∈ l1, y ∈ l2) :
    ∀ k ow, KnownRevList l1 k ow → KnownRevList l2 k ow
  | 0, _, ⟨h, hh, ho⟩ => ⟨h, hsub h hh, ho⟩
  | k + 1, ow, hk => by
    unfold KnownRevList at hk ⊢
    split_ifs at hk ⊢
    · rcases hk with ⟨h, hh, ho⟩ | hall
      · exact Or.inl ⟨h, hsub h hh, ho⟩
      · exact Or.inr fun y => knownRevList_mono hsub k _ (hall y)

theorem bgsCoveredList_mono (l1 l2 : List BgsChoice) (t : BgsChoice)
    (hsub : ∀ y ∈ l1, y ∈ l2) (hc : bgsCoveredList l1 t) : bgsCoveredList l2 t := by
  refine ⟨fun r d => ?_, fun j => ?_⟩
  · rcases hc.1 r d with ⟨h, hh, ho, hm⟩ | hall
    · exact Or.inl ⟨h, hsub h hh, ho, hm⟩
    · exact Or.inr fun x hx => knownRevList_mono hsub _ _ (hall x hx)
  · obtain ⟨h, hh, ho, hm⟩ := hc.2 j
    exact ⟨h, hsub h hh, ho, hm⟩

theorem bgsCoveredList_nil (t : BgsChoice) : ¬ bgsCoveredList [] t := by
  rintro ⟨_, h11⟩
  obtain ⟨_, hmem, _⟩ := h11 ⟨0, by decide⟩
  exact List.not_mem_nil hmem

theorem knownRevList_ofFn_iff {q : Nat} (H : Fin q → BgsChoice) :
    ∀ k ow, KnownRevList (List.ofFn H) k ow ↔ KnownRev H k ow
  | 0, ow => by
    simp only [KnownRevList, KnownRev, List.mem_ofFn]
    exact ⟨fun ⟨_, ⟨i, rfl⟩, ho⟩ => ⟨i, ho⟩, fun ⟨i, ho⟩ => ⟨H i, ⟨i, rfl⟩, ho⟩⟩
  | k + 1, ow => by
    unfold KnownRevList KnownRev
    split_ifs
    · apply or_congr
      · simp only [List.mem_ofFn]
        exact ⟨fun ⟨_, ⟨i, rfl⟩, ho⟩ => ⟨i, ho⟩, fun ⟨i, ho⟩ => ⟨H i, ⟨i, rfl⟩, ho⟩⟩
      · exact forall_congr' fun y => knownRevList_ofFn_iff H k (ow.shift y)
    · exact Iff.rfl

theorem bgsCoveredList_ofFn_iff {q : Nat} (H : Fin q → BgsChoice) (t : BgsChoice) :
    bgsCoveredList (List.ofFn H) t ↔ bgsCovered H t := by
  unfold bgsCoveredList bgsCovered coveredGL covered11
  refine and_congr ?_ ?_
  · refine forall_congr' fun r => forall_congr' fun d => or_congr ?_ ?_
    · simp only [List.mem_ofFn]
      exact ⟨fun ⟨_, ⟨i, rfl⟩, h1, h2⟩ => ⟨i, h1, h2⟩, fun ⟨i, h1, h2⟩ => ⟨H i, ⟨i, rfl⟩, h1, h2⟩⟩
    · exact forall_congr' fun x => imp_congr_right fun _ => knownRevList_ofFn_iff H _ _
  · refine forall_congr' fun j => ?_
    simp only [List.mem_ofFn]
    exact ⟨fun ⟨_, ⟨i, rfl⟩, h1, h2⟩ => ⟨i, h1, h2⟩, fun ⟨i, h1, h2⟩ => ⟨H i, ⟨i, rfl⟩, h1, h2⟩⟩

/-! ### Uniform `ProbComp BgsChoice` Sampler & `umean` ↔ `ProbComp` Bridge -/

instance : NeZero (Fintype.card BgsChoice) := ⟨Fintype.card_ne_zero⟩

/-- Exact uniform `ProbComp` distribution on `BgsChoice`. -/
noncomputable def sampleBgsChoice : ProbComp BgsChoice :=
  (Fintype.equivFin BgsChoice).symm <$> ($ᵗ Fin (Fintype.card BgsChoice) : ProbComp (Fin (Fintype.card BgsChoice)))

theorem probOutput_sampleBgsChoice (b : BgsChoice) :
    Pr[= b | sampleBgsChoice] = (Fintype.card BgsChoice : ℝ≥0∞)⁻¹ := by
  unfold sampleBgsChoice
  rw [probOutput_map_eq_tsum]
  refine (tsum_congr fun i => ?_).trans
    (tsum_ite_eq (Fintype.equivFin BgsChoice b) (fun _ => (Fintype.card BgsChoice : ℝ≥0∞)⁻¹))
  by_cases hi : i = Fintype.equivFin BgsChoice b
  · subst hi
    rw [Equiv.symm_apply_apply, probOutput_pure_self, mul_one, if_pos rfl, probOutput_uniformSample, Fintype.card_fin]
  · have hne : (Fintype.equivFin BgsChoice).symm i ≠ b := fun h =>
      hi ((Fintype.equivFin BgsChoice).symm_apply_eq.mp h)
    rw [probOutput_pure, if_neg hne.symm, mul_zero, if_neg hi]

private theorem ev_sampleBgsChoice_ofRat {f : BgsChoice → ℚ} (hf : ∀ b, 0 ≤ f b) :
    expectedValue sampleBgsChoice (fun b => ENNReal.ofReal (f b : ℝ)) =
      ENNReal.ofReal ((umean BgsChoice f : ℚ) : ℝ) := by
  rw [expectedValue_def]
  simp_rw [probOutput_sampleBgsChoice, tsum_fintype]
  rw [← Finset.mul_sum, ← ENNReal.ofReal_sum_of_nonneg (fun b _ => by exact_mod_cast hf b)]
  have hcard : (0 : ℝ) < (Fintype.card BgsChoice : ℝ) := by
    have : 0 < Fintype.card BgsChoice := Fintype.card_pos_iff.mpr ⟨(Fintype.equivFin BgsChoice).symm ⟨0, Nat.pos_of_ne_zero (NeZero.ne _)⟩⟩
    exact_mod_cast this
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_inv_of_pos hcard,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hcard.le)]
  congr 1
  unfold umean
  rw [Rat.cast_div, Rat.cast_sum, Rat.cast_natCast, inv_mul_eq_div]

private theorem ev_sampleList_bgs_ofRat :
    ∀ (q : Nat) {g : List BgsChoice → ℚ}, (∀ l, 0 ≤ g l) →
      expectedValue (sampleList sampleBgsChoice q) (fun l => ENNReal.ofReal (g l : ℝ)) =
        ENNReal.ofReal ((umean (Fin q → BgsChoice) (fun H => g (List.ofFn H)) : ℚ) : ℝ)
  | 0, g, _ => by
    rw [ev_sampleList_zero]
    have huniq : umean (Fin 0 → BgsChoice) (fun H => g (List.ofFn H)) = g [] := by
      have hc : umean (Fin 0 → BgsChoice) (fun _ => g []) = g [] := umean_const _ _
      refine (umean_congr fun H => ?_).trans hc
      rw [List.ofFn_zero]
    rw [huniq]
  | q + 1, g, hg => by
    rw [ev_sampleList_succ]
    have hinner : ∀ x : BgsChoice,
        expectedValue (sampleList sampleBgsChoice q) (fun xs => ENNReal.ofReal (g (x :: xs) : ℝ)) =
        ENNReal.ofReal ((umean (Fin q → BgsChoice) (fun Hs => g (x :: List.ofFn Hs)) : ℚ) : ℝ) :=
      fun x => ev_sampleList_bgs_ofRat q (fun xs => hg (x :: xs))
    simp_rw [hinner]
    rw [ev_sampleBgsChoice_ofRat (fun x => umean_nonneg fun Hs => hg _)]
    refine congrArg ENNReal.ofReal (congrArg Rat.cast ?_)
    let eCons : (Fin (q + 1) → BgsChoice) ≃ BgsChoice × (Fin q → BgsChoice) :=
      { toFun := fun H => (H 0, fun i => H i.succ)
        invFun := fun p => Fin.cons p.1 p.2
        left_inv := fun H => by funext i; refine Fin.cases rfl (fun _ => rfl) i
        right_inv := fun ⟨x, xs⟩ => Prod.ext rfl (by funext i; rfl) }
    rw [← umean_equiv eCons.symm, umean_prod]
    exact umean_congr fun x => umean_congr fun xs => by
      change g (x :: List.ofFn xs) = g (List.ofFn (Fin.cons x xs))
      rw [List.ofFn_succ]; rfl

theorem cfun_bgs_eq_umean (l : List BgsChoice) :
    cfun sampleBgsChoice bgsCoveredList l =
      ENNReal.ofReal ((umean BgsChoice (fun t => if bgsCoveredList l t then (1 : ℚ) else 0) : ℚ) : ℝ) := by
  unfold cfun
  have hpt : (fun b => VarDecomp.ind (bgsCoveredList l b)) =
      fun b => ENNReal.ofReal (((if bgsCoveredList l b then (1 : ℚ) else 0) : ℚ) : ℝ) := by
    funext b; unfold VarDecomp.ind
    by_cases h : bgsCoveredList l b
    · rw [if_pos h, if_pos h]; simp
    · rw [if_neg h, if_neg h]; simp
  rw [hpt]
  exact ev_sampleBgsChoice_ofRat (fun _ => by split_ifs <;> norm_num)

theorem cover1R_bgs_eq_umean (q : Nat) :
    cover1R sampleBgsChoice bgsCoveredList q =
      ((umean (Fin q → BgsChoice) fun H =>
        umean BgsChoice fun t => if bgsCovered H t then (1 : ℚ) else 0) : ℝ) := by
  unfold cover1R cover1
  rw [show cfun sampleBgsChoice bgsCoveredList =
      fun l => ENNReal.ofReal ((umean BgsChoice (fun t => if bgsCoveredList l t then (1 : ℚ) else 0) : ℚ) : ℝ)
      from funext cfun_bgs_eq_umean]
  rw [ev_sampleList_bgs_ofRat q (fun _ => umean_nonneg fun _ => by split_ifs <;> norm_num)]
  have hcongr : umean (Fin q → BgsChoice) (fun H => umean BgsChoice fun t => if bgsCoveredList (List.ofFn H) t then (1 : ℚ) else 0) =
      umean (Fin q → BgsChoice) (fun H => umean BgsChoice fun t => if bgsCovered H t then (1 : ℚ) else 0) :=
    umean_congr fun H => umean_congr fun t => if_congr (bgsCoveredList_ofFn_iff H t) rfl rfl
  rw [hcongr, ENNReal.toReal_ofReal (by exact_mod_cast umean_nonneg fun _ => umean_nonneg fun _ => by split_ifs <;> norm_num)]

theorem pairCoverR_bgs_eq_umean (q : Nat) :
    pairCoverR sampleBgsChoice bgsCoveredList q =
      ((umean (Fin q → BgsChoice) fun H =>
        (umean BgsChoice fun t => if bgsCovered H t then (1 : ℚ) else 0) ^ 2) : ℝ) := by
  unfold pairCoverR pairCover
  have hsq : ∀ l : List BgsChoice,
      cfun sampleBgsChoice bgsCoveredList l ^ 2 =
      ENNReal.ofReal (((umean BgsChoice (fun t => if bgsCoveredList l t then (1 : ℚ) else 0) ^ 2 : ℚ) : ℝ)) := fun l => by
    rw [cfun_bgs_eq_umean, ← ENNReal.ofReal_pow (by exact_mod_cast umean_nonneg fun _ => by split_ifs <;> norm_num)]
    congr 1; push_cast; rfl
  simp_rw [hsq]
  rw [ev_sampleList_bgs_ofRat q (fun _ => sq_nonneg _)]
  have hcongr : umean (Fin q → BgsChoice) (fun H => (umean BgsChoice fun t => if bgsCoveredList (List.ofFn H) t then (1 : ℚ) else 0) ^ 2) =
      umean (Fin q → BgsChoice) (fun H => (umean BgsChoice fun t => if bgsCovered H t then (1 : ℚ) else 0) ^ 2) :=
    umean_congr fun H => by rw [umean_congr fun t => if_congr (bgsCoveredList_ofFn_iff H t) rfl rfl]
  rw [hcongr, ENNReal.toReal_ofReal (by exact_mod_cast umean_nonneg fun _ => sq_nonneg _)]

/-- **Master Pure-Additive First-Moment Occupancy Theorem (`M167_2832`):**
    For any uniform surviving-position distribution `posD` with `|Pos| ≥ M_PR`,
    `E_{t ← sampleList (digestD posD sampleBgsChoice) LOAD_R97}[covDen t] ≤ MU_TOT_160 / 2^160`. -/
theorem occ_mean_le {Pos : Type} [Fintype Pos] [DecidableEq Pos] (posD : ProbComp Pos)
    (hpos : ∀ p, Pr[= p | posD] = (Fintype.card Pos : ℝ≥0∞)⁻¹)
    (hN : M_PR ≤ Fintype.card Pos) :
    expectedValue (sampleList (digestD posD sampleBgsChoice) LOAD_R97)
        (covDen posD sampleBgsChoice bgsCoveredList) ≤
      ENNReal.ofReal ((MU_TOT_160 : ℝ) / (UNIT : ℝ)) := by
  have h1 : 1 ≤ Fintype.card Pos := le_trans (by unfold M_PR; decide) hN
  rw [mean_covDen_eq posD sampleBgsChoice bgsCoveredList hpos h1 LOAD_R97]
  apply ENNReal.ofReal_le_ofReal
  refine avg_occ_mean_le hN (cover1R_mono sampleBgsChoice bgsCoveredList_mono)
    (cover1R_zero sampleBgsChoice bgsCoveredList_nil) (cover1R_nonneg sampleBgsChoice)
    (cover1R_le_one sampleBgsChoice) (fun q _ hq => ?_)
  rw [cover1R_bgs_eq_umean q]
  have hq_r : ((umean (Fin q → BgsChoice) fun H =>
        umean BgsChoice fun t => if bgsCovered H t then (1 : ℚ) else 0 : ℚ) : ℝ) ≤
      ((((diagTbl q 0 : ℚ) + (buRow q : ℚ)) / (UNIT : ℚ) : ℚ) : ℝ) := by
    exact_mod_cast umean_bgsCovered_le hq
  simpa only [Rat.cast_div, Rat.cast_add, Rat.cast_natCast, Nat.cast_add] using hq_r

/-- **Master Pure-Additive Second-Moment (`Cov2Hyp`) Theorem (`M167_2832`):**
    For any uniform surviving-position distribution `posD` with `|Pos| ≥ M_PR`,
    `E_{t ← sampleList (digestD posD sampleBgsChoice) LOAD_R97}[covDen t ^ 2] ≤ M2_B6_256 / 2^256`. -/
theorem occ_cov2_le {Pos : Type} [Fintype Pos] [DecidableEq Pos] (posD : ProbComp Pos)
    (hpos : ∀ p, Pr[= p | posD] = (Fintype.card Pos : ℝ≥0∞)⁻¹)
    (hN : M_PR ≤ Fintype.card Pos) :
    expectedValue (sampleList (digestD posD sampleBgsChoice) LOAD_R97)
        (fun t => covDen posD sampleBgsChoice bgsCoveredList t ^ 2) ≤
      ENNReal.ofReal ((M2_B6_256 : ℝ) / (2 : ℝ) ^ 256) := by
  have h2 : 2 ≤ Fintype.card Pos := le_trans (by unfold M_PR; decide) hN
  refine (secondMoment_covDen_le posD sampleBgsChoice bgsCoveredList hpos h2 bgsCoveredList_mono LOAD_R97).trans ?_
  apply ENNReal.ofReal_le_ofReal
  have hμ_le : avg (1 / (Fintype.card Pos : ℝ)) LOAD_R97 (cover1R sampleBgsChoice bgsCoveredList) ≤
      (MU_TOT_160 : ℝ) / (UNIT : ℝ) := by
    refine avg_occ_mean_le hN (cover1R_mono sampleBgsChoice bgsCoveredList_mono)
      (cover1R_zero sampleBgsChoice bgsCoveredList_nil) (cover1R_nonneg sampleBgsChoice)
      (cover1R_le_one sampleBgsChoice) (fun q _ hq => ?_)
    rw [cover1R_bgs_eq_umean q]
    have hq_r : ((umean (Fin q → BgsChoice) fun H =>
          umean BgsChoice fun t => if bgsCovered H t then (1 : ℚ) else 0 : ℚ) : ℝ) ≤
        ((((diagTbl q 0 : ℚ) + (buRow q : ℚ)) / (UNIT : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast umean_bgsCovered_le hq
    simpa only [Rat.cast_div, Rat.cast_add, Rat.cast_natCast, Nat.cast_add] using hq_r
  have hep2_le : avg (1 / (Fintype.card Pos : ℝ)) LOAD_R97 (pairCoverR sampleBgsChoice bgsCoveredList) ≤
      (EP2_160 : ℝ) / (UNIT : ℝ) := by
    refine avg_occ_ep2_le hN (pairCoverR_mono sampleBgsChoice bgsCoveredList_mono)
      (pairCoverR_zero sampleBgsChoice bgsCoveredList_nil) (pairCoverR_nonneg sampleBgsChoice)
      (pairCoverR_le_one sampleBgsChoice) (fun q _ hq => ?_)
    rw [pairCoverR_bgs_eq_umean q]
    have hq_r : ((umean (Fin q → BgsChoice) fun H =>
          (umean BgsChoice fun t => if bgsCovered H t then (1 : ℚ) else 0) ^ 2 : ℚ) : ℝ) ≤
        ((((((min 256 (q + 16 * (q / 15)) : Nat) : ℚ) ^ 5 * ((min 256 q : Nat) : ℚ) / (256 : ℚ) ^ 6) *
          ((diagTbl q 0 : ℚ) / (UNIT : ℚ)) + (buRow q : ℚ) / (UNIT : ℚ)) : ℚ) : ℝ) := by
      exact_mod_cast umean_bgsCovered_sq_le hq
    simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow, Rat.cast_natCast,
      Rat.cast_ofNat, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hq_r
  have hNpos : (0 : ℝ) < Fintype.card Pos := by exact_mod_cast (show 0 < Fintype.card Pos by omega)
  have hp0 : 0 ≤ 1 / (Fintype.card Pos : ℝ) := div_nonneg zero_le_one hNpos.le
  have hp1 : 1 / (Fintype.card Pos : ℝ) ≤ 1 := by rw [div_le_one hNpos]; exact_mod_cast (show 1 ≤ Fintype.card Pos by omega)
  exact m2_from_mean_ep2 hN (avg_nonneg' hp0 hp1 LOAD_R97 (cover1R_nonneg sampleBgsChoice)) hμ_le hep2_le

end ClassicalComplete

end ShrincsGolfCandidate.M167_2832.OccComplete
