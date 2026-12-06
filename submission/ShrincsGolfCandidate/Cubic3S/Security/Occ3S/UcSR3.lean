import ShrincsGolfCandidate.Cubic3S.Security.Occ3S.UcWitness

/-!
# `Cubic3S` Upward-Closure `E_sr3` Bound (`UcSR3.lean`)

Proves `uc_sr3_bound (q : Nat) (hq : q ≤ 84)`:
  `expectedValue (sampleList bodyDist q) (fun P => ind (E_sr3 P) * cfun bodyDist bodyCoveredGT P) ≤`
  `  ENNReal.ofReal ((exactUcSr3 q : ℚ) : ℝ)`

Splits `E_sr3 P` by the largest `≥ 3`-block row `rMax ∈ {1..15}` and the number
`m := |closedBlocksAt P (rMax + 1)| ∈ {0, 1, 2}`:
1. `m = 0, ≥ 4 blocks` → `pSr4_0 * qLf` (`15 * C(64,4) = 15 * 635376`, `32` disjoint bars)
2. `m = 0, = 3 blocks, isolated` → `pSr3_0 * wcSr3_0` (`15 * 41664`, `24` bars + `avg_body_bars_segs_le` `[botB3]`)
3. `m = 0, = 3 blocks, + extra closed row` → `(pSr3_0 * fExtSr3) * qLf` (`15*64` far `8` bars + `3*64*56` near `5` bars from `q - 24`)
4. `m = 1` → `pSr3_1 * qLf` (`14*64*28` `6` bars at `rMax+1` × `56(21)/1568(22)/12320(23)/27720(24)` from `q - 6`)
5. `m = 2` → `pSr3_2 * qLf` (`14*2016*784` `12` bars at `rMax+1` × `41664(18)` from `q - 12`)

No `sorry`, no `admit`, no `native_decide`, no `bv_decide`.
-/

namespace ShrincsGolfCandidate.Cubic3S.Security.Occ3S.UcBridge

open ShrincsGolfCandidate.Cubic3S
open ShrincsGolfCandidate.Cubic3S.Security.CoverGT
open ShrincsGolfCandidate.Cubic3S.Security.Occ3S.LocalMid
open ShrincsGolfCandidate.Cubic3S.Security.Occ3S.LocalTerm
open ShrincsGolfCandidate.Cubic3S.Security.Occ3S.DPCore
open ShrincsGolfCandidate.Cubic3S.Security.Occ3S.DPSound
open ShrincsGolfCandidate.Cubic3S.Security.Occ3S.UpwardSound
open ShrincsGolfCandidate.Cubic3S.Security.Occ3S.DirectBridge
open ShrincsGolfCandidate.Lib.VarDecomp
open OracleComp OracleComp.EvalDist
open scoped ENNReal BigOperators

set_option maxRecDepth 65536
set_option maxHeartbeats 2000000

/-! ### 1. Exact `tSr3` Target Definition (Matches `UpwardClosureSound.exactUcRest` Verbatim) -/

def exactUcSr3 (q : Nat) : ℚ :=
  let topS   := fun l => exactTop1D q l
  let botB3  := fun l => exactSeg1D q l true 3 3 3
  let qLf : ℚ := ((min q 2048 : Nat) : ℚ) / 2048
  let pSr3_0 := qMulNat (15 * 41664) (exactFallPow q 24 9)
  let pSr4_0 := qMulNat (15 * 635376) (exactFallPow q 32 9)
  let wcSr3_0 := (List.range 14).foldl (fun acc a => max acc (topS a * botB3 (13 - a))) 0
  let fExtSr3 := qAdd (qMulNat (15 * 64) (exactFallPow q 8 9))
                      (if q ≥ 24 then qMulNat (3 * 64 * 56) (exactFallPow (q - 24) 5 9) else 0)
  let tSr3_0 := qAdd (pSr4_0 * qLf) (qAdd (pSr3_0 * wcSr3_0) ((pSr3_0 * fExtSr3) * qLf))
  let pSr3_1 :=
    if q ≥ 6 then
      let inner := qAdd
        (qAdd (qMulNat 56    (exactFallPow (q - 6) 21 9))
              (qMulNat 1568  (exactFallPow (q - 6) 22 9)))
        (qAdd (qMulNat 12320 (exactFallPow (q - 6) 23 9))
              (qMulNat 27720 (exactFallPow (q - 6) 24 9)))
      qMulNat (14 * 64 * 28) (exactFallPow q 6 9) * inner
    else 0
  let pSr3_2 :=
    if q ≥ 12 then
      qMulNat (14 * 2016 * 784) (exactFallPow q 12 9) *
        qMulNat 41664 (exactFallPow (q - 12) 18 9)
    else 0
  qAdd tSr3_0 (qAdd pSr3_1 pSr3_2 * qLf)

/-! ### 2. Small `Finset.sigma` & `expectedValue` Splitting Helpers -/

theorem card_sigma_le {α : Type*} {β : α → Type*} [DecidableEq α] [∀ a, DecidableEq (β a)]
    (S : Finset α) (T : ∀ a, Finset (β a)) (c : Nat) (hc : ∀ a ∈ S, (T a).card ≤ c) :
    (S.sigma T).card ≤ S.card * c := by
  rw [Finset.card_sigma]
  calc ∑ a ∈ S, (T a).card ≤ ∑ _a ∈ S, c := Finset.sum_le_sum hc
    _ = S.card * c := by rw [Finset.sum_const, smul_eq_mul]

private theorem ind_or_le (P Q : Prop) : ind (P ∨ Q) ≤ ind P + ind Q := by
  unfold ind; split_ifs <;> simp_all

private theorem ev_mono {α : Type} {mx : ProbComp α} {f g : α → ℝ≥0∞} (h : ∀ x, f x ≤ g x) :
    expectedValue mx f ≤ expectedValue mx g := by
  simp only [expectedValue_def]
  exact ENNReal.tsum_le_tsum fun x => mul_le_mul' le_rfl (h x)

private theorem ev_add {α : Type} {mx : ProbComp α} (f g : α → ℝ≥0∞) :
    expectedValue mx (fun x => f x + g x) = expectedValue mx f + expectedValue mx g := by
  simp only [expectedValue_def, mul_add, ENNReal.tsum_add]

theorem ev_ind_or_le {q : Nat} (A B : List HMsgBody → Prop)
    {a b : ℚ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hA : expectedValue (sampleList bodyDist q) (fun P => ind (A P) * cfun bodyDist bodyCoveredGT P) ≤ ENNReal.ofReal (a : ℝ))
    (hB : expectedValue (sampleList bodyDist q) (fun P => ind (B P) * cfun bodyDist bodyCoveredGT P) ≤ ENNReal.ofReal (b : ℝ)) :
    expectedValue (sampleList bodyDist q) (fun P => ind (A P ∨ B P) * cfun bodyDist bodyCoveredGT P) ≤
      ENNReal.ofReal ((qAdd a b : ℚ) : ℝ) := by
  have h1 : expectedValue (sampleList bodyDist q) (fun P => ind (A P ∨ B P) * cfun bodyDist bodyCoveredGT P) ≤
      ENNReal.ofReal ((a + b : ℚ) : ℝ) := by
    have hpt : ∀ P, ind (A P ∨ B P) * cfun bodyDist bodyCoveredGT P ≤
        ind (A P) * cfun bodyDist bodyCoveredGT P + ind (B P) * cfun bodyDist bodyCoveredGT P := by
      intro P
      rw [← add_mul]
      exact mul_le_mul' (ind_or_le (A P) (B P)) le_rfl
    calc expectedValue (sampleList bodyDist q) (fun P => ind (A P ∨ B P) * cfun bodyDist bodyCoveredGT P)
        ≤ expectedValue (sampleList bodyDist q) (fun P => ind (A P) * cfun bodyDist bodyCoveredGT P + ind (B P) * cfun bodyDist bodyCoveredGT P) :=
          ev_mono hpt
      _ = expectedValue (sampleList bodyDist q) (fun P => ind (A P) * cfun bodyDist bodyCoveredGT P) +
          expectedValue (sampleList bodyDist q) (fun P => ind (B P) * cfun bodyDist bodyCoveredGT P) := ev_add _ _
      _ ≤ ENNReal.ofReal (a : ℝ) + ENNReal.ofReal (b : ℝ) := add_le_add hA hB
      _ = ENNReal.ofReal ((a + b : ℚ) : ℝ) := by
          rw [← ENNReal.ofReal_add (by exact_mod_cast ha) (by exact_mod_cast hb)]; push_cast; rfl
  have hle1 : expectedValue (sampleList bodyDist q) (fun P => ind (A P ∨ B P) * cfun bodyDist bodyCoveredGT P) ≤ 1 := by
    calc _ ≤ expectedValue (sampleList bodyDist q) (fun _ => (1 : ℝ≥0∞)) := by
            refine ev_mono fun P => ?_
            have h1' : ind (A P ∨ B P) ≤ 1 := by unfold ind; split_ifs <;> simp
            have h2' : cfun bodyDist bodyCoveredGT P ≤ 1 := by
              unfold cfun
              calc expectedValue bodyDist (fun tg => ind (bodyCoveredGT P tg))
                  ≤ expectedValue bodyDist (fun _ => (1 : ℝ≥0∞)) := ev_mono fun _ => by unfold ind; split_ifs <;> simp
                _ = 1 := ev_const' _ 1
            simpa using mul_le_mul' h1' h2'
      _ = 1 := ev_const' _ 1
  unfold qAdd
  by_cases hmin : a + b ≤ 1
  · rw [min_eq_right hmin]; exact h1
  · rw [min_eq_left (le_of_not_ge hmin)]; simpa using hle1

theorem ev_ind_mono_cfun {q : Nat} {A B : List HMsgBody → Prop} (himp : ∀ P, A P → B P) :
    expectedValue (sampleList bodyDist q) (fun P => ind (A P) * cfun bodyDist bodyCoveredGT P) ≤
      expectedValue (sampleList bodyDist q) (fun P => ind (B P) * cfun bodyDist bodyCoveredGT P) :=
  ev_mono fun P => mul_le_mul' (ind_mono (himp P)) le_rfl

/-- Deterministic `(blk, lf)` enumeration for a fixed set `B ⊆ Fin 64` of size `k` and ALL 8 leaves per block (`k * 8` pairs). -/
noncomputable def allLeavesEmb (k : Nat) (B : Finset (Fin 64)) (hB : B.card = k) :
    Fin (k * 8) ↪ Fin 64 × Fin 8 :=
  let e1 : Fin (k * 8) ≃ Fin k × Fin 8 := finProdFinEquiv.symm
  let eB : Fin k ≃ B := (Fin.castOrderIso hB.symm).toEquiv.trans B.equivFin.symm
  { toFun := fun j => ((eB (e1 j).1).1, (e1 j).2)
    inj' := fun a b hab => by
      dsimp only at hab
      have h1 : (eB (e1 a).1).1 = (eB (e1 b).1).1 := congrArg Prod.fst hab
      have h2 : (e1 a).2 = (e1 b).2 := congrArg (Prod.snd : Fin 64 × Fin 8 → Fin 8) hab
      have h1' : (e1 a).1 = (e1 b).1 := eB.injective (Subtype.ext h1)
      exact e1.injective (Prod.ext h1' h2) }

theorem allLeavesEmb_mem {k : Nat} {B : Finset (Fin 64)} (hB : B.card = k) (j : Fin (k * 8)) :
    (allLeavesEmb k B hB j).1 ∈ B := by
  dsimp [allLeavesEmb]
  exact (B.equivFin.symm _).2

/-- Deterministic `(blk, lf)` enumeration from a `Finset (Fin 64 × Fin 8)` `T` with `k ≤ T.card`:
    extracts the first `k` elements as `Fin k ↪ Fin 64 × Fin 8`! -/
noncomputable def takePairsEmb {k : Nat} (T : Finset (Fin 64 × Fin 8)) (hk : k ≤ T.card) :
    Fin k ↪ Fin 64 × Fin 8 :=
  (Fin.castLEEmb hk).trans (finsetEmb T)

theorem takePairsEmb_mem {k : Nat} {T : Finset (Fin 64 × Fin 8)} (hk : k ≤ T.card) (j : Fin k) :
    takePairsEmb T hk j ∈ T :=
  finsetEmb_mem T _

/-- Exact `Finset` of rows `r ∈ {1..15}` (`card = 15`). -/
def rowsPos : Finset (Fin R_MID) := Finset.univ.filter fun r : Fin R_MID => 1 ≤ r.val

theorem card_rowsPos : rowsPos.card = 15 := by decide

/-- Exact `Finset` of rows `r ∈ {1..14}` (`card = 14`). -/
def rowsInner : Finset (Fin R_MID) := Finset.univ.filter fun r : Fin R_MID => 1 ≤ r.val ∧ r.val + 1 < R_MID

theorem card_rowsInner : rowsInner.card = 14 := by decide

/-- For any `b1 : Fin 64`, the blocks `blk : Fin 64` having `b1` as a child (`blk % 8 = b1 / 8`) have cardinality `8`. -/
def parentBlks (b1 : Fin 64) : Finset (Fin 64) :=
  Finset.univ.filter fun blk : Fin 64 => blk.val % 8 = b1.val / 8

theorem card_parentBlks (b1 : Fin 64) : (parentBlks b1).card = 8 := by
  revert b1; decide

theorem card_nonParentBlks (b1 : Fin 64) : (Finset.univ \ parentBlks b1).card = 56 := by
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, card_parentBlks]

private theorem card_embedding_fin_fin (k q : Nat) :
    Fintype.card (Fin k ↪ Fin q) = ∏ i ∈ Finset.range k, (q - i) := by
  rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.descFactorial_succ, Finset.prod_range_succ, ih, Nat.mul_comm]

/-! ### 3. Subcase 1: `E_sr3_4` (`m = 0`, `≥ 4` blocks at `rMax` → `pSr4_0 * qLf`) -/

def E_sr3_4 (P : List HMsgBody) : Prop :=
  ∃ r : Fin R_MID, 1 ≤ r.val ∧ 4 ≤ (closedBlocksAt P r).card ∧
    (∀ hr1 : r.val + 1 < R_MID, closedBlocksAt P ⟨r.val + 1, hr1⟩ = ∅)

theorem uc_sr3_4_bound (q : Nat) (hq : q ≤ 84) :
    expectedValue (sampleList bodyDist q) (fun P => ind (E_sr3_4 P) * cfun bodyDist bodyCoveredGT P) ≤
      ENNReal.ofReal ((qMulNat (15 * 635376) (exactFallPow q 32 9) * qLfRat q : ℚ) : ℝ) := by
  classical
  set p := qMulNat (15 * 635376) (exactFallPow q 32 9)
  have hp_nn : 0 ≤ p := qMulNat_nonneg _ (exactFallPow_nonneg _ _ _)
  -- Build finite index set `S = rowsPos ×ˢ powersetCard 4 univ ×ˢ univ (Fin 32 ↪ Fin q)`!
  let B4 : Finset (Finset (Fin 64)) := Finset.powersetCard 4 Finset.univ
  let S := (rowsPos ×ˢ B4) ×ˢ (Finset.univ : Finset (Fin 32 ↪ Fin q))
  let spec : ((Fin R_MID × Finset (Fin 64)) × (Fin 32 ↪ Fin q)) → BarSpec q 32 := fun x =>
    if h : 1 ≤ x.1.1.val ∧ x.1.2.card = 4 then
      BarSpec.singleRow x.1.1 h.1 (allLeavesEmb 4 x.1.2 h.2) x.2
    else
      BarSpec.singleRow ⟨1, by unfold R_MID; decide⟩ (by decide)
        (allLeavesEmb 4 (Finset.univ.filter fun b : Fin 64 => b.val < 4) (by decide)) x.2
  refine ev_ind_cfun_le_mul_qLf_digits E_sr3_4 (fun g => ∃ x ∈ S, (spec x).hit g) hp_nn ?_ ?_
  · rintro pf ⟨r, hr, h4, hcl1⟩
    obtain ⟨B, hBmem, hBsub, hBcard⟩ := exists_subset_card h4
    have hdir : ∀ a : Fin 32, ∃ i : Fin q,
        Hit3 (fun j => (pathToDigits (pf j).path53).1) i r hr
          (allLeavesEmb 4 B hBcard a).1 (allLeavesEmb 4 B hBcard a).2 := by
      intro a
      have hblk_cl : ClosedBlock (List.ofFn pf) r (allLeavesEmb 4 B hBcard a).1 :=
        (Finset.mem_filter.mp (hBsub (allLeavesEmb_mem hBcard a))).2
      exact closedBlock_direct_of_not_child pf r _ hblk_cl _ fun hr1 hch => by
        have hm : childBlk (allLeavesEmb 4 B hBcard a).1 (allLeavesEmb 4 B hBcard a).2 ∈
            closedBlocksAt (List.ofFn pf) ⟨r.val + 1, hr1⟩ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hch⟩
        rw [hcl1 hr1] at hm; exact Finset.notMem_empty _ hm
    obtain ⟨w, hw⟩ := closedBlocks_direct_embedding pf r hr (allLeavesEmb 4 B hBcard) hdir
    refine ⟨((r, B), w), ?_, ?_⟩
    · simp only [S, B4, rowsPos, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨⟨hr, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hBcard⟩⟩, trivial⟩
    · have hsp : spec ((r, B), w) = BarSpec.singleRow r hr (allLeavesEmb 4 B hBcard) w := dif_pos ⟨hr, hBcard⟩
      rw [hsp]; exact hw
  · refine (avgPi_exists_barSpec_le S spec).trans ?_
    have hcard : S.card = 15 * 635376 * ∏ i ∈ Finset.range 32, (q - i) := by
      simp only [S, B4, Finset.card_product, card_rowsPos, card_powersetCard_fin, Finset.card_univ,
        card_embedding_fin_fin]
      have hc : Nat.choose 64 4 = 635376 := by simp only [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial, Nat.factorial]; try norm_num
      rw [hc]
    rw [hcard, Nat.cast_mul, Nat.cast_mul, Nat.cast_prod, mul_assoc]
    have hfp := fallPow_mul_inv_le_exactFallPow (q := q) (k := 32) (by decide) (by omega)
    have hle1 : ((15 * 635376 : Nat) : ℚ) * exactFallPow q 32 9 ≤ 1 :=
      mul_exactFallPow_le_of_q_le hq (by norm_num)
    rw [show p = ((15 * 635376 : Nat) : ℚ) * exactFallPow q 32 9 from qMulNat_eq_mul_of_le_one hle1]
    push_cast
    have hmul := mul_le_mul_of_nonneg_left hfp (show (0 : ℚ) ≤ 15 * 635376 by norm_num)
    linarith

/-! ### 4. Subcase 2: `E_sr3_iso` (`m = 0`, `= 3` blocks at `rMax`, no other row closed → `pSr3_0 * wcSr3_0`) -/

def E_sr3_iso (P : List HMsgBody) : Prop :=
  ∃ r : Fin R_MID, 1 ≤ r.val ∧ (closedBlocksAt P r).card = 3 ∧
    (∀ r' : Fin R_MID, r' ≠ r → closedBlocksAt P r' = ∅)

theorem uc_sr3_iso_bound (q : Nat) (hq : q ≤ 84) :
    let topS := fun l => exactTop1D q l
    let botB3 := fun l => exactSeg1D q l true 3 3 3
    let wcSr3_0 := (List.range 14).foldl (fun acc a => max acc (topS a * botB3 (13 - a))) 0
    expectedValue (sampleList bodyDist q) (fun P => ind (E_sr3_iso P) * cfun bodyDist bodyCoveredGT P) ≤
      ENNReal.ofReal ((qMulNat (15 * 41664) (exactFallPow q 24 9) * wcSr3_0 : ℚ) : ℝ) := by
  classical
  intro topS botB3 wcSr3_0
  let B3 : Finset (Finset (Fin 64)) := Finset.powersetCard 3 Finset.univ
  let S := (rowsPos ×ˢ B3) ×ˢ (Finset.univ : Finset (Fin 24 ↪ Fin q))
  let spec : ((Fin R_MID × Finset (Fin 64)) × (Fin 24 ↪ Fin q)) → BarSpec q 24 := fun x =>
    if h : 1 ≤ x.1.1.val ∧ x.1.2.card = 3 then
      BarSpec.singleRow x.1.1 h.1 (allLeavesEmb 3 x.1.2 h.2) x.2
    else
      BarSpec.singleRow ⟨1, by unfold R_MID; decide⟩ (by decide)
        (allLeavesEmb 3 (Finset.univ.filter fun b : Fin 64 => b.val < 3) (by decide)) x.2
  -- For `r ≥ 3`: `nt = r - 2`, `bot = (r + 1, 15 - r, true, B3)`.
  -- For `r = 2`: `nt = 0`, `bot = (3, 13, true, B3)`.
  -- For `r = 1`: `nt = 0`, `bot = (3, 13, true, B3)` (dropping row 2; `s0 - 2 = 1 = r`, `B0 = 0, B1 = 3, B2 = 0`!).
  let ntFn : ((Fin R_MID × Finset (Fin 64)) × (Fin 24 ↪ Fin q)) → Nat := fun x =>
    if x.1.1.val ≥ 3 then x.1.1.val - 2 else 0
  let segFn : ((Fin R_MID × Finset (Fin 64)) × (Fin 24 ↪ Fin q)) → GridSeg := fun x =>
    if h : x.1.1.val ≥ 2 then
      { s0 := x.1.1.val + 1, kMid := 15 - x.1.1.val, hasLeaf := true,
        mB := 3, n1B := 3, n2B := 3, isoBlk := none,
        hs2 := by omega, hsk := by have := x.1.1.isLt; unfold R_MID at *; omega }
    else
      { s0 := 3, kMid := 13, hasLeaf := true,
        mB := 3, n1B := 3, n2B := 3, isoBlk := none,
        hs2 := by omega, hsk := by omega }
  have hnt_le : ∀ x ∈ S, ntFn x ≤ 15 := fun x _ => by
    dsimp [ntFn]; have := x.1.1.isLt; unfold R_MID at *; split_ifs <;> omega
  have hspec_r : ∀ x ∈ S, ∀ a : Fin 24, (spec x).r a = x.1.1 := by
    intro x hx a
    have h1 : 1 ≤ x.1.1.val := (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_product.mp hx).1).1).2
    have h2 : x.1.2.card = 3 := (Finset.mem_powersetCard.mp (Finset.mem_product.mp (Finset.mem_product.mp hx).1).2).2
    dsimp only [spec]; rw [dif_pos ⟨h1, h2⟩]; rfl
  have hspec_blk : ∀ x ∈ S, ∀ a : Fin 24, (spec x).blk a ∈ x.1.2 := by
    intro x hx a
    have h1 : 1 ≤ x.1.1.val := (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_product.mp hx).1).1).2
    have h2 : x.1.2.card = 3 := (Finset.mem_powersetCard.mp (Finset.mem_product.mp (Finset.mem_product.mp hx).1).2).2
    dsimp only [spec]; rw [dif_pos ⟨h1, h2⟩]
    exact allLeavesEmb_mem h2 a
  have htop_bars : ∀ x ∈ S, ntFn x ≠ 0 → ∀ a : Fin 24, ntFn x + 2 ≤ ((spec x).r a).val := by
    intro x hx hne a
    rw [hspec_r x hx a]; dsimp [ntFn] at hne ⊢; split_ifs at hne ⊢ <;> omega
  have htop_segs : ∀ x ∈ S, ntFn x ≠ 0 → ∀ seg ∈ [segFn x], ntFn x + 3 ≤ seg.s0 := by
    intro x _ hne seg hsm
    simp only [List.mem_singleton] at hsm; subst hsm
    dsimp only [ntFn, segFn] at hne ⊢; split_ifs at hne ⊢ <;> (dsimp only at *; omega)
  have hseg_ok : ∀ x ∈ S, ∀ seg ∈ [segFn x], seg.okForBars (spec x).r (spec x).blk := by
    intro x hx seg hsm
    simp only [List.mem_singleton] at hsm; subst hsm
    have h1 : 1 ≤ x.1.1.val := (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_product.mp hx).1).1).2
    have h2 : x.1.2.card = 3 := (Finset.mem_powersetCard.mp (Finset.mem_product.mp (Finset.mem_product.mp hx).1).2).2
    have hcard_bar : ∀ t : Nat, (barBlocksAt (spec x).r (spec x).blk t).card ≤ if t = x.1.1.val then 3 else 0 := by
      intro t
      by_cases ht : t = x.1.1.val
      · rw [if_pos ht]
        calc (barBlocksAt (spec x).r (spec x).blk t).card
            ≤ x.1.2.card := Finset.card_le_card (Finset.image_subset_iff.mpr fun a _ => hspec_blk x hx a)
          _ = 3 := h2
      · rw [if_neg ht]
        have hemp : barBlocksAt (spec x).r (spec x).blk t = ∅ := by
          ext b; simp only [barBlocksAt, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          rintro ⟨a, ha, _⟩; rw [hspec_r x hx a] at ha; exact ht ha.symm
        simp [hemp]
    dsimp only [GridSeg.okForBars, segFn]
    split_ifs with hr2
    · refine ⟨fun a => by rw [hspec_r x hx a]; left; dsimp only; omega, ?_⟩
      dsimp only
      have c1 := hcard_bar (x.1.1.val + 1 - 1)
      have c2 := hcard_bar (x.1.1.val + 1 - 2)
      have c3 := hcard_bar (x.1.1.val + 1 - 3)
      unfold R_MID at *; split_ifs at c1 c2 c3 <;> omega
    · refine ⟨fun a => by rw [hspec_r x hx a]; left; dsimp only; omega, ?_⟩
      dsimp only; simp only [Nat.reduceSub]
      have c1 := hcard_bar 2
      have c2 := hcard_bar 1
      have c3 := hcard_bar 0
      unfold R_MID at *; split_ifs at c1 c2 c3 <;> omega
  have hW : ∀ x ∈ S, exactTop1D q (ntFn x) * ([segFn x].map (GridSeg.bound q)).prod ≤ wcSr3_0 := by
    intro x hx
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    have h1 : 1 ≤ x.1.1.val := (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_product.mp hx).1).1).2
    have hlt : x.1.1.val < 16 := x.1.1.isLt
    dsimp only [ntFn, segFn, GridSeg.bound]
    by_cases hr3 : x.1.1.val ≥ 3
    · have hr2 : x.1.1.val ≥ 2 := by omega
      simp only [hr3, hr2, ↓reduceIte, ↓reduceDIte]
      have hidx : x.1.1.val - 2 < 14 := by omega
      have hnb : 15 - x.1.1.val = 13 - (x.1.1.val - 2) := by omega
      rw [hnb]
      exact le_foldl_max_q_elem 14 (fun a => topS a * botB3 (13 - a)) 0 hidx
    · by_cases hr2 : x.1.1.val ≥ 2
      · simp only [hr3, hr2, ↓reduceIte, ↓reduceDIte]
        have hnb : 15 - x.1.1.val = 13 - 0 := by omega
        rw [hnb]
        exact le_foldl_max_q_elem 14 (fun a => topS a * botB3 (13 - a)) 0 (by omega)
      · simp only [hr3, hr2, ↓reduceIte, ↓reduceDIte]
        exact le_foldl_max_q_elem 14 (fun a => topS a * botB3 (13 - a)) 0 (by omega)
  refine ev_ind_cfun_le_avg_grid E_sr3_iso
    (fun td tx tmr ttr g px pmr ptr =>
      ∃ x, ∃ hx : x ∈ S, (spec x).hit g ∧
        topSliceOk (ntFn x) (hnt_le x hx)
          (fun j => td ⟨j.val, by have := hnt_le x hx; omega⟩)
          (fun j => tmr ⟨j.val, by have := hnt_le x hx; omega⟩)
          (fun j i => g (⟨j.val, by have := hnt_le x hx; omega⟩, i))
          (fun j => pmr ⟨j.val, by have := hnt_le x hx; omega⟩) ∧
        (∀ seg ∈ [segFn x], segSliceGridOk seg.s0 seg.kMid seg.hasLeaf seg.hs2 seg.hsk td tx tmr ttr g px pmr ptr))
    (qMulNat (15 * 41664) (exactFallPow q 24 9) * wcSr3_0) ?_ ?_
  · rintro pf tg ⟨r, hr, hcard3, hother⟩ hcov
    set B := closedBlocksAt (List.ofFn pf) r
    have hdir : ∀ a : Fin 24, ∃ i : Fin q,
        Hit3 (fun j => (pathToDigits (pf j).path53).1) i r hr
          (allLeavesEmb 3 B hcard3 a).1 (allLeavesEmb 3 B hcard3 a).2 := by
      intro a
      have hblk_cl : ClosedBlock (List.ofFn pf) r (allLeavesEmb 3 B hcard3 a).1 :=
        (Finset.mem_filter.mp (allLeavesEmb_mem hcard3 a)).2
      exact closedBlock_direct_of_not_child pf r _ hblk_cl _ fun hr1 hch => by
        have hne : (⟨r.val + 1, hr1⟩ : Fin R_MID) ≠ r := fun h => by have := congrArg Fin.val h; dsimp at this; omega
        have hm : childBlk _ _ ∈ closedBlocksAt (List.ofFn pf) ⟨r.val + 1, hr1⟩ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hch⟩
        rw [hother _ hne] at hm; exact Finset.notMem_empty _ hm
    obtain ⟨w, hw⟩ := closedBlocks_direct_embedding pf r hr (allLeavesEmb 3 B hcard3) hdir
    have hxS : ((r, B), w) ∈ S := by
      simp only [S, B3, rowsPos, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨⟨hr, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard3⟩⟩, trivial⟩
    refine ⟨((r, B), w), hxS, ?_, ?_, ?_⟩
    · have hsp : spec ((r, B), w) = BarSpec.singleRow r hr (allLeavesEmb 3 B hcard3) w := dif_pos ⟨hr, hcard3⟩
      rw [hsp]; exact hw
    · -- `topSliceOk (ntFn ((r, B), w))`
      exact bodyCoveredGT_imp_topSliceOk pf tg (ntFn ((r, B), w)) (hnt_le _ hxS) hcov
        fun r' blk _ hle hcl => by
          have hne : r' ≠ r := fun h => by
            subst h; dsimp only [ntFn] at hle; split_ifs at hle <;> omega
          have hm : blk ∈ closedBlocksAt (List.ofFn pf) r' := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcl⟩
          rw [hother _ hne] at hm; exact Finset.notMem_empty _ hm
    · -- `segSliceGridOk (segFn ((r, B), w))`
      intro seg hsm; simp only [List.mem_singleton] at hsm; subst hsm
      refine bodyCoveredGT_imp_segSliceGridOk pf tg (segFn ((r, B), w)) ?_ hcov ?_
      · intro _; dsimp only [segFn]; by_cases hr2 : r.val ≥ 2
        · simp only [hr2, ↓reduceDIte]; have := r.isLt; unfold R_MID at *; omega
        · simp only [hr2, ↓reduceDIte]
      · intro s hs hs1 blk hs_lo hs_hi hcl
        have hne : (⟨s + 1, hs1⟩ : Fin R_MID) ≠ r := by
          intro h; have hv := congrArg Fin.val h; dsimp only at hv
          dsimp only [segFn] at hs_lo; split_ifs at hs_lo <;> (dsimp only at hs_lo; omega)
        have hm : blk ∈ closedBlocksAt (List.ofFn pf) ⟨s + 1, hs1⟩ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcl⟩
        rw [hother _ hne] at hm; exact Finset.notMem_empty _ hm
  · refine (avg_body_exists_barSpec_segs_le S spec ntFn hnt_le htop_bars (fun x => [segFn x]) htop_segs
      (fun _ _ => List.pairwise_singleton _ _) (fun _ _ _ h1 _ _ h2 hne => by simp at h1 h2; exact absurd (h2.trans h1.symm) hne)
      hseg_ok wcSr3_0 hW).trans ?_
    have hcard : S.card = 15 * 41664 * ∏ i ∈ Finset.range 24, (q - i) := by
      simp only [S, B3, Finset.card_product, card_rowsPos, card_powersetCard_fin, Finset.card_univ,
        card_embedding_fin_fin]
      have hc : Nat.choose 64 3 = 41664 := by simp only [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial, Nat.factorial]; try norm_num
      rw [hc]
    rw [hcard, Nat.cast_mul, Nat.cast_mul, Nat.cast_prod]
    have hfp := fallPow_mul_inv_le_exactFallPow (q := q) (k := 24) (by decide) (by omega)
    have hle1 : ((15 * 41664 : Nat) : ℚ) * exactFallPow q 24 9 ≤ 1 :=
      mul_exactFallPow_le_of_q_le hq (by norm_num)
    rw [qMulNat_eq_mul_of_le_one hle1]
    have hwc_nn : 0 ≤ wcSr3_0 := by
      have h0 := le_foldl_max_q_elem 14 (fun a => topS a * botB3 (13 - a)) 0 (k := 0) (by omega)
      exact (mul_nonneg (exactTop1D_nonneg q 0) (exactSeg1D_nonneg q 13 true 3 3 3)).trans h0
    have hmul : ((15 : ℚ) * 41664 * (∏ i ∈ Finset.range 24, ((q - i : Nat) : ℚ))) * ((512 : ℚ) ^ 24)⁻¹ ≤
        ((15 * 41664 : Nat) : ℚ) * exactFallPow q 24 9 := by
      rw [mul_assoc]; push_cast
      have hmul := mul_le_mul_of_nonneg_left hfp (show (0 : ℚ) ≤ 15 * 41664 by norm_num)
      linarith
    exact mul_le_mul_of_nonneg_right hmul hwc_nn

/-! ### 5. Subcase 3: `E_sr3_ext` (`m = 0`, `= 3` blocks at `rMax`, `∃ r' ≠ rMax` closed → `(pSr3_0 * fExtSr3) * qLf`) -/

def E_sr3_ext (P : List HMsgBody) : Prop :=
  ∃ r : Fin R_MID, 1 ≤ r.val ∧ (closedBlocksAt P r).card = 3 ∧
    (∀ hr1 : r.val + 1 < R_MID, closedBlocksAt P ⟨r.val + 1, hr1⟩ = ∅) ∧
    (∃ r' : Fin R_MID, r' ≠ r ∧ (closedBlocksAt P r').Nonempty)

theorem uc_sr3_ext_bound (q : Nat) (hq : q ≤ 84) :
    let pSr3_0 := qMulNat (15 * 41664) (exactFallPow q 24 9)
    let fExtSr3 := qAdd (qMulNat (15 * 64) (exactFallPow q 8 9))
                        (if q ≥ 24 then qMulNat (3 * 64 * 56) (exactFallPow (q - 24) 5 9) else 0)
    expectedValue (sampleList bodyDist q) (fun P => ind (E_sr3_ext P) * cfun bodyDist bodyCoveredGT P) ≤
      ENNReal.ofReal (((pSr3_0 * fExtSr3) * qLfRat q : ℚ) : ℝ) := by
  classical
  intro pSr3_0 fExtSr3
  -- Split `E_sr3_ext` into FAR (`|r' - r| ≥ 3`, 8 bars at `r'`) and NEAR (`r' ∈ {r-2, r-1, r+2}`, 5 bars from `q - 24`)!
  let E_far : List HMsgBody → Prop := fun P =>
    ∃ r : Fin R_MID, 1 ≤ r.val ∧ (closedBlocksAt P r).card = 3 ∧
      (∀ hr1 : r.val + 1 < R_MID, closedBlocksAt P ⟨r.val + 1, hr1⟩ = ∅) ∧
      ∃ r' : Fin R_MID, 1 ≤ r'.val ∧ (r'.val + 3 ≤ r.val ∨ r.val + 3 ≤ r'.val) ∧
        (closedBlocksAt P r').Nonempty ∧
        (∀ hr1' : r'.val + 1 < R_MID, closedBlocksAt P ⟨r'.val + 1, hr1'⟩ = ∅)
  let E_near : List HMsgBody → Prop := fun P =>
    ∃ r : Fin R_MID, 1 ≤ r.val ∧ (closedBlocksAt P r).card = 3 ∧
      (∀ hr1 : r.val + 1 < R_MID, closedBlocksAt P ⟨r.val + 1, hr1⟩ = ∅) ∧
      ∃ r' : Fin R_MID, 1 ≤ r'.val ∧ (r'.val + 2 = r.val ∨ r'.val + 1 = r.val ∨ r.val + 2 = r'.val) ∧
        (closedBlocksAt P r').Nonempty ∧
        (∀ hr1' : r'.val + 1 < R_MID, (⟨r'.val + 1, hr1'⟩ : Fin R_MID) ≠ r → closedBlocksAt P ⟨r'.val + 1, hr1'⟩ = ∅)
  have hcov_ext : ∀ P, E_sr3_ext P → E_far P ∨ E_near P := by
    rintro P ⟨r, hr, hcard3, hcl1, r0, hr0_ne, hr0_nonemp⟩
    -- Pick the largest closed row `r' ≠ r` (or if all are `< r`, the largest `< r`)!
    let S_gt := Finset.univ.filter fun r' : Fin R_MID => r.val < r'.val ∧ (closedBlocksAt P r').Nonempty
    by_cases hgt : S_gt.Nonempty
    · set r' := S_gt.max' hgt
      have hr'm := Finset.mem_filter.mp (Finset.max'_mem S_gt hgt)
      have hr'pos : 1 ≤ r'.val := by
        obtain ⟨b, hb⟩ := hr'm.2.2; exact (Finset.mem_filter.mp hb).2.1
      have hr'ne1 : r'.val ≠ r.val + 1 := by
        intro heq
        have hr1 : r.val + 1 < R_MID := by omega
        have he : r' = ⟨r.val + 1, hr1⟩ := Fin.ext heq
        change r' ∈ Finset.univ ∧ r.val < r'.val ∧ (closedBlocksAt P r').Nonempty at hr'm
        rw [he, hcl1 hr1] at hr'm; exact Finset.not_nonempty_empty hr'm.2.2
      have hr'uncl : ∀ hr1' : r'.val + 1 < R_MID, closedBlocksAt P ⟨r'.val + 1, hr1'⟩ = ∅ := by
        intro hr1'
        by_contra hne
        have hmem : (⟨r'.val + 1, hr1'⟩ : Fin R_MID) ∈ S_gt :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, Finset.nonempty_iff_ne_empty.mpr hne⟩
        have hle := Finset.le_max' S_gt _ hmem
        have : r'.val + 1 ≤ r'.val := hle
        omega
      by_cases h2 : r.val + 2 = r'.val
      · exact Or.inr ⟨r, hr, hcard3, hcl1, r', hr'pos, Or.inr (Or.inr h2), hr'm.2.2, fun hr1' _ => hr'uncl hr1'⟩
      · exact Or.inl ⟨r, hr, hcard3, hcl1, r', hr'pos, Or.inr (by omega), hr'm.2.2, hr'uncl⟩
    · let S_lt := Finset.univ.filter fun r' : Fin R_MID => r'.val < r.val ∧ (closedBlocksAt P r').Nonempty
      have hlt : S_lt.Nonempty := by
        refine ⟨r0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, hr0_nonemp⟩⟩
        by_contra hge
        have hgt0 : r.val < r0.val := by
          have : r0.val ≠ r.val := fun h => hr0_ne (Fin.ext h)
          omega
        exact hgt ⟨r0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt0, hr0_nonemp⟩⟩
      let r' := S_lt.max' hlt
      have hr'm := Finset.mem_filter.mp (Finset.max'_mem S_lt hlt)
      have hr'pos : 1 ≤ r'.val := by
        obtain ⟨b, hb⟩ := hr'm.2.2; exact (Finset.mem_filter.mp hb).2.1
      have hr'uncl : ∀ hr1' : r'.val + 1 < R_MID, (⟨r'.val + 1, hr1'⟩ : Fin R_MID) ≠ r →
          closedBlocksAt P ⟨r'.val + 1, hr1'⟩ = ∅ := by
        intro hr1' hne_r
        by_contra hne
        have hlt1 : r'.val + 1 < r.val := by
          have : r'.val + 1 ≠ r.val := fun h => hne_r (Fin.ext h)
          omega
        have hmem : (⟨r'.val + 1, hr1'⟩ : Fin R_MID) ∈ S_lt :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt1, Finset.nonempty_iff_ne_empty.mpr hne⟩
        have hle := Finset.le_max' S_lt _ hmem
        have : r'.val + 1 ≤ r'.val := hle
        omega
      by_cases h1 : r'.val + 1 = r.val
      · exact Or.inr ⟨r, hr, hcard3, hcl1, r', hr'pos, Or.inr (Or.inl h1), hr'm.2.2, hr'uncl⟩
      · by_cases h2 : r'.val + 2 = r.val
        · exact Or.inr ⟨r, hr, hcard3, hcl1, r', hr'pos, Or.inl h2, hr'm.2.2, hr'uncl⟩
        · exact Or.inl ⟨r, hr, hcard3, hcl1, r', hr'pos, Or.inl (by omega), hr'm.2.2,
            fun hr1' => hr'uncl hr1' (fun h => by have := congrArg Fin.val h; dsimp at this; omega)⟩
  -- Non-saturation of `pSr3_0` and `fExtSr3` for `q ≤ 84`!
  have hp3_eq : pSr3_0 = ((15 * 41664 : Nat) : ℚ) * exactFallPow q 24 9 :=
    qMulNat_eq_mul_of_le_one (mul_exactFallPow_le_of_q_le hq (by norm_num))
  have hfFar_eq : qMulNat (15 * 64) (exactFallPow q 8 9) = ((15 * 64 : Nat) : ℚ) * exactFallPow q 8 9 :=
    qMulNat_eq_mul_of_le_one (mul_exactFallPow_le_of_q_le hq (by norm_num))
  have hfNear_eq : (if q ≥ 24 then qMulNat (3 * 64 * 56) (exactFallPow (q - 24) 5 9) else 0) =
      if q ≥ 24 then ((3 * 64 * 56 : Nat) : ℚ) * exactFallPow (q - 24) 5 9 else 0 := by
    split_ifs with hq24
    · exact qMulNat_eq_mul_of_le_one (mul_exactFallPow_le_of_q_le (show q - 24 ≤ 60 by omega) (by norm_num))
    · rfl
  have hfExt_eq : fExtSr3 = qMulNat (15 * 64) (exactFallPow q 8 9) +
      (if q ≥ 24 then qMulNat (3 * 64 * 56) (exactFallPow (q - 24) 5 9) else 0) := by
    refine qAdd_eq_add_of_le_one ?_
    rw [hfFar_eq, hfNear_eq]
    have h1 : ((15 * 64 : Nat) : ℚ) * exactFallPow q 8 9 ≤ 1 / 2 :=
      calc _ ≤ ((15 * 64 : Nat) : ℚ) * ((84 : ℚ) / 512) ^ 8 := by
              refine mul_le_mul_of_nonneg_left (exactFallPow_le_pow_div.trans (pow_le_pow_left₀ (by positivity)
                (div_le_div_of_nonneg_right (by exact_mod_cast hq) (by norm_num)) _)) (by positivity)
        _ ≤ 1 / 2 := by norm_num
    have h2 : (if q ≥ 24 then ((3 * 64 * 56 : Nat) : ℚ) * exactFallPow (q - 24) 5 9 else 0) ≤ 1 / 2 := by
      split_ifs with hq24
      · calc _ ≤ ((3 * 64 * 56 : Nat) : ℚ) * ((60 : ℚ) / 512) ^ 5 := by
                refine mul_le_mul_of_nonneg_left (exactFallPow_le_pow_div.trans (pow_le_pow_left₀ (by positivity)
                  (div_le_div_of_nonneg_right (by exact_mod_cast (show q - 24 ≤ 60 by omega)) (by norm_num)) _)) (by positivity)
          _ ≤ 1 / 2 := by norm_num
      · norm_num
    exact (add_le_add h1 h2).trans (by norm_num)
  -- Bound `E_far` (`≤ pSr3_0 * qMulNat (15 * 64) (exactFallPow q 8 9) * qLf`)
  have hFar : expectedValue (sampleList bodyDist q) (fun P => ind (E_far P) * cfun bodyDist bodyCoveredGT P) ≤
      ENNReal.ofReal (((pSr3_0 * qMulNat (15 * 64) (exactFallPow q 8 9)) * qLfRat q : ℚ) : ℝ) := by
    let B3 : Finset (Finset (Fin 64)) := Finset.powersetCard 3 Finset.univ
    let S1 := (rowsPos ×ˢ B3) ×ˢ (Finset.univ : Finset (Fin 24 ↪ Fin q))
    let S2 := (rowsPos ×ˢ (Finset.univ : Finset (Fin 64))) ×ˢ (Finset.univ : Finset (Fin 8 ↪ Fin q))
    let S := (S1 ×ˢ S2).filter fun p => p.2.1.1.val + 3 ≤ p.1.1.1.val ∨ p.1.1.1.val + 3 ≤ p.2.1.1.val
    let spec : S → BarSpec q (24 + 8) := fun ⟨p, hp⟩ =>
      have hfm := Finset.mem_filter.mp hp
      have hp1 := Finset.mem_product.mp (Finset.mem_product.mp hfm.1).1
      have hp11 := Finset.mem_product.mp hp1.1
      have hp2 := Finset.mem_product.mp (Finset.mem_product.mp hfm.1).2
      have hp21 := Finset.mem_product.mp hp2.1
      have hr1 : 1 ≤ p.1.1.1.val := (Finset.mem_filter.mp hp11.1).2
      have hB1 : p.1.1.2.card = 3 := (Finset.mem_powersetCard.mp hp11.2).2
      have hr2 : 1 ≤ p.2.1.1.val := (Finset.mem_filter.mp hp21.1).2
      have hsep : p.2.1.1.val + 3 ≤ p.1.1.1.val ∨ p.1.1.1.val + 3 ≤ p.2.1.1.val := hfm.2
      let b1 := BarSpec.singleRow p.1.1.1 hr1 (allLeavesEmb 3 p.1.1.2 hB1) p.1.2
      let b2 := BarSpec.singleRow p.2.1.1 hr2 (allLeavesEmb 1 {p.2.1.2} (Finset.card_singleton _)) p.2.2
      b1.append b2 (fun _ _ => Or.inr (Or.symm hsep)) (fun _ _ hr_eq _ => by
        have hv := congrArg Fin.val hr_eq; dsimp [b1, b2, BarSpec.singleRow] at hv; omega)
    refine ev_ind_cfun_le_mul_qLf_digits E_far (fun g => ∃ x ∈ S.attach, (spec x).hit g)
      (mul_nonneg (qMulNat_nonneg _ (exactFallPow_nonneg _ _ _)) (qMulNat_nonneg _ (exactFallPow_nonneg _ _ _))) ?_ ?_
    · rintro pf ⟨r, hr, hcard3, hcl1, r', hr', hsep, ⟨b', hb'⟩, hcl1'⟩
      set B := closedBlocksAt (List.ofFn pf) r
      have hdir1 : ∀ a : Fin 24, ∃ i : Fin q,
          Hit3 (fun j => (pathToDigits (pf j).path53).1) i r hr
            (allLeavesEmb 3 B hcard3 a).1 (allLeavesEmb 3 B hcard3 a).2 := by
        intro a
        have hcl : ClosedBlock (List.ofFn pf) r (allLeavesEmb 3 B hcard3 a).1 :=
          (Finset.mem_filter.mp (allLeavesEmb_mem hcard3 a)).2
        exact closedBlock_direct_of_not_child pf r _ hcl _ fun hr1 hch => by
          have hm : childBlk _ _ ∈ closedBlocksAt (List.ofFn pf) ⟨r.val + 1, hr1⟩ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hch⟩
          rw [hcl1 hr1] at hm; exact Finset.notMem_empty _ hm
      obtain ⟨w1, hw1⟩ := closedBlocks_direct_embedding pf r hr (allLeavesEmb 3 B hcard3) hdir1
      have hdir2 : ∀ a : Fin 8, ∃ i : Fin q,
          Hit3 (fun j => (pathToDigits (pf j).path53).1) i r' hr'
            (allLeavesEmb 1 {b'} (Finset.card_singleton _) a).1 (allLeavesEmb 1 {b'} (Finset.card_singleton _) a).2 := by
        intro a
        have hmem := allLeavesEmb_mem (Finset.card_singleton b') a
        rw [Finset.mem_singleton] at hmem
        have hcl : ClosedBlock (List.ofFn pf) r' (allLeavesEmb 1 {b'} (Finset.card_singleton _) a).1 := by
          rw [hmem]; exact (Finset.mem_filter.mp hb').2
        exact closedBlock_direct_of_not_child pf r' _ hcl _ fun hr1' hch => by
          have hm : childBlk _ _ ∈ closedBlocksAt (List.ofFn pf) ⟨r'.val + 1, hr1'⟩ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hch⟩
          rw [hcl1' hr1'] at hm; exact Finset.notMem_empty _ hm
      obtain ⟨w2, hw2⟩ := closedBlocks_direct_embedding pf r' hr' (allLeavesEmb 1 {b'} (Finset.card_singleton _)) hdir2
      have hmemS : (((r, B), w1), ((r', b'), w2)) ∈ S := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, hsep⟩
        · exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩,
            Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard3⟩⟩, Finset.mem_univ _⟩
        · exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr'⟩,
            Finset.mem_univ _⟩, Finset.mem_univ _⟩
      refine ⟨⟨_, hmemS⟩, Finset.mem_attach _ _, ?_⟩
      dsimp only [spec]
      rw [BarSpec.hit_append]
      exact ⟨fun a => hw1 a, fun a => hw2 a⟩
    · refine (avgPi_exists_barSpec_le S.attach spec).trans ?_
      have hcard : S.attach.card ≤ (15 * 41664 * ∏ i ∈ Finset.range 24, (q - i)) *
          (15 * 64 * ∏ i ∈ Finset.range 8, (q - i)) := by
        rw [Finset.card_attach]
        calc S.card ≤ (S1 ×ˢ S2).card := Finset.card_filter_le _ _
          _ = S1.card * S2.card := Finset.card_product _ _
          _ = (15 * 41664 * ∏ i ∈ Finset.range 24, (q - i)) * (15 * 64 * ∏ i ∈ Finset.range 8, (q - i)) := by
              simp only [S1, S2, B3, Finset.card_product, card_rowsPos, card_powersetCard_fin, Finset.card_univ,
                card_embedding_fin_fin, Fintype.card_fin]
              have hc : Nat.choose 64 3 = 41664 := by simp only [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial, Nat.factorial]; try norm_num
              rw [hc]
      have hfp24 := fallPow_mul_inv_le_exactFallPow (q := q) (k := 24) (by decide) (by omega)
      have hfp8 := fallPow_mul_inv_le_exactFallPow (q := q) (k := 8) (by decide) (by omega)
      rw [hp3_eq, hfFar_eq]
      calc (S.attach.card : ℚ) * ((512 : ℚ) ^ (24 + 8))⁻¹
          ≤ (((15 * 41664 * ∏ i ∈ Finset.range 24, (q - i)) * (15 * 64 * ∏ i ∈ Finset.range 8, (q - i)) : Nat) : ℚ) *
              ((512 : ℚ) ^ (24 + 8))⁻¹ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
        _ = (((15 * 41664 : Nat) : ℚ) * ((∏ i ∈ Finset.range 24, ((q - i : Nat) : ℚ)) * ((512 : ℚ) ^ 24)⁻¹)) *
            (((15 * 64 : Nat) : ℚ) * ((∏ i ∈ Finset.range 8, ((q - i : Nat) : ℚ)) * ((512 : ℚ) ^ 8)⁻¹)) := by
            rw [pow_add, mul_inv]; push_cast; ring
        _ ≤ (((15 * 41664 : Nat) : ℚ) * exactFallPow q 24 9) * (((15 * 64 : Nat) : ℚ) * exactFallPow q 8 9) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hfp24 (by norm_num))
              (mul_le_mul_of_nonneg_left hfp8 (by norm_num)) (by positivity) (mul_nonneg (by norm_num) (exactFallPow_nonneg _ _ _))
  -- Bound `E_near` (`≤ pSr3_0 * (if q ≥ 24 then qMulNat (3 * 64 * 56) (exactFallPow (q - 24) 5 9) else 0) * qLf`)
  have hNear : expectedValue (sampleList bodyDist q) (fun P => ind (E_near P) * cfun bodyDist bodyCoveredGT P) ≤
      ENNReal.ofReal (((pSr3_0 * (if q ≥ 24 then qMulNat (3 * 64 * 56) (exactFallPow (q - 24) 5 9) else 0)) * qLfRat q : ℚ) : ℝ) := by
    let B3 : Finset (Finset (Fin 64)) := Finset.powersetCard 3 Finset.univ
    let L5 : Finset (Finset (Fin 8)) := Finset.powersetCard 5 Finset.univ
    let S1 := (rowsPos ×ˢ B3) ×ˢ (Finset.univ : Finset (Fin 24 ↪ Fin q))
    let nearRows (r : Fin R_MID) : Finset (Fin R_MID) :=
      rowsPos.filter fun r' => r'.val + 2 = r.val ∨ r'.val + 1 = r.val ∨ r.val + 2 = r'.val
    have hcard_near : ∀ r : Fin R_MID, (nearRows r).card ≤ 3 := by
      intro r; revert r; decide
    let S := S1.sigma fun x1 =>
      let W : Finset (Fin q) := Finset.univ.image x1.2
      (nearRows x1.1.1 ×ˢ ((Finset.univ : Finset (Fin 64)) ×ˢ L5)) ×ˢ
        (Finset.univ : Finset (Fin 5 ↪ ↥(Finset.univ \ W : Finset (Fin q))))
    let spec : S → BarSpec q (24 + 5) := fun ⟨⟨x1, x2⟩, hmem⟩ =>
      have hx1m := (Finset.mem_sigma.mp hmem).1
      have hx2m := (Finset.mem_sigma.mp hmem).2
      have hr1 : 1 ≤ x1.1.1.val := (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_product.mp hx1m).1).1).2
      have hB1 : x1.1.2.card = 3 := (Finset.mem_powersetCard.mp (Finset.mem_product.mp (Finset.mem_product.mp hx1m).1).2).2
      have hx2_1 := (Finset.mem_product.mp hx2m).1
      have hr2 : 1 ≤ x2.1.1.val := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_product.mp hx2_1).1).1).2
      have hL5 : x2.1.2.2.card = 5 := (Finset.mem_powersetCard.mp (Finset.mem_product.mp (Finset.mem_product.mp hx2_1).2).2).2
      let b1 := BarSpec.singleRow x1.1.1 hr1 (allLeavesEmb 3 x1.1.2 hB1) x1.2
      let eL : Fin 5 ↪ Fin 64 × Fin 8 :=
        { toFun := fun j => (x2.1.2.1, (finsetEmb x2.1.2.2) (Fin.cast hL5.symm j))
          inj' := fun a b hab => by
            dsimp only at hab
            have h2 := congrArg Prod.snd hab
            exact Fin.cast_injective _ ((finsetEmb x2.1.2.2).injective h2) }
      let w2 : Fin 5 ↪ Fin q := x2.2.trans (Function.Embedding.subtype _)
      let b2 := BarSpec.singleRow x2.1.1 hr2 eL w2
      b1.append b2
        (fun a b => Or.inl (fun heq => by
          have hm : (x2.2 b).1 ∈ (Finset.univ \ Finset.univ.image x1.2 : Finset (Fin q)) := (x2.2 b).2
          exact (Finset.mem_sdiff.mp hm).2 (Finset.mem_image.mpr ⟨a, Finset.mem_univ _, heq⟩)))
        (fun _ _ hr_eq _ => by
          have hnr := (Finset.mem_filter.mp (Finset.mem_product.mp hx2_1).1).2
          dsimp only [b1, b2, BarSpec.singleRow] at hr_eq
          have hv := congrArg Fin.val hr_eq; dsimp only at hv hnr; omega)
    refine ev_ind_cfun_le_mul_qLf_digits E_near (fun g => ∃ x ∈ S.attach, (spec x).hit g)
      (mul_nonneg (qMulNat_nonneg _ (exactFallPow_nonneg _ _ _)) (by split_ifs; exact qMulNat_nonneg _ (exactFallPow_nonneg _ _ _); norm_num)) ?_ ?_
    · rintro pf ⟨r, hr, hcard3, hcl1, r', hr', hnear, ⟨b', hb'⟩, hcl1'⟩
      set B := closedBlocksAt (List.ofFn pf) r
      have hdir1 : ∀ a : Fin 24, ∃ i : Fin q,
          Hit3 (fun j => (pathToDigits (pf j).path53).1) i r hr
            (allLeavesEmb 3 B hcard3 a).1 (allLeavesEmb 3 B hcard3 a).2 := by
        intro a
        have hcl : ClosedBlock (List.ofFn pf) r (allLeavesEmb 3 B hcard3 a).1 :=
          (Finset.mem_filter.mp (allLeavesEmb_mem hcard3 a)).2
        exact closedBlock_direct_of_not_child pf r _ hcl _ fun hr1 hch => by
          have hm : childBlk _ _ ∈ closedBlocksAt (List.ofFn pf) ⟨r.val + 1, hr1⟩ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hch⟩
          rw [hcl1 hr1] at hm; exact Finset.notMem_empty _ hm
      obtain ⟨w1, hw1⟩ := closedBlocks_direct_embedding pf r hr (allLeavesEmb 3 B hcard3) hdir1
      set W : Finset (Fin q) := Finset.univ.image w1
      -- Extract `≥ 5` direct-hit leaves of `(r', b')` whose prior witness is NOT in `W`!
      have hgood : (Finset.univ.filter fun lf : Fin 8 =>
          ∃ i : Fin q, i ∉ W ∧ Hit3 (fun j => (pathToDigits (pf j).path53).1) i r' hr' b' lf).card ≥ 5 := by
        have hcl_b' : ClosedBlock (List.ofFn pf) r' b' := (Finset.mem_filter.mp hb').2
        rcases hnear with h_m2 | h_m1 | h_p2
        · -- `r' + 2 = r`: all 8 leaves of `b'` directly hit; any witness in `W` has `lf = blk / 8` for some `blk ∈ B` (`≤ 3` leaves)!
          set badL : Finset (Fin 8) := B.image fun blk : Fin 64 => (⟨blk.val / 8, by omega⟩ : Fin 8)
          have hbad_card : badL.card ≤ 3 := (Finset.card_image_le).trans (by omega)
          have hsub : Finset.univ \ badL ⊆ Finset.univ.filter fun lf : Fin 8 =>
              ∃ i : Fin q, i ∉ W ∧ Hit3 (fun j => (pathToDigits (pf j).path53).1) i r' hr' b' lf := by
            intro lf hlf
            have hnbad : lf ∉ badL := (Finset.mem_sdiff.mp hlf).2
            have hdir_lf := closedBlock_direct_of_not_child pf r' b' hcl_b' lf fun hr1' hch => by
              have hne : (⟨r'.val + 1, hr1'⟩ : Fin R_MID) ≠ r := fun h => by have := congrArg Fin.val h; dsimp at this; omega
              have hm : childBlk b' lf ∈ closedBlocksAt (List.ofFn pf) ⟨r'.val + 1, hr1'⟩ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hch⟩
              rw [hcl1' hr1' hne] at hm; exact Finset.notMem_empty _ hm
            obtain ⟨i, hi⟩ := hdir_lf
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, ?_, hi⟩
            intro hiW
            obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hiW
            have hr2_lt : r'.val + 2 < R_MID := by rw [h_m2]; exact r.isLt
            have hwa : Hit3 (fun j => (pathToDigits (pf j).path53).1) (w1 a) ⟨r'.val + 2, hr2_lt⟩ (by dsimp; omega)
                (allLeavesEmb 3 B hcard3 a).1 (allLeavesEmb 3 B hcard3 a).2 := by
              have heq : (⟨r'.val + 2, hr2_lt⟩ : Fin R_MID) = r := Fin.ext h_m2
              simpa only [heq] using hw1 a
            have hlf_eq := hit3_adj2_forces_leaf hi hwa
            exact hnbad (Finset.mem_image.mpr ⟨(allLeavesEmb 3 B hcard3 a).1, allLeavesEmb_mem hcard3 a, Fin.ext hlf_eq.symm⟩)
          have hs_card : (Finset.univ \ badL : Finset (Fin 8)).card ≥ 5 := by
            rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]; omega
          exact hs_card.trans (Finset.card_le_card hsub)
        · -- `r' + 1 = r`: leaves `lf ∉ childLeaves b' B` (`≥ 5`) are directly hit AND cannot share a prior with `W` (`hit3_adj1_forces_child`)!
          have hbad_card : (childLeaves b' B).card ≤ 3 := (card_childLeaves_le b' B).trans (by omega)
          have hsub : Finset.univ \ childLeaves b' B ⊆ Finset.univ.filter fun lf : Fin 8 =>
              ∃ i : Fin q, i ∉ W ∧ Hit3 (fun j => (pathToDigits (pf j).path53).1) i r' hr' b' lf := by
            intro lf hlf
            have hnbad : childBlk b' lf ∉ B := fun hm => (Finset.mem_sdiff.mp hlf).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩)
            have hdir_lf := closedBlock_direct_of_not_child pf r' b' hcl_b' lf fun hr1' hch => by
              have heq : (⟨r'.val + 1, hr1'⟩ : Fin R_MID) = r := Fin.ext h_m1
              rw [heq] at hch
              exact hnbad (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hch⟩)
            obtain ⟨i, hi⟩ := hdir_lf
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, ?_, hi⟩
            intro hiW
            obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hiW
            have hr1_lt : r'.val + 1 < R_MID := by rw [h_m1]; exact r.isLt
            have hwa : Hit3 (fun j => (pathToDigits (pf j).path53).1) (w1 a) ⟨r'.val + 1, hr1_lt⟩ (by dsimp; omega)
                (allLeavesEmb 3 B hcard3 a).1 (allLeavesEmb 3 B hcard3 a).2 := by
              have heq : (⟨r'.val + 1, hr1_lt⟩ : Fin R_MID) = r := Fin.ext h_m1
              simpa only [heq] using hw1 a
            have hch_eq := direct_witness_disjoint_from_row_above hi hwa
            exact hnbad (hch_eq ▸ allLeavesEmb_mem hcard3 a)
          have hs_card : (Finset.univ \ childLeaves b' B : Finset (Fin 8)).card ≥ 5 := by
            rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]; omega
          exact hs_card.trans (Finset.card_le_card hsub)
        · -- `r + 2 = r'`: all 8 leaves of `b'` directly hit; at most 3 of their priors lie in `W` (those hitting `(r, blk, b'/8)` for `blk ∈ B`)!
          have hdir_all : ∀ lf : Fin 8, ∃ i : Fin q, Hit3 (fun j => (pathToDigits (pf j).path53).1) i r' hr' b' lf := by
            intro lf
            exact closedBlock_direct_of_not_child pf r' b' hcl_b' lf fun hr1' hch => by
              have hne : (⟨r'.val + 1, hr1'⟩ : Fin R_MID) ≠ r := fun h => by have := congrArg Fin.val h; dsimp at this; omega
              have hm : childBlk b' lf ∈ closedBlocksAt (List.ofFn pf) ⟨r'.val + 1, hr1'⟩ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hch⟩
              rw [hcl1' hr1' hne] at hm; exact Finset.notMem_empty _ hm
          let f : Fin 8 → Fin q := fun lf => (hdir_all lf).choose
          have hf : ∀ lf, Hit3 (fun j => (pathToDigits (pf j).path53).1) (f lf) r' hr' b' lf := fun lf => (hdir_all lf).choose_spec
          have hfinj : Function.Injective f := fun l1 l2 h => (hit3_inj_same_row (hf l1) (h ▸ hf l2)).2
          set hitInW : Finset (Fin 8) := Finset.univ.filter fun lf => f lf ∈ W
          -- Map each `lf ∈ hitInW` injectively into `B` via the `blk` of its `W`-witness (since `lf_w = b'/8` is forced)!
          have hcard_hit : hitInW.card ≤ 3 := by
            let toB : Fin 8 → Fin 64 := fun lf =>
              if h : f lf ∈ W then (allLeavesEmb 3 B hcard3 (Finset.mem_image.mp h).choose).1 else 0
            have hinjB : Set.InjOn toB (hitInW : Set (Fin 8)) := by
              intro l1 hl1 l2 hl2 heq
              have h1 : f l1 ∈ W := (Finset.mem_filter.mp hl1).2
              have h2 : f l2 ∈ W := (Finset.mem_filter.mp hl2).2
              dsimp only [toB] at heq; rw [dif_pos h1, dif_pos h2] at heq
              set a1 := (Finset.mem_image.mp h1).choose
              set a2 := (Finset.mem_image.mp h2).choose
              have ha1 : w1 a1 = f l1 := (Finset.mem_image.mp h1).choose_spec.2
              have ha2 : w1 a2 = f l2 := (Finset.mem_image.mp h2).choose_spec.2
              have hr2_lt : r.val + 2 < R_MID := by rw [h_p2]; exact r'.isLt
              have h1' : Hit3 (fun j => (pathToDigits (pf j).path53).1) (w1 a1) ⟨r.val + 2, hr2_lt⟩ (by dsimp; omega) b' l1 := by
                have he : (⟨r.val + 2, hr2_lt⟩ : Fin R_MID) = r' := Fin.ext h_p2
                simpa only [he, ha1] using hf l1
              have h2' : Hit3 (fun j => (pathToDigits (pf j).path53).1) (w1 a2) ⟨r.val + 2, hr2_lt⟩ (by dsimp; omega) b' l2 := by
                have he : (⟨r.val + 2, hr2_lt⟩ : Fin R_MID) = r' := Fin.ext h_p2
                simpa only [he, ha2] using hf l2
              have hlf1 := hit3_adj2_forces_leaf (hw1 a1) h1'
              have hlf2 := hit3_adj2_forces_leaf (hw1 a2) h2'
              have ha_eq : a1 = a2 := (allLeavesEmb 3 B hcard3).injective (Prod.ext heq (Fin.ext (hlf1.trans hlf2.symm)))
              exact hfinj (ha1.symm.trans ((congrArg w1 ha_eq).trans ha2))
            have hsubB : hitInW.image toB ⊆ B := Finset.image_subset_iff.mpr fun lf hlf => by
              have h1 : f lf ∈ W := (Finset.mem_filter.mp hlf).2
              dsimp only [toB]; rw [dif_pos h1]; exact allLeavesEmb_mem hcard3 _
            calc hitInW.card = (hitInW.image toB).card := (Finset.card_image_of_injOn hinjB).symm
              _ ≤ B.card := Finset.card_le_card hsubB
              _ = 3 := hcard3
          have hsub : Finset.univ \ hitInW ⊆ Finset.univ.filter fun lf : Fin 8 =>
              ∃ i : Fin q, i ∉ W ∧ Hit3 (fun j => (pathToDigits (pf j).path53).1) i r' hr' b' lf := by
            intro lf hlf
            have hn : f lf ∉ W := fun hm => (Finset.mem_sdiff.mp hlf).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩)
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, f lf, hn, hf lf⟩
          have hs_card : (Finset.univ \ hitInW : Finset (Fin 8)).card ≥ 5 := by
            rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]; omega
          exact hs_card.trans (Finset.card_le_card hsub)
      obtain ⟨L, _, hLsub, hLcard⟩ := exists_subset_card hgood
      let eL : Fin 5 ↪ Fin 64 × Fin 8 :=
        { toFun := fun j => (b', (finsetEmb L) (Fin.cast hLcard.symm j))
          inj' := fun a b hab => by dsimp only at hab; exact Fin.cast_injective _ ((finsetEmb L).injective (congrArg Prod.snd hab)) }
      have hdir2 : ∀ j : Fin 5, ∃ i : ↥(Finset.univ \ W : Finset (Fin q)),
          Hit3 (fun u => (pathToDigits (pf u).path53).1) i.1 r' hr' (eL j).1 (eL j).2 := by
        intro j
        have hlm : (eL j).2 ∈ L := finsetEmb_mem L _
        obtain ⟨i, hiW, hi⟩ := (Finset.mem_filter.mp (hLsub hlm)).2
        exact ⟨⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hiW⟩⟩, hi⟩
      let w2f : Fin 5 → ↥(Finset.univ \ W : Finset (Fin q)) := fun j => (hdir2 j).choose
      have hw2f : ∀ j, Hit3 (fun u => (pathToDigits (pf u).path53).1) (w2f j).1 r' hr' (eL j).1 (eL j).2 :=
        fun j => (hdir2 j).choose_spec
      have hw2_inj : Function.Injective w2f := fun a b hab => by
        have h := hit3_inj_same_row (hw2f a) (congrArg Subtype.val hab ▸ hw2f b)
        exact eL.injective (Prod.ext h.1 h.2)
      let w2 : Fin 5 ↪ ↥(Finset.univ \ W : Finset (Fin q)) := ⟨w2f, hw2_inj⟩
      have hmemS : (⟨((r, B), w1), ((r', (b', L)), w2)⟩ :
          Sigma fun x1 : (Fin R_MID × Finset (Fin 64)) × (Fin 24 ↪ Fin q) =>
            (Fin R_MID × (Fin 64 × Finset (Fin 8))) × (Fin 5 ↪ ↥(Finset.univ \ Finset.univ.image x1.2 : Finset (Fin q)))) ∈ S := by
        refine Finset.mem_sigma.mpr ⟨?_, ?_⟩
        · simp only [S1, B3, rowsPos, Finset.mem_product, Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_univ, true_and, and_true]
          exact ⟨hr, Finset.subset_univ _, hcard3⟩
        · simp only [nearRows, rowsPos, L5, Finset.mem_product, Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_univ, true_and, and_true]
          exact ⟨⟨hr', hnear⟩, Finset.subset_univ _, hLcard⟩
      refine ⟨⟨_, hmemS⟩, Finset.mem_attach _ _, ?_⟩
      dsimp only [spec]
      rw [BarSpec.hit_append]
      exact ⟨fun a => hw1 a, fun a => hw2f a⟩
    · refine (avgPi_exists_barSpec_le S.attach spec).trans ?_
      rw [Finset.card_attach, hp3_eq, hfNear_eq]
      by_cases hq24 : q ≥ 24
      · rw [if_pos hq24]
        have hcard_le : S.card ≤ (15 * 41664 * ∏ i ∈ Finset.range 24, (q - i)) *
            (3 * 64 * 56 * ∏ i ∈ Finset.range 5, (q - 24 - i)) := by
          have hW_card : ∀ x1 ∈ S1, (Finset.univ.image x1.2 : Finset (Fin q)).card = 24 := fun x1 _ => by
            rw [Finset.card_image_of_injective _ x1.2.injective, Finset.card_univ, Fintype.card_fin]
          have hS1_card : S1.card = 15 * 41664 * ∏ i ∈ Finset.range 24, (q - i) := by
            simp only [S1, B3, Finset.card_product, card_rowsPos, card_powersetCard_fin, Finset.card_univ,
              card_embedding_fin_fin]
            have hc : Nat.choose 64 3 = 41664 := by simp only [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial, Nat.factorial]; try norm_num
            rw [hc]
          rw [← hS1_card]
          refine card_sigma_le S1 _ _ fun x1 hx1 => ?_
          simp only [Finset.card_product, Finset.card_univ, card_embedding_sdiff, hW_card x1 hx1,
            L5, card_powersetCard_fin, Fintype.card_fin]
          have h56 : Nat.choose 8 5 = 56 := by simp only [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial, Nat.factorial]; try norm_num
          rw [h56]
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (hcard_near x1.1.1))
        have hfp24 := fallPow_mul_inv_le_exactFallPow (q := q) (k := 24) (by decide) (by omega)
        have hfp5 := fallPow_mul_inv_le_exactFallPow (q := q - 24) (k := 5) (by decide) (by omega)
        calc (S.card : ℚ) * ((512 : ℚ) ^ (24 + 5))⁻¹
            ≤ (((15 * 41664 * ∏ i ∈ Finset.range 24, (q - i)) * (3 * 64 * 56 * ∏ i ∈ Finset.range 5, (q - 24 - i)) : Nat) : ℚ) *
                ((512 : ℚ) ^ (24 + 5))⁻¹ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le) (by positivity)
          _ = (((15 * 41664 : Nat) : ℚ) * ((∏ i ∈ Finset.range 24, ((q - i : Nat) : ℚ)) * ((512 : ℚ) ^ 24)⁻¹)) *
              (((3 * 64 * 56 : Nat) : ℚ) * ((∏ i ∈ Finset.range 5, ((q - 24 - i : Nat) : ℚ)) * ((512 : ℚ) ^ 5)⁻¹)) := by
              rw [pow_add, mul_inv]; push_cast; ring
          _ ≤ (((15 * 41664 : Nat) : ℚ) * exactFallPow q 24 9) * (((3 * 64 * 56 : Nat) : ℚ) * exactFallPow (q - 24) 5 9) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hfp24 (by norm_num))
                (mul_le_mul_of_nonneg_left hfp5 (by norm_num)) (by positivity) (mul_nonneg (by norm_num) (exactFallPow_nonneg _ _ _))
      · -- `q < 24` ⇒ `Fin 24 ↪ Fin q` is empty ⇒ `S = ∅`!
        have hemp : S = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          rintro ⟨⟨_, w1⟩, _⟩ hm
          have := Fintype.card_le_of_injective w1 w1.injective
          simp only [Fintype.card_fin] at this; omega
        rw [hemp, Finset.card_empty, Nat.cast_zero, zero_mul, if_neg hq24, mul_zero]
  -- Combine `E_far` and `E_near` into `E_sr3_ext`!
  refine (ev_ind_mono_cfun hcov_ext).trans ?_
  have hcomb := ev_ind_or_le E_far E_near (mul_nonneg (mul_nonneg (qMulNat_nonneg _ (exactFallPow_nonneg _ _ _)) (qMulNat_nonneg _ (exactFallPow_nonneg _ _ _))) (qLfRat_nonneg q)) (by
    refine mul_nonneg (mul_nonneg (qMulNat_nonneg _ (exactFallPow_nonneg _ _ _)) ?_) (qLfRat_nonneg q)
    split_ifs; exact qMulNat_nonneg _ (exactFallPow_nonneg _ _ _); norm_num) hFar hNear
  refine hcomb.trans (ENNReal.ofReal_le_ofReal (Rat.cast_le.mpr ?_))
  refine (min_le_right _ _).trans_eq ?_
  rw [hfExt_eq]; ring

/-! ### 6. Subcase 4: `E_sr3_m1` (`m = 1` closed block at `rMax + 1` → `pSr3_1 * qLf`) -/

def E_sr3_m1 (P : List HMsgBody) : Prop :=
  ∃ (r : Fin R_MID) (hr1 : r.val + 1 < R_MID), 1 ≤ r.val ∧
    3 ≤ (closedBlocksAt P r).card ∧
    (closedBlocksAt P ⟨r.val + 1, hr1⟩).card = 1 ∧
    (∀ hr2 : r.val + 2 < R_MID, (closedBlocksAt P ⟨r.val + 2, hr2⟩).card ≤ 2)

theorem uc_sr3_m1_bound (q : Nat) (hq : q ≤ 84) :
    let pSr3_1 :=
      if q ≥ 6 then
        let inner := qAdd
          (qAdd (qMulNat 56    (exactFallPow (q - 6) 21 9))
                (qMulNat 1568  (exactFallPow (q - 6) 22 9)))
          (qAdd (qMulNat 12320 (exactFallPow (q - 6) 23 9))
                (qMulNat 27720 (exactFallPow (q - 6) 24 9)))
        qMulNat (14 * 64 * 28) (exactFallPow q 6 9) * inner
      else 0
    expectedValue (sampleList bodyDist q) (fun P => ind (E_sr3_m1 P) * cfun bodyDist bodyCoveredGT P) ≤
      ENNReal.ofReal ((pSr3_1 * qLfRat q : ℚ) : ℝ) := by
  classical
  intro pSr3_1
  -- Split by `t ∈ {3, 2, 1, 0}` = number of blocks in `B ⊆ closedBlocksAt P r` (`|B| = 3`) having `b1` as child!
  let E_t (t : Nat) : List HMsgBody → Prop := fun P =>
    ∃ (r : Fin R_MID) (hr1 : r.val + 1 < R_MID) (b1 : Fin 64) (B : Finset (Fin 64)),
      1 ≤ r.val ∧ B ⊆ closedBlocksAt P r ∧ B.card = 3 ∧
      closedBlocksAt P ⟨r.val + 1, hr1⟩ = {b1} ∧
      (∀ hr2 : r.val + 2 < R_MID, (closedBlocksAt P ⟨r.val + 2, hr2⟩).card ≤ 2) ∧
      (B ∩ parentBlks b1).card = t
  have hcov : ∀ P, E_sr3_m1 P → (E_t 3 P ∨ E_t 2 P) ∨ (E_t 1 P ∨ E_t 0 P) := by
    rintro P ⟨r, hr1, hr, h3, hm1, hm2⟩
    obtain ⟨b1, hb1⟩ := Finset.card_eq_one.mp hm1
    obtain ⟨B, _, hBsub, hBcard⟩ := exists_subset_card h3
    have hle : (B ∩ parentBlks b1).card ≤ 3 := (Finset.card_le_card Finset.inter_subset_left).trans (by omega)
    have hcases : (B ∩ parentBlks b1).card = 3 ∨ (B ∩ parentBlks b1).card = 2 ∨
        (B ∩ parentBlks b1).card = 1 ∨ (B ∩ parentBlks b1).card = 0 := by omega
    rcases hcases with h | h | h | h
    · exact Or.inl (Or.inl ⟨r, hr1, b1, B, hr, hBsub, hBcard, hb1, hm2, h⟩)
    · exact Or.inl (Or.inr ⟨r, hr1, b1, B, hr, hBsub, hBcard, hb1, hm2, h⟩)
    · exact Or.inr (Or.inl ⟨r, hr1, b1, B, hr, hBsub, hBcard, hb1, hm2, h⟩)
    · exact Or.inr (Or.inr ⟨r, hr1, b1, B, hr, hBsub, hBcard, hb1, hm2, h⟩)
  -- Uniform bound for each `t ≤ 3` (`c_t = C(8,t) * C(56, 3-t)`, `k_t = 24 - t` bars from `q - 6`)!
  have hEt : ∀ (t : Nat) (ht : t ≤ 3),
      let ct := Nat.choose 8 t * Nat.choose 56 (3 - t)
      let p_t : ℚ := if q ≥ 6 then
        qMulNat (14 * 64 * 28) (exactFallPow q 6 9) * qMulNat ct (exactFallPow (q - 6) (24 - t) 9) else 0
      expectedValue (sampleList bodyDist q) (fun P => ind (E_t t P) * cfun bodyDist bodyCoveredGT P) ≤
        ENNReal.ofReal ((p_t * qLfRat q : ℚ) : ℝ) := by
    intro t ht ct p_t
    let L6 : Finset (Finset (Fin 8)) := Finset.powersetCard 6 Finset.univ
    let S1 := (rowsInner ×ˢ ((Finset.univ : Finset (Fin 64)) ×ˢ L6)) ×ˢ (Finset.univ : Finset (Fin 6 ↪ Fin q))
    let Bset (b1 : Fin 64) : Finset (Finset (Fin 64)) :=
      (Finset.powersetCard t (parentBlks b1) ×ˢ Finset.powersetCard (3 - t) (Finset.univ \ parentBlks b1)).image
        fun p => p.1 ∪ p.2
    have hBset_card : ∀ b1 : Fin 64, (Bset b1).card ≤ ct := fun b1 => by
      calc (Bset b1).card
          ≤ (Finset.powersetCard t (parentBlks b1) ×ˢ Finset.powersetCard (3 - t) (Finset.univ \ parentBlks b1)).card :=
            Finset.card_image_le
        _ = ct := by
            rw [Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard,
                card_parentBlks, card_nonParentBlks]
    let nonChildPairs (b1 : Fin 64) (B : Finset (Fin 64)) : Finset (Fin 64 × Fin 8) :=
      (B ×ˢ (Finset.univ : Finset (Fin 8))).filter fun bl => childBlk bl.1 bl.2 ≠ b1
    have hnc_card : ∀ b1 B, B ∈ Bset b1 → 24 - t ≤ (nonChildPairs b1 B).card := by
      intro b1 B hB
      obtain ⟨⟨B1, B2⟩, hm, rfl⟩ := Finset.mem_image.mp hB
      have hB1 := Finset.mem_powersetCard.mp (Finset.mem_product.mp hm).1
      have hB2 := Finset.mem_powersetCard.mp (Finset.mem_product.mp hm).2
      have hdisj : Disjoint B1 B2 := Disjoint.mono hB1.1 hB2.1 disjoint_sdiff_self_right
      have hUcard : (B1 ∪ B2).card = 3 := by rw [Finset.card_union_of_disjoint hdisj, hB1.2, hB2.2]; omega
      -- Every `blk ∈ B1 ∪ B2` has at most 1 leaf `lf` with `childBlk blk lf = b1`, and `blk ∈ B2` has 0!
      let badPairs := ((B1 ∪ B2) ×ˢ (Finset.univ : Finset (Fin 8))).filter fun bl => childBlk bl.1 bl.2 = b1
      have hbad_sub : badPairs ⊆ B1.image fun blk => (blk, ⟨b1.val % 8, Nat.mod_lt _ (by decide)⟩) := by
        intro ⟨blk, lf⟩ hbl
        have hf := Finset.mem_filter.mp hbl
        have hblk := (Finset.mem_product.mp hf.1).1
        have hch := congrArg Fin.val hf.2; dsimp [childBlk] at hch
        have hpar : blk ∈ parentBlks b1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
        have hB1m : blk ∈ B1 := (Finset.mem_union.mp hblk).resolve_right fun h2 =>
          (Finset.mem_sdiff.mp (hB2.1 h2)).2 hpar
        exact Finset.mem_image.mpr ⟨blk, hB1m, Prod.ext rfl (Fin.ext (by dsimp; omega))⟩
      have hbad_le : badPairs.card ≤ t := (Finset.card_le_card hbad_sub).trans (Finset.card_image_le.trans (le_of_eq hB1.2))
      have hpart : (nonChildPairs b1 (B1 ∪ B2)).card + badPairs.card = 24 := by
        rw [add_comm]
        exact (Finset.card_filter_add_card_filter_not (s := (B1 ∪ B2) ×ˢ (Finset.univ : Finset (Fin 8)))
          (p := fun bl : Fin 64 × Fin 8 => childBlk bl.1 bl.2 = b1)).trans
          (by rw [Finset.card_product, hUcard, Finset.card_univ, Fintype.card_fin])
      dsimp only; omega
    let S := S1.sigma fun x1 =>
      let W : Finset (Fin q) := Finset.univ.image x1.2
      Bset x1.1.2.1 ×ˢ (Finset.univ : Finset (Fin (24 - t) ↪ ↥(Finset.univ \ W : Finset (Fin q))))
    let spec : S → BarSpec q (6 + (24 - t)) := fun ⟨⟨x1, x2⟩, hmem⟩ =>
      have hx1m := (Finset.mem_sigma.mp hmem).1
      have hx2m := (Finset.mem_sigma.mp hmem).2
      have hr := (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_product.mp hx1m).1).1).2
      have hL6 := (Finset.mem_powersetCard.mp (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_product.mp hx1m).1).2).2).2
      have hBm := (Finset.mem_product.mp hx2m).1
      let eL : Fin 6 ↪ Fin 64 × Fin 8 :=
        { toFun := fun j => (x1.1.2.1, (finsetEmb x1.1.2.2) (Fin.cast hL6.symm j))
          inj' := fun a b hab => by dsimp only at hab; exact Fin.cast_injective _ ((finsetEmb x1.1.2.2).injective (congrArg Prod.snd hab)) }
      let bTop := BarSpec.singleRow ⟨x1.1.1.val + 1, hr.2⟩ (by dsimp; omega) eL x1.2
      let eB := takePairsEmb (nonChildPairs x1.1.2.1 x2.1) (hnc_card x1.1.2.1 x2.1 hBm)
      let bBot := BarSpec.singleRow x1.1.1 hr.1 eB (x2.2.trans (Function.Embedding.subtype _))
      bTop.append bBot
        (fun a b => Or.inl (fun heq => by
          have hm := (x2.2 b).2
          exact (Finset.mem_sdiff.mp hm).2 (Finset.mem_image.mpr ⟨a, Finset.mem_univ _, heq⟩)))
        (fun _ _ hr_eq _ => by
          have hv := congrArg Fin.val hr_eq; dsimp [bTop, bBot, BarSpec.singleRow] at hv; omega)
    refine ev_ind_cfun_le_mul_qLf_digits (E_t t) (fun g => ∃ x ∈ S.attach, (spec x).hit g)
      (by dsimp [p_t]; split_ifs; exact mul_nonneg (qMulNat_nonneg _ (exactFallPow_nonneg _ _ _)) (qMulNat_nonneg _ (exactFallPow_nonneg _ _ _)); norm_num) ?_ ?_
    · rintro pf ⟨r, hr1, b1, B, hr, hBsub, hBcard, hb1, hm2, ht_eq⟩
      -- Extract `6` direct-hit leaves of `(r + 1, b1)`!
      set C2 : Finset (Fin 64) := if h : r.val + 2 < R_MID then closedBlocksAt (List.ofFn pf) ⟨r.val + 2, h⟩ else ∅
      have hC2_le : C2.card ≤ 2 := by dsimp [C2]; split_ifs with h; exact hm2 h; simp
      have hcl_b1 : ClosedBlock (List.ofFn pf) ⟨r.val + 1, hr1⟩ b1 := by
        have hm : b1 ∈ closedBlocksAt (List.ofFn pf) ⟨r.val + 1, hr1⟩ := by rw [hb1]; simp
        exact (Finset.mem_filter.mp hm).2
      have hdir_b1_card : (Finset.univ \ childLeaves b1 C2 : Finset (Fin 8)).card ≥ 6 := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
        have := (card_childLeaves_le b1 C2).trans hC2_le; omega
      obtain ⟨L, _, hLsub, hLcard⟩ := exists_subset_card hdir_b1_card
      let eL : Fin 6 ↪ Fin 64 × Fin 8 :=
        { toFun := fun j => (b1, (finsetEmb L) (Fin.cast hLcard.symm j))
          inj' := fun a b hab => by dsimp only at hab; exact Fin.cast_injective _ ((finsetEmb L).injective (congrArg Prod.snd hab)) }
      have hdir1 : ∀ j : Fin 6, ∃ i : Fin q, Hit3 (fun u => (pathToDigits (pf u).path53).1) i ⟨r.val + 1, hr1⟩ (by dsimp; omega) (eL j).1 (eL j).2 := by
        intro j
        have hlm : (eL j).2 ∉ childLeaves b1 C2 := (Finset.mem_sdiff.mp (hLsub (finsetEmb_mem L _))).2
        exact closedBlock_direct_of_not_child pf ⟨r.val + 1, hr1⟩ b1 hcl_b1 (eL j).2 fun hr2 hch => by
          apply hlm; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          dsimp [C2]; rw [dif_pos hr2]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hch⟩
      obtain ⟨w1, hw1⟩ := closedBlocks_direct_embedding pf ⟨r.val + 1, hr1⟩ (by dsimp; omega) eL hdir1
      set W : Finset (Fin q) := Finset.univ.image w1
      -- Show `B ∈ Bset b1`!
      have hBm : B ∈ Bset b1 := by
        refine Finset.mem_image.mpr ⟨(B ∩ parentBlks b1, B \ parentBlks b1), Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
        · exact Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, ht_eq⟩
        · refine Finset.mem_powersetCard.mpr ⟨fun x hx => Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hx).2⟩, ?_⟩
          dsimp only; have hu := Finset.card_inter_add_card_sdiff B (parentBlks b1); omega
        · ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
      -- Extract `24 - t` direct-hit witnesses from `nonChildPairs b1 B`, all disjoint from `W`!
      let eB := takePairsEmb (nonChildPairs b1 B) (hnc_card b1 B hBm)
      have hdir2 : ∀ j : Fin (24 - t), ∃ i : ↥(Finset.univ \ W : Finset (Fin q)),
          Hit3 (fun u => (pathToDigits (pf u).path53).1) i.1 r hr (eB j).1 (eB j).2 := by
        intro j
        have hpm := Finset.mem_filter.mp (takePairsEmb_mem (hnc_card b1 B hBm) j)
        have hblkB : (eB j).1 ∈ B := (Finset.mem_product.mp hpm.1).1
        have hcl : ClosedBlock (List.ofFn pf) r (eB j).1 := (Finset.mem_filter.mp (hBsub hblkB)).2
        obtain ⟨i, hi⟩ := closedBlock_direct_of_not_child pf r (eB j).1 hcl (eB j).2 fun hr1' hch => by
          have hm : childBlk (eB j).1 (eB j).2 ∈ closedBlocksAt (List.ofFn pf) ⟨r.val + 1, hr1'⟩ :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hch⟩
          have heq : (⟨r.val + 1, hr1'⟩ : Fin R_MID) = ⟨r.val + 1, hr1⟩ := Fin.ext rfl
          rw [heq, hb1, Finset.mem_singleton] at hm
          exact hpm.2 hm
        refine ⟨⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hiW => ?_⟩⟩, hi⟩
        obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hiW
        exact hpm.2 (direct_witness_disjoint_from_row_above hi (hw1 a))
      let w2f : Fin (24 - t) → ↥(Finset.univ \ W : Finset (Fin q)) := fun j => (hdir2 j).choose
      have hw2f : ∀ j, Hit3 (fun u => (pathToDigits (pf u).path53).1) (w2f j).1 r hr (eB j).1 (eB j).2 :=
        fun j => (hdir2 j).choose_spec
      have hw2_inj : Function.Injective w2f := fun a b hab => by
        have h := hit3_inj_same_row (hw2f a) (congrArg Subtype.val hab ▸ hw2f b)
        exact eB.injective (Prod.ext h.1 h.2)
      let w2 : Fin (24 - t) ↪ ↥(Finset.univ \ W : Finset (Fin q)) := ⟨w2f, hw2_inj⟩
      have hmemS : (⟨((r, (b1, L)), w1), (B, w2)⟩ : Sigma _) ∈ S := by
        refine Finset.mem_sigma.mpr ⟨?_, ?_⟩
        · exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr, hr1⟩,
            Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hLcard⟩⟩⟩, Finset.mem_univ _⟩
        · exact Finset.mem_product.mpr ⟨hBm, Finset.mem_univ _⟩
      refine ⟨⟨_, hmemS⟩, Finset.mem_attach _ _, ?_⟩
      dsimp only [spec]; rw [BarSpec.hit_append]
      exact ⟨fun a => hw1 a, fun a => hw2f a⟩
    · refine (avgPi_exists_barSpec_le S.attach spec).trans ?_
      rw [Finset.card_attach]
      dsimp only [p_t]
      by_cases hq6 : q ≥ 6
      · rw [if_pos hq6]
        have hS1_card : S1.card = 14 * 64 * 28 * ∏ i ∈ Finset.range 6, (q - i) := by
          simp only [S1, L6, Finset.card_product, card_rowsInner, card_powersetCard_fin, Finset.card_univ,
            card_embedding_fin_fin, Fintype.card_fin]
          have h28 : Nat.choose 8 6 = 28 := by simp only [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial, Nat.factorial]; try norm_num
          rw [h28]
        have hcard_le : S.card ≤ (14 * 64 * 28 * ∏ i ∈ Finset.range 6, (q - i)) *
            (ct * ∏ i ∈ Finset.range (24 - t), (q - 6 - i)) := by
          rw [← hS1_card]
          refine card_sigma_le S1 _ _ fun x1 _ => ?_
          have hW : (Finset.univ.image x1.2 : Finset (Fin q)).card = 6 := by
            rw [Finset.card_image_of_injective _ x1.2.injective, Finset.card_univ, Fintype.card_fin]
          rw [Finset.card_product, Finset.card_univ, card_embedding_sdiff, hW]
          exact Nat.mul_le_mul_right _ (hBset_card x1.1.2.1)
        have hfp6 := fallPow_mul_inv_le_exactFallPow (q := q) (k := 6) (by decide) (by omega)
        have hfp2 := fallPow_mul_inv_le_exactFallPow (q := q - 6) (k := 24 - t) (by omega) (by omega)
        have hle1_a : ((14 * 64 * 28 : Nat) : ℚ) * exactFallPow q 6 9 ≤ 1 :=
          mul_exactFallPow_le_of_q_le hq (by norm_num)
        have hle1_b : (ct : ℚ) * exactFallPow (q - 6) (24 - t) 9 ≤ 1 := by
          have hct_le : ct ≤ 27720 := by
            have hgen : ∀ k ≤ 3, Nat.choose 8 k * Nat.choose 56 (3 - k) ≤ 27720 := by
              intro k hk; interval_cases k <;> (simp only [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial, Nat.factorial]; try norm_num)
            exact hgen t ht
          have hk_ge : 21 ≤ 24 - t := by omega
          calc (ct : ℚ) * exactFallPow (q - 6) (24 - t) 9
              ≤ (27720 : ℚ) * ((78 : ℚ) / 512) ^ (24 - t) := by
                refine mul_le_mul (by exact_mod_cast hct_le) (exactFallPow_le_pow_div.trans
                  (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right (by exact_mod_cast (show q - 6 ≤ 78 by omega)) (by norm_num)) _))
                  (exactFallPow_nonneg _ _ _) (by norm_num)
            _ ≤ (27720 : ℚ) * ((78 : ℚ) / 512) ^ 21 := by
                refine mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) hk_ge) (by norm_num)
            _ ≤ 1 := by norm_num
        rw [qMulNat_eq_mul_of_le_one hle1_a, qMulNat_eq_mul_of_le_one hle1_b]
        calc (S.card : ℚ) * ((512 : ℚ) ^ (6 + (24 - t)))⁻¹
            ≤ (((14 * 64 * 28 * ∏ i ∈ Finset.range 6, (q - i)) * (ct * ∏ i ∈ Finset.range (24 - t), (q - 6 - i)) : Nat) : ℚ) *
                ((512 : ℚ) ^ (6 + (24 - t)))⁻¹ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le) (by positivity)
          _ = (((14 * 64 * 28 : Nat) : ℚ) * ((∏ i ∈ Finset.range 6, ((q - i : Nat) : ℚ)) * ((512 : ℚ) ^ 6)⁻¹)) *
              ((ct : ℚ) * ((∏ i ∈ Finset.range (24 - t), ((q - 6 - i : Nat) : ℚ)) * ((512 : ℚ) ^ (24 - t))⁻¹)) := by
              rw [pow_add, mul_inv]; push_cast; ring
          _ ≤ (((14 * 64 * 28 : Nat) : ℚ) * exactFallPow q 6 9) * ((ct : ℚ) * exactFallPow (q - 6) (24 - t) 9) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hfp6 (by norm_num))
                (mul_le_mul_of_nonneg_left hfp2 (by positivity)) (by positivity) (mul_nonneg (by norm_num) (exactFallPow_nonneg _ _ _))
      · have hemp : S = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          rintro ⟨⟨_, w1⟩, _⟩ hm
          have := Fintype.card_le_of_injective w1 w1.injective
          simp only [Fintype.card_fin] at this; omega
        rw [hemp, Finset.card_empty, Nat.cast_zero, zero_mul, if_neg hq6]
  -- Combine `t = 3, 2, 1, 0` into `pSr3_1 * qLf`!
  refine (ev_ind_mono_cfun hcov).trans ?_
  have h3 := hEt 3 (by omega)
  have h2 := hEt 2 (by omega)
  have h1 := hEt 1 (by omega)
  have h0 := hEt 0 (by omega)
  have hc3 : Nat.choose 8 3 * Nat.choose 56 0 = 56 := by simp only [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial, Nat.factorial]; try norm_num
  have hc2 : Nat.choose 8 2 * Nat.choose 56 1 = 1568 := by simp only [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial, Nat.factorial]; try norm_num
  have hc1 : Nat.choose 8 1 * Nat.choose 56 2 = 12320 := by simp only [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial, Nat.factorial]; try norm_num
  have hc0 : Nat.choose 8 0 * Nat.choose 56 3 = 27720 := by simp only [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial, Nat.factorial]; try norm_num
  simp only [hc3, hc2, hc1, hc0] at h3 h2 h1 h0
  by_cases hq6 : q ≥ 6
  · simp only [hq6, ↓reduceIte] at h3 h2 h1 h0 ⊢
    have hnn : ∀ c k, 0 ≤ qMulNat (14 * 64 * 28) (exactFallPow q 6 9) * qMulNat c (exactFallPow (q - 6) k 9) * qLfRat q :=
      fun c k => mul_nonneg (mul_nonneg (qMulNat_nonneg _ (exactFallPow_nonneg _ _ _)) (qMulNat_nonneg _ (exactFallPow_nonneg _ _ _))) (qLfRat_nonneg q)
    have h32 := ev_ind_or_le (E_t 3) (E_t 2) (hnn 56 21) (hnn 1568 22) h3 h2
    have h10 := ev_ind_or_le (E_t 1) (E_t 0) (hnn 12320 23) (hnn 27720 24) h1 h0
    have hall := ev_ind_or_le _ _ (qAdd_nonneg (hnn 56 21) (hnn 1568 22)) (qAdd_nonneg (hnn 12320 23) (hnn 27720 24)) h32 h10
    refine hall.trans (ENNReal.ofReal_le_ofReal (Rat.cast_le.mpr ?_))
    -- Each of the 4 `qMulNat c (exactFallPow (q - 6) k 9)` terms is `< 1/10`, so all inner `qAdd`s equal `+`!
    have hsmall : ∀ c k, c ≤ 27720 → 21 ≤ k → qMulNat c (exactFallPow (q - 6) k 9) ≤ 1 / 4 := fun c k hc hk => by
      refine (min_le_right _ _).trans ?_
      calc (c : ℚ) * exactFallPow (q - 6) k 9
          ≤ (27720 : ℚ) * ((78 : ℚ) / 512) ^ k := mul_le_mul (by exact_mod_cast hc)
            (exactFallPow_le_pow_div.trans (pow_le_pow_left₀ (by positivity)
              (div_le_div_of_nonneg_right (by exact_mod_cast (show q - 6 ≤ 78 by omega)) (by norm_num)) _))
            (exactFallPow_nonneg _ _ _) (by norm_num)
        _ ≤ (27720 : ℚ) * ((78 : ℚ) / 512) ^ 21 := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) hk) (by norm_num)
        _ ≤ 1 / 4 := by norm_num
    have hs1 := hsmall 56 21 (by omega) (by omega)
    have hs2 := hsmall 1568 22 (by omega) (by omega)
    have hs3 := hsmall 12320 23 (by omega) (by omega)
    have hs4 := hsmall 27720 24 (by omega) (by omega)
    have hq12 : qAdd (qMulNat 56 (exactFallPow (q - 6) 21 9)) (qMulNat 1568 (exactFallPow (q - 6) 22 9)) =
        qMulNat 56 (exactFallPow (q - 6) 21 9) + qMulNat 1568 (exactFallPow (q - 6) 22 9) :=
      qAdd_eq_add_of_le_one (by linarith)
    have hq34 : qAdd (qMulNat 12320 (exactFallPow (q - 6) 23 9)) (qMulNat 27720 (exactFallPow (q - 6) 24 9)) =
        qMulNat 12320 (exactFallPow (q - 6) 23 9) + qMulNat 27720 (exactFallPow (q - 6) 24 9) :=
      qAdd_eq_add_of_le_one (by linarith)
    have hqall : qAdd (qAdd (qMulNat 56 (exactFallPow (q - 6) 21 9)) (qMulNat 1568 (exactFallPow (q - 6) 22 9)))
                      (qAdd (qMulNat 12320 (exactFallPow (q - 6) 23 9)) (qMulNat 27720 (exactFallPow (q - 6) 24 9))) =
        (qMulNat 56 (exactFallPow (q - 6) 21 9) + qMulNat 1568 (exactFallPow (q - 6) 22 9)) +
        (qMulNat 12320 (exactFallPow (q - 6) 23 9) + qMulNat 27720 (exactFallPow (q - 6) 24 9)) := by
      rw [hq12, hq34]; exact qAdd_eq_add_of_le_one (by linarith)
    dsimp only [pSr3_1]; rw [if_pos hq6, hqall]
    refine (min_le_right _ _).trans ?_
    have ha := min_le_right (1 : ℚ) (qMulNat (14 * 64 * 28) (exactFallPow q 6 9) * qMulNat 56 (exactFallPow (q - 6) 21 9) * qLfRat q +
      qMulNat (14 * 64 * 28) (exactFallPow q 6 9) * qMulNat 1568 (exactFallPow (q - 6) 22 9) * qLfRat q)
    have hb := min_le_right (1 : ℚ) (qMulNat (14 * 64 * 28) (exactFallPow q 6 9) * qMulNat 12320 (exactFallPow (q - 6) 23 9) * qLfRat q +
      qMulNat (14 * 64 * 28) (exactFallPow q 6 9) * qMulNat 27720 (exactFallPow (q - 6) 24 9) * qLfRat q)
    unfold qAdd; linarith
  · simp only [hq6, ↓reduceIte, zero_mul] at h3 h2 h1 h0 ⊢
    have h32 := ev_ind_or_le (E_t 3) (E_t 2) le_rfl le_rfl h3 h2
    have h10 := ev_ind_or_le (E_t 1) (E_t 0) le_rfl le_rfl h1 h0
    have hall := ev_ind_or_le _ _ (qAdd_nonneg le_rfl le_rfl) (qAdd_nonneg le_rfl le_rfl) h32 h10
    simpa [pSr3_1, hq6, qAdd] using hall

/-! ### 7. Subcase 5: `E_sr3_m2` (`m = 2` closed blocks at `rMax + 1` → `pSr3_2 * qLf`) -/

def E_sr3_m2 (P : List HMsgBody) : Prop :=
  ∃ (r : Fin R_MID) (hr1 : r.val + 1 < R_MID), 1 ≤ r.val ∧
    3 ≤ (closedBlocksAt P r).card ∧
    (closedBlocksAt P ⟨r.val + 1, hr1⟩).card = 2 ∧
    (∀ hr2 : r.val + 2 < R_MID, (closedBlocksAt P ⟨r.val + 2, hr2⟩).card ≤ 2)

private def nonChildPairsM2 (C B : Finset (Fin 64)) : Finset (Fin 64 × Fin 8) :=
  (B ×ˢ (Finset.univ : Finset (Fin 8))).filter fun bl => childBlk bl.1 bl.2 ∉ C

private theorem card_nonChildPairsM2_ge (C B : Finset (Fin 64)) (hC : C.card = 2) (hB : B.card = 3) :
    18 ≤ (nonChildPairsM2 C B).card := by
  have hcard_eq : (nonChildPairsM2 C B).card = ∑ blk ∈ B, (Finset.univ \ childLeaves blk C : Finset (Fin 8)).card := by
    have hbi : nonChildPairsM2 C B = B.biUnion fun blk => (Finset.univ \ childLeaves blk C).image (fun lf => (blk, lf)) := by
      ext ⟨blk, lf⟩
      simp only [nonChildPairsM2, childLeaves, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true,
        Finset.mem_biUnion, Finset.mem_image, Finset.mem_sdiff, Prod.mk.injEq]
      constructor
      · rintro ⟨hblk, hnc⟩; exact ⟨blk, hblk, lf, ⟨trivial, fun h => hnc h.2⟩, rfl, rfl⟩
      · rintro ⟨blk', hblk', lf', ⟨_, hnc⟩, rfl, rfl⟩; exact ⟨hblk', fun h => hnc ⟨trivial, h⟩⟩
    rw [hbi, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun blk _ => Finset.card_image_of_injective _ fun a b h => congrArg Prod.snd h
    · intro a _ b _ hab
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]; intro p hp1 hp2
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hp1
      obtain ⟨_, _, heq⟩ := Finset.mem_image.mp hp2
      exact hab (congrArg Prod.fst heq).symm
  rw [hcard_eq]
  calc 18 = ∑ _blk ∈ B, 6 := by rw [Finset.sum_const, hB]; rfl
    _ ≤ ∑ blk ∈ B, (Finset.univ \ childLeaves blk C : Finset (Fin 8)).card := by
        refine Finset.sum_le_sum fun blk _ => ?_
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
        have := (card_childLeaves_le blk C).trans (le_of_eq hC); omega

private noncomputable def topPairsM2 (C : Finset (Fin 64)) (hC : C.card = 2)
    (L1 L2 : Finset (Fin 8)) (hL1 : L1.card = 6) (hL2 : L2.card = 6) : Fin 12 ↪ Fin 64 × Fin 8 :=
  let b0 := finsetEmb C (Fin.cast hC.symm ⟨0, by decide⟩)
  let b1 := finsetEmb C (Fin.cast hC.symm ⟨1, by decide⟩)
  have hne : b0 ≠ b1 := fun h => by
    have := (finsetEmb C).injective h
    have := Fin.cast_injective hC.symm this
    exact absurd (congrArg Fin.val this) (by decide)
  { toFun := fun j =>
      if h : j.val < 6 then (b0, finsetEmb L1 (Fin.cast hL1.symm ⟨j.val, h⟩))
      else (b1, finsetEmb L2 (Fin.cast hL2.symm ⟨j.val - 6, by omega⟩))
    inj' := fun a b hab => by
      dsimp only at hab
      by_cases ha : a.val < 6 <;> by_cases hb : b.val < 6
      · simp only [ha, hb, ↓reduceDIte, Prod.mk.injEq] at hab
        have := Fin.cast_injective hL1.symm ((finsetEmb L1).injective hab.2)
        exact Fin.ext (by simpa using congrArg Fin.val this)
      · simp only [ha, hb, ↓reduceDIte, Prod.mk.injEq] at hab; exact absurd hab.1 hne
      · simp only [ha, hb, ↓reduceDIte, Prod.mk.injEq] at hab; exact absurd hab.1.symm hne
      · simp only [ha, hb, ↓reduceDIte, Prod.mk.injEq] at hab
        have := Fin.cast_injective hL2.symm ((finsetEmb L2).injective hab.2)
        have hv := congrArg Fin.val this; dsimp at hv; exact Fin.ext (by omega) }

private theorem topPairsM2_apply (C : Finset (Fin 64)) (hC : C.card = 2)
    (L1 L2 : Finset (Fin 8)) (hL1 : L1.card = 6) (hL2 : L2.card = 6) (j : Fin 12) :
    topPairsM2 C hC L1 L2 hL1 hL2 j =
      if h : j.val < 6 then (finsetEmb C (Fin.cast hC.symm ⟨0, by decide⟩), finsetEmb L1 (Fin.cast hL1.symm ⟨j.val, h⟩))
      else (finsetEmb C (Fin.cast hC.symm ⟨1, by decide⟩), finsetEmb L2 (Fin.cast hL2.symm ⟨j.val - 6, by omega⟩)) := rfl

private def m2_C2set : Finset (Finset (Fin 64)) := Finset.powersetCard 2 Finset.univ
private def m2_B3set : Finset (Finset (Fin 64)) := Finset.powersetCard 3 Finset.univ
private def m2_L6 : Finset (Finset (Fin 8)) := Finset.powersetCard 6 Finset.univ

private abbrev M2X1 (q : Nat) :=
  (Fin R_MID × (Finset (Fin 64) × (Finset (Fin 8) × Finset (Fin 8)))) × (Fin 12 ↪ Fin q)

private abbrev M2Fiber (q : Nat) (x1 : M2X1 q) :=
  Finset (Fin 64) × (Fin 18 ↪ ↥(Finset.univ \ Finset.univ.image x1.2 : Finset (Fin q)))

private noncomputable def m2_S1 (q : Nat) : Finset (M2X1 q) :=
  (rowsInner ×ˢ (m2_C2set ×ˢ (m2_L6 ×ˢ m2_L6))) ×ˢ Finset.univ

private noncomputable def m2_S (q : Nat) : Finset (Sigma (M2Fiber q)) :=
  (m2_S1 q).sigma fun _x1 => m2_B3set ×ˢ Finset.univ

private noncomputable def m2_dummyPairs12 : Fin 12 ↪ Fin 64 × Fin 8 :=
  takePairsEmb Finset.univ (by rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; omega)

private noncomputable def m2_dummyPairs18 : Fin 18 ↪ Fin 64 × Fin 8 :=
  takePairsEmb Finset.univ (by rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; omega)

private noncomputable def m2_spec (q : Nat) (x : Sigma (M2Fiber q)) : BarSpec q (12 + 18) :=
  let x1 := x.1
  let x2 := x.2
  if h : 1 ≤ x1.1.1.val ∧ x1.1.1.val + 1 < R_MID ∧
         x1.1.2.1.card = 2 ∧ x1.1.2.2.1.card = 6 ∧ x1.1.2.2.2.card = 6 ∧ x2.1.card = 3 then
    let bTop := BarSpec.singleRow ⟨x1.1.1.val + 1, h.2.1⟩ (by dsimp; omega)
      (topPairsM2 x1.1.2.1 h.2.2.1 x1.1.2.2.1 x1.1.2.2.2 h.2.2.2.1 h.2.2.2.2.1) x1.2
    let eB := takePairsEmb (nonChildPairsM2 x1.1.2.1 x2.1) (card_nonChildPairsM2_ge x1.1.2.1 x2.1 h.2.2.1 h.2.2.2.2.2)
    let bBot := BarSpec.singleRow x1.1.1 h.1 eB (x2.2.trans (Function.Embedding.subtype _))
    bTop.append bBot
      (fun a b => Or.inl (fun heq => by
        have hm := (x2.2 b).2
        exact (Finset.mem_sdiff.mp hm).2 (Finset.mem_image.mpr ⟨a, Finset.mem_univ _, heq⟩)))
      (fun _ _ hr_eq _ => by
        have hv := congrArg Fin.val hr_eq; dsimp [bTop, bBot, BarSpec.singleRow] at hv; omega)
  else
    let bTop := BarSpec.singleRow ⟨2, by unfold R_MID; decide⟩ (by decide) m2_dummyPairs12 x1.2
    let bBot := BarSpec.singleRow ⟨1, by unfold R_MID; decide⟩ (by decide) m2_dummyPairs18 (x2.2.trans (Function.Embedding.subtype _))
    bTop.append bBot
      (fun a b => Or.inl (fun heq => by
        have hm := (x2.2 b).2
        exact (Finset.mem_sdiff.mp hm).2 (Finset.mem_image.mpr ⟨a, Finset.mem_univ _, heq⟩)))
      (fun _ _ hr_eq _ => by
        have hv := congrArg Fin.val hr_eq; dsimp [bTop, bBot, BarSpec.singleRow] at hv; omega)

private theorem m2_spec_hit {q : Nat} (g : Fin 17 × Fin q → Fin 8)
    (r : Fin R_MID) (hr1 : r.val + 1 < R_MID) (hr : 1 ≤ r.val)
    (C : Finset (Fin 64)) (hC : C.card = 2)
    (L1 L2 : Finset (Fin 8)) (hL1 : L1.card = 6) (hL2 : L2.card = 6)
    (w1 : Fin 12 ↪ Fin q) (B : Finset (Fin 64)) (hB : B.card = 3)
    (w2 : Fin 18 ↪ ↥(Finset.univ \ Finset.univ.image w1 : Finset (Fin q)))
    (hw1 : ∀ a : Fin 12, Hit3Grid g ⟨r.val + 1, hr1⟩ (by dsimp; omega) (w1 a)
      (topPairsM2 C hC L1 L2 hL1 hL2 a).1 (topPairsM2 C hC L1 L2 hL1 hL2 a).2)
    (hw2 : ∀ a : Fin 18, Hit3Grid g r hr (w2 a).1
      (takePairsEmb (nonChildPairsM2 C B) (card_nonChildPairsM2_ge C B hC hB) a).1
      (takePairsEmb (nonChildPairsM2 C B) (card_nonChildPairsM2_ge C B hC hB) a).2) :
    (m2_spec q (⟨((r, (C, (L1, L2))), w1), (B, w2)⟩ : Sigma (M2Fiber q))).hit g := by
  have hcond : 1 ≤ r.val ∧ r.val + 1 < R_MID ∧ C.card = 2 ∧ L1.card = 6 ∧ L2.card = 6 ∧ B.card = 3 :=
    ⟨hr, hr1, hC, hL1, hL2, hB⟩
  have hsp : m2_spec q (⟨((r, (C, (L1, L2))), w1), (B, w2)⟩ : Sigma (M2Fiber q)) = _ := dif_pos hcond
  rw [hsp, BarSpec.hit_append]
  exact ⟨hw1, hw2⟩

theorem uc_sr3_m2_bound (q : Nat) (hq : q ≤ 84) :
    let pSr3_2 :=
      if q ≥ 12 then
        qMulNat (14 * 2016 * 784) (exactFallPow q 12 9) *
          qMulNat 41664 (exactFallPow (q - 12) 18 9)
      else 0
    expectedValue (sampleList bodyDist q) (fun P => ind (E_sr3_m2 P) * cfun bodyDist bodyCoveredGT P) ≤
      ENNReal.ofReal ((pSr3_2 * qLfRat q : ℚ) : ℝ) := by
  classical
  intro pSr3_2
  let S := m2_S q
  let spec := m2_spec q
  refine ev_ind_cfun_le_mul_qLf_digits E_sr3_m2 (fun g => ∃ x ∈ S, (spec x).hit g)
    (by dsimp [pSr3_2]; split_ifs; exact mul_nonneg (qMulNat_nonneg _ (exactFallPow_nonneg _ _ _)) (qMulNat_nonneg _ (exactFallPow_nonneg _ _ _)); norm_num) ?_ ?_
  · rintro pf ⟨r, hr1, hr, h3, hm2_c, hm2_up⟩
    set C := closedBlocksAt (List.ofFn pf) ⟨r.val + 1, hr1⟩
    set C2 : Finset (Fin 64) := if h : r.val + 2 < R_MID then closedBlocksAt (List.ofFn pf) ⟨r.val + 2, h⟩ else ∅
    have hC2_le : C2.card ≤ 2 := by dsimp [C2]; split_ifs with h; exact hm2_up h; simp
    let b0 := finsetEmb C (Fin.cast hm2_c.symm ⟨0, by decide⟩)
    let b1 := finsetEmb C (Fin.cast hm2_c.symm ⟨1, by decide⟩)
    have hgood : ∀ b ∈ C, (Finset.univ \ childLeaves b C2 : Finset (Fin 8)).card ≥ 6 := fun b _ => by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
      have := (card_childLeaves_le b C2).trans hC2_le; omega
    obtain ⟨L1, _, hL1sub, hL1card⟩ := exists_subset_card (hgood b0 (finsetEmb_mem C _))
    obtain ⟨L2, _, hL2sub, hL2card⟩ := exists_subset_card (hgood b1 (finsetEmb_mem C _))
    let eTop := topPairsM2 C hm2_c L1 L2 hL1card hL2card
    have hdir1 : ∀ j : Fin 12, ∃ i : Fin q,
        Hit3 (fun u => (pathToDigits (pf u).path53).1) i ⟨r.val + 1, hr1⟩ (by dsimp; omega) (eTop j).1 (eTop j).2 := by
      intro j
      rw [show eTop j = _ from topPairsM2_apply C hm2_c L1 L2 hL1card hL2card j]
      by_cases hj : j.val < 6
      · simp only [hj, ↓reduceDIte]
        have hcl : ClosedBlock (List.ofFn pf) ⟨r.val + 1, hr1⟩ b0 := (Finset.mem_filter.mp (finsetEmb_mem C _)).2
        have hlm : finsetEmb L1 (Fin.cast hL1card.symm ⟨j.val, hj⟩) ∉ childLeaves b0 C2 := (Finset.mem_sdiff.mp (hL1sub (finsetEmb_mem L1 _))).2
        exact closedBlock_direct_of_not_child pf ⟨r.val + 1, hr1⟩ b0 hcl _ fun hr2 hch => by
          apply hlm; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          dsimp [C2]; rw [dif_pos hr2]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hch⟩
      · simp only [hj, ↓reduceDIte]
        have hcl : ClosedBlock (List.ofFn pf) ⟨r.val + 1, hr1⟩ b1 := (Finset.mem_filter.mp (finsetEmb_mem C _)).2
        have hlm : finsetEmb L2 (Fin.cast hL2card.symm ⟨j.val - 6, by omega⟩) ∉ childLeaves b1 C2 := (Finset.mem_sdiff.mp (hL2sub (finsetEmb_mem L2 _))).2
        exact closedBlock_direct_of_not_child pf ⟨r.val + 1, hr1⟩ b1 hcl _ fun hr2 hch => by
          apply hlm; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          dsimp [C2]; rw [dif_pos hr2]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hch⟩
    obtain ⟨w1, hw1⟩ := closedBlocks_direct_embedding pf ⟨r.val + 1, hr1⟩ (by dsimp; omega) eTop hdir1
    set W : Finset (Fin q) := Finset.univ.image w1
    obtain ⟨B, _, hBsub, hBcard⟩ := exists_subset_card h3
    let eB := takePairsEmb (nonChildPairsM2 C B) (card_nonChildPairsM2_ge C B hm2_c hBcard)
    have hdir2 : ∀ j : Fin 18, ∃ i : ↥(Finset.univ \ W : Finset (Fin q)),
        Hit3 (fun u => (pathToDigits (pf u).path53).1) i.1 r hr (eB j).1 (eB j).2 := by
      intro j
      have hpm := Finset.mem_filter.mp (takePairsEmb_mem (card_nonChildPairsM2_ge C B hm2_c hBcard) j)
      have hblkB : (eB j).1 ∈ B := (Finset.mem_product.mp hpm.1).1
      have hcl : ClosedBlock (List.ofFn pf) r (eB j).1 := (Finset.mem_filter.mp (hBsub hblkB)).2
      obtain ⟨i, hi⟩ := closedBlock_direct_of_not_child pf r (eB j).1 hcl (eB j).2 fun hr1' hch => by
        have hm : childBlk (eB j).1 (eB j).2 ∈ C := by
          have heq : (⟨r.val + 1, hr1'⟩ : Fin R_MID) = ⟨r.val + 1, hr1⟩ := Fin.ext rfl
          rw [heq] at hch; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hch⟩
        exact hpm.2 hm
      refine ⟨⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hiW => ?_⟩⟩, hi⟩
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hiW
      have hch_eq := direct_witness_disjoint_from_row_above hi (hw1 a)
      have hmemC : (eTop a).1 ∈ C := by
        rw [show eTop a = _ from topPairsM2_apply C hm2_c L1 L2 hL1card hL2card a]; split_ifs <;> exact finsetEmb_mem C _
      exact hpm.2 (hch_eq.symm ▸ hmemC)
    let w2f : Fin 18 → ↥(Finset.univ \ W : Finset (Fin q)) := fun j => (hdir2 j).choose
    have hw2f : ∀ j, Hit3 (fun u => (pathToDigits (pf u).path53).1) (w2f j).1 r hr (eB j).1 (eB j).2 :=
      fun j => (hdir2 j).choose_spec
    have hw2_inj : Function.Injective w2f := fun a b hab => by
      have h := hit3_inj_same_row (hw2f a) (congrArg Subtype.val hab ▸ hw2f b)
      exact eB.injective (Prod.ext h.1 h.2)
    let w2 : Fin 18 ↪ ↥(Finset.univ \ W : Finset (Fin q)) := ⟨w2f, hw2_inj⟩
    have hmemS : (⟨((r, (C, (L1, L2))), w1), (B, w2)⟩ : Sigma (M2Fiber q)) ∈ m2_S q := by
      unfold m2_S
      refine Finset.mem_sigma.mpr ⟨?_, ?_⟩
      · unfold m2_S1 m2_C2set m2_L6
        simp only [rowsInner, Finset.mem_product, Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_univ, true_and, and_true]
        exact ⟨⟨hr, hr1⟩, ⟨Finset.subset_univ _, hm2_c⟩, ⟨Finset.subset_univ _, hL1card⟩, Finset.subset_univ _, hL2card⟩
      · unfold m2_B3set
        simp only [Finset.mem_product, Finset.mem_powersetCard, Finset.mem_univ, and_true]
        exact ⟨Finset.subset_univ _, hBcard⟩
    refine ⟨⟨((r, (C, (L1, L2))), w1), (B, w2)⟩, hmemS, ?_⟩
    exact m2_spec_hit _ r hr1 hr C hm2_c L1 L2 hL1card hL2card w1 B hBcard w2
      (fun a => hw1 a) (fun a => hw2f a)
  · refine (avgPi_exists_barSpec_le S spec).trans ?_
    dsimp only [pSr3_2]
    by_cases hq12 : q ≥ 12
    · rw [if_pos hq12]
      have hS1_card : (m2_S1 q).card = 14 * 2016 * 784 * ∏ i ∈ Finset.range 12, (q - i) := by
        unfold m2_S1 m2_C2set m2_L6
        simp only [Finset.card_product, card_rowsInner, card_powersetCard_fin, Finset.card_univ,
          card_embedding_fin_fin]
        have hc : Nat.choose 64 2 = 2016 := by simp only [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial, Nat.factorial]; try norm_num
        have h28 : Nat.choose 8 6 = 28 := by simp only [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial, Nat.factorial]; try norm_num
        rw [hc, h28]; try ring
      have hcard_le : S.card ≤ (14 * 2016 * 784 * ∏ i ∈ Finset.range 12, (q - i)) *
          (41664 * ∏ i ∈ Finset.range 18, (q - 12 - i)) := by
        rw [← hS1_card]
        unfold S m2_S
        refine card_sigma_le (m2_S1 q) _ _ fun x1 _ => ?_
        have hW : (Finset.univ.image x1.2 : Finset (Fin q)).card = 12 := by
          rw [Finset.card_image_of_injective _ x1.2.injective, Finset.card_univ, Fintype.card_fin]
        rw [Finset.card_product, m2_B3set, card_powersetCard_fin, Finset.card_univ, card_embedding_sdiff, hW]
        have hc : Nat.choose 64 3 = 41664 := by simp only [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial, Nat.factorial]; try norm_num
        rw [hc]
      have hfp12 := fallPow_mul_inv_le_exactFallPow (q := q) (k := 12) (by decide) (by omega)
      have hfp18 := fallPow_mul_inv_le_exactFallPow (q := q - 12) (k := 18) (by decide) (by omega)
      have hle1_a : ((14 * 2016 * 784 : Nat) : ℚ) * exactFallPow q 12 9 ≤ 1 :=
        mul_exactFallPow_le_of_q_le hq (by norm_num)
      have hle1_b : ((41664 : Nat) : ℚ) * exactFallPow (q - 12) 18 9 ≤ 1 :=
        mul_exactFallPow_le_of_q_le (show q - 12 ≤ 72 by omega) (by norm_num)
      rw [qMulNat_eq_mul_of_le_one hle1_a, qMulNat_eq_mul_of_le_one hle1_b]
      calc (S.card : ℚ) * ((512 : ℚ) ^ (12 + 18))⁻¹
          ≤ (((14 * 2016 * 784 * ∏ i ∈ Finset.range 12, (q - i)) * (41664 * ∏ i ∈ Finset.range 18, (q - 12 - i)) : Nat) : ℚ) *
              ((512 : ℚ) ^ (12 + 18))⁻¹ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le) (inv_nonneg.mpr (pow_nonneg (by norm_num) _))
        _ = (((14 * 2016 * 784 : Nat) : ℚ) * ((∏ i ∈ Finset.range 12, ((q - i : Nat) : ℚ)) * ((512 : ℚ) ^ 12)⁻¹)) *
            (((41664 : Nat) : ℚ) * ((∏ i ∈ Finset.range 18, ((q - 12 - i : Nat) : ℚ)) * ((512 : ℚ) ^ 18)⁻¹)) := by
            rw [pow_add, mul_inv]; push_cast; ring
        _ ≤ (((14 * 2016 * 784 : Nat) : ℚ) * exactFallPow q 12 9) * (((41664 : Nat) : ℚ) * exactFallPow (q - 12) 18 9) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hfp12 (by norm_num))
              (mul_le_mul_of_nonneg_left hfp18 (by norm_num))
              (mul_nonneg (by norm_num) (mul_nonneg (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _) (inv_nonneg.mpr (pow_nonneg (by norm_num) _))))
              (mul_nonneg (by norm_num) (exactFallPow_nonneg _ _ _))
    · have hemp : S = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        rintro ⟨⟨_, w1⟩, _⟩ hm
        have := Fintype.card_le_of_injective w1 w1.injective
        simp only [Fintype.card_fin] at this; omega
      rw [hemp, Finset.card_empty, Nat.cast_zero, zero_mul, if_neg hq12]

/-! ### 8. Master `E_sr3` Bound (`uc_sr3_bound`) -/

theorem uc_sr3_bound (q : Nat) (hq : q ≤ 84) :
    expectedValue (sampleList bodyDist q)
      (fun P => ind (E_sr3 P) * cfun bodyDist bodyCoveredGT P) ≤
      ENNReal.ofReal ((exactUcSr3 q : ℚ) : ℝ) := by
  classical
  have hpart : ∀ P, E_sr3 P → (E_sr3_4 P ∨ (E_sr3_iso P ∨ E_sr3_ext P)) ∨ (E_sr3_m1 P ∨ E_sr3_m2 P) := by
    rintro P ⟨r0, h3_0⟩
    let S3 := Finset.univ.filter fun r : Fin R_MID => 3 ≤ (closedBlocksAt P r).card
    have hne : S3.Nonempty := ⟨r0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h3_0⟩⟩
    let rMax := S3.max' hne
    have hrMax_3 : 3 ≤ (closedBlocksAt P rMax).card := (Finset.mem_filter.mp (Finset.max'_mem S3 hne)).2
    have hrMax_pos : 1 ≤ rMax.val := by
      obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < (closedBlocksAt P rMax).card)
      exact (Finset.mem_filter.mp hb).2.1
    have hgt_le2 : ∀ r' : Fin R_MID, rMax.val < r'.val → (closedBlocksAt P r').card ≤ 2 := by
      intro r' hlt
      by_contra hge
      have hm : r' ∈ S3 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
      have hle : r'.val ≤ rMax.val := Finset.le_max' S3 r' hm
      omega
    by_cases hr1 : rMax.val + 1 < R_MID
    · have hm_le : (closedBlocksAt P ⟨rMax.val + 1, hr1⟩).card ≤ 2 := hgt_le2 ⟨rMax.val + 1, hr1⟩ (by dsimp; omega)
      have hcases : (closedBlocksAt P ⟨rMax.val + 1, hr1⟩).card = 0 ∨
          (closedBlocksAt P ⟨rMax.val + 1, hr1⟩).card = 1 ∨
          (closedBlocksAt P ⟨rMax.val + 1, hr1⟩).card = 2 := by omega
      rcases hcases with hm0 | hm1 | hm2
      · have hemp1 : ∀ hr1' : rMax.val + 1 < R_MID, closedBlocksAt P ⟨rMax.val + 1, hr1'⟩ = ∅ := fun _ =>
          Finset.card_eq_zero.mp hm0
        by_cases h4 : 4 ≤ (closedBlocksAt P rMax).card
        · exact Or.inl (Or.inl ⟨rMax, hrMax_pos, h4, hemp1⟩)
        · have h3eq : (closedBlocksAt P rMax).card = 3 := by omega
          by_cases hext : ∃ r' : Fin R_MID, r' ≠ rMax ∧ (closedBlocksAt P r').Nonempty
          · exact Or.inl (Or.inr (Or.inr ⟨rMax, hrMax_pos, h3eq, hemp1, hext⟩))
          · push Not at hext
            exact Or.inl (Or.inr (Or.inl ⟨rMax, hrMax_pos, h3eq, fun r' hne' => hext r' hne'⟩))
      · exact Or.inr (Or.inl ⟨rMax, hr1, hrMax_pos, hrMax_3, hm1, fun hr2 => hgt_le2 ⟨rMax.val + 2, hr2⟩ (by dsimp; omega)⟩)
      · exact Or.inr (Or.inr ⟨rMax, hr1, hrMax_pos, hrMax_3, hm2, fun hr2 => hgt_le2 ⟨rMax.val + 2, hr2⟩ (by dsimp; omega)⟩)
    · have hemp1 : ∀ hr1' : rMax.val + 1 < R_MID, closedBlocksAt P ⟨rMax.val + 1, hr1'⟩ = ∅ := fun h => absurd h hr1
      by_cases h4 : 4 ≤ (closedBlocksAt P rMax).card
      · exact Or.inl (Or.inl ⟨rMax, hrMax_pos, h4, hemp1⟩)
      · have h3eq : (closedBlocksAt P rMax).card = 3 := by omega
        by_cases hext : ∃ r' : Fin R_MID, r' ≠ rMax ∧ (closedBlocksAt P r').Nonempty
        · exact Or.inl (Or.inr (Or.inr ⟨rMax, hrMax_pos, h3eq, hemp1, hext⟩))
        · push Not at hext
          exact Or.inl (Or.inr (Or.inl ⟨rMax, hrMax_pos, h3eq, fun r' hne' => hext r' hne'⟩))
  refine (ev_ind_mono_cfun hpart).trans ?_
  set topS := fun l => exactTop1D q l
  set botB3 := fun l => exactSeg1D q l true 3 3 3
  set qLf := qLfRat q
  set pSr3_0 := qMulNat (15 * 41664) (exactFallPow q 24 9)
  set pSr4_0 := qMulNat (15 * 635376) (exactFallPow q 32 9)
  set wcSr3_0 := (List.range 14).foldl (fun acc a => max acc (topS a * botB3 (13 - a))) 0
  set fExtSr3 := qAdd (qMulNat (15 * 64) (exactFallPow q 8 9))
                      (if q ≥ 24 then qMulNat (3 * 64 * 56) (exactFallPow (q - 24) 5 9) else 0)
  set pSr3_1 : ℚ :=
    if q ≥ 6 then
      let inner := qAdd
        (qAdd (qMulNat 56    (exactFallPow (q - 6) 21 9))
              (qMulNat 1568  (exactFallPow (q - 6) 22 9)))
        (qAdd (qMulNat 12320 (exactFallPow (q - 6) 23 9))
              (qMulNat 27720 (exactFallPow (q - 6) 24 9)))
      qMulNat (14 * 64 * 28) (exactFallPow q 6 9) * inner
    else 0
  set pSr3_2 : ℚ :=
    if q ≥ 12 then
      qMulNat (14 * 2016 * 784) (exactFallPow q 12 9) *
        qMulNat 41664 (exactFallPow (q - 12) 18 9)
    else 0
  have hwc_nn : 0 ≤ wcSr3_0 :=
    (mul_nonneg (exactTop1D_nonneg q 0) (exactSeg1D_nonneg q 13 true 3 3 3)).trans
      (le_foldl_max_q_elem 14 (fun a => topS a * botB3 (13 - a)) 0 (k := 0) (by omega))
  have hp3_nn : 0 ≤ pSr3_0 := qMulNat_nonneg _ (exactFallPow_nonneg _ _ _)
  have hp4_nn : 0 ≤ pSr4_0 := qMulNat_nonneg _ (exactFallPow_nonneg _ _ _)
  have hfE_nn : 0 ≤ fExtSr3 := qAdd_nonneg (qMulNat_nonneg _ (exactFallPow_nonneg _ _ _))
    (by split_ifs; exact qMulNat_nonneg _ (exactFallPow_nonneg _ _ _); norm_num)
  have hm1_nn : 0 ≤ pSr3_1 := by
    dsimp [pSr3_1]; split_ifs
    · exact mul_nonneg (qMulNat_nonneg _ (exactFallPow_nonneg _ _ _))
        (qAdd_nonneg (qAdd_nonneg (qMulNat_nonneg _ (exactFallPow_nonneg _ _ _)) (qMulNat_nonneg _ (exactFallPow_nonneg _ _ _)))
                     (qAdd_nonneg (qMulNat_nonneg _ (exactFallPow_nonneg _ _ _)) (qMulNat_nonneg _ (exactFallPow_nonneg _ _ _))))
    · norm_num
  have hm2_nn : 0 ≤ pSr3_2 := by
    dsimp [pSr3_2]; split_ifs
    · exact mul_nonneg (qMulNat_nonneg _ (exactFallPow_nonneg _ _ _)) (qMulNat_nonneg _ (exactFallPow_nonneg _ _ _))
    · norm_num
  have hA := ev_ind_or_le E_sr3_iso E_sr3_ext (mul_nonneg hp3_nn hwc_nn)
    (mul_nonneg (mul_nonneg hp3_nn hfE_nn) (qLfRat_nonneg q))
    (uc_sr3_iso_bound q hq) (uc_sr3_ext_bound q hq)
  have hB := ev_ind_or_le E_sr3_4 _ (mul_nonneg hp4_nn (qLfRat_nonneg q))
    (qAdd_nonneg (mul_nonneg hp3_nn hwc_nn) (mul_nonneg (mul_nonneg hp3_nn hfE_nn) (qLfRat_nonneg q)))
    (uc_sr3_4_bound q hq) hA
  have hC := ev_ind_or_le E_sr3_m1 E_sr3_m2 (mul_nonneg hm1_nn (qLfRat_nonneg q)) (mul_nonneg hm2_nn (qLfRat_nonneg q))
    (uc_sr3_m1_bound q hq) (uc_sr3_m2_bound q hq)
  have hC' : expectedValue (sampleList bodyDist q) (fun P => ind (E_sr3_m1 P ∨ E_sr3_m2 P) * cfun bodyDist bodyCoveredGT P) ≤
      ENNReal.ofReal ((qAdd pSr3_1 pSr3_2 * qLf : ℚ) : ℝ) := by
    refine hC.trans (ENNReal.ofReal_le_ofReal (Rat.cast_le.mpr ?_))
    have hm1_le : pSr3_1 ≤ 1 / 2 := by
      dsimp [pSr3_1]; split_ifs with hq6
      · have h1 : qMulNat (14 * 64 * 28) (exactFallPow q 6 9) ≤ 1 := min_le_left _ _
        have h2 : qAdd (qAdd (qMulNat 56 (exactFallPow (q - 6) 21 9)) (qMulNat 1568 (exactFallPow (q - 6) 22 9)))
                       (qAdd (qMulNat 12320 (exactFallPow (q - 6) 23 9)) (qMulNat 27720 (exactFallPow (q - 6) 24 9))) ≤ 1 / 2 := by
          have hs : ∀ c k, c ≤ 27720 → 21 ≤ k → qMulNat c (exactFallPow (q - 6) k 9) ≤ 1 / 8 := by
            intro c k hc hk
            refine (min_le_right _ _).trans ?_
            calc (c : ℚ) * exactFallPow (q - 6) k 9
                ≤ (27720 : ℚ) * ((78 : ℚ) / 512) ^ k :=
                  mul_le_mul (by exact_mod_cast hc)
                    (exactFallPow_le_pow_div.trans (pow_le_pow_left₀ (by positivity)
                      (div_le_div_of_nonneg_right (by exact_mod_cast (show q - 6 ≤ 78 by omega)) (by norm_num)) _))
                    (exactFallPow_nonneg _ _ _) (by norm_num)
              _ ≤ (27720 : ℚ) * ((78 : ℚ) / 512) ^ 21 :=
                  mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) hk) (by norm_num)
              _ ≤ 1 / 8 := by norm_num
          refine (min_le_right _ _).trans ?_
          have a : qAdd (qMulNat 56 (exactFallPow (q - 6) 21 9)) (qMulNat 1568 (exactFallPow (q - 6) 22 9)) ≤ 1 / 4 :=
            (min_le_right _ _).trans (by linarith [hs 56 21 (by omega) (by omega), hs 1568 22 (by omega) (by omega)])
          have b : qAdd (qMulNat 12320 (exactFallPow (q - 6) 23 9)) (qMulNat 27720 (exactFallPow (q - 6) 24 9)) ≤ 1 / 4 :=
            (min_le_right _ _).trans (by linarith [hs 12320 23 (by omega) (by omega), hs 27720 24 (by omega) (by omega)])
          linarith
        nlinarith [qMulNat_nonneg (14 * 64 * 28) (exactFallPow_nonneg q 6 9)]
      · norm_num
    have hm2_le : pSr3_2 ≤ 1 / 2 := by
      dsimp [pSr3_2]; split_ifs with hq12
      · have h1 : qMulNat (14 * 2016 * 784) (exactFallPow q 12 9) ≤ 1 := min_le_left _ _
        have h2 : qMulNat 41664 (exactFallPow (q - 12) 18 9) ≤ 1 / 2 := by
          refine (min_le_right _ _).trans ?_
          calc (41664 : ℚ) * exactFallPow (q - 12) 18 9
              ≤ (41664 : ℚ) * ((72 : ℚ) / 512) ^ 18 := mul_le_mul_of_nonneg_left
                (exactFallPow_le_pow_div.trans (pow_le_pow_left₀ (by positivity)
                  (div_le_div_of_nonneg_right (by exact_mod_cast (show q - 12 ≤ 72 by omega)) (by norm_num)) _)) (by norm_num)
            _ ≤ 1 / 2 := by norm_num
        nlinarith [qMulNat_nonneg (14 * 2016 * 784) (exactFallPow_nonneg q 12 9)]
      · norm_num
    rw [qAdd_eq_add_of_le_one (a := pSr3_1) (b := pSr3_2) (by linarith)]
    refine (min_le_right _ _).trans_eq ?_; ring
  exact ev_ind_or_le _ _ (qAdd_nonneg (mul_nonneg hp4_nn (qLfRat_nonneg q))
    (qAdd_nonneg (mul_nonneg hp3_nn hwc_nn) (mul_nonneg (mul_nonneg hp3_nn hfE_nn) (qLfRat_nonneg q))))
    (mul_nonneg (qAdd_nonneg hm1_nn hm2_nn) (qLfRat_nonneg q)) hB hC'

end ShrincsGolfCandidate.Cubic3S.Security.Occ3S.UcBridge

