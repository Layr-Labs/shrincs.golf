import ShrincsGolfCandidate.Cubic3S.Security.Occ3S.UcSR3

/-!
# `Cubic3S` Upward-Closure `E_noSR2` Bound (`UcNoSR2.lean`)

Proves `uc_noSR2_bound (q : Nat) (hq : q ≤ 84)`:
  `expectedValue (sampleList bodyDist q) (fun P => ind (E_noSR2 P) * cfun bodyDist bodyCoveredGT P) ≤`
  `  ENNReal.ofReal ((exactUcNoSR2 q : ℚ) : ℝ)`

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
set_option linter.constructorNameAsVariable false
set_option maxHeartbeats 2000000

/-! ### 1. Exact `t2 + t3 + t4 + t5` Target Definition (Matches `exactUcRest` Verbatim) -/

def exactUcNoSR2 (q : Nat) : ℚ :=
  let topS   := fun l => exactTop1D q l
  let midIso := fun l => exactSegIso q l false
  let botIso := fun l => exactSegIso q l true
  let midB2  := fun l => exactSeg1D q l false 2 2 2
  let botB2  := fun l => exactSeg1D q l true  2 2 2
  let midB3  := fun l => exactSeg1D q l false 3 3 3
  let botB3  := fun l => exactSeg1D q l true  3 3 3
  let qLf : ℚ := ((min q 2048 : Nat) : ℚ) / 2048
  let c1 := exactNextOrdNoSR2 q 0
  let c2 := c1 * exactNextOrdNoSR2 q 1
  let c3 := c2 * exactNextOrdNoSR2 q 2
  let c4 := c3 * exactNextOrdNoSR2 q 3
  let c5 := c4 * exactNextOrdNoSR2 q 4
  let wc2a := (List.range 11).foldl (fun acc a =>
    (List.range (11 - a)).foldl (fun acc2 b => max acc2 ((topS a * midIso b) * botIso (10 - a - b))) acc) 0
  let wc2 := (List.range 12).foldl (fun acc a => max acc (topS a * botB2 (11 - a))) wc2a
  let t2 := c2 * wc2
  let wc3a := (List.range 8).foldl (fun acc a =>
    (List.range (8 - a)).foldl (fun acc2 b =>
      (List.range (8 - a - b)).foldl (fun acc3 c =>
        max acc3 (((topS a * midIso b) * midIso c) * botIso (7 - a - b - c))) acc2) acc) 0
  let wc3b := (List.range 9).foldl (fun acc a =>
    (List.range (9 - a)).foldl (fun acc2 b =>
      let v1 := (topS a * midB2 b) * botIso (8 - a - b)
      let v2 := (topS a * midIso b) * botB2 (8 - a - b)
      max acc2 (max v1 v2)) acc) wc3a
  let wc3 := (List.range 10).foldl (fun acc a => max acc (topS a * botB3 (9 - a))) wc3b
  let t3 := c3 * wc3
  let wc4a := (List.range 5).foldl (fun acc a =>
    (List.range (5 - a)).foldl (fun acc2 b =>
      (List.range (5 - a - b)).foldl (fun acc3 c =>
        (List.range (5 - a - b - c)).foldl (fun acc4 d =>
          max acc4 ((((topS a * midIso b) * midIso c) * midIso d) * botIso (4 - a - b - c - d))) acc3) acc2) acc) 0
  let wc4b := (List.range 6).foldl (fun acc a =>
    (List.range (6 - a)).foldl (fun acc2 b =>
      (List.range (6 - a - b)).foldl (fun acc3 c =>
        let d := 5 - a - b - c
        let v1 := ((topS a * midB2 b) * midIso c) * botIso d
        let v2 := ((topS a * midIso b) * midB2 c) * botIso d
        let v3 := ((topS a * midIso b) * midIso c) * botB2 d
        max acc3 (max v1 (max v2 v3))) acc2) acc) wc4a
  let wc4c := (List.range 7).foldl (fun acc a =>
    (List.range (7 - a)).foldl (fun acc2 b => max acc2 ((topS a * midB3 b) * botB3 (6 - a - b))) acc) wc4b
  let wc4 := (List.range 8).foldl (fun acc a => max acc (topS a * botB3 (7 - a))) wc4c
  let t4 := c4 * wc4
  let t5 := c5 * qLf
  qAdd (qAdd t2 t3) (qAdd t4 t5)

/-! ### 2. Exact `nextOrdNoSR2` Non-Saturation & `ValidChain` -/

theorem exactNextOrdNoSR2_eq_sum {q : Nat} (hq : q ≤ 84) (kPrev : Nat) :
    exactNextOrdNoSR2 q kPrev =
      ((15 * 64 : Nat) : ℚ) * exactFallPow q 8 9 +
      (if kPrev ≥ 1 ∧ q ≥ 6 then ((8 : Nat) : ℚ) * exactFallPow (q - 6) 7 9 else 0) +
      (if kPrev ≥ 1 ∧ q ≥ 6 then ((64 : Nat) : ℚ) * exactFallPow (q - 6) 7 9 else 0) +
      (if kPrev ≥ 2 ∧ q ≥ 12 then ((8 : Nat) : ℚ) * exactFallPow (q - 12) 6 9 else 0) := by
  unfold exactNextOrdNoSR2
  have h1 : ((15 * 64 : Nat) : ℚ) * exactFallPow q 8 9 ≤ 1 / 4 :=
    (mul_le_mul_of_nonneg_left (exactFallPow_le_pow_div.trans (pow_le_pow_left₀ (by positivity)
      (div_le_div_of_nonneg_right (by exact_mod_cast hq : (q : ℚ) ≤ 84) (by norm_num)) _)) (by positivity)).trans (by norm_num)
  have h2 : (if kPrev ≥ 1 ∧ q ≥ 6 then ((8 : Nat) : ℚ) * exactFallPow (q - 6) 7 9 else 0) ≤ 1 / 4 := by
    split_ifs with h
    · exact (mul_le_mul_of_nonneg_left (exactFallPow_le_pow_div.trans (pow_le_pow_left₀ (by positivity)
        (div_le_div_of_nonneg_right (by exact_mod_cast (show q - 6 ≤ 78 by omega) : ((q - 6 : Nat) : ℚ) ≤ 78) (by norm_num)) _)) (by positivity)).trans (by norm_num)
    · norm_num
  have h3 : (if kPrev ≥ 1 ∧ q ≥ 6 then ((64 : Nat) : ℚ) * exactFallPow (q - 6) 7 9 else 0) ≤ 1 / 4 := by
    split_ifs with h
    · exact (mul_le_mul_of_nonneg_left (exactFallPow_le_pow_div.trans (pow_le_pow_left₀ (by positivity)
        (div_le_div_of_nonneg_right (by exact_mod_cast (show q - 6 ≤ 78 by omega) : ((q - 6 : Nat) : ℚ) ≤ 78) (by norm_num)) _)) (by positivity)).trans (by norm_num)
    · norm_num
  have h4 : (if kPrev ≥ 2 ∧ q ≥ 12 then ((8 : Nat) : ℚ) * exactFallPow (q - 12) 6 9 else 0) ≤ 1 / 4 := by
    split_ifs with h
    · exact (mul_le_mul_of_nonneg_left (exactFallPow_le_pow_div.trans (pow_le_pow_left₀ (by positivity)
        (div_le_div_of_nonneg_right (by exact_mod_cast (show q - 12 ≤ 72 by omega) : ((q - 12 : Nat) : ℚ) ≤ 72) (by norm_num)) _)) (by positivity)).trans (by norm_num)
    · norm_num
  have e1 : qMulNat (15 * 64) (exactFallPow q 8 9) = ((15 * 64 : Nat) : ℚ) * exactFallPow q 8 9 :=
    qMulNat_eq_mul_of_le_one (h1.trans (by norm_num))
  have e2 : (if kPrev ≥ 1 ∧ q ≥ 6 then qMulNat 8 (exactFallPow (q - 6) 7 9) else 0) =
      (if kPrev ≥ 1 ∧ q ≥ 6 then ((8 : Nat) : ℚ) * exactFallPow (q - 6) 7 9 else 0) := by
    split_ifs with h
    · exact qMulNat_eq_mul_of_le_one (by simpa [h] using h2.trans (by norm_num : (1 / 4 : ℚ) ≤ 1))
    · rfl
  have e3 : (if kPrev ≥ 1 ∧ q ≥ 6 then qMulNat 64 (exactFallPow (q - 6) 7 9) else 0) =
      (if kPrev ≥ 1 ∧ q ≥ 6 then ((64 : Nat) : ℚ) * exactFallPow (q - 6) 7 9 else 0) := by
    split_ifs with h
    · exact qMulNat_eq_mul_of_le_one (by simpa [h] using h3.trans (by norm_num : (1 / 4 : ℚ) ≤ 1))
    · rfl
  have e4 : (if kPrev ≥ 2 ∧ q ≥ 12 then qMulNat 8 (exactFallPow (q - 12) 6 9) else 0) =
      (if kPrev ≥ 2 ∧ q ≥ 12 then ((8 : Nat) : ℚ) * exactFallPow (q - 12) 6 9 else 0) := by
    split_ifs with h
    · exact qMulNat_eq_mul_of_le_one (by simpa [h] using h4.trans (by norm_num : (1 / 4 : ℚ) ≤ 1))
    · rfl
  rw [e1, e2, e3, e4]
  dsimp only
  have h12 : ((15 * 64 : Nat) : ℚ) * exactFallPow q 8 9 + (if kPrev ≥ 1 ∧ q ≥ 6 then ((8 : Nat) : ℚ) * exactFallPow (q - 6) 7 9 else 0) ≤ 1 / 2 :=
    (add_le_add h1 h2).trans (by norm_num)
  have h34 : (if kPrev ≥ 1 ∧ q ≥ 6 then ((64 : Nat) : ℚ) * exactFallPow (q - 6) 7 9 else 0) +
      (if kPrev ≥ 2 ∧ q ≥ 12 then ((8 : Nat) : ℚ) * exactFallPow (q - 12) 6 9 else 0) ≤ 1 / 2 :=
    (add_le_add h3 h4).trans (by norm_num)
  have h1234 : (((15 * 64 : Nat) : ℚ) * exactFallPow q 8 9 + (if kPrev ≥ 1 ∧ q ≥ 6 then ((8 : Nat) : ℚ) * exactFallPow (q - 6) 7 9 else 0)) +
      ((if kPrev ≥ 1 ∧ q ≥ 6 then ((64 : Nat) : ℚ) * exactFallPow (q - 6) 7 9 else 0) +
       (if kPrev ≥ 2 ∧ q ≥ 12 then ((8 : Nat) : ℚ) * exactFallPow (q - 12) 6 9 else 0)) ≤ 1 :=
    (add_le_add h12 h34).trans (by norm_num)
  rw [qAdd_eq_add_of_le_one (h12.trans (by norm_num)),
      qAdd_eq_add_of_le_one (h34.trans (by norm_num)),
      qAdd_eq_add_of_le_one h1234]
  ring

structure ValidChain (q : Nat) where
  len : Nat
  rows : Fin len → Fin R_MID
  blks : Fin len → Fin 64
  hpos : ∀ j, 1 ≤ (rows j).val
  hdec : ∀ (j1 j2 : Fin len), j1.val < j2.val → (rows j2).val < (rows j1).val
  mTot : Nat
  bs : BarSpec q mTot
  hrow_mem : ∀ a : Fin mTot, ∃ j : Fin len, bs.r a = rows j ∧ bs.blk a = blks j
  E : Finset (Fin 17 × Fin q)
  vals : E → Fin 8
  hE_disj : Disjoint E (Finset.univ.biUnion fun a : Fin mTot => hit3Bar (bs.r a) (bs.hr a) (bs.wi a))
  -- Every cell `(k, i) ∈ E` sits strictly inside a 3-consecutive-row triple (`r_{j-2} = r_j + 2, r_{j-1} = r_j + 1, r_j`),
  -- at `k ∈ {r_j - 1, r_j}`!
  hE_loc : ∀ c ∈ E, ∃ j : Fin len, (c.1.val = (rows j).val - 1 ∨ c.1.val = (rows j).val) ∧
    ∃ j' : Fin len, (rows j').val = (rows j).val + 2
  -- Witness sets at the LAST (smallest) row `r_{len-1}` and second-to-last `r_{len-2}`:
  Wlast : Finset (Fin q)
  Wlast2 : Finset (Fin q)
  hWlast_range : ∀ h : 0 < len, 6 ≤ Wlast.card ∧ Wlast.card ≤ 8
  hWlast_bars : ∀ (h : 0 < len) (a : Fin mTot), bs.r a = rows ⟨len - 1, by omega⟩ → bs.wi a ∈ Wlast
  hWlast2_range : ∀ h : 1 < len, 6 ≤ Wlast2.card ∧ Wlast2.card ≤ 8
  hWlast2_bars : ∀ (h : 1 < len) (a : Fin mTot), bs.r a = rows ⟨len - 2, by omega⟩ → bs.wi a ∈ Wlast2
  hWlast2_disj : ∀ h : 1 < len,
    (rows ⟨len - 1, by omega⟩).val + 1 = (rows ⟨len - 2, by omega⟩).val → Disjoint Wlast Wlast2
  -- Exact boundary invariants for `E` at `rows (len - 1)`:
  hE_ge : ∀ (h : 0 < len) (c : Fin 17 × Fin q), c ∈ E → (rows ⟨len - 1, by omega⟩).val - 1 ≤ c.1.val
  hE_m1 : ∀ (h : 0 < len) (c : Fin 17 × Fin q), c ∈ E → c.1.val = (rows ⟨len - 1, by omega⟩).val - 1 → c.2 ∈ Wlast
  hE_eq : ∀ (h : 0 < len) (c : Fin 17 × Fin q), c ∈ E → c.1.val = (rows ⟨len - 1, by omega⟩).val →
    c.2 ∈ Wlast ∨ (∃ h2 : 1 < len, (rows ⟨len - 1, by omega⟩).val + 1 = (rows ⟨len - 2, by omega⟩).val ∧ c.2 ∈ Wlast2)

def ValidChain.wt {q : Nat} (ch : ValidChain q) : ℚ :=
  ((512 : ℚ) ^ ch.mTot)⁻¹ * ((8 : ℚ) ^ ch.E.card)⁻¹

def ValidChain.hit {q : Nat} (ch : ValidChain q) (g : Fin 17 × Fin q → Fin 8) : Prop :=
  ch.bs.hit g ∧ ∀ c : ch.E, g c.1 = ch.vals c

instance {q : Nat} (ch : ValidChain q) (g : Fin 17 × Fin q → Fin 8) : Decidable (ch.hit g) := by
  unfold ValidChain.hit; infer_instance

theorem ValidChain.avgPi_hit {q : Nat} (ch : ValidChain q) :
    avgPi (Fin 17 × Fin q) (Fin 8) (fun g => if ch.hit g then (1 : ℚ) else 0) = ch.wt :=
  avgPi_barSpec_extra_hit ch.bs ch.E ch.vals ch.hE_disj

theorem ValidChain.wt_nonneg {q : Nat} (ch : ValidChain q) : 0 ≤ ch.wt := by
  unfold ValidChain.wt; positivity

/-- Every `ValidChain` has at most 1 block per row in `barBlocksAt`: specifically `⊆ {blks j}` if `t = rows j`, else `∅`! -/
theorem ValidChain.barBlocksAt_subset {q : Nat} (ch : ValidChain q) (t : Nat) :
    (∀ j : Fin ch.len, (ch.rows j).val = t → barBlocksAt ch.bs.r ch.bs.blk t ⊆ {ch.blks j}) ∧
    ((∀ j : Fin ch.len, (ch.rows j).val ≠ t) → barBlocksAt ch.bs.r ch.bs.blk t = ∅) := by
  constructor
  · intro j hj b hb
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
    have hrt : (ch.bs.r a).val = t := (Finset.mem_filter.mp ha).2
    obtain ⟨j', hjr, hjb⟩ := ch.hrow_mem a
    have hjj : j' = j := by
      have hv : (ch.rows j').val = (ch.rows j).val := by rw [← hjr, hrt, hj]
      by_contra hne
      rcases Nat.lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with h | h
      · have := ch.hdec j' j h; omega
      · have := ch.hdec j j' h; omega
    subst hjj; rw [hjb]; simp
  · intro hnone
    ext b; simp only [barBlocksAt, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    rintro ⟨a, ha, _⟩
    obtain ⟨j, hjr, _⟩ := ch.hrow_mem a
    exact hnone j (by rw [← hjr]; exact ha)

theorem ValidChain.card_barBlocksAt_le_one {q : Nat} (ch : ValidChain q) (t : Nat) :
    (barBlocksAt ch.bs.r ch.bs.blk t).card ≤ 1 := by
  by_cases h : ∃ j : Fin ch.len, (ch.rows j).val = t
  · obtain ⟨j, hj⟩ := h
    exact (Finset.card_le_card ((ch.barBlocksAt_subset t).1 j hj)).trans (by simp)
  · push Not at h
    rw [(ch.barBlocksAt_subset t).2 h]; simp

/-- Empty `ValidChain` of length `0` (`wt = 1`). -/
def ValidChain.empty (q : Nat) : ValidChain q where
  len := 0
  rows := Fin.elim0
  blks := Fin.elim0
  hpos := fun j => Fin.elim0 j
  hdec := fun j => Fin.elim0 j
  mTot := 0
  bs := { r := Fin.elim0, hr := fun a => Fin.elim0 a, wi := Fin.elim0, blk := Fin.elim0, lf := Fin.elim0,
          hdisj := fun a => Fin.elim0 a, hleaf_inj := fun a => Fin.elim0 a }
  hrow_mem := fun a => Fin.elim0 a
  E := ∅
  vals := fun ⟨_, h⟩ => absurd h (Finset.notMem_empty _)
  hE_disj := Finset.disjoint_empty_left _
  hE_loc := fun _ h => absurd h (Finset.notMem_empty _)
  Wlast := ∅
  Wlast2 := ∅
  hWlast_range := fun h => absurd h (by omega)
  hWlast_bars := fun h => absurd h (by omega)
  hWlast2_range := fun h => absurd h (by omega)
  hWlast2_bars := fun h => absurd h (by omega)
  hWlast2_disj := fun h => absurd h (by omega)
  hE_ge := fun h => absurd h (by omega)
  hE_m1 := fun h => absurd h (by omega)
  hE_eq := fun h => absurd h (by omega)

theorem ValidChain.wt_empty (q : Nat) : (ValidChain.empty q).wt = 1 := by
  simp [ValidChain.wt, ValidChain.empty]

/-- Deterministic `Fin 7 ↪ Fin 8` avoiding a single leaf `bad`. -/
noncomputable def leavesAvoiding1 (bad : Fin 8) : Fin 7 ↪ Fin 8 :=
  have hc : (Finset.univ.erase bad : Finset (Fin 8)).card = 7 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  (Fin.castOrderIso hc.symm).toEquiv.toEmbedding.trans (finsetEmb (Finset.univ.erase bad))

theorem leavesAvoiding1_ne (bad : Fin 8) (j : Fin 7) : leavesAvoiding1 bad j ≠ bad := by
  unfold leavesAvoiding1
  exact (Finset.mem_erase.mp (finsetEmb_mem _ _)).1

/-- Deterministic `Fin 6 ↪ Fin 8` avoiding two leaves `bad1, bad2`. -/
noncomputable def leavesAvoiding2 (bad1 bad2 : Fin 8) : Fin 6 ↪ Fin 8 :=
  have hc : 6 ≤ (Finset.univ \ ({bad1, bad2} : Finset (Fin 8))).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
    have hle : ({bad1, bad2} : Finset (Fin 8)).card ≤ 2 := Finset.card_le_two
    omega
  (Fin.castLEEmb hc).trans (finsetEmb (Finset.univ \ {bad1, bad2}))

theorem leavesAvoiding2_ne (bad1 bad2 : Fin 8) (j : Fin 6) :
    leavesAvoiding2 bad1 bad2 j ≠ bad1 ∧ leavesAvoiding2 bad1 bad2 j ≠ bad2 := by
  have hm : leavesAvoiding2 bad1 bad2 j ∈ Finset.univ \ ({bad1, bad2} : Finset (Fin 8)) := by
    unfold leavesAvoiding2
    exact finsetEmb_mem _ _
  have hns := (Finset.mem_sdiff.mp hm).2
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hns
  exact hns

/-- Deterministic 6-element subset of `W` whenever `6 ≤ W.card`. -/
noncomputable def take6 {q : Nat} (W : Finset (Fin q)) (hW : 6 ≤ W.card) : Finset (Fin q) :=
  (Finset.univ : Finset (Fin 6)).image ((Fin.castLEEmb hW).trans (finsetEmb W))

theorem take6_sub {q : Nat} (W : Finset (Fin q)) (hW : 6 ≤ W.card) : take6 W hW ⊆ W :=
  Finset.image_subset_iff.mpr fun j _ => finsetEmb_mem W _

theorem take6_card {q : Nat} (W : Finset (Fin q)) (hW : 6 ≤ W.card) : (take6 W hW).card = 6 := by
  rw [take6, Finset.card_image_of_injective _ ((Fin.castLEEmb hW).trans (finsetEmb W)).injective,
    Finset.card_univ, Fintype.card_fin]

private def pairEmb (bNew : Fin 64) {dm : Nat} (leaves : Fin dm ↪ Fin 8) : Fin dm ↪ Fin 64 × Fin 8 :=
  ⟨fun b => (bNew, leaves b), fun _ _ h => leaves.injective (congrArg Prod.snd h)⟩

/-- Single-step extension of a `ValidChain q` by `(rNew, bNew, leaves, w, extraI)`! -/
noncomputable def ValidChain.extend {q : Nat} (ch : ValidChain q)
    (rNew : Fin R_MID) (hrNew : 1 ≤ rNew.val) (bNew : Fin 64)
    (hlt : ∀ h : 0 < ch.len, rNew.val < (ch.rows ⟨ch.len - 1, by omega⟩).val)
    (dm : Nat) (leaves : Fin dm ↪ Fin 8) (w : Fin dm ↪ Fin q)
    (extraI : Option (Fin q))
    (hcross : ∀ a : Fin ch.mTot, ∀ b : Fin dm,
      ch.bs.wi a ≠ w b ∨ (ch.bs.r a).val + 3 ≤ rNew.val ∨ rNew.val + 3 ≤ (ch.bs.r a).val)
    (hnew_disj_E : ∀ b : Fin dm, Disjoint (hit3Bar rNew hrNew (w b)) ch.E)
    (hextra_ok : ∀ i, extraI = some i →
      (∃ j2 : Fin ch.len, (ch.rows j2).val = rNew.val + 2) ∧
      (∀ b : Fin dm, w b ≠ i) ∧
      ((⟨rNew.val - 1, by have := rNew.isLt; unfold R_MID at *; omega⟩, i) ∉
        (Finset.univ.biUnion fun a : Fin ch.mTot => hit3Bar (ch.bs.r a) (ch.bs.hr a) (ch.bs.wi a)) ∪ ch.E) ∧
      ((⟨rNew.val, by have := rNew.isLt; unfold R_MID at *; omega⟩, i) ∉
        (Finset.univ.biUnion fun a : Fin ch.mTot => hit3Bar (ch.bs.r a) (ch.bs.hr a) (ch.bs.wi a)) ∪ ch.E))
    (hWcard : 6 ≤ ((Finset.univ.image w : Finset (Fin q)) ∪ extraI.toFinset).card ∧
              ((Finset.univ.image w : Finset (Fin q)) ∪ extraI.toFinset).card ≤ 8)
    (hWdisj : ∀ h : 0 < ch.len, rNew.val + 1 = (ch.rows ⟨ch.len - 1, by omega⟩).val →
      Disjoint ((Finset.univ.image w : Finset (Fin q)) ∪ extraI.toFinset) ch.Wlast) :
    ValidChain q := by
  classical
  let eT : Fin dm ↪ Fin 64 × Fin 8 := pairEmb bNew leaves
  let bNewSpec : BarSpec q dm := BarSpec.singleRow rNew hrNew eT w
  have hcross_leaf : ∀ a : Fin ch.mTot, ∀ b : Fin dm, ch.bs.r a = bNewSpec.r b → ch.bs.blk a = bNewSpec.blk b → ch.bs.lf a ≠ bNewSpec.lf b := by
    intro a b hr_eq _
    obtain ⟨j, hjr, _⟩ := ch.hrow_mem a
    have hlen_pos : 0 < ch.len := Nat.pos_of_ne_zero (fun h0 => by have := j.isLt; omega)
    have hlt_last := hlt hlen_pos
    have hge_last : (ch.rows ⟨ch.len - 1, by omega⟩).val ≤ (ch.rows j).val := by
      by_cases he : j.val = ch.len - 1
      · have : j = ⟨ch.len - 1, by omega⟩ := Fin.ext he; rw [this]
      · have := ch.hdec j ⟨ch.len - 1, by omega⟩ (by have := j.isLt; dsimp; omega); omega
    have hv := congrArg Fin.val hr_eq; dsimp [bNewSpec, BarSpec.singleRow] at hv
    rw [hjr] at hv; omega
  let bs' := ch.bs.append bNewSpec hcross hcross_leaf
  let c0 (i : Fin q) : Fin 17 × Fin q := (⟨rNew.val - 1, by have := rNew.isLt; unfold R_MID at *; omega⟩, i)
  let c1 (i : Fin q) : Fin 17 × Fin q := (⟨rNew.val, by have := rNew.isLt; unfold R_MID at *; omega⟩, i)
  let Enew : Finset (Fin 17 × Fin q) := match extraI with | none => ∅ | some i => {c0 i, c1 i}
  have hEnew_mem : ∀ c ∈ Enew, ∃ i, extraI = some i ∧ (c = c0 i ∨ c = c1 i) := by
    intro c hc
    cases extraI with
    | none => simp [Enew] at hc
    | some i =>
        dsimp only [Enew] at hc; simp only [Finset.mem_insert, Finset.mem_singleton] at hc
        exact ⟨i, rfl, hc⟩
  let E' : Finset (Fin 17 × Fin q) := ch.E ∪ Enew
  let vals' : E' → Fin 8 := fun ⟨c, hc⟩ =>
    if h : c ∈ ch.E then ch.vals ⟨c, h⟩
    else if c.1.val = rNew.val - 1 then ⟨bNew.val / 8, by omega⟩
    else ⟨bNew.val % 8, Nat.mod_lt _ (by decide)⟩
  let rows' : Fin (ch.len + 1) → Fin R_MID := Fin.snoc ch.rows rNew
  let blks' : Fin (ch.len + 1) → Fin 64 := Fin.snoc ch.blks bNew
  have hdec' : ∀ (j1 j2 : Fin (ch.len + 1)), j1.val < j2.val → (rows' j2).val < (rows' j1).val := by
    intro j1 j2 h12
    by_cases h2 : j2.val < ch.len
    · have h1 : j1.val < ch.len := by omega
      have e1 : rows' j1 = ch.rows ⟨j1.val, h1⟩ := (congrArg rows' (Fin.ext rfl : j1 = Fin.castSucc ⟨j1.val, h1⟩)).trans (Fin.snoc_castSucc _ _ _)
      have e2 : rows' j2 = ch.rows ⟨j2.val, h2⟩ := (congrArg rows' (Fin.ext rfl : j2 = Fin.castSucc ⟨j2.val, h2⟩)).trans (Fin.snoc_castSucc _ _ _)
      rw [e1, e2]; exact ch.hdec ⟨j1.val, h1⟩ ⟨j2.val, h2⟩ h12
    · have hj2 : j2 = Fin.last ch.len := Fin.ext (by have := j2.isLt; dsimp [Fin.last]; omega)
      have h1 : j1.val < ch.len := by omega
      have e1 : rows' j1 = ch.rows ⟨j1.val, h1⟩ := (congrArg rows' (Fin.ext rfl : j1 = Fin.castSucc ⟨j1.val, h1⟩)).trans (Fin.snoc_castSucc _ _ _)
      have e2 : rows' j2 = rNew := by rw [hj2]; exact Fin.snoc_last _ _
      rw [e1, e2]
      have hlen_pos : 0 < ch.len := by omega
      have hlt_l := hlt hlen_pos
      by_cases he : j1.val = ch.len - 1
      · have : (⟨j1.val, h1⟩ : Fin ch.len) = ⟨ch.len - 1, by omega⟩ := Fin.ext he; rw [this]; exact hlt_l
      · have := ch.hdec ⟨j1.val, h1⟩ ⟨ch.len - 1, by omega⟩ (by dsimp; omega); omega
  have hE'_disj : Disjoint E' (Finset.univ.biUnion fun a : Fin (ch.mTot + dm) => hit3Bar (bs'.r a) (bs'.hr a) (bs'.wi a)) := by
    rw [Finset.disjoint_left]
    intro c hc hbi
    obtain ⟨a, _, hab⟩ := Finset.mem_biUnion.mp hbi
    rcases Finset.mem_union.mp hc with hcE | hcNew
    · revert hab; refine Fin.addCases (fun a1 hab => ?_) (fun a2 hab => ?_) a
      · have hb1 : c ∈ hit3Bar (ch.bs.r a1) (ch.bs.hr a1) (ch.bs.wi a1) := by simpa [bs', BarSpec.append] using hab
        exact Finset.disjoint_left.mp ch.hE_disj hcE (Finset.mem_biUnion.mpr ⟨a1, Finset.mem_univ _, hb1⟩)
      · have hb2 : c ∈ hit3Bar rNew hrNew (w a2) := by simpa [bs', BarSpec.append, bNewSpec, BarSpec.singleRow] using hab
        exact Finset.disjoint_left.mp (hnew_disj_E a2) hb2 hcE
    · obtain ⟨i, hopt, hcNew'⟩ := hEnew_mem c hcNew
      obtain ⟨_, hne_w, hc0_not, hc1_not⟩ := hextra_ok i hopt
      revert hab; refine Fin.addCases (fun a1 hab => ?_) (fun a2 hab => ?_) a
      · have hb1 : c ∈ hit3Bar (ch.bs.r a1) (ch.bs.hr a1) (ch.bs.wi a1) := by simpa [bs', BarSpec.append] using hab
        have hm1 : c ∈ (Finset.univ.biUnion fun a : Fin ch.mTot => hit3Bar (ch.bs.r a) (ch.bs.hr a) (ch.bs.wi a)) ∪ ch.E :=
          Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨a1, Finset.mem_univ _, hb1⟩)
        rcases hcNew' with rfl | rfl
        · exact hc0_not hm1
        · exact hc1_not hm1
      · have hb2 : c ∈ hit3Bar rNew hrNew (w a2) := by simpa [bs', BarSpec.append, bNewSpec, BarSpec.singleRow] using hab
        simp only [hit3Bar, Finset.mem_insert, Finset.mem_singleton] at hb2
        rcases hcNew' with rfl | rfl <;> (rcases hb2 with h | h | h <;> exact hne_w a2 (congrArg Prod.snd h).symm)
  have hlast_eq : rows' ⟨ch.len + 1 - 1, by omega⟩ = rNew := by
    have : (⟨ch.len + 1 - 1, by omega⟩ : Fin (ch.len + 1)) = Fin.last ch.len := Fin.ext (by dsimp)
    rw [this]; exact Fin.snoc_last _ _
  have hprev_eq : ∀ h : 1 < ch.len + 1, rows' ⟨ch.len + 1 - 2, by omega⟩ = ch.rows ⟨ch.len - 1, by omega⟩ := fun h => by
    have : (⟨ch.len + 1 - 2, by omega⟩ : Fin (ch.len + 1)) = (⟨ch.len - 1, by omega⟩ : Fin ch.len).castSucc := Fin.ext (by dsimp; omega)
    rw [this]; exact Fin.snoc_castSucc _ _ _
  exact
    { len := ch.len + 1
      rows := rows'
      blks := blks'
      hpos := fun j => by
        by_cases hj : j.val < ch.len
        · have : rows' j = ch.rows ⟨j.val, hj⟩ := (congrArg rows' (Fin.ext rfl : j = Fin.castSucc ⟨j.val, hj⟩)).trans (Fin.snoc_castSucc _ _ _)
          rw [this]; exact ch.hpos _
        · have : j = Fin.last ch.len := Fin.ext (by have := j.isLt; dsimp [Fin.last]; omega)
          rw [this]; dsimp [rows']; rw [Fin.snoc_last]; exact hrNew
      hdec := hdec'
      mTot := ch.mTot + dm
      bs := bs'
      hrow_mem := fun a => Fin.addCases
        (fun a1 => by
          obtain ⟨j, hjr, hjb⟩ := ch.hrow_mem a1
          refine ⟨j.castSucc, ?_, ?_⟩
          · dsimp [bs', BarSpec.append, rows']; rw [Fin.append_left, Fin.snoc_castSucc]; exact hjr
          · dsimp [bs', BarSpec.append, blks']; rw [Fin.append_left, Fin.snoc_castSucc]; exact hjb)
        (fun a2 => ⟨Fin.last ch.len, by dsimp [bs', BarSpec.append, bNewSpec, BarSpec.singleRow, rows']; rw [Fin.append_right, Fin.snoc_last],
          by dsimp [bs', BarSpec.append, bNewSpec, BarSpec.singleRow, blks']; rw [Fin.append_right, Fin.snoc_last]; rfl⟩) a
      E := E'
      vals := vals'
      hE_disj := hE'_disj
      hE_loc := fun c hc => by
        rcases Finset.mem_union.mp hc with hcE | hcNew
        · obtain ⟨j, hj1, j', hj2⟩ := ch.hE_loc c hcE
          refine ⟨j.castSucc, ?_, j'.castSucc, ?_⟩
          · dsimp [rows']; rw [Fin.snoc_castSucc]; exact hj1
          · dsimp [rows']; rw [Fin.snoc_castSucc, Fin.snoc_castSucc]; exact hj2
        · obtain ⟨i, hopt, hcNew'⟩ := hEnew_mem c hcNew
          obtain ⟨⟨j2, hj2⟩, _, _, _⟩ := hextra_ok i hopt
          refine ⟨Fin.last ch.len, ?_, j2.castSucc, ?_⟩
          · dsimp [rows']; rw [Fin.snoc_last]
            rcases hcNew' with rfl | rfl
            · left; rfl
            · right; rfl
          · dsimp [rows']; rw [Fin.snoc_castSucc, Fin.snoc_last]; exact hj2
      Wlast := (Finset.univ.image w : Finset (Fin q)) ∪ extraI.toFinset
      Wlast2 := ch.Wlast
      hWlast_range := fun _ => hWcard
      hWlast_bars := fun _ a ha => by
        rw [hlast_eq] at ha
        revert ha; refine Fin.addCases (fun a1 ha => ?_) (fun a2 ha => ?_) a
        · exfalso
          have ha1 : ch.bs.r a1 = rNew := by simpa [bs', BarSpec.append] using ha
          obtain ⟨j, hjr, _⟩ := ch.hrow_mem a1
          have hlen_pos : 0 < ch.len := Nat.pos_of_ne_zero (fun h0 => by have := j.isLt; omega)
          have hlt_l := hlt hlen_pos
          have hge_l : (ch.rows ⟨ch.len - 1, by omega⟩).val ≤ (ch.rows j).val := by
            by_cases he : j.val = ch.len - 1
            · have : j = ⟨ch.len - 1, by omega⟩ := Fin.ext he; rw [this]
            · have := ch.hdec j ⟨ch.len - 1, by omega⟩ (by have := j.isLt; dsimp; omega); omega
          have hv := congrArg Fin.val (hjr.symm.trans ha1); omega
        · have hwi : bs'.wi (Fin.natAdd ch.mTot a2) = w a2 := by simp [bs', BarSpec.append, bNewSpec, BarSpec.singleRow]
          rw [hwi]; exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨a2, Finset.mem_univ _, rfl⟩)
      hWlast2_range := fun h => ch.hWlast_range (by omega)
      hWlast2_bars := fun h a ha => by
        rw [hprev_eq h] at ha
        revert ha; refine Fin.addCases (fun a1 ha => ?_) (fun a2 ha => ?_) a
        · have ha1 : ch.bs.r a1 = ch.rows ⟨ch.len - 1, by omega⟩ := by
            simpa [bs', BarSpec.append] using ha
          simpa [bs', BarSpec.append] using ch.hWlast_bars (by omega) a1 ha1
        · exfalso
          have hlt_l := hlt (by omega)
          have ha2 : rNew = ch.rows ⟨ch.len - 1, by omega⟩ := by
            simpa [bs', BarSpec.append, bNewSpec, BarSpec.singleRow] using ha
          have hv := congrArg Fin.val ha2; omega
      hWlast2_disj := fun h hadj => by
        rw [hlast_eq, hprev_eq h] at hadj
        exact hWdisj (by omega) hadj
      hE_ge := fun _ c hc => by
        rw [hlast_eq]
        rcases Finset.mem_union.mp hc with hcE | hcNew
        · obtain ⟨j, _, _⟩ := ch.hE_loc c hcE
          have hlen_pos : 0 < ch.len := Nat.pos_of_ne_zero (fun h0 => by have := j.isLt; omega)
          have h1 := ch.hE_ge hlen_pos c hcE
          have h2 := hlt hlen_pos
          omega
        · obtain ⟨i, _, hcNew'⟩ := hEnew_mem c hcNew
          rcases hcNew' with rfl | rfl <;> dsimp [c0, c1] <;> omega
      hE_m1 := fun _ c hc hrow => by
        rw [hlast_eq] at hrow
        rcases Finset.mem_union.mp hc with hcE | hcNew
        · exfalso
          obtain ⟨j, _, _⟩ := ch.hE_loc c hcE
          have hlen_pos : 0 < ch.len := Nat.pos_of_ne_zero (fun h0 => by have := j.isLt; omega)
          have h1 := ch.hE_ge hlen_pos c hcE
          have h2 := hlt hlen_pos
          omega
        · obtain ⟨i, hopt, hcNew'⟩ := hEnew_mem c hcNew
          rcases hcNew' with rfl | rfl <;> (dsimp only [c0, c1]; exact Finset.mem_union_right _ (by simp [hopt]))
      hE_eq := fun _ c hc hrow => by
        rw [hlast_eq] at hrow
        rcases Finset.mem_union.mp hc with hcE | hcNew
        · right
          obtain ⟨j, _, _⟩ := ch.hE_loc c hcE
          have hlen_pos : 0 < ch.len := Nat.pos_of_ne_zero (fun h0 => by have := j.isLt; omega)
          have h1 := ch.hE_ge hlen_pos c hcE
          have h2 := hlt hlen_pos
          have hadj : rNew.val + 1 = (ch.rows ⟨ch.len - 1, by omega⟩).val := by omega
          refine ⟨by omega, ?_, ch.hE_m1 hlen_pos c hcE (by omega)⟩
          rw [hlast_eq, hprev_eq (by omega)]; exact hadj
        · left
          obtain ⟨i, hopt, hcNew'⟩ := hEnew_mem c hcNew
          rcases hcNew' with rfl | rfl <;> (dsimp only [c0, c1]; exact Finset.mem_union_right _ (by simp [hopt])) }

/-- Exact weight formula for `ValidChain.extend`: multiplies `ch.wt` by `(512^dm)⁻¹` (and `64⁻¹` if `extraI = some i`)! -/
theorem ValidChain.wt_extend {q : Nat} (ch : ValidChain q)
    (rNew : Fin R_MID) (hrNew : 1 ≤ rNew.val) (bNew : Fin 64)
    (hlt : ∀ h : 0 < ch.len, rNew.val < (ch.rows ⟨ch.len - 1, by omega⟩).val)
    (dm : Nat) (leaves : Fin dm ↪ Fin 8) (w : Fin dm ↪ Fin q) (extraI : Option (Fin q))
    (hcross hnew_disj_E hextra_ok hWcard hWdisj) :
    (ch.extend rNew hrNew bNew hlt dm leaves w extraI hcross hnew_disj_E hextra_ok hWcard hWdisj).wt =
      ch.wt * ((512 : ℚ) ^ dm)⁻¹ * (if extraI.isSome then (64 : ℚ)⁻¹ else 1) := by
  classical
  unfold ValidChain.wt ValidChain.extend
  cases extraI with
  | none =>
      dsimp only
      simp only [Finset.union_empty, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, mul_one]
      rw [pow_add, mul_inv]; ring
  | some i =>
      dsimp only
      obtain ⟨_, _, hc0_not, hc1_not⟩ := hextra_ok i rfl
      have hne : ((⟨rNew.val - 1, by have := rNew.isLt; unfold R_MID at *; omega⟩ : Fin 17), i) ≠
                 ((⟨rNew.val, by have := rNew.isLt; unfold R_MID at *; omega⟩ : Fin 17), i) := by
        intro h; have := congrArg (fun p : Fin 17 × Fin q => p.1.val) h; dsimp at this; omega
      have hdisjE : Disjoint ch.E {(⟨rNew.val - 1, by have := rNew.isLt; unfold R_MID at *; omega⟩, i),
                                   (⟨rNew.val, by have := rNew.isLt; unfold R_MID at *; omega⟩, i)} := by
        rw [Finset.disjoint_right]; intro c hc hcE
        simp only [Finset.mem_insert, Finset.mem_singleton] at hc
        rcases hc with rfl | rfl
        · exact hc0_not (Finset.mem_union_right _ hcE)
        · exact hc1_not (Finset.mem_union_right _ hcE)
      have hcard : (ch.E ∪ {(⟨rNew.val - 1, by have := rNew.isLt; unfold R_MID at *; omega⟩, i),
                            (⟨rNew.val, by have := rNew.isLt; unfold R_MID at *; omega⟩, i)}).card = ch.E.card + 2 := by
        rw [Finset.card_union_of_disjoint hdisjE, Finset.card_pair hne]
      simp only [Option.isSome_some, ↓reduceIte]
      rw [hcard, pow_add, pow_add, mul_inv, mul_inv]
      norm_num; ring

theorem ValidChain.hit_extend {q : Nat} (ch : ValidChain q)
    (rNew : Fin R_MID) (hrNew : 1 ≤ rNew.val) (bNew : Fin 64)
    (hlt : ∀ h : 0 < ch.len, rNew.val < (ch.rows ⟨ch.len - 1, by omega⟩).val)
    (dm : Nat) (leaves : Fin dm ↪ Fin 8) (w : Fin dm ↪ Fin q) (extraI : Option (Fin q))
    (hcross hnew_disj_E hextra_ok hWcard hWdisj) (g : Fin 17 × Fin q → Fin 8) :
    (ch.extend rNew hrNew bNew hlt dm leaves w extraI hcross hnew_disj_E hextra_ok hWcard hWdisj).hit g ↔
      ch.hit g ∧ (∀ b : Fin dm, Hit3Grid g rNew hrNew (w b) bNew (leaves b)) ∧
        (∀ i, extraI = some i →
          g (⟨rNew.val - 1, by have := rNew.isLt; unfold R_MID at *; omega⟩, i) = ⟨bNew.val / 8, by omega⟩ ∧
          g (⟨rNew.val, by have := rNew.isLt; unfold R_MID at *; omega⟩, i) = ⟨bNew.val % 8, Nat.mod_lt _ (by decide)⟩) := by
  classical
  unfold ValidChain.hit ValidChain.extend
  dsimp only
  erw [BarSpec.hit_append]
  constructor
  · rintro ⟨⟨h1, h2⟩, hE⟩
    refine ⟨⟨h1, fun c => by
      have hv := hE ⟨c.1, Finset.mem_union_left _ c.2⟩
      simpa [c.2] using hv⟩, fun b => h2 b, fun i hi => ?_⟩
    subst hi
    obtain ⟨_, _, hc0_not, hc1_not⟩ := hextra_ok i rfl
    have hc0_nE : (⟨rNew.val - 1, by have := rNew.isLt; unfold R_MID at *; omega⟩, i) ∉ ch.E :=
      fun hm => hc0_not (Finset.mem_union_right _ hm)
    have hc1_nE : (⟨rNew.val, by have := rNew.isLt; unfold R_MID at *; omega⟩, i) ∉ ch.E :=
      fun hm => hc1_not (Finset.mem_union_right _ hm)
    have hv0 := hE ⟨(⟨rNew.val - 1, by have := rNew.isLt; unfold R_MID at *; omega⟩, i),
      Finset.mem_union_right _ (Finset.mem_insert_self _ _)⟩
    have hv1 := hE ⟨(⟨rNew.val, by have := rNew.isLt; unfold R_MID at *; omega⟩, i),
      Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩
    rw [dif_neg hc0_nE, if_pos rfl] at hv0
    rw [dif_neg hc1_nE, if_neg (by dsimp; omega)] at hv1
    exact ⟨hv0, hv1⟩
  · rintro ⟨⟨h1, hE1⟩, h2, hEx⟩
    refine ⟨⟨h1, fun b => h2 b⟩, fun ⟨c, hc⟩ => ?_⟩
    by_cases hcE : c ∈ ch.E
    · rw [dif_pos hcE]; exact hE1 ⟨c, hcE⟩
    · rw [dif_neg hcE]
      have hcNew := (Finset.mem_union.mp hc).resolve_left hcE
      cases extraI with
      | none => dsimp only at hcNew; simp at hcNew
      | some i =>
          dsimp only at hcNew; simp only [Finset.mem_insert, Finset.mem_singleton] at hcNew
          rcases hcNew with rfl | rfl
          · rw [if_pos rfl]; exact (hEx i rfl).1
          · rw [if_neg (by dsimp; omega)]; exact (hEx i rfl).2

/-! ### 3. Inductive Single-Step List Extension (`nextChains`) & Exact Weight Bound (`exactNextOrdNoSR2`) -/

open Classical in
private noncomputable def ncFar {q : Nat} (ch : ValidChain q) : List (ValidChain q) :=
  let farRows : List (Fin R_MID) :=
    (rowsPos.filter fun r : Fin R_MID => ∀ h : 0 < ch.len, r.val + 3 ≤ (ch.rows ⟨ch.len - 1, by omega⟩).val).toList
  farRows.attach.flatMap fun ⟨rNew, hrMem⟩ =>
    let hf := Finset.mem_filter.mp (Finset.mem_toList.mp hrMem)
    have hrPos : 1 ≤ rNew.val := (Finset.mem_filter.mp hf.1).2
    have hfar : ∀ h : 0 < ch.len, rNew.val + 3 ≤ (ch.rows ⟨ch.len - 1, by omega⟩).val := hf.2
    (Finset.univ : Finset (Fin 64)).toList.flatMap fun bNew =>
      (Finset.univ : Finset (Fin 8 ↪ Fin q)).toList.map fun w =>
        ch.extend rNew hrPos bNew (fun h => by have := hfar h; omega) 8 (Function.Embedding.refl _) w none
          (fun a _ => Or.inr (Or.inr (by
            obtain ⟨j, hjr, _⟩ := ch.hrow_mem a
            have hlen_pos : 0 < ch.len := Nat.pos_of_ne_zero (fun h0 => by have := j.isLt; omega)
            have hge : (ch.rows ⟨ch.len - 1, by omega⟩).val ≤ (ch.rows j).val := by
              by_cases he : j.val = ch.len - 1
              · have : j = ⟨ch.len - 1, by omega⟩ := Fin.ext he; rw [this]
              · have := ch.hdec j ⟨ch.len - 1, by omega⟩ (by have := j.isLt; dsimp; omega); omega
            have := hfar hlen_pos; rw [hjr]; omega)))
          (fun b => Finset.disjoint_left.mpr fun c hc hcE => by
            obtain ⟨j, _, _⟩ := ch.hE_loc c hcE
            have hlen_pos : 0 < ch.len := Nat.pos_of_ne_zero (fun h0 => by have := j.isLt; omega)
            have h1 := ch.hE_ge hlen_pos c hcE; have h2 := hfar hlen_pos
            simp only [hit3Bar, Finset.mem_insert, Finset.mem_singleton] at hc
            rcases hc with rfl | rfl | rfl <;> dsimp at h1 <;> omega)
          (fun _ h => by simp at h)
          (by rw [Option.toFinset_none, Finset.union_empty, Finset.card_image_of_injective _ w.injective, Finset.card_univ, Fintype.card_fin]; omega)
          (fun h hadj => by exfalso; have := hfar h; omega)

open Classical in
private noncomputable def ncAdj1NonPar {q : Nat} (ch : ValidChain q) (hlen0 : ch.len ≠ 0) : List (ValidChain q) :=
  have hlen_pos : 0 < ch.len := Nat.pos_of_ne_zero hlen0
  let rLast := ch.rows ⟨ch.len - 1, by omega⟩
  let bLast := ch.blks ⟨ch.len - 1, by omega⟩
  if hr1 : 2 ≤ rLast.val then
    let rNew : Fin R_MID := ⟨rLast.val - 1, by have := rLast.isLt; unfold R_MID at *; omega⟩
    let excl : Finset (Fin q) :=
      if h2 : 1 < ch.len ∧ rLast.val + 1 = (ch.rows ⟨ch.len - 2, by omega⟩).val then ch.Wlast ∪ ch.Wlast2 else ch.Wlast
    (Finset.univ \ parentBlks bLast).toList.flatMap fun bNew =>
      (Finset.univ : Finset (Fin 8 ↪ ↥(Finset.univ \ excl : Finset (Fin q)))).toList.map fun w =>
        let w' : Fin 8 ↪ Fin q := w.trans (Function.Embedding.subtype _)
        have hw_not_excl : ∀ b : Fin 8, w' b ∉ excl := fun b => (Finset.mem_sdiff.mp (w b).2).2
        have hw_not_W1 : ∀ b : Fin 8, w' b ∉ ch.Wlast := fun b hm => hw_not_excl b (by
          dsimp [excl]; split_ifs; exact Finset.mem_union_left _ hm; exact hm)
        ch.extend rNew (by dsimp [rNew]; omega) bNew (fun _ => by dsimp [rNew, rLast]; omega)
          8 (Function.Embedding.refl _) w' none
          (fun a b => by
            obtain ⟨j, hjr, _⟩ := ch.hrow_mem a
            by_cases hj : j.val = ch.len - 1
            · left; have he : j = ⟨ch.len - 1, by omega⟩ := Fin.ext hj
              have haW : ch.bs.wi a ∈ ch.Wlast := ch.hWlast_bars hlen_pos a (by rw [hjr, he])
              exact fun heq => hw_not_W1 b (heq ▸ haW)
            · by_cases hj2 : 1 < ch.len ∧ j.val = ch.len - 2 ∧ rLast.val + 1 = (ch.rows ⟨ch.len - 2, by omega⟩).val
              · left; have he : j = ⟨ch.len - 2, by omega⟩ := Fin.ext hj2.2.1
                have haW2 : ch.bs.wi a ∈ ch.Wlast2 := ch.hWlast2_bars hj2.1 a (hjr.trans (congrArg ch.rows he))
                have hexcl2 : excl = ch.Wlast ∪ ch.Wlast2 := by dsimp [excl]; rw [if_pos (And.intro hj2.1 hj2.2.2)]
                exact fun heq => hw_not_excl b (by rw [hexcl2]; exact Finset.mem_union_right _ (heq ▸ haW2))
              · right; right; rw [hjr]; dsimp [rNew]
                by_cases h1lt : 1 < ch.len
                · by_cases he2 : j.val = ch.len - 2
                  · have : j = ⟨ch.len - 2, by omega⟩ := Fin.ext he2; rw [this]
                    have hlt1 := ch.hdec ⟨ch.len - 2, by omega⟩ ⟨ch.len - 1, by omega⟩ (by dsimp; omega)
                    have hne_adj : rLast.val + 1 ≠ (ch.rows ⟨ch.len - 2, by omega⟩).val := fun h => hj2 ⟨h1lt, he2, h⟩
                    dsimp [rLast] at hne_adj ⊢; omega
                  · have h1 := ch.hdec j ⟨ch.len - 2, by omega⟩ (by have := j.isLt; dsimp; omega)
                    have h2 := ch.hdec ⟨ch.len - 2, by omega⟩ ⟨ch.len - 1, by omega⟩ (by dsimp; omega)
                    dsimp [rLast]; omega
                · have := j.isLt; omega)
          (fun b => Finset.disjoint_left.mpr fun c hc hcE => by
            have h1 := ch.hE_ge hlen_pos c hcE
            simp only [hit3Bar, Finset.mem_insert, Finset.mem_singleton] at hc
            rcases hc with hc | hc | hc
            · rw [hc] at h1; dsimp [rNew, rLast] at h1; omega
            · have hm := ch.hE_m1 hlen_pos c hcE (by rw [hc])
              rw [hc] at hm; exact hw_not_W1 b hm
            · rcases ch.hE_eq hlen_pos c hcE (by rw [hc]; dsimp [rNew, rLast]; omega) with hW1 | ⟨h2, hadj, hW2⟩
              · rw [hc] at hW1; exact hw_not_W1 b hW1
              · have hexcl2 : excl = ch.Wlast ∪ ch.Wlast2 := by dsimp [excl]; rw [if_pos (And.intro h2 hadj)]
                rw [hc] at hW2; exact hw_not_excl b (by rw [hexcl2]; exact Finset.mem_union_right _ hW2))
          (fun _ h => by simp at h)
          (by rw [Option.toFinset_none, Finset.union_empty, Finset.card_image_of_injective _ w'.injective, Finset.card_univ, Fintype.card_fin]; omega)
          (fun _ _ => by
            rw [Option.toFinset_none, Finset.union_empty, Finset.disjoint_left]
            intro i hi; obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hi; exact hw_not_W1 b)
  else []

open Classical in
private noncomputable def ncAdj1 {q : Nat} (ch : ValidChain q) (hlen0 : ch.len ≠ 0) : List (ValidChain q) :=
  have hlen_pos : 0 < ch.len := Nat.pos_of_ne_zero hlen0
  let rLast := ch.rows ⟨ch.len - 1, by omega⟩
  let bLast := ch.blks ⟨ch.len - 1, by omega⟩
  if hcond : 2 ≤ rLast.val ∧ (∀ h2 : 1 < ch.len, rLast.val + 1 ≠ (ch.rows ⟨ch.len - 2, by omega⟩).val) then
    let rNew : Fin R_MID := ⟨rLast.val - 1, by have := rLast.isLt; unfold R_MID at *; omega⟩
    (parentBlks bLast).toList.flatMap fun bNew =>
      (Finset.univ : Finset (Fin 7 ↪ ↥(Finset.univ \ ch.Wlast : Finset (Fin q)))).toList.map fun w =>
        let w' : Fin 7 ↪ Fin q := w.trans (Function.Embedding.subtype _)
        have hw_not_W1 : ∀ b : Fin 7, w' b ∉ ch.Wlast := fun b => (Finset.mem_sdiff.mp (w b).2).2
        ch.extend rNew (by dsimp [rNew]; omega) bNew (fun _ => by dsimp [rNew, rLast]; omega)
          7 (leavesAvoiding1 ⟨bLast.val % 8, Nat.mod_lt _ (by decide)⟩) w' none
          (fun a b => by
            obtain ⟨j, hjr, _⟩ := ch.hrow_mem a
            by_cases hj : j.val = ch.len - 1
            · left; have he : j = ⟨ch.len - 1, by omega⟩ := Fin.ext hj
              exact fun heq => hw_not_W1 b (heq ▸ ch.hWlast_bars hlen_pos a (by rw [hjr, he]))
            · right; right; rw [hjr]; dsimp [rNew]
              have h1lt : 1 < ch.len := by have := j.isLt; omega
              by_cases he2 : j.val = ch.len - 2
              · have : j = ⟨ch.len - 2, by omega⟩ := Fin.ext he2; rw [this]
                have hlt1 := ch.hdec ⟨ch.len - 2, by omega⟩ ⟨ch.len - 1, by omega⟩ (by dsimp; omega)
                have hne := hcond.2 h1lt; dsimp [rLast] at hne ⊢; omega
              · have h1 := ch.hdec j ⟨ch.len - 2, by omega⟩ (by have := j.isLt; dsimp; omega)
                have h2 := ch.hdec ⟨ch.len - 2, by omega⟩ ⟨ch.len - 1, by omega⟩ (by dsimp; omega)
                dsimp [rLast]; omega)
          (fun b => Finset.disjoint_left.mpr fun c hc hcE => by
            have h1 := ch.hE_ge hlen_pos c hcE
            simp only [hit3Bar, Finset.mem_insert, Finset.mem_singleton] at hc
            rcases hc with hc | hc | hc
            · rw [hc] at h1; dsimp [rNew, rLast] at h1; omega
            · have hm := ch.hE_m1 hlen_pos c hcE (by rw [hc])
              rw [hc] at hm; exact hw_not_W1 b hm
            · rcases ch.hE_eq hlen_pos c hcE (by rw [hc]; dsimp [rNew, rLast]; omega) with hW1 | ⟨h2, hadj, _⟩
              · rw [hc] at hW1; exact hw_not_W1 b hW1
              · exact absurd hadj (hcond.2 h2))
          (fun _ h => by simp at h)
          (by rw [Option.toFinset_none, Finset.union_empty, Finset.card_image_of_injective _ w'.injective, Finset.card_univ, Fintype.card_fin]; omega)
          (fun _ _ => by
            rw [Option.toFinset_none, Finset.union_empty, Finset.disjoint_left]
            intro i hi; obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hi; exact hw_not_W1 b)
  else []

open Classical in
private noncomputable def ncAdj2 {q : Nat} (ch : ValidChain q) (hlen0 : ch.len ≠ 0) : List (ValidChain q) :=
  have hlen_pos : 0 < ch.len := Nat.pos_of_ne_zero hlen0
  let rLast := ch.rows ⟨ch.len - 1, by omega⟩
  let bLast := ch.blks ⟨ch.len - 1, by omega⟩
  if hr2 : 3 ≤ rLast.val then
    let rNew : Fin R_MID := ⟨rLast.val - 2, by have := rLast.isLt; unfold R_MID at *; omega⟩
    (Finset.univ : Finset (Fin 64)).toList.flatMap fun bNew =>
      (Finset.univ : Finset (Fin 7 ↪ ↥(Finset.univ \ ch.Wlast : Finset (Fin q)))).toList.map fun w =>
        let w' : Fin 7 ↪ Fin q := w.trans (Function.Embedding.subtype _)
        have hw_not_W1 : ∀ b : Fin 7, w' b ∉ ch.Wlast := fun b => (Finset.mem_sdiff.mp (w b).2).2
        ch.extend rNew (by dsimp [rNew]; omega) bNew (fun _ => by dsimp [rNew, rLast]; omega)
          7 (leavesAvoiding1 ⟨bLast.val / 8, by omega⟩) w' none
          (fun a b => by
            obtain ⟨j, hjr, _⟩ := ch.hrow_mem a
            by_cases hj : j.val = ch.len - 1
            · left; have he : j = ⟨ch.len - 1, by omega⟩ := Fin.ext hj
              exact fun heq => hw_not_W1 b (heq ▸ ch.hWlast_bars hlen_pos a (by rw [hjr, he]))
            · right; right; rw [hjr]; dsimp [rNew]
              have hlt1 := ch.hdec j ⟨ch.len - 1, by omega⟩ (by have := j.isLt; dsimp; omega)
              dsimp [rLast]; omega)
          (fun b => Finset.disjoint_left.mpr fun c hc hcE => by
            have h1 := ch.hE_ge hlen_pos c hcE
            simp only [hit3Bar, Finset.mem_insert, Finset.mem_singleton] at hc
            rcases hc with hc | hc | hc
            · rw [hc] at h1; dsimp [rNew, rLast] at h1; omega
            · rw [hc] at h1; dsimp [rNew, rLast] at h1; omega
            · have hm := ch.hE_m1 hlen_pos c hcE (by rw [hc]; dsimp [rNew, rLast]; omega)
              rw [hc] at hm; exact hw_not_W1 b hm)
          (fun _ h => by simp at h)
          (by rw [Option.toFinset_none, Finset.union_empty, Finset.card_image_of_injective _ w'.injective, Finset.card_univ, Fintype.card_fin]; omega)
          (fun _ hadj => by exfalso; dsimp [rNew, rLast] at hadj; omega)
  else []

open Classical in
private noncomputable def ncBoth {q : Nat} (ch : ValidChain q) (hlen0 : ch.len ≠ 0) : List (ValidChain q) :=
  have hlen_pos : 0 < ch.len := Nat.pos_of_ne_zero hlen0
  let rLast := ch.rows ⟨ch.len - 1, by omega⟩
  let bLast := ch.blks ⟨ch.len - 1, by omega⟩
  if hboth : 2 ≤ rLast.val ∧ 1 < ch.len ∧ rLast.val + 1 = (ch.rows ⟨ch.len - 2, by omega⟩).val then
    let rNew : Fin R_MID := ⟨rLast.val - 1, by have := rLast.isLt; unfold R_MID at *; omega⟩
    let bLast2 := ch.blks ⟨ch.len - 2, by omega⟩
    let excl := ch.Wlast ∪ ch.Wlast2
    have hcross_excl : ∀ {dm : Nat} (w' : Fin dm ↪ Fin q) (_ : ∀ b : Fin dm, w' b ∉ excl) (a : Fin ch.mTot) (b : Fin dm),
        ch.bs.wi a ≠ w' b ∨ (ch.bs.r a).val + 3 ≤ rNew.val ∨ rNew.val + 3 ≤ (ch.bs.r a).val := fun w' hw_all a b => by
      have hw_ne : w' b ∉ excl := hw_all b
      obtain ⟨j, hjr, _⟩ := ch.hrow_mem a
      by_cases hj : j.val = ch.len - 1
      · left; have he : j = ⟨ch.len - 1, by omega⟩ := Fin.ext hj
        exact fun heq => hw_ne (Finset.mem_union_left _ (heq ▸ ch.hWlast_bars hlen_pos a (by rw [hjr, he])))
      · by_cases hj2 : j.val = ch.len - 2
        · left; have he : j = ⟨ch.len - 2, by omega⟩ := Fin.ext hj2
          exact fun heq => hw_ne (Finset.mem_union_right _ (heq ▸ ch.hWlast2_bars hboth.2.1 a (by rw [hjr, he])))
        · right; right; rw [hjr]; dsimp [rNew]
          have h1 := ch.hdec j ⟨ch.len - 2, by omega⟩ (by have := j.isLt; dsimp; omega)
          have h2 := hboth.2.2; dsimp [rLast] at h2 ⊢; omega
    have hE_excl : ∀ {dm : Nat} (w' : Fin dm ↪ Fin q) (_ : ∀ b : Fin dm, w' b ∉ excl) (b : Fin dm),
        Disjoint (hit3Bar rNew (by dsimp [rNew]; omega) (w' b)) ch.E := fun w' hw_all b => by
      have hw_ne : w' b ∉ excl := hw_all b
      refine Finset.disjoint_left.mpr fun c hc hcE => ?_
      have h1 := ch.hE_ge hlen_pos c hcE
      simp only [hit3Bar, Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with hc | hc | hc
      · rw [hc] at h1; dsimp [rNew, rLast] at h1; omega
      · have hm := ch.hE_m1 hlen_pos c hcE (by rw [hc])
        rw [hc] at hm; exact hw_ne (Finset.mem_union_left _ hm)
      · rcases ch.hE_eq hlen_pos c hcE (by rw [hc]; dsimp [rNew, rLast]; omega) with hW1 | ⟨_, _, hW2⟩
        · rw [hc] at hW1; exact hw_ne (Finset.mem_union_left _ hW1)
        · rw [hc] at hW2; exact hw_ne (Finset.mem_union_right _ hW2)
    have hextra_i : ∀ i ∈ ch.Wlast2,
        ((⟨rNew.val - 1, by have := rNew.isLt; unfold R_MID at *; omega⟩, i) ∉
          (Finset.univ.biUnion fun a : Fin ch.mTot => hit3Bar (ch.bs.r a) (ch.bs.hr a) (ch.bs.wi a)) ∪ ch.E) ∧
        ((⟨rNew.val, by have := rNew.isLt; unfold R_MID at *; omega⟩, i) ∉
          (Finset.univ.biUnion fun a : Fin ch.mTot => hit3Bar (ch.bs.r a) (ch.bs.hr a) (ch.bs.wi a)) ∪ ch.E) := by
      intro i hiW2
      have hi_not_W1 : i ∉ ch.Wlast := Finset.disjoint_right.mp (ch.hWlast2_disj hboth.2.1 hboth.2.2) hiW2
      have hnot : ∀ (k : Fin 17), k.val = rNew.val - 1 ∨ k.val = rNew.val →
          (k, i) ∉ (Finset.univ.biUnion fun a : Fin ch.mTot => hit3Bar (ch.bs.r a) (ch.bs.hr a) (ch.bs.wi a)) ∪ ch.E := by
        intro k hk hm
        rcases Finset.mem_union.mp hm with hbi | hcE
        · obtain ⟨a, _, hab⟩ := Finset.mem_biUnion.mp hbi
          obtain ⟨j, hjr, _⟩ := ch.hrow_mem a
          simp only [hit3Bar, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hab
          have hge_l : (ch.rows ⟨ch.len - 1, by omega⟩).val ≤ (ch.rows j).val := by
            by_cases he : j.val = ch.len - 1
            · have : j = ⟨ch.len - 1, by omega⟩ := Fin.ext he; rw [this]
            · have := ch.hdec j ⟨ch.len - 1, by omega⟩ (by have := j.isLt; dsimp; omega); omega
          rcases hab with ⟨ek, ei⟩ | ⟨ek, ei⟩ | ⟨ek, ei⟩
          · have hv := congrArg Fin.val ek; dsimp at hv
            have hj_last : j = ⟨ch.len - 1, by omega⟩ := by
              by_contra hne
              have hne_val : j.val ≠ ch.len - 1 := fun hv' => hne (Fin.ext hv')
              have := ch.hdec j ⟨ch.len - 1, by omega⟩ (by have := j.isLt; dsimp; omega)
              dsimp [rNew, rLast] at hk; rw [hjr] at hv; omega
            exact hi_not_W1 (ei ▸ ch.hWlast_bars hlen_pos a (by rw [hjr, hj_last]))
          · have hv := congrArg Fin.val ek; dsimp at hv; rw [hjr] at hv; dsimp [rNew, rLast] at hk; omega
          · have hv := congrArg Fin.val ek; dsimp at hv; rw [hjr] at hv; dsimp [rNew, rLast] at hk; omega
        · have h1 := ch.hE_ge hlen_pos (k, i) hcE
          rcases hk with hk0 | hk1
          · have := hboth.1; dsimp [rNew, rLast] at hk0 h1; omega
          · exact hi_not_W1 (ch.hE_m1 hlen_pos (k, i) hcE (by dsimp [rNew, rLast] at hk1 ⊢; omega))
      exact ⟨hnot _ (Or.inl rfl), hnot _ (Or.inr rfl)⟩
    let br4a : List (ValidChain q) :=
      (parentBlks bLast).toList.flatMap fun bNew =>
        (Finset.univ : Finset (Fin 7 ↪ ↥(Finset.univ \ excl : Finset (Fin q)))).toList.map fun w =>
          let w' : Fin 7 ↪ Fin q := w.trans (Function.Embedding.subtype _)
          ch.extend rNew (by dsimp [rNew]; omega) bNew (fun _ => by dsimp [rNew, rLast]; omega)
            7 (leavesAvoiding1 ⟨bLast.val % 8, Nat.mod_lt _ (by decide)⟩) w' none
            (hcross_excl w' (fun b => (Finset.mem_sdiff.mp (w b).2).2)) (hE_excl w' (fun b => (Finset.mem_sdiff.mp (w b).2).2)) (fun _ h => by simp at h)
            (by rw [Option.toFinset_none, Finset.union_empty, Finset.card_image_of_injective _ w'.injective, Finset.card_univ, Fintype.card_fin]; omega)
            (fun _ _ => by
              rw [Option.toFinset_none, Finset.union_empty, Finset.disjoint_left]
              intro i hi; obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hi
              exact fun hm => (Finset.mem_sdiff.mp (w b).2).2 (Finset.mem_union_left _ hm))
    let br4b : List (ValidChain q) :=
      (parentBlks bLast).toList.flatMap fun bNew =>
        ch.Wlast2.toList.attach.flatMap fun ⟨i, hiM⟩ =>
          have hiW2 : i ∈ ch.Wlast2 := Finset.mem_toList.mp hiM
          (Finset.univ : Finset (Fin 6 ↪ ↥(Finset.univ \ excl : Finset (Fin q)))).toList.map fun w =>
            let w' : Fin 6 ↪ Fin q := w.trans (Function.Embedding.subtype _)
            have hne_i : ∀ b : Fin 6, w' b ≠ i := fun b heq =>
              (Finset.mem_sdiff.mp (w b).2).2 (Finset.mem_union_right _ (by change (w b).1 = i at heq; rw [heq]; exact hiW2))
            ch.extend rNew (by dsimp [rNew]; omega) bNew (fun _ => by dsimp [rNew, rLast]; omega)
              6 (leavesAvoiding2 ⟨bLast.val % 8, Nat.mod_lt _ (by decide)⟩ ⟨bLast2.val / 8, by omega⟩) w' (some i)
              (hcross_excl w' (fun b => (Finset.mem_sdiff.mp (w b).2).2)) (hE_excl w' (fun b => (Finset.mem_sdiff.mp (w b).2).2))
              (fun i' hi' => by
                cases hi'
                exact ⟨⟨⟨ch.len - 2, by omega⟩, by dsimp [rNew, rLast]; have := hboth.2.2; omega⟩, hne_i, hextra_i i hiW2⟩)
              (by
                have hdisj_i : Disjoint (Finset.univ.image w' : Finset (Fin q)) {i} := by
                  rw [Finset.disjoint_singleton_right, Finset.mem_image]; rintro ⟨b, _, hb⟩; exact hne_i b hb
                rw [Option.toFinset_some, Finset.card_union_of_disjoint hdisj_i,
                  Finset.card_image_of_injective _ w'.injective, Finset.card_univ, Fintype.card_fin, Finset.card_singleton]
                omega)
              (fun _ _ => by
                rw [Option.toFinset_some, Finset.disjoint_union_left]
                refine ⟨Finset.disjoint_left.mpr fun x hx hm => ?_,
                  Finset.disjoint_singleton_left.mpr (Finset.disjoint_right.mp (ch.hWlast2_disj hboth.2.1 hboth.2.2) hiW2)⟩
                obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hx
                exact (Finset.mem_sdiff.mp (w b).2).2 (Finset.mem_union_left _ hm))
    let br4c : List (ValidChain q) :=
      (Finset.univ \ parentBlks bLast).toList.flatMap fun bNew =>
        ch.Wlast2.toList.attach.flatMap fun ⟨i, hiM⟩ =>
          have hiW2 : i ∈ ch.Wlast2 := Finset.mem_toList.mp hiM
          (Finset.univ : Finset (Fin 7 ↪ ↥(Finset.univ \ excl : Finset (Fin q)))).toList.map fun w =>
            let w' : Fin 7 ↪ Fin q := w.trans (Function.Embedding.subtype _)
            have hne_i : ∀ b : Fin 7, w' b ≠ i := fun b heq =>
              (Finset.mem_sdiff.mp (w b).2).2 (Finset.mem_union_right _ (by change (w b).1 = i at heq; rw [heq]; exact hiW2))
            ch.extend rNew (by dsimp [rNew]; omega) bNew (fun _ => by dsimp [rNew, rLast]; omega)
              7 (leavesAvoiding1 ⟨bLast2.val / 8, by omega⟩) w' (some i)
              (hcross_excl w' (fun b => (Finset.mem_sdiff.mp (w b).2).2)) (hE_excl w' (fun b => (Finset.mem_sdiff.mp (w b).2).2))
              (fun i' hi' => by
                cases hi'
                exact ⟨⟨⟨ch.len - 2, by omega⟩, by dsimp [rNew, rLast]; have := hboth.2.2; omega⟩, hne_i, hextra_i i hiW2⟩)
              (by
                have hdisj_i : Disjoint (Finset.univ.image w' : Finset (Fin q)) {i} := by
                  rw [Finset.disjoint_singleton_right, Finset.mem_image]; rintro ⟨b, _, hb⟩; exact hne_i b hb
                rw [Option.toFinset_some, Finset.card_union_of_disjoint hdisj_i,
                  Finset.card_image_of_injective _ w'.injective, Finset.card_univ, Fintype.card_fin, Finset.card_singleton]
                omega)
              (fun _ _ => by
                rw [Option.toFinset_some, Finset.disjoint_union_left]
                refine ⟨Finset.disjoint_left.mpr fun x hx hm => ?_,
                  Finset.disjoint_singleton_left.mpr (Finset.disjoint_right.mp (ch.hWlast2_disj hboth.2.1 hboth.2.2) hiW2)⟩
                obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hx
                exact (Finset.mem_sdiff.mp (w b).2).2 (Finset.mem_union_left _ hm))
    br4a ++ br4b ++ br4c
  else []

open Classical in
noncomputable def nextChains {q : Nat} (ch : ValidChain q) : List (ValidChain q) :=
  if hlen0 : ch.len = 0 then ncFar ch
  else ncFar ch ++ ncAdj1NonPar ch hlen0 ++ ncAdj1 ch hlen0 ++ ncAdj2 ch hlen0 ++ ncBoth ch hlen0

private theorem mem_nextChains_of_ncAdj1NonPar {q : Nat} {ch ch' : ValidChain q} (h0 : ch.len ≠ 0) (h : ch' ∈ ncAdj1NonPar ch h0) : ch' ∈ nextChains ch := by
  unfold nextChains; rw [dif_neg h0]; exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h)))
private theorem mem_nextChains_of_ncAdj1 {q : Nat} {ch ch' : ValidChain q} (h0 : ch.len ≠ 0) (h : ch' ∈ ncAdj1 ch h0) : ch' ∈ nextChains ch := by
  unfold nextChains; rw [dif_neg h0]; exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h))
private theorem mem_nextChains_of_ncAdj2 {q : Nat} {ch ch' : ValidChain q} (h0 : ch.len ≠ 0) (h : ch' ∈ ncAdj2 ch h0) : ch' ∈ nextChains ch := by
  unfold nextChains; rw [dif_neg h0]; exact List.mem_append_left _ (List.mem_append_right _ h)
private theorem mem_nextChains_of_ncBoth {q : Nat} {ch ch' : ValidChain q} (h0 : ch.len ≠ 0) (h : ch' ∈ ncBoth ch h0) : ch' ∈ nextChains ch := by
  unfold nextChains; rw [dif_neg h0]; exact List.mem_append_right _ h

/-- All chains in `nextChains ch` have length `ch.len + 1`. -/
theorem mem_nextChains_len {q : Nat} {ch ch' : ValidChain q} (h : ch' ∈ nextChains ch) :
    ch'.len = ch.len + 1 := by
  classical
  have hFar : ∀ {c : ValidChain q}, c ∈ ncFar ch → c.len = ch.len + 1 := fun hc => by
    unfold ncFar at hc; dsimp only at hc
    simp only [List.mem_flatMap, List.mem_attach, true_and, Subtype.exists, List.mem_map] at hc
    rcases hc with ⟨_, _, _, _, _, _, rfl⟩; rfl
  unfold nextChains at h
  split_ifs at h with h0
  · exact hFar h
  · simp only [List.mem_append] at h
    rcases h with (((h | h) | h) | h) | h
    · exact hFar h
    · unfold ncAdj1NonPar at h; dsimp only at h
      by_cases hr1 : 2 ≤ (ch.rows ⟨ch.len - 1, by omega⟩).val
      · rw [dif_pos hr1] at h
        simp only [List.mem_flatMap, List.mem_map] at h; rcases h with ⟨_, _, _, _, rfl⟩; rfl
      · rw [dif_neg hr1] at h; simp at h
    · unfold ncAdj1 at h; dsimp only at h; split_ifs at h
      · simp only [List.mem_flatMap, List.mem_map] at h; rcases h with ⟨_, _, _, _, rfl⟩; rfl
      · simp at h
    · unfold ncAdj2 at h; dsimp only at h; split_ifs at h
      · simp only [List.mem_flatMap, List.mem_map] at h; rcases h with ⟨_, _, _, _, rfl⟩; rfl
      · simp at h
    · unfold ncBoth at h; dsimp only at h; split_ifs at h
      · simp only [List.mem_append] at h
        rcases h with (h | h) | h
        · simp only [List.mem_flatMap, List.mem_map] at h; rcases h with ⟨_, _, _, _, rfl⟩; rfl
        · simp only [List.mem_flatMap, List.mem_attach, true_and, Subtype.exists, List.mem_map] at h
          rcases h with ⟨_, _, _, _, _, _, rfl⟩; rfl
        · simp only [List.mem_flatMap, List.mem_attach, true_and, Subtype.exists, List.mem_map] at h
          rcases h with ⟨_, _, _, _, _, _, rfl⟩; rfl
      · simp at h

/-- Helper: sum of constant `v` mapped over a list `L` equals `L.length * v`. -/
theorem list_map_const_sum {α : Type*} (L : List α) (v : ℚ) (f : α → ℚ) (hf : ∀ x ∈ L, f x = v) :
    (L.map f).sum = (L.length : ℚ) * v := by
  induction L with
  | nil => simp
  | cons a tl ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      rw [hf a (by simp), ih (fun x hx => hf x (by simp [hx]))]; ring

/-- Helper: descending factorial monotonicity `a ≤ b → ∏_{i<k} (a - i) ≤ ∏_{i<k} (b - i)`. -/
theorem fallPow_nat_mono {a b : Nat} (hab : a ≤ b) (k : Nat) :
    ∏ i ∈ Finset.range k, (a - i) ≤ ∏ i ∈ Finset.range k, (b - i) :=
  Finset.prod_le_prod' fun i _ => Nat.sub_le_sub_right hab i

private theorem list_sum_flatMap {α : Type*} (L : List α) (f : α → List ℚ) :
    (L.flatMap f).sum = (L.map fun x => (f x).sum).sum := by
  induction L with
  | nil => simp
  | cons a tl ih => simp only [List.flatMap_cons, List.sum_append, List.map_cons, List.sum_cons, ih]

private theorem card_embedding_fin_fin (k q : Nat) :
    Fintype.card (Fin k ↪ Fin q) = ∏ i ∈ Finset.range k, (q - i) := by
  rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.descFactorial_succ, Finset.prod_range_succ, ih, Nat.mul_comm]

private theorem sum_list_wt_bind {α β : Type*} (L : List α) (f : α → List β)
    (w1 : α → ℚ) (w2 : β → ℚ) (c : ℚ) (_hc : 0 ≤ c)
    (hstep : ∀ x ∈ L, ((f x).map w2).sum ≤ w1 x * c) :
    (((L.flatMap f).map w2).sum) ≤ (L.map w1).sum * c := by
  induction L with
  | nil => simp
  | cons a tl ih =>
      simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons, add_mul]
      exact add_le_add (hstep a (by simp)) (ih fun x hx => hstep x (by simp [hx]))

/-- **Master Single-Step Weight Bound**:
    For ANY `ValidChain q` of length `kPrev` and `q ≤ 84`, the sum of weights of `nextChains ch`
    is `≤ ch.wt * exactNextOrdNoSR2 q kPrev`!! -/
theorem sum_nextChains_wt_le {q : Nat} (hq : q ≤ 84) (ch : ValidChain q) :
    ((nextChains ch).map ValidChain.wt).sum ≤ ch.wt * exactNextOrdNoSR2 q ch.len := by
  classical
  have hwt_nn : 0 ≤ ch.wt := ch.wt_nonneg
  rw [exactNextOrdNoSR2_eq_sum hq ch.len]
  unfold nextChains
  set farSet : Finset (Fin R_MID) :=
    rowsPos.filter fun r : Fin R_MID => ∀ h : 0 < ch.len, r.val + 3 ≤ (ch.rows ⟨ch.len - 1, by omega⟩).val
  have hwt_brFar : ((ncFar ch).map ValidChain.wt).sum =
      (farSet.card : ℚ) * 64 * (∏ i ∈ Finset.range 8, ((q - i : Nat) : ℚ)) * (ch.wt * ((512 : ℚ) ^ 8)⁻¹) := by
    unfold ncFar; dsimp only
    rw [List.map_flatMap, list_sum_flatMap]
    rw [list_map_const_sum _ (64 * (∏ i ∈ Finset.range 8, ((q - i : Nat) : ℚ)) * (ch.wt * ((512 : ℚ) ^ 8)⁻¹))]
    · rw [List.length_attach, Finset.length_toList]; ring
    · rintro ⟨rNew, hrMem⟩ _
      rw [List.map_flatMap, list_sum_flatMap]
      rw [list_map_const_sum _ ((∏ i ∈ Finset.range 8, ((q - i : Nat) : ℚ)) * (ch.wt * ((512 : ℚ) ^ 8)⁻¹))]
      · rw [Finset.length_toList, Finset.card_univ, Fintype.card_fin]; norm_num; ring
      · intro bNew _
        rw [List.map_map, list_map_const_sum _ (ch.wt * ((512 : ℚ) ^ 8)⁻¹)]
        · rw [Finset.length_toList, Finset.card_univ, card_embedding_fin_fin, Nat.cast_prod]
        · intro w _; dsimp only [Function.comp]; rw [ValidChain.wt_extend]; simp
  by_cases hlen0 : ch.len = 0
  · rw [dif_pos hlen0]
    have hcard : farSet.card ≤ 15 := (Finset.card_filter_le _ _).trans (by rw [card_rowsPos])
    have hfp8 := fallPow_mul_inv_le_exactFallPow (q := q) (k := 8) (by decide) (by omega)
    simp only [hlen0, ge_iff_le, show ¬ (1 ≤ 0) by omega, show ¬ (2 ≤ 0) by omega, false_and, ↓reduceIte, add_zero]
    rw [hwt_brFar]
    calc (farSet.card : ℚ) * 64 * (∏ i ∈ Finset.range 8, ((q - i : Nat) : ℚ)) * (ch.wt * ((512 : ℚ) ^ 8)⁻¹)
        ≤ 15 * 64 * (∏ i ∈ Finset.range 8, ((q - i : Nat) : ℚ)) * (ch.wt * ((512 : ℚ) ^ 8)⁻¹) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by norm_num)) (by positivity)) (mul_nonneg ch.wt_nonneg (by positivity))
      _ = ch.wt * (((15 * 64 : Nat) : ℚ) * ((∏ i ∈ Finset.range 8, ((q - i : Nat) : ℚ)) * ((512 : ℚ) ^ 8)⁻¹)) := by push_cast; ring
      _ ≤ ch.wt * (((15 * 64 : Nat) : ℚ) * exactFallPow q 8 9) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfp8 (by positivity)) ch.wt_nonneg
  · rw [dif_neg hlen0]
    have hlen_pos : 0 < ch.len := Nat.pos_of_ne_zero hlen0
    have hfar_le14 : farSet.card ≤ 14 := by
      have hlast_pos : 1 ≤ (ch.rows ⟨ch.len - 1, by omega⟩).val := ch.hpos _
      have hnot : ch.rows ⟨ch.len - 1, by omega⟩ ∉ farSet := fun hm => by
        have := (Finset.mem_filter.mp hm).2 hlen_pos; omega
      have hsub : farSet ⊆ rowsPos.erase (ch.rows ⟨ch.len - 1, by omega⟩) := fun r hr =>
        Finset.mem_erase.mpr ⟨fun heq => hnot (heq ▸ hr), (Finset.mem_filter.mp hr).1⟩
      have hm_pos : ch.rows ⟨ch.len - 1, by omega⟩ ∈ rowsPos := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlast_pos⟩
      calc farSet.card ≤ (rowsPos.erase (ch.rows ⟨ch.len - 1, by omega⟩)).card := Finset.card_le_card hsub
        _ = 14 := by rw [Finset.card_erase_of_mem hm_pos, card_rowsPos]
    simp only [List.map_append, List.sum_append]
    have hfp8 := fallPow_mul_inv_le_exactFallPow (q := q) (k := 8) (by decide) (by omega)
    have hW1_range := ch.hWlast_range hlen_pos
    have h1 : (((ncFar ch).map ValidChain.wt).sum + ((ncAdj1NonPar ch hlen0).map ValidChain.wt).sum) ≤
        ch.wt * (((15 * 64 : Nat) : ℚ) * exactFallPow q 8 9) := by
      rw [hwt_brFar]
      have h1b : ((ncAdj1NonPar ch hlen0).map ValidChain.wt).sum ≤
          56 * (∏ i ∈ Finset.range 8, ((q - i : Nat) : ℚ)) * (ch.wt * ((512 : ℚ) ^ 8)⁻¹) := by
        unfold ncAdj1NonPar; dsimp only
        by_cases hr1 : 2 ≤ (ch.rows ⟨ch.len - 1, by omega⟩).val
        · rw [dif_pos hr1]
          rw [List.map_flatMap, list_sum_flatMap]
          set excl : Finset (Fin q) :=
            if h2 : 1 < ch.len ∧ (ch.rows ⟨ch.len - 1, by omega⟩).val + 1 = (ch.rows ⟨ch.len - 2, by omega⟩).val
            then ch.Wlast ∪ ch.Wlast2 else ch.Wlast
          rw [list_map_const_sum _ ((∏ i ∈ Finset.range 8, ((q - excl.card - i : Nat) : ℚ)) * (ch.wt * ((512 : ℚ) ^ 8)⁻¹))]
          · rw [Finset.length_toList, card_nonParentBlks]
            have hmono := fallPow_nat_mono (Nat.sub_le q excl.card) 8
            have hmono_q : (∏ i ∈ Finset.range 8, ((q - excl.card - i : Nat) : ℚ)) ≤ ∏ i ∈ Finset.range 8, ((q - i : Nat) : ℚ) := by exact_mod_cast hmono
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmono_q (by norm_num)) (by positivity)
          · intro bNew _
            rw [List.map_map, list_map_const_sum _ (ch.wt * ((512 : ℚ) ^ 8)⁻¹)]
            · rw [Finset.length_toList, Finset.card_univ, card_embedding_sdiff, Nat.cast_prod]
            · intro w _; dsimp only [Function.comp]; rw [ValidChain.wt_extend]; simp
        · rw [dif_neg hr1]; simp; positivity
      have hsum_le : (farSet.card : ℚ) * 64 + 56 ≤ 15 * 64 := by
        have : (farSet.card : ℚ) ≤ 14 := by exact_mod_cast hfar_le14
        linarith
      calc _ ≤ ((farSet.card : ℚ) * 64 + 56) * (∏ i ∈ Finset.range 8, ((q - i : Nat) : ℚ)) * (ch.wt * ((512 : ℚ) ^ 8)⁻¹) := by
              linarith
        _ ≤ (15 * 64) * (∏ i ∈ Finset.range 8, ((q - i : Nat) : ℚ)) * (ch.wt * ((512 : ℚ) ^ 8)⁻¹) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsum_le (by positivity)) (by positivity)
        _ = ch.wt * (((15 * 64 : Nat) : ℚ) * ((∏ i ∈ Finset.range 8, ((q - i : Nat) : ℚ)) * ((512 : ℚ) ^ 8)⁻¹)) := by push_cast; ring
        _ ≤ ch.wt * (((15 * 64 : Nat) : ℚ) * exactFallPow q 8 9) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfp8 (by positivity)) ch.wt_nonneg
    have h2 : ((ncAdj1 ch hlen0).map ValidChain.wt).sum ≤
        ch.wt * (if ch.len ≥ 1 ∧ q ≥ 6 then ((8 : Nat) : ℚ) * exactFallPow (q - 6) 7 9 else 0) := by
      have hq6 : q ≥ 6 := by
        have hle := Finset.card_le_univ ch.Wlast; rw [Fintype.card_fin] at hle; omega
      rw [if_pos ⟨hlen_pos, hq6⟩]
      unfold ncAdj1; dsimp only
      split_ifs with hcond
      · rw [List.map_flatMap, list_sum_flatMap]
        rw [list_map_const_sum _ ((∏ i ∈ Finset.range 7, ((q - ch.Wlast.card - i : Nat) : ℚ)) * (ch.wt * ((512 : ℚ) ^ 7)⁻¹))]
        · rw [Finset.length_toList, card_parentBlks]
          have hmono := fallPow_nat_mono (show q - ch.Wlast.card ≤ q - 6 by omega) 7
          have hfp7 := fallPow_mul_inv_le_exactFallPow (q := q - 6) (k := 7) (by decide) (by omega)
          calc (8 : ℚ) * ((∏ i ∈ Finset.range 7, ((q - ch.Wlast.card - i : Nat) : ℚ)) * (ch.wt * ((512 : ℚ) ^ 7)⁻¹))
              ≤ (8 : ℚ) * ((∏ i ∈ Finset.range 7, ((q - 6 - i : Nat) : ℚ)) * (ch.wt * ((512 : ℚ) ^ 7)⁻¹)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by exact_mod_cast hmono) (by positivity)) (by norm_num)
            _ = ch.wt * (((8 : Nat) : ℚ) * ((∏ i ∈ Finset.range 7, ((q - 6 - i : Nat) : ℚ)) * ((512 : ℚ) ^ 7)⁻¹)) := by push_cast; ring
            _ ≤ ch.wt * (((8 : Nat) : ℚ) * exactFallPow (q - 6) 7 9) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfp7 (by positivity)) ch.wt_nonneg
        · intro bNew _
          rw [List.map_map, list_map_const_sum _ (ch.wt * ((512 : ℚ) ^ 7)⁻¹)]
          · rw [Finset.length_toList, Finset.card_univ, card_embedding_sdiff, Nat.cast_prod]
          · intro w _; dsimp only [Function.comp]; rw [ValidChain.wt_extend]; simp
      · simp; exact mul_nonneg ch.wt_nonneg (mul_nonneg (by positivity) (exactFallPow_nonneg _ _ _))
    have h3 : ((ncAdj2 ch hlen0).map ValidChain.wt).sum ≤
        ch.wt * (if ch.len ≥ 1 ∧ q ≥ 6 then ((64 : Nat) : ℚ) * exactFallPow (q - 6) 7 9 else 0) := by
      have hq6 : q ≥ 6 := by
        have hle := Finset.card_le_univ ch.Wlast; rw [Fintype.card_fin] at hle; omega
      rw [if_pos ⟨hlen_pos, hq6⟩]
      unfold ncAdj2; dsimp only
      split_ifs with hr2
      · rw [List.map_flatMap, list_sum_flatMap]
        rw [list_map_const_sum _ ((∏ i ∈ Finset.range 7, ((q - ch.Wlast.card - i : Nat) : ℚ)) * (ch.wt * ((512 : ℚ) ^ 7)⁻¹))]
        · rw [Finset.length_toList, Finset.card_univ, Fintype.card_fin]
          have hmono := fallPow_nat_mono (show q - ch.Wlast.card ≤ q - 6 by omega) 7
          have hfp7 := fallPow_mul_inv_le_exactFallPow (q := q - 6) (k := 7) (by decide) (by omega)
          calc (64 : ℚ) * ((∏ i ∈ Finset.range 7, ((q - ch.Wlast.card - i : Nat) : ℚ)) * (ch.wt * ((512 : ℚ) ^ 7)⁻¹))
              ≤ (64 : ℚ) * ((∏ i ∈ Finset.range 7, ((q - 6 - i : Nat) : ℚ)) * (ch.wt * ((512 : ℚ) ^ 7)⁻¹)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by exact_mod_cast hmono) (by positivity)) (by norm_num)
            _ = ch.wt * (((64 : Nat) : ℚ) * ((∏ i ∈ Finset.range 7, ((q - 6 - i : Nat) : ℚ)) * ((512 : ℚ) ^ 7)⁻¹)) := by push_cast; ring
            _ ≤ ch.wt * (((64 : Nat) : ℚ) * exactFallPow (q - 6) 7 9) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfp7 (by positivity)) ch.wt_nonneg
        · intro bNew _
          rw [List.map_map, list_map_const_sum _ (ch.wt * ((512 : ℚ) ^ 7)⁻¹)]
          · rw [Finset.length_toList, Finset.card_univ, card_embedding_sdiff, Nat.cast_prod]
          · intro w _; dsimp only [Function.comp]; rw [ValidChain.wt_extend]; simp
      · simp; exact mul_nonneg ch.wt_nonneg (mul_nonneg (by positivity) (exactFallPow_nonneg _ _ _))
    have h4 : ((ncBoth ch hlen0).map ValidChain.wt).sum ≤
        ch.wt * (if ch.len ≥ 2 ∧ q ≥ 12 then ((8 : Nat) : ℚ) * exactFallPow (q - 12) 6 9 else 0) := by
      unfold ncBoth; dsimp only
      split_ifs with hboth hcond4
      · set excl := ch.Wlast ∪ ch.Wlast2
        have hW2_range := ch.hWlast2_range hboth.2.1
        have hdisj := ch.hWlast2_disj hboth.2.1 hboth.2.2
        have hexcl_ge : 12 ≤ excl.card := by rw [Finset.card_union_of_disjoint hdisj]; omega
        have hle_sub : q - excl.card ≤ q - 12 := by omega
        have hfp6 := fallPow_mul_inv_le_exactFallPow (q := q - 12) (k := 6) (by decide) (by omega)
        have h7_to_6 : (∏ i ∈ Finset.range 7, ((q - excl.card - i : Nat) : ℚ)) * ((512 : ℚ) ^ 7)⁻¹ ≤
            ((66 : ℚ) / 512) * ((∏ i ∈ Finset.range 6, ((q - 12 - i : Nat) : ℚ)) * ((512 : ℚ) ^ 6)⁻¹) := by
          have hm7 : (∏ i ∈ Finset.range 7, ((q - excl.card - i : Nat) : ℚ)) ≤ ∏ i ∈ Finset.range 7, ((q - 12 - i : Nat) : ℚ) := by
            exact_mod_cast fallPow_nat_mono hle_sub 7
          rw [Finset.prod_range_succ (n := 6)] at hm7
          rw [show (512 : ℚ) ^ 7 = (512 : ℚ) ^ 6 * 512 by ring, mul_inv]
          have hq18 : ((q - 12 - 6 : Nat) : ℚ) ≤ 66 := by exact_mod_cast (show q - 12 - 6 ≤ 66 by omega)
          calc (∏ i ∈ Finset.range 7, ((q - excl.card - i : Nat) : ℚ)) * (((512 : ℚ) ^ 6)⁻¹ * 512⁻¹)
              ≤ ((∏ i ∈ Finset.range 6, ((q - 12 - i : Nat) : ℚ)) * ((q - 12 - 6 : Nat) : ℚ)) * (((512 : ℚ) ^ 6)⁻¹ * 512⁻¹) :=
                mul_le_mul_of_nonneg_right (by simpa [Finset.prod_range_succ] using hm7) (by positivity)
            _ ≤ ((∏ i ∈ Finset.range 6, ((q - 12 - i : Nat) : ℚ)) * 66) * (((512 : ℚ) ^ 6)⁻¹ * 512⁻¹) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq18 (by positivity)) (by positivity)
            _ = ((66 : ℚ) / 512) * ((∏ i ∈ Finset.range 6, ((q - 12 - i : Nat) : ℚ)) * ((512 : ℚ) ^ 6)⁻¹) := by ring
        have h6_mono : (∏ i ∈ Finset.range 6, ((q - excl.card - i : Nat) : ℚ)) * ((512 : ℚ) ^ 6)⁻¹ ≤
            (∏ i ∈ Finset.range 6, ((q - 12 - i : Nat) : ℚ)) * ((512 : ℚ) ^ 6)⁻¹ :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast fallPow_nat_mono hle_sub 6) (by positivity)
        have h4abc : ∀ (A B C : ℚ),
            A = 8 * ((∏ i ∈ Finset.range 7, ((q - excl.card - i : Nat) : ℚ)) * (ch.wt * ((512 : ℚ) ^ 7)⁻¹)) →
            B ≤ 1 * ((∏ i ∈ Finset.range 6, ((q - excl.card - i : Nat) : ℚ)) * (ch.wt * ((512 : ℚ) ^ 6)⁻¹)) →
            C ≤ 7 * ((∏ i ∈ Finset.range 7, ((q - excl.card - i : Nat) : ℚ)) * (ch.wt * ((512 : ℚ) ^ 7)⁻¹)) →
            A + B + C ≤ ch.wt * (((8 : Nat) : ℚ) * exactFallPow (q - 12) 6 9) := fun A B C hA hB hC => by
          calc A + B + C ≤ 15 * ch.wt * ((∏ i ∈ Finset.range 7, ((q - excl.card - i : Nat) : ℚ)) * ((512 : ℚ) ^ 7)⁻¹) +
                   1 * ch.wt * ((∏ i ∈ Finset.range 6, ((q - excl.card - i : Nat) : ℚ)) * ((512 : ℚ) ^ 6)⁻¹) := by
                  linarith
            _ ≤ 15 * ch.wt * (((66 : ℚ) / 512) * ((∏ i ∈ Finset.range 6, ((q - 12 - i : Nat) : ℚ)) * ((512 : ℚ) ^ 6)⁻¹)) +
                1 * ch.wt * ((∏ i ∈ Finset.range 6, ((q - 12 - i : Nat) : ℚ)) * ((512 : ℚ) ^ 6)⁻¹) :=
                  add_le_add (mul_le_mul_of_nonneg_left h7_to_6 (by positivity))
                    (mul_le_mul_of_nonneg_left h6_mono (by positivity))
            _ ≤ ch.wt * (((8 : Nat) : ℚ) * ((∏ i ∈ Finset.range 6, ((q - 12 - i : Nat) : ℚ)) * ((512 : ℚ) ^ 6)⁻¹)) := by
                  have hnn : 0 ≤ ch.wt * ((∏ i ∈ Finset.range 6, ((q - 12 - i : Nat) : ℚ)) * ((512 : ℚ) ^ 6)⁻¹) := by positivity
                  push_cast; linarith
            _ ≤ ch.wt * (((8 : Nat) : ℚ) * exactFallPow (q - 12) 6 9) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfp6 (by positivity)) ch.wt_nonneg
        simp only [List.map_append, List.sum_append]
        refine h4abc _ _ _ ?_ ?_ ?_
        · rw [List.map_flatMap, list_sum_flatMap,
            list_map_const_sum _ ((∏ i ∈ Finset.range 7, ((q - excl.card - i : Nat) : ℚ)) * (ch.wt * ((512 : ℚ) ^ 7)⁻¹))]
          · rw [Finset.length_toList, card_parentBlks]; norm_num
          · intro bNew _; rw [List.map_map, list_map_const_sum _ (ch.wt * ((512 : ℚ) ^ 7)⁻¹)]
            · rw [Finset.length_toList, Finset.card_univ, card_embedding_sdiff, Nat.cast_prod]
            · intro w _; dsimp only [Function.comp]; rw [ValidChain.wt_extend]; simp
        · rw [List.map_flatMap, list_sum_flatMap,
            list_map_const_sum _ ((ch.Wlast2.card : ℚ) * ((∏ i ∈ Finset.range 6, ((q - excl.card - i : Nat) : ℚ)) * (ch.wt * ((512 : ℚ) ^ 6)⁻¹ * 64⁻¹)))]
          · rw [Finset.length_toList, card_parentBlks]
            have hW2_le8 : (ch.Wlast2.card : ℚ) ≤ 8 := by exact_mod_cast hW2_range.2
            calc (8 : ℚ) * ((ch.Wlast2.card : ℚ) * ((∏ i ∈ Finset.range 6, ((q - excl.card - i : Nat) : ℚ)) * (ch.wt * ((512 : ℚ) ^ 6)⁻¹ * 64⁻¹)))
                ≤ (8 : ℚ) * (8 * ((∏ i ∈ Finset.range 6, ((q - excl.card - i : Nat) : ℚ)) * (ch.wt * ((512 : ℚ) ^ 6)⁻¹ * 64⁻¹))) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hW2_le8 (by positivity)) (by norm_num)
              _ = 1 * ((∏ i ∈ Finset.range 6, ((q - excl.card - i : Nat) : ℚ)) * (ch.wt * ((512 : ℚ) ^ 6)⁻¹)) := by ring
          · intro bNew _
            rw [List.map_flatMap, list_sum_flatMap,
              list_map_const_sum _ ((∏ i ∈ Finset.range 6, ((q - excl.card - i : Nat) : ℚ)) * (ch.wt * ((512 : ℚ) ^ 6)⁻¹ * 64⁻¹))]
            · rw [List.length_attach, Finset.length_toList]
            · intro i _; rw [List.map_map, list_map_const_sum _ (ch.wt * ((512 : ℚ) ^ 6)⁻¹ * 64⁻¹)]
              · rw [Finset.length_toList, Finset.card_univ, card_embedding_sdiff, Nat.cast_prod]
              · intro w _; dsimp only [Function.comp]; rw [ValidChain.wt_extend]; simp
        · rw [List.map_flatMap, list_sum_flatMap,
            list_map_const_sum _ ((ch.Wlast2.card : ℚ) * ((∏ i ∈ Finset.range 7, ((q - excl.card - i : Nat) : ℚ)) * (ch.wt * ((512 : ℚ) ^ 7)⁻¹ * 64⁻¹)))]
          · rw [Finset.length_toList, card_nonParentBlks]
            have hW2_le8 : (ch.Wlast2.card : ℚ) ≤ 8 := by exact_mod_cast hW2_range.2
            calc (56 : ℚ) * ((ch.Wlast2.card : ℚ) * ((∏ i ∈ Finset.range 7, ((q - excl.card - i : Nat) : ℚ)) * (ch.wt * ((512 : ℚ) ^ 7)⁻¹ * 64⁻¹)))
                ≤ (56 : ℚ) * (8 * ((∏ i ∈ Finset.range 7, ((q - excl.card - i : Nat) : ℚ)) * (ch.wt * ((512 : ℚ) ^ 7)⁻¹ * 64⁻¹))) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hW2_le8 (by positivity)) (by norm_num)
              _ = 7 * ((∏ i ∈ Finset.range 7, ((q - excl.card - i : Nat) : ℚ)) * (ch.wt * ((512 : ℚ) ^ 7)⁻¹)) := by ring
          · intro bNew _
            rw [List.map_flatMap, list_sum_flatMap,
              list_map_const_sum _ ((∏ i ∈ Finset.range 7, ((q - excl.card - i : Nat) : ℚ)) * (ch.wt * ((512 : ℚ) ^ 7)⁻¹ * 64⁻¹))]
            · rw [List.length_attach, Finset.length_toList]
            · intro i _; rw [List.map_map, list_map_const_sum _ (ch.wt * ((512 : ℚ) ^ 7)⁻¹ * 64⁻¹)]
              · rw [Finset.length_toList, Finset.card_univ, card_embedding_sdiff, Nat.cast_prod]
              · intro w _; dsimp only [Function.comp]; rw [ValidChain.wt_extend]; simp
      · exfalso; apply hcond4
        have hW2 := ch.hWlast2_range hboth.2.1
        have hdisj := ch.hWlast2_disj hboth.2.1 hboth.2.2
        have hle := Finset.card_le_univ (ch.Wlast ∪ ch.Wlast2)
        rw [Finset.card_union_of_disjoint hdisj, Fintype.card_fin] at hle
        exact ⟨by omega, by omega⟩
      · simp; exact mul_nonneg ch.wt_nonneg (mul_nonneg (by positivity) (exactFallPow_nonneg _ _ _))
      · simp
    linarith

/-- Iterated `k`-step chain list `chainsOfLen q k`. -/
noncomputable def chainsOfLen (q : Nat) : Nat → List (ValidChain q)
  | 0 => [ValidChain.empty q]
  | k + 1 => (chainsOfLen q k).flatMap nextChains

theorem mem_chainsOfLen_len {q k : Nat} {ch : ValidChain q} (h : ch ∈ chainsOfLen q k) : ch.len = k := by
  induction k generalizing ch with
  | zero => simp [chainsOfLen, ValidChain.empty] at h; subst h; rfl
  | succ k ih =>
      simp only [chainsOfLen, List.mem_flatMap] at h
      obtain ⟨ch0, h0, h1⟩ := h
      rw [mem_nextChains_len h1, ih h0]

/-- Exact rational chain factor `cNoSR2 q k`: `c_0 = 1`, `c_{k+1} = c_k * exactNextOrdNoSR2 q k`. -/
def cNoSR2 (q : Nat) : Nat → ℚ
  | 0 => 1
  | k + 1 => cNoSR2 q k * exactNextOrdNoSR2 q k

theorem sum_chainsOfLen_wt_le {q : Nat} (hq : q ≤ 84) (k : Nat) :
    ((chainsOfLen q k).map ValidChain.wt).sum ≤ cNoSR2 q k := by
  induction k with
  | zero => simp [chainsOfLen, cNoSR2, ValidChain.wt_empty]
  | succ k ih =>
      simp only [chainsOfLen, cNoSR2]
      have hnn : 0 ≤ exactNextOrdNoSR2 q k := by
        unfold exactNextOrdNoSR2
        exact qAdd_nonneg (qAdd_nonneg (qMulNat_nonneg _ (exactFallPow_nonneg _ _ _))
          (by split_ifs; exact qMulNat_nonneg _ (exactFallPow_nonneg _ _ _); norm_num))
          (qAdd_nonneg (by split_ifs; exact qMulNat_nonneg _ (exactFallPow_nonneg _ _ _); norm_num)
            (by split_ifs; exact qMulNat_nonneg _ (exactFallPow_nonneg _ _ _); norm_num))
      refine (sum_list_wt_bind (chainsOfLen q k) nextChains ValidChain.wt ValidChain.wt (exactNextOrdNoSR2 q k) hnn ?_).trans
        (mul_le_mul_of_nonneg_right ih hnn)
      intro ch hch
      have hlen := mem_chainsOfLen_len hch
      rw [← hlen]
      exact sum_nextChains_wt_le hq ch

/-! ### 4. Completeness of `chainsOfLen`: Every `E_noSR2` Realization Hits Some `ch ∈ chainsOfLen q k`! -/

/-- One-step witness completeness: given a `ValidChain q` of length `k` satisfied by `pf` (where `ch.rows`
    are the top `k` closed rows of `pf`, each with unique block `ch.blks j`), and the NEXT largest closed
    row `rNew < rLast` (with unique closed block `bNew`, and NO closed row strictly between `rNew` and `rLast`),
    there exists `ch' ∈ nextChains ch` ALSO satisfied by `pf` with `rNew` and `bNew` appended! -/
private theorem ValidChain.extend_mem_of_eq {q : Nat} (ch : ValidChain q) (L : List (ValidChain q))
    {r1 r2 : Fin R_MID} (hr : r1 = r2) (hr1 : 1 ≤ r1.val) (bNew : Fin 64) (hlt1)
    (dm : Nat) (leaves : Fin dm ↪ Fin 8) {w1 w2 : Fin dm ↪ Fin q} (hw : w1 = w2)
    (extraI : Option (Fin q)) (hc1 hd1 he1 hw1 hwd1)
    (hmem : ch.extend r1 hr1 bNew hlt1 dm leaves w1 extraI hc1 hd1 he1 hw1 hwd1 ∈ L) :
    ∃ hr2 hlt2 hc2 hd2 he2 hw2 hwd2,
      ch.extend r2 hr2 bNew hlt2 dm leaves w2 extraI hc2 hd2 he2 hw2 hwd2 ∈ L := by
  subst hr; subst hw; exact ⟨hr1, hlt1, hc1, hd1, he1, hw1, hwd1, hmem⟩

theorem exists_mem_nextChains_of_next_closed {q : Nat} (pf : Fin q → HMsgBody)
    (hno2 : ∀ r : Fin R_MID, (closedBlocksAt (List.ofFn pf) r).card ≤ 1)
    (ch : ValidChain q)
    (hch_hit : ch.hit (fun ki => (pathToDigits (pf ki.2).path53).1 ki.1))
    (hch_cl : ∀ j : Fin ch.len, closedBlocksAt (List.ofFn pf) (ch.rows j) = {ch.blks j})
    (hW_wit : ∀ (h : 0 < ch.len) (i : Fin q), i ∈ ch.Wlast →
      ∃ lf : Fin 8, Hit3 (fun u => (pathToDigits (pf u).path53).1) i
        (ch.rows ⟨ch.len - 1, by omega⟩) (ch.hpos _) (ch.blks ⟨ch.len - 1, by omega⟩) lf)
    (hW2_wit : ∀ (h : 1 < ch.len) (i : Fin q), i ∈ ch.Wlast2 →
      ∃ lf : Fin 8, Hit3 (fun u => (pathToDigits (pf u).path53).1) i
        (ch.rows ⟨ch.len - 2, by omega⟩) (ch.hpos _) (ch.blks ⟨ch.len - 2, by omega⟩) lf)
    (rNew : Fin R_MID) (bNew : Fin 64)
    (hbNew : closedBlocksAt (List.ofFn pf) rNew = {bNew})
    (hlt : ∀ h : 0 < ch.len, rNew.val < (ch.rows ⟨ch.len - 1, by omega⟩).val)
    (hbetween : ∀ r' : Fin R_MID, rNew.val < r'.val →
      (∀ h : 0 < ch.len, r'.val < (ch.rows ⟨ch.len - 1, by omega⟩).val) →
      closedBlocksAt (List.ofFn pf) r' = ∅) :
    ∃ ch' ∈ nextChains ch,
      ch'.hit (fun ki => (pathToDigits (pf ki.2).path53).1 ki.1) ∧
      (∀ j : Fin ch'.len, closedBlocksAt (List.ofFn pf) (ch'.rows j) = {ch'.blks j}) ∧
      (∀ (h : 0 < ch'.len) (i : Fin q), i ∈ ch'.Wlast →
        ∃ lf : Fin 8, Hit3 (fun u => (pathToDigits (pf u).path53).1) i
          (ch'.rows ⟨ch'.len - 1, by omega⟩) (ch'.hpos _) (ch'.blks ⟨ch'.len - 1, by omega⟩) lf) ∧
      (∀ (h : 1 < ch'.len) (i : Fin q), i ∈ ch'.Wlast2 →
        ∃ lf : Fin 8, Hit3 (fun u => (pathToDigits (pf u).path53).1) i
          (ch'.rows ⟨ch'.len - 2, by omega⟩) (ch'.hpos _) (ch'.blks ⟨ch'.len - 2, by omega⟩) lf) ∧
      ∃ _hlen : ch'.len = ch.len + 1,
        (∀ j : Fin ch.len, ch'.rows ⟨j.val, by omega⟩ = ch.rows j ∧ ch'.blks ⟨j.val, by omega⟩ = ch.blks j) ∧
        ch'.rows ⟨ch.len, by omega⟩ = rNew ∧ ch'.blks ⟨ch.len, by omega⟩ = bNew := by
  classical
  set pd : Fin q → Fin 17 → Fin 8 := fun u => (pathToDigits (pf u).path53).1
  set g : Fin 17 × Fin q → Fin 8 := fun ki => pd ki.2 ki.1
  have hcl_new : ClosedBlock (List.ofFn pf) rNew bNew := by
    have hm : bNew ∈ closedBlocksAt (List.ofFn pf) rNew := by rw [hbNew]; simp
    exact (Finset.mem_filter.mp hm).2
  have hrNew_pos : 1 ≤ rNew.val := hcl_new.1
  -- Reusable post-condition bundle for any `ch' = ch.extend rNew ... bNew ... dm leaves w extraI ...`:
  have hpack : ∀ (dm : Nat) (leaves : Fin dm ↪ Fin 8) (w : Fin dm ↪ Fin q) (extraI : Option (Fin q))
      (hcross hnew_disj_E hextra_ok hWcard hWdisj)
      (hmem : ch.extend rNew hrNew_pos bNew hlt dm leaves w extraI hcross hnew_disj_E hextra_ok hWcard hWdisj ∈ nextChains ch)
      (hw_hit : ∀ b : Fin dm, Hit3 pd (w b) rNew hrNew_pos bNew (leaves b))
      (hex_hit : ∀ i, extraI = some i → ∃ lf : Fin 8, Hit3 pd i rNew hrNew_pos bNew lf),
      ∃ ch' ∈ nextChains ch,
        ch'.hit g ∧
        (∀ j : Fin ch'.len, closedBlocksAt (List.ofFn pf) (ch'.rows j) = {ch'.blks j}) ∧
        (∀ (h : 0 < ch'.len) (i : Fin q), i ∈ ch'.Wlast →
          ∃ lf : Fin 8, Hit3 pd i (ch'.rows ⟨ch'.len - 1, by omega⟩) (ch'.hpos _) (ch'.blks ⟨ch'.len - 1, by omega⟩) lf) ∧
        (∀ (h : 1 < ch'.len) (i : Fin q), i ∈ ch'.Wlast2 →
          ∃ lf : Fin 8, Hit3 pd i (ch'.rows ⟨ch'.len - 2, by omega⟩) (ch'.hpos _) (ch'.blks ⟨ch'.len - 2, by omega⟩) lf) ∧
        ∃ _hlen : ch'.len = ch.len + 1,
          (∀ j : Fin ch.len, ch'.rows ⟨j.val, by omega⟩ = ch.rows j ∧ ch'.blks ⟨j.val, by omega⟩ = ch.blks j) ∧
          ch'.rows ⟨ch.len, by omega⟩ = rNew ∧ ch'.blks ⟨ch.len, by omega⟩ = bNew := by
    intro dm leaves w extraI hcross hnew_disj_E hextra_ok hWcard hWdisj hmem hw_hit hex_hit
    let ch' := ch.extend rNew hrNew_pos bNew hlt dm leaves w extraI hcross hnew_disj_E hextra_ok hWcard hWdisj
    have hch'_len : ch'.len = ch.len + 1 := rfl
    have hrows_old : ∀ j : Fin ch.len, ch'.rows ⟨j.val, by omega⟩ = ch.rows j ∧ ch'.blks ⟨j.val, by omega⟩ = ch.blks j := fun j => by
      have : (⟨j.val, by omega⟩ : Fin (ch.len + 1)) = j.castSucc := Fin.ext rfl
      dsimp [ch', ValidChain.extend]; rw [this, Fin.snoc_castSucc, Fin.snoc_castSucc]; exact ⟨rfl, rfl⟩
    have hrows_new : ch'.rows ⟨ch.len, by omega⟩ = rNew ∧ ch'.blks ⟨ch.len, by omega⟩ = bNew := by
      have : (⟨ch.len, by omega⟩ : Fin (ch.len + 1)) = Fin.last ch.len := Fin.ext rfl
      dsimp [ch', ValidChain.extend]; rw [this, Fin.snoc_last, Fin.snoc_last]; exact ⟨rfl, rfl⟩
    refine ⟨ch', hmem, ?_, ?_, ?_, ?_, ⟨hch'_len, hrows_old, hrows_new.1, hrows_new.2⟩⟩
    · rw [ValidChain.hit_extend]
      refine ⟨hch_hit, fun b => hw_hit b, fun i hi => ?_⟩
      obtain ⟨lf, hlf⟩ := hex_hit i hi
      exact ⟨hlf.1, hlf.2.1⟩
    · intro j
      by_cases hj : j.val < ch.len
      · have h1 := hrows_old ⟨j.val, hj⟩
        have he : j = ⟨j.val, by omega⟩ := Fin.ext rfl
        rw [he, h1.1, h1.2]; exact hch_cl ⟨j.val, hj⟩
      · have he : j = ⟨ch.len, by omega⟩ := Fin.ext (by have := j.isLt; dsimp; omega)
        rw [he, hrows_new.1, hrows_new.2]; exact hbNew
    · intro _ i hi
      have he : (⟨ch'.len - 1, by omega⟩ : Fin ch'.len) = ⟨ch.len, by omega⟩ := Fin.ext (by dsimp [ch', ValidChain.extend])
      have hW_goal : ∃ lf : Fin 8, Hit3 pd i rNew hrNew_pos bNew lf := by
        rcases Finset.mem_union.mp hi with h1 | h2
        · obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp h1
          exact ⟨leaves b, hw_hit b⟩
        · cases hopt : extraI with
          | none => simp [hopt] at h2
          | some i0 =>
              simp only [hopt, Option.toFinset_some, Finset.mem_singleton] at h2
              subst h2; exact hex_hit i hopt
      simpa only [he, hrows_new.1, hrows_new.2] using hW_goal
    · intro h2 i hi
      have he : (⟨ch'.len - 2, by omega⟩ : Fin ch'.len) = ⟨ch.len - 1, by omega⟩ := Fin.ext (by dsimp [ch', ValidChain.extend]; omega)
      have h1 := hrows_old ⟨ch.len - 1, by omega⟩
      simpa only [he, h1.1, h1.2] using hW_wit (by omega) i hi
  -- Case split on `rNew` relative to `ch.rows (len - 1)` (and `ch.rows (len - 2)`)!
  by_cases hfar : ∀ h : 0 < ch.len, rNew.val + 3 ≤ (ch.rows ⟨ch.len - 1, by omega⟩).val
  · -- Branch 1A (`brFar`): row `rNew + 1` is empty ⇒ ALL 8 leaves of `(rNew, bNew)` directly hit!
    have hdir : ∀ lf : Fin 8, ∃ i : Fin q, Hit3 pd i rNew hrNew_pos bNew lf := fun lf =>
      closedBlock_direct_of_not_child pf rNew bNew hcl_new lf fun hr1 hch => by
        have hmt := hbetween ⟨rNew.val + 1, hr1⟩ (by dsimp; omega) (fun h => by have := hfar h; dsimp; omega)
        have hm : childBlk bNew lf ∈ closedBlocksAt (List.ofFn pf) ⟨rNew.val + 1, hr1⟩ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hch⟩
        rw [hmt] at hm; exact Finset.notMem_empty _ hm
    obtain ⟨w, hw⟩ := closedBlocks_direct_embedding pf rNew hrNew_pos
      { toFun := fun lf => (bNew, lf), inj' := fun _ _ h => congrArg Prod.snd h } hdir
    have hmem_far : rNew ∈ (rowsPos.filter fun r : Fin R_MID => ∀ h : 0 < ch.len, r.val + 3 ≤ (ch.rows ⟨ch.len - 1, by omega⟩).val).toList :=
      Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrNew_pos⟩, hfar⟩)
    have hfar_ex : ∃ hc hd he hwc hwd,
        ch.extend rNew hrNew_pos bNew hlt 8 (Function.Embedding.refl _) w none hc hd he hwc hwd ∈ ncFar ch := by
      unfold ncFar; dsimp only
      exact ⟨_, _, _, _, _, List.mem_flatMap.mpr ⟨⟨rNew, hmem_far⟩, List.mem_attach _ _,
        List.mem_flatMap.mpr ⟨bNew, Finset.mem_toList.mpr (Finset.mem_univ _),
          List.mem_map.mpr ⟨w, Finset.mem_toList.mpr (Finset.mem_univ _), rfl⟩⟩⟩⟩
    obtain ⟨hc, hd, he, hwc, hwd, hmem_far_nc⟩ := hfar_ex
    refine hpack 8 (Function.Embedding.refl _) w none hc hd he hwc hwd ?_ (fun b => hw b) (fun _ h => by simp at h)
    unfold nextChains; split_ifs with h0
    · exact hmem_far_nc
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hmem_far_nc)))
  · push Not at hfar
    obtain ⟨hlen_pos, hnear⟩ := hfar
    have hlen0 : ch.len ≠ 0 := by omega
    set rLast := ch.rows ⟨ch.len - 1, by omega⟩
    set bLast := ch.blks ⟨ch.len - 1, by omega⟩
    have hlt_l := hlt hlen_pos
    have hcase : rNew.val + 2 = rLast.val ∨ rNew.val + 1 = rLast.val := by omega
    rcases hcase with hadj2 | hadj1
    · -- Branch 3 (`brAdj2`): `rNew + 2 = rLast`, `rNew + 1` is empty, `leavesAvoiding1 (bLast/8)` all disjoint from `Wlast`!
      have hr2_ge : 3 ≤ rLast.val := by omega
      have hdir : ∀ j : Fin 7, ∃ i : ↥(Finset.univ \ ch.Wlast : Finset (Fin q)),
          Hit3 pd i.1 rNew hrNew_pos bNew (leavesAvoiding1 ⟨bLast.val / 8, by omega⟩ j) := by
        intro j
        set lf := leavesAvoiding1 ⟨bLast.val / 8, by omega⟩ j
        obtain ⟨i, hi⟩ := closedBlock_direct_of_not_child pf rNew bNew hcl_new lf fun hr1 hch => by
          have hmt := hbetween ⟨rNew.val + 1, hr1⟩ (by dsimp; omega) (fun _ => by dsimp; omega)
          have hm : childBlk bNew lf ∈ closedBlocksAt (List.ofFn pf) ⟨rNew.val + 1, hr1⟩ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hch⟩
          rw [hmt] at hm; exact Finset.notMem_empty _ hm
        refine ⟨⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hiW => ?_⟩⟩, hi⟩
        obtain ⟨lf', hlf'⟩ := hW_wit hlen_pos i hiW
        have hr2_lt : rNew.val + 2 < R_MID := by rw [hadj2]; exact rLast.isLt
        have hlf2 : Hit3 pd i ⟨rNew.val + 2, hr2_lt⟩ (by dsimp; omega) bLast lf' := by
          have he : (⟨rNew.val + 2, hr2_lt⟩ : Fin R_MID) = rLast := Fin.ext hadj2
          simpa only [he] using hlf'
        have heq := hit3_adj2_forces_leaf hi hlf2
        exact leavesAvoiding1_ne ⟨bLast.val / 8, by omega⟩ j (Fin.ext heq)
      let wf : Fin 7 → ↥(Finset.univ \ ch.Wlast : Finset (Fin q)) := fun j => (hdir j).choose
      have hwf : ∀ j, Hit3 pd (wf j).1 rNew hrNew_pos bNew (leavesAvoiding1 ⟨bLast.val / 8, by omega⟩ j) := fun j => (hdir j).choose_spec
      have hwinj : Function.Injective wf := fun a b hab =>
        (leavesAvoiding1 _).injective (hit3_inj_same_row (hwf a) (congrArg Subtype.val hab ▸ hwf b)).2
      let w : Fin 7 ↪ ↥(Finset.univ \ ch.Wlast : Finset (Fin q)) := ⟨wf, hwinj⟩
      have hr2_lt : rLast.val - 2 < R_MID := by have := rLast.isLt; unfold R_MID at *; omega
      have hrEq : rNew = ⟨rLast.val - 2, hr2_lt⟩ := Fin.ext (by dsimp; omega)
      have hmem_a2 : ∃ hr' hlt' hc hd he hwc hwd,
          ch.extend ⟨rLast.val - 2, hr2_lt⟩ hr' bNew hlt' 7 (leavesAvoiding1 ⟨bLast.val / 8, by omega⟩)
            (w.trans (Function.Embedding.subtype _)) none hc hd he hwc hwd ∈ ncAdj2 ch hlen0 := by
        unfold ncAdj2; dsimp only; rw [dif_pos hr2_ge]
        exact ⟨_, _, _, _, _, _, _, List.mem_flatMap.mpr ⟨bNew, Finset.mem_toList.mpr (Finset.mem_univ _),
          List.mem_map.mpr ⟨w, Finset.mem_toList.mpr (Finset.mem_univ _), rfl⟩⟩⟩
      obtain ⟨_, _, _, _, _, _, _, hmem_a2'⟩ := hmem_a2
      obtain ⟨_, _, hc, hd, he, hwc, hwd, hmem_fin⟩ := ch.extend_mem_of_eq (nextChains ch) hrEq.symm _ _ _ _ _ rfl _ _ _ _ _ _ (mem_nextChains_of_ncAdj2 hlen0 hmem_a2')
      exact hpack 7 (leavesAvoiding1 ⟨bLast.val / 8, by omega⟩) (w.trans (Function.Embedding.subtype _)) none hc hd he hwc hwd hmem_fin
        (fun b => hwf b) (fun _ h => by simp at h)
    · -- `rNew + 1 = rLast` (`hr1 : 2 ≤ rLast.val`): split on `both` (`ch.len ≥ 2 ∧ rLast + 1 = rows(len-2)`) and `bNew ∈ parentBlks bLast`!
      have hr1_ge : 2 ≤ rLast.val := by omega
      have hr1_lt : rLast.val - 1 < R_MID := by have := rLast.isLt; unfold R_MID at *; omega
      have hrEq : rNew = ⟨rLast.val - 1, hr1_lt⟩ := Fin.ext (by dsimp; omega)
      have hnot_ch : ∀ (lf : Fin 8), childBlk bNew lf ≠ bLast →
          ∃ i : Fin q, i ∉ ch.Wlast ∧ Hit3 pd i rNew hrNew_pos bNew lf := by
        intro lf hnc
        obtain ⟨i, hi⟩ := closedBlock_direct_of_not_child pf _ bNew hcl_new lf fun hr1 hch => by
          have he : (⟨rNew.val + 1, hr1⟩ : Fin R_MID) = rLast := Fin.ext (by dsimp; omega)
          rw [he] at hch
          have hm : childBlk bNew lf ∈ closedBlocksAt (List.ofFn pf) rLast := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hch⟩
          rw [hch_cl ⟨ch.len - 1, by omega⟩, Finset.mem_singleton] at hm
          exact hnc hm
        refine ⟨i, fun hiW => ?_, hi⟩
        obtain ⟨lf', hlf'⟩ := hW_wit hlen_pos i hiW
        have hr1_lt' : rNew.val + 1 < R_MID := by rw [hadj1]; exact rLast.isLt
        have hlf1 : Hit3 pd i ⟨rNew.val + 1, hr1_lt'⟩ (by dsimp; omega) bLast lf' := by
          have he : (⟨rNew.val + 1, hr1_lt'⟩ : Fin R_MID) = rLast := Fin.ext (by dsimp; omega)
          simpa only [he] using hlf'
        exact hnc (direct_witness_disjoint_from_row_above hi hlf1)
      by_cases hboth : 1 < ch.len ∧ rLast.val + 1 = (ch.rows ⟨ch.len - 2, by omega⟩).val
      · -- `Both` geometry (`rLast + 1 = rows(len-2)`): `excl = Wlast ∪ Wlast2`!
        set bLast2 := ch.blks ⟨ch.len - 2, by omega⟩
        set excl := ch.Wlast ∪ ch.Wlast2
        -- Any leaf `lf ≠ bLast2 / 8` with `childBlk bNew lf ≠ bLast` has its witness `∉ excl`!
        have hnot_excl : ∀ (lf : Fin 8), childBlk bNew lf ≠ bLast → lf ≠ ⟨bLast2.val / 8, by omega⟩ →
            ∃ i : ↥(Finset.univ \ excl : Finset (Fin q)),
              Hit3 pd i.1 rNew hrNew_pos bNew lf := by
          intro lf hnc hnl2
          obtain ⟨i, hiW1, hi⟩ := hnot_ch lf hnc
          refine ⟨⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hm => ?_⟩⟩, hi⟩
          rcases Finset.mem_union.mp hm with h1 | h2
          · exact hiW1 h1
          · obtain ⟨lf2, hlf2⟩ := hW2_wit hboth.1 i h2
            have hr2_lt : rNew.val + 2 < R_MID := by have := (ch.rows ⟨ch.len - 2, by omega⟩).isLt; omega
            have hlf2' : Hit3 pd i ⟨rNew.val + 2, hr2_lt⟩ (by dsimp; omega) bLast2 lf2 := by
              have he : (⟨rNew.val + 2, hr2_lt⟩ : Fin R_MID) = ch.rows ⟨ch.len - 2, by omega⟩ := Fin.ext (by dsimp; have := hboth.2; omega)
              simpa only [he] using hlf2
            exact hnl2 (Fin.ext (hit3_adj2_forces_leaf hi hlf2'))
        by_cases hpar : bNew ∈ parentBlks bLast
        · -- `bNew ∈ parentBlks bLast`: check if ALL 7 leaves `≠ bLast % 8` avoid `Wlast2` (4a) or leaf `bLast2/8` hits some `i ∈ Wlast2` (4b)!
          by_cases h7free : ∀ j : Fin 7, ∃ i : ↥(Finset.univ \ excl : Finset (Fin q)),
              Hit3 pd i.1 rNew hrNew_pos bNew
                (leavesAvoiding1 ⟨bLast.val % 8, Nat.mod_lt _ (by decide)⟩ j)
          · -- Branch 4a!
            let wf : Fin 7 → ↥(Finset.univ \ excl : Finset (Fin q)) := fun j => (h7free j).choose
            have hwf : ∀ j, Hit3 pd (wf j).1 _ hrNew_pos bNew (leavesAvoiding1 ⟨bLast.val % 8, Nat.mod_lt _ (by decide)⟩ j) := fun j => (h7free j).choose_spec
            let w : Fin 7 ↪ ↥(Finset.univ \ excl : Finset (Fin q)) := ⟨wf, fun a b hab =>
              (leavesAvoiding1 _).injective (hit3_inj_same_row (hwf a) (congrArg Subtype.val hab ▸ hwf b)).2⟩
            have hmem_4a : ∃ hr' hlt' hc hd he hwc hwd,
                ch.extend ⟨rLast.val - 1, hr1_lt⟩ hr' bNew hlt' 7 (leavesAvoiding1 ⟨bLast.val % 8, Nat.mod_lt _ (by decide)⟩)
                  (w.trans (Function.Embedding.subtype _)) none hc hd he hwc hwd ∈ ncBoth ch hlen0 := by
              unfold ncBoth; dsimp only; rw [dif_pos ⟨hr1_ge, hboth.1, hboth.2⟩]
              exact ⟨_, _, _, _, _, _, _, List.mem_append_left _ (List.mem_append_left _
                (List.mem_flatMap.mpr ⟨bNew, Finset.mem_toList.mpr hpar,
                  List.mem_map.mpr ⟨w, Finset.mem_toList.mpr (Finset.mem_univ _), rfl⟩⟩))⟩
            obtain ⟨_, _, _, _, _, _, _, hmem_4a'⟩ := hmem_4a
            obtain ⟨_, _, hc, hd, he, hwc, hwd, hmem_fin⟩ := ch.extend_mem_of_eq (nextChains ch) hrEq.symm _ _ _ _ _ rfl _ _ _ _ _ _ (mem_nextChains_of_ncBoth hlen0 hmem_4a')
            exact hpack 7 (leavesAvoiding1 ⟨bLast.val % 8, Nat.mod_lt _ (by decide)⟩) (w.trans (Function.Embedding.subtype _)) none hc hd he hwc hwd hmem_fin
              (fun b => hwf b) (fun _ h => by simp at h)
          · -- Branch 4b: the failing leaf MUST be `bLast2 / 8` and its witness `i ∈ ch.Wlast2`!
            push Not at h7free
            obtain ⟨j0, hj0⟩ := h7free
            set lf0 := leavesAvoiding1 ⟨bLast.val % 8, Nat.mod_lt _ (by decide)⟩ j0
            have hnc0 : childBlk bNew lf0 ≠ bLast := fun heq => by
              have hv := congrArg Fin.val heq; dsimp [childBlk] at hv
              exact leavesAvoiding1_ne ⟨bLast.val % 8, Nat.mod_lt _ (by decide)⟩ j0 (Fin.ext (by dsimp [lf0] at hv ⊢; omega))
            obtain ⟨i0, hi0_nW1, hi0_hit⟩ := hnot_ch lf0 hnc0
            have hi0_W2 : i0 ∈ ch.Wlast2 := by
              by_contra hn2
              exact hj0 ⟨i0, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hm => (Finset.mem_union.mp hm).elim hi0_nW1 hn2⟩⟩ hi0_hit
            have hdir6 : ∀ j : Fin 6, ∃ i : ↥(Finset.univ \ excl : Finset (Fin q)),
                Hit3 pd i.1 rNew hrNew_pos bNew
                  (leavesAvoiding2 ⟨bLast.val % 8, Nat.mod_lt _ (by decide)⟩ ⟨bLast2.val / 8, by omega⟩ j) := fun j =>
              hnot_excl _ (fun heq => by
                have hv := congrArg Fin.val heq; dsimp [childBlk] at hv
                exact (leavesAvoiding2_ne ⟨bLast.val % 8, Nat.mod_lt _ (by decide)⟩ ⟨bLast2.val / 8, by omega⟩ j).1 (Fin.ext (by dsimp at hv ⊢; omega))) (leavesAvoiding2_ne _ _ j).2
            let wf : Fin 6 → ↥(Finset.univ \ excl : Finset (Fin q)) := fun j => (hdir6 j).choose
            have hwf : ∀ j, Hit3 pd (wf j).1 _ hrNew_pos bNew
                (leavesAvoiding2 ⟨bLast.val % 8, Nat.mod_lt _ (by decide)⟩ ⟨bLast2.val / 8, by omega⟩ j) := fun j => (hdir6 j).choose_spec
            let w : Fin 6 ↪ ↥(Finset.univ \ excl : Finset (Fin q)) := ⟨wf, fun a b hab =>
              (leavesAvoiding2 _ _).injective (hit3_inj_same_row (hwf a) (congrArg Subtype.val hab ▸ hwf b)).2⟩
            have hmem_4b : ∃ hr' hlt' hc hd he hwc hwd,
                ch.extend ⟨rLast.val - 1, hr1_lt⟩ hr' bNew hlt' 6
                  (leavesAvoiding2 ⟨bLast.val % 8, Nat.mod_lt _ (by decide)⟩ ⟨bLast2.val / 8, by omega⟩)
                  (w.trans (Function.Embedding.subtype _)) (some i0) hc hd he hwc hwd ∈ ncBoth ch hlen0 := by
              unfold ncBoth; dsimp only; rw [dif_pos ⟨hr1_ge, hboth.1, hboth.2⟩]
              exact ⟨_, _, _, _, _, _, _, List.mem_append_left _ (List.mem_append_right _
                (List.mem_flatMap.mpr ⟨bNew, Finset.mem_toList.mpr hpar,
                  List.mem_flatMap.mpr ⟨⟨i0, Finset.mem_toList.mpr hi0_W2⟩, List.mem_attach _ _,
                    List.mem_map.mpr ⟨w, Finset.mem_toList.mpr (Finset.mem_univ _), rfl⟩⟩⟩))⟩
            obtain ⟨_, _, _, _, _, _, _, hmem_4b'⟩ := hmem_4b
            obtain ⟨_, _, hc, hd, he, hwc, hwd, hmem_fin⟩ := ch.extend_mem_of_eq (nextChains ch) hrEq.symm _ _ _ _ _ rfl _ _ _ _ _ _ (mem_nextChains_of_ncBoth hlen0 hmem_4b')
            exact hpack 6 (leavesAvoiding2 ⟨bLast.val % 8, Nat.mod_lt _ (by decide)⟩ ⟨bLast2.val / 8, by omega⟩)
              (w.trans (Function.Embedding.subtype _)) (some i0) hc hd he hwc hwd hmem_fin (fun b => hwf b)
              (fun i hi => by cases hi; exact ⟨lf0, hi0_hit⟩)
        · -- `bNew ∉ parentBlks bLast`: ALL 8 leaves have `childBlk bNew lf ≠ bLast`!
          have hnc_all : ∀ lf : Fin 8, childBlk bNew lf ≠ bLast := fun lf heq => by
            have hv := congrArg Fin.val heq; dsimp [childBlk] at hv
            exact hpar (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)
          by_cases h8free : ∀ lf : Fin 8, ∃ i : ↥(Finset.univ \ excl : Finset (Fin q)),
              Hit3 pd i.1 rNew hrNew_pos bNew lf
          · -- Branch 1B (`brAdj1NonPar`)!
            let wf : Fin 8 → ↥(Finset.univ \ excl : Finset (Fin q)) := fun lf => (h8free lf).choose
            have hwf : ∀ lf, Hit3 pd (wf lf).1 _ hrNew_pos bNew lf := fun lf => (h8free lf).choose_spec
            let w : Fin 8 ↪ ↥(Finset.univ \ excl : Finset (Fin q)) := ⟨wf, fun a b hab =>
              (hit3_inj_same_row (hwf a) (congrArg Subtype.val hab ▸ hwf b)).2⟩
            let excl_nc : Finset (Fin q) :=
              if h2 : 1 < ch.len ∧ rLast.val + 1 = (ch.rows ⟨ch.len - 2, by omega⟩).val then ch.Wlast ∪ ch.Wlast2 else ch.Wlast
            have hexcl_def : excl_nc = excl := if_pos hboth
            let wT : Fin 8 ↪ ↥(Finset.univ \ excl_nc : Finset (Fin q)) :=
              w.trans (Equiv.subtypeEquivRight (p := fun x => x ∈ Finset.univ \ excl_nc) (q := fun x => x ∈ Finset.univ \ excl)
                (fun x => by rw [hexcl_def])).symm.toEmbedding
            have hwT_eq : wT.trans (Function.Embedding.subtype _) = w.trans (Function.Embedding.subtype _) :=
              Function.Embedding.ext fun _ => rfl
            have hmem_1b : ∃ hr' hlt' hc hd he hwc hwd,
                ch.extend ⟨rLast.val - 1, hr1_lt⟩ hr' bNew hlt' 8 (Function.Embedding.refl _)
                  (wT.trans (Function.Embedding.subtype _)) none hc hd he hwc hwd ∈ ncAdj1NonPar ch hlen0 := by
              unfold ncAdj1NonPar; dsimp only; rw [dif_pos hr1_ge]
              exact ⟨_, _, _, _, _, _, _, List.mem_flatMap.mpr ⟨bNew, Finset.mem_toList.mpr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hpar⟩),
                List.mem_map.mpr ⟨wT, Finset.mem_toList.mpr (Finset.mem_univ _), rfl⟩⟩⟩
            obtain ⟨_, _, _, _, _, _, _, hmem_1b'⟩ := hmem_1b
            obtain ⟨_, _, hc, hd, he, hwc, hwd, hmem_fin⟩ := ch.extend_mem_of_eq (nextChains ch) hrEq.symm _ _ _ _ _ hwT_eq _ _ _ _ _ _ (mem_nextChains_of_ncAdj1NonPar hlen0 hmem_1b')
            exact hpack 8 (Function.Embedding.refl _) (w.trans (Function.Embedding.subtype _)) none hc hd he hwc hwd hmem_fin
              (fun b => hwf b) (fun _ h => by simp at h)
          · -- Branch 4c: failing leaf hits `i0 ∈ ch.Wlast2`, other 7 leaves avoiding `bLast2 / 8` avoid `excl`!
            push Not at h8free
            obtain ⟨lf0, hlf0⟩ := h8free
            obtain ⟨i0, hi0_nW1, hi0_hit⟩ := hnot_ch lf0 (hnc_all lf0)
            have hi0_W2 : i0 ∈ ch.Wlast2 := by
              by_contra hn2
              exact hlf0 ⟨i0, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hm => (Finset.mem_union.mp hm).elim hi0_nW1 hn2⟩⟩ hi0_hit
            have hdir7 : ∀ j : Fin 7, ∃ i : ↥(Finset.univ \ excl : Finset (Fin q)),
                Hit3 pd i.1 rNew hrNew_pos bNew
                  (leavesAvoiding1 ⟨bLast2.val / 8, by omega⟩ j) := fun j =>
              hnot_excl _ (hnc_all _) (leavesAvoiding1_ne _ j)
            let wf : Fin 7 → ↥(Finset.univ \ excl : Finset (Fin q)) := fun j => (hdir7 j).choose
            have hwf : ∀ j, Hit3 pd (wf j).1 _ hrNew_pos bNew (leavesAvoiding1 ⟨bLast2.val / 8, by omega⟩ j) := fun j => (hdir7 j).choose_spec
            let w : Fin 7 ↪ ↥(Finset.univ \ excl : Finset (Fin q)) := ⟨wf, fun a b hab =>
              (leavesAvoiding1 _).injective (hit3_inj_same_row (hwf a) (congrArg Subtype.val hab ▸ hwf b)).2⟩
            have hmem_4c : ∃ hr' hlt' hc hd he hwc hwd,
                ch.extend ⟨rLast.val - 1, hr1_lt⟩ hr' bNew hlt' 7 (leavesAvoiding1 ⟨bLast2.val / 8, by omega⟩)
                  (w.trans (Function.Embedding.subtype _)) (some i0) hc hd he hwc hwd ∈ ncBoth ch hlen0 := by
              unfold ncBoth; dsimp only; rw [dif_pos ⟨hr1_ge, hboth.1, hboth.2⟩]
              exact ⟨_, _, _, _, _, _, _, List.mem_append_right _
                (List.mem_flatMap.mpr ⟨bNew, Finset.mem_toList.mpr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hpar⟩),
                  List.mem_flatMap.mpr ⟨⟨i0, Finset.mem_toList.mpr hi0_W2⟩, List.mem_attach _ _,
                    List.mem_map.mpr ⟨w, Finset.mem_toList.mpr (Finset.mem_univ _), rfl⟩⟩⟩)⟩
            obtain ⟨_, _, _, _, _, _, _, hmem_4c'⟩ := hmem_4c
            obtain ⟨_, _, hc, hd, he, hwc, hwd, hmem_fin⟩ := ch.extend_mem_of_eq (nextChains ch) hrEq.symm _ _ _ _ _ rfl _ _ _ _ _ _ (mem_nextChains_of_ncBoth hlen0 hmem_4c')
            exact hpack 7 (leavesAvoiding1 ⟨bLast2.val / 8, by omega⟩) (w.trans (Function.Embedding.subtype _)) (some i0) hc hd he hwc hwd hmem_fin
              (fun b => hwf b) (fun i hi => by cases hi; exact ⟨lf0, hi0_hit⟩)
      · -- `¬ Both` (`rNew = rLast - 1` and `rLast + 1 ≠ rows(len-2)`):
        have hnot_both : ∀ h2 : 1 < ch.len, rLast.val + 1 ≠ (ch.rows ⟨ch.len - 2, by omega⟩).val :=
          fun h2 he => hboth ⟨h2, he⟩
        by_cases hpar : bNew ∈ parentBlks bLast
        · -- Branch 2 (`brAdj1`)!
          have hdir7 : ∀ j : Fin 7, ∃ i : ↥(Finset.univ \ ch.Wlast : Finset (Fin q)),
              Hit3 pd i.1 rNew hrNew_pos bNew
                (leavesAvoiding1 ⟨bLast.val % 8, Nat.mod_lt _ (by decide)⟩ j) := by
            intro j
            obtain ⟨i, hiW1, hi⟩ := hnot_ch (leavesAvoiding1 ⟨bLast.val % 8, Nat.mod_lt _ (by decide)⟩ j) fun heq => by
              have hv := congrArg Fin.val heq; dsimp [childBlk] at hv
              exact leavesAvoiding1_ne ⟨bLast.val % 8, Nat.mod_lt _ (by decide)⟩ j (Fin.ext (by dsimp at hv ⊢; omega))
            exact ⟨⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hiW1⟩⟩, hi⟩
          let wf : Fin 7 → ↥(Finset.univ \ ch.Wlast : Finset (Fin q)) := fun j => (hdir7 j).choose
          have hwf : ∀ j, Hit3 pd (wf j).1 _ hrNew_pos bNew (leavesAvoiding1 ⟨bLast.val % 8, Nat.mod_lt _ (by decide)⟩ j) := fun j => (hdir7 j).choose_spec
          let w : Fin 7 ↪ ↥(Finset.univ \ ch.Wlast : Finset (Fin q)) := ⟨wf, fun a b hab =>
            (leavesAvoiding1 _).injective (hit3_inj_same_row (hwf a) (congrArg Subtype.val hab ▸ hwf b)).2⟩
          have hmem_a1 : ∃ hr' hlt' hc hd he hwc hwd,
              ch.extend ⟨rLast.val - 1, hr1_lt⟩ hr' bNew hlt' 7 (leavesAvoiding1 ⟨bLast.val % 8, Nat.mod_lt _ (by decide)⟩)
                (w.trans (Function.Embedding.subtype _)) none hc hd he hwc hwd ∈ ncAdj1 ch hlen0 := by
            unfold ncAdj1; dsimp only; rw [dif_pos ⟨hr1_ge, hnot_both⟩]
            exact ⟨_, _, _, _, _, _, _, List.mem_flatMap.mpr ⟨bNew, Finset.mem_toList.mpr hpar,
              List.mem_map.mpr ⟨w, Finset.mem_toList.mpr (Finset.mem_univ _), rfl⟩⟩⟩
          obtain ⟨_, _, _, _, _, _, _, hmem_a1'⟩ := hmem_a1
          obtain ⟨_, _, hc, hd, he, hwc, hwd, hmem_fin⟩ := ch.extend_mem_of_eq (nextChains ch) hrEq.symm _ _ _ _ _ rfl _ _ _ _ _ _ (mem_nextChains_of_ncAdj1 hlen0 hmem_a1')
          exact hpack 7 (leavesAvoiding1 ⟨bLast.val % 8, Nat.mod_lt _ (by decide)⟩) (w.trans (Function.Embedding.subtype _)) none hc hd he hwc hwd hmem_fin
            (fun b => hwf b) (fun _ h => by simp at h)
        · -- Branch 1B (`brAdj1NonPar`, with `excl = ch.Wlast`)!
          have hdir8 : ∀ lf : Fin 8, ∃ i : ↥(Finset.univ \ ch.Wlast : Finset (Fin q)),
              Hit3 pd i.1 rNew hrNew_pos bNew lf := by
            intro lf
            obtain ⟨i, hiW1, hi⟩ := hnot_ch lf fun heq => by
              have hv := congrArg Fin.val heq; dsimp [childBlk] at hv
              exact hpar (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)
            exact ⟨⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hiW1⟩⟩, hi⟩
          let wf : Fin 8 → ↥(Finset.univ \ ch.Wlast : Finset (Fin q)) := fun lf => (hdir8 lf).choose
          have hwf : ∀ lf, Hit3 pd (wf lf).1 _ hrNew_pos bNew lf := fun lf => (hdir8 lf).choose_spec
          let w : Fin 8 ↪ ↥(Finset.univ \ ch.Wlast : Finset (Fin q)) := ⟨wf, fun a b hab =>
            (hit3_inj_same_row (hwf a) (congrArg Subtype.val hab ▸ hwf b)).2⟩
          let excl_nc : Finset (Fin q) :=
            if h2 : 1 < ch.len ∧ rLast.val + 1 = (ch.rows ⟨ch.len - 2, by omega⟩).val then ch.Wlast ∪ ch.Wlast2 else ch.Wlast
          have hexcl_def : excl_nc = ch.Wlast := if_neg hboth
          let wT : Fin 8 ↪ ↥(Finset.univ \ excl_nc : Finset (Fin q)) :=
            w.trans (Equiv.subtypeEquivRight (p := fun x => x ∈ Finset.univ \ excl_nc) (q := fun x => x ∈ Finset.univ \ ch.Wlast)
              (fun x => by rw [hexcl_def])).symm.toEmbedding
          have hwT_eq : wT.trans (Function.Embedding.subtype _) = w.trans (Function.Embedding.subtype _) :=
            Function.Embedding.ext fun _ => rfl
          have hmem_1b : ∃ hr' hlt' hc hd he hwc hwd,
              ch.extend ⟨rLast.val - 1, hr1_lt⟩ hr' bNew hlt' 8 (Function.Embedding.refl _)
                (wT.trans (Function.Embedding.subtype _)) none hc hd he hwc hwd ∈ ncAdj1NonPar ch hlen0 := by
            unfold ncAdj1NonPar; dsimp only; rw [dif_pos hr1_ge]
            exact ⟨_, _, _, _, _, _, _, List.mem_flatMap.mpr ⟨bNew, Finset.mem_toList.mpr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hpar⟩),
              List.mem_map.mpr ⟨wT, Finset.mem_toList.mpr (Finset.mem_univ _), rfl⟩⟩⟩
          obtain ⟨_, _, _, _, _, _, _, hmem_1b'⟩ := hmem_1b
          obtain ⟨_, _, hc, hd, he, hwc, hwd, hmem_fin⟩ := ch.extend_mem_of_eq (nextChains ch) hrEq.symm _ _ _ _ _ hwT_eq _ _ _ _ _ _ (mem_nextChains_of_ncAdj1NonPar hlen0 hmem_1b')
          exact hpack 8 (Function.Embedding.refl _) (w.trans (Function.Embedding.subtype _)) none hc hd he hwc hwd hmem_fin
            (fun b => hwf b) (fun _ h => by simp at h)

/-- **Full Multi-Step Completeness**: if `pf` has `≤ 1` closed block per row and `k` closed rows `R` (`k ≤ R.card`),
    then `pf` hits some `ch ∈ chainsOfLen q k` whose `rows` are the TOP `k` closed rows of `pf`! -/
theorem exists_mem_chainsOfLen_of_closedRows {q : Nat} (pf : Fin q → HMsgBody)
    (hno2 : ∀ r : Fin R_MID, (closedBlocksAt (List.ofFn pf) r).card ≤ 1)
    (k : Nat) (hk : k ≤ (Finset.univ.filter fun r : Fin R_MID => (closedBlocksAt (List.ofFn pf) r).Nonempty).card) :
    let R := Finset.univ.filter fun r : Fin R_MID => (closedBlocksAt (List.ofFn pf) r).Nonempty
    ∃ ch ∈ chainsOfLen q k,
      ch.hit (fun ki => (pathToDigits (pf ki.2).path53).1 ki.1) ∧
      (∀ j : Fin ch.len, ch.rows j ∈ R ∧ closedBlocksAt (List.ofFn pf) (ch.rows j) = {ch.blks j}) ∧
      (∀ r' ∈ R, (∀ j : Fin ch.len, r' ≠ ch.rows j) →
        ∀ h : 0 < ch.len, r'.val < (ch.rows ⟨ch.len - 1, by omega⟩).val) := by
  classical
  set R := Finset.univ.filter fun r : Fin R_MID => (closedBlocksAt (List.ofFn pf) r).Nonempty
  -- Prove a stronger inductive invariant carrying `hW_wit` and `hW2_wit`!
  suffices hs : ∀ m ≤ R.card,
      ∃ ch ∈ chainsOfLen q m,
        ch.hit (fun ki => (pathToDigits (pf ki.2).path53).1 ki.1) ∧
        (∀ j : Fin ch.len, ch.rows j ∈ R ∧ closedBlocksAt (List.ofFn pf) (ch.rows j) = {ch.blks j}) ∧
        (∀ r' ∈ R, (∀ j : Fin ch.len, r' ≠ ch.rows j) →
          ∀ h : 0 < ch.len, r'.val < (ch.rows ⟨ch.len - 1, by omega⟩).val) ∧
        (∀ (h : 0 < ch.len) (i : Fin q), i ∈ ch.Wlast →
          ∃ lf : Fin 8, Hit3 (fun u => (pathToDigits (pf u).path53).1) i
            (ch.rows ⟨ch.len - 1, by omega⟩) (ch.hpos _) (ch.blks ⟨ch.len - 1, by omega⟩) lf) ∧
        (∀ (h : 1 < ch.len) (i : Fin q), i ∈ ch.Wlast2 →
          ∃ lf : Fin 8, Hit3 (fun u => (pathToDigits (pf u).path53).1) i
            (ch.rows ⟨ch.len - 2, by omega⟩) (ch.hpos _) (ch.blks ⟨ch.len - 2, by omega⟩) lf) by
    obtain ⟨ch, h1, h2, h3, h4, _, _⟩ := hs k hk
    exact ⟨ch, h1, h2, h3, h4⟩
  intro m hm
  induction m with
  | zero =>
      refine ⟨ValidChain.empty q, by simp [chainsOfLen], ⟨fun a => Fin.elim0 a, fun ⟨_, h⟩ => absurd h (Finset.notMem_empty _)⟩,
        fun j => Fin.elim0 j, fun _ _ _ h => absurd h (by dsimp [ValidChain.empty]; omega), fun h => absurd h (by dsimp [ValidChain.empty]; omega), fun h => absurd h (by dsimp [ValidChain.empty]; omega)⟩
  | succ m ih =>
      obtain ⟨ch, hch_mem, hch_hit, hch_cl, hch_top, hW1, hW2⟩ := ih (by omega)
      have hlen : ch.len = m := mem_chainsOfLen_len hch_mem
      -- Pick the largest remaining row `rNew ∈ R \ image ch.rows`!
      set used : Finset (Fin R_MID) := Finset.univ.image ch.rows
      have hused_card : used.card ≤ m := (Finset.card_image_le).trans (by rw [Finset.card_univ, Fintype.card_fin, hlen])
      have hrem_ne : (R \ used).Nonempty := Finset.card_pos.mp (by
        have h1 : R.card ≤ (R \ used).card + used.card := by
          have := Finset.card_sdiff_add_card_inter R used
          have := Finset.card_le_card (Finset.inter_subset_right (s₁ := R) (s₂ := used))
          omega
        omega)
      let rNew := (R \ used).max' hrem_ne
      have hrNew_m := Finset.mem_sdiff.mp (Finset.max'_mem (R \ used) hrem_ne)
      have hrNew_R : rNew ∈ R := hrNew_m.1
      have hrNew_not_used : ∀ j : Fin ch.len, rNew ≠ ch.rows j := fun j heq =>
        hrNew_m.2 (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, heq.symm⟩)
      have hrNew_lt : ∀ h : 0 < ch.len, rNew.val < (ch.rows ⟨ch.len - 1, by omega⟩).val :=
        hch_top rNew hrNew_R hrNew_not_used
      have hrNew_ne : (closedBlocksAt (List.ofFn pf) rNew).Nonempty := (Finset.mem_filter.mp hrNew_R).2
      have hrNew_c1 : (closedBlocksAt (List.ofFn pf) rNew).card = 1 :=
        le_antisymm (hno2 rNew) (Finset.card_pos.mpr hrNew_ne)
      obtain ⟨bNew, hbNew⟩ := Finset.card_eq_one.mp hrNew_c1
      have hbetween : ∀ r' : Fin R_MID, rNew.val < r'.val →
          (∀ h : 0 < ch.len, r'.val < (ch.rows ⟨ch.len - 1, by omega⟩).val) →
          closedBlocksAt (List.ofFn pf) r' = ∅ := by
        intro r' hgt hlt'
        by_contra hne
        have hr'R : r' ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.nonempty_iff_ne_empty.mpr hne⟩
        have hr'nu : r' ∉ used := by
          intro hm'; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hm'
          have hpos : 0 < ch.len := Nat.pos_of_ne_zero (fun h0 => by have := j.isLt; omega)
          have hge : (ch.rows ⟨ch.len - 1, by omega⟩).val ≤ (ch.rows j).val := by
            by_cases he : j.val = ch.len - 1
            · have : j = ⟨ch.len - 1, by omega⟩ := Fin.ext he; rw [this]
            · have := ch.hdec j ⟨ch.len - 1, by omega⟩ (by have := j.isLt; dsimp; omega); omega
          have := hlt' hpos; omega
        have hle := Finset.le_max' (R \ used) r' (Finset.mem_sdiff.mpr ⟨hr'R, hr'nu⟩)
        have : r'.val ≤ rNew.val := hle
        omega
      obtain ⟨ch', hch'_mem, hch'_hit, hch'_cl, hW1', hW2', hlen', hrows_old, hr_last, hb_last⟩ :=
        exists_mem_nextChains_of_next_closed pf hno2 ch hch_hit (fun j => (hch_cl j).2) hW1 hW2
          rNew bNew hbNew hrNew_lt hbetween
      refine ⟨ch', List.mem_flatMap.mpr ⟨ch, hch_mem, hch'_mem⟩, hch'_hit, ?_, ?_, hW1', hW2'⟩
      · intro j
        refine ⟨?_, hch'_cl j⟩
        by_cases hj : j.val < ch.len
        · have he : j = ⟨j.val, by omega⟩ := Fin.ext rfl
          rw [he, (hrows_old ⟨j.val, hj⟩).1]; exact (hch_cl ⟨j.val, hj⟩).1
        · have he : j = ⟨ch.len, by omega⟩ := Fin.ext (by have := j.isLt; dsimp; omega)
          rw [he, hr_last]; exact hrNew_R
      · intro r' hr'R hr'ne _
        have hr'nu : r' ∉ used := by
          intro hm'; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hm'
          exact hr'ne ⟨j.val, by omega⟩ (hrows_old j).1.symm
        have hle : r'.val ≤ rNew.val := Finset.le_max' (R \ used) r' (Finset.mem_sdiff.mpr ⟨hr'R, hr'nu⟩)
        have hne_new : r' ≠ rNew := by
          intro h; exact hr'ne ⟨ch.len, by omega⟩ (h.trans hr_last.symm)
        have hlt_new : r'.val < rNew.val := Nat.lt_of_le_of_ne hle (fun h => hne_new (Fin.ext h))
        have he : (⟨ch'.len - 1, by omega⟩ : Fin ch'.len) = ⟨ch.len, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [he, hr_last]; exact hlt_new

/-! ### 5. List Union Bound for `ValidChain` + `topSliceOk` + `segs` -/

theorem avgPi_exists_chain_le {q : Nat} (L : List (ValidChain q)) :
    avgPi (Fin 17 × Fin q) (Fin 8) (fun g => if ∃ ch ∈ L, ch.hit g then (1 : ℚ) else 0) ≤
      (L.map ValidChain.wt).sum := by
  classical
  have hpt : ∀ g : Fin 17 × Fin q → Fin 8,
      (if ∃ ch ∈ L, ch.hit g then (1 : ℚ) else 0) ≤ (L.map fun ch => if ch.hit g then (1 : ℚ) else 0).sum := by
    intro g
    induction L with
    | nil => simp
    | cons ch tl ih =>
        simp only [List.mem_cons, exists_eq_or_imp, List.map_cons, List.sum_cons]
        split_ifs with h1 h2
        · have hnn : 0 ≤ (tl.map fun ch' => if ch'.hit g then (1 : ℚ) else 0).sum :=
            List.sum_nonneg fun x hx => by obtain ⟨c, _, rfl⟩ := List.mem_map.mp hx; split_ifs <;> norm_num
          linarith
        · rcases h1 with h1 | h1
          · exact absurd h1 h2
          · simpa [h1] using ih
        · have hnn : 0 ≤ (tl.map fun ch' => if ch'.hit g then (1 : ℚ) else 0).sum :=
            List.sum_nonneg fun x hx => by obtain ⟨c, _, rfl⟩ := List.mem_map.mp hx; split_ifs <;> norm_num
          linarith
        · have hnn : 0 ≤ (tl.map fun ch' => if ch'.hit g then (1 : ℚ) else 0).sum :=
            List.sum_nonneg fun x hx => by obtain ⟨c, _, rfl⟩ := List.mem_map.mp hx; split_ifs <;> norm_num
          linarith
  have havg_list : ∀ (xs : List (ValidChain q)),
      avgPi (Fin 17 × Fin q) (Fin 8) (fun g => (xs.map fun ch => if ch.hit g then (1 : ℚ) else 0).sum) =
      (xs.map ValidChain.wt).sum := by
    intro xs; induction xs with
    | nil => simp [avgPi]
    | cons ch tl ih =>
        simp only [List.map_cons, List.sum_cons]
        rw [avgPi_add, ch.avgPi_hit, ih]
  exact (avgPi_mono hpt).trans_eq (havg_list L)

open Classical in
/-- List union bound combining `ValidChain` + `topSliceOk` + `segs` via `avg_body_bars_extra_segs_le`! -/
theorem avg_body_exists_chain_segs_le {q : Nat} (L : List (ValidChain q))
    (nt : ValidChain q → Nat) (hnt : ∀ ch ∈ L, nt ch ≤ 15)
    (htop_bars : ∀ ch ∈ L, nt ch ≠ 0 → ∀ a : Fin ch.mTot, nt ch + 2 ≤ (ch.bs.r a).val)
    (hE_top : ∀ ch ∈ L, nt ch ≠ 0 → ∀ c ∈ ch.E, nt ch + 1 ≤ c.1.val)
    (segs : ValidChain q → List GridSeg)
    (htop_segs : ∀ ch ∈ L, nt ch ≠ 0 → ∀ seg ∈ segs ch, nt ch + 3 ≤ seg.s0)
    (hseg_disj : ∀ ch ∈ L, (segs ch).Pairwise fun s1 s2 => s1.s0 + s1.kMid + 3 ≤ s2.s0)
    (hseg_leaf : ∀ ch ∈ L, ∀ seg ∈ segs ch, seg.hasLeaf = true → ∀ seg' ∈ segs ch, seg' ≠ seg → seg'.hasLeaf = false)
    (hseg_ok : ∀ ch ∈ L, ∀ seg ∈ segs ch, seg.okForBars ch.bs.r ch.bs.blk)
    (hE_segs : ∀ ch ∈ L, ∀ seg ∈ segs ch, ∀ c ∈ ch.E, c ∉ seg.cells q)
    (W : ℚ)
    (hW : ∀ ch ∈ L, exactTop1D q (nt ch) * ((segs ch).map (GridSeg.bound q)).prod ≤ W) :
    avgPi (Fin 17) (Fin 8) (fun td =>
      avgPi Unit (Fin 4) (fun tx =>
        avgPi (Fin 16) (Fin 40) (fun tmr =>
          avgPi Unit (Fin 60) (fun ttr =>
            avgPi (Fin 17 × Fin q) (Fin 8) (fun g =>
              avgPi (Fin q) (Fin 4) (fun px =>
                avgPi (Fin 16) (Fin q → Fin 40) (fun pmr =>
                  avgPi (Fin q) (Fin 60) (fun ptr =>
                    if ∃ ch, ∃ hch : ch ∈ L, ch.hit g ∧
                        topSliceOk (nt ch) (hnt ch hch)
                          (fun j => td ⟨j.val, by have := hnt ch hch; omega⟩)
                          (fun j => tmr ⟨j.val, by have := hnt ch hch; omega⟩)
                          (fun j i => g (⟨j.val, by have := hnt ch hch; omega⟩, i))
                          (fun j => pmr ⟨j.val, by have := hnt ch hch; omega⟩) ∧
                        (∀ seg ∈ segs ch, segSliceGridOk seg.s0 seg.kMid seg.hasLeaf seg.hs2 seg.hsk td tx tmr ttr g px pmr ptr)
                    then (1 : ℚ) else 0)))))))) ≤
    (L.map ValidChain.wt).sum * W := by
  classical
  induction L with
  | nil => simp [avgPi_const]
  | cons ch tl ih =>
      have hnt_ch := hnt ch (by simp)
      have hpt : ∀ td tx tmr ttr g px pmr ptr,
          (if ∃ ch', ∃ hch' : ch' ∈ ch :: tl, ch'.hit g ∧
              topSliceOk (nt ch') (hnt ch' hch')
                (fun j => td ⟨j.val, by have := hnt ch' hch'; omega⟩)
                (fun j => tmr ⟨j.val, by have := hnt ch' hch'; omega⟩)
                (fun j i => g (⟨j.val, by have := hnt ch' hch'; omega⟩, i))
                (fun j => pmr ⟨j.val, by have := hnt ch' hch'; omega⟩) ∧
              (∀ seg ∈ segs ch', segSliceGridOk seg.s0 seg.kMid seg.hasLeaf seg.hs2 seg.hsk td tx tmr ttr g px pmr ptr)
           then (1 : ℚ) else 0) ≤
          (if ch.hit g ∧
              topSliceOk (nt ch) hnt_ch
                (fun j => td ⟨j.val, by omega⟩) (fun j => tmr ⟨j.val, by omega⟩)
                (fun j i => g (⟨j.val, by omega⟩, i)) (fun j => pmr ⟨j.val, by omega⟩) ∧
              (∀ seg ∈ segs ch, segSliceGridOk seg.s0 seg.kMid seg.hasLeaf seg.hs2 seg.hsk td tx tmr ttr g px pmr ptr)
           then (1 : ℚ) else 0) +
          (if ∃ ch', ∃ hch' : ch' ∈ tl, ch'.hit g ∧
              topSliceOk (nt ch') (hnt ch' (by simp [hch']))
                (fun j => td ⟨j.val, by have := hnt ch' (by simp [hch']); omega⟩)
                (fun j => tmr ⟨j.val, by have := hnt ch' (by simp [hch']); omega⟩)
                (fun j i => g (⟨j.val, by have := hnt ch' (by simp [hch']); omega⟩, i))
                (fun j => pmr ⟨j.val, by have := hnt ch' (by simp [hch']); omega⟩) ∧
              (∀ seg ∈ segs ch', segSliceGridOk seg.s0 seg.kMid seg.hasLeaf seg.hs2 seg.hsk td tx tmr ttr g px pmr ptr)
           then (1 : ℚ) else 0) := by
        intro td tx tmr ttr g px pmr ptr
        by_cases h1 : ∃ ch', ∃ hch' : ch' ∈ ch :: tl, ch'.hit g ∧
            topSliceOk (nt ch') (hnt ch' hch')
              (fun j => td ⟨j.val, by have := hnt ch' hch'; omega⟩)
              (fun j => tmr ⟨j.val, by have := hnt ch' hch'; omega⟩)
              (fun j i => g (⟨j.val, by have := hnt ch' hch'; omega⟩, i))
              (fun j => pmr ⟨j.val, by have := hnt ch' hch'; omega⟩) ∧
            (∀ seg ∈ segs ch', segSliceGridOk seg.s0 seg.kMid seg.hasLeaf seg.hs2 seg.hsk td tx tmr ttr g px pmr ptr)
        · rw [if_pos h1]
          rcases h1 with ⟨ch', hm, hp⟩
          rcases List.mem_cons.mp hm with rfl | htl
          · rw [if_pos hp]; split_ifs <;> norm_num
          · have htl_ex : ∃ c, ∃ hc : c ∈ tl, c.hit g ∧
                topSliceOk (nt c) (hnt c (by simp [hc]))
                  (fun j => td ⟨j.val, by have := hnt c (by simp [hc]); omega⟩)
                  (fun j => tmr ⟨j.val, by have := hnt c (by simp [hc]); omega⟩)
                  (fun j i => g (⟨j.val, by have := hnt c (by simp [hc]); omega⟩, i))
                  (fun j => pmr ⟨j.val, by have := hnt c (by simp [hc]); omega⟩) ∧
                (∀ seg ∈ segs c, segSliceGridOk seg.s0 seg.kMid seg.hasLeaf seg.hs2 seg.hsk td tx tmr ttr g px pmr ptr) :=
              ⟨ch', htl, hp⟩
            rw [if_pos htl_ex]; split_ifs <;> norm_num
        · rw [if_neg h1]; split_ifs <;> norm_num
      refine (avgPi_mono fun td => avgPi_mono fun tx => avgPi_mono fun tmr => avgPi_mono fun ttr =>
        avgPi_mono fun g => avgPi_mono fun px => avgPi_mono fun pmr => avgPi_mono fun ptr =>
          hpt td tx tmr ttr g px pmr ptr).trans ?_
      simp_rw [avgPi_add]
      simp only [List.map_cons, List.sum_cons, add_mul]
      refine add_le_add ?_ (ih (fun c hc => hnt c (by simp [hc])) (fun c hc => htop_bars c (by simp [hc]))
        (fun c hc => hE_top c (by simp [hc])) (fun c hc => htop_segs c (by simp [hc]))
        (fun c hc => hseg_disj c (by simp [hc])) (fun c hc => hseg_leaf c (by simp [hc]))
        (fun c hc => hseg_ok c (by simp [hc])) (fun c hc => hE_segs c (by simp [hc]))
        (fun c hc => hW c (by simp [hc])))
      have h1 := avg_body_bars_extra_segs_le ch.bs ch.E ch.vals ch.hE_disj (nt ch) hnt_ch
        (htop_bars ch (by simp)) (hE_top ch (by simp)) (segs ch)
        (htop_segs ch (by simp)) (hseg_disj ch (by simp)) (hseg_leaf ch (by simp))
        (hseg_ok ch (by simp)) (hE_segs ch (by simp))
      refine (le_of_eq ?_).trans (h1.trans ?_)
      · refine avgPi_congr fun td => avgPi_congr fun tx => avgPi_congr fun tmr => avgPi_congr fun ttr =>
          avgPi_congr fun g => avgPi_congr fun px => avgPi_congr fun pmr => avgPi_congr fun ptr =>
            if_congr (by unfold ValidChain.hit; tauto) rfl rfl
      · calc ((512 : ℚ) ^ ch.mTot)⁻¹ * ((8 : ℚ) ^ ch.E.card)⁻¹ * exactTop1D q (nt ch) * ((segs ch).map (GridSeg.bound q)).prod
            = ch.wt * (exactTop1D q (nt ch) * ((segs ch).map (GridSeg.bound q)).prod) := by unfold ValidChain.wt; ring
          _ ≤ ch.wt * W := mul_le_mul_of_nonneg_left (hW ch (by simp)) ch.wt_nonneg

/-! ### 6. Subcase `k ≥ 5` (`t5 = c5 * qLf`) -/

def E_noSR2_k (k : Nat) (P : List HMsgBody) : Prop :=
  (∀ r : Fin R_MID, (closedBlocksAt P r).card ≤ 1) ∧
  (Finset.univ.filter fun r : Fin R_MID => (closedBlocksAt P r).Nonempty).card = k

def E_noSR2_ge5 (P : List HMsgBody) : Prop :=
  (∀ r : Fin R_MID, (closedBlocksAt P r).card ≤ 1) ∧
  5 ≤ (Finset.univ.filter fun r : Fin R_MID => (closedBlocksAt P r).Nonempty).card

theorem uc_noSR2_ge5_bound (q : Nat) (hq : q ≤ 84) :
    expectedValue (sampleList bodyDist q) (fun P => ind (E_noSR2_ge5 P) * cfun bodyDist bodyCoveredGT P) ≤
      ENNReal.ofReal ((cNoSR2 q 5 * qLfRat q : ℚ) : ℝ) := by
  classical
  have hc5_nn : 0 ≤ cNoSR2 q 5 := (List.sum_nonneg fun x hx => by
    obtain ⟨ch, _, rfl⟩ := List.mem_map.mp hx; exact ch.wt_nonneg).trans (sum_chainsOfLen_wt_le hq 5)
  refine ev_ind_cfun_le_mul_qLf_digits E_noSR2_ge5 (fun g => ∃ ch ∈ chainsOfLen q 5, ch.hit g) hc5_nn ?_ ?_
  · rintro pf ⟨hno2, h5⟩
    obtain ⟨ch, hm, hhit, _, _⟩ := exists_mem_chainsOfLen_of_closedRows pf hno2 5 h5
    exact ⟨ch, hm, hhit⟩
  · exact (avgPi_exists_chain_le (chainsOfLen q 5)).trans (sum_chainsOfLen_wt_le hq 5)

/-! ### 7. Shared `okForBars` & `E`-Disjointness Helpers for `ValidChain` Segments -/

theorem ValidChain.okForBars_iso {q : Nat} (ch : ValidChain q) (j : Fin ch.len)
    (s0 kMid : Nat) (hasLeaf : Bool) (hs2 : 2 ≤ s0) (hsk : s0 + kMid ≤ 16)
    (hs0_eq : s0 = (ch.rows j).val + 1)
    (hno_other : ∀ j' : Fin ch.len, j' ≠ j → (ch.rows j').val ≤ s0 - 4 ∨ s0 + kMid + 2 ≤ (ch.rows j').val) :
    ({ s0 := s0, kMid := kMid, hasLeaf := hasLeaf, mB := 0, n1B := 0, n2B := 0, isoBlk := some (ch.blks j), hs2 := hs2, hsk := hsk } : GridSeg).okForBars ch.bs.r ch.bs.blk := by
  unfold GridSeg.okForBars; dsimp only
  refine ⟨fun a => ?_, fun a => ?_⟩
  · obtain ⟨j', hj', _⟩ := ch.hrow_mem a
    rw [hj']
    by_cases he : j' = j
    · subst he; left; omega
    · rcases hno_other j' he with h | h
      · left; omega
      · right; omega
  · obtain ⟨j', hj', hjb'⟩ := ch.hrow_mem a
    rw [hj', hjb']
    by_cases he : j' = j
    · subst he; left; exact ⟨by omega, rfl⟩
    · have := ch.hpos j'
      rcases hno_other j' he with h | h
      · right; left; omega
      · right; right; omega

theorem ValidChain.okForBars_boost {q : Nat} (ch : ValidChain q)
    (s0 kMid : Nat) (hasLeaf : Bool) (mB n1B n2B : Nat) (hs2 : 2 ≤ s0) (hsk : s0 + kMid ≤ 16)
    (hrow_out : ∀ j : Fin ch.len, (ch.rows j).val ≤ s0 - 1 ∨ s0 + kMid + 2 ≤ (ch.rows j).val)
    (hmB : (Finset.univ.filter fun j : Fin ch.len => s0 - 3 ≤ (ch.rows j).val ∧ (ch.rows j).val ≤ s0 - 1).card ≤ mB)
    (hn1B : (Finset.univ.filter fun j : Fin ch.len => s0 - 2 ≤ (ch.rows j).val ∧ (ch.rows j).val ≤ s0 - 1).card ≤ n1B)
    (hn2B : 1 ≤ n2B) :
    ({ s0 := s0, kMid := kMid, hasLeaf := hasLeaf, mB := mB, n1B := n1B, n2B := n2B, isoBlk := none, hs2 := hs2, hsk := hsk } : GridSeg).okForBars ch.bs.r ch.bs.blk := by
  have hbar_le : ∀ t : Nat, (barBlocksAt ch.bs.r ch.bs.blk t).card ≤
      (Finset.univ.filter fun j : Fin ch.len => (ch.rows j).val = t).card := fun t => by
    by_cases h : ∃ j : Fin ch.len, (ch.rows j).val = t
    · obtain ⟨j, hj⟩ := h
      exact (ch.card_barBlocksAt_le_one t).trans (Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩)
    · push Not at h; rw [(ch.barBlocksAt_subset t).2 h]; simp
  have h1 := hbar_le (s0 - 1)
  have h2 := hbar_le (s0 - 2)
  have h3 := hbar_le (s0 - 3)
  have hdisj12 : Disjoint (Finset.univ.filter fun j : Fin ch.len => (ch.rows j).val = s0 - 1)
                          (Finset.univ.filter fun j : Fin ch.len => (ch.rows j).val = s0 - 2) :=
    Finset.disjoint_filter.mpr fun _ _ a b => by omega
  have hsub12 : (Finset.univ.filter fun j : Fin ch.len => (ch.rows j).val = s0 - 1) ∪
                (Finset.univ.filter fun j : Fin ch.len => (ch.rows j).val = s0 - 2) ⊆
                Finset.univ.filter fun j : Fin ch.len => s0 - 2 ≤ (ch.rows j).val ∧ (ch.rows j).val ≤ s0 - 1 := fun j hj => by
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; omega
  have hc12 : (barBlocksAt ch.bs.r ch.bs.blk (s0 - 1)).card + (barBlocksAt ch.bs.r ch.bs.blk (s0 - 2)).card ≤ n1B := by
    calc _ ≤ (Finset.univ.filter fun j : Fin ch.len => (ch.rows j).val = s0 - 1).card +
             (Finset.univ.filter fun j : Fin ch.len => (ch.rows j).val = s0 - 2).card := Nat.add_le_add h1 h2
      _ = ((Finset.univ.filter fun j : Fin ch.len => (ch.rows j).val = s0 - 1) ∪
           (Finset.univ.filter fun j : Fin ch.len => (ch.rows j).val = s0 - 2)).card := (Finset.card_union_of_disjoint hdisj12).symm
      _ ≤ (Finset.univ.filter fun j : Fin ch.len => s0 - 2 ≤ (ch.rows j).val ∧ (ch.rows j).val ≤ s0 - 1).card := Finset.card_le_card hsub12
      _ ≤ n1B := hn1B
  have hdisj123 : Disjoint ((Finset.univ.filter fun j : Fin ch.len => (ch.rows j).val = s0 - 1) ∪
                            (Finset.univ.filter fun j : Fin ch.len => (ch.rows j).val = s0 - 2))
                           (Finset.univ.filter fun j : Fin ch.len => (ch.rows j).val = s0 - 3) :=
    Finset.disjoint_left.mpr fun j hj1 hj2 => by
      have := ch.hpos j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2; omega
  have hsub123 : ((Finset.univ.filter fun j : Fin ch.len => (ch.rows j).val = s0 - 1) ∪
                  (Finset.univ.filter fun j : Fin ch.len => (ch.rows j).val = s0 - 2)) ∪
                 (Finset.univ.filter fun j : Fin ch.len => (ch.rows j).val = s0 - 3) ⊆
                 Finset.univ.filter fun j : Fin ch.len => s0 - 3 ≤ (ch.rows j).val ∧ (ch.rows j).val ≤ s0 - 1 := fun j hj => by
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; omega
  have hc123 : (barBlocksAt ch.bs.r ch.bs.blk (s0 - 1)).card + (barBlocksAt ch.bs.r ch.bs.blk (s0 - 2)).card +
      (barBlocksAt ch.bs.r ch.bs.blk (s0 - 3)).card ≤ mB := by
    calc _ ≤ ((Finset.univ.filter fun j : Fin ch.len => (ch.rows j).val = s0 - 1) ∪
              (Finset.univ.filter fun j : Fin ch.len => (ch.rows j).val = s0 - 2)).card +
             (Finset.univ.filter fun j : Fin ch.len => (ch.rows j).val = s0 - 3).card := by
            rw [Finset.card_union_of_disjoint hdisj12]; omega
      _ = (((Finset.univ.filter fun j : Fin ch.len => (ch.rows j).val = s0 - 1) ∪
            (Finset.univ.filter fun j : Fin ch.len => (ch.rows j).val = s0 - 2)) ∪
           (Finset.univ.filter fun j : Fin ch.len => (ch.rows j).val = s0 - 3)).card := (Finset.card_union_of_disjoint hdisj123).symm
      _ ≤ (Finset.univ.filter fun j : Fin ch.len => s0 - 3 ≤ (ch.rows j).val ∧ (ch.rows j).val ≤ s0 - 1).card := Finset.card_le_card hsub123
      _ ≤ mB := hmB
  refine ⟨fun a => by obtain ⟨j, hj, _⟩ := ch.hrow_mem a; rw [hj]; exact hrow_out j, hc123, hc12, (ch.card_barBlocksAt_le_one _).trans hn2B⟩

/-- Automatic `ch.E` disjointness from any segment `seg` whose rows avoid ALL 3-consecutive clusters of `ch`! -/
theorem ValidChain.E_disj_seg {q : Nat} (ch : ValidChain q) (seg : GridSeg)
    (hrow_out : ∀ j : Fin ch.len, (ch.rows j).val ≤ seg.s0 - 1 ∨ seg.s0 + seg.kMid + 2 ≤ (ch.rows j).val) :
    ∀ c ∈ ch.E, c ∉ seg.cells q := by
  intro c hc hcel
  obtain ⟨j, hj_c, j', hj'⟩ := ch.hE_loc c hc
  have hcel_b := (Finset.mem_filter.mp hcel).2
  have := seg.hs2
  rcases hrow_out j' with h1 | h2
  · omega
  · rcases hrow_out j with h3 | h4
    · omega
    · omega

/-- Automatic `ch.E` disjointness from `topSliceOk nt` whenever all rows `ch.rows j ≥ nt + 2`! -/
theorem ValidChain.E_disj_top {q : Nat} (ch : ValidChain q) (nt : Nat)
    (htop : nt ≠ 0 → ∀ j : Fin ch.len, nt + 2 ≤ (ch.rows j).val) :
    nt ≠ 0 → ∀ c ∈ ch.E, nt + 1 ≤ c.1.val := by
  intro hnt0 c hc
  obtain ⟨j, hj_c, _, _⟩ := ch.hE_loc c hc
  have := htop hnt0 j
  omega

/-- Automatic `topSliceOk nt` from `bodyCoveredGT` when `ch.rows` are ALL closed rows of `pf` and `all ≥ nt + 2`! -/
theorem ValidChain.topSliceOk_of_all_closed {q : Nat} (pf : Fin q → HMsgBody) (tg : HMsgBody)
    (ch : ValidChain q) (hcov : bodyCoveredGT (List.ofFn pf) tg)
    (hall : ∀ r : Fin R_MID, (closedBlocksAt (List.ofFn pf) r).Nonempty → ∃ j : Fin ch.len, r = ch.rows j)
    (nt : Nat) (hnt : nt ≤ 15) (htop : nt ≠ 0 → ∀ j : Fin ch.len, nt + 2 ≤ (ch.rows j).val) :
    topSliceOk nt hnt (fun j => (pathToDigits tg.path53).1 ⟨j.val, by omega⟩)
      (fun j => tg.midRanks ⟨j.val, by unfold R_MID; omega⟩)
      (fun j i => (pathToDigits (pf i).path53).1 ⟨j.val, by omega⟩)
      (fun j i => (pf i).midRanks ⟨j.val, by unfold R_MID; omega⟩) := by
  by_cases h0 : nt = 0
  · subst h0; trivial
  · classical
    exact bodyCoveredGT_imp_topSliceOk pf tg nt hnt hcov fun r' blk _ hrle hcl => by
      obtain ⟨j, hj⟩ := hall r' ⟨blk, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcl⟩⟩
      have hv := congrArg Fin.val hj
      have := htop h0 j; omega

/-- Automatic `segSliceGridOk` from `bodyCoveredGT` when `ch.rows` are ALL closed rows of `pf` and avoid `[s0+1, s0+kMid]`! -/
theorem ValidChain.segSliceGridOk_of_all_closed {q : Nat} (pf : Fin q → HMsgBody) (tg : HMsgBody)
    (ch : ValidChain q) (hcov : bodyCoveredGT (List.ofFn pf) tg)
    (hall : ∀ r : Fin R_MID, (closedBlocksAt (List.ofFn pf) r).Nonempty → ∃ j : Fin ch.len, r = ch.rows j)
    (seg : GridSeg) (hleaf_eq : seg.hasLeaf = true → seg.s0 + seg.kMid = 16)
    (hrow_out : ∀ j : Fin ch.len, (ch.rows j).val ≤ seg.s0 - 1 ∨ seg.s0 + seg.kMid + 2 ≤ (ch.rows j).val) :
    segSliceGridOk seg.s0 seg.kMid seg.hasLeaf seg.hs2 seg.hsk
      (pathToDigits tg.path53).1 (fun _ => (pathToDigits tg.path53).2)
      (fun s => tg.midRanks s) (fun _ => tg.termRank)
      (fun ki => (pathToDigits (pf ki.2).path53).1 ki.1)
      (fun i => (pathToDigits (pf i).path53).2)
      (fun s i => (pf i).midRanks s) (fun i => (pf i).termRank) := by
  classical
  refine bodyCoveredGT_imp_segSliceGridOk pf tg seg hleaf_eq hcov fun s hs hs1 blk h1 h2 hcl => ?_
  obtain ⟨j, hj⟩ := hall ⟨s + 1, hs1⟩ ⟨blk, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcl⟩⟩
  have hv := congrArg Fin.val hj; dsimp at hv
  rcases hrow_out j with h | h <;> omega

private theorem fin2_cases {n : Nat} (hn : n = 2) (j : Fin n) :
    j = ⟨0, by omega⟩ ∨ j = ⟨1, by omega⟩ := by
  cases j with | mk v hv =>
    by_cases h0 : v = 0
    · left; exact Fin.ext h0
    · right; exact Fin.ext (by dsimp; omega)

private theorem fin3_cases {n : Nat} (hn : n = 3) (j : Fin n) :
    j = ⟨0, by omega⟩ ∨ j = ⟨1, by omega⟩ ∨ j = ⟨2, by omega⟩ := by
  cases j with | mk v hv =>
    by_cases h0 : v = 0
    · left; exact Fin.ext h0
    · by_cases h1 : v = 1
      · right; left; exact Fin.ext h1
      · right; right; exact Fin.ext (by dsimp; omega)

private theorem fin4_cases {n : Nat} (hn : n = 4) (j : Fin n) :
    j = ⟨0, by omega⟩ ∨ j = ⟨1, by omega⟩ ∨ j = ⟨2, by omega⟩ ∨ j = ⟨3, by omega⟩ := by
  cases j with | mk v hv =>
    by_cases h0 : v = 0
    · left; exact Fin.ext h0
    · by_cases h1 : v = 1
      · right; left; exact Fin.ext h1
      · by_cases h2 : v = 2
        · right; right; left; exact Fin.ext h2
        · right; right; right; exact Fin.ext (by dsimp; omega)

/-! ### 8. Subcases `k = 2, 3, 4` (`t2 = c2 * wc2`, `t3 = c3 * wc3`, `t4 = c4 * wc4`) -/

/-- Uniform wrapper for `k ∈ {2, 3, 4}`: given a segment assignment `(nt, segs)` for every `ch ∈ chainsOfLen q k`
    with bound `≤ W`, proves `E[ind (E_noSR2_k k) * cfun] ≤ cNoSR2 q k * W`! -/
theorem uc_noSR2_k_bound_of_segs {q k : Nat} (hq : q ≤ 84)
    (nt : ValidChain q → Nat) (hnt : ∀ ch ∈ chainsOfLen q k, nt ch ≤ 15)
    (htop_rows : ∀ ch ∈ chainsOfLen q k, nt ch ≠ 0 → ∀ j : Fin ch.len, nt ch + 2 ≤ (ch.rows j).val)
    (segs : ValidChain q → List GridSeg)
    (htop_segs : ∀ ch ∈ chainsOfLen q k, nt ch ≠ 0 → ∀ seg ∈ segs ch, nt ch + 3 ≤ seg.s0)
    (hseg_disj : ∀ ch ∈ chainsOfLen q k, (segs ch).Pairwise fun s1 s2 => s1.s0 + s1.kMid + 3 ≤ s2.s0)
    (hseg_leaf : ∀ ch ∈ chainsOfLen q k, ∀ seg ∈ segs ch, seg.hasLeaf = true → ∀ seg' ∈ segs ch, seg' ≠ seg → seg'.hasLeaf = false)
    (hseg_leaf_eq : ∀ ch ∈ chainsOfLen q k, ∀ seg ∈ segs ch, seg.hasLeaf = true → seg.s0 + seg.kMid = 16)
    (hseg_rows : ∀ ch ∈ chainsOfLen q k, ∀ seg ∈ segs ch, ∀ j : Fin ch.len, (ch.rows j).val ≤ seg.s0 - 1 ∨ seg.s0 + seg.kMid + 2 ≤ (ch.rows j).val)
    (hseg_ok : ∀ ch ∈ chainsOfLen q k, ∀ seg ∈ segs ch, seg.okForBars ch.bs.r ch.bs.blk)
    (W : ℚ) (hW_nn : 0 ≤ W)
    (hW : ∀ ch ∈ chainsOfLen q k, exactTop1D q (nt ch) * ((segs ch).map (GridSeg.bound q)).prod ≤ W) :
    expectedValue (sampleList bodyDist q) (fun P => ind (E_noSR2_k k P) * cfun bodyDist bodyCoveredGT P) ≤
      ENNReal.ofReal ((cNoSR2 q k * W : ℚ) : ℝ) := by
  classical
  refine ev_ind_cfun_le_avg_grid (E_noSR2_k k)
    (fun td tx tmr ttr g px pmr ptr =>
      ∃ ch, ∃ hch : ch ∈ chainsOfLen q k, ch.hit g ∧
        topSliceOk (nt ch) (hnt ch hch)
          (fun j => td ⟨j.val, by have := hnt ch hch; omega⟩)
          (fun j => tmr ⟨j.val, by have := hnt ch hch; omega⟩)
          (fun j i => g (⟨j.val, by have := hnt ch hch; omega⟩, i))
          (fun j => pmr ⟨j.val, by have := hnt ch hch; omega⟩) ∧
        (∀ seg ∈ segs ch, segSliceGridOk seg.s0 seg.kMid seg.hasLeaf seg.hs2 seg.hsk td tx tmr ttr g px pmr ptr))
    (cNoSR2 q k * W) ?_ ?_
  · rintro pf tg ⟨hno2, hk_eq⟩ hcov
    obtain ⟨ch, hch_mem, hch_hit, hch_cl, _⟩ := exists_mem_chainsOfLen_of_closedRows pf hno2 k (le_of_eq hk_eq.symm)
    -- Since `ch.rows` are `k` distinct elements of `R` (`|R| = k`), EVERY closed row of `pf` is in `ch.rows`!
    set R := Finset.univ.filter fun r : Fin R_MID => (closedBlocksAt (List.ofFn pf) r).Nonempty
    have hlen : ch.len = k := mem_chainsOfLen_len hch_mem
    have hinj : Function.Injective ch.rows := fun j1 j2 heq => by
      by_contra hne
      rcases Nat.lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with h | h
      · have := ch.hdec j1 j2 h; rw [heq] at this; omega
      · have := ch.hdec j2 j1 h; rw [heq] at this; omega
    have himg_eq : Finset.univ.image ch.rows = R := by
      refine Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr fun j _ => (hch_cl j).1) ?_
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin, hlen, hk_eq]
    have hall : ∀ r : Fin R_MID, (closedBlocksAt (List.ofFn pf) r).Nonempty → ∃ j : Fin ch.len, r = ch.rows j := fun r hr => by
      have hm : r ∈ Finset.univ.image ch.rows := by rw [himg_eq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hm; exact ⟨j, rfl⟩
    refine ⟨ch, hch_mem, hch_hit,
      ch.topSliceOk_of_all_closed pf tg hcov hall (nt ch) (hnt ch hch_mem) (htop_rows ch hch_mem),
      fun seg hsm => ch.segSliceGridOk_of_all_closed pf tg hcov hall seg (hseg_leaf_eq ch hch_mem seg hsm) (hseg_rows ch hch_mem seg hsm)⟩
  · have hbar_top : ∀ ch ∈ chainsOfLen q k, nt ch ≠ 0 → ∀ a : Fin ch.mTot, nt ch + 2 ≤ (ch.bs.r a).val :=
      fun ch hch hne a => by obtain ⟨j, hj, _⟩ := ch.hrow_mem a; rw [hj]; exact htop_rows ch hch hne j
    have h1 := avg_body_exists_chain_segs_le (chainsOfLen q k) nt hnt hbar_top
      (fun ch hch => ch.E_disj_top (nt ch) (htop_rows ch hch))
      segs htop_segs hseg_disj hseg_leaf hseg_ok
      (fun ch hch seg hsm => ch.E_disj_seg seg (hseg_rows ch hch seg hsm)) W hW
    exact h1.trans (mul_le_mul_of_nonneg_right (sum_chainsOfLen_wt_le hq k) hW_nn)

private theorem foldl_range_mono (n : Nat) (step : ℚ → Nat → ℚ)
    (hstep : ∀ acc x, acc ≤ step acc x) (init : ℚ) :
    init ≤ (List.range n).foldl step init := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]; exact ih.trans (hstep _ _)

private theorem foldl_range_elem (n : Nat) (step : ℚ → Nat → ℚ)
    (hstep : ∀ acc x, acc ≤ step acc x) {a : Nat} (ha : a < n) {v : ℚ}
    (hv : ∀ acc, v ≤ step acc a) (init : ℚ) :
    v ≤ (List.range n).foldl step init := by
  induction n with
  | zero => omega
  | succ n ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      by_cases h : a < n
      · exact (ih h).trans (hstep _ _)
      · have heq : a = n := by omega
        subst heq; exact hv _

private theorem le_foldl_max_q_init3 (n : Nat) (f : Nat → Nat → Nat → ℚ) (init : ℚ) :
    init ≤ (List.range n).foldl (fun acc a =>
      (List.range (n - a)).foldl (fun acc2 b =>
        (List.range (n - a - b)).foldl (fun acc3 c => max acc3 (f a b c)) acc2) acc) init :=
  foldl_range_mono n _ (fun acc a => le_foldl_max_q_init2 (n - a) (f a) acc) init

private theorem le_foldl_max_q_3 (n : Nat) (f : Nat → Nat → Nat → ℚ) (init : ℚ)
    {a b c : Nat} (ha : a < n) (hb : b < n - a) (hc : c < n - a - b) :
    f a b c ≤ (List.range n).foldl (fun acc a' =>
      (List.range (n - a')).foldl (fun acc2 b' =>
        (List.range (n - a' - b')).foldl (fun acc3 c' => max acc3 (f a' b' c')) acc2) acc) init :=
  foldl_range_elem n _ (fun acc a' => le_foldl_max_q_init2 (n - a') (f a') acc) ha
    (fun acc => le_foldl_max_q_2 (n - a) (f a) acc hb hc) init

private theorem le_foldl_max_q_4 (n : Nat) (f : Nat → Nat → Nat → Nat → ℚ) (init : ℚ)
    {a b c d : Nat} (ha : a < n) (hb : b < n - a) (hc : c < n - a - b) (hd : d < n - a - b - c) :
    f a b c d ≤ (List.range n).foldl (fun acc a' =>
      (List.range (n - a')).foldl (fun acc2 b' =>
        (List.range (n - a' - b')).foldl (fun acc3 c' =>
          (List.range (n - a' - b' - c')).foldl (fun acc4 d' => max acc4 (f a' b' c' d')) acc3) acc2) acc) init :=
  foldl_range_elem n _ (fun acc a' => le_foldl_max_q_init3 (n - a') (f a') acc) ha
    (fun acc => le_foldl_max_q_3 (n - a) (f a) acc hb hc hd) init

/-- Per-chain existential wrapper around `uc_noSR2_k_bound_of_segs`: lets `k = 3, 4` do a SINGLE case split
    per chain `ch` (avoiding exponential `split_ifs` across 8 separate obligations!). -/
private theorem uc_noSR2_k_bound_of_pack {q k : Nat} (hq : q ≤ 84) (W : ℚ) (hW_nn : 0 ≤ W)
    (hpack : ∀ ch ∈ chainsOfLen q k,
      ∃ (nt : Nat) (segs : List GridSeg),
        nt ≤ 15 ∧
        (nt ≠ 0 → ∀ j : Fin ch.len, nt + 2 ≤ (ch.rows j).val) ∧
        (nt ≠ 0 → ∀ seg ∈ segs, nt + 3 ≤ seg.s0) ∧
        segs.Pairwise (fun s1 s2 => s1.s0 + s1.kMid + 3 ≤ s2.s0) ∧
        (∀ seg ∈ segs, seg.hasLeaf = true → ∀ seg' ∈ segs, seg' ≠ seg → seg'.hasLeaf = false) ∧
        (∀ seg ∈ segs, seg.hasLeaf = true → seg.s0 + seg.kMid = 16) ∧
        (∀ seg ∈ segs, ∀ j : Fin ch.len, (ch.rows j).val ≤ seg.s0 - 1 ∨ seg.s0 + seg.kMid + 2 ≤ (ch.rows j).val) ∧
        (∀ seg ∈ segs, seg.okForBars ch.bs.r ch.bs.blk) ∧
        exactTop1D q nt * (segs.map (GridSeg.bound q)).prod ≤ W) :
    expectedValue (sampleList bodyDist q) (fun P => ind (E_noSR2_k k P) * cfun bodyDist bodyCoveredGT P) ≤
      ENNReal.ofReal ((cNoSR2 q k * W : ℚ) : ℝ) := by
  classical
  let nt : ValidChain q → Nat := fun ch => if h : ch ∈ chainsOfLen q k then (hpack ch h).choose else 0
  let segs : ValidChain q → List GridSeg := fun ch => if h : ch ∈ chainsOfLen q k then (hpack ch h).choose_spec.choose else []
  have hspec : ∀ ch (h : ch ∈ chainsOfLen q k),
      nt ch ≤ 15 ∧
      (nt ch ≠ 0 → ∀ j : Fin ch.len, nt ch + 2 ≤ (ch.rows j).val) ∧
      (nt ch ≠ 0 → ∀ seg ∈ segs ch, nt ch + 3 ≤ seg.s0) ∧
      (segs ch).Pairwise (fun s1 s2 => s1.s0 + s1.kMid + 3 ≤ s2.s0) ∧
      (∀ seg ∈ segs ch, seg.hasLeaf = true → ∀ seg' ∈ segs ch, seg' ≠ seg → seg'.hasLeaf = false) ∧
      (∀ seg ∈ segs ch, seg.hasLeaf = true → seg.s0 + seg.kMid = 16) ∧
      (∀ seg ∈ segs ch, ∀ j : Fin ch.len, (ch.rows j).val ≤ seg.s0 - 1 ∨ seg.s0 + seg.kMid + 2 ≤ (ch.rows j).val) ∧
      (∀ seg ∈ segs ch, seg.okForBars ch.bs.r ch.bs.blk) ∧
      exactTop1D q (nt ch) * ((segs ch).map (GridSeg.bound q)).prod ≤ W := fun ch h => by
    have hs := (hpack ch h).choose_spec.choose_spec
    simpa only [nt, segs, dif_pos h] using hs
  exact uc_noSR2_k_bound_of_segs hq nt (fun ch h => (hspec ch h).1) (fun ch h => (hspec ch h).2.1)
    segs (fun ch h => (hspec ch h).2.2.1) (fun ch h => (hspec ch h).2.2.2.1)
    (fun ch h => (hspec ch h).2.2.2.2.1) (fun ch h => (hspec ch h).2.2.2.2.2.1)
    (fun ch h => (hspec ch h).2.2.2.2.2.2.1) (fun ch h => (hspec ch h).2.2.2.2.2.2.2.1)
    W hW_nn (fun ch h => (hspec ch h).2.2.2.2.2.2.2.2)

/-- **`k = 2` (`t2 = c2 * wc2`)**! -/
theorem uc_noSR2_2_bound (q : Nat) (hq : q ≤ 84) :
    let topS := fun l => exactTop1D q l
    let midIso := fun l => exactSegIso q l false
    let botIso := fun l => exactSegIso q l true
    let botB2 := fun l => exactSeg1D q l true 2 2 2
    let wc2a := (List.range 11).foldl (fun acc a =>
      (List.range (11 - a)).foldl (fun acc2 b => max acc2 ((topS a * midIso b) * botIso (10 - a - b))) acc) 0
    let wc2 := (List.range 12).foldl (fun acc a => max acc (topS a * botB2 (11 - a))) wc2a
    expectedValue (sampleList bodyDist q) (fun P => ind (E_noSR2_k 2 P) * cfun bodyDist bodyCoveredGT P) ≤
      ENNReal.ofReal ((cNoSR2 q 2 * wc2 : ℚ) : ℝ) := by
  classical
  intro topS midIso botIso botB2 wc2a wc2
  let nt2 : ValidChain q → Nat := fun ch =>
    if h : ch.len = 2 then
      let a0 := (ch.rows ⟨1, by omega⟩).val
      min 11 (if a0 ≥ 3 then a0 - 2 else 0)
    else 0
  let segs2 : ValidChain q → List GridSeg := fun ch =>
    if h : ch.len = 2 then
      let a0 := (ch.rows ⟨1, by omega⟩).val
      let a1 := (ch.rows ⟨0, by omega⟩).val
      let b0 := ch.blks ⟨1, by omega⟩
      let b1 := ch.blks ⟨0, by omega⟩
      let nt := min 11 (if a0 ≥ 3 then a0 - 2 else 0)
      if hcl : a1 ≤ a0 + 2 then
        [{ s0 := nt + 5, kMid := 11 - nt, hasLeaf := true, mB := 2, n1B := 2, n2B := 2, isoBlk := none,
           hs2 := by omega, hsk := by have := (ch.rows ⟨0, by omega⟩).isLt; have := (ch.rows ⟨1, by omega⟩).isLt; unfold R_MID at *; dsimp [nt, a0]; split_ifs <;> omega }]
      else if h14 : a0 = 1 ∧ a1 = 4 then
        [{ s0 := 5, kMid := 11, hasLeaf := true, mB := 0, n1B := 0, n2B := 0, isoBlk := some b1, hs2 := by omega, hsk := by omega }]
      else
        let kMid1 := if a0 = 1 then a1 - 5 else a1 - a0 - 3
        [{ s0 := a0 + 1, kMid := kMid1, hasLeaf := false, mB := 0, n1B := 0, n2B := 0, isoBlk := some b0,
           hs2 := by have := ch.hpos ⟨1, by omega⟩; omega,
           hsk := by have := (ch.rows ⟨0, by omega⟩).isLt; have := ch.hdec ⟨0, by omega⟩ ⟨1, by omega⟩ (by dsimp; omega); unfold R_MID at *; dsimp [kMid1, a0, a1]; split_ifs <;> omega },
         { s0 := a1 + 1, kMid := 15 - a1, hasLeaf := true, mB := 0, n1B := 0, n2B := 0, isoBlk := some b1,
           hs2 := by have := ch.hpos ⟨0, by omega⟩; have := ch.hpos ⟨1, by omega⟩; omega,
           hsk := by have := (ch.rows ⟨0, by omega⟩).isLt; unfold R_MID at *; omega }]
    else []
  have hwc_nn : 0 ≤ wc2 :=
    (mul_nonneg (exactTop1D_nonneg q 0) (exactSeg1D_nonneg q 11 true 2 2 2)).trans
      (le_foldl_max_q_elem 12 (fun a => topS a * botB2 (11 - a)) wc2a (k := 0) (by omega))
  refine uc_noSR2_k_bound_of_segs hq nt2 ?_ ?_ segs2 ?_ ?_ ?_ ?_ ?_ ?_ wc2 hwc_nn ?_
  · intro ch hch; have h2 := mem_chainsOfLen_len hch; dsimp [nt2]; rw [dif_pos h2]
    have := (ch.rows ⟨1, by omega⟩).isLt; unfold R_MID at *; split_ifs <;> omega
  · intro ch hch hne j; have h2 := mem_chainsOfLen_len hch; dsimp [nt2] at hne ⊢; rw [dif_pos h2] at hne ⊢
    have hlt := ch.hdec ⟨0, by omega⟩ ⟨1, by omega⟩ (by dsimp; omega)
    have hj : j = ⟨0, by omega⟩ ∨ j = ⟨1, by omega⟩ := fin2_cases h2 j
    rcases hj with rfl | rfl <;> (split_ifs at hne ⊢ <;> omega)
  · intro ch hch hne seg hsm; have h2 := mem_chainsOfLen_len hch
    dsimp [nt2, segs2] at hne hsm ⊢; rw [dif_pos h2] at hne hsm ⊢
    have hlt := ch.hdec ⟨0, by omega⟩ ⟨1, by omega⟩ (by dsimp; omega)
    split_ifs at hne hsm ⊢ <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hsm <;>
      rcases hsm with rfl | rfl <;> dsimp <;> omega
  · intro ch hch; have h2 := mem_chainsOfLen_len hch; dsimp [segs2]; rw [dif_pos h2]
    have hlt := ch.hdec ⟨0, by omega⟩ ⟨1, by omega⟩ (by dsimp; omega)
    split_ifs <;> simp only [List.pairwise_cons, List.mem_singleton, forall_eq, List.not_mem_nil, false_implies, implies_true, List.Pairwise.nil, and_true] <;>
      omega
  · intro ch hch seg hsm hl seg' hsm' hne; have h2 := mem_chainsOfLen_len hch; dsimp [segs2] at hsm hsm'
    rw [dif_pos h2] at hsm hsm'
    split_ifs at hsm hsm' <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hsm hsm' <;>
      (rcases hsm with rfl | rfl <;> rcases hsm' with rfl | rfl <;> (first | exact absurd rfl hne | (dsimp at hl ⊢; exact absurd hl (by decide)) | rfl))
  · intro ch hch seg hsm hl; have h2 := mem_chainsOfLen_len hch; dsimp [segs2] at hsm; rw [dif_pos h2] at hsm
    have := (ch.rows ⟨0, by omega⟩).isLt; have := (ch.rows ⟨1, by omega⟩).isLt; unfold R_MID at *
    have hlt := ch.hdec ⟨0, by omega⟩ ⟨1, by omega⟩ (by dsimp; omega)
    split_ifs at hsm <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hsm <;>
      (rcases hsm with rfl | rfl <;> simp at hl ⊢ <;> omega)
  · intro ch hch seg hsm j; have h2 := mem_chainsOfLen_len hch; dsimp [segs2] at hsm; rw [dif_pos h2] at hsm
    have hlt := ch.hdec ⟨0, by omega⟩ ⟨1, by omega⟩ (by dsimp; omega)
    have hpos1 := ch.hpos ⟨1, by omega⟩; have hlt0 := (ch.rows ⟨0, by omega⟩).isLt; unfold R_MID at hlt0
    have hj : j = ⟨0, by omega⟩ ∨ j = ⟨1, by omega⟩ := fin2_cases h2 j
    split_ifs at hsm <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hsm <;>
      (rcases hsm with rfl | rfl <;> rcases hj with rfl | rfl <;> dsimp <;> omega)
  · intro ch hch seg hsm; have h2 := mem_chainsOfLen_len hch; dsimp [segs2] at hsm; rw [dif_pos h2] at hsm
    have hlt := ch.hdec ⟨0, by omega⟩ ⟨1, by omega⟩ (by dsimp; omega)
    have hpos1 := ch.hpos ⟨1, by omega⟩; have hlt0 := (ch.rows ⟨0, by omega⟩).isLt; unfold R_MID at hlt0
    by_cases hcl : (ch.rows ⟨0, by omega⟩).val ≤ (ch.rows ⟨1, by omega⟩).val + 2
    · rw [dif_pos hcl] at hsm; simp only [List.mem_singleton] at hsm; subst hsm
      refine ch.okForBars_boost _ _ true 2 2 2 _ _ (fun j => ?_)
        ((Finset.card_filter_le _ _).trans (by rw [Finset.card_univ, Fintype.card_fin, h2]))
        ((Finset.card_filter_le _ _).trans (by rw [Finset.card_univ, Fintype.card_fin, h2])) (by omega)
      have hj : j = ⟨0, by omega⟩ ∨ j = ⟨1, by omega⟩ := fin2_cases h2 j
      rcases hj with rfl | rfl <;> (left; split_ifs <;> omega)
    · rw [dif_neg hcl] at hsm
      by_cases h14 : (ch.rows ⟨1, by omega⟩).val = 1 ∧ (ch.rows ⟨0, by omega⟩).val = 4
      · rw [dif_pos h14] at hsm; simp only [List.mem_singleton] at hsm; subst hsm
        refine ch.okForBars_iso ⟨0, by omega⟩ 5 11 true _ _ (by omega) fun j' hj' => ?_
        have hj'1 : j' = ⟨1, by omega⟩ := by cases j' with | mk v hv => have : v ≠ 0 := fun h => hj' (Fin.ext h); exact Fin.ext (by dsimp; omega)
        subst hj'1; left; omega
      · rw [dif_neg h14] at hsm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hsm
        rcases hsm with rfl | rfl
        · refine ch.okForBars_iso ⟨1, by omega⟩ _ _ false _ _ rfl fun j' hj' => ?_
          have hj'0 : j' = ⟨0, by omega⟩ := by cases j' with | mk v hv => have : v ≠ 1 := fun h => hj' (Fin.ext h); exact Fin.ext (by dsimp; omega)
          subst hj'0; right; split_ifs <;> omega
        · refine ch.okForBars_iso ⟨0, by omega⟩ _ _ true _ _ rfl fun j' hj' => ?_
          have hj'1 : j' = ⟨1, by omega⟩ := by cases j' with | mk v hv => have : v ≠ 0 := fun h => hj' (Fin.ext h); exact Fin.ext (by dsimp; omega)
          subst hj'1; left; omega
  · intro ch hch; have h2 := mem_chainsOfLen_len hch
    dsimp only [nt2, segs2]; rw [dif_pos h2, dif_pos h2]
    set a0 := (ch.rows ⟨1, by omega⟩).val
    set a1 := (ch.rows ⟨0, by omega⟩).val
    have hlt : a0 < a1 := ch.hdec ⟨0, by omega⟩ ⟨1, by omega⟩ (by dsimp; omega)
    have hpos0 : 1 ≤ a0 := ch.hpos ⟨1, by omega⟩
    have hlt1 : a1 < 16 := (ch.rows ⟨0, by omega⟩).isLt
    by_cases hcl : a1 ≤ a0 + 2
    · rw [dif_pos hcl]; simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, GridSeg.bound]
      have hnt_lt : min 11 (if a0 ≥ 3 then a0 - 2 else 0) < 12 := by omega
      exact le_foldl_max_q_elem 12 (fun a => topS a * botB2 (11 - a)) wc2a hnt_lt
    · rw [dif_neg hcl]
      by_cases h14 : a0 = 1 ∧ a1 = 4
      · rw [dif_pos h14]; simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, GridSeg.bound]
        have hnt0 : min 11 (if a0 ≥ 3 then a0 - 2 else 0) = 0 := by
          have : a0 = 1 := h14.1; split_ifs <;> omega
        rw [hnt0]
        have h1 : exactSegIso q 11 true ≤ exactSeg1D q 11 true 2 2 2 := exactSegIso_le_exactSeg1D_b2 q 11 true
        calc topS 0 * botIso 11 ≤ topS 0 * botB2 (11 - 0) := mul_le_mul_of_nonneg_left h1 (exactTop1D_nonneg q 0)
          _ ≤ wc2 := le_foldl_max_q_elem 12 (fun a => topS a * botB2 (11 - a)) wc2a (k := 0) (by omega)
      · rw [dif_neg h14]; simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, GridSeg.bound]
        set nt := min 11 (if a0 ≥ 3 then a0 - 2 else 0)
        set kMid1 := if a0 = 1 then a1 - 5 else a1 - a0 - 3
        have hnt_lt : nt < 11 := by dsimp [nt]; split_ifs <;> omega
        have hkm_lt : kMid1 < 11 - nt := by dsimp [nt, kMid1]; split_ifs <;> omega
        have hnb_eq : 15 - a1 = 10 - nt - kMid1 := by dsimp [nt, kMid1]; split_ifs <;> omega
        rw [← mul_assoc, hnb_eq]
        have h_in_a : (topS nt * midIso kMid1) * botIso (10 - nt - kMid1) ≤ wc2a :=
          le_foldl_max_q_2 11 (fun a b => (topS a * midIso b) * botIso (10 - a - b)) 0 hnt_lt hkm_lt
        exact h_in_a.trans (le_foldl_max_q_init _ _ _)

/-- **`k = 3` (`t3 = c3 * wc3`)**! -/
theorem uc_noSR2_3_bound (q : Nat) (hq : q ≤ 84) :
    let topS := fun l => exactTop1D q l
    let midIso := fun l => exactSegIso q l false
    let botIso := fun l => exactSegIso q l true
    let midB2 := fun l => exactSeg1D q l false 2 2 2
    let botB2 := fun l => exactSeg1D q l true 2 2 2
    let botB3 := fun l => exactSeg1D q l true 3 3 3
    let wc3a := (List.range 8).foldl (fun acc a =>
      (List.range (8 - a)).foldl (fun acc2 b =>
        (List.range (8 - a - b)).foldl (fun acc3 c =>
          max acc3 (((topS a * midIso b) * midIso c) * botIso (7 - a - b - c))) acc2) acc) 0
    let wc3b := (List.range 9).foldl (fun acc a =>
      (List.range (9 - a)).foldl (fun acc2 b =>
        max acc2 (max ((topS a * midB2 b) * botIso (8 - a - b))
                      ((topS a * midIso b) * botB2 (8 - a - b)))) acc) wc3a
    let wc3 := (List.range 10).foldl (fun acc a => max acc (topS a * botB3 (9 - a))) wc3b
    expectedValue (sampleList bodyDist q) (fun P => ind (E_noSR2_k 3 P) * cfun bodyDist bodyCoveredGT P) ≤
      ENNReal.ofReal ((cNoSR2 q 3 * wc3 : ℚ) : ℝ) := by
  classical
  intro topS midIso botIso midB2 botB2 botB3 wc3a wc3b wc3
  have hwc_nn : 0 ≤ wc3 :=
    (mul_nonneg (exactTop1D_nonneg q 0) (exactSeg1D_nonneg q 9 true 3 3 3)).trans
      (le_foldl_max_q_elem 10 (fun a => topS a * botB3 (9 - a)) wc3b (k := 0) (by omega))
  have hwc3b_le : wc3b ≤ wc3 := le_foldl_max_q_init 10 (fun a => topS a * botB3 (9 - a)) wc3b
  have hwc3a_le : wc3a ≤ wc3 :=
    (le_foldl_max_q_init2 9 (fun a b => max ((topS a * midB2 b) * botIso (8 - a - b)) ((topS a * midIso b) * botB2 (8 - a - b))) wc3a).trans hwc3b_le
  have hle_wc3b : ∀ a b : Nat, a < 9 → b < 9 - a →
      max ((topS a * midB2 b) * botIso (8 - a - b)) ((topS a * midIso b) * botB2 (8 - a - b)) ≤ wc3 := fun a b ha hb =>
    (le_foldl_max_q_2 9 (fun a b => max ((topS a * midB2 b) * botIso (8 - a - b)) ((topS a * midIso b) * botB2 (8 - a - b))) wc3a ha hb).trans hwc3b_le
  have hle_wc3a : ∀ a b c : Nat, a < 8 → b < 8 - a → c < 8 - a - b →
      (((topS a * midIso b) * midIso c) * botIso (7 - a - b - c)) ≤ wc3 := fun a b c ha hb hc =>
    (le_foldl_max_q_3 8 (fun a b c => ((topS a * midIso b) * midIso c) * botIso (7 - a - b - c)) 0 ha hb hc).trans hwc3a_le
  refine uc_noSR2_k_bound_of_pack hq wc3 hwc_nn fun ch hch => ?_
  have h3 : ch.len = 3 := mem_chainsOfLen_len hch
  have hall3 : ∀ j : Fin ch.len, j = ⟨0, by omega⟩ ∨ j = ⟨1, by omega⟩ ∨ j = ⟨2, by omega⟩ := fun j => fin3_cases h3 j
  set a0 := (ch.rows ⟨2, by omega⟩).val
  set a1 := (ch.rows ⟨1, by omega⟩).val
  set a2 := (ch.rows ⟨0, by omega⟩).val
  set b0 := ch.blks ⟨2, by omega⟩
  set b1 := ch.blks ⟨1, by omega⟩
  set b2 := ch.blks ⟨0, by omega⟩
  have hlt01 : a1 < a2 := ch.hdec ⟨0, by omega⟩ ⟨1, by omega⟩ (by dsimp; omega)
  have hlt12 : a0 < a1 := ch.hdec ⟨1, by omega⟩ ⟨2, by omega⟩ (by dsimp; omega)
  have hpos0 : 1 ≤ a0 := ch.hpos ⟨2, by omega⟩
  have hlt2 : a2 < 16 := (ch.rows ⟨0, by omega⟩).isLt
  set nt := min 9 (if a0 ≥ 3 then a0 - 2 else 0)
  have hnt_le9 : nt ≤ 9 := Nat.min_le_left _ _
  have hnt_top : nt ≠ 0 → ∀ j : Fin ch.len, nt + 2 ≤ (ch.rows j).val := fun hne j => by
    rcases hall3 j with rfl | rfl | rfl <;> (dsimp [nt] at hne ⊢; split_ifs at hne ⊢ <;> omega)
  by_cases h_all : a2 ≤ nt + 6
  · -- Case 1: single `botB3(nt + 7, 9 - nt)` → `wc3`!
    let s1 : GridSeg :=
      { s0 := nt + 7, kMid := 9 - nt, hasLeaf := true, mB := 3, n1B := 3, n2B := 3, isoBlk := none,
        hs2 := by omega, hsk := by omega }
    refine ⟨nt, [s1], by omega, hnt_top, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro _ seg hsm; simp only [List.mem_singleton] at hsm; subst hsm; dsimp [s1]; omega
    · simp
    · intro seg hsm _ seg' hsm' hne; simp only [List.mem_singleton] at hsm hsm'; exact absurd (hsm'.trans hsm.symm) hne
    · intro seg hsm _; simp only [List.mem_singleton] at hsm; subst hsm; dsimp [s1]; omega
    · intro seg hsm j; simp only [List.mem_singleton] at hsm; subst hsm; dsimp [s1]
      rcases hall3 j with rfl | rfl | rfl <;> (left; omega)
    · intro seg hsm; simp only [List.mem_singleton] at hsm; subst hsm
      refine ch.okForBars_boost _ _ true 3 3 3 _ _ (fun j => by rcases hall3 j with rfl | rfl | rfl <;> (left; omega))
        ((Finset.card_filter_le _ _).trans (by rw [Finset.card_univ, Fintype.card_fin, h3]))
        ((Finset.card_filter_le _ _).trans (by rw [Finset.card_univ, Fintype.card_fin, h3])) (by omega)
    · simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, GridSeg.bound, s1]
      exact le_foldl_max_q_elem 10 (fun a => topS a * botB3 (9 - a)) wc3b (by omega)
  · have hnt_le8 : nt ≤ 8 := by omega
    have hnt_eq : nt = if a0 ≥ 3 then a0 - 2 else 0 := by dsimp [nt] at hnt_le8 ⊢; split_ifs at hnt_le8 ⊢ <;> omega
    by_cases h21 : a1 ≤ a0 + 2
    · -- Case 2: `(2, 1)` → `midB2(a1 + 1, a2 - nt - 7)` + `botIso(a2 + 1, 15 - a2)` → `wc3b v1`!
      let s1 : GridSeg :=
        { s0 := a1 + 1, kMid := a2 - nt - 7, hasLeaf := false, mB := 2, n1B := 2, n2B := 2, isoBlk := none,
          hs2 := by omega, hsk := by split_ifs at hnt_eq <;> omega }
      let s2 : GridSeg :=
        { s0 := a2 + 1, kMid := 15 - a2, hasLeaf := true, mB := 0, n1B := 0, n2B := 0, isoBlk := some b2,
          hs2 := by omega, hsk := by omega }
      refine ⟨nt, [s1, s2], by omega, hnt_top, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro hne seg hsm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hsm
        rcases hsm with rfl | rfl <;> (dsimp [s1, s2]; split_ifs at hnt_eq <;> omega)
      · simp only [List.pairwise_cons, List.mem_singleton, forall_eq, List.not_mem_nil, false_implies, implies_true, List.Pairwise.nil, and_true]
        dsimp [s1, s2]; split_ifs at hnt_eq <;> omega
      · intro seg hsm hl seg' hsm' hne; simp only [List.mem_cons, List.not_mem_nil, or_false] at hsm hsm'
        rcases hsm with rfl | rfl <;> rcases hsm' with rfl | rfl <;> (first | exact absurd rfl hne | (dsimp [s1, s2] at hl ⊢; exact absurd hl (by decide)) | rfl)
      · intro seg hsm hl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hsm
        rcases hsm with rfl | rfl <;> (dsimp [s1, s2] at hl ⊢; first | exact absurd hl (by decide) | omega)
      · intro seg hsm j; simp only [List.mem_cons, List.not_mem_nil, or_false] at hsm
        rcases hsm with rfl | rfl <;> rcases hall3 j with rfl | rfl | rfl <;> (dsimp [s1, s2]; split_ifs at hnt_eq <;> omega)
      · intro seg hsm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hsm
        rcases hsm with rfl | rfl
        · have hsub2 : (Finset.univ.filter fun j : Fin ch.len => a1 + 1 - 3 ≤ (ch.rows j).val ∧ (ch.rows j).val ≤ a1 + 1 - 1) ⊆
              Finset.univ.erase ⟨0, by omega⟩ := fun j hj => Finset.mem_erase.mpr ⟨fun heq => by
            have hf := (Finset.mem_filter.mp hj).2; subst heq; omega, Finset.mem_univ _⟩
          have hc2 : (Finset.univ.filter fun j : Fin ch.len => a1 + 1 - 3 ≤ (ch.rows j).val ∧ (ch.rows j).val ≤ a1 + 1 - 1).card ≤ 2 :=
            (Finset.card_le_card hsub2).trans (by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin, h3])
          have hc2' : (Finset.univ.filter fun j : Fin ch.len => a1 + 1 - 2 ≤ (ch.rows j).val ∧ (ch.rows j).val ≤ a1 + 1 - 1).card ≤ 2 :=
            (Finset.card_le_card (fun _ hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := (Finset.mem_filter.mp hj).2; omega⟩)).trans hc2
          refine ch.okForBars_boost _ _ false 2 2 2 _ _ (fun j => by rcases hall3 j with rfl | rfl | rfl <;> (split_ifs at hnt_eq <;> omega)) hc2 hc2' (by omega)
        · refine ch.okForBars_iso ⟨0, by omega⟩ _ _ true _ _ rfl fun j' hj' => by
            rcases hall3 j' with rfl | rfl | rfl
            · exact absurd rfl hj'
            · left; split_ifs at hnt_eq <;> omega
            · left; split_ifs at hnt_eq <;> omega
      · simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, GridSeg.bound, s1, s2]
        rw [← mul_assoc, show 15 - a2 = 8 - nt - (a2 - nt - 7) by omega]
        exact (le_max_left _ _).trans (hle_wc3b nt (a2 - nt - 7) (by omega) (by omega))
    · by_cases h12 : a2 ≤ a1 + 2
      · -- Case 3: `(1, 2)` → `midIso(a0+1, kMid1)` + `botB2(nt + kMid1 + 8, 8 - nt - kMid1)` → `wc3b v2`!
        -- Cap `kMid1` at `8 - nt` so `s0_bot = nt + kMid1 + 8 ≤ 16` even when `a1 = 14, a2 = 15`!
        set kMid1 := min (8 - nt) (if a0 = 1 then a1 - 5 else a1 - a0 - 3)
        let s1 : GridSeg :=
          { s0 := a0 + 1, kMid := kMid1, hasLeaf := false, mB := 0, n1B := 0, n2B := 0, isoBlk := some b0,
            hs2 := by omega, hsk := by dsimp [kMid1]; split_ifs at hnt_eq ⊢ <;> omega }
        let s2 : GridSeg :=
          { s0 := nt + kMid1 + 8, kMid := 8 - nt - kMid1, hasLeaf := true, mB := 2, n1B := 2, n2B := 2, isoBlk := none,
            hs2 := by omega, hsk := by dsimp [kMid1]; omega }
        refine ⟨nt, [s1, s2], by omega, hnt_top, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro hne seg hsm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hsm
          rcases hsm with rfl | rfl <;> (dsimp [s1, s2]; split_ifs at hnt_eq <;> omega)
        · simp only [List.pairwise_cons, List.mem_singleton, forall_eq, List.not_mem_nil, false_implies, implies_true, List.Pairwise.nil, and_true]
          dsimp [s1, s2, kMid1]; split_ifs at hnt_eq ⊢ <;> omega
        · intro seg hsm hl seg' hsm' hne; simp only [List.mem_cons, List.not_mem_nil, or_false] at hsm hsm'
          rcases hsm with rfl | rfl <;> rcases hsm' with rfl | rfl <;> (first | exact absurd rfl hne | (dsimp [s1, s2] at hl ⊢; exact absurd hl (by decide)) | rfl)
        · intro seg hsm hl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hsm
          rcases hsm with rfl | rfl <;> (dsimp [s1, s2, kMid1] at hl ⊢; first | exact absurd hl (by decide) | omega)
        · intro seg hsm j; simp only [List.mem_cons, List.not_mem_nil, or_false] at hsm
          rcases hsm with rfl | rfl <;> rcases hall3 j with rfl | rfl | rfl <;> (dsimp [s1, s2, kMid1]; (try split_ifs at hnt_eq ⊢) <;> omega)
        · intro seg hsm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hsm
          rcases hsm with rfl | rfl
          · refine ch.okForBars_iso ⟨2, by omega⟩ _ _ false _ _ rfl fun j' hj' => by
              rcases hall3 j' with rfl | rfl | rfl
              · right; dsimp [kMid1]; split_ifs at hnt_eq ⊢ <;> omega
              · right; dsimp [kMid1]; split_ifs at hnt_eq ⊢ <;> omega
              · exact absurd rfl hj'
          · have hsub2 : (Finset.univ.filter fun j : Fin ch.len => nt + kMid1 + 8 - 3 ≤ (ch.rows j).val ∧ (ch.rows j).val ≤ nt + kMid1 + 8 - 1) ⊆
                Finset.univ.erase ⟨2, by omega⟩ := fun j hj => Finset.mem_erase.mpr ⟨fun heq => by
              have hf := (Finset.mem_filter.mp hj).2; subst heq; dsimp [kMid1] at hf; split_ifs at hnt_eq hf <;> omega, Finset.mem_univ _⟩
            have hc2 : (Finset.univ.filter fun j : Fin ch.len => nt + kMid1 + 8 - 3 ≤ (ch.rows j).val ∧ (ch.rows j).val ≤ nt + kMid1 + 8 - 1).card ≤ 2 :=
              (Finset.card_le_card hsub2).trans (by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin, h3])
            have hc2' : (Finset.univ.filter fun j : Fin ch.len => nt + kMid1 + 8 - 2 ≤ (ch.rows j).val ∧ (ch.rows j).val ≤ nt + kMid1 + 8 - 1).card ≤ 2 :=
              (Finset.card_le_card (fun _ hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := (Finset.mem_filter.mp hj).2; omega⟩)).trans hc2
            refine ch.okForBars_boost _ _ true 2 2 2 _ _ (fun j => by rcases hall3 j with rfl | rfl | rfl <;> (left; dsimp [kMid1]; split_ifs at hnt_eq ⊢ <;> omega)) hc2 hc2' (by omega)
        · simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, GridSeg.bound, s1, s2]
          rw [← mul_assoc]
          exact (le_max_right _ _).trans (hle_wc3b nt kMid1 (by omega) (by dsimp [kMid1]; omega))
      · by_cases h147 : a0 = 1 ∧ a1 = 4 ∧ a2 = 7
        · -- Case 4: tight `(1, 4, 7)` → single `botIso(8, 8) ≤ botB2 8` → `wc3b v2 (0, 0)`!
          let s1 : GridSeg := { s0 := 8, kMid := 8, hasLeaf := true, mB := 0, n1B := 0, n2B := 0, isoBlk := some b2, hs2 := by omega, hsk := by omega }
          have hnt0 : nt = 0 := by split_ifs at hnt_eq <;> omega
          refine ⟨0, [s1], by omega, fun h => absurd rfl h, fun h => absurd rfl h, by simp, ?_, ?_, ?_, ?_, ?_⟩
          · intro seg hsm _ seg' hsm' hne; simp only [List.mem_singleton] at hsm hsm'; exact absurd (hsm'.trans hsm.symm) hne
          · intro seg hsm _; simp only [List.mem_singleton] at hsm; subst hsm; rfl
          · intro seg hsm j; simp only [List.mem_singleton] at hsm; subst hsm; dsimp [s1]
            rcases hall3 j with rfl | rfl | rfl <;> (left; omega)
          · intro seg hsm; simp only [List.mem_singleton] at hsm; subst hsm
            refine ch.okForBars_iso ⟨0, by omega⟩ 8 8 true _ _ (by omega) fun j' hj' => by
              rcases hall3 j' with rfl | rfl | rfl
              · exact absurd rfl hj'
              · left; omega
              · left; omega
          · simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, GridSeg.bound, s1]
            have hm0 : midIso 0 = 1 := by simp [midIso, exactSegIso]
            have hb : botIso 8 ≤ botB2 8 := exactSegIso_le_exactSeg1D_b2 q 8 true
            calc topS 0 * botIso 8 = (topS 0 * midIso 0) * botIso 8 := by rw [hm0, mul_one]
              _ ≤ (topS 0 * midIso 0) * botB2 (8 - 0 - 0) := mul_le_mul_of_nonneg_left hb (mul_nonneg (exactTop1D_nonneg q 0) (exactSegIso_nonneg q 0 false))
              _ ≤ wc3 := (le_max_right _ _).trans (hle_wc3b 0 0 (by omega) (by omega))
        · -- Case 5: general `(1, 1, 1)` → `midIso` + `midIso` + `botIso` → `wc3a`!
          set k1 := if a0 = 1 ∧ a1 ≥ 5 then a1 - 5 else a1 - a0 - 3
          set k2 := if a0 = 1 ∧ a1 = 4 then a2 - 8 else a2 - a1 - 3
          let s1 : GridSeg :=
            { s0 := a0 + 1, kMid := k1, hasLeaf := false, mB := 0, n1B := 0, n2B := 0, isoBlk := some b0,
              hs2 := by omega, hsk := by dsimp [k1]; split_ifs <;> omega }
          let s2 : GridSeg :=
            { s0 := a1 + 1, kMid := k2, hasLeaf := false, mB := 0, n1B := 0, n2B := 0, isoBlk := some b1,
              hs2 := by omega, hsk := by dsimp [k2]; split_ifs <;> omega }
          let s3 : GridSeg :=
            { s0 := a2 + 1, kMid := 15 - a2, hasLeaf := true, mB := 0, n1B := 0, n2B := 0, isoBlk := some b2,
              hs2 := by omega, hsk := by omega }
          refine ⟨nt, [s1, s2, s3], by omega, hnt_top, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro hne seg hsm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hsm
            rcases hsm with rfl | rfl | rfl <;> (dsimp [s1, s2, s3]; split_ifs at hnt_eq <;> omega)
          · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, false_implies, implies_true, List.Pairwise.nil, and_true]
            dsimp [s1, s2, s3, k1, k2]; split_ifs <;> omega
          · intro seg hsm hl seg' hsm' hne; simp only [List.mem_cons, List.not_mem_nil, or_false] at hsm hsm'
            rcases hsm with rfl | rfl | rfl <;> rcases hsm' with rfl | rfl | rfl <;> (first | exact absurd rfl hne | (dsimp [s1, s2, s3] at hl ⊢; exact absurd hl (by decide)) | rfl)
          · intro seg hsm hl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hsm
            rcases hsm with rfl | rfl | rfl <;> (dsimp [s1, s2, s3] at hl ⊢; first | exact absurd hl (by decide) | omega)
          · intro seg hsm j; simp only [List.mem_cons, List.not_mem_nil, or_false] at hsm
            rcases hsm with rfl | rfl | rfl <;> rcases hall3 j with rfl | rfl | rfl <;> (dsimp [s1, s2, s3, k1, k2]; (try split_ifs) <;> omega)
          · intro seg hsm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hsm
            rcases hsm with rfl | rfl | rfl
            · refine ch.okForBars_iso ⟨2, by omega⟩ _ _ false _ _ rfl fun j' hj' => by
                rcases hall3 j' with rfl | rfl | rfl
                · right; dsimp [k1]; split_ifs <;> omega
                · right; dsimp [k1]; split_ifs <;> omega
                · exact absurd rfl hj'
            · refine ch.okForBars_iso ⟨1, by omega⟩ _ _ false _ _ rfl fun j' hj' => by
                rcases hall3 j' with rfl | rfl | rfl
                · right; dsimp [k2]; split_ifs <;> omega
                · exact absurd rfl hj'
                · left; omega
            · refine ch.okForBars_iso ⟨0, by omega⟩ _ _ true _ _ rfl fun j' hj' => by
                rcases hall3 j' with rfl | rfl | rfl
                · exact absurd rfl hj'
                · left; omega
                · left; omega
          · simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, GridSeg.bound, s1, s2, s3]
            have hsum : 15 - a2 = 7 - nt - k1 - k2 := by dsimp [k1, k2]; split_ifs at hnt_eq ⊢ <;> omega
            rw [← mul_assoc, ← mul_assoc, hsum]
            exact hle_wc3a nt k1 k2 (by split_ifs at hnt_eq <;> omega) (by dsimp [k1]; split_ifs at hnt_eq ⊢ <;> omega)
              (by dsimp [k1, k2]; split_ifs at hnt_eq ⊢ <;> omega)

/-- **`k = 4` (`t4 = c4 * wc4`)**! -/
theorem uc_noSR2_4_bound (q : Nat) (hq : q ≤ 84) :
    let topS := fun l => exactTop1D q l
    let midIso := fun l => exactSegIso q l false
    let botIso := fun l => exactSegIso q l true
    let midB2 := fun l => exactSeg1D q l false 2 2 2
    let botB2 := fun l => exactSeg1D q l true 2 2 2
    let midB3 := fun l => exactSeg1D q l false 3 3 3
    let botB3 := fun l => exactSeg1D q l true 3 3 3
    let wc4a := (List.range 5).foldl (fun acc a =>
      (List.range (5 - a)).foldl (fun acc2 b =>
        (List.range (5 - a - b)).foldl (fun acc3 c =>
          (List.range (5 - a - b - c)).foldl (fun acc4 d =>
            max acc4 ((((topS a * midIso b) * midIso c) * midIso d) * botIso (4 - a - b - c - d))) acc3) acc2) acc) 0
    let wc4b := (List.range 6).foldl (fun acc a =>
      (List.range (6 - a)).foldl (fun acc2 b =>
        (List.range (6 - a - b)).foldl (fun acc3 c =>
          let d := 5 - a - b - c
          max acc3 (max (((topS a * midB2 b) * midIso c) * botIso d)
                        (max (((topS a * midIso b) * midB2 c) * botIso d)
                             (((topS a * midIso b) * midIso c) * botB2 d)))) acc2) acc) wc4a
    let wc4c := (List.range 7).foldl (fun acc a =>
      (List.range (7 - a)).foldl (fun acc2 b =>
        max acc2 ((topS a * midB3 b) * botB3 (6 - a - b))) acc) wc4b
    let wc4 := (List.range 8).foldl (fun acc a => max acc (topS a * botB3 (7 - a))) wc4c
    expectedValue (sampleList bodyDist q) (fun P => ind (E_noSR2_k 4 P) * cfun bodyDist bodyCoveredGT P) ≤
      ENNReal.ofReal ((cNoSR2 q 4 * wc4 : ℚ) : ℝ) := by
  classical
  intro topS midIso botIso midB2 botB2 midB3 botB3 wc4a wc4b wc4c wc4
  have hwc4c_le : wc4c ≤ wc4 := le_foldl_max_q_init 8 (fun a => topS a * botB3 (7 - a)) wc4c
  have hwc4b_le : wc4b ≤ wc4 :=
    (le_foldl_max_q_init2 7 (fun a b => (topS a * midB3 b) * botB3 (6 - a - b)) wc4b).trans hwc4c_le
  have hwc4a_le : wc4a ≤ wc4 :=
    (le_foldl_max_q_init3 6 (fun a b c =>
      let d := 5 - a - b - c
      max (((topS a * midB2 b) * midIso c) * botIso d)
        (max (((topS a * midIso b) * midB2 c) * botIso d) (((topS a * midIso b) * midIso c) * botB2 d))) wc4a).trans hwc4b_le
  have hle_wc4c : ∀ a b, a < 7 → b < 7 - a → (topS a * midB3 b) * botB3 (6 - a - b) ≤ wc4 := fun a b ha hb =>
    (le_foldl_max_q_2 7 (fun a b => (topS a * midB3 b) * botB3 (6 - a - b)) wc4b ha hb).trans hwc4c_le
  have hle_wc4b : ∀ a b c, a < 6 → b < 6 - a → c < 6 - a - b →
      let d := 5 - a - b - c
      max (((topS a * midB2 b) * midIso c) * botIso d)
        (max (((topS a * midIso b) * midB2 c) * botIso d) (((topS a * midIso b) * midIso c) * botB2 d)) ≤ wc4 := fun a b c ha hb hc =>
    (le_foldl_max_q_3 6 (fun a b c =>
      let d := 5 - a - b - c
      max (((topS a * midB2 b) * midIso c) * botIso d)
        (max (((topS a * midIso b) * midB2 c) * botIso d) (((topS a * midIso b) * midIso c) * botB2 d))) wc4a ha hb hc).trans hwc4b_le
  have hle_wc4a : ∀ a b c d, a < 5 → b < 5 - a → c < 5 - a - b → d < 5 - a - b - c →
      ((((topS a * midIso b) * midIso c) * midIso d) * botIso (4 - a - b - c - d)) ≤ wc4 := fun a b c d ha hb hc hd =>
    (le_foldl_max_q_4 5 (fun a b c d => (((topS a * midIso b) * midIso c) * midIso d) * botIso (4 - a - b - c - d)) 0 ha hb hc hd).trans hwc4a_le
  have hwc_nn : 0 ≤ wc4 :=
    (mul_nonneg (exactTop1D_nonneg q 0) (exactSeg1D_nonneg q 7 true 3 3 3)).trans
      (le_foldl_max_q_elem 8 (fun a => topS a * botB3 (7 - a)) wc4c (k := 0) (by omega))
  have hboost3_card : ∀ (ch : ValidChain q) (s0 : Nat),
      (Finset.univ.filter fun j : Fin ch.len => s0 - 3 ≤ (ch.rows j).val ∧ (ch.rows j).val ≤ s0 - 1).card ≤ 3 := by
    intro ch s0
    have hinj : Function.Injective fun j : Fin ch.len => (ch.rows j).val := fun j1 j2 h => by
      dsimp only at h; by_contra hne
      rcases Nat.lt_or_gt_of_ne (fun e => hne (Fin.ext e)) with hlt | hlt
      · have := ch.hdec j1 j2 hlt; omega
      · have := ch.hdec j2 j1 hlt; omega
    have himg : (Finset.univ.filter fun j : Fin ch.len => s0 - 3 ≤ (ch.rows j).val ∧ (ch.rows j).val ≤ s0 - 1).image (fun j => (ch.rows j).val) ⊆
        Finset.Icc (s0 - 3) (s0 - 1) := Finset.image_subset_iff.mpr fun j hj => Finset.mem_Icc.mpr (Finset.mem_filter.mp hj).2
    calc (Finset.univ.filter fun j : Fin ch.len => s0 - 3 ≤ (ch.rows j).val ∧ (ch.rows j).val ≤ s0 - 1).card
        = ((Finset.univ.filter fun j : Fin ch.len => s0 - 3 ≤ (ch.rows j).val ∧ (ch.rows j).val ≤ s0 - 1).image (fun j => (ch.rows j).val)).card :=
          (Finset.card_image_of_injective _ hinj).symm
      _ ≤ (Finset.Icc (s0 - 3) (s0 - 1)).card := Finset.card_le_card himg
      _ ≤ 3 := by rw [Nat.card_Icc]; omega
  -- Helper: any 2-segment `(midB3(s1, k1), botB3(s2, k2))` packing hitting `wc4c`!
  have hpack_wc4c : ∀ (ch : ValidChain q) (nt s1 k1 s2 k2 : Nat)
      (hs1 : 2 ≤ s1) (hsk1 : s1 + k1 ≤ 16) (hs2 : 2 ≤ s2) (hsk2 : s2 + k2 ≤ 16),
      nt < 7 → k1 < 7 - nt → k2 = 6 - nt - k1 → s2 + k2 = 16 →
      (nt ≠ 0 → ∀ j : Fin ch.len, nt + 2 ≤ (ch.rows j).val) →
      (nt ≠ 0 → nt + 3 ≤ s1) → s1 + k1 + 3 ≤ s2 →
      (∀ j : Fin ch.len, (ch.rows j).val ≤ s1 - 1 ∨ s1 + k1 + 2 ≤ (ch.rows j).val) →
      (∀ j : Fin ch.len, (ch.rows j).val ≤ s2 - 1) →
      ∃ (nt' : Nat) (segs : List GridSeg),
        nt' ≤ 15 ∧
        (nt' ≠ 0 → ∀ j : Fin ch.len, nt' + 2 ≤ (ch.rows j).val) ∧
        (nt' ≠ 0 → ∀ seg ∈ segs, nt' + 3 ≤ seg.s0) ∧
        segs.Pairwise (fun a b => a.s0 + a.kMid + 3 ≤ b.s0) ∧
        (∀ seg ∈ segs, seg.hasLeaf = true → ∀ seg' ∈ segs, seg' ≠ seg → seg'.hasLeaf = false) ∧
        (∀ seg ∈ segs, seg.hasLeaf = true → seg.s0 + seg.kMid = 16) ∧
        (∀ seg ∈ segs, ∀ j : Fin ch.len, (ch.rows j).val ≤ seg.s0 - 1 ∨ seg.s0 + seg.kMid + 2 ≤ (ch.rows j).val) ∧
        (∀ seg ∈ segs, seg.okForBars ch.bs.r ch.bs.blk) ∧
        exactTop1D q nt' * (segs.map (GridSeg.bound q)).prod ≤ wc4 := by
    intro ch nt s1 k1 s2 k2 hs1 hsk1 hs2 hsk2 hnt7 hk1 hk2 h16 hnt_top htop1 hdisj hout1 hout2
    let g1 : GridSeg := { s0 := s1, kMid := k1, hasLeaf := false, mB := 3, n1B := 3, n2B := 3, isoBlk := none, hs2 := hs1, hsk := hsk1 }
    let g2 : GridSeg := { s0 := s2, kMid := k2, hasLeaf := true, mB := 3, n1B := 3, n2B := 3, isoBlk := none, hs2 := hs2, hsk := hsk2 }
    refine ⟨nt, [g1, g2], by omega, hnt_top, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro hne seg hsm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hsm
      rcases hsm with rfl | rfl
      · exact htop1 hne
      · have := htop1 hne; dsimp [g2]; omega
    · simp only [List.pairwise_cons, List.mem_singleton, forall_eq, List.not_mem_nil, false_implies, implies_true, List.Pairwise.nil, and_true]
      exact hdisj
    · intro seg hsm hl seg' hsm' hne; simp only [List.mem_cons, List.not_mem_nil, or_false] at hsm hsm'
      rcases hsm with rfl | rfl <;> rcases hsm' with rfl | rfl <;> (first | exact absurd rfl hne | (dsimp [g1, g2] at hl ⊢; exact absurd hl (by decide)) | rfl)
    · intro seg hsm hl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hsm
      rcases hsm with rfl | rfl <;> (dsimp [g1, g2] at hl ⊢; first | exact absurd hl (by decide) | exact h16)
    · intro seg hsm j; simp only [List.mem_cons, List.not_mem_nil, or_false] at hsm
      rcases hsm with rfl | rfl
      · exact hout1 j
      · exact Or.inl (hout2 j)
    · intro seg hsm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hsm
      rcases hsm with rfl | rfl
      · exact ch.okForBars_boost s1 k1 false 3 3 3 hs1 hsk1 hout1 (hboost3_card ch s1)
          ((Finset.card_le_card (fun _ hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := (Finset.mem_filter.mp hj).2; omega⟩)).trans (hboost3_card ch s1)) (by omega)
      · exact ch.okForBars_boost s2 k2 true 3 3 3 hs2 hsk2 (fun j => Or.inl (hout2 j)) (hboost3_card ch s2)
          ((Finset.card_le_card (fun _ hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := (Finset.mem_filter.mp hj).2; omega⟩)).trans (hboost3_card ch s2)) (by omega)
    · simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, GridSeg.bound, g1, g2]
      rw [← mul_assoc, hk2]; exact hle_wc4c nt k1 hnt7 hk1
  refine uc_noSR2_k_bound_of_pack hq wc4 hwc_nn fun ch hch => ?_
  have h4 : ch.len = 4 := mem_chainsOfLen_len hch
  have hall4 : ∀ j : Fin ch.len, j = ⟨0, by omega⟩ ∨ j = ⟨1, by omega⟩ ∨ j = ⟨2, by omega⟩ ∨ j = ⟨3, by omega⟩ := fun j => fin4_cases h4 j
  set a0 := (ch.rows ⟨3, by omega⟩).val
  set a1 := (ch.rows ⟨2, by omega⟩).val
  set a2 := (ch.rows ⟨1, by omega⟩).val
  set a3 := (ch.rows ⟨0, by omega⟩).val
  set b0 := ch.blks ⟨3, by omega⟩
  set b1 := ch.blks ⟨2, by omega⟩
  set b2 := ch.blks ⟨1, by omega⟩
  set b3 := ch.blks ⟨0, by omega⟩
  have h01 : a2 < a3 := ch.hdec ⟨0, by omega⟩ ⟨1, by omega⟩ (by dsimp; omega)
  have h12 : a1 < a2 := ch.hdec ⟨1, by omega⟩ ⟨2, by omega⟩ (by dsimp; omega)
  have h23 : a0 < a1 := ch.hdec ⟨2, by omega⟩ ⟨3, by omega⟩ (by dsimp; omega)
  have hpos0 : 1 ≤ a0 := ch.hpos ⟨3, by omega⟩
  have hlt3 : a3 < 16 := (ch.rows ⟨0, by omega⟩).isLt
  set nt := min 7 (if a0 ≥ 3 then a0 - 2 else 0)
  have hnt_le7 : nt ≤ 7 := Nat.min_le_left _ _
  have hnt_top : nt ≠ 0 → ∀ j : Fin ch.len, nt + 2 ≤ (ch.rows j).val := fun hne j => by
    rcases hall4 j with rfl | rfl | rfl | rfl <;> (dsimp [nt] at hne ⊢; split_ifs at hne ⊢ <;> omega)
  have hcard2_of_2 : ∀ (s0 : Nat) (j1 j2 : Fin ch.len), j1 ≠ j2 →
      (∀ j : Fin ch.len, j = j1 ∨ j = j2 → ¬ (s0 - 3 ≤ (ch.rows j).val ∧ (ch.rows j).val ≤ s0 - 1)) →
      (Finset.univ.filter fun j : Fin ch.len => s0 - 3 ≤ (ch.rows j).val ∧ (ch.rows j).val ≤ s0 - 1).card ≤ 2 := by
    intro s0 j1 j2 hne hout
    have hsub : (Finset.univ.filter fun j : Fin ch.len => s0 - 3 ≤ (ch.rows j).val ∧ (ch.rows j).val ≤ s0 - 1) ⊆
        (Finset.univ.erase j1).erase j2 := fun j hj =>
      Finset.mem_erase.mpr ⟨fun h => hout j (Or.inr h) (Finset.mem_filter.mp hj).2,
        Finset.mem_erase.mpr ⟨fun h => hout j (Or.inl h) (Finset.mem_filter.mp hj).2, Finset.mem_univ _⟩⟩
    calc _ ≤ ((Finset.univ.erase j1).erase j2).card := Finset.card_le_card hsub
      _ = 2 := by
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩),
            Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin, h4]
  by_cases h_all : a3 ≤ nt + 8
  · -- Case 0: single `botB3(nt + 9, 7 - nt)` → `wc4`!
    let s1 : GridSeg :=
      { s0 := nt + 9, kMid := 7 - nt, hasLeaf := true, mB := 3, n1B := 3, n2B := 3, isoBlk := none,
        hs2 := by omega, hsk := by omega }
    refine ⟨nt, [s1], by omega, hnt_top, ?_, by simp, ?_, ?_, ?_, ?_, ?_⟩
    · intro _ seg hsm; simp only [List.mem_singleton] at hsm; subst hsm; dsimp [s1]; omega
    · intro seg hsm _ seg' hsm' hne; simp only [List.mem_singleton] at hsm hsm'; exact absurd (hsm'.trans hsm.symm) hne
    · intro seg hsm _; simp only [List.mem_singleton] at hsm; subst hsm; dsimp [s1]; omega
    · intro seg hsm j; simp only [List.mem_singleton] at hsm; subst hsm; dsimp [s1]
      rcases hall4 j with rfl | rfl | rfl | rfl <;> (left; omega)
    · intro seg hsm; simp only [List.mem_singleton] at hsm; subst hsm
      exact ch.okForBars_boost _ _ true 3 3 3 _ _ (fun j => by rcases hall4 j with rfl | rfl | rfl | rfl <;> (left; omega))
        (hboost3_card ch (nt + 9)) ((Finset.card_le_card (fun _ hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := (Finset.mem_filter.mp hj).2; omega⟩)).trans (hboost3_card ch (nt + 9))) (by omega)
    · simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, GridSeg.bound, s1]
      exact le_foldl_max_q_elem 8 (fun a => topS a * botB3 (7 - a)) wc4c (by omega)
  · have hnt_le6 : nt ≤ 6 := by omega
    have hnt_eq : nt = if a0 ≥ 3 then a0 - 2 else 0 := by dsimp [nt] at hnt_le6 ⊢; split_ifs at hnt_le6 ⊢ <;> omega
    by_cases h2c_1 : a1 ≤ a0 + 2 ∧ a2 ≤ a1 + 2
    · exact hpack_wc4c ch nt (a2 + 1) (a3 - nt - 9) (a3 + 1) (15 - a3) (by omega) (by split_ifs at hnt_eq <;> omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hnt_top
        (fun _ => by split_ifs at hnt_eq <;> omega) (by split_ifs at hnt_eq <;> omega)
        (fun j => by rcases hall4 j with rfl | rfl | rfl | rfl <;> (split_ifs at hnt_eq <;> omega))
        (fun j => by rcases hall4 j with rfl | rfl | rfl | rfl <;> omega)
    · by_cases h2c_2 : a1 ≤ a0 + 2 ∧ a3 ≤ a2 + 2
      · exact hpack_wc4c ch nt (a1 + 1) (a3 - nt - 9) (a3 + 1) (15 - a3) (by omega) (by split_ifs at hnt_eq <;> omega)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hnt_top
          (fun _ => by split_ifs at hnt_eq <;> omega) (by split_ifs at hnt_eq <;> omega)
          (fun j => by rcases hall4 j with rfl | rfl | rfl | rfl <;> (split_ifs at hnt_eq <;> omega))
          (fun j => by rcases hall4 j with rfl | rfl | rfl | rfl <;> omega)
      · by_cases h2c_3 : a2 ≤ a1 + 2 ∧ a3 ≤ a2 + 2
        · exact hpack_wc4c ch nt (a0 + 1) (a3 - nt - 9) (a3 + 1) (15 - a3) (by omega) (by split_ifs at hnt_eq <;> omega)
            (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hnt_top
            (fun _ => by split_ifs at hnt_eq <;> omega) (by split_ifs at hnt_eq <;> omega)
            (fun j => by rcases hall4 j with rfl | rfl | rfl | rfl <;> (split_ifs at hnt_eq <;> omega))
            (fun j => by rcases hall4 j with rfl | rfl | rfl | rfl <;> omega)
        · by_cases h3c_1 : a1 ≤ a0 + 2
          · by_cases h9 : a3 = nt + 9
            · exact hpack_wc4c ch nt (a1 + 1) 0 (a3 + 1) (15 - a3) (by omega) (by omega)
                (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hnt_top
                (fun _ => by split_ifs at hnt_eq <;> omega) (by split_ifs at hnt_eq <;> omega)
                (fun j => by rcases hall4 j with rfl | rfl | rfl | rfl <;> omega)
                (fun j => by rcases hall4 j with rfl | rfl | rfl | rfl <;> omega)
            · set s := nt + 4 - a1
              set k1 := if s ≤ a2 - a1 - 3 then a2 - a1 - 3 - s else 0
              set k2 := if s ≤ a2 - a1 - 3 then a3 - a2 - 3 else a3 - nt - 10
              let g1 : GridSeg :=
                { s0 := a1 + 1, kMid := k1, hasLeaf := false, mB := 2, n1B := 2, n2B := 2, isoBlk := none,
                  hs2 := by omega, hsk := by dsimp [k1, s]; split_ifs at hnt_eq ⊢ <;> omega }
              let g2 : GridSeg :=
                { s0 := a2 + 1, kMid := k2, hasLeaf := false, mB := 0, n1B := 0, n2B := 0, isoBlk := some b2,
                  hs2 := by omega, hsk := by dsimp [k2, s]; split_ifs at hnt_eq ⊢ <;> omega }
              let g3 : GridSeg :=
                { s0 := a3 + 1, kMid := 15 - a3, hasLeaf := true, mB := 0, n1B := 0, n2B := 0, isoBlk := some b3,
                  hs2 := by omega, hsk := by omega }
              refine ⟨nt, [g1, g2, g3], by omega, hnt_top, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
              · intro hne seg hsm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hsm
                rcases hsm with rfl | rfl | rfl <;> (dsimp [g1, g2, g3]; split_ifs at hnt_eq <;> omega)
              · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, false_implies, implies_true, List.Pairwise.nil, and_true]
                dsimp [g1, g2, g3, k1, k2, s]; split_ifs at hnt_eq ⊢ <;> omega
              · intro seg hsm hl seg' hsm' hne; simp only [List.mem_cons, List.not_mem_nil, or_false] at hsm hsm'
                rcases hsm with rfl | rfl | rfl <;> rcases hsm' with rfl | rfl | rfl <;> (first | exact absurd rfl hne | (dsimp [g1, g2, g3] at hl ⊢; exact absurd hl (by decide)) | rfl)
              · intro seg hsm hl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hsm
                rcases hsm with rfl | rfl | rfl <;> (dsimp [g1, g2, g3] at hl ⊢; first | exact absurd hl (by decide) | omega)
              · intro seg hsm j; simp only [List.mem_cons, List.not_mem_nil, or_false] at hsm
                rcases hsm with rfl | rfl | rfl <;> rcases hall4 j with rfl | rfl | rfl | rfl <;> (dsimp [g1, g2, g3, k1, k2, s]; (try split_ifs at hnt_eq ⊢) <;> omega)
              · intro seg hsm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hsm
                rcases hsm with rfl | rfl | rfl
                · have hc2 := hcard2_of_2 (a1 + 1) ⟨0, by omega⟩ ⟨1, by omega⟩ (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
                    (fun j hj => by rcases hj with rfl | rfl <;> omega)
                  refine ch.okForBars_boost _ _ false 2 2 2 _ _
                    (fun j => by rcases hall4 j with rfl | rfl | rfl | rfl <;> (dsimp [k1, s]; split_ifs at hnt_eq ⊢ <;> omega))
                    hc2 ((Finset.card_le_card (fun _ hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := (Finset.mem_filter.mp hj).2; omega⟩)).trans hc2) (by omega)
                · refine ch.okForBars_iso ⟨1, by omega⟩ _ _ false _ _ rfl fun j' hj' => by
                    rcases hall4 j' with rfl | rfl | rfl | rfl
                    · right; dsimp [k2, s]; split_ifs at hnt_eq ⊢ <;> omega
                    · exact absurd rfl hj'
                    · left; omega
                    · left; omega
                · refine ch.okForBars_iso ⟨0, by omega⟩ _ _ true _ _ rfl fun j' hj' => by
                    rcases hall4 j' with rfl | rfl | rfl | rfl
                    · exact absurd rfl hj'
                    · left; omega
                    · left; omega
                    · left; omega
              · simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, GridSeg.bound, g1, g2, g3]
                rw [← mul_assoc, ← mul_assoc, show 15 - a3 = 5 - nt - k1 - k2 by dsimp [k1, k2, s]; split_ifs at hnt_eq ⊢ <;> omega]
                exact (le_max_left _ _).trans (hle_wc4b nt k1 k2 (by omega)
                  (by dsimp [k1, s]; split_ifs at hnt_eq ⊢ <;> omega) (by dsimp [k1, k2, s]; split_ifs at hnt_eq ⊢ <;> omega))
          · by_cases h3c_2 : a2 ≤ a1 + 2
            · by_cases h9 : a3 = nt + 9
              · exact hpack_wc4c ch nt (a0 + 1) 0 (a3 + 1) (15 - a3) (by omega) (by omega)
                  (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hnt_top
                  (fun _ => by split_ifs at hnt_eq <;> omega) (by split_ifs at hnt_eq <;> omega)
                  (fun j => by rcases hall4 j with rfl | rfl | rfl | rfl <;> omega)
                  (fun j => by rcases hall4 j with rfl | rfl | rfl | rfl <;> omega)
              · set s := (nt + 2 - a0) + (a1 + 2 - a2)
                set k1 := if s ≤ a1 - a0 - 3 then a1 - a0 - 3 - s else 0
                set k2 := if s ≤ a1 - a0 - 3 then a3 - a2 - 3 else a3 - nt - 10
                let g1 : GridSeg :=
                  { s0 := a0 + 1, kMid := k1, hasLeaf := false, mB := 0, n1B := 0, n2B := 0, isoBlk := some b0,
                    hs2 := by omega, hsk := by dsimp [k1, s]; split_ifs at hnt_eq ⊢ <;> omega }
                let g2 : GridSeg :=
                  { s0 := a2 + 1, kMid := k2, hasLeaf := false, mB := 2, n1B := 2, n2B := 2, isoBlk := none,
                    hs2 := by omega, hsk := by dsimp [k2, s]; split_ifs at hnt_eq ⊢ <;> omega }
                let g3 : GridSeg :=
                  { s0 := a3 + 1, kMid := 15 - a3, hasLeaf := true, mB := 0, n1B := 0, n2B := 0, isoBlk := some b3,
                    hs2 := by omega, hsk := by omega }
                refine ⟨nt, [g1, g2, g3], by omega, hnt_top, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
                · intro hne seg hsm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hsm
                  rcases hsm with rfl | rfl | rfl <;> (dsimp [g1, g2, g3]; split_ifs at hnt_eq <;> omega)
                · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, false_implies, implies_true, List.Pairwise.nil, and_true]
                  dsimp [g1, g2, g3, k1, k2, s]; split_ifs at hnt_eq ⊢ <;> omega
                · intro seg hsm hl seg' hsm' hne; simp only [List.mem_cons, List.not_mem_nil, or_false] at hsm hsm'
                  rcases hsm with rfl | rfl | rfl <;> rcases hsm' with rfl | rfl | rfl <;> (first | exact absurd rfl hne | (dsimp [g1, g2, g3] at hl ⊢; exact absurd hl (by decide)) | rfl)
                · intro seg hsm hl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hsm
                  rcases hsm with rfl | rfl | rfl <;> (dsimp [g1, g2, g3] at hl ⊢; first | exact absurd hl (by decide) | omega)
                · intro seg hsm j; simp only [List.mem_cons, List.not_mem_nil, or_false] at hsm
                  rcases hsm with rfl | rfl | rfl <;> rcases hall4 j with rfl | rfl | rfl | rfl <;> (dsimp [g1, g2, g3, k1, k2, s]; (try split_ifs at hnt_eq ⊢) <;> omega)
                · intro seg hsm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hsm
                  rcases hsm with rfl | rfl | rfl
                  · refine ch.okForBars_iso ⟨3, by omega⟩ _ _ false _ _ rfl fun j' hj' => by
                      rcases hall4 j' with rfl | rfl | rfl | rfl
                      · right; dsimp [k1, s]; split_ifs at hnt_eq ⊢ <;> omega
                      · right; dsimp [k1, s]; split_ifs at hnt_eq ⊢ <;> omega
                      · right; dsimp [k1, s]; split_ifs at hnt_eq ⊢ <;> omega
                      · exact absurd rfl hj'
                  · have hc2 := hcard2_of_2 (a2 + 1) ⟨0, by omega⟩ ⟨3, by omega⟩ (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
                      (fun j hj => by rcases hj with rfl | rfl <;> omega)
                    refine ch.okForBars_boost _ _ false 2 2 2 _ _
                      (fun j => by rcases hall4 j with rfl | rfl | rfl | rfl <;> (dsimp [k2, s]; split_ifs at hnt_eq ⊢ <;> omega))
                      hc2 ((Finset.card_le_card (fun _ hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := (Finset.mem_filter.mp hj).2; omega⟩)).trans hc2) (by omega)
                  · refine ch.okForBars_iso ⟨0, by omega⟩ _ _ true _ _ rfl fun j' hj' => by
                      rcases hall4 j' with rfl | rfl | rfl | rfl
                      · exact absurd rfl hj'
                      · left; omega
                      · left; omega
                      · left; omega
                · simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, GridSeg.bound, g1, g2, g3]
                  rw [← mul_assoc, ← mul_assoc, show 15 - a3 = 5 - nt - k1 - k2 by dsimp [k1, k2, s]; split_ifs at hnt_eq ⊢ <;> omega]
                  exact ((le_max_left _ _).trans (le_max_right _ _)).trans (hle_wc4b nt k1 k2 (by omega)
                    (by dsimp [k1, s]; split_ifs at hnt_eq ⊢ <;> omega) (by dsimp [k1, k2, s]; split_ifs at hnt_eq ⊢ <;> omega))
            · by_cases h3c_3 : a3 ≤ a2 + 2
              · by_cases h147 : a0 = 1 ∧ a1 = 4 ∧ a2 = 7
                · exact hpack_wc4c ch 0 2 0 10 6 (by omega) (by omega) (by omega) (by omega)
                    (by omega) (by omega) (by omega) (by omega) (fun h => absurd rfl h)
                    (fun h => absurd rfl h) (by omega)
                    (fun j => by rcases hall4 j with rfl | rfl | rfl | rfl <;> omega)
                    (fun j => by rcases hall4 j with rfl | rfl | rfl | rfl <;> omega)
                · by_cases hnt6 : nt = 6
                  · -- `nt = 6` ⇒ `a0 = 8, a1 = 11, a2 = 14, a3 = 15`: `midB3(9, 0) + botB3(16, 0)` → `wc4c (6, 0)`!
                    exact hpack_wc4c ch 6 9 0 16 0 (by omega) (by omega) (by omega) (by omega)
                      (by omega) (by omega) (by omega) (by omega)
                      (fun _ j => by rcases hall4 j with rfl | rfl | rfl | rfl <;> (split_ifs at hnt_eq <;> omega))
                      (fun _ => by omega) (by omega)
                      (fun j => by rcases hall4 j with rfl | rfl | rfl | rfl <;> (split_ifs at hnt_eq <;> omega))
                      (fun j => by rcases hall4 j with rfl | rfl | rfl | rfl <;> omega)
                  · -- `nt ≤ 5`: shorten `(k1, k2)` if `a2 = 14` so `nt + k1' + k2' ≤ 5` and `s0_bot = nt + k1' + k2' + 11 ≤ 16`!
                    set k1raw := if a0 = 1 ∧ a1 ≥ 5 then a1 - 5 else a1 - a0 - 3
                    set k2raw := if a0 = 1 ∧ a1 = 4 then a2 - 8 else a2 - a1 - 3
                    set k1 := min (5 - nt) k1raw
                    set k2 := min (5 - nt - k1) k2raw
                    let g1 : GridSeg :=
                      { s0 := a0 + 1, kMid := k1, hasLeaf := false, mB := 0, n1B := 0, n2B := 0, isoBlk := some b0,
                        hs2 := by omega, hsk := by dsimp [k1, k1raw]; split_ifs at hnt_eq ⊢ <;> omega }
                    let g2 : GridSeg :=
                      { s0 := a1 + 1, kMid := k2, hasLeaf := false, mB := 0, n1B := 0, n2B := 0, isoBlk := some b1,
                        hs2 := by omega, hsk := by dsimp [k2, k2raw, k1, k1raw]; split_ifs at hnt_eq ⊢ <;> omega }
                    let g3 : GridSeg :=
                      { s0 := nt + k1 + k2 + 11, kMid := 5 - nt - k1 - k2, hasLeaf := true, mB := 2, n1B := 2, n2B := 2, isoBlk := none,
                        hs2 := by omega, hsk := by dsimp [k2, k1]; omega }
                    refine ⟨nt, [g1, g2, g3], by omega, hnt_top, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
                    · intro hne seg hsm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hsm
                      rcases hsm with rfl | rfl | rfl <;> (dsimp [g1, g2, g3]; split_ifs at hnt_eq <;> omega)
                    · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, false_implies, implies_true, List.Pairwise.nil, and_true]
                      dsimp [g1, g2, g3, k1, k2, k1raw, k2raw]; split_ifs at hnt_eq ⊢ <;> omega
                    · intro seg hsm hl seg' hsm' hne; simp only [List.mem_cons, List.not_mem_nil, or_false] at hsm hsm'
                      rcases hsm with rfl | rfl | rfl <;> rcases hsm' with rfl | rfl | rfl <;> (first | exact absurd rfl hne | (dsimp [g1, g2, g3] at hl ⊢; exact absurd hl (by decide)) | rfl)
                    · intro seg hsm hl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hsm
                      rcases hsm with rfl | rfl | rfl <;> (dsimp [g1, g2, g3, k1, k2] at hl ⊢; first | exact absurd hl (by decide) | omega)
                    · intro seg hsm j; simp only [List.mem_cons, List.not_mem_nil, or_false] at hsm
                      rcases hsm with rfl | rfl | rfl <;> rcases hall4 j with rfl | rfl | rfl | rfl <;> (dsimp [g1, g2, g3, k1, k2, k1raw, k2raw]; (try split_ifs at hnt_eq ⊢) <;> omega)
                    · intro seg hsm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hsm
                      rcases hsm with rfl | rfl | rfl
                      · refine ch.okForBars_iso ⟨3, by omega⟩ _ _ false _ _ rfl fun j' hj' => by
                          rcases hall4 j' with rfl | rfl | rfl | rfl
                          · right; dsimp [k1, k1raw]; split_ifs at hnt_eq ⊢ <;> omega
                          · right; dsimp [k1, k1raw]; split_ifs at hnt_eq ⊢ <;> omega
                          · right; dsimp [k1, k1raw]; split_ifs at hnt_eq ⊢ <;> omega
                          · exact absurd rfl hj'
                      · refine ch.okForBars_iso ⟨2, by omega⟩ _ _ false _ _ rfl fun j' hj' => by
                          rcases hall4 j' with rfl | rfl | rfl | rfl
                          · right; dsimp [k2, k2raw, k1, k1raw]; split_ifs at hnt_eq ⊢ <;> omega
                          · right; dsimp [k2, k2raw, k1, k1raw]; split_ifs at hnt_eq ⊢ <;> omega
                          · exact absurd rfl hj'
                          · left; omega
                      · have hc2 := hcard2_of_2 (nt + k1 + k2 + 11) ⟨2, by omega⟩ ⟨3, by omega⟩ (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
                          (fun j hj => by rcases hj with rfl | rfl <;> (dsimp [k1, k2, k1raw, k2raw]; split_ifs at hnt_eq ⊢ <;> omega))
                        refine ch.okForBars_boost _ _ true 2 2 2 _ _
                          (fun j => by rcases hall4 j with rfl | rfl | rfl | rfl <;> (left; dsimp [k1, k2, k1raw, k2raw]; split_ifs at hnt_eq ⊢ <;> omega))
                          hc2 ((Finset.card_le_card (fun _ hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := (Finset.mem_filter.mp hj).2; omega⟩)).trans hc2) (by omega)
                    · simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, GridSeg.bound, g1, g2, g3]
                      rw [← mul_assoc, ← mul_assoc]
                      exact ((le_max_right _ _).trans (le_max_right _ _)).trans (hle_wc4b nt k1 k2 (by omega)
                        (by dsimp [k1]; omega) (by dsimp [k1, k2]; omega))
              · by_cases h14710 : a0 = 1 ∧ a1 = 4 ∧ a2 = 7 ∧ a3 = 10
                · let g1 : GridSeg := { s0 := 11, kMid := 5, hasLeaf := true, mB := 0, n1B := 0, n2B := 0, isoBlk := some b3, hs2 := by omega, hsk := by omega }
                  refine ⟨0, [g1], by omega, fun h => absurd rfl h, fun h => absurd rfl h, by simp, ?_, ?_, ?_, ?_, ?_⟩
                  · intro seg hsm _ seg' hsm' hne; simp only [List.mem_singleton] at hsm hsm'; exact absurd (hsm'.trans hsm.symm) hne
                  · intro seg hsm _; simp only [List.mem_singleton] at hsm; subst hsm; rfl
                  · intro seg hsm j; simp only [List.mem_singleton] at hsm; subst hsm; dsimp [g1]
                    rcases hall4 j with rfl | rfl | rfl | rfl <;> (left; omega)
                  · intro seg hsm; simp only [List.mem_singleton] at hsm; subst hsm
                    refine ch.okForBars_iso ⟨0, by omega⟩ 11 5 true _ _ (by omega) fun j' hj' => by
                      rcases hall4 j' with rfl | rfl | rfl | rfl
                      · exact absurd rfl hj'
                      · left; omega
                      · left; omega
                      · left; omega
                  · simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, GridSeg.bound, g1]
                    have hm0 : midIso 0 = 1 := by simp [midIso, exactSegIso]
                    have hb : botIso 5 ≤ botB2 5 := exactSegIso_le_exactSeg1D_b2 q 5 true
                    calc topS 0 * botIso 5 = ((topS 0 * midIso 0) * midIso 0) * botIso 5 := by rw [hm0, mul_one, mul_one]
                      _ ≤ ((topS 0 * midIso 0) * midIso 0) * botB2 (5 - 0 - 0 - 0) :=
                          mul_le_mul_of_nonneg_left hb (mul_nonneg (mul_nonneg (exactTop1D_nonneg q 0) (exactSegIso_nonneg q 0 false)) (exactSegIso_nonneg q 0 false))
                      _ ≤ wc4 := ((le_max_right _ _).trans (le_max_right _ _)).trans (hle_wc4b 0 0 0 (by omega) (by omega) (by omega))
                · set k1 := if a0 = 1 ∧ a1 ≥ 5 then a1 - 5 else a1 - a0 - 3
                  set k2 := if a0 = 1 ∧ a1 = 4 ∧ a2 ≥ 8 then a2 - 8 else a2 - a1 - 3
                  set k3 := if a0 = 1 ∧ a1 = 4 ∧ a2 = 7 then a3 - 11 else a3 - a2 - 3
                  let g1 : GridSeg :=
                    { s0 := a0 + 1, kMid := k1, hasLeaf := false, mB := 0, n1B := 0, n2B := 0, isoBlk := some b0,
                      hs2 := by omega, hsk := by dsimp [k1]; split_ifs <;> omega }
                  let g2 : GridSeg :=
                    { s0 := a1 + 1, kMid := k2, hasLeaf := false, mB := 0, n1B := 0, n2B := 0, isoBlk := some b1,
                      hs2 := by omega, hsk := by dsimp [k2]; split_ifs <;> omega }
                  let g3 : GridSeg :=
                    { s0 := a2 + 1, kMid := k3, hasLeaf := false, mB := 0, n1B := 0, n2B := 0, isoBlk := some b2,
                      hs2 := by omega, hsk := by dsimp [k3]; split_ifs <;> omega }
                  let g4 : GridSeg :=
                    { s0 := a3 + 1, kMid := 15 - a3, hasLeaf := true, mB := 0, n1B := 0, n2B := 0, isoBlk := some b3,
                      hs2 := by omega, hsk := by omega }
                  refine ⟨nt, [g1, g2, g3, g4], by omega, hnt_top, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
                  · intro hne seg hsm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hsm
                    rcases hsm with rfl | rfl | rfl | rfl <;> (dsimp [g1, g2, g3, g4]; split_ifs at hnt_eq <;> omega)
                  · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, false_implies, implies_true, List.Pairwise.nil, and_true]
                    dsimp [g1, g2, g3, g4, k1, k2, k3]; split_ifs <;> omega
                  · intro seg hsm hl seg' hsm' hne; simp only [List.mem_cons, List.not_mem_nil, or_false] at hsm hsm'
                    rcases hsm with rfl | rfl | rfl | rfl <;> rcases hsm' with rfl | rfl | rfl | rfl <;> (first | exact absurd rfl hne | (dsimp [g1, g2, g3, g4] at hl ⊢; exact absurd hl (by decide)) | rfl)
                  · intro seg hsm hl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hsm
                    rcases hsm with rfl | rfl | rfl | rfl <;> (dsimp [g1, g2, g3, g4] at hl ⊢; first | exact absurd hl (by decide) | omega)
                  · intro seg hsm j; simp only [List.mem_cons, List.not_mem_nil, or_false] at hsm
                    rcases hsm with rfl | rfl | rfl | rfl <;> rcases hall4 j with rfl | rfl | rfl | rfl <;> (dsimp [g1, g2, g3, g4, k1, k2, k3]; (try split_ifs) <;> omega)
                  · intro seg hsm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hsm
                    rcases hsm with rfl | rfl | rfl | rfl
                    · refine ch.okForBars_iso ⟨3, by omega⟩ _ _ false _ _ rfl fun j' hj' => by
                        rcases hall4 j' with rfl | rfl | rfl | rfl
                        · right; dsimp [k1]; split_ifs <;> omega
                        · right; dsimp [k1]; split_ifs <;> omega
                        · right; dsimp [k1]; split_ifs <;> omega
                        · exact absurd rfl hj'
                    · refine ch.okForBars_iso ⟨2, by omega⟩ _ _ false _ _ rfl fun j' hj' => by
                        rcases hall4 j' with rfl | rfl | rfl | rfl
                        · right; dsimp [k2]; split_ifs <;> omega
                        · right; dsimp [k2]; split_ifs <;> omega
                        · exact absurd rfl hj'
                        · left; omega
                    · refine ch.okForBars_iso ⟨1, by omega⟩ _ _ false _ _ rfl fun j' hj' => by
                        rcases hall4 j' with rfl | rfl | rfl | rfl
                        · right; dsimp [k3]; split_ifs <;> omega
                        · exact absurd rfl hj'
                        · left; omega
                        · left; omega
                    · refine ch.okForBars_iso ⟨0, by omega⟩ _ _ true _ _ rfl fun j' hj' => by
                        rcases hall4 j' with rfl | rfl | rfl | rfl
                        · exact absurd rfl hj'
                        · left; omega
                        · left; omega
                        · left; omega
                  · simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, GridSeg.bound, g1, g2, g3, g4]
                    have hsum : 15 - a3 = 4 - nt - k1 - k2 - k3 := by dsimp [k1, k2, k3]; split_ifs at hnt_eq ⊢ <;> omega
                    rw [← mul_assoc, ← mul_assoc, ← mul_assoc, hsum]
                    exact hle_wc4a nt k1 k2 k3 (by split_ifs at hnt_eq <;> omega)
                      (by dsimp [k1]; split_ifs at hnt_eq ⊢ <;> omega)
                      (by dsimp [k1, k2]; split_ifs at hnt_eq ⊢ <;> omega)
                      (by dsimp [k1, k2, k3]; split_ifs at hnt_eq ⊢ <;> omega)

/-! ### 9. Master `E_noSR2` Bound (`uc_noSR2_bound`) -/

theorem uc_noSR2_bound (q : Nat) (hq : q ≤ 84) :
    expectedValue (sampleList bodyDist q)
      (fun P => ind (E_noSR2 P) * cfun bodyDist bodyCoveredGT P) ≤
      ENNReal.ofReal ((exactUcNoSR2 q : ℚ) : ℝ) := by
  classical
  have hpart : ∀ P, E_noSR2 P → (E_noSR2_k 2 P ∨ E_noSR2_k 3 P) ∨ (E_noSR2_k 4 P ∨ E_noSR2_ge5 P) := by
    rintro P ⟨hno2, h2ge⟩
    set R := Finset.univ.filter fun r : Fin R_MID => (closedBlocksAt P r).Nonempty
    have h2ge' : 2 ≤ R.card := by simpa [closedRows, R] using h2ge
    have hcases : R.card = 2 ∨ R.card = 3 ∨ R.card = 4 ∨ 5 ≤ R.card := by omega
    rcases hcases with h | h | h | h
    · exact Or.inl (Or.inl ⟨hno2, h⟩)
    · exact Or.inl (Or.inr ⟨hno2, h⟩)
    · exact Or.inr (Or.inl ⟨hno2, h⟩)
    · exact Or.inr (Or.inr ⟨hno2, h⟩)
  refine (ev_ind_mono_cfun hpart).trans ?_
  -- `cNoSR2 q 2..5` match `c2..c5` in `exactUcNoSR2` definitionally (`one_mul`)!
  have hc_nn : ∀ k, 0 ≤ cNoSR2 q k := fun k =>
    (List.sum_nonneg fun x hx => by obtain ⟨ch, _, rfl⟩ := List.mem_map.mp hx; exact ch.wt_nonneg).trans (sum_chainsOfLen_wt_le hq k)
  have hc2_eq : cNoSR2 q 2 = exactNextOrdNoSR2 q 0 * exactNextOrdNoSR2 q 1 := by simp [cNoSR2]
  have hc3_eq : cNoSR2 q 3 = exactNextOrdNoSR2 q 0 * exactNextOrdNoSR2 q 1 * exactNextOrdNoSR2 q 2 := by simp [cNoSR2]
  have hc4_eq : cNoSR2 q 4 = exactNextOrdNoSR2 q 0 * exactNextOrdNoSR2 q 1 * exactNextOrdNoSR2 q 2 * exactNextOrdNoSR2 q 3 := by simp [cNoSR2]
  have hc5_eq : cNoSR2 q 5 = exactNextOrdNoSR2 q 0 * exactNextOrdNoSR2 q 1 * exactNextOrdNoSR2 q 2 * exactNextOrdNoSR2 q 3 * exactNextOrdNoSR2 q 4 := by simp [cNoSR2]
  have h2 := uc_noSR2_2_bound q hq
  have h3 := uc_noSR2_3_bound q hq
  have h4 := uc_noSR2_4_bound q hq
  have h5 := uc_noSR2_ge5_bound q hq
  simp only [hc2_eq, hc3_eq, hc4_eq, hc5_eq] at h2 h3 h4 h5
  have hwc2_nn : ∀ init, 0 ≤ (List.range 12).foldl (fun acc a => max acc (exactTop1D q a * exactSeg1D q (11 - a) true 2 2 2)) init :=
    fun init => (mul_nonneg (exactTop1D_nonneg q 0) (exactSeg1D_nonneg q 11 true 2 2 2)).trans (le_foldl_max_q_elem 12 (fun a => exactTop1D q a * exactSeg1D q (11 - a) true 2 2 2) init (k := 0) (by omega))
  have hwc3_nn : ∀ init, 0 ≤ (List.range 10).foldl (fun acc a => max acc (exactTop1D q a * exactSeg1D q (9 - a) true 3 3 3)) init :=
    fun init => (mul_nonneg (exactTop1D_nonneg q 0) (exactSeg1D_nonneg q 9 true 3 3 3)).trans (le_foldl_max_q_elem 10 (fun a => exactTop1D q a * exactSeg1D q (9 - a) true 3 3 3) init (k := 0) (by omega))
  have hwc4_nn : ∀ init, 0 ≤ (List.range 8).foldl (fun acc a => max acc (exactTop1D q a * exactSeg1D q (7 - a) true 3 3 3)) init :=
    fun init => (mul_nonneg (exactTop1D_nonneg q 0) (exactSeg1D_nonneg q 7 true 3 3 3)).trans (le_foldl_max_q_elem 8 (fun a => exactTop1D q a * exactSeg1D q (7 - a) true 3 3 3) init (k := 0) (by omega))
  have h23 := ev_ind_or_le (E_noSR2_k 2) (E_noSR2_k 3) (mul_nonneg (by rw [← hc2_eq]; exact hc_nn 2) (hwc2_nn _))
    (mul_nonneg (by rw [← hc3_eq]; exact hc_nn 3) (hwc3_nn _)) h2 h3
  have h45 := ev_ind_or_le (E_noSR2_k 4) E_noSR2_ge5 (mul_nonneg (by rw [← hc4_eq]; exact hc_nn 4) (hwc4_nn _))
    (mul_nonneg (by rw [← hc5_eq]; exact hc_nn 5) (qLfRat_nonneg q)) h4 h5
  exact ev_ind_or_le _ _ (qAdd_nonneg (mul_nonneg (by rw [← hc2_eq]; exact hc_nn 2) (hwc2_nn _)) (mul_nonneg (by rw [← hc3_eq]; exact hc_nn 3) (hwc3_nn _)))
    (qAdd_nonneg (mul_nonneg (by rw [← hc4_eq]; exact hc_nn 4) (hwc4_nn _)) (mul_nonneg (by rw [← hc5_eq]; exact hc_nn 5) (qLfRat_nonneg q))) h23 h45

end ShrincsGolfCandidate.Cubic3S.Security.Occ3S.UcBridge
