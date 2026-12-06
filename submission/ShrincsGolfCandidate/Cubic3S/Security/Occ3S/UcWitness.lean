import ShrincsGolfCandidate.Cubic3S.Security.Occ3S.UcGridMulti

/-!
# `Cubic3S` Witness Bar Families & Union-Bound Combinators (`UcWitness.lean`)

Shared witness-extraction and union-bound infrastructure for `UcSR3`, `UcSR2`, and `UcNoSR2`:
1. `ev_ind_cfun_le_avg_grid`: lifts any grid-level indicator bound into `expectedValue (sampleList bodyDist q) (ind A * cfun bodyCoveredGT)`.
2. `BarSpec q m`: bundled `m`-bar specification `(r, hr, wi, blk, lf, hdisj, hleaf_inj)` with
   `BarSpec.append` (combining two mutually-disjoint bar families) and union-bound lemmas
   `avgPi_grid_exists_barSpec_le` and `avg_body_exists_barSpec_segs_le`.
3. `closedBlock_direct_leaves_disjoint`: deterministic extraction of direct-hit leaves of a
   `ClosedBlock` avoiding child-closed blocks at `r + 1`, with automatic prior-disjointness via
   `hit3_inj_same_row`, `hit3_adj1_forces_child`, and `hit3_adj2_forces_leaf`.
4. Exact cardinality helpers (`card_embedding_sdiff`, `card_powersetCard_fin`) and `q ≤ 84`
   non-saturation lemmas (`exactFallPow_eq_div`, `qMulNat_eq_of_le_one`, `qAdd_eq_of_le_one`).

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

/-! ### 1. Grid-Level `expectedValue` Bridge -/

/-- Lift a full-body grid indicator bound to `expectedValue (sampleList bodyDist q) (fun P => ind (A P) * cfun bodyDist bodyCoveredGT P)`. -/
theorem ev_ind_cfun_le_avg_grid {q : Nat} (A : List HMsgBody → Prop) [DecidablePred A]
    (G : (Fin 17 → Fin 8) → (Unit → Fin 4) → (Fin 16 → Fin 40) → (Unit → Fin 60) →
         (Fin 17 × Fin q → Fin 8) → (Fin q → Fin 4) → (Fin 16 → Fin q → Fin 40) → (Fin q → Fin 60) → Prop)
    [∀ td tx tmr ttr g px pmr ptr, Decidable (G td tx tmr ttr g px pmr ptr)]
    (B : ℚ)
    (himp : ∀ (pf : Fin q → HMsgBody) (tg : HMsgBody),
      A (List.ofFn pf) → bodyCoveredGT (List.ofFn pf) tg →
      G (pathToDigits tg.path53).1 (fun _ => (pathToDigits tg.path53).2)
        (fun s => tg.midRanks s) (fun _ => tg.termRank)
        (fun ki => (pathToDigits (pf ki.2).path53).1 ki.1)
        (fun i => (pathToDigits (pf i).path53).2)
        (fun s i => (pf i).midRanks s) (fun i => (pf i).termRank))
    (havg : avgPi (Fin 17) (Fin 8) (fun td =>
      avgPi Unit (Fin 4) (fun tx =>
        avgPi (Fin 16) (Fin 40) (fun tmr =>
          avgPi Unit (Fin 60) (fun ttr =>
            avgPi (Fin 17 × Fin q) (Fin 8) (fun g =>
              avgPi (Fin q) (Fin 4) (fun px =>
                avgPi (Fin 16) (Fin q → Fin 40) (fun pmr =>
                  avgPi (Fin q) (Fin 60) (fun ptr =>
                    if G td tx tmr ttr g px pmr ptr then (1 : ℚ) else 0)))))))) ≤ B) :
    expectedValue (sampleList bodyDist q) (fun P => ind (A P) * cfun bodyDist bodyCoveredGT P) ≤
      ENNReal.ofReal ((B : ℚ) : ℝ) := by
  classical
  have hrew : expectedValue (sampleList bodyDist q) (fun P => ind (A P) * cfun bodyDist bodyCoveredGT P) =
      expectedValue (sampleList bodyDist q) (fun P => expectedValue bodyDist (fun tg => ind (A P ∧ bodyCoveredGT P tg))) := by
    congr 1; funext P; exact ind_mul_ev_ind A bodyCoveredGT P
  rw [hrew, ev_pair_bodyDist_eq_rat (fun P tg => A P ∧ bodyCoveredGT P tg) q]
  refine ENNReal.ofReal_le_ofReal (Rat.cast_le.mpr ?_)
  have havg_eq := avg_body_eq_avgPi q (fun P tg => A P ∧ bodyCoveredGT P tg)
  refine le_trans (le_of_eq ?_) (le_trans (le_of_eq havg_eq) ?_)
  · exact congrArg (((Fintype.card HMsgBody : ℚ) ^ (q + 1))⁻¹ * ·)
      (Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun pf _ => if_congr Iff.rfl rfl rfl)
  -- Curry `pd : Fin 17 → Fin q → Fin 8` into `g : Fin 17 × Fin q → Fin 8`!
  have hcur :
      avgPi (Fin 17) (Fin 8) (fun td => avgPi Unit (Fin 4) (fun tx =>
        avgPi (Fin 16) (Fin 40) (fun tmr => avgPi Unit (Fin 60) (fun ttr =>
          avgPi (Fin 17) (Fin q → Fin 8) (fun pd => avgPi (Fin q) (Fin 4) (fun px =>
            avgPi (Fin 16) (Fin q → Fin 40) (fun pmr => avgPi (Fin q) (Fin 60) (fun ptr =>
              if A (List.ofFn fun i => mkBody (fun k => pd k i) (px i) (fun s => pmr s i) (ptr i)) ∧
                 bodyCoveredGT (List.ofFn fun i => mkBody (fun k => pd k i) (px i) (fun s => pmr s i) (ptr i))
                   (mkBody td (tx ()) tmr (ttr ()))
              then (1 : ℚ) else 0)))))))) =
      avgPi (Fin 17) (Fin 8) (fun td => avgPi Unit (Fin 4) (fun tx =>
        avgPi (Fin 16) (Fin 40) (fun tmr => avgPi Unit (Fin 60) (fun ttr =>
          avgPi (Fin 17 × Fin q) (Fin 8) (fun g => avgPi (Fin q) (Fin 4) (fun px =>
            avgPi (Fin 16) (Fin q → Fin 40) (fun pmr => avgPi (Fin q) (Fin 60) (fun ptr =>
              if A (List.ofFn fun i => mkBody (fun k => g (k, i)) (px i) (fun s => pmr s i) (ptr i)) ∧
                 bodyCoveredGT (List.ofFn fun i => mkBody (fun k => g (k, i)) (px i) (fun s => pmr s i) (ptr i))
                   (mkBody td (tx ()) tmr (ttr ()))
              then (1 : ℚ) else 0)))))))) := by
    refine avgPi_congr fun td => avgPi_congr fun tx => avgPi_congr fun tmr => avgPi_congr fun ttr => ?_
    simp_rw [avgPi_eq_sum]
    let eG : (Fin 17 → Fin q → Fin 8) ≃ (Fin 17 × Fin q → Fin 8) :=
      { toFun := fun f p => f p.1 p.2, invFun := fun g k i => g (k, i), left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    rw [← Equiv.sum_comp eG.symm]
    simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
    rw [← pow_mul, mul_comm q 17]; rfl
  rw [hcur]
  refine (avgPi_mono fun td => avgPi_mono fun tx => avgPi_mono fun tmr => avgPi_mono fun ttr =>
    avgPi_mono fun g => avgPi_mono fun px => avgPi_mono fun pmr => avgPi_mono fun ptr => ?_).trans havg
  split_ifs with h1 h2
  · exact le_rfl
  · exfalso; apply h2
    have h := himp (fun i => mkBody (fun k => g (k, i)) (px i) (fun s => pmr s i) (ptr i))
      (mkBody td (tx ()) tmr (ttr ())) h1.1 h1.2
    simp only [mkBody_digits, mkBody_x16, mkBody_midRanks, mkBody_termRank] at h
    exact h
  · norm_num
  · exact le_rfl

/-- Convenient bridge from `bodyCoveredGT` to `segSliceGridOk` on any uncovered segment `[s0, s0 + kMid)`. -/
theorem bodyCoveredGT_imp_segSliceGridOk {q : Nat} (pf : Fin q → HMsgBody) (tg : HMsgBody)
    (seg : GridSeg) (hleaf_eq : seg.hasLeaf = true → seg.s0 + seg.kMid = 16)
    (hcov : bodyCoveredGT (List.ofFn pf) tg)
    (huncl : ∀ (s : Nat) (hs : s < R_MID) (hs1 : s + 1 < R_MID) (blk : Fin 64),
      seg.s0 ≤ s → s < seg.s0 + seg.kMid → ¬ ClosedBlock (List.ofFn pf) ⟨s + 1, hs1⟩ blk) :
    segSliceGridOk seg.s0 seg.kMid seg.hasLeaf seg.hs2 seg.hsk
      (pathToDigits tg.path53).1 (fun _ => (pathToDigits tg.path53).2)
      (fun s => tg.midRanks s) (fun _ => tg.termRank)
      (fun ki => (pathToDigits (pf ki.2).path53).1 ki.1)
      (fun i => (pathToDigits (pf i).path53).2)
      (fun s i => (pf i).midRanks s) (fun i => (pf i).termRank) := by
  exact bodyCoveredGT_imp_sliceDirectOk pf tg seg.hasLeaf seg.s0 seg.kMid seg.hs2 seg.hsk hleaf_eq hcov huncl

/-! ### 2. `BarSpec`: Bundled Pairwise-Disjoint Witness Bar Families -/

/-- A family of `m` pairwise-disjoint 3-cell vertical witness bars on `Fin 17 × Fin q`. -/
structure BarSpec (q m : Nat) where
  r : Fin m → Fin R_MID
  hr : ∀ a, 1 ≤ (r a).val
  wi : Fin m → Fin q
  blk : Fin m → Fin 64
  lf : Fin m → Fin 8
  hdisj : ∀ a b : Fin m, a ≠ b → Disjoint (hit3Bar (r a) (hr a) (wi a)) (hit3Bar (r b) (hr b) (wi b))
  hleaf_inj : ∀ a b : Fin m, r a = r b → blk a = blk b → lf a = lf b → a = b

/-- Predicate that grid `g` satisfies all `m` bars of `bs`. -/
def BarSpec.hit {q m : Nat} (bs : BarSpec q m) (g : Fin 17 × Fin q → Fin 8) : Prop :=
  ∀ a : Fin m, Hit3Grid g (bs.r a) (bs.hr a) (bs.wi a) (bs.blk a) (bs.lf a)

instance {q m : Nat} (bs : BarSpec q m) (g : Fin 17 × Fin q → Fin 8) : Decidable (bs.hit g) := by
  unfold BarSpec.hit; infer_instance

/-- Exact probability of a single `BarSpec q m` on `avgPi (Fin 17 × Fin q) (Fin 8)` is `(512^m)⁻¹`! -/
theorem avgPi_barSpec_hit {q m : Nat} (bs : BarSpec q m) :
    avgPi (Fin 17 × Fin q) (Fin 8) (fun g => if bs.hit g then (1 : ℚ) else 0) = ((512 : ℚ) ^ m)⁻¹ :=
  avgPi_grid_pin_bars_one bs.r bs.hr bs.wi bs.blk bs.lf bs.hdisj

/-- Union bound over ANY finite index set `S : Finset α` of `BarSpec q m`:
    `Pr[∃ x ∈ S, (spec x).hit g] ≤ S.card * (512^m)⁻¹`! -/
theorem avgPi_exists_barSpec_le {q m : Nat} {α : Type*} (S : Finset α) (spec : α → BarSpec q m) :
    avgPi (Fin 17 × Fin q) (Fin 8) (fun g => if ∃ x ∈ S, (spec x).hit g then (1 : ℚ) else 0) ≤
      (S.card : ℚ) * ((512 : ℚ) ^ m)⁻¹ := by
  classical
  have hpt : ∀ g : Fin 17 × Fin q → Fin 8,
      (if ∃ x ∈ S, (spec x).hit g then (1 : ℚ) else 0) ≤
      ∑ x ∈ S, if (spec x).hit g then (1 : ℚ) else 0 := fun g => by
    split_ifs with h
    · obtain ⟨x0, hx0, hhit⟩ := h
      calc (1 : ℚ) = if (spec x0).hit g then 1 else 0 := (if_pos hhit).symm
        _ ≤ ∑ x ∈ S, if (spec x).hit g then (1 : ℚ) else 0 :=
            Finset.single_le_sum (f := fun x => if (spec x).hit g then (1 : ℚ) else 0) (fun x _ => by split_ifs <;> norm_num) hx0
    · exact Finset.sum_nonneg fun x _ => by split_ifs <;> norm_num
  calc avgPi (Fin 17 × Fin q) (Fin 8) (fun g => if ∃ x ∈ S, (spec x).hit g then (1 : ℚ) else 0)
      ≤ avgPi (Fin 17 × Fin q) (Fin 8) (fun g => ∑ x ∈ S, if (spec x).hit g then (1 : ℚ) else 0) :=
        avgPi_mono hpt
    _ = ∑ x ∈ S, avgPi (Fin 17 × Fin q) (Fin 8) (fun g => if (spec x).hit g then (1 : ℚ) else 0) := by
        simp_rw [avgPi_eq_sum]; rw [Finset.sum_comm, Finset.mul_sum]
    _ = ∑ _x ∈ S, ((512 : ℚ) ^ m)⁻¹ := Finset.sum_congr rfl fun x _ => avgPi_barSpec_hit (spec x)
    _ = (S.card : ℚ) * ((512 : ℚ) ^ m)⁻¹ := by rw [Finset.sum_const, nsmul_eq_mul]

open Classical in
/-- Union bound over ANY finite index set `S : Finset α` of `(BarSpec q m, nt, segs)` tuples:
    if every `x ∈ S` has `exactTop1D q (nt x) * ((segs x).map (GridSeg.bound q)).prod ≤ W`,
    then `Pr[∃ x ∈ S, (spec x).hit ∧ topSliceOk (nt x) ∧ ∀ seg ∈ segs x, segSliceGridOk seg] ≤ S.card * (512^m)⁻¹ * W`! -/
theorem avg_body_exists_barSpec_segs_le {q m : Nat} {α : Type*} (S : Finset α)
    (spec : α → BarSpec q m)
    (nt : α → Nat) (hnt : ∀ x ∈ S, nt x ≤ 15)
    (htop_bars : ∀ x ∈ S, nt x ≠ 0 → ∀ a : Fin m, nt x + 2 ≤ ((spec x).r a).val)
    (segs : α → List GridSeg)
    (htop_segs : ∀ x ∈ S, nt x ≠ 0 → ∀ seg ∈ segs x, nt x + 3 ≤ seg.s0)
    (hseg_disj : ∀ x ∈ S, (segs x).Pairwise fun s1 s2 => s1.s0 + s1.kMid + 3 ≤ s2.s0)
    (hseg_leaf : ∀ x ∈ S, ∀ seg ∈ segs x, seg.hasLeaf = true → ∀ seg' ∈ segs x, seg' ≠ seg → seg'.hasLeaf = false)
    (hseg_ok : ∀ x ∈ S, ∀ seg ∈ segs x, seg.okForBars (spec x).r (spec x).blk)
    (W : ℚ)
    (hW : ∀ x ∈ S, exactTop1D q (nt x) * ((segs x).map (GridSeg.bound q)).prod ≤ W) :
    avgPi (Fin 17) (Fin 8) (fun td =>
      avgPi Unit (Fin 4) (fun tx =>
        avgPi (Fin 16) (Fin 40) (fun tmr =>
          avgPi Unit (Fin 60) (fun ttr =>
            avgPi (Fin 17 × Fin q) (Fin 8) (fun g =>
              avgPi (Fin q) (Fin 4) (fun px =>
                avgPi (Fin 16) (Fin q → Fin 40) (fun pmr =>
                  avgPi (Fin q) (Fin 60) (fun ptr =>
                    if ∃ x, ∃ hx : x ∈ S, (spec x).hit g ∧
                        topSliceOk (nt x) (hnt x hx) (fun j => td ⟨j.val, by have := hnt x hx; omega⟩)
                          (fun j => tmr ⟨j.val, by have := hnt x hx; omega⟩)
                          (fun j i => g (⟨j.val, by have := hnt x hx; omega⟩, i))
                          (fun j => pmr ⟨j.val, by have := hnt x hx; omega⟩) ∧
                        (∀ seg ∈ segs x, segSliceGridOk seg.s0 seg.kMid seg.hasLeaf seg.hs2 seg.hsk td tx tmr ttr g px pmr ptr)
                    then (1 : ℚ) else 0)))))))) ≤
    (S.card : ℚ) * ((512 : ℚ) ^ m)⁻¹ * W := by
  classical
  have havg_sum : ∀ {ι γ : Type} [Fintype ι] [Fintype γ] [Nonempty γ] (T : Finset α) (f : α → (ι → γ) → ℚ),
      avgPi ι γ (fun u => ∑ x ∈ T, f x u) = ∑ x ∈ T, avgPi ι γ (fun u => f x u) := by
    intro ι γ _ _ _ T f; unfold avgPi; rw [Finset.sum_comm, Finset.mul_sum]
  let P : α → (Fin 17 → Fin 8) → (Unit → Fin 4) → (Fin 16 → Fin 40) → (Unit → Fin 60) →
      (Fin 17 × Fin q → Fin 8) → (Fin q → Fin 4) → (Fin 16 → Fin q → Fin 40) → (Fin q → Fin 60) → ℚ :=
    fun x td tx tmr ttr g px pmr ptr =>
      if h : x ∈ S then
        if (spec x).hit g ∧
           topSliceOk (nt x) (hnt x h) (fun j => td ⟨j.val, by have := hnt x h; omega⟩)
             (fun j => tmr ⟨j.val, by have := hnt x h; omega⟩)
             (fun j i => g (⟨j.val, by have := hnt x h; omega⟩, i))
             (fun j => pmr ⟨j.val, by have := hnt x h; omega⟩) ∧
           (∀ seg ∈ segs x, segSliceGridOk seg.s0 seg.kMid seg.hasLeaf seg.hs2 seg.hsk td tx tmr ttr g px pmr ptr)
        then 1 else 0
      else 0
  have hpt : ∀ td tx tmr ttr g px pmr ptr,
      (if ∃ x, ∃ hx : x ∈ S, (spec x).hit g ∧
          topSliceOk (nt x) (hnt x hx) (fun j => td ⟨j.val, by have := hnt x hx; omega⟩)
            (fun j => tmr ⟨j.val, by have := hnt x hx; omega⟩)
            (fun j i => g (⟨j.val, by have := hnt x hx; omega⟩, i))
            (fun j => pmr ⟨j.val, by have := hnt x hx; omega⟩) ∧
          (∀ seg ∈ segs x, segSliceGridOk seg.s0 seg.kMid seg.hasLeaf seg.hs2 seg.hsk td tx tmr ttr g px pmr ptr)
       then (1 : ℚ) else 0) ≤
      ∑ x ∈ S, P x td tx tmr ttr g px pmr ptr := by
    intro td tx tmr ttr g px pmr ptr
    split_ifs with hex
    · obtain ⟨x0, hx0, hprop⟩ := hex
      calc (1 : ℚ) = P x0 td tx tmr ttr g px pmr ptr := by dsimp only [P]; rw [dif_pos hx0, if_pos hprop]
        _ ≤ ∑ x ∈ S, P x td tx tmr ttr g px pmr ptr :=
            Finset.single_le_sum (f := fun x => P x td tx tmr ttr g px pmr ptr) (fun x _ => by dsimp only [P]; split_ifs <;> norm_num) hx0
    · exact Finset.sum_nonneg fun x _ => by dsimp only [P]; split_ifs <;> norm_num
  have hle := avgPi_mono fun td => avgPi_mono fun tx => avgPi_mono fun tmr => avgPi_mono fun ttr =>
    avgPi_mono fun g => avgPi_mono fun px => avgPi_mono fun pmr => avgPi_mono fun ptr => hpt td tx tmr ttr g px pmr ptr
  refine hle.trans ?_
  simp_rw [havg_sum]
  calc ∑ x ∈ S, avgPi (Fin 17) (Fin 8) (fun td => avgPi Unit (Fin 4) (fun tx =>
        avgPi (Fin 16) (Fin 40) (fun tmr => avgPi Unit (Fin 60) (fun ttr =>
          avgPi (Fin 17 × Fin q) (Fin 8) (fun g => avgPi (Fin q) (Fin 4) (fun px =>
            avgPi (Fin 16) (Fin q → Fin 40) (fun pmr => avgPi (Fin q) (Fin 60) (fun ptr =>
              P x td tx tmr ttr g px pmr ptr))))))))
      ≤ ∑ _x ∈ S, (((512 : ℚ) ^ m)⁻¹ * W) := by
        refine Finset.sum_le_sum fun x hx => ?_
        have hPx : ∀ td tx tmr ttr g px pmr ptr, P x td tx tmr ttr g px pmr ptr =
            if (spec x).hit g ∧
               topSliceOk (nt x) (hnt x hx) (fun j => td ⟨j.val, by have := hnt x hx; omega⟩)
                 (fun j => tmr ⟨j.val, by have := hnt x hx; omega⟩)
                 (fun j i => g (⟨j.val, by have := hnt x hx; omega⟩, i))
                 (fun j => pmr ⟨j.val, by have := hnt x hx; omega⟩) ∧
               (∀ seg ∈ segs x, segSliceGridOk seg.s0 seg.kMid seg.hasLeaf seg.hs2 seg.hsk td tx tmr ttr g px pmr ptr)
            then (1 : ℚ) else 0 := fun _ _ _ _ _ _ _ _ => dif_pos hx
        simp_rw [hPx]
        have h1 := avg_body_bars_segs_le (spec x).r (spec x).hr (spec x).wi (spec x).blk (spec x).lf
          (spec x).hdisj (spec x).hleaf_inj (nt x) (hnt x hx) (htop_bars x hx) (segs x)
          (htop_segs x hx) (hseg_disj x hx) (hseg_leaf x hx) (hseg_ok x hx)
        refine h1.trans ?_
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (hW x hx) (by positivity)
    _ = (S.card : ℚ) * ((512 : ℚ) ^ m)⁻¹ * W := by rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]

/-- Disjointness of two `hit3Bar`s when either `wi1 ≠ wi2` or `|r1 - r2| ≥ 3`. -/
theorem hit3Bar_disjoint_of_ne_or_far {q : Nat} {r1 r2 : Fin R_MID} {hr1 : 1 ≤ r1.val} {hr2 : 1 ≤ r2.val}
    {i1 i2 : Fin q} (h : i1 ≠ i2 ∨ r1.val + 3 ≤ r2.val ∨ r2.val + 3 ≤ r1.val) :
    Disjoint (hit3Bar r1 hr1 i1) (hit3Bar r2 hr2 i2) :=
  hit3Bar_disjoint h

/-- Concatenate two `BarSpec`s whose cross-pairs are mutually disjoint and leaf-injective. -/
def BarSpec.append {q m1 m2 : Nat} (b1 : BarSpec q m1) (b2 : BarSpec q m2)
    (hcross : ∀ a : Fin m1, ∀ b : Fin m2,
      b1.wi a ≠ b2.wi b ∨ (b1.r a).val + 3 ≤ (b2.r b).val ∨ (b2.r b).val + 3 ≤ (b1.r a).val)
    (hcross_leaf : ∀ a : Fin m1, ∀ b : Fin m2, b1.r a = b2.r b → b1.blk a = b2.blk b → b1.lf a ≠ b2.lf b) :
    BarSpec q (m1 + m2) where
  r := Fin.append b1.r b2.r
  hr := fun a => Fin.addCases (fun i => by simp only [Fin.append_left]; exact b1.hr i)
    (fun i => by simp only [Fin.append_right]; exact b2.hr i) a
  wi := Fin.append b1.wi b2.wi
  blk := Fin.append b1.blk b2.blk
  lf := Fin.append b1.lf b2.lf
  hdisj := fun a b hab => by
    revert hab
    refine Fin.addCases (fun a1 => Fin.addCases (fun b1' hab => ?_) (fun b2' _ => ?_) b)
      (fun a2 => Fin.addCases (fun b1' _ => ?_) (fun b2' hab => ?_) b) a
    · simp only [Fin.append_left]
      exact b1.hdisj a1 b1' (fun h => hab (congrArg (Fin.castAdd m2) h))
    · simp only [Fin.append_left, Fin.append_right]
      exact hit3Bar_disjoint_of_ne_or_far (hcross a1 b2')
    · simp only [Fin.append_left, Fin.append_right]
      exact (hit3Bar_disjoint_of_ne_or_far (hcross b1' a2)).symm
    · simp only [Fin.append_right]
      exact b2.hdisj a2 b2' (fun h => hab (congrArg (Fin.natAdd m1) h))
  hleaf_inj := fun a b hr hblk hlf => by
    revert hr hblk hlf
    refine Fin.addCases (fun a1 => Fin.addCases (fun b1' => ?_) (fun b2' => ?_) b)
      (fun a2 => Fin.addCases (fun b1' => ?_) (fun b2' => ?_) b) a
    · simp only [Fin.append_left]; intro hr hblk hlf; rw [b1.hleaf_inj a1 b1' hr hblk hlf]
    · simp only [Fin.append_left, Fin.append_right]; intro hr hblk hlf
      exact absurd hlf (hcross_leaf a1 b2' hr hblk)
    · simp only [Fin.append_left, Fin.append_right]; intro hr hblk hlf
      exact absurd hlf.symm (hcross_leaf b1' a2 hr.symm hblk.symm)
    · simp only [Fin.append_right]; intro hr hblk hlf; rw [b2.hleaf_inj a2 b2' hr hblk hlf]

theorem BarSpec.hit_append {q m1 m2 : Nat} (b1 : BarSpec q m1) (b2 : BarSpec q m2)
    (hcross : ∀ a : Fin m1, ∀ b : Fin m2,
      b1.wi a ≠ b2.wi b ∨ (b1.r a).val + 3 ≤ (b2.r b).val ∨ (b2.r b).val + 3 ≤ (b1.r a).val)
    (hcross_leaf : ∀ a : Fin m1, ∀ b : Fin m2, b1.r a = b2.r b → b1.blk a = b2.blk b → b1.lf a ≠ b2.lf b)
    (g : Fin 17 × Fin q → Fin 8) :
    (b1.append b2 hcross hcross_leaf).hit g ↔ b1.hit g ∧ b2.hit g := by
  constructor
  · intro h
    exact ⟨fun a => by simpa [BarSpec.append] using h (Fin.castAdd m2 a),
           fun b => by simpa [BarSpec.append] using h (Fin.natAdd m1 b)⟩
  · rintro ⟨h1, h2⟩ a
    exact Fin.addCases (fun a1 => by simpa [BarSpec.append] using h1 a1)
      (fun a2 => by simpa [BarSpec.append] using h2 a2) a

/-- Single-row `BarSpec` from an injective list of `(blk, lf)` targets and injective priors `w : Fin m ↪ S`. -/
def BarSpec.singleRow {q m : Nat} (r0 : Fin R_MID) (hr0 : 1 ≤ r0.val)
    (T : Fin m ↪ Fin 64 × Fin 8) (w : Fin m ↪ Fin q) : BarSpec q m where
  r := fun _ => r0
  hr := fun _ => hr0
  wi := fun a => w a
  blk := fun a => (T a).1
  lf := fun a => (T a).2
  hdisj := fun a b hab => hit3Bar_disjoint_of_ne_or_far (Or.inl (w.injective.ne hab))
  hleaf_inj := fun a b _ hblk hlf => T.injective (Prod.ext hblk hlf)

/-! ### 3. Exact Cardinality & `q ≤ 84` Non-Saturation Helpers -/

theorem card_embedding_sdiff {q : Nat} (W : Finset (Fin q)) (k : Nat) :
    Fintype.card (Fin k ↪ ↥(Finset.univ \ W : Finset (Fin q))) =
      ∏ i ∈ Finset.range k, (q - W.card - i) := by
  rw [card_embedding_fin (Finset.univ \ W) k]
  have hc : (Finset.univ \ W : Finset (Fin q)).card = q - W.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ W), Finset.card_univ, Fintype.card_fin]
  rw [hc]

theorem card_powersetCard_fin (n k : Nat) :
    (Finset.powersetCard k (Finset.univ : Finset (Fin n))).card = Nat.choose n k := by
  rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Falling-power product divided by `512^k` equals `exactFallPow q k 9` whenever `1 ≤ k ≤ q ≤ 512`. -/
theorem fallPow_div_eq_exactFallPow {q k : Nat} (hk : 1 ≤ k) (hkq : k ≤ q) (hq : q ≤ 512) :
    (∏ i ∈ Finset.range k, ((q - i : Nat) : ℚ)) / (512 : ℚ) ^ k = exactFallPow q k 9 := by
  unfold exactFallPow
  rw [if_neg (by omega), if_neg (by omega), show (2 ^ 9 : ℚ) = 512 by norm_num]
  symm
  refine min_eq_right ?_
  rw [div_le_one (by positivity)]
  calc (∏ i ∈ Finset.range k, ((q - i : Nat) : ℚ))
      ≤ ∏ _i ∈ Finset.range k, (512 : ℚ) := by
        refine Finset.prod_le_prod (fun i _ => by positivity) fun i _ => ?_
        exact_mod_cast (show q - i ≤ 512 by omega)
    _ = (512 : ℚ) ^ k := by rw [Finset.prod_const, Finset.card_range]

/-- Falling-power product times `(512^k)⁻¹` is ALWAYS `≤ exactFallPow q k 9` (even if `q < k`, where product is `0`)! -/
theorem fallPow_mul_inv_le_exactFallPow {q k : Nat} (hk : 1 ≤ k) (hq : q ≤ 512) :
    (∏ i ∈ Finset.range k, ((q - i : Nat) : ℚ)) * ((512 : ℚ) ^ k)⁻¹ ≤ exactFallPow q k 9 := by
  by_cases hkq : k ≤ q
  · rw [← div_eq_mul_inv, fallPow_div_eq_exactFallPow hk hkq hq]
  · have hlt : q < k := by omega
    have hz : (∏ i ∈ Finset.range k, ((q - i : Nat) : ℚ)) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_range.mpr hlt) ?_
      simp
    rw [hz, zero_mul]
    exact exactFallPow_nonneg q k 9

/-- Upper bound `exactFallPow q k 9 ≤ (q / 512)^k` for proving `c * exactFallPow q k 9 ≤ 1` when `q ≤ 84`. -/
theorem exactFallPow_le_pow_div {q k : Nat} :
    exactFallPow q k 9 ≤ ((q : ℚ) / 512) ^ k := by
  unfold exactFallPow
  split_ifs with hk hlt
  · subst hk; simp
  · positivity
  · refine (min_le_right _ _).trans ?_
    rw [show (2 ^ 9 : ℚ) = 512 by norm_num, div_pow]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    calc (∏ i ∈ Finset.range k, ((q - i : Nat) : ℚ))
        ≤ ∏ _i ∈ Finset.range k, (q : ℚ) := Finset.prod_le_prod (fun _ _ => by positivity) fun i _ => by
          exact_mod_cast Nat.sub_le q i
      _ = (q : ℚ) ^ k := by rw [Finset.prod_const, Finset.card_range]

theorem qMulNat_eq_mul_of_le_one {c : Nat} {x : ℚ} (h : (c : ℚ) * x ≤ 1) :
    qMulNat c x = (c : ℚ) * x :=
  min_eq_right h

theorem qAdd_eq_add_of_le_one {a b : ℚ} (h : a + b ≤ 1) :
    qAdd a b = a + b :=
  min_eq_right h

/-- Monotonicity of `c * exactFallPow q k 9` in `q` for fast `q ≤ 84` `≤ 1` checks! -/
theorem mul_exactFallPow_le_of_q_le {c q qMax k : Nat} (hq : q ≤ qMax)
    (hbound : (c : ℚ) * ((qMax : ℚ) / 512) ^ k ≤ 1) :
    (c : ℚ) * exactFallPow q k 9 ≤ 1 := by
  calc (c : ℚ) * exactFallPow q k 9
      ≤ (c : ℚ) * ((q : ℚ) / 512) ^ k := mul_le_mul_of_nonneg_left exactFallPow_le_pow_div (by positivity)
    _ ≤ (c : ℚ) * ((qMax : ℚ) / 512) ^ k := by
        refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ k) (by positivity)
        exact div_le_div_of_nonneg_right (by exact_mod_cast hq) (by norm_num)
    _ ≤ 1 := hbound

/-! ### 4. Direct-Hit Extraction From `ClosedBlock` -/

/-- Child block at row `r + 1` of `(blk, lf)` is `(blk % 8) * 8 + lf`. -/
def childBlk (blk : Fin 64) (lf : Fin 8) : Fin 64 :=
  ⟨(blk.val % 8) * 8 + lf.val, by omega⟩

/-- Set of leaves `lf : Fin 8` of `blk` whose child block lies in `C`. -/
def childLeaves (blk : Fin 64) (C : Finset (Fin 64)) : Finset (Fin 8) :=
  Finset.univ.filter fun lf => childBlk blk lf ∈ C

theorem card_childLeaves_le (blk : Fin 64) (C : Finset (Fin 64)) :
    (childLeaves blk C).card ≤ C.card := by
  have hinj : Set.InjOn (childBlk blk) (childLeaves blk C : Set (Fin 8)) := by
    intro a _ b _ h
    have hv := congrArg Fin.val h
    dsimp [childBlk] at hv
    exact Fin.ext (by omega)
  calc (childLeaves blk C).card
      = ((childLeaves blk C).image (childBlk blk)).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ C.card := Finset.card_le_card (Finset.image_subset_iff.mpr fun lf hlf => (Finset.mem_filter.mp hlf).2)

/-- Every leaf `lf ∉ childLeaves blk (closedBlocksAt P (r+1))` of a closed block `(r, blk)` is directly hit! -/
theorem closedBlock_direct_of_not_child {q : Nat} (pf : Fin q → HMsgBody)
    (r : Fin R_MID) (blk : Fin 64) (hcl : ClosedBlock (List.ofFn pf) r blk)
    (lf : Fin 8)
    (hnc : ∀ hr1 : r.val + 1 < R_MID, ¬ ClosedBlock (List.ofFn pf) ⟨r.val + 1, hr1⟩ (childBlk blk lf)) :
    ∃ i : Fin q, Hit3 (fun j => (pathToDigits (pf j).path53).1) i r hcl.1 blk lf := by
  rcases closedBlock_direct_or_child pf r blk hcl lf with hdir | ⟨hr1, hch⟩
  · exact hdir
  · exact absurd hch (hnc hr1)

/-- If `blk` is closed at `r`, and `L ⊆ Fin 8` has NO leaf whose child is closed at `r + 1`,
    then every `lf ∈ L` has a direct witness `i : Fin q`, and witnesses for distinct `(blk, lf)` at row `r`
    are pairwise distinct (`hit3_inj_same_row`)! -/
theorem closedBlocks_direct_embedding {q m : Nat} (pf : Fin q → HMsgBody)
    (r : Fin R_MID) (hr : 1 ≤ r.val)
    (T : Fin m ↪ Fin 64 × Fin 8)
    (hdir : ∀ a : Fin m, ∃ i : Fin q, Hit3 (fun j => (pathToDigits (pf j).path53).1) i r hr (T a).1 (T a).2) :
    ∃ w : Fin m ↪ Fin q, ∀ a : Fin m,
      Hit3 (fun j => (pathToDigits (pf j).path53).1) (w a) r hr (T a).1 (T a).2 := by
  classical
  let f : Fin m → Fin q := fun a => (hdir a).choose
  have hf : ∀ a, Hit3 (fun j => (pathToDigits (pf j).path53).1) (f a) r hr (T a).1 (T a).2 :=
    fun a => (hdir a).choose_spec
  have hinj : Function.Injective f := by
    intro a b hab
    have h := hit3_inj_same_row (hf a) (hab ▸ hf b)
    exact T.injective (Prod.ext h.1 h.2)
  exact ⟨⟨f, hinj⟩, hf⟩

/-- If `w : Fin m ↪ Fin q` witnesses `(r, T a)` directly, and `w_top` is a set of priors witnessing blocks
    `C` at `r + 1` where NO `(T a)` has `childBlk (T a).1 (T a).2 ∈ C`, then `w a ∉ range w_top`! -/
theorem direct_witness_disjoint_from_row_above {q : Nat} {pd : Fin q → Fin 17 → Fin 8}
    {r : Fin R_MID} {hr : 1 ≤ r.val} {hr1 : r.val + 1 < R_MID}
    {i : Fin q} {blk blk' : Fin 64} {lf lf' : Fin 8}
    (h1 : Hit3 pd i r hr blk lf)
    (h2 : Hit3 pd i ⟨r.val + 1, hr1⟩ (by dsimp; omega) blk' lf') :
    childBlk blk lf = blk' := by
  have h := hit3_adj1_forces_child h1 h2
  exact Fin.ext h.symm

/-- Converting `Hit3 (fun j => (pathToDigits (pf j).path53).1) i r hr blk lf` to `Hit3Grid` is `rfl`! -/
theorem hit3_iff_hit3Grid {q : Nat} (pd : Fin q → Fin 17 → Fin 8) (i : Fin q)
    (r : Fin R_MID) (hr : 1 ≤ r.val) (blk : Fin 64) (lf : Fin 8) :
    Hit3 pd i r hr blk lf ↔ Hit3Grid (fun ki => pd ki.2 ki.1) r hr i blk lf :=
  Iff.rfl

/-- Exact count of `Fin k ↪ S` as `∏ i < k, (S.card - i)` in `ℚ`. -/
theorem card_embedding_fin_rat {α : Type*} [DecidableEq α] (S : Finset α) (k : Nat) :
    (Fintype.card (Fin k ↪ S) : ℚ) = ∏ i ∈ Finset.range k, ((S.card - i : Nat) : ℚ) := by
  rw [card_embedding_fin, Nat.cast_prod]

/-- Pure `Finset` helper: given a `Finset α` of cardinality `≥ k`, extract a `k`-element `Finset` subset in `powersetCard k S`. -/
theorem exists_subset_card {α : Type*} [DecidableEq α] {S : Finset α} {k : Nat} (hk : k ≤ S.card) :
    ∃ T ∈ S.powersetCard k, T ⊆ S ∧ T.card = k := by
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hk
  exact ⟨T, Finset.mem_powersetCard.mpr ⟨hTsub, hTcard⟩, hTsub, hTcard⟩

/-- Deterministic enumeration `Fin s.card ↪ α` of any `Finset α` (`s.orderIsoOfFin` / `Finset.equivFin`). -/
noncomputable def finsetEmb {α : Type*} (s : Finset α) : Fin s.card ↪ α :=
  (s.equivFin.symm.toEmbedding).trans (Function.Embedding.subtype _)

theorem finsetEmb_mem {α : Type*} (s : Finset α) (j : Fin s.card) : finsetEmb s j ∈ s :=
  (s.equivFin.symm j).2

/-! ### 5. Extra Pinned Cells Disjoint From `P_W`, `top`, and `segs` (For `fBoth` 2-Cell Factor `1/64`) -/

/-- Exact probability of pinning a `Finset` `E` of cells on `Fin 17 × Fin q` to fixed values `vals : E → Fin 8` is `(8^E.card)⁻¹`. -/
theorem avgPi_pin_cells {q : Nat} (E : Finset (Fin 17 × Fin q)) (vals : E → Fin 8)
    [∀ gE : E → Fin 8, Decidable (gE = vals)] :
    avgPi E (Fin 8) (fun gE => if gE = vals then (1 : ℚ) else 0) = ((8 : ℚ) ^ E.card)⁻¹ := by
  rw [avgPi_ite_eq]
  simp only [Fintype.card_fin, Fintype.card_coe, Nat.cast_ofNat, mul_one]

/-- Exact probability of `bs.hit g ∧ (∀ c : E, g c.1 = vals c)` when `E` is disjoint from `P_W(bs)` is `(512^m)⁻¹ * (8^E.card)⁻¹`! -/
theorem avgPi_barSpec_extra_hit {q m : Nat} (bs : BarSpec q m)
    (E : Finset (Fin 17 × Fin q)) (vals : E → Fin 8)
    (hE_disj : Disjoint E (Finset.univ.biUnion fun a : Fin m => hit3Bar (bs.r a) (bs.hr a) (bs.wi a))) :
    avgPi (Fin 17 × Fin q) (Fin 8) (fun g => if bs.hit g ∧ ∀ c : E, g c.1 = vals c then (1 : ℚ) else 0) =
      ((512 : ℚ) ^ m)⁻¹ * ((8 : ℚ) ^ E.card)⁻¹ := by
  classical
  set P_W := Finset.univ.biUnion fun a : Fin m => hit3Bar (bs.r a) (bs.hr a) (bs.wi a)
  have hnotE : ∀ a : Fin m, ∀ c ∈ hit3Bar (bs.r a) (bs.hr a) (bs.wi a), c ∉ E := fun a c hc hE =>
    Finset.disjoint_left.mp hE_disj hE (Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, hc⟩)
  let f1 : (E → Fin 8) → ℚ := fun gE => if gE = vals then 1 else 0
  let f2 : (↥(Finset.univ \ E : Finset (Fin 17 × Fin q)) → Fin 8) → ℚ := fun gC =>
    if bs.hit (fun ki => if h : ki ∈ Finset.univ \ E then gC ⟨ki, h⟩ else 0) then 1 else 0
  have hpt : ∀ g : Fin 17 × Fin q → Fin 8,
      (if bs.hit g ∧ ∀ c : E, g c.1 = vals c then (1 : ℚ) else 0) =
      f1 (fun c => g c.1) * f2 (fun c => g c.1) := by
    intro g
    have hhit_iff : bs.hit g ↔ bs.hit (fun ki => if h : ki ∈ Finset.univ \ E then g ki else 0) := by
      refine forall_congr' fun a => ?_
      have h0 : (⟨(bs.r a).val - 1, by have := (bs.r a).isLt; unfold R_MID at *; omega⟩, bs.wi a) ∈ Finset.univ \ E :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnotE a _ (by simp [hit3Bar])⟩
      have h1 : (⟨(bs.r a).val, by have := (bs.r a).isLt; unfold R_MID at *; omega⟩, bs.wi a) ∈ Finset.univ \ E :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnotE a _ (by simp [hit3Bar])⟩
      have h2 : (⟨(bs.r a).val + 1, by have := (bs.r a).isLt; unfold R_MID at *; omega⟩, bs.wi a) ∈ Finset.univ \ E :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnotE a _ (by simp [hit3Bar])⟩
      unfold Hit3Grid; simp only [dif_pos h0, dif_pos h1, dif_pos h2]
    have hval_iff : (∀ c : E, g c.1 = vals c) ↔ (fun c : E => g c.1) = vals := funext_iff.symm
    dsimp only [f1, f2]
    by_cases h1 : (fun c : E => g c.1) = vals <;> by_cases h2 : bs.hit (fun ki => if h : ki ∈ Finset.univ \ E then g ki else 0)
    · rw [if_pos ⟨hhit_iff.mpr h2, hval_iff.mpr h1⟩, if_pos h1, if_pos h2, mul_one]
    · rw [if_neg (fun h => h2 (hhit_iff.mp h.1)), if_pos h1, if_neg h2, mul_zero]
    · rw [if_neg (fun h => h1 (hval_iff.mp h.2)), if_neg h1, if_pos h2, zero_mul]
    · rw [if_neg (fun h => h1 (hval_iff.mp h.2)), if_neg h1, if_neg h2, zero_mul]
  simp_rw [hpt]
  rw [avgPi_prod (disjoint_sdiff_self_right : Disjoint E (Finset.univ \ E)), avgPi_pin_cells]
  have h2_eq : avgPi ↥(Finset.univ \ E : Finset (Fin 17 × Fin q)) (Fin 8) f2 =
      avgPi (Fin 17 × Fin q) (Fin 8) (fun g => if bs.hit g then (1 : ℚ) else 0) := by
    rw [← avgPi_restrict (Finset.univ \ E : Finset (Fin 17 × Fin q)) f2]
    refine avgPi_congr fun g => if_congr ?_ rfl rfl
    refine forall_congr' fun a => ?_
    have h0 : (⟨(bs.r a).val - 1, by have := (bs.r a).isLt; unfold R_MID at *; omega⟩, bs.wi a) ∈ Finset.univ \ E :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnotE a _ (by simp [hit3Bar])⟩
    have h1 : (⟨(bs.r a).val, by have := (bs.r a).isLt; unfold R_MID at *; omega⟩, bs.wi a) ∈ Finset.univ \ E :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnotE a _ (by simp [hit3Bar])⟩
    have h2 : (⟨(bs.r a).val + 1, by have := (bs.r a).isLt; unfold R_MID at *; omega⟩, bs.wi a) ∈ Finset.univ \ E :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnotE a _ (by simp [hit3Bar])⟩
    unfold Hit3Grid; simp only [dif_pos h0, dif_pos h1, dif_pos h2]
  rw [h2_eq, avgPi_barSpec_hit, mul_comm]

/-- Extension of `avg_body_bars_segs_le` with an extra pinned cell set `E` disjoint from `P_W`, `top`, and `segs`:
    adds an independent `((8 : ℚ) ^ E.card)⁻¹` factor! -/
theorem avg_body_bars_extra_segs_le {q m : Nat} (bs : BarSpec q m)
    (E : Finset (Fin 17 × Fin q)) (vals : E → Fin 8)
    (hE_disj_PW : Disjoint E (Finset.univ.biUnion fun a : Fin m => hit3Bar (bs.r a) (bs.hr a) (bs.wi a)))
    (nt : Nat) (hnt : nt ≤ 15)
    (htop_bars : nt ≠ 0 → ∀ a : Fin m, nt + 2 ≤ (bs.r a).val)
    (hE_disj_top : nt ≠ 0 → ∀ c ∈ E, nt + 1 ≤ c.1.val)
    (segs : List GridSeg)
    (htop_segs : nt ≠ 0 → ∀ seg ∈ segs, nt + 3 ≤ seg.s0)
    (hseg_disj : segs.Pairwise fun s1 s2 => s1.s0 + s1.kMid + 3 ≤ s2.s0)
    (hseg_leaf : ∀ seg ∈ segs, seg.hasLeaf = true → ∀ seg' ∈ segs, seg' ≠ seg → seg'.hasLeaf = false)
    (hseg_ok : ∀ seg ∈ segs, seg.okForBars bs.r bs.blk)
    (hE_disj_segs : ∀ seg ∈ segs, ∀ c ∈ E, c ∉ seg.cells q) :
    avgPi (Fin 17) (Fin 8) (fun td =>
      avgPi Unit (Fin 4) (fun tx =>
        avgPi (Fin 16) (Fin 40) (fun tmr =>
          avgPi Unit (Fin 60) (fun ttr =>
            avgPi (Fin 17 × Fin q) (Fin 8) (fun g =>
              avgPi (Fin q) (Fin 4) (fun px =>
                avgPi (Fin 16) (Fin q → Fin 40) (fun pmr =>
                  avgPi (Fin q) (Fin 60) (fun ptr =>
                    if bs.hit g ∧ (∀ c : E, g c.1 = vals c) ∧
                       topSliceOk nt hnt (fun j => td ⟨j.val, by omega⟩) (fun j => tmr ⟨j.val, by omega⟩)
                         (fun j i => g (⟨j.val, by omega⟩, i)) (fun j => pmr ⟨j.val, by omega⟩) ∧
                       (∀ seg ∈ segs, segSliceGridOk seg.s0 seg.kMid seg.hasLeaf seg.hs2 seg.hsk td tx tmr ttr g px pmr ptr)
                    then (1 : ℚ) else 0)))))))) ≤
    ((512 : ℚ) ^ m)⁻¹ * ((8 : ℚ) ^ E.card)⁻¹ * exactTop1D q nt * (segs.map (GridSeg.bound q)).prod := by
  classical
  have hnotE_bar : ∀ a : Fin m, ∀ c ∈ hit3Bar (bs.r a) (bs.hr a) (bs.wi a), c ∉ E := fun a c hc hE =>
    Finset.disjoint_left.mp hE_disj_PW hE (Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, hc⟩)
  -- For every fixed `(td, tx, tmr, ttr)`, split `avgPi (Fin 17 × Fin q)` into `E` and `univ \ E` via `avgPi_prod`!
  have hinner : ∀ td tx tmr ttr,
      avgPi (Fin 17 × Fin q) (Fin 8) (fun g =>
        avgPi (Fin q) (Fin 4) fun px => avgPi (Fin 16) (Fin q → Fin 40) fun pmr => avgPi (Fin q) (Fin 60) fun ptr =>
          if bs.hit g ∧ (∀ c : E, g c.1 = vals c) ∧
             topSliceOk nt hnt (fun j => td ⟨j.val, by omega⟩) (fun j => tmr ⟨j.val, by omega⟩)
               (fun j i => g (⟨j.val, by omega⟩, i)) (fun j => pmr ⟨j.val, by omega⟩) ∧
             (∀ seg ∈ segs, segSliceGridOk seg.s0 seg.kMid seg.hasLeaf seg.hs2 seg.hsk td tx tmr ttr g px pmr ptr)
          then (1 : ℚ) else 0) =
      ((8 : ℚ) ^ E.card)⁻¹ *
      avgPi (Fin 17 × Fin q) (Fin 8) (fun g =>
        avgPi (Fin q) (Fin 4) fun px => avgPi (Fin 16) (Fin q → Fin 40) fun pmr => avgPi (Fin q) (Fin 60) fun ptr =>
          if bs.hit g ∧
             topSliceOk nt hnt (fun j => td ⟨j.val, by omega⟩) (fun j => tmr ⟨j.val, by omega⟩)
               (fun j i => g (⟨j.val, by omega⟩, i)) (fun j => pmr ⟨j.val, by omega⟩) ∧
             (∀ seg ∈ segs, segSliceGridOk seg.s0 seg.kMid seg.hasLeaf seg.hs2 seg.hsk td tx tmr ttr g px pmr ptr)
          then (1 : ℚ) else 0) := by
    intro td tx tmr ttr
    let f1 : (E → Fin 8) → ℚ := fun gE => if gE = vals then 1 else 0
    let f2 : (↥(Finset.univ \ E : Finset (Fin 17 × Fin q)) → Fin 8) → ℚ := fun gC =>
      let g : Fin 17 × Fin q → Fin 8 := fun ki => if h : ki ∈ Finset.univ \ E then gC ⟨ki, h⟩ else 0
      avgPi (Fin q) (Fin 4) fun px => avgPi (Fin 16) (Fin q → Fin 40) fun pmr => avgPi (Fin q) (Fin 60) fun ptr =>
        if bs.hit g ∧
           topSliceOk nt hnt (fun j => td ⟨j.val, by omega⟩) (fun j => tmr ⟨j.val, by omega⟩)
             (fun j i => g (⟨j.val, by omega⟩, i)) (fun j => pmr ⟨j.val, by omega⟩) ∧
           (∀ seg ∈ segs, segSliceGridOk seg.s0 seg.kMid seg.hasLeaf seg.hs2 seg.hsk td tx tmr ttr g px pmr ptr)
        then (1 : ℚ) else 0
    have hindep : ∀ g px pmr ptr,
        let g' : Fin 17 × Fin q → Fin 8 := fun ki => if ki ∈ Finset.univ \ E then g ki else 0
        (bs.hit g ∧ topSliceOk nt hnt (fun j => td ⟨j.val, by omega⟩) (fun j => tmr ⟨j.val, by omega⟩)
            (fun j i => g (⟨j.val, by omega⟩, i)) (fun j => pmr ⟨j.val, by omega⟩) ∧
          (∀ seg ∈ segs, segSliceGridOk seg.s0 seg.kMid seg.hasLeaf seg.hs2 seg.hsk td tx tmr ttr g px pmr ptr)) ↔
        (bs.hit g' ∧ topSliceOk nt hnt (fun j => td ⟨j.val, by omega⟩) (fun j => tmr ⟨j.val, by omega⟩)
            (fun j i => g' (⟨j.val, by omega⟩, i)) (fun j => pmr ⟨j.val, by omega⟩) ∧
          (∀ seg ∈ segs, segSliceGridOk seg.s0 seg.kMid seg.hasLeaf seg.hs2 seg.hsk td tx tmr ttr g' px pmr ptr)) := by
      intro g px pmr ptr
      refine and_congr ?_ (and_congr ?_ ?_)
      · refine forall_congr' fun a => ?_
        have h0 : (⟨(bs.r a).val - 1, by have := (bs.r a).isLt; unfold R_MID at *; omega⟩, bs.wi a) ∈ Finset.univ \ E :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnotE_bar a _ (by simp [hit3Bar])⟩
        have h1 : (⟨(bs.r a).val, by have := (bs.r a).isLt; unfold R_MID at *; omega⟩, bs.wi a) ∈ Finset.univ \ E :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnotE_bar a _ (by simp [hit3Bar])⟩
        have h2 : (⟨(bs.r a).val + 1, by have := (bs.r a).isLt; unfold R_MID at *; omega⟩, bs.wi a) ∈ Finset.univ \ E :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnotE_bar a _ (by simp [hit3Bar])⟩
        unfold Hit3Grid; simp only [if_pos h0, if_pos h1, if_pos h2]
      · by_cases h0 : nt = 0
        · subst h0; simp [topSliceOk]
        · have hge : (fun (j : Fin (nt + 1)) (i : Fin q) => g (⟨j.val, by omega⟩, i)) =
              fun (j : Fin (nt + 1)) (i : Fin q) => if (⟨j.val, by omega⟩, i) ∈ Finset.univ \ E then g (⟨j.val, by omega⟩, i) else 0 := by
            funext j i
            have hm : (⟨j.val, by omega⟩, i) ∈ Finset.univ \ E := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hE => by
              have := hE_disj_top h0 _ hE; dsimp at this; omega⟩
            rw [if_pos hm]
          rw [hge]
      · refine forall₂_congr fun seg hsm => ?_
        have hcel : ∀ (k : Fin 17) (i : Fin q), seg.s0 - 2 ≤ k.val → k.val ≤ seg.s0 + seg.kMid →
            (k, i) ∈ Finset.univ \ E := fun k i h1 h2 =>
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hE =>
            hE_disj_segs seg hsm (k, i) hE (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩)⟩
        have e0 : ∀ i, (⟨seg.s0 - 2, by have := seg.hs2; have := seg.hsk; omega⟩, i) ∈ Finset.univ \ E :=
          fun i => hcel _ i (by dsimp; omega) (by dsimp; omega)
        have e1 : ∀ i, (⟨seg.s0 - 1, by have := seg.hs2; have := seg.hsk; omega⟩, i) ∈ Finset.univ \ E :=
          fun i => hcel _ i (by dsimp; omega) (by dsimp; omega)
        have e2 : ∀ i, (⟨seg.s0, by have := seg.hsk; omega⟩, i) ∈ Finset.univ \ E :=
          fun i => hcel _ i (by dsimp; omega) (by dsimp; omega)
        have e3 : ∀ (j : Fin seg.kMid) i, (⟨seg.s0 + 1 + j.val, by have := seg.hsk; omega⟩, i) ∈ Finset.univ \ E :=
          fun j i => hcel _ i (by dsimp; omega) (by dsimp; omega)
        unfold segSliceGridOk; simp only [if_pos (e0 _), if_pos (e1 _), if_pos (e2 _), if_pos (e3 _ _)]
    have hpt : ∀ g : Fin 17 × Fin q → Fin 8,
        (avgPi (Fin q) (Fin 4) fun px => avgPi (Fin 16) (Fin q → Fin 40) fun pmr => avgPi (Fin q) (Fin 60) fun ptr =>
          if bs.hit g ∧ (∀ c : E, g c.1 = vals c) ∧
             topSliceOk nt hnt (fun j => td ⟨j.val, by omega⟩) (fun j => tmr ⟨j.val, by omega⟩)
               (fun j i => g (⟨j.val, by omega⟩, i)) (fun j => pmr ⟨j.val, by omega⟩) ∧
             (∀ seg ∈ segs, segSliceGridOk seg.s0 seg.kMid seg.hasLeaf seg.hs2 seg.hsk td tx tmr ttr g px pmr ptr)
          then (1 : ℚ) else 0) =
        f1 (fun c => g c.1) * f2 (fun c => g c.1) := by
      intro g
      dsimp only [f1, f2]
      rw [← avgPi_mul_left]; simp_rw [← avgPi_mul_left]
      refine avgPi_congr fun px => avgPi_congr fun pmr => avgPi_congr fun ptr => ?_
      have hv : (∀ c : E, g c.1 = vals c) ↔ (fun c : E => g c.1) = vals := funext_iff.symm
      have hi := hindep g px pmr ptr
      by_cases h1 : (fun c : E => g c.1) = vals
      · rw [if_pos h1, one_mul]
        exact if_congr (by simp [hv.mpr h1, hi]) rfl rfl
      · rw [if_neg h1, zero_mul]
        exact if_neg fun h => h1 (hv.mp h.2.1)
    simp_rw [hpt]
    rw [avgPi_prod (disjoint_sdiff_self_right : Disjoint E (Finset.univ \ E)), avgPi_pin_cells]
    congr 1
    rw [← avgPi_restrict (Finset.univ \ E : Finset (Fin 17 × Fin q)) f2]
    refine avgPi_congr fun g => avgPi_congr fun px => avgPi_congr fun pmr => avgPi_congr fun ptr =>
      if_congr (hindep g px pmr ptr).symm rfl rfl
  simp_rw [hinner, avgPi_mul_left]
  calc ((8 : ℚ) ^ E.card)⁻¹ * _
      ≤ ((8 : ℚ) ^ E.card)⁻¹ * (((512 : ℚ) ^ m)⁻¹ * exactTop1D q nt * (segs.map (GridSeg.bound q)).prod) :=
        mul_le_mul_of_nonneg_left
          (avg_body_bars_segs_le bs.r bs.hr bs.wi bs.blk bs.lf bs.hdisj bs.hleaf_inj
            nt hnt htop_bars segs htop_segs hseg_disj hseg_leaf hseg_ok) (by positivity)
    _ = ((512 : ℚ) ^ m)⁻¹ * ((8 : ℚ) ^ E.card)⁻¹ * exactTop1D q nt * (segs.map (GridSeg.bound q)).prod := by ring

end ShrincsGolfCandidate.Cubic3S.Security.Occ3S.UcBridge
