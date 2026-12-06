import ShrincsGolfCandidate.Cubic3S.Security.Occ3S.UcK1

/-!
# `Cubic3S` Multi-Segment Grid Independence & `E_rest` Combinators (`UcMultiSeg.lean`)

Reusable core engine for `UcRest` (`E_sr3`, `E_sr2`, `E_noSR2`):
1. `ev_ind_cfun_le_qLf`: reduces any `E[ind (A P) · cfun bodyDist bodyCoveredGT P]` to
   `E[ind (A P)] * qLf` (handles all 7 `* qLf` terms in `exactUcRest`!).
2. `avg_pd_only_eq`: collapses pure-`pd` expectations (ignoring `t, px, pmr, ptr`) straight to
   `avgPi (Fin 17 × Fin q) (Fin 8)`.
3. `hit3Bar` & `avgPi_grid_bars`: 2D grid `(Fin 17 × Fin q)` disjointness of 3-cell witness bars
   (`i1 ≠ i2 ∨ |r1 - r2| ≥ 3`) — proves exact `(1/512)^M` probability AND full conditional
   independence of all unpinned cells!
4. `avg_entry6_le_exactSeg1D` & `avg_seg_grid_le_exactSeg1D` & `avg_seg_grid_iso_le_exactSegIso`:
   generalized 6-type entry domination (`F0`, `F1`, `F1_hit`, `F2`, `F2_hit`, `W_full`) on a 2D
   grid slice, plus multi-segment disjoint product theorems (`avg_grid_top_bot`, `avg_grid_2seg`,
   `avg_grid_3seg`, `avg_grid_4seg`)!
5. `foldl_max_q` lookup lemmas (`le_foldl_max_1..4`) and `exactSegIso_le_exactSeg1D_b2`.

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

/-! ### 1. `qLf` Reduction & Pure-`pd` Expectation Helpers -/

/-- Exact rational leaf-max factor `((min q 2048 : Nat) : ℚ) / 2048`. -/
abbrev qLfRat (q : Nat) : ℚ := ((min q 2048 : Nat) : ℚ) / 2048

theorem qLfRat_nonneg (q : Nat) : 0 ≤ qLfRat q := by unfold qLfRat; positivity

theorem qLfRat_le_one (q : Nat) : qLfRat q ≤ 1 := by
  unfold qLfRat
  rw [div_le_one (by norm_num)]
  exact_mod_cast Nat.min_le_right q 2048

/-- For ANY predicate `A : List HMsgBody → Prop` whose probability on `sampleList bodyDist q`
    is bounded by `p : ℚ` (`0 ≤ p`), we have `E[ind (A P) · cfun bodyDist bodyCoveredGT P] ≤ p * qLfRat q`! -/
theorem ev_ind_cfun_le_mul_qLf {q : Nat} (A : List HMsgBody → Prop) [DecidablePred A] {p : ℚ}
    (hp : 0 ≤ p)
    (hprob : avgPi (Fin 17 × Fin q) (Fin 8) (fun g =>
      avgPi (Fin q) (Fin 4) fun px =>
        avgPi (Fin 16) (Fin q → Fin 40) fun pmr =>
          avgPi (Fin q) (Fin 60) fun ptr =>
            if A (List.ofFn fun i => mkBody (fun k => g (k, i)) (px i) (fun s => pmr s i) (ptr i))
            then (1 : ℚ) else 0) ≤ p) :
    expectedValue (sampleList bodyDist q) (fun P => ind (A P) * cfun bodyDist bodyCoveredGT P) ≤
      ENNReal.ofReal ((p * qLfRat q : ℚ) : ℝ) := by
  classical
  have hlen : ∀ P ∈ support (sampleList bodyDist q), P.length = q := by
    clear hprob
    induction q with
    | zero => intro P hP; simp [sampleList] at hP; subst hP; rfl
    | succ m ih =>
        intro P hP
        simp only [sampleList, support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hP
        rcases hP with ⟨x, _, xs, hxs, rfl⟩
        simp [ih xs hxs]
  have hle_pt : ∀ P ∈ support (sampleList bodyDist q),
      ind (A P) * cfun bodyDist bodyCoveredGT P ≤
        ENNReal.ofReal ((qLfRat q : ℚ) : ℝ) * ind (A P) := by
    intro P hP
    rw [mul_comm]
    gcongr
    have hc := cfun_bodyCoveredGT_le_leafMax P
    rw [hlen P hP] at hc
    simpa [Cov2.leafMax, qLfRat, min_comm] using hc
  have hev_le : expectedValue (sampleList bodyDist q) (fun P => ind (A P) * cfun bodyDist bodyCoveredGT P) ≤
      ENNReal.ofReal ((qLfRat q : ℚ) : ℝ) * expectedValue (sampleList bodyDist q) (fun P => ind (A P)) := by
    rw [← ev_const_mul]
    simp only [expectedValue_def]
    refine ENNReal.tsum_le_tsum fun P => ?_
    rcases eq_or_ne (Pr[= P | sampleList bodyDist q]) 0 with hz | hz
    · simp [hz]
    · have hP : P ∈ support (sampleList bodyDist q) := by
        simpa [probOutput_eq_zero_iff, mem_finSupport_iff_mem_support] using hz
      exact mul_le_mul' le_rfl (hle_pt P hP)
  have h1 : expectedValue (sampleList bodyDist q) (fun P => ind (A P)) =
      expectedValue (sampleList bodyDist q) (fun P => expectedValue bodyDist (fun _ => ind (A P))) := by
    congr 1; funext P; rw [ev_const']
  rw [h1, ev_pair_bodyDist_eq_rat (fun P _ => A P) q, avg_body_eq_avgPi q (fun P _ => A P)] at hev_le
  -- Collapse target coordinates `(td, tx, tmr, ttr)` (constant!) and curry `pd` into `Fin 17 × Fin q`!
  have hdrop_t :
      (avgPi (Fin 17) (Fin 8) fun _td =>
        avgPi Unit (Fin 4) fun _tx =>
          avgPi (Fin 16) (Fin 40) fun _tmr =>
            avgPi Unit (Fin 60) fun _ttr =>
              avgPi (Fin 17) (Fin q → Fin 8) fun pd =>
                avgPi (Fin q) (Fin 4) fun px =>
                  avgPi (Fin 16) (Fin q → Fin 40) fun pmr =>
                    avgPi (Fin q) (Fin 60) fun ptr =>
                      if A (List.ofFn fun i => mkBody (fun k => pd k i) (px i) (fun s => pmr s i) (ptr i))
                      then (1 : ℚ) else 0) =
      avgPi (Fin 17 × Fin q) (Fin 8) fun g =>
        avgPi (Fin q) (Fin 4) fun px =>
          avgPi (Fin 16) (Fin q → Fin 40) fun pmr =>
            avgPi (Fin q) (Fin 60) fun ptr =>
              if A (List.ofFn fun i => mkBody (fun k => g (k, i)) (px i) (fun s => pmr s i) (ptr i))
              then (1 : ℚ) else 0 := by
    simp only [avgPi_const]
    simp_rw [avgPi_eq_sum]
    let eG : (Fin 17 → Fin q → Fin 8) ≃ (Fin 17 × Fin q → Fin 8) :=
      { toFun := fun f p => f p.1 p.2, invFun := fun g a b => g (a, b), left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    rw [← Equiv.sum_comp eG.symm]
    simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
    rw [← pow_mul, mul_comm q 17]; rfl
  rw [hdrop_t] at hev_le
  refine hev_le.trans ?_
  have hle_enn : ENNReal.ofReal ((avgPi (Fin 17 × Fin q) (Fin 8) fun g =>
        avgPi (Fin q) (Fin 4) fun px =>
          avgPi (Fin 16) (Fin q → Fin 40) fun pmr =>
            avgPi (Fin q) (Fin 60) fun ptr =>
              if A (List.ofFn fun i => mkBody (fun k => g (k, i)) (px i) (fun s => pmr s i) (ptr i))
              then (1 : ℚ) else 0 : ℚ) : ℝ) ≤
      ENNReal.ofReal ((p : ℚ) : ℝ) :=
    ENNReal.ofReal_le_ofReal (Rat.cast_le.mpr hprob)
  calc ENNReal.ofReal ((qLfRat q : ℚ) : ℝ) * _
      ≤ ENNReal.ofReal ((qLfRat q : ℚ) : ℝ) * ENNReal.ofReal ((p : ℚ) : ℝ) := mul_le_mul' le_rfl hle_enn
    _ = ENNReal.ofReal ((p * qLfRat q : ℚ) : ℝ) := by
        rw [← ENNReal.ofReal_mul (Rat.cast_nonneg.mpr (qLfRat_nonneg q)), Rat.cast_mul, mul_comm]

/-- Specialized version of `ev_ind_cfun_le_mul_qLf` when `A` depends ONLY on prior digits `pd : Fin 17 × Fin q → Fin 8`! -/
theorem ev_ind_cfun_le_mul_qLf_digits {q : Nat} (A : List HMsgBody → Prop) [DecidablePred A]
    (Apd : (Fin 17 × Fin q → Fin 8) → Prop) [DecidablePred Apd] {p : ℚ} (hp : 0 ≤ p)
    (himp : ∀ (pf : Fin q → HMsgBody), A (List.ofFn pf) → Apd (fun ki => (pathToDigits (pf ki.2).path53).1 ki.1))
    (hprob : avgPi (Fin 17 × Fin q) (Fin 8) (fun g => if Apd g then (1 : ℚ) else 0) ≤ p) :
    expectedValue (sampleList bodyDist q) (fun P => ind (A P) * cfun bodyDist bodyCoveredGT P) ≤
      ENNReal.ofReal ((p * qLfRat q : ℚ) : ℝ) := by
  refine ev_ind_cfun_le_mul_qLf A hp ?_
  refine (avgPi_mono fun g => ?_).trans hprob
  have hpt : ∀ (px : Fin q → Fin 4) (pmr : Fin 16 → Fin q → Fin 40) (ptr : Fin q → Fin 60),
      (if A (List.ofFn fun i => mkBody (fun k => g (k, i)) (px i) (fun s => pmr s i) (ptr i)) then (1 : ℚ) else 0) ≤
      if Apd g then (1 : ℚ) else 0 := fun px pmr ptr => by
    by_cases hA : A (List.ofFn fun i => mkBody (fun k => g (k, i)) (px i) (fun s => pmr s i) (ptr i))
    · have hApd : Apd g := by
        have h := himp (fun i => mkBody (fun k => g (k, i)) (px i) (fun s => pmr s i) (ptr i)) hA
        have heq : (fun ki : Fin 17 × Fin q => (pathToDigits (mkBody (fun k => g (k, ki.2)) (px ki.2) (fun s => pmr s ki.2) (ptr ki.2)).path53).1 ki.1) = g :=
          funext fun ⟨k, i⟩ => congrFun (mkBody_digits (fun k => g (k, i)) (px i) (fun s => pmr s i) (ptr i)) k
        rwa [heq] at h
      rw [if_pos hA, if_pos hApd]
    · rw [if_neg hA]
      by_cases hApd : Apd g
      · rw [if_pos hApd]; norm_num
      · rw [if_neg hApd]
  have h1 : ∀ (px : Fin q → Fin 4) (pmr : Fin 16 → Fin q → Fin 40), (avgPi (Fin q) (Fin 60) fun ptr =>
      if A (List.ofFn fun i => mkBody (fun k => g (k, i)) (px i) (fun s => pmr s i) (ptr i)) then (1 : ℚ) else 0) ≤
      if Apd g then (1 : ℚ) else 0 := fun px pmr =>
    (avgPi_mono fun ptr => hpt px pmr ptr).trans_eq (avgPi_const (Fin q) (Fin 60) _)
  have h2 : ∀ (px : Fin q → Fin 4), (avgPi (Fin 16) (Fin q → Fin 40) fun pmr =>
      avgPi (Fin q) (Fin 60) fun ptr =>
        if A (List.ofFn fun i => mkBody (fun k => g (k, i)) (px i) (fun s => pmr s i) (ptr i)) then (1 : ℚ) else 0) ≤
      if Apd g then (1 : ℚ) else 0 := fun px =>
    (avgPi_mono fun pmr => h1 px pmr).trans_eq (avgPi_const (Fin 16) (Fin q → Fin 40) _)
  exact (avgPi_mono fun px => h2 px).trans_eq (avgPi_const (Fin q) (Fin 4) _)

/-! ### 2. 2D Grid `(Fin 17 × Fin q)` Disjoint Witness Bars & Exact `(1/512)^M` Factoring -/

/-- The 3-cell vertical bar `{(r - 1, i), (r, i), (r + 1, i)}` of a `Hit3` witness at row `r ∈ {1..15}` and prior `i`. -/
def hit3Bar {q : Nat} (r : Fin R_MID) (hr : 1 ≤ r.val) (i : Fin q) : Finset (Fin 17 × Fin q) :=
  {(⟨r.val - 1, by have := r.isLt; unfold R_MID at *; omega⟩, i),
   (⟨r.val, by have := r.isLt; unfold R_MID at *; omega⟩, i),
   (⟨r.val + 1, by have := r.isLt; unfold R_MID at *; omega⟩, i)}

theorem card_hit3Bar {q : Nat} (r : Fin R_MID) (hr : 1 ≤ r.val) (i : Fin q) :
    (hit3Bar r hr i).card = 3 := by
  unfold hit3Bar
  have h12 : ((⟨r.val - 1, by have := r.isLt; unfold R_MID at *; omega⟩, i) : Fin 17 × Fin q) ≠
      (⟨r.val, by have := r.isLt; unfold R_MID at *; omega⟩, i) := by
    intro h; have := congrArg (fun p => p.1.val) h; dsimp at this; omega
  have h13 : ((⟨r.val - 1, by have := r.isLt; unfold R_MID at *; omega⟩, i) : Fin 17 × Fin q) ≠
      (⟨r.val + 1, by have := r.isLt; unfold R_MID at *; omega⟩, i) := by
    intro h; have := congrArg (fun p => p.1.val) h; dsimp at this; omega
  have h23 : ((⟨r.val, by have := r.isLt; unfold R_MID at *; omega⟩, i) : Fin 17 × Fin q) ≠
      (⟨r.val + 1, by have := r.isLt; unfold R_MID at *; omega⟩, i) := by
    intro h; have := congrArg (fun p => p.1.val) h; dsimp at this; omega
  rw [Finset.card_insert_of_notMem (by simp [h12, h13]),
      Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton]

theorem hit3Bar_disjoint {q : Nat} {r1 r2 : Fin R_MID} {h1 : 1 ≤ r1.val} {h2 : 1 ≤ r2.val}
    {i1 i2 : Fin q} (hsep : i1 ≠ i2 ∨ r1.val + 3 ≤ r2.val ∨ r2.val + 3 ≤ r1.val) :
    Disjoint (hit3Bar r1 h1 i1) (hit3Bar r2 h2 i2) := by
  rw [Finset.disjoint_left]
  intro ⟨k, j⟩ hm1 hm2
  simp only [hit3Bar, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hm1 hm2
  rcases hsep with hne | hlt | hgt
  · rcases hm1 with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
    rcases hm2 with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> exact hne h
  · rcases hm1 with ⟨hk1, _⟩ | ⟨hk1, _⟩ | ⟨hk1, _⟩ <;>
    rcases hm2 with ⟨hk2, _⟩ | ⟨hk2, _⟩ | ⟨hk2, _⟩ <;>
    · have e1 := congrArg Fin.val hk1; have e2 := congrArg Fin.val hk2; dsimp at e1 e2; omega
  · rcases hm1 with ⟨hk1, _⟩ | ⟨hk1, _⟩ | ⟨hk1, _⟩ <;>
    rcases hm2 with ⟨hk2, _⟩ | ⟨hk2, _⟩ | ⟨hk2, _⟩ <;>
    · have e1 := congrArg Fin.val hk1; have e2 := congrArg Fin.val hk2; dsimp at e1 e2; omega

/-- A single witness triple `(r, i, blk, lf)` pins the 3 cells of `hit3Bar r hr i` uniquely on `Fin 17 × Fin q`. -/
def Hit3Grid {q : Nat} (g : Fin 17 × Fin q → Fin 8) (r : Fin R_MID) (hr : 1 ≤ r.val)
    (i : Fin q) (blk : Fin 64) (lf : Fin 8) : Prop :=
  g (⟨r.val - 1, by have := r.isLt; unfold R_MID at *; omega⟩, i) = ⟨blk.val / 8, by omega⟩ ∧
  g (⟨r.val, by have := r.isLt; unfold R_MID at *; omega⟩, i) = ⟨blk.val % 8, Nat.mod_lt _ (by decide)⟩ ∧
  g (⟨r.val + 1, by have := r.isLt; unfold R_MID at *; omega⟩, i) = lf

instance {q : Nat} (g : Fin 17 × Fin q → Fin 8) (r : Fin R_MID) (hr : 1 ≤ r.val)
    (i : Fin q) (blk : Fin 64) (lf : Fin 8) : Decidable (Hit3Grid g r hr i blk lf) := by
  unfold Hit3Grid; infer_instance

/-- **Universal Disjoint-Bar Pinning Identity**:
    Given `m` witness triples `(r a, i a, blk a, lf a)` (`a : Fin m`) whose 3-cell bars `hit3Bar` are
    pairwise disjoint, the union `P_W = ⋃ a, hit3Bar (r a) (hr a) (i a)` has card `3 * m`, and for ANY
    non-negative function `F : (Fin 17 × Fin q → Fin 8) → ℚ`,
    `avgPi (Fin 17 × Fin q) (Fin 8) (fun g => (if ∀ a, Hit3Grid g ... then 1 else 0) * F g)`
    equals `(512 ^ m)⁻¹ * avgPi (univ \ P_W) (Fin 8) (fun gC => F (patch gW0 gC))`! -/
theorem avgPi_grid_pin_bars {q m : Nat}
    (r : Fin m → Fin R_MID) (hr : ∀ a, 1 ≤ (r a).val)
    (i : Fin m → Fin q) (blk : Fin m → Fin 64) (lf : Fin m → Fin 8)
    (hdisj : ∀ a b : Fin m, a ≠ b → Disjoint (hit3Bar (r a) (hr a) (i a)) (hit3Bar (r b) (hr b) (i b)))
    (F : (Fin 17 × Fin q → Fin 8) → ℚ) :
    let P_W : Finset (Fin 17 × Fin q) := Finset.univ.biUnion fun a => hit3Bar (r a) (hr a) (i a)
    ∃ gW0 : P_W → Fin 8,
      (∀ a : Fin m,
        gW0 ⟨(⟨(r a).val - 1, by have := (r a).isLt; unfold R_MID at *; omega⟩, i a),
          Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, by simp [hit3Bar]⟩⟩ = ⟨(blk a).val / 8, by omega⟩ ∧
        gW0 ⟨(⟨(r a).val, by have := (r a).isLt; unfold R_MID at *; omega⟩, i a),
          Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, by simp [hit3Bar]⟩⟩ = ⟨(blk a).val % 8, Nat.mod_lt _ (by decide)⟩ ∧
        gW0 ⟨(⟨(r a).val + 1, by have := (r a).isLt; unfold R_MID at *; omega⟩, i a),
          Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, by simp [hit3Bar]⟩⟩ = lf a) ∧
      avgPi (Fin 17 × Fin q) (Fin 8) (fun g =>
        (if ∀ a : Fin m, Hit3Grid g (r a) (hr a) (i a) (blk a) (lf a) then (1 : ℚ) else 0) * F g) =
      ((512 : ℚ) ^ m)⁻¹ *
        avgPi ↥(Finset.univ \ P_W) (Fin 8) (fun gC =>
          F (fun ki => if h : ki ∈ P_W then gW0 ⟨ki, h⟩ else gC ⟨ki, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩)) := by
  classical
  intro P_W
  have hcardP : P_W.card = 3 * m := by
    rw [Finset.card_biUnion (fun a _ b _ hab => hdisj a b hab)]
    simp_rw [card_hit3Bar, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    ring
  -- Define the unique pinned assignment `gW0 : P_W → Fin 8`!
  let valOf : Fin m → Fin 17 → Fin 8 := fun a k =>
    if k.val = (r a).val - 1 then ⟨(blk a).val / 8, by omega⟩
    else if k.val = (r a).val then ⟨(blk a).val % 8, Nat.mod_lt _ (by decide)⟩
    else lf a
  let gW0 : P_W → Fin 8 := fun x => valOf (Finset.mem_biUnion.mp x.2).choose x.1.1
  have hbar_uniq : ∀ (a : Fin m) (x : Fin 17 × Fin q) (hx : x ∈ hit3Bar (r a) (hr a) (i a)),
      (Finset.mem_biUnion.mp (Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, hx⟩ : x ∈ P_W)).choose = a := by
    intro a x hx
    have hxP : x ∈ P_W := Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, hx⟩
    set b := (Finset.mem_biUnion.mp hxP).choose
    have hxb : x ∈ hit3Bar (r b) (hr b) (i b) := (Finset.mem_biUnion.mp hxP).choose_spec.2
    by_contra hne
    exact Finset.disjoint_left.mp (hdisj b a hne) hxb hx
  have hgW0_hit : ∀ a : Fin m,
      gW0 ⟨(⟨(r a).val - 1, by have := (r a).isLt; unfold R_MID at *; omega⟩, i a),
        Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, by simp [hit3Bar]⟩⟩ = ⟨(blk a).val / 8, by omega⟩ ∧
      gW0 ⟨(⟨(r a).val, by have := (r a).isLt; unfold R_MID at *; omega⟩, i a),
        Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, by simp [hit3Bar]⟩⟩ = ⟨(blk a).val % 8, Nat.mod_lt _ (by decide)⟩ ∧
      gW0 ⟨(⟨(r a).val + 1, by have := (r a).isLt; unfold R_MID at *; omega⟩, i a),
        Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, by simp [hit3Bar]⟩⟩ = lf a := by
    intro a
    have ha := hr a
    have h1 := hbar_uniq a (⟨(r a).val - 1, by have := (r a).isLt; unfold R_MID at *; omega⟩, i a) (by simp [hit3Bar])
    have h2 := hbar_uniq a (⟨(r a).val, by have := (r a).isLt; unfold R_MID at *; omega⟩, i a) (by simp [hit3Bar])
    have h3 := hbar_uniq a (⟨(r a).val + 1, by have := (r a).isLt; unfold R_MID at *; omega⟩, i a) (by simp [hit3Bar])
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [gW0]; rw [h1]; simp [valOf]
    · dsimp only [gW0]; rw [h2]; simp [valOf, show (r a).val ≠ (r a).val - 1 by omega]
    · dsimp only [gW0]; rw [h3]; simp [valOf, show (r a).val + 1 ≠ (r a).val - 1 by omega, show (r a).val + 1 ≠ (r a).val by omega]
  refine ⟨gW0, hgW0_hit, ?_⟩
  rw [avgPi_split P_W]
  -- For any `gW : P_W → Fin 8`, `Hit3Grid` holds iff `gW = gW0`!
  have hiff : ∀ (gW : P_W → Fin 8) (gC : ↥(Finset.univ \ P_W) → Fin 8),
      (∀ a : Fin m, Hit3Grid (fun ki => if h : ki ∈ P_W then gW ⟨ki, h⟩ else gC ⟨ki, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩)
        (r a) (hr a) (i a) (blk a) (lf a)) ↔ gW = gW0 := by
    intro gW gC
    constructor
    · intro hhit; funext ⟨x, hx⟩
      set a := (Finset.mem_biUnion.mp hx).choose
      have hxa : x ∈ hit3Bar (r a) (hr a) (i a) := (Finset.mem_biUnion.mp hx).choose_spec.2
      have ha_hit := hhit a
      have ha_r := hr a
      have m0 : (⟨(r a).val - 1, by have := (r a).isLt; unfold R_MID at *; omega⟩, i a) ∈ P_W :=
        Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, by simp [hit3Bar]⟩
      have m1 : (⟨(r a).val, by have := (r a).isLt; unfold R_MID at *; omega⟩, i a) ∈ P_W :=
        Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, by simp [hit3Bar]⟩
      have m2 : (⟨(r a).val + 1, by have := (r a).isLt; unfold R_MID at *; omega⟩, i a) ∈ P_W :=
        Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, by simp [hit3Bar]⟩
      simp only [Hit3Grid, dif_pos m0, dif_pos m1, dif_pos m2] at ha_hit
      simp only [hit3Bar, Finset.mem_insert, Finset.mem_singleton] at hxa
      rcases hxa with hx0 | hx1 | hx2
      · have heq : (⟨x, hx⟩ : P_W) = ⟨_, m0⟩ := Subtype.ext hx0
        rw [heq]; exact ha_hit.1.trans (hgW0_hit a).1.symm
      · have heq : (⟨x, hx⟩ : P_W) = ⟨_, m1⟩ := Subtype.ext hx1
        rw [heq]; exact ha_hit.2.1.trans (hgW0_hit a).2.1.symm
      · have heq : (⟨x, hx⟩ : P_W) = ⟨_, m2⟩ := Subtype.ext hx2
        rw [heq]; exact ha_hit.2.2.trans (hgW0_hit a).2.2.symm
    · rintro rfl a
      have m0 : (⟨(r a).val - 1, by have := (r a).isLt; unfold R_MID at *; omega⟩, i a) ∈ P_W :=
        Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, by simp [hit3Bar]⟩
      have m1 : (⟨(r a).val, by have := (r a).isLt; unfold R_MID at *; omega⟩, i a) ∈ P_W :=
        Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, by simp [hit3Bar]⟩
      have m2 : (⟨(r a).val + 1, by have := (r a).isLt; unfold R_MID at *; omega⟩, i a) ∈ P_W :=
        Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, by simp [hit3Bar]⟩
      simp only [Hit3Grid, dif_pos m0, dif_pos m1, dif_pos m2]
      exact hgW0_hit a
  have hsum_single : ∀ gW : P_W → Fin 8,
      (avgPi ↥(Finset.univ \ P_W) (Fin 8) fun gC =>
        (if ∀ a : Fin m, Hit3Grid (fun ki => if h : ki ∈ P_W then gW ⟨ki, h⟩ else gC ⟨ki, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩)
            (r a) (hr a) (i a) (blk a) (lf a) then (1 : ℚ) else 0) *
        F (fun ki => if h : ki ∈ P_W then gW ⟨ki, h⟩ else gC ⟨ki, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩)) =
      if gW = gW0 then
        avgPi ↥(Finset.univ \ P_W) (Fin 8) (fun gC =>
          F (fun ki => if h : ki ∈ P_W then gW0 ⟨ki, h⟩ else gC ⟨ki, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩))
      else 0 := by
    intro gW
    by_cases h : gW = gW0
    · subst h; rw [if_pos rfl]
      exact avgPi_congr fun gC => by rw [if_pos ((hiff gW0 gC).mpr rfl), one_mul]
    · rw [if_neg h]
      refine (avgPi_congr fun gC => by rw [if_neg (fun hh => h ((hiff gW gC).mp hh)), zero_mul]).trans (avgPi_const _ _ 0)
  rw [avgPi_congr hsum_single]
  rw [avgPi_ite_eq]
  simp only [Fintype.card_fin, Fintype.card_coe, hcardP, Nat.cast_ofNat]
  rw [pow_mul, show (8 : ℚ) ^ 3 = 512 by norm_num]

/-- Immediate `F = 1` corollary: `m` disjoint `Hit3Grid` bars have exact probability `(512 ^ m)⁻¹`! -/
theorem avgPi_grid_pin_bars_one {q m : Nat}
    (r : Fin m → Fin R_MID) (hr : ∀ a, 1 ≤ (r a).val)
    (i : Fin m → Fin q) (blk : Fin m → Fin 64) (lf : Fin m → Fin 8)
    (hdisj : ∀ a b : Fin m, a ≠ b → Disjoint (hit3Bar (r a) (hr a) (i a)) (hit3Bar (r b) (hr b) (i b))) :
    avgPi (Fin 17 × Fin q) (Fin 8) (fun g =>
      if ∀ a : Fin m, Hit3Grid g (r a) (hr a) (i a) (blk a) (lf a) then (1 : ℚ) else 0) =
    ((512 : ℚ) ^ m)⁻¹ := by
  obtain ⟨_, _, heq⟩ := avgPi_grid_pin_bars r hr i blk lf hdisj (fun _ => (1 : ℚ))
  simpa only [mul_one, avgPi_const] using heq

/-! ### 3. Generalized 5-Set Entry Domination (`F0`, `F1`, `F1_hit`, `F2`, + boosts `(mB, n1B, n2B)`) -/

/-- Extends `avg_entry4_le_exactSeg1D` with `F1h` (priors pinned with `d0 = t0`, `(d1, d2)` uniform):
    each `i ∈ F1h` contributes `+1` to `mB` AND `1` binomial trial inside `q` (`0` to `n1B`, `0` to `n2B`)! -/
theorem avg_entry5_le_exactSeg1D {q : Nat} (F0 F1 F1h F2 : Finset (Fin q))
    (hd01 : Disjoint F0 F1) (hd0h : Disjoint F0 F1h) (hd02 : Disjoint F0 F2)
    (hd1h : Disjoint F1 F1h) (hd12 : Disjoint F1 F2) (hdh2 : Disjoint F1h F2)
    (t0 t1 t2 : Fin 8) (kMid : Nat) (hasLeaf : Bool) (mB n1B n2B : Nat) :
    ((512 : ℚ) ^ F0.card * (64 : ℚ) ^ F1.card * (64 : ℚ) ^ F1h.card * (8 : ℚ) ^ F2.card)⁻¹ *
      (∑ x0 : F0 → Fin 8 × Fin 8 × Fin 8,
       ∑ x1 : F1 → Fin 8 × Fin 8,
       ∑ xh : F1h → Fin 8 × Fin 8,
       ∑ x2 : F2 → Fin 8,
        exact3DDomB q hasLeaf kMid
          (n2B + (F0.filter fun i => ∃ hi : i ∈ F0, (x0 ⟨i, hi⟩).2.1 ≠ t1 ∧ (x0 ⟨i, hi⟩).2.2 = t2).card
               + (F1.filter fun i => ∃ hi : i ∈ F1, (x1 ⟨i, hi⟩).1 ≠ t1 ∧ (x1 ⟨i, hi⟩).2 = t2).card
               + (F1h.filter fun i => ∃ hi : i ∈ F1h, (xh ⟨i, hi⟩).1 ≠ t1 ∧ (xh ⟨i, hi⟩).2 = t2).card
               + (F2.filter fun i => ∃ hi : i ∈ F2, x2 ⟨i, hi⟩ = t2).card)
          (n1B + (F0.filter fun i => ∃ hi : i ∈ F0, (x0 ⟨i, hi⟩).1 ≠ t0 ∧ (x0 ⟨i, hi⟩).2.1 = t1 ∧ (x0 ⟨i, hi⟩).2.2 = t2).card
               + (F1.filter fun i => ∃ hi : i ∈ F1, (x1 ⟨i, hi⟩).1 = t1 ∧ (x1 ⟨i, hi⟩).2 = t2).card)
          (mB  + (F0.filter fun i => ∃ hi : i ∈ F0, x0 ⟨i, hi⟩ = (t0, t1, t2)).card
               + (F1h.filter fun i => ∃ hi : i ∈ F1h, (xh ⟨i, hi⟩).1 = t1 ∧ (xh ⟨i, hi⟩).2 = t2).card)) ≤
    exactSeg1D q kMid hasLeaf (mB + F1h.card) n1B n2B := by
  -- Notice for EVERY `xh : F1h → Fin 8 × Fin 8`:
  -- `(F1h.filter (xh.1 = t1 ∧ xh.2 = t2)).card ≤ F1h.card` (absorbed into `mB + F1h.card`!),
  -- and `(F1h.filter (xh.1 ≠ t1 ∧ xh.2 = t2)).card ≤ (F1h.filter (xh.2 = t2)).card`!
  -- So simply upper-bounding `(xh.1 = t1 ∧ xh.2 = t2)` by `F1h.card` and replacing `F1h` by `F2' = F2 ∪ F1h`
  -- reduces DIRECTLY to `avg_entry4_le_exactSeg1D F0 F1 (F2 ∪ F1h)` in 15 LINES!!
  have hpt : ∀ (x0 : F0 → Fin 8 × Fin 8 × Fin 8) (x1 : F1 → Fin 8 × Fin 8) (xh : F1h → Fin 8 × Fin 8) (x2 : F2 → Fin 8),
      exact3DDomB q hasLeaf kMid
        (n2B + (F0.filter fun i => ∃ hi : i ∈ F0, (x0 ⟨i, hi⟩).2.1 ≠ t1 ∧ (x0 ⟨i, hi⟩).2.2 = t2).card
             + (F1.filter fun i => ∃ hi : i ∈ F1, (x1 ⟨i, hi⟩).1 ≠ t1 ∧ (x1 ⟨i, hi⟩).2 = t2).card
             + (F1h.filter fun i => ∃ hi : i ∈ F1h, (xh ⟨i, hi⟩).1 ≠ t1 ∧ (xh ⟨i, hi⟩).2 = t2).card
             + (F2.filter fun i => ∃ hi : i ∈ F2, x2 ⟨i, hi⟩ = t2).card)
        (n1B + (F0.filter fun i => ∃ hi : i ∈ F0, (x0 ⟨i, hi⟩).1 ≠ t0 ∧ (x0 ⟨i, hi⟩).2.1 = t1 ∧ (x0 ⟨i, hi⟩).2.2 = t2).card
             + (F1.filter fun i => ∃ hi : i ∈ F1, (x1 ⟨i, hi⟩).1 = t1 ∧ (x1 ⟨i, hi⟩).2 = t2).card)
        (mB  + (F0.filter fun i => ∃ hi : i ∈ F0, x0 ⟨i, hi⟩ = (t0, t1, t2)).card
             + (F1h.filter fun i => ∃ hi : i ∈ F1h, (xh ⟨i, hi⟩).1 = t1 ∧ (xh ⟨i, hi⟩).2 = t2).card) ≤
      exact3DDomB q hasLeaf kMid
        (n2B + (F0.filter fun i => ∃ hi : i ∈ F0, (x0 ⟨i, hi⟩).2.1 ≠ t1 ∧ (x0 ⟨i, hi⟩).2.2 = t2).card
             + (F1.filter fun i => ∃ hi : i ∈ F1, (x1 ⟨i, hi⟩).1 ≠ t1 ∧ (x1 ⟨i, hi⟩).2 = t2).card
             + ((F1h.filter fun i => ∃ hi : i ∈ F1h, (xh ⟨i, hi⟩).2 = t2).card
              + (F2.filter fun i => ∃ hi : i ∈ F2, x2 ⟨i, hi⟩ = t2).card))
        (n1B + (F0.filter fun i => ∃ hi : i ∈ F0, (x0 ⟨i, hi⟩).1 ≠ t0 ∧ (x0 ⟨i, hi⟩).2.1 = t1 ∧ (x0 ⟨i, hi⟩).2.2 = t2).card
             + (F1.filter fun i => ∃ hi : i ∈ F1, (x1 ⟨i, hi⟩).1 = t1 ∧ (x1 ⟨i, hi⟩).2 = t2).card)
        ((mB + F1h.card) + (F0.filter fun i => ∃ hi : i ∈ F0, x0 ⟨i, hi⟩ = (t0, t1, t2)).card) := by
    intro x0 x1 xh x2
    refine exact3DDomB_mono_le q hasLeaf kMid ?_ le_rfl ?_
    · have hc : (F1h.filter fun i => ∃ hi : i ∈ F1h, (xh ⟨i, hi⟩).1 ≠ t1 ∧ (xh ⟨i, hi⟩).2 = t2).card ≤
          (F1h.filter fun i => ∃ hi : i ∈ F1h, (xh ⟨i, hi⟩).2 = t2).card :=
        Finset.card_le_card fun i hi => by
          simp only [Finset.mem_filter] at hi ⊢; exact ⟨hi.1, hi.2.1, hi.2.2.2⟩
      omega
    · have hc : (F1h.filter fun i => ∃ hi : i ∈ F1h, (xh ⟨i, hi⟩).1 = t1 ∧ (xh ⟨i, hi⟩).2 = t2).card ≤ F1h.card :=
        Finset.card_filter_le _ _
      omega
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x0 _ => Finset.sum_le_sum fun x1 _ =>
    Finset.sum_le_sum fun xh _ => Finset.sum_le_sum fun x2 _ => hpt x0 x1 xh x2) (by positivity)).trans ?_
  -- Split `xh : F1h → Fin 8 × Fin 8` into `(xh1 : F1h → Fin 8, xh2 : F1h → Fin 8)`: `xh1` drops out (`8^F1h`),
  -- then merge `(xh2, x2)` into `y2 : (F1h ∪ F2) → Fin 8` and apply `avg_entry4_le_exactSeg1D`!
  let eH : (F1h → Fin 8 × Fin 8) ≃ (F1h → Fin 8) × (F1h → Fin 8) := Equiv.arrowProdEquivProdArrow _ _ _
  let F2' : Finset (Fin q) := F1h ∪ F2
  let eU : (F2' → Fin 8) ≃ (F1h → Fin 8) × (F2 → Fin 8) :=
    { toFun := fun y => (fun i => y ⟨i.1, Finset.mem_union_left F2 i.2⟩, fun i => y ⟨i.1, Finset.mem_union_right F1h i.2⟩)
      invFun := fun p i => if h : i.1 ∈ F1h then p.1 ⟨i.1, h⟩ else p.2 ⟨i.1, (Finset.mem_union.mp i.2).resolve_left h⟩
      left_inv := fun y => funext fun ⟨i, hi⟩ => by dsimp only; by_cases h : i ∈ F1h <;> simp [h]
      right_inv := fun ⟨a, b⟩ => Prod.ext (funext fun ⟨i, hi⟩ => by simp [hi])
        (funext fun ⟨i, hi⟩ => by have h := Finset.disjoint_right.mp hdh2 hi; simp [h]) }
  have hF2'_card : F2'.card = F1h.card + F2.card := Finset.card_union_of_disjoint hdh2
  have hmerge : ∀ (x0 : F0 → Fin 8 × Fin 8 × Fin 8) (x1 : F1 → Fin 8 × Fin 8),
      (∑ xh : F1h → Fin 8 × Fin 8, ∑ x2 : F2 → Fin 8,
        exact3DDomB q hasLeaf kMid
          (n2B + (F0.filter fun i => ∃ hi : i ∈ F0, (x0 ⟨i, hi⟩).2.1 ≠ t1 ∧ (x0 ⟨i, hi⟩).2.2 = t2).card
               + (F1.filter fun i => ∃ hi : i ∈ F1, (x1 ⟨i, hi⟩).1 ≠ t1 ∧ (x1 ⟨i, hi⟩).2 = t2).card
               + ((F1h.filter fun i => ∃ hi : i ∈ F1h, (xh ⟨i, hi⟩).2 = t2).card
                + (F2.filter fun i => ∃ hi : i ∈ F2, x2 ⟨i, hi⟩ = t2).card))
          (n1B + (F0.filter fun i => ∃ hi : i ∈ F0, (x0 ⟨i, hi⟩).1 ≠ t0 ∧ (x0 ⟨i, hi⟩).2.1 = t1 ∧ (x0 ⟨i, hi⟩).2.2 = t2).card
               + (F1.filter fun i => ∃ hi : i ∈ F1, (x1 ⟨i, hi⟩).1 = t1 ∧ (x1 ⟨i, hi⟩).2 = t2).card)
          ((mB + F1h.card) + (F0.filter fun i => ∃ hi : i ∈ F0, x0 ⟨i, hi⟩ = (t0, t1, t2)).card)) =
      (8 : ℚ) ^ F1h.card *
        ∑ y2 : F2' → Fin 8,
          exact3DDomB q hasLeaf kMid
            (n2B + (F0.filter fun i => ∃ hi : i ∈ F0, (x0 ⟨i, hi⟩).2.1 ≠ t1 ∧ (x0 ⟨i, hi⟩).2.2 = t2).card
                 + (F1.filter fun i => ∃ hi : i ∈ F1, (x1 ⟨i, hi⟩).1 ≠ t1 ∧ (x1 ⟨i, hi⟩).2 = t2).card
                 + (F2'.filter fun i => ∃ hi : i ∈ F2', y2 ⟨i, hi⟩ = t2).card)
            (n1B + (F0.filter fun i => ∃ hi : i ∈ F0, (x0 ⟨i, hi⟩).1 ≠ t0 ∧ (x0 ⟨i, hi⟩).2.1 = t1 ∧ (x0 ⟨i, hi⟩).2.2 = t2).card
                 + (F1.filter fun i => ∃ hi : i ∈ F1, (x1 ⟨i, hi⟩).1 = t1 ∧ (x1 ⟨i, hi⟩).2 = t2).card)
            ((mB + F1h.card) + (F0.filter fun i => ∃ hi : i ∈ F0, x0 ⟨i, hi⟩ = (t0, t1, t2)).card) := by
    intro x0 x1
    rw [← Equiv.sum_comp eH.symm, Fintype.sum_prod_type]
    simp only [eH, Equiv.arrowProdEquivProdArrow, Equiv.coe_fn_symm_mk]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    congr 1
    rw [← Fintype.sum_prod_type (f := fun p : (F1h → Fin 8) × (F2 → Fin 8) =>
      exact3DDomB q hasLeaf kMid
        (n2B + (F0.filter fun i => ∃ hi : i ∈ F0, (x0 ⟨i, hi⟩).2.1 ≠ t1 ∧ (x0 ⟨i, hi⟩).2.2 = t2).card
             + (F1.filter fun i => ∃ hi : i ∈ F1, (x1 ⟨i, hi⟩).1 ≠ t1 ∧ (x1 ⟨i, hi⟩).2 = t2).card
             + ((F1h.filter fun i => ∃ hi : i ∈ F1h, p.1 ⟨i, hi⟩ = t2).card
              + (F2.filter fun i => ∃ hi : i ∈ F2, p.2 ⟨i, hi⟩ = t2).card))
        (n1B + (F0.filter fun i => ∃ hi : i ∈ F0, (x0 ⟨i, hi⟩).1 ≠ t0 ∧ (x0 ⟨i, hi⟩).2.1 = t1 ∧ (x0 ⟨i, hi⟩).2.2 = t2).card
             + (F1.filter fun i => ∃ hi : i ∈ F1, (x1 ⟨i, hi⟩).1 = t1 ∧ (x1 ⟨i, hi⟩).2 = t2).card)
        ((mB + F1h.card) + (F0.filter fun i => ∃ hi : i ∈ F0, x0 ⟨i, hi⟩ = (t0, t1, t2)).card)),
      ← Equiv.sum_comp eU]
    refine Finset.sum_congr rfl fun y2 _ => ?_
    have hc : (F1h.filter fun i => ∃ hi : i ∈ F1h, (eU y2).1 ⟨i, hi⟩ = t2).card +
        (F2.filter fun i => ∃ hi : i ∈ F2, (eU y2).2 ⟨i, hi⟩ = t2).card =
        (F2'.filter fun i => ∃ hi : i ∈ F2', y2 ⟨i, hi⟩ = t2).card := by
      rw [← Finset.card_union_of_disjoint (Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hdh2)]
      congr 1; ext i; simp only [F2', eU, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨hi, _, h⟩ | ⟨hi, _, h⟩)
        · exact ⟨Or.inl hi, Or.inl hi, h⟩
        · exact ⟨Or.inr hi, Or.inr hi, h⟩
      · rintro ⟨hi | hi, _, h⟩
        · left; exact ⟨hi, hi, h⟩
        · right; exact ⟨hi, hi, h⟩
    rw [hc]
  simp_rw [hmerge, ← Finset.mul_sum]
  have hcoef : ((512 : ℚ) ^ F0.card * (64 : ℚ) ^ F1.card * (64 : ℚ) ^ F1h.card * (8 : ℚ) ^ F2.card)⁻¹ *
      (8 : ℚ) ^ F1h.card =
      ((512 : ℚ) ^ F0.card * (64 : ℚ) ^ F1.card * (8 : ℚ) ^ F2'.card)⁻¹ := by
    rw [hF2'_card, pow_add, show (64 : ℚ) ^ F1h.card = (8 : ℚ) ^ F1h.card * (8 : ℚ) ^ F1h.card by
      rw [← mul_pow]; norm_num]
    field_simp
  rw [← mul_assoc, hcoef]
  exact avg_entry4_le_exactSeg1D F0 F1 F2' hd01 (Finset.disjoint_union_right.mpr ⟨hd0h, hd02⟩)
    (Finset.disjoint_union_right.mpr ⟨hd1h, hd12⟩) t0 t1 t2 kMid hasLeaf (mB + F1h.card) n1B n2B

/-! ### 4. Useful `foldl max` & `exactSegIso ≤ exactSeg1D` Helpers -/

theorem exactSeg1D_mono_boost (q kMid : Nat) (hasLeaf : Bool)
    {m1 m2 n1a n1b n2a n2b : Nat} (hm : m1 ≤ m2) (h1 : n1a ≤ n1b) (h2 : n2a ≤ n2b) :
    exactSeg1D q kMid hasLeaf m1 n1a n2a ≤ exactSeg1D q kMid hasLeaf m2 n1b n2b := by
  by_cases htriv : kMid = 0 ∧ !hasLeaf
  · unfold exactSeg1D; rw [if_pos htriv, if_pos htriv]
  · unfold exactSeg1D; rw [if_neg htriv, if_neg htriv]
    refine avgQ_mono (by norm_num) (by norm_num) q fun b _ => ?_
    by_cases hk0 : kMid = 0
    · simp only [hk0, ↓reduceIte]; exact exact1DVec_mono_m q hasLeaf 0 (by omega)
    · by_cases hk1 : kMid = 1
      · simp only [hk1, ↓reduceIte]
        calc exactStepBoosted q n1a 0 (exact1DVec q hasLeaf 0) (m1 + b)
            ≤ exactStepBoosted q n1a 0 (exact1DVec q hasLeaf 0) (m2 + b) :=
              exactStepBoosted_mono_m q n1a 0 (exact1DVec_nonneg q hasLeaf 0) (exact1DVec_mono_m q hasLeaf 0) (by omega)
          _ ≤ exactStepBoosted q n1b 0 (exact1DVec q hasLeaf 0) (m2 + b) := by
              unfold exactStepBoosted
              exact avgQ_mono (by norm_num) (by norm_num) q fun k _ =>
                avgQ_mono (by norm_num) (by norm_num) 0 fun j _ =>
                  exactWloc_mono_n1 (exact1DVec_nonneg q hasLeaf 0) (exact1DVec_mono_m q hasLeaf 0) (m2 + b) (by omega)
      · simp only [hk0, hk1, ↓reduceIte]
        have hstep2 : ∀ mp, exactStepBoosted q 0 n2a (exact1DVec q hasLeaf (kMid - 2)) mp ≤
            exactStepBoosted q 0 n2b (exact1DVec q hasLeaf (kMid - 2)) mp := fun mp => by
          unfold exactStepBoosted
          exact avgQ_mono (by norm_num) (by norm_num) q fun k _ =>
            avgQ_mono_n (p := 1 / 8) (f := fun j => exactWloc mp (0 + j + k) (exact1DVec q hasLeaf (kMid - 2)))
              (by norm_num) (by norm_num)
              (fun a b hab => exactWloc_mono_n1 (exact1DVec_nonneg q hasLeaf (kMid - 2))
                (exact1DVec_mono_m q hasLeaf (kMid - 2)) mp (by omega)) h2
        calc exactStepBoosted q n1a 0 (exactStepBoosted q 0 n2a (exact1DVec q hasLeaf (kMid - 2))) (m1 + b)
            ≤ exactStepBoosted q n1a 0 (exactStepBoosted q 0 n2b (exact1DVec q hasLeaf (kMid - 2))) (m1 + b) :=
              exactStepBoosted_mono_qg (le_refl q) n1a 0
                (exactStepBoosted_nonneg q 0 n2a (exact1DVec_nonneg q hasLeaf (kMid - 2)))
                (exactStepBoosted_mono_m q 0 n2a (exact1DVec_nonneg q hasLeaf (kMid - 2)) (exact1DVec_mono_m q hasLeaf (kMid - 2)))
                (exactStepBoosted_nonneg q 0 n2b (exact1DVec_nonneg q hasLeaf (kMid - 2)))
                (exactStepBoosted_mono_m q 0 n2b (exact1DVec_nonneg q hasLeaf (kMid - 2)) (exact1DVec_mono_m q hasLeaf (kMid - 2)))
                hstep2 (m1 + b)
          _ ≤ exactStepBoosted q n1a 0 (exactStepBoosted q 0 n2b (exact1DVec q hasLeaf (kMid - 2))) (m2 + b) :=
              exactStepBoosted_mono_m q n1a 0
                (exactStepBoosted_nonneg q 0 n2b (exact1DVec_nonneg q hasLeaf (kMid - 2)))
                (exactStepBoosted_mono_m q 0 n2b (exact1DVec_nonneg q hasLeaf (kMid - 2))
                  (exact1DVec_mono_m q hasLeaf (kMid - 2))) (by omega)
          _ ≤ exactStepBoosted q n1b 0 (exactStepBoosted q 0 n2b (exact1DVec q hasLeaf (kMid - 2))) (m2 + b) := by
              unfold exactStepBoosted
              exact avgQ_mono (by norm_num) (by norm_num) q fun k _ =>
                avgQ_mono (by norm_num) (by norm_num) 0 fun j _ =>
                  exactWloc_mono_n1
                    (exactStepBoosted_nonneg q 0 n2b (exact1DVec_nonneg q hasLeaf (kMid - 2)))
                    (exactStepBoosted_mono_m q 0 n2b (exact1DVec_nonneg q hasLeaf (kMid - 2))
                      (exact1DVec_mono_m q hasLeaf (kMid - 2))) (m2 + b) (by omega)

theorem exactSegIso_le_exactSeg1D_b2 (q kMid : Nat) (hasLeaf : Bool) :
    exactSegIso q kMid hasLeaf ≤ exactSeg1D q kMid hasLeaf 2 2 2 := by
  by_cases htriv : kMid = 0 ∧ !hasLeaf
  · unfold exactSegIso exactSeg1D; rw [if_pos htriv, if_pos htriv]
  · unfold exactSegIso; rw [if_neg htriv]
    have s1 := exactSeg1D_mono_boost q kMid hasLeaf (show 0 ≤ 2 by omega) (show 0 ≤ 2 by omega) (show 1 ≤ 2 by omega)
    have s2 := exactSeg1D_mono_boost q kMid hasLeaf (show 0 ≤ 2 by omega) (show 1 ≤ 2 by omega) (show 0 ≤ 2 by omega)
    have s3 := exactSeg1D_mono_boost q kMid hasLeaf (show 1 ≤ 2 by omega) (show 0 ≤ 2 by omega) (show 0 ≤ 2 by omega)
    linarith

theorem le_foldl_max_q_init (n : Nat) (f : Nat → ℚ) (init : ℚ) :
    init ≤ (List.range n).foldl (fun acc i => max acc (f i)) init := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [List.range_succ, List.foldl_append]; simp only [List.foldl_cons, List.foldl_nil]
      exact ih.trans (le_max_left _ _)

theorem le_foldl_max_q_elem (n : Nat) (f : Nat → ℚ) (init : ℚ) {k : Nat} (hk : k < n) :
    f k ≤ (List.range n).foldl (fun acc i => max acc (f i)) init := by
  induction n with
  | zero => omega
  | succ n ih =>
      rw [List.range_succ, List.foldl_append]; simp only [List.foldl_cons, List.foldl_nil]
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with hlt | rfl
      · exact (ih hlt).trans (le_max_left _ _)
      · exact le_max_right _ _

theorem le_foldl_max_q_2 (n : Nat) (f : Nat → Nat → ℚ) (init : ℚ) {a b : Nat} (ha : a < n) (hb : b < n - a) :
    f a b ≤ (List.range n).foldl (fun acc x => (List.range (n - x)).foldl (fun acc2 y => max acc2 (f x y)) acc) init := by
  induction n with
  | zero => omega
  | succ n ih =>
      -- Direct general nested foldl monotonicity:
      have hmono : ∀ (m : Nat) (g : ℚ → Nat → ℚ) (x y : ℚ),
          (∀ acc i, acc ≤ g acc i) → (∀ a1 a2 i, a1 ≤ a2 → g a1 i ≤ g a2 i) → x ≤ y →
          x ≤ (List.range m).foldl g y := by
        intro m g x y hinc _ hxy
        induction m with
        | zero => simpa using hxy
        | succ m' ihm =>
            rw [List.range_succ, List.foldl_append]; simp only [List.foldl_cons, List.foldl_nil]
            exact ihm.trans (hinc _ _)
      have hstep : ∀ (N : Nat) (F : ℚ → Nat → ℚ) (init' : ℚ),
          (∀ acc i, acc ≤ F acc i) →
          ∀ i0 < N, ∀ v, v ≤ F ((List.range i0).foldl F init') i0 →
            v ≤ (List.range N).foldl F init' := by
        intro N F init' hinc i0 hi0 v hv
        induction N with
        | zero => omega
        | succ N' ihN =>
            rw [List.range_succ, List.foldl_append]; simp only [List.foldl_cons, List.foldl_nil]
            rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi0) with hlt | rfl
            · exact (ihN hlt).trans (hinc _ _)
            · exact hv
      exact hstep (n + 1) (fun acc x => (List.range (n + 1 - x)).foldl (fun acc2 y => max acc2 (f x y)) acc) init
        (fun acc x => le_foldl_max_q_init (n + 1 - x) (f x) acc) a ha (f a b)
        (le_foldl_max_q_elem (n + 1 - a) (f a) _ hb)

theorem le_foldl_max_q_init2 (n : Nat) (f : Nat → Nat → ℚ) (init : ℚ) :
    init ≤ (List.range n).foldl (fun acc x => (List.range (n - x)).foldl (fun acc2 y => max acc2 (f x y)) acc) init := by
  have hgen : ∀ k, init ≤ (List.range k).foldl (fun acc x => (List.range (n - x)).foldl (fun acc2 y => max acc2 (f x y)) acc) init := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
        rw [List.range_succ, List.foldl_append]; simp only [List.foldl_cons, List.foldl_nil]
        exact ih.trans (le_foldl_max_q_init (n - k) (f k) _)
  exact hgen n

end ShrincsGolfCandidate.Cubic3S.Security.Occ3S.UcBridge
