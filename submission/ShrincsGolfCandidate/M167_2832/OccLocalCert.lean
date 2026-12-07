import ShrincsGolfCandidate.M167_2832.OccLocal
import ShrincsGolfCandidate.M167_2832.OccLocalDataL
import ShrincsGolfCandidate.M167_2832.OccLocalWCut0
import ShrincsGolfCandidate.M167_2832.OccLocalWCutM
import ShrincsGolfCandidate.M167_2832.OccLocalWCutL

/-!
# `M167_2832` Certified Local Coverage Bounds (`OccLocalCert.lean`), weighted codeword law

Connects the exact inclusion-exclusion machinery in `OccLocal` and the kernel-checked `2^160`
tables in `OccLocalDataL` (`locGL160`, `tvL160`) to:
1. **Weighted guardless rounds** (`shape0` for `r = 0`, `shapeM` for `r = 1..10`): rank-uniform digests
   read through a rank map `word : R → ValidCW sh` whose fibers have the row multiplicities `W`
   (`OccLocalWCut0.wt0`, `Wt0 = 512`; `OccLocalWCutM.wtM`, `WtM = 2000`; `enumCW4` order):
   `guardlessLocalBoundW0` / `guardlessLocalBoundWM` (card form) and `guardless_local_avg_W0` / `_WM`
   (the `umean` statement, unfolded): 3-population Model E coverage fraction `≤ locGL160 is0 v o u / 2^160`.
   - Weighted miss sums: ONE Kronecker-packed GMP product per shape holds every 4D prefix sum of `W`
     (`coeff_prefix4`); `cutK` reads the cut sums off it (`cutK_eq`), shared sibling-block identity
     (`allMiss_otherMeetsGL_eq_blocks`, also used by `card_allMiss_otherMeetsGL`).
   - Weighted `sVoVal` cells: `sVo_identity` from one packed Horner equality per shape (`row0_chk` /
     `rowM_chk`, radix `placeBaseGL = 2^104 > WtM^7 * 15^6`).
   - Row-generic core: `guardlessLocalBoundW_gen` (shape caps, weight list, radix, data as parameters).
2. `lgtLocalEq` and `lgtLocalBound` (`shapeL` for `r = 11`, Mode 3 `L = 2` guarded + `lgt`, uniform):
   averaged over `Fin 4 × ValidCW shapeL`, coverage fraction `≤ tvL160 m / 2^160`.
-/

namespace ShrincsGolfCandidate.M167_2832.OccLocalCert

open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.BgsCode
open ShrincsGolfCandidate.M167_2832.OccOwner
open ShrincsGolfCandidate.M167_2832.OccLocal
open ShrincsGolfCandidate.M167_2832.OccLocalDataL
open scoped BigOperators

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 10000
set_option linter.constructorNameAsVariable false

/-! ### 1. Computable Finite Geometry & Horner Certification (Before `Classical`) -/

private theorem divDepth_before_gl : ∀ (l x : Fin 16) (d j : Fin 4),
    inSibBlock d l x → j.val < d.val → inSameSubtree j l x := by decide

private theorem divDepth_after_gl : ∀ (l x : Fin 16) (d j : Fin 4),
    inSibBlock d l x → d.val < j.val → ¬ inSibBlock j l x ∧ ¬ inSameSubtree j l x := by decide

private theorem divDepth_not_both_gl : ∀ (l x : Fin 16) (j : Fin 4),
    inSameSubtree j l x → ¬ inSibBlock j l x := by decide

private theorem divDepth_refl_gl : ∀ (l : Fin 16) (j : Fin 4), inSameSubtree j l l := by decide

private theorem fin4_ne_split : ∀ (l x : Fin 4), x ≠ l →
    (x.val / 2 = (l.val / 2) ^^^ 1 ∧ x.val ≠ l.val ^^^ 1 ∧ x.val / 2 ≠ l.val / 2) ∨
    (x.val = l.val ^^^ 1 ∧ x.val / 2 = l.val / 2 ∧ x.val / 2 ≠ (l.val / 2) ^^^ 1) := by decide

private theorem fin4_oppHalf_card : ∀ l : Fin 4,
    (Finset.univ.filter fun x : {y : Fin 4 // y ≠ l} => x.val.val / 2 = (l.val / 2) ^^^ 1).card = 2 := by
  decide

private theorem fin4_sibLeaf_card : ∀ l : Fin 4,
    (Finset.univ.filter fun x : {y : Fin 4 // y ≠ l} => x.val.val = l.val ^^^ 1).card = 1 := by
  decide

private theorem fin4_self_checks : ∀ l : Fin 4,
    l.val / 2 ≠ (l.val / 2) ^^^ 1 ∧ l.val ≠ l.val ^^^ 1 := by decide

/-! #### 1a. Guardless `2^104`-Radix Horner Packer for `sVoVal` (`shape0` & `shapeM`) -/

/-- Horner radix of the guardless cells, widened to `2^104` for the weighted law
    (`WtM^7 * 15^6 = 2000^7 * 15^6 ≈ 1.46e30 > 2^96`; round 0 `512^7 * 15^6 ≈ 1.05e26`). -/
def placeBaseGL : Nat := 2 ^ 104
abbrev Cell := Nat × Nat

def fSeries (x : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => 1 + x * fSeries x n

def glIndices (v start n : Nat) : List Cell := (List.range' start n).map fun o => (v, o)
def glBands (vs : List Nat) : List Cell := vs.flatMap fun v => glIndices v 0 (7 - v)
def schedGL : List Cell := glBands [0, 1, 2, 3, 4, 5, 6]

def placeGL : List Cell → (Cell → Nat) → Nat
  | [], _ => 0
  | c :: cs, f => f c + placeBaseGL * placeGL cs f

theorem placeGL_cat (xs ys : List Cell) (f : Cell → Nat) :
    placeGL (xs ++ ys) f = placeGL xs f + placeBaseGL ^ xs.length * placeGL ys f := by
  induction xs with
  | nil => simp [placeGL]
  | cons x xs ih => simp only [List.cons_append, placeGL, List.length_cons, ih, pow_succ]; ring

theorem placeGL_list_sum {α : Type*} (l : List α) (cs : List Cell) (f : α → Cell → Nat) :
    placeGL cs (fun c => (l.map (f · c)).sum) = (l.map (fun a => placeGL cs (f a))).sum := by
  induction l with
  | nil =>
    induction cs with
    | nil => rfl
    | cons _ _ ih => simp only [List.map_nil, List.sum_nil] at ih ⊢; simp [placeGL, ih]
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ← ih]; clear ih
    induction cs with
    | nil => simp [placeGL]
    | cons c cs ihc => simp only [placeGL, ihc]; ring

def glMonomial (a d : Nat) (c : Cell) : Nat := a ^ c.1 * d ^ c.2

theorem glBlock_horner (a d v start n : Nat) :
    placeGL (glIndices v start n) (glMonomial a d) =
      a ^ v * d ^ start * fSeries (placeBaseGL * d) n := by
  induction n generalizing start with
  | zero => simp [glIndices, List.range', placeGL, fSeries]
  | succ n ih =>
    rw [show glIndices v start (n + 1) = (v, start) :: glIndices v (start + 1) n by
      simp [glIndices, List.range'_succ]]
    simp only [placeGL, ih, glMonomial, fSeries, pow_succ]
    ring

def glBandHorner (a d : Nat) : List Nat → Nat
  | [] => 0
  | v :: vs => a ^ v * fSeries (placeBaseGL * d) (7 - v) + placeBaseGL ^ (7 - v) * glBandHorner a d vs

theorem glBand_horner (a d : Nat) (vs : List Nat) :
    placeGL (glBands vs) (glMonomial a d) = glBandHorner a d vs := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    simp only [glBands, List.flatMap_cons] at ih ⊢
    rw [placeGL_cat, glBlock_horner, ih]
    simp only [glIndices, List.length_map, List.length_range', glBandHorner, pow_zero, mul_one]

theorem placeGL_injective {cs : List Cell} {f g : Cell → Nat}
    (hf : ∀ c ∈ cs, f c < placeBaseGL)
    (hg : ∀ c ∈ cs, g c < placeBaseGL)
    (h : placeGL cs f = placeGL cs g) : ∀ c ∈ cs, f c = g c := by
  induction cs with
  | nil => simp
  | cons x xs ih =>
    have hf0 := hf x (List.mem_cons_self ..)
    have hg0 := hg x (List.mem_cons_self ..)
    change f x + placeBaseGL * placeGL xs f = g x + placeBaseGL * placeGL xs g at h
    have hm := congrArg (fun n : Nat => n % placeBaseGL) h
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hf0, Nat.mod_eq_of_lt hg0] at hm
    have hn : 0 < placeBaseGL := by decide
    have htl : placeGL xs f = placeGL xs g :=
      Nat.eq_of_mul_eq_mul_left hn (Nat.add_left_cancel (by rw [hm] at h; exact h))
    intro c hc
    rcases List.mem_cons.mp hc with rfl | ht
    · exact hm
    · exact ih (fun a ha => hf a (List.mem_cons_of_mem x ha))
        (fun a ha => hg a (List.mem_cons_of_mem x ha)) htl c ht

/-- Fast direct 4-digit guardless miss counter (uniform; generic in the shape, data-free). Kept for the
    pair-side certificate, which reads `shapeMissGL4` / `pairAD_GL4` / `fastTermGL4` from this module. -/
def shapeMissGL4 (c0 c1 c2 c3 E d0 d1 d2 d3 mask dCut : Nat) : Nat :=
  if dCut < 4 && ((mask &&& (1 <<< dCut)) != 0) then 0
  else
    let b0 := if ((mask &&& 1) != 0) && 0 < dCut then d0 else c0 + 1
    let b1 := if ((mask &&& 2) != 0) && 1 < dCut then d1 else c1 + 1
    let b2 := if ((mask &&& 4) != 0) && 2 < dCut then d2 else c2 + 1
    let b3 := if ((mask &&& 8) != 0) && 3 < dCut then d3 else c3 + 1
    Coeff.coeff E (Coeff.geom b0 * Coeff.geom b1 * Coeff.geom b2 * Coeff.geom b3)

def pairAD_GL4 (c0 c1 c2 c3 E mask : Nat) : List Nat → Nat × Nat
  | [d0, d1, d2, d3] =>
    let a := shapeMissGL4 c0 c1 c2 c3 E d0 d1 d2 d3 mask 4
    let d := 8 * shapeMissGL4 c0 c1 c2 c3 E d0 d1 d2 d3 mask 0 +
             4 * shapeMissGL4 c0 c1 c2 c3 E d0 d1 d2 d3 mask 1 +
             2 * shapeMissGL4 c0 c1 c2 c3 E d0 d1 d2 d3 mask 2 +
             1 * shapeMissGL4 c0 c1 c2 c3 E d0 d1 d2 d3 mask 3
    (a, d)
  | _ => (0, 0)

def fastTermGL4 (c0 c1 c2 c3 E mask : Nat) (e : List Nat) : Nat :=
  let ad := pairAD_GL4 c0 c1 c2 c3 E mask e
  glBandHorner ad.1 ad.2 [0, 1, 2, 3, 4, 5, 6]


/-! #### 1b. Round-11 LGT `2^80`-Radix Horner Packer (`shapeL`, 27 cells `1 ≤ m ≤ 6, 0 ≤ v ≤ m`, weighted `WtL = 512`) -/

def placeBaseLGT : Nat := 2 ^ 80

def lgtIndices (m start n : Nat) : List Cell := (List.range' start n).map fun o => (m, m - o)
-- Simpler: index by `(v, o)` with `1 ≤ v + o ≤ 6`, i.e., `v = 0` has `o ∈ 1..6`, `v ∈ 1..6` has `o ∈ 0..6-v`.
def lgtBand (v : Nat) : List Cell :=
  if v = 0 then (List.range' 1 6).map fun o => (0, o)
  else (List.range' 0 (7 - v)).map fun o => (v, o)

def schedLGT : List Cell := ([0, 1, 2, 3, 4, 5, 6] : List Nat).flatMap lgtBand

def placeLGT : List Cell → (Cell → Int) → Int
  | [], _ => 0
  | c :: cs, f => f c + (placeBaseLGT : Int) * placeLGT cs f

theorem placeLGT_cat (xs ys : List Cell) (f : Cell → Int) :
    placeLGT (xs ++ ys) f = placeLGT xs f + (placeBaseLGT : Int) ^ xs.length * placeLGT ys f := by
  induction xs with
  | nil => simp [placeLGT]
  | cons x xs ih => simp only [List.cons_append, placeLGT, List.length_cons, ih, pow_succ]; ring

theorem placeLGT_list_sum {α : Type*} (l : List α) (cs : List Cell) (f : α → Cell → Int) :
    placeLGT cs (fun c => (l.map (f · c)).sum) = (l.map (fun a => placeLGT cs (f a))).sum := by
  induction l with
  | nil =>
    induction cs with
    | nil => rfl
    | cons _ _ ih => simp only [List.map_nil, List.sum_nil] at ih ⊢; simp [placeLGT, ih]
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ← ih]; clear ih
    induction cs with
    | nil => simp [placeLGT]
    | cons c cs ihc => simp only [placeLGT, ihc]; ring

theorem placeLGT_mul_const (k : Int) (cs : List Cell) (f : Cell → Int) :
    placeLGT cs (fun c => k * f c) = k * placeLGT cs f := by
  induction cs with
  | nil => simp [placeLGT]
  | cons c cs ih => simp only [placeLGT, ih]; ring

theorem placeLGT_sum {α : Type*} (s : Finset α) (cs : List Cell) (f : α → Cell → Int) :
    placeLGT cs (fun c => ∑ a ∈ s, f a c) = ∑ a ∈ s, placeLGT cs (f a) := by
  induction cs with
  | nil => simp [placeLGT]
  | cons c cs ih => simp only [placeLGT, ih, Finset.mul_sum, Finset.sum_add_distrib]

def lgtMonomial (a d : Nat) (c : Cell) : Int := (a ^ c.1 * d ^ c.2 : Nat)

theorem lgtBlock_horner (a d v start n : Nat) :
    placeLGT ((List.range' start n).map fun o => (v, o)) (lgtMonomial a d) =
      ((a ^ v * d ^ start * fSeries (placeBaseLGT * d) n : Nat) : Int) := by
  induction n generalizing start with
  | zero => simp [List.range', placeLGT, fSeries]
  | succ n ih =>
    rw [show (List.range' start (n + 1)).map (fun o => (v, o)) =
        (v, start) :: (List.range' (start + 1) n).map (fun o => (v, o)) by
      simp [List.range'_succ]]
    simp only [placeLGT, ih, lgtMonomial, fSeries, pow_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    ring

def lgtHornerAll (a d : Nat) : Nat :=
  let b0 := d * fSeries (placeBaseLGT * d) 6
  let rest := ([1, 2, 3, 4, 5, 6] : List Nat).foldr (fun v acc =>
    a ^ v * fSeries (placeBaseLGT * d) (7 - v) + placeBaseLGT ^ (7 - v) * acc) 0
  b0 + placeBaseLGT ^ 6 * rest

theorem lgtSched_horner (a d : Nat) :
    placeLGT schedLGT (lgtMonomial a d) = (lgtHornerAll a d : Int) := by
  have h1 : ∀ (vs : List Nat), (∀ v ∈ vs, v ≠ 0) →
      placeLGT (vs.flatMap lgtBand) (lgtMonomial a d) =
        ((vs.foldr (fun v acc =>
          a ^ v * fSeries (placeBaseLGT * d) (7 - v) + placeBaseLGT ^ (7 - v) * acc) 0 : Nat) : Int) := by
    intro vs; induction vs with
    | nil => intro _; rfl
    | cons v vs ih =>
      intro hv
      have hv0 : v ≠ 0 := hv v (List.mem_cons_self ..)
      simp only [List.flatMap_cons, List.foldr_cons]
      rw [placeLGT_cat, ih (fun u hu => hv u (List.mem_cons_of_mem v hu))]
      simp only [lgtBand, if_neg hv0, List.length_map, List.length_range',
        lgtBlock_horner, pow_zero, mul_one, Nat.cast_add, Nat.cast_mul, Nat.cast_pow]
  unfold lgtHornerAll
  rw [show schedLGT = lgtBand 0 ++ ([1, 2, 3, 4, 5, 6] : List Nat).flatMap lgtBand from rfl]
  rw [placeLGT_cat, h1 [1, 2, 3, 4, 5, 6] (by decide)]
  simp only [lgtBand, ↓reduceIte, List.length_map, List.length_range',
    lgtBlock_horner, pow_zero, one_mul, pow_one, Nat.cast_add, Nat.cast_mul, Nat.cast_pow]

theorem placeLGT_injective {cs : List Cell} {f g : Cell → Int}
    (hf : ∀ c ∈ cs, 0 ≤ f c ∧ f c < placeBaseLGT)
    (hg : ∀ c ∈ cs, 0 ≤ g c ∧ g c < placeBaseLGT)
    (h : placeLGT cs f = placeLGT cs g) : ∀ c ∈ cs, f c = g c := by
  induction cs with
  | nil => simp
  | cons x xs ih =>
    have hf0 := hf x (List.mem_cons_self ..)
    have hg0 := hg x (List.mem_cons_self ..)
    change f x + (placeBaseLGT : Int) * placeLGT xs f = g x + (placeBaseLGT : Int) * placeLGT xs g at h
    have hm := congrArg (fun n : Int => n % placeBaseLGT) h
    simp only [Int.add_mul_emod_self_left, Int.emod_eq_of_lt hf0.1 hf0.2,
      Int.emod_eq_of_lt hg0.1 hg0.2] at hm
    have hn : (placeBaseLGT : Int) ≠ 0 := by decide
    rw [hm, add_right_inj, mul_right_inj' hn] at h
    intro c hc
    rcases List.mem_cons.mp hc with rfl | ht
    · exact hm
    · exact ih (fun a ha => hf a (List.mem_cons_of_mem x ha))
        (fun a ha => hg a (List.mem_cons_of_mem x ha)) h c ht

def lgtUnredNum (c : Cell) : Nat :=
  let f := OccLocalTablesL.localFractionLGT (c.1 + c.2) c.1
  (512 ^ (c.1 + c.2 + 1) * 3 ^ c.2) * f.1 / f.2

theorem lgtUnredNum_ok :
    schedLGT.all (fun c =>
      let f := OccLocalTablesL.localFractionLGT (c.1 + c.2) c.1
      decide (0 < f.2 ∧
        lgtUnredNum c * f.2 = f.1 * (512 ^ (c.1 + c.2 + 1) * 3 ^ c.2) ∧
        lgtUnredNum c < placeBaseLGT)) = true := by
  decide +kernel

private theorem schedLGT_bounds :
    schedLGT.all (fun c => decide (1 ≤ c.1 + c.2 ∧ c.1 + c.2 ≤ 6)) = true := by decide

private theorem mem_schedLGT_of {v o : Nat} (h1 : 1 ≤ v + o) (h6 : v + o ≤ 6) : (v, o) ∈ schedLGT := by
  have hv : v ≤ 6 := by omega
  have ho : o ≤ 6 := by omega
  interval_cases v <;> interval_cases o <;> first | omega | decide

private theorem localFractionLGT_den_pos_range :
    (List.range 6).all (fun i =>
      (List.range (i + 2)).all fun v =>
        decide (0 < (OccLocalTablesL.localFractionLGT (i + 1) v).2)) = true := by
  decide

/-- The row radix bound (`2000` is the larger weight total). -/
theorem gl_bound_lt_placeBaseGL : 2000 ^ 7 * 15 ^ 6 < placeBaseGL := by decide
private theorem lgt_bound_lt_placeBaseLGT : 512 ^ 7 * 3 ^ 6 < placeBaseLGT := by decide
private theorem maskOfFinset_finsetOfMask_4_cert :
    ∀ m : Fin 16, maskOfFinset (finsetOfMask (n := 4) m.val) = m.val := by decide

theorem card_validCW_shape0 : Fintype.card (ValidCW shape0) = 402 := by
  have h := sum_validCW0_eq_enum (fun _ => (1 : Nat))
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at h
  exact h.trans (by decide +kernel)

theorem card_validCW_shapeM : Fintype.card (ValidCW shapeM) = 212 := by
  have h := sum_validCWM_eq_enum (fun _ => (1 : Nat))
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at h
  exact h.trans (by decide +kernel)

theorem card_validCW_shapeL : Fintype.card (ValidCW shapeL) = 171 := by
  have h := sum_validCWL_eq_enum (fun _ => (1 : Nat))
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at h
  exact h.trans (by decide +kernel)

/-! #### 1c. Weighted miss sums: Kronecker-packed 4D prefix sums (computable, row-generic) -/

/-- Mixed-radix key of a 4-digit vector. -/
def key4 (R0 R1 R2 x0 x1 x2 x3 : ℕ) : ℕ := x0 + R0 * (x1 + R1 * (x2 + R2 * x3))

theorem key4_add (R0 R1 R2 x0 x1 x2 x3 y0 y1 y2 y3 : ℕ) :
    key4 R0 R1 R2 x0 x1 x2 x3 + key4 R0 R1 R2 y0 y1 y2 y3 =
      key4 R0 R1 R2 (x0 + y0) (x1 + y1) (x2 + y2) (x3 + y3) := by
  unfold key4; ring

private theorem mixed_step {R x y X Y : ℕ} (hx : x < R) (hy : y < R) (h : x + R * X = y + R * Y) :
    x = y ∧ X = Y := by
  have hR : 0 < R := by omega
  have e : x = y := by
    have h1 := congrArg (· % R) h
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at h1
    exact h1
  subst e
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_left hR (Nat.add_left_cancel h)⟩

theorem key4_inj {R0 R1 R2 x0 x1 x2 x3 y0 y1 y2 y3 : ℕ}
    (hx0 : x0 < R0) (hy0 : y0 < R0) (hx1 : x1 < R1) (hy1 : y1 < R1) (hx2 : x2 < R2) (hy2 : y2 < R2)
    (h : key4 R0 R1 R2 x0 x1 x2 x3 = key4 R0 R1 R2 y0 y1 y2 y3) :
    x0 = y0 ∧ x1 = y1 ∧ x2 = y2 ∧ x3 = y3 := by
  unfold key4 at h
  obtain ⟨e0, h⟩ := mixed_step hx0 hy0 h
  obtain ⟨e1, h⟩ := mixed_step hx1 hy1 h
  obtain ⟨e2, h⟩ := mixed_step hx2 hy2 h
  exact ⟨e0, e1, e2, h⟩

/-- One coordinate's prefix factor `∑_{t < n} base ^ (s * t)`. -/
def gS (s n : ℕ) : ℕ := ∑ t ∈ Finset.range n, Coeff.base ^ (s * t)

/-- Computable (kernel) form of `gS`. -/
def gSL (s n : ℕ) : ℕ := ((List.range n).map (fun t => Coeff.base ^ (s * t))).sum

theorem gSL_eq (s n : ℕ) : gSL s n = gS s n := by
  unfold gSL gS
  exact list_sum_map_range n _

/-- The box of offsets `t ≤ c` as a Finset of nested pairs. -/
def tBox (c0 c1 c2 c3 : ℕ) : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
  (Finset.range (c0 + 1) ×ˢ Finset.range (c1 + 1)) ×ˢ (Finset.range (c2 + 1) ×ˢ Finset.range (c3 + 1))

/-- Product of the four prefix factors = sum over the offset box of `base ^ key t`. -/
theorem gS_prod (R0 R1 R2 c0 c1 c2 c3 : ℕ) :
    gS 1 (c0 + 1) * gS R0 (c1 + 1) * gS (R0 * R1) (c2 + 1) * gS (R0 * R1 * R2) (c3 + 1) =
      ∑ t ∈ tBox c0 c1 c2 c3, Coeff.base ^ key4 R0 R1 R2 t.1.1 t.1.2 t.2.1 t.2.2 := by
  have h01 : gS 1 (c0 + 1) * gS R0 (c1 + 1) =
      ∑ p ∈ Finset.range (c0 + 1) ×ˢ Finset.range (c1 + 1),
        Coeff.base ^ (1 * p.1) * Coeff.base ^ (R0 * p.2) := by
    unfold gS; rw [Finset.sum_mul_sum, Finset.sum_product]
  have h23 : gS (R0 * R1) (c2 + 1) * gS (R0 * R1 * R2) (c3 + 1) =
      ∑ q ∈ Finset.range (c2 + 1) ×ˢ Finset.range (c3 + 1),
        Coeff.base ^ (R0 * R1 * q.1) * Coeff.base ^ (R0 * R1 * R2 * q.2) := by
    unfold gS; rw [Finset.sum_mul_sum, Finset.sum_product]
  calc gS 1 (c0 + 1) * gS R0 (c1 + 1) * gS (R0 * R1) (c2 + 1) * gS (R0 * R1 * R2) (c3 + 1)
      = (gS 1 (c0 + 1) * gS R0 (c1 + 1)) * (gS (R0 * R1) (c2 + 1) * gS (R0 * R1 * R2) (c3 + 1)) := by
        ring
    _ = (∑ p ∈ Finset.range (c0 + 1) ×ˢ Finset.range (c1 + 1),
          Coeff.base ^ (1 * p.1) * Coeff.base ^ (R0 * p.2)) *
        (∑ q ∈ Finset.range (c2 + 1) ×ˢ Finset.range (c3 + 1),
          Coeff.base ^ (R0 * R1 * q.1) * Coeff.base ^ (R0 * R1 * R2 * q.2)) := by rw [h01, h23]
    _ = ∑ p ∈ Finset.range (c0 + 1) ×ˢ Finset.range (c1 + 1),
          ∑ q ∈ Finset.range (c2 + 1) ×ˢ Finset.range (c3 + 1),
            (Coeff.base ^ (1 * p.1) * Coeff.base ^ (R0 * p.2)) *
            (Coeff.base ^ (R0 * R1 * q.1) * Coeff.base ^ (R0 * R1 * R2 * q.2)) := Finset.sum_mul_sum _ _ _ _
    _ = ∑ t ∈ tBox c0 c1 c2 c3,
          (Coeff.base ^ (1 * t.1.1) * Coeff.base ^ (R0 * t.1.2)) *
            (Coeff.base ^ (R0 * R1 * t.2.1) * Coeff.base ^ (R0 * R1 * R2 * t.2.2)) := by
        unfold tBox; rw [Finset.sum_product (s := Finset.range (c0 + 1) ×ˢ Finset.range (c1 + 1))]
    _ = _ := by
        refine Finset.sum_congr rfl fun t _ => ?_
        simp only [← pow_add]
        congr 1
        unfold key4; ring

section Prefix
variable {α : Type*} [Fintype α]

/-- **Kronecker prefix sums.** Every 4D prefix sum of `W` is one base-`2^32` digit of `F * G`. -/
theorem coeff_prefix4 (W : α → ℕ) (d0 d1 d2 d3 : α → ℕ) (c0 c1 c2 c3 R0 R1 R2 : ℕ)
    (hR0 : 2 * c0 < R0) (hR1 : 2 * c1 < R1) (hR2 : 2 * c2 < R2)
    (hd : ∀ a, d0 a ≤ c0 ∧ d1 a ≤ c1 ∧ d2 a ≤ c2 ∧ d3 a ≤ c3)
    (hsmall : (∑ a, W a) * ((c0 + 1) * (c1 + 1) * ((c2 + 1) * (c3 + 1))) < Coeff.base)
    (b0 b1 b2 b3 : ℕ) (hb0 : b0 ≤ c0) (hb1 : b1 ≤ c1) (hb2 : b2 ≤ c2) (hb3 : b3 ≤ c3) :
    Coeff.coeff (key4 R0 R1 R2 b0 b1 b2 b3)
      ((∑ a, W a * Coeff.base ^ key4 R0 R1 R2 (d0 a) (d1 a) (d2 a) (d3 a)) *
        (gS 1 (c0 + 1) * gS R0 (c1 + 1) * gS (R0 * R1) (c2 + 1) * gS (R0 * R1 * R2) (c3 + 1))) =
      ∑ a, if d0 a ≤ b0 ∧ d1 a ≤ b1 ∧ d2 a ≤ b2 ∧ d3 a ≤ b3 then W a else 0 := by
  classical
  set T := tBox c0 c1 c2 c3 with hT
  -- exponent of a pair (word, offset)
  let f : α × ((ℕ × ℕ) × (ℕ × ℕ)) → ℕ := fun p =>
    key4 R0 R1 R2 (d0 p.1 + p.2.1.1) (d1 p.1 + p.2.1.2) (d2 p.1 + p.2.2.1) (d3 p.1 + p.2.2.2)
  -- 1. expand the product into a sum over (word, offset) pairs
  have hexp : (∑ a, W a * Coeff.base ^ key4 R0 R1 R2 (d0 a) (d1 a) (d2 a) (d3 a)) *
      (gS 1 (c0 + 1) * gS R0 (c1 + 1) * gS (R0 * R1) (c2 + 1) * gS (R0 * R1 * R2) (c3 + 1)) =
      ∑ p ∈ (Finset.univ : Finset α) ×ˢ T, W p.1 * Coeff.base ^ f p := by
    rw [gS_prod, Finset.sum_mul_sum, Finset.sum_product]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun t _ => ?_
    simp only [f]
    rw [← key4_add, pow_add]; ring
  -- 2. expand the weights into unit terms
  let s : Finset ((_ : α × ((ℕ × ℕ) × (ℕ × ℕ))) × ℕ) :=
    ((Finset.univ : Finset α) ×ˢ T).sigma (fun p => Finset.range (W p.1))
  have hs_sum : ∑ p ∈ (Finset.univ : Finset α) ×ˢ T, W p.1 * Coeff.base ^ f p =
      ∑ x ∈ s, Coeff.base ^ f x.1 := by
    simp only [s, Finset.sum_sigma, Finset.sum_const, Finset.card_range, smul_eq_mul]
  have hs_card : s.card = (∑ a, W a) * T.card := by
    simp only [s, Finset.card_sigma, Finset.card_range]
    rw [Finset.sum_product, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp [mul_comm]
  have hT_card : T.card = (c0 + 1) * (c1 + 1) * ((c2 + 1) * (c3 + 1)) := by
    simp [hT, tBox, Finset.card_product]
  rw [hexp, hs_sum, Coeff.coeff_sum s (fun x => f x.1) _ (by rw [hs_card, hT_card]; exact hsmall)]
  -- 3. count the unit terms on the digit `key b`
  have hcount : (s.filter fun x => f x.1 = key4 R0 R1 R2 b0 b1 b2 b3).card =
      ∑ p ∈ (Finset.univ : Finset α) ×ˢ T,
        if f p = key4 R0 R1 R2 b0 b1 b2 b3 then W p.1 else 0 := by
    rw [Finset.card_filter]
    simp only [s, Finset.sum_sigma]
    refine Finset.sum_congr rfl fun p _ => ?_
    split_ifs <;> simp
  rw [hcount, Finset.sum_product]
  refine Finset.sum_congr rfl fun a _ => ?_
  obtain ⟨ha0, ha1, ha2, ha3⟩ := hd a
  -- for a fixed word, exactly one offset hits `b` iff `d a ≤ b`
  by_cases hle : d0 a ≤ b0 ∧ d1 a ≤ b1 ∧ d2 a ≤ b2 ∧ d3 a ≤ b3
  · rw [if_pos hle]
    obtain ⟨h0, h1, h2, h3⟩ := hle
    rw [Finset.sum_eq_single ((b0 - d0 a, b1 - d1 a), (b2 - d2 a, b3 - d3 a))]
    · rw [if_pos]
      simp only [f]
      congr 1 <;> omega
    · intro t ht hne
      rw [if_neg]
      intro hk
      simp only [f] at hk
      simp only [hT, tBox, Finset.mem_product, Finset.mem_range] at ht
      obtain ⟨e0, e1, e2, e3⟩ := key4_inj (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hk
      apply hne
      ext <;> simp <;> omega
    · intro hn
      exfalso; apply hn
      simp only [hT, tBox, Finset.mem_product, Finset.mem_range]
      omega
  · rw [if_neg hle]
    refine Finset.sum_eq_zero fun t ht => ?_
    rw [if_neg]
    intro hk
    simp only [f] at hk
    simp only [hT, tBox, Finset.mem_product, Finset.mem_range] at ht
    obtain ⟨e0, e1, e2, e3⟩ := key4_inj (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hk
    exact hle ⟨by omega, by omega, by omega, by omega⟩

end Prefix

/-! ### 1. Lists: weights by position = zip -/

theorem sum_idxOf_eq_zip {L : List (List ℕ)} (hL : L.Nodup) (V : List ℕ) (hlen : L.length = V.length)
    (F : List ℕ → ℕ) :
    (L.map (fun e => V.getD (L.idxOf e) 0 * F e)).sum = ((L.zip V).map (fun p => p.2 * F p.1)).sum := by
  induction L generalizing V with
  | nil => simp
  | cons e L ih =>
    cases V with
    | nil => simp at hlen
    | cons x V =>
      rw [List.nodup_cons] at hL
      simp only [List.map_cons, List.sum_cons, List.zip_cons_cons]
      have h1 : (e :: L).idxOf e = 0 := by simp [List.idxOf_cons_self]
      rw [h1]
      congr 1
      rw [← ih hL.2 V (by simpa using hlen)]
      refine congrArg List.sum (List.map_congr_left fun e' he' => ?_)
      have hne : e' ≠ e := fun h => hL.1 (h ▸ he')
      have h2 : (e :: L).idxOf e' = L.idxOf e' + 1 := by
        simp [Ne.symm hne]
      rw [h2]
      simp

section CW
variable {sh : BgsShape} (hm : sh.m = 4)

/-- Digit `i` of a 4-digit codeword. -/
abbrev dgt (w : ValidCW sh) (i : Fin 4) : ℕ := (w.val ⟨i.val, by omega⟩).val

/-- Digit list of a 4-digit codeword (the `enumCW4` list form). -/
def digOf (w : ValidCW sh) : List ℕ := [dgt hm w 0, dgt hm w 1, dgt hm w 2, dgt hm w 3]

/-- **Weighted enumeration bridge.** -/
theorem wsum_eq_zip (L : List (List ℕ)) (hL : L.Nodup) (V : List ℕ) (hlen : L.length = V.length)
    (henum : ∀ f : List ℕ → ℕ, ∑ w : ValidCW sh, f (digOf hm w) = (L.map f).sum)
    (W : ValidCW sh → ℕ) (hW : ∀ w, W w = V.getD (L.idxOf (digOf hm w)) 0) (F : List ℕ → ℕ) :
    ∑ w, W w * F (digOf hm w) = ((L.zip V).map (fun p => p.2 * F p.1)).sum := by
  simp_rw [hW]
  rw [henum (fun e => V.getD (L.idxOf e) 0 * F e)]
  exact sum_idxOf_eq_zip hL V hlen F

theorem wsum_total (L : List (List ℕ)) (hL : L.Nodup) (V : List ℕ) (hlen : L.length = V.length)
    (henum : ∀ f : List ℕ → ℕ, ∑ w : ValidCW sh, f (digOf hm w) = (L.map f).sum)
    (W : ValidCW sh → ℕ) (hW : ∀ w, W w = V.getD (L.idxOf (digOf hm w)) 0) :
    ∑ w, W w = V.sum := by
  have h := wsum_eq_zip hm L hL V hlen henum W hW (fun _ => 1)
  simp only [mul_one] at h
  rw [h]
  have : (L.zip V).map (fun p => p.2) = V := List.map_snd_zip (by omega)
  rw [this]

end CW

/-! ### 2. The packed prefix-sum number and the cut-sum reader -/

/-- Mixed-radix key of a digit list. -/
def keyL (R0 R1 R2 : ℕ) (e : List ℕ) : ℕ := key4 R0 R1 R2 (e.getD 0 0) (e.getD 1 0) (e.getD 2 0) (e.getD 3 0)

/-- `F` (weighted Kronecker monomials) from a weighted word list. -/
def FL (R0 R1 R2 : ℕ) (wl : List (List ℕ × ℕ)) : ℕ :=
  (wl.map (fun p => p.2 * Coeff.base ^ keyL R0 R1 R2 p.1)).sum

/-- The packed prefix sums `F * G` for caps `c`, radices `2cᵢ + 1`. -/
def PGL (c0 c1 c2 c3 : ℕ) (wl : List (List ℕ × ℕ)) : ℕ :=
  FL (2 * c0 + 1) (2 * c1 + 1) (2 * c2 + 1) wl *
    (gSL 1 (c0 + 1) * gSL (2 * c0 + 1) (c1 + 1) * gSL ((2 * c0 + 1) * (2 * c1 + 1)) (c2 + 1) *
      gSL ((2 * c0 + 1) * (2 * c1 + 1) * (2 * c2 + 1)) (c3 + 1))

/-- Prefix-sum query `∑_{a ≤ b} W a`. -/
def pq (c0 c1 c2 PG b0 b1 b2 b3 : ℕ) : ℕ :=
  Coeff.coeff (key4 (2 * c0 + 1) (2 * c1 + 1) (2 * c2 + 1) b0 b1 b2 b3) PG

/-- Mask bit test, as in `finsetOfMask`. -/
def bitOn (mask i : ℕ) : Prop := mask &&& (1 <<< i) ≠ 0

instance (mask i : ℕ) : Decidable (bitOn mask i) := inferInstanceAs (Decidable (_ ≠ _))

theorem mem_finsetOfMask_iff (mask : ℕ) (i : Fin 4) : i ∈ finsetOfMask (n := 4) mask ↔ bitOn mask i.val := by
  rw [mem_finsetOfMask]; simp [bitOn]

/-- Threshold of one coordinate: `w - 1` if constrained, else the cap (a separate def, so that
    `split_ifs` on `cutK` does not split it). -/
def thrB (P : Prop) [Decidable P] (w c : ℕ) : ℕ := if P then w - 1 else c

/-- Weighted cut sum `wCut(w, mask, j)` read off the packed prefix sums. -/
def cutK (c0 c1 c2 c3 PG mask j : ℕ) (w : List ℕ) : ℕ :=
  if j < 4 ∧ bitOn mask j then 0
  else if (bitOn mask 0 ∧ 0 < j ∧ w.getD 0 0 = 0) ∨ (bitOn mask 1 ∧ 1 < j ∧ w.getD 1 0 = 0) ∨
      (bitOn mask 2 ∧ 2 < j ∧ w.getD 2 0 = 0) ∨ (bitOn mask 3 ∧ 3 < j ∧ w.getD 3 0 = 0) then 0
  else pq c0 c1 c2 PG
    (thrB (bitOn mask 0 ∧ 0 < j) (w.getD 0 0) c0)
    (thrB (bitOn mask 1 ∧ 1 < j) (w.getD 1 0) c1)
    (thrB (bitOn mask 2 ∧ 2 < j) (w.getD 2 0) c2)
    (thrB (bitOn mask 3 ∧ 3 < j) (w.getD 3 0) c3)

private theorem coord_iff {a w c : ℕ} {P : Prop} [Decidable P] (ha : a ≤ c) (hw : P → w ≠ 0) :
    a ≤ thrB P w c ↔ (P → a < w) := by
  unfold thrB
  by_cases hP : P
  · have := hw hP
    simp only [if_pos hP, forall_prop_of_true hP]; omega
  · simp [hP, ha]

private theorem coord_le {w c : ℕ} {P : Prop} [Decidable P] (hw : w ≤ c) :
    thrB P w c ≤ c := by
  unfold thrB; split_ifs <;> omega

section CW2
variable {sh : BgsShape} (hm : sh.m = 4)

private theorem forall_fin4 (P : Fin 4 → Prop) : (∀ i, P i) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 := by
  constructor
  · intro h; exact ⟨h 0, h 1, h 2, h 3⟩
  · rintro ⟨h0, h1, h2, h3⟩ i
    match i with
    | ⟨0, _⟩ => exact h0
    | ⟨1, _⟩ => exact h1
    | ⟨2, _⟩ => exact h2
    | ⟨3, _⟩ => exact h3

theorem digit_bounds {c0 c1 c2 c3 : ℕ}
    (hc0 : sh.caps ⟨0, by omega⟩ = c0) (hc1 : sh.caps ⟨1, by omega⟩ = c1)
    (hc2 : sh.caps ⟨2, by omega⟩ = c2) (hc3 : sh.caps ⟨3, by omega⟩ = c3) (a : ValidCW sh) :
    dgt hm a 0 ≤ c0 ∧ dgt hm a 1 ≤ c1 ∧ dgt hm a 2 ≤ c2 ∧ dgt hm a 3 ≤ c3 := by
  have h := a.property.1
  refine ⟨?_, ?_, ?_, ?_⟩
  · have e : (a.val ⟨0, by omega⟩).val ≤ sh.caps ⟨0, by omega⟩ := h _
    rw [hc0] at e; exact e
  · have e : (a.val ⟨1, by omega⟩).val ≤ sh.caps ⟨1, by omega⟩ := h _
    rw [hc1] at e; exact e
  · have e : (a.val ⟨2, by omega⟩).val ≤ sh.caps ⟨2, by omega⟩ := h _
    rw [hc2] at e; exact e
  · have e : (a.val ⟨3, by omega⟩).val ≤ sh.caps ⟨3, by omega⟩ := h _
    rw [hc3] at e; exact e

/-- **Prefix query = weighted dominance sum** (on `ValidCW sh`, through the enumeration). -/
theorem pq_eq (c0 c1 c2 c3 : ℕ)
    (hc0 : sh.caps ⟨0, by omega⟩ = c0) (hc1 : sh.caps ⟨1, by omega⟩ = c1)
    (hc2 : sh.caps ⟨2, by omega⟩ = c2) (hc3 : sh.caps ⟨3, by omega⟩ = c3)
    (L : List (List ℕ)) (hL : L.Nodup) (V : List ℕ) (hlen : L.length = V.length)
    (henum : ∀ f : List ℕ → ℕ, ∑ w : ValidCW sh, f (digOf hm w) = (L.map f).sum)
    (W : ValidCW sh → ℕ) (hW : ∀ w, W w = V.getD (L.idxOf (digOf hm w)) 0)
    (hsmall : V.sum * ((c0 + 1) * (c1 + 1) * ((c2 + 1) * (c3 + 1))) < Coeff.base)
    (b0 b1 b2 b3 : ℕ) (hb0 : b0 ≤ c0) (hb1 : b1 ≤ c1) (hb2 : b2 ≤ c2) (hb3 : b3 ≤ c3) :
    pq c0 c1 c2 (PGL c0 c1 c2 c3 (L.zip V)) b0 b1 b2 b3 =
      ∑ a, if dgt hm a 0 ≤ b0 ∧ dgt hm a 1 ≤ b1 ∧ dgt hm a 2 ≤ b2 ∧ dgt hm a 3 ≤ b3 then W a else 0 := by
  have hF : FL (2 * c0 + 1) (2 * c1 + 1) (2 * c2 + 1) (L.zip V) =
      ∑ a, W a * Coeff.base ^ key4 (2 * c0 + 1) (2 * c1 + 1) (2 * c2 + 1)
        (dgt hm a 0) (dgt hm a 1) (dgt hm a 2) (dgt hm a 3) := by
    unfold FL
    rw [← wsum_eq_zip hm L hL V hlen henum W hW
      (fun e => Coeff.base ^ keyL (2 * c0 + 1) (2 * c1 + 1) (2 * c2 + 1) e)]
    rfl
  unfold pq PGL
  rw [hF, gSL_eq, gSL_eq, gSL_eq, gSL_eq]
  have hd := digit_bounds hm hc0 hc1 hc2 hc3
  have hs : (∑ a, W a) * ((c0 + 1) * (c1 + 1) * ((c2 + 1) * (c3 + 1))) < Coeff.base := by
    rw [wsum_total hm L hL V hlen henum W hW]; exact hsmall
  exact coeff_prefix4 W (fun a => dgt hm a 0) (fun a => dgt hm a 1) (fun a => dgt hm a 2)
    (fun a => dgt hm a 3) c0 c1 c2 c3 _ _ _ (by omega) (by omega) (by omega) hd hs
    b0 b1 b2 b3 hb0 hb1 hb2 hb3

/-- **Cut sums from the packed prefix sums.** -/
theorem cutK_eq (c0 c1 c2 c3 : ℕ)
    (hc0 : sh.caps ⟨0, by omega⟩ = c0) (hc1 : sh.caps ⟨1, by omega⟩ = c1)
    (hc2 : sh.caps ⟨2, by omega⟩ = c2) (hc3 : sh.caps ⟨3, by omega⟩ = c3)
    (L : List (List ℕ)) (hL : L.Nodup) (V : List ℕ) (hlen : L.length = V.length)
    (henum : ∀ f : List ℕ → ℕ, ∑ w : ValidCW sh, f (digOf hm w) = (L.map f).sum)
    (W : ValidCW sh → ℕ) (hW : ∀ w, W w = V.getD (L.idxOf (digOf hm w)) 0)
    (hsmall : V.sum * ((c0 + 1) * (c1 + 1) * ((c2 + 1) * (c3 + 1))) < Coeff.base)
    (mask j : ℕ) (w : ValidCW sh) :
    cutK c0 c1 c2 c3 (PGL c0 c1 c2 c3 (L.zip V)) mask j (digOf hm w) =
      if j < 4 ∧ bitOn mask j then 0 else
        ∑ a, if (∀ i : Fin 4, bitOn mask i.val → i.val < j → dgt hm a i < dgt hm w i) then W a else 0 := by
  obtain ⟨hw0, hw1, hw2, hw3⟩ := digit_bounds hm hc0 hc1 hc2 hc3 w
  unfold cutK
  split_ifs with hj hz
  · rfl
  · -- some constrained digit of `w` is `0`: nothing is strictly below it
    symm
    refine Finset.sum_eq_zero fun a _ => if_neg fun hall => ?_
    simp only [digOf, List.getD_cons_zero, List.getD_cons_succ] at hz
    rcases hz with ⟨hb, hjj, hz⟩ | ⟨hb, hjj, hz⟩ | ⟨hb, hjj, hz⟩ | ⟨hb, hjj, hz⟩
    · have := hall 0 hb hjj; simp only [dgt] at this hz; omega
    · have := hall 1 hb hjj; simp only [dgt] at this hz; omega
    · have := hall 2 hb hjj; simp only [dgt] at this hz; omega
    · have := hall 3 hb hjj; simp only [dgt] at this hz; omega
  · simp only [digOf, List.getD_cons_zero, List.getD_cons_succ] at hz ⊢
    push Not at hz
    obtain ⟨hz0, hz1, hz2, hz3⟩ := hz
    rw [pq_eq hm c0 c1 c2 c3 hc0 hc1 hc2 hc3 L hL V hlen henum W hW hsmall _ _ _ _
      (coord_le hw0) (coord_le hw1) (coord_le hw2) (coord_le hw3)]
    refine Finset.sum_congr rfl fun a _ => ?_
    obtain ⟨ha0, ha1, ha2, ha3⟩ := digit_bounds hm hc0 hc1 hc2 hc3 a
    congr 1
    apply propext
    rw [coord_iff ha0 (fun h => hz0 h.1 h.2), coord_iff ha1 (fun h => hz1 h.1 h.2),
      coord_iff ha2 (fun h => hz2 h.1 h.2), coord_iff ha3 (fun h => hz3 h.1 h.2)]
    rw [forall_fin4 (fun i => bitOn mask i.val → i.val < j → dgt hm a i < dgt hm w i)]
    simp only [and_imp]
    exact Iff.rfl

end CW2

/-! ### 1. Radix-generic Horner packing -/

/-- Base-`B` packing of the cells `cs` (the `placeGL` of `OccLocalCert` with the radix a parameter). -/
def placeB {α : Type*} (B : ℕ) : List α → (α → ℕ) → ℕ
  | [], _ => 0
  | c :: cs, f => f c + B * placeB B cs f

theorem placeB_cat {α : Type*} (B : ℕ) (xs ys : List α) (f : α → ℕ) :
    placeB B (xs ++ ys) f = placeB B xs f + B ^ xs.length * placeB B ys f := by
  induction xs with
  | nil => simp [placeB]
  | cons x xs ih => simp only [List.cons_append, placeB, List.length_cons, ih, pow_succ]; ring

theorem placeB_map {α β : Type*} (B : ℕ) (g : α → β) (cs : List α) (f : β → ℕ) :
    placeB B (cs.map g) f = placeB B cs (fun c => f (g c)) := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp only [List.map_cons, placeB, ih]

theorem placeB_wsum {α ι : Type*} (B : ℕ) (s : Finset ι) (k : ι → ℕ) (cs : List α) (g : ι → α → ℕ) :
    placeB B cs (fun c => ∑ i ∈ s, k i * g i c) = ∑ i ∈ s, k i * placeB B cs (g i) := by
  induction cs with
  | nil => simp [placeB]
  | cons c cs ih =>
    simp only [placeB, ih, Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring

theorem placeB_injective {α : Type*} {B : ℕ} (hB : 0 < B) {cs : List α} {f g : α → ℕ}
    (hf : ∀ c ∈ cs, f c < B) (hg : ∀ c ∈ cs, g c < B)
    (h : placeB B cs f = placeB B cs g) : ∀ c ∈ cs, f c = g c := by
  induction cs with
  | nil => simp
  | cons x xs ih =>
    have hf0 := hf x (List.mem_cons_self ..)
    have hg0 := hg x (List.mem_cons_self ..)
    change f x + B * placeB B xs f = g x + B * placeB B xs g at h
    have hm := congrArg (fun n : ℕ => n % B) h
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hf0, Nat.mod_eq_of_lt hg0] at hm
    have htl : placeB B xs f = placeB B xs g :=
      Nat.eq_of_mul_eq_mul_left hB (Nat.add_left_cancel (by rw [hm] at h; exact h))
    intro c hc
    rcases List.mem_cons.mp hc with rfl | ht
    · exact hm
    · exact ih (fun a ha => hf a (List.mem_cons_of_mem x ha))
        (fun a ha => hg a (List.mem_cons_of_mem x ha)) htl c ht

/-- Band Horner form with radix `B` (`glBandHorner` of `OccLocalCert` with the radix a parameter). -/
def glBandHornerB (B a d : ℕ) : List ℕ → ℕ
  | [] => 0
  | v :: vs => a ^ v * fSeries (B * d) (7 - v) + B ^ (7 - v) * glBandHornerB B a d vs

theorem glBlockB_horner (B a d v start n : ℕ) :
    placeB B (glIndices v start n) (glMonomial a d) = a ^ v * d ^ start * fSeries (B * d) n := by
  induction n generalizing start with
  | zero => simp [glIndices, List.range', placeB, fSeries]
  | succ n ih =>
    rw [show glIndices v start (n + 1) = (v, start) :: glIndices v (start + 1) n by
      simp [glIndices, List.range'_succ]]
    simp only [placeB, ih, glMonomial, fSeries, pow_succ]
    ring

theorem glBandB_horner (B a d : ℕ) (vs : List ℕ) :
    placeB B (glBands vs) (glMonomial a d) = glBandHornerB B a d vs := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    simp only [glBands, List.flatMap_cons] at ih ⊢
    rw [placeB_cat, glBlockB_horner, ih]
    simp only [glIndices, List.length_map, List.length_range', glBandHornerB, pow_zero, mul_one]

theorem schedGL_length : schedGL.length = 28 := by decide +kernel

/-- 16 masks × 28 cells, mask-major. -/
def schedAll : List (ℕ × ℕ × ℕ) := (List.range 16).flatMap (fun m => schedGL.map (fun c => (m, c.1, c.2)))

theorem placeB_flat (B : ℕ) (ms : List ℕ) (F : ℕ × ℕ × ℕ → ℕ) :
    placeB B (ms.flatMap (fun m => schedGL.map (fun c => (m, c.1, c.2)))) F =
      ms.foldr (fun m acc => placeB B schedGL (fun c => F (m, c.1, c.2)) + B ^ 28 * acc) 0 := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    rw [List.flatMap_cons, placeB_cat, ih, placeB_map, List.length_map, schedGL_length]
    rfl

theorem mem_schedAll {m v o : ℕ} (hm : m < 16) (hvo : v + o ≤ 6) : (m, v, o) ∈ schedAll := by
  unfold schedAll
  rw [List.mem_flatMap]
  refine ⟨m, List.mem_range.mpr hm, ?_⟩
  rw [List.mem_map]
  have hv : v ≤ 6 := by omega
  have ho : o ≤ 6 := by omega
  refine ⟨(v, o), ?_, rfl⟩
  interval_cases v <;> interval_cases o <;> first | omega | decide

set_option maxRecDepth 100000 in
theorem schedAll_bounds : schedAll.all (fun x => decide (x.1 < 16 ∧ x.2.1 + x.2.2 ≤ 6)) = true := by
  decide +kernel

/-- The kernel-side term for one target word: all 16 masks, radix `B`. -/
def allMasksB (B : ℕ) (cut : ℕ → ℕ → ℕ) : ℕ :=
  (List.range 16).foldr (fun m acc =>
    glBandHornerB B (cut m 4) (8 * cut m 0 + 4 * cut m 1 + 2 * cut m 2 + cut m 3) [0, 1, 2, 3, 4, 5, 6] +
      B ^ 28 * acc) 0

theorem allMasksB_eq (B : ℕ) (cut : ℕ → ℕ → ℕ) :
    allMasksB B cut = placeB B schedAll (fun x =>
      cut x.1 4 ^ x.2.1 * (8 * cut x.1 0 + 4 * cut x.1 1 + 2 * cut x.1 2 + cut x.1 3) ^ x.2.2) := by
  have hstep : ∀ m acc : ℕ,
      glBandHornerB B (cut m 4) (8 * cut m 0 + 4 * cut m 1 + 2 * cut m 2 + cut m 3) [0, 1, 2, 3, 4, 5, 6] +
        B ^ 28 * acc =
      placeB B schedGL (fun c => cut m 4 ^ c.1 * (8 * cut m 0 + 4 * cut m 1 + 2 * cut m 2 + cut m 3) ^ c.2) +
        B ^ 28 * acc := by
    intro m acc
    rw [← glBandB_horner]
    exact congrArg (· + B ^ 28 * acc) (congrArg₂ (placeB B) rfl (funext fun c => rfl))
  unfold allMasksB schedAll
  rw [placeB_flat]
  simp only [hstep]

/-- `OccLocalDataL.locGLNum` with the sVo data abstracted (`locGLNum is0 = locNumOf (sVoVal is0)`, `rfl`). -/
def locNumOf (sv : ℕ → ℕ → ℕ → ℕ) (v o u : ℕ) : ℤ :=
  (List.range 16).foldl (fun acc mask =>
    let pop := (List.range 4).foldl (fun c i => c + ((mask >>> i) &&& 1)) 0
    let sg : ℤ := if pop % 2 = 1 then -1 else 1
    acc + sg * ((pcL4Arr25.getD (mask * (ZC + 1) + u) 0 : ℤ) * (sv mask v o : ℤ))) 0

theorem locGLNum_eq_locNumOf (is0 : Bool) (v o u : ℕ) :
    locGLNum is0 v o u = locNumOf (sVoVal is0) v o u := rfl

/-! #### 1d. Row kernel checks (round 0 (7,9,10,10)/12, `Wt0 = 512`; middle (7,8,8,4)/10, `WtM = 2000`) -/

theorem hm0 : shape0.m = 4 := rfl
theorem hmM : shapeM.m = 4 := rfl

section Row0
open ShrincsGolfCandidate.M167_2832.OccLocalWCut0
set_option maxRecDepth 100000

theorem row0_len : enumCW0.length = wt0.length := by decide +kernel
theorem row0_sum : wt0.sum = 512 := by decide +kernel
theorem row0_small : wt0.sum * ((7 + 1) * (9 + 1) * ((10 + 1) * (10 + 1))) < Coeff.base := by decide +kernel
theorem row0_radix : wt0.sum ^ 7 * 15 ^ 6 < placeBaseGL := by decide +kernel

theorem row0_enum : ∀ f : List ℕ → ℕ, ∑ w : ValidCW shape0, f (digOf hm0 w) = (enumCW0.map f).sum :=
  fun f => sum_validCW0_eq_enum f

/-- The packed weighted Horner check, round 0 (all 16 masks, all 402 target words). -/
theorem row0_chk : ((enumCW0.zip wt0).map (fun p => p.2 *
      allMasksB placeBaseGL (fun m j => cutK 7 9 10 10 (PGL 7 9 10 10 (enumCW0.zip wt0)) m j p.1))).sum =
    (List.range 16).foldr (fun m acc =>
      placeB placeBaseGL schedGL (fun c => sVoVal true m c.1 c.2) + placeBaseGL ^ 28 * acc) 0 := by
  decide +kernel

theorem row0_svo_lt : ∀ x ∈ schedAll, sVoVal true x.1 x.2.1 x.2.2 < placeBaseGL := by
  have h : schedAll.all (fun x => decide (sVoVal true x.1 x.2.1 x.2.2 < placeBaseGL)) = true := by
    decide +kernel
  intro x hx
  exact of_decide_eq_true (List.all_eq_true.mp h x hx)

theorem row0_T : ∀ v o u, ¬ (v + o ≤ 6 ∧ u ≤ ZC) → locGL160 true v o u = UNIT := by
  intro v o u h; unfold locGL160; rw [if_neg h]

theorem row0_cert : ∀ v o u, v + o ≤ 6 → u ≤ ZC →
    locNumOf (sVoVal true) v o u * (UNIT : ℤ) ≤
      (locGL160 true v o u : ℤ) * ((wt0.sum ^ (v + o + 1) * 15 ^ (o + u) : ℕ) : ℤ) := by
  intro v o u hvo hu
  have h1 := List.all_eq_true.mp locGL160_cert_0 v (List.mem_range.mpr (by omega))
  have h2 := List.all_eq_true.mp h1 o (List.mem_range.mpr (by omega))
  have h3 := of_decide_eq_true (List.all_eq_true.mp h2 u (List.mem_range.mpr (by omega)))
  rw [← locGLNum_eq_locNumOf, row0_sum]
  have hden : (locGLDen true v o u : ℤ) = ((512 ^ (v + o + 1) * 15 ^ (o + u) : ℕ) : ℤ) := by
    unfold locGLDen; simp
  rw [hden] at h3
  exact h3


end Row0

section RowM
open ShrincsGolfCandidate.M167_2832.OccLocalWCutM
set_option maxRecDepth 100000

theorem rowM_len : enumCWM.length = wtM.length := by decide +kernel
theorem rowM_sum : wtM.sum = 2000 := by decide +kernel
theorem rowM_small : wtM.sum * ((7 + 1) * (8 + 1) * ((8 + 1) * (4 + 1))) < Coeff.base := by decide +kernel
theorem rowM_radix : wtM.sum ^ 7 * 15 ^ 6 < placeBaseGL := by decide +kernel

theorem rowM_enum : ∀ f : List ℕ → ℕ, ∑ w : ValidCW shapeM, f (digOf hmM w) = (enumCWM.map f).sum :=
  fun f => sum_validCWM_eq_enum f

/-- The packed weighted Horner check, middle rounds (all 16 masks, all 212 target words). -/
theorem rowM_chk : ((enumCWM.zip wtM).map (fun p => p.2 *
      allMasksB placeBaseGL (fun m j => cutK 7 8 8 4 (PGL 7 8 8 4 (enumCWM.zip wtM)) m j p.1))).sum =
    (List.range 16).foldr (fun m acc =>
      placeB placeBaseGL schedGL (fun c => sVoVal false m c.1 c.2) + placeBaseGL ^ 28 * acc) 0 := by
  decide +kernel

theorem rowM_svo_lt : ∀ x ∈ schedAll, sVoVal false x.1 x.2.1 x.2.2 < placeBaseGL := by
  have h : schedAll.all (fun x => decide (sVoVal false x.1 x.2.1 x.2.2 < placeBaseGL)) = true := by
    decide +kernel
  intro x hx
  exact of_decide_eq_true (List.all_eq_true.mp h x hx)

theorem rowM_T : ∀ v o u, ¬ (v + o ≤ 6 ∧ u ≤ ZC) → locGL160 false v o u = UNIT := by
  intro v o u h; unfold locGL160; rw [if_neg h]

theorem rowM_cert : ∀ v o u, v + o ≤ 6 → u ≤ ZC →
    locNumOf (sVoVal false) v o u * (UNIT : ℤ) ≤
      (locGL160 false v o u : ℤ) * ((wtM.sum ^ (v + o + 1) * 15 ^ (o + u) : ℕ) : ℤ) := by
  intro v o u hvo hu
  have h1 := List.all_eq_true.mp locGL160_cert_M v (List.mem_range.mpr (by omega))
  have h2 := List.all_eq_true.mp h1 o (List.mem_range.mpr (by omega))
  have h3 := of_decide_eq_true (List.all_eq_true.mp h2 u (List.mem_range.mpr (by omega)))
  rw [← locGLNum_eq_locNumOf, rowM_sum]
  have hden : (locGLDen false v o u : ℤ) = ((2000 ^ (v + o + 1) * 15 ^ (o + u) : ℕ) : ℤ) := by
    unfold locGLDen; simp
  rw [hden] at h3
  exact h3


end RowM

section RowL
open ShrincsGolfCandidate.M167_2832.OccLocalWCutL
set_option maxRecDepth 100000

/-- Digit list of a 3-digit Round-11 codeword (the `enumCWL` list form). -/
def digOfL (w : ValidCW shapeL) : List ℕ :=
  [(w.val ⟨0, by decide⟩).val, (w.val ⟨1, by decide⟩).val, (w.val ⟨2, by decide⟩).val]

theorem rowL_len : enumCWL.length = wtL.length := by decide +kernel
theorem rowL_sum : wtL.sum = 512 := by decide +kernel
theorem rowL_small : wtL.sum * ((10 + 1) * (16 + 1) * ((20 + 1) * (0 + 1))) < Coeff.base := by decide +kernel

theorem rowL_enum : ∀ f : List ℕ → ℕ, ∑ w : ValidCW shapeL, f (digOfL w) = (enumCWL.map f).sum :=
  fun f => sum_validCWL_eq_enum f

theorem sum_idxOf_eq_zip_int {L : List (List ℕ)} (hL : L.Nodup) (V : List ℕ) (hlen : L.length = V.length)
    (F : List ℕ → ℤ) :
    (L.map (fun e => (V.getD (L.idxOf e) 0 : ℤ) * F e)).sum =
      ((L.zip V).map (fun p => (p.2 : ℤ) * F p.1)).sum := by
  induction L generalizing V with
  | nil => simp
  | cons e L ih =>
    cases V with
    | nil => simp at hlen
    | cons x V =>
      rw [List.nodup_cons] at hL
      simp only [List.map_cons, List.sum_cons, List.zip_cons_cons]
      have h1 : (e :: L).idxOf e = 0 := by simp [List.idxOf_cons_self]
      rw [h1]
      congr 1
      rw [← ih hL.2 V (by simpa using hlen)]
      refine congrArg List.sum (List.map_congr_left fun e' he' => ?_)
      have hne : e' ≠ e := fun h => hL.1 (h ▸ he')
      have h2 : (e :: L).idxOf e' = L.idxOf e' + 1 := by simp [Ne.symm hne]
      rw [h2]
      simp

theorem wsum_eq_zipL (W : ValidCW shapeL → ℕ)
    (hW : ∀ w, W w = wtL.getD (enumCWL.idxOf (digOfL w)) 0) (F : List ℕ → ℕ) :
    ∑ w : ValidCW shapeL, W w * F (digOfL w) = ((enumCWL.zip wtL).map (fun p => p.2 * F p.1)).sum := by
  simp_rw [hW]
  rw [rowL_enum (fun e => wtL.getD (enumCWL.idxOf e) 0 * F e)]
  exact sum_idxOf_eq_zip enumCWL_nodup wtL rowL_len F

theorem wsum_eq_zipL_int (W : ValidCW shapeL → ℕ)
    (hW : ∀ w, W w = wtL.getD (enumCWL.idxOf (digOfL w)) 0) (F : List ℕ → ℤ) :
    ∑ w : ValidCW shapeL, (W w : ℤ) * F (digOfL w) =
      ((enumCWL.zip wtL).map (fun p => (p.2 : ℤ) * F p.1)).sum := by
  simp_rw [hW]
  have h : ∑ w : ValidCW shapeL, (wtL.getD (enumCWL.idxOf (digOfL w)) 0 : ℤ) * F (digOfL w) =
      (enumCWL.map (fun e => (wtL.getD (enumCWL.idxOf e) 0 : ℤ) * F e)).sum :=
    sum_validCWL_eq_enum (fun e => (wtL.getD (enumCWL.idxOf e) 0 : ℤ) * F e)
  rw [h]
  exact sum_idxOf_eq_zip_int enumCWL_nodup wtL rowL_len F

theorem wsum_totalL (W : ValidCW shapeL → ℕ)
    (hW : ∀ w, W w = wtL.getD (enumCWL.idxOf (digOfL w)) 0) :
    ∑ w : ValidCW shapeL, W w = 512 := by
  have h := wsum_eq_zipL W hW (fun _ => 1)
  simp only [mul_one] at h
  rw [h, List.map_snd_zip (by rw [rowL_len]), rowL_sum]

/-- Packed 3D prefix sums for Round 11 weighted codeword law (`caps = (10, 16, 20)`, `WtL = 512`). -/
def pgL : ℕ := PGL 10 16 20 0 (enumCWL.zip wtL)

/-- Weighted Mode 3 `L = 2` guarded + `lgt` miss pair `(a, d)` for codeword `[d0, d1, d2]` and mask `0..7`. -/
def pairAD_LGT3W (pg mask : ℕ) : List ℕ → ℕ × ℕ
  | [d0, d1, d2] =>
    let s0 := (mask &&& 1) != 0
    let s1 := (mask &&& 2) != 0
    let s2 := (mask &&& 4) != 0
    let a :=
      if (s0 && d0 == 0) || (s1 && d1 == 0) || (s2 && d2 == 0) then 0
      else pq 10 16 20 pg
        (if s0 then d0 - 1 else 10)
        (if s1 then d1 - 1 else 16)
        (if s2 then d2 - 1 else 20) 0
    let opp := if s0 then 0 else 2 * 512
    let sib :=
      if s1 then 0
      else if s0 && d0 == 0 then 0
      else pq 10 16 20 pg
        (if s0 then d0 - 1 else 10)
        (if s2 && d2 == 0 then 15 else 16) 20 0
    (a, opp + sib)
  | _ => (0, 0)

def fastTermLGT3W (pg : ℕ) (e : List ℕ) : ℤ :=
  (List.range 8).foldl (fun acc mask =>
    let ad := pairAD_LGT3W pg mask e
    let pop := (List.range 3).foldl (fun c i => c + ((mask >>> i) &&& 1)) 0
    let sg : ℤ := if pop % 2 = 1 then -1 else 1
    acc + sg * (lgtHornerAll ad.1 ad.2 : ℤ)) 0

theorem lgt_horner_ok :
    let pg := pgL
    ((enumCWL.zip wtL).map (fun p => (p.2 : ℤ) * fastTermLGT3W pg p.1)).sum =
      placeLGT schedLGT (fun c => (lgtUnredNum c : ℤ)) := by
  decide +kernel

theorem pqL_eq (W : ValidCW shapeL → ℕ)
    (hW : ∀ w, W w = wtL.getD (enumCWL.idxOf (digOfL w)) 0)
    (b0 b1 b2 : ℕ) (hb0 : b0 ≤ 10) (hb1 : b1 ≤ 16) (hb2 : b2 ≤ 20) :
    pq 10 16 20 pgL b0 b1 b2 0 =
      ∑ a : ValidCW shapeL,
        if (a.val ⟨0, by decide⟩).val ≤ b0 ∧ (a.val ⟨1, by decide⟩).val ≤ b1 ∧
           (a.val ⟨2, by decide⟩).val ≤ b2 then W a else 0 := by
  have hF : FL (2 * 10 + 1) (2 * 16 + 1) (2 * 20 + 1) (enumCWL.zip wtL) =
      ∑ a : ValidCW shapeL, W a * Coeff.base ^ key4 (2 * 10 + 1) (2 * 16 + 1) (2 * 20 + 1)
        (a.val ⟨0, by decide⟩).val (a.val ⟨1, by decide⟩).val (a.val ⟨2, by decide⟩).val 0 := by
    unfold FL
    rw [← wsum_eq_zipL W hW (fun e => Coeff.base ^ keyL (2 * 10 + 1) (2 * 16 + 1) (2 * 20 + 1) e)]
    rfl
  unfold pq pgL PGL
  rw [hF, gSL_eq, gSL_eq, gSL_eq, gSL_eq]
  have hd : ∀ a : ValidCW shapeL, (a.val ⟨0, by decide⟩).val ≤ 10 ∧
      (a.val ⟨1, by decide⟩).val ≤ 16 ∧
      (a.val ⟨2, by decide⟩).val ≤ 20 ∧ (0 : ℕ) ≤ 0 := fun a =>
    ⟨by have h := a.property.1 ⟨0, by decide⟩; simpa [shapeL, capL] using h,
     by have h := a.property.1 ⟨1, by decide⟩; simpa [shapeL, capL] using h,
     by have h := a.property.1 ⟨2, by decide⟩; simpa [shapeL, capL] using h, le_rfl⟩
  have hs : (∑ a : ValidCW shapeL, W a) * ((10 + 1) * (16 + 1) * ((20 + 1) * (0 + 1))) < Coeff.base := by
    rw [wsum_totalL W hW]; exact rowL_sum ▸ rowL_small
  have hc := coeff_prefix4 W (fun a => (a.val ⟨0, by decide⟩).val) (fun a => (a.val ⟨1, by decide⟩).val)
    (fun a => (a.val ⟨2, by decide⟩).val) (fun _ => 0) 10 16 20 0 (2 * 10 + 1) (2 * 16 + 1) (2 * 20 + 1)
    (by decide) (by decide) (by decide) hd hs b0 b1 b2 0 hb0 hb1 hb2 le_rfl
  rw [hc]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp

end RowL

/-! ### 2. Classical Local Coverage Proofs (`guardlessLocalBound` & `lgtLocalBound`) -/

section ClassicalCert
attribute [local instance] Classical.decEq Classical.propDecidable

private abbrev f40 : Fin 4 := ⟨0, by decide⟩
private abbrev f41 : Fin 4 := ⟨1, by decide⟩
private abbrev f42 : Fin 4 := ⟨2, by decide⟩
private abbrev f43 : Fin 4 := ⟨3, by decide⟩
private abbrev f30 : Fin 3 := ⟨0, by decide⟩
private abbrev f31 : Fin 3 := ⟨1, by decide⟩
private abbrev f32 : Fin 3 := ⟨2, by decide⟩

private theorem foldl_add_range_int (n : Nat) (f : Nat → Int) :
    (List.range n).foldl (fun acc i => acc + f i) 0 = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      Finset.sum_range_succ, ih]

private theorem neg_one_pow_eq_if (k : Nat) :
    (if k % 2 = 1 then (-1 : Int) else 1) = (-1 : Int) ^ k := by
  rcases Nat.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · simp [← two_mul, pow_mul]
  · simp [show (2 * t + 1) % 2 = 1 by omega, pow_succ, pow_mul]

private theorem unit_pos_q : (0 : ℚ) < (UNIT : ℚ) := by
  unfold UNIT UNIT_BITS; positivity

/-! #### 2a. Guardless Local Counting (`shape0` and `shapeM`) -/

def hitMeetsGL {sh : BgsShape} (hm : sh.m = 4) (w : ValidCW sh) (a : ValidCW sh) (d : Fin 4) : Prop :=
  (w.val ⟨d.val, by omega⟩).val ≤ (a.val ⟨d.val, by omega⟩).val

def otherMeetsGL {sh : BgsShape} (hm : sh.m = 4) (l : Fin 16) (w : ValidCW sh)
    (p : {x : Fin 16 // x ≠ l} × ValidCW sh) (d : Fin 4) : Prop :=
  priorMeetsGL l (fun i => (w.val ⟨i.val, by omega⟩).val) p.1.val (fun i => (p.2.val ⟨i.val, by omega⟩).val) d

def shapeMissGL {sh : BgsShape} (hm : sh.m = 4) (w : ValidCW sh) (S : Finset (Fin 4)) (dCut : Nat) : Nat :=
  if _h : ∃ j ∈ S, j.val = dCut then 0
  else Coeff.coeff sh.E (∏ i : Fin sh.m,
    Coeff.geom (if (⟨i.val, by omega⟩ : Fin 4) ∈ S ∧ i.val < dCut then (w.val i).val else sh.caps i + 1))

def pairAD_GL {sh : BgsShape} (hm : sh.m = 4) (w : ValidCW sh) (S : Finset (Fin 4)) : Nat × Nat :=
  (shapeMissGL hm w S 4, ∑ j : Fin 4, 2 ^ (3 - j.val) * shapeMissGL hm w S j.val)

theorem card_allMiss_hitMeetsGL {sh : BgsShape} (hm : sh.m = 4)
    (hsmall : (∏ i : Fin sh.m, (sh.caps i + 1)) < Coeff.base)
    (w : ValidCW sh) (S : Finset (Fin 4)) :
    (allMiss (hitMeetsGL hm w) S).card = shapeMissGL hm w S 4 := by
  have hno : ¬ ∃ j ∈ S, j.val = 4 := by rintro ⟨j, _, hj⟩; omega
  unfold shapeMissGL
  rw [dif_neg hno]
  have hf : allMiss (hitMeetsGL hm w) S =
      boundedCW sh (fun i => if (⟨i.val, by omega⟩ : Fin 4) ∈ S ∧ i.val < 4 then (w.val i).val else sh.caps i + 1) := by
    ext a
    simp only [allMiss, boundedCW, Finset.mem_filter, Finset.mem_univ, true_and]
    simp only [hitMeetsGL]
    constructor
    · intro h i
      by_cases hi : (⟨i.val, by omega⟩ : Fin 4) ∈ S
      · have hlt : i.val < 4 := by omega
        simp only [hi, hlt, and_self, ↓reduceIte]
        have hnot := h ⟨i.val, hlt⟩ hi
        have heq_i : (⟨(⟨i.val, hlt⟩ : Fin 4).val, by omega⟩ : Fin sh.m) = i := Fin.ext rfl
        rw [heq_i] at hnot
        omega
      · simp only [hi, false_and, ↓reduceIte]
        exact Nat.lt_succ_of_le (a.property.1 i)
    · intro h j hj
      have hi := h ⟨j.val, by omega⟩
      have hlt : j.val < 4 := j.isLt
      simp only [hj, hlt, and_self, ↓reduceIte] at hi
      omega
  rw [hf]
  refine card_boundedCW sh hsmall _ (fun i => ?_)
  split_ifs
  · exact Nat.le_succ_of_le (w.property.1 i)
  · exact le_rfl

/-! #### 2a'. Shared sibling-block identity, weighted miss sums, weighted local tables -/

section WeightedGL

theorem wsum_comp_card_fiber {R S M : Type*} [Fintype R] [Fintype S] [DecidableEq S]
    [AddCommMonoid M] (φ : R → S) (g : S → M) :
    ∑ r, g (φ r) = ∑ s, (Finset.univ.filter (fun r => φ r = s)).card • g s := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ) (g := φ)
    (fun _ _ => Finset.mem_univ _) (fun r => g (φ r))]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← Finset.sum_const]
  exact Finset.sum_congr rfl fun r hr => by rw [(Finset.mem_filter.mp hr).2]

/-- Multiplicity (fiber card) of word `a` under a rank map `word`. -/
noncomputable def mult {sh : BgsShape} {R : Type*} [Fintype R] (word : R → ValidCW sh)
    (a : ValidCW sh) : ℕ :=
  (Finset.univ.filter (fun r => word r = a)).card

theorem card_allMiss_comp {K : Type*} [Fintype K] [DecidableEq K] {A' A : Type*} [Fintype A']
    [Fintype A] (φ : A' → A) (p : A → K → Prop) (S : Finset K) :
    (allMiss (fun a d => p (φ a) d) S).card =
      ∑ a ∈ allMiss p S, (Finset.univ.filter (fun a' => φ a' = a)).card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := φ) (t := allMiss p S)]
  · refine Finset.sum_congr rfl fun a ha => ?_
    congr 1
    ext a'
    simp only [allMiss, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    constructor
    · exact fun h => h.2
    · intro h; exact ⟨by rw [h]; exact ha, h⟩
  · intro a' ha'
    simpa [allMiss] using ha'

theorem card_fiber_prodMap {sh : BgsShape} {X R : Type*} [Fintype X] [Fintype R]
    (word : R → ValidCW sh) (p : X × ValidCW sh) :
    (Finset.univ.filter (fun q : X × R => (q.1, word q.2) = p)).card = mult word p.2 := by
  have h : (Finset.univ.filter (fun q : X × R => (q.1, word q.2) = p)) =
      ({p.1} : Finset X) ×ˢ (Finset.univ.filter (fun r => word r = p.2)) := by
    ext ⟨x, r⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
      Finset.mem_singleton, Prod.ext_iff]
  rw [h, Finset.card_product, Finset.card_singleton, one_mul]
  rfl

theorem sum_comp_mult {sh : BgsShape} {R M : Type*} [Fintype R] [AddCommMonoid M]
    (word : R → ValidCW sh) (g : ValidCW sh → M) :
    ∑ r, g (word r) = ∑ w, mult word w • g w := by
  unfold mult
  convert wsum_comp_card_fiber word g using 3

variable {sh : BgsShape} (hm : sh.m = 4) (l : Fin 16)

/-- Rank-form numerator of the guardless local table. -/
noncomputable def locNumR {R : Type*} [Fintype R] (word : R → ValidCW sh)
    (H O U : Type*) [Fintype H] [Fintype O] [Fintype U] : ℕ :=
  ∑ r : R, (jointGames3 H O U R ({x : Fin 16 // x ≠ l} × R) {x : Fin 16 // x ≠ l}
    (fun a d => hitMeetsGL hm (word r) (word a) d)
    (fun p d => otherMeetsGL hm l (word r) (p.1, word p.2) d)
    (crossCoversBlock l)).card

/-- Weighted hit-miss sum. -/
noncomputable def wHit (M : ValidCW sh → ℕ) (w : ValidCW sh) (S : Finset (Fin 4)) : ℕ :=
  ∑ a ∈ allMiss (hitMeetsGL hm w) S, M a

/-- Weighted other-leaf miss sum (leaf uniform over 15, codeword weighted). -/
noncomputable def wOther (M : ValidCW sh → ℕ) (w : ValidCW sh) (S : Finset (Fin 4)) : ℕ :=
  ∑ p ∈ allMiss (otherMeetsGL hm l w) S, M p.2

/-- Cross-leaf count (leaf indices only: unchanged by the weighted law). -/
noncomputable def crossCnt (U : Type*) [Fintype U] (S : Finset (Fin 4)) : ℕ :=
  (Finset.univ.filter (fun f : U → {x : Fin 16 // x ≠ l} => ∀ i ∈ S, ¬ crossCoversBlock l f i)).card

/-- Weighted inclusion-exclusion numerator. -/
noncomputable def wLocNum (M : ValidCW sh → ℕ) (v o : ℕ) (U : Type*) [Fintype U] : ℤ :=
  ∑ S ∈ (Finset.univ : Finset (Fin 4)).powerset, (-1 : ℤ) ^ S.card *
    ((∑ w : ValidCW sh, (M w : ℤ) * (wHit hm M w S : ℤ) ^ v * (wOther hm l M w S : ℤ) ^ o) *
      (crossCnt l U S : ℤ))

theorem locNumR_expand {R : Type*} [Fintype R] (word : R → ValidCW sh)
    (H O U : Type*) [Fintype H] [Fintype O] [Fintype U] :
    (locNumR hm l word H O U : ℤ) =
      wLocNum hm l (mult word) (Fintype.card H) (Fintype.card O) U := by
  have hh : ∀ (r : R) (S : Finset (Fin 4)),
      (allMiss (fun a d => hitMeetsGL hm (word r) (word a) d) S).card =
        wHit hm (mult word) (word r) S := by
    intro r S
    unfold wHit mult
    convert card_allMiss_comp word (hitMeetsGL hm (word r)) S using 3
    all_goals (ext r'; simp)
  have ho : ∀ (r : R) (S : Finset (Fin 4)),
      (allMiss (fun (p : {x : Fin 16 // x ≠ l} × R) d => otherMeetsGL hm l (word r) (p.1, word p.2) d)
        S).card =
        wOther hm l (mult word) (word r) S := by
    intro r S
    unfold wOther
    rw [card_allMiss_comp (fun q : {x : Fin 16 // x ≠ l} × R => (q.1, word q.2))
      (otherMeetsGL hm l (word r)) S]
    refine Finset.sum_congr rfl fun p _ => ?_
    convert card_fiber_prodMap word p using 3
  unfold locNumR wLocNum
  rw [Nat.cast_sum]
  simp_rw [jointGames3_card, hh, ho]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [← Finset.mul_sum, ← Finset.sum_mul]
  congr 2
  · rw [sum_comp_mult word (fun w => ((wHit hm (mult word) w S : ℕ) : ℤ) ^ Fintype.card H *
      ((wOther hm l (mult word) w S : ℕ) : ℤ) ^ Fintype.card O)]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [nsmul_eq_mul]
    ring
  · unfold crossCnt
    congr 2; ext f; simp

/-- **Weighted local-table lemma** (rank form), given the cross-multiplied table check `hcert`. -/
theorem guardlessLocalBoundR {R : Type*} [Fintype R] [Nonempty R] (word : R → ValidCW sh)
    (H O U : Type*) [Fintype H] [Fintype O] [Fintype U] (T : ℕ)
    (hcert : wLocNum hm l (mult word) (Fintype.card H) (Fintype.card O) U *
        (OccLocalDataL.UNIT : ℤ) ≤
      (T : ℤ) * ((Fintype.card R ^ (Fintype.card H + Fintype.card O + 1) *
        15 ^ (Fintype.card O + Fintype.card U) : ℕ) : ℤ)) :
    (locNumR hm l word H O U : ℚ) /
        ((Fintype.card R : ℚ) ^ (Fintype.card H + Fintype.card O + 1) *
          (15 : ℚ) ^ (Fintype.card O + Fintype.card U)) ≤
      (T : ℚ) / (OccLocalDataL.UNIT : ℚ) := by
  have hR : (0 : ℚ) < (Fintype.card R : ℚ) := by exact_mod_cast Fintype.card_pos
  have hden : (0 : ℚ) < (Fintype.card R : ℚ) ^ (Fintype.card H + Fintype.card O + 1) *
      (15 : ℚ) ^ (Fintype.card O + Fintype.card U) := by positivity
  have hU : (0 : ℚ) < (OccLocalDataL.UNIT : ℚ) := by
    unfold OccLocalDataL.UNIT; positivity
  rw [div_le_div_iff₀ hden hU]
  have hq : ((wLocNum hm l (mult word) (Fintype.card H) (Fintype.card O) U : ℤ) : ℚ) *
      (OccLocalDataL.UNIT : ℚ) ≤
      (T : ℚ) * (((Fintype.card R ^ (Fintype.card H + Fintype.card O + 1) *
        15 ^ (Fintype.card O + Fintype.card U) : ℕ) : ℤ) : ℚ) := by
    exact_mod_cast hcert
  rw [← locNumR_expand hm l word H O U] at hq
  push_cast at hq
  exact hq

/-- The rank-form numerator never exceeds the denominator. -/
theorem locNumR_le_total {R : Type*} [Fintype R] (word : R → ValidCW sh)
    (H O U : Type*) [Fintype H] [Fintype O] [Fintype U] :
    locNumR hm l word H O U ≤
      Fintype.card R ^ (Fintype.card H + Fintype.card O + 1) * 15 ^ (Fintype.card O + Fintype.card U) := by
  have hcard_other : Fintype.card {x : Fin 16 // x ≠ l} = 15 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
  unfold locNumR
  calc _ ≤ ∑ _r : R, Fintype.card (((H → R) × (O → {x : Fin 16 // x ≠ l} × R)) ×
            (U → {x : Fin 16 // x ≠ l})) := by
        apply Finset.sum_le_sum; intro r _; exact Finset.card_le_univ _
    _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_prod,
          Fintype.card_fun, hcard_other]
        rw [mul_pow]; ring

/-- Out-of-range cells: the weighted bound with `T = UNIT` holds unconditionally. -/
theorem guardlessLocalBoundR_unit {R : Type*} [Fintype R] [Nonempty R] (word : R → ValidCW sh)
    (H O U : Type*) [Fintype H] [Fintype O] [Fintype U] :
    (locNumR hm l word H O U : ℚ) /
        ((Fintype.card R : ℚ) ^ (Fintype.card H + Fintype.card O + 1) *
          (15 : ℚ) ^ (Fintype.card O + Fintype.card U)) ≤
      (OccLocalDataL.UNIT : ℚ) / (OccLocalDataL.UNIT : ℚ) := by
  have hR : (0 : ℚ) < (Fintype.card R : ℚ) := by exact_mod_cast Fintype.card_pos
  have hden : (0 : ℚ) < (Fintype.card R : ℚ) ^ (Fintype.card H + Fintype.card O + 1) *
      (15 : ℚ) ^ (Fintype.card O + Fintype.card U) := by positivity
  have hU : (0 : ℚ) < (OccLocalDataL.UNIT : ℚ) := by
    unfold OccLocalDataL.UNIT; positivity
  rw [div_self (ne_of_gt hU), div_le_one hden]
  exact_mod_cast locNumR_le_total hm l word H O U

/-- Consumer (average) form over ranks: the `umean` of `OccFirewall`, unfolded. -/
theorem guardless_local_avgR {R : Type*} [Fintype R] (word : R → ValidCW sh)
    (H O U : Type*) [Fintype H] [Fintype O] [Fintype U] :
    (∑ p : R × (((H → R) × (O → {x : Fin 16 // x ≠ l} × R)) × (U → {x : Fin 16 // x ≠ l})),
      (if (∀ d : Fin 4,
          (∃ h : H, hitMeetsGL hm (word p.1) (word (p.2.1.1 h)) d) ∨
          (∃ o : O, otherMeetsGL hm l (word p.1) ((p.2.1.2 o).1, word (p.2.1.2 o).2) d) ∨
          crossCoversBlock l p.2.2 d)
        then (1 : ℚ) else 0)) /
      (Fintype.card (R × (((H → R) × (O → {x : Fin 16 // x ≠ l} × R)) ×
        (U → {x : Fin 16 // x ≠ l}))) : ℚ) =
      (locNumR hm l word H O U : ℚ) /
        ((Fintype.card R : ℚ) ^ (Fintype.card H + Fintype.card O + 1) *
          (15 : ℚ) ^ (Fintype.card O + Fintype.card U)) := by
  have hcard_other : Fintype.card {x : Fin 16 // x ≠ l} = 15 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
  unfold locNumR
  rw [Fintype.sum_prod_type, Nat.cast_sum]
  congr 1
  · apply Finset.sum_congr rfl; intro r _
    rw [Finset.sum_boole]; congr 1; congr 1
    unfold jointGames3; ext q; simp
  · simp only [Fintype.card_prod, Fintype.card_fun, hcard_other, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_ofNat]
    rw [mul_pow, pow_add]; ring

/-! ### 2. Shared set identities and the weighted miss sums -/

/-- Hit side: the all-miss set is a box (`a_i < w_i` on the mask digits). -/
theorem allMiss_hitMeetsGL_eq_box (w : ValidCW sh) (S : Finset (Fin 4)) :
    allMiss (hitMeetsGL hm w) S =
      Finset.univ.filter (fun a : ValidCW sh => ∀ i : Fin 4, i ∈ S → dgt hm a i < dgt hm w i) := by
  ext a
  simp only [allMiss, Finset.mem_filter, Finset.mem_univ, true_and, hitMeetsGL, not_le]

/-- Other side: the sibling-block partition (shared by the card and the weighted versions). -/
theorem allMiss_otherMeetsGL_eq_blocks (w : ValidCW sh) (S : Finset (Fin 4)) :
    allMiss (otherMeetsGL hm l w) S = (Finset.univ : Finset (Fin 4)).biUnion fun d =>
      (Finset.univ.filter fun x : {y : Fin 16 // y ≠ l} => inSibBlock d l x.val) ×ˢ
      (Finset.univ.filter fun a : ValidCW sh =>
        (¬ ∃ j ∈ S, j.val = d.val) ∧ ∀ i : Fin 4, i ∈ S → i.val < d.val → dgt hm a i < dgt hm w i) := by
  ext ⟨x, a⟩
  simp only [allMiss, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
    Finset.mem_product]
  simp only [otherMeetsGL, priorMeetsGL]
  obtain ⟨dx, hdx⟩ := inSibBlock_exists_of_ne l x.val x.property
  have huniq : ∀ d, inSibBlock d l x.val → d = dx := fun d hd => inSibBlock_disjoint d dx l x.val hd hdx
  constructor
  · intro h
    refine ⟨dx, hdx, ?_, ?_⟩
    · rintro ⟨j, hj, hjd⟩
      have hjeq : j = dx := Fin.ext hjd
      exact h j hj (Or.inl (hjeq ▸ hdx))
    · intro i hi hlt
      have hsame : inSameSubtree i l x.val := divDepth_before_gl l x.val dx i hdx hlt
      have hnot := h i hi
      by_contra hge
      push Not at hge
      exact hnot (Or.inr ⟨hsame, hge⟩)
  · rintro ⟨d, hd, hno, hlt⟩ j hj hmeet
    have hdd : d = dx := huniq d hd
    subst hdd
    rcases lt_trichotomy j.val d.val with hlt_d | heq_d | hgt_d
    · rcases hmeet with hsib | ⟨_, hle⟩
      · have := huniq j hsib
        rw [this] at hlt_d; omega
      · have := hlt j hj hlt_d
        simp only [dgt] at this; omega
    · exact hno ⟨j, hj, heq_d⟩
    · have hafter := divDepth_after_gl l x.val d j hd hgt_d
      rcases hmeet with hsib | ⟨hsame, _⟩
      · exact hafter.1 hsib
      · exact hafter.2 hsame

theorem card_sibBlock_subtype (d : Fin 4) :
    (Finset.univ.filter fun x : {y : Fin 16 // y ≠ l} => inSibBlock d l x.val).card = 2 ^ (3 - d.val) := by
  rw [← sibBlock_card l d]
  refine Finset.card_bij (fun x _ => x.val) ?_ ?_ ?_
  · intro x hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩
  · intro x₁ _ x₂ _ h; exact Subtype.ext h
  · intro y hy
    have hsy : inSibBlock d l y := (Finset.mem_filter.mp hy).2
    exact ⟨⟨y, ne_of_inSibBlock d l y hsy⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsy⟩, rfl⟩

theorem wHit_eq_box (M : ValidCW sh → ℕ) (w : ValidCW sh) (S : Finset (Fin 4)) :
    wHit hm M w S = ∑ a, if (∀ i : Fin 4, i ∈ S → dgt hm a i < dgt hm w i) then M a else 0 := by
  unfold wHit
  rw [allMiss_hitMeetsGL_eq_box hm w S, Finset.sum_filter]

theorem wOther_eq_cuts (M : ValidCW sh → ℕ) (w : ValidCW sh) (S : Finset (Fin 4)) :
    wOther hm l M w S = ∑ d : Fin 4, 2 ^ (3 - d.val) *
      (if (∃ j ∈ S, j.val = d.val) then 0 else
        ∑ a, if (∀ i : Fin 4, i ∈ S → i.val < d.val → dgt hm a i < dgt hm w i) then M a else 0) := by
  unfold wOther
  rw [allMiss_otherMeetsGL_eq_blocks hm l w S, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.sum_product]
    simp only [Finset.sum_const, smul_eq_mul]
    rw [card_sibBlock_subtype l d]
    congr 1
    by_cases hno : ∃ j ∈ S, j.val = d.val
    · rw [if_pos hno]
      refine Finset.sum_eq_zero fun a ha => ?_
      exact absurd hno (Finset.mem_filter.mp ha).2.1
    · rw [if_neg hno, Finset.sum_filter]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [hno, not_false_eq_true, true_and]
  · intro d₁ _ d₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have h1 := (Finset.mem_filter.mp (Finset.mem_product.mp hp1).1).2
    have h2 := (Finset.mem_filter.mp (Finset.mem_product.mp hp2).1).2
    exact hne (inSibBlock_disjoint d₁ d₂ l p.1.val h1 h2)

end WeightedGL

theorem card_allMiss_otherMeetsGL {sh : BgsShape} (hm : sh.m = 4)
    (hsmall : (∏ i : Fin sh.m, (sh.caps i + 1)) < Coeff.base)
    (l : Fin 16) (w : ValidCW sh) (S : Finset (Fin 4)) :
    (allMiss (otherMeetsGL hm l w) S).card = (pairAD_GL hm w S).2 := by
  rw [allMiss_otherMeetsGL_eq_blocks hm l w S, Finset.card_biUnion]
  · unfold pairAD_GL
    dsimp only
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.card_product, card_sibBlock_subtype l d]
    congr 1
    unfold shapeMissGL
    by_cases hno : ∃ j ∈ S, j.val = d.val
    · rw [dif_pos hno]
      refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun a _ h => h.1 hno)
    · rw [dif_neg hno]
      have hf : (Finset.univ.filter fun a : ValidCW sh =>
          (¬ ∃ j ∈ S, j.val = d.val) ∧ ∀ i : Fin 4, i ∈ S → i.val < d.val → dgt hm a i < dgt hm w i) =
        boundedCW sh (fun i =>
          if (⟨i.val, by omega⟩ : Fin 4) ∈ S ∧ i.val < d.val then (w.val i).val else sh.caps i + 1) := by
        ext a
        simp only [boundedCW, Finset.mem_filter, Finset.mem_univ, true_and, hno, not_false_eq_true]
        constructor
        · intro h i
          split_ifs with hi
          · exact h ⟨i.val, by omega⟩ hi.1 hi.2
          · exact Nat.lt_succ_of_le (a.property.1 i)
        · intro h i hi hlt
          have := h ⟨i.val, by omega⟩
          simp only [hi, hlt, and_self, ↓reduceIte] at this
          exact this
      rw [hf]
      refine card_boundedCW sh hsmall _ (fun i => ?_)
      split_ifs
      · exact Nat.le_succ_of_le (w.property.1 i)
      · exact le_rfl
  · intro d₁ _ d₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have h1 := (Finset.mem_filter.mp (Finset.mem_product.mp hp1).1).2
    have h2 := (Finset.mem_filter.mp (Finset.mem_product.mp hp2).1).2
    exact hne (inSibBlock_disjoint d₁ d₂ l p.1.val h1 h2)

section Reader
variable {sh : BgsShape} (hm : sh.m = 4)

theorem wHit_eq_cutK (c0 c1 c2 c3 : ℕ)
    (hc0 : sh.caps ⟨0, by omega⟩ = c0) (hc1 : sh.caps ⟨1, by omega⟩ = c1)
    (hc2 : sh.caps ⟨2, by omega⟩ = c2) (hc3 : sh.caps ⟨3, by omega⟩ = c3)
    (L : List (List ℕ)) (hL : L.Nodup) (V : List ℕ) (hlen : L.length = V.length)
    (henum : ∀ f : List ℕ → ℕ, ∑ w : ValidCW sh, f (digOf hm w) = (L.map f).sum)
    (W : ValidCW sh → ℕ) (hW : ∀ w, W w = V.getD (L.idxOf (digOf hm w)) 0)
    (hsmall : V.sum * ((c0 + 1) * (c1 + 1) * ((c2 + 1) * (c3 + 1))) < Coeff.base)
    (mask : ℕ) (w : ValidCW sh) :
    wHit hm W w (finsetOfMask mask) =
      cutK c0 c1 c2 c3 (PGL c0 c1 c2 c3 (L.zip V)) mask 4 (digOf hm w) := by
  rw [cutK_eq hm c0 c1 c2 c3 hc0 hc1 hc2 hc3 L hL V hlen henum W hW hsmall, if_neg (by omega),
    wHit_eq_box]
  refine Finset.sum_congr rfl fun a _ => if_congr ?_ rfl rfl
  simp only [mem_finsetOfMask_iff]
  exact ⟨fun h i hb _ => h i hb, fun h i hb => h i hb i.isLt⟩

theorem wOther_eq_cutK (l : Fin 16) (c0 c1 c2 c3 : ℕ)
    (hc0 : sh.caps ⟨0, by omega⟩ = c0) (hc1 : sh.caps ⟨1, by omega⟩ = c1)
    (hc2 : sh.caps ⟨2, by omega⟩ = c2) (hc3 : sh.caps ⟨3, by omega⟩ = c3)
    (L : List (List ℕ)) (hL : L.Nodup) (V : List ℕ) (hlen : L.length = V.length)
    (henum : ∀ f : List ℕ → ℕ, ∑ w : ValidCW sh, f (digOf hm w) = (L.map f).sum)
    (W : ValidCW sh → ℕ) (hW : ∀ w, W w = V.getD (L.idxOf (digOf hm w)) 0)
    (hsmall : V.sum * ((c0 + 1) * (c1 + 1) * ((c2 + 1) * (c3 + 1))) < Coeff.base)
    (mask : ℕ) (w : ValidCW sh) :
    wOther hm l W w (finsetOfMask mask) =
      8 * cutK c0 c1 c2 c3 (PGL c0 c1 c2 c3 (L.zip V)) mask 0 (digOf hm w) +
      4 * cutK c0 c1 c2 c3 (PGL c0 c1 c2 c3 (L.zip V)) mask 1 (digOf hm w) +
      2 * cutK c0 c1 c2 c3 (PGL c0 c1 c2 c3 (L.zip V)) mask 2 (digOf hm w) +
      cutK c0 c1 c2 c3 (PGL c0 c1 c2 c3 (L.zip V)) mask 3 (digOf hm w) := by
  rw [wOther_eq_cuts, Fin.sum_univ_four]
  have key : ∀ d : Fin 4,
      (if (∃ j ∈ finsetOfMask (n := 4) mask, j.val = d.val) then 0 else
        ∑ a, if (∀ i : Fin 4, i ∈ finsetOfMask (n := 4) mask → i.val < d.val → dgt hm a i < dgt hm w i)
          then W a else 0) =
      cutK c0 c1 c2 c3 (PGL c0 c1 c2 c3 (L.zip V)) mask d.val (digOf hm w) := by
    intro d
    rw [cutK_eq hm c0 c1 c2 c3 hc0 hc1 hc2 hc3 L hL V hlen henum W hW hsmall]
    have hiff : (∃ j ∈ finsetOfMask (n := 4) mask, j.val = d.val) ↔ (d.val < 4 ∧ bitOn mask d.val) := by
      constructor
      · rintro ⟨j, hj, hjd⟩
        have := (mem_finsetOfMask_iff mask j).mp hj
        rw [hjd] at this
        exact ⟨d.isLt, this⟩
      · rintro ⟨_, hb⟩
        exact ⟨d, (mem_finsetOfMask_iff mask d).mpr hb, rfl⟩
    by_cases hb : d.val < 4 ∧ bitOn mask d.val
    · rw [if_pos (hiff.mpr hb), if_pos hb]
    · rw [if_neg (fun h => hb (hiff.mp h)), if_neg hb]
      refine Finset.sum_congr rfl fun a _ => if_congr ?_ rfl rfl
      simp only [mem_finsetOfMask_iff]
  rw [key 0, key 1, key 2, key 3]
  have e0 : ((0 : Fin 4) : ℕ) = 0 := rfl
  have e1 : ((1 : Fin 4) : ℕ) = 1 := rfl
  have e2 : ((2 : Fin 4) : ℕ) = 2 := rfl
  have e3 : ((3 : Fin 4) : ℕ) = 3 := rfl
  simp only [e0, e1, e2, e3]
  ring

/-! ### 3. Size bounds for the injectivity step -/

theorem wHit_le_total (M : ValidCW sh → ℕ) (w : ValidCW sh) (S : Finset (Fin 4)) :
    wHit hm M w S ≤ ∑ a, M a := by
  unfold wHit
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)

theorem wOther_le_total (l : Fin 16) (M : ValidCW sh → ℕ) (w : ValidCW sh) (S : Finset (Fin 4)) :
    wOther hm l M w S ≤ 15 * ∑ a, M a := by
  have hco : Fintype.card {x : Fin 16 // x ≠ l} = 15 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
  unfold wOther
  calc ∑ p ∈ allMiss (otherMeetsGL hm l w) S, M p.2
      ≤ ∑ p : {x : Fin 16 // x ≠ l} × ValidCW sh, M p.2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
    _ = 15 * ∑ a, M a := by
        rw [Fintype.sum_prod_type]
        simp [Finset.sum_const, hco]

theorem cell_le (l : Fin 16) (M : ValidCW sh → ℕ) (S : Finset (Fin 4)) (v o : ℕ) (hvo : v + o ≤ 6) :
    ∑ w, M w * wHit hm M w S ^ v * wOther hm l M w S ^ o ≤ (∑ a, M a) ^ 7 * 15 ^ 6 := by
  set Wt := ∑ a, M a
  calc ∑ w, M w * wHit hm M w S ^ v * wOther hm l M w S ^ o
      ≤ ∑ w, M w * Wt ^ v * (15 * Wt) ^ o := by
        apply Finset.sum_le_sum; intro w _
        exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (wHit_le_total hm M w S) _))
          (Nat.pow_le_pow_left (wOther_le_total hm l M w S) _)
    _ = Wt ^ (1 + v + o) * 15 ^ o := by
        rw [← Finset.sum_mul, ← Finset.sum_mul, mul_pow]; ring
    _ ≤ Wt ^ 7 * 15 ^ 6 := by
        rcases Nat.eq_zero_or_pos Wt with h0 | hpos
        · rw [h0, zero_pow (by omega)]; simp
        · exact Nat.mul_le_mul (Nat.pow_le_pow_right hpos (by omega))
            (Nat.pow_le_pow_right (by norm_num) (by omega))

/-! ### 4. The weighted sVo identity -/

/-- **Weighted `sVoVal_eq_sum`.** One kernel equality `hchk` per shape certifies every weighted cell. -/
theorem sVo_identity (l : Fin 16) (c0 c1 c2 c3 : ℕ)
    (hc0 : sh.caps ⟨0, by omega⟩ = c0) (hc1 : sh.caps ⟨1, by omega⟩ = c1)
    (hc2 : sh.caps ⟨2, by omega⟩ = c2) (hc3 : sh.caps ⟨3, by omega⟩ = c3)
    (L : List (List ℕ)) (hL : L.Nodup) (V : List ℕ) (hlen : L.length = V.length)
    (henum : ∀ f : List ℕ → ℕ, ∑ w : ValidCW sh, f (digOf hm w) = (L.map f).sum)
    (W : ValidCW sh → ℕ) (hW : ∀ w, W w = V.getD (L.idxOf (digOf hm w)) 0)
    (hsmall : V.sum * ((c0 + 1) * (c1 + 1) * ((c2 + 1) * (c3 + 1))) < Coeff.base)
    (B : ℕ) (hB : V.sum ^ 7 * 15 ^ 6 < B) (sv : ℕ → ℕ → ℕ → ℕ)
    (hchk : ((L.zip V).map (fun p => p.2 *
        allMasksB B (fun m j => cutK c0 c1 c2 c3 (PGL c0 c1 c2 c3 (L.zip V)) m j p.1))).sum =
      (List.range 16).foldr (fun m acc => placeB B schedGL (fun c => sv m c.1 c.2) + B ^ 28 * acc) 0)
    (hsv : ∀ x ∈ schedAll, sv x.1 x.2.1 x.2.2 < B)
    (mask : ℕ) (hmask : mask < 16) (v o : ℕ) (hvo : v + o ≤ 6) :
    ∑ w, W w * wHit hm W w (finsetOfMask mask) ^ v * wOther hm l W w (finsetOfMask mask) ^ o =
      sv mask v o := by
  have hWt : ∑ a, W a = V.sum := wsum_total hm L hL V hlen henum W hW
  have hB0 : 0 < B := lt_of_le_of_lt (Nat.zero_le _) hB
  set PG := PGL c0 c1 c2 c3 (L.zip V)
  let FL3 : ℕ × ℕ × ℕ → ℕ := fun x =>
    ∑ w, W w * wHit hm W w (finsetOfMask x.1) ^ x.2.1 * wOther hm l W w (finsetOfMask x.1) ^ x.2.2
  have hpack : placeB B schedAll FL3 = placeB B schedAll (fun x => sv x.1 x.2.1 x.2.2) := by
    have h1 : placeB B schedAll FL3 = ∑ w, W w * placeB B schedAll (fun x =>
        wHit hm W w (finsetOfMask x.1) ^ x.2.1 * wOther hm l W w (finsetOfMask x.1) ^ x.2.2) := by
      rw [← placeB_wsum]
      congr 1; funext x
      refine Finset.sum_congr rfl fun w _ => by ring
    have h2 : ∀ w : ValidCW sh, placeB B schedAll (fun x =>
        wHit hm W w (finsetOfMask x.1) ^ x.2.1 * wOther hm l W w (finsetOfMask x.1) ^ x.2.2) =
        allMasksB B (fun m j => cutK c0 c1 c2 c3 PG m j (digOf hm w)) := by
      intro w
      rw [allMasksB_eq]
      refine congrArg (placeB B schedAll) (funext fun x => ?_)
      rw [wHit_eq_cutK hm c0 c1 c2 c3 hc0 hc1 hc2 hc3 L hL V hlen henum W hW hsmall,
        wOther_eq_cutK hm l c0 c1 c2 c3 hc0 hc1 hc2 hc3 L hL V hlen henum W hW hsmall]
    rw [h1]
    simp_rw [h2]
    rw [wsum_eq_zip hm L hL V hlen henum W hW
      (fun e => allMasksB B (fun m j => cutK c0 c1 c2 c3 PG m j e)), hchk]
    unfold schedAll
    rw [placeB_flat]
  have hlt1 : ∀ x ∈ schedAll, FL3 x < B := by
    intro x hx
    have hb := List.all_eq_true.mp schedAll_bounds x hx
    simp only [decide_eq_true_eq] at hb
    calc FL3 x ≤ (∑ a, W a) ^ 7 * 15 ^ 6 := cell_le hm l W _ _ _ hb.2
      _ < B := by rw [hWt]; exact hB
  have := placeB_injective hB0 hlt1 hsv hpack (mask, v, o) (mem_schedAll hmask hvo)
  exact this
end Reader

section Num
variable {sh : BgsShape} (hm : sh.m = 4) (l : Fin 16)

/-- **Weighted numerator = packed IE numerator**, given the weighted sVo cells for every mask. -/
theorem wLocNum_eq_locNumOf (W : ValidCW sh → ℕ) (sv : ℕ → ℕ → ℕ → ℕ) (v o : ℕ)
    (hsv : ∀ mask, mask < 16 →
      ∑ w, W w * wHit hm W w (finsetOfMask mask) ^ v * wOther hm l W w (finsetOfMask mask) ^ o =
        sv mask v o)
    (U : Type*) [Fintype U] (hu : Fintype.card U ≤ ZC) :
    wLocNum hm l W v o U = locNumOf sv v o (Fintype.card U) := by
  unfold wLocNum locNumOf
  rw [sum_powerset_eq_range_mask 4 (Or.inr rfl), foldl_add_range_int]
  rw [show (1 <<< 4 : ℕ) = 16 from rfl]
  refine Finset.sum_congr rfl fun mask hmask => ?_
  have hmlt : mask < 16 := Finset.mem_range.mp hmask
  rw [finsetOfMask_card_eq_pop 4 (Or.inr rfl) mask hmlt, ← neg_one_pow_eq_if]
  have hcross : crossCnt l U (finsetOfMask mask) = pcL4Arr25.getD (mask * (ZC + 1) + Fintype.card U) 0 := by
    unfold crossCnt
    have hcard_dec : ∀ (d1 d2 : DecidablePred (fun f : U → {x : Fin 16 // x ≠ l} =>
        ∀ i ∈ finsetOfMask (n := 4) mask, ¬ crossCoversBlock l f i)),
        (@Finset.filter _ _ d1 Finset.univ).card = (@Finset.filter _ _ d2 Finset.univ).card := by
      intro d1 d2; congr 1; ext f; simp
    rw [hcard_dec _ _, card_nonSurj_L4 l (finsetOfMask mask) ZC hu]
    rw [maskOfFinset_finsetOfMask_4_cert ⟨mask, hmlt⟩, pcL4Arr25_spec mask (Fintype.card U) hmlt hu]
  rw [hcross, ← hsv mask hmlt]
  push_cast
  ring

theorem card_eq_sum_mult {R : Type*} [Fintype R] (word : R → ValidCW sh) :
    Fintype.card R = ∑ a, mult word a := by
  unfold mult
  rw [← Finset.card_univ]
  exact Finset.card_eq_sum_card_fiberwise (fun r _ => Finset.mem_univ (word r))

/-- **Weighted local bound, row-generic.** All hypotheses are row data checked by `decide +kernel`
    (caps, enumeration, weight list, radix, the packed sVo equality `hchk`, the cell bounds `hsv`, and the
    cross-multiplied table check `hcert`); `hW` / `hword` link the weights to the consumer's rank map. -/
theorem guardlessLocalBoundW_gen (c0 c1 c2 c3 : ℕ)
    (hc0 : sh.caps ⟨0, by omega⟩ = c0) (hc1 : sh.caps ⟨1, by omega⟩ = c1)
    (hc2 : sh.caps ⟨2, by omega⟩ = c2) (hc3 : sh.caps ⟨3, by omega⟩ = c3)
    (L : List (List ℕ)) (hL : L.Nodup) (V : List ℕ) (hlen : L.length = V.length)
    (henum : ∀ f : List ℕ → ℕ, ∑ w : ValidCW sh, f (digOf hm w) = (L.map f).sum)
    (W : ValidCW sh → ℕ) (hW : ∀ w, W w = V.getD (L.idxOf (digOf hm w)) 0)
    (hsmall : V.sum * ((c0 + 1) * (c1 + 1) * ((c2 + 1) * (c3 + 1))) < Coeff.base)
    (B : ℕ) (hB : V.sum ^ 7 * 15 ^ 6 < B) (sv : ℕ → ℕ → ℕ → ℕ)
    (hchk : ((L.zip V).map (fun p => p.2 *
        allMasksB B (fun m j => cutK c0 c1 c2 c3 (PGL c0 c1 c2 c3 (L.zip V)) m j p.1))).sum =
      (List.range 16).foldr (fun m acc => placeB B schedGL (fun c => sv m c.1 c.2) + B ^ 28 * acc) 0)
    (hsvB : ∀ x ∈ schedAll, sv x.1 x.2.1 x.2.2 < B)
    (T : ℕ → ℕ → ℕ → ℕ) (hT : ∀ v o u, ¬ (v + o ≤ 6 ∧ u ≤ ZC) → T v o u = UNIT)
    (hcert : ∀ v o u, v + o ≤ 6 → u ≤ ZC →
      locNumOf sv v o u * (UNIT : ℤ) ≤ (T v o u : ℤ) * ((V.sum ^ (v + o + 1) * 15 ^ (o + u) : ℕ) : ℤ))
    {R : Type*} [Fintype R] [Nonempty R] (word : R → ValidCW sh) (hword : ∀ a, mult word a = W a)
    (H O U : Type*) [Fintype H] [Fintype O] [Fintype U] :
    (locNumR hm l word H O U : ℚ) /
        ((Fintype.card R : ℚ) ^ (Fintype.card H + Fintype.card O + 1) *
          (15 : ℚ) ^ (Fintype.card O + Fintype.card U)) ≤
      (T (Fintype.card H) (Fintype.card O) (Fintype.card U) : ℚ) / (UNIT : ℚ) := by
  have hmult : mult word = W := funext hword
  have hR : Fintype.card R = V.sum := by
    rw [card_eq_sum_mult word, hmult, wsum_total hm L hL V hlen henum W hW]
  by_cases hrange : Fintype.card H + Fintype.card O ≤ 6 ∧ Fintype.card U ≤ ZC
  · obtain ⟨hvo, hu⟩ := hrange
    refine guardlessLocalBoundR hm l word H O U _ ?_
    rw [hmult, hR, wLocNum_eq_locNumOf hm l W sv _ _ ?_ U hu]
    · exact hcert _ _ _ hvo hu
    · intro mask hmask
      exact sVo_identity hm l c0 c1 c2 c3 hc0 hc1 hc2 hc3 L hL V hlen henum W hW hsmall B hB sv hchk hsvB
        mask hmask _ _ hvo
  · rw [hT _ _ _ hrange]
    exact guardlessLocalBoundR_unit hm l word H O U

/-- **Weighted local bound, average (`umean`) form, row-generic.** -/
theorem guardless_local_avg_W_gen (c0 c1 c2 c3 : ℕ)
    (hc0 : sh.caps ⟨0, by omega⟩ = c0) (hc1 : sh.caps ⟨1, by omega⟩ = c1)
    (hc2 : sh.caps ⟨2, by omega⟩ = c2) (hc3 : sh.caps ⟨3, by omega⟩ = c3)
    (L : List (List ℕ)) (hL : L.Nodup) (V : List ℕ) (hlen : L.length = V.length)
    (henum : ∀ f : List ℕ → ℕ, ∑ w : ValidCW sh, f (digOf hm w) = (L.map f).sum)
    (W : ValidCW sh → ℕ) (hW : ∀ w, W w = V.getD (L.idxOf (digOf hm w)) 0)
    (hsmall : V.sum * ((c0 + 1) * (c1 + 1) * ((c2 + 1) * (c3 + 1))) < Coeff.base)
    (B : ℕ) (hB : V.sum ^ 7 * 15 ^ 6 < B) (sv : ℕ → ℕ → ℕ → ℕ)
    (hchk : ((L.zip V).map (fun p => p.2 *
        allMasksB B (fun m j => cutK c0 c1 c2 c3 (PGL c0 c1 c2 c3 (L.zip V)) m j p.1))).sum =
      (List.range 16).foldr (fun m acc => placeB B schedGL (fun c => sv m c.1 c.2) + B ^ 28 * acc) 0)
    (hsvB : ∀ x ∈ schedAll, sv x.1 x.2.1 x.2.2 < B)
    (T : ℕ → ℕ → ℕ → ℕ) (hT : ∀ v o u, ¬ (v + o ≤ 6 ∧ u ≤ ZC) → T v o u = UNIT)
    (hcert : ∀ v o u, v + o ≤ 6 → u ≤ ZC →
      locNumOf sv v o u * (UNIT : ℤ) ≤ (T v o u : ℤ) * ((V.sum ^ (v + o + 1) * 15 ^ (o + u) : ℕ) : ℤ))
    {R : Type*} [Fintype R] [Nonempty R] (word : R → ValidCW sh) (hword : ∀ a, mult word a = W a)
    (H O U : Type*) [Fintype H] [Fintype O] [Fintype U] :
    (∑ p : R × (((H → R) × (O → {x : Fin 16 // x ≠ l} × R)) × (U → {x : Fin 16 // x ≠ l})),
      (if (∀ d : Fin 4,
          (∃ h : H, hitMeetsGL hm (word p.1) (word (p.2.1.1 h)) d) ∨
          (∃ o : O, otherMeetsGL hm l (word p.1) ((p.2.1.2 o).1, word (p.2.1.2 o).2) d) ∨
          crossCoversBlock l p.2.2 d)
        then (1 : ℚ) else 0)) /
      (Fintype.card (R × (((H → R) × (O → {x : Fin 16 // x ≠ l} × R)) ×
        (U → {x : Fin 16 // x ≠ l}))) : ℚ) ≤
      (T (Fintype.card H) (Fintype.card O) (Fintype.card U) : ℚ) / (UNIT : ℚ) := by
  rw [guardless_local_avgR hm l word H O U]
  exact guardlessLocalBoundW_gen hm l c0 c1 c2 c3 hc0 hc1 hc2 hc3 L hL V hlen henum W hW hsmall B hB sv
    hchk hsvB T hT hcert word hword H O U
end Num


/-! #### 2b. Terminal Round-11 Mode 3 `L = 2` Guarded + `lgt` (`shapeL`, weighted `WtL = 512`) -/

def hitMeetsLGT (w a : ValidCW shapeL) (j : Fin 3) : Prop :=
  (w.val j).val ≤ (a.val j).val

def otherMeetsLGT (l : Fin 4) (w : ValidCW shapeL) (p : {x : Fin 4 // x ≠ l} × ValidCW shapeL) (j : Fin 3) : Prop :=
  priorMeetsLGT l (fun k => (w.val k).val) p.1.val (fun k => (p.2.val k).val) j

/-- Weighted Round-11 hit-miss sum. -/
noncomputable def wHitL (M : ValidCW shapeL → ℕ) (w : ValidCW shapeL) (S : Finset (Fin 3)) : ℕ :=
  ∑ a ∈ allMiss (hitMeetsLGT w) S, M a

/-- Weighted Round-11 other-leaf miss sum (leaf uniform over 3, codeword weighted). -/
noncomputable def wOtherL (l : Fin 4) (M : ValidCW shapeL → ℕ) (w : ValidCW shapeL) (S : Finset (Fin 3)) : ℕ :=
  ∑ p ∈ allMiss (otherMeetsLGT l w) S, M p.2

theorem wHitL_eq_pairAD (W : ValidCW shapeL → ℕ)
    (hW : ∀ w, W w = OccLocalWCutL.wtL.getD (enumCWL.idxOf (digOfL w)) 0)
    (w : ValidCW shapeL) (mask : ℕ) :
    wHitL W w (finsetOfMask mask) = (pairAD_LGT3W pgL mask (digOfL w)).1 := by
  let S := finsetOfMask (n := 3) mask
  set s0 := (mask &&& 1) != 0
  set s1 := (mask &&& 2) != 0
  set s2 := (mask &&& 4) != 0
  have h0 : f30 ∈ S ↔ s0 = true := mem_finsetOfMask mask f30
  have h1 : f31 ∈ S ↔ s1 = true := mem_finsetOfMask mask f31
  have h2 : f32 ∈ S ↔ s2 = true := mem_finsetOfMask mask f32
  have hw0 : (w.val f30).val ≤ 10 := w.property.1 f30
  have hw1 : (w.val f31).val ≤ 16 := w.property.1 f31
  have hw2 : (w.val f32).val ≤ 20 := w.property.1 f32
  unfold wHitL pairAD_LGT3W digOfL
  dsimp only
  change ∑ a ∈ allMiss (hitMeetsLGT w) S, W a =
    if ((s0 && ((w.val f30).val == 0)) || (s1 && ((w.val f31).val == 0)) || (s2 && ((w.val f32).val == 0))) = true then 0
    else pq 10 16 20 pgL (if s0 = true then (w.val f30).val - 1 else 10)
      (if s1 = true then (w.val f31).val - 1 else 16)
      (if s2 = true then (w.val f32).val - 1 else 20) 0
  by_cases hz : ((s0 && ((w.val f30).val == 0)) || (s1 && ((w.val f31).val == 0)) || (s2 && ((w.val f32).val == 0))) = true
  · rw [if_pos hz]
    refine Finset.sum_eq_zero fun a ha => ?_
    exfalso
    simp only [allMiss, Finset.mem_filter, Finset.mem_univ, true_and] at ha
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hz
    rcases hz with (⟨hs, hd⟩ | ⟨hs, hd⟩) | ⟨hs, hd⟩
    · exact ha f30 (h0.mpr hs) (by unfold hitMeetsLGT; omega)
    · exact ha f31 (h1.mpr hs) (by unfold hitMeetsLGT; omega)
    · exact ha f32 (h2.mpr hs) (by unfold hitMeetsLGT; omega)
  · rw [if_neg hz]
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, not_or, not_and] at hz
    obtain ⟨⟨hz0, hz1⟩, hz2⟩ := hz
    rw [pqL_eq W hW _ _ _ (by split_ifs <;> omega) (by split_ifs <;> omega) (by split_ifs <;> omega)]
    unfold allMiss
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ => ?_
    have ha0 : (a.val f30).val ≤ 10 := a.property.1 f30
    have ha1 : (a.val f31).val ≤ 16 := a.property.1 f31
    have ha2 : (a.val f32).val ≤ 20 := a.property.1 f32
    have hiff : (∀ j ∈ S, ¬hitMeetsLGT w a j) ↔
        ((a.val f30).val ≤ (if s0 = true then (w.val f30).val - 1 else 10) ∧
         (a.val f31).val ≤ (if s1 = true then (w.val f31).val - 1 else 16) ∧
         (a.val f32).val ≤ (if s2 = true then (w.val f32).val - 1 else 20)) := by
      constructor
      · intro hmiss
        refine ⟨?_, ?_, ?_⟩
        · split_ifs with hs
          · have := hmiss f30 (h0.mpr hs); have := hz0 hs; unfold hitMeetsLGT at *; omega
          · exact ha0
        · split_ifs with hs
          · have := hmiss f31 (h1.mpr hs); have := hz1 hs; unfold hitMeetsLGT at *; omega
          · exact ha1
        · split_ifs with hs
          · have := hmiss f32 (h2.mpr hs); have := hz2 hs; unfold hitMeetsLGT at *; omega
          · exact ha2
      · rintro ⟨b0, b1, b2⟩ j hj
        fin_cases j
        · have hs := h0.mp hj; rw [if_pos hs] at b0; have := hz0 hs; unfold hitMeetsLGT; dsimp only [f30] at *; omega
        · have hs := h1.mp hj; rw [if_pos hs] at b1; have := hz1 hs; unfold hitMeetsLGT; dsimp only [f31] at *; omega
        · have hs := h2.mp hj; rw [if_pos hs] at b2; have := hz2 hs; unfold hitMeetsLGT; dsimp only [f32] at *; omega
    have hiff' : (∀ j ∈ S, ¬hitMeetsLGT w a j) ↔
        ((a.val ⟨0, by decide⟩).val ≤ (if s0 = true then (w.val f30).val - 1 else 10) ∧
         (a.val ⟨1, by decide⟩).val ≤ (if s1 = true then (w.val f31).val - 1 else 16) ∧
         (a.val ⟨2, by decide⟩).val ≤ (if s2 = true then (w.val f32).val - 1 else 20)) := hiff
    apply ite_congr (propext hiff') <;> (intro _; rfl)

theorem wOtherL_eq_pairAD (W : ValidCW shapeL → ℕ)
    (hW : ∀ w, W w = OccLocalWCutL.wtL.getD (enumCWL.idxOf (digOfL w)) 0)
    (l : Fin 4) (w : ValidCW shapeL) (mask : ℕ) :
    wOtherL l W w (finsetOfMask mask) = (pairAD_LGT3W pgL mask (digOfL w)).2 := by
  let S := finsetOfMask (n := 3) mask
  set s0 := (mask &&& 1) != 0
  set s1 := (mask &&& 2) != 0
  set s2 := (mask &&& 4) != 0
  have h0 : f30 ∈ S ↔ s0 = true := mem_finsetOfMask mask f30
  have h1 : f31 ∈ S ↔ s1 = true := mem_finsetOfMask mask f31
  have h2 : f32 ∈ S ↔ s2 = true := mem_finsetOfMask mask f32
  have hw0 : (w.val f30).val ≤ 10 := w.property.1 f30
  let oppSet : Finset ({x : Fin 4 // x ≠ l} × ValidCW shapeL) :=
    (Finset.univ.filter fun x : {y : Fin 4 // y ≠ l} => x.val.val / 2 = (l.val / 2) ^^^ 1) ×ˢ
    (if f30 ∈ S then ∅ else Finset.univ)
  let sibSet : Finset ({x : Fin 4 // x ≠ l} × ValidCW shapeL) :=
    (Finset.univ.filter fun x : {y : Fin 4 // y ≠ l} => x.val.val = l.val ^^^ 1) ×ˢ
    (if f31 ∈ S then ∅ else
      boundedCW shapeL (fun j : Fin 3 =>
        if j.val = 0 then (if f30 ∈ S then (w.val f30).val else 11)
        else if j.val = 1 then (if f32 ∈ S ∧ (w.val f32).val = 0 then 16 else 17)
        else 21))
  have hpart : allMiss (otherMeetsLGT l w) S = oppSet ∪ sibSet := by
    ext ⟨x, a⟩
    simp only [allMiss, oppSet, sibSet, boundedCW,
      Finset.mem_union, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and]
    simp only [otherMeetsLGT, priorMeetsLGT]
    rcases fin4_ne_split l x.val x.property with ⟨hopp, hnsib, hnsame⟩ | ⟨hsib, hsame, hnopp⟩
    · constructor
      · intro h
        left; refine ⟨hopp, ?_⟩
        have h0' : f30 ∉ S := fun h0in => h f30 h0in (Or.inl hopp)
        rw [if_neg h0']; exact Finset.mem_univ _
      · rintro (⟨_, hmem⟩ | ⟨hbad, _⟩)
        · have h0' : f30 ∉ S := by
            by_contra h0in; rw [if_pos h0in] at hmem; exact Finset.notMem_empty _ hmem
          intro j hj
          fin_cases j
          · exact absurd hj h0'
          · simp only [↓reduceIte]
            rintro (h1' | ⟨h2', _⟩)
            · exact hnsib h1'
            · exact x.property (Fin.ext h2')
          · simp only [OfNat.ofNat_ne_zero, ↓reduceIte, OfNat.ofNat_ne_one]
            rintro (⟨h1', _⟩ | ⟨_, h2', _⟩)
            · exact x.property (Fin.ext h1')
            · exact hnsib h2'
        · exact absurd hbad hnsib
    · constructor
      · intro h
        right; refine ⟨hsib, ?_⟩
        have h1' : f31 ∉ S := fun h1in => by
          have := h f31 h1in
          simp only [↓reduceIte] at this
          exact this (Or.inl hsib)
        rw [if_neg h1']
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => ?_⟩
        rcases j with ⟨jv, hjv⟩; change jv < 3 at hjv
        interval_cases jv
        · change (a.val f30).val < (if f30 ∈ S then (w.val f30).val else 11)
          by_cases h0' : f30 ∈ S
          · simp only [h0', ↓reduceIte]
            have := h f30 h0'
            simp only [↓reduceIte] at this
            have : ¬ ((w.val f30).val ≤ (a.val f30).val) := fun hle => this (Or.inr ⟨hsame, hle⟩)
            omega
          · simp only [h0', ↓reduceIte]; exact Nat.lt_succ_of_le (a.property.1 f30)
        · change (a.val f31).val < (if f32 ∈ S ∧ (w.val f32).val = 0 then 16 else 17)
          by_cases h2' : f32 ∈ S ∧ (w.val f32).val = 0
          · rw [if_pos h2']
            have := h f32 h2'.1
            simp only [OfNat.ofNat_ne_zero, ↓reduceIte, OfNat.ofNat_ne_one] at this
            have hne16 : (a.val f31).val ≠ 16 := fun heq => this (Or.inr ⟨h2'.2, hsib, heq⟩)
            have hle16 : (a.val f31).val ≤ 16 := a.property.1 f31
            exact Nat.lt_of_le_of_ne hle16 hne16
          · rw [if_neg h2']; exact Nat.lt_succ_of_le (a.property.1 f31)
        · change (a.val f32).val < 21
          exact Nat.lt_succ_of_le (a.property.1 f32)
      · rintro (⟨hbad, _⟩ | ⟨_, hmem⟩)
        · exact absurd hbad hnopp
        · have h1' : f31 ∉ S := by
            by_contra h1in; rw [if_pos h1in] at hmem; exact Finset.notMem_empty _ hmem
          rw [if_neg h1'] at hmem
          have hbd := (Finset.mem_filter.mp hmem).2
          intro j hj
          fin_cases j
          · simp only [↓reduceIte]
            have h0' : (a.val f30).val < (if f30 ∈ S then (w.val f30).val else 11) := hbd f30
            have hj0 : f30 ∈ S := hj
            rw [if_pos hj0] at h0'
            rintro (hbad | ⟨_, hle⟩)
            · exact hnopp hbad
            · exact absurd hle (Nat.not_le.mpr h0')
          · exact absurd hj h1'
          · simp only [OfNat.ofNat_ne_zero, ↓reduceIte, OfNat.ofNat_ne_one]
            rintro (⟨hbad, _⟩ | ⟨hw0', _, ha16⟩)
            · exact x.property (Fin.ext hbad)
            · have h2' : (a.val f31).val < (if f32 ∈ S ∧ (w.val f32).val = 0 then 16 else 17) := hbd f31
              have hj2 : f32 ∈ S := hj
              have hcond2 : f32 ∈ S ∧ (w.val f32).val = 0 := ⟨hj2, hw0'⟩
              rw [if_pos hcond2] at h2'
              have ha16' : (a.val f31).val = 16 := ha16
              exact absurd ha16' (Nat.ne_of_lt h2')
  have hdisj : Disjoint oppSet sibSet := by
    rw [Finset.disjoint_left]; intro ⟨x, a⟩ ho hs
    have h1' := (Finset.mem_filter.mp (Finset.mem_product.mp ho).1).2
    have h2' := (Finset.mem_filter.mp (Finset.mem_product.mp hs).1).2
    rcases fin4_ne_split l x.val x.property with ⟨_, hnsib, _⟩ | ⟨_, _, hnopp⟩
    · exact hnsib h2'
    · exact hnopp h1'
  unfold wOtherL pairAD_LGT3W digOfL
  dsimp only
  change ∑ p ∈ allMiss (otherMeetsLGT l w) S, W p.2 =
    (if s0 = true then 0 else 2 * 512) +
    (if s1 = true then 0
     else if (s0 && ((w.val f30).val == 0)) = true then 0
     else pq 10 16 20 pgL (if s0 = true then (w.val f30).val - 1 else 10)
       (if (s2 && ((w.val f32).val == 0)) = true then 15 else 16) 20 0)
  rw [hpart, Finset.sum_union hdisj]
  congr 1
  · simp only [oppSet, Finset.sum_product, Finset.sum_const, smul_eq_mul, fin4_oppHalf_card l]
    by_cases hs0 : s0 = true
    · rw [if_pos (h0.mpr hs0), if_pos hs0, Finset.sum_empty, mul_zero]
    · rw [if_neg (mt h0.mp hs0), if_neg hs0, wsum_totalL W hW]
  · simp only [sibSet, Finset.sum_product, Finset.sum_const, smul_eq_mul, fin4_sibLeaf_card l, one_mul]
    by_cases hs1 : s1 = true
    · rw [if_pos (h1.mpr hs1), if_pos hs1, Finset.sum_empty]
    · rw [if_neg (mt h1.mp hs1), if_neg hs1]
      by_cases hz : (s0 && ((w.val f30).val == 0)) = true
      · rw [if_pos hz]
        simp only [Bool.and_eq_true, beq_iff_eq] at hz
        refine Finset.sum_eq_zero fun a ha => ?_
        exfalso
        have hbd := (Finset.mem_filter.mp ha).2 f30
        change (a.val f30).val < (if f30 ∈ S then (w.val f30).val else 11) at hbd
        rw [if_pos (h0.mpr hz.1), hz.2] at hbd
        omega
      · rw [if_neg hz]
        simp only [Bool.and_eq_true, beq_iff_eq, not_and] at hz
        rw [pqL_eq W hW _ _ 20 (by split_ifs <;> omega) (by split_ifs <;> omega) le_rfl]
        unfold boundedCW
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun a _ => ?_
        have ha0 : (a.val f30).val ≤ 10 := a.property.1 f30
        have ha1 : (a.val f31).val ≤ 16 := a.property.1 f31
        have ha2 : (a.val f32).val ≤ 20 := a.property.1 f32
        refine if_congr ?_ rfl rfl
        change _ ↔ ((a.val f30).val ≤ (if s0 = true then (w.val f30).val - 1 else 10) ∧
          (a.val f31).val ≤ (if (s2 && ((w.val f32).val == 0)) = true then 15 else 16) ∧
          (a.val f32).val ≤ 20)
        constructor
        · intro hbd
          refine ⟨?_, ?_, ha2⟩
          · have hbd0 := hbd f30
            change (a.val f30).val < (if f30 ∈ S then (w.val f30).val else 11) at hbd0
            split_ifs with hs0
            · rw [if_pos (h0.mpr hs0)] at hbd0; have := hz hs0; omega
            · exact ha0
          · have hbd1 := hbd f31
            change (a.val f31).val < (if f32 ∈ S ∧ (w.val f32).val = 0 then 16 else 17) at hbd1
            split_ifs with hs2
            · simp only [Bool.and_eq_true, beq_iff_eq] at hs2
              rw [if_pos ⟨h2.mpr hs2.1, hs2.2⟩] at hbd1; omega
            · exact ha1
        · rintro ⟨b0, b1, _⟩ j
          fin_cases j
          · change (a.val f30).val < (if f30 ∈ S then (w.val f30).val else 11)
            by_cases hs0 : s0 = true
            · rw [if_pos (h0.mpr hs0)]; rw [if_pos hs0] at b0; have := hz hs0; omega
            · rw [if_neg (mt h0.mp hs0)]; omega
          · change (a.val f31).val < (if f32 ∈ S ∧ (w.val f32).val = 0 then 16 else 17)
            by_cases hc : f32 ∈ S ∧ (w.val f32).val = 0
            · rw [if_pos hc]
              have hc' : (s2 && ((w.val f32).val == 0)) = true := by simp [h2.mp hc.1, hc.2]
              rw [if_pos hc'] at b1; omega
            · rw [if_neg hc]; omega
          · change (a.val f32).val < 21; omega

private noncomputable def lgtSumIntW (W : ValidCW shapeL → ℕ) (c : Cell) : Int :=
  ∑ w : ValidCW shapeL,
    (W w : Int) *
      ∑ mask ∈ Finset.range 8,
        (if ((List.range 3).foldl (fun acc i => acc + ((mask >>> i) &&& 1)) 0) % 2 = 1 then (-1 : Int) else 1) *
        lgtMonomial (pairAD_LGT3W pgL mask (digOfL w)).1 (pairAD_LGT3W pgL mask (digOfL w)).2 c

private theorem lgtSumIntW_eq (W : ValidCW shapeL → ℕ)
    (hW : ∀ w, W w = OccLocalWCutL.wtL.getD (enumCWL.idxOf (digOfL w)) 0)
    (l : Fin 4) {R : Type*} [Fintype R] (word : R → ValidCW shapeL) (hword : ∀ a, mult word a = W a)
    {v' o' : Nat} (H' O' : Type*) [Fintype H'] [Fintype O']
    (hv' : Fintype.card H' = v') (ho' : Fintype.card O' = o') :
    ((∑ r : R,
        (jointGames H' O' R ({x : Fin 4 // x ≠ l} × R)
          (fun a j => hitMeetsLGT (word r) (word a) j)
          (fun p j => otherMeetsLGT l (word r) (p.1, word p.2) j)).card : Nat) : Int) =
      lgtSumIntW W (v', o') := by
  have hh : ∀ (r : R) (S : Finset (Fin 3)),
      (allMiss (fun a j => hitMeetsLGT (word r) (word a) j) S).card = wHitL W (word r) S := by
    intro r S
    unfold wHitL
    rw [card_allMiss_comp word (hitMeetsLGT (word r)) S]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← hword a]; unfold mult; congr 1; ext r'; simp
  have ho : ∀ (r : R) (S : Finset (Fin 3)),
      (allMiss (fun (p : {x : Fin 4 // x ≠ l} × R) j => otherMeetsLGT l (word r) (p.1, word p.2) j) S).card =
        wOtherL l W (word r) S := by
    intro r S
    unfold wOtherL
    rw [card_allMiss_comp (fun q : {x : Fin 4 // x ≠ l} × R => (q.1, word q.2))
      (otherMeetsLGT l (word r)) S]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← hword p.2]
    convert card_fiber_prodMap word p using 3
  rw [Nat.cast_sum]
  simp_rw [jointGames_card, hh, ho]
  rw [sum_comp_mult word (fun w =>
    ∑ S ∈ (Finset.univ : Finset (Fin 3)).powerset,
      (-1 : Int) ^ S.card * ((wHitL W w S : Int) ^ Fintype.card H' * (wOtherL l W w S : Int) ^ Fintype.card O'))]
  unfold lgtSumIntW
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [hword w, nsmul_eq_mul, sum_powerset_eq_range_mask 3 (Or.inl rfl)]
  refine congrArg ((W w : Int) * ·) ?_
  refine Finset.sum_congr rfl fun mask hmask => ?_
  have hmlt : mask < 8 := Finset.mem_range.mp hmask
  rw [finsetOfMask_card_eq_pop 3 (Or.inl rfl) mask hmlt, ← neg_one_pow_eq_if,
    wHitL_eq_pairAD W hW w mask, wOtherL_eq_pairAD W hW l w mask, hv', ho']
  unfold lgtMonomial; push_cast; rfl

/-- Exact rational equality for weighted Mode 3 `L = 2` guarded + `lgt` local coverage at fixed `(v, o)`
    with `1 ≤ v + o ≤ 6` over any rank map `word : R → ValidCW shapeL` with multiplicities `W`. -/
theorem lgtLocalEqW (W : ValidCW shapeL → ℕ)
    (hW : ∀ w, W w = OccLocalWCutL.wtL.getD (enumCWL.idxOf (digOfL w)) 0)
    (l : Fin 4) {R : Type*} [Fintype R] [Nonempty R] (word : R → ValidCW shapeL)
    (hword : ∀ a, mult word a = W a)
    (H O : Type*) [Fintype H] [Fintype O]
    (h1 : 1 ≤ Fintype.card H + Fintype.card O) (h6 : Fintype.card H + Fintype.card O ≤ 6) :
    let v := Fintype.card H
    let o := Fintype.card O
    ((∑ r : R,
        (jointGames H O R ({x : Fin 4 // x ≠ l} × R)
          (fun a j => hitMeetsLGT (word r) (word a) j)
          (fun p j => otherMeetsLGT l (word r) (p.1, word p.2) j)).card : ℚ) /
      ((Fintype.card R : ℚ) ^ (v + o + 1) * (3 : ℚ) ^ o)) =
      ((OccLocalTablesL.localFractionLGT (v + o) v).1 : ℚ) /
      ((OccLocalTablesL.localFractionLGT (v + o) v).2 : ℚ) := by
  intro v o
  have hR : Fintype.card R = 512 := by
    rw [card_eq_sum_mult word]
    simp_rw [hword]
    exact wsum_totalL W hW
  have hplace : placeLGT schedLGT (lgtSumIntW W) = placeLGT schedLGT (fun c => (lgtUnredNum c : Int)) := by
    have hok : ((enumCWL.zip OccLocalWCutL.wtL).map (fun p => (p.2 : Int) * fastTermLGT3W pgL p.1)).sum =
        placeLGT schedLGT (fun c => (lgtUnredNum c : Int)) := lgt_horner_ok
    rw [← hok, ← wsum_eq_zipL_int W hW (fastTermLGT3W pgL)]
    unfold lgtSumIntW
    generalize pgL = pg
    rw [placeLGT_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [placeLGT_mul_const, placeLGT_sum]
    refine congrArg ((W w : Int) * ·) ?_
    unfold fastTermLGT3W
    rw [foldl_add_range_int]
    refine Finset.sum_congr rfl fun mask _ => ?_
    rw [placeLGT_mul_const, lgtSched_horner]
  have hf_bounds : ∀ c ∈ schedLGT, 0 ≤ lgtSumIntW W c ∧ lgtSumIntW W c < placeBaseLGT := by
    intro c hc
    have hcb := of_decide_eq_true (List.all_eq_true.mp schedLGT_bounds c hc)
    rw [← lgtSumIntW_eq W hW l word hword (Fin c.1) (Fin c.2) (Fintype.card_fin _) (Fintype.card_fin _)]
    refine ⟨Nat.cast_nonneg _, ?_⟩
    have hco : Fintype.card ({x : Fin 4 // x ≠ l}) = 3 := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
    have hle : (∑ r : R,
        (jointGames (Fin c.1) (Fin c.2) R ({x : Fin 4 // x ≠ l} × R)
          (fun a j => hitMeetsLGT (word r) (word a) j)
          (fun p j => otherMeetsLGT l (word r) (p.1, word p.2) j)).card) ≤
        512 ^ (c.1 + c.2 + 1) * 3 ^ c.2 := by
      calc _ ≤ ∑ _r : R,
              Fintype.card ((Fin c.1 → R) × (Fin c.2 → {x : Fin 4 // x ≠ l} × R)) := by
            apply Finset.sum_le_sum; intro r _; exact (Finset.card_le_univ _).trans_eq Finset.card_univ
        _ = 512 ^ (c.1 + c.2 + 1) * 3 ^ c.2 := by
            simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_prod,
              Fintype.card_fun, Fintype.card_fin, hR, hco]
            rw [mul_pow]; ring
    have hlt : 512 ^ (c.1 + c.2 + 1) * 3 ^ c.2 < placeBaseLGT := by
      calc 512 ^ (c.1 + c.2 + 1) * 3 ^ c.2
          ≤ 512 ^ 7 * 3 ^ 6 := Nat.mul_le_mul
            (Nat.pow_le_pow_right (by norm_num) (by omega))
            (Nat.pow_le_pow_right (by norm_num) (by omega))
        _ < placeBaseLGT := lgt_bound_lt_placeBaseLGT
    exact_mod_cast Nat.lt_of_le_of_lt hle hlt
  have hg_bounds : ∀ c ∈ schedLGT, 0 ≤ (lgtUnredNum c : Int) ∧ (lgtUnredNum c : Int) < placeBaseLGT := by
    intro c hc
    have hok := of_decide_eq_true (List.all_eq_true.mp lgtUnredNum_ok c hc)
    exact ⟨Nat.cast_nonneg _, by exact_mod_cast hok.2.2⟩
  have hmem : (v, o) ∈ schedLGT := mem_schedLGT_of h1 h6
  have hfeq : lgtSumIntW W (v, o) = (lgtUnredNum (v, o) : Int) :=
    placeLGT_injective hf_bounds hg_bounds hplace (v, o) hmem
  have hok := of_decide_eq_true (List.all_eq_true.mp lgtUnredNum_ok (v, o) hmem)
  have hnum_nat : (∑ r : R,
      (jointGames H O R ({x : Fin 4 // x ≠ l} × R)
        (fun a j => hitMeetsLGT (word r) (word a) j)
        (fun p j => otherMeetsLGT l (word r) (p.1, word p.2) j)).card) = lgtUnredNum (v, o) := by
    have h := (lgtSumIntW_eq W hW l word hword H O rfl rfl).trans hfeq
    exact_mod_cast h
  rw [← Nat.cast_sum, hnum_nat, hR]
  simp only [Nat.cast_ofNat]
  have hd1 : (0 : ℚ) < (512 : ℚ) ^ (v + o + 1) * (3 : ℚ) ^ o := by positivity
  have hd2 : (0 : ℚ) < ((OccLocalTablesL.localFractionLGT (v + o) v).2 : ℚ) := by
    exact_mod_cast hok.1
  rw [div_eq_div_iff hd1.ne' hd2.ne']
  change (lgtUnredNum (v, o) : ℚ) * ((OccLocalTablesL.localFractionLGT (v + o) v).2 : ℚ) =
    ((OccLocalTablesL.localFractionLGT (v + o) v).1 : ℚ) * ((512 : ℚ) ^ (v + o + 1) * (3 : ℚ) ^ o)
  exact_mod_cast hok.2.1

private theorem list_rat_sum_check (pairs : List (Nat × Nat))
    (hpos : ∀ p ∈ pairs, 0 < p.2) :
    let den : Nat := pairs.foldl (fun acc p => acc * p.2) 1
    let num : Nat := pairs.foldl (fun acc p => acc + p.1 * (den / p.2)) 0
    0 < den ∧ (pairs.map fun p => (p.1 : ℚ) / (p.2 : ℚ)).sum = (num : ℚ) / (den : ℚ) := by
  have hprod_mul : ∀ (l : List (Nat × Nat)) (init : Nat),
      l.foldl (fun acc p => acc * p.2) init = init * (l.map Prod.snd).prod := by
    intro l; induction l with
    | nil => intro init; simp
    | cons x xs ih => intro init; simp only [List.foldl_cons, List.map_cons, List.prod_cons, ih]; ring
  have hden_eq : pairs.foldl (fun acc p => acc * p.2) 1 = (pairs.map Prod.snd).prod := by
    rw [hprod_mul, one_mul]
  have hden_pos : 0 < (pairs.map Prod.snd).prod := by
    have haux : ∀ (l : List (Nat × Nat)), (∀ p ∈ l, 0 < p.2) → 0 < (l.map Prod.snd).prod := by
      intro l; induction l with
      | nil => intro _; simp
      | cons x xs ih =>
        intro hl; simp only [List.map_cons, List.prod_cons]
        exact Nat.mul_pos (hl x (List.mem_cons_self ..)) (ih fun p hp => hl p (List.mem_cons_of_mem x hp))
    exact haux pairs hpos
  have hnum_gen : ∀ (l : List (Nat × Nat)) (D init : Nat),
      (∀ p ∈ l, p.2 ∣ D ∧ 0 < p.2) → 0 < D →
      ((l.foldl (fun acc p => acc + p.1 * (D / p.2)) init : Nat) : ℚ) / (D : ℚ) =
        (init : ℚ) / (D : ℚ) + (l.map fun p => (p.1 : ℚ) / (p.2 : ℚ)).sum := by
    intro l; induction l with
    | nil => intro D init _ _; simp
    | cons x xs ih =>
      intro D init hall hD
      have hx := hall x (List.mem_cons_self ..)
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      rw [ih D (init + x.1 * (D / x.2)) (fun p hp => hall p (List.mem_cons_of_mem x hp)) hD]
      have hterm : ((x.1 : ℚ) * ((D / x.2 : Nat) : ℚ)) / (D : ℚ) = (x.1 : ℚ) / (x.2 : ℚ) := by
        have hmul : x.2 * (D / x.2) = D := Nat.mul_div_cancel' hx.1
        have hDne : (D : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
        have hxne : (x.2 : ℚ) ≠ 0 := by exact_mod_cast hx.2.ne'
        rw [div_eq_div_iff hDne hxne]
        have hmulq : (x.2 : ℚ) * ((D / x.2 : Nat) : ℚ) = (D : ℚ) := by exact_mod_cast hmul
        calc (x.1 : ℚ) * ((D / x.2 : Nat) : ℚ) * (x.2 : ℚ)
            = (x.1 : ℚ) * ((x.2 : ℚ) * ((D / x.2 : Nat) : ℚ)) := by ring
          _ = (x.1 : ℚ) * (D : ℚ) := by rw [hmulq]
      push_cast
      rw [add_div, hterm]
      ring
  dsimp only
  refine ⟨by rw [hden_eq]; exact hden_pos, ?_⟩
  rw [hden_eq]
  have hres := hnum_gen pairs (pairs.map Prod.snd).prod 0
    (fun p hp => ⟨List.dvd_prod (List.mem_map.mpr ⟨p, hp, rfl⟩), hpos p hp⟩) hden_pos
  simp only [Nat.cast_zero, zero_div, zero_add] at hres
  exact hres.symm

private theorem mem_jointGames_iff {K H O A D : Type*} [Fintype K] [DecidableEq K]
    [Fintype H] [Fintype O] [Fintype A] [Fintype D]
    {a : A → K → Prop} {d : D → K → Prop} {p : (H → A) × (O → D)} :
    p ∈ jointGames H O A D a d ↔ ∀ i : K, (∃ h, a (p.1 h) i) ∨ (∃ o, d (p.2 o) i) := by
  classical
  simp [jointGames]

/-- Complete weighted Mode 3 `L = 2` guarded + `lgt` terminal round-11 coverage upper bound,
    averaged uniformly over target rank `r : R` and prior `(Fin 4 × R)` tuples read through `word`,
    for ALL `m = Fintype.card I`. -/
theorem lgtLocalBoundW (W : ValidCW shapeL → ℕ)
    (hW : ∀ w, W w = OccLocalWCutL.wtL.getD (enumCWL.idxOf (digOfL w)) 0)
    (l : Fin 4) {R : Type*} [Fintype R] [Nonempty R] (word : R → ValidCW shapeL)
    (hword : ∀ a, mult word a = W a) (I : Type*) [Fintype I] :
    ((∑ r : R,
        (Finset.univ.filter (fun p : I → Fin 4 × R =>
          ∀ j : Fin 3, ∃ i : I,
            priorMeetsLGT l (fun k => ((word r).val k).val) (p i).1
              (fun k => ((word (p i).2).val k).val) j)).card : ℚ) /
      ((4 * Fintype.card R : ℚ) ^ Fintype.card I * (Fintype.card R : ℚ))) ≤
      (tvL160 (Fintype.card I) : ℚ) / (UNIT : ℚ) := by
  let m := Fintype.card I
  have hR : Fintype.card R = 512 := by
    rw [card_eq_sum_mult word]
    simp_rw [hword]
    exact wsum_totalL W hW
  have hRpos : (0 : ℚ) < (Fintype.card R : ℚ) := by rw [hR]; positivity
  have hden_pos : (0 : ℚ) < (4 * Fintype.card R : ℚ) ^ m * (Fintype.card R : ℚ) := by positivity
  by_cases hm0 : m = 0
  · have hEmpty : IsEmpty I := Fintype.card_eq_zero_iff.mp hm0
    have hzero : ∀ r : R,
        (Finset.univ.filter (fun p : I → Fin 4 × R =>
          ∀ j : Fin 3, ∃ i : I,
            priorMeetsLGT l (fun k => ((word r).val k).val) (p i).1
              (fun k => ((word (p i).2).val k).val) j)).card = 0 := by
      intro r; rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro p hp
      obtain ⟨i, _⟩ := (Finset.mem_filter.mp hp).2 f30
      exact hEmpty.elim i
    simp only [hzero, Finset.sum_const_zero, Nat.cast_zero, zero_div]
    exact div_nonneg (Nat.cast_nonneg _) unit_pos_q.le
  · by_cases hm6 : m ≤ 6
    · let covSet (r : R) :=
        Finset.univ.filter (fun p : I → Fin 4 × R =>
          ∀ j : Fin 3, ∃ i : I,
            priorMeetsLGT l (fun k => ((word r).val k).val) (p i).1
              (fun k => ((word (p i).2).val k).val) j)
      let hitOf (p : I → Fin 4 × R) : Finset I :=
        Finset.univ.filter fun i => (p i).1 = l
      have hfib_r (r : R) :
          (covSet r).card = ∑ S : Finset I,
            (jointGames {i : I // i ∈ S} {i : I // i ∉ S}
              R ({x : Fin 4 // x ≠ l} × R)
              (fun a j => hitMeetsLGT (word r) (word a) j)
              (fun q j => otherMeetsLGT l (word r) (q.1, word q.2) j)).card := by
        rw [Finset.card_eq_sum_card_fiberwise (f := hitOf) (t := Finset.univ)
          (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _))]
        refine Finset.sum_congr rfl fun S _ => ?_
        let toPair (p : I → Fin 4 × R) (hp : hitOf p = S) :
            ({i : I // i ∈ S} → R) × ({i : I // i ∉ S} → {x : Fin 4 // x ≠ l} × R) :=
          (fun i => (p i.val).2,
           fun i => (⟨(p i.val).1, fun heq => by
              have hmem : i.val ∈ hitOf p := Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩
              rw [hp] at hmem
              exact i.property hmem⟩,
                     (p i.val).2))
        let ofPair (q : ({i : I // i ∈ S} → R) ×
            ({i : I // i ∉ S} → {x : Fin 4 // x ≠ l} × R)) : I → Fin 4 × R :=
          fun i => if hi : i ∈ S then (l, q.1 ⟨i, hi⟩) else ((q.2 ⟨i, hi⟩).1.val, (q.2 ⟨i, hi⟩).2)
        refine Finset.card_bij (fun q _ => ofPair q) ?_ ?_ ?_ |>.symm
        · intro q hq
          have hcov := mem_jointGames_iff.mp hq
          have hhit : hitOf (ofPair q) = S := by
            ext i; simp only [hitOf, ofPair, Finset.mem_filter, Finset.mem_univ, true_and]
            split_ifs with hi
            · simp [hi]
            · simp [hi, (q.2 ⟨i, hi⟩).1.property]
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => ?_⟩, hhit⟩
          rcases hcov j with ⟨i, hi⟩ | ⟨i, hi⟩
          · refine ⟨i.val, ?_⟩
            simp only [ofPair, dif_pos i.property, priorMeetsLGT]
            fin_cases j
            · simp only [↓reduceIte]; exact Or.inr ⟨trivial, hi⟩
            · simp only [↓reduceIte]; exact Or.inr ⟨trivial, hi⟩
            · exact Or.inl ⟨trivial, hi⟩
          · refine ⟨i.val, ?_⟩
            simp only [ofPair, dif_neg i.property]
            exact hi
        · intro q₁ _ q₂ _ heq
          refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
          · have h := congrFun heq i.val; simp only [ofPair, dif_pos i.property, Prod.mk.injEq] at h; exact h.2
          · have h := congrFun heq i.val; simp only [ofPair, dif_neg i.property, Prod.mk.injEq] at h
            exact Prod.ext (Subtype.ext h.1) h.2
        · intro p hp
          have hcov := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
          have hhit : hitOf p = S := (Finset.mem_filter.mp hp).2
          refine ⟨toPair p hhit, mem_jointGames_iff.mpr (fun j => ?_), ?_⟩
          · obtain ⟨i, hi⟩ := hcov j
            by_cases his : i ∈ S
            · have hpi : (p i).1 = l := (Finset.mem_filter.mp (show i ∈ hitOf p from hhit.symm ▸ his)).2
              left; refine ⟨⟨i, his⟩, ?_⟩
              simp only [toPair, hitMeetsLGT]
              have hsc := fin4_self_checks l
              rw [hpi] at hi
              unfold priorMeetsLGT at hi
              fin_cases j
              · simp only [↓reduceIte] at hi
                rcases hi with hbad | ⟨_, hle⟩
                · exact absurd hbad hsc.1
                · exact hle
              · simp only [↓reduceIte] at hi
                rcases hi with hbad | ⟨_, hle⟩
                · exact absurd hbad hsc.2
                · exact hle
              · simp only [OfNat.ofNat_ne_zero, ↓reduceIte, OfNat.ofNat_ne_one] at hi
                rcases hi with ⟨_, hle⟩ | ⟨_, hbad, _⟩
                · exact hle
                · exact absurd hbad hsc.2
            · right; exact ⟨⟨i, his⟩, hi⟩
          · funext i
            by_cases his : i ∈ S
            · have hpi : (p i).1 = l := (Finset.mem_filter.mp (show i ∈ hitOf p from hhit.symm ▸ his)).2
              simp [ofPair, toPair, dif_pos his, ← hpi]
            · simp [ofPair, toPair, dif_neg his]
      have hsum_split : (∑ r : R, (covSet r).card : ℚ) / ((4 * Fintype.card R : ℚ) ^ m * (Fintype.card R : ℚ)) =
          ∑ v ∈ Finset.range (m + 1),
            ((m.choose v * 3 ^ (m - v) * (OccLocalTablesL.localFractionLGT m v).1 : Nat) : ℚ) /
            ((4 ^ m * (OccLocalTablesL.localFractionLGT m v).2 : Nat) : ℚ) := by
        simp_rw [hfib_r]
        rw [← Nat.cast_sum, Finset.sum_comm]
        have hpartI : (Finset.univ : Finset (Finset I)) =
            (Finset.range (m + 1)).biUnion (fun v => (Finset.univ : Finset I).powersetCard v) := by
          ext S
          simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard,
            Finset.subset_univ, true_and, true_iff]
          exact ⟨S.card, Nat.lt_succ_of_le (by simpa [m] using Finset.card_le_univ S), rfl⟩
        rw [hpartI, Finset.sum_biUnion, Nat.cast_sum, Finset.sum_div]
        · refine Finset.sum_congr rfl fun v hv => ?_
          have hvm : v ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hv)
          have hconst : ∀ S ∈ (Finset.univ : Finset I).powersetCard v,
              ((∑ r : R,
                (jointGames {i : I // i ∈ S} {i : I // i ∉ S}
                  R ({x : Fin 4 // x ≠ l} × R)
                  (fun a j => hitMeetsLGT (word r) (word a) j)
                  (fun q j => otherMeetsLGT l (word r) (q.1, word q.2) j)).card : ℚ) /
                ((4 * Fintype.card R : ℚ) ^ m * (Fintype.card R : ℚ))) =
              ((3 ^ (m - v) * (OccLocalTablesL.localFractionLGT m v).1 : Nat) : ℚ) /
              ((4 ^ m * (OccLocalTablesL.localFractionLGT m v).2 : Nat) : ℚ) := by
            intro S hS
            have hSc : S.card = v := (Finset.mem_powersetCard.mp hS).2
            have hcH : Fintype.card {i : I // i ∈ S} = v := by rw [Fintype.card_coe, hSc]
            have hcO : Fintype.card {i : I // i ∉ S} = m - v := by
              rw [Fintype.card_subtype_compl, Fintype.card_coe, hSc]
            have hHO : Fintype.card {i : I // i ∈ S} + Fintype.card {i : I // i ∉ S} = m := by
              rw [hcH, hcO]; omega
            have hloc := lgtLocalEqW W hW l word hword {i : I // i ∈ S} {i : I // i ∉ S}
              (by rw [hHO]; omega) (by rw [hHO]; exact hm6)
            dsimp only at hloc
            rw [hHO, hcH, hcO] at hloc
            have hnum_eq : (∑ r : R,
                (jointGames {i : I // i ∈ S} {i : I // i ∉ S}
                  R ({x : Fin 4 // x ≠ l} × R)
                  (fun a j => hitMeetsLGT (word r) (word a) j)
                  (fun q j => otherMeetsLGT l (word r) (q.1, word q.2) j)).card : ℚ) =
                ((OccLocalTablesL.localFractionLGT m v).1 : ℚ) /
                ((OccLocalTablesL.localFractionLGT m v).2 : ℚ) *
                ((Fintype.card R : ℚ) ^ (m + 1) * (3 : ℚ) ^ (m - v)) := by
              have hdp : ((Fintype.card R : ℚ) ^ (m + 1) * (3 : ℚ) ^ (m - v)) ≠ 0 := by positivity
              exact (div_eq_iff hdp).mp hloc
            rw [hnum_eq]
            have h4m : ((4 * Fintype.card R : ℚ) ^ m * (Fintype.card R : ℚ)) =
                (4 : ℚ) ^ m * (Fintype.card R : ℚ) ^ (m + 1) := by
              rw [mul_pow, pow_succ]; ring
            rw [h4m]
            have hbpos : (Fintype.card R : ℚ) ^ (m + 1) ≠ 0 := by positivity
            have h4pos : (4 : ℚ) ^ m ≠ 0 := by positivity
            have hdpos : ((OccLocalTablesL.localFractionLGT m v).2 : ℚ) ≠ 0 := by
              have h1 := List.all_eq_true.mp localFractionLGT_den_pos_range (m - 1) (List.mem_range.mpr (by omega))
              have h2 := of_decide_eq_true (List.all_eq_true.mp h1 v (List.mem_range.mpr (by omega)))
              rw [show m - 1 + 1 = m by omega] at h2
              exact_mod_cast h2.ne'
            push_cast
            field_simp [hbpos, h4pos, hdpos]
          simp_rw [Nat.cast_sum]
          rw [Finset.sum_div,
            Finset.sum_congr rfl (fun S hS => hconst S hS),
            Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, nsmul_eq_mul]
          change (m.choose v : ℚ) * _ = _
          push_cast; ring
        · intro i _ j _ hij
          change Disjoint _ _; rw [Finset.disjoint_left]; intro S hSi hSj
          exact hij ((Finset.mem_powersetCard.mp hSi).2.symm.trans (Finset.mem_powersetCard.mp hSj).2)
      change (∑ r : R, (covSet r).card : ℚ) / _ ≤ _
      rw [hsum_split]
      let pairs := (List.range (m + 1)).map fun v =>
        let f := OccLocalTablesL.localFractionLGT m v
        (m.choose v * 3 ^ (m - v) * f.1, 4 ^ m * f.2)
      have hpos_p : ∀ p ∈ pairs, 0 < p.2 := by
        intro p hp
        rcases List.mem_map.mp hp with ⟨v, hv, rfl⟩
        have hvl : v < m + 1 := List.mem_range.mp hv
        have h1 := List.all_eq_true.mp localFractionLGT_den_pos_range (m - 1) (List.mem_range.mpr (by omega))
        have h2 := of_decide_eq_true (List.all_eq_true.mp h1 v (List.mem_range.mpr (by omega)))
        rw [show m - 1 + 1 = m by omega] at h2
        exact Nat.mul_pos (by positivity) h2
      have hlist_eq : (∑ v ∈ Finset.range (m + 1),
          ((m.choose v * 3 ^ (m - v) * (OccLocalTablesL.localFractionLGT m v).1 : Nat) : ℚ) /
          ((4 ^ m * (OccLocalTablesL.localFractionLGT m v).2 : Nat) : ℚ)) =
          (pairs.map fun p => (p.1 : ℚ) / (p.2 : ℚ)).sum := by
        have hgen (k : Nat) (g : Nat → ℚ) : ∑ v ∈ Finset.range k, g v = ((List.range k).map g).sum := by
          induction k with
          | zero => rfl
          | succ k ih =>
            rw [Finset.sum_range_succ, List.range_succ, List.map_append, List.map_singleton,
              List.sum_append, List.sum_singleton, ih]
        rw [hgen, List.map_map]; rfl
      rw [hlist_eq]
      obtain ⟨hden_p, hsum_p⟩ := list_rat_sum_check pairs hpos_p
      rw [hsum_p]
      have hchk : tvL160Check m = true := by
        have h1 := List.all_eq_true.mp tvL160_cert_all (m - 1) (List.mem_range.mpr (by omega))
        rwa [show m - 1 + 1 = m by omega] at h1
      have hineq := of_decide_eq_true hchk
      have hdpq : (0 : ℚ) < ((pairs.foldl (fun acc p => acc * p.2) 1 : Nat) : ℚ) := by exact_mod_cast hden_p
      rw [div_le_div_iff₀ hdpq unit_pos_q]
      exact_mod_cast hineq
    · have htv : tvL160 m = UNIT := by unfold tvL160; rw [if_neg (by omega)]
      rw [htv, div_self unit_pos_q.ne', div_le_one hden_pos]
      have hle : (∑ r : R,
          (Finset.univ.filter (fun p : I → Fin 4 × R =>
            ∀ j : Fin 3, ∃ i : I,
              priorMeetsLGT l (fun k => ((word r).val k).val) (p i).1
                (fun k => ((word (p i).2).val k).val) j)).card) ≤
          (4 * Fintype.card R) ^ m * Fintype.card R := by
        calc _ ≤ ∑ _r : R, Fintype.card (I → Fin 4 × R) := by
              apply Finset.sum_le_sum; intro r _; exact (Finset.card_le_univ _).trans_eq Finset.card_univ
          _ = (4 * Fintype.card R) ^ m * Fintype.card R := by
              simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_fun,
                Fintype.card_prod, Fintype.card_fin]
              ring
      exact_mod_cast hle

end ClassicalCert

/-! ### 3. Row: weighted guardless local bounds (hypothesis-free modulo the rank map) -/

theorem mult_eq_card_filter {sh : BgsShape} {R : Type*} [Fintype R] [DecidableEq (ValidCW sh)]
    (word : R → ValidCW sh) (a : ValidCW sh) :
    mult word a = (Finset.univ.filter (fun r => word r = a)).card := by
  unfold mult
  congr 1
  ext r
  simp

section Row0F
open ShrincsGolfCandidate.M167_2832.OccLocalWCut0
attribute [local instance] Classical.decEq Classical.propDecidable

/-- **Row round 0: weighted local bound, hypothesis-free** (for any rank map `word` whose fibers
    have the round-0 multiplicities `W`, listed by `wt0` in `enumCW4` order). -/
theorem guardlessLocalBoundW0 (W : ValidCW shape0 → ℕ)
    (hW : ∀ w, W w = wt0.getD (enumCW0.idxOf (digOf hm0 w)) 0)
    (l : Fin 16) {R : Type*} [Fintype R] [Nonempty R] (word : R → ValidCW shape0)
    (hword : ∀ a, mult word a = W a) (H O U : Type*) [Fintype H] [Fintype O] [Fintype U] :
    (locNumR hm0 l word H O U : ℚ) /
        ((Fintype.card R : ℚ) ^ (Fintype.card H + Fintype.card O + 1) *
          (15 : ℚ) ^ (Fintype.card O + Fintype.card U)) ≤
      (locGL160 true (Fintype.card H) (Fintype.card O) (Fintype.card U) : ℚ) / (UNIT : ℚ) :=
  guardlessLocalBoundW_gen hm0 l 7 9 10 10 rfl rfl rfl rfl enumCW0 enumCW0_nodup wt0 row0_len row0_enum
    W hW row0_small placeBaseGL row0_radix (sVoVal true) row0_chk row0_svo_lt (locGL160 true) row0_T
    row0_cert word hword H O U


/-- **Row round 0: average (`umean`) form** (`OccFirewall.umean` unfolded). -/
theorem guardless_local_avg_W0 (W : ValidCW shape0 → ℕ)
    (hW : ∀ w, W w = wt0.getD (enumCW0.idxOf (digOf hm0 w)) 0)
    (l : Fin 16) {R : Type*} [Fintype R] [Nonempty R] (word : R → ValidCW shape0)
    (hword : ∀ a, mult word a = W a) (H O U : Type*) [Fintype H] [Fintype O] [Fintype U] :
    (∑ p : R × (((H → R) × (O → {x : Fin 16 // x ≠ l} × R)) × (U → {x : Fin 16 // x ≠ l})),
      (if (∀ d : Fin 4,
          (∃ h : H, hitMeetsGL hm0 (word p.1) (word (p.2.1.1 h)) d) ∨
          (∃ o : O, otherMeetsGL hm0 l (word p.1) ((p.2.1.2 o).1, word (p.2.1.2 o).2) d) ∨
          crossCoversBlock l p.2.2 d)
        then (1 : ℚ) else 0)) /
      (Fintype.card (R × (((H → R) × (O → {x : Fin 16 // x ≠ l} × R)) ×
        (U → {x : Fin 16 // x ≠ l}))) : ℚ) ≤
      (locGL160 true (Fintype.card H) (Fintype.card O) (Fintype.card U) : ℚ) / (UNIT : ℚ) := by
  rw [guardless_local_avgR hm0 l word H O U]
  exact guardlessLocalBoundW0 W hW l word hword H O U

end Row0F

section RowMF
open ShrincsGolfCandidate.M167_2832.OccLocalWCutM
attribute [local instance] Classical.decEq Classical.propDecidable

/-- **Row middle rounds: weighted local bound, hypothesis-free.** -/
theorem guardlessLocalBoundWM (W : ValidCW shapeM → ℕ)
    (hW : ∀ w, W w = wtM.getD (enumCWM.idxOf (digOf hmM w)) 0)
    (l : Fin 16) {R : Type*} [Fintype R] [Nonempty R] (word : R → ValidCW shapeM)
    (hword : ∀ a, mult word a = W a) (H O U : Type*) [Fintype H] [Fintype O] [Fintype U] :
    (locNumR hmM l word H O U : ℚ) /
        ((Fintype.card R : ℚ) ^ (Fintype.card H + Fintype.card O + 1) *
          (15 : ℚ) ^ (Fintype.card O + Fintype.card U)) ≤
      (locGL160 false (Fintype.card H) (Fintype.card O) (Fintype.card U) : ℚ) / (UNIT : ℚ) :=
  guardlessLocalBoundW_gen hmM l 7 8 8 4 rfl rfl rfl rfl enumCWM enumCWM_nodup wtM rowM_len rowM_enum
    W hW rowM_small placeBaseGL rowM_radix (sVoVal false) rowM_chk rowM_svo_lt (locGL160 false) rowM_T
    rowM_cert word hword H O U


/-- **Row middle rounds: average (`umean`) form** (`OccFirewall.umean` unfolded). -/
theorem guardless_local_avg_WM (W : ValidCW shapeM → ℕ)
    (hW : ∀ w, W w = wtM.getD (enumCWM.idxOf (digOf hmM w)) 0)
    (l : Fin 16) {R : Type*} [Fintype R] [Nonempty R] (word : R → ValidCW shapeM)
    (hword : ∀ a, mult word a = W a) (H O U : Type*) [Fintype H] [Fintype O] [Fintype U] :
    (∑ p : R × (((H → R) × (O → {x : Fin 16 // x ≠ l} × R)) × (U → {x : Fin 16 // x ≠ l})),
      (if (∀ d : Fin 4,
          (∃ h : H, hitMeetsGL hmM (word p.1) (word (p.2.1.1 h)) d) ∨
          (∃ o : O, otherMeetsGL hmM l (word p.1) ((p.2.1.2 o).1, word (p.2.1.2 o).2) d) ∨
          crossCoversBlock l p.2.2 d)
        then (1 : ℚ) else 0)) /
      (Fintype.card (R × (((H → R) × (O → {x : Fin 16 // x ≠ l} × R)) ×
        (U → {x : Fin 16 // x ≠ l}))) : ℚ) ≤
      (locGL160 false (Fintype.card H) (Fintype.card O) (Fintype.card U) : ℚ) / (UNIT : ℚ) := by
  rw [guardless_local_avgR hmM l word H O U]
  exact guardlessLocalBoundWM W hW l word hword H O U

end RowMF

/-! ### 4. Canonical row weight functions (the listing `hW` holds by `rfl`) -/

section Canon
open ShrincsGolfCandidate.M167_2832.OccLocalWCut0
open ShrincsGolfCandidate.M167_2832.OccLocalWCutM
attribute [local instance] Classical.decEq Classical.propDecidable

/-- Round-0 multiplicity of a codeword: its `wt0` entry at its `enumCW4` position. -/
def wlawW0 (w : ValidCW shape0) : ℕ := wt0.getD (enumCW0.idxOf (digOf hm0 w)) 0

/-- Middle-round multiplicity of a codeword: its `wtM` entry at its `enumCW4` position. -/
def wlawWM (w : ValidCW shapeM) : ℕ := wtM.getD (enumCWM.idxOf (digOf hmM w)) 0

theorem wlawW0_total : ∑ w, wlawW0 w = 512 := by
  rw [wsum_total hm0 enumCW0 enumCW0_nodup wt0 row0_len row0_enum wlawW0 (fun _ => rfl), row0_sum]

theorem wlawWM_total : ∑ w, wlawWM w = 2000 := by
  rw [wsum_total hmM enumCWM enumCWM_nodup wtM rowM_len rowM_enum wlawWM (fun _ => rfl), rowM_sum]

/-- **Row round 0, canonical weights**: any rank map whose fibers have the `wt0` multiplicities. -/
theorem guardless_local_avg_wlaw0 (l : Fin 16) {R : Type*} [Fintype R] [Nonempty R]
    (word : R → ValidCW shape0) (hword : ∀ a, mult word a = wlawW0 a)
    (H O U : Type*) [Fintype H] [Fintype O] [Fintype U] :
    (∑ p : R × (((H → R) × (O → {x : Fin 16 // x ≠ l} × R)) × (U → {x : Fin 16 // x ≠ l})),
      (if (∀ d : Fin 4,
          (∃ h : H, hitMeetsGL hm0 (word p.1) (word (p.2.1.1 h)) d) ∨
          (∃ o : O, otherMeetsGL hm0 l (word p.1) ((p.2.1.2 o).1, word (p.2.1.2 o).2) d) ∨
          crossCoversBlock l p.2.2 d)
        then (1 : ℚ) else 0)) /
      (Fintype.card (R × (((H → R) × (O → {x : Fin 16 // x ≠ l} × R)) ×
        (U → {x : Fin 16 // x ≠ l}))) : ℚ) ≤
      (locGL160 true (Fintype.card H) (Fintype.card O) (Fintype.card U) : ℚ) / (UNIT : ℚ) :=
  guardless_local_avg_W0 wlawW0 (fun _ => rfl) l word hword H O U

/-- **Row middle rounds, canonical weights.** -/
theorem guardless_local_avg_wlawM (l : Fin 16) {R : Type*} [Fintype R] [Nonempty R]
    (word : R → ValidCW shapeM) (hword : ∀ a, mult word a = wlawWM a)
    (H O U : Type*) [Fintype H] [Fintype O] [Fintype U] :
    (∑ p : R × (((H → R) × (O → {x : Fin 16 // x ≠ l} × R)) × (U → {x : Fin 16 // x ≠ l})),
      (if (∀ d : Fin 4,
          (∃ h : H, hitMeetsGL hmM (word p.1) (word (p.2.1.1 h)) d) ∨
          (∃ o : O, otherMeetsGL hmM l (word p.1) ((p.2.1.2 o).1, word (p.2.1.2 o).2) d) ∨
          crossCoversBlock l p.2.2 d)
        then (1 : ℚ) else 0)) /
      (Fintype.card (R × (((H → R) × (O → {x : Fin 16 // x ≠ l} × R)) ×
        (U → {x : Fin 16 // x ≠ l}))) : ℚ) ≤
      (locGL160 false (Fintype.card H) (Fintype.card O) (Fintype.card U) : ℚ) / (UNIT : ℚ) :=
  guardless_local_avg_WM wlawWM (fun _ => rfl) l word hword H O U

end Canon

/-! ### 5. Bool-generic forms (the `is0` interface of `OccDPBridge`) -/

section BoolForms
attribute [local instance] Classical.decEq Classical.propDecidable

/-- Canonical row weights, `is0`-indexed (`wlawW0` for round 0, `wlawWM` for the middle rounds). -/
def wlawW : (is0 : Bool) → ValidCW (if is0 then shape0 else shapeM) → ℕ
  | true => wlawW0
  | false => wlawWM

/-- **Row weighted local bound, `is0`-generic card form** (the weighted `guardlessLocalBound`). -/
theorem guardlessLocalBoundW (is0 : Bool) (l : Fin 16) {R : Type*} [Fintype R] [Nonempty R]
    (word : R → ValidCW (if is0 then shape0 else shapeM)) (hword : ∀ a, mult word a = wlawW is0 a)
    (H O U : Type*) [Fintype H] [Fintype O] [Fintype U] :
    let sh := if is0 then shape0 else shapeM
    let hm : sh.m = 4 := by cases is0 <;> rfl
    (locNumR hm l word H O U : ℚ) /
        ((Fintype.card R : ℚ) ^ (Fintype.card H + Fintype.card O + 1) *
          (15 : ℚ) ^ (Fintype.card O + Fintype.card U)) ≤
      (locGL160 is0 (Fintype.card H) (Fintype.card O) (Fintype.card U) : ℚ) / (UNIT : ℚ) := by
  cases is0
  · exact guardlessLocalBoundWM wlawWM (fun _ => rfl) l word hword H O U
  · exact guardlessLocalBoundW0 wlawW0 (fun _ => rfl) l word hword H O U

/-- **Row weighted local bound, `is0`-generic average (`umean`) form**: the rank-tape replacement of
    `OccDPBridge.guardless_local_umean` (`umean` unfolded). -/
theorem guardless_local_avg_W (is0 : Bool) (l : Fin 16) {R : Type*} [Fintype R] [Nonempty R]
    (word : R → ValidCW (if is0 then shape0 else shapeM)) (hword : ∀ a, mult word a = wlawW is0 a)
    (H O U : Type*) [Fintype H] [Fintype O] [Fintype U] :
    let sh := if is0 then shape0 else shapeM
    let hm : sh.m = 4 := by cases is0 <;> rfl
    (∑ p : R × (((H → R) × (O → {x : Fin 16 // x ≠ l} × R)) × (U → {x : Fin 16 // x ≠ l})),
      (if (∀ d : Fin 4,
          (∃ h : H, hitMeetsGL hm (word p.1) (word (p.2.1.1 h)) d) ∨
          (∃ o : O, otherMeetsGL hm l (word p.1) ((p.2.1.2 o).1, word (p.2.1.2 o).2) d) ∨
          crossCoversBlock l p.2.2 d)
        then (1 : ℚ) else 0)) /
      (Fintype.card (R × (((H → R) × (O → {x : Fin 16 // x ≠ l} × R)) ×
        (U → {x : Fin 16 // x ≠ l}))) : ℚ) ≤
      (locGL160 is0 (Fintype.card H) (Fintype.card O) (Fintype.card U) : ℚ) / (UNIT : ℚ) := by
  intro sh hm
  rw [guardless_local_avgR hm l word H O U]
  exact guardlessLocalBoundW is0 l word hword H O U

end BoolForms

end ShrincsGolfCandidate.M167_2832.OccLocalCert
