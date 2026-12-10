import ShrincsGolfCandidate.M167_2832.OccLocal
import ShrincsGolfCandidate.M167_2832.OccLocalDataL

/-!
# `M167_2832` Local Coverage Certificate Base (`OccLocalCertBase.lean`)

Shared Horner packers, Kronecker prefix-sum helpers, and `shape0`/`shapeM`/`shapeL`
weighted miss-sum machinery used by `OccLocalCert0`, `OccLocalCertM`, `OccLocalCertL`,
and `OccLocalCert`.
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

theorem divDepth_before_gl : ∀ (l x : Fin 16) (d j : Fin 4),
    inSibBlock d l x → j.val < d.val → inSameSubtree j l x := by decide

theorem divDepth_after_gl : ∀ (l x : Fin 16) (d j : Fin 4),
    inSibBlock d l x → d.val < j.val → ¬ inSibBlock j l x ∧ ¬ inSameSubtree j l x := by decide

theorem divDepth_not_both_gl : ∀ (l x : Fin 16) (j : Fin 4),
    inSameSubtree j l x → ¬ inSibBlock j l x := by decide

theorem divDepth_refl_gl : ∀ (l : Fin 16) (j : Fin 4), inSameSubtree j l l := by decide

theorem fin4_ne_split : ∀ (l x : Fin 4), x ≠ l →
    (x.val / 2 = (l.val / 2) ^^^ 1 ∧ x.val ≠ l.val ^^^ 1 ∧ x.val / 2 ≠ l.val / 2) ∨
    (x.val = l.val ^^^ 1 ∧ x.val / 2 = l.val / 2 ∧ x.val / 2 ≠ (l.val / 2) ^^^ 1) := by decide

theorem fin4_oppHalf_card : ∀ l : Fin 4,
    (Finset.univ.filter fun x : {y : Fin 4 // y ≠ l} => x.val.val / 2 = (l.val / 2) ^^^ 1).card = 2 := by
  decide

theorem fin4_sibLeaf_card : ∀ l : Fin 4,
    (Finset.univ.filter fun x : {y : Fin 4 // y ≠ l} => x.val.val = l.val ^^^ 1).card = 1 := by
  decide

theorem fin4_self_checks : ∀ l : Fin 4,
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


/-! #### 1b. Round-11 LGT `2^80`-Radix Horner Packer (`shapeL`, weighted `WtL = 512`, 27 cells `1 ≤ m ≤ 6, 0 ≤ v ≤ m`) -/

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

/-- Direct Mode 3 `L = 2` guarded + `lgt` miss pair `(a, d)` for codeword `[d0, d1, d2]` and mask `0..7`. -/
def pairAD_LGT3 (mask : Nat) : List Nat → Nat × Nat
  | [d0, d1, d2] =>
    let s0 := (mask &&& 1) != 0
    let s1 := (mask &&& 2) != 0
    let s2 := (mask &&& 4) != 0
    let a := Coeff.coeff 20
      (Coeff.geom (if s0 then d0 else 10) *
       Coeff.geom (if s1 then d1 else 15) *
       Coeff.geom (if s2 then d2 else 20))
    let opp := if s0 then 0 else 2 * 143
    let sib := if s1 then 0 else
      Coeff.coeff 20
        (Coeff.geom (if s0 then d0 else 10) *
         Coeff.geom (if s2 && d2 == 0 then 14 else 15) *
         Coeff.geom 20)
    (a, opp + sib)
  | _ => (0, 0)

def fastTermLGT3 (e : List Nat) : Int :=
  (List.range 8).foldl (fun acc mask =>
    let ad := pairAD_LGT3 mask e
    let pop := (List.range 3).foldl (fun c i => c + ((mask >>> i) &&& 1)) 0
    let sg : Int := if pop % 2 = 1 then -1 else 1
    acc + sg * (lgtHornerAll ad.1 ad.2 : Int)) 0

theorem schedLGT_bounds :
    schedLGT.all (fun c => decide (1 ≤ c.1 + c.2 ∧ c.1 + c.2 ≤ 6)) = true := by decide

theorem mem_schedLGT_of {v o : Nat} (h1 : 1 ≤ v + o) (h6 : v + o ≤ 6) : (v, o) ∈ schedLGT := by
  have hv : v ≤ 6 := by omega
  have ho : o ≤ 6 := by omega
  interval_cases v <;> interval_cases o <;> first | omega | decide

theorem localFractionLGT_den_pos_range :
    (List.range 6).all (fun i =>
      (List.range (i + 2)).all fun v =>
        decide (0 < (OccLocalTablesL.localFractionLGT (i + 1) v).2)) = true := by
  decide

/-- The row radix bound (`2048` is the larger weight total). -/
theorem gl_bound_lt_placeBaseGL : 2048 ^ 7 * 15 ^ 6 < placeBaseGL := by decide
theorem lgt_bound_lt_placeBaseLGT : 512 ^ 7 * 3 ^ 6 < placeBaseLGT := by decide
theorem maskOfFinset_finsetOfMask_4_cert :
    ∀ m : Fin 16, maskOfFinset (finsetOfMask (n := 4) m.val) = m.val := by decide

theorem card_validCW_shape0 : Fintype.card (ValidCW shape0) = 311 := by
  have h := sum_validCW0_eq_enum (fun _ => (1 : Nat))
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at h
  exact h.trans (by decide +kernel)

theorem card_validCW_shapeM : Fintype.card (ValidCW shapeM) = 167 := by
  have h := sum_validCWM_eq_enum (fun _ => (1 : Nat))
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at h
  exact h.trans (by decide +kernel)

theorem card_validCW_shapeL : Fintype.card (ValidCW shapeL) = 143 := by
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

theorem mixed_step {R x y X Y : ℕ} (hx : x < R) (hy : y < R) (h : x + R * X = y + R * Y) :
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

theorem coord_iff {a w c : ℕ} {P : Prop} [Decidable P] (ha : a ≤ c) (hw : P → w ≠ 0) :
    a ≤ thrB P w c ↔ (P → a < w) := by
  unfold thrB
  by_cases hP : P
  · have := hw hP
    simp only [if_pos hP, forall_prop_of_true hP]; omega
  · simp [hP, ha]

theorem coord_le {w c : ℕ} {P : Prop} [Decidable P] (hw : w ≤ c) :
    thrB P w c ≤ c := by
  unfold thrB; split_ifs <;> omega

section CW2
variable {sh : BgsShape} (hm : sh.m = 4)

theorem forall_fin4 (P : Fin 4 → Prop) : (∀ i, P i) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 := by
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

/-! #### 1d. Row kernel checks (round 0 (6,8,9,9)/11, `Wt0 = 512`; middle (6,7,7,4)/9, `WtM = 2048`) -/

theorem hm0 : shape0.m = 4 := rfl
theorem hmM : shapeM.m = 4 := rfl



abbrev f30 : Fin 3 := ⟨0, by decide⟩
abbrev f31 : Fin 3 := ⟨1, by decide⟩
abbrev f32 : Fin 3 := ⟨2, by decide⟩

/-- Digit list of a 3-digit `shapeL` codeword (`enumCWL` list form). -/
def digOfL (w : ValidCW shapeL) : List ℕ :=
  [(w.val f30).val, (w.val f31).val, (w.val f32).val]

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

theorem wsumL_eq_zip (V : List ℕ) (hlen : enumCWL.length = V.length)
    (W : ValidCW shapeL → ℕ) (hW : ∀ w, W w = V.getD (enumCWL.idxOf (digOfL w)) 0)
    (F : List ℕ → ℕ) :
    ∑ w : ValidCW shapeL, W w * F (digOfL w) = ((enumCWL.zip V).map (fun p => p.2 * F p.1)).sum := by
  simp_rw [hW]
  have h1 : (∑ w : ValidCW shapeL, V.getD (enumCWL.idxOf (digOfL w)) 0 * F (digOfL w)) =
      (enumCWL.map (fun e => V.getD (enumCWL.idxOf e) 0 * F e)).sum :=
    sum_validCWL_eq_enum (fun e => V.getD (enumCWL.idxOf e) 0 * F e)
  exact h1.trans (sum_idxOf_eq_zip enumCWL_nodup V hlen F)

theorem wsumL_eq_zip_int (V : List ℕ) (hlen : enumCWL.length = V.length)
    (W : ValidCW shapeL → ℕ) (hW : ∀ w, W w = V.getD (enumCWL.idxOf (digOfL w)) 0)
    (F : List ℕ → ℤ) :
    ∑ w : ValidCW shapeL, (W w : ℤ) * F (digOfL w) =
      ((enumCWL.zip V).map (fun p => (p.2 : ℤ) * F p.1)).sum := by
  simp_rw [hW]
  have h1 : (∑ w : ValidCW shapeL, (V.getD (enumCWL.idxOf (digOfL w)) 0 : ℤ) * F (digOfL w)) =
      (enumCWL.map (fun e => (V.getD (enumCWL.idxOf e) 0 : ℤ) * F e)).sum :=
    sum_validCWL_eq_enum (fun e => (V.getD (enumCWL.idxOf e) 0 : ℤ) * F e)
  exact h1.trans (sum_idxOf_eq_zip_int enumCWL_nodup V hlen F)

theorem wsumL_total (V : List ℕ) (hlen : enumCWL.length = V.length)
    (W : ValidCW shapeL → ℕ) (hW : ∀ w, W w = V.getD (enumCWL.idxOf (digOfL w)) 0) :
    ∑ w : ValidCW shapeL, W w = V.sum := by
  have h := wsumL_eq_zip V hlen W hW (fun _ => 1)
  simp only [mul_one] at h
  rw [h]
  have : (enumCWL.zip V).map (fun p => p.2) = V := List.map_snd_zip (by omega)
  rw [this]

theorem pqL_eq (V : List ℕ) (hlen : enumCWL.length = V.length)
    (W : ValidCW shapeL → ℕ) (hW : ∀ w, W w = V.getD (enumCWL.idxOf (digOfL w)) 0)
    (hsmall : V.sum * ((9 + 1) * (14 + 1) * ((19 + 1) * (0 + 1))) < Coeff.base)
    (b0 b1 b2 : ℕ) (hb0 : b0 ≤ 9) (hb1 : b1 ≤ 14) (hb2 : b2 ≤ 19) :
    pq 9 14 19 (PGL 9 14 19 0 (enumCWL.zip V)) b0 b1 b2 0 =
      ∑ a : ValidCW shapeL,
        if (a.val f30).val ≤ b0 ∧ (a.val f31).val ≤ b1 ∧
           (a.val f32).val ≤ b2 then W a else 0 := by
  have hF : FL (2 * 9 + 1) (2 * 14 + 1) (2 * 19 + 1) (enumCWL.zip V) =
      ∑ a : ValidCW shapeL, W a * Coeff.base ^ key4 (2 * 9 + 1) (2 * 14 + 1) (2 * 19 + 1)
        (a.val f30).val (a.val f31).val (a.val f32).val 0 := by
    unfold FL
    rw [← wsumL_eq_zip V hlen W hW
      (fun e => Coeff.base ^ keyL (2 * 9 + 1) (2 * 14 + 1) (2 * 19 + 1) e)]
    rfl
  unfold pq PGL
  rw [hF, gSL_eq, gSL_eq, gSL_eq, gSL_eq]
  have hd : ∀ a : ValidCW shapeL,
      (a.val f30).val ≤ 9 ∧ (a.val f31).val ≤ 14 ∧
      (a.val f32).val ≤ 19 ∧ (0 : ℕ) ≤ 0 := fun a =>
    ⟨a.property.1 f30, a.property.1 f31, a.property.1 f32, le_rfl⟩
  have hs : (∑ a : ValidCW shapeL, W a) * ((9 + 1) * (14 + 1) * ((19 + 1) * (0 + 1))) < Coeff.base := by
    rw [wsumL_total V hlen W hW]; exact hsmall
  have hres := coeff_prefix4 W
    (fun a : ValidCW shapeL => (a.val f30).val)
    (fun a : ValidCW shapeL => (a.val f31).val)
    (fun a : ValidCW shapeL => (a.val f32).val)
    (fun _ : ValidCW shapeL => 0)
    9 14 19 0 (2 * 9 + 1) (2 * 14 + 1) (2 * 19 + 1)
    (by omega) (by omega) (by omega) hd hs b0 b1 b2 0 hb0 hb1 hb2 le_rfl
  simpa using hres

/-- Weighted Mode 3 `L = 2` guarded + `lgt` miss pair `(a, d)` read off the 3D Kronecker prefix table `PG`. -/
def pairAD_LGT3W (PG wtTot mask : Nat) (e : List Nat) : Nat × Nat :=
  let d0 := e.getD 0 0
  let d1 := e.getD 1 0
  let d2 := e.getD 2 0
  let a :=
    if (bitOn mask 0 ∧ d0 = 0) ∨ (bitOn mask 1 ∧ d1 = 0) ∨ (bitOn mask 2 ∧ d2 = 0) then 0
    else pq 9 14 19 PG (thrB (bitOn mask 0) d0 9) (thrB (bitOn mask 1) d1 14) (thrB (bitOn mask 2) d2 19) 0
  let opp := if bitOn mask 0 then 0 else 2 * wtTot
  let sib :=
    if bitOn mask 1 then 0
    else if bitOn mask 0 ∧ d0 = 0 then 0
    else pq 9 14 19 PG (thrB (bitOn mask 0) d0 9) (if bitOn mask 2 ∧ d2 = 0 then 13 else 14) 19 0
  (a, opp + sib)

def fastTermLGT3W (PG wtTot : Nat) (e : List Nat) : Int :=
  (List.range 8).foldl (fun acc mask =>
    let ad := pairAD_LGT3W PG wtTot mask e
    let pop := (List.range 3).foldl (fun c i => c + ((mask >>> i) &&& 1)) 0
    let sg : Int := if pop % 2 = 1 then -1 else 1
    acc + sg * (lgtHornerAll ad.1 ad.2 : Int)) 0

def lgtUnredNumW (c : Cell) : Nat :=
  let f := OccLocalTablesL.localFractionLGT (c.1 + c.2) c.1
  (512 ^ (c.1 + c.2 + 1) * 3 ^ c.2) * f.1 / f.2


end ShrincsGolfCandidate.M167_2832.OccLocalCert
