import ShrincsGolfCandidate.M167_2832.OccLocal
import ShrincsGolfCandidate.M167_2832.OccLocalDataL

/-!
# `M167_2832` Certified Local Coverage Bounds (`OccLocalCert.lean`)

Connects the exact inclusion-exclusion machinery in `OccLocal` and the kernel-checked `2^160`
tables in `OccLocalDataL` (`locGL160`, `tvL160`) to:
1. `guardlessLocalBound` (`shape0` for `r = 0`, `shapeM` for `r = 1..10`):
   3-population Model E coverage fraction `≤ locGL160 is0 v o u / 2^160`.
2. `lgtLocalEq` and `lgtLocalBound` (`shapeL` for `r = 11`, Mode 3 `L = 2` guarded + `lgt`):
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

/-! #### 1a. Guardless `2^96`-Radix Horner Packer for `sVoVal` (`shape0` & `shapeM`) -/

def placeBaseGL : Nat := 2 ^ 96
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

/-- Fast direct 4-digit guardless miss counter. -/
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

theorem sVo0_horner_ok :
    (List.range 16).all (fun mask =>
      decide ((enumCW0.map (fastTermGL4 7 9 10 10 12 mask)).sum =
        placeGL schedGL (fun c => sVoVal true mask c.1 c.2))) = true := by
  decide +kernel

theorem sVoM_horner_ok :
    (List.range 16).all (fun mask =>
      decide ((enumCWM.map (fastTermGL4 7 8 8 4 10 mask)).sum =
        placeGL schedGL (fun c => sVoVal false mask c.1 c.2))) = true := by
  decide +kernel

private theorem schedGL_bounds :
    schedGL.all (fun c => decide (c.1 + c.2 ≤ 6)) = true := by decide

private theorem svo_lt_base (is0 : Bool) :
    (List.range 16).all (fun m => schedGL.all (fun c => decide (sVoVal is0 m c.1 c.2 < placeBaseGL))) = true := by
  cases is0 <;> decide +kernel

private theorem mem_schedGL_of {v o : Nat} (hvo : v + o ≤ 6) : (v, o) ∈ schedGL := by
  have hv : v ≤ 6 := by omega
  have ho : o ≤ 6 := by omega
  interval_cases v <;> interval_cases o <;> first | omega | decide

/-! #### 1b. Round-11 LGT `2^64`-Radix Horner Packer (`shapeL`, 27 cells `1 ≤ m ≤ 6, 0 ≤ v ≤ m`) -/

def placeBaseLGT : Nat := 2 ^ 64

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
    let a := Coeff.coeff 21
      (Coeff.geom (if s0 then d0 else 11) *
       Coeff.geom (if s1 then d1 else 17) *
       Coeff.geom (if s2 then d2 else 21))
    let opp := if s0 then 0 else 2 * 171
    let sib := if s1 then 0 else
      Coeff.coeff 21
        (Coeff.geom (if s0 then d0 else 11) *
         Coeff.geom (if s2 && d2 == 0 then 16 else 17) *
         Coeff.geom 21)
    (a, opp + sib)
  | _ => (0, 0)

def fastTermLGT3 (e : List Nat) : Int :=
  (List.range 8).foldl (fun acc mask =>
    let ad := pairAD_LGT3 mask e
    let pop := (List.range 3).foldl (fun c i => c + ((mask >>> i) &&& 1)) 0
    let sg : Int := if pop % 2 = 1 then -1 else 1
    acc + sg * (lgtHornerAll ad.1 ad.2 : Int)) 0

def lgtUnredNum (c : Cell) : Nat :=
  let f := OccLocalTablesL.localFractionLGT (c.1 + c.2) c.1
  (171 ^ (c.1 + c.2 + 1) * 3 ^ c.2) * f.1 / f.2

theorem lgtUnredNum_ok :
    schedLGT.all (fun c =>
      let f := OccLocalTablesL.localFractionLGT (c.1 + c.2) c.1
      decide (0 < f.2 ∧
        lgtUnredNum c * f.2 = f.1 * (171 ^ (c.1 + c.2 + 1) * 3 ^ c.2) ∧
        lgtUnredNum c < placeBaseLGT)) = true := by
  decide +kernel

theorem lgt_horner_ok :
    (enumCWL.map fastTermLGT3).sum = placeLGT schedLGT (fun c => (lgtUnredNum c : Int)) := by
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

private theorem gl_bound_lt_placeBaseGL : 402 * (402 ^ 6 * 15 ^ 6) < placeBaseGL := by decide
private theorem lgt_bound_lt_placeBaseLGT : 171 ^ 7 * 3 ^ 6 < placeBaseLGT := by decide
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

theorem card_allMiss_otherMeetsGL {sh : BgsShape} (hm : sh.m = 4)
    (hsmall : (∏ i : Fin sh.m, (sh.caps i + 1)) < Coeff.base)
    (l : Fin 16) (w : ValidCW sh) (S : Finset (Fin 4)) :
    (allMiss (otherMeetsGL hm l w) S).card = (pairAD_GL hm w S).2 := by
  let divD (x : {y : Fin 16 // y ≠ l}) : Fin 4 :=
    Classical.choose (inSibBlock_exists_of_ne l x.val x.property)
  have hdivD (x : {y : Fin 16 // y ≠ l}) : inSibBlock (divD x) l x.val :=
    Classical.choose_spec (inSibBlock_exists_of_ne l x.val x.property)
  have hdivD_uniq (x : {y : Fin 16 // y ≠ l}) (d : Fin 4) (hd : inSibBlock d l x.val) : divD x = d :=
    inSibBlock_disjoint (divD x) d l x.val (hdivD x) hd
  have hpart : allMiss (otherMeetsGL hm l w) S =
      (Finset.univ : Finset (Fin 4)).biUnion fun d =>
        (Finset.univ.filter fun x : {y : Fin 16 // y ≠ l} => divD x = d) ×ˢ
        (Finset.univ.filter fun a : ValidCW sh =>
          (¬ ∃ j ∈ S, j.val = d.val) ∧
          ∀ i : Fin sh.m, (a.val i).val <
            (if (⟨i.val, by omega⟩ : Fin 4) ∈ S ∧ i.val < d.val then (w.val i).val else sh.caps i + 1)) := by
    ext ⟨x, a⟩
    simp only [allMiss, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_biUnion, Finset.mem_product]
    simp only [otherMeetsGL, priorMeetsGL]
    constructor
    · intro h
      refine ⟨divD x, rfl, ?_, ?_⟩
      · rintro ⟨j, hj, hjd⟩
        have hjeq : j = divD x := Fin.ext hjd
        exact h j hj (Or.inl (hjeq ▸ hdivD x))
      · intro i
        by_cases hi : (⟨i.val, by omega⟩ : Fin 4) ∈ S ∧ i.val < (divD x).val
        · rw [if_pos hi]
          have hsame : inSameSubtree ⟨i.val, by omega⟩ l x.val :=
            divDepth_before_gl l x.val (divD x) ⟨i.val, by omega⟩ (hdivD x) hi.2
          have hnot := h ⟨i.val, by omega⟩ hi.1
          have : ¬ ((w.val i).val ≤ (a.val i).val) := fun hle => hnot (Or.inr ⟨hsame, hle⟩)
          omega
        · rw [if_neg hi]; exact Nat.lt_succ_of_le (a.property.1 i)
    · rintro ⟨d, rfl, hno, hlt⟩ j hj hmeet
      rcases lt_trichotomy j.val (divD x).val with hlt_d | heq_d | hgt_d
      · rcases hmeet with hsib | ⟨_, hle⟩
        · exact absurd (hdivD_uniq x j hsib) (by intro h; rw [h] at hlt_d; omega)
        · have hi := hlt ⟨j.val, by omega⟩
          simp only [hj, hlt_d, and_self, ↓reduceIte] at hi
          omega
      · exact hno ⟨j, hj, heq_d⟩
      · have hafter := divDepth_after_gl l x.val (divD x) j (hdivD x) hgt_d
        rcases hmeet with hsib | ⟨hsame, _⟩
        · exact hafter.1 hsib
        · exact hafter.2 hsame
  rw [hpart, Finset.card_biUnion]
  · unfold pairAD_GL
    dsimp only
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.card_product]
    have hcardX : (Finset.univ.filter fun x : {y : Fin 16 // y ≠ l} => divD x = d).card = 2 ^ (3 - d.val) := by
      rw [← sibBlock_card l d]
      refine Finset.card_bij (fun x _ => x.val) ?_ ?_ ?_
      · intro x hx
        have hxd : divD x = d := (Finset.mem_filter.mp hx).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxd ▸ hdivD x⟩
      · intro x₁ _ x₂ _ h; exact Subtype.ext h
      · intro y hy
        have hsy : inSibBlock d l y := (Finset.mem_filter.mp hy).2
        refine ⟨⟨y, ne_of_inSibBlock d l y hsy⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
        exact hdivD_uniq _ d hsy
    rw [hcardX]; congr 1
    unfold shapeMissGL
    by_cases hno : ∃ j ∈ S, j.val = d.val
    · rw [dif_pos hno]; simp [hno]
    · rw [dif_neg hno]
      have hf : (Finset.univ.filter fun a : ValidCW sh =>
          (¬ ∃ j ∈ S, j.val = d.val) ∧
          ∀ i : Fin sh.m, (a.val i).val <
            (if (⟨i.val, by omega⟩ : Fin 4) ∈ S ∧ i.val < d.val then (w.val i).val else sh.caps i + 1)) =
        boundedCW sh (fun i =>
          if (⟨i.val, by omega⟩ : Fin 4) ∈ S ∧ i.val < d.val then (w.val i).val else sh.caps i + 1) := by
        ext a; simp [boundedCW, hno]
      rw [hf]
      refine card_boundedCW sh hsmall _ (fun i => ?_)
      split_ifs
      · exact Nat.le_succ_of_le (w.property.1 i)
      · exact le_rfl
  · intro d₁ _ d₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]; intro p hp1 hp2
    exact hne ((Finset.mem_filter.mp (Finset.mem_product.mp hp1).1).2.symm.trans
      (Finset.mem_filter.mp (Finset.mem_product.mp hp2).1).2)

private theorem shapeMissGL4_eq {sh : BgsShape} (hm : sh.m = 4)
    (c0 c1 c2 c3 : Nat) (h0 : sh.caps ⟨0, by omega⟩ = c0) (h1 : sh.caps ⟨1, by omega⟩ = c1)
    (h2 : sh.caps ⟨2, by omega⟩ = c2) (h3 : sh.caps ⟨3, by omega⟩ = c3)
    (w : ValidCW sh) (mask dCut : Nat) :
    shapeMissGL4 c0 c1 c2 c3 sh.E
      (w.val ⟨0, by omega⟩).val (w.val ⟨1, by omega⟩).val
      (w.val ⟨2, by omega⟩).val (w.val ⟨3, by omega⟩).val mask dCut =
    shapeMissGL hm w (finsetOfMask mask) dCut := by
  unfold shapeMissGL4 shapeMissGL
  have hcond : (dCut < 4 && ((mask &&& (1 <<< dCut)) != 0)) = true ↔
      ∃ j ∈ finsetOfMask (n := 4) mask, j.val = dCut := by
    rw [Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨hlt, hbit⟩; exact ⟨⟨dCut, hlt⟩, (mem_finsetOfMask mask _).mpr hbit, rfl⟩
    · rintro ⟨j, hj, rfl⟩; exact ⟨j.isLt, (mem_finsetOfMask mask j).mp hj⟩
  by_cases hc : ∃ j ∈ finsetOfMask (n := 4) mask, j.val = dCut
  · rw [if_pos (hcond.mpr hc), dif_pos hc]
  · rw [if_neg (mt hcond.mp hc), dif_neg hc]
    congr 1
    have hprod : (∏ i : Fin sh.m,
        Coeff.geom (if (⟨i.val, by omega⟩ : Fin 4) ∈ finsetOfMask mask ∧ i.val < dCut
                    then (w.val i).val else sh.caps i + 1)) =
      (∏ i : Fin 4,
        Coeff.geom (if i ∈ finsetOfMask mask ∧ i.val < dCut
                    then (w.val ⟨i.val, by omega⟩).val else sh.caps ⟨i.val, by omega⟩ + 1)) := by
      refine Fintype.prod_equiv (finCongr hm) _ _ fun i => ?_
      rfl
    rw [hprod, Fin.prod_univ_four]
    have hc0 : sh.caps ⟨(0 : Fin 4).val, by omega⟩ = c0 := h0
    have hc1 : sh.caps ⟨(1 : Fin 4).val, by omega⟩ = c1 := h1
    have hc2 : sh.caps ⟨(2 : Fin 4).val, by omega⟩ = c2 := h2
    have hc3 : sh.caps ⟨(3 : Fin 4).val, by omega⟩ = c3 := h3
    rw [hc0, hc1, hc2, hc3]
    have hb0 : (if ((mask &&& 1) != 0) && 0 < dCut then (w.val ⟨0, by omega⟩).val else c0 + 1) =
        (if (0 : Fin 4) ∈ finsetOfMask (n := 4) mask ∧ (0 : Fin 4).val < dCut then (w.val ⟨0, by omega⟩).val else c0 + 1) := by
      have hm0 : ((mask &&& 1) != 0) = true ↔ (0 : Fin 4) ∈ finsetOfMask (n := 4) mask := by
        simpa using (mem_finsetOfMask mask (0 : Fin 4)).symm
      by_cases b : (0 : Fin 4) ∈ finsetOfMask (n := 4) mask ∧ (0 : Fin 4).val < dCut
      · rw [if_pos (Bool.and_eq_true_iff.mpr ⟨hm0.mpr b.1, decide_eq_true (show 0 < dCut from b.2)⟩), if_pos b]
      · have hneg : ¬ (((mask &&& 1) != 0) && decide (0 < dCut)) = true := fun h =>
          b ⟨hm0.mp (Bool.and_eq_true_iff.mp h).1,
             show (0 : Fin 4).val < dCut from of_decide_eq_true (Bool.and_eq_true_iff.mp h).2⟩
        rw [if_neg hneg, if_neg b]
    have hb1 : (if ((mask &&& 2) != 0) && 1 < dCut then (w.val ⟨1, by omega⟩).val else c1 + 1) =
        (if (1 : Fin 4) ∈ finsetOfMask (n := 4) mask ∧ (1 : Fin 4).val < dCut then (w.val ⟨1, by omega⟩).val else c1 + 1) := by
      have hm1 : ((mask &&& 2) != 0) = true ↔ (1 : Fin 4) ∈ finsetOfMask (n := 4) mask := by
        simpa using (mem_finsetOfMask mask (1 : Fin 4)).symm
      by_cases b : (1 : Fin 4) ∈ finsetOfMask (n := 4) mask ∧ (1 : Fin 4).val < dCut
      · rw [if_pos (Bool.and_eq_true_iff.mpr ⟨hm1.mpr b.1, decide_eq_true (show 1 < dCut from b.2)⟩), if_pos b]
      · have hneg : ¬ (((mask &&& 2) != 0) && decide (1 < dCut)) = true := fun h =>
          b ⟨hm1.mp (Bool.and_eq_true_iff.mp h).1,
             show (1 : Fin 4).val < dCut from of_decide_eq_true (Bool.and_eq_true_iff.mp h).2⟩
        rw [if_neg hneg, if_neg b]
    have hb2 : (if ((mask &&& 4) != 0) && 2 < dCut then (w.val ⟨2, by omega⟩).val else c2 + 1) =
        (if (2 : Fin 4) ∈ finsetOfMask (n := 4) mask ∧ (2 : Fin 4).val < dCut then (w.val ⟨2, by omega⟩).val else c2 + 1) := by
      have hm2 : ((mask &&& 4) != 0) = true ↔ (2 : Fin 4) ∈ finsetOfMask (n := 4) mask := by
        simpa using (mem_finsetOfMask mask (2 : Fin 4)).symm
      by_cases b : (2 : Fin 4) ∈ finsetOfMask (n := 4) mask ∧ (2 : Fin 4).val < dCut
      · rw [if_pos (Bool.and_eq_true_iff.mpr ⟨hm2.mpr b.1, decide_eq_true (show 2 < dCut from b.2)⟩), if_pos b]
      · have hneg : ¬ (((mask &&& 4) != 0) && decide (2 < dCut)) = true := fun h =>
          b ⟨hm2.mp (Bool.and_eq_true_iff.mp h).1,
             show (2 : Fin 4).val < dCut from of_decide_eq_true (Bool.and_eq_true_iff.mp h).2⟩
        rw [if_neg hneg, if_neg b]
    have hb3 : (if ((mask &&& 8) != 0) && 3 < dCut then (w.val ⟨3, by omega⟩).val else c3 + 1) =
        (if (3 : Fin 4) ∈ finsetOfMask (n := 4) mask ∧ (3 : Fin 4).val < dCut then (w.val ⟨3, by omega⟩).val else c3 + 1) := by
      have hm3 : ((mask &&& 8) != 0) = true ↔ (3 : Fin 4) ∈ finsetOfMask (n := 4) mask := by
        simpa using (mem_finsetOfMask mask (3 : Fin 4)).symm
      by_cases b : (3 : Fin 4) ∈ finsetOfMask (n := 4) mask ∧ (3 : Fin 4).val < dCut
      · rw [if_pos (Bool.and_eq_true_iff.mpr ⟨hm3.mpr b.1, decide_eq_true (show 3 < dCut from b.2)⟩), if_pos b]
      · have hneg : ¬ (((mask &&& 8) != 0) && decide (3 < dCut)) = true := fun h =>
          b ⟨hm3.mp (Bool.and_eq_true_iff.mp h).1,
             show (3 : Fin 4).val < dCut from of_decide_eq_true (Bool.and_eq_true_iff.mp h).2⟩
        rw [if_neg hneg, if_neg b]
    dsimp only
    rw [hb0, hb1, hb2, hb3]
    rfl

private theorem pairAD_GL4_eq_0 (w : ValidCW shape0) (mask : Nat) :
    pairAD_GL4 7 9 10 10 12 mask
      [(w.val f40).val, (w.val f41).val, (w.val f42).val, (w.val f43).val] =
    pairAD_GL (show shape0.m = 4 from rfl) w (finsetOfMask mask) := by
  unfold pairAD_GL4 pairAD_GL
  have hm (dCut : Nat) :
      shapeMissGL4 7 9 10 10 12 (w.val f40).val (w.val f41).val (w.val f42).val (w.val f43).val mask dCut =
        shapeMissGL (show shape0.m = 4 from rfl) w (finsetOfMask mask) dCut :=
    shapeMissGL4_eq (sh := shape0) rfl 7 9 10 10 rfl rfl rfl rfl w mask dCut
  rw [Fin.sum_univ_four]
  simp only [Prod.mk.injEq]
  refine ⟨hm 4, ?_⟩
  rw [hm 0, hm 1, hm 2, hm 3]
  rfl

private theorem pairAD_GL4_eq_M (w : ValidCW shapeM) (mask : Nat) :
    pairAD_GL4 7 8 8 4 10 mask
      [(w.val f40).val, (w.val f41).val, (w.val f42).val, (w.val f43).val] =
    pairAD_GL (show shapeM.m = 4 from rfl) w (finsetOfMask mask) := by
  unfold pairAD_GL4 pairAD_GL
  have hm (dCut : Nat) :
      shapeMissGL4 7 8 8 4 10 (w.val f40).val (w.val f41).val (w.val f42).val (w.val f43).val mask dCut =
        shapeMissGL (show shapeM.m = 4 from rfl) w (finsetOfMask mask) dCut :=
    shapeMissGL4_eq (sh := shapeM) rfl 7 8 8 4 rfl rfl rfl rfl w mask dCut
  rw [Fin.sum_univ_four]
  simp only [Prod.mk.injEq]
  refine ⟨hm 4, ?_⟩
  rw [hm 0, hm 1, hm 2, hm 3]
  rfl

private theorem sVoVal_eq_sum (is0 : Bool) (mask : Nat) (hmask : mask < 16)
    {v o : Nat} (hvo : v + o ≤ 6) :
    let sh := if is0 then shape0 else shapeM
    let hm : sh.m = 4 := by cases is0 <;> rfl
    (∑ w : ValidCW sh,
      (pairAD_GL hm w (finsetOfMask mask)).1 ^ v * (pairAD_GL hm w (finsetOfMask mask)).2 ^ o) =
      sVoVal is0 mask v o := by
  intro sh hm
  have hmem : (v, o) ∈ schedGL := mem_schedGL_of hvo
  let f (c : Cell) : Nat :=
    ∑ w : ValidCW sh,
      (pairAD_GL hm w (finsetOfMask mask)).1 ^ c.1 * (pairAD_GL hm w (finsetOfMask mask)).2 ^ c.2
  have hplace : placeGL schedGL f = placeGL schedGL (fun c => sVoVal is0 mask c.1 c.2) := by
    cases is0
    · have hf_eq : ∀ c, f c = (enumCWM.map fun e =>
          glMonomial (pairAD_GL4 7 8 8 4 10 mask e).1 (pairAD_GL4 7 8 8 4 10 mask e).2 c).sum := by
        intro c
        rw [← sum_validCWM_eq_enum]
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [pairAD_GL4_eq_M]; rfl
      have hpl : placeGL schedGL f = (enumCWM.map (fastTermGL4 7 8 8 4 10 mask)).sum := by
        have h1 : placeGL schedGL f =
            placeGL schedGL (fun c => (enumCWM.map fun e =>
              glMonomial (pairAD_GL4 7 8 8 4 10 mask e).1 (pairAD_GL4 7 8 8 4 10 mask e).2 c).sum) :=
          congrArg (placeGL schedGL) (funext hf_eq)
        rw [h1, placeGL_list_sum]
        refine congrArg List.sum (List.map_congr_left fun e _ => ?_)
        unfold fastTermGL4 schedGL
        exact glBand_horner (pairAD_GL4 7 8 8 4 10 mask e).1 (pairAD_GL4 7 8 8 4 10 mask e).2 [0, 1, 2, 3, 4, 5, 6]
      rw [hpl]
      exact of_decide_eq_true (List.all_eq_true.mp sVoM_horner_ok mask (List.mem_range.mpr hmask))
    · have hf_eq : ∀ c, f c = (enumCW0.map fun e =>
          glMonomial (pairAD_GL4 7 9 10 10 12 mask e).1 (pairAD_GL4 7 9 10 10 12 mask e).2 c).sum := by
        intro c
        rw [← sum_validCW0_eq_enum]
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [pairAD_GL4_eq_0]; rfl
      have hpl : placeGL schedGL f = (enumCW0.map (fastTermGL4 7 9 10 10 12 mask)).sum := by
        have h1 : placeGL schedGL f =
            placeGL schedGL (fun c => (enumCW0.map fun e =>
              glMonomial (pairAD_GL4 7 9 10 10 12 mask e).1 (pairAD_GL4 7 9 10 10 12 mask e).2 c).sum) :=
          congrArg (placeGL schedGL) (funext hf_eq)
        rw [h1, placeGL_list_sum]
        refine congrArg List.sum (List.map_congr_left fun e _ => ?_)
        unfold fastTermGL4 schedGL
        exact glBand_horner (pairAD_GL4 7 9 10 10 12 mask e).1 (pairAD_GL4 7 9 10 10 12 mask e).2 [0, 1, 2, 3, 4, 5, 6]
      rw [hpl]
      exact of_decide_eq_true (List.all_eq_true.mp sVo0_horner_ok mask (List.mem_range.mpr hmask))
  have hcard_sh : Fintype.card (ValidCW sh) = if is0 then 402 else 212 := by
    cases is0
    · exact card_validCW_shapeM
    · exact card_validCW_shape0
  have hsmall_sh : (∏ i : Fin sh.m, (sh.caps i + 1)) < Coeff.base := by
    cases is0
    · exact shapeM_small
    · exact shape0_small
  have hf_lt : ∀ c ∈ schedGL, f c < placeBaseGL := by
    intro c hc
    have hcb : c.1 + c.2 ≤ 6 := of_decide_eq_true (List.all_eq_true.mp schedGL_bounds c hc)
    let l0 : Fin 16 := ⟨0, by omega⟩
    have hterm_le (w : ValidCW sh) :
        (pairAD_GL hm w (finsetOfMask mask)).1 ^ c.1 * (pairAD_GL hm w (finsetOfMask mask)).2 ^ c.2 ≤
          402 ^ (c.1 + c.2) * 15 ^ c.2 := by
      have ha : (pairAD_GL hm w (finsetOfMask mask)).1 ≤ 402 := by
        change shapeMissGL hm w (finsetOfMask mask) 4 ≤ 402
        rw [← card_allMiss_hitMeetsGL hm hsmall_sh w (finsetOfMask mask)]
        calc (allMiss (hitMeetsGL hm w) (finsetOfMask mask)).card
            ≤ Fintype.card (ValidCW sh) := Finset.card_le_univ _
          _ ≤ 402 := by rw [hcard_sh]; cases is0 <;> norm_num
      have hd : (pairAD_GL hm w (finsetOfMask mask)).2 ≤ 15 * 402 := by
        rw [← card_allMiss_otherMeetsGL hm hsmall_sh l0 w (finsetOfMask mask)]
        have hco : Fintype.card ({x : Fin 16 // x ≠ l0}) = 15 := by
          rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
        calc (allMiss (otherMeetsGL hm l0 w) (finsetOfMask mask)).card
            ≤ Fintype.card ({x : Fin 16 // x ≠ l0} × ValidCW sh) := Finset.card_le_univ _
          _ = 15 * Fintype.card (ValidCW sh) := by rw [Fintype.card_prod, hco]
          _ ≤ 15 * 402 := Nat.mul_le_mul_left 15 (by rw [hcard_sh]; cases is0 <;> norm_num)
      calc (pairAD_GL hm w (finsetOfMask mask)).1 ^ c.1 * (pairAD_GL hm w (finsetOfMask mask)).2 ^ c.2
          ≤ 402 ^ c.1 * (15 * 402) ^ c.2 :=
            Nat.mul_le_mul (Nat.pow_le_pow_left ha _) (Nat.pow_le_pow_left hd _)
        _ = 402 ^ (c.1 + c.2) * 15 ^ c.2 := by rw [mul_pow, pow_add]; ring
    calc f c ≤ ∑ _w : ValidCW sh, (402 ^ (c.1 + c.2) * 15 ^ c.2) :=
            Finset.sum_le_sum fun w _ => hterm_le w
      _ = Fintype.card (ValidCW sh) * (402 ^ (c.1 + c.2) * 15 ^ c.2) := by simp
      _ ≤ 402 * (402 ^ 6 * 15 ^ 6) := by
            refine Nat.mul_le_mul (by rw [hcard_sh]; cases is0 <;> norm_num) ?_
            exact Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) hcb)
              (Nat.pow_le_pow_right (by norm_num) (by omega))
      _ < placeBaseGL := gl_bound_lt_placeBaseGL
  have hg_lt : ∀ c ∈ schedGL, sVoVal is0 mask c.1 c.2 < placeBaseGL := by
    intro c hc
    have h1 := List.all_eq_true.mp (svo_lt_base is0) mask (List.mem_range.mpr hmask)
    exact of_decide_eq_true (List.all_eq_true.mp h1 c hc)
  exact placeGL_injective hf_lt hg_lt hplace (v, o) hmem

/-- Exact Model E guardless local coverage upper bound (`shape0` if `is0`, `shapeM` otherwise),
    valid for ALL `v = |H|`, `o = |O|`, `u = |U|`. -/
theorem guardlessLocalBound (is0 : Bool) (l : Fin 16)
    (H O U : Type*) [Fintype H] [Fintype O] [Fintype U] :
    let sh := if is0 then shape0 else shapeM
    let hm : sh.m = 4 := by cases is0 <;> rfl
    let N : Nat := if is0 then 402 else 212
    let v := Fintype.card H
    let o := Fintype.card O
    let u := Fintype.card U
    ((∑ w : ValidCW sh,
        (jointGames3 H O U (ValidCW sh) ({x : Fin 16 // x ≠ l} × ValidCW sh) {x : Fin 16 // x ≠ l}
          (hitMeetsGL hm w) (otherMeetsGL hm l w) (crossCoversBlock l)).card : ℚ) /
      ((N : ℚ) ^ (v + o + 1) * (15 : ℚ) ^ (o + u))) ≤
      (locGL160 is0 v o u : ℚ) / (UNIT : ℚ) := by
  intro sh hm N v o u
  have hcard_sh : Fintype.card (ValidCW sh) = N := by
    cases is0
    · exact card_validCW_shapeM
    · exact card_validCW_shape0
  have hcard_other : Fintype.card ({x : Fin 16 // x ≠ l}) = 15 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
  have hden_pos : (0 : ℚ) < (N : ℚ) ^ (v + o + 1) * (15 : ℚ) ^ (o + u) := by
    cases is0 <;> dsimp only [N] <;> positivity
  have hnat_bound : (∑ w : ValidCW sh,
      (jointGames3 H O U (ValidCW sh) ({x : Fin 16 // x ≠ l} × ValidCW sh) {x : Fin 16 // x ≠ l}
        (hitMeetsGL hm w) (otherMeetsGL hm l w) (crossCoversBlock l)).card) ≤
      N ^ (v + o + 1) * 15 ^ (o + u) := by
    calc (∑ w : ValidCW sh,
            (jointGames3 H O U (ValidCW sh) ({x : Fin 16 // x ≠ l} × ValidCW sh) {x : Fin 16 // x ≠ l}
              (hitMeetsGL hm w) (otherMeetsGL hm l w) (crossCoversBlock l)).card)
          ≤ ∑ _w : ValidCW sh,
              Fintype.card (((H → ValidCW sh) × (O → {x : Fin 16 // x ≠ l} × ValidCW sh)) ×
                (U → {x : Fin 16 // x ≠ l})) := by
          apply Finset.sum_le_sum; intro w _; exact (Finset.card_le_univ _).trans_eq Finset.card_univ
      _ = N ^ (v + o + 1) * 15 ^ (o + u) := by
          simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_prod,
            Fintype.card_fun, hcard_sh, hcard_other]
          rw [mul_pow]; ring
  by_cases hrange : v + o ≤ 6 ∧ u ≤ ZC
  · rcases hrange with ⟨hvo, hu⟩
    have hsmall_sh : (∏ i : Fin sh.m, (sh.caps i + 1)) < Coeff.base := by
      cases is0
      · exact shapeM_small
      · exact shape0_small
    have hsum_int : ((∑ w : ValidCW sh,
        (jointGames3 H O U (ValidCW sh) ({x : Fin 16 // x ≠ l} × ValidCW sh) {x : Fin 16 // x ≠ l}
          (hitMeetsGL hm w) (otherMeetsGL hm l w) (crossCoversBlock l)).card : Nat) : Int) =
        locGLNum is0 v o u := by
      rw [Nat.cast_sum]
      have hterm (w : ValidCW sh) :
          ((jointGames3 H O U (ValidCW sh) ({x : Fin 16 // x ≠ l} × ValidCW sh) {x : Fin 16 // x ≠ l}
            (hitMeetsGL hm w) (otherMeetsGL hm l w) (crossCoversBlock l)).card : Int) =
          ∑ mask ∈ Finset.range 16,
            (if ((List.range 4).foldl (fun c i => c + ((mask >>> i) &&& 1)) 0) % 2 = 1 then (-1 : Int) else 1) *
            ((pcL4Arr25.getD (mask * (ZC + 1) + u) 0 : Int) *
              (((pairAD_GL hm w (finsetOfMask mask)).1 ^ v *
                (pairAD_GL hm w (finsetOfMask mask)).2 ^ o : Nat) : Int)) := by
        rw [jointGames3_card, sum_powerset_eq_range_mask 4 (Or.inr rfl)]
        refine Finset.sum_congr rfl fun mask hmask => ?_
        have hmlt : mask < 16 := Finset.mem_range.mp hmask
        rw [finsetOfMask_card_eq_pop 4 (Or.inr rfl) mask hmlt, ← neg_one_pow_eq_if]
        rw [card_allMiss_hitMeetsGL hm hsmall_sh w (finsetOfMask mask),
            card_allMiss_otherMeetsGL hm hsmall_sh l w (finsetOfMask mask)]
        have hcard_dec : ∀ (d1 d2 : DecidablePred (fun f : U → {x : Fin 16 // x ≠ l} =>
            ∀ i ∈ finsetOfMask (n := 4) mask, ¬ crossCoversBlock l f i)),
            (@Finset.filter _ _ d1 Finset.univ).card = (@Finset.filter _ _ d2 Finset.univ).card := by
          intro d1 d2; congr 1; ext f; simp
        rw [hcard_dec _ _, card_nonSurj_L4 l (finsetOfMask mask) ZC hu]
        have hmf : maskOfFinset (finsetOfMask (n := 4) mask) = mask :=
          maskOfFinset_finsetOfMask_4_cert ⟨mask, hmlt⟩
        rw [hmf, pcL4Arr25_spec mask u hmlt hu]
        change _ = _ * (_ * (((shapeMissGL hm w (finsetOfMask mask) 4) ^ v *
          (pairAD_GL hm w (finsetOfMask mask)).2 ^ o : Nat) : Int))
        push_cast; ring
      simp_rw [hterm]
      rw [Finset.sum_comm]
      unfold locGLNum
      rw [foldl_add_range_int]
      refine Finset.sum_congr rfl fun mask hmask => ?_
      have hmlt : mask < 16 := Finset.mem_range.mp hmask
      rw [← Finset.mul_sum, ← Finset.mul_sum, ← Nat.cast_sum, sVoVal_eq_sum is0 mask hmlt hvo]
    have hcert : locGLNum is0 v o u * (UNIT : Int) ≤ (locGL160 is0 v o u : Int) * (locGLDen is0 v o u : Int) := by
      cases is0
      · have h1 := List.all_eq_true.mp locGL160_cert_M v (List.mem_range.mpr (by omega))
        have h2 := List.all_eq_true.mp h1 o (List.mem_range.mpr (by omega))
        exact of_decide_eq_true (List.all_eq_true.mp h2 u (List.mem_range.mpr (by omega)))
      · have h1 := List.all_eq_true.mp locGL160_cert_0 v (List.mem_range.mpr (by omega))
        have h2 := List.all_eq_true.mp h1 o (List.mem_range.mpr (by omega))
        exact of_decide_eq_true (List.all_eq_true.mp h2 u (List.mem_range.mpr (by omega)))
    have hnum_q : (∑ w : ValidCW sh,
        (jointGames3 H O U (ValidCW sh) ({x : Fin 16 // x ≠ l} × ValidCW sh) {x : Fin 16 // x ≠ l}
          (hitMeetsGL hm w) (otherMeetsGL hm l w) (crossCoversBlock l)).card : ℚ) =
        (locGLNum is0 v o u : ℚ) := by
      have : (((∑ w : ValidCW sh,
          (jointGames3 H O U (ValidCW sh) ({x : Fin 16 // x ≠ l} × ValidCW sh) {x : Fin 16 // x ≠ l}
            (hitMeetsGL hm w) (otherMeetsGL hm l w) (crossCoversBlock l)).card : Nat) : Int) : ℚ) =
          (locGLNum is0 v o u : ℚ) := by exact_mod_cast hsum_int
      simpa using this
    rw [hnum_q, div_le_div_iff₀ hden_pos unit_pos_q]
    have hden_eq : (locGLDen is0 v o u : ℚ) = (N : ℚ) ^ (v + o + 1) * (15 : ℚ) ^ (o + u) := by
      unfold locGLDen; cases is0 <;> push_cast <;> rfl
    rw [← hden_eq]
    exact_mod_cast hcert
  · have hunit : locGL160 is0 v o u = UNIT := by
      unfold locGL160; rw [if_neg hrange]
    rw [hunit, div_self unit_pos_q.ne', div_le_one hden_pos]
    exact_mod_cast hnat_bound

/-! #### 2b. Terminal Round-11 Mode 3 `L = 2` Guarded + `lgt` (`shapeL`) -/

def hitMeetsLGT (w a : ValidCW shapeL) (j : Fin 3) : Prop :=
  (w.val j).val ≤ (a.val j).val

def otherMeetsLGT (l : Fin 4) (w : ValidCW shapeL) (p : {x : Fin 4 // x ≠ l} × ValidCW shapeL) (j : Fin 3) : Prop :=
  priorMeetsLGT l (fun k => (w.val k).val) p.1.val (fun k => (p.2.val k).val) j

def pairAD_LGT (w : ValidCW shapeL) (S : Finset (Fin 3)) : Nat × Nat :=
  let a := Coeff.coeff 21 (∏ j : Fin 3, Coeff.geom (if j ∈ S then (w.val j).val else shapeL.caps j + 1))
  let opp := if f30 ∈ S then 0 else 2 * 171
  let sib := if f31 ∈ S then 0 else
    Coeff.coeff 21
      (Coeff.geom (if f30 ∈ S then (w.val f30).val else 11) *
       Coeff.geom (if f32 ∈ S ∧ (w.val f32).val = 0 then 16 else 17) *
       Coeff.geom 21)
  (a, opp + sib)

theorem card_allMiss_hitMeetsLGT (w : ValidCW shapeL) (S : Finset (Fin 3)) :
    (allMiss (hitMeetsLGT w) S).card = (pairAD_LGT w S).1 := by
  let bd : Fin 3 → Nat := fun j => if j ∈ S then (w.val j).val else shapeL.caps j + 1
  have hf : allMiss (hitMeetsLGT w) S = boundedCW shapeL bd := by
    ext a
    simp only [allMiss, boundedCW, Finset.mem_filter, Finset.mem_univ, true_and]
    simp only [hitMeetsLGT, bd]
    constructor
    · intro h j
      let j3 : Fin 3 := j
      change (a.val j3).val < (if j3 ∈ S then (w.val j3).val else shapeL.caps j3 + 1)
      by_cases hj : j3 ∈ S
      · rw [if_pos hj]; have := h j3 hj; omega
      · rw [if_neg hj]; exact Nat.lt_succ_of_le (a.property.1 j3)
    · intro h j hj
      have h' : (a.val j).val < (if j ∈ S then (w.val j).val else shapeL.caps j + 1) := h j
      rw [if_pos hj] at h'
      omega
  rw [hf]
  exact (card_boundedCW shapeL shapeL_small bd (fun j => by
    let j3 : Fin 3 := j
    change bd j3 ≤ shapeL.caps j3 + 1
    dsimp only [bd]
    by_cases hj : j3 ∈ S
    · rw [if_pos hj]; exact Nat.le_succ_of_le (w.property.1 j3)
    · rw [if_neg hj])).trans rfl

theorem card_allMiss_otherMeetsLGT (l : Fin 4) (w : ValidCW shapeL) (S : Finset (Fin 3)) :
    (allMiss (otherMeetsLGT l w) S).card = (pairAD_LGT w S).2 := by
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
        have h0 : f30 ∉ S := fun h0in => h f30 h0in (Or.inl hopp)
        rw [if_neg h0]; exact Finset.mem_univ _
      · rintro (⟨_, hmem⟩ | ⟨hbad, _⟩)
        · have h0 : f30 ∉ S := by
            by_contra h0in; rw [if_pos h0in] at hmem; exact Finset.notMem_empty _ hmem
          intro j hj
          fin_cases j
          · exact absurd hj h0
          · simp only [↓reduceIte]
            rintro (h1 | ⟨h2, _⟩)
            · exact hnsib h1
            · exact x.property (Fin.ext h2)
          · simp only [OfNat.ofNat_ne_zero, ↓reduceIte, OfNat.ofNat_ne_one]
            rintro (⟨h1, _⟩ | ⟨_, h2, _⟩)
            · exact x.property (Fin.ext h1)
            · exact hnsib h2
        · exact absurd hbad hnsib
    · constructor
      · intro h
        right; refine ⟨hsib, ?_⟩
        have h1 : f31 ∉ S := fun h1in => by
          have := h f31 h1in
          simp only [↓reduceIte] at this
          exact this (Or.inl hsib)
        rw [if_neg h1]
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => ?_⟩
        rcases j with ⟨jv, hjv⟩; change jv < 3 at hjv
        interval_cases jv
        · change (a.val f30).val < (if f30 ∈ S then (w.val f30).val else 11)
          by_cases h0 : f30 ∈ S
          · simp only [h0, ↓reduceIte]
            have := h f30 h0
            simp only [↓reduceIte] at this
            have : ¬ ((w.val f30).val ≤ (a.val f30).val) := fun hle => this (Or.inr ⟨hsame, hle⟩)
            omega
          · simp only [h0, ↓reduceIte]; exact Nat.lt_succ_of_le (a.property.1 f30)
        · change (a.val f31).val < (if f32 ∈ S ∧ (w.val f32).val = 0 then 16 else 17)
          by_cases h2 : f32 ∈ S ∧ (w.val f32).val = 0
          · rw [if_pos h2]
            have := h f32 h2.1
            simp only [OfNat.ofNat_ne_zero, ↓reduceIte, OfNat.ofNat_ne_one] at this
            have hne12 : (a.val f31).val ≠ 16 := fun heq => this (Or.inr ⟨h2.2, hsib, heq⟩)
            have hle12 : (a.val f31).val ≤ 16 := a.property.1 f31
            exact Nat.lt_of_le_of_ne hle12 hne12
          · rw [if_neg h2]; exact Nat.lt_succ_of_le (a.property.1 f31)
        · change (a.val f32).val < 21
          exact Nat.lt_succ_of_le (a.property.1 f32)
      · rintro (⟨hbad, _⟩ | ⟨_, hmem⟩)
        · exact absurd hbad hnopp
        · have h1 : f31 ∉ S := by
            by_contra h1in; rw [if_pos h1in] at hmem; exact Finset.notMem_empty _ hmem
          rw [if_neg h1] at hmem
          have hbd := (Finset.mem_filter.mp hmem).2
          intro j hj
          fin_cases j
          · simp only [↓reduceIte]
            have h0 : (a.val f30).val < (if f30 ∈ S then (w.val f30).val else 11) := hbd f30
            have hj0 : f30 ∈ S := hj
            rw [if_pos hj0] at h0
            rintro (hbad | ⟨_, hle⟩)
            · exact hnopp hbad
            · exact absurd hle (Nat.not_le.mpr h0)
          · exact absurd hj h1
          · simp only [OfNat.ofNat_ne_zero, ↓reduceIte, OfNat.ofNat_ne_one]
            rintro (⟨hbad, _⟩ | ⟨hw0, _, ha12⟩)
            · exact x.property (Fin.ext hbad)
            · have h2 : (a.val f31).val < (if f32 ∈ S ∧ (w.val f32).val = 0 then 16 else 17) := hbd f31
              have hj2 : f32 ∈ S := hj
              have hcond2 : f32 ∈ S ∧ (w.val f32).val = 0 := ⟨hj2, hw0⟩
              rw [if_pos hcond2] at h2
              have ha12' : (a.val f31).val = 16 := ha12
              exact absurd ha12' (Nat.ne_of_lt h2)
  have hdisj : Disjoint oppSet sibSet := by
    rw [Finset.disjoint_left]; intro ⟨x, a⟩ ho hs
    have h1 := (Finset.mem_filter.mp (Finset.mem_product.mp ho).1).2
    have h2 := (Finset.mem_filter.mp (Finset.mem_product.mp hs).1).2
    rcases fin4_ne_split l x.val x.property with ⟨_, hnsib, _⟩ | ⟨_, _, hnopp⟩
    · exact hnsib h2
    · exact hnopp h1
  rw [hpart, Finset.card_union_of_disjoint hdisj]
  unfold pairAD_LGT; dsimp only
  congr 1
  · simp only [oppSet, Finset.card_product, fin4_oppHalf_card l]
    by_cases h0 : f30 ∈ S
    · rw [if_pos h0, if_pos h0, Finset.card_empty, mul_zero]
    · rw [if_neg h0, if_neg h0, Finset.card_univ, card_validCW_shapeL]
  · simp only [sibSet, Finset.card_product, fin4_sibLeaf_card l, one_mul]
    by_cases h1 : f31 ∈ S
    · rw [if_pos h1, if_pos h1, Finset.card_empty]
    · rw [if_neg h1, if_neg h1]
      let bd : Fin 3 → Nat := fun j =>
        if j.val = 0 then (if f30 ∈ S then (w.val f30).val else 11)
        else if j.val = 1 then (if f32 ∈ S ∧ (w.val f32).val = 0 then 16 else 17)
        else 21
      change (boundedCW shapeL bd).card = _
      rw [card_boundedCW shapeL shapeL_small bd (fun j => by
        rcases j with ⟨jv, hjv⟩; change jv < 3 at hjv
        dsimp only [bd]
        interval_cases jv
        · change (if f30 ∈ S then (w.val f30).val else 11) ≤ 11
          by_cases h0 : f30 ∈ S
          · rw [if_pos h0]; exact Nat.le_succ_of_le (w.property.1 f30)
          · rw [if_neg h0]
        · change (if f32 ∈ S ∧ (w.val f32).val = 0 then 16 else 17) ≤ 17
          by_cases h2 : f32 ∈ S ∧ (w.val f32).val = 0
          · rw [if_pos h2]; norm_num
          · rw [if_neg h2]
        · change 21 ≤ 21; exact le_rfl)]
      congr 1; change (∏ i : Fin 3, Coeff.geom (bd i)) = _; rw [Fin.prod_univ_three]; rfl

private theorem pairAD_LGT3_eq (w : ValidCW shapeL) (mask : Nat) :
    pairAD_LGT3 mask [(w.val f30).val, (w.val f31).val, (w.val f32).val] =
      pairAD_LGT w (finsetOfMask mask) := by
  unfold pairAD_LGT3 pairAD_LGT
  have h0 : ((mask &&& 1) != 0) = true ↔ f30 ∈ finsetOfMask (n := 3) mask :=
    (mem_finsetOfMask mask f30).symm
  have h1 : ((mask &&& 2) != 0) = true ↔ f31 ∈ finsetOfMask (n := 3) mask :=
    (mem_finsetOfMask mask f31).symm
  have h2 : ((mask &&& 4) != 0) = true ↔ f32 ∈ finsetOfMask (n := 3) mask :=
    (mem_finsetOfMask mask f32).symm
  have hprod : (∏ j : Fin 3, Coeff.geom (if j ∈ finsetOfMask mask then (w.val j).val else shapeL.caps j + 1)) =
      Coeff.geom (if f30 ∈ finsetOfMask mask then (w.val f30).val else 11) *
      Coeff.geom (if f31 ∈ finsetOfMask mask then (w.val f31).val else 17) *
      Coeff.geom (if f32 ∈ finsetOfMask mask then (w.val f32).val else 21) := by
    rw [Fin.prod_univ_three]; rfl
  rw [hprod]
  dsimp only
  have e0 : (if ((mask &&& 1) != 0) = true then (w.val f30).val else 11) =
      (if f30 ∈ finsetOfMask (n := 3) mask then (w.val f30).val else 11) := by
    by_cases b : f30 ∈ finsetOfMask (n := 3) mask
    · rw [if_pos (h0.mpr b), if_pos b]
    · rw [if_neg (mt h0.mp b), if_neg b]
  have e1 : (if ((mask &&& 2) != 0) = true then (w.val f31).val else 17) =
      (if f31 ∈ finsetOfMask (n := 3) mask then (w.val f31).val else 17) := by
    by_cases b : f31 ∈ finsetOfMask (n := 3) mask
    · rw [if_pos (h1.mpr b), if_pos b]
    · rw [if_neg (mt h1.mp b), if_neg b]
  have e2 : (if ((mask &&& 4) != 0) = true then (w.val f32).val else 21) =
      (if f32 ∈ finsetOfMask (n := 3) mask then (w.val f32).val else 21) := by
    by_cases b : f32 ∈ finsetOfMask (n := 3) mask
    · rw [if_pos (h2.mpr b), if_pos b]
    · rw [if_neg (mt h2.mp b), if_neg b]
  have eopp : (if ((mask &&& 1) != 0) = true then 0 else 2 * 171) =
      (if f30 ∈ finsetOfMask (n := 3) mask then 0 else 2 * 171) := by
    by_cases b : f30 ∈ finsetOfMask (n := 3) mask
    · rw [if_pos (h0.mpr b), if_pos b]
    · rw [if_neg (mt h0.mp b), if_neg b]
  have e20 : (if (((mask &&& 4) != 0) && ((w.val f32).val == 0)) = true then 16 else 17) =
      (if f32 ∈ finsetOfMask (n := 3) mask ∧ (w.val f32).val = 0 then 16 else 17) := by
    by_cases b : f32 ∈ finsetOfMask (n := 3) mask ∧ (w.val f32).val = 0
    · rw [if_pos (by simp [h2.mpr b.1, b.2]), if_pos b]
    · rw [if_neg (by intro hc; simp only [Bool.and_eq_true, beq_iff_eq] at hc; exact b ⟨h2.mp hc.1, hc.2⟩), if_neg b]
  have esib : (if ((mask &&& 2) != 0) = true then 0 else
      Coeff.coeff 21 (Coeff.geom (if ((mask &&& 1) != 0) = true then (w.val f30).val else 11) *
        Coeff.geom (if (((mask &&& 4) != 0) && ((w.val f32).val == 0)) = true then 16 else 17) *
        Coeff.geom 21)) =
      (if f31 ∈ finsetOfMask (n := 3) mask then 0 else
      Coeff.coeff 21 (Coeff.geom (if f30 ∈ finsetOfMask (n := 3) mask then (w.val f30).val else 11) *
        Coeff.geom (if f32 ∈ finsetOfMask (n := 3) mask ∧ (w.val f32).val = 0 then 16 else 17) *
        Coeff.geom 21)) := by
    rw [e0, e20]
    by_cases b : f31 ∈ finsetOfMask (n := 3) mask
    · rw [if_pos (h1.mpr b), if_pos b]
    · rw [if_neg (mt h1.mp b), if_neg b]
  rw [esib, e0, e1, e2, eopp]

private def lgtSumInt (c : Cell) : Int :=
  ∑ w : ValidCW shapeL,
    ∑ mask ∈ Finset.range 8,
      (if ((List.range 3).foldl (fun acc i => acc + ((mask >>> i) &&& 1)) 0) % 2 = 1 then (-1 : Int) else 1) *
      lgtMonomial (pairAD_LGT w (finsetOfMask mask)).1 (pairAD_LGT w (finsetOfMask mask)).2 c

private theorem lgtSumInt_eq (l : Fin 4) {v' o' : Nat} (H' O' : Type*) [Fintype H'] [Fintype O']
    (hv' : Fintype.card H' = v') (ho' : Fintype.card O' = o') :
    ((∑ w : ValidCW shapeL,
        (jointGames H' O' (ValidCW shapeL) ({x : Fin 4 // x ≠ l} × ValidCW shapeL)
          (hitMeetsLGT w) (otherMeetsLGT l w)).card : Nat) : Int) = lgtSumInt (v', o') := by
  rw [Nat.cast_sum]
  unfold lgtSumInt
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [jointGames_card, sum_powerset_eq_range_mask 3 (Or.inl rfl)]
  refine Finset.sum_congr rfl fun mask hmask => ?_
  have hmlt : mask < 8 := Finset.mem_range.mp hmask
  rw [finsetOfMask_card_eq_pop 3 (Or.inl rfl) mask hmlt, ← neg_one_pow_eq_if,
    card_allMiss_hitMeetsLGT, card_allMiss_otherMeetsLGT, hv', ho']
  unfold lgtMonomial; push_cast; rfl

/-- Exact rational equality for Mode 3 `L = 2` guarded + `lgt` local coverage at fixed `(v, o)`
    with `1 ≤ v + o ≤ 6`. -/
theorem lgtLocalEq (l : Fin 4) (H O : Type*) [Fintype H] [Fintype O]
    (h1 : 1 ≤ Fintype.card H + Fintype.card O) (h6 : Fintype.card H + Fintype.card O ≤ 6) :
    let v := Fintype.card H
    let o := Fintype.card O
    ((∑ w : ValidCW shapeL,
        (jointGames H O (ValidCW shapeL) ({x : Fin 4 // x ≠ l} × ValidCW shapeL)
          (hitMeetsLGT w) (otherMeetsLGT l w)).card : ℚ) /
      ((BGS_NL : ℚ) ^ (v + o + 1) * (3 : ℚ) ^ o)) =
      ((OccLocalTablesL.localFractionLGT (v + o) v).1 : ℚ) /
      ((OccLocalTablesL.localFractionLGT (v + o) v).2 : ℚ) := by
  intro v o
  have hplace : placeLGT schedLGT lgtSumInt = placeLGT schedLGT (fun c => (lgtUnredNum c : Int)) := by
    rw [← lgt_horner_ok, ← sum_validCWL_eq_enum]
    unfold lgtSumInt
    rw [placeLGT_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [placeLGT_sum]
    unfold fastTermLGT3
    rw [foldl_add_range_int]
    refine Finset.sum_congr rfl fun mask _ => ?_
    rw [placeLGT_mul_const, pairAD_LGT3_eq, lgtSched_horner]
  have hf_bounds : ∀ c ∈ schedLGT, 0 ≤ lgtSumInt c ∧ lgtSumInt c < placeBaseLGT := by
    intro c hc
    have hcb := of_decide_eq_true (List.all_eq_true.mp schedLGT_bounds c hc)
    rw [← lgtSumInt_eq l (Fin c.1) (Fin c.2) (Fintype.card_fin _) (Fintype.card_fin _)]
    refine ⟨Nat.cast_nonneg _, ?_⟩
    have hco : Fintype.card ({x : Fin 4 // x ≠ l}) = 3 := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
    have hle : (∑ w : ValidCW shapeL,
        (jointGames (Fin c.1) (Fin c.2) (ValidCW shapeL) ({x : Fin 4 // x ≠ l} × ValidCW shapeL)
          (hitMeetsLGT w) (otherMeetsLGT l w)).card) ≤ 171 ^ (c.1 + c.2 + 1) * 3 ^ c.2 := by
      calc _ ≤ ∑ _w : ValidCW shapeL,
              Fintype.card ((Fin c.1 → ValidCW shapeL) × (Fin c.2 → {x : Fin 4 // x ≠ l} × ValidCW shapeL)) := by
            apply Finset.sum_le_sum; intro w _; exact (Finset.card_le_univ _).trans_eq Finset.card_univ
        _ = 171 ^ (c.1 + c.2 + 1) * 3 ^ c.2 := by
            simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_prod,
              Fintype.card_fun, Fintype.card_fin, card_validCW_shapeL, hco]
            rw [mul_pow]; ring
    have hlt : 171 ^ (c.1 + c.2 + 1) * 3 ^ c.2 < placeBaseLGT := by
      calc 171 ^ (c.1 + c.2 + 1) * 3 ^ c.2
          ≤ 171 ^ 7 * 3 ^ 6 := Nat.mul_le_mul
            (Nat.pow_le_pow_right (by norm_num) (by omega))
            (Nat.pow_le_pow_right (by norm_num) (by omega))
        _ < placeBaseLGT := lgt_bound_lt_placeBaseLGT
    exact_mod_cast Nat.lt_of_le_of_lt hle hlt
  have hg_bounds : ∀ c ∈ schedLGT, 0 ≤ (lgtUnredNum c : Int) ∧ (lgtUnredNum c : Int) < placeBaseLGT := by
    intro c hc
    have hok := of_decide_eq_true (List.all_eq_true.mp lgtUnredNum_ok c hc)
    exact ⟨Nat.cast_nonneg _, by exact_mod_cast hok.2.2⟩
  have hmem : (v, o) ∈ schedLGT := mem_schedLGT_of h1 h6
  have hfeq : lgtSumInt (v, o) = (lgtUnredNum (v, o) : Int) := placeLGT_injective hf_bounds hg_bounds hplace (v, o) hmem
  have hok := of_decide_eq_true (List.all_eq_true.mp lgtUnredNum_ok (v, o) hmem)
  have hnum_nat : (∑ w : ValidCW shapeL,
      (jointGames H O (ValidCW shapeL) ({x : Fin 4 // x ≠ l} × ValidCW shapeL)
        (hitMeetsLGT w) (otherMeetsLGT l w)).card) = lgtUnredNum (v, o) := by
    have h := (lgtSumInt_eq l H O rfl rfl).trans hfeq
    exact_mod_cast h
  rw [← Nat.cast_sum, hnum_nat]
  have hd1 : (0 : ℚ) < (BGS_NL : ℚ) ^ (v + o + 1) * (3 : ℚ) ^ o := by unfold BGS_NL; positivity
  have hd2 : (0 : ℚ) < ((OccLocalTablesL.localFractionLGT (v + o) v).2 : ℚ) := by
    exact_mod_cast hok.1
  rw [div_eq_div_iff hd1.ne' hd2.ne']
  change (lgtUnredNum (v, o) : ℚ) * ((OccLocalTablesL.localFractionLGT (v + o) v).2 : ℚ) =
    ((OccLocalTablesL.localFractionLGT (v + o) v).1 : ℚ) * ((171 : ℚ) ^ (v + o + 1) * (3 : ℚ) ^ o)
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

/-- Complete Mode 3 `L = 2` guarded + `lgt` terminal round-11 coverage upper bound,
    averaged uniformly over `w : ValidCW shapeL` and `p : I → Fin 4 × ValidCW shapeL`,
    for ALL `m = Fintype.card I`. -/
theorem lgtLocalBound (l : Fin 4) (I : Type*) [Fintype I] :
    ((∑ w : ValidCW shapeL,
        (Finset.univ.filter (fun p : I → Fin 4 × ValidCW shapeL =>
          ∀ j : Fin 3, ∃ i : I,
            priorMeetsLGT l (fun k => (w.val k).val) (p i).1 (fun k => ((p i).2.val k).val) j)).card : ℚ) /
      ((4 * BGS_NL : ℚ) ^ Fintype.card I * (BGS_NL : ℚ))) ≤
      (tvL160 (Fintype.card I) : ℚ) / (UNIT : ℚ) := by
  let m := Fintype.card I
  have hden_pos : (0 : ℚ) < (4 * BGS_NL : ℚ) ^ m * (BGS_NL : ℚ) := by unfold BGS_NL; positivity
  by_cases hm0 : m = 0
  · have hEmpty : IsEmpty I := Fintype.card_eq_zero_iff.mp hm0
    have hzero : ∀ w : ValidCW shapeL,
        (Finset.univ.filter (fun p : I → Fin 4 × ValidCW shapeL =>
          ∀ j : Fin 3, ∃ i : I,
            priorMeetsLGT l (fun k => (w.val k).val) (p i).1 (fun k => ((p i).2.val k).val) j)).card = 0 := by
      intro w; rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro p hp
      obtain ⟨i, _⟩ := (Finset.mem_filter.mp hp).2 f30
      exact hEmpty.elim i
    simp only [hzero, Finset.sum_const_zero, Nat.cast_zero, zero_div]
    exact div_nonneg (Nat.cast_nonneg _) unit_pos_q.le
  · by_cases hm6 : m ≤ 6
    · -- Partition `p : I → Fin 4 × ValidCW shapeL` by the hit set `S = {i : I | (p i).1 = l}`!
      let covSet (w : ValidCW shapeL) :=
        Finset.univ.filter (fun p : I → Fin 4 × ValidCW shapeL =>
          ∀ j : Fin 3, ∃ i : I,
            priorMeetsLGT l (fun k => (w.val k).val) (p i).1 (fun k => ((p i).2.val k).val) j)
      let hitOf (p : I → Fin 4 × ValidCW shapeL) : Finset I :=
        Finset.univ.filter fun i => (p i).1 = l
      have hfib_w (w : ValidCW shapeL) :
          (covSet w).card = ∑ S : Finset I,
            (jointGames {i : I // i ∈ S} {i : I // i ∉ S}
              (ValidCW shapeL) ({x : Fin 4 // x ≠ l} × ValidCW shapeL)
              (hitMeetsLGT w) (otherMeetsLGT l w)).card := by
        rw [Finset.card_eq_sum_card_fiberwise (f := hitOf) (t := Finset.univ)
          (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _))]
        refine Finset.sum_congr rfl fun S _ => ?_
        let toPair (p : I → Fin 4 × ValidCW shapeL) (hp : hitOf p = S) :
            ({i : I // i ∈ S} → ValidCW shapeL) × ({i : I // i ∉ S} → {x : Fin 4 // x ≠ l} × ValidCW shapeL) :=
          (fun i => (p i.val).2,
           fun i => (⟨(p i.val).1, fun heq => by
              have hmem : i.val ∈ hitOf p := Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩
              rw [hp] at hmem
              exact i.property hmem⟩,
                     (p i.val).2))
        let ofPair (q : ({i : I // i ∈ S} → ValidCW shapeL) ×
            ({i : I // i ∉ S} → {x : Fin 4 // x ≠ l} × ValidCW shapeL)) : I → Fin 4 × ValidCW shapeL :=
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
      have hsum_split : (∑ w : ValidCW shapeL, (covSet w).card : ℚ) / ((4 * BGS_NL : ℚ) ^ m * (BGS_NL : ℚ)) =
          ∑ v ∈ Finset.range (m + 1),
            ((m.choose v * 3 ^ (m - v) * (OccLocalTablesL.localFractionLGT m v).1 : Nat) : ℚ) /
            ((4 ^ m * (OccLocalTablesL.localFractionLGT m v).2 : Nat) : ℚ) := by
        simp_rw [hfib_w]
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
              ((∑ w : ValidCW shapeL,
                (jointGames {i : I // i ∈ S} {i : I // i ∉ S}
                  (ValidCW shapeL) ({x : Fin 4 // x ≠ l} × ValidCW shapeL)
                  (hitMeetsLGT w) (otherMeetsLGT l w)).card : ℚ) / ((4 * BGS_NL : ℚ) ^ m * (BGS_NL : ℚ))) =
              ((3 ^ (m - v) * (OccLocalTablesL.localFractionLGT m v).1 : Nat) : ℚ) /
              ((4 ^ m * (OccLocalTablesL.localFractionLGT m v).2 : Nat) : ℚ) := by
            intro S hS
            have hSc : S.card = v := (Finset.mem_powersetCard.mp hS).2
            have hcH : Fintype.card {i : I // i ∈ S} = v := by rw [Fintype.card_coe, hSc]
            have hcO : Fintype.card {i : I // i ∉ S} = m - v := by
              rw [Fintype.card_subtype_compl, Fintype.card_coe, hSc]
            have hHO : Fintype.card {i : I // i ∈ S} + Fintype.card {i : I // i ∉ S} = m := by
              rw [hcH, hcO]; omega
            have hloc := lgtLocalEq l {i : I // i ∈ S} {i : I // i ∉ S}
              (by rw [hHO]; omega) (by rw [hHO]; exact hm6)
            dsimp only at hloc
            rw [hHO, hcH, hcO] at hloc
            have hnum_eq : (∑ w : ValidCW shapeL,
                (jointGames {i : I // i ∈ S} {i : I // i ∉ S}
                  (ValidCW shapeL) ({x : Fin 4 // x ≠ l} × ValidCW shapeL)
                  (hitMeetsLGT w) (otherMeetsLGT l w)).card : ℚ) =
                ((OccLocalTablesL.localFractionLGT m v).1 : ℚ) /
                ((OccLocalTablesL.localFractionLGT m v).2 : ℚ) *
                ((BGS_NL : ℚ) ^ (m + 1) * (3 : ℚ) ^ (m - v)) := by
              have hdp : ((BGS_NL : ℚ) ^ (m + 1) * (3 : ℚ) ^ (m - v)) ≠ 0 := by
                unfold BGS_NL; positivity
              exact (div_eq_iff hdp).mp hloc
            rw [hnum_eq]
            have h4m : ((4 * BGS_NL : ℚ) ^ m * (BGS_NL : ℚ)) = (4 : ℚ) ^ m * (BGS_NL : ℚ) ^ (m + 1) := by
              rw [mul_pow, pow_succ]; ring
            rw [h4m]
            have hbpos : (BGS_NL : ℚ) ^ (m + 1) ≠ 0 := by unfold BGS_NL; positivity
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
      change (∑ w : ValidCW shapeL, (covSet w).card : ℚ) / _ ≤ _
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
    · -- `m ≥ 7`: `tvL160 m = UNIT`, trivial `≤ 1`.
      have htv : tvL160 m = UNIT := by unfold tvL160; rw [if_neg (by omega)]
      rw [htv, div_self unit_pos_q.ne', div_le_one hden_pos]
      have hle : (∑ w : ValidCW shapeL,
          (Finset.univ.filter (fun p : I → Fin 4 × ValidCW shapeL =>
            ∀ j : Fin 3, ∃ i : I,
              priorMeetsLGT l (fun k => (w.val k).val) (p i).1 (fun k => ((p i).2.val k).val) j)).card) ≤
          (4 * BGS_NL) ^ m * BGS_NL := by
        calc _ ≤ ∑ _w : ValidCW shapeL, Fintype.card (I → Fin 4 × ValidCW shapeL) := by
              apply Finset.sum_le_sum; intro w _; exact (Finset.card_le_univ _).trans_eq Finset.card_univ
          _ = (4 * BGS_NL) ^ m * BGS_NL := by
              simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_fun,
                Fintype.card_prod, Fintype.card_fin, card_validCW_shapeL, BGS_NL]
              ring
      exact_mod_cast hle

end ClassicalCert

end ShrincsGolfCandidate.M167_2832.OccLocalCert
