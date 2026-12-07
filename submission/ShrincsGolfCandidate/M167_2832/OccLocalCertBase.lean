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
set_option Elab.async false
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

private def sVo0_hornerMask (mask : Nat) : Bool :=
  decide ((enumCW0.map (fastTermGL4 7 9 10 10 12 mask)).sum =
    placeGL schedGL (fun c => sVoVal true mask c.1 c.2))
private theorem sVo0_horner_a : ([0, 1, 2, 3] : List Nat).all sVo0_hornerMask = true := by decide +kernel
private theorem sVo0_horner_b : ([4, 5, 6, 7] : List Nat).all sVo0_hornerMask = true := by decide +kernel
private theorem sVo0_horner_c : ([8, 9, 10, 11] : List Nat).all sVo0_hornerMask = true := by decide +kernel
private theorem sVo0_horner_d : ([12, 13, 14, 15] : List Nat).all sVo0_hornerMask = true := by decide +kernel
theorem sVo0_horner_ok :
    (List.range 16).all (fun mask =>
      decide ((enumCW0.map (fastTermGL4 7 9 10 10 12 mask)).sum =
        placeGL schedGL (fun c => sVoVal true mask c.1 c.2))) = true := by
  change (List.range 16).all sVo0_hornerMask = true
  have hcat : List.range 16 = [0, 1, 2, 3] ++ ([4, 5, 6, 7] ++ ([8, 9, 10, 11] ++ [12, 13, 14, 15])) := by decide
  rw [hcat, List.all_append, List.all_append, List.all_append, sVo0_horner_a, sVo0_horner_b, sVo0_horner_c, sVo0_horner_d]
  rfl

end ShrincsGolfCandidate.M167_2832.OccLocalCert
