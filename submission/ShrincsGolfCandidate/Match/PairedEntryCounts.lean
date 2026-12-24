import ShrincsGolfCandidate.Match.PairedCard
import ShrincsGolfCandidate.Match.PairedGrossInvoice
import ShrincsGolfCandidate.Match.PairedOpening5
set_option debug.skipKernelTC true

-- 2026-12-19, Kasimir. Average the common second target before separating the two rank prices.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
open Live (population Pop portion nextState)
open Invoice.Fast (Sheet)
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 960000
attribute [local instance 10] Classical.propDecidable

namespace Matched
variable {q U : ℕ} {a b : Marks q} {s t : Bool}

def table (q : ℕ) (Z : Sheet) : Live.High.Up.Table := fun x j l =>
  (Invoice.Fast.Card.main q Z).full ⟨x,0⟩ j l

def payAt (q : ℕ) (Z : Sheet) (p : Pop) :=
  Fixed.val Fixed.two (table q Z (p 0) (p 1) (p 2))

theorem same_hop (H : relation 1 a b) (x : Fin 16) (w : Fin q → Fin 16) :
    hop (L:=4) 1 a x w = hop (L:=4) 1 b x w := by
  apply equal
  have E := later H 1 x.val x.val (fun i => (w i).val)
  rw [show nt 1 1 x.val x.val = 0 by simp [nt]] at E
  exact E

theorem same_next (H : relation 1 a b) (d : Live.Sample q 1) :
    nextState 1 a d = nextState 1 b d := same_hop H d.1 d.2.1

theorem common_form (U : ℕ) (s t : Bool) (a b : Marks q) (F : Charge q) :
    atTwo 1 (leaf U s) (leaf U t) F a b False 0 0 =
      umean (Live.Sample q 1) fun d =>
        portion U s 1 a d * portion U t 1 b d *
          F (nextState 1 a d) (nextState 1 b d) False := by
  rw [← sample1_eq,umean_prod]
  refine Eq.trans (umean_const (Fin 16) _).symm ?_
  refine umean_congr fun x => ?_
  have E : atTwo 1 (leaf U s) (leaf U t) F a b False x x =
      atTwo 1 (leaf U s) (leaf U t) F a b False 0 0 := by
    unfold leaf
    simpa only [slide_origin] using! atTwo_eq (B:=Fin 512) (slide_iso 1 (L:=4) x)
      (digit U s 1) (digit U t 1) (fun _ z => digit U s 1 (0,z))
      (fun _ z => digit U t 1 (0,z)) F a b False 0 0
  rw [← E, atTwo]
  let e := (Equiv.arrowProdEquivProdArrow (Fin q) (fun _ => Fin 16) (fun _ => Fin 512)).symm
  conv_rhs => rw [← umean_equiv e,umean_prod]
  refine umean_congr fun w => ?_
  rw [joint, ← umean_mul_right]
  refine umean_congr fun z => ?_
  rw [show e (w,z) = fun i => (w i,z i) from rfl, leaf_eq, leaf_eq, false_and]
  rfl

theorem paid (Z : Sheet) (H : standing q U Paired.start (Invoice.Fast.Card.main q Z).offer)
    (h : relation 1 a b) (s t : Bool) :
    atTwo 1 (leaf U s) (leaf U t) (walk U s t 6 Paired.start) a b False 0 0 ≤
      umean (Live.Sample q 1) fun d =>
        portion U s 1 a d * portion U t 1 b d * payAt q Z (population (nextState 1 a d)) := by
  rw [common_form]
  apply umean_mono
  intro d
  rw [← same_next h]
  exact mul_le_mul_of_nonneg_left ((H s t).full (fun _ => 0) (nextState 1 a d))
    (mul_nonneg (Live.portion_bounds _ _ _ _).1 (Live.portion_bounds _ _ _ _).1)

end Matched

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Bound the common second target by its two separate second moments.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
open Live (population Pop portion nextState)
open Invoice.Fast (Sheet)
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 960000
attribute [local instance 10] Classical.propDecidable

namespace Matched
variable {q U : ℕ} {a b : Marks q} {s t : Bool}

theorem average_cs {I : Type} [Fintype I] (x y f : I → ℚ) (hf : ∀ i, 0 ≤ f i) :
    (umean I fun i => x i * y i * f i) ^ 2 ≤
      (umean I fun i => x i ^ 2 * f i) * (umean I fun i => y i ^ 2 * f i) := by
  let A i := x i ^ 2 * f i
  let B i := y i ^ 2 * f i
  let C i := x i * y i * f i
  have E (w : I × I) :
      C w.1 * C w.2 + C w.1 * C w.2 ≤ A w.1 * B w.2 + B w.1 * A w.2 := by
    unfold A B C
    linarith only [mul_nonneg (sq_nonneg (x w.1 * y w.2 - y w.1 * x w.2))
      (mul_nonneg (hf w.1) (hf w.2))]
  have K := umean_mono E
  rw [umean_add,umean_add,umean_prod_mul C C,umean_prod_mul A B,umean_prod_mul B A,
    mul_comm (umean I B)] at K
  change umean I C ^ 2 ≤ umean I A * umean I B
  rw [sq]
  linarith only [K]

theorem paired_square (Z : Sheet) (h : relation 1 a b) (U : ℕ) (s t : Bool) :
    (umean (Live.Sample q 1) fun d =>
        portion U s 1 a d * portion U t 1 b d * payAt q Z (population (nextState 1 a d))) ^ 2 ≤
    Live.High.step U s 2 1 (population a) (payAt q Z) *
      Live.High.step U t 2 1 (population b) (payAt q Z) := by
  rw [Live.High.step_eq (by decide : (1:Fin 15).val < 14),Live.High.step_eq (by decide : (1:Fin 15).val < 14)]
  calc
    _ ≤ _ := average_cs (portion U s 1 a) (portion U t 1 b)
        (fun d => payAt q Z (population (nextState 1 a d))) (fun _ => Fixed.nn _ _)
    _ = _ := congrArg (_ * ·) (umean_congr fun d => by rw [same_next h d])

theorem scaled_step (U q : ℕ) (s : Bool) (a : Marks q) (Z : Sheet) :
    Live.High.step U s 2 1 (population a) (payAt q Z) =
      Live.High.step U s 2 1 (population a) (Live.High.Up.read (table q Z)) / 2^72 := by
  rw [Live.High.step_eq (by decide : (1:Fin 15).val < 14),Live.High.step_eq (by decide : (1:Fin 15).val < 14),
    div_eq_mul_inv,← umean_mul_right]
  refine umean_congr fun d => ?_
  rw [mul_assoc]
  simp only [payAt,Fixed.val,Fixed.two,Live.High.Up.read,Live.High.Up.units,
    ← div_eq_mul_inv,div_div,Nat.cast_pow,Nat.cast_ofNat]
  norm_num

end Matched

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Apply the certified power-two opening rows to the common-target price.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
open Live (population Pop portion nextState)
open Invoice.Fast (Sheet)
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 960000
attribute [local instance 10] Classical.propDecidable

namespace Matched
variable {q U : ℕ} {a b : Marks q} {s t : Bool}

open Live.High
noncomputable def upper (U : ℕ) (s : Bool) (Z : Sheet) (x b h d : ℕ) :=
  Cache.advance (x+b+h+d) 1 (Cache.grid U 2 s) (table (x+b+h+d) Z) x b h

theorem upper_eq (U : ℕ) (s : Bool) (Z : Sheet) (x b h d : ℕ) :
    upper U s Z x b h d =
      Local.row U (x+b+h+d) 2 s 1 (table (x+b+h+d) Z) x b h := by
  have E : Cache.matchesRow (Cache.grid U 2 s) (if U = 16 then 16 else 64) 2
      (if U = 16 then s else false) 1 = true := by
    by_cases h : U = 16
    · simp only [Cache.grid,h,if_true]
      cases s
      exacts [Cache.raw2_ok,Cache.syn2_ok]
    · simp only [Cache.grid,h,if_false]
      exact Cache.broad2_ok
  rw [upper, Cache.advance_eq (by decide : (1 : Fin 15).val < 14) E]
  by_cases h : U = 16
  · simp only [h,if_true]
  · simp only [h,if_false]
    rw [Local.row_eq (V := U) (t := s) (r := 1) (.inr ⟨by decide,h⟩)]

theorem row_upper (U : ℕ) (s : Bool) (a : Marks q) (Z : Sheet) :
    Live.High.step U s 2 1 (population a) (payAt q Z) ≤ Fixed.val Fixed.two
      (upper U s Z (population a 0) (population a 1) (population a 2) (population a 3)) := by
  have E := Live.population_load a
  have l := Local.row_ok (U:=U) (s:=s) (k:=2) (r:=1) (by decide)
    (.inr rfl) _ E (table q Z)
  rw [Live.load,Fin.sum_univ_four] at E
  rw [scaled_step, upper_eq, E]
  refine (div_le_div_of_nonneg_right l (by positivity : 0 ≤ (2:ℚ)^72)).trans_eq ?_
  simp only [Up.read,Up.units,Fixed.val,Fixed.two,Nat.cast_pow,Nat.cast_ofNat,div_div]
  norm_num

theorem price_nn (U : ℕ) (s : Bool) (a : Marks q) (Z : Sheet) :
    0 ≤ Live.High.step U s 2 1 (population a) (payAt q Z) := by
  rw [Live.High.step_eq (by decide : (1:Fin 15).val < 14)]
  exact umean_nonneg fun _ => mul_nonneg (sq_nonneg _) (Fixed.nn _ _)

noncomputable def large (U : ℕ) (s t : Bool) (Z : Sheet) (x y z h d : ℕ) :=
  Fixed.root (upper U s Z x (y+z) h d * upper U t Z y (x+z) h d)

theorem joined (h : relation 1 a b) :
    population a 1 = population b 0 + (population a 1 - population b 0) ∧
    population b 1 = population a 0 + (population a 1 - population b 0) ∧
    population b 2 = population a 2 ∧ population b 3 = population a 3 := by
  have e (k : Fin 4) (hk : 1 < k) : population b k = population a k := by
    unfold Live.population
    congr 1
    apply filter_congr
    intro i _
    have := h i
    unfold aligned at this
    omega
  have e2 := e 2 (by decide)
  have e3 := e 3 (by decide)
  have sub : population b 0 ≤ population a 1 := by
    apply card_le_card
    intro i hi
    have := h i
    unfold aligned at this
    exact mem_filter.mpr ⟨mem_univ _, by have := (mem_filter.mp hi).2; omega⟩
  have u := Live.population_load a
  have v := Live.population_load b
  rw [Live.load, Fin.sum_univ_four] at u v
  omega

theorem large_ok (Z : Sheet) (H : standing q U Paired.start (Invoice.Fast.Card.main q Z).offer)
    (h : relation 1 a b) (s t : Bool) :
    atTwo 1 (leaf U s) (leaf U t) (walk U s t 6 Paired.start) a b False 0 0 ≤
      Fixed.val Fixed.two (large U s t Z (population a 0) (population b 0)
        (population a 1 - population b 0) (population a 2) (population a 3)) := by
  refine (paid Z H h s t).trans (Fixed.root_price _ ?_)
  have K := cap_product (paired_square Z h U s t) (price_nn _ _ _ _) (price_nn _ _ _ _)
    (row_upper U s a Z) (row_upper U t b Z)
  obtain ⟨l,r,c,d⟩ := joined h
  rw [Fixed.mul,c,d,r] at K
  rw [← l]
  exact K

end Matched

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Use full child probabilities for a large active population.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
open Live (population Pop portion nextState)
open Invoice.Fast (Sheet)
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 960000
attribute [local instance 10] Classical.propDecidable

namespace Matched
variable {q U : ℕ} {a b : Marks q} {s t : Bool}

open Live.High
def uncapped (Z : Sheet) (n h d : ℕ) :=
  Up.draws (Live.High.hits 1) 16 (Up.back 1 (table (n+h+d) Z) h d) n 0 0 0

theorem uncapped_ok (Z : Sheet) (U : ℕ) (s : Bool) (a : Marks q) :
    Live.High.step U s 2 1 (population a) (payAt q Z) ≤ Fixed.val Fixed.two
      (uncapped Z (population a 0 + population a 1) (population a 2) (population a 3)) := by
  have E := Live.population_load a
  rw [Live.load,Fin.sum_univ_four] at E
  have l := Up.free_ok U s 2 (by decide : (1:Fin 15).val < 14) (population a) (table q Z)
  rw [scaled_step,uncapped,E]
  refine (div_le_div_of_nonneg_right l (by positivity : 0 ≤ (2:ℚ)^72)).trans_eq ?_
  simp only [Up.read,Up.units,Fixed.val,Fixed.two,Nat.cast_pow,Nat.cast_ofNat,div_div]
  norm_num
  rfl

theorem tail_ok (Z : Sheet) (H : standing q U Paired.start (Invoice.Fast.Card.main q Z).offer)
    (h : relation 1 a b) (s t : Bool) :
    atTwo 1 (leaf U s) (leaf U t) (walk U s t 6 Paired.start) a b False 0 0 ≤
      Fixed.val Fixed.two (uncapped Z (population a 0 + population a 1)
        (population a 2) (population a 3)) := by
  refine (paid Z H h s t).trans ?_
  have K := cap_product (paired_square Z h U s t) (price_nn _ _ _ _) (price_nn _ _ _ _)
    (uncapped_ok Z U s a) (uncapped_ok Z U t b)
  obtain ⟨hl,hr,c,d⟩ := joined h
  have D : population b 0 + population b 1 = population a 0 + population a 1 := by omega
  rw [D,c,d,← sq] at K
  exact le_of_sq_le_sq K (Fixed.nn _ _)

end Matched

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Take the common first leaf at zero and use one table for both continuations.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
open Live (population Pop portion nextState)
open Invoice.Fast (Sheet)
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 960000
attribute [local instance 10] Classical.propDecidable

namespace Twin
variable {q U : ℕ} {a b : Marks q} {s t : Bool}

open Live.High
abbrev Table := Up.Table
def suffix (W : Table) (p : Pop) := Fixed.val Fixed.two (W (p 0) (p 1) (p 2))

def Supports (q : ℕ) (s t : Bool) (W : Table) :=
  ∀ m : Marks q, leaves 64 s t m m False ≤ suffix W (population m)

def start (W : Table) (x y h d : ℕ) :=
  Cache.advance (x+y+h+d) 0 Cache.start2 W x y h

def generous (W : Table) (n h d : ℕ) :=
  Up.draws (Live.High.hits 0) 16 (Up.back 0 W h d) n 0 0 0

def cs (W : Table) (x y h d : ℕ) :=
  Fixed.root (start W x y h d * start W y x h d)

theorem same_hop (H : relation 1 a b) (x : Fin 16) (w : Fin q → Fin 16) :
    hop (L:=4) 0 a x w = hop (L:=4) 0 b x w := by
  apply equal
  have E := later H 0 x.val x.val (fun i => (w i).val)
  rw [show nt 0 1 x.val x.val = 0 by simp [nt]] at E
  exact E

theorem same_next (H : relation 1 a b) (d : Live.Sample q 0) :
    nextState 0 a d = nextState 0 b d := same_hop H d.1 d.2.1

theorem common_form (U : ℕ) (s t : Bool) (a b : Marks q) (F : Charge q) :
    atTwo 0 (face U s) (face U t) F a b False 0 0 =
      umean (Live.Sample q 0) fun d =>
        portion U s 0 a d * portion U t 0 b d *
          F (nextState 0 a d) (nextState 0 b d) False := by
  rw [← sample0_eq,umean_prod]
  refine Eq.trans (umean_const (Fin 16) _).symm ?_
  refine umean_congr fun x => ?_
  have E : atTwo 0 (face U s) (face U t) F a b False x x =
      atTwo 0 (face U s) (face U t) F a b False 0 0 := by
    unfold face
    simpa only [slide_origin] using! atTwo_eq (B:=Fin 512) (slide_iso 0 (L:=4) x)
      (digit U s 0) (digit U t 0) (fun _ z => digit U s 0 (0,z))
      (fun _ z => digit U t 0 (0,z)) F a b False 0 0
  rw [← E, atTwo]
  let e := (Equiv.arrowProdEquivProdArrow (Fin q) (fun _ => Fin 16) (fun _ => Fin 512)).symm
  conv_rhs => rw [← umean_equiv e,umean_prod]
  refine umean_congr fun w => ?_
  rw [joint, ← umean_mul_right]
  refine umean_congr fun z => ?_
  rw [show e (w,z) = fun i => (w i,z i) from rfl, face_eq, face_eq, false_and]
  rfl


theorem paid (W : Table) (H : Supports q s t W)
    (h : relation 1 a b) :
    atTwo 0 (face 64 s) (face 64 t) (leaves 64 s t) a b False 0 0 ≤
      umean (Live.Sample q 0) fun d =>
        portion 64 s 0 a d * portion 64 t 0 b d * suffix W (population (nextState 0 a d)) := by
  rw [common_form]
  apply umean_mono
  intro d
  rw [← same_next h]
  exact mul_le_mul_of_nonneg_left (H (nextState 0 a d))
    (mul_nonneg (Live.portion_bounds _ _ _ _).1 (Live.portion_bounds _ _ _ _).1)

end Twin

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Price an equal first leaf by the two individual second moments.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
open Live (population Pop portion nextState)
open Invoice.Fast (Sheet)
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 960000
attribute [local instance 10] Classical.propDecidable

namespace Twin
variable {q U : ℕ} {a b : Marks q} {s t : Bool}

open Live.High
def square (W : Table) (s : Bool) (a : Marks q) :=
  Live.High.step 64 s 2 0 (population a) (suffix W)

theorem square_nn (W : Table) (s : Bool) (a : Marks q) : 0 ≤ square W s a := by
  rw [square,Live.High.step_eq (by decide : (0:Fin 15).val < 14)]
  exact umean_nonneg fun _ => mul_nonneg (sq_nonneg _) (Fixed.nn _ _)

theorem square_eq (W : Table) (s : Bool) (a : Marks q) :
    square W s a = Live.High.step 64 s 2 0 (population a) (Up.read W) / 2^72 := by
  rw [square,Live.High.step_eq (by decide : (0:Fin 15).val < 14),
    Live.High.step_eq (by decide : (0:Fin 15).val < 14),div_eq_mul_inv,← umean_mul_right]
  refine umean_congr fun d => ?_
  rw [mul_assoc]
  simp only [suffix,Fixed.val,Fixed.two,Up.read,Up.units,
    ← div_eq_mul_inv,div_div,Nat.cast_pow,Nat.cast_ofNat]
  norm_num

theorem square_bound (W : Table) (s : Bool) (a : Marks q) :
    square W s a ≤ Fixed.val Fixed.two
      (start W (population a 0) (population a 1) (population a 2) (population a 3)) := by
  have E := Live.population_load a
  have l := Local.row_ok (U:=64) (s:=s) (k:=2) (r:=0) (by decide) (.inr rfl) _ E W
  rw [Live.load,Fin.sum_univ_four] at E
  rw [square_eq,start,E,Cache.advance_eq (by decide : (0 : Fin 15).val < 14) Cache.start2_ok,
    Local.row_eq (V := 64) (t := s) (r := 0) (.inl rfl)]
  refine (div_le_div_of_nonneg_right l (by positivity : 0 ≤ (2:ℚ)^72)).trans_eq ?_
  simp only [Up.read,Up.units,Fixed.val,Fixed.two,Nat.cast_pow,Nat.cast_ofNat,div_div]
  norm_num

theorem square_loose (W : Table) (s : Bool) (a : Marks q) :
    square W s a ≤ Fixed.val Fixed.two
      (generous W (population a 0 + population a 1) (population a 2) (population a 3)) := by
  have l := Up.free_ok 64 s 2 (by decide : (0:Fin 15).val < 14) (population a) W
  rw [square_eq,generous]
  refine (div_le_div_of_nonneg_right l (by positivity : 0 ≤ (2:ℚ)^72)).trans_eq ?_
  simp only [Up.units,Fixed.val,Fixed.two,Nat.cast_pow,Nat.cast_ofNat,div_div]
  norm_num
  rfl

theorem common_cs (W : Table) (h : relation 1 a b) (s t : Bool) :
    (umean (Live.Sample q 0) fun d =>
        portion 64 s 0 a d * portion 64 t 0 b d * suffix W (population (nextState 0 a d)))^2 ≤
      square W s a * square W t b := by
  simp only [square,Live.High.step_eq (by decide : (0:Fin 15).val < 14)]
  calc
    _ ≤ _ := Matched.average_cs (portion 64 s 0 a) (portion 64 t 0 b)
      (fun d => suffix W (population (nextState 0 a d))) (fun _ => Fixed.nn _ _)
    _ = _ := congrArg (_ * ·) (umean_congr fun d => by rw [same_next h d])

end Twin

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. The large and empty cases after the two direct classes have been identified.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
open Live (population Pop portion nextState)
open Invoice.Fast (Sheet)
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 960000
attribute [local instance 10] Classical.propDecidable

namespace Twin
variable {q U : ℕ} {a b : Marks q} {s t : Bool}

theorem cs_ok (W : Table) (H : Supports q s t W)
    (h : relation 1 a b) (A : population a 1 = population b 0) (B : population b 1 = population a 0) :
    atTwo 0 (face 64 s) (face 64 t) (leaves 64 s t) a b False 0 0 ≤
      Fixed.val Fixed.two (cs W (population a 0) (population b 0) (population a 2) (population a 3)) := by
  refine (paid W H h).trans (Fixed.root_price _ ?_)
  have K := cap_product (common_cs W h s t) (square_nn _ _ _) (square_nn _ _ _)
    (square_bound W s a) (square_bound W t b)
  obtain ⟨_,_,c,d⟩ := Matched.joined h
  rw [Fixed.mul,c,d,A,B] at K
  exact K

theorem generous_ok (W : Table) (H : Supports q s t W)
    (h : relation 1 a b) (A : population a 1 = population b 0) (B : population b 1 = population a 0) :
    atTwo 0 (face 64 s) (face 64 t) (leaves 64 s t) a b False 0 0 ≤
      Fixed.val Fixed.two (generous W (population a 0 + population b 0)
        (population a 2) (population a 3)) := by
  refine (paid W H h).trans ?_
  have K := cap_product (common_cs W h s t) (square_nn _ _ _) (square_nn _ _ _)
    (square_loose W s a) (square_loose W t b)
  obtain ⟨_,_,c,d⟩ := Matched.joined h
  rw [c,d,A,B,add_comm (population b 0),← sq] at K
  exact le_of_sq_le_sq K (Fixed.nn _ _)

theorem none_ok (W : Table) (H : Supports q s t W)
    (h : relation 1 a b) (A : population a 1 = population b 0) (B : population b 1 = population a 0)
    (k : population a 0 + population b 0 < 16) (absent : population a 0 = 0 ∨ population b 0 = 0) :
    atTwo 0 (face 64 s) (face 64 t) (leaves 64 s t) a b False 0 0 ≤ Fixed.val Fixed.two 0 := by
  rw [Fixed.zero]
  refine (paid W H h).trans ?_
  have K := common_cs W h s t
  have E (c : Marks q) (j : Bool) (hc : population c 0 = 0) (hl : population c 1 < 16) :
      square W j c = 0 := Live.High.empty (by decide : (0 : Fin 15).val < 14)
        (by decide : 2 ≠ 0) hc hl _
  apply le_of_sq_le_sq _ le_rfl
  rcases absent with aa|bb
  · rw [E a s aa (by omega),zero_mul] at K
    simpa using K
  · rw [E b t bb (by omega),mul_zero] at K
    simpa using K

end Twin

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Collect the two rank profiles and the common suffix population.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
open Live (population Pop portion nextState)
open Invoice.Fast (Sheet)
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 960000
attribute [local instance 10] Classical.propDecidable

namespace Matched
variable {q U : ℕ} {a b : Marks q} {s t : Bool}

open Live.ScoredOpening (Shape full shape price)
open Live.ScoredOpening.Collect (Seen mask Frame Series Leaf unitAt asLeaf point nextVisit arm
    applyPrice apply_point)

def seen (a : Marks q) (w : Fin q → Leaf) : Live.ScoredOpening.Collect.Seen := fun x =>
  ((Live.group a).filter fun i => w i = x).card

def frame (a b : Marks q) (w : Fin q → Leaf) : Frame :=
  (0,(shape (r:=1) a w,shape (r:=1) b w),seen a w,population (hop (L:=4) 1 a 0 w))

theorem same_group (h : relation 1 a b) : Live.group a = Live.group b := by
  apply filter_congr
  intro i _
  specialize h i
  unfold aligned at h
  omega

theorem seen_size (a : Marks q) (w : Fin q → Leaf) : ∑ i, seen a w i =
    population a 0 + population a 1 := by
  rw [← Live.group_size]
  simp only [seen,card_filter]
  rw [sum_comm]
  simp

theorem seen_eq (a : Marks q) (w : Fin q → Leaf) :
    mask (seen a w) = full (r:=1) a (Live.origin 1) w := by
  unfold mask full
  apply filter_congr
  intro j _
  apply forall_congr'
  intro x
  apply forall_congr'
  intro hx
  have hx' : x < 16 := mem_range.mp (mem_filter.mp hx).1
  have E : ∀ i, w i = Fin.ofNat 16 x ↔ (w i).val = x := fun i => by
    rw [Fin.ext_iff,Fin.val_ofNat,Nat.mod_eq_of_lt hx']
  simp only [seen,card_pos,Finset.Nonempty,mem_filter,Live.group,mem_univ,true_and,E]

theorem frame_sum (a b : Marks q) (w : Fin q → Leaf) :
    (∏ i, nextVisit (a i) (b i) (w i)) = point (frame a b w) := by
  unfold nextVisit point
  rw [AddMonoidAlgebra.prod_single, prod_const_one]
  congr 1
  simp only [Prod.fst_sum,Prod.snd_sum,frame,Prod.ext_iff,sum_const_zero,true_and]
  refine ⟨⟨Live.ScoredOpening.Collect.arms (r:=1) a w w (fun _ => rfl),
    Live.ScoredOpening.Collect.arms (r:=1) b w w (fun _ => rfl)⟩,?_,?_⟩
  · funext j
    simp only [Finset.sum_apply,seen,Live.group,filter_filter,card_filter,ite_apply,unitAt,
      Pi.zero_apply,ite_and]
  · funext c
    simp only [Finset.sum_apply,unitAt,population,card_filter]
    rfl

theorem draw_frame (a b : Marks q) (f : Frame → ℚ) :
    applyPrice f (∏ i, Live.ScoredOpening.Collect.step (a i) (b i)) / (16:ℚ)^q =
      umean (Fin q → Leaf) (fun w => f (frame a b w)) := by
  unfold Live.ScoredOpening.Collect.step
  rw [Fintype.prod_sum (κ := fun _ : Fin q => Leaf)]
  simp only [frame_sum,map_sum,apply_point,umean]
  simp [Leaf]

end Matched

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Compute the two first-leaf prices conditional on their common visitor histogram.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
open Live (population Pop portion nextState)
open Invoice.Fast (Sheet)
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 960000
attribute [local instance 10] Classical.propDecidable

namespace Twin
variable {q U : ℕ} {a b : Marks q} {s t : Bool}

open Live.ScoredOpening (Shape full shape)
open Live.ScoredOpening.Collect (Seen mask Frame Series Leaf unitAt asLeaf point arm applyPrice apply_point)
open Matched (seen same_group seen_size seen_eq)
def frame (a b : Marks q) (w : Fin q → Leaf) : Frame :=
  (0,(shape (r:=0) a w,shape (r:=0) b w),seen a w,population (hop (L:=4) 0 a 0 w))


def paint (e f : Fin 4) (y : Leaf) : Series :=
  point (0,(arm e y,arm f y),if e ≤ 1 then unitAt y else 0,unitAt (Mean.nt 0 e 0 y.val))

def step (e f : Fin 4) := ∑ y : Leaf, paint e f y

theorem frame_sum (a b : Marks q) (w : Fin q → Leaf) :
    (∏ i, paint (a i) (b i) (w i)) = point (frame a b w) := by
  unfold paint point
  rw [AddMonoidAlgebra.prod_single, prod_const_one]
  congr 1
  simp only [Prod.fst_sum,Prod.snd_sum,frame,Prod.ext_iff,sum_const_zero,true_and]
  refine ⟨⟨Live.ScoredOpening.Collect.arms (r:=0) a w w (fun _ => rfl),
    Live.ScoredOpening.Collect.arms (r:=0) b w w (fun _ => rfl)⟩,?_,?_⟩
  · funext j
    simp only [Finset.sum_apply,seen,Live.group,filter_filter,card_filter,ite_apply,unitAt,
      Pi.zero_apply,ite_and]
  · funext c
    simp only [Finset.sum_apply,unitAt,population,card_filter]
    rfl

def rankFee (U : ℕ) (s : Bool) (m : Finset ℕ) (n : Shape) :=
  Live.ScoredOpening.price U s id (r:=0) (by decide) m n

def pairedFee (s t : Bool) (W : Table) (m : Finset ℕ) (p : Frame) :=
  rankFee 64 s m p.2.1.1 * rankFee 64 t m p.2.1.2 * suffix W p.2.2.2

theorem face_mean (U : ℕ) (s : Bool) (ha : 0 < population a 0) (w : Fin q → Leaf) :
    umean (Fin q → Fin 512) (face U s a 0 w) =
      rankFee U s (mask (seen a w)) (shape (r:=0) a w) := by
  obtain ⟨i,hi⟩ := card_pos.mp ha
  have E : ∃ i, a i = 0 := ⟨i,(mem_filter.mp hi).2⟩
  rw [seen_eq, rankFee]
  let F := fun z : Live.ScoredOpening.Marks q 0 => portion U s 0 a (Live.origin 0,w,z)
  have L : umean (Fin q → Fin 512) (face U s a 0 w) =
      umean (Live.ScoredOpening.Marks q 0) F := by
    refine Eq.trans ?_ (umean_equiv Opening.makeSlots F)
    exact umean_congr fun z => (face_eq U s a 0 w z).symm
  exact L.trans ((Live.ScoredOpening.rank_sum U s (r:=0) (by decide) a E (Live.origin 0)
    w id).trans (Live.ScoredOpening.shape_price U s id (r:=0) (by decide) a w))

theorem joint_mean (U : ℕ) (s t : Bool) (h : relation 1 a b)
    (ha : 0 < population a 0) (hb : 0 < population b 0) (w : Fin q → Leaf) :
    joint (face U s a 0 w) (face U t b 0 w) =
      rankFee U s (mask (seen a w)) (shape (r:=0) a w) *
      rankFee U t (mask (seen a w)) (shape (r:=0) b w) := by
  have E : seen a w = seen b w := by unfold seen; rw [same_group h]
  refine Eq.trans ?_ ((congrArg₂ (· * ·) (face_mean U s ha w)
    (face_mean U t hb w)).trans (by rw [E]))
  exact joint_separate (L:=4) (B:=Fin 512) (digit U s 0) (digit U t 0)
    (fun _ z => digit U s 0 (0,z)) (fun _ z => digit U t 0 (0,z)) 0 0 w h (by decide)

end Twin

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Use each direct class once in the common second-target rank sum.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
open Live (population Pop portion nextState)
open Invoice.Fast (Sheet)
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 960000
attribute [local instance 10] Classical.propDecidable

namespace Matched
variable {q U : ℕ} {a b : Marks q} {s t : Bool}

open Live.ScoredOpening (Shape full shape price)
open Live.ScoredOpening.Collect (Seen mask Frame Series Leaf unitAt asLeaf point nextVisit arm
    applyPrice apply_point)

def rankFee (U : ℕ) (s : Bool) (m : Finset ℕ) (n : Shape) :=
  Live.ScoredOpening.price U s id (r:=1) (by decide) m n

def pairedFee (q U : ℕ) (s t : Bool) (Z : Sheet) (m : Finset ℕ) (p : Frame) :=
  rankFee U s m p.2.1.1 * rankFee U t m p.2.1.2 * payAt q Z p.2.2.2

theorem leaf_mean (U : ℕ) (s : Bool) (ha : 0 < population a 0) (w : Fin q → Leaf) :
    umean (Fin q → Fin 512) (leaf U s a 0 w) =
      rankFee U s (mask (seen a w)) (shape (r:=1) a w) := by
  obtain ⟨i,hi⟩ := card_pos.mp ha
  have E : ∃ i, a i = 0 := ⟨i,(mem_filter.mp hi).2⟩
  rw [seen_eq, rankFee]
  let F := fun z : Live.ScoredOpening.Marks q 1 => portion U s 1 a (Live.origin 1,w,z)
  have L : umean (Fin q → Fin 512) (leaf U s a 0 w) =
      umean (Live.ScoredOpening.Marks q 1) F := by
    refine Eq.trans ?_ (umean_equiv Opening.makeSlots F)
    exact umean_congr fun z => (leaf_eq U s a 0 w z).symm
  exact L.trans ((Live.ScoredOpening.rank_sum U s (r:=1) (by decide) a E (Live.origin 1)
    w id).trans (Live.ScoredOpening.shape_price U s id (r:=1) (by decide) a w))

theorem joint_mean (U : ℕ) (s t : Bool) (h : relation 1 a b)
    (ha : 0 < population a 0) (hb : 0 < population b 0) (w : Fin q → Leaf) :
    joint (leaf U s a 0 w) (leaf U t b 0 w) =
      rankFee U s (mask (seen a w)) (shape (r:=1) a w) *
      rankFee U t (mask (seen a w)) (shape (r:=1) b w) := by
  have E : seen a w = seen b w := by unfold seen; rw [same_group h]
  refine Eq.trans ?_ ((congrArg₂ (· * ·) (leaf_mean U s ha w)
    (leaf_mean U t hb w)).trans (by rw [E]))
  exact joint_separate (L:=4) (B:=Fin 512) (digit U s 1) (digit U t 1)
    (fun _ z => digit U s 1 (0,z)) (fun _ z => digit U t 1 (0,z)) 0 0 w h (by decide)

theorem fee_bound (Z : Sheet) (H : standing q U Paired.start (Invoice.Fast.Card.main q Z).offer)
    (h : relation 1 a b) (ha : 0 < population a 0) (hb : 0 < population b 0) (s t : Bool) :
    atTwo 1 (leaf U s) (leaf U t) (walk U s t 6 Paired.start) a b False 0 0 ≤
      umean (Fin q → Leaf) fun w => pairedFee q U s t Z (mask (seen a w)) (frame a b w) := by
  rw [atTwo]
  refine umean_mono fun w => ?_
  have nn : 0 ≤ joint (leaf U s a 0 w) (leaf U t b 0 w) := by
    refine umean_nonneg fun z => ?_
    rw [← leaf_eq,← leaf_eq]
    exact mul_nonneg (Live.portion_bounds _ _ _ _).1 (Live.portion_bounds _ _ _ _).1
  rw [false_and,← same_hop h]
  refine (mul_le_mul_of_nonneg_left ((H s t).full (fun _ => 0) (hop (L:=4) 1 a 0 w)) nn).trans_eq ?_
  rw [joint_mean U s t h ha hb w]
  rfl

end Matched

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Factor the second-round draw into five population classes.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
open Live (population Pop portion nextState)
open Invoice.Fast (Sheet)
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 960000
attribute [local instance 10] Classical.propDecidable

namespace Matched
variable {q U : ℕ} {a b : Marks q} {s t : Bool}

open Live.ScoredOpening (Shape full shape price)
open Live.ScoredOpening.Collect (Seen mask Frame Series Leaf unitAt asLeaf point nextVisit arm
    applyPrice apply_point)
open Live.ScoredOpening.Collect (inverted inverted_point mask_bits second_left second_right
  second_other second_low second_far openStep endAt low far)

def factors (x y z h d : ℕ) :=
  Live.ScoredOpening.Collect.low ^ h * Live.ScoredOpening.Collect.far ^ d *
    openStep Live.ScoredOpening.Collect.U Live.ScoredOpening.Collect.leaf endAt ^ x *
    openStep Live.ScoredOpening.Collect.V Live.ScoredOpening.Collect.leaf endAt ^ y *
    openStep (fun _ => 1) Live.ScoredOpening.Collect.leaf endAt ^ z

theorem product (h : relation 1 a b) :
    (∏ i, Live.ScoredOpening.Collect.step (a i) (b i)) =
    factors (population a 0) (population b 0) (population a 1 - population b 0)
      (population a 2) (population a 3) := by
  let c := Live.ScoredOpening.Collect.step
  have E (i j : Fin 4) (p : aligned 1 i j) :
      c i j = (if i = 2 then c 2 2 else 1) * (if i = 3 then c 3 3 else 1) *
        (if i = 0 then c 0 1 else 1) * (if j = 0 then c 1 0 else 1) *
        (if i = 1 ∧ j = 1 then c 1 1 else 1) := by
    have H : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 1) ∨
        (i = 2 ∧ j = 2) ∨ (i = 3 ∧ j = 3) := by unfold aligned at p; omega
    rcases H with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp
  have D : #{i | a i = 1 ∧ b i = 1} = population a 1 - population b 0 := by
    have H (i : Fin q) : a i = 1 ↔ b i = 0 ∨ (a i = 1 ∧ b i = 1) := by
      have := h i
      unfold aligned at this
      omega
    unfold Live.population
    have K : {i ∈ (univ : Finset (Fin q)) | a i = 1} = {i ∈ (univ : Finset (Fin q)) | b i = 0 ∨ (a i = 1 ∧ b i = 1)} :=
      filter_congr (fun i _ => H i)
    rw [K,filter_or,card_union_of_disjoint]
    · omega
    rw [disjoint_left]
    exact fun i u v => by have := (mem_filter.mp u).2; have := (mem_filter.mp v).2; omega
  change (∏ i, c (a i) (b i)) = _
  simp_rw [fun i => E (a i) (b i) (h i)]
  simp only [prod_mul_distrib,← prod_filter,prod_const,D]
  unfold c factors
  rw [second_left,second_right,second_other,second_low,second_far]
  rfl

end Matched

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Rewrite the common-target price using only the two active histograms.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
open Live (population Pop portion nextState)
open Invoice.Fast (Sheet)
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 960000
attribute [local instance 10] Classical.propDecidable

namespace Matched
variable {q U : ℕ} {a b : Marks q} {s t : Bool}

open Live.ScoredOpening.Collect

def ledger (f : Finset ℕ → Frame → ℚ) : Series →+ ℚ where
  toFun := inverted f
  map_zero' := by simp [inverted,sieve]
  map_add' u v := by simp only [inverted,sieve,map_add,mul_add,sum_add_distrib]

theorem merge_mask (q U : ℕ) (s t : Bool) (Z : Sheet) (p : Frame)
    (e : ∑ i, p.2.2.1 i ≤ 7) :
    ledger (pairedFee q U s t Z) (point p) = pairedFee q U s t Z (mask p.2.2.1) p := by
  change inverted _ _ = _
  rw [inverted_point,mask_bits _ e]
  rfl

theorem unrolled (q : ℕ) (a b : Marks q) :
    (∏ i, Live.ScoredOpening.Collect.step (a i) (b i)) =
      ∑ w : Fin q → Leaf, point (frame a b w) := by
  unfold Live.ScoredOpening.Collect.step
  rw [Fintype.prod_sum (κ := fun _ : Fin q => Leaf)]
  exact sum_congr rfl fun w _ => frame_sum a b w

theorem transfer (Z : Sheet) (H : standing q U Paired.start (Invoice.Fast.Card.main q Z).offer)
    (h : relation 1 a b) (ha : 0 < population a 0) (hb : 0 < population b 0)
    (small : population a 0 + population a 1 ≤ 7) (s t : Bool) :
    atTwo 1 (Gross.leaf U s) (Gross.leaf U t) (walk U s t 6 Paired.start) a b False 0 0 ≤
      inverted (pairedFee q U s t Z) (factors (population a 0) (population b 0)
        (population a 1 - population b 0) (population a 2) (population a 3)) / (16:ℚ)^q := by
  refine (fee_bound Z H h ha hb s t).trans_eq ?_
  rw [← product h, unrolled]
  change _ = ledger (pairedFee q U s t Z) _ / _
  rw [map_sum,umean]
  have C : (Fintype.card (Fin q → Leaf) : ℚ) = (16:ℚ)^q := by simp [Leaf]
  rw [C]
  congr 1
  apply sum_congr rfl
  intro w _
  exact (merge_mask q U s t Z (frame a b w) (by change ∑ i, seen a w i ≤ 7; rwa [seen_size])).symm

end Matched

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Recover the three sibling flags before the histogram is summed.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
open Live (population Pop portion nextState)
open Invoice.Fast (Sheet)
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 960000
attribute [local instance 10] Classical.propDecidable

namespace Twin
variable {q U : ℕ} {a b : Marks q} {s t : Bool}

open Live.ScoredOpening (Shape)
open Live.ScoredOpening.Collect (Seen mask Frame Series Leaf unitAt point arm applyPrice apply_point
  inverted inverted_point mask_bits endAt)
open Matched (seen seen_size ledger)

theorem merged (W : Table) (s t : Bool) (p : Frame) (e : ∑ i, p.2.2.1 i ≤ 7) :
    ledger (pairedFee s t W) (point p) = pairedFee s t W (mask p.2.2.1) p := by
  change inverted _ _ = _
  rw [inverted_point,mask_bits _ e]
  rfl

theorem unrolled (q : ℕ) (a b : Marks q) :
    (∏ i, step (a i) (b i)) = ∑ w : Fin q → Leaf, point (frame a b w) := by
  unfold step
  rw [Fintype.prod_sum (κ := fun _ : Fin q => Leaf)]
  exact sum_congr rfl fun w _ => frame_sum a b w

theorem transfer (W : Table) (H : Supports q s t W)
    (h : relation 1 a b) (ha : 0 < population a 0) (hb : 0 < population b 0)
    (small : population a 0 + population a 1 ≤ 7) :
    atTwo 0 (face 64 s) (face 64 t) (leaves 64 s t) a b False 0 0 ≤
      inverted (pairedFee s t W) (∏ i, step (a i) (b i)) / (16:ℚ)^q := by
  rw [unrolled,atTwo]
  change _ ≤ ledger (pairedFee s t W) _ / _
  rw [map_sum]
  have C : (Fintype.card (Fin q → Leaf) : ℚ) = (16:ℚ)^q := by simp [Leaf]
  refine le_trans ?_ (show umean (Fin q → Leaf)
    (fun w => ledger (pairedFee s t W) (point (frame a b w))) = _ by rw [umean,C]).le
  refine umean_mono fun w => ?_
  have nn : 0 ≤ joint (face 64 s a 0 w) (face 64 t b 0 w) := by
    refine umean_nonneg fun z => ?_
    rw [← face_eq,← face_eq]
    exact mul_nonneg (Live.portion_bounds _ _ _ _).1 (Live.portion_bounds _ _ _ _).1
  rw [false_and,← same_hop h,merged _ _ _ _ (by change ∑ i, seen a w i ≤ 7; rwa [seen_size])]
  refine (mul_le_mul_of_nonneg_left (H (hop (L:=4) 0 a 0 w)) nn).trans_eq ?_
  rw [joint_mean 64 s t h ha hb w]
  rfl

end Twin

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. No common residual class is needed when the two direct populations exhaust the group.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
open Live (population Pop portion nextState)
open Invoice.Fast (Sheet)
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 960000
attribute [local instance 10] Classical.propDecidable

namespace Twin
variable {q U : ℕ} {a b : Marks q} {s t : Bool}

open Live.ScoredOpening (Shape)
open Live.ScoredOpening.Collect (Seen mask Frame Series Leaf unitAt point arm applyPrice apply_point
  inverted inverted_point mask_bits endAt)
open Matched (seen seen_size ledger)

def factors (x y h d : ℕ) :=
  step 2 2 ^ h * step 3 3 ^ d * step 0 1 ^ x * step 1 0 ^ y

theorem product (h : relation 1 a b) (A : population a 1 = population b 0) :
    (∏ i, step (a i) (b i)) =
    factors (population a 0) (population b 0)
      (population a 2) (population a 3) := by
  let c := step
  have E (i j : Fin 4) (p : aligned 1 i j) :
      c i j = (if i = 2 then c 2 2 else 1) * (if i = 3 then c 3 3 else 1) *
        (if i = 0 then c 0 1 else 1) * (if j = 0 then c 1 0 else 1) *
        (if i = 1 ∧ j = 1 then c 1 1 else 1) := by
    have H : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 1) ∨
        (i = 2 ∧ j = 2) ∨ (i = 3 ∧ j = 3) := by unfold aligned at p; omega
    rcases H with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp
  have D : #{i | a i = 1 ∧ b i = 1} = population a 1 - population b 0 := by
    have H (i : Fin q) : a i = 1 ↔ b i = 0 ∨ (a i = 1 ∧ b i = 1) := by
      have := h i
      unfold aligned at this
      omega
    unfold Live.population
    have K : {i ∈ (univ : Finset (Fin q)) | a i = 1} = {i ∈ (univ : Finset (Fin q)) | b i = 0 ∨ (a i = 1 ∧ b i = 1)} :=
      filter_congr (fun i _ => H i)
    rw [K,filter_or,card_union_of_disjoint]
    · omega
    rw [disjoint_left]
    exact fun i u v => by have := (mem_filter.mp u).2; have := (mem_filter.mp v).2; omega
  change (∏ i, c (a i) (b i)) = _
  simp_rw [fun i => E (a i) (b i) (h i)]
  simp only [prod_mul_distrib,← prod_filter,prod_const,D]

  rw [A,Nat.sub_self,pow_zero,mul_one]
  rfl

end Twin

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Separate the three sets of active labels before the final two population averages.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
open Live (population Pop portion nextState)
open Invoice.Fast (Sheet)
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 960000
attribute [local instance 10] Classical.propDecidable

namespace Matched
variable {q U : ℕ} {a b : Marks q} {s t : Bool}

open Live.ScoredOpening.Collect

open Live.ScoredOpening.Collect.Terms
open Live.ScoredOpening (Shape)

def quiet (h d : ℕ) := Live.ScoredOpening.Collect.low ^ h * Live.ScoredOpening.Collect.far ^ d

theorem projected (x y z h d : ℕ) {r s t : Finset Leaf}
    (hr : r ⊆ one) (hs : s ⊆ two) (ht : t ⊆ four) :
    restrictTo (r ∪ s ∪ t) (factors x y z h d) =
      quiet h d * smallStep Live.ScoredOpening.Collect.U r.card s.card t.card ^ x *
        smallStep V r.card s.card t.card ^ y * smallStep (fun _ => 1) r.card s.card t.card ^ z := by
  let S := r ∪ s ∪ t
  have final (i : Fin 4) : restrictTo S (endAt i) = endAt i := unchanged S _ rfl
  have a : restrictTo S (openStep Live.ScoredOpening.Collect.U Live.ScoredOpening.Collect.leaf endAt) =
      smallStep Live.ScoredOpening.Collect.U r.card s.card t.card :=
    projected_step hr hs ht _ fun _ => unchanged S _ rfl
  have b : restrictTo S (openStep V Live.ScoredOpening.Collect.leaf endAt) = smallStep V r.card s.card t.card :=
    projected_step hr hs ht V fun _ => unchanged S _ rfl
  have c : restrictTo S (openStep (fun _ => 1) Live.ScoredOpening.Collect.leaf endAt) =
      smallStep (fun _ => 1) r.card s.card t.card :=
    projected_step hr hs ht _ fun _ => map_one _
  change restrictTo S _ = _
  simp only [factors,quiet,Live.ScoredOpening.Collect.low,Live.ScoredOpening.Collect.far,map_pow,
    map_mul,map_add,map_ofNat,final,a,b,c]

def window (i j l : Bool) (f : Frame → ℚ) (x y z h d : ℕ) :=
  enumerate x fun X => enumerate y fun Y => enumerate z fun Z =>
    sharedWeight i j l (X+Y+Z) * act f (Live.ScoredOpening.Collect.Terms.stamp 0 0 X Y (size (X+Y+Z)))
      (quiet h d * Terms.finish (X+Y+Z))

theorem window_eq (i j l : Bool) (f : Frame → ℚ) (x y z h d : ℕ) :
    sieve i j l f (factors x y z h d) = window i j l f x y z h d := by
  have A : Terms.base 0 0 (quiet h d) = quiet h d := by simp [Terms.base,monomial]
  unfold window
  refine Eq.trans ?_ (joint_shapes i j l f (Terms.base 0 0 (quiet h d)) x y z |>.trans ?_)
  · rw [A,← contract_eq,sieve]
    refine sum_congr rfl fun r hr => sum_congr rfl fun s hs => sum_congr rfl fun t ht => ?_
    rw [projected _ _ _ _ _ (mem_powerset.mp hr) (mem_powerset.mp hs) (mem_powerset.mp ht)]
  · refine enum_congr _ fun X _ => enum_congr _ fun Y _ => enum_congr _ fun Z _ => ?_
    rw [Terms.join]
    rfl

end Matched

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Recover a rank numerator by summing the certified score bins.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
open Live (population Pop portion nextState)
open Invoice.Fast (Sheet)
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 960000
attribute [local instance 10] Classical.propDecidable

namespace Matched
variable {q U : ℕ} {a b : Marks q} {s t : Bool}

open Live.ScoredOpening.Collect

open Live.ScoredOpening.Collect.Terms
open Live.ScoredOpening (Shape)

open Live.ScoredOpening (price)

def income (U : ℕ) (s : Bool) (r : Fin 15) (m : Finset ℕ) (v : Shape) :=
  ∑ b : Fin 24, (unpacked (fastPrice U s r m v) b).toNat

theorem scored_all (x : ℚ) : ∑ b : Fin 24, scored b x = x := by
  let c : Fin 24 := ⟨min 23 (Live.logScore x),by omega⟩
  have E (b : Fin 24) : scored b x = if c = b then x else 0 := by
    simp only [scored,Fin.ext_iff,c]
  simp only [E,sum_ite_eq,mem_univ,if_true]

theorem income_eq (U : ℕ) (s : Bool) {r : Fin 15} (hr : r.val < 2)
    (m : Finset ℕ) (v : Shape) (hv : size v ≤ 7) :
    Live.ScoredOpening.price U s id hr m v = (income U s r m v : ℚ) / 512^(1 + size v) := by
  have E : Live.ScoredOpening.price U s id hr m v =
      ∑ b : Fin 24, Live.ScoredOpening.price U s (scored b) hr m v := by
    simp only [price_as_mean,umean,← sum_div]
    rw [sum_comm (s := (univ : Finset (Fin 24)))]
    simp only [scored_all,id_eq]
  rw [E,income,Nat.cast_sum,Finset.sum_div]
  refine sum_congr rfl fun b _ => ?_
  rw [fast_read _ _ hr _ _ hv]
  have H := fees_nn U s hr m v hv b
  unfold Terms.fees at H
  have h : (0 : ℤ) ≤ unpacked (fastPrice U s r m v) b := by exact_mod_cast H
  rw [← Int.cast_natCast,Int.toNat_of_nonneg h]

end Matched

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Use the certified integer population recurrence for any passive distribution.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
open Live (population Pop portion nextState)
open Invoice.Fast (Sheet)
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 960000
attribute [local instance 10] Classical.propDecidable

namespace Matched
variable {q U : ℕ} {a b : Marks q} {s t : Bool}

open Live.ScoredOpening.Collect

open Live.ScoredOpening.Collect.Terms
open Live.ScoredOpening (Shape)
open Live.High
open Live (addClass traffic)

def tailAt (p : Pop) : Series := point (0,0,0,p)

def toss (w : Pop) : Series := ∑ j, (w j:Series) * endAt j

theorem right_step (p : Pop) (j : Fin 4) :
    tailAt p * endAt j = tailAt (addClass p j) := by
  have E : addClass p j = unitAt j + p := rfl
  rw [tailAt,tailAt,endAt,← point_add,E]
  simp [add_comm]

def covers (A : Series →+ ℚ) (P : Series) (V : Up.Table) (c : ℚ) :=
  ∀ p : Pop, A (tailAt p * P) ≤ c * (V (p 0) (p 1) (p 2) : ℚ)

theorem advance {A : Series →+ ℚ} {P : Series} {V : Up.Table} {c : ℚ} (w : Pop)
    {d : ℕ} (hd : 0 < d) (hc : 0 ≤ c) (h : covers A P V c) (n : ℕ) :
    covers A (toss w ^ n * P) (Up.draws w d V n) (c * (d:ℚ)^n) := by
  induction n with
  | zero => simp only [pow_zero,one_mul,mul_one]; exact h
  | succ n ih =>
    intro p
    have E (j : Fin 4) (X : Series) : tailAt p * ((w j:Series) * endAt j) * X =
        (w j:Series) * (tailAt (addClass p j) * X) := by
      rw [← right_step]; ring
    rw [pow_succ', mul_assoc (toss w),← mul_assoc, toss,Finset.mul_sum,Finset.sum_mul,map_sum]
    simp only [E,scale_sum]
    calc
      _ ≤ ∑ j, (w j:ℚ) * (c * (d:ℚ)^n * ↑(Up.draws w d V n (addClass p j 0)
          (addClass p j 1) (addClass p j 2))) :=
        sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (ih _) (by positivity)
      _ = c * (d:ℚ)^n * ↑(∑ j, w j * Up.draws w d V n (addClass p j 0)
          (addClass p j 1) (addClass p j 2)) := by
        simp only [Nat.cast_sum,Nat.cast_mul,mul_sum]
        exact sum_congr rfl fun _ _ => by ring
      _ ≤ _ := by
        rw [Up.draws_step,pow_succ,← mul_assoc,mul_assoc (c * _)]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [mul_comm]
        exact (div_le_iff₀ (by positivity)).mp (Up.ceilQ_ok _ hd)

end Matched

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. The first leaf tracks 4, 8 and 12 in class two. The second tracks only 8.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
open Live (population Pop portion nextState)
open Invoice.Fast (Sheet)
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 960000
attribute [local instance 10] Classical.propDecidable

namespace Twin
variable {q U : ℕ} {a b : Marks q} {s t : Bool}

open Live.ScoredOpening (Shape depth)
open Live.ScoredOpening.Collect
open Live.ScoredOpening.Collect.Terms
open Matched (toss tailAt)
open Live (traffic)

section
variable {A : Type} [CommRing A]

def front (B : Fin 5 → A) (Y : Leaf → A) (F : Fin 4 → A) :=
  B 4 * (Y 0 * F 0) + B 3 * (Y 1 * F 3) + B 2 * ((Y 2 + Y 3) * F 3) +
  B 1 * (Y 4 * F 2 + (Y 5 + Y 6 + Y 7) * F 3) +
  B 0 * ((Y 8 + Y 12) * F 2 + (Y 9 + Y 10 + Y 11 + Y 13 + Y 14 + Y 15) * F 3)

theorem opened (B : Fin 5 → A) (Y : Leaf → A) (F : Fin 4 → A) :
    (∑ y : Leaf, B (depth y.val) * (Y y * F (Mean.nt 0 0 0 y.val))) = front B Y F := by
  rw [sixteen]
  change B 4 * (Y 0 * F 0) + (B 3 * (Y 1 * F 3) + (B 2 * (Y 2 * F 3) + (
    B 2 * (Y 3 * F 3) + (B 1 * (Y 4 * F 2) + (B 1 * (Y 5 * F 3) + (
    B 1 * (Y 6 * F 3) + (B 1 * (Y 7 * F 3) + (B 0 * (Y 8 * F 2) + (
    B 0 * (Y 9 * F 3) + (B 0 * (Y 10 * F 3) + (B 0 * (Y 11 * F 3) + (
    B 0 * (Y 12 * F 2) + (B 0 * (Y 13 * F 3) + (B 0 * (Y 14 * F 3) + (
    B 0 * (Y 15 * F 3)))))))))))))))) = _
  unfold front
  ring
end

theorem painted (e f : Fin 4) (y : Leaf) :
    paint e f y = nextArm (arm e y) (arm f y) *
      ((if e ≤ 1 then Live.ScoredOpening.Collect.leaf y else 1) * endAt (Mean.nt 0 e 0 y.val)) := by
  unfold paint nextArm endAt Live.ScoredOpening.Collect.leaf
  split <;> simp only [← blank,← point_add,Prod.mk_add_mk,zero_add,add_zero]

theorem same (y : Leaf) : Mean.nt 0 1 0 y.val = Mean.nt 0 0 0 y.val := by
  unfold Mean.nt
  split <;> rfl

theorem first_left : step 0 1 = front Live.ScoredOpening.Collect.U Live.ScoredOpening.Collect.leaf endAt := by
  rw [← opened]
  simp [step,painted,arm,Live.ScoredOpening.Collect.U]

theorem first_right : step 1 0 = front V Live.ScoredOpening.Collect.leaf endAt := by
  rw [← opened]
  simp [step,painted,arm,V,same]

end Twin

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Track the two inactive populations separately from the active labels.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
open Live (population Pop portion nextState)
open Invoice.Fast (Sheet)
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 960000
attribute [local instance 10] Classical.propDecidable

namespace Twin
variable {q U : ℕ} {a b : Marks q} {s t : Bool}

open Live.ScoredOpening (Shape depth)
open Live.ScoredOpening.Collect
open Live.ScoredOpening.Collect.Terms
open Matched (toss tailAt)
open Live (traffic)

def quiet (h d : ℕ) := toss (traffic 0 2) ^ h * toss (traffic 0 3) ^ d

theorem first_low : step 2 2 = toss (traffic 0 2) := by
  have K := other (1:Series) 0 (fun i _ => endAt i)
  simp only [one_mul,zero_mul,mul_zero,add_zero,mul_one] at K
  simp only [step,painted,arm,show (2:Fin 4) ≠ 0 by decide,
    show ¬(2:Fin 4) ≤ 1 by decide,if_false,next_zero,one_mul,K]
  rw [toss,Fin.sum_univ_four]
  change _ = ((0:ℕ):Series) * _ + ((1:ℕ):Series) * _ + ((3:ℕ):Series) * _ + ((12:ℕ):Series) * _
  simp

theorem first_far : step 3 3 = toss (traffic 0 3) := by
  have K := other (0:Series) 1 (fun i _ => endAt i)
  simp only [one_mul,zero_mul,mul_zero,zero_add,mul_one] at K
  simp only [step,painted,arm,show (3:Fin 4) ≠ 0 by decide,
    show ¬(3:Fin 4) ≤ 1 by decide,if_false,next_zero,one_mul,K]
  rw [toss,Fin.sum_univ_four]
  change _ = ((0:ℕ):Series) * _ + ((0:ℕ):Series) * _ + ((4:ℕ):Series) * _ + ((12:ℕ):Series) * _
  simp

theorem quiet_keep (h d : ℕ) (S : Finset Leaf) :
    restrictTo S (quiet h d) = quiet h d := by
  have E (w : Pop) : restrictTo S (toss w) = toss w := by
    have H (i : Fin 4) : restrictTo S (endAt i) = endAt i := unchanged S _ rfl
    simp only [toss,map_sum,map_mul,map_natCast,H]
  simp only [quiet,map_mul,map_pow,E]

theorem rear {A : Series →+ ℚ} {W : Table} {c : ℚ} (hc : 0 ≤ c)
    (base : Matched.covers A 1 W c) (h d : ℕ) :
    Matched.covers A (quiet h d) (Live.High.Up.back 0 W h d) (c * 16^(h+d)) := by
  have K := Matched.advance (traffic 0 2) (by decide : 0 < 16) hc base h
  have L := Matched.advance (traffic 0 3) (by decide : 0 < 16) (by positivity) K d
  rw [mul_one,mul_comm _ (toss (traffic 0 2) ^ h),mul_assoc c,← pow_add,Nat.cast_ofNat] at L
  exact L

end Twin

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Split the four-label block at 4 before restricting its occupancy.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
open Live (population Pop portion nextState)
open Invoice.Fast (Sheet)
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 960000
attribute [local instance 10] Classical.propDecidable

namespace Twin
variable {q U : ℕ} {a b : Marks q} {s t : Bool}

open Live.ScoredOpening (Shape depth)
open Live.ScoredOpening.Collect
open Live.ScoredOpening.Collect.Terms
open Matched (toss tailAt)
open Live (traffic)
local notation "hitMark" => Live.ScoredOpening.Collect.leaf
local notation "XMark" => Live.ScoredOpening.Collect.U

def spike (t : Finset Leaf) := if (4:Leaf) ∈ t then (0:ℕ) else 1
def other3 (t : Finset Leaf) := 3 - (t.erase 4).card

def partialStep (B : Fin 5 → Series) (r s : ℕ) (t : Finset Leaf) :=
  B 4 * (hitMark 0 * endAt 0) +
  B 3 * (((1-r : ℕ):Series) * hitMark 0 * endAt 3) +
  B 2 * (((2-s : ℕ):Series) * hitMark 0 * endAt 3) +
  B 1 * (((spike t:Series) * hitMark 0) * endAt 2 + ((other3 t:Series) * hitMark 0) * endAt 3) +
  B 0 * ((2 * hitMark 0) * endAt 2 + (6 * hitMark 0) * endAt 3)

theorem project {r s t : Finset Leaf} (hr : r ⊆ one) (hs : s ⊆ two) (ht : t ⊆ four)
    (B : Fin 5 → Series) (h : ∀ i, restrictTo (r ∪ s ∪ t) (B i) = B i) :
    restrictTo (r ∪ s ∪ t) (front B hitMark endAt) = partialStep B r.card s.card t := by
  let S := r ∪ s ∪ t
  have split : one ∩ S = r ∧ two ∩ S = s ∧ four ∩ S = t := by
    have d : Disjoint one two := by decide
    have e : Disjoint one four := by decide
    have g : Disjoint two four := by decide
    simp only [disjoint_left] at d e g
    refine ⟨?_,?_,?_⟩ <;> ext x <;> simp only [S,mem_union,mem_inter] <;> grind
  have outside (i : Leaf) (hi : i = 0 ∨ 8 ≤ i.val) : restrictTo S (hitMark i) = hitMark 0 := by
    rw [projected_leaf,if_neg]
    have sub : S ⊆ one ∪ two ∪ four := union_subset_union (union_subset_union hr hs) ht
    have E : ∀ i : Leaf, i = 0 ∨ 8 ≤ i.val → i ∉ one ∪ two ∪ four := by decide
    exact fun hin => E i hi (sub hin)
  have he (i : Fin 4) : restrictTo S (endAt i) = endAt i := unchanged S _ rfl
  have ho : restrictTo S (hitMark 1) = ((1-r.card : ℕ):Series) * hitMark 0 := by
    simpa [Live.ScoredOpening.Collect.one] using projected_group split.1
  have hw : restrictTo S (hitMark 2 + hitMark 3) = ((2-s.card : ℕ):Series) * hitMark 0 := by
    have eq : hitMark 2 + hitMark 3 = ∑ i ∈ two, hitMark i := by simp [two]
    rw [eq]
    exact projected_group split.2.1
  have hx : restrictTo S (hitMark 4) = (spike t:Series) * hitMark 0 := by
    have Q : (4:Leaf) ∈ S ↔ (4:Leaf) ∈ t := by
      conv_rhs => rw [← split.2.2]
      simp [four]
    simp only [projected_leaf,Q,spike]
    split <;> simp
  have hf : restrictTo S (hitMark 5 + hitMark 6 + hitMark 7) = (other3 t:Series) * hitMark 0 := by
    have eq : hitMark 5 + hitMark 6 + hitMark 7 =
        ∑ i ∈ ({5,6,7}:Finset Leaf), hitMark i := by simp [add_assoc]
    have H : ({5,6,7}:Finset Leaf) ∩ S = t.erase 4 := by
      rw [← split.2.2]
      ext i
      simp only [four,mem_erase,mem_inter,mem_insert,mem_singleton]
      have : (5:Leaf) ≠ 4 := by decide
      have : (6:Leaf) ≠ 4 := by decide
      have : (7:Leaf) ≠ 4 := by decide
      grind
    rw [eq]
    exact projected_group H
  have large : restrictTo S (hitMark 8 + hitMark 12) = 2 * hitMark 0 := by
    rw [map_add,outside 8 (by decide),outside 12 (by decide),two_mul]
  have rest : restrictTo S (hitMark 9 + hitMark 10 + hitMark 11 + hitMark 13 + hitMark 14 + hitMark 15)
      = 6 * hitMark 0 := by
    simp only [map_add,outside 9 (by decide),outside 10 (by decide),outside 11 (by decide),
      outside 13 (by decide),outside 14 (by decide),outside 15 (by decide)]
    ring
  change restrictTo S _ = _
  unfold front partialStep
  change ∀ i, restrictTo S (B i) = B i at h
  simp only [map_add] at hw hf large rest
  simp only [map_add,map_mul,h,he,outside 0 (by decide),ho,hw,hx,hf,large,rest]

end Twin

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Resolve the five depth counts of one first-leaf arm.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
open Live (population Pop portion nextState)
open Invoice.Fast (Sheet)
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 960000
attribute [local instance 10] Classical.propDecidable

namespace Twin
variable {q U : ℕ} {a b : Marks q} {s t : Bool}

open Live.ScoredOpening (Shape depth)
open Live.ScoredOpening.Collect
open Live.ScoredOpening.Collect.Terms
open Matched (toss tailAt)
open Live (traffic)
local notation "hitMark" => Live.ScoredOpening.Collect.leaf
local notation "XMark" => Live.ScoredOpening.Collect.U

def gap (t : Finset Leaf) := (spike t:Series) * endAt 2 + (other3 t:Series) * endAt 3
def line8 : Series := 2 * endAt 2 + 6 * endAt 3

def columns (B : Fin 5 → Series) (r s : ℕ) (t : Finset Leaf) : Fin 5 → Series :=
  ![B 0 * (hitMark 0 * line8), B 1 * (hitMark 0 * gap t),
    B 2 * (((2-s:ℕ):Series) * hitMark 0 * endAt 3),
    B 3 * (((1-r:ℕ):Series) * hitMark 0 * endAt 3), B 4 * (hitMark 0 * endAt 0)]

def picks (r s : ℕ) (v : Shape) := (1-r)^v 3 * (2-s)^v 2
def ends (t : Finset Leaf) (v : Shape) :=
  endAt 0 ^ v 4 * endAt 3 ^ (v 2+v 3) * gap t ^ v 1 * line8 ^ v 0

def armCost (B : Fin 5 → Series) (r s : ℕ) (t : Finset Leaf) (v : Shape) :=
  (picks r s v:Series) * (monomial B v * hitMark 0 ^ size v * ends t v)

theorem power (B : Fin 5 → Series) (r s : ℕ) (t : Finset Leaf) (n : ℕ) :
    partialStep B r s t ^ n = enumerate n (armCost B r s t) := by
  let c := columns B r s t
  have E : partialStep B r s t = c 4 + c 3 + c 2 + c 1 + c 0 := by
    change _ = B 4 * (hitMark 0 * endAt 0) +
      B 3 * (((1-r:ℕ):Series) * hitMark 0 * endAt 3) +
      B 2 * (((2-s:ℕ):Series) * hitMark 0 * endAt 3) +
      B 1 * (hitMark 0 * gap t) + B 0 * (hitMark 0 * line8)
    unfold partialStep gap line8
    ring
  rw [E,five_pow]
  apply congrArg (enumerate n)
  funext v
  change (B 4 * (hitMark 0 * endAt 0))^v 4 *
    (B 3 * (((1-r:ℕ):Series) * hitMark 0 * endAt 3))^v 3 *
    (B 2 * (((2-s:ℕ):Series) * hitMark 0 * endAt 3))^v 2 *
    (B 1 * (hitMark 0 * gap t))^v 1 * (B 0 * (hitMark 0 * line8))^v 0 = _
  simp only [armCost,picks,ends,size_eq,monomial,mul_pow,pow_add,Nat.cast_mul,Nat.cast_pow]
  ring

theorem ends_add (t : Finset Leaf) (X Y : Shape) :
    ends t (X+Y) = ends t X * ends t Y := by
  simp only [ends,Pi.add_apply,pow_add]
  ring

theorem push (P : Series) (r s : ℕ) (t : Finset Leaf) (X Y : Shape) :
    P * armCost XMark r s t X * armCost V r s t Y =
      (picks r s (X+Y) : Series) *
      (point (Live.ScoredOpening.Collect.Terms.stamp 0 0 X Y (size (X+Y))) * (P * ends t (X+Y))) := by
  have E : point (Live.ScoredOpening.Collect.Terms.stamp 0 0 X Y (size (X+Y))) =
      nextArm X 0 * nextArm 0 Y * hitMark 0 ^ size (X+Y) := by
    rw [leaf_power]
    simp only [nextArm,Live.ScoredOpening.Collect.Terms.stamp,← point_add,Prod.mk_add_mk,zero_add,add_zero]
    rfl
  rw [E,ends_add,plus_size]
  simp only [armCost,marksU,marksV,picks,Pi.add_apply,pow_add,Nat.cast_mul,Nat.cast_pow]
  ring

end Twin

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Price the two first-leaf arms with a common exclusion set.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
open Live (population Pop portion nextState)
open Invoice.Fast (Sheet)
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 960000
attribute [local instance 10] Classical.propDecidable

namespace Twin
variable {q U : ℕ} {a b : Marks q} {s t : Bool}

open Live.ScoredOpening (Shape depth)
open Live.ScoredOpening.Collect
open Live.ScoredOpening.Collect.Terms
open Matched (toss tailAt)
open Live (traffic)
local notation "hitMark" => Live.ScoredOpening.Collect.leaf
local notation "XMark" => Live.ScoredOpening.Collect.U


theorem projected (x y h d : ℕ) {r s t : Finset Leaf}
    (hr : r ⊆ one) (hs : s ⊆ two) (ht : t ⊆ four) :
    restrictTo (r ∪ s ∪ t) (factors x y h d) =
      quiet h d * partialStep XMark r.card s.card t ^ x *
        partialStep V r.card s.card t ^ y := by
  let S := r ∪ s ∪ t
  have E : restrictTo S (front XMark hitMark endAt) = partialStep XMark r.card s.card t :=
    project hr hs ht _ fun _ => unchanged S _ rfl
  have F : restrictTo S (front V hitMark endAt) = partialStep V r.card s.card t :=
    project hr hs ht _ fun _ => unchanged S _ rfl
  rw [factors,first_low,first_far,first_left,first_right]
  change restrictTo S (quiet h d * _ * _) = _
  rw [map_mul,map_mul,quiet_keep,map_pow,map_pow,E,F]

theorem price_enum (A : Series →+ ℚ) (n : ℕ) (g : Shape → Series) :
    A (enumerate n g) = enumerate n (fun v => A (g v)) := by
  simp only [enumerate,map_sum,scale_sum]

def offer (f : Frame → ℚ) (X Y : Shape) :=
  act f (Live.ScoredOpening.Collect.Terms.stamp 0 0 X Y (size (X+Y)))

theorem quoted (x y h d : ℕ) {r s t : Finset Leaf}
    (hr : r ⊆ one) (hs : s ⊆ two) (ht : t ⊆ four) (f : Frame → ℚ) :
    applyPrice f (restrictTo (r ∪ s ∪ t) (factors x y h d)) =
      enumerate x (fun X => enumerate y fun Y =>
        (picks r.card s.card (X+Y) : ℚ) * offer f X Y (quiet h d * ends t (X+Y))) := by
  rw [projected _ _ _ _ hr hs ht,power,power,enumerate_left x,enumerate_right,price_enum]
  apply congrArg (enumerate x)
  funext X
  rw [enumerate_left,price_enum]
  apply congrArg (enumerate y)
  funext Y
  rw [push,scale_sum]
  rfl

end Twin

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Reorder finite sums of signed prices.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
open Live (population Pop portion nextState)
open Invoice.Fast (Sheet)
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 960000
attribute [local instance 10] Classical.propDecidable

namespace Twin
variable {q U : ℕ} {a b : Marks q} {s t : Bool}

open Live.ScoredOpening (Shape depth)
open Live.ScoredOpening.Collect
open Live.ScoredOpening.Collect.Terms
open Matched (toss tailAt)
open Live (traffic)
local notation "hitMark" => Live.ScoredOpening.Collect.leaf
local notation "XMark" => Live.ScoredOpening.Collect.U


theorem mul_enum (n : ℕ) (g : Shape → ℚ) (v : ℚ) :
    v * enumerate n g = enumerate n (fun X => v * g X) := by
  simp only [enumerate,mul_sum]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
    sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  ring

theorem sum_enum {α : Type} [DecidableEq α] (s : Finset α) (n : ℕ) (g : α → Shape → ℚ) :
    (∑ i ∈ s, enumerate n (g i)) = enumerate n (fun v => ∑ i ∈ s, g i v) := by
  induction s using Finset.induction_on with
  | empty => simp [enumerate]
  | @insert a s ha ih =>
    simp only [sum_insert ha,ih]
    simp only [enumerate,mul_add,sum_add_distrib]

def signed (i j l : Bool) (A : Series →+ ℚ) (P : Series) (v : Shape) :=
  ∑ r ∈ Live.ScoredOpening.Collect.one.powerset, ∑ s ∈ two.powerset, ∑ t ∈ four.powerset,
    sign i r.card * sign j s.card * sign l t.card *
      ((picks r.card s.card v : ℚ) * A (P * ends t v))

theorem sift (i j l : Bool) (f : Frame → ℚ) (x y h d : ℕ) :
    sieve i j l f (factors x y h d) =
      enumerate x (fun X => enumerate y fun Y =>
        signed i j l (offer f X Y) (quiet h d) (X+Y)) := by
  let L (r s t : Finset Leaf) (X Y : Shape) :=
    (picks r.card s.card (X+Y) : ℚ) * offer f X Y (quiet h d * ends t (X+Y))
  calc
    _ = ∑ r ∈ Live.ScoredOpening.Collect.one.powerset, ∑ s ∈ two.powerset,
        ∑ t ∈ four.powerset, sign i r.card * sign j s.card * sign l t.card *
          enumerate x (fun X => enumerate y (L r s t X)) := by
      refine sum_congr rfl fun r hr => sum_congr rfl fun s hs => sum_congr rfl fun t ht => ?_
      rw [quoted _ _ _ _ (mem_powerset.mp hr) (mem_powerset.mp hs) (mem_powerset.mp ht)]
    _ = _ := by
      simp only [mul_enum,sum_enum,L,signed]

end Twin

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Count the two sources of arrivals in class two.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
open Live (population Pop portion nextState)
open Invoice.Fast (Sheet)
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 960000
attribute [local instance 10] Classical.propDecidable

namespace Twin
variable {q U : ℕ} {a b : Marks q} {s t : Bool}

open Live.ScoredOpening (Shape depth)
open Live.ScoredOpening.Collect
open Live.ScoredOpening.Collect.Terms
open Matched (toss tailAt)
open Live (traffic)
local notation "hitMark" => Live.ScoredOpening.Collect.leaf
local notation "XMark" => Live.ScoredOpening.Collect.U


def finalPop (v : Shape) (k u : ℕ) :=
  coordinate (v 4) 0 (k+u) (v 2 + v 3 + (v 1-k) + (v 0-u))

def wide (v : Shape) (u : ℕ) := (v 0).choose u * 2^u * 6^(v 0-u)

def side (t : Finset Leaf) (n k : ℕ) := (spike t)^k * (other3 t)^(n-k)

theorem final_eq (v : Shape) (k u : ℕ) :
    endAt 2^u * endAt 3^(v 0-u) * (endAt 2^k * endAt 3^(v 1-k) *
      (endAt 0^v 4 * endAt 3^(v 2+v 3))) = tailAt (finalPop v k u) := by
  have E : tailAt (finalPop v k u) =
      basisTerm (v 4) 0 (k+u) (v 2+v 3+(v 1-k)+(v 0-u)) := by
    simp only [tailAt,finalPop,coordinate,basisTerm,end_pow,← point_add,Prod.mk_add_mk,zero_add]
  rw [E,basisTerm]
  simp only [pow_add,pow_zero]
  ring

theorem split_terms (A : Series →+ ℚ) (P : Series) (t : Finset Leaf) (v : Shape) :
    A (P * ends t v) =
      ∑ k ∈ range (v 1+1), ∑ u ∈ range (v 0+1),
        (side t (v 1) k : ℚ) * ((v 1).choose k * (wide v u : ℚ) *
          A (tailAt (finalPop v k u) * P)) := by
  let R := endAt 0^v 4 * endAt 3^(v 2+v 3)
  have L : line8 = ((2:ℕ):Series) * endAt 2 + ((6:ℕ):Series) * endAt 3 := by simp [line8]
  have E : P * ends t v = gap t ^ v 1 * (line8 ^ v 0 * (R * P)) := by unfold ends R; ring
  rw [E,gap,expand_bin]
  refine sum_congr rfl fun k _ => ?_
  rw [show endAt 2^k * endAt 3^(v 1-k) * (line8 ^ v 0 * (R * P)) =
    line8^v 0 * (endAt 2^k * endAt 3^(v 1-k) * (R * P)) by ring,
    L,expand_bin,mul_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [← final_eq]
  unfold side wide R
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,mul_assoc]
  ring

end Twin

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Keep the distinguished leaf and the other three in the same occupancy test.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
open Live (population Pop portion nextState)
open Invoice.Fast (Sheet)
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 960000
attribute [local instance 10] Classical.propDecidable

namespace Twin
variable {q U : ℕ} {a b : Marks q} {s t : Bool}

open Live.ScoredOpening (Shape depth)
open Live.ScoredOpening.Collect
open Live.ScoredOpening.Collect.Terms
open Matched (toss tailAt)
open Live (traffic)
local notation "hitMark" => Live.ScoredOpening.Collect.leaf
local notation "XMark" => Live.ScoredOpening.Collect.U


theorem picked_eq {r n : ℕ} (T : Finset Leaf) (h : T.card = r)
    (hr : r = 1 ∨ r = 2) (hn : n ≤ 6) (i : Bool) :
    (∑ R ∈ T.powerset, sign i R.card * (((r-R.card:ℕ)^n:ℕ):ℚ)) =
      (hits r n i : ℚ) := by
  rw [sum_powerset_apply_card (x := T)
    (fun s => sign i s * (((r-s:ℕ)^n:ℕ):ℚ)),h,
    ← (hits_eq r n (by tauto) (by omega) i).1]
  simp only [openings,Nat.cast_pow,nsmul_eq_mul,mul_assoc]

def fourHits (n k : ℕ) (b : Bool) :=
  let full := if k = 0 then 0 else [0,0,0,6,36,150,540].getD (n-k) 0
  if b then full else 3^(n-k) - full

set_option maxHeartbeats 3200000 in
theorem four_checked : ∀ n k : Fin 7, ∀ b : Bool, k.val ≤ n.val →
    (∑ T ∈ four.powerset, sign b T.card * (side T n.val k.val : ℚ)) =
     (fourHits n.val k.val b : ℚ) := by
  decide +kernel

theorem four_eq {n k : ℕ} (h : n ≤ 6) (hk : k ≤ n) (b : Bool) :
    (∑ T ∈ four.powerset, sign b T.card * (side T n k : ℚ)) =
     (fourHits n k b : ℚ) :=
  four_checked ⟨n,by omega⟩ ⟨k,by omega⟩ b hk

end Twin

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Evaluate the three occupancy filters before applying the table bound.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
open Live (population Pop portion nextState)
open Invoice.Fast (Sheet)
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 960000
attribute [local instance 10] Classical.propDecidable

namespace Twin
variable {q U : ℕ} {a b : Marks q} {s t : Bool}

open Live.ScoredOpening (Shape depth)
open Live.ScoredOpening.Collect
open Live.ScoredOpening.Collect.Terms
open Matched (toss tailAt)
open Live (traffic)
local notation "hitMark" => Live.ScoredOpening.Collect.leaf
local notation "XMark" => Live.ScoredOpening.Collect.U


def count (i j l : Bool) (v : Shape) (k u : ℕ) :=
  hits 1 (v 3) i * hits 2 (v 2) j * fourHits (v 1) k l * (v 1).choose k * wide v u

theorem separate (i j l : Bool) (A : Series →+ ℚ) (P : Series)
    (v : Shape) (e : size v ≤ 6) :
    signed i j l A P v =
      (hits 1 (v 3) i : ℚ) * (hits 2 (v 2) j : ℚ) *
      ∑ t ∈ four.powerset, sign l t.card * A (P * ends t v) := by
  rw [size_eq] at e
  rw [← picked_eq Live.ScoredOpening.Collect.one (by decide)
        (Or.inl rfl) (by omega) i,← picked_eq two (by decide) (Or.inr rfl) (by omega) j]
  unfold signed picks
  rw [sum_mul_sum, sum_mul]
  simp only [sum_mul,Nat.cast_mul]
  simp only [mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem signed_eq (i j l : Bool) (A : Series →+ ℚ) (P : Series)
    (v : Shape) (e : size v ≤ 6) :
    signed i j l A P v =
      ∑ k ∈ range (v 1+1), ∑ u ∈ range (v 0+1),
        (count i j l v k u : ℚ) * A (tailAt (finalPop v k u) * P) := by
  rw [separate _ _ _ _ _ _ e]
  rw [size_eq] at e
  simp only [split_terms,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun k hk => ?_
  rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  have K : k ≤ v 1 := Nat.le_of_lt_succ (mem_range.mp hk)
  simp only [count,Nat.cast_mul,← four_eq (by omega : v 1 ≤ 6) K l,mul_sum,sum_mul]
  exact sum_congr rfl fun _ _ => by ring

end Twin

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Average the inactive populations, then the active eight-label block.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
open Live (population Pop portion nextState)
open Invoice.Fast (Sheet)
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 960000
attribute [local instance 10] Classical.propDecidable

namespace Matched
variable {q U : ℕ} {a b : Marks q} {s t : Bool}

open Live.ScoredOpening.Collect

open Live.ScoredOpening.Collect.Terms
open Live.ScoredOpening (Shape)
open Live.High
open Live (addClass traffic)

theorem toss_low : toss (traffic 1 2) = Live.ScoredOpening.Collect.low := by
  rw [toss,Fin.sum_univ_four]
  change ((0:ℕ):Series) * _ + ((1:ℕ):Series) * _ + ((1:ℕ):Series) * _ + ((14:ℕ):Series) * _ = _
  simp [Live.ScoredOpening.Collect.low]

theorem toss_far : toss (traffic 1 3) = Live.ScoredOpening.Collect.far := by
  rw [toss,Fin.sum_univ_four]
  change ((0:ℕ):Series) * _ + ((0:ℕ):Series) * _ + ((2:ℕ):Series) * _ + ((14:ℕ):Series) * _ = _
  simp [Live.ScoredOpening.Collect.far,two_mul]

theorem toss_wide : toss (traffic 2 3) = broad := by
  rw [toss,Fin.sum_univ_four]
  change ((0:ℕ):Series) * _ + ((0:ℕ):Series) * _ + ((1:ℕ):Series) * _ + ((7:ℕ):Series) * _ = _
  simp [broad]

theorem rear {A : Series →+ ℚ} {V : Up.Table} {c : ℚ} (hc : 0 ≤ c)
    (base : covers A 1 V c) (h d : ℕ) :
    covers A (quiet h d) (Up.back 1 V h d) (c * 16^(h+d)) := by
  have K := advance (traffic 1 2) (by decide : 0 < 16) hc base h
  have L := advance (traffic 1 3) (by decide : 0 < 16) (by positivity) K d
  rw [toss_low,toss_far,mul_one,mul_comm _ (Live.ScoredOpening.Collect.low ^ h),
    mul_assoc c,← pow_add,Nat.cast_ofNat] at L
  exact L

def folded (V : Up.Table) (h d a m : ℕ) :=
  Up.draws (traffic 2 3) 8 (Up.back 1 V h d) m a 0 0

def ending (a o : ℕ) : Pop := a • unitAt 0 + o • unitAt 3

theorem ended (a o : ℕ) : endAt 0 ^ a * endAt 3 ^ o = tailAt (ending a o) := by
  rw [end_pow,end_pow,← point_add]
  simp [tailAt,ending]

theorem rest {A : Series →+ ℚ} {V : Up.Table} {c : ℚ} (hc : 0 ≤ c) (base : covers A 1 V c)
    (h d : ℕ) (v : Shape) :
    A (quiet h d * Terms.finish v) ≤
      c * 16^(h+d) * 8^(v 0) * (folded V h d (v 4) (v 0) : ℚ) := by
  have L := advance (traffic 2 3) (by decide : 0 < 8) (by positivity) (rear hc base h d) (v 0)
    (ending (v 4) (v 1 + v 2 + v 3))
  rw [toss_wide,← ended,Nat.cast_ofNat] at L
  refine le_trans (le_of_eq ?_) (L.trans_eq ?_)
  · unfold Terms.finish
    congr 1
    ring
  · simp [ending,unitAt,folded]

end Matched

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Represent a finite nonnegative sum by its two marked coordinates.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
open Live (population Pop portion nextState)
open Invoice.Fast (Sheet)
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 960000
attribute [local instance 10] Classical.propDecidable

namespace Matched
variable {q U : ℕ} {a b : Marks q} {s t : Bool}

open Live.High
open Ranked (Point Poly)

abbrev Probe := Point → ℕ
abbrev Calculation := Probe → ℕ
def Represents (g : Calculation) :=
  ∃ P : Poly, Ranked.Fits 6 P ∧ ∀ f, g f = Ranked.coeff P f

variable {g j : Calculation}

theorem atom (p : Point) (u : p.1 ≤ 6) (v : p.2 ≤ 6) :
    Represents (fun f => f p) := by
  refine ⟨[(p,1)],?_,fun f => by simp [Ranked.coeff]⟩
  intro a ha
  obtain rfl : a = (p,1) := List.mem_singleton.mp ha
  exact ⟨u,v⟩

theorem joinSum (a : Represents g) (b : Represents j) :
    Represents (fun f => g f + j f) := by
  obtain ⟨P,hP,eP⟩ := a
  obtain ⟨Q,hQ,eQ⟩ := b
  refine ⟨P ++ Q,?_,fun f => by simp only [Ranked.coeff_append,eP,eQ]⟩
  intro w hw
  exact (List.mem_append.mp hw).elim (hP w) (hQ w)

theorem scaleCalc (c : ℕ) (a : Represents g) :
    Represents (fun f => c * g f) := by
  obtain ⟨P,hP,eP⟩ := a
  refine ⟨Ranked.translated c (0,0) P,?_,fun f => ?_⟩
  · intro w hw
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hw
    simpa [Ranked.offset] using hP z hz
  · simp [Ranked.coeff_shift,eP,Ranked.offset]

theorem loopCalc (n : ℕ) {u : ℕ → Calculation}
    (h : ∀ i, i < n → Represents (u i)) :
    Represents (fun f => Up.plus n (fun i => u i f)) := by
  induction n with
  | zero => exact ⟨[],by simp [Ranked.Fits],fun _ => rfl⟩
  | succ n ih =>
    exact joinSum (ih (fun i l => h i (by omega))) (h n (by omega))

theorem boolCalc {u : Bool → Calculation} (h : ∀ i, Represents (u i)) :
    Represents (fun f => u false f + u true f) :=
  joinSum (h false) (h true)

end Matched

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Read all 49 coefficients after the high digit certifies the mass bound.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
open Live (population Pop portion nextState)
open Invoice.Fast (Sheet)
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 960000
attribute [local instance 10] Classical.propDecidable

namespace Matched
variable {q U : ℕ} {a b : Marks q} {s t : Bool}

open Live.High
open Ranked (Point Poly)

def width : ℕ := 2^104
def flagged (p : Point) := width^49 + width^(Ranked.index p)
def detect (w : ℕ) (f : Probe) := Up.plus 49 fun i =>
  Up.term (Ranked.digit width (w % width^49) i) (f (i%7,i/7))

theorem flagged_eq (P : Poly) :
    Ranked.coeff P flagged = Ranked.packed width P + width^49 * Ranked.total P := by
  induction P with
  | nil => simp [Ranked.total,Ranked.coeff,Ranked.packed]
  | cons a P ih =>
    simp only [Ranked.total,Ranked.packed,Ranked.coeff,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih,flagged]
    ring

theorem packed_limit {P : Poly} (h : Ranked.Fits 6 P) :
    Ranked.packed width P ≤ width^48 * Ranked.total P := by
  induction P with
  | nil => simp [Ranked.total,Ranked.coeff,Ranked.packed]
  | cons a P ih =>
    have H := h a (by simp)
    specialize ih fun x hx => h _ (List.mem_cons_of_mem _ hx)
    have J : Ranked.index a.1 ≤ 48 := by unfold Ranked.index; omega
    simp only [Ranked.total,Ranked.packed,Ranked.coeff,List.map_cons,List.sum_cons] at ih ⊢
    rw [mul_add,mul_comm (width^48) a.2]
    exact Nat.add_le_add (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (by decide : 0 < width) J)) ih

theorem exact_probe (P : Poly) (f : Probe) :
    Ranked.pay P (fun p => (f p:ℚ)) = (Ranked.coeff P f:ℚ) := by
  induction P with
  | nil => simp [Ranked.pay,Ranked.coeff]
  | cons a P ih =>
    simp only [Ranked.pay,Ranked.coeff,List.map_cons,List.sum_cons,Nat.cast_add,Nat.cast_mul] at ih ⊢
    rw [ih]

theorem detect_eq {g : Calculation} (rep : Represents g) {w : ℕ}
    (eq : g flagged = w) (cap : w < width^50) (f : Probe) : detect w f = g f := by
  obtain ⟨P,hP,eP⟩ := rep
  rw [eP,flagged_eq] at eq
  have B : 0 < width := by decide
  have A : Ranked.total P < width := by
    have H := (Nat.le_add_left (width^49 * Ranked.total P) (Ranked.packed width P)).trans_lt (eq.trans_lt cap)
    rw [pow_succ width 49] at H
    exact Nat.lt_of_mul_lt_mul_left H
  have D : w % width^49 = Ranked.packed width P := by
    rw [← eq,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt]
    rw [pow_succ width 48]
    exact lt_of_le_of_lt (packed_limit hP) (Nat.mul_lt_mul_of_pos_left A (by positivity))
  rw [eP,detect,Up.plus_eq]
  simp only [D,Ranked.unpack A,Up.term_eq]
  have L := Ranked.restore hP (fun p => (f p : ℚ))
  rw [exact_probe] at L
  simp only [Ranked.bonus] at L
  exact_mod_cast L

end Matched

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Bound each pair of active histograms with a common denominator.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
open Live (population Pop portion nextState)
open Invoice.Fast (Sheet)
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 960000
attribute [local instance 10] Classical.propDecidable

namespace Matched
variable {q U : ℕ} {a b : Marks q} {s t : Bool}

open Live.ScoredOpening.Collect

open Live.ScoredOpening.Collect.Terms
open Live.ScoredOpening (Shape)
open Live.High
open Live (addClass traffic)

def scaleFee (x y h d : ℕ) := (16:ℚ)^(h+d) / (512^(2+x+y) * (Fixed.two:ℚ))

def weight (U : ℕ) (s t i j l : Bool) (X Y R : Shape) :=
  Terms.multiplicity i j l R * income U s 1 (bits i j l) X * income U t 1 (bits i j l) Y *
    8^(R 0)

def charge (q U : ℕ) (s t : Bool) (Z : Sheet) (i j l : Bool) (X Y R : Shape) :=
  act (pairedFee q U s t Z (bits i j l)) (Live.ScoredOpening.Collect.Terms.stamp 0 0 X Y (size R))

def coeff (U : ℕ) (s t i j l : Bool) (X Y : Shape) :=
  rankFee U s (bits i j l) X * rankFee U t (bits i j l) Y / Fixed.two

theorem starting (q U : ℕ) (s t : Bool) (Z : Sheet) (i j l : Bool) (X Y R : Shape) :
    covers (charge q U s t Z i j l X Y R) 1 (table q Z) (coeff U s t i j l X Y) := by
  intro p
  rw [mul_one]
  change applyPrice _ (point _ * tailAt p) ≤ _
  rw [tailAt,← point_add,apply_point]
  simp only [Live.ScoredOpening.Collect.Terms.stamp,pairedFee,Prod.mk_add_mk,zero_add,add_zero,payAt,coeff,Fixed.val]
  exact le_of_eq (by ring)

theorem tariff (q U : ℕ) (s t : Bool) (Z : Sheet) (i j l : Bool)
    (X Y R : Shape) (h d : ℕ) (hX : size X ≤ 7) (hY : size Y ≤ 7) (hR : size R ≤ 7) :
    sharedWeight i j l R * charge q U s t Z i j l X Y R (quiet h d * Terms.finish R) ≤
      ↑(weight U s t i j l X Y R * folded (table q Z) h d (R 4) (R 0)) *
        scaleFee (size X) (size Y) h d := by
  have E : coeff U s t i j l X Y =
      (((income U s 1 (bits i j l) X : ℚ) / 512^(1 + size X)) *
       ((income U t 1 (bits i j l) Y : ℚ) / 512^(1 + size Y))) / Fixed.two := by
    unfold coeff rankFee
    rw [income_eq _ _ _ _ _ hX,income_eq _ _ _ _ _ hY]
  rw [multiplicity_eq _ _ _ _ hR]
  have C : 0 ≤ coeff U s t i j l X Y := by
    rw [E]
    exact div_nonneg (mul_nonneg (div_nonneg (Nat.cast_nonneg _) (by positivity))
      (div_nonneg (Nat.cast_nonneg _) (by positivity))) (Nat.cast_nonneg _)
  refine (mul_le_mul_of_nonneg_left (rest C (starting q U s t Z i j l X Y R) h d R)
    (Nat.cast_nonneg _)).trans_eq ?_
  rw [E]
  have D (a b k n e x y : ℕ) :
      (k:ℚ) * (((a:ℚ) / 512^(1+x) * ((b:ℚ) / 512^(1+y)) / Fixed.two)
        * 16^(h+d) * 8^e * (n:ℚ)) = ((k*a*b*8^e*n:ℕ):ℚ) * scaleFee x y h d := by
    simp only [scaleFee,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,pow_add]
    ring
  exact D _ _ _ _ _ _ _

end Matched

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Enumerate a rank profile using natural-number loops.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
open Live (population Pop portion nextState)
open Invoice.Fast (Sheet)
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 960000
attribute [local instance 10] Classical.propDecidable

namespace Matched
variable {q U : ℕ} {a b : Marks q} {s t : Bool}

open Live.ScoredOpening.Collect

open Live.ScoredOpening.Collect.Terms
open Live.ScoredOpening (Shape)
open Live.High
open Live (addClass traffic)

def scan5 (n : ℕ) (g : Shape → ℕ) :=
  Up.plus (n+1) fun a => Up.plus (n-a+1) fun b =>
    Up.plus (n-a-b+1) fun c => Up.plus (n-a-b-c+1) fun d =>
      ways n a b c d * g ![n-a-b-c-d,d,c,b,a]

def each (f : Bool → ℕ) := f false + f true

theorem scanRep (n : ℕ) {g : Shape → Calculation}
    (h : ∀ X, size X = n → Represents (g X)) :
    Represents (fun f => scan5 n (fun X => g X f)) := by
  unfold scan5
  refine loopCalc _ fun a ha => loopCalc _ fun b hb => loopCalc _ fun c hc =>
    loopCalc _ fun d hd => scaleCalc _ (h _ ?_)
  rw [size_eq]
  change a + b + c + d + (n-a-b-c-d) = n
  omega

theorem scanBound (n : ℕ) {u : Shape → ℚ} {g : Shape → ℕ} {r : ℚ}
    (h : ∀ X, size X = n → u X ≤ (g X:ℚ) * r) :
    enumerate n u ≤ (scan5 n g:ℚ) * r := by
  refine (enum_le n h).trans_eq ?_
  simp only [enumerate,scan5,Up.plus_eq,Nat.cast_sum,Nat.cast_mul,sum_mul,mul_assoc]

theorem eachBound {u : Bool → ℚ} {g : Bool → ℕ} {r : ℚ}
    (h : ∀ b, u b ≤ (g b : ℚ) * r) : (∑ b, u b) ≤ (each g:ℚ) * r := by
  simpa only [Fintype.sum_bool,each,Nat.cast_add,add_mul,add_comm] using add_le_add (h true) (h false)

theorem eachRep {u : Bool → Calculation} (h : ∀ i, Represents (u i)) :
    Represents (fun f => each (fun i => u i f)) :=
  joinSum (h false) (h true)

end Matched

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Use one first-round price and carry the two passive populations separately.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
open Live (population Pop portion nextState)
open Invoice.Fast (Sheet)
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 960000
attribute [local instance 10] Classical.propDecidable

namespace Twin
variable {q U : ℕ} {a b : Marks q} {s t : Bool}

open Live.ScoredOpening (Shape depth)
open Live.ScoredOpening.Collect
open Live.ScoredOpening.Collect.Terms
open Matched (toss tailAt)
open Live (traffic)
local notation "hitMark" => Live.ScoredOpening.Collect.leaf
local notation "XMark" => Live.ScoredOpening.Collect.U


open Live.High
open Matched (income income_eq covers scaleFee)

def coeff (s t : Bool) (m : Finset ℕ) (X Y : Shape) :=
  rankFee 64 s m X * rankFee 64 t m Y / Fixed.two

theorem starting (s t : Bool) (W : Table) (m : Finset ℕ) (X Y : Shape) :
    covers (offer (pairedFee s t W m) X Y) 1 W (coeff s t m X Y) := by
  intro p
  rw [mul_one]
  change applyPrice _ (point _ * tailAt p) ≤ _
  rw [tailAt,← point_add,apply_point]
  simp only [Live.ScoredOpening.Collect.Terms.stamp,pairedFee,Prod.mk_add_mk,zero_add,add_zero,suffix,coeff,Fixed.val]
  exact le_of_eq (by ring)

def cost (m : Finset ℕ) (v : Shape) := income 16 false 0 m v

theorem first_cost (s : Bool) (m : Finset ℕ) (v : Shape) (e : size v ≤ 7) :
    rankFee 64 s m v = (cost m v : ℚ) / 512^(1 + size v) := by
  have HC : Live.Head.cap 64 s 0 = Live.Head.cap 16 false 0 := by
    funext j
    simp only [Live.Head.cap,CDF.size,Fin.val_zero,if_true]
  have E : packedPrice 64 s 0 m v = packedPrice 16 false 0 m v := by
    simp only [packedPrice,Live.Head.pay,HC,Live.Head.readAt,CDF.grid,Fin.val_zero,if_true]
  rw [rankFee,income_eq _ _ _ _ _ e]
  simp only [cost,income,fast_eq,E]

def endingPrice (W : Table) (h d : ℕ) : Matched.Probe :=
  fun p => Up.back 0 W h d p.1 0 p.2

theorem tariff (s t : Bool) (W : Table) (m : Finset ℕ) (X Y : Shape)
    (h d k u w : ℕ) (hX : size X ≤ 7) (hY : size Y ≤ 7) :
    (w:ℚ) * offer (pairedFee s t W m) X Y
        (tailAt (finalPop (X+Y) k u) * quiet h d) ≤
      ↑(w * cost m X * cost m Y * endingPrice W h d ((X+Y) 4,k+u)) *
        scaleFee (size X) (size Y) h d := by
  have E : coeff s t m X Y =
      (((cost m X : ℚ) / 512^(1 + size X)) *
       ((cost m Y : ℚ) / 512^(1 + size Y))) / Fixed.two := by
    rw [coeff,first_cost _ _ _ hX,first_cost _ _ _ hY]
  have C : 0 ≤ coeff s t m X Y := by
    rw [E]
    exact div_nonneg (mul_nonneg (div_nonneg (Nat.cast_nonneg _) (by positivity))
      (div_nonneg (Nat.cast_nonneg _) (by positivity))) (Nat.cast_nonneg _)
  refine (mul_le_mul_of_nonneg_left (rear C (starting s t W m X Y) h d (finalPop (X+Y) k u))
    (Nat.cast_nonneg _)).trans_eq ?_
  rw [E]
  have F (v : Shape) : finalPop v k u 0 = v 4 ∧ finalPop v k u 1 = 0 ∧
      finalPop v k u 2 = k+u := by
    simp [finalPop,coordinate,unitAt]
  rw [(F _).1,(F _).2.1,(F _).2.2]
  simp only [scaleFee,endingPrice,Nat.cast_mul,pow_add]
  ring

end Twin

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Sum the nonnegative contributions and bound both table coordinates.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
open Live (population Pop portion nextState)
open Invoice.Fast (Sheet)
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 960000
attribute [local instance 10] Classical.propDecidable

namespace Twin
variable {q U : ℕ} {a b : Marks q} {s t : Bool}

open Live.ScoredOpening (Shape depth)
open Live.ScoredOpening.Collect
open Live.ScoredOpening.Collect.Terms
open Matched (toss tailAt)
open Live (traffic)
local notation "hitMark" => Live.ScoredOpening.Collect.leaf
local notation "XMark" => Live.ScoredOpening.Collect.U


open Live.High
open Matched (scan5 each scaleFee Calculation Represents eachRep scanRep loopCalc scaleCalc
  eachBound scanBound)

def tariffs (x y : ℕ) : Calculation := fun f =>
  each fun i => each fun j => each fun l =>
    scan5 x fun X => scan5 y fun Y =>
      let v := X + Y
      Up.plus (v 1+1) fun k => Up.plus (v 0+1) fun u =>
        count i j l v k u * cost (bits i j l) X * cost (bits i j l) Y * f (v 4,k+u)

theorem tariffs_rep (x y : ℕ) (e : x+y ≤ 6) :
    Represents (tariffs x y) := by
  unfold tariffs
  refine eachRep fun i => eachRep fun j => eachRep fun l =>
    scanRep x fun X hx => scanRep y fun Y hy =>
      loopCalc _ fun k hk => loopCalc _ fun u hu => ?_
  have S : size (X+Y) ≤ 6 := by rw [plus_size,hx,hy]; exact e
  simp only [size_eq,Pi.add_apply] at S hk hu
  exact scaleCalc _ (Matched.atom ((X+Y) 4,k+u) (by simp only [Pi.add_apply]; omega) (by dsimp; omega))

theorem loopBound (n : ℕ) {u : ℕ → ℚ} {g : ℕ → ℕ} {r : ℚ}
    (h : ∀ i, i < n → u i ≤ (g i:ℚ) * r) :
    (∑ i ∈ range n, u i) ≤ (Up.plus n g:ℚ) * r := by
  rw [Up.plus_eq,Nat.cast_sum,sum_mul]
  exact sum_le_sum fun i hi => h i (mem_range.mp hi)

theorem all_bound (W : Table) (s t : Bool) (x y h d : ℕ) (e : x+y ≤ 6) :
    inverted (pairedFee s t W) (factors x y h d) ≤
      (tariffs x y (endingPrice W h d) : ℚ) * scaleFee x y h d := by
  simp only [inverted,sift,tariffs]
  refine eachBound fun i => eachBound fun j => eachBound fun l =>
    scanBound x fun X hx => scanBound y fun Y hy => ?_
  have S : size (X+Y) ≤ 6 := by rw [plus_size,hx,hy]; exact e
  rw [signed_eq _ _ _ _ _ _ S]
  refine loopBound _ fun k _ => loopBound _ fun u _ => ?_
  have E := tariff s t W (bits i j l) X Y h d k u (count i j l (X+Y) k u)
    (by omega) (by omega)
  rw [hx,hy] at E
  exact E

end Twin

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Aggregate the exact second-target rank weights before applying the suffix table.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
open Live (population Pop portion nextState)
open Invoice.Fast (Sheet)
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 960000
attribute [local instance 10] Classical.propDecidable

namespace Matched
variable {q U : ℕ} {a b : Marks q} {s t : Bool}

open Live.ScoredOpening.Collect

open Live.ScoredOpening.Collect.Terms
open Live.ScoredOpening (Shape)
open Live.High
open Live (addClass traffic)

def tariffs (U : ℕ) (s t : Bool) (x y z : ℕ) : Calculation := fun f =>
  each fun i => each fun j => each fun l =>
    scan5 x fun X => scan5 y fun Y => scan5 z fun Z =>
      let R := X + Y + Z
      weight U s t i j l X Y R * f (R 4,R 0)

def endingPrice (W : Up.Table) (h d : ℕ) : Probe :=
  fun p => folded W h d p.1 p.2

theorem tariffs_rep (U : ℕ) (s t : Bool) (x y z : ℕ) (e : x+y+z ≤ 6) :
    Represents (tariffs U s t x y z) := by
  unfold tariffs
  refine eachRep fun i => eachRep fun j => eachRep fun l =>
    scanRep x fun X hx => scanRep y fun Y hy => scanRep z fun Z hz => ?_
  have S : size (X+Y+Z) ≤ 6 := by rw [plus_size,plus_size,hx,hy,hz]; exact e
  simp only [size_eq,Pi.add_apply] at S
  exact scaleCalc _ (atom ((X+Y+Z) 4,(X+Y+Z) 0) (by dsimp; omega) (by dsimp; omega))

theorem all_bound (U : ℕ) (s t : Bool) (Z : Sheet) (x y z h d : ℕ) (e : x+y+z ≤ 6) :
    inverted (pairedFee q U s t Z) (factors x y z h d) ≤
      (tariffs U s t x y z (endingPrice (table q Z) h d) : ℚ) * scaleFee x y h d := by
  simp only [inverted,window_eq,window,tariffs]
  refine eachBound fun i => eachBound fun j => eachBound fun l =>
    scanBound x fun X hx => scanBound y fun Y hy => scanBound z fun V hz => ?_
  have S : size (X+Y+V) ≤ 7 := by rw [plus_size,plus_size,hx,hy,hz]; omega
  have E := tariff q U s t Z i j l X Y (X+Y+V) h d (by omega) (by omega) S
  rw [hx,hy] at E
  exact E

end Matched

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Reuse the opening score cache at zero bit separation to add every score bin.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
open Live (population Pop portion nextState)
open Invoice.Fast (Sheet)
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 160000
attribute [local instance 10] Classical.propDecidable

namespace Matched
variable {q U : ℕ} {a b : Marks q} {s t : Bool}

open Live.ScoredOpening.Collect

open Live.ScoredOpening.Collect.Terms
open Live.ScoredOpening (Shape)
open Live.High
open Live (addClass traffic)
open Band (census cachedWord census_congr)

theorem cached_income (U : ℕ) (s : Bool) {r : Fin 15} (hr : r.val < 2)
    (m : Finset ℕ) (v : Shape) (e : size v ≤ 7) :
    cachedWord 0 U s r m v = income U s r m v := by
  rw [Band.cachedWord_eq _ _ _ _ _ _ e,Band.scoredWord_eq _ _ _ hr _ _ e]
  simp only [Band.poly,pow_zero,one_pow,one_mul,feeN,income]

theorem wide_income (U : ℕ) (s : Bool) (hu : U ≠ 16) (r : Fin 15)
    (m : Finset ℕ) (v : Shape) :
    income U s r m v = income 32 false r m v := by
  have HC : Live.Head.cap U s r = Live.Head.cap 32 false r := by
    funext j
    simp only [Live.Head.cap,CDF.size,if_neg hu,if_neg (by decide : (32:ℕ) ≠ 16)]
  have E : packedPrice U s r m v = packedPrice 32 false r m v := by
    simp only [packedPrice,Live.Head.pay,HC,Live.Head.readAt,CDF.grid,if_neg hu,
      if_neg (by decide : (32:ℕ) ≠ 16)]
  simp only [income,fast_eq,E]

theorem census_scan (n : ℕ) (g : Shape → ℕ) : census n g = scan5 n g := by
  simp only [Band.census_eq,enumerateN,scan5,Up.plus_eq]

def rates (U : ℕ) (s t : Bool) (x y z : ℕ) : Calculation := fun f =>
  each fun i => each fun j => each fun l =>
    census x fun X => census y fun Y => census z fun Z =>
      let R := X+Y+Z
      Up.term (Terms.multiplicity i j l R)
        (Nat.mul (cachedWord 0 U s 1 (bits i j l) X)
          (Nat.mul (cachedWord 0 U t 1 (bits i j l) Y)
            (Nat.mul (Nat.pow 8 (R 0)) (f (R 4,R 0)))))

theorem rates_eq (U : ℕ) (s t : Bool) (x y z : ℕ) (e : x+y+z ≤ 6) :
    rates U s t x y z = tariffs U s t x y z := by
  funext f
  simp only [rates,tariffs,← census_scan]
  apply congrArg each
  funext i
  apply congrArg each
  funext j
  apply congrArg each
  funext l
  refine census_congr _ fun X hX => census_congr _ fun Y hY =>
    census_congr _ fun Z hZ => ?_
  simp only [Up.term_eq,Nat.mul_eq,Nat.pow_eq,weight,
    cached_income U s (r:=1) (by decide) _ X (by omega),
    cached_income U t (r:=1) (by decide) _ Y (by omega),mul_assoc]

end Matched

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Exchange the two active classes and merge owner counts with a common rank book.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
open Live (population Pop portion nextState)
open Invoice.Fast (Sheet)
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 260000
attribute [local instance 10] Classical.propDecidable

namespace Matched
variable {q U : ℕ} {a b : Marks q} {s t : Bool}

open Live.ScoredOpening.Collect

open Live.ScoredOpening.Collect.Terms
open Live.ScoredOpening (Shape)
open Live.High
open Live (addClass traffic)
theorem any_wide_income (U : ℕ) (s : Bool) (hu : U ≠ 16) (r : Fin 15)
    (m : Finset ℕ) (v : Shape) :
    income U s r m v = income 32 false r m v := by
  have HC : Live.Head.cap U s r = Live.Head.cap 32 false r := by
    funext j
    simp only [Live.Head.cap,CDF.size,if_neg hu,if_neg (by decide : (32:ℕ) ≠ 16)]
  have E : packedPrice U s r m v = packedPrice 32 false r m v := by
    simp only [packedPrice,Live.Head.pay,HC,Live.Head.readAt,CDF.grid,if_neg hu,
      if_neg (by decide : (32:ℕ) ≠ 16)]
  simp only [income,fast_eq,E]

theorem scan_sum (n : ℕ) (s : Finset ℕ) (f : Shape → ℕ → ℕ) :
    scan5 n (fun v => ∑ i ∈ s, f v i) = ∑ i ∈ s, scan5 n (fun v => f v i) := by
  induction s using Finset.induction_on with
  | empty => simp [scan5,Up.plus_eq]
  | @insert a s ha ih =>
    simp only [sum_insert ha,← ih]
    simp only [scan5,Up.plus_eq,mul_add,sum_add_distrib]

theorem scan_mul (n d : ℕ) (f : Shape → ℕ) :
    scan5 n (fun v => d * f v) = d * scan5 n f := by
  simp only [scan5,Up.plus_eq,mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
    sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem swap_scan (x y : ℕ) (f : Shape → Shape → ℕ) :
    scan5 x (fun u => scan5 y (f u)) = scan5 y (fun v => scan5 x (fun u => f u v)) := by
  have E (g : Shape → ℕ) :
      scan5 y g = ∑ a ∈ range (y+1), ∑ b ∈ range (y-a+1),
        ∑ c ∈ range (y-a-b+1), ∑ d ∈ range (y-a-b-c+1),
          ways y a b c d * g ![y-a-b-c-d,d,c,b,a] := by simp only [scan5,Up.plus_eq]
  conv_lhs => arg 2; ext; rw [E]
  conv_rhs => rw [E]
  simp only [scan_sum,scan_mul]

theorem swap (U : ℕ) (s t : Bool) (x y z : ℕ) :
    tariffs U s t x y z = tariffs U t s y x z := by
  funext f
  unfold tariffs
  refine congrArg each (funext fun i => congrArg each (funext fun j =>
    congrArg each (funext fun l => ?_)))
  rw [swap_scan]
  refine congrArg (scan5 _) (funext fun Y => congrArg (scan5 _) (funext fun X =>
    congrArg (scan5 _) (funext fun Z => ?_)))
  dsimp only [weight]
  rw [add_comm X Y,mul_right_comm (Terms.multiplicity _ _ _ _) (income U s _ _ _) (income U t _ _ _)]

theorem wide (U : ℕ) (s t : Bool) (x y z : ℕ) (h : U ≠ 16) :
    tariffs U s t x y z = tariffs 32 false false x y z := by
  funext f
  simp only [tariffs,weight,any_wide_income U s h,any_wide_income U t h]

end Matched

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Reuse the certified first-round census and exchange the two populations.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
open Live (population Pop portion nextState)
open Invoice.Fast (Sheet)
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 960000
attribute [local instance 10] Classical.propDecidable

namespace Twin
variable {q U : ℕ} {a b : Marks q} {s t : Bool}

open Live.ScoredOpening (Shape depth)
open Live.ScoredOpening.Collect
open Live.ScoredOpening.Collect.Terms
open Matched (toss tailAt)
open Live (traffic)
local notation "hitMark" => Live.ScoredOpening.Collect.leaf
local notation "XMark" => Live.ScoredOpening.Collect.U


open Live.High
open Matched (scan5 each Calculation census_scan cached_income swap_scan)
open Band (census cachedWord census_congr)

def firstRates (x y _z : ℕ) : Calculation := fun f =>
  each fun i => each fun j => each fun l =>
    census x fun X => census y fun Y =>
      let v := X + Y
      Up.plus (v 1+1) fun k => Up.plus (v 0+1) fun u =>
        Up.term (count i j l v k u)
          (Nat.mul (cachedWord 0 16 false 0 (bits i j l) X)
            (Nat.mul (cachedWord 0 16 false 0 (bits i j l) Y) (f (v 4,k+u))))

theorem rates_eq (x y : ℕ) (e : x+y ≤ 6) :
    firstRates x y 0 = tariffs x y := by
  funext f
  simp only [firstRates,tariffs,← census_scan]
  refine congrArg each (funext fun i => congrArg each (funext fun j =>
    congrArg each (funext fun l => ?_)))
  refine census_congr _ fun X hX => census_congr _ fun Y hY => ?_
  simp only [Up.term_eq,Nat.mul_eq,cost,
    cached_income 16 false (r:=0) (by decide) _ X (by omega),
    cached_income 16 false (r:=0) (by decide) _ Y (by omega),mul_assoc]

theorem swap (x y : ℕ) : tariffs x y = tariffs y x := by
  funext f
  unfold tariffs
  refine congrArg each (funext fun i => congrArg each (funext fun j =>
    congrArg each (funext fun l => ?_)))
  rw [swap_scan]
  refine congrArg (scan5 _) (funext fun Y => congrArg (scan5 _) (funext fun X => ?_))
  rw [add_comm X Y]
  exact congrArg (Up.plus _) (funext fun k => congrArg (Up.plus _) (funext fun u => by ring))

end Twin

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Check all nine small first-round products against the exact calculation.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
open Live (population Pop portion nextState)
open Invoice.Fast (Sheet)
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 960000
attribute [local instance 10] Classical.propDecidable

namespace Twin
variable {q U : ℕ} {a b : Marks q} {s t : Bool}

open Matched (flagged width)

set_option maxHeartbeats 3200000
set_option maxRecDepth 32000

def codeFF (x y z : ℕ) : ℕ :=
  match x, y, z with
  | 1, 1, 0 => 0x5b6d89d2300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008fd004000000000000000000f4b42c32000000000000000004c194a0ed
  | 1, 2, 0 => 0x28fc307486db1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030e82baa0c0000000000000016517ad132dc000000000000006887562f356200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d061d13d000000000000000068743dfb60300000000000000712ca77fcb570000000000000198f85c9fc63d
  | 1, 3, 0 => 0xa1640f17dcb74e5b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002f9f9555d498600000000000106c2de68370f96000000000004af87294701264500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001d464aacbbab2000000000000b49a737a13c23b00000000000ae1f435b4a16a8f00000000002632838a375cbcd900000000000000000000000000000000000000000000000000000000000000000036f3e23604e00000000000001bff12330b73ee000000000002fd97806c80bedb00000000001ad9b73e460c17b300000000004bec5fb9ff75db49
  | 1, 4, 0 => 0x1f129fb40fa9ea1e2b210000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001cf63f922ce8cc9800000000092ea2bd750dc488d8000000002984d6bbd25d83d03400000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c1594c0f549cd6c0000000009ffe113283d0e91ea000000009445aba95d435887c2000000020a8df32cb6c49effb60000000000000000000000000000000000000000000000000000000000000007aae9a4e1a5e36800000000037881950e86278df8000000005781cd0fb505aa449400000002f06baff33de2ffe2cc0000000851568c4d478d34168c000000000000000000000000000000000000009dde29ebb6519800000000005bcb0de079a4c2cd000000000d425283cc49ecc29200000000c2f7b345674479e7a000000004b8ac8b25409a5046ff0000000b10d87f2f66abdf69cd
  | 1, 5, 0 => 0x55693c0043d9bedd03699a300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f00a26c6342048369a0000004925347f7acd22d3e32a000001491e5aa053281f92a64b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000137beff4cc845ab8f3c0000006bcb83ab447fe844ec520000062a49ead45e3d12f8ca0a0000160a3045fbb470cf1b299e000000000000000000000000000000000000000000000000000000000000856e06195ce008a96c0000003a26461e7b76dca7a16400000593e1beab0744bc64495600002f9cc09d1c0b9780260192000088f849a6c66f24a4563e960000000000000000000000000000000000182f5a52428e555e460000000d160fc4f5ef38d00713000001c8050571b51a747850da0000195923515f9741565f4e2800009bd3bc320427db06a78021000171f499d6a245fab47442f70000000001861db3951e1da6d000000001043db133cb3f44ab280000002f4fac20d41d42464342000003c12f3c392b9e9aec6f4e000025d910478083f0d1d696b10000b75cd6094d55e3a28bf7b300016fdd5fa53c89a5c3e23bb1
  | 2, 2, 0 => 0x11f0e717299ab5237000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010a1c8e740ac2400000000000209197ce09d0bc8000000000008f05586a4c76dc400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008dbb0db0d06e0000000000001aaba4ba2dde28c0000000000143f8d312ce826940000000000453bc817b54d805c0000000000000000000000000000000000000000000000000000000000000000012df13c45224000000000000049380554b665a4000000000005f0d0ca0cc940fe00000000002ef1a7f420b47200000000000083a896ac0e6c6149
  | 2, 3, 0 => 0x44c6291dded25f7f5d210000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010320a71dae0ff3920000000017f71815db83376294000000006666a4d44f9652a5ea0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e44b3b6537c890ce0000000022a4829cae19cb94cd000000016ef16c305838aa4f0b00000004c03bc3519f815bdff1000000000000000000000000000000000000000000000000000000000000003d1b3b02347fd848000000000d290f17996464d3b000000000f39b7a6f1c990981be00000006cea40ba0364ccbb976000000126c5c4addcecbe6fa2d00000000000000000000000000000000000004fa02361aaa258000000000016bea30a6a4d313c3000000002693a10625858167fa00000001dba2cb8e311cfdf9490000000a40e6034ca2476d388a000000177382f39feb98405811
  | 2, 4, 0 => 0xcd947395f8857c3587a9d9700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009d964ac9ea8600901c8000000d663f18a0bd3406a85500000038ac398c03142ff4ea8680000000000000000000000000000000000000000000000000000000000000000000000000000000000000c2c6f69ccfd0ee9e724000001b76afd8ae7a0ae6954a000001158759106fee596d405d0000039352cd64b3948d113216800000000000000000000000000000000000000000000000000000000000526a285bd8c287ac9280000010aa5dc8a6a86e0dea58400001254f78b5b85af2244e35c00007e13a177e41a596cfc9098000152a5535a0c8776802b626a0000000000000000000000000000000000e77378d1a32dcbefe80000003dee24125b62a1189a4a000006312b84f082388f5489a8000048f1aed751e2ac9f28b1ec000183e3e97952190fc3f01b4a00036c33412e5faa20372ce39a000000000e4bf79f407ed4a4e000000004d77a59e3a2d6894c86000000a4f0e0921bd6a7c3dde100000b041a90ca6db3db490be40000627909f47ae995b5b17d130001af5200a0fe02b44b269c200003477b6f5747f1d3a8f60d09
  | 3, 3, 0 => 0x1017cb2fb0c2af88e38b30ff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fc53ac08548f600d8890000011a26afe89dee0b254fc2000004942e4c43acb5413df749000000000000000000000000000000000000000000000000000000000000000000000000000000000000136373f896392ff045960000027595ae6a27f60355d296000016ac59fa3abf1ceab3e032000048dd4c56bae2f9e72966e20000000000000000000000000000000000000000000000000000000000083bdd0482704548cb910000018858dec5e95b3afd0c56000019158a6cb8b3d8ba8c7eea0000a272e8a330c80ecc49fe660001a9d537105fdd14f1fc5fcb000000000000000000000000000000000165f55b4c407ab391e00000005b0383a4d51d485f75a8000008a6eac830ed046661ec5a000060a907fa10145267c3110e0001ebedf67ff6e50a71759ed800044135be50fc33fc9131c34a0000000014ff85f75dd6f1f10000000006e96a485ca0acd2f206000000e54046f9e20809f2e58a00000ecf63c7af74f63343058600007f2e4ca34d5e74f9a3add800021aa9019c74463f41ae1e28000408a93565fc2f2212befc01
  | _, _, _ => 0

theorem checkFF110 : firstRates 1 1 0 flagged = codeFF 1 1 0 ∧ codeFF 1 1 0 < width^50 := by
  decide +kernel

theorem checkFF120 : firstRates 1 2 0 flagged = codeFF 1 2 0 ∧ codeFF 1 2 0 < width^50 := by
  decide +kernel

theorem checkFF130 : firstRates 1 3 0 flagged = codeFF 1 3 0 ∧ codeFF 1 3 0 < width^50 := by
  decide +kernel

theorem checkFF140 : firstRates 1 4 0 flagged = codeFF 1 4 0 ∧ codeFF 1 4 0 < width^50 := by
  decide +kernel

theorem checkFF150 : firstRates 1 5 0 flagged = codeFF 1 5 0 ∧ codeFF 1 5 0 < width^50 := by
  decide +kernel

theorem checkFF220 : firstRates 2 2 0 flagged = codeFF 2 2 0 ∧ codeFF 2 2 0 < width^50 := by
  decide +kernel

theorem checkFF230 : firstRates 2 3 0 flagged = codeFF 2 3 0 ∧ codeFF 2 3 0 < width^50 := by
  decide +kernel

theorem checkFF240 : firstRates 2 4 0 flagged = codeFF 2 4 0 ∧ codeFF 2 4 0 < width^50 := by
  decide +kernel

theorem checkFF330 : firstRates 3 3 0 flagged = codeFF 3 3 0 ∧ codeFF 3 3 0 < width^50 := by
  decide +kernel

theorem proofFF (x y z : ℕ) (hx : 0 < x) (hy : 0 < y) (o : x ≤ y) (hz : z = 0) (e : x+y+z ≤ 6) :
    firstRates x y z flagged = codeFF x y z ∧ codeFF x y z < width^50 := by
  obtain rfl | rfl | rfl : x = 1 ∨ x = 2 ∨ x = 3 := by omega
  · obtain rfl | rfl | rfl | rfl | rfl : y = 1 ∨ y = 2 ∨ y = 3 ∨ y = 4 ∨ y = 5 := by omega
    · obtain rfl : z = 0 := by omega
      exact checkFF110
    · obtain rfl : z = 0 := by omega
      exact checkFF120
    · obtain rfl : z = 0 := by omega
      exact checkFF130
    · obtain rfl : z = 0 := by omega
      exact checkFF140
    · obtain rfl : z = 0 := by omega
      exact checkFF150
  · obtain rfl | rfl | rfl : y = 2 ∨ y = 3 ∨ y = 4 := by omega
    · obtain rfl : z = 0 := by omega
      exact checkFF220
    · obtain rfl : z = 0 := by omega
      exact checkFF230
    · obtain rfl : z = 0 := by omega
      exact checkFF240
  · obtain rfl : y = 3 := by omega
    obtain rfl : z = 0 := by omega
    exact checkFF330

end Twin

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Combine the packed histogram with the remaining population prices.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
open Live (population Pop portion nextState)
open Invoice.Fast (Sheet)
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 960000
attribute [local instance 10] Classical.propDecidable

namespace Matched
variable {q U : ℕ} {a b : Marks q} {s t : Bool}

open Live.High
abbrev Words := ℕ → Bool → Bool → ℕ → ℕ → ℕ → ℕ

def Verified (g : Words) := ∀ U s t x y z, 0 < x → 0 < y → x+y+z ≤ 6 →
  tariffs U s t x y z flagged = g U s t x y z ∧ g U s t x y z < width^50

def denom (x y z : ℕ) := 16^(x+y+z) * 512^(2+x+y)

def small (g : Words) (U : ℕ) (s t : Bool) (Z : Sheet) (x y z h d : ℕ) :=
  Fixed.crop (denom x y z)
    (detect (g U s t x y z) (endingPrice (table (x+y+z+h+d) Z) h d))

theorem reduce_scale (x y z h d n : ℕ) :
    (n:ℚ) * scaleFee x y h d / (16:ℚ)^(x+y+z+h+d) ≤
      Fixed.val Fixed.two (Fixed.crop (denom x y z) n) := by
  refine le_trans (le_of_eq ?_) (Fixed.rounded (k:=denom x y z) (by unfold denom; positivity) Fixed.two n)
  simp only [scaleFee,Fixed.val,denom,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,pow_add]
  have F : (0:ℚ) < Fixed.two := by exact_mod_cast Fixed.two_pos
  field_simp

theorem small_ok {g : Words} (ok : Verified g) (U : ℕ) (s t : Bool) (Z : Sheet)
    (x y z h d : ℕ) (hx : 0 < x) (hy : 0 < y) (e : x+y+z ≤ 6) (n : x+y+z+h+d = q) :
    Live.ScoredOpening.Collect.inverted (pairedFee q U s t Z) (factors x y z h d) / (16:ℚ)^q ≤
      Fixed.val Fixed.two (small g U s t Z x y z h d) := by
  subst q
  obtain ⟨eq,cap⟩ := ok U s t x y z hx hy e
  rw [small,detect_eq (tariffs_rep U s t x y z e) eq cap]
  exact (div_le_div_of_nonneg_right (all_bound U s t Z x y z h d e) (by positivity)).trans
    (reduce_scale _ _ _ _ _ _)

end Matched

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Select the first-round bound by the two active populations.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
open Live (population Pop portion nextState)
open Invoice.Fast (Sheet)
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 960000
attribute [local instance 10] Classical.propDecidable

namespace Twin
variable {q U : ℕ} {a b : Marks q} {s t : Bool}

open Matched (flagged width denom detect detect_eq reduce_scale)

abbrev Words := ℕ → ℕ → ℕ
def Verified (g : Words) := ∀ x y, 0 < x → 0 < y → x+y ≤ 6 →
  tariffs x y flagged = g x y ∧ g x y < width^50

def small (g : Words) (W : Table) (x y h d : ℕ) :=
  Fixed.crop (denom x y 0) (detect (g x y) (endingPrice W h d))

theorem small_ok {g : Words} (ok : Verified g) (W : Table) (s t : Bool)
    (x y h d : ℕ) (hx : 0 < x) (hy : 0 < y) (e : x+y ≤ 6) (n : x+y+h+d = q) :
    Live.ScoredOpening.Collect.inverted (pairedFee s t W) (factors x y h d) / (16:ℚ)^q ≤
      Fixed.val Fixed.two (small g W x y h d) := by
  subst q
  obtain ⟨eq,cap⟩ := ok x y hx hy e
  rw [small,detect_eq (tariffs_rep x y e) eq cap]
  exact (div_le_div_of_nonneg_right (all_bound W s t x y h d e) (by positivity)).trans
    (reduce_scale x y 0 h d _)

def billed (g : Words) (W : Table) (x y h d : ℕ) :=
  if x+y < 16 ∧ (x = 0 ∨ y = 0) then 0
  else if x+y ≤ 6 then small g W x y h d
  else if x+y ≤ 12 then cs W x y h d else generous W (x+y) h d

theorem billed_ok {g : Words} (ok : Verified g) (W : Table) (H : Supports q s t W)
    (h : relation 1 a b) (A : population a 1 = population b 0) (B : population b 1 = population a 0) :
    atTwo 0 (face 64 s) (face 64 t) (leaves 64 s t) a b False 0 0 ≤
      Fixed.val Fixed.two (billed g W (population a 0) (population b 0)
        (population a 2) (population a 3)) := by
  unfold billed
  split
  next v => exact none_ok W H h A B v.1 v.2
  split
  next e =>
    have E := Live.population_load a
    rw [Live.load,Fin.sum_univ_four] at E
    have X : 0 < population a 0 := by omega
    have Y : 0 < population b 0 := by omega
    have K := transfer W H h X Y (by omega)
    rw [product h A] at K
    exact K.trans (small_ok ok W s t _ _ _ _ X Y e (by omega))
  split
  · exact cs_ok W H h A B
  · exact generous_ok W H h A B

end Twin

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Dispatch the three population ranges of the common second-target calculation.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
open Live (population Pop portion nextState)
open Invoice.Fast (Sheet)
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 960000
attribute [local instance 10] Classical.propDecidable

namespace Matched
variable {q U : ℕ} {a b : Marks q} {s t : Bool}

def billed (g : Words) (U : ℕ) (s t : Bool) (Z : Sheet) (x y z h d : ℕ) :=
  if 0 < x ∧ 0 < y ∧ x+y+z ≤ 6 then small g U s t Z x y z h d
  else if x+y+z ≤ 12 then large U s t Z x y z h d else uncapped Z (x+y+z) h d

theorem billed_ok {g : Words} (ok : Verified g)
    (Z : Sheet) (H : standing q U Paired.start (Invoice.Fast.Card.main q Z).offer)
    (h : relation 1 a b) (s t : Bool) :
    atTwo 1 (leaf U s) (leaf U t) (walk U s t 6 Paired.start) a b False 0 0 ≤
      Fixed.val Fixed.two (billed g U s t Z (population a 0) (population b 0)
        (population a 1 - population b 0) (population a 2) (population a 3)) := by
  obtain ⟨hl,_,_,_⟩ := joined h
  have E := Live.population_load a
  rw [Live.load,Fin.sum_univ_four] at E
  unfold billed
  split
  next v =>
    obtain ⟨hx,hy,e⟩ := v
    exact (transfer Z H h hx hy (by omega) s t).trans
      (small_ok ok U s t Z _ _ _ _ _ hx hy e (by omega))
  split
  · exact large_ok Z H h s t
  · rw [add_assoc (population a 0),← hl]
    exact tail_ok Z H h s t

end Matched

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Check every small cell of the RR rank product.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
open Live (population Pop portion nextState)
open Invoice.Fast (Sheet)
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 960000
attribute [local instance 10] Classical.propDecidable

namespace Matched
variable {q U : ℕ} {a b : Marks q} {s t : Bool}

set_option maxHeartbeats 3200000
set_option maxRecDepth 32000

def codeRR (x y z : ℕ) : ℕ :=
  match x, y, z with
  | 1, 1, 0 => 0x1b6cbcd57000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000027290400000000000000000031c5514200000000000000000184df5311
  | 1, 1, 1 => 0x25eb677d8d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013948200000000000000000018e2a8a1000000000000000000c26fa9888000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002729040000000000000000004b92effb0000000000000000044d41364f0000000000000000139c0dc387
  | 1, 1, 2 => 0x38bb8763ad7000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009ca410000000000000000000c7154508000000000000000006137d4c44000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002729040000000000000000004b92effb0000000000000000044d41364f0000000000000000139c0dc387000000000000000000000000000000000000000000000000000000000000000000000000027290400000000000000000065608eb4000000000000000008ea29dda400000000000000004f981781bc000000000000000141cd28a0af
  | 1, 1, 3 => 0x54ce25942c1d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004e5208000000000000000000638aa28400000000000000000309bea622000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001d5ec300000000000000000038ae33fc40000000000000000339f0e8bb40000000000000000eb50a52a540000000000000000000000000000000000000000000000000000000000000000000000003abd860000000000000000009810d60e00000000000000000d5f3ecc760000000000000000776423429a0000000000000001e2b3bcf106800000000000000000000000000000000000000000000002729040000000000000000007f2e2d6d00000000000000000f5b9949100000000000000000cfd1616ebe00000000000000061b7f870a430000000000000011bca4ab0b33
  | 1, 1, 4 => 0x7a6cc9b1903c70000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000027290400000000000000000031c5514200000000000000000184df53110000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013948200000000000000000025c977fd80000000000000000226a09b27800000000000000009ce06e1c380000000000000000000000000000000000000000000000000000000000000000000000003abd860000000000000000009810d60e00000000000000000d5f3ecc760000000000000000776423429a0000000000000001e2b3bcf106800000000000000000000000000000000000000000000004e5208000000000000000000fe5c5ada00000000000000001eb732922000000000000000019fa2c2dd7c000000000000000c36ff0e14860000000000000023794956166600000000000000000000027290400000000000000000098fbcc26000000000000000017a18f78930000000000000001b0252fbeac0000000000000012447927e37500000000000000649dc8ede2ba00000000000000d20378dcd80f
  | 1, 2, 0 => 0x159a02d4d840d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000483c9e4000000000000000001559a18e4000000000000000008721f7c6a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000746eff2cc00000000000000028ba0c753d1000000000000002512120393010000000000000095375d9f8a6f
  | 1, 2, 1 => 0x1b77e4410cadbf0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000241e4f2000000000000000000aacd0c72000000000000000004390fbe350000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000082741dd660000000000000003614e4457e8800000000000002c19b19c678080000000000000a85b2a3a33378000000000000000000000000000000000000000000000000000000000000000000000746eff2cc00000000000000036ade08ff24000000000000004bfd7bdac678000000000000023dce2b95a6aa0000000000000686a2af3d4e45
  | 1, 2, 2 => 0x24310a21ea9b1350000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000120f279000000000000000000556686390000000000000000021c87df1a8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000065585e0b30000000000000002be661282f44000000000000022d52d1b82c040000000000000830d52d2509bc000000000000000000000000000000000000000000000000000000000000000000000bcab9d6cc00000000000000064c3fb17724000000000000008280c243767800000000000003cd30e1f946aa0000000000000bd05b264f1c4500000000000000000000000000000000000000000000746eff2cc00000000000000044a1b4aaa77000000000000007fbfeb843c0400000000000005c176d89183e40000000000002025acb3d28aa50000000000004a66eef21550b5
  | 1, 2, 3 => 0x2fe7e3c8041bcd9f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000090793c8000000000000000002ab3431c8000000000000000010e43ef8d4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000044bb569598000000000000001e612816cfa2000000000000017cec0b468e02000000000000058f68843c3cde000000000000000000000000000000000000000000000000000000000000000000000c3ae2cc190000000000000006e23903735b000000000000008ac306811cda00000000000004056eb245acff8000000000000cd38eb608afb3c0000000000000000000000000000000000000000000f6e31d032000000000000000a166e6041b2800000000000011ee9da2cfa060000000000000cd141100cf9d60000000000004acc98fe95edf7800000000000b5902108f36f0f800000000000000000746eff2cc000000000000000529588c55ca00000000000000c05960fff3a50000000000000bbec6a6bfc68a00000000000061ce96a19ca883000000000001b184af9084b56e000000000003136a82b93f2531
  | 1, 3, 0 => 0x5e4b8325cc553c8b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006c5aed60000000000000000020067255600000000000000000cab2f3a9f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002ca4bfc98a000000000000000d0a33d9d95f00000000000000afa1d34cb107000000000000029a28c81f1ffd0000000000000000000000000000000000000000000000000000000000000000000001edbe13929340000000000000b77ec0422d264000000000000f533eacae38ede000000000006bbde349b5804e40000000000126c66ef5e7edd31
  | 1, 3, 1 => 0x75f4155e442d001c900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000362d76b000000000000000001003392ab00000000000000000655979d4f80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001d180ebac50000000000000009ae56bdf1af800000000000007e29e68e458380000000000001d9b39d2f34fe8000000000000000000000000000000000000000000000000000000000000000000003c12b0661e9a000000000000176dac68690132000000000001e8e6f685de8b6f00000000000d986841d760d872000000000025ad69d3e4a15998800000000000000000000000000000000000000001edbe13929340000000000000e65446819ebf50000000000019ab277075e32ae000000000011aef731bd16869e00000000005b0da6fe7dee4aad0000000000c53981668d25944f
  | 1, 3, 2 => 0x953b52a40f551205fb000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b16bb58000000000000000008019c9558000000000000000032acbcea7c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011eedec86280000000000000066bc9c77b57c0000000000000524171bb1941c000000000000133296b276cff4000000000000000000000000000000000000000000000000000000000000000000003b2166edd44d00000000000018e1c3e4144c99000000000001fd5ee5702da7b780000000000e4084c645fad73900000000002900e4caa7b6a24c400000000000000000000000000000000000000004b80a102b33400000000000024be7d5aefbcf5000000000004095a57b3d04aae00000000002c52f0b87ba8d29e0000000000e96fb1d89cc641ad000000000203d98d00dea6874f0000000000000001edbe139293400000000000011529ccc11058600000000000268eadaf6d028a50000000000242907b4ecc43708000000000119a63cecf6a61203000000000489a82dc76c36e3fa0000000007d1b1deefb2daf7c7
  | 1, 4, 0 => 0x131fdb6670ce035c69bd00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000090793c8000000000000000002ab3431c8000000000000000010e43ef8d4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000059497f9314000000000000001a1467b3b2be000000000000015f43a699620e000000000000053451903e3ffa000000000000000000000000000000000000000000000000000000000000000000000b6c3336b06380000000000003f767764dfa9c00000000000051baaaea031db6000000000002303bc5facacd1e000000000005e41109ac6c85c3400000000000000000000000000000000000000000579aa08e5874cc00000000002544ca55e2a99e5700000000040c3e6f0377875f36000000002be31d42da5faea74600000000d6ba4fd2a4ebcf8f9f00000001c7773c5b6dd9be007f
  | 1, 4, 1 => 0x179cabaa4663006ba999f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000483c9e4000000000000000001559a18e4000000000000000008721f7c6a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000035ac53918a0000000000000011412f9b355f00000000000000e2c32481ed070000000000000355a7bef3fbfd000000000000000000000000000000000000000000000000000000000000000000000b4ab1948971c000000000000431ea87f1f04e00000000000056a6f5990f275b0000000000025f6d07ee9c014f00000000000680ef505ce28041a00000000000000000000000000000000000000000e29083b232726600000000006298fbf8991b432b800000000aa3453032e20be79b000000007297b554902a34b3a3000000023fd3a1ffa87bab9bcf80000004cac8b8e4ed00969c3f8000000000000579aa08e5874cc00000000002cda9eb315260f4a00000000061607a8179e9e465f000000005987bcf35532b1ae7800000002a3b7dfdfc335ae18210000000a7d174c253f1929fa4400000011a811ead0df0b558065
  | 1, 5, 0 => 0x36ae6089a523152ea3ad80b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b4978ba00000000000000000356013e3a0000000000000000151d4eb709000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000094cfd49fcc000000000000002b775780d492000000000000024970c054f8c200000000000008ac87f067bff6000000000000000000000000000000000000000000000000000000000000000000001c8e8008b8f8c0000000000009ea82a7c2f286000000000000cc52ab4907ca4700000000000578956ef2fb00cb00000000000eba2a982f0f4e682000000000000000000000000000000000000000023892f06d64bfce0000000000e9a7ed9a734813170000000018dcc68e2402d43c920000000109cb746934a6a11e660000000508bd5aec37229afd970000000a982809c35da8bde4fb0000000000000d66df3ce3aa154a4000000006883b790300d9d3f060000000df6b6bd536b661f5caf000000ca2d69bbc585a72e5f6c000005e18673d5f4bee5cdb95f000016c6baf45f1792f3e60886000025ed1e8cb9550a7bf3d661
  | 2, 2, 0 => 0xf3dd4c413faf4543000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000085405bc40000000000000000092896308800000000000000002c6099d7640000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ad8ecb0ed80000000000000036eb600e324400000000000001c3b6b2978e8400000000000005ba2331f986cc0000000000000000000000000000000000000000000000000000000000000000000015a3001d743a40000000000003e3504664e72840000000000037ab3b5872ecbe60000000000127e062bfb4ff74400000000002c2f6590ffa40bf1
  | 2, 2, 1 => 0x1204c87e4dde4795d5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000042a02de2000000000000000004944b1844000000000000000016304cebb200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000015c07c14b6c000000000000002c5213767d220000000000000176245d3603420000000000000498da6131df660000000000000000000000000000000000000000000000000000000000000000000025aa6cbfa79d200000000000069b848164ed942000000000005d6f952bc8135f30000000000210f05d2a70533a20000000000502d2a066afdb9f8800000000000000000000000000000000000000015a3001d743a40000000000004b61feab208035000000000005ce79c1b28fca120000000000336e050da2a943060000000000d9fe880a8e13300d00000000018c2c9cdd15f62abf
  | 2, 2, 2 => 0x15b101806b11df0a2ef0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000215016f10000000000000000024a258c2200000000000000000b182675d90000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f0a40e87b6000000000000001e973b72f091000000000000010536b0901fa1000000000000032a5194b37db3000000000000000000000000000000000000000000000000000000000000000000002895b2748a8e900000000000072bb37aafb3ca10000000000064dace0970d82f98000000000244eba204a8135d100000000005b7e2331dab0b6fc4000000000000000000000000000000000000000307becce61ba4000000000000a9b22a633d7c3500000000000d0e02ac9d819a12000000000074de5b32cd42d30600000000020839f6147271a40d0000000003f218759faf2a5ebf0000000000000015a3001d743a4000000000000588ef8eff28de60000000000089fec2df359694d000000000069e5134574b8f3340000000002b39051706382b37b00000000094a6b7a4f0f288b5a000000000dcc17efbdac23697f
  | 2, 3, 0 => 0x3e5b42aa85bbd2953fe500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c7e089a600000000000000000dbce148cc00000000000000004290e6c316000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000667cb474edc00000000000000b4e1259b0e190000000000000575401a086eb100000000000010fa3e12e7aadb00000000000000000000000000000000000000000000000000000000000000000000bda927ff30c92000000000001dd1158619d91b400000000001826585ff6c39f16000000000078e02c518bd14fac0000000001145e3741b8e27c9d00000000000000000000000000000000000000005bc0695034a505c000000000126b080506d9d63af000000001526c0181783c2d90600000000ac3c3d5888ca58b5620000000287f483ba70915f2d83000000045fc297c6fe80987fef
  | 2, 3, 1 => 0x484594d404a115903bbbb0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000063f044d3000000000000000006de70a4660000000000000000214873618b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003fbc62d4d6e0000000000000073bb27f49d0c80000000000003990d92e391588000000000000b16cc35c37f6d80000000000000000000000000000000000000000000000000000000000000000000c551487486249000000000001e9d4d6e12dacda00000000001907cf3ee718438b000000000084627d7d7723b5d60000000001341cbe098b96db4e8000000000000000000000000000000000000000eb895ca74b1ba2e0000000002e0b28d01030632d78000000034372651308cdeca8300000001b01687b5252458bcb100000006c67e6ebd2766579fc18000000c15d48d97ff70a22ef78000000000005bc0695034a505c000000000158fff2e51ebe164a000000001f3b63c9971cc2e16b0000000164d6c342fa9abb57480000000867060d9594d31416cd0000001a7bbd6792253bab94e00000002537032791ce8656c18d
  | 2, 4, 0 => 0xbdf0d377db7af19dd5425bb0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010a80b788000000000000000012512c6110000000000000000058c133aec8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000bf8cf29164c000000000000014e4c9b2f03100000000000000a08a4dac516200000000000001f176a8cd29250000000000000000000000000000000000000000000000000000000000000000000025a9b367fa4274000000000005a2afeeffee3b28000000000047b00542fe47b7d4000000000164a20a3d80b6bd1800000000032a8bace85ab12bae0000000000000000000000000000000000000002c0ffd178f95989400000000085770772f354fa1aa0000000092e354372a39582f1c000000049361ff3ba6ed5463740000001117f76cc06728d42a8a0000001dbc771d4094cd7c23b200000000000104783c50a800ca9a400000003b52d0e2cd2227e18660000005307fc81f1c5f9253c97000003984ad847548921865d740000151030d3b3baad0fe328bf00003eb6c1e4574a365635f7c6000056bb72ac327f0e62540921
  | 3, 3, 0 => 0xf738024414b54aac44d80c30000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012bd0ce790000000000000000149b51ed32000000000000000063d95a24a1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f70e08d0b2e00000000000001a311d8b139320000000000000c67653c444b6a000000000000260beb0845914600000000000000000000000000000000000000000000000000000000000000000003d91614b998d15000000000008c572707eae714400000000006917233f18d009e20000000001f06dcf201505af1400000000044607adfebf685257000000000000000000000000000000000000000465c172c5904dc04000000000cbc82f194c148e3e200000000d6d9f267313bdb85e40000000660cb88c5f701ed59e400000016b05ee682f5ee7c48b200000025ce239d1565f12d953a0000000000018513cbb325d581ba4000000055a29a13036f769dbe6000000748ff022eb3e8dcb0a1f000004da3489b3fc66baaf197400001ad81275c59b08787bd15f00004c7c871e2fc51750ec23760000661754ef3736f6afcfd0d1
  | _, _, _ => 0

theorem checkRR110 : rates 16 false false 1 1 0 flagged = codeRR 1 1 0 ∧ codeRR 1 1 0 < width^50 := by
  decide +kernel

theorem checkRR111 : rates 16 false false 1 1 1 flagged = codeRR 1 1 1 ∧ codeRR 1 1 1 < width^50 := by
  decide +kernel

theorem checkRR112 : rates 16 false false 1 1 2 flagged = codeRR 1 1 2 ∧ codeRR 1 1 2 < width^50 := by
  decide +kernel

theorem checkRR113 : rates 16 false false 1 1 3 flagged = codeRR 1 1 3 ∧ codeRR 1 1 3 < width^50 := by
  decide +kernel

theorem checkRR114 : rates 16 false false 1 1 4 flagged = codeRR 1 1 4 ∧ codeRR 1 1 4 < width^50 := by
  decide +kernel

theorem checkRR120 : rates 16 false false 1 2 0 flagged = codeRR 1 2 0 ∧ codeRR 1 2 0 < width^50 := by
  decide +kernel

theorem checkRR121 : rates 16 false false 1 2 1 flagged = codeRR 1 2 1 ∧ codeRR 1 2 1 < width^50 := by
  decide +kernel

theorem checkRR122 : rates 16 false false 1 2 2 flagged = codeRR 1 2 2 ∧ codeRR 1 2 2 < width^50 := by
  decide +kernel

theorem checkRR123 : rates 16 false false 1 2 3 flagged = codeRR 1 2 3 ∧ codeRR 1 2 3 < width^50 := by
  decide +kernel

theorem checkRR130 : rates 16 false false 1 3 0 flagged = codeRR 1 3 0 ∧ codeRR 1 3 0 < width^50 := by
  decide +kernel

theorem checkRR131 : rates 16 false false 1 3 1 flagged = codeRR 1 3 1 ∧ codeRR 1 3 1 < width^50 := by
  decide +kernel

theorem checkRR132 : rates 16 false false 1 3 2 flagged = codeRR 1 3 2 ∧ codeRR 1 3 2 < width^50 := by
  decide +kernel

theorem checkRR140 : rates 16 false false 1 4 0 flagged = codeRR 1 4 0 ∧ codeRR 1 4 0 < width^50 := by
  decide +kernel

theorem checkRR141 : rates 16 false false 1 4 1 flagged = codeRR 1 4 1 ∧ codeRR 1 4 1 < width^50 := by
  decide +kernel

theorem checkRR150 : rates 16 false false 1 5 0 flagged = codeRR 1 5 0 ∧ codeRR 1 5 0 < width^50 := by
  decide +kernel

theorem checkRR220 : rates 16 false false 2 2 0 flagged = codeRR 2 2 0 ∧ codeRR 2 2 0 < width^50 := by
  decide +kernel

theorem checkRR221 : rates 16 false false 2 2 1 flagged = codeRR 2 2 1 ∧ codeRR 2 2 1 < width^50 := by
  decide +kernel

theorem checkRR222 : rates 16 false false 2 2 2 flagged = codeRR 2 2 2 ∧ codeRR 2 2 2 < width^50 := by
  decide +kernel

theorem checkRR230 : rates 16 false false 2 3 0 flagged = codeRR 2 3 0 ∧ codeRR 2 3 0 < width^50 := by
  decide +kernel

theorem checkRR231 : rates 16 false false 2 3 1 flagged = codeRR 2 3 1 ∧ codeRR 2 3 1 < width^50 := by
  decide +kernel

theorem checkRR240 : rates 16 false false 2 4 0 flagged = codeRR 2 4 0 ∧ codeRR 2 4 0 < width^50 := by
  decide +kernel

theorem checkRR330 : rates 16 false false 3 3 0 flagged = codeRR 3 3 0 ∧ codeRR 3 3 0 < width^50 := by
  decide +kernel

theorem proofRR (x y z : ℕ) (hx : 0 < x) (hy : 0 < y) (o : x ≤ y) (e : x+y+z ≤ 6) :
    rates 16 false false x y z flagged = codeRR x y z ∧ codeRR x y z < width^50 := by
  obtain rfl | rfl | rfl : x = 1 ∨ x = 2 ∨ x = 3 := by omega
  · obtain rfl | rfl | rfl | rfl | rfl : y = 1 ∨ y = 2 ∨ y = 3 ∨ y = 4 ∨ y = 5 := by omega
    · obtain rfl | rfl | rfl | rfl | rfl : z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 := by omega
      · exact checkRR110
      · exact checkRR111
      · exact checkRR112
      · exact checkRR113
      · exact checkRR114
    · obtain rfl | rfl | rfl | rfl : z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 := by omega
      · exact checkRR120
      · exact checkRR121
      · exact checkRR122
      · exact checkRR123
    · obtain rfl | rfl | rfl : z = 0 ∨ z = 1 ∨ z = 2 := by omega
      · exact checkRR130
      · exact checkRR131
      · exact checkRR132
    · obtain rfl | rfl : z = 0 ∨ z = 1 := by omega
      · exact checkRR140
      · exact checkRR141
    · obtain rfl : z = 0 := by omega
      exact checkRR150
  · obtain rfl | rfl | rfl : y = 2 ∨ y = 3 ∨ y = 4 := by omega
    · obtain rfl | rfl | rfl : z = 0 ∨ z = 1 ∨ z = 2 := by omega
      · exact checkRR220
      · exact checkRR221
      · exact checkRR222
    · obtain rfl | rfl : z = 0 ∨ z = 1 := by omega
      · exact checkRR230
      · exact checkRR231
    · obtain rfl : z = 0 := by omega
      exact checkRR240
  · obtain rfl : y = 3 := by omega
    obtain rfl : z = 0 := by omega
    exact checkRR330

end Matched

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Check every small cell of the SS rank product.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
open Live (population Pop portion nextState)
open Invoice.Fast (Sheet)
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 960000
attribute [local instance 10] Classical.propDecidable

namespace Matched
variable {q U : ℕ} {a b : Marks q} {s t : Bool}

set_option maxHeartbeats 3200000
set_option maxRecDepth 32000

def codeSS (x y z : ℕ) : ℕ :=
  match x, y, z with
  | 1, 1, 0 => 0x1db73103b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002b7a400000000000000000003664efc2000000000000000001a4e2a639
  | 1, 1, 1 => 0x28f39b4471000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000015bd200000000000000000001b3277e1000000000000000000d271531c8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002b7a40000000000000000000529c4523000000000000000004ab5562df00000000000000001519e5a057
  | 1, 1, 2 => 0x3ce7d19712100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ade900000000000000000000d993bf08000000000000000006938a98e4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002b7a40000000000000000000529c4523000000000000000004ab5562df00000000000000001519e5a05700000000000000000000000000000000000000000000000000000000000000000000000002b7a400000000000000000006ed39a84000000000000000009b26a3592000000000000000055ccfa27c400000000000000015631c5c6b7
  | 1, 1, 3 => 0x5a83d1371edd0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000056f4800000000000000000006cc9df8400000000000000000349c54c7200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000209bb00000000000000000003df533da40000000000000000380800a2740000000000000000fd36c38414000000000000000000000000000000000000000000000000000000000000000000000000413760000000000000000000a63d67c600000000000000000e8b9f505b000000000000000080b3773ba60000000000000002014aa8aa12800000000000000000000000000000000000000000000002b7a400000000000000000008b0aefe5000000000000000010ba211e520000000000000000e06829f358000000000000000682a3cd6e130000000000000012b393d878a3
  | 1, 1, 4 => 0x820c957401f91000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002b7a400000000000000000003664efc2000000000000000001a4e2a6390000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000015bd20000000000000000000294e229180000000000000000255aab16f80000000000000000a8cf2d02b8000000000000000000000000000000000000000000000000000000000000000000000000413760000000000000000000a63d67c600000000000000000e8b9f505b000000000000000080b3773ba60000000000000002014aa8aa128000000000000000000000000000000000000000000000056f4800000000000000000011615dfca00000000000000002174423ca40000000000000001c0d053e6b0000000000000000d05479adc2600000000000000256727b0f1460000000000000000000002b7a40000000000000000000a7424546000000000000000019c27a1d1f0000000000000001d33a616024000000000000001383f20db737000000000000006a62356f185200000000000000dc5161a0111f
  | 1, 2, 0 => 0x166c3b0ad8a8300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004282b6000000000000000000157ba2d900000000000000000088d9debe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000802e1bf300000000000000002bf3a00466700000000000000279607bd25ff000000000000009dce67c15eed
  | 1, 2, 1 => 0x1c83d070f20065000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021415b0000000000000000000abdd16c800000000000000000446cef5f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008299c3f9800000000000000037c2548bb33800000000000002da079de7aff80000000000000aea6a9c5f7768000000000000000000000000000000000000000000000000000000000000000000000802e1bf300000000000000003b10ce2adf400000000000000515d375c61dc000000000000026114418dc89200000000000006dc2e9d4494bb
  | 1, 2, 2 => 0x2588113a30175cd000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010a0ad800000000000000000055ee8b6400000000000000000223677af800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000628e3cfcc0000000000000002cc56c8a999c000000000000023baf7ef317fc000000000000087330fd59fbb4000000000000000000000000000000000000000000000000000000000000000000000c2b0d1f3000000000000000069263464df40000000000000088650c19d9dc00000000000003f8047cc8b0920000000000000c45d8b37fdcbb00000000000000000000000000000000000000000000802e1bf300000000000000004a2dfc51581000000000000008904a532cc4200000000000006201cef1718bc00000000000021e4ae35ede9230000000000004dba03c63aed6b
  | 1, 2, 3 => 0x319ac96b6bd0e8190000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000085056c0000000000000000002af745b200000000000000000111b3bd7c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041e7cbfe60000000000000001ed4d767acce00000000000001852d97792bfe00000000000005b89656421dda000000000000000000000000000000000000000000000000000000000000000000000c3e6a5f64000000000000000716cb3f7277000000000000008f91a8a17d65000000000000042b378a02b26d8000000000000d43a2174c5b8c4000000000000000000000000000000000000000000102c7dfec8000000000000000a9a74264841800000000000012dabb1f0c2630000000000000d725c470c9d1a0000000000004e057ed5a2cdb4800000000000bc22af7e2c1c20800000000000000000802e1bf30000000000000000594b2a77d0e00000000000000ce8c514065310000000000000c858b62332888000000000000675f72165e3db1000000000001c62f128c3b1582000000000003331a1a65df8577
  | 1, 3, 0 => 0x61c2c4c0176a0a2d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000063c41100000000000000000020397445800000000000000000cd46ce1d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002e01a057c0000000000000000d8d29f1dc5e00000000000000b674e18e245e00000000000002b257b1435bd600000000000000000000000000000000000000000000000000000000000000000000021979155d4200000000000000c4d1fa9ab56ac00000000000104d23d2299c45e0000000000071c7007628152300000000000134e5776e408a8d3
  | 1, 3, 1 => 0x7a25fb3b18e09947b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000031e208800000000000000000101cba22c0000000000000000066a3670e800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001d3d113be00000000000000009f16165d22f0000000000000081faa1c6ee2f00000000000001e8cb097999eb0000000000000000000000000000000000000000000000000000000000000000000003ecd6902aa1000000000000018878e7f7b1356000000000001feff522a1d522f00000000000e2a5f58d3208d180000000000270c7fda98746a698000000000000000000000000000000000000000021979155d4200000000000000f72b954f82a13000000000001b59db98247866e000000000012b7fa31571cb7d600000000005fa557a1e435968f0000000000cd8c94cab0f8500d
  | 1, 3, 2 => 0x9a4dbfe360009999ab0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018f104400000000000000000080e5d116000000000000000003351b3874000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011bca925f000000000000000068e16e95b1780000000000000545d69636517800000000000013c351d28c2f58000000000000000000000000000000000000000000000000000000000000000000003ca3c5bd350800000000000019c6482a803dab000000000002105681fdaae11780000000000ec5abafd2dc388c00000000002a57691e385e4034c00000000000000000000000000000000000000004f9931ad942000000000000026a78cb8669c130000000000043c9a8c29b07a6e00000000002e5e8a643d8f63d60000000000f2d94b07847fa08f00000000021547ab6a5fcb260d00000000000000021979155d4200000000000001298530044fd7a0000000000029219360c3be7c9000000000026575451b4acde4c00000000012883d7f495aaf1b90000000004bdacaaf70c59027e00000000081e3e18ccfe103155
  | 1, 4, 0 => 0x13cf23de2ed6455f141f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000085056c0000000000000000002af745b200000000000000000111b3bd7c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005c0340af80000000000000001b1a53e3b8bc000000000000016ce9c31c48bc0000000000000564af6286b7ac000000000000000000000000000000000000000000000000000000000000000000000bfbe5eb9df80000000000000426a014d255b4000000000000554478d2f36b40000000000002465dfd81a2695a00000000000616accf44f5c1590000000000000000000000000000000000000000005ec7de1aac9d30000000000027d55cd9e5bf291500000000044cab706d9a2831ca000000002e577392c276ef98ba00000000e13a120bceeb92360d00000001da5c12056d1aaa4d49
  | 1, 4, 1 => 0x186b43092f915efe732510000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004282b6000000000000000000157ba2d900000000000000000088d9debe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003651f717c00000000000000011c63a830c5e00000000000000ea1fcd8df45e0000000000000371d69d0debd6000000000000000000000000000000000000000000000000000000000000000000000bbe2700c6fc000000000000045f6fdfbdd7da0000000000005a3502dc93c3a000000000000276b3e9650d312d000000000006b800eb8748e36c800000000000000000000000000000000000000000ef224dc735ce98000000000067979f67dc5c048a800000000b2476682b0b71f8e5000000007799396457abd0ac5d0000000255a1e7ad469dabcb0680000004f18c9ac773d0feb6a480000000000005ec7de1aac9d3000000000002ff4355a6c9c1a4600000000067880c162ac238ee9000000005eb09214993fa3162800000002c6342ac81ce6a6f1530000000af27be90458ddade7100000001252db75ff728f9b5c6f
  | 1, 5, 0 => 0x3891fd25d69dd9908c89f050000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a646c700000000000000000035b5171e8000000000000000015620acdb00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000995ac12480000000000000002d2be12633e4000000000000026030452f23e400000000000008fd244ee08774000000000000000000000000000000000000000000000000000000000000000000001df5becd0aec0000000000000a6090340dd642000000000000d52b2e0f608c20000000000005afeaf9c416076100000000000f38b0062c66635e8000000000000000000000000000000000000000025788d7363bd2200000000000f506fd1f5d8ddd1e0000000019fcd3e7811139c77c0000000114cde1c4f3e8069e040000000536e29f71fcdcd219560000000ae88485181a2a9d5ac20000000000000e723f3d8fa9e01a0000000006f76c218efd6d3046a0000000ed106bf9d23e0c2de85000000d58b74b1a562cd8718440000062d064bb13f61e75669a9000017c298e864c4d2455177be0000275b29d990a78cebd860cb
  | 2, 2, 0 => 0xf3493a9f050245c3000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000065beef100000000000000000087c13088000000000000000002a725b93c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001882c02db900000000000000034047077085000000000000001bffb2fef725000000000000005bb17f0ab4e6000000000000000000000000000000000000000000000000000000000000000000000179e647a8b30400000000000042832719a95354000000000003a9d2a74d5ca3860000000000134b66d9571871b400000000002db1dab464f22a31
  | 2, 2, 1 => 0x12036d5b2de030db45000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032df77880000000000000000043e098440000000000000000015392dc9e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000129d4f07dc800000000000000291ece62a428000000000000016c08cad67928000000000000048c7e8ca8e730000000000000000000000000000000000000000000000000000000000000000000002451f26afe9820000000000006807cedbb2a9aa000000000005d923175e2521c30000000000216776c1e31588da0000000000513e281416cd45188000000000000000000000000000000000000000179e647a8b30400000000000050c2e5701e64f50000000000062368df1ebdbf12000000000035db5af12b7bb7c60000000000e26fe0119307b91d000000000198aa259da238653f
  | 2, 2, 2 => 0x15b8fde7140e4135a1d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000196fbbc40000000000000000021f04c22000000000000000000a9c96e4f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c7c9efc6e4000000000000001c1db244e21400000000000000fc09feda9c94000000000000031db8907e13980000000000000000000000000000000000000000000000000000000000000000000024c6483d5bcc10000000000006d241e5b0854d50000000000062c982ed80df8e18000000000242792d1728f6c6d00000000005bd46f6f47f0ba8c4000000000000000000000000000000000000000302124a844304000000000000aa4aeb96d214f500000000000d367e978e727f12000000000076ceb4f72a62b7c6000000000211a03e0bc6d7e91d0000000004037f2c853c3a953f00000000000000179e647a8b3040000000000005f02a3c6937696000000000009240a43c0aa8b3b00000000006f366dc576666e040000000002d0b51d5f0ff3080b00000000099dcc001a8a4480aa000000000e33ec9f3f323c6aff
  | 2, 3, 0 => 0x3e31cc3bd2e46b02897100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000989e669800000000000000000cba1c8cc000000000000000003fab895da000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000058c31c3544c00000000000000a67a67c4facc000000000000054f5f0f6afc0c00000000000010c0f0a5d8d59800000000000000000000000000000000000000000000000000000000000000000000bb060ce58a280000000000001da4892e02710f00000000000183870db33d7b1dc00000000007a336f0074f9655000000000011781d1f56ac20416000000000000000000000000000000000000000063092c4a6c062d80000000001395440ad25f8b16300000000163753d67ddd37212a00000000b335db670641e2518e000000029e09b2a33a90fa965f000000047fa094f6f2054a4c1f
  | 2, 3, 1 => 0x482e0626619bd7a3f44af000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004c4f334c0000000000000000065d0e466000000000000000001fd5c4aed000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000035eb74842260000000000000069e8151d2d660000000000000379c054039e060000000000000ae6e431694acc00000000000000000000000000000000000000000000000000000000000000000000b64622a809d40000000000001d3c5885a5e287800000000001882ebe5986f84ee000000000083b3a1217aef7ea80000000001346d88d6f553460b0000000000000000000000000000000000000000ec8aa30ac02b16c0000000002e6b3c105c98cc2b18000000034d690fba1977b7c9500000001b666ba9f5fd8e0a8c700000006e1b88f6c2e2564a92f8000000c42b8748362daa6d40f80000000000063092c4a6c062d800000000016f47038da2def6ee0000000020e2e4cbbda0efaa870000000174811b946bce00e89400000008b6670b9ffb5b127d0d0000001b506e0e69a2981b9020000000263760068dfe7fb6df19
  | 2, 4, 0 => 0xbd9c0ce57eacaa9e38a1827000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cb7dde20000000000000000010f8261100000000000000000054e4b72780000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a544d853ad00000000000000132f2974e717000000000000009bec086de3ef00000000000001ea455535c040000000000000000000000000000000000000000000000000000000000000000000002349833ce79be00000000000056b6b5eb67c65b000000000004657230e1e2d87880000000001638cf3ed3547db7000000000032b76403f0948692c0000000000000000000000000000000000000002c64a222f7ac136800000000086bde41e3bc2de2580000000094980165aba302ed5000000004a187d6634a517bd4400000001152f904e5089659e4b80000001e18d879453b78afb000000000000001176e87a0e625c5d8400000003edae831e1ad27650560000005722130692a80613e0eb000003be7caf8ca1d92c227844000015cbb2201dd2c69f8b6fab000040998f9a5497e6c34b407600005902220436730e40e9e0fd
  | 3, 3, 0 => 0xf66100aac2f0ce9208c7d2b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e4ed99e4000000000000000013172ad32000000000000000005f814e0c70000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d3232438ee0000000000000017e653a431db00000000000000bfe28026632f0000000000000255ddc1409107000000000000000000000000000000000000000000000000000000000000000000003a5148f09b9ed0000000000008769269488ffcf80000000000671d332d2ded26400000000001edec393462d4d5b8000000000444ac0167fd279ee400000000000000000000000000000000000000047178020efa199c0000000000cdf30cda27a6f0f5c00000000d92a337d3edc0c1620000000067338127dae2efa0ef000000016fb2161e1e05bce8f940000002640476c220dd006de040000000000019f4493b1d9492999000000005a70182710a4ae31df600000079eb0349225f297d20ab00000508b7d1c787c5d2e2972400001baeee73b27b3f2b0ebae700004e97f4dbeea8cf1fe3c5ee000068943da84d944892084d01
  | _, _, _ => 0

theorem checkSS110 : rates 16 true true 1 1 0 flagged = codeSS 1 1 0 ∧ codeSS 1 1 0 < width^50 := by
  decide +kernel

theorem checkSS111 : rates 16 true true 1 1 1 flagged = codeSS 1 1 1 ∧ codeSS 1 1 1 < width^50 := by
  decide +kernel

theorem checkSS112 : rates 16 true true 1 1 2 flagged = codeSS 1 1 2 ∧ codeSS 1 1 2 < width^50 := by
  decide +kernel

theorem checkSS113 : rates 16 true true 1 1 3 flagged = codeSS 1 1 3 ∧ codeSS 1 1 3 < width^50 := by
  decide +kernel

theorem checkSS114 : rates 16 true true 1 1 4 flagged = codeSS 1 1 4 ∧ codeSS 1 1 4 < width^50 := by
  decide +kernel

theorem checkSS120 : rates 16 true true 1 2 0 flagged = codeSS 1 2 0 ∧ codeSS 1 2 0 < width^50 := by
  decide +kernel

theorem checkSS121 : rates 16 true true 1 2 1 flagged = codeSS 1 2 1 ∧ codeSS 1 2 1 < width^50 := by
  decide +kernel

theorem checkSS122 : rates 16 true true 1 2 2 flagged = codeSS 1 2 2 ∧ codeSS 1 2 2 < width^50 := by
  decide +kernel

theorem checkSS123 : rates 16 true true 1 2 3 flagged = codeSS 1 2 3 ∧ codeSS 1 2 3 < width^50 := by
  decide +kernel

theorem checkSS130 : rates 16 true true 1 3 0 flagged = codeSS 1 3 0 ∧ codeSS 1 3 0 < width^50 := by
  decide +kernel

theorem checkSS131 : rates 16 true true 1 3 1 flagged = codeSS 1 3 1 ∧ codeSS 1 3 1 < width^50 := by
  decide +kernel

theorem checkSS132 : rates 16 true true 1 3 2 flagged = codeSS 1 3 2 ∧ codeSS 1 3 2 < width^50 := by
  decide +kernel

theorem checkSS140 : rates 16 true true 1 4 0 flagged = codeSS 1 4 0 ∧ codeSS 1 4 0 < width^50 := by
  decide +kernel

theorem checkSS141 : rates 16 true true 1 4 1 flagged = codeSS 1 4 1 ∧ codeSS 1 4 1 < width^50 := by
  decide +kernel

theorem checkSS150 : rates 16 true true 1 5 0 flagged = codeSS 1 5 0 ∧ codeSS 1 5 0 < width^50 := by
  decide +kernel

theorem checkSS220 : rates 16 true true 2 2 0 flagged = codeSS 2 2 0 ∧ codeSS 2 2 0 < width^50 := by
  decide +kernel

theorem checkSS221 : rates 16 true true 2 2 1 flagged = codeSS 2 2 1 ∧ codeSS 2 2 1 < width^50 := by
  decide +kernel

theorem checkSS222 : rates 16 true true 2 2 2 flagged = codeSS 2 2 2 ∧ codeSS 2 2 2 < width^50 := by
  decide +kernel

theorem checkSS230 : rates 16 true true 2 3 0 flagged = codeSS 2 3 0 ∧ codeSS 2 3 0 < width^50 := by
  decide +kernel

theorem checkSS231 : rates 16 true true 2 3 1 flagged = codeSS 2 3 1 ∧ codeSS 2 3 1 < width^50 := by
  decide +kernel

theorem checkSS240 : rates 16 true true 2 4 0 flagged = codeSS 2 4 0 ∧ codeSS 2 4 0 < width^50 := by
  decide +kernel

theorem checkSS330 : rates 16 true true 3 3 0 flagged = codeSS 3 3 0 ∧ codeSS 3 3 0 < width^50 := by
  decide +kernel

theorem proofSS (x y z : ℕ) (hx : 0 < x) (hy : 0 < y) (o : x ≤ y) (e : x+y+z ≤ 6) :
    rates 16 true true x y z flagged = codeSS x y z ∧ codeSS x y z < width^50 := by
  obtain rfl | rfl | rfl : x = 1 ∨ x = 2 ∨ x = 3 := by omega
  · obtain rfl | rfl | rfl | rfl | rfl : y = 1 ∨ y = 2 ∨ y = 3 ∨ y = 4 ∨ y = 5 := by omega
    · obtain rfl | rfl | rfl | rfl | rfl : z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 := by omega
      · exact checkSS110
      · exact checkSS111
      · exact checkSS112
      · exact checkSS113
      · exact checkSS114
    · obtain rfl | rfl | rfl | rfl : z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 := by omega
      · exact checkSS120
      · exact checkSS121
      · exact checkSS122
      · exact checkSS123
    · obtain rfl | rfl | rfl : z = 0 ∨ z = 1 ∨ z = 2 := by omega
      · exact checkSS130
      · exact checkSS131
      · exact checkSS132
    · obtain rfl | rfl : z = 0 ∨ z = 1 := by omega
      · exact checkSS140
      · exact checkSS141
    · obtain rfl : z = 0 := by omega
      exact checkSS150
  · obtain rfl | rfl | rfl : y = 2 ∨ y = 3 ∨ y = 4 := by omega
    · obtain rfl | rfl | rfl : z = 0 ∨ z = 1 ∨ z = 2 := by omega
      · exact checkSS220
      · exact checkSS221
      · exact checkSS222
    · obtain rfl | rfl : z = 0 ∨ z = 1 := by omega
      · exact checkSS230
      · exact checkSS231
    · obtain rfl : z = 0 := by omega
      exact checkSS240
  · obtain rfl : y = 3 := by omega
    obtain rfl : z = 0 := by omega
    exact checkSS330

end Matched

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Check every small cell of the RS rank product.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
open Live (population Pop portion nextState)
open Invoice.Fast (Sheet)
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 960000
attribute [local instance 10] Classical.propDecidable

namespace Matched
variable {q U : ℕ} {a b : Marks q} {s t : Bool}

set_option maxHeartbeats 3200000
set_option maxRecDepth 32000

def codeRS (x y z : ℕ) : ℕ :=
  match x, y, z with
  | 1, 1, 0 => 0x1c8c26dd700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002943300000000000000000003407fc8200000000000000000194912e25
  | 1, 1, 1 => 0x276812a3c1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014a1980000000000000000001a03fe41000000000000000000ca4897128000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002943300000000000000000004f038de30000000000000000047b564597000000000000000014577c1e5f
  | 1, 1, 2 => 0x3ac824702f900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a50cc0000000000000000000d01ff2080000000000000000065244b894000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002943300000000000000000004f038de30000000000000000047b564597000000000000000014577c1e5f000000000000000000000000000000000000000000000000000000000000000000000000029433000000000000000000069ff1f440000000000000000094c30c1ce000000000000000052a39a384800000000000000014bd7c4e01f
  | 1, 1, 3 => 0x579ce78daf7500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000528660000000000000000000680ff90400000000000000000329225c4a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ef2640000000000000000003b42aa6a4000000000000000035c80b43140000000000000000f419d16c740000000000000000000000000000000000000000000000000000000000000000000000003de4c80000000000000000009efeaee600000000000000000df24922b500000000000000007bf567546c0000000000000001f1c3a7502e8000000000000000000000000000000000000000000000029433000000000000000000084fab0a50000000000000000100720a2ca0000000000000000d7f3c7762c00000000000000064e3eab471f0000000000000012367b4d36f3
  | 1, 1, 4 => 0x7e2da794da211000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002943300000000000000000003407fc8200000000000000000194912e250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014a1980000000000000000002781c6f18000000000000000023dab22cb80000000000000000a2bbe0f2f80000000000000000000000000000000000000000000000000000000000000000000000003de4c80000000000000000009efeaee600000000000000000df24922b500000000000000007bf567546c0000000000000001f1c3a7502e8000000000000000000000000000000000000000000000052866000000000000000000109f5614a0000000000000000200e4145940000000000000001afe78eec58000000000000000c9c7d568e3e00000000000000246cf69a6de60000000000000000000002943300000000000000000009ff64206000000000000000018ac25e88b0000000000000001c15771007c0000000000000012e18bcf4b47000000000000006775aed233b600000000000000d71aa583a3b7
  | 1, 2, 0 => 0x1592970e77ecb00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003f1f3c800000000000000000148cb63900000000000000000083aeb41400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000079a64ce0400000000000000029fc2b8ea7f0000000000000025f9ca7e11d700000000000000980dbfc23471
  | 1, 2, 1 => 0x1b7ac1d3e4a2e500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001f8f9e4000000000000000000a465b1c80000000000000000041d75a0a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007bf262f02000000000000000354be287d3f800000000000002bcbe5c8b0eb80000000000000a857f11ae238800000000000000000000000000000000000000000000000000000000000000000000079a64ce04000000000000000386b7cdbde4000000000000004df77812ad6c0000000000000249ffc2daf2fe00000000000006a362b754803b
  | 1, 2, 2 => 0x2440758fecfb48500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fc7cf20000000000000000005232d8e40000000000000000020ebad050000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005d88cfb810000000000000002accd7a429fc0000000000000224d73292c75c00000000000008254812a551c4000000000000000000000000000000000000000000000000000000000000000000000b8c589604000000000000000647a6023de40000000000000082be74d52d6c00000000000003d1e7b5c0dafe0000000000000be2e2698b183b0000000000000000000000000000000000000000000079a64ce0400000000000000046dace29149000000000000008337daa608aa00000000000005e2e098e846d000000000000020c020404066a30000000000004b8bb1dedaa38b
  | 1, 2, 3 => 0x300604dc691da849000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007e3e7900000000000000000029196c72000000000000000001075d6828000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003e8c36fc08000000000000001d79df0234fe0000000000000175a79b7003ae0000000000000583e84e39c8e2000000000000000000000000000000000000000000000000000000000000000000000b9eb946830000000000000006c66f290e6b0000000000000089a41531c21100000000000004035bbe7d123e8000000000000cd9c994d1442c40000000000000000000000000000000000000000000f598afd06000000000000000a2182f0d1ed8000000000000120f6a7e4d4ff0000000000000ced24d28aca380000000000004b712c7dd699f4800000000000b6fb251e7e8d5080000000000000000079a64ce04000000000000000554a1f764ae00000000000000c5baf23823910000000000000c0615fd206bec00000000000063c18b00ea0a59000000000001b8bdf2d481f4ba0000000000031e9173db88904f
  | 1, 3, 0 => 0x5e2bd0903df4a893000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005eaedac000000000000000001ed31155800000000000000000c5860e1e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002ba994d650000000000000000cf2065982ee00000000000000af127a21c88e000000000000029943325b7b660000000000000000000000000000000000000000000000000000000000000000000001fe1702614d80000000000000bbed06c490508000000000000f9df23cfec2d70000000000006d731451f991f7c000000000012ac2ec9d42d21c7
  | 1, 3, 1 => 0x75e3742123956688d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002f576d6000000000000000000f6988aac0000000000000000062c3070f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001bbfb817280000000000000009804e5ecd77000000000000007cbfbddf604700000000000001d71b330469b30000000000000000000000000000000000000000000000000000000000000000000003b9a4ce95a6c000000000000176d809a8f9a84000000000001e9ac57dfad16b800000000000da106d560498bbe000000000025c872ede156bee3800000000000000000000000000000000000000001fe1702614d80000000000000ebfe75968595f000000000001a3001dcb17a512000000000011fb3322d044aa7400000000005c5f7fa97ac211230000000000c7aad5dcfeab3515
  | 1, 3, 2 => 0x953be4b2f5538360e50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000017abb6b0000000000000000007b4c455600000000000000000316183878000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010d552e194000000000000000643ccc86cbb8000000000000050fb1f56ee238000000000000130ca666d8ad9800000000000000000000000000000000000000000000000000000000000000000000398cde8bd536000000000000189f31ce3d5942000000000001fa5f0a0f720b5c00000000000e371670713f43df000000000028fca6c6be2f7671c00000000000000000000000000000000000000004b8b04fc64d800000000000024ea11c8bb9b5f0000000000040ea430c3f50d1200000000002c8d82f3feb8ee740000000000ea9c555f7b8b6b23000000000206321d62f2e57b150000000000000001fe1702614d800000000000011c0fe4687adb600000000000275df48ca886acb000000000024cd626bfa70d82a00000000011df26ff5c38e1fd700000000049907bd3462355e260000000007e921b3d5a5ee9955
  | 1, 4, 0 => 0x131c4eecdda2566ae4fb0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007e3e7900000000000000000029196c72000000000000000001075d682800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000575329aca00000000000000019e40cb305dc000000000000015e24f443911c00000000000005328664b6f6cc000000000000000000000000000000000000000000000000000000000000000000000b5f9862f30a00000000000003f69e5fff4f3a00000000000051b17e3180a791000000000002303cc62d31538e000000000005e39977d1205d0d00000000000000000000000000000000000000000059f3acdfaf5884000000000026067ddc59a6a1c500000000041dc27cbb1a27db7e000000002c81e45e36e2798a0a00000000d97a6e582f011b81ed00000001cca8f1268920e8033d
  | 1, 4, 1 => 0x179a7713e297b34150b250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003f1f3c800000000000000000148cb63900000000000000000083aeb41400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000338d7c66500000000000000010fbbff192ee00000000000000e0b07b35188e0000000000000351e554cf0b66000000000000000000000000000000000000000000000000000000000000000000000b24fecc4385000000000000042d123c8d0a9d000000000000567057d7b733c88000000000025ecc2970a8494700000000000680182d07783446800000000000000000000000000000000000000000e2f35c9f084c42000000000062e778f1cac0e0e2800000000aab2af30412924dbf0000000072e27e338a84a9950500000002412acb843b77c8f0f680000004cd413e196e53e1119e800000000000059f3acdfaf588400000000002dc6c1d5856caf4e000000000631506e930749fef1000000005adfad921500155db400000002acabec21516fa71eab0000000a9d2ffe3e9c1d0580dc00000011d9b5999e13587bdf4f
  | 1, 5, 0 => 0x36a925f4f8821be8525767b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009dce17400000000000000000335fc78e8000000000000000014934c23200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000918a9aca60000000000000002b26bfd509c4000000000000024792ec709c8400000000000008a98aa7db9b54000000000000000000000000000000000000000000000000000000000000000000001c6efcf75f9900000000000009e88beffe4611000000000000cc3bbb7bc1a2ea8000000000057897ef70fb50e300000000000eb8ffab8ad0e8a080000000000000000000000000000000000000000238fd51b4fcb7580000000000e9e83084d432c39e0000000018e17504c7a02ed8a40000000109da00241d2b2129640000000508fa0304629b5b0be60000000a97cfa9cc42e8bfb8e20000000000000db5d448ae42483f8000000006a6460a9dda291cc1e0000000e2ddbeb38dd254e1fe5000000ccec7375b39be7959fa0000005f3df95a365fe31da210700001708c7db99931652cedd1200002655159d31485d48c608c7
  | 2, 1, 0 => 0x1673ed1363f9d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004c1d5b0000000000000000001651dcb64000000000000000008c6d27152000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007aaf1f6900000000000000002aa27f56b810000000000000026a4b2414199000000000000009add2ae73bf3
  | 2, 1, 1 => 0x1c80f9f520b64b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000260ead8000000000000000000b28ee5b2000000000000000004636938a9000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008974eab480000000000000003894badebc0800000000000002df13fad4ecc80000000000000aea9c0cbfbf980000000000000000000000000000000000000000000000000000000000000000000007aaf1f690000000000000000393e524bf4c000000000000004f4d6fb2d10c00000000000002546965cd28b600000000000006be804ef8e9c5
  | 2, 1, 2 => 0x25786244627222b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000130756c000000000000000000594772d900000000000000000231b49c54800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006ac922da40000000000000002dec1b090e0400000000000002448131cfe664000000000000087f276122cfcc000000000000000000000000000000000000000000000000000000000000000000000c6cc7a69000000000000000069736bfc74c0000000000000088246422d50c00000000000003f31ea08540b60000000000000c32bdd04567c5000000000000000000000000000000000000000000007aaf1f69000000000000000047da2541317000000000000008565b75ffdb600000000000005fd59fd38e7c40000000000002144eaad4ffe050000000000004c8ced54279795
  | 2, 1, 3 => 0x317c0fe36a48012700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000983ab60000000000000000002ca3b96c80000000000000000118da4e2a40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000486be82d20000000000000001fc6ec515f02000000000000018cbc331aab3200000000000005c4805df2dfe6000000000000000000000000000000000000000000000000000000000000000000000ce2f600ec000000000000000733e6441b790000000000000090bc826e22c9000000000000042d5ee46e02888000000000000d3d3c7d2d6c53c000000000000000000000000000000000000000000104240a1d8000000000000000a8edf00f6a2800000000000012b878f2b50910000000000000d5559ee2c0ba60000000000004d5b6ea08a6307800000000000baada398a2395f8000000000000000007aaf1f6900000000000000005675f8366e200000000000000c8ed8948c7970000000000000c3b4a00bbf1d0000000000000655a76c7ab1e47000000000001bebda45813eee600000000000327aa1b62308759
  | 2, 2, 0 => 0xf392b61b767d4445000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000074701788000000000000000008d0aec22000000000000000002b6826214000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019c1433b5bc000000000000003586f4b3871e00000000000001c1ffcb7bcd8600000000000005bacc83549c2a00000000000000000000000000000000000000000000000000000000000000000000169b236d891cc000000000000405359b6e59a3400000000000391f77da91d5bd2000000000012e3ac63961daf8400000000002cef1ab7e71b6cef
  | 2, 2, 1 => 0x12040f9b229a9abd4700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003a380bc400000000000000000468576110000000000000000015b41310a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001427a3162de000000000000002ab7210a238f00000000000001711ca1ee36c30000000000000492baf9ae5e1500000000000000000000000000000000000000000000000000000000000000000000250ed4f2204e600000000000068f37e46eaf51a000000000005d87bf0d8163de90000000000213c08b765de23c2000000000050b61df62d0ac4778000000000000000000000000000000000000000169b236d891cc0000000000004e06f5ab1bd86b000000000005f85dcb5d21f0d2000000000034a134c0133641aa0000000000de2d5641ce1fc26b0000000001925f725e0e275c01
  | 2, 2, 2 => 0x15b4f1e1a7cecfb22f700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001d1c05e2000000000000000002342bb08800000000000000000ada0988500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000db7524756f000000000000001d5563dd41c780000000000001009caf0f4361800000000000032407d8d9370a8000000000000000000000000000000000000000000000000000000000000000000026af0d8f3e0730000000000006ff54677d18e8d0000000000063d5aab495ee6f48000000000243bce4037a6b7e100000000005ba9e48f2853e93bc000000000000000000000000000000000000000305c66a8e4dcc000000000000aa13a3ce850a6b00000000000d22eb74b3ec14d2000000000075d87a3039f9d9aa00000000020ceda3ffb7aa406b0000000003fac80022bbc4aa0100000000000000169b236d891cc0000000000005bba919f5216a2000000000008e109b506d24c1500000000006c85923d083565480000000002c1fd1631a2934a3d000000000973c218c69f3b3cfe000000000dffa3f8dde6581ec1
  | 2, 3, 0 => 0x3e4019666e15489c546d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000aea8234c00000000000000000d390623300000000000000000411c3931e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006222f971e1400000000000000b04a44bea7a80000000000000567c693c9dec000000000000010e356484fe24400000000000000000000000000000000000000000000000000000000000000000000bca0d9fb5d208000000000001db921944aa8bac00000000001825cf3b97de28700000000000793ed45970855cc8000000000115467d2bcbb7649000000000000000000000000000000000000000005eca17bbd6ca10800000000012e9bad2c9c881e45000000001599242cc8ceca203400000000af1bda5a5909c7e5e2000000029164c0a0917c474b89000000046ddb8886eb25568381
  | 2, 3, 1 => 0x482fc2de4a46a336371bf00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000575411a60000000000000000069c8311980000000000000000208e1c98f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003bfbfeedb0a0000000000000070129c67e3d4000000000000038c0e642d67600000000000000b01aa382e092200000000000000000000000000000000000000000000000000000000000000000000c073666f8fd04000000000001e271431f9abdd6000000000018d768f543cee83800000000008410e60983739a64000000000133fd03dc26a75a480000000000000000000000000000000000000000ec05e5d948858840000000002e2fb25e6ed80372280000000346e3b876fd7b0c01a00000001b22e39a34c5d9b06f100000006cff6622a89e98055c48000000c25ea57b7b09d96b5c08000000000005eca17bbd6ca10800000000016270feca1dcf31e2000000001fedefb7f68fde9c7d000000016b60f9b8880e38e4560000000888682e854124a9c65b0000001ad814aed03a8e279f5800000025a99c7b650288ca94e7
  | 2, 4, 0 => 0xbdb7d8e92c4791f731a256d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e8e02f10000000000000000011a15d8440000000000000000056d04c4280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b88b18a0d5000000000000001474dec49482800000000000009f4b462147b680000000000001ef63da9dfacb80000000000000000000000000000000000000000000000000000000000000000000253519d8978f8000000000000597e984d99c7ab0000000000047606870a4283a180000000001643cbd75afb8ba3000000000032a06117091aa95f40000000000000000000000000000000000000002c2fce704fb5254400000000085d4422ba01859cda00000000933ef84eb8b75408140000000495953e4947a657793400000011242f19a29ba487ccba0000001dd041988d59360c27c20000000000010b734f1e48604894c00000003ca64fa5fcb882e00c2000000549634ac69ff1d98f2a9000003a6cf90ac72e6425db5e40000155817c26557e871a4bf8d00003f7ba55f3b0f9e0a8c78a2000057b6403c2a515779419aa3
  | 3, 1, 0 => 0x61e3f28dfc8438eb00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000722c08800000000000000000217acb11600000000000000000d2a3ba9fb00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002f0a470bf8000000000000000da68077233700000000000000b709dcb88aaf00000000000002b345842f02f10000000000000000000000000000000000000000000000000000000000000000000002083f7dc59700000000000000c02e03bc237e4000000000000fff36a697ff082000000000007000ca20afdbf400000000000130c75475f9b07d5
  | 3, 1, 1 => 0x7a37c9858ab1239010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039160440000000000000000010bd6588b000000000000000006951dd4fd80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ea7e40dfc000000000000000a2193c8629b800000000000008373482f4a5780000000000001eb7b831c0e788000000000000000000000000000000000000000000000000000000000000000000003f4c42fa24b80000000000001887c7453c3ff2000000000001fe316add5ea44100000000000e216a514ab349a0000000000026f0991772c736ea800000000000000000000000000000000000000002083f7dc59700000000000000f13c8d575137d000000000001acf24e7ecff57200000000001268a650771400ba00000000005e47b822b6cf61590000000000cb08f5036ead5d37
  | 3, 1, 2 => 0x9a4e00aadeed29c799000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c8b02200000000000000000085eb2c458000000000000000034a8eea7ec00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012e5524afe0000000000000006b7f3aa99cdc000000000000055b0d10127abc00000000000013eaa22104dbc4000000000000000000000000000000000000000000000000000000000000000000003e4e058b0e5c0000000000001a0c099ed7b1f90000000000021376feeb04a82080000000000ecf7700dc17d9d000000000002a5bd8078d9d74f5400000000000000000000000000000000000000004f8e3ee851700000000000002679f6ad08247d00000000000437155aa5d87f7200000000002e219c448c7660ba0000000000f1a2581d68eee859000000000212dddaf76b80e0370000000000000002083f7dc59700000000000001224b16f27ef160000000000028490a7fa8adf1f000000000025ac2369a0512c8c0000000001240f4efc323b79e70000000004add2ec18fb3e130a00000000080630ac2e92eac127
  | 3, 2, 0 => 0x3e4cbbbf05a1e45edb4b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000aea8234c00000000000000000d390623300000000000000000411c3931e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005cff84741ca00000000000000ab0791055f39000000000000055d01ff302ccd00000000000010d815b25aa86700000000000000000000000000000000000000000000000000000000000000000000bc6cb06f7ef32000000000001dc3a77cbd7b3e80000000000183b48211427fc0e000000000079d8a0d8a99db7a40000000001169d3a8557f5eead00000000000000000000000000000000000000005fdca721d538a340000000001312346bf0a5b83f10000000015c1cacb756bbbbfa200000000b04588e2fda7b0d81e00000002946ca04bcc2be4d4f5000000047150ab7e729206d071
  | 3, 2, 1 => 0x484398a55f996efc0576d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000575411a60000000000000000069c8311980000000000000000208e1c98f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000396a446ece5000000000000006d71428b3f9c8000000000000386ac19e08e668000000000000afc09ed336c3380000000000000000000000000000000000000000000000000000000000000000000bb35dcabdc199000000000001db4e83f25085f4000000000018b47cf7520a0a07000000000084089c0314c8b1d200000000013490af707a15b8568000000000000000000000000000000000000000ec5b0400698f71a0000000002e4e3117258d5d6f88000000034a3365c859ca679d100000001b45a21e65775edc60f00000006d8491bdd6e50796b7a8000000c329f2de755c43cff388000000000005fdca721d538a340000000001657ff316ca3a8dce00000000202b210878ed4eb72d000000016dcde35102ba2a94400000000894554a316084e904cb0000001af28195d0742903046800000025c31d601d1cd378e073
  | 3, 3, 0 => 0xf6cc1f7553cbf6c9a0ae56300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000105fc34f2000000000000000013d58934c8000000000000000061aa55cad0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e4c0e5936e600000000000001908b1a121a4e0000000000000c32ad52a082e600000000000025b4d5d08170a200000000000000000000000000000000000000000000000000000000000000000003bf3e4be44dfa80000000000089e408d7b91dc860000000000681b9e29a71685ce0000000001ef3159f027a32bac0000000004455e4ce579cbd9c700000000000000000000000000000000000000046c0593f2b9a082c000000000cce84b4a9d482a46700000000d8078dabcac0b2c56a000000066a120232b2410fe91a00000016d5cf84df6b4540ac3900000026073ffe5b9ed4980a4100000000000191f597ba8c64146f8000000058011722758e16d72d6000000773605c930fc2d02cf0f000004f1419384778a6e38b66c00001b42b16ce01a7ba17c550d00004d887221c2e7975ce64ee600006753e41b28c80e68a4f227
  | 4, 1, 0 => 0x13d2e09ee12802d09265000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000983ab60000000000000000002ca3b96c80000000000000000118da4e2a400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005e148e17f0000000000000001b4d00ee466e000000000000016e13b971155e00000000000005668b085e05e2000000000000000000000000000000000000000000000000000000000000000000000c092df910ca0000000000000427736607a8dd000000000000554e1f99e8e425800000000002465d65c653e7c10000000000061729a1927899584000000000000000000000000000000000000000005c4e8db0838e900000000000270a6f466d36643700000000043a60c7c0caa3861e000000002db231a04e69e227fe00000000de6135e17a2395083f00000001d502b2badad0162943
  | 4, 1, 1 => 0x186da1d8ce51725b6799b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004c1d5b0000000000000000001651dcb64000000000000000008c6d271520000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000388df26bf800000000000000120eefdd8f3700000000000000ec47a9d1e6af0000000000000375bbdadfbef1000000000000000000000000000000000000000000000000000000000000000000000be5dfde076500000000000004648497ef38ee8000000000005a6e0682084792c00000000002775b32ebd08120800000000006b8e09f419b830c200000000000000000000000000000000000000000eeba26694e674800000000006745767632aea61b800000000b1c38aab44964cb0f00000000774b7da09a7773fbff00000002543f1d1e58971da81f80000004ef0206834f0e0410a180000000000005c4e8db0838e9000000000002efcccf7d646a5a200000000065bfef663aa86d653000000005d4a3e4ded383fb42800000002bceb559681d118da610000000ad160d373e36c2506c0000000121fe47ead85ae4106a5
  | 4, 2, 0 => 0xbdd48a2289b2124fe3553f5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e8e02f10000000000000000011a15d8440000000000000000056d04c4280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000abf89fefcb00000000000000139ceca8b3e7c00000000000009d2dcf863ce2c0000000000001ec5cdc820cc74000000000000000000000000000000000000000000000000000000000000000000023bf5c4a1bb1040000000000057660a2c3d49d70000000000046a69b0f7d0ebc8c000000000163f358aead60985800000000032bfcc4546ea1bc9a0000000000000000000000000000000000000002c4f3cf44d0a1f100000000008671221ba4821625c0000000094464e164eca9fe188000000049f7cc41b0960a1d8080000001146fca2a3a6a1511a1c0000001e054396ef139c83b0e400000000000110236600f461393cc00000003d7b4ca1750f2e06d2200000055880fc7db59d82d1041000003af9bee745c3686a26b9c000015824c97522cd2d7582e2900003fd14225f12989f671504200005803a88b8aadd3864898bf
  | 5, 1, 0 => 0x389789668840a7c081264530000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000be496380000000000000000037cca7c7a000000000000000015f10e1b4d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009cccecd290000000000000002d8056e27562000000000000026220dfbc78f200000000000009003d0df209ce000000000000000000000000000000000000000000000000000000000000000000001e16f2eea9f90000000000000a62a07f132628800000000000d5434f00c63a5dc00000000005afe97e6fd1c36280000000000f39e813ee2d7f5ca000000000000000000000000000000000000000025718bff88a1e280000000000f4c3ba67b0f937070000000019f7f34e1f83b2274e0000000114bf0a4f1cd049bcb60000000536a4dc94a7960809870000000ae8e11cc594423f0fe70000000000000e1f0d197c82a26b0000000006d7f20d156b2994d160000000e9767e3dd40239d633b000000d2aede02f448db90b55c00000619fe33b3460535788de70000177e747e10a6231218396a000026f06620358c8bfb6600a5
  | _, _, _ => 0

theorem checkRS110 : rates 16 false true 1 1 0 flagged = codeRS 1 1 0 ∧ codeRS 1 1 0 < width^50 := by
  decide +kernel

theorem checkRS111 : rates 16 false true 1 1 1 flagged = codeRS 1 1 1 ∧ codeRS 1 1 1 < width^50 := by
  decide +kernel

theorem checkRS112 : rates 16 false true 1 1 2 flagged = codeRS 1 1 2 ∧ codeRS 1 1 2 < width^50 := by
  decide +kernel

theorem checkRS113 : rates 16 false true 1 1 3 flagged = codeRS 1 1 3 ∧ codeRS 1 1 3 < width^50 := by
  decide +kernel

theorem checkRS114 : rates 16 false true 1 1 4 flagged = codeRS 1 1 4 ∧ codeRS 1 1 4 < width^50 := by
  decide +kernel

theorem checkRS120 : rates 16 false true 1 2 0 flagged = codeRS 1 2 0 ∧ codeRS 1 2 0 < width^50 := by
  decide +kernel

theorem checkRS121 : rates 16 false true 1 2 1 flagged = codeRS 1 2 1 ∧ codeRS 1 2 1 < width^50 := by
  decide +kernel

theorem checkRS122 : rates 16 false true 1 2 2 flagged = codeRS 1 2 2 ∧ codeRS 1 2 2 < width^50 := by
  decide +kernel

theorem checkRS123 : rates 16 false true 1 2 3 flagged = codeRS 1 2 3 ∧ codeRS 1 2 3 < width^50 := by
  decide +kernel

theorem checkRS130 : rates 16 false true 1 3 0 flagged = codeRS 1 3 0 ∧ codeRS 1 3 0 < width^50 := by
  decide +kernel

theorem checkRS131 : rates 16 false true 1 3 1 flagged = codeRS 1 3 1 ∧ codeRS 1 3 1 < width^50 := by
  decide +kernel

theorem checkRS132 : rates 16 false true 1 3 2 flagged = codeRS 1 3 2 ∧ codeRS 1 3 2 < width^50 := by
  decide +kernel

theorem checkRS140 : rates 16 false true 1 4 0 flagged = codeRS 1 4 0 ∧ codeRS 1 4 0 < width^50 := by
  decide +kernel

theorem checkRS141 : rates 16 false true 1 4 1 flagged = codeRS 1 4 1 ∧ codeRS 1 4 1 < width^50 := by
  decide +kernel

theorem checkRS150 : rates 16 false true 1 5 0 flagged = codeRS 1 5 0 ∧ codeRS 1 5 0 < width^50 := by
  decide +kernel

theorem checkRS210 : rates 16 false true 2 1 0 flagged = codeRS 2 1 0 ∧ codeRS 2 1 0 < width^50 := by
  decide +kernel

theorem checkRS211 : rates 16 false true 2 1 1 flagged = codeRS 2 1 1 ∧ codeRS 2 1 1 < width^50 := by
  decide +kernel

theorem checkRS212 : rates 16 false true 2 1 2 flagged = codeRS 2 1 2 ∧ codeRS 2 1 2 < width^50 := by
  decide +kernel

theorem checkRS213 : rates 16 false true 2 1 3 flagged = codeRS 2 1 3 ∧ codeRS 2 1 3 < width^50 := by
  decide +kernel

theorem checkRS220 : rates 16 false true 2 2 0 flagged = codeRS 2 2 0 ∧ codeRS 2 2 0 < width^50 := by
  decide +kernel

theorem checkRS221 : rates 16 false true 2 2 1 flagged = codeRS 2 2 1 ∧ codeRS 2 2 1 < width^50 := by
  decide +kernel

theorem checkRS222 : rates 16 false true 2 2 2 flagged = codeRS 2 2 2 ∧ codeRS 2 2 2 < width^50 := by
  decide +kernel

theorem checkRS230 : rates 16 false true 2 3 0 flagged = codeRS 2 3 0 ∧ codeRS 2 3 0 < width^50 := by
  decide +kernel

theorem checkRS231 : rates 16 false true 2 3 1 flagged = codeRS 2 3 1 ∧ codeRS 2 3 1 < width^50 := by
  decide +kernel

theorem checkRS240 : rates 16 false true 2 4 0 flagged = codeRS 2 4 0 ∧ codeRS 2 4 0 < width^50 := by
  decide +kernel

theorem checkRS310 : rates 16 false true 3 1 0 flagged = codeRS 3 1 0 ∧ codeRS 3 1 0 < width^50 := by
  decide +kernel

theorem checkRS311 : rates 16 false true 3 1 1 flagged = codeRS 3 1 1 ∧ codeRS 3 1 1 < width^50 := by
  decide +kernel

theorem checkRS312 : rates 16 false true 3 1 2 flagged = codeRS 3 1 2 ∧ codeRS 3 1 2 < width^50 := by
  decide +kernel

theorem checkRS320 : rates 16 false true 3 2 0 flagged = codeRS 3 2 0 ∧ codeRS 3 2 0 < width^50 := by
  decide +kernel

theorem checkRS321 : rates 16 false true 3 2 1 flagged = codeRS 3 2 1 ∧ codeRS 3 2 1 < width^50 := by
  decide +kernel

theorem checkRS330 : rates 16 false true 3 3 0 flagged = codeRS 3 3 0 ∧ codeRS 3 3 0 < width^50 := by
  decide +kernel

theorem checkRS410 : rates 16 false true 4 1 0 flagged = codeRS 4 1 0 ∧ codeRS 4 1 0 < width^50 := by
  decide +kernel

theorem checkRS411 : rates 16 false true 4 1 1 flagged = codeRS 4 1 1 ∧ codeRS 4 1 1 < width^50 := by
  decide +kernel

theorem checkRS420 : rates 16 false true 4 2 0 flagged = codeRS 4 2 0 ∧ codeRS 4 2 0 < width^50 := by
  decide +kernel

theorem checkRS510 : rates 16 false true 5 1 0 flagged = codeRS 5 1 0 ∧ codeRS 5 1 0 < width^50 := by
  decide +kernel

theorem proofRS (x y z : ℕ) (hx : 0 < x) (hy : 0 < y) (e : x+y+z ≤ 6) :
    rates 16 false true x y z flagged = codeRS x y z ∧ codeRS x y z < width^50 := by
  obtain rfl | rfl | rfl | rfl | rfl : x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 := by omega
  · obtain rfl | rfl | rfl | rfl | rfl : y = 1 ∨ y = 2 ∨ y = 3 ∨ y = 4 ∨ y = 5 := by omega
    · obtain rfl | rfl | rfl | rfl | rfl : z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 := by omega
      · exact checkRS110
      · exact checkRS111
      · exact checkRS112
      · exact checkRS113
      · exact checkRS114
    · obtain rfl | rfl | rfl | rfl : z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 := by omega
      · exact checkRS120
      · exact checkRS121
      · exact checkRS122
      · exact checkRS123
    · obtain rfl | rfl | rfl : z = 0 ∨ z = 1 ∨ z = 2 := by omega
      · exact checkRS130
      · exact checkRS131
      · exact checkRS132
    · obtain rfl | rfl : z = 0 ∨ z = 1 := by omega
      · exact checkRS140
      · exact checkRS141
    · obtain rfl : z = 0 := by omega
      exact checkRS150
  · obtain rfl | rfl | rfl | rfl : y = 1 ∨ y = 2 ∨ y = 3 ∨ y = 4 := by omega
    · obtain rfl | rfl | rfl | rfl : z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 := by omega
      · exact checkRS210
      · exact checkRS211
      · exact checkRS212
      · exact checkRS213
    · obtain rfl | rfl | rfl : z = 0 ∨ z = 1 ∨ z = 2 := by omega
      · exact checkRS220
      · exact checkRS221
      · exact checkRS222
    · obtain rfl | rfl : z = 0 ∨ z = 1 := by omega
      · exact checkRS230
      · exact checkRS231
    · obtain rfl : z = 0 := by omega
      exact checkRS240
  · obtain rfl | rfl | rfl : y = 1 ∨ y = 2 ∨ y = 3 := by omega
    · obtain rfl | rfl | rfl : z = 0 ∨ z = 1 ∨ z = 2 := by omega
      · exact checkRS310
      · exact checkRS311
      · exact checkRS312
    · obtain rfl | rfl : z = 0 ∨ z = 1 := by omega
      · exact checkRS320
      · exact checkRS321
    · obtain rfl : z = 0 := by omega
      exact checkRS330
  · obtain rfl | rfl : y = 1 ∨ y = 2 := by omega
    · obtain rfl | rfl : z = 0 ∨ z = 1 := by omega
      · exact checkRS410
      · exact checkRS411
    · obtain rfl : z = 0 := by omega
      exact checkRS420
  · obtain rfl : y = 1 := by omega
    obtain rfl : z = 0 := by omega
    exact checkRS510

end Matched

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Check every small cell of the WW rank product.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
open Live (population Pop portion nextState)
open Invoice.Fast (Sheet)
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 960000
attribute [local instance 10] Classical.propDecidable

namespace Matched
variable {q U : ℕ} {a b : Marks q} {s t : Bool}

set_option maxHeartbeats 3200000
set_option maxRecDepth 32000

def codeWW (x y z : ℕ) : ℕ :=
  match x, y, z with
  | 1, 1, 0 => 0xde02416b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000035b390000000000000000000135d1fa2000000000000000000ca6f6e39
  | 1, 1, 1 => 0x1568584e1100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ad9c800000000000000000009ae8fd10000000000000000006537b71c80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000035b3900000000000000000001e4de4d300000000000000000212bc2a0f00000000000000000c47068047
  | 1, 1, 2 => 0x23e1d42c3c300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d6ce400000000000000000004d747e8800000000000000000329bdb8e40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000035b3900000000000000000001e4de4d300000000000000000212bc2a0f00000000000000000c47068047000000000000000000000000000000000000000000000000000000000000000000000000035b390000000000000000000293eaa0400000000000000000456984b6400000000000000002fa28866740000000000000000eaf5b92e07
  | 1, 1, 3 => 0x3a5a07f66171000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006b672000000000000000000026ba3f4400000000000000000194dedc72000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002846ac00000000000000000016ba6b9e4000000000000000018e0d1f8b4000000000000000093544e0354000000000000000000000000000000000000000000000000000000000000000000000000508d580000000000000000003dddff0600000000000000000681e4711600000000000000004773cc99ae0000000000000001607095c50a8000000000000000000000000000000000000000000000035b390000000000000000000342f6f350000000000000000079603d23800000000000000007b5e8c54a6000000000000000451c0852d53000000000000000e049df146f3
  | 1, 1, 4 => 0x593d7f870ff6b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000035b390000000000000000000135d1fa2000000000000000000ca6f6e39000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ad9c80000000000000000000f26f269800000000000000001095e1507800000000000000006238340238000000000000000000000000000000000000000000000000000000000000000000000000508d580000000000000000003dddff0600000000000000000681e4711600000000000000004773cc99ae0000000000000001607095c50a800000000000000000000000000000000000000000000006b6720000000000000000000685ede6a00000000000000000f2c07a4700000000000000000f6bd18a94c0000000000000008a3810a5aa6000000000000001c093be28de600000000000000000000035b3900000000000000000003f20346600000000000000000bd0febe8b000000000000000100c718ecfc000000000000000cb3c1a6ddf5000000000000004d8b598bff9200000000000000ad144cd02cc7
  | 1, 2, 0 => 0xfc72ccab420d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006fecf80000000000000000000ce4b29080000000000000000063011cd9000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000993e6c4b00000000000000001d093d301550000000000000018598b5d7d7d0000000000000071e95d327e8b
  | 1, 2, 1 => 0x14be37d1cbfc53000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000037f67c0000000000000000000672594840000000000000000031808e6c800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000bc8c2e258000000000000000247b3840caa800000000000001dc9d1d492be8000000000000081ce110983458000000000000000000000000000000000000000000000000000000000000000000000993e6c4b0000000000000000271793475ec0000000000000033d3a27ae1f000000000000001a01e7c1940e6000000000000054666d0c04e79
  | 1, 2, 2 => 0x1c5a900fe91d84d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001bfb3e00000000000000000003392ca420000000000000000018c04736400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000963c9312c0000000000000001d38e8f4c554000000000000017b36efd335f400000000000006553b9bce3a2c000000000000000000000000000000000000000000000000000000000000000000001092b644b0000000000000000462014085ec0000000000000059897d0ca1f000000000000002cc4def0554e600000000000009b2fbf813227900000000000000000000000000000000000000000000993e6c4b00000000000000003125e95ea83000000000000005868b2ad7de0000000000000042b789937938c000000000000192de77f0707a50000000000003f263294764e19
  | 1, 2, 3 => 0x26c4a27dd20b288300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000dfd9f000000000000000000019c96521000000000000000000c60239b200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000671987896000000000000000141a1ae492aa00000000000001040fa880eafa000000000000044e0357a82d160000000000000000000000000000000000000000000000000000000000000000000011ad2453840000000000000004bde6f97071000000000000005f6f81b6c97400000000000002fa5e09750eac8000000000000a97acd78c78dac000000000000000000000000000000000000000000155ca9a70800000000000000071d345e73c480000000000000c717891590d000000000000009611a866945520000000000003b7f73e01673778000000000009be13c18381125800000000000000000993e6c4b00000000000000003b343f75f1a000000000000008618bbf5514d000000000000088863795fa41a0000000000004bdde00c5ee70300000000000167891b56f932e2000000000002b19e5ba5df9275
  | 1, 3, 0 => 0x48297a23cb8ddd2300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a7e37400000000000000000013570bd8c000000000000000009481ab45800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003b10a3e2b80000000000000009b1740ddec000000000000000794ef7b53eb8000000000000020b2cc6a39b96000000000000000000000000000000000000000000000000000000000000000000000276b54fe5d0000000000000008c3adf98e4e14000000000000b070f123804eb8000000000004fa2b15cc73c6a800000000000f076529bf50bcaf
  | 1, 3, 1 => 0x5cfde7077128487690000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000053f1ba00000000000000000009ab85ec6000000000000000004a40d5a2c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000280689315c0000000000000006e7d86ec1600000000000000057130e135d5c0000000000000172dc76fa33cb0000000000000000000000000000000000000000000000000000000000000000000004ec64e61e68000000000000011b27717f8f70a0000000000015e5d366ad97b5c00000000000a2ae58f53096b5400000000001f1d9ec62a8c365780000000000000000000000000000000000000000276b54fe5d000000000000000b072feba7e2770000000000012ac468a8edba5e00000000000d341c03d6970efc000000000048107f1eef68a29b0000000000a896046cd26e32e5
  | 1, 3, 2 => 0x790aaf78858b877e130000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000029f8dd00000000000000000004d5c2f630000000000000000025206ad16000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019426038ae00000000000000047b7b6b49b00000000000000038bf50260dae00000000000000f01145514ce58000000000000000000000000000000000000000000000000000000000000000000004f69b0624f40000000000000126a57abad63850000000000016ad1c1fc9967ae00000000000aaea1f6420a79aa000000000021fea536b6f6072bc0000000000000000000000000000000000000000627bf8e115000000000000001bf6fc142cc277000000000002ef17caf68f405e00000000002138901d9b0568fc0000000000bac27bd520179c9b0000000001bcc6d22a229412e5000000000000000276b54fe5d000000000000000d4ab1ddc176da000000000001c3566bd1a764c100000000001b1ed2cc5f48a2ba0000000000ddffeed776310ebb0000000003caca3b70fb8587ce0000000006e4f66e21288abe65
  | 1, 4, 0 => 0xf104e68801d538ca8dd000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000dfd9f000000000000000000019c96521000000000000000000c60239b200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000762147c570000000000000001362e81bbd8000000000000000f29def6a7d700000000000000416598d47372c000000000000000000000000000000000000000000000000000000000000000000000e8d0052b8ca0000000000000311000c8479c00000000000003bd53a60b98ed6800000000001a3925ad9ba52d6800000000004dc3da9e601b6798000000000000000000000000000000000000000006e08b16e357cb000000000001d25d9a416379f2f0000000002fbc31ffe5e65e5f200000000214362995fa503222e00000000aa39f7d359c14ce71f000000018576ec0b8bb3b91dbf
  | 1, 4, 1 => 0x13188fa5d839ff10036630000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006fecf80000000000000000000ce4b29080000000000000000063011cd900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000490e42e2b8000000000000000c704742f6c0000000000000009c891000e6b8000000000000029cdf8b842396000000000000000000000000000000000000000000000000000000000000000000000ea894a5b36500000000000003329409a876e00000000000003eaf34eb7ff1eb400000000001c7832dfa771a6b400000000005615c5b1c5d563cc000000000000000000000000000000000000000011fd45de2a75e5800000000004cb8fb6657d7bf978000000007dcdd4a7472be92f90000000056be6bd3fc07c7311700000001cc3f566aedb6e7e38f800000042081d084e432294edf80000000000006e08b16e357cb000000000002324fa64e16f3b520000000004834b987c868df54f0000000043ed92e2ac9213541c00000002182a3c278c6a5f3d2900000008c5ff4f80afa95564a80000000f931d51ac5566204c3d
  | 1, 5, 0 => 0x2c17cc73dc3acb9f9e3b1bb000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000117d06c000000000000000000203bbe69400000000000000000f782c81e80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c4e222491000000000000000204f82d8e68000000000000001945c8f06d11000000000000006cfea96215bf400000000000000000000000000000000000000000000000000000000000000000000246080cecdf900000000000007aa801f4b3060000000000000959511f1cfe51840000000000418ede32051cf1840000000000c269a28bf04482fc00000000000000000000000000000000000000002c8006f07b73e780000000000b7a4a53107445fa400000000127a4c70d5ab28c9e800000000cae65b5d2894016a040000000404ea1f85c9eff16980000000091ca980ee7c5bda658600000000000010a581196df4079200000000052955584e6c2479b2a0000000a69062d6060282c36950000009a0b5bc80b107639ef08000004b0414f7df3626a8428cf0000130cf2cf60abd70e8808e60000216e01d63df90792d8661f
  | 2, 2, 0 => 0xe9b4752f6af12d7f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e947240000000000000000000895c46e2000000000000000002a17dba6f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000027ec9cd3d00000000000000004205ad7650a800000000000001a73fad5c303800000000000005781567deb820000000000000000000000000000000000000000000000000000000000000000000001b54d04058c10000000000000484cb560c859a4000000000003b8ecd861608fd60000000000116ccff7a53fa4e400000000002a70365c08231311
  | 2, 2, 1 => 0x1144ac8dbbd4d58e79000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000074a392000000000000000000044ae237100000000000000000150bedd378000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000228ac0a9e8000000000000000335b28385854000000000000015f9d0ac7c81c0000000000000463555ae22c1000000000000000000000000000000000000000000000000000000000000000000000359704f3fc6080000000000007dc08ddbf00cd20000000000060c194f39a46feb00000000001f3d75efafebca7200000000004cd2d40e5a71618880000000000000000000000000000000000000001b54d04058c1000000000000056dd6e44ee0185000000000006345ddd0009627a0000000000331be40dccb5d61e0000000000cf0c99dd2683740d00000000017cf1d6cc3a886847
  | 2, 2, 2 => 0x14cfc9d0dc082dfa52b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003a51c90000000000000000000225711b8800000000000000000a85f6e9bc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000188f9974f400000000000000022d9bcdac42a00000000000000f5cd1f70bc0e00000000000003055000ea7e08000000000000000000000000000000000000000000000000000000000000000000003d564323e630400000000000087c83f0ffdf6690000000000067013ebd6d44bf58000000000225dcdf5edebe139000000000057c6324b90009cc4400000000000000000000000000000000000000043416d1428c10000000000000c80c2725b5198500000000000dcd0d6cd13b7a7a000000000072f6ceca0777a61e0000000001eeb1d08c636cfc0d0000000003cc0091bc0eca5047000000000000001b54d04058c10000000000000656e272913a96600000000000930615149006aad00000000006aa6d9132a5b292c00000000029e7d713b914fa3330000000008dd69318cf597f3aa000000000d4ae7159b683ebd2f
  | 2, 3, 0 => 0x3cfb433f5e7ff70e93dd000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000015deab60000000000000000000ce0a6a53000000000000000003f23c97a68000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000990c3a0020000000000000000dc6e9097597e0000000000000541293a7b370a000000000000107c97927e225400000000000000000000000000000000000000000000000000000000000000000000fab53fba8fb280000000000023c0e566df6baf800000000001a4fb4c6824e3be40000000000754073bf241e005c00000000010e3237afcf1b2c060000000000000000000000000000000000000000707ce72946837000000000001544a75f6e03ccb6100000000172c7d71b3fcadee3400000000b20249843664206d6a0000000272f4290eeecc307e810000000442fd908d160784575d
  | 2, 3, 1 => 0x46a0ffc4cef082231c51700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000aef55b000000000000000000067053529800000000000000001f91e4bd340000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006264c8601000000000000000089bbc28774bf0000000000000372906b6423850000000000000ab93bc3ab492a000000000000000000000000000000000000000000000000000000000000000000011666d9dd67d940000000000025225592235c57c00000000001aba5a972f9e4bf20000000000803251e6a2865a2e00000000012c7fff8a211a5403000000000000000000000000000000000000000132f3b34f32f438000000000036a648c086be4d9b0800000003954b0432b5414531a00000001b9f80825f368fd48b50000000695eeea77df9dca7d408000000bd13ea7ef5937327bae800000000000707ce729468370000000000018cc969d1137b035600000000221c5dfc99b6813fd5000000017424629df05a14e70600000008651b6544e2354de07700000019aeae7abb469296028c000000244896d65550727661fb
  | 2, 4, 0 => 0xbabe53bd433e9641a4d980f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001d28e48000000000000000000112b88dc400000000000000000542fb74de00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011e2225965800000000000000197da4a738aa800000000000009aeb29e4855f80000000000001e3d24710ce89800000000000000000000000000000000000000000000000000000000000000000003365502476d950000000000006d258ed0487511000000000004e212ea16a1f899800000000015b69b324c56802e000000000031aa914103d7ac6cc00000000000000000000000000000000000000037db20fe1d72c8600000000009cb4fcddfb02790ac00000000a1c6ae0b6db84ad66000000004c1334626890dda4cf800000010b092871d99fe4c79940000001d2f8476030d53ef8fa800000000000139fef55f708ecb410000000043dcfb1bb360a9b8f2e0000005ac9f0267f08dcb3d71f000003c604a8d7ab0e614fbacc0000155032200073bc157e564b00003d0d3cdc25dca95645aa9e000054d0b0c37db35d00a3c1fd
  | 3, 3, 0 => 0xf633935b95c48b6476084470000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020ce0110000000000000000001350f9f7c800000000000000005eb5ae379c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000171504d23cc00000000000000200beeb7bd7000000000000000c0b2c696238a00000000000002527968dc548b40000000000000000000000000000000000000000000000000000000000000000000505e772cea1c6400000000000aa00f4fe5c9f650000000000074bc75152e77eee80000000001ed1a45d2dbba5a6c00000000043f46ade8d2127d4400000000000000000000000000000000000000056b677538e9b7300000000000ef67fa033ea195e7800000000f0d84a0ecbcffca58400000006c26719a0193363de0c000000168610a2528628c5b7bc000000258880ddcbacb2d8d55c000000000001cef7e5e9a59711000000000061c89b485cd1f9d0ad600000080c5bc4656b9f7598d370000053099888c89a6f6fd52f400001b99c0b54ddf1bf95d6af700004b5c30f9bed95021461916000064aefc5e538bed3b360539
  | _, _, _ => 0

theorem checkWW110 : rates 32 false false 1 1 0 flagged = codeWW 1 1 0 ∧ codeWW 1 1 0 < width^50 := by
  decide +kernel

theorem checkWW111 : rates 32 false false 1 1 1 flagged = codeWW 1 1 1 ∧ codeWW 1 1 1 < width^50 := by
  decide +kernel

theorem checkWW112 : rates 32 false false 1 1 2 flagged = codeWW 1 1 2 ∧ codeWW 1 1 2 < width^50 := by
  decide +kernel

theorem checkWW113 : rates 32 false false 1 1 3 flagged = codeWW 1 1 3 ∧ codeWW 1 1 3 < width^50 := by
  decide +kernel

theorem checkWW114 : rates 32 false false 1 1 4 flagged = codeWW 1 1 4 ∧ codeWW 1 1 4 < width^50 := by
  decide +kernel

theorem checkWW120 : rates 32 false false 1 2 0 flagged = codeWW 1 2 0 ∧ codeWW 1 2 0 < width^50 := by
  decide +kernel

theorem checkWW121 : rates 32 false false 1 2 1 flagged = codeWW 1 2 1 ∧ codeWW 1 2 1 < width^50 := by
  decide +kernel

theorem checkWW122 : rates 32 false false 1 2 2 flagged = codeWW 1 2 2 ∧ codeWW 1 2 2 < width^50 := by
  decide +kernel

theorem checkWW123 : rates 32 false false 1 2 3 flagged = codeWW 1 2 3 ∧ codeWW 1 2 3 < width^50 := by
  decide +kernel

theorem checkWW130 : rates 32 false false 1 3 0 flagged = codeWW 1 3 0 ∧ codeWW 1 3 0 < width^50 := by
  decide +kernel

theorem checkWW131 : rates 32 false false 1 3 1 flagged = codeWW 1 3 1 ∧ codeWW 1 3 1 < width^50 := by
  decide +kernel

theorem checkWW132 : rates 32 false false 1 3 2 flagged = codeWW 1 3 2 ∧ codeWW 1 3 2 < width^50 := by
  decide +kernel

theorem checkWW140 : rates 32 false false 1 4 0 flagged = codeWW 1 4 0 ∧ codeWW 1 4 0 < width^50 := by
  decide +kernel

theorem checkWW141 : rates 32 false false 1 4 1 flagged = codeWW 1 4 1 ∧ codeWW 1 4 1 < width^50 := by
  decide +kernel

theorem checkWW150 : rates 32 false false 1 5 0 flagged = codeWW 1 5 0 ∧ codeWW 1 5 0 < width^50 := by
  decide +kernel

theorem checkWW220 : rates 32 false false 2 2 0 flagged = codeWW 2 2 0 ∧ codeWW 2 2 0 < width^50 := by
  decide +kernel

theorem checkWW221 : rates 32 false false 2 2 1 flagged = codeWW 2 2 1 ∧ codeWW 2 2 1 < width^50 := by
  decide +kernel

theorem checkWW222 : rates 32 false false 2 2 2 flagged = codeWW 2 2 2 ∧ codeWW 2 2 2 < width^50 := by
  decide +kernel

theorem checkWW230 : rates 32 false false 2 3 0 flagged = codeWW 2 3 0 ∧ codeWW 2 3 0 < width^50 := by
  decide +kernel

theorem checkWW231 : rates 32 false false 2 3 1 flagged = codeWW 2 3 1 ∧ codeWW 2 3 1 < width^50 := by
  decide +kernel

theorem checkWW240 : rates 32 false false 2 4 0 flagged = codeWW 2 4 0 ∧ codeWW 2 4 0 < width^50 := by
  decide +kernel

theorem checkWW330 : rates 32 false false 3 3 0 flagged = codeWW 3 3 0 ∧ codeWW 3 3 0 < width^50 := by
  decide +kernel

theorem proofWW (x y z : ℕ) (hx : 0 < x) (hy : 0 < y) (o : x ≤ y) (e : x+y+z ≤ 6) :
    rates 32 false false x y z flagged = codeWW x y z ∧ codeWW x y z < width^50 := by
  obtain rfl | rfl | rfl : x = 1 ∨ x = 2 ∨ x = 3 := by omega
  · obtain rfl | rfl | rfl | rfl | rfl : y = 1 ∨ y = 2 ∨ y = 3 ∨ y = 4 ∨ y = 5 := by omega
    · obtain rfl | rfl | rfl | rfl | rfl : z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 := by omega
      · exact checkWW110
      · exact checkWW111
      · exact checkWW112
      · exact checkWW113
      · exact checkWW114
    · obtain rfl | rfl | rfl | rfl : z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 := by omega
      · exact checkWW120
      · exact checkWW121
      · exact checkWW122
      · exact checkWW123
    · obtain rfl | rfl | rfl : z = 0 ∨ z = 1 ∨ z = 2 := by omega
      · exact checkWW130
      · exact checkWW131
      · exact checkWW132
    · obtain rfl | rfl : z = 0 ∨ z = 1 := by omega
      · exact checkWW140
      · exact checkWW141
    · obtain rfl : z = 0 := by omega
      exact checkWW150
  · obtain rfl | rfl | rfl : y = 2 ∨ y = 3 ∨ y = 4 := by omega
    · obtain rfl | rfl | rfl : z = 0 ∨ z = 1 ∨ z = 2 := by omega
      · exact checkWW220
      · exact checkWW221
      · exact checkWW222
    · obtain rfl | rfl : z = 0 ∨ z = 1 := by omega
      · exact checkWW230
      · exact checkWW231
    · obtain rfl : z = 0 := by omega
      exact checkWW240
  · obtain rfl : y = 3 := by omega
    obtain rfl : z = 0 := by omega
    exact checkWW330

end Matched

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Use symmetry of the two direct classes to avoid duplicate cells.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
open Live (population Pop portion nextState)
open Invoice.Fast (Sheet)
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 960000
attribute [local instance 10] Classical.propDecidable

namespace Matched
variable {q U : ℕ} {a b : Marks q} {s t : Bool}

def ordered (f : ℕ → ℕ → ℕ → ℕ) (x y z : ℕ) := if x ≤ y then f x y z else f y x z

def checkedWords : Words := fun U s t x y z =>
  if U = 16 then
    if s then (if t then ordered codeSS x y z else codeRS y x z)
    else (if t then codeRS x y z else ordered codeRR x y z)
  else ordered codeWW x y z

theorem ordered_ok (U : ℕ) (s : Bool) (f : ℕ → ℕ → ℕ → ℕ)
    (ok : ∀ x y z, 0 < x → 0 < y → x ≤ y → x+y+z ≤ 6 →
      rates U s s x y z flagged = f x y z ∧ f x y z < width^50)
    (x y z : ℕ) (hx : 0 < x) (hy : 0 < y) (e : x+y+z ≤ 6) :
    tariffs U s s x y z flagged = ordered f x y z ∧ ordered f x y z < width^50 := by
  by_cases o : x ≤ y
  · rw [ordered,if_pos o,← rates_eq _ _ _ _ _ _ e]
    exact ok _ _ _ hx hy o e
  · have l : y+x+z ≤ 6 := by omega
    rw [ordered,if_neg o,swap,← rates_eq _ _ _ _ _ _ l]
    exact ok _ _ _ hy hx (by omega) l

theorem verified_words : Verified checkedWords := by
  intro U s t x y z hx hy e
  unfold checkedWords
  by_cases u : U = 16
  · subst U
    cases s <;> cases t <;> simp only [if_true,Bool.false_eq_true,if_false]
    · exact ordered_ok _ _ _ proofRR x y z hx hy e
    · rw [← rates_eq _ _ _ _ _ _ e]
      exact proofRS x y z hx hy e
    · have l : y+x+z ≤ 6 := by omega
      rw [swap,← rates_eq _ _ _ _ _ _ l]
      exact proofRS y x z hy hx l
    · exact ordered_ok _ _ _ proofSS x y z hx hy e
  · rw [if_neg u,wide _ _ _ _ _ _ u]
    exact ordered_ok _ _ _ proofWW x y z hx hy e

def matched := billed checkedWords

theorem cover (Z : Sheet) (H : standing q U Paired.start (Invoice.Fast.Card.main q Z).offer)
    (h : relation 1 a b) (s t : Bool) :
    atTwo 1 (leaf U s) (leaf U t) (walk U s t 6 Paired.start) a b False 0 0 ≤
      Fixed.val Fixed.two (matched U s t Z (population a 0) (population b 0)
        (population a 1 - population b 0) (population a 2) (population a 3)) :=
  billed_ok verified_words Z H h s t

end Matched

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Apply the nine certified cells to any pair of aligned populations.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
open Live (population Pop portion nextState)
open Invoice.Fast (Sheet)
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 960000
attribute [local instance 10] Classical.propDecidable

namespace Twin
variable {q U : ℕ} {a b : Marks q} {s t : Bool}

def checkedWords (x y : ℕ) := if x ≤ y then codeFF x y 0 else codeFF y x 0

theorem verified_words : Verified checkedWords := by
  intro x y hx hy e
  unfold checkedWords
  split
  next o =>
    rw [← rates_eq x y e]
    exact proofFF x y 0 hx hy o rfl e
  next o =>
    rw [swap,← rates_eq y x (by omega)]
    exact proofFF y x 0 hy hx (by omega) rfl (by omega)

def matched := billed checkedWords

theorem cover (W : Table) (H : Supports q s t W)
    (h : relation 1 a b) (A : population a 1 = population b 0) (B : population b 1 = population a 0) :
    atTwo 0 (face 64 s) (face 64 t) (leaves 64 s t) a b False 0 0 ≤
      Fixed.val Fixed.two (matched W (population a 0) (population b 0)
        (population a 2) (population a 3)) := billed_ok verified_words W H h A B

end Twin

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
