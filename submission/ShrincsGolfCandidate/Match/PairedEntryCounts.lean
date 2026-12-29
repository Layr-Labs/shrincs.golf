import ShrincsGolfCandidate.Match.PairedCard
import ShrincsGolfCandidate.Match.PairedGrossInvoice
import ShrincsGolfCandidate.Match.PairedOpening5
open Lean in
local elab "h6% " s:str : term => do
  let mut x := 0
  for c in s.getString.toUTF8 do
    let v := c.toNat
    let d := if 65 ≤ v && v ≤ 90 then v-65 else if 97 ≤ v && v ≤ 122 then v-71 else if 48 ≤ v && v ≤ 57 then v+4 else if v == 43 then 62 else 63
    x := (x <<< 6) + d
  return mkRawNatLit (x >>> (s.getString.utf8ByteSize*6%8))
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
  | 1, 1, 0 => (h6% "BbbYnSMAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAI/QBAAAAAAAAAAAAPS0LDIAAAAAAAAAAATBlKDt")
  | 1, 2, 0 => (h6% "Ao/DB0htsQAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAMOgrqgwAAAAAAAAAFlF60TLcAAAAAAAAAGiHVi81YgAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAADQYdE9AAAAAAAAAABodD37YDAAAAAAAAAHEsp3/LVwAAAAAAAAGY+Fyfxj0")
  | 1, 3, 0 => (h6% "oWQPF9y3TlsAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAL5+VVdSYYAAAAAAAEGwt5oNw+WAAAAAAAEr4cpRwEmRQAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAHUZKrLurIAAAAAAAC0mnN6E8I7AAAAAAAK4fQ1tKFqjwAAAAAAJjKDijdcvNkAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA28+I2BOAAAAAAAAAb/xIzC3PuAAAAAAAC/ZeAbIC+2wAAAAAAGtm3PkYMF7MAAAAAAEvsX7n/ddtJ")
  | 1, 4, 0 => (h6% "HxKftA+p6h4rIQAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAABz2P5Is6MyYAAAAAAkuor11DcSI2AAAAAAphNa70l2D0DQAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAABwVlMD1Sc1sAAAAAAn/4RMoPQ6R6gAAAACURaupXUNYh8IAAAACCo3zLLbEnv+2AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAeq6aThpeNoAAAAAAN4gZUOhieN+AAAAABXgc0PtQWqRJQAAAAC8Guv8z3i/+LMAAAACFFWjE1HjTQWjAAAAAAAAAAAAAAAAAAAAAAAAACd3inrtlGYAAAAAABbyw3geaTCzQAAAAANQlKDzEnswpIAAAAAwvezRWdEeeegAAAABLisiyVAmlBG/wAAAAsQ2H8vZqvfac0")
  | 1, 5, 0 => (h6% "BVaTwAQ9m+3QNpmjAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAPAKJsY0IEg2mgAAAEklNH96zSLT4yoAAAFJHlqgUygfkqZLAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAATe+/0zIRauPPAAAAGvLg6tEf+hE7FIAAAYqSerUXj0S+MoKAAAWCjBF+7RwzxspngAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAIVuBhlc4AipbAAAADomRh57dtynoWQAAAWT4b6rB0S8ZElWAAAvnMCdHAuXgCYBkgAAiPhJpsZvJKRWPpYAAAAAAAAAAAAAAAAAAAAAABgvWlJCjlVeRgAAAA0WD8T17zjQBxMAAAHIBQVxtRp0eFDaAAAZWSNRX5dBVl9OKAAAm9O8MgQn2wangCEAAXH0mdaiRfq0dEL3AAAAAAGGHbOVHh2m0AAAAAEEPbEzyz9EqygAAAAvT6wg1B1CRkNCAAADwS88OSuemuxvTgAAJdkQR4CD8NHWlrEAALdc1glNVeOii/ezAAFv3V+lPImlw+I7sQ")
  | 2, 2, 0 => (h6% "AR8OcXKZq1I3AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAQocjnQKwkAAAAAAACCRl84J0LyAAAAAAACPBVhqTHbcQAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAI27DbDQbgAAAAAAABqrpLot3ijAAAAAAAFD+NMSzoJpQAAAAAAEU7yBe1TYBcAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAABLfE8RSJAAAAAAAAASTgFVLZlpAAAAAAABfDQygzJQP4AAAAAAC7xp/QgtHIAAAAAAACDqJasDmxhSQ")
  | 2, 3, 0 => (h6% "RMYpHd7SX39dIQAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAQMgpx2uD/OSAAAAABf3GBXbgzdilAAAAABmZqTUT5ZSpeoAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAORLO2U3yJDOAAAAACKkgpyuGcuUzQAAAAFu8WwwWDiqTwsAAAAEwDvDUZ+BW9/xAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAD0bOwI0f9hIAAAAAA0pDxeZZGTTsAAAAADzm3pvHJkJgb4AAAAGzqQLoDZMy7l2AAAAEmxcSt3Oy+b6LQAAAAAAAAAAAAAAAAAAAAAAAAT6AjYaqiWAAAAAAAFr6jCmpNMTwwAAAAAmk6EGJYWBZ/oAAAAB26LLjjEc/flJAAAACkDmA0yiR204igAAABdzgvOf65hAWBE")
  | 2, 4, 0 => (h6% "DNlHOV+IV8NYep2XAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAACdlkrJ6oYAkByAAAANZj8YoL00BqhVAAAAOKw5jAMUL/TqhoAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAADCxvacz9DunnJAAAAbdq/YrnoK5pVKAAABFYdZEG/uWW1AXQAAA5NSzWSzlI0RMhaAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAABSaihb2MKHrJKAAAAQql3IpqhuDepYQAABJU94tbha8iRONcAAB+E6F35BpZbPyQmAABUqVTWgyHdoArYmoAAAAAAAAAAAAAAAAAAAAAAOdzeNGjLcvv6AAAAD3uJBJbYqEYmkoAAAYxK4TwgjiPVImoAABI8a7XUeKsnyix7AABg+PpeVIZD8PwG0oAA2wzQS5fqiA3LOOaAAAAAA5L959AftSk4AAAAATXelnjotaJTIYAAACk8OCSG9anw93hAAALBBqQym2z20kL5AAAYnkJ9HrplbWxfRMAAa9SAKD+ArRLJpwgAANHe29XR/HTqPYNCQ")
  | 3, 3, 0 => (h6% "EBfLL7DCr4jjizD/AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAD8U6wIVI9gDYiQAAARomr+id7gslT8IAAASULkxDrLVBPfdJAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAE2Nz+JY5L/BFlgAAAnWVrmon9gNV0pYAABasWfo6vxzqs+AyAABI3UxWuuL55ylm4gAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAACDvdBIJwRUjLkQAAAYhY3sXpWzr9DFYAABkVimy4s9i6jH7qAACicuijMMgOzEn+ZgABqdU3EF/dFPH8X8sAAAAAAAAAAAAAAAAAAAAAAWX1W0xAerOR4AAAAFsDg6TVHUhfdagAAAim6sgw7QRmYexaAABgqQf6EBRSZ8MRDgAB6+32f/blCnF1ntgABEE1vlD8M/yRMcNKAAAAABT/hfdd1vHxAAAAAAbpakhcoKzS8gYAAADlQEb54ggJ8uWKAAAOz2PHr3T2M0MFhgAAfy5Mo01edPmjrdgAAhqpAZx0Rj9Brh4oAAQIqTVl/C8iEr78AQ")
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
  | 1, 1, 0 => (h6% "AbbLzVcAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAACcpBAAAAAAAAAAAADHFUUIAAAAAAAAAAAGE31MR")
  | 1, 1, 1 => (h6% "JetnfY0AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAABOUggAAAAAAAAAAABjiqKEAAAAAAAAAAADCb6mIgAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAJykEAAAAAAAAAAAAS5Lv+wAAAAAAAAAABE1BNk8AAAAAAAAAABOcDcOH")
  | 1, 1, 2 => (h6% "A4u4djrXAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAJykEAAAAAAAAAAAAMcVRQgAAAAAAAAAAAYTfUxEAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAACcpBAAAAAAAAAAAAEuS7/sAAAAAAAAAAARNQTZPAAAAAAAAAAATnA3DhwAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAJykEAAAAAAAAAAAAZWCOtAAAAAAAAAAACOop3aQAAAAAAAAAAE+YF4G8AAAAAAAAAAFBzSigrw")
  | 1, 1, 3 => (h6% "VM4llCwdAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAE5SCAAAAAAAAAAAAGOKooQAAAAAAAAAAAMJvqYiAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAB1ewwAAAAAAAAAAADiuM/xAAAAAAAAAAAM58Oi7QAAAAAAAAAAOtQpSpUAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAOr2GAAAAAAAAAAAAmBDWDgAAAAAAAAAADV8+zHYAAAAAAAAAAHdkI0KaAAAAAAAAAAHis7zxBoAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAnKQQAAAAAAAAAAAB/Li1tAAAAAAAAAAAPW5lJEAAAAAAAAAAAz9Fhbr4AAAAAAAAABht/hwpDAAAAAAAAABG8pKsLMw")
  | 1, 1, 4 => (h6% "B6bMmxkDxwAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAnKQQAAAAAAAAAAAAxxVFCAAAAAAAAAAABhN9TEQAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAATlIIAAAAAAAAAAAAlyXf9gAAAAAAAAAACJqCbJ4AAAAAAAAAACc4G4cOAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAADq9hgAAAAAAAAAAAJgQ1g4AAAAAAAAAAA1fPsx2AAAAAAAAAAB3ZCNCmgAAAAAAAAAB4rO88QaAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAATlIIAAAAAAAAAAAA/lxa2gAAAAAAAAAAHrcykiAAAAAAAAAAAZ+iwt18AAAAAAAAAAw2/w4UhgAAAAAAAAAjeUlWFmYAAAAAAAAAAAAAAnKQQAAAAAAAAAAACY+8wmAAAAAAAAAAAXoY94kwAAAAAAAAABsCUvvqwAAAAAAAAAEkR5J+N1AAAAAAAAAGSdyO3iugAAAAAAAADSA3jc2A8")
  | 1, 2, 0 => (h6% "AVmgLU2EDQAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAASDyeQAAAAAAAAAAAFVmhjkAAAAAAAAAAAIch98agAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAB0bv8swAAAAAAAAAAougx1PRAAAAAAAAACUSEgOTAQAAAAAAAACVN12fim8")
  | 1, 2, 1 => (h6% "G3fkQQytvwAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAJB5PIAAAAAAAAAAACqzQxyAAAAAAAAAAAEOQ++NQAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAACCdB3WYAAAAAAAAAA2FORFfogAAAAAAAACwZsZxngIAAAAAAAACoWyo6MzeAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAHRu/yzAAAAAAAAAADat4I/yQAAAAAAAAAS/172sZ4AAAAAAAAAj3OK5WmqgAAAAAAAAaGoq89TkU")
  | 1, 2, 2 => (h6% "AkMQoh6psTUAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAABIPJ5AAAAAAAAAAAAVWaGOQAAAAAAAAAAAhyH3xqAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAZVheCzAAAAAAAAAAK+ZhKC9EAAAAAAAAAi1S0bgsBAAAAAAAAAgw1S0lCbwAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAC8q51swAAAAAAAAABkw/sXckAAAAAAAAAIKAwkN2eAAAAAAAAAPNMOH5RqoAAAAAAAAL0FsmTxxFAAAAAAAAAAAAAAAAAAAAAAAAAAAAAHRu/yzAAAAAAAAAAEShtKqncAAAAAAAAAf7/rhDwEAAAAAAAABcF22JGD5AAAAAAAACAlrLPSiqUAAAAAAABKZu7yFVC1")
  | 1, 2, 3 => (h6% "L+fjyAQbzZ8AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAkHk8gAAAAAAAAAAAKrNDHIAAAAAAAAAAAQ5D741AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAARLtWlZgAAAAAAAAAHmEoFs+iAAAAAAAAAXzsC0aOAgAAAAAAAAWPaIQ8PN4AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAADDrizBkAAAAAAAAABuI5A3NbAAAAAAAAAIrDBoEc2gAAAAAAAAQFbrJFrP+AAAAAAAAM0462CK+zwAAAAAAAAAAAAAAAAAAAAAAAAAAAAPbjHQMgAAAAAAAAAKFm5gQbKAAAAAAAABHunaLPoGAAAAAAAADNFBEAz51gAAAAAAAErMmP6V7feAAAAAAAC1kCEI828PgAAAAAAAAAAAdG7/LMAAAAAAAAAAUpWIxVygAAAAAAAADAWWD/86UAAAAAAAALvsamv8aKAAAAAAAAYc6WoZyogwAAAAAAAbGEr5CEtW4AAAAAAAMTaoK5PyUx")
  | 1, 3, 0 => (h6% "XkuDJcxVPIsAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAbFrtYAAAAAAAAAAAIAZyVWAAAAAAAAAAAMqy86nwAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAALKS/yYoAAAAAAAAADQoz2dlfAAAAAAAAAK+h00yxBwAAAAAAAAKaKMgfH/0AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAe2+E5KTQAAAAAAAALd+wEItJkAAAAAAAA9TPqyuOO3gAAAAAABrveNJtYBOQAAAAAABJsZu9eft0x")
  | 1, 3, 1 => (h6% "B19BVeRC0AHJAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAADYtdrAAAAAAAAAAABADOSqwAAAAAAAAAABlWXnU+AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAB0YDrrFAAAAAAAAAAmuVr3xr4AAAAAAAAB+KeaORYOAAAAAAAAB2bOdLzT+gAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAPBKwZh6aAAAAAAAAF22saGkBMgAAAAAAAejm9oXei28AAAAAAA2YaEHXYNhyAAAAAAAlrWnT5KFZmIAAAAAAAAAAAAAAAAAAAAAAAAAAAe2+E5KTQAAAAAAAAOZURoGev1AAAAAAABmrJ3B14yrgAAAAAAEa73Mb0Whp4AAAAAAFsNpv597kqtAAAAAADFOYFmjSWUTw")
  | 1, 3, 2 => (h6% "lTtSpA9VEgX7AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAABsWu1gAAAAAAAAAAAgBnJVYAAAAAAAAAAAyrLzqfAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAABHu3shigAAAAAAAAAZrycd7V8AAAAAAAABSQXG7GUHAAAAAAAABMylrJ2z/QAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAOyFm7dRNAAAAAAAAGOHD5BRMmQAAAAAAAf1e5XAtp7eAAAAAAA5AhMZF+tc5AAAAAAApAOTKp7aiTEAAAAAAAAAAAAAAAAAAAAAAAAAABLgKECszQAAAAAAAAkvn1a77z1AAAAAAAECVpXs9BKrgAAAAAALFLwuHuo0p4AAAAAAOlvsdicxkGtAAAAAAID2Y0A3qaHTwAAAAAAAAAB7b4TkpNAAAAAAAABFSnMwRBYYAAAAAAAJo6tr20CilAAAAAAAkKQe07MQ3CAAAAAABGaY87PamEgMAAAAABImoLcdsNuP6AAAAAAfRsd7vstr3xw")
  | 1, 4, 0 => (h6% "Ex/bZnDOA1xpvQAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAJB5PIAAAAAAAAAAACqzQxyAAAAAAAAAAAEOQ++NQAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAFlJf5MUAAAAAAAAABoUZ7OyvgAAAAAAAAFfQ6aZYg4AAAAAAAAFNFGQPj/6AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAtsMzawY4AAAAAAAAP3Z3ZN+pwAAAAAAABRuqrqAx22AAAAAAACMDvF+srNHgAAAAAABeQRCaxshcNAAAAAAAAAAAAAAAAAAAAAAAAAAABXmqCOWHTMAAAAAAAlRMpV4qmeVwAAAAAEDD5vA3eHXzYAAAAAK+MdQtpfrqdGAAAAANa6T9Kk68+PnwAAAAHHdzxbbdm+AH8")
  | 1, 4, 1 => (h6% "AXnKuqRmMAa6mZ8AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAABIPJ5AAAAAAAAAAAAVWaGOQAAAAAAAAAAAhyH3xqAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA1rFORigAAAAAAAAARQS+bNV8AAAAAAAAA4sMkge0HAAAAAAAAA1WnvvP7/QAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAALSrGUiXHAAAAAAAAEMeqH8fBOAAAAAAAAVqb1mQ8nWwAAAAAAAl9tB+6cAU8AAAAAAAaA71Bc4oBBoAAAAAAAAAAAAAAAAAAAAAAAAAAA4pCDsjJyZgAAAAAAYpj7+JkbQyuAAAAACqNFMDLiC+ebAAAAAHKXtVSQKjSzowAAAAI/06H/qHurm8+AAAAEysi45O0Alpw/gAAAAAAABXmqCOWHTMAAAAAAAs2p6zFSYPSgAAAAAGFgeoF56eRl8AAAAAWYe881Uysa54AAAAAqO339/DNa4YIQAAAAp9F0wlPxkp+kQAAAARqBHq0N8LVYBl")
  | 1, 5, 0 => (h6% "A2rmCJpSMVLqOtgLAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAC0l4ugAAAAAAAAAAA1YBPjoAAAAAAAAAABUdTrcJAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAACUz9SfzAAAAAAAAAArd1eA1JIAAAAAAAACSXDAVPjCAAAAAAAACKyH8Ge/9gAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAcjoAIuPjAAAAAAAAJ6oKnwvKGAAAAAAAAzFKrSQfKRwAAAAAABXiVbvL7AMsAAAAAAA66KpgvD05oIAAAAAAAAAAAAAAAAAAAAAAAAAACOJLwbWS/zgAAAAAA6aftmnNIExcAAAAAGNzGjiQC1DySAAAAAQnLdGk0pqEeZgAAAAUIvVrsNyKa/ZcAAAAKmCgJw12oveT7AAAAAAAADWbfPOOqFUpAAAAABog7eQMA2dPwYAAAAN9ra9U2tmH1yvAAAAyi1pu8WFpy5fbAAABeGGc9X0vuXNuV8AABbGuvRfF5Lz5giGAAAl7R6MuVUKe/PWYQ")
  | 2, 2, 0 => (h6% "891MQT+vRUMAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAIVAW8QAAAAAAAAAAAkoljCIAAAAAAAAAAAsYJnXZAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAABrY7LDtgAAAAAAAAANutgDjJEAAAAAAAAAcO2speOhAAAAAAAAAW6IzH5hswAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAFaMAHXQ6QAAAAAAAA+NQRmTnKEAAAAAAADerO1hy7L5gAAAAAAEn4GK/tP90QAAAAAACwvZZD/pAvx")
  | 2, 2, 1 => (h6% "EgTIfk3eR5XVAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAABCoC3iAAAAAAAAAAAElEsYRAAAAAAAAAAAFjBM67IAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAVwHwUtsAAAAAAAAACxSE3Z9IgAAAAAAAAF2JF02A0IAAAAAAAAEmNphMd9mAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAACWqbL+nnSAAAAAAAAabhIFk7ZQgAAAAAABdb5UryBNfMAAAAAACEPBdKnBTOiAAAAAABQLSoGav25+IAAAAAAAAAAAAAAAAAAAAAAAAAAFaMAHXQ6QAAAAAAABLYf6rIIA1AAAAAAAFznnBso/KEgAAAAAAM24FDaKpQwYAAAAAANn+iAqOEzANAAAAAAGMLJzdFfYqvw")
  | 2, 2, 2 => (h6% "AVsQGAaxHfCi7wAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAIVAW8QAAAAAAAAAAAkoljCIAAAAAAAAAAAsYJnXZAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAADwpA6HtgAAAAAAAAAelzty8JEAAAAAAAABBTawkB+hAAAAAAAAAypRlLN9swAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAolbJ0io6QAAAAAAAHK7N6r7PKEAAAAAAAZNrOCXDYL5gAAAAAAkTrogSoE10QAAAAAAW34jMdqwtvxAAAAAAAAAAAAAAAAAAAAAAAAAADB77M5hukAAAAAAAAqbIqYz18NQAAAAAADQ4CrJ2BmhIAAAAAAHTeWzLNQtMGAAAAAAIIOfYUcnGkDQAAAAAD8hh1n68qXr8AAAAAAAAAFaMAHXQ6QAAAAAAABYjvjv8o3mAAAAAAAIn+wt81lpTQAAAAAAaeUTRXS48zQAAAAAArOQUXBjgrN7AAAAAAlKa3pPDyiLWgAAAAANzBfvvawjaX8")
  | 2, 3, 0 => (h6% "PltCqoW70pU/5QAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAADH4ImmAAAAAAAAAAANvOFIzAAAAAAAAAAAQpDmwxYAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAABmfLR07cAAAAAAAAALThJZsOGQAAAAAAAAV1QBoIbrEAAAAAAAAQ+j4S56rbAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAL2pJ/8wySAAAAAAAB3RFYYZ2RtAAAAAAAGCZYX/bDnxYAAAAAAHjgLFGL0U+sAAAAAAEUXjdBuOJ8nQAAAAAAAAAAAAAAAAAAAAAAAAAAW8BpUDSlBcAAAAAAEmsIBQbZ1jrwAAAAAVJsAYF4PC2QYAAAAArDw9WIjKWLViAAAAAof0g7pwkV8tgwAAAARfwpfG/oCYf+8")
  | 2, 3, 1 => (h6% "BIRZTUBKEVkDu7sAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAY/BE0wAAAAAAAAAABt5wpGYAAAAAAAAAACFIc2GLAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAP7xi1NbgAAAAAAAABzuyf0nQyAAAAAAAADmQ2S45FYgAAAAAAACxbMNcN/bYAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAADFUUh0hiSQAAAAAAAenU1uEtrNoAAAAAABkHzz7nGEOLAAAAAACEYn19dyO11gAAAAABNBy+CYuW206AAAAAAAAAAAAAAAAAAAAAAAAAAOuJXKdLG6LgAAAAAC4LKNAQMGMteAAAAANDcmUTCM3sqDAAAAAbAWh7UlJFi8sQAAAAbGfm69J2ZXn8GAAAAMFdSNl/9woi73gAAAAAAAW8BpUDSlBcAAAAAAFY//LlHr4WSgAAAAAfO2PJlxzC4WsAAAABZNbDQvqau1dIAAAACGcGDZWU0xQWzQAAABp7vWeSJTurlOAAAAAlNwMnkc6GVsGN")
  | 2, 4, 0 => (h6% "C98NN323rxndVCW7AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAABCoC3iAAAAAAAAAAAElEsYRAAAAAAAAAAAFjBM67IAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAv4zykWTAAAAAAAAAFOTJsvAxAAAAAAAAAKCKTaxRYgAAAAAAAAHxdqjNKSUAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAJamzZ/pCdAAAAAAABaKv7v/uOygAAAAAAEewBUL+R7fUAAAAAAFkogo9gLa9GAAAAAADKous6FqxK64AAAAAAAAAAAAAAAAAAAAAAAAAAsD/0Xj5WYlAAAAAAIV3B3LzVPoaoAAAAAkuNUNyo5WC8cAAAABJNh/zum7VRjdAAAABEX92zAZyjUKooAAAAdvHcdQJTNfCOyAAAAAAABBHg8UKgAyppAAAAAO1LQ4s0iJ+GGYAAABTB/yB8cX5JTyXAAADmErYR1SJIYZddAAAFRAw07O6rQ/jKL8AAD62weRXSjZWNffGAABWu3KsMn8OYlQJIQ")
  | 3, 3, 0 => (h6% "D3OAJEFLVKrETYDDAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAABK9DOeQAAAAAAAAAAFJtR7TIAAAAAAAAAAGPZWiShAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA9w4I0LLgAAAAAAAAGjEdixOTIAAAAAAAAMZ2U8REtqAAAAAAAAJgvrCEWRRgAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAPZFhS5mNFQAAAAAACMVycH6ucUQAAAAAAGkXIz8Y0AniAAAAAAHwbc8gFQWvFAAAAAAERget/r9oUlcAAAAAAAAAAAAAAAAAAAAAAAAABGXBcsWQTcBAAAAAAMvILxlMFI4+IAAAAA1tnyZzE724XkAAAABmDLiMX3Ae1Z5AAAABawXuaC9e58SLIAAAAlziOdFWXxLZU6AAAAAAABhRPLsyXVgbpAAAAAVaKaEwNvdp2+YAAAB0j/Ai6z6NywofAAAE2jSJs/xmuq8ZdAAAGtgSdcWbCHh70V8AAEx8hx4vxRdQ7CN2AABmF1TvNzb2r8/Q0Q")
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
  | 1, 1, 0 => (h6% "AdtzEDsAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAACt6QAAAAAAAAAAAADZk78IAAAAAAAAAAAGk4qY5")
  | 1, 1, 1 => (h6% "KPObRHEAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAABW9IAAAAAAAAAAAABsyd+EAAAAAAAAAAADScVMcgAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAK3pAAAAAAAAAAAAAUpxFIwAAAAAAAAAABKtVYt8AAAAAAAAAABUZ5aBX")
  | 1, 1, 2 => (h6% "A859GXEhAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAK3pAAAAAAAAAAAAANmTvwgAAAAAAAAAAAaTipjkAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAACt6QAAAAAAAAAAAAFKcRSMAAAAAAAAAAASrVWLfAAAAAAAAAAAVGeWgVwAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAK3pAAAAAAAAAAAAAbtOahAAAAAAAAAAACbJqNZIAAAAAAAAAAFXM+ifEAAAAAAAAAAFWMcXGtw")
  | 1, 1, 3 => (h6% "WoPRNx7dAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAFb0gAAAAAAAAAAAAGzJ34QAAAAAAAAAAANJxUxyAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAACCbsAAAAAAAAAAAAD31M9pAAAAAAAAAAAOAgAonQAAAAAAAAAAP02w4QUAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAQTdgAAAAAAAAAAAApj1nxgAAAAAAAAAADoufUFsAAAAAAAAAAICzdzumAAAAAAAAAAIBSqiqEoAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAArekAAAAAAAAAAAACLCu/lAAAAAAAAAAAQuiEeUgAAAAAAAAAA4Ggp81gAAAAAAAAABoKjzW4TAAAAAAAAABKzk9h4ow")
  | 1, 1, 4 => (h6% "CCDJV0AfkQAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAArekAAAAAAAAAAAAA2ZO/CAAAAAAAAAAABpOKmOQAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAVvSAAAAAAAAAAAAApTiKRgAAAAAAAAAACVaqxb4AAAAAAAAAACozy0CuAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAEE3YAAAAAAAAAAAAKY9Z8YAAAAAAAAAAA6Ln1BbAAAAAAAAAACAs3c7pgAAAAAAAAACAUqoqhKAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAVvSAAAAAAAAAAAABFhXfygAAAAAAAAAAIXRCPKQAAAAAAAAAAcDQU+awAAAAAAAAAA0FR5rcJgAAAAAAAAAlZyew8UYAAAAAAAAAAAAAArekAAAAAAAAAAAACnQkVGAAAAAAAAAAAZwnodHwAAAAAAAAAB0zphYCQAAAAAAAAAE4PyDbc3AAAAAAAAAGpiNW8YUgAAAAAAAADcUWGgER8")
  | 1, 2, 0 => (h6% "AWbDsK2KgwAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAQoK2AAAAAAAAAAAAFXui2QAAAAAAAAAAAIjZ3r4AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAACALhvzAAAAAAAAAAAr86AEZnAAAAAAAAACeWB70l/wAAAAAAAACdzmfBXu0")
  | 1, 2, 1 => (h6% "HIPQcPIAZQAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAIUFbAAAAAAAAAAAACr3RbIAAAAAAAAAAAERs718AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAACCmcP5gAAAAAAAAAA3wlSLszgAAAAAAAAC2ged56/4AAAAAAAACupqnF93aAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAIAuG/MAAAAAAAAAADsQzirfQAAAAAAAAAUV03XGHcAAAAAAAAAmEUQY3IkgAAAAAAAAbcLp1ElLs")
  | 1, 2, 2 => (h6% "AliBE6MBdc0AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAABCgrYAAAAAAAAAAAAVe6LZAAAAAAAAAAAAiNnevgAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAYo48/MAAAAAAAAAALMVsipmcAAAAAAAAAjuvfvMX/AAAAAAAAAhzMP1Z+7QAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAADCsNHzAAAAAAAAAABpJjRk30AAAAAAAAAIhlDBnZ3AAAAAAAAAP4BHzIsJIAAAAAAAAMRdizf9y7AAAAAAAAAAAAAAAAAAAAAAAAAAAAAIAuG/MAAAAAAAAAAEot/FFYEAAAAAAAAAiQSlMsxCAAAAAAAABiAc7xcYvAAAAAAAACHkrjXt6SMAAAAAAABNugPGOu1r")
  | 1, 2, 3 => (h6% "MZrJa2vQ6BkAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAhQVsAAAAAAAAAAAAKvdFsgAAAAAAAAAAARGzvXwAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAQefL/mAAAAAAAAAAHtTXZ6zOAAAAAAAAAYUtl3kr/gAAAAAAAAW4llZCHdoAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAADD5qX2QAAAAAAAAABxbLP3J3AAAAAAAAAI+RqKF9ZQAAAAAAAAQrN4oCsm2AAAAAAAANQ6IXTFuMQAAAAAAAAAAAAAAAAAAAAAAAAAAAAQLH3+yAAAAAAAAAAKmnQmSEGAAAAAAAABLaux8MJjAAAAAAAADXJcRwydGgAAAAAAAE4FftWizbSAAAAAAAC8Iq9+LBwggAAAAAAAAAAAgC4b8wAAAAAAAAAAWUsqd9DgAAAAAAAADOjFFAZTEAAAAAAAAMhYtiMyiIAAAAAAAAZ19yFl49sQAAAAAAAcYvEow7FYIAAAAAAAMzGhpl34V3")
  | 1, 3, 0 => (h6% "YcLEwBdqCi0AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAY8QRAAAAAAAAAAAAIDl0RYAAAAAAAAAAAM1Gzh0AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAALgGgV8AAAAAAAAAADY0p8dxeAAAAAAAAALZ04Y4kXgAAAAAAAAKyV7FDW9YAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAhl5FV1CAAAAAAAAAMTR+pq1asAAAAAAABBNI9IpnEXgAAAAAABxxwB2KBUjAAAAAAABNOV3bkCKjT")
  | 1, 3, 1 => (h6% "B6Jfs7GOCZR7AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAADHiCIAAAAAAAAAAABAcuiLAAAAAAAAAAABmo2cOgAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAB09ETvgAAAAAAAAAAnxYWXSLwAAAAAAAACB+qHG7i8AAAAAAAAB6MsJeZnrAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAPs1pAqoQAAAAAAAAGIeOf3sTVgAAAAAAAf7/UiodUi8AAAAAAA4qX1jTII0YAAAAAAAnDH/amHRqaYAAAAAAAAAAAAAAAAAAAAAAAAAAAhl5FV1CAAAAAAAAAPcrlU+CoTAAAAAAABtZ25gkeGbgAAAAAAErf6MVcct9YAAAAAAF+lV6HkNZaPAAAAAADNjJTKsPhQDQ")
  | 1, 3, 2 => (h6% "mk2/42AAmZmrAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAABjxBEAAAAAAAAAAAAgOXRFgAAAAAAAAAAAzUbOHQAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAABG8qSXwAAAAAAAAAAaOFulbF4AAAAAAAABUXWljZReAAAAAAAABPDUdKML1gAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAPKPFvTUIAAAAAAAAGcZIKoA9qwAAAAAAAhBWgf2q4ReAAAAAAA7Fq6/S3DiMAAAAAAAqV2keOF5ANMAAAAAAAAAAAAAAAAAAAAAAAAAABPmTGtlCAAAAAAAAAmp4y4ZpwTAAAAAAAEPJqMKbB6bgAAAAAALl6KZD2PY9YAAAAAAPLZSweEf6CPAAAAAAIVR6tqX8smDQAAAAAAAAACGXkVXUIAAAAAAAABKYUwBE/XoAAAAAAAKSGTYMO+fJAAAAAAAmV1RRtKzeTAAAAAABKIPX9JWq8bkAAAAABL2sqvcMWQJ+AAAAAAgePhjM/hAxVQ")
  | 1, 4, 0 => (h6% "E88j3i7WRV8UHwAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAIUFbAAAAAAAAAAAACr3RbIAAAAAAAAAAAERs718AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAFwDQK+AAAAAAAAAABsaU+O4vAAAAAAAAAFs6cMcSLwAAAAAAAAFZK9ihresAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAv75eud+AAAAAAAAAQmoBTSVbQAAAAAAABVRHjS82tAAAAAAAACRl39gaJpWgAAAAAABhasz0T1wVkAAAAAAAAAAAAAAAAAAAAAAAAAAABex94arJ0wAAAAAAAn1VzZ5b8pFQAAAAAETKtwbZooMcoAAAAALldzksJ275i6AAAAAOE6EgvO65I2DQAAAAHaXBIFbRqqTUk")
  | 1, 4, 1 => (h6% "AYa0MJL5Fe/nMlEAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAABCgrYAAAAAAAAAAAAVe6LZAAAAAAAAAAAAiNnevgAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA2UfcXwAAAAAAAAAARxjqDDF4AAAAAAAAA6h/NjfReAAAAAAAAA3HWnQ3r1gAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAALvicAxvwAAAAAAAAEX2/fvdfaAAAAAAAAWjUC3JPDoAAAAAAAAnaz6WUNMS0AAAAAAAa4AOuHSONsgAAAAAAAAAAAAAAAAAAAAAAAAAAA7yJNxzXOmAAAAAAAZ5efZ9xcBIqAAAAACyR2aCsLcfjlAAAAAHeZOWRXq9CsXQAAAAJVoeetRp2rywaAAAAE8Yyax3PQ/rakgAAAAAAABex94arJ0wAAAAAAAv9DVabJwaRgAAAAAGeIDBYqwjjukAAAAAXrCSFJk/oxYoAAAAAsY0Ksgc5qbxUwAAAArye+kEWN2t5xAAAAASUtt1/3KPm1xv")
  | 1, 5, 0 => (h6% "A4kf0l1p3ZkIyJ8FAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAACmRscAAAAAAAAAAAA1tRcegAAAAAAAAAABViCs2wAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAACZWsEkgAAAAAAAAAAtK+EmM+QAAAAAAAACYDBFLyPkAAAAAAAACP0kTuCHdAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAd9b7NCuwAAAAAAAAKYJA0DdZCAAAAAAAA1SsuD2CMIAAAAAAABa/q+cQWB2EAAAAAAA84sAYsZmNegAAAAAAAAAAAAAAAAAAAAAAAAAACV4jXNjvSIAAAAAAA9Qb9H12N3R4AAAAAGfzT54EROcd8AAAAARTN4cTz6AaeBAAAAAU24p9x/NzSGVYAAAAK6ISFGBoqnVrCAAAAAAAADnI/PY+p4BoAAAAABvdsIY79bTBGoAAAAO0Qa/nSPgwt6FAAAA1Yt0saVizYcYRAAABi0GS7E/YedWaakAABfCmOhkxNJFUXe+AAAnWynZkKeM69hgyw")
  | 2, 2, 0 => (h6% "80k6nwUCRcMAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAGW+7xAAAAAAAAAAAAh8EwiAAAAAAAAAAAAqcluTwAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAABiCwC25AAAAAAAAAANARwdwhQAAAAAAAAAb/7L+9yUAAAAAAAAAW7F/CrTmAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAF55keoswQAAAAAAABCgycZqVNUAAAAAAADqdKnTVyjhgAAAAAAE0tm2VcYcbQAAAAAAC2x2rRk8iox")
  | 2, 2, 1 => (h6% "EgNtWy3gMNtFAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAy33eIAAAAAAAAAAAEPgmEQAAAAAAAAAAAFTktyeAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAASnU8H3IAAAAAAAAACkezmKkKAAAAAAAAAFsCMrWeSgAAAAAAAAEjH6MqOcwAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAACRR8mr+mCAAAAAAAAaAfO27KpqgAAAAAABdkjF14lIcMAAAAAACFndsHjFYjaAAAAAABRPigUFs1FGIAAAAAAAAAAAAAAAAAAAAAAAAAAF55keoswQAAAAAAABQwuVwHmT1AAAAAAAGI2jfHr2/EgAAAAAANdta8St7t8YAAAAAAOJv4BGTB7kdAAAAAAGYqiWdojhlPw")
  | 2, 2, 2 => (h6% "AVuP3nFA5BNaHQAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAGW+7xAAAAAAAAAAAAh8EwiAAAAAAAAAAAAqcluTwAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAADHye/G5AAAAAAAAAAcHbJE4hQAAAAAAAAA/An+2pyUAAAAAAAAAx24kH4TmAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAkxkg9W8wQAAAAAAAG0kHlsIVNUAAAAAAAYsmC7YDfjhgAAAAAAkJ5LRco9sbQAAAAAAW9Rvb0fwuoxAAAAAAAAAAAAAAAAAAAAAAAAAADAhJKhEMEAAAAAAAAqkrrltIU9QAAAAAADTZ+l45yfxIAAAAAAHbOtPcqYrfGAAAAAAIRoD4LxtfpHQAAAAAEA38shTw6lT8AAAAAAAAAF55keoswQAAAAAAABfAqPGk3aWAAAAAAAJJApDwKqLOwAAAAAAbzZtxXZmbgQAAAAAAtC1HV8P8wgLAAAAAAmdzAAaikSAqgAAAAAOM+yfPzI8av8")
  | 2, 3, 0 => (h6% "PjHMO9LkawKJcQAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAACYnmaYAAAAAAAAAAAMuhyMwAAAAAAAAAAAP6uJXaAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAABYwxw1RMAAAAAAAAAKZ6Z8T6zAAAAAAAAAVPXw9q/AwAAAAAAAAQwPCl2NWYAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAALsGDOWKKAAAAAAAAB2kiS4CcQ8AAAAAAAGDhw2zPXsdwAAAAAAHozbwB0+WVQAAAAAAEXgdH1asIEFgAAAAAAAAAAAAAAAAAAAAAAAAAAYwksSmwGLYAAAAAAE5VECtJfixYwAAAAAWN1PWfd03ISoAAAAAszXbZwZB4lGOAAAAAp4JsqM6kPqWXwAAAAR/oJT28gVKTB8")
  | 2, 3, 1 => (h6% "BILgYmYZvXo/RK8AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAATE8zTAAAAAAAAAAABl0ORmAAAAAAAAAAAB/VxK7QAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAANet0hCJgAAAAAAAABp6BUdLWYAAAAAAAADecBUA54GAAAAAAAACubkMWlKzAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAC2RiKoCdQAAAAAAAAdPFiFpeKHgAAAAAABiC6+WYb4TuAAAAAACDs6Eheu9+qAAAAAABNG2I1vVTRgsAAAAAAAAAAAAAAAAAAAAAAAAAAOyKowrAKxbAAAAAAC5rPBBcmMwrGAAAAANNaQ+6GXe3yVAAAAAbZmup9f2OCoxwAAAAbhuI9sLiVkqS+AAAAMQrh0g2LaptQPgAAAAAAAYwksSmwGLYAAAAAAFvRwONot727gAAAAAg4uTLvaDvqocAAAABdIEblGvOAOiUAAAACLZnC5/7WxJ9DQAAABtQbg5popgbkCAAAAAmN2AGjf5/tt8Z")
  | 2, 4, 0 => (h6% "C9nAzlfqyqnjihgnAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAy33eIAAAAAAAAAAAEPgmEQAAAAAAAAAAAFTktyeAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAApUTYU60AAAAAAAAAEy8pdOcXAAAAAAAAAJvsCG3j7wAAAAAAAAHqRVU1wEAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAI0mDPOeb4AAAAAAABWtrXrZ8ZbAAAAAAAEZXIw4eLYeIAAAAAAFjjPPtNUfbcAAAAAADK3ZAPwlIaSwAAAAAAAAAAAAAAAAAAAAAAAAAAsZKIi96wTaAAAAAAIa95B47wt4lgAAAAAlJgBZaujAu1QAAAABKGH1mNKUXvUQAAAABFS+QTlCJZZ5LgAAAAeGNh5RTt4r7AAAAAAAAABF26HoOYlxdhAAAAAPtroMeGtJ2UFYAAABXIhMGkqgGE+DrAAADvnyvjKHZLCJ4RAAAFcuyIB3Sxp+Lb6sAAECZj5pUl+bDS0B2AABZAiIENnMOQOng/Q")
  | 3, 3, 0 => (h6% "D2YQCqwvDOkgjH0rAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA5O2Z5AAAAAAAAAAAExcq0yAAAAAAAAAAAF+BTgxwAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA0yMkOO4AAAAAAAAAF+ZTpDHbAAAAAAAAAL/igCZjLwAAAAAAAAJV3cFAkQcAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAOlFI8Jue0AAAAAAACHaSaUiP/PgAAAAAAGcdMy0t7SZAAAAAAAHt7Dk0YtTVuAAAAAAERKwBZ/0nnuQAAAAAAAAAAAAAAAAAAAAAAAAABHF4Ag76GZwAAAAAAM3zDNonpvD1wAAAAA2SozfT7cDBYgAAAABnM4En2uLvoO8AAAABb7IWHh4FvOj5QAAAAmQEdsIg3QBt4EAAAAAAABn0STsdlJKZkAAAAAWnAYJxCkrjHfYAAAB56wNJIl8pfSCrAAAFCLfRx4fF0uKXJAAAG67uc7J7PysOuucAAE6X9NvuqM8f48XuAABolD2oTZRIkghNAQ")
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
  | 1, 1, 0 => (h6% "AcjCbdcAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAClDMAAAAAAAAAAAADQH/IIAAAAAAAAAAAGUkS4l")
  | 1, 1, 1 => (h6% "J2gSo8EAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAABShmAAAAAAAAAAAABoD/kEAAAAAAAAAAADKSJcSgAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAKUMwAAAAAAAAAAAATwON4wAAAAAAAAAABHtWRZcAAAAAAAAAABRXfB5f")
  | 1, 1, 2 => (h6% "A6yCRwL5AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAKUMwAAAAAAAAAAAANAf8ggAAAAAAAAAAAZSRLiUAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAClDMAAAAAAAAAAAAE8DjeMAAAAAAAAAAAR7VkWXAAAAAAAAAAAUV3weXwAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAKUMwAAAAAAAAAAAAaf8fRAAAAAAAAAAACUwwwc4AAAAAAAAAAFKjmjhIAAAAAAAAAAFL18TgHw")
  | 1, 1, 3 => (h6% "V5znja91AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAFKGYAAAAAAAAAAAAGgP+QQAAAAAAAAAAAMpIlxKAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAB7yZAAAAAAAAAAAADtCqmpAAAAAAAAAAANcgLQxQAAAAAAAAAAPQZ0Wx0AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAPeTIAAAAAAAAAAAAnv6u5gAAAAAAAAAADfJJIrUAAAAAAAAAAHv1Z1RsAAAAAAAAAAHxw6dQLoAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAApQzAAAAAAAAAAAACE+rClAAAAAAAAAAAQByCiygAAAAAAAAAA1/PHdiwAAAAAAAAABk4+q0cfAAAAAAAAABI2e0028w")
  | 1, 1, 4 => (h6% "B+LaeU2iEQAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAApQzAAAAAAAAAAAAA0B/yCAAAAAAAAAAABlJEuJQAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAUoZgAAAAAAAAAAAAngcbxgAAAAAAAAAACPasiy4AAAAAAAAAACiu+Dy+AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAD3kyAAAAAAAAAAAAJ7+ruYAAAAAAAAAAA3ySSK1AAAAAAAAAAB79WdUbAAAAAAAAAAB8cOnUC6AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAUoZgAAAAAAAAAAABCfVhSgAAAAAAAAAAIA5BRZQAAAAAAAAAAa/njuxYAAAAAAAAAAycfVaOPgAAAAAAAAAkbPaabeYAAAAAAAAAAAAAApQzAAAAAAAAAAAACf9kIGAAAAAAAAAAAYrCXoiwAAAAAAAAABwVdxAHwAAAAAAAAAEuGLz0tHAAAAAAAAAGd1rtIztgAAAAAAAADXGqWDo7c")
  | 1, 2, 0 => (h6% "AVkpcOd+ywAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAPx88gAAAAAAAAAAAFIy2OQAAAAAAAAAAAIOutBQAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAB5pkzgQAAAAAAAAAAp/CuOp/AAAAAAAAACX5yn4R1wAAAAAAAACYDb/CNHE")
  | 1, 2, 1 => (h6% "G3rB0+Si5QAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAH4+eQAAAAAAAAAAACkZbHIAAAAAAAAAAAEHXWgoAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAB78mLwIAAAAAAAAAA1S+KH0/gAAAAAAAACvL5ciw64AAAAAAAACoV/Ea4jiAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAHmmTOBAAAAAAAAAADhrfNveQAAAAAAAAATfd4Eq1sAAAAAAAAAkn/wtry/gAAAAAAAAajYrdUgDs")
  | 1, 2, 2 => (h6% "AkQHWP7PtIUAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA/HzyAAAAAAAAAAAAUjLY5AAAAAAAAAAAAg660FAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAXYjPuBAAAAAAAAAAKszXpCn8AAAAAAAAAiTXMpLHXAAAAAAAAAglSBKlUcQAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAC4xYlgQAAAAAAAAABkemAj3kAAAAAAAAAIK+dNUtbAAAAAAAAAPR57XA2v4AAAAAAAAL4uJpixg7AAAAAAAAAAAAAAAAAAAAAAAAAAAAAHmmTOBAAAAAAAAAAEbazikUkAAAAAAAAAgzfapgiqAAAAAAAABeLgmOhG0AAAAAAAACDAIEBAZqMAAAAAAABLi7He2qOL")
  | 1, 2, 3 => (h6% "MAYE3GkdqEkAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAfj55AAAAAAAAAAAAKRlscgAAAAAAAAAAAQddaCgAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAPow2/AgAAAAAAAAAHXnfAjT+AAAAAAAAAXWnm3ADrgAAAAAAAAWD6E45yOIAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAC565RoMAAAAAAAAABsZvKQ5rAAAAAAAAAImkFTHCEQAAAAAAAAQDW759Ej6AAAAAAAAM2cmU0UQsQAAAAAAAAAAAAAAAAAAAAAAAAAAAAPWYr9BgAAAAAAAAAKIYLw0e2AAAAAAAABIPan5NT/AAAAAAAADO0k0orKOAAAAAAAAEtxLH3WmfSAAAAAAAC2+yUefo1QgAAAAAAAAAAAeaZM4EAAAAAAAAAAVUofdkrgAAAAAAAADFuvI4I5EAAAAAAAAMBhX9IGvsAAAAAAAAY8GLAOoKWQAAAAAAAbi98tSB9LoAAAAAAAMekXPbiJBP")
  | 1, 3, 0 => (h6% "XivQkD30qJMAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAXq7awAAAAAAAAAAAHtMRVYAAAAAAAAAAAMWGDh4AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAK6mU1lAAAAAAAAAADPIGWYLuAAAAAAAAAK8SeiHIjgAAAAAAAAKZQzJbe2YAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAf4XAmFNgAAAAAAAALvtBsSQUIAAAAAAAA+d8jz+wtcAAAAAAABtcxRR+ZH3wAAAAAABKsLsnULSHH")
  | 1, 3, 1 => (h6% "B143QhI5VmiNAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAC9XbWAAAAAAAAAAAA9piKrAAAAAAAAAAABiwwcPAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAABu/uBcoAAAAAAAAAAmATl7NdwAAAAAAAAB8v73fYEcAAAAAAAAB1xszBGmzAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAO5pM6VpsAAAAAAAAF22Amo+ahAAAAAAAAemsV9+tFrgAAAAAAA2hBtVgSYu+AAAAAAAlyHLt4Va+44AAAAAAAAAAAAAAAAAAAAAAAAAAAf4XAmFNgAAAAAAAAOv+dZaFlfAAAAAAABowAdyxelEgAAAAAAEfszItBEqnQAAAAAAFxff6l6whEjAAAAAADHqtXc/qs1FQ")
  | 1, 3, 2 => (h6% "lTvksvVTg2DlAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAABertrAAAAAAAAAAAAe0xFVgAAAAAAAAAAAxYYOHgAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAABDVUuGUAAAAAAAAAAZDzMhsu4AAAAAAAABQ+x9W7iOAAAAAAAABMMpmbYrZgAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAOYzei9U2AAAAAAAAGJ8xzj1ZQgAAAAAAAfpfCg9yC1wAAAAAAA43FnBxP0PfAAAAAAAo/KbGvi92ccAAAAAAAAAAAAAAAAAAAAAAAAAABLiwT8ZNgAAAAAAAAk6hHIu5tfAAAAAAAEDqQww/UNEgAAAAAALI2C8/647nQAAAAAAOqcVV97i2sjAAAAAAIGMh1i8uV7FQAAAAAAAAAB/hcCYU2AAAAAAAABHA/kaHrbYAAAAAAAJ130jKiGrLAAAAAAAkzWJr+nDYKgAAAAABHfJv9cOOH9cAAAAABJkHvTRiNV4mAAAAAAfpIbPVpe6ZVQ")
  | 1, 4, 0 => (h6% "ExxO7N2iVmrk+wAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAH4+eQAAAAAAAAAAACkZbHIAAAAAAAAAAAEHXWgoAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAFdTKaygAAAAAAAAABnkDLMF3AAAAAAAAAFeJPRDkRwAAAAAAAAFMoZktvbMAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAtfmGLzCgAAAAAAAAP2nl//TzoAAAAAAABRsX4xgKeRAAAAAAACMDzGLTFTjgAAAAAABeOZd9EgXQ0AAAAAAAAAAAAAAAAAAAAAAAAAAABZ86zfr1iEAAAAAAAmBn3cWaahxQAAAAAEHcJ8uxon234AAAAALIHkXjbieYoKAAAAANl6blgvARuB7QAAAAHMqPEmiSDoAz0")
  | 1, 4, 1 => (h6% "AXmncT4pezQVCyUAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA/HzyAAAAAAAAAAAAUjLY5AAAAAAAAAAAAg660FAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAzjXxmUAAAAAAAAAAQ+7/xku4AAAAAAAAA4LB7NRiOAAAAAAAAA1HlVM8LZgAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAALJP7MQ4UAAAAAAAAELRI8jQqdAAAAAAAAVnBX17czyIAAAAAAAl7MKXCoSUcAAAAAAAaAGC0HeDRGgAAAAAAAAAAAAAAAAAAAAAAAAAAA4vNcnwhMQgAAAAAAYud48crA4OKAAAAACqsq8wQSkk2/AAAAAHLifjOKhKmVBQAAAAJBKsuEO3fI8PaAAAAEzUE+GW5T4RGegAAAAAAABZ86zfr1iEAAAAAAAtxsHVhWyvTgAAAAAGMVBukwdJ/vEAAAAAWt+tkhUAFV20AAAAAqyr7CFRb6ceqwAAAAqdL/4+nB0FgNwAAAAR2bWZnhNYe99P")
  | 1, 5, 0 => (h6% "A2qSX0+IIb6FJXZ7AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAACdzhdAAAAAAAAAAAAzX8eOgAAAAAAAAAABSTTCMgAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAACRiprKYAAAAAAAAAArJr/VCcQAAAAAAAACR5LscJyEAAAAAAAACKmKp9ubVAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAcbvz3X5kAAAAAAAAJ6Ivv/kYRAAAAAAAAzDu7e8Gi6oAAAAAABXiX73D7UOMAAAAAAA64/6uK0OiggAAAAAAAAAAAAAAAAAAAAAAAAAACOP1RtPy3WAAAAAAA6egwhNQyw54AAAAAGOF1BMegLtikAAAAAQnaACQdKyEpZAAAAAUI+gMEYptbC+YAAAAKl8+pzELov7jiAAAAAAAADbXUSK5CSD+AAAAABqZGCp3aKRzB4AAAAOLdvrON0lTh/lAAAAzOxzdbOb55WfoAAABfPflaNl/jHaIQcAABcIx9uZkxZSzt0SAAAmVRWdMUhdSMYIxw")
  | 2, 1, 0 => (h6% "AWc+0TY/nQAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAATB1bAAAAAAAAAAAAFlHctkAAAAAAAAAAAIxtJxUgAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAB6rx9pAAAAAAAAAAAqon9WuBAAAAAAAAACakskFBmQAAAAAAAACa3SrnO/M")
  | 2, 1, 1 => (h6% "HID59SC2SwAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAJg6tgAAAAAAAAAAACyjuWyAAAAAAAAAAAEY2k4qQAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAACJdOq0gAAAAAAAAAA4lLrevAgAAAAAAAAC3xP61OzIAAAAAAAACuqcDL+/mAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAHqvH2kAAAAAAAAAADk+Ukv0wAAAAAAAAAT01vstEMAAAAAAAAAlRpZc0otgAAAAAAAAa+gE746cU")
  | 2, 1, 2 => (h6% "AleGJEYnIisAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAABMHVsAAAAAAAAAAAAWUdy2QAAAAAAAAAAAjG0nFSAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAaski2kAAAAAAAAAALewbCQ4EAAAAAAAAAkSBMc/mZAAAAAAAAAh/J2Eiz8wAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAADGzHppAAAAAAAAAABpc2v8dMAAAAAAAAAIgkZCLVDAAAAAAAAAPzHqCFQLYAAAAAAAAMMr3QRWfFAAAAAAAAAAAAAAAAAAAAAAAAAAAAAHqvH2kAAAAAAAAAAEfaJUExcAAAAAAAAAhWW3X/22AAAAAAAABf1Z/TjnxAAAAAAAACFE6q1P/gUAAAAAAABMjO1UJ5eV")
  | 2, 1, 3 => (h6% "MXwP42pIAScAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAmDq2AAAAAAAAAAAALKO5bIAAAAAAAAAAARjaTipAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAASGvoLSAAAAAAAAAAH8bsUV8CAAAAAAAAAYy8MxqrMgAAAAAAAAXEgF3y3+YAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAADOL2AOwAAAAAAAAABzPmRBt5AAAAAAAAAJC8gm4iyQAAAAAAAAQtXuRuAoiAAAAAAAANPTx9LWxTwAAAAAAAAAAAAAAAAAAAAAAAAAAAAQQkCh2AAAAAAAAAAKjt8A9qKAAAAAAAABK4ePK1CRAAAAAAAADVVZ7iwLpgAAAAAAAE1bbqCKYweAAAAAAAC6raOYojlfgAAAAAAAAAAAeq8faQAAAAAAAAAAVnX4Nm4gAAAAAAAADI7YlIx5cAAAAAAAAMO0oAu/HQAAAAAAAAZVp2x6seRwAAAAAAAb69pFgT7uYAAAAAAAMnqhtiMIdZ")
  | 2, 2, 0 => (h6% "85K2G3Z9REUAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAHRwF4gAAAAAAAAAAAjQrsIgAAAAAAAAAAAraCYhQAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAABnBQztbwAAAAAAAAANYb0s4ceAAAAAAAAAcH/y3vNhgAAAAAAAAW6zINUnCoAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAFpsjbYkcwAAAAAAABAU1m25Zo0AAAAAAADkfd9qR1b0gAAAAAAEuOsY5Ydr4QAAAAAACzvGrfnG2zv")
  | 2, 2, 1 => (h6% "EgQPmyKamr1HAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA6OAvEAAAAAAAAAAAEaFdhEAAAAAAAAAAAFbQTEKAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAUJ6MWLeAAAAAAAAACq3IQojjwAAAAAAAAFxHKHuNsMAAAAAAAAEkrr5rl4VAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAACUO1PIgTmAAAAAAAAaPN+Rur1GgAAAAAABdh78NgWPekAAAAAACE8CLdl3iPCAAAAAABQth32LQrEd4AAAAAAAAAAAAAAAAAAAAAAAAAAFpsjbYkcwAAAAAAABOBvWrG9hrAAAAAAAF+F3LXSHw0gAAAAAANKE0wBM2QaoAAAAAAN4tVkHOH8JrAAAAAAGSX3JeDidcAQ")
  | 2, 2, 2 => (h6% "AVtPHhp87Psi9wAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAHRwF4gAAAAAAAAAAAjQrsIgAAAAAAAAAAAraCYhQAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAADbdSR1bwAAAAAAAAAdVWPdQceAAAAAAAABAJyvD0NhgAAAAAAAAyQH2Nk3CoAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAmrw2PPgcwAAAAAAAG/1RnfRjo0AAAAAAAY9WqtJXub0gAAAAAAkO85AN6a34QAAAAAAW6nkjyhT6TvAAAAAAAAAAAAAAAAAAAAAAAAAADBcZqjk3MAAAAAAAAqhOjzoUKawAAAAAADSLrdLPsFNIAAAAAAHXYejA5+dmqAAAAAAIM7aP/t6pAawAAAAAD+sgAIrvEqgEAAAAAAAAAFpsjbYkcwAAAAAAABbupGfUhaiAAAAAAAI4Qm1BtJMFQAAAAAAbIWSPQg1ZUgAAAAAAsH9FjGik0o9AAAAAAlzwhjGnzs8/gAAAAAN/6P43eZYHsE")
  | 2, 3, 0 => (h6% "PkAZZm4VSJxUbQAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAACuqCNMAAAAAAAAAAANOQYjMAAAAAAAAAAAQRw5MeAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAABiIvlx4UAAAAAAAAALBKRL6nqAAAAAAAAAVnxpPJ3sAAAAAAAAAQ41ZIT+JEAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAALyg2ftdIIAAAAAAAB25IZRKqLrAAAAAAAGCXPO5feKHAAAAAAAHk+1FlwhVzIAAAAAAEVRn0ry7dkkAAAAAAAAAAAAAAAAAAAAAAAAAAAXsoXu9bKEIAAAAAAEum60snIgeRQAAAAAVmSQsyM7KIDQAAAAArxvaWlkJx+XiAAAAApFkwKCRfEdLiQAAAARt24iG6yVWg4E")
  | 2, 3, 1 => (h6% "BIL8LeSkajNjcb8AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAV1QRpgAAAAAAAAAABpyDEZgAAAAAAAAAACCOHJjwAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAO/v+7bCgAAAAAAAABwEpxn49QAAAAAAAADjA5kLWdgAAAAAAAACwGqOC4JIgAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAADAc2Zvj9BAAAAAAAAeJxQx+avdYAAAAAABjXaPVDzug4AAAAAACEEOYJg3OaZAAAAAABM/0D3CanWkgAAAAAAAAAAAAAAAAAAAAAAAAAAOwF5dlIhYhAAAAAAC4vsl5u2ANyKAAAAANG47h2/XsMAaAAAAAbIuOaNMXZsG8QAAAAbP9mIqiemAVcSAAAAMJepXt7CdlrXAgAAAAAAAXsoXu9bKEIAAAAAAFicP7KHc8x4gAAAAAf7e+39o/enH0AAAABa2D5uIgOOORWAAAACIhoLoVBJKnGWwAAABrYFK7QOo4nn1gAAAAlqZx7ZQKIypTn")
  | 2, 4, 0 => (h6% "C9t9jpLEeR9zGiVtAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA6OAvEAAAAAAAAAAAEaFdhEAAAAAAAAAAAFbQTEKAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAuIsYoNUAAAAAAAAAFHTexJSCgAAAAAAAAJ9LRiFHtoAAAAAAAAHvY9qd+suAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAJTUZ2JePgAAAAAAABZfphNmcerAAAAAAAEdgaHCkKDoYAAAAAAFkPL11r7i6MAAAAAADKgYRcJGqlfQAAAAAAAAAAAAAAAAAAAAAAAAAAsL85wT7UlRAAAAAAIXUQiugGFnNoAAAAAkz74Tri3VAgUAAAABJWVPklHpld5NAAAABEkLxmim6SHzLoAAAAd0EGYjVk2DCfCAAAAAAABC3NPHkhgSJTAAAAAPKZPpfy4guAMIAAABUljSsaf8dmPKpAAADps+QrHLmQl215AAAFVgXwmVX6HGkv40AAD97pV87D54KjHiiAABXtkA8KlFXeUGaow")
  | 3, 1, 0 => (h6% "YePyjfyEOOsAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAciwIgAAAAAAAAAAAIXrLEWAAAAAAAAAAANKjup+wAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAALwpHC/gAAAAAAAAADaaAdyM3AAAAAAAAALcJ3LiKrwAAAAAAAAKzRYQvAvEAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAgg/fcWXAAAAAAAAAMAuA7wjfkAAAAAAAA//NqaX/wggAAAAAABwAMogr9v0AAAAAAABMMdUdfmwfV")
  | 3, 1, 1 => (h6% "B6N8mFirEjkBAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAADkWBEAAAAAAAAAAABC9ZYiwAAAAAAAAAABpUd1P2AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAB6n5A38AAAAAAAAAAohk8him4AAAAAAAACDc0gvSleAAAAAAAAB63uDHA54gAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAP0xC+iS4AAAAAAAAGIfHRTw/8gAAAAAAAf4xat1epEEAAAAAAA4halFKs0mgAAAAAAAm8JkXcsc26oAAAAAAAAAAAAAAAAAAAAAAAAAAAgg/fcWXAAAAAAAAAPE8jVdRN9AAAAAAABrPJOfs/1cgAAAAAAEmimUHcUALoAAAAAAF5HuCK2z2FZAAAAAADLCPUDbq1dNw")
  | 3, 1, 2 => (h6% "mk4Aqt7tKceZAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAByLAiAAAAAAAAAAAAhessRYAAAAAAAAAAA0qO6n7AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAABLlUkr+AAAAAAAAAAa386qZzcAAAAAAAABVsNEBJ6vAAAAAAAABPqoiEE28QAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAPk4Fiw5cAAAAAAAAGgwJntex+QAAAAAAAhN2/usEqCCAAAAAAA7PdwDcF9nQAAAAAAAqW9gHjZ109UAAAAAAAAAAAAAAAAAAAAAAAAAABPjj7oUXAAAAAAAAAmefatCCR9AAAAAAAENxVapdh/cgAAAAAALiGcRIx2YLoAAAAAAPGiWB1o7uhZAAAAAAIS3dr3a4DgNwAAAAAAAAACCD99xZcAAAAAAAABIksW8n7xYAAAAAAAKEkKf6it8fAAAAAAAlrCNpoFEsjAAAAAABJA9O/DI7eecAAAAABK3S7Bj7PhMKAAAAAAgGMKwukurBJw")
  | 3, 2, 0 => (h6% "Pky7vwWh5F7bSwAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAACuqCNMAAAAAAAAAAANOQYjMAAAAAAAAAAAQRw5MeAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAABc/4R0HKAAAAAAAAAKsHkQVfOQAAAAAAAAVdAf8wLM0AAAAAAAAQ2BWyWqhnAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAALxssG9+8yAAAAAAAB3Dp3y9ez6AAAAAAAGDtIIRQn/A4AAAAAAHnYoNipnbekAAAAAAEWnTqFV/XurQAAAAAAAAAAAAAAAAAAAAAAAAAAX9ynIdU4o0AAAAAAExI0a/CluD8QAAAAAVwcrLdWu7v6IAAAAAsEWI4v2nsNgeAAAAApRsoEvMK+TU9QAAAARxUKt+cpIG0HE")
  | 3, 2, 1 => (h6% "BIQ5ilX5lu/AV20AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAV1QRpgAAAAAAAAAABpyDEZgAAAAAAAAAACCOHJjwAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAOWpEbs5QAAAAAAAABtcUKLP5yAAAAAAAADhqwZ4I5mgAAAAAAACvwJ7TNsM4AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAC7Ndyr3BmQAAAAAAAdtOg/JQhfQAAAAAABi0fPdSCgoHAAAAAACECJwDFMix0gAAAAABNJCvcHoVuFaAAAAAAAAAAAAAAAAAAAAAAAAAAOxbBABpj3GgAAAAAC5OMRcljV1viAAAAANKM2XIWcpnnRAAAAAbRaIeZXde3GDwAAAAbYSRvdblB5a3qAAAAMMp8t51XEPP84gAAAAAAAX9ynIdU4o0AAAAAAFlf/MWyjqNzgAAAAAgKyEIeO1Oty0AAAABbc3jUQK6KpRAAAAACJRVSjFghOkEywAAABrygZXQdCkDBGgAAAAlwx1gHRzTeOBz")
  | 3, 3, 0 => (h6% "D2zB91U8v2yaCuVjAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAABBfw08gAAAAAAAAAAE9WJNMgAAAAAAAAAAGGqVcrQAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA5MDlk25gAAAAAAAAGQixoSGk4AAAAAAAAMMq1SoILmAAAAAAAAJbTV0IFwogAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAO/PkvkTfqAAAAAAACJ5AjXuR3IYAAAAAAGgbnimnFoXOAAAAAAHvMVnwJ6MrrAAAAAAERV5M5XnL2ccAAAAAAAAAAAAAAAAAAAAAAAAABGwFk/K5oILAAAAAAMzoS0qdSCpGcAAAAA2AeNq8rAssVqAAAABmoSAjKyQQ/pGgAAABbVz4Tfa0VArDkAAAAmBz/+W57UmApBAAAAAAABkfWXuoxkFG+AAAAAWAEXInWOFtctYAAAB3NgXJMPwtAs8PAAAE8UGThHeKbji2bAAAG0KxbOAae6F8VQ0AAE2IciHC55dc5k7mAABnU+QbKMgOaKTyJw")
  | 4, 1, 0 => (h6% "E9LgnuEoAtCSZQAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAJg6tgAAAAAAAAAAACyjuWyAAAAAAAAAAAEY2k4qQAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAF4UjhfwAAAAAAAAABtNAO5GbgAAAAAAAAFuE7lxFV4AAAAAAAAFZosIXgXiAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAwJLfkQygAAAAAAAAQnc2YHqN0AAAAAAABVTh+Z6OQlgAAAAAACRl1lxlPnwQAAAAAABhcpoZJ4mVhAAAAAAAAAAAAAAAAAAAAAAAAAAABcTo2wg46QAAAAAAAnCm9GbTZkNwAAAAAEOmDHwMqjhh4AAAAALbIxoE5p4if+AAAAAN5hNeF6I5UIPwAAAAHVArK62tAWKUM")
  | 4, 1, 1 => (h6% "AYbaHYzlFyW2eZsAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAABMHVsAAAAAAAAAAAAWUdy2QAAAAAAAAAAAjG0nFSAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA4jfJr+AAAAAAAAAASDu/djzcAAAAAAAAA7Eep0eavAAAAAAAAA3W72t++8QAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAL5d/eB2UAAAAAAAAEZISX7zjugAAAAAAAWm4GgghHksAAAAAAAndbMuvQgSCAAAAAAAa44J9Bm4MMIAAAAAAAAAAAAAAAAAAAAAAAAAAA7romaU5nSAAAAAAAZ0V2djKuphuAAAAACxw4qrRJZMsPAAAAAHdLfaCad3P7/wAAAAJUPx0eWJcdqB+AAAAE7wIGg08OBBChgAAAAAAABcTo2wg46QAAAAAAAu/Mz31kalogAAAAAGW/72Y6qG1lMAAAAAXUo+Te04P7QoAAAAArzrVZaB0RjaYQAAAArRYNNz42wlBsAAAAASH+R+rYWuQQal")
  | 4, 2, 0 => (h6% "C91IoiibIST+NVP1AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA6OAvEAAAAAAAAAAAEaFdhEAAAAAAAAAAAFbQTEKAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAq/if78sAAAAAAAAAE5zsqLPnwAAAAAAAAJ0tz4Y84sAAAAAAAAHsXNyCDMdAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAI79cShuxBAAAAAAABXZgosPUnXAAAAAAAEammw99DryMAAAAAAFj81iurWCYWAAAAAADK/zEVG6hvJoAAAAAAAAAAAAAAAAAAAAAAAAAAsTzz0TQofEAAAAAAIZxIhukghYlwAAAAAlEZOFk7Kn+GIAAAABJ98xBsJYKHYCAAAABFG/KKjpqFRGhwAAAAeBUOW7xOcg7DkAAAAAAABECNmAPRhOTzAAAAAPXtMoXUPLgbSIAAABViA/H21nYLRBBAAADr5vudFw2hqJrnAAAFYJMl1Is0tdYLikAAD/RQiXxKYn2cVBCAABYA6iLiq3ThkiYvw")
  | 5, 1, 0 => (h6% "A4l4lmiECnwIEmRTAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAC+SWOAAAAAAAAAAAA3zKfHoAAAAAAAAAABXxDhtNAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAACczOzSkAAAAAAAAAAtgFbidWIAAAAAAAACYiDfvHjyAAAAAAAACQA9DfIJzgAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAeFvLuqfkAAAAAAAAKYqB/EyYogAAAAAAA1UNPAMY6XcAAAAAABa/pfm/Rw2KAAAAAAA856BPuLX9coAAAAAAAAAAAAAAAAAAAAAAAAAACVxi/+IoeKAAAAAAA9MO6Z7D5NwcAAAAAGffzTh+DsidOAAAAARS/Ck8c0Em8tgAAAAU2pNyUp5YICYcAAAAK6OEcxZRCPw/nAAAAAAAADh8NGXyComsAAAAABtfyDRVrKZTRYAAAAOl2fj3UAjnWM7AAAA0q7eAvRI25C1XAAABhn+M7NGBTV4jecAABd+dH4QpiMSGDlqAAAm8GYgNYyL+2YApQ")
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
  | 1, 1, 0 => (h6% "3gJBawAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAANbOQAAAAAAAAAAAAE10fogAAAAAAAAAAAMpvbjk")
  | 1, 1, 1 => (h6% "FWhYThEAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAABrZyAAAAAAAAAAAAAmuj9EAAAAAAAAAAABlN7ccgAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAANbOQAAAAAAAAAAAAHk3k0wAAAAAAAAAAAhK8Kg8AAAAAAAAAAAxHBoBH")
  | 1, 1, 2 => (h6% "Aj4dQsPDAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAANbOQAAAAAAAAAAAAE10fogAAAAAAAAAAAMpvbjkAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAADWzkAAAAAAAAAAAAB5N5NMAAAAAAAAAAAISvCoPAAAAAAAAAAAMRwaARwAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAANbOQAAAAAAAAAAAAKT6qBAAAAAAAAAAABFaYS2QAAAAAAAAAAC+iiGZ0AAAAAAAAAADq9bkuBw")
  | 1, 1, 3 => (h6% "OloH9mFxAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAGtnIAAAAAAAAAAAACa6P0QAAAAAAAAAAAGU3txyAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAChGrAAAAAAAAAAAABa6a55AAAAAAAAAAAGODR+LQAAAAAAAAAAJNUTgNUAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAUI1YAAAAAAAAAAAAPd3/BgAAAAAAAAAABoHkcRYAAAAAAAAAAEdzzJmuAAAAAAAAAAFgcJXFCoAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA1s5AAAAAAAAAAAAA0L281AAAAAAAAAAAHlgPSOAAAAAAAAAAAe16MVKYAAAAAAAAABFHAhS1TAAAAAAAAAA4EnfFG8w")
  | 1, 1, 4 => (h6% "BZPX+HD/awAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA1s5AAAAAAAAAAAAATXR+iAAAAAAAAAAAAym9uOQAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAa2cgAAAAAAAAAAAAPJvJpgAAAAAAAAAABCV4VB4AAAAAAAAAABiODQCOAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAFCNWAAAAAAAAAAAAD3d/wYAAAAAAAAAAAaB5HEWAAAAAAAAAABHc8yZrgAAAAAAAAABYHCVxQqAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAa2cgAAAAAAAAAAAAaF7eagAAAAAAAAAADywHpHAAAAAAAAAAAPa9GKlMAAAAAAAAAAijgQpapgAAAAAAAAAcCTvijeYAAAAAAAAAAAAAA1s5AAAAAAAAAAAAA/IDRmAAAAAAAAAAAL0P6+iwAAAAAAAAABAMcY7PwAAAAAAAAADLPBpt31AAAAAAAAAE2LWYv/kgAAAAAAAACtFEzQLMc")
  | 1, 2, 0 => (h6% "/HLMq0INAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAABv7PgAAAAAAAAAAAAM5LKQgAAAAAAAAAAAYwEc2QAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAJk+bEsAAAAAAAAAAB0JPTAVUAAAAAAAAAGFmLXX19AAAAAAAAAHHpXTJ+iw")
  | 1, 2, 1 => (h6% "FL430cv8UwAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAN/Z8AAAAAAAAAAAABnJZSEAAAAAAAAAAADGAjmyAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAC8jC4lgAAAAAAAAAAkezhAyqgAAAAAAAAB3J0dSSvoAAAAAAAACBzhEJg0WAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAJk+bEsAAAAAAAAAACcXk0dewAAAAAAAAAM9OieuHwAAAAAAAAAaAefBlA5gAAAAAAAAVGZtDATnk")
  | 1, 2, 2 => (h6% "AcWpAP6R2E0AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAABv7PgAAAAAAAAAAAAM5LKQgAAAAAAAAAAAYwEc2QAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAljyTEsAAAAAAAAAAHTjo9MVUAAAAAAAAAXs279M19AAAAAAAAAZVO5vOOiwAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAEJK2RLAAAAAAAAAABGIBQIXsAAAAAAAAAFmJfQyh8AAAAAAAAALMTe8FVOYAAAAAAAAJsvv4EyJ5AAAAAAAAAAAAAAAAAAAAAAAAAAAAAJk+bEsAAAAAAAAAADEl6V6oMAAAAAAAAAWGiyrX3gAAAAAAAABCt4mTeTjAAAAAAAABkt538HB6UAAAAAAAA/JjKUdk4Z")
  | 1, 2, 3 => (h6% "JsSifdILKIMAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA39nwAAAAAAAAAAAAGcllIQAAAAAAAAAAAMYCObIAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAZxmHiWAAAAAAAAAAFBoa5JKqAAAAAAAAAQQPqIDq+gAAAAAAAAROA1eoLRYAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAEa0kU4QAAAAAAAAABL3m+XBxAAAAAAAAAF9vgbbJdAAAAAAAAAL6Xgl1DqyAAAAAAAAKl6zXjHjawAAAAAAAAAAAAAAAAAAAAAAAAAAAAVXKmnCAAAAAAAAAAHHTRec8SAAAAAAAAAxxeJFZDQAAAAAAAACWEahmlFUgAAAAAAADt/c+AWc3eAAAAAAACb4TwYOBElgAAAAAAAAAAAmT5sSwAAAAAAAAAAOzQ/dfGgAAAAAAAACGGLv1UU0AAAAAAAAIiGN5X6QaAAAAAAAAS93gDF7nAwAAAAAAAWeJG1b5MuIAAAAAAAKxnlul35J1")
  | 1, 3, 0 => (h6% "SCl6I8uN3SMAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAp+N0AAAAAAAAAAAAE1cL2MAAAAAAAAAAAJSBq0WAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAOxCj4rgAAAAAAAAACbF0Dd7AAAAAAAAAAHlO97U+uAAAAAAAAAILLMajm5YAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAna1T+XQAAAAAAAAAIw635jk4UAAAAAAAAsHDxI4BOuAAAAAAABPorFcxzxqgAAAAAAA8HZSm/ULyv")
  | 1, 3, 1 => (h6% "Bc/ecHcShIdpAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAFPxugAAAAAAAAAAAAmrhexgAAAAAAAAAABKQNWiwAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAACgGiTFcAAAAAAAAAAbn2G7BYAAAAAAAAABXEw4TXVwAAAAAAAABctx2+jPLAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAATsZOYeaAAAAAAAAAEbJ3F/j3CgAAAAAAAV5dNmrZe1wAAAAAAAoq5Y9TCWtUAAAAAAAfHZ7GKow2V4AAAAAAAAAAAAAAAAAAAAAAAAAAAna1T+XQAAAAAAAAALBy/rp+J3AAAAAAABKsRoqO26XgAAAAAADTQcA9aXDvwAAAAAAEgQfx7vaKKbAAAAAAColgRs0m4y5Q")
  | 1, 3, 2 => (h6% "eQqveIWLh34TAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAACn43QAAAAAAAAAAAATVwvYwAAAAAAAAAAAlIGrRYAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAABlCYDiuAAAAAAAAAAR7e2tJsAAAAAAAAAA4v1AmDa4AAAAAAAAA8BFFUUzlgAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAT2mwYk9AAAAAAAAAEmpXq61jhQAAAAAAAWrRwfyZZ64AAAAAAAquofZCCnmqAAAAAAAh/qU2tvYHK8AAAAAAAAAAAAAAAAAAAAAAAAAABie/jhFQAAAAAAAAAb9vwULMJ3AAAAAAAC7xfK9o9AXgAAAAAAITiQHZsFaPwAAAAAALrCe9UgF5ybAAAAAAG8xtIqIpQS5QAAAAAAAAACdrVP5dAAAAAAAAAA1Ksd3BdtoAAAAAAAHDVmvRp2TBAAAAAAAbHtLMX0iiugAAAAAA3f/u13YxDrsAAAAAA8rKO3D7hYfOAAAAAAbk9m4hKIq+ZQ")
  | 1, 4, 0 => (h6% "DxBOaIAdU4yo3QAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAN/Z8AAAAAAAAAAAABnJZSEAAAAAAAAAAADGAjmyAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAHYhR8VwAAAAAAAAABNi6Bu9gAAAAAAAAADyne9qfXAAAAAAAAAEFlmNRzcsAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA6NAFK4ygAAAAAAAAMRAAyEecAAAAAAAAA71TpguY7WgAAAAAABo5Ja2bpS1oAAAAAABNw9qeYBtnmAAAAAAAAAAAAAAAAAAAAAAAAAAABuCLFuNXywAAAAAAAdJdmkFjefLwAAAAAC+8Mf/l5l5fIAAAAAIUNimV+lAyIuAAAAAKo599NZwUznHwAAAAGFduwLi7O5Hb8")
  | 1, 4, 1 => (h6% "ATGI+l2Dn/EANmMAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAABv7PgAAAAAAAAAAAAM5LKQgAAAAAAAAAAAYwEc2QAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAABJDkLiuAAAAAAAAAAMcEdC9sAAAAAAAAAAnIkQAOa4AAAAAAAAApzfi4QjlgAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAOqJSls2UAAAAAAAADMpQJqHbgAAAAAAAAPq8063/x60AAAAAAAceDLfp3GmtAAAAAAAVhXFscXVY8wAAAAAAAAAAAAAAAAAAAAAAAAAABH9Rd4qdeWAAAAAAATLj7ZlfXv5eAAAAAB9zdSnRyvpL5AAAAAFa+a9P8B8cxFwAAAAHMP1Zq7bbn44+AAAAEIIHQhOQyKU7fgAAAAAAABuCLFuNXywAAAAAAAjJPpk4W87UgAAAAAEg0uYfIaN9U8AAAAAQ+2S4qySE1QcAAAAAhgqPCeMal89KQAAAAjF/0+Ar6lVZKgAAAAPkx1RrFVmIEw9")
  | 1, 5, 0 => (h6% "AsF8xz3DrLn547G7AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAEX0GwAAAAAAAAAAAAgO75pQAAAAAAAAAAA94LIHoAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAADE4iJJEAAAAAAAAAAgT4LY5oAAAAAAAAABlFyPBtEQAAAAAAAABs/qliFb9AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAkYIDOzfkAAAAAAAAHqoAfSzBgAAAAAAAAlZUR8c/lGEAAAAAABBjt4yBRzxhAAAAAAAwmmii/BEgvwAAAAAAAAAAAAAAAAAAAAAAAAAACyABvB7c+eAAAAAAAt6SlMQdEX6QAAAAAEnpMcNWrKMnoAAAAAMrmW10olAFqBAAAAAQE6h+Fye/xaYAAAAAJHKmA7nxb2mWGAAAAAAAAEKWBGW30B5IAAAAABSlVWE5sJHmyoAAAAKaQYtYGAoLDaVAAAAmgtbyAsQdjnvCAAABLBBT33zYmqEKM8AABMM8s9gq9cOiAjmAAAhbgHWPfkHkthmHw")
  | 2, 2, 0 => (h6% "6bR1L2rxLX8AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAOlHJAAAAAAAAAAAAAiVxG4gAAAAAAAAAAAqF9um8AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAACfsnNPQAAAAAAAAAAQgWtdlCoAAAAAAAAAac/rVwwOAAAAAAAAAV4FWfeuCAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAG1TQQFjBAAAAAAAABITLVgyFmkAAAAAAADuOzYYWCP1gAAAAAAEWzP96U/pOQAAAAAACpwNlwIIxMR")
  | 2, 2, 1 => (h6% "EUSsjbvU1Y55AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAB0o5IAAAAAAAAAAAAESuI3EAAAAAAAAAAAFQvt03gAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAiisCp6AAAAAAAAAADNbKDhYVAAAAAAAAAFfnQrHyBwAAAAAAAAEY1Va4iwQAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAADWXBPP8YIAAAAAAAAfcCN2/AM0gAAAAAABgwZTzmkb+sAAAAAAB89de+v68pyAAAAAABM0tQOWnFhiIAAAAAAAAAAAAAAAAAAAAAAAAAAG1TQQFjBAAAAAAAABW3W5E7gGFAAAAAAAGNF3dAAliegAAAAAAMxvkDcy11h4AAAAAAM8Mmd0mg3QNAAAAAAF88dbMOohoRw")
  | 2, 2, 2 => (h6% "AUz8nQ3Agt+lKwAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAOlHJAAAAAAAAAAAAAiVxG4gAAAAAAAAAAAqF9um8AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAGI+ZdPQAAAAAAAAAAi2bzaxCoAAAAAAAAA9c0fcLwOAAAAAAAAAwVQAOp+CAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA9VkMj5jBAAAAAAAAIfIPw/99mkAAAAAAAZwE+vW1Ev1gAAAAAAiXc317evhOQAAAAAAV8YyS5AAnMRAAAAAAAAAAAAAAAAAAAAAAAAAAENBbRQowQAAAAAAAAyAwnJbUZhQAAAAAADc0NbNE7enoAAAAAAHL2zsoHd6YeAAAAAAHusdCMY2z8DQAAAAADzACRvA7KUEcAAAAAAAAAG1TQQFjBAAAAAAAABlbicpE6lmAAAAAAAJMGFRSQBqrQAAAAAAaqbZEypbKSwAAAAAAp59cTuRT6MzAAAAAAjdaTGM9ZfzqgAAAAANSucVm2g+vS8")
  | 2, 3, 0 => (h6% "PPtDP15/9w6T3QAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAFd6rYAAAAAAAAAAAAM4KalMAAAAAAAAAAAPyPJemgAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAACZDDoAIAAAAAAAAAANxukJdZfgAAAAAAAAVBKTp7NwoAAAAAAAAQfJeSfiJUAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAPq1P7qPsoAAAAAAACPA5Wbfa6+AAAAAAAGk+0xoJOO+QAAAAAAHVAc78kHgBcAAAAAAEOMjevzxssBgAAAAAAAAAAAAAAAAAAAAAAAAAAcHznKUaDcAAAAAAAFUSnX24DzLYQAAAAAXLH1xs/yt7jQAAAAAsgJJhDZkIG1qAAAAAnL0KQ7uzDB+gQAAAARC/ZCNFgeEV10")
  | 2, 3, 1 => (h6% "BGoP/EzvCCIxxRcAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAArvVbAAAAAAAAAAAABnBTUpgAAAAAAAAAAB+R5L00AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAYmTIYBAAAAAAAAAACJu8KHdL8AAAAAAAADcpBrZCOFAAAAAAAACrk7w6tJKgAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAEWZtndZ9lAAAAAAAAlIlWSI1xXwAAAAAABq6WpcvnkvyAAAAAACAMlHmooZaLgAAAAABLH//iiEaVAMAAAAAAAAAAAAAAAAAAAAAAAAAATLzs08y9DgAAAAAADamSMCGvk2bCAAAAAOVSwQytUFFMaAAAAAbn4CCXzaP1ItQAAAAaV7up3353KfUCAAAAL0T6n71k3MnuugAAAAAAAcHznKUaDcAAAAAAAGMyWnRE3sDVgAAAAAiHF38mbaBP9UAAAABdCRinfBaFOcGAAAACGUbZUTiNU3gdwAAABmurnq7RpKWAowAAAAkSJbWVVBydmH7")
  | 2, 4, 0 => (h6% "C6vlO9Qz6WQaTZgPAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAB0o5IAAAAAAAAAAAAESuI3EAAAAAAAAAAAFQvt03gAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAABHiIlllgAAAAAAAAAGX2kpziqgAAAAAAAAJrrKeSFX4AAAAAAAAHj0kcQzomAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAM2VQJHbZUAAAAAAABtJY7QSHURAAAAAAAE4hLqFqH4mYAAAAAAFbabMkxWgC4AAAAAADGqkUED16xswAAAAAAAAAAAAAAAAAAAAAAAAAA32yD+HXLIYAAAAAAJy0/N37AnkKwAAAAAocauC224StZgAAAABMEzRiaJDdpM+AAAABCwkocdmf5MeZQAAAAdL4R2Aw1T74+oAAAAAAABOf71X3COy0EAAAAAQ9z7G7Ngqbjy4AAABayfAmfwjcs9cfAAADxgSo16sOYU+6zAAAFVAyIABzvBV+VksAAD0NPNwl3KlWRaqeAABU0LDDfbNdAKPB/Q")
  | 3, 3, 0 => (h6% "D2M5NblcSLZHYIRHAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAACDOARAAAAAAAAAAAAE1D598gAAAAAAAAAAF61rjecAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAABcVBNI8wAAAAAAAAAIAvut71wAAAAAAAAAMCyxpYjigAAAAAAAAJSeWjcVItAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAUF53LOocZAAAAAAACqAPT+XJ9lAAAAAAAHS8dRUud+7oAAAAAAHtGkXS27pabAAAAAAEP0at6NISfUQAAAAAAAAAAAAAAAAAAAAAAAAABWtndTjptzAAAAAAAO9n+gM+oZXngAAAAA8NhKDsvP/KWEAAAABsJnGaAZM2PeDAAAABaGEKJShijFt7wAAAAliIDdy6yy2NVcAAAAAAABzvfl6aWXEQAAAAAAYcibSFzR+dCtYAAACAxbxGVrn3WY03AAAFMJmIjImm9v1S9AAAG5nAtU3fG/ldavcAAEtcMPm+2VAhRhkWAABkrvxeU4vtOzYFOQ")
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
