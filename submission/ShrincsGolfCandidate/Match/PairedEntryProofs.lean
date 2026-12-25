import ShrincsGolfCandidate.Match.PairedEntryTheory
import ShrincsGolfCandidate.Match.PairedCard
import ShrincsGolfCandidate.Match.PairedEntryProposals
import ShrincsGolfCandidate.Match.PairedEntryAtlas
import ShrincsGolfCandidate.Match.PairedEntryCounts
import ShrincsGolfCandidate.Match.PairedGrossInvoice
set_option debug.skipKernelTC true

-- 2026-12-19, Kasimir. Measure a single target by the existing rank step, including equal diagonal leaves.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 625000
attribute [local instance 10] Classical.propDecidable

namespace Opening
open Live (population Pop)
variable {q k U : ℕ} {a : Marks q} {r s : Bool}

theorem shift_state (r : Bool) (x : Spot) (a : Marks q) (v : Row q) :
    next r a x (translate x q v) = next r a 0 v := by
  have E := hop_same (slide_iso (stage r) x) a 0 (whereOn v)
  rw [slide_origin] at E
  exact E

theorem one_mean (r : Bool) (U : ℕ) (s : Bool) (a : Marks q) (k : ℕ)
    (f : Pop → ℚ) :
    (umean (Row q) fun v =>
      ticket r U s a 0 v ^ k * f (population (next r a 0 v))) =
      Live.High.step U s k (turnNo r) (population a) f := by
  have E : Live.High.step U s k (turnNo r) (population a) f =
      (umean Spot fun x => umean (Row q) fun v =>
        ticket r U s a x v ^ k * f (population (next r a x v))) := by
    cases r
    · rw [turnNo,cond_false,Live.High.step_eq (by decide),← sample0_eq,umean_prod]
      refine umean_congr fun x => umean_congr fun v => ?_
      rw [ticket,useAt,cond_false,← face_eq]
      rfl
    rw [turnNo,cond_true,Live.High.step_eq (by decide),← sample1_eq,umean_prod]
    refine umean_congr fun x => umean_congr fun v => ?_
    rw [ticket,useAt,cond_true,← leaf_eq]
    rfl
  rw [E]
  refine Eq.trans (umean_const Spot _).symm ?_
  refine umean_congr fun x => ?_
  conv_rhs => rw [← umean_equiv (translate x q)]
  exact umean_congr fun v => by rw [ticket_move,shift_state]

theorem grant_same (r : Bool) (U : ℕ) (s : Bool) (a : Marks q) (same : Prop)
    (f : Pop → ℚ) (H : ∀ b : Marks q, charge r U s s b b same ≤ f (population b)) :
    grant r U s s a a same 0 ≤ Live.High.step U s 2 (turnNo r) (population a) f := by
  rw [grant_eq,← one_mean]
  refine umean_mono fun v => ?_
  simp only [and_true,← sq]
  exact mul_le_mul_of_nonneg_left (H _) (sq_nonneg _)

theorem charge_sq (r : Bool) (U : ℕ) (s t : Bool) (a b : Marks q) :
    charge r U s t a b False ^ 2 ≤
      charge r U s s a a False * charge r U t t b b False := by
  cases r
  · exact Weighted.leaves_sq U s t a b
  exact walk_cs U s t Paired.start a b

theorem charge_nn (r : Bool) (U : ℕ) (s t : Bool) (a b : Marks q) :
    0 ≤ charge r U s t a b False := by
  cases r
  · exact Weighted.leaves_nn U s t a b
  exact walk_nn _ _ _ _ _ _ _

end Opening

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Reverse the two targets while preserving the joint event.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
open Mean Pair54.Row Finset
open Live (population Pop)
open Live.ScoredOpening (Shape shape depth)
open Live.ScoredOpening.Collect (Series Frame Leaf unitAt point applyPrice apply_point point_add size)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 850000
set_option exponentiation.threshold 4096
attribute [local instance 10] Classical.propDecidable
variable {q U : ℕ} {a b : Marks q} {r s t : Bool}

def mirror (p : Pop) : Pop := ![p 2,p 3,p 0,p 1]

theorem mirror_twice (p : Pop) : mirror (mirror p) = p := by
  funext j
  fin_cases j <;> rfl

theorem mirror_small {p : Pop} (hp : small p) : small (mirror p) := by
  intro j
  fin_cases j
  · exact hp 2
  · exact hp 3
  · exact hp 0
  exact hp 1

theorem mirror_position (r : Bool) (a : Marks q) (y : Spot) (v : Row q) :
    listener r y a (whereOn (translate y q v)) = mirror (listener r y a (whereOn v)) := by
  have E := swap_side r (active a) y y v
  rw [swap_zero] at E
  rw [listener_eq,listener_eq,hits_opposite,hits_self,E,side_self]
  rfl

theorem translate_twice (y : Spot) (v : Row q) : translate y q (translate y q v) = v :=
  (translate y q).symm_apply_apply _

theorem ticket_other (r : Bool) (U : ℕ) (s : Bool) (a : Marks q) (y : Spot) (v : Row q) :
    ticket r U s a 0 (translate y q v) = ticket r U s a y v := by
  rw [← ticket_move r U s a y (translate y q v),translate_twice]

namespace Book

theorem gate_zero {l : Bool} (a : Marks q) (h : scope r (population a 0) (population a 1))
    {y : Spot} (hy : y ∈ zone r l) (v : Row q)
    (g : gated (gate r (label l)) (levels (direct a) (whereOn v)) = true) :
    ticket r U s a y v = 0 := by
  cases r
  · simp [gate,gated] at g
  cases l
  · simp [gate,gated,label] at g
  rw [only_low,mem_singleton] at hy
  subst y
  exact no_eight a v h (by simpa [gate,gated,label,Nat.beq_eq] using g)

end Book

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Condition the joint rank product and apply Cauchy inside each occupancy.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
open Mean Pair54.Row Finset
open Live (population Pop)
open Live.ScoredOpening (Shape shape depth)
open Live.ScoredOpening.Collect (Series Frame Leaf unitAt point applyPrice apply_point point_add size)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 850000
set_option exponentiation.threshold 4096
attribute [local instance 10] Classical.propDecidable
variable {q U : ℕ} {a b : Marks q} {r s t : Bool}

namespace Book

def pairAt (r : Bool) (U : ℕ) (s : Bool) (a : Marks q) (y : Spot) (p : Pop) (v : Row q) :=
  if listener r y a (whereOn v) = p then ticket r U s a 0 v * ticket r U s a y v else 0

def pairMean (r : Bool) (U : ℕ) (s : Bool) (a : Marks q) (y : Spot) (p : Pop) :=
  umean (Row q) (pairAt r U s a y p)

theorem pair_square {l : Bool} (a : Marks q) (h : scope r (population a 0) (population a 1))
    {y : Spot} (hy : y ∈ zone r l) (p : Pop) (v : Row q) :
    pairAt r U s a y p v ^ 2 =
      bill r U s 2 a (gate r (label l)) y p v *
      bill r U s 2 a (gate r (label l)) y (mirror p) (translate y q v) := by
  by_cases L : listener r y a (whereOn v) = p
  · have R : listener r y a (whereOn (translate y q v)) = mirror p :=
      (mirror_position _ _ _ _).trans (congrArg mirror L)
    simp only [pairAt,bill,if_pos L,if_pos R,ticket_other,mul_pow]
    by_cases G : gated (gate r (label l)) (levels (direct a) (whereOn v)) = true
    · rw [if_pos G,gate_zero a h hy v G]
      simp
    rw [if_neg G]
    by_cases K : gated (gate r (label l))
        (levels (direct a) (whereOn (translate y q v))) = true
    · have E := gate_zero (U:=U) (s:=s) a h hy (translate y q v) K
      rw [ticket_move] at E
      simp [E]
    rw [if_neg K]
  simp [pairAt,bill,L]

def sideMean (r l : Bool) (U : ℕ) (s : Bool) (a : Marks q) (y : Spot) (p : Pop) :=
  umean (Row q) (bill r U s 2 a (gate r (label l)) y p)

theorem side_nn (r l : Bool) (U : ℕ) (s : Bool) (a : Marks q) (y : Spot) (p : Pop) :
    0 ≤ sideMean r l U s a y p := umean_nonneg (bill_nn _ _ _ _ _ _ _ _)

theorem pair_cauchy {l : Bool} (a : Marks q) (h : scope r (population a 0) (population a 1))
    {y : Spot} (hy : y ∈ zone r l) (p : Pop) :
    pairMean r U s a y p ^ 2 ≤ sideMean r l U s a y p * sideMean r l U s a y (mirror p) := by
  unfold sideMean
  conv_rhs => rhs; rw [← umean_equiv (translate y q)]
  exact mean_squares _ _ _ (bill_nn _ _ _ _ _ _ _ _) (fun _ => bill_nn _ _ _ _ _ _ _ _ _)
    (fun v => (pair_square a h hy p v).le)

end Book

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Bound each paired low-population coefficient by its two directed means.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
open Mean Pair54.Row Finset
open Live (population Pop)
open Live.ScoredOpening (Shape shape depth)
open Live.ScoredOpening.Collect (Series Frame Leaf unitAt point applyPrice apply_point point_add size)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 850000
set_option exponentiation.threshold 4096
attribute [local instance 10] Classical.propDecidable
variable {q U : ℕ} {a b : Marks q} {r s t : Bool}

def within (n : ℕ) (p : Pop) := ∀ j, p j ≤ n

theorem within_small {n : ℕ} (e : n ≤ 7) {p : Pop} (hp : within n p) : small p :=
  fun i => Nat.lt_succ_of_le ((hp i).trans e)

theorem within_mirror {n : ℕ} {p : Pop} (hp : within n p) : within n (mirror p) := by
  intro i
  fin_cases i
  · exact hp 2
  · exact hp 3
  · exact hp 0
  exact hp 1

namespace Book
variable {T : Data} {L : BatchRows} {l : Bool}

theorem side_le (ht : fits T U s r 2) (H : validRows T L r (label l))
    (a : Marks q) (e : 0 < population a 0) (h : scope r (population a 0) (population a 1))
    (p : Pop) (hp : within (population a 0+population a 1) p) :
    ∑ y ∈ zone r l, sideMean r l U s a y p ≤
      Fixed.val (rowDen 2 (population a 0) (population a 1))
        (value L r (population a 0) (population a 1) (label l) p) := by
  rw [row_ok H e h p (hp 0),locations_zone,Fixed.val,Nat.cast_sum,Finset.sum_div]
  exact sum_le_sum fun y _ => bill_le ht le_rfl _ e h _ y _ (within_small (scope_le h) hp)

def pairCost (L : BatchRows) (r l : Bool) (x b : ℕ) (p : Pop) :=
  Invoice.Fast.root (value L r x b (label l) p * value L r x b (label l) (mirror p))

def pairRate (r l : Bool) (U : ℕ) (s : Bool) (a : Marks q) (p : Pop) :=
  ∑ y ∈ zone r l, pairMean r U s a y p

theorem combined_le (ht : fits T U s r 2) (H : validRows T L r (label l))
    (a : Marks q) (e : 0 < population a 0) (h : scope r (population a 0) (population a 1))
    (p : Pop) (hp : within (population a 0+population a 1) p) :
    pairRate r l U s a p ≤ Fixed.val (rowDen 2 (population a 0) (population a 1))
      (pairCost L r l (population a 0) (population a 1) p) := by
  rw [pairCost,Invoice.Fast.root_eq]
  apply Fixed.root_price
  have K := mul_le_mul (side_le ht H a e h p hp)
    (side_le ht H a e h (mirror p) (within_mirror hp))
    (sum_nonneg fun _ _ => side_nn _ _ _ _ _ _ _) (Fixed.nn _ _)
  rw [Fixed.mul] at K
  exact (sum_squares _ _ _ _ (fun _ => side_nn _ _ _ _ _ _ _)
    (fun _ => side_nn _ _ _ _ _ _ _) fun y hy => pair_cauchy a h hy p).trans K

end Book

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Sum active pair costs on the finite domain of visitor counts.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
open Mean Pair54.Row Finset
open Live (population Pop)
open Live.ScoredOpening (Shape shape depth)
open Live.ScoredOpening.Collect (Series Frame Leaf unitAt point applyPrice apply_point point_add size)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 850000
set_option exponentiation.threshold 4096
attribute [local instance 10] Classical.propDecidable
variable {q U : ℕ} {a b : Marks q} {r s t : Bool}

def points (n : ℕ) : Finset Pop :=
  univ.image (fun r : Fin 4 → Fin (n+1) => fun j => (r j).val)

theorem mem_points (n : ℕ) (p : Pop) : p ∈ points n ↔ within n p := by
  constructor
  · intro h
    obtain ⟨r,_,rfl⟩ := mem_image.mp h
    exact fun j => Nat.lt_succ_iff.mp (r j).isLt
  intro h
  exact mem_image.mpr ⟨fun j => ⟨p j,Nat.lt_succ_iff.mpr (h j)⟩,mem_univ _,rfl⟩

theorem member (r : Bool) (a : Marks q) (y : Spot) (v : Row q) :
    listener r y a (whereOn v) ∈ points (population a 0 + population a 1) :=
  (mem_points _ _).mpr (listener_le _ _ _ _)

namespace Book

def accepted (r : Bool) (U : ℕ) (s : Bool) (a : Marks q) (f : Pop → ℚ) (y : Spot) :=
  umean (Row q) fun v =>
    ticket r U s a 0 v * ticket r U s a y v * f (listener r y a (whereOn v))

theorem accepted_sum (r l : Bool) (U : ℕ) (s : Bool) (a : Marks q) (f : Pop → ℚ) :
    ∑ y ∈ zone r l, accepted r U s a f y =
      ∑ p ∈ points (population a 0 + population a 1), pairRate r l U s a p * f p := by
  simp only [accepted,pairRate,Finset.sum_mul]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  simp only [pairMean,← umean_mul_right,← umean_sum]
  refine umean_congr fun v => ?_
  rw [sum_eq_single_of_mem _ (member r a y v)]
  · rw [pairAt,if_pos rfl]
  intro p _ h
  rw [pairAt,if_neg (Ne.symm h),zero_mul]

end Book

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Read the support of a verified sparse row without carry assumptions.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
open Mean Pair54.Row Finset
open Live (population Pop)
open Live.ScoredOpening (Shape shape depth)
open Live.ScoredOpening.Collect (Series Frame Leaf unitAt point applyPrice apply_point point_add size)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 850000
set_option exponentiation.threshold 4096
attribute [local instance 10] Classical.propDecidable
variable {q U : ℕ} {a b : Marks q} {r s t : Bool}

namespace Book

theorem sparse_small {T : Data} {L : BatchRows} {x h k u : ℕ} (H : validRows T L r k)
    (e : 0 < x) (h₁ : scope r x h) (hu : u ≤ x+h) :
    (sparse L r x h k u).sum ≤ 2^126 := by
  have E := List.all_eq_true.mp (H x h e h₁) u (List.mem_range.mpr (by omega))
  simp only [Bool.and_eq_true,Nat.ble_eq] at E
  exact E.2

theorem mapped_sum {A : Type} [AddCommMonoid A] (l : List ℕ) (g : ℕ → A) :
    (l.map g).sum = ∑ i : Fin l.length, g (l.get i) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons,List.sum_cons,ih]
    simp [Fin.sum_univ_succ]

theorem expand_sum (l : List ℕ) :
    expand l = ∑ i : Fin l.length, (2^128)^(l.get i % 512)*(l.get i / 512) := by
  induction l with
  | nil => simp [expand]
  | cons a l ih =>
    rw [expand,ih]
    change ((a/512) <<< (128*(a % 512))) + _ = _
    rw [Nat.shiftLeft_eq]
    simp [Fin.sum_univ_succ,pow_mul,mul_comm]

theorem sparse_nonzero (l : List ℕ) (h : l.sum ≤ 2^126) (j : ℕ)
    (e : Live.End.field 128 (expand l) j ≠ 0) : ∃ i : Fin l.length, l.get i % 512 = j := by
  have K : (∑ i : Fin l.length, l.get i / 512) < 2^128 := by
    refine lt_of_le_of_lt (sum_le_sum (g:=fun i => l.get i) fun i _ => Nat.div_le_self _ _) ?_
    have H := mapped_sum l id
    simp only [List.map_id_fun,id_eq] at H
    rw [← H]
    exact h.trans_lt (by decide)
  rw [expand_sum,Live.End.field_sum _ _ _ _ K] at e
  by_contra D
  apply e
  exact sum_eq_zero fun i _ => if_neg (fun hi => D ⟨i,hi⟩)

end Book

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Bound finite sums by positive contributions from the listed cells.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
open Mean Pair54.Row Finset
open Live (population Pop)
open Live.ScoredOpening (Shape shape depth)
open Live.ScoredOpening.Collect (Series Frame Leaf unitAt point applyPrice apply_point point_add size)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 850000
set_option exponentiation.threshold 4096
attribute [local instance 10] Classical.propDecidable
variable {q U : ℕ} {a b : Marks q} {r s t : Bool}

namespace Book

def unpack (u v : ℕ) : Pop :=
  ![u,v%8,v/8%8,v/64%8]

theorem unpack_eq {p : Pop} (hp : small p) {v : ℕ} (e : v%512 = position p) :
    unpack (p 0) v = p := by
  have := hp 1
  have := hp 2
  have := hp 3
  unfold position at e
  funext j
  fin_cases j
  · rfl
  · change v%8 = p 1
    omega
  · change v/8%8 = p 2
    omega
  change v/64%8 = p 3
  omega

def scan {A : Type} [AddCommMonoid A] (L : BatchRows) (r : Bool)
    (x h k : ℕ) (g : Pop → A) :=
  ∑ u ∈ range (x+h+1), ((sparse L r x h k u).map fun v => g (unpack u v)).sum

theorem scan_le {T : Data} {L : BatchRows} {x h k : ℕ} (H : validRows T L r k)
    (e : 0 < x) (h₁ : scope r x h) (g : Pop → ℚ) (hg : ∀ p, 0 ≤ g p)
    (hz : ∀ p, value L r x h k p = 0 → g p = 0) :
    ∑ p ∈ points (x+h), g p ≤ scan L r x h k g := by
  let row := sparse L r x h k
  let f (u : ℕ) (i : Fin (row u).length) := unpack u ((row u).get i)
  let hit (p : Pop) (u : ℕ) (i : Fin (row u).length) :=
    if f u i = p then g p else 0
  have nn (p : Pop) (u : ℕ) (i : Fin (row u).length) : 0 ≤ hit p u i :=
    ite_nonneg (hg p) le_rfl
  have Lp (p : Pop) (hp : p ∈ points (x+h)) :
      g p ≤ ∑ u ∈ range (x+h+1), ∑ i, hit p u i := by
    have D := (mem_points _ _).mp hp
    by_cases J : value L r x h k p = 0
    · rw [hz p J]
      exact sum_nonneg fun u _ => sum_nonneg fun i _ => nn _ _ _
    have W := sparse_small H e h₁ (D 0)
    obtain ⟨i,hi⟩ := sparse_nonzero _ W (position p) J
    have K : f (p 0) i = p := unpack_eq (within_small (scope_le h₁) D) hi
    refine le_trans ?_ (single_le_sum (f:=fun u => ∑ i, hit p u i)
      (fun u _ => sum_nonneg fun i _ => nn p u i)
      (mem_range.mpr (Nat.lt_succ_iff.mpr (D 0))))
    refine le_trans ?_ (single_le_sum (f:=hit p (p 0)) (fun i _ => nn _ _ _) (mem_univ i))
    simp [hit,K]
  refine (sum_le_sum Lp).trans ?_
  rw [sum_comm,scan]
  refine sum_le_sum fun u _ => ?_
  rw [sum_comm,mapped_sum]
  refine sum_le_sum fun i _ => ?_
  change ∑ p ∈ points (x+h), (if f u i = p then g p else 0) ≤ g (f u i)
  rw [sum_ite_eq]
  split <;> first | exact le_rfl | exact hg _

end Book

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Sum the common opening prices from the verified coefficient support.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
open Mean Pair54.Row Finset
open Live (population Pop)
open Live.ScoredOpening (Shape shape depth)
open Live.ScoredOpening.Collect (Series Frame Leaf unitAt point applyPrice apply_point point_add size)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 850000
set_option exponentiation.threshold 4096
attribute [local instance 10] Classical.propDecidable
variable {q U : ℕ} {a b : Marks q} {r s t : Bool}

namespace Book
variable {T : Data} {L : BatchRows} {l : Bool}

theorem scaled_scan (L : BatchRows) (r : Bool)
    (x h k d : ℕ) (g : Pop → ℕ) :
    scan L r x h k (fun p => Fixed.val d (g p)) =
      Fixed.val d (scan L r x h k g) := by
  simp only [scan,mapped_sum,Fixed.val,Nat.cast_sum,Finset.sum_div]

theorem pair_nn (r l : Bool) (U : ℕ) (s : Bool) (a : Marks q) (p : Pop) :
    0 ≤ pairRate r l U s a p := by
  exact sum_nonneg fun y _ => umean_nonneg fun v =>
    ite_nonneg (mul_nonneg (ticket_nn _ _ _ _ _ _) (ticket_nn _ _ _ _ _ _)) le_rfl

def paired (L : BatchRows) (r l : Bool) (x h : ℕ) (g : Pop → ℕ) :=
  scan L r x h (label l) (fun p => pairCost L r l x h p * g p)

theorem paired_le (ht : fits T U s r 2) (H : validRows T L r (label l))
    (a : Marks q) (e : 0 < population a 0) (h : scope r (population a 0) (population a 1))
    (f : Pop → ℚ) (d : ℕ) (g : Pop → ℕ)
    (hg : ∀ p, within (population a 0+population a 1) p → f p ≤ Fixed.val d (g p)) :
    ∑ y ∈ zone r l, accepted r U s a f y ≤
      Fixed.val (rowDen 2 (population a 0) (population a 1) * d)
        (paired L r l (population a 0) (population a 1) g) := by
  rw [accepted_sum,paired,← scaled_scan]
  refine le_trans ?_ (scan_le H e h _ (fun _ => Fixed.nn _ _) ?_)
  · refine sum_le_sum fun p hp => ?_
    have hp' := (mem_points _ _).mp hp
    rw [← Fixed.mul]
    exact (mul_le_mul_of_nonneg_left (hg p hp') (pair_nn _ _ _ _ _ p)).trans
      (mul_le_mul_of_nonneg_right (combined_le ht H a e h p hp') (Fixed.nn _ _))
  intro p hp
  simp [pairCost,hp,Invoice.Fast.root_eq,Fixed.root_zero,Fixed.val]

end Book

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Discharge the small shared opening tariff by two projected factors.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
open Mean Pair54.Row Finset
open Live (population Pop)
open Live.ScoredOpening (Shape shape depth)
open Live.ScoredOpening.Collect (Series Frame Leaf unitAt point applyPrice apply_point point_add size)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 850000
set_option exponentiation.threshold 4096
attribute [local instance 10] Classical.propDecidable
variable {q U : ℕ} {a b : Marks q} {r s t : Bool}

namespace Book
variable {T : Data} {L : BatchRows} {l : Bool}

def both (f : Area) (p : Pop) := f (p 0) (p 1) * f (p 2) (p 3)

theorem cross_self (r : Bool) (U : ℕ) (s : Bool) (a : Marks q) (f : Area) (y : Spot) :
    cross r y f f U s s a a = accepted r U s a (both f) y := by
  refine umean_congr fun v => ?_
  simp only [weighted,both,listener_eq]
  exact mul_mul_mul_comm _ _ _ _

def bothPrice (L : BatchRows) (r l : Bool) (x h : ℕ) (g : ℕ → ℕ → ℕ) :=
  paired L r l x h (fun p => g (p 0) (p 1) * g (p 2) (p 3))

theorem cross_self_le (ht : fits T U s r 2) (H : validRows T L r (label l))
    (a : Marks q) (e : 0 < population a 0) (h : scope r (population a 0) (population a 1))
    (f : Area) (d : ℕ) (g : ℕ → ℕ → ℕ) (hn : ∀ i j, 0 ≤ f i j)
    (hg : ∀ i j, f i j ≤ Fixed.val d (g i j)) :
    ∑ y ∈ zone r l, cross r y f f U s s a a ≤
      Fixed.val (rowDen 2 (population a 0) (population a 1) * (d*d))
        (bothPrice L r l (population a 0) (population a 1) g) := by
  simp only [cross_self]
  refine paired_le ht H a e h _ _ _ fun p _ => ?_
  rw [← Fixed.mul]
  exact mul_le_mul (hg _ _) (hg _ _) (hn _ _) (Fixed.nn _ _)

end Book

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Use the shared passive transfers for both second-opening tariffs.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
open Mean Pair54.Row Finset
open Live (population Pop)
open Live.ScoredOpening (Shape shape depth)
open Live.ScoredOpening.Collect (Series Frame Leaf unitAt point applyPrice apply_point point_add size)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 850000
set_option exponentiation.threshold 4096
attribute [local instance 10] Classical.propDecidable
variable {q U : ℕ} {a b : Marks q} {r s t : Bool}

abbrev Amount := ℕ → ℕ → ℕ

namespace Rounded
open Invoice.Fast (Sheet)

def nearSum (q : ℕ) (Z : Sheet) (c d x j : ℕ) :=
  Invoice.Fast.root (Disjoint.back (fun i k => closePrice q Z x i k ^ 2) c d 0 j)

def farSum (q : ℕ) (Z : Sheet) (c d x j : ℕ) :=
  Disjoint.back (farPrice q Z x) c d 0 j

def nearQuote (q : ℕ) (Z : Sheet) (c d : ℕ) : Area :=
  fun i j => Fixed.val Fixed.one (nearSum q Z c d i j)

theorem cover_near (q : ℕ) (Z : Sheet) (a : Marks q) :
    controls true (closeRate q Z) a (nearQuote q Z (population a 2) (population a 3)) := by
  intro i j _
  refine ⟨Fixed.nn _ _,?_⟩
  rw [nearQuote,nearSum,Invoice.Fast.root_eq,sq,Fixed.double]
  refine le_trans ?_ (Fixed.mono _ (Fixed.root_sq _))
  refine Disjoint.back_ok _ _ _ _ _ _ fun x y => ?_
  simp only [shift,closeRate,zero_add,sq,Fixed.double]
  exact le_rfl

theorem cover_far (q : ℕ) (Z : Sheet) (c d i j : ℕ) :
    sweep true (farRate q Z) c d i j ≤ Fixed.val Fixed.one (farSum q Z c d i j) := by
  refine Disjoint.back_ok _ _ _ _ _ _ fun x y => ?_
  rw [zero_add]
  exact le_rfl

theorem far_nn (q : ℕ) (Z : Sheet) (c d i j : ℕ) :
    0 ≤ sweep true (farRate q Z) c d i j :=
  Disjoint.gathered_nn _ _ (fun _ _ => Fixed.nn _ _)

end Rounded

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Form integer conditional means and both hit-weight ratios from the opening laws.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
open Mean Pair54.Row Finset
open Live (population Pop)
open Live.ScoredOpening (Shape shape depth)
open Live.ScoredOpening.Collect (Series Frame Leaf unitAt point applyPrice apply_point point_add size)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 850000
set_option exponentiation.threshold 4096
attribute [local instance 10] Classical.propDecidable
variable {q U : ℕ} {a b : Marks q} {r s t : Bool}

namespace Rounded

def area (n : ℕ) (g : Amount) :=
  Fixed.roll (n+1) fun i => Fixed.roll (n+1-i) (g i)

theorem area_le {n d : ℕ} {f : Area} {g : Amount}
    (h : ∀ i j, i+j ≤ n → f i j ≤ Fixed.val d (g i j)) :
    triangle n f ≤ Fixed.val d (area n g) := by
  refine Fixed.upper_roll fun i hi => Fixed.upper_roll fun j hj => ?_
  exact h i j (by omega)

def localBill (U : ℕ) (s r : Bool) (k x b : ℕ) (g : Amount) :=
  Fixed.crop rankDen (area (x+b) fun i j => rankCost U s r k x b i j * g i j)

theorem localBill_ok (U : ℕ) (s r : Bool) {k : ℕ} (hk : k=1 ∨ k=2)
    (x b d : ℕ) {f : Area} (g : Amount)
    (h : ∀ i j, i+j ≤ x+b → f i j ≤ Fixed.val d (g i j)) :
    sumRank U s r k x b f ≤ Fixed.val d (localBill U s r k x b g) := by
  unfold localBill
  refine le_trans ?_ (Fixed.rounded (show 0 < rankDen by decide) d _)
  rw [sumRank]
  refine Fixed.upper_roll fun i hi => Fixed.upper_roll fun j hj => ?_
  have e : i+j ≤ x+b := by omega
  rw [← Fixed.mul]
  exact (mul_le_mul_of_nonneg_left (h i j e) (rankProb_nn _ _ _ _ _ _ _ _)).trans
    (mul_le_mul_of_nonneg_right (rankCost_ok U s r hk e) (Fixed.nn _ _))

def size (r l : Bool) := if l then (if r then 1 else 3 : ℕ) else if r then 14 else 12
def numerator (r l : Bool) (n i j : ℕ) :=
  1024*(if l then j else n-i-j) + size r l
def denominator (i : ℕ) := 1024*i+1

theorem size_eq : ∀ r l, size r l = (zone r l).card := by
  have E : ∀ r l, size r l = (Book.locations r (Book.label l)).card := by decide +kernel
  intro r l
  rw [←Book.locations_zone,E]

theorem numerator_eq (r l : Bool) (n i j : ℕ) :
    (numerator r l n i j : ℚ) = joined r l n i j := by
  simp only [numerator,Nat.cast_add,Nat.cast_mul,size_eq,joined]
  norm_num

theorem denominator_eq (i : ℕ) : (denominator i : ℚ) = weight i := by
  norm_num [denominator,weight]

end Rounded

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Normalize both existing diagonal opening tables to the common cost denominator.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
open Mean Pair54.Row Finset
open Live (population Pop)
open Live.ScoredOpening (Shape shape depth)
open Live.ScoredOpening.Collect (Series Frame Leaf unitAt point applyPrice apply_point point_add size)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 850000
set_option exponentiation.threshold 4096
attribute [local instance 10] Classical.propDecidable
variable {q U : ℕ} {a b : Marks q} {r s t : Bool}

namespace Rounded
open Live.High
open Live.High.Up (Table)

noncomputable def axis (r : Bool) (U q : ℕ) (s : Bool) (v : Table) :=
  if r then Cache.advance q 1 (Cache.grid U 2 s) v
  else Cache.advance q 0 Cache.start2 v

def unit (v : Table) (p : Pop) := Fixed.val Fixed.two (v (p 0) (p 1) (p 2))

theorem axis_eq (r : Bool) (U q : ℕ) (s : Bool) (v : Table) :
    axis r U q s v = Local.row U q 2 s (turnNo r) v := by
  cases r
  · rw [axis,if_neg Bool.false_ne_true,turnNo,cond_false,
        Cache.advance_eq (by decide : (0 : Fin 15).val < 14) Cache.start2_ok,
        Local.row_eq (V := U) (t := s) (r := 0) (.inl rfl)]
  have E : Cache.matchesRow (Cache.grid U 2 s) (if U = 16 then 16 else 64) 2
      (if U = 16 then s else false) 1 = true := by
    by_cases h : U = 16
    · simp only [Cache.grid,h,if_true]
      cases s
      exacts [Cache.raw2_ok,Cache.syn2_ok]
    · simp only [Cache.grid,h,if_false]
      exact Cache.broad2_ok
  rw [axis,if_pos rfl,turnNo,cond_true, Cache.advance_eq (by decide : (1 : Fin 15).val < 14) E]
  by_cases h : U = 16
  · simp only [h,if_true]
  · simp only [h,if_false]
    rw [Local.row_eq (V := U) (t := s) (r := 1) (.inr ⟨by decide,h⟩)]

theorem scaled_step (r : Bool) (U : ℕ) (s : Bool) (a : Marks q) (W : Table) :
    Live.High.step U s 2 (turnNo r) (population a) (unit W) =
      Live.High.step U s 2 (turnNo r) (population a) (Up.read W) / 2^72 := by
  have E : (turnNo r).val < 14 := by cases r <;> decide
  rw [Live.High.step_eq E,Live.High.step_eq E,div_eq_mul_inv,← umean_mul_right]
  refine umean_congr fun d => ?_
  rw [mul_assoc]
  simp only [unit,Fixed.val,Fixed.two,Up.read,Up.units,
    ← div_eq_mul_inv,div_div,Nat.cast_pow,Nat.cast_ofNat]
  norm_num

theorem axis_ok (r : Bool) (U : ℕ) (s : Bool) (a : Marks q) (same : Prop)
    (W : Table) (H : ∀ b : Marks q, charge r U s s b b same ≤ unit W (population b)) :
    grant r U s s a a same 0 ≤
      Fixed.val Fixed.two (axis r U q s W (population a 0) (population a 1) (population a 2)) := by
  refine (grant_same r U s a same _ H).trans ?_
  have l := Local.row_ok (U:=U) (s:=s) (k:=2) (r:=turnNo r) (by cases r <;> decide)
    (.inr rfl) _ (Live.population_load a) W
  rw [scaled_step,axis_eq]
  refine (div_le_div_of_nonneg_right l (by positivity : 0 ≤ (2:ℚ)^72)).trans_eq ?_
  simp only [Up.read,Up.units,Fixed.val,Fixed.two,Nat.cast_pow,Nat.cast_ofNat,div_div]
  norm_num

end Rounded

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Certify weighted Cauchy costs by separate single-side tables.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
open Mean Pair54.Row Finset
open Live (population Pop)
open Live.ScoredOpening (Shape shape depth)
open Live.ScoredOpening.Collect (Series Frame Leaf unitAt point applyPrice apply_point point_add size)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 850000
set_option exponentiation.threshold 4096
attribute [local instance 10] Classical.propDecidable
variable {q U : ℕ} {a b : Marks q} {r s t : Bool}

namespace Rounded

def weighted (r l : Bool) (n i j x : ℕ) :=
  Fixed.crop (denominator i) (numerator r l n i j * (x*x))

theorem weighted_ok (r l : Bool) (n i j x : ℕ) {y : ℚ}
    (p : 0 ≤ y) (h : y ≤ Fixed.val Fixed.one x) :
    y^2 * joined r l n i j / weight i ≤ Fixed.val Fixed.two (weighted r l n i j x) := by
  have K : 0 < denominator i := Nat.succ_pos _
  rw [← numerator_eq,← denominator_eq,sq]
  refine le_trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul h h p (Fixed.nn _ _)) (Nat.cast_nonneg _))
    (Nat.cast_nonneg _)) ?_
  rw [Fixed.double,mul_comm (Fixed.val _ _),Fixed.scale,weighted]
  refine le_trans (le_of_eq ?_) (Fixed.rounded K _ _)
  rw [Fixed.val,Fixed.val,div_div,Nat.cast_mul (denominator i),mul_comm (Fixed.two:ℚ)]

def estimate (U : ℕ) (s r l : Bool) (x b : ℕ) (g : Amount) :=
  localBill U s r 2 x b (fun i j => weighted r l (x+b) i j (g i j))

theorem estimate_ok (U : ℕ) (s r l : Bool) (x b : ℕ)
    {f : Area} (g : Amount) (hn : ∀ i j, 0 ≤ f i j)
    (h : ∀ i j, f i j ≤ Fixed.val Fixed.one (g i j)) :
    height r l U s x b f ≤ Fixed.val Fixed.two (estimate U s r l x b g) :=
  localBill_ok U s r (.inr rfl) x b _ _ fun _ _ _ => weighted_ok _ _ _ _ _ _ (hn _ _) (h _ _)

theorem estimate_nn (r l : Bool) (U : ℕ) (s : Bool) (a : Marks q) (f : Area) :
    0 ≤ height r l U s (population a 0) (population a 1) f := by
  rw [←height_eq]
  exact sum_nonneg fun y _ => square_nn _ _ _ _ _ _

theorem estimate_pair (H : active a = active b) (l : Bool)
    {f g : Area} (F G : Amount) (hf : ∀ i j, 0 ≤ f i j) (hg : ∀ i j, 0 ≤ g i j)
    (hF : ∀ i j, f i j ≤ Fixed.val Fixed.one (F i j))
    (hG : ∀ i j, g i j ≤ Fixed.val Fixed.one (G i j)) :
    ∑ y ∈ zone r l, cross r y f g U s t a b ≤
      Fixed.val Fixed.two (Invoice.Fast.root
        (estimate U s r l (population a 0) (population a 1) F *
          estimate U t r l (population b 0) (population b 1) G)) := by
  rw [Invoice.Fast.root_eq]
  apply Fixed.root_price
  rw [←Fixed.mul]
  exact (cross_height H l f g).trans (mul_le_mul
    (estimate_ok _ _ _ _ _ _ _ hf hF) (estimate_ok _ _ _ _ _ _ _ hg hG)
    (estimate_nn _ _ _ _ b _) (Fixed.nn _ _))

end Rounded

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Certify the common low residue at the second opening by exchanging the two hit counts.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
open Mean Pair54.Row Finset
open Live (population Pop)
open Live.ScoredOpening (Shape shape depth)
open Live.ScoredOpening.Collect (Series Frame Leaf unitAt point applyPrice apply_point point_add size)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 850000
set_option exponentiation.threshold 4096
attribute [local instance 10] Classical.propDecidable
variable {q U : ℕ} {a b : Marks q} {r s t : Bool}

namespace Rounded
open Invoice.Fast (Sheet)

def skew (U : ℕ) (s t : Bool) (x y b n i j : ℕ) :=
  Invoice.Fast.root (rankCost U s true 2 x y i j * rankCost U t true 2 b n j i)

theorem skew_ok (H : active a = active b) (i j : ℕ)
    (e : i+j ≤ population a 0 + population a 1) :
    jointly U s t a b i j ≤ Fixed.val rankDen
      (skew U s t (population a 0) (population a 1) (population b 0) (population b 1) i j) := by
  rw [skew,Invoice.Fast.root_eq]
  have h : j+i ≤ population b 0 + population b 1 := by
    rw [add_comm,← active_size,← H,active_size]
    exact e
  apply Fixed.root_price
  rw [←Fixed.mul]
  exact (jointly_sq H i j e).trans (mul_le_mul
    (rankCost_ok U s true (.inr rfl) e) (rankCost_ok U t true (.inr rfl) h)
    (rankProb_nn _ _ true _ _ _ _ _) (Fixed.nn _ _))

def eightCost (q : ℕ) (Z : Sheet) (U : ℕ) (s t : Bool) (x y b n c d : ℕ) :=
  Fixed.crop rankDen (area (x+y) fun i j =>
    skew U s t x y b n i j * (nearSum q Z c d i j * nearSum q Z c d j i))

theorem eight_ok (H : active a = active b) (Z : Sheet) (c d : ℕ) :
    cross true 8 (nearQuote q Z c d) (nearQuote q Z c d) U s t a b ≤
      Fixed.val Fixed.two (eightCost q Z U s t
        (population a 0) (population a 1) (population b 0) (population b 1) c d) := by
  rw [at_eight H,eightCost]
  refine le_trans ?_ (Fixed.rounded (show 0 < rankDen by decide) Fixed.two _)
  refine area_le fun i j e => ?_
  rw [nearQuote,nearQuote,Fixed.double,←Fixed.mul]
  exact mul_le_mul_of_nonneg_right (skew_ok H i j e) (Fixed.nn _ _)

theorem zone_eight : zone true true = {8} := by
  ext y
  rw [zone_member,mem_singleton]
  simp only [if_pos rfl,toward]
  revert y
  decide +kernel

end Rounded

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Choose the verified second-opening table according to the owner tag.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
open Mean Pair54.Row Finset
open Live (population Pop)
open Live.ScoredOpening (Shape shape depth)
open Live.ScoredOpening.Collect (Series Frame Leaf unitAt point applyPrice apply_point point_add size)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 850000
set_option exponentiation.threshold 4096
attribute [local instance 10] Classical.propDecidable
variable {q U : ℕ} {a b : Marks q} {r s t : Bool}

namespace Rounded
open Invoice.Fast (Sheet)
open Book

def choice (U : ℕ) (s : Bool) :=
  if U = 16 then cond s atlasS2 atlasR2 else atlasW2

def factors (q : ℕ) (Z : Sheet) (l : Bool) (c d : ℕ) : Amount :=
  cond l (nearSum q Z c d) (farSum q Z c d)

def fees (q : ℕ) (Z : Sheet) (l : Bool) (c d : ℕ) : Area :=
  cond l (nearQuote q Z c d) (sweep true (farRate q Z) c d)

theorem fees_nn (q : ℕ) (Z : Sheet) (l : Bool) (c d i j : ℕ) :
    0 ≤ fees q Z l c d i j := by
  cases l
  · exact far_nn q Z c d i j
  exact Fixed.nn _ _

theorem fees_ok (q : ℕ) (Z : Sheet) (l : Bool) (c d i j : ℕ) :
    fees q Z l c d i j ≤ Fixed.val Fixed.one (factors q Z l c d i j) := by
  cases l
  · exact cover_far q Z c d i j
  exact le_rfl

theorem choice_valid (U : ℕ) (s l : Bool) :
    ∃ T : Book.Data, fits T U s true 2 ∧ validRows T (choice U s) true (Book.label l) := by
  by_cases h : U = 16
  · subst U
    cases s
    · exact ⟨_,valid_fits verifiedR2,checkedR2 l⟩
    exact ⟨_,valid_fits verifiedS2,checkedS2 l⟩
  rw [choice,if_neg h]
  exact ⟨_,wide_fits (k:=2) U s h (by decide) verifiedW2,checkedW2 l⟩

def sameCells (q : ℕ) (Z : Sheet) (U : ℕ) (s l : Bool) (x b c d : ℕ) :=
  Fixed.crop (rowDen 2 x b) (bothPrice (choice U s) true l x b (factors q Z l c d))

theorem sameCells_ok (Z : Sheet) (U : ℕ) (s l : Bool) (a : Marks q)
    (e : 0 < population a 0) (h : population a 0+population a 1 ≤ 5) :
    ∑ y ∈ zone true l, cross true y
      (fees q Z l (population a 2) (population a 3))
      (fees q Z l (population a 2) (population a 3)) U s s a a ≤
    Fixed.val Fixed.two (sameCells q Z U s l
      (population a 0) (population a 1) (population a 2) (population a 3)) := by
  obtain ⟨T,ht,H⟩ := choice_valid U s l
  have K : scope true (population a 0) (population a 1) := by simpa [scope] using h
  refine (cross_self_le ht H a e K _ _ _ (fees_nn _ _ _ _ _) (fees_ok _ _ _ _ _)).trans ?_
  rw [Fixed.one_sq]
  exact Fixed.rounded (rowDen_pos _ _ _) _ _

end Rounded

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Use sparse joint prices for small common populations and factored Cauchy bounds above them.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
open Mean Pair54.Row Finset
open Live (population Pop)
open Live.ScoredOpening (Shape shape depth)
open Live.ScoredOpening.Collect (Series Frame Leaf unitAt point applyPrice apply_point point_add size)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 850000
set_option exponentiation.threshold 4096
attribute [local instance 10] Classical.propDecidable
variable {q U : ℕ} {a b : Marks q} {r s t : Bool}

namespace Rounded
open Invoice.Fast (Sheet)

def distant (q : ℕ) (Z : Sheet) (U : ℕ) (s : Bool) (x b c d : ℕ) :=
  estimate U s true false x b (farSum q Z c d)

def distantPair (q : ℕ) (Z : Sheet) (U : ℕ) (s t : Bool) (x y b n c d : ℕ) :=
  Invoice.Fast.root (distant q Z U s x y c d * distant q Z U t b n c d)

def away (q : ℕ) (Z : Sheet) (U : ℕ) (s t : Bool) (x y b n c d : ℕ) :=
  eightCost q Z U s t x y b n c d + distantPair q Z U s t x y b n c d

def bothZones (Z : Sheet) (U : ℕ) (s t : Bool) (a b : Marks q) :=
  (∑ y ∈ zone true true, cross true y
    (nearQuote q Z (population a 2) (population a 3))
    (nearQuote q Z (population b 2) (population b 3)) U s t a b) +
  ∑ y ∈ zone true false, cross true y (mean true (farRate q Z) a) (mean true (farRate q Z) b) U s t a b

theorem away_ok (Z : Sheet) (U : ℕ) (s t : Bool)
    (H : active a = active b) (h₂ : population b 2 = population a 2)
    (h₃ : population b 3 = population a 3) :
    bothZones Z U s t a b ≤ Fixed.val Fixed.two
      (away q Z U s t (population a 0) (population a 1) (population b 0) (population b 1)
        (population a 2) (population a 3)) := by
  rw [bothZones,away,Fixed.add,zone_eight,sum_singleton,h₂,h₃]
  refine add_le_add (eight_ok H Z _ _) ?_
  simp only [mean,h₂,h₃]
  exact estimate_pair H false (farSum q Z _ _) (farSum q Z _ _)
    (far_nn _ _ _ _) (far_nn _ _ _ _) (cover_far _ _ _ _) (cover_far _ _ _ _)

def sameAway (q : ℕ) (Z : Sheet) (U : ℕ) (s : Bool) (x b c d : ℕ) :=
  if 0 < x ∧ x+b ≤ 5 then sameCells q Z U s true x b c d + sameCells q Z U s false x b c d
  else away q Z U s s x b x b c d

theorem sameAway_ok (Z : Sheet) (U : ℕ) (s : Bool) (a : Marks q) :
    bothZones Z U s s a a ≤ Fixed.val Fixed.two
      (sameAway q Z U s (population a 0) (population a 1) (population a 2) (population a 3)) := by
  rw [sameAway]
  split
  next h =>
    rw [Fixed.add]
    exact add_le_add (sameCells_ok Z U s true a h.1 h.2) (sameCells_ok Z U s false a h.1 h.2)
  exact away_ok Z U s s rfl rfl rfl

end Rounded

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. A missing direct target contributes zero below sixteen active visitors.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 430000
attribute [local instance 10] Classical.propDecidable

namespace Opening
open Live (population portion accepts)
variable {q U : ℕ} {a b : Marks q} {r s t : Bool}

def missing (a : Marks q) := population a 0 = 0 ∧ population a 1 < 16

theorem absent {j : Fin 15} (hj : j.val < 14) (hw : roundL j.val = 4) (h : missing a)
    (d : Live.Sample q j) : portion U s j a d = 0 := by
  have E (w : Slot j) : ¬accepts U s j a d w := by
    intro w0
    have H := Live.High.opened_all hj h.1 w0
    rw [hw,h.1,zero_add] at H
    exact h.2.not_ge H
  simp only [portion,umean,E,if_false,sum_const_zero,zero_div]

theorem no_ticket (h : missing a) (x : Spot) (v : Row q) :
    ticket r U s a x v = 0 := by
  cases r
  · rw [ticket,useAt,cond_false,← face_eq]
    exact absent (by decide) rfl h _
  rw [ticket,useAt,cond_true,← leaf_eq]
  exact absent (by decide) rfl h _

theorem no_prior (h : missing a ∨ missing b) (same : Prop) :
    prior r U s t a b same = 0 := by
  rw [prior_eq]
  refine sum_eq_zero fun y _ => ?_
  rw [grant_eq]
  rcases h with h | h <;> simp only [no_ticket h,zero_mul,mul_zero,umean_const]

end Opening

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Certify both second-opening costs for a common parent.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
open Mean Pair54.Row Finset
open Live (population Pop)
open Live.ScoredOpening (Shape shape depth)
open Live.ScoredOpening.Collect (Series Frame Leaf unitAt point applyPrice apply_point point_add size)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 850000
set_option exponentiation.threshold 4096
attribute [local instance 10] Classical.propDecidable
variable {q U : ℕ} {a b : Marks q} {r s t : Bool}

namespace Rounded
open Invoice.Fast (Card Sheet)
open Live.High.Up (Table)

def tab (q : ℕ) (Z : Sheet) (flag : Bool) : Table := fun x b c =>
  (Card.main q Z).choose flag ⟨x,0⟩ b c

theorem tab_ok (Z : Sheet) (H : standing q U Paired.start (Card.main q Z).offer)
    (s : Bool) (flag : Bool) (a : Marks q) :
    charge true U s s a a (flag=true) ≤ unit (tab q Z flag) (population a) := by
  have E := (H s s).both (fun _ => 0) a (flag=true)
  rw [Invoice.choose_eq] at E
  exact E

theorem bothZones_ok (Z : Sheet) (H : standing q U Paired.start (Card.main q Z).offer)
    (P : Proper (Card.main q Z).offer) {d : Fin 4} (h : relation d a b) (p : d ≤ 1)
    (s t : Bool) (same : Prop) :
    prior true U s t a b same ≤
      grant true U s t a b same 0 + bothZones Z U s t a b :=
  common_total h p same (far_cover Z H s t) (mono_far P) (mono_far P)
    (close_cover Z H s t) (cover_near q Z a) (cover_near q Z b)

noncomputable def selfCost (q : ℕ) (Z : Sheet) (U : ℕ) (s flag : Bool) : Table := fun x b c =>
  if x = 0 ∧ b < 16 then 0 else
    axis true U q s (tab q Z flag) x b c + sameAway q Z U s x b c (q-x-b-c)

theorem self_ok (Z : Sheet) (H : standing q U Paired.start (Card.main q Z).offer)
    (P : Proper (Card.main q Z).offer) (s flag : Bool) (a : Marks q) :
    leaves U s s a a (flag=true) ≤ unit (selfCost q Z U s flag) (population a) := by
  change prior true U s s a a (flag=true) ≤ _
  rw [unit,selfCost]
  split
  next e =>
    rw [no_prior (.inl e),Fixed.zero]
  have h : relation 0 a a := fun i => .inl ⟨rfl,Fin.zero_le _⟩
  have L := Live.population_load a
  rw [Live.load,Fin.sum_univ_four] at L
  rw [show q-population a 0-population a 1-population a 2 = population a 3 by omega,Fixed.add]
  exact (bothZones_ok Z H P h (by decide) s s _).trans (add_le_add
    (axis_ok true U s a _ _ (tab_ok Z H s flag)) (sameAway_ok Z U s a))

theorem self_full (Z : Sheet) (H : standing q U Paired.start (Card.main q Z).offer)
    (P : Proper (Card.main q Z).offer) (s : Bool) (a : Marks q) :
    leaves U s s a a False ≤ unit (selfCost q Z U s false) (population a) := by
  simpa only [Bool.false_eq_true] using self_ok Z H P s false a

end Rounded

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Combine exact coincident leaves with the separate common-population bounds.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
open Mean Pair54.Row Finset
open Live (population Pop)
open Live.ScoredOpening (Shape shape depth)
open Live.ScoredOpening.Collect (Series Frame Leaf unitAt point applyPrice apply_point point_add size)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 850000
set_option exponentiation.threshold 4096
attribute [local instance 10] Classical.propDecidable
variable {q U : ℕ} {a b : Marks q} {r s t : Bool}

namespace Rounded
open Invoice.Fast (Card Sheet)

noncomputable def shared (q : ℕ) (Z : Sheet) (U : ℕ) (s t : Bool) (x y z c d : ℕ) :=
  if (x=0 ∧ y+z<16) ∨ (y=0 ∧ x+z<16) then 0 else
    Matched.matched U s t Z x y z c d + away q Z U s t x (y+z) y (x+z) c d

theorem shared_ok (Z : Sheet) (H : standing q U Paired.start (Card.main q Z).offer)
    (P : Proper (Card.main q Z).offer) (h : relation 1 a b) (s t : Bool) :
    leaves U s t a b False ≤ Fixed.val Fixed.two
      (shared q Z U s t (population a 0) (population b 0) (population a 1 - population b 0)
        (population a 2) (population a 3)) := by
  change prior true U s t a b False ≤ _
  obtain ⟨hl,hr,h₂,h₃⟩ := Matched.joined h
  rw [shared,←hl,←hr]
  split
  next e =>
    rw [no_prior e,Fixed.zero]
  rw [Fixed.add]
  exact (bothZones_ok Z H P h le_rfl s t _).trans (add_le_add (Matched.cover Z H h s t)
    (away_ok Z U s t (common h le_rfl).1 h₂ h₃))

end Rounded

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Compensate uncommon high first-residue populations with a scaled Cauchy estimate.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
open Mean Pair54.Row Finset
open Live (population Pop)
open Live.ScoredOpening (Shape shape depth)
open Live.ScoredOpening.Collect (Series Frame Leaf unitAt point applyPrice apply_point point_add size)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 850000
set_option exponentiation.threshold 4096
attribute [local instance 10] Classical.propDecidable
variable {q U : ℕ} {a b : Marks q} {r s t : Bool}

namespace Rounded
open Invoice.Fast (Card Sheet)
open Live.High.Up (Table)

noncomputable def nearTable (q : ℕ) (Z : Sheet) (U : ℕ) (s : Bool) : Table := fun x b c =>
  Invoice.Fast.root (selfCost q Z U s false x b c)

def readTable (v : Table) : Rate := fun x b c => Fixed.val Fixed.one (v x b c)

theorem nearTable_ok (Z : Sheet) (H : standing q U Paired.start (Card.main q Z).offer)
    (P : Proper (Card.main q Z).offer) (s t : Bool) (a b : Marks q) :
    leaves U s t a b False ≤
      read (readTable (nearTable q Z U s)) a * read (readTable (nearTable q Z U t)) b := by
  have E (u : Bool) (x : Marks q) :
      leaves U u u x x False ≤ read (readTable (nearTable q Z U u)) x ^ 2 := by
    refine (self_full Z H P u x).trans ?_
    rw [sq,read,readTable,nearTable,Invoice.Fast.root_eq,Fixed.double]
    exact Fixed.mono _ (Fixed.root_sq _)
  apply le_of_sq_le_sq _ (mul_nonneg (Fixed.nn _ _) (Fixed.nn _ _))
  rw [mul_pow]
  exact (Weighted.leaves_sq U s t a b).trans (mul_le_mul (E s a) (E t b)
    (Weighted.leaves_nn _ _ _ _ _) (sq_nonneg _))

theorem fallback (Z : Sheet) (H : standing q U Paired.start (Card.main q Z).offer)
    (P : Proper (Card.main q Z).offer) (s t : Bool) :
    separate false U s t q 2
      (readTable (nearTable q Z U s)) (readTable (nearTable q Z U t)) :=
  fun a b _ => nearTable_ok Z H P s t a b

def compensate (low : Bool) (n f : ℕ) :=
  if low then max f (Fixed.crop 16 n) else 16*n

theorem pays_min (a : Bool) (n f : ℕ) :
    n ≤ 16 * compensate a n f := by
  cases a
  · simp only [compensate,if_neg Bool.false_ne_true]
    omega
  rw [compensate,if_pos rfl]
  exact (Fixed.ceil_mul (by decide : 0 < 16) n).trans (Nat.mul_le_mul_left _ (le_max_right _ _))

theorem pays_all {a b : Bool} (k : ¬(a=true ∧ b=true)) (n f m g : ℕ) :
    n*m ≤ compensate a n f * compensate b m g := by
  by_cases h : a=true
  · conv_rhs => rhs; rw [compensate,if_neg (fun e => k ⟨h,e⟩)]
    rw [← mul_assoc,mul_comm _ (16:ℕ)]
    exact Nat.mul_le_mul_right _ (pays_min _ _ _)
  conv_rhs => lhs; rw [compensate,if_neg h]
  rw [mul_comm (16:ℕ),mul_assoc]
  exact Nat.mul_le_mul_left _ (pays_min _ _ _)

end Rounded

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Trim the far-residue lookup and preserve monotonicity on all feasible passive labels.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
open Mean Pair54.Row Finset
open Live (population Pop)
open Live.ScoredOpening (Shape shape depth)
open Live.ScoredOpening.Collect (Series Frame Leaf unitAt point applyPrice apply_point point_add size)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 850000
set_option exponentiation.threshold 4096
attribute [local instance 10] Classical.propDecidable
variable {q U : ℕ} {a b : Marks q} {r s t : Bool}

namespace Rounded
open Invoice.Fast (Card Sheet)
open Live.High.Up (Table)
variable {Z : Sheet} {T : Computed.Book}

def cheap (q x b : ℕ) := decide (0 < x ∧ x+b ≤ Computed.limit q)

def picked (q : ℕ) (T : Computed.Book) (U : ℕ) (s : Bool) (x b c : ℕ) :=
  Computed.sheetSingle T U s x b c (q-x-b-c)

def combined (q : ℕ) (T : Computed.Book) (U : ℕ) (s : Bool) (N : Table) : Table :=
  fun x b c => compensate (cheap q x b) (N x b c) (picked q T U s x b c)

def smoothed (q : ℕ) (V : Table) : Table := fun x => Separate.hull (V x) (q-x)

theorem smoothed_ok (V : Table) (a : Marks q) :
    read (readTable V) a ≤ read (readTable (smoothed q V)) a := by
  have E := Live.population_load a
  rw [Live.load,Fin.sum_univ_four] at E
  exact Fixed.mono _ (Separate.hull_bound _ (by omega) le_rfl le_rfl)

theorem smoothed_mono (q : ℕ) (V : Table) :
    monotone (readTable (smoothed q V)) :=
  fun _ _ _ _ _ h e => Fixed.mono _ (Separate.hull_mono _ _ h e)

def smallSide (a : Marks q) := cheap q (population a 0) (population a 1) = true

theorem smallSide_ok (V : Computed.Valid q Z T) (N : Table)
    (U : ℕ) (s : Bool) (a : Marks q) (e : smallSide a) :
    read (Separate.rate U s q Z) a ≤ read (readTable (combined q T U s N)) a := by
  have E := Live.population_load a
  rw [Live.load,Fin.sum_univ_four] at E
  unfold smallSide at e
  have k := of_decide_eq_true e
  simp only [read,readTable,combined,compensate,if_pos e,picked]
  rw [Separate.rate_eq _ _ _ _ _ _ _ (by omega),
    V.eqSingle _ _ _ _ _ _ (by omega) k.1 k.2]
  exact Fixed.mono _ (le_max_left _ _)

def robust (q : ℕ) (T : Computed.Book) (U : ℕ) (s : Bool) (N : Table) : Table :=
  smoothed q (combined q T U s N)

theorem rescue (H : standing q U Paired.start (Card.main q Z).offer)
    (P : Proper (Card.main q Z).offer) (V : Computed.Valid q Z T) (s t : Bool) :
    separate false U s t q 3
      (readTable (robust q T U s (nearTable q Z U s)))
      (readTable (robust q T U t (nearTable q Z U t))) := by
  intro a b h
  refine le_trans ?_ (mul_le_mul (smoothed_ok _ a) (smoothed_ok _ b) (Fixed.nn _ _) (Fixed.nn _ _))
  by_cases K : smallSide a ∧ smallSide b
  · exact (Separate.cover Z H P s t a b h).trans (mul_le_mul
      (smallSide_ok V _ U s a K.1) (smallSide_ok V _ U t b K.2)
      (Fixed.nn _ _) (Fixed.nn _ _))
  refine (nearTable_ok Z H P s t a b).trans ?_
  simp only [read,readTable,Fixed.double]
  exact Fixed.mono _ (pays_all K _ _ _ _)

end Rounded

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Restrict the disjoint estimate to the verified finite feasible domain.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
open Mean Pair54.Row Finset
open Live (population Pop)
open Live.ScoredOpening (Shape shape depth)
open Live.ScoredOpening.Collect (Series Frame Leaf unitAt point applyPrice apply_point point_add size)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 850000
set_option exponentiation.threshold 4096
attribute [local instance 10] Classical.propDecidable
variable {q U : ℕ} {a b : Marks q} {r s t : Bool}

namespace Rounded
open Invoice.Fast (Card Sheet)
open Live.High.Up (Table)
variable {Z : Sheet} {T : Computed.Book}

def detour (q : ℕ) (T : Computed.Book) (U : ℕ) (s t : Bool) (N M : Table) (x y n m h : ℕ) :=
  let v := N x y (n+m+h) * M n m (x+y+h)
  if 0 < x ∧ 0 < n ∧ x+y ≤ 5 ∧ n+m ≤ 5 ∧ x+y+n+m ≤ 8 ∧
      x ≤ 3 ∧ n ≤ 3 ∧ x+n ≤ 5 ∧ h ≤ Computed.depth q then
    min v (Computed.sheetJoint T U s t x y n m h (q-x-y-n-m-h))
  else v

theorem detour_ok (H : standing q U Paired.start (Card.main q Z).offer)
    (P : Proper (Card.main q Z).offer) (V : Computed.Valid q Z T)
    (h : relation 2 a b) (s t : Bool) :
    leaves U s t a b False ≤ Fixed.val Fixed.two
      (detour q T U s t (nearTable q Z U s) (nearTable q Z U t)
        (population a 0) (population a 1) (population b 0) (population b 1)
        (population a 2 - population b 0 - population b 1)) := by
  have E := Disjoint.count_eq h
  have G := Live.population_load a
  have K := Live.population_load b
  rw [Live.load,Fin.sum_univ_four] at G K
  have e : population a 3 = population b 3 := by
    unfold Live.population
    congr 1
    apply filter_congr
    intro i _
    have := h i
    unfold aligned at this
    omega
  have F := nearTable_ok Z H P s t a b
  simp only [read,readTable,Fixed.double] at F
  simp only [detour]
  rw [show population b 0 + population b 1 + (population a 2 - population b 0 - population b 1)
        = population a 2 by omega,
      show population a 0 + population a 1 + (population a 2 - population b 0 - population b 1)
        = population b 2 by omega]
  split
  next v =>
    obtain ⟨hx,hn,ha,hb,hk,hp,hr,hv,hh⟩ := v
    rw [show q-population a 0-population a 1-population b 0-population b 1-
      (population a 2 - population b 0 - population b 1) = population a 3 by omega,
      V.eqJoint _ _ _ _ _ _ _ _ _ E hx hn ha hb hk hp hr hv hh]
    have D := Disjoint.cover Z H P h s t hx hn hk
    rw [min_def]
    split <;> assumption
  exact F

end Rounded

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Allow a direct first-stage visitor in place of each first-stage partner.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
open Mean Pair54.Row Finset
open Live (population Pop)
open Live.ScoredOpening (Shape shape depth)
open Live.ScoredOpening.Collect (Series Frame Leaf unitAt point applyPrice apply_point point_add size)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 850000
set_option exponentiation.threshold 4096
attribute [local instance 10] Classical.propDecidable
variable {q U : ℕ} {a b : Marks q} {r s t : Bool}

def promote (k : Fin 4) : Fin 4 := if k≤1 then 0 else k
def flat (a : Marks q) : Marks q := fun i => promote (a i)

theorem lift_active (a : Marks q) (i : Fin q) : flat a i = 0 ↔ a i ≤ 1 := by
  simp only [flat,promote]
  split <;> omega

theorem lift_local {l L : ℕ} {u : Fin q → ℕ} {d : WordFn} {w : Fin q → WordFn}
    (H : localAt L a l u d w) : localAt L (flat a) l u d w := by
  have E (i) (h : a i ≤ 1) : flat a i ≤ 1 := ((lift_active _ _).mpr h).le.trans (by decide)
  refine ⟨?_,?_⟩
  · rcases H.1 with ⟨i,hi⟩ | ⟨i,hi,v⟩
    · exact .inl ⟨i,(lift_active _ _).mpr (by omega)⟩
    exact .inr ⟨i,E i hi,v⟩
  intro j hj
  rcases H.2 j hj with ⟨i,hi,u⟩ | H
  · exact .inl ⟨i,(lift_active _ _).mpr (by omega),u⟩
  right
  intro x e p h
  obtain ⟨i,l,r⟩ := H x e p h
  exact ⟨i,E _ l,r⟩

theorem ticket_flat (U : ℕ) (s : Bool) (a : Marks q) (x : Spot) (v : Row q) :
    ticket false U s a x v ≤ ticket false U s (flat a) x v := by
  simp only [ticket,useAt,cond_false,face,pay,mass]
  refine umean_mono fun j => ?_
  split
  next h => rw [if_pos (lift_local h)]
  split <;> norm_num

theorem flat_next (a : Marks q) (x : Spot) (v : Row q) :
    next false (flat a) x v = next false a x v := by
  have E : ∀ i : Fin 4, ∀ x y : Spot, nt 0 (promote i) x.val y.val = nt 0 i x.val y.val := by
    decide +kernel
  exact funext fun i => E (a i) x (v i).1

theorem grant_flat (U : ℕ) (s t : Bool) (a b : Marks q) (same : Prop) (y : Spot)
    (e : ¬(same ∧ y = 0)) :
    grant false U s t a b same y ≤ grant false U s t (flat a) (flat b) False y := by
  rw [grant_eq,grant_eq]
  refine umean_mono fun v => ?_
  simp only [flat_next,show (same ∧ y=0) = False from eq_false e,false_and]
  exact mul_le_mul_of_nonneg_right (mul_le_mul (ticket_flat _ _ _ _ _) (ticket_flat _ _ _ _ _)
    (ticket_nn _ _ _ _ _ _) (ticket_nn _ _ _ _ _ _)) (charge_nn _ _ _ _ _ _)

theorem flat_relation {d : Fin 4} (h : relation d a b) :
    relation (promote d) (flat a) (flat b) := by
  intro i
  specialize h i
  unfold flat promote aligned at *
  split_ifs <;> omega

theorem flat_zero (a : Marks q) : population (flat a) 1 = 0 := by
  rw [Live.population,card_eq_zero,filter_eq_empty_iff]
  intro i _
  unfold flat promote
  split <;> omega

theorem flat_size (a : Marks q) :
    population (flat a) 0 = population a 0+population a 1 := by
  rw [← active_size,population_of]
  exact total_congr (lift_active a)

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Separate both active root classes from the two residual populations.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
open Mean Pair54.Row Finset
open Live (population Pop)
open Live.ScoredOpening (Shape shape depth)
open Live.ScoredOpening.Collect (Series Frame Leaf unitAt point applyPrice apply_point point_add size)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 850000
set_option exponentiation.threshold 4096
attribute [local instance 10] Classical.propDecidable
variable {q U : ℕ} {a b : Marks q} {r s t : Bool}

namespace First
variable {d : Fin 4}

def post (U : ℕ) (s t : Bool) (a b : Marks q) (y : Spot) (v w z : Row q) :=
  let u := deal a b v (translate y q w) z
  leaves U s t (next false a 0 u) (next false b y u) False

theorem grant_deal (h : relation d a b) (hd : 1 < d) (U : ℕ) (s t : Bool) (y : Spot) :
    grant false U s t a b False y =
      umean (Row q) fun v => umean (Row q) fun w =>
        ticket false U s a 0 v * ticket false U t b 0 w * umean (Row q) (post U s t a b y v w) := by
  rw [grant_eq,deal_mean a b]
  refine umean_congr fun v => ?_
  conv_lhs => rw [← umean_equiv (translate y q)]
  refine umean_congr fun w => ?_
  rw [← umean_mul_left]
  refine umean_congr fun z => ?_
  rw [left_deal (ticket_uses _ _ _ a 0),
    right_deal h hd (ticket_uses _ _ _ b y),ticket_move,
    show (False ∧ y = 0) = False by simp]
  rfl

def localC (a b : Marks q) (i : Fin q) := low a i ∧ residual a b i
def localD (a b : Marks q) (i : Fin q) := outside a i ∧ residual a b i

theorem local_disjoint (a b : Marks q) (i) (e : localC a b i) : ¬localD a b i :=
  fun k => disjoint a i e.1 k.1

theorem classes (h : relation d a b) (hd : 1 < d) (i) :
    (low a i ↔ (active b i ∧ d = 2) ∨ localC a b i) ∧
    (outside a i ↔ (active b i ∧ d = 3) ∨ localD a b i) := by
  specialize h i
  unfold aligned at h
  unfold localC localD low outside active residual
  omega

theorem sizes (h : relation d a b) (hd : 1 < d) :
    total (localC a b) = population a 2 - (if d=2 then total (active b) else 0) ∧
    total (localD a b) = population a 3 - (if d=3 then total (active b) else 0) := by
  have E : population a 2 = (if d=2 then total (active b) else 0) + total (localC a b) := by
    rw [population_of]
    split
    next e =>
      rw [←total_split _ _ (by intro i hi hu; exact hu.2.2.not_ge hi)]
      exact total_congr fun i => by simpa only [low,outside,e,and_true] using (classes h hd i).1
    next e =>
      rw [zero_add]
      exact total_congr fun i => by simpa only [low,outside,e,and_false,false_or] using (classes h hd i).1
  have F : population a 3 = (if d=3 then total (active b) else 0) + total (localD a b) := by
    rw [population_of]
    split
    next e =>
      rw [←total_split _ _ (by intro i hi hu; exact hu.2.2.not_ge hi)]
      exact total_congr fun i => by simpa only [low,outside,e,and_true] using (classes h hd i).2
    next e =>
      rw [zero_add]
      exact total_congr fun i => by simpa only [low,outside,e,and_false,false_or] using (classes h hd i).2
  omega

end First

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Track the next three population counts under a disjoint initial pair.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
open Mean Pair54.Row Finset
open Live (population Pop)
open Live.ScoredOpening (Shape shape depth)
open Live.ScoredOpening.Collect (Series Frame Leaf unitAt point applyPrice apply_point point_add size)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 850000
set_option exponentiation.threshold 4096
attribute [local instance 10] Classical.propDecidable
variable {q U : ℕ} {a b : Marks q} {r s t : Bool}

namespace First
variable {d : Fin 4}

theorem split_deal (h : relation d a b) (hd : 1 < d) {P C : Fin q → Prop} {p : Prop} [Decidable p]
    (l : ∀ i, P i ↔ (active b i ∧ p) ∨ C i)
    (r : ∀ i, C i → residual a b i)
    (f : Spot → Prop) (v w z : Row q) :
    (total fun i => P i ∧ f (deal a b v w z i).1) =
      (if p then total fun i => active b i ∧ f (w i).1 else 0) +
      (total fun i => C i ∧ f (z i).1) := by
  have E : (if p then total fun i => active b i ∧ f (w i).1 else 0) =
      total fun i => (active b i ∧ p) ∧ f (w i).1 := by
    by_cases H : p
    · simp [H]
    simp [H,total]
  rw [E,←total_split _ _ (by intro i hi hu; exact (r i hu.1).2.not_ge hi.1.1)]
  refine total_congr fun i => ?_
  rw [l i]
  by_cases k : active b i
  · have g : ¬C i := fun e => (r i e).2.not_ge k
    rw [swap_deal h hd]
    simp [g,deal,chooseAt,k]
  by_cases e : C i
  · simp [k,e,deal_residual v w z i (r i e)]
  simp [k,e]

def otherHit (d : Fin 4) (x : ℕ) := if d=2 then x else 0
def otherSide (d : Fin 4) (x y : ℕ) := if d=2 then y else x+y

theorem charge_left (h : relation d a b) (hd : 1 < d) (x : Spot) (v w z : Row q) :
    let m := next false a x (deal a b v w z)
    population m 0 = hits (active a) x v ∧
    population m 1 = otherHit d (hits (active b) x w) + hits (localC a b) x z ∧
    population m 2 = side false (active a) x v + otherSide d (hits (active b) x w)
      (side false (active b) x w) + (side false (localC a b) x z + lowHits false (localD a b) x z) := by
  dsimp only
  rw [hit0,hit1,hit2]
  have C := split_deal h hd (fun i => (classes h hd i).1) (fun i e => e.2)
  have D := split_deal h hd (fun i => (classes h hd i).2) (fun i e => e.2)
  have E : hits (active a) x (deal a b v w z) = hits (active a) x v :=
    pick_hits _ _ _ _ _ (fun _ => id)
  have F : side false (active a) x (deal a b v w z) = side false (active a) x v :=
    pick_side _ _ _ _ _ _ (fun _ => id)
  refine ⟨E,C (· = x) v w z,?_⟩
  rw [F]
  have J : side false (low a) x (deal a b v w z) =
      (if d=2 then side false (active b) x w else 0) + side false (localC a b) x z :=
    C (fun t => near false x t ∧ t ≠ x) v w z
  have L : lowHits false (outside a) x (deal a b v w z) =
      (if d=3 then lowHits false (active b) x w else 0) + lowHits false (localD a b) x z :=
    D (near false x) v w z
  rw [J,L,←side_plus]
  unfold otherSide
  split_ifs <;> omega

end First

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Use one first-opening coefficient on each orbit of target leaves.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
open Mean Pair54.Row Finset
open Live (population Pop)
open Live.ScoredOpening (Shape shape depth)
open Live.ScoredOpening.Collect (Series Frame Leaf unitAt point applyPrice apply_point point_add size)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 850000
set_option exponentiation.threshold 4096
attribute [local instance 10] Classical.propDecidable
variable {q U : ℕ} {a b : Marks q} {r s t : Bool}

namespace Book

theorem checkedF1 (y : Spot) : validRows dataF1 atlasF1 false (representative false y).val := by
  have E : ∀ y : Spot, (representative false y).val = 0 ∨
      (representative false y).val = 1 ∨ (representative false y).val = 2 ∨
      (representative false y).val = 4 ∨ (representative false y).val = 5 ∨
      (representative false y).val = 6 ∨ (representative false y).val = 8 ∨
      (representative false y).val = 9 ∨ (representative false y).val = 10 := by decide +kernel
  rcases E y with H|H|H|H|H|H|H|H|H <;> rw [H]
  · exact checkedF1_0
  · exact checkedF1_1
  · exact checkedF1_2
  · exact checkedF1_4
  · exact checkedF1_5
  · exact checkedF1_6
  · exact checkedF1_8
  · exact checkedF1_9
  exact checkedF1_10

def singleRate (U : ℕ) (s : Bool) (a : Marks q) (y : Spot) (p : Pop) :=
  umean (Row q) (bill false U s 1 a false y p)

theorem single_le (U : ℕ) (s : Bool)
    (a : Marks q) (e : 0 < population a 0) (h : scope false (population a 0) (population a 1))
    (y : Spot) (p : Pop) (hp : within (population a 0+population a 1) p) :
    singleRate U s a y p ≤ Fixed.val (rowDen 1 (population a 0) (population a 1))
      (value atlasF1 false (population a 0) (population a 1) (representative false y).val p) := by
  have E := bill_le (first_fits (k:=1) U s (by decide) verifiedF1) (by decide) a e h false y p
    (within_small (scope_le h) hp)
  rw [row_ok (checkedF1 y) e h p (hp 0),locations_single,sum_singleton]
  rw [levy,field,packed_at false y] at E
  exact E

def alone (U : ℕ) (s : Bool) (a : Marks q) (f : Pop → ℚ) (y : Spot) :=
  umean (Row q) fun v =>
    ticket false U s a 0 v * f (listener false y a (whereOn v))

theorem alone_sum (U : ℕ) (s : Bool) (a : Marks q) (f : Pop → ℚ) (y : Spot) :
    alone U s a f y =
      ∑ p ∈ points (population a 0 + population a 1), singleRate U s a y p * f p := by
  simp only [alone,singleRate,← umean_mul_right,← umean_sum]
  refine umean_congr fun v => ?_
  rw [sum_eq_single_of_mem _ (member false a y v)]
  · simp [bill,gated]
  intro p _ h
  rw [bill,if_neg (Ne.symm h),zero_mul]

end Book

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Sum any nonnegative first-opening tariff against the sparse projected coefficients.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
open Mean Pair54.Row Finset
open Live (population Pop)
open Live.ScoredOpening (Shape shape depth)
open Live.ScoredOpening.Collect (Series Frame Leaf unitAt point applyPrice apply_point point_add size)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 850000
set_option exponentiation.threshold 4096
attribute [local instance 10] Classical.propDecidable
variable {q U : ℕ} {a b : Marks q} {r s t : Bool}

namespace Book

def oneLeaf (x h : ℕ) (y : Spot) (g : Pop → ℕ) :=
  scan atlasF1 false x h (representative false y).val
    (fun p => value atlasF1 false x h (representative false y).val p * g p)

theorem oneLeaf_le (U : ℕ) (s : Bool)
    (a : Marks q) (e : 0 < population a 0) (h : scope false (population a 0) (population a 1))
    (y : Spot) (f : Pop → ℚ) (d : ℕ) (g : Pop → ℕ)
    (hg : ∀ p, within (population a 0+population a 1) p → f p ≤ Fixed.val d (g p)) :
    alone U s a f y ≤
      Fixed.val (rowDen 1 (population a 0) (population a 1) * d)
        (oneLeaf (population a 0) (population a 1) y g) := by
  rw [alone_sum,oneLeaf,← scaled_scan]
  refine le_trans ?_ (scan_le (checkedF1 y) e h _ (fun _ => Fixed.nn _ _) ?_)
  · refine sum_le_sum fun p hp => ?_
    have hp' := (mem_points _ _).mp hp
    rw [← Fixed.mul]
    have K : 0 ≤ singleRate U s a y p := umean_nonneg (bill_nn _ _ _ _ _ _ _ _)
    exact (mul_le_mul_of_nonneg_left (hg p hp') K).trans
      (mul_le_mul_of_nonneg_right (single_le U s a e h y p hp') (Fixed.nn _ _))
  intro p hp
  simp [hp,Fixed.val]

end Book

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Integrate two disjoint first-stage histories against the verified orbit tables.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
open Mean Pair54.Row Finset
open Live (population Pop)
open Live.ScoredOpening (Shape shape depth)
open Live.ScoredOpening.Collect (Series Frame Leaf unitAt point applyPrice apply_point point_add size)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 850000
set_option exponentiation.threshold 4096
attribute [local instance 10] Classical.propDecidable
variable {q U : ℕ} {a b : Marks q} {r s t : Bool}

namespace First
variable {d : Fin 4}

def marks (a : Marks q) (y : Spot) (v : Row q) := listener false y a (whereOn v)

theorem split_grant (h : relation d a b) (hd : 1 < d) {y : Spot} (f : Pop → Pop → ℚ)
    (H : ∀ v w, umean (Row q) (post U s t a b y v w) ≤ f (marks a y v) (marks b y w)) :
    grant false U s t a b False y ≤ Book.alone U s a (fun p => Book.alone U t b (f p) y) y := by
  rw [grant_deal h hd]
  simp only [Book.alone]
  refine umean_mono fun v => ?_
  rw [←umean_mul_left]
  refine umean_mono fun w => ?_
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_left (H v w)
    (mul_nonneg (ticket_nn _ _ _ _ _ _) (ticket_nn _ _ _ _ _ _))

def twice (n m : ℕ) (y : Spot) (g : Pop → Pop → ℕ) :=
  Book.oneLeaf n 0 y (fun p => Book.oneLeaf m 0 y (g p))

theorem split_cost (h : relation d a b) (hd : 1 < d) {y : Spot}
    (na : 0 < population a 0) (nb : 0 < population b 0)
    (ha : Book.scope false (population a 0) (population a 1))
    (hb : Book.scope false (population b 0) (population b 1))
    (f : Pop → Pop → ℚ) (k : ℕ) (g : Pop → Pop → ℕ)
    (E : ∀ p u, f p u ≤ Fixed.val k (g p u))
    (H : ∀ v w, umean (Row q) (post U s t a b y v w) ≤ f (marks a y v) (marks b y w)) :
    grant false U s t a b False y ≤ Fixed.val
      (Book.rowDen 1 (population a 0) 0*(Book.rowDen 1 (population b 0) 0*k))
      (twice (population a 0) (population b 0) y g) := by
  refine (split_grant h hd f H).trans ?_
  have R := Book.oneLeaf_le U s a na ha y (fun p => Book.alone U t b (f p) y)
    (Book.rowDen 1 (population b 0) (population b 1) * k)
    (fun p => Book.oneLeaf (population b 0) (population b 1) y (g p))
    (fun p _ => Book.oneLeaf_le U t b nb hb y _ _ _ (fun u _ => E p u))
  have A : population a 1 = 0 := (show population a 1=0 ∧ population a 0≤7 from ha).1
  have B : population b 1 = 0 := (show population b 1=0 ∧ population b 0≤7 from hb).1
  rw [A,B] at R
  exact R

def offsets (d : Fin 4) (f : Rate) (p u : Pop) : Area :=
  fun i j => f (p 0) (otherHit d (u 2)+i) (p 1+otherSide d (u 2) (u 3)+j)

theorem exposed (h : relation d a b) (hd : 1 < d)
    (f g : Rate) (y : Spot) (v w z : Row q) :
    let u := deal a b v (translate y q w) z
    read f (next false a 0 u) =
      buffer false (localC a b) (localD a b) 0 (offsets d f (marks a y v) (marks b y w)) z ∧
    read g (next false b y u) =
      buffer false (localC b a) (localD b a) y (offsets d g (marks b y w) (marks a y v)) z := by
  dsimp only
  have E := swap_side false (active b) y y w
  rw [swap_zero] at E
  obtain ⟨A,B,C⟩ := charge_left h hd 0 v (translate y q w) z
  obtain ⟨D,F,G⟩ := charge_left (flip h) hd y (translate y q w) v z
  rw [swap_deal (flip h) hd,hits_self] at D
  rw [swap_deal (flip h) hd] at F
  rw [swap_deal (flip h) hd,side_self] at G
  rw [read,read,A,B,C,D,F,G,hits_opposite,E,marks,marks,listener_eq,listener_eq]
  exact ⟨rfl,rfl⟩

end First

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Certify shifted passive means at width four using the two existing transfer recurrences.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
open Mean Pair54.Row Finset
open Live (population Pop)
open Live.ScoredOpening (Shape shape depth)
open Live.ScoredOpening.Collect (Series Frame Leaf unitAt point applyPrice apply_point point_add size)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 850000
set_option exponentiation.threshold 4096
attribute [local instance 10] Classical.propDecidable
variable {q U : ℕ} {a b : Marks q} {r s t : Bool}

namespace First
open Live.High
open Live (addClass average traffic)
open Function

def back (g : Amount) (h d i j : ℕ) :=
  Cache.outside 4 16 (Cache.low 3 16 (fun _ x y => g x y) h) d 0 i j

theorem back_ok (den h d i j : ℕ) {f : Area} (g : Amount)
    (H : ∀ x y, f x y ≤ Fixed.val den (g (i+x) (j+y))) :
    gathered false h d f ≤ Fixed.val den (back g h d i j) := by
  let V : Up.Table := fun _ x y => g x y
  have E : back g h d i j = Up.back 0 V h d 0 i j := by
    unfold back Up.back
    rw [← Cache.outside_eq (by decide : (0:Fin 15).val < 14),
        ← Cache.low_eq (by decide : (0:Fin 15).val < 14)]
    rfl
  rw [E,gathered,route,turnNo,cond_false,Up.avg_eq,Up.avg_eq,Up.back]
  have F : ∀ p : Pop, f (p 1) (p 2) ≤ Disjoint.shifted den i j V p := fun p => H _ _
  have K := Disjoint.rolling den i j (traffic 0 3) (by positivity : 0 < 2 ^ roundL 0) _ d
    (Disjoint.rolling den i j (traffic 0 2) (by positivity : 0 < 2 ^ roundL 0) V h F) 0
  simp only [Disjoint.shifted,Disjoint.offset,Pi.zero_apply,add_zero] at K
  exact K

theorem back_nn {f : Area} (h : ∀ x y, 0 ≤ f x y) (i j : ℕ) :
    0 ≤ gathered false i j f := by
  rw [gathered,route]
  exact Live.High.transfer_nn _ _ _ (Live.High.transfer_nn _ _ _ (fun _ => h _ _)) _

theorem monotone_offsets {g : Rate} (h : monotone g) (d : Fin 4) (p u : Pop) :
    increasing (offsets d g p u) := fun _ _ _ _ e k => h _ _ _ _ _
      (Nat.add_le_add_left e _) (Nat.add_le_add_left k _)

def isolated (d : Fin 4) (F : Up.Table) (c e : ℕ) (p u : Pop) :=
  back (F (p 0)) c e (otherHit d (u 2)) (p 1+otherSide d (u 2) (u 3))

theorem isolated_ok (d : Fin 4) (F : Up.Table) (c e : ℕ) (p u : Pop) :
    gathered false c e (offsets d (Rounded.readTable F) p u) ≤
    Fixed.val Fixed.one (isolated d F c e p u) :=
  back_ok _ _ _ _ _ _ fun _ _ => le_rfl

end First

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Price each disjoint first-stage residue through conditional independent rank tables.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
open Mean Pair54.Row Finset
open Live (population Pop)
open Live.ScoredOpening (Shape shape depth)
open Live.ScoredOpening.Collect (Series Frame Leaf unitAt point applyPrice apply_point point_add size)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 850000
set_option exponentiation.threshold 4096
attribute [local instance 10] Classical.propDecidable
variable {q U : ℕ} {a b : Marks q} {r s t : Bool}

namespace First
open Rounded (readTable)
open Live.High.Up (Table)
variable {d : Fin 4} {F G : Table}

theorem projected (h : relation d a b) (hd : 1 < d)
    (H : separate false U s t q 3 (readTable F) (readTable G))
    (hf : monotone (readTable F)) (hg : monotone (readTable G))
    {y : Spot} (p : ¬toward false y) (v w : Row q) :
    umean (Row q) (post U s t a b y v w) ≤
      Fixed.val Fixed.two
      (isolated d F (total (localC a b)) (total (localD a b)) (marks a y v) (marks b y w) *
       isolated d G (total (localC b a)) (total (localD b a)) (marks b y w) (marks a y v)) := by
  let f := offsets d (readTable F) (marks a y v) (marks b y w)
  let g := offsets d (readTable G) (marks b y w) (marks a y v)
  have e : ¬near false 0 y := by simpa only [toward,near,Fin.val_zero,Nat.zero_mod] using p
  have K := apart e (local_disjoint a b) (local_disjoint b a)
    (show increasing f from monotone_offsets hf _ _ _)
    (show increasing g from monotone_offsets hg _ _ _)
  rw [←Fixed.double]
  refine le_trans ?_ (K.trans (mul_le_mul (isolated_ok _ _ _ _ _ _) (isolated_ok _ _ _ _ _ _)
    (back_nn (fun _ _ => Fixed.nn _ _) _ _) (Fixed.nn _ _)))
  refine umean_mono fun z => ?_
  have Y : y ≠ 0 := by intro E; apply p; simp [toward,E]
  have E := after h Y false (deal a b v (translate y q w) z)
  rw [meets,if_neg p] at E
  obtain ⟨R,S⟩ := exposed h hd (readTable F) (readTable G) y v w z
  exact (H _ _ E).trans_eq (congrArg₂ (· * ·) R S)

def apartCost (d : Fin 4) (F G : Table) (n m c e r k : ℕ) (y : Spot) :=
  twice n m y (fun p u => isolated d F c e p u * isolated d G r k u p)

theorem apartCost_ok (h : relation d a b) (hd : 1 < d)
    (H : separate false U s t q 3 (readTable F) (readTable G))
    (hf : monotone (readTable F)) (hg : monotone (readTable G))
    (na : 0 < population a 0) (nb : 0 < population b 0)
    (ha : Book.scope false (population a 0) (population a 1))
    (hb : Book.scope false (population b 0) (population b 1))
    {y : Spot} (p : ¬toward false y) :
    grant false U s t a b False y ≤
      Fixed.val (Book.rowDen 1 (population a 0) 0*(Book.rowDen 1 (population b 0) 0*Fixed.two))
      (apartCost d F G (population a 0) (population b 0)
        (total (localC a b)) (total (localD a b)) (total (localC b a)) (total (localD b a)) y) :=
  split_cost h hd na nb ha hb _ _ _ (fun _ _ => le_rfl) (projected h hd H hf hg p)

end First

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Price high root populations by two one-sided second moments.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
open Mean Pair54.Row Finset
open Live (population Pop)
open Live.ScoredOpening (Shape shape depth)
open Live.ScoredOpening.Collect (Series Frame Leaf unitAt point applyPrice apply_point point_add size)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 850000
set_option exponentiation.threshold 4096
attribute [local instance 10] Classical.propDecidable
variable {q U : ℕ} {a b : Marks q} {r s t : Bool}

namespace First
open Rounded (readTable unit axis)
open Live.High.Up (Table)

noncomputable def square (q U : ℕ) (s : Bool) (F : Table) :=
  axis false U q s fun x b c => F x b c * F x b c

def leg (U : ℕ) (s : Bool) (a : Marks q) (F : Table) (x : Spot) (v : Row q) :=
  ticket false U s a x v * read (readTable F) (next false a x v)

theorem leg_sq (U : ℕ) (s : Bool) (a : Marks q) (F : Table) (x : Spot) :
    umean (Row q) (fun v => leg U s a F x v * leg U s a F x v) ≤
      unit (square q U s F) (population a) := by
  let V : Table := fun u b c => F u b c*F u b c
  have K := Live.High.Local.row_ok (U:=U) (s:=s) (k:=2) (r:=turnNo false) (by decide)
    (.inr rfl) _ (Live.population_load a) V
  have E : Live.High.step U s 2 (turnNo false) (population a) (unit V) ≤
      unit (square q U s F) (population a) := by
    rw [Rounded.scaled_step,square,Rounded.axis_eq]
    refine (div_le_div_of_nonneg_right K (by positivity : 0 ≤ (2:ℚ)^72)).trans_eq ?_
    simp only [Live.High.Up.read,Live.High.Up.units,unit,V,Fixed.val,Fixed.two,
      Nat.cast_pow,Nat.cast_ofNat,div_div]
    norm_num
  rw [←one_mean] at E
  conv_lhs => rw [←umean_equiv (translate x q)]
  refine le_trans (le_of_eq ?_) E
  refine umean_congr fun v => ?_
  simp only [leg,ticket_move,shift_state,sq,read,readTable,unit,V]
  rw [mul_mul_mul_comm,Fixed.double]

variable {d u : Fin 4} {F G : Table}

theorem leg_product (h : relation d a b) {y : Spot} (p : nt 0 d 0 y.val = u)
    (H : separate false U s t q u (readTable F) (readTable G)) :
    grant false U s t a b False y ≤
      Fixed.val Fixed.two (Invoice.Fast.root
        (square q U s F (population a 0) (population a 1) (population a 2) *
         square q U t G (population b 0) (population b 1) (population b 2))) := by
  rw [grant_eq,Invoice.Fast.root_eq]
  let f := leg U s a F 0
  let g := leg U t b G y
  refine le_trans (b := umean (Row q) (fun v => f v*g v)) ?_ ?_
  · refine umean_mono fun v => ?_
    have e := later h 0 0 y.val (fun i => (v i).1.val)
    rw [p] at e
    rw [show (False ∧ y = 0) = False by simp]
    exact (mul_le_mul_of_nonneg_left (H _ _ e)
      (mul_nonneg (ticket_nn _ _ _ _ _ _) (ticket_nn _ _ _ _ _ _))).trans_eq
      (mul_mul_mul_comm _ _ _ _)
  apply Fixed.root_price
  rw [←Fixed.mul]
  exact (mean_cs f g).trans (mul_le_mul (leg_sq U s a F 0) (leg_sq U t b G y)
    (umean_nonneg fun _ => mul_self_nonneg _) (Fixed.nn _ _))

end First

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Sum the six disjoint low-residue representatives at the first opening.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
open Mean Pair54.Row Finset
open Live (population Pop)
open Live.ScoredOpening (Shape shape depth)
open Live.ScoredOpening.Collect (Series Frame Leaf unitAt point applyPrice apply_point point_add size)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 4096
attribute [local instance 10] Classical.propDecidable
variable {q U : ℕ} {a b : Marks q} {r s t : Bool}

namespace First
open Rounded (readTable unit axis)
open Live.High.Up (Table)

def farKey (f : Spot → ℕ) := f 1+2*f 2+f 5+2*f 6+2*f 9+4*f 10

theorem zone_far : zone false false = {1,2,3,5,6,7,9,10,11,13,14,15} := by
  ext y
  rw [zone_member,if_neg Bool.false_ne_true]
  unfold toward
  revert y
  decide +kernel

theorem far_sum (f : Spot → ℕ) (H : ∀ i, f i = f (Book.representative false i)) (k : ℕ) :
    ∑ y ∈ zone false false, Fixed.val k (f y) = Fixed.val k (farKey f) := by
  rw [zone_far]
  simp (disch := decide) only [sum_insert,sum_singleton]
  rw [H 3,H 7,H 11,H 13,H 14,H 15]
  have R : ∀ a b c d e g : ℕ,
      Fixed.val k a + (Fixed.val k b + (Fixed.val k b + (Fixed.val k c + (Fixed.val k d +
      (Fixed.val k d + (Fixed.val k e + (Fixed.val k g + (Fixed.val k g + (Fixed.val k e +
      (Fixed.val k g + Fixed.val k g)))))))))) =
      Fixed.val k (a+2*b+c+2*d+2*e+4*g) := by
    intro a b c d e g
    simp only [Fixed.val,Nat.cast_add,Nat.cast_mul]
    norm_num
    ring
  exact R (f 1) (f 2) (f 5) (f 6) (f 9) (f 10)

theorem twice_eq (n m : ℕ) (g : Pop → Pop → ℕ) (y : Spot) :
    twice n m y g = twice n m (Book.representative false y) g := by
  have E : ∀ z, Book.representative false (Book.representative false z) =
      Book.representative false z := by decide +kernel
  simp only [twice,Book.oneLeaf,E]

def farTotal (d : Fin 4) (F G : Table) (n m c e r k : ℕ) :=
  Fixed.crop (Book.rowDen 1 n 0*Book.rowDen 1 m 0)
    (farKey (apartCost d F G n m c e r k))

variable {d : Fin 4} {F G : Table}

theorem farTotal_ok (h : relation d a b) (hd : 1 < d)
    (H : separate false U s t q 3 (readTable F) (readTable G))
    (hf : monotone (readTable F)) (hg : monotone (readTable G))
    (na : 0 < population a 0) (nb : 0 < population b 0)
    (ha : Book.scope false (population a 0) (population a 1))
    (hb : Book.scope false (population b 0) (population b 1)) :
    ∑ y ∈ zone false false, grant false U s t a b False y ≤
      Fixed.val Fixed.two (farTotal d F G (population a 0) (population b 0)
        (total (localC a b)) (total (localD a b)) (total (localC b a)) (total (localD b a))) := by
  refine le_trans (sum_le_sum fun y hy => apartCost_ok h hd H hf hg na nb ha hb
    (show ¬toward false y by simpa only [zone_member,if_neg Bool.false_ne_true] using hy)) ?_
  rw [far_sum (apartCost d F G _ _ _ _ _ _) (fun i => twice_eq _ _ _ i),←mul_assoc]
  exact Fixed.rounded (Nat.mul_pos (Book.rowDen_pos _ _ _) (Book.rowDen_pos _ _ _)) _ _

end First

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Price the common root at distinct first low residues, including the weighted upper tail.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
open Mean Pair54.Row Finset
open Live (population Pop)
open Live.ScoredOpening (Shape shape depth)
open Live.ScoredOpening.Collect (Series Frame Leaf unitAt point applyPrice apply_point point_add size)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 850000
set_option exponentiation.threshold 4096
attribute [local instance 10] Classical.propDecidable
variable {q U : ℕ} {a b : Marks q} {r s t : Bool}

namespace First
open Rounded (readTable unit axis)
open Live.High.Up (Table)

def farPay (F : Table) (c d x j : ℕ) := back (F x) c d 0 j

theorem farPay_ok (F : Table) (c d i j : ℕ) :
    sweep false (readTable F) c d i j ≤ Fixed.val Fixed.one (farPay F c d i j) := by
  refine back_ok _ _ _ _ _ _ fun _ _ => ?_
  rw [zero_add]
  exact le_rfl

theorem farPay_nn (F : Table) (c d i j : ℕ) : 0 ≤ sweep false (readTable F) c d i j :=
  back_nn (fun _ _ => Fixed.nn _ _) _ _

def selfFar (U : ℕ) (s : Bool) (F : Table) (x c d : ℕ) :=
  if x ≤ 7 then Fixed.crop (Book.rowDen 2 x 0)
    (Book.bothPrice Book.atlasF2 false false x 0 (farPay F c d))
  else Rounded.estimate U s false false x 0 (farPay F c d)

theorem self_heights {f : Area} (g : Amount) (U : ℕ) (s l : Bool) (a : Marks q)
    (hn : ∀ i j, 0 ≤ f i j) (hf : ∀ i j, f i j ≤ Fixed.val Fixed.one (g i j)) :
    ∑ y ∈ zone false l, cross false y f f U s s a a ≤
      Fixed.val Fixed.two (Rounded.estimate U s false l (population a 0) (population a 1) g) := by
  refine le_trans ?_ (Rounded.estimate_ok _ _ _ _ _ _ _ hn hf)
  apply le_of_sq_le_sq _ (Rounded.estimate_nn _ _ _ _ _ _)
  rw [sq (height _ _ _ _ _ _ _)]
  exact cross_height rfl _ _ _

theorem selfFar_ok {F : Table} (H : separate false U s s q 3 (readTable F) (readTable F))
    (hf : monotone (readTable F)) (a : Marks q) (e : 0 < population a 0)
    (h : population a 1 = 0) :
    ∑ y ∈ zone false false, grant false U s s a a False y ≤
      Fixed.val Fixed.two (selfFar U s F (population a 0) (population a 2) (population a 3)) := by
  have K : relation 0 a a := fun i => .inl ⟨rfl,Fin.zero_le _⟩
  refine le_trans (sum_le_sum fun y hy => common_far K (by decide)
    (show ¬toward false y by simpa only [zone_member,if_neg Bool.false_ne_true] using hy)
    H hf hf False) ?_
  rw [selfFar]
  split
  next v =>
    have E := Book.cross_self_le (Book.first_fits (k:=2) U s le_rfl Book.verifiedF2)
      (Book.checkedF2 false) a e (show Book.scope false _ _ from ⟨h,v⟩)
      (mean false (readTable F) a) _ _ (farPay_nn _ _ _) (farPay_ok _ _ _)
    rw [h,Fixed.one_sq] at E
    exact E.trans (Fixed.rounded (Book.rowDen_pos _ _ _) _ _)
  have E := self_heights (farPay F (population a 2) (population a 3)) U s false a
      (farPay_nn _ _ _) (farPay_ok _ _ _)
  rw [h] at E
  exact E

end First

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Certify the high common-root remainder in the shared low group.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
open Mean Pair54.Row Finset
open Live (population Pop)
open Live.ScoredOpening (Shape shape depth)
open Live.ScoredOpening.Collect (Series Frame Leaf unitAt point applyPrice apply_point point_add size)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 850000
set_option exponentiation.threshold 4096
attribute [local instance 10] Classical.propDecidable
variable {q U : ℕ} {a b : Marks q} {r s t : Bool}

namespace First
open Rounded (readTable unit axis)
open Live.High.Up (Table)

def nearPay (F : Table) (c d x j : ℕ) :=
  Invoice.Fast.root (back (fun b k => F x b k ^ 2) c d 0 j)

def nearPrice (F : Table) (c d : ℕ) : Area :=
  fun i j => Fixed.val Fixed.one (nearPay F c d i j)

theorem nearPrice_ok (F : Table) (a : Marks q) :
    controls false (readTable F) a (nearPrice F (population a 2) (population a 3)) := by
  intro i j _
  refine ⟨Fixed.nn _ _,?_⟩
  rw [nearPrice,nearPay,Invoice.Fast.root_eq,sq,Fixed.double]
  refine le_trans ?_ (Fixed.mono _ (Fixed.root_sq _))
  refine back_ok _ _ _ _ _ _ fun x y => ?_
  simp only [shift,readTable,zero_add,sq,Fixed.double]
  exact le_rfl

def tailNear (U : ℕ) (s : Bool) (F : Table) (x c d : ℕ) :=
  Rounded.estimate U s false true x 0 (nearPay F c d)

theorem tailNear_ok {F : Table} (H : separate false U s s q 2 (readTable F) (readTable F))
    (a : Marks q) (h : population a 1 = 0) :
    ∑ y ∈ zone false true, grant false U s s a a False y ≤
      Fixed.val Fixed.two (tailNear U s F (population a 0) (population a 2) (population a 3)) := by
  have K : relation 0 a a := fun i => .inl ⟨rfl,Fin.zero_le _⟩
  have L (y : Spot) (hy : y ∈ zone false true) :
      grant false U s s a a False y ≤ cross false y
        (nearPrice F (population a 2) (population a 3))
        (nearPrice F (population a 2) (population a 3)) U s s a a := by
    have e := (zone_member false true y).mp hy
    rw [if_pos rfl] at e
    exact common_near K (by decide) e.1 e.2 H (nearPrice_ok F a) (nearPrice_ok F a) False
  refine (sum_le_sum L).trans ?_
  have E := self_heights (nearPay F (population a 2) (population a 3)) U s true a
      (f:=nearPrice F (population a 2) (population a 3))
      (fun _ _ => Fixed.nn _ _) (fun _ _ => le_rfl)
  rw [h] at E
  exact E

end First

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Sum disjoint high-count terms and drop impossible starts before choosing a profile.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
open Mean Pair54.Row Finset
open Live (population Pop)
open Live.ScoredOpening (Shape shape depth)
open Live.ScoredOpening.Collect (Series Frame Leaf unitAt point applyPrice apply_point point_add size)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 850000
set_option exponentiation.threshold 4096
attribute [local instance 10] Classical.propDecidable
variable {q U : ℕ} {a b : Marks q} {r s t : Bool}

namespace First
open Rounded (readTable unit axis)
open Live.High.Up (Table)
variable {d u : Fin 4} {F G : Table}

noncomputable def legs (q U : ℕ) (s t : Bool) (F G : Table) (n m c e : ℕ) :=
  Invoice.Fast.root (square q U s F n 0 c * square q U t G m 0 e)

theorem legs_ok (h : relation d a b) (ys : Finset Spot) (p : ∀ y ∈ ys, nt 0 d 0 y.val = u)
    (H : separate false U s t q u (readTable F) (readTable G))
    (ha : population a 1 = 0) (hb : population b 1 = 0) :
    ∑ y ∈ ys, grant false U s t a b False y ≤
      Fixed.val Fixed.two (ys.card * legs q U s t F G
        (population a 0) (population b 0) (population a 2) (population b 2)) := by
  refine le_trans (sum_le_sum fun y hy => leg_product h (p y hy) H) ?_
  rw [sum_const,nsmul_eq_mul,Fixed.scale,ha,hb]
  exact le_rfl

theorem absent_side (h : population a 1=0) (k : population b 1=0) (e : population a 0=0 ∨ population b 0=0)
    (s t : Bool) (U : ℕ) (y : Spot) : grant false U s t a b False y = 0 := by
  rw [grant_eq]
  have K : missing a ∨ missing b := e.imp
    (fun p => ⟨p,by omega⟩) (fun p => ⟨p,by omega⟩)
  rcases K with l|l <;> simp only [no_ticket l,mul_zero,zero_mul,umean_const]

def adjacent (d : Fin 4) :=
  if d = 2 then zone false true else insert 0 (zone false true)

theorem adjacent_ok (hd : 1 < d) {y : Spot} (hy : y ∈ adjacent d) :
    nt 0 d 0 y.val = 2 := by
  have K (p : y ∈ zone false true) : nt 0 d 0 y.val = 2 := by
    have e := (zone_low false y).mp p
    have L : y.val ≠ 0 := fun h => e.2 (Fin.ext h)
    rw [nt,if_neg L]
    exact if_pos e.1
  unfold adjacent at hy
  split at hy
  · exact K hy
  next h =>
    rcases mem_insert.mp hy with rfl|e
    · have E : d=3 := by omega
      rw [E]
      rfl
    exact K e

theorem apart_ok {y : Spot} (e : y ∈ zone false false) : nt 0 d 0 y.val = 3 := by
  have k := (zone_high false y).mp e
  have L : y.val ≠ 0 := by intro h; apply k; simp [near,h]
  rw [nt,if_neg L]
  exact if_neg k

end First

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Combine the conditional profile with its high-count bound over all separated target leaves.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
open Mean Pair54.Row Finset
open Live (population Pop)
open Live.ScoredOpening (Shape shape depth)
open Live.ScoredOpening.Collect (Series Frame Leaf unitAt point applyPrice apply_point point_add size)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 850000
set_option exponentiation.threshold 4096
attribute [local instance 10] Classical.propDecidable
variable {q U : ℕ} {a b : Marks q} {r s t : Bool}

namespace First
open Rounded (readTable unit axis)
open Live.High.Up (Table)
variable {d : Fin 4} {F G : Table}

def divided (d : Fin 4) (a b : Marks q) := ∀ i, d=3 → a i ≠ 3 ∨ b i ≠ 3

theorem thirds (h : relation d a b) (hd : 1 < d) (hdv : divided d a b) :
    total (localC b a) = (if d=2 then total (localC a b) else total (localD a b)) ∧
    total (localD b a) = (if d=2 then total (localD a b) else total (localC a b)) := by
  constructor <;> (split <;> refine total_congr fun i => ?_) <;>
    (specialize hdv i; specialize h i; unfold aligned at h; simp only [localC,localD,low,outside,residual]; omega)

def priceFar (d : Fin 4) (F G : Table) (n m c e : ℕ) :=
  if d=2 then farTotal d F G n m c e c e else farTotal d F G n m c e e c

noncomputable def zonePrice (q U : ℕ) (s t : Bool) (d : Fin 4) (F G : Table) (n m c e : ℕ) :=
  if n=0 ∨ m=0 then 0
  else if n ≤ 7 ∧ m ≤ 7 then priceFar d F G n m c e
  else 12 * legs q U s t F G n m (c + (if d=2 then m else 0))
    ((if d=2 then c else e) + (if d=2 then n else 0))

theorem zonePrice_ok (h : relation d a b) (hd : 1 < d) (hdv : divided d a b) (ha : population a 1=0) (hb : population b 1=0)
    (H : separate false U s t q 3 (readTable F) (readTable G))
    (hf : monotone (readTable F)) (hg : monotone (readTable G)) :
    ∑ y ∈ zone false false, grant false U s t a b False y ≤
      Fixed.val Fixed.two (zonePrice q U s t d F G (population a 0) (population b 0)
        (total (localC a b)) (total (localD a b))) := by
  rw [zonePrice]
  split
  next e =>
    simp only [absent_side ha hb e,sum_const_zero,Fixed.zero,le_refl]
  next e =>
    obtain ⟨A,B⟩ := thirds h hd hdv
    split
    next k =>
      have E := farTotal_ok h hd H hf hg (by omega) (by omega)
        (show Book.scope false _ _ from ⟨ha,k.1⟩)
        (show Book.scope false _ _ from ⟨hb,k.2⟩)
      rw [A,B] at E
      rw [priceFar]
      split
      next l => simpa only [if_pos l] using E
      next l => simpa only [if_neg l] using E
    have I := legs_ok h (zone false false) (fun _ hy => apart_ok hy) H ha hb
    have C := (sizes h hd).1
    have D := (sizes (flip h) hd).1
    rw [←Rounded.size_eq] at I
    change _ ≤ Fixed.val _ (12 * _) at I
    have K := Live.population_load a
    have L := Live.population_load b
    rw [Live.load,Fin.sum_univ_four] at K L
    rw [active_size,hb,add_zero] at C
    rw [active_size,ha,add_zero,A] at D
    by_cases v : d=2
    · have R : relation 2 a b := v ▸ h
      have P := partner_size R
      have Q := partner_size (flip R)
      rw [active_size] at P Q
      simp only [v,if_true] at C D I ⊢
      rw [show total (localC a b) + population b 0 = population a 2 by omega,
          show total (localC a b) + population a 0 = population b 2 by omega]
      exact I
    simp only [if_neg v,add_zero,Nat.sub_zero] at C D ⊢
    rw [C,D]
    exact I

end First

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Describe the one-visitor law of the two exact hits and their shared low-residue count.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
open Mean Pair54.Row Finset
open Live (population Pop)
open Live.ScoredOpening (Shape shape depth)
open Live.ScoredOpening.Collect (Series Frame Leaf unitAt point applyPrice apply_point point_add size)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1450000
set_option exponentiation.threshold 4096
attribute [local instance 10] Classical.propDecidable
variable {q U : ℕ} {a b : Marks q} {r s t : Bool}

namespace Residue
open Function
variable {y : Spot}

def rung (s t : Bool) (f : Rate) : Rate := fun i j l =>
  (12*f i j l + (4-(s.toNat:ℚ)-t.toNat)*f i j (l+1)
    + s.toNat*f (i+1) j (l+1) + t.toNat*f i (j+1) (l+1))/16

def incr (s : Bool) (x z : Spot) := if s ∧ z=x then 1 else (0:ℕ)
def up (z : Spot) := if toward false z then 1 else (0:ℕ)

theorem low_four (v : ℚ) :
    (∑ z : Spot, if toward false z then v else 0) = 4*v := by
  rw [←sum_filter,sum_const,nsmul_eq_mul]
  have E : (univ.filter (fun z : Spot => toward false z)) = {0,4,8,12} := by
    ext z
    rw [mem_filter]
    unfold toward
    revert z
    decide +kernel
  rw [E,show ({0,4,8,12} : Finset Spot).card=4 by decide]
  norm_num

theorem single (p : toward false y) (e : s=true → t=true → y≠0)
    (f : Rate) (i j l : ℕ) :
    (umean Paired.Start fun z =>
      f (i+incr s 0 z.1) (j+incr t y z.1) (l+up z.1)) = rung s t f i j l := by
  rw [umean_prod]
  simp only [umean_const]
  let a := f i j l
  let b := f i j (l+1)
  let c := f (i+1) j (l+1)
  let d := f i (j+1) (l+1)
  have E (z : Spot) :
      f (i+incr s 0 z) (j+incr t y z) (l+up z) =
        a + (if toward false z then b-a else 0) +
        (if z=0 then (s.toNat:ℚ)*(c-b) else 0) +
        (if z=y then (t.toNat:ℚ)*(d-b) else 0) := by
    have H : toward false 0 := by simp [toward]
    by_cases hz : z=0
    · subst z
      by_cases hy : y=0
      · subst y
        cases s <;> cases t <;> simp [incr,up,H,a,b,c,d] at *
      cases s <;> cases t <;> simp [incr,up,H,a,b,c,Ne.symm hy]
    by_cases h : z=y
    · subst z
      cases s <;> cases t <;> simp [incr,up,p,hz,a,b,d]
    by_cases g : toward false z <;> simp [incr,up,hz,h,g,a,b]
  change umean Spot (fun z => f (i+incr s 0 z) (j+incr t y z) (l+up z)) = _
  simp only [umean,E,sum_add_distrib,low_four,sum_ite_eq',mem_univ,if_true,
    sum_const,card_univ,nsmul_eq_mul,Fintype.card_fin,rung,a,b,c,d]
  norm_num
  ring

end Residue

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Iterate the shared low-residue law on an arbitrary subset of visitors.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
open Mean Pair54.Row Finset
open Live (population Pop)
open Live.ScoredOpening (Shape shape depth)
open Live.ScoredOpening.Collect (Series Frame Leaf unitAt point applyPrice apply_point point_add size)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 850000
set_option exponentiation.threshold 4096
attribute [local instance 10] Classical.propDecidable
variable {q U : ℕ} {a b : Marks q} {r s t : Bool}

namespace Residue
open Function
variable {y : Spot}

def credit (s : Bool) (x : Spot) (P : Fin q → Prop) (v : Row q) :=
  if s then hits P x v else 0

def first (P : Fin q → Prop) (v : Row q) := lowHits false P 0 v

theorem credit_head (s : Bool) (x : Spot) (P : Fin (q+1) → Prop) (z : Paired.Start) (v : Row q) :
    credit s x P (push z v) =
      credit s x (fun i => P i.succ) v + if P 0 then incr s x z.1 else 0 := by
  cases s
  · simp [credit,incr]
  rw [credit,if_pos rfl,hits,total_head]
  by_cases h : P 0 <;> simp [h,credit,hits,push,incr]

theorem first_head (P : Fin (q+1) → Prop) (z : Paired.Start) (v : Row q) :
    first P (push z v) =
      first (fun i => P i.succ) v + if P 0 then up z.1 else 0 := by
  rw [first,lowHits,total_head]
  by_cases h : P 0 <;> simp [h,first,lowHits,push,up,near,toward]
  by_cases R : z.1.val % width false = 0 <;> simp only [R,if_true,if_false]

theorem credits (p : toward false y) (e : s=true → t=true → y≠0)
    (P : Fin q → Prop) (f : Rate) :
    (umean (Row q) fun v => f (credit s 0 P v) (credit t y P v) (first P v)) =
      (rung s t)^[total P] f 0 0 0 := by
  induction q generalizing f with
  | zero =>
    have H (Q : Fin 0 → Prop) : total Q = 0 := by simp [total]
    simp only [credit,hits,first,lowHits,H,ite_self,umean_const,iterate_zero,id_eq]
  | succ q ih =>
    let Q := fun i : Fin q => P i.succ
    rw [←umean_equiv (Fin.consEquiv (fun _ : Fin (q+1) => Paired.Start)),umean_prod,commute,total_head]
    by_cases h : P 0
    · rw [if_pos h,iterate_succ_apply,←ih Q (rung s t f)]
      refine umean_congr fun v => ?_
      change umean Paired.Start (fun z => f (credit s 0 P (push z v))
        (credit t y P (push z v)) (first P (push z v))) = _
      simp only [credit_head,first_head,if_pos h]
      exact single p e _ _ _ _
    rw [if_neg h,Nat.add_zero (total _),←ih Q f]
    refine umean_congr fun v => ?_
    change umean Paired.Start (fun z => f (credit s 0 P (push z v))
      (credit t y P (push z v)) (first P (push z v))) = _
    simp only [credit_head,first_head,if_neg h,Nat.add_zero,umean_const]
    rfl

end Residue

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Integrate two disjoint residual populations in either first-root parity.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
open Mean Pair54.Row Finset
open Live (population Pop)
open Live.ScoredOpening (Shape shape depth)
open Live.ScoredOpening.Collect (Series Frame Leaf unitAt point applyPrice apply_point point_add size)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 850000
set_option exponentiation.threshold 4096
attribute [local instance 10] Classical.propDecidable
variable {q U : ℕ} {a b : Marks q} {r s t : Bool}

namespace Residue
open Function
variable {y : Spot}

def counts (l : Bool) (C D : Fin q → Prop) (y : Spot) (f : Rate) (v : Row q) :=
  f (hits C 0 v) (hits (cond l C D) y v) (first C v + first D v)

def both (l : Bool) (c d : ℕ) (f : Rate) :=
  (rung true l)^[c] ((rung false (!l))^[d] f) 0 0 0

def translate (x y z : ℕ) (f : Rate) : Rate :=
  fun i j l => f (x+i) (y+j) (z+l)

theorem shift (s t : Bool) (n i j l : ℕ) (f : Rate) :
    (rung s t)^[n] (translate i j l f) = translate i j l ((rung s t)^[n] f) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply',iterate_succ_apply',ih]
    funext x y z
    simp only [rung,translate,Nat.add_assoc]

theorem stable {C D : Fin q → Prop} (d : ∀ i, C i → ¬D i)
    (l : Bool) (y : Spot) (f : Rate) (v w : Row q) :
    counts l C D y f (chooseAt C v w) =
      translate (credit true 0 C v) (credit l y C v) (first C v) f
        (credit false 0 D w) (credit (!l) y D w) (first D w) := by
  have E (i) (h : D i) : chooseAt C v w i = w i := if_neg fun e => d _ e h
  have A : first C (chooseAt C v w) = first C v :=
    total_congr fun i => and_congr_right fun hi => by rw [chooseAt,if_pos hi]
  have B : first D (chooseAt C v w) = first D w :=
    total_congr fun i => and_congr_right fun hi => by rw [E _ hi]
  have W : hits D y (chooseAt C v w) = hits D y w :=
    total_congr fun i => and_congr_right fun hi => by rw [E _ hi]
  cases l <;> simp only [counts,A,B,cond_true,cond_false,W,translate,credit,
    Bool.not_true,Bool.not_false,if_true,if_false,if_pos rfl,if_neg Bool.false_ne_true,Nat.zero_add,Nat.add_zero,
    pick_hits _ _ _ _ _ (fun _ => id)]

theorem distribution (p : toward false y) (l : Bool) (e : l=true → y≠0)
    {C D : Fin q → Prop} (d : ∀ i, C i → ¬D i) (f : Rate) :
    umean (Row q) (counts l C D y f) = both l (total C) (total D) f := by
  rw [mix C,both,←credits p (fun _ => e) C]
  refine umean_congr fun v => ?_
  simp only [stable d]
  rw [credits p (s:=false) (fun h => (Bool.false_ne_true h).elim),shift]
  simp only [translate,Nat.add_zero]

end Residue

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Certify integer scaling and rounding for the two residual populations.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
open Mean Pair54.Row Finset
open Live (population Pop)
open Live.ScoredOpening (Shape shape depth)
open Live.ScoredOpening.Collect (Series Frame Leaf unitAt point applyPrice apply_point point_add size)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 850000
set_option exponentiation.threshold 4096
attribute [local instance 10] Classical.propDecidable
variable {q U : ℕ} {a b : Marks q} {r s t : Bool}

namespace Residue
open Function
variable {y : Spot}
open Pair54.Flow (force)
open Live.Radix (force_eq)
abbrev Slots := ℕ → ℕ → ℕ → ℕ

def cast (k : ℕ) (g : Slots) : Rate := fun i j l => Fixed.val k (g i j l)

def move (s t : Bool) (g : Slots) : Slots := fun i j l =>
  force (Nat.add l 1) fun u =>
    Nat.add (Nat.add (Nat.mul 12 (g i j l)) (Nat.mul (4-s.toNat-t.toNat) (g i j u)))
      (Nat.add (cond s (force (Nat.add i 1) fun v => g v j u) 0)
        (cond t (force (Nat.add j 1) fun v => g i v u) 0))

theorem move_ok (s t : Bool) (k : ℕ) (g : Slots) :
    rung s t (cast k g) = cast (16*k) (move s t g) := by
  funext i j l
  cases s <;> cases t <;>
    simp only [rung,cast,move,force_eq,Fixed.val,Nat.add_eq,Nat.mul_eq,
      Nat.cast_add,Nat.cast_mul,cond_true,cond_false,Bool.toNat_true,Bool.toNat_false] <;>
    norm_num <;> ring

def chain (s t : Bool) (g : Slots) :=
  Nat.rec (motive := fun _ => Slots) g (fun _ f => move s t f)

theorem chain_ok (s t : Bool) (k : ℕ) (g : Slots) (n : ℕ) :
    (rung s t)^[n] (cast k g) = cast (16^n*k) (chain s t g n) := by
  induction n with
  | zero => rw [pow_zero,one_mul]; rfl
  | succ n ih =>
    rw [iterate_succ_apply',ih,move_ok,pow_succ',mul_assoc]
    rfl

def weighted (l : Bool) (c d : ℕ) (g : Slots) :=
  chain true l (chain false (!l) g d) c 0 0 0

def invoice (l : Bool) (c d : ℕ) (g : Slots) := Fixed.crop (16^(c+d)) (weighted l c d g)

theorem invoice_ok (p : toward false y) (l : Bool) (e : l=true → y≠0)
    {C D : Fin q → Prop} (d : ∀ i, C i → ¬D i) (k : ℕ) (g : Slots) :
    umean (Row q) (counts l C D y (cast k g)) ≤
      Fixed.val k (invoice l (total C) (total D) g) := by
  rw [distribution p l e d,both,chain_ok,chain_ok,←mul_assoc,←pow_add]
  exact Fixed.rounded (by positivity : 0 < 16^(total C + total D)) _ _

end Residue

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Price a low-residue pair from its two exact hits and total passive count.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
open Mean Pair54.Row Finset
open Live (population Pop)
open Live.ScoredOpening (Shape shape depth)
open Live.ScoredOpening.Collect (Series Frame Leaf unitAt point applyPrice apply_point point_add size)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 850000
set_option exponentiation.threshold 4096
attribute [local instance 10] Classical.propDecidable
variable {q U : ℕ} {a b : Marks q} {r s t : Bool}

namespace First
open Residue (first counts Slots invoice)
variable {d : Fin 4} {y : Spot}

def parallel (d : Fin 4) := decide (d=2)

theorem local_switch (h : relation d a b) (hd : 1 < d) (hdv : divided d a b) :
    localC b a = cond (parallel d) (localC a b) (localD a b) := by
  funext i
  specialize h i
  specialize hdv i
  apply propext
  unfold parallel localC localD
  simp only [cond_eq_ite,decide_eq_true_eq]
  unfold aligned at h
  split <;> simp only [low,outside,residual] <;> omega

theorem sameLow {y : Spot} (p : toward false y) (P : Fin q → Prop) (v : Row q) :
    hits P y v + side false P y v = first P v := by
  rw [side_plus]
  refine total_congr fun i => and_congr_right fun _ => ?_
  unfold near
  unfold toward at p
  rw [p,Fin.val_zero,Nat.zero_mod]

theorem symmetry (p : toward false y) (d : Fin 4) (b : Marks q) (w : Row q) :
    otherHit d (hits (active b) y w) +
      otherSide d (hits (active b) y w) (side false (active b) y w) =
        hits (active b) 0 w + side false (active b) 0 w := by
  have E := sameLow p (active b) w
  rw [side_plus (x:=0)]
  unfold otherHit otherSide
  split_ifs <;> first | exact E | exact (zero_add _).trans E

def towardPair (d : Fin 4) (p u : Pop) (g : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) : Residue.Slots :=
  fun i j l =>
    let left := otherHit d (u 2)+i
    let right := otherHit d (p 2)+j
    g (p 0) left (u 0) right (p 1+u 1+l-left-right)

theorem post_shape (h : relation d a b) (hd : 1 < d) (p : toward false y)
    (v w z : Row q) (g : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) :
    let k := deal a b v (translate y q w) z
    let A := population (next false a 0 k)
    let B := population (next false b y k)
    g (A 0) (A 1) (B 0) (B 1) (A 2-B 0-B 1) =
      let f := towardPair d (marks a y v) (marks b y w) g
      f (hits (localC a b) 0 z) (hits (localC b a) y z)
        (first (localC a b) z + first (localD a b) z) := by
  dsimp only
  have E := swap_side false (active b) y y w
  rw [swap_zero] at E
  obtain ⟨A,B,C⟩ := charge_left h hd 0 v (translate y q w) z
  obtain ⟨D,F,_⟩ := charge_left (flip h) hd y (translate y q w) v z
  rw [swap_deal (flip h) hd,hits_self] at D
  rw [swap_deal (flip h) hd] at F
  rw [A,B,C,D,F,hits_opposite,E,marks,marks,listener_eq,listener_eq]
  simp only [towardPair,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  congr 1
  change _ = side false (active a) 0 v + side false (active b) 0 w +
    (Residue.first (localC a b) z + Residue.first (localD a b) z) -
    (otherHit d (hits (active b) y w) + hits (localC a b) 0 z) -
    (otherHit d (hits (active a) y v) + hits (localC b a) y z)
  have K := symmetry p d b w
  have J := sameLow (y:=0) (by simp [toward]) (localC a b) z
  unfold Residue.first at *
  omega

end First

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Integrate the indexed disjoint near estimate over the two active first profiles.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
open Mean Pair54.Row Finset
open Live (population Pop)
open Live.ScoredOpening (Shape shape depth)
open Live.ScoredOpening.Collect (Series Frame Leaf unitAt point applyPrice apply_point point_add size)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 850000
set_option exponentiation.threshold 4096
attribute [local instance 10] Classical.propDecidable
variable {q U : ℕ} {a b : Marks q} {r s t : Bool}

namespace First
open Residue (first counts Slots invoice)
variable {d : Fin 4} {y : Spot}

abbrev Joined := ℕ → ℕ → ℕ → ℕ → ℕ → ℕ

def covers (q U : ℕ) (s t : Bool) (g : Joined) :=
  ∀ a b : Marks q, relation 2 a b → leaves U s t a b False ≤ Fixed.val Fixed.two
    (g (population a 0) (population a 1) (population b 0) (population b 1)
      (population a 2-population b 0-population b 1))

theorem adjacent_toward (hy : y ∈ adjacent d) :
    toward false y ∧ (parallel d=true → y≠0) := by
  have E (p : y ∈ zone false true) : toward false y ∧ y≠0 := by
    have e := (zone_member false true y).mp p
    rw [if_pos rfl] at e
    exact e.symm
  unfold adjacent at hy
  split at hy
  · exact ⟨(E hy).1,fun _ => (E hy).2⟩
  next h =>
    rcases mem_insert.mp hy with rfl|e
    · simp [parallel,h,toward]
    exact ⟨(E e).1,fun _ => (E e).2⟩

def closeSlots (d : Fin 4) (g : Joined) (c e : ℕ) (p u : Pop) :=
  invoice (parallel d) c e (towardPair d p u g)

theorem closeSlots_ok (h : relation d a b) (hd : 1 < d) (hdv : divided d a b) {g : Joined}
    (H : covers q U s t g) (hy : y ∈ adjacent d) (v w : Row q) :
    umean (Row q) (post U s t a b y v w) ≤
      Fixed.val Fixed.two (closeSlots d g (total (localC a b)) (total (localD a b))
        (marks a y v) (marks b y w)) := by
  obtain ⟨p,e⟩ := adjacent_toward hy
  refine le_trans ?_ (Residue.invoice_ok p _ e (local_disjoint a b) _ _)
  refine umean_mono fun z => ?_
  have E := later h 0 0 y.val (fun i => (deal a b v (translate y q w) z i).1.val)
  rw [adjacent_ok hd hy] at E
  let k := deal a b v (translate y q w) z
  refine (H (next false a 0 k) (next false b y k) E).trans_eq ?_
  rw [counts,Residue.cast,←local_switch h hd hdv]
  exact congrArg (Fixed.val Fixed.two) (post_shape h hd p v w z g)

theorem closeCost_ok (h : relation d a b) (hd : 1 < d) (hdv : divided d a b)
    (na : 0 < population a 0) (nb : 0 < population b 0)
    (ha : Book.scope false (population a 0) (population a 1))
    (hb : Book.scope false (population b 0) (population b 1))
    {g : Joined} (H : covers q U s t g) (hy : y ∈ adjacent d) :
    grant false U s t a b False y ≤
      Fixed.val (Book.rowDen 1 (population a 0) 0*(Book.rowDen 1 (population b 0) 0*Fixed.two))
      (twice (population a 0) (population b 0) y
        (closeSlots d g (total (localC a b)) (total (localD a b)))) :=
  split_cost h hd na nb ha hb _ _ _ (fun _ _ => le_rfl) (closeSlots_ok h hd hdv H hy)

end First

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Sum the common-residue disjoint targets at their three representatives.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
open Mean Pair54.Row Finset
open Live (population Pop)
open Live.ScoredOpening (Shape shape depth)
open Live.ScoredOpening.Collect (Series Frame Leaf unitAt point applyPrice apply_point point_add size)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 850000
set_option exponentiation.threshold 4096
attribute [local instance 10] Classical.propDecidable
variable {q U : ℕ} {a b : Marks q} {r s t : Bool}

namespace First
variable {d : Fin 4} {y : Spot}

def closeKey (d : Fin 4) (f : Spot → ℕ) :=
  if d=2 then f 4+2*f 8 else f 0+f 4+2*f 8

theorem zone_close : zone false true = {4,8,12} := by
  ext y
  rw [zone_member,if_pos rfl]
  unfold toward
  revert y
  decide +kernel

theorem adjacent_size (d : Fin 4) : (adjacent d).card = if d=2 then 3 else 4 := by
  rw [adjacent,zone_close]
  split <;> decide +kernel

theorem close_sum (d : Fin 4) (f : Spot → ℕ) (H : f 12 = f 8) (k : ℕ) :
    ∑ y ∈ adjacent d, Fixed.val k (f y) = Fixed.val k (closeKey d f) := by
  rw [adjacent,zone_close,closeKey]
  split <;> simp (disch := decide) only [sum_insert,sum_singleton,H,Fixed.val,Nat.cast_add,
    Nat.cast_mul,Nat.cast_ofNat] <;> ring

def closeTotal (d : Fin 4) (g : Joined) (n m c e : ℕ) :=
  Fixed.crop (Book.rowDen 1 n 0*Book.rowDen 1 m 0)
    (closeKey d (fun y => twice n m y (closeSlots d g c e)))

theorem closeTotal_ok (h : relation d a b) (hd : 1 < d) (hdv : divided d a b)
    (na : 0 < population a 0) (nb : 0 < population b 0)
    (ha : Book.scope false (population a 0) (population a 1))
    (hb : Book.scope false (population b 0) (population b 1))
    {g : Joined} (H : covers q U s t g) :
    ∑ y ∈ adjacent d, grant false U s t a b False y ≤
      Fixed.val Fixed.two (closeTotal d g (population a 0) (population b 0)
        (total (localC a b)) (total (localD a b))) := by
  refine le_trans (sum_le_sum fun y hy => closeCost_ok h hd hdv na nb ha hb H hy) ?_
  rw [close_sum d (fun y => twice _ _ y (closeSlots _ _ _ _)) (twice_eq _ _ _ 12),←mul_assoc]
  exact Fixed.rounded (Nat.mul_pos (Book.rowDen_pos _ _ _) (Book.rowDen_pos _ _ _)) _ _

end First

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Track the common first active set and the two passive exact hits.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
open Mean Pair54.Row Finset
open Live (population Pop)
open Live.ScoredOpening (Shape shape depth)
open Live.ScoredOpening.Collect (Series Frame Leaf unitAt point applyPrice apply_point point_add size)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 850000
set_option exponentiation.threshold 4096
attribute [local instance 10] Classical.propDecidable
variable {q U : ℕ} {a b : Marks q} {r s t : Bool}

namespace First
open Residue (first counts Slots invoice)
variable {y : Spot}

def ownSlots (p : Pop) (g : Joined) : Residue.Slots :=
  fun i j l => g (p 0) i (p 2) j (p 1+l-i-p 2-j)

theorem own_hop (a : Marks q) (y : Spot) (v z : Row q) :
    let k := chooseAt (active a) v z
    let A := population (next false a y k)
    A 0 = hits (active a) y v ∧ A 1 = hits (low a) y z ∧
    A 2 = side false (active a) y v + (side false (low a) y z + lowHits false (outside a) y z) := by
  dsimp only
  rw [hit0,hit1,hit2,pick_hits _ _ _ _ _ (fun _ => id),pick_side _ _ _ _ _ _ (fun _ => id)]
  have C (i) (h : low a i) : chooseAt (active a) v z i = z i :=
    if_neg (by unfold low at h; unfold active; omega)
  have D (i) (h : outside a i) : chooseAt (active a) v z i = z i :=
    if_neg (by unfold outside at h; unfold active; omega)
  refine ⟨rfl,total_congr (fun i => and_congr_right (fun h => by rw [C i h])),?_⟩
  congr 1
  exact congrArg₂ (· + ·)
    (total_congr fun i => and_congr_right fun h => by rw [C i h])
    (total_congr fun i => and_congr_right fun h => by rw [D i h])

theorem own_shape (a : Marks q) (y : Spot) (v z : Row q) (g : Joined) :
    let k := chooseAt (active a) v z
    let A := population (next false a 0 k)
    let B := population (next false a y k)
    g (A 0) (A 1) (B 0) (B 1) (A 2-B 0-B 1) =
      let f := ownSlots (marks a y v) g
      f (hits (low a) 0 z) (hits (low a) y z)
        (first (low a) z + first (outside a) z) := by
  dsimp only
  obtain ⟨A,B,C⟩ := own_hop a 0 v z
  obtain ⟨D,E,_⟩ := own_hop a y v z
  rw [A,B,C,D,E,marks,listener_eq]
  change g _ _ _ _ _ = g _ _ _ _ (side false (active a) 0 v +
    (first (low a) z + first (outside a) z) - hits (low a) 0 z - hits (active a) y v - hits (low a) y z)
  congr 1
  have K := sameLow (y:=0) (by simp [toward]) (low a) z
  unfold Residue.first at *
  omega

end First

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Pay the common-root near term via the pooled first-opening second moments.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
open Mean Pair54.Row Finset
open Live (population Pop)
open Live.ScoredOpening (Shape shape depth)
open Live.ScoredOpening.Collect (Series Frame Leaf unitAt point applyPrice apply_point point_add size)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 850000
set_option exponentiation.threshold 4096
attribute [local instance 10] Classical.propDecidable
variable {q U : ℕ} {a b : Marks q} {r s t : Bool}

namespace First
open Residue (first counts Slots invoice)
variable {y : Spot} {g : Joined}

def owned (g : Joined) (c d : ℕ) (p : Pop) :=
  invoice true c d (ownSlots p g)

theorem own_per_leaf (H : covers q U s s g) (a : Marks q) (e : y ∈ zone false true) :
    grant false U s s a a False y ≤ Book.accepted false U s a
      (fun p => Fixed.val Fixed.two (owned g (population a 2) (population a 3) p)) y := by
  have K : relation 0 a a := fun i => .inl ⟨rfl,Fin.zero_le _⟩
  have f := (zone_member false true y).mp e
  rw [if_pos rfl] at f
  rw [grant_eq,mix (active a),Book.accepted]
  refine umean_mono fun v => ?_
  have X : total (low a) = population a 2 := (population_of a 2).symm
  have Y : total (outside a) = population a 3 := (population_of a 3).symm
  have A := Residue.invoice_ok f.2 true (fun _ => f.1) (disjoint a) Fixed.two
    (ownSlots (marks a y v) g)
  rw [X,Y] at A
  refine le_trans ?_ (mul_le_mul_of_nonneg_left A
    (mul_nonneg (ticket_nn false U s a 0 v) (ticket_nn false U s a y v)))
  rw [←umean_mul_left]
  refine umean_mono fun z => ?_
  rw [pick_ticket,pick_ticket,show (False ∧ y = 0) = False by simp]
  have E := after K f.1 false (chooseAt (active a) v z)
  rw [meets,if_pos f.2] at E
  have L := (H _ _ E).trans_eq (congrArg (Fixed.val Fixed.two) (own_shape a y v z g))
  exact mul_le_mul_of_nonneg_left L (mul_nonneg (ticket_nn false U s a 0 v) (ticket_nn false U s a y v))

def ownPrice (g : Joined) (n c d : ℕ) :=
  Fixed.crop (Book.rowDen 2 n 0) (Book.paired Book.atlasF2 false true n 0 (owned g c d))

theorem ownPrice_ok (H : covers q U s s g) (a : Marks q)
    (e : 0 < population a 0) (h : population a 1 = 0) (k : population a 0 ≤ 7) :
    ∑ y ∈ zone false true, grant false U s s a a False y ≤
      Fixed.val Fixed.two (ownPrice g (population a 0) (population a 2) (population a 3)) := by
  refine le_trans (sum_le_sum fun y hy => own_per_leaf H a hy) ?_
  have K := Book.paired_le (Book.first_fits (k:=2) U s le_rfl Book.verifiedF2)
    (Book.checkedF2 true) a e (show Book.scope false _ _ from ⟨h,k⟩) _ Fixed.two
    (owned g (population a 2) (population a 3)) (fun _ _ => le_rfl)
  rw [h] at K
  exact K.trans (Fixed.rounded (Book.rowDen_pos _ _ _) _ _)

end First

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Price every near disjoint target group, with a factored high-count fallback.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
open Mean Pair54.Row Finset
open Live (population Pop)
open Live.ScoredOpening (Shape shape depth)
open Live.ScoredOpening.Collect (Series Frame Leaf unitAt point applyPrice apply_point point_add size)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 850000
set_option exponentiation.threshold 4096
attribute [local instance 10] Classical.propDecidable
variable {q U : ℕ} {a b : Marks q} {r s t : Bool}

namespace First
open Rounded (readTable unit axis)
open Live.High.Up (Table)
variable {d : Fin 4} {F G : Table} {g : Joined}

noncomputable def zoneLow (q U : ℕ) (s t : Bool) (d : Fin 4) (F G : Table) (g : Joined)
    (n m c e : ℕ) :=
  if n=0 ∨ m=0 then 0
  else if n ≤ 7 ∧ m ≤ 7 then closeTotal d g n m c e
  else (if d=2 then 3 else 4) * legs q U s t F G n m (c + (if d=2 then m else 0))
    ((if d=2 then c else e) + (if d=2 then n else 0))

theorem zoneLow_ok (h : relation d a b) (hd : 1 < d) (hdv : divided d a b) (ha : population a 1=0) (hb : population b 1=0)
    (H : separate false U s t q 2 (readTable F) (readTable G)) (J : covers q U s t g) :
    ∑ y ∈ adjacent d, grant false U s t a b False y ≤
      Fixed.val Fixed.two (zoneLow q U s t d F G g (population a 0) (population b 0)
        (total (localC a b)) (total (localD a b))) := by
  rw [zoneLow]
  split
  next e =>
    simp only [absent_side ha hb e,sum_const_zero,Fixed.zero,le_refl]
  next e =>
    split
    next k =>
      exact closeTotal_ok h hd hdv (by omega) (by omega)
        (show Book.scope false _ _ from ⟨ha,k.1⟩)
        (show Book.scope false _ _ from ⟨hb,k.2⟩) J
    have I := legs_ok h (adjacent d) (fun _ hy => adjacent_ok hd hy) H ha hb
    rw [adjacent_size] at I
    obtain ⟨A,_⟩ := thirds h hd hdv
    have C := (sizes h hd).1
    have D := (sizes (flip h) hd).1
    rw [active_size,hb,add_zero] at C
    rw [active_size,ha,add_zero,A] at D
    by_cases v : d=2
    · have R : relation 2 a b := v ▸ h
      have P := partner_size R
      have Q := partner_size (flip R)
      rw [active_size] at P Q
      simp only [v,if_true] at C D I ⊢
      rw [show total (localC a b) + population b 0 = population a 2 by omega,
          show total (localC a b) + population a 0 = population b 2 by omega]
      exact I
    simp only [if_neg v,add_zero,Nat.sub_zero] at C D I ⊢
    rw [C,D]
    exact I

end First

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Certify each noncoincident first-leaf contribution at equal and twin roots.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
open Mean Pair54.Row Finset
open Live (population Pop)
open Live.ScoredOpening (Shape shape depth)
open Live.ScoredOpening.Collect (Series Frame Leaf unitAt point applyPrice apply_point point_add size)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 850000
set_option exponentiation.threshold 4096
attribute [local instance 10] Classical.propDecidable
variable {q U : ℕ} {a b : Marks q} {r s t : Bool}

namespace First
open Rounded (readTable unit axis)
open Live.High.Up (Table)
variable {F N : Table} {g : Joined}

def selfBill (U : ℕ) (s : Bool) (F N : Table) (g : Joined) (n c d : ℕ) :=
  if n=0 then 0 else
    (if n ≤ 7 then ownPrice g n c d else tailNear U s N n c d) + selfFar U s F n c d

def distinct (U : ℕ) (s t : Bool) (a b : Marks q) (same : Prop) :=
  (∑ y ∈ zone false true, grant false U s t a b same y) +
   ∑ y ∈ zone false false, grant false U s t a b same y

theorem selfBill_ok (H : separate false U s s q 3 (readTable F) (readTable F))
    (hf : monotone (readTable F)) (K : separate false U s s q 2 (readTable N) (readTable N))
    (J : covers q U s s g) (a : Marks q) (h : population a 1 = 0) :
    distinct U s s a a False ≤
      Fixed.val Fixed.two (selfBill U s F N g (population a 0) (population a 2) (population a 3)) := by
  rw [distinct,selfBill]
  split
  next e =>
    simp only [absent_side h h (.inl e),sum_const_zero,add_zero,Fixed.zero,le_refl]
  next e =>
    rw [Fixed.add]
    refine add_le_add ?_ (selfFar_ok H hf a (by omega) h)
    split
    next k => exact ownPrice_ok J _ (by omega) h k
    exact tailNear_ok K _ h

theorem distinct_flat (U : ℕ) (s t : Bool) (a b : Marks q) (same : Prop) :
    distinct U s t a b same ≤ distinct U s t (flat a) (flat b) False := by
  rw [distinct,distinct]
  refine add_le_add (sum_le_sum fun y hy => grant_flat _ _ _ _ _ _ y ?_)
    (sum_le_sum fun y hy => grant_flat _ _ _ _ _ _ y ?_)
  · exact fun e => (zone_low _ _).mp hy |>.2 <| e.2
  exact fun e => (zone_high _ _).mp hy (by simp [e.2,near])

theorem flat_two (a : Marks q) : population (flat a) 2 = population a 2 := by
  rw [population_of,population_of]
  refine total_congr fun i => ?_
  unfold flat promote
  split <;> omega

theorem flat_three (a : Marks q) : population (flat a) 3 = population a 3 := by
  rw [population_of,population_of]
  refine total_congr fun i => ?_
  unfold flat promote
  split <;> omega

end First

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Integrate the coincident first leaf at distinct direct groups of one parity.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
open Mean Pair54.Row Finset
open Live (population Pop)
open Live.ScoredOpening (Shape shape depth)
open Live.ScoredOpening.Collect (Series Frame Leaf unitAt point applyPrice apply_point point_add size)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 850000
set_option exponentiation.threshold 4096
attribute [local instance 10] Classical.propDecidable
variable {q U : ℕ} {a b : Marks q} {r s t : Bool}

namespace First
open Rounded
open Invoice.Fast (Card Sheet)

abbrev Group := ℕ → ℕ → ℕ → ℕ → ℕ
def commonCost (q U : ℕ) (s t : Bool) (g : Group) :=
  ∀ a b : Marks q, relation 1 a b → leaves U s t a b False ≤ Fixed.val Fixed.two
    (g (population a 0) (population b 0) (population a 1-population b 0) (population a 2))

noncomputable def together (q : ℕ) (Z : Sheet) (U : ℕ) (s t : Bool) : Group :=
  fun x y z c => Rounded.shared q Z U s t x y z c (q-x-y-z-c)

theorem together_ok (Z : Sheet) (H : standing q U Paired.start (Card.main q Z).offer)
    (P : Proper (Card.main q Z).offer) (s t : Bool) :
    commonCost q U s t (together q Z U s t) := by
  intro a b h
  have K := Live.population_load a
  rw [Live.load,Fin.sum_univ_four] at K
  have E := (Matched.joined h).1
  rw [together,show q-population a 0-population b 0-
      (population a 1-population b 0)-population a 2=population a 3 by omega]
  exact Rounded.shared_ok Z H P h s t

def meetCost (g : Group) (c d x j y l : ℕ) := back (g x y) c d 0 (j+l)

theorem meet_row {g : Group} (H : commonCost q U s t g) (h : relation 2 a b) (v w z : Row q) :
    post U s t a b 0 v w z ≤
      buffer false (localC a b) (localD a b) 0 (fun i k =>
        Fixed.val Fixed.two (g (inner a v) (inner b w) i (extra false a v+extra false b w+k))) z := by
  have T : translate 0 q w = w := by
    funext i
    exact Prod.ext (Fin.ext (Nat.xor_zero _)) rfl
  rw [post,T]
  have E : relation 1 (next false a 0 (deal a b v w z)) (next false b 0 (deal a b v w z)) :=
    later h 0 0 0 (fun i => (deal a b v w z i).1.val)
  refine (H _ _ E).trans_eq ?_
  obtain ⟨A,B,C⟩ := charge_left h (by decide) 0 v w z
  have D := (charge_left (flip h) (by decide) 0 w v z).1
  rw [swap_deal (flip h) (by decide)] at D
  rw [A,B,C,D]
  simp only [otherHit,otherSide,if_true,Nat.add_sub_cancel_left,buffer,Opening.inner,extra]

theorem meet_ok {g : Group} (H : commonCost q U s t g) (h : relation 2 a b) (v w : Row q) :
    umean (Row q) (post U s t a b 0 v w) ≤
      Fixed.val Fixed.two
      (meetCost g (total (localC a b)) (total (localD a b))
        (inner a v) (extra false a v) (inner b w) (extra false b w)) := by
  refine (umean_mono (meet_row H h v w)).trans ?_
  rw [buffer_mean (local_disjoint a b)]
  refine back_ok _ _ _ _ _ _ fun i k => ?_
  rw [zero_add]

end First

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Expose a bilinear first-rank cost with no rounding between the direct and hidden classes.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
open Mean Pair54.Row Finset
open Live (population Pop)
open Live.ScoredOpening (Shape shape depth)
open Live.ScoredOpening.Collect (Series Frame Leaf unitAt point applyPrice apply_point point_add size)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 850000
set_option exponentiation.threshold 4096
attribute [local instance 10] Classical.propDecidable
variable {q U : ℕ} {a b : Marks q} {r s t : Bool}

namespace First
open Rounded

def unitPrice (U : ℕ) (s : Bool) (x b : ℕ) (g : Amount) :=
  area (x+b) fun i j => rankCost U s false 1 x b i j * g i j

theorem unitPrice_ok (U : ℕ) (s : Bool) (a : Marks q) (k : ℕ) (g : Amount) :
    (umean (Row q) fun v =>
      ticket false U s a 0 v * Fixed.val k (g (inner a v) (extra false a v))) ≤
      Fixed.val (rankDen*k) (unitPrice U s (population a 0) (population a 1) g) := by
  have E := active_rank (U:=U) (s:=s) (k:=1) false a (fun i j => Fixed.val k (g i j))
  simp only [pow_one] at E
  rw [E,sumRank]
  refine Fixed.upper_roll fun i hi => Fixed.upper_roll fun j hj => ?_
  rw [←Fixed.mul]
  exact mul_le_mul_of_nonneg_right (rankCost_ok U s false (.inl rfl) (by omega)) (Fixed.nn _ _)

def meetPrice (U : ℕ) (s t : Bool) (g : Group) (x b n m c d : ℕ) :=
  unitPrice U s x b fun i j => unitPrice U t n m (meetCost g c d i j)

def meetDen := rankDen*(rankDen*Fixed.two)

theorem meetPrice_ok {g : Group} (H : commonCost q U s t g) (h : relation 2 a b) :
    grant false U s t a b False 0 ≤ Fixed.val meetDen (meetPrice U s t g
      (population a 0) (population a 1) (population b 0) (population b 1)
      (total (localC a b)) (total (localD a b))) := by
  rw [grant_deal h (by decide)]
  refine le_trans ?_ (unitPrice_ok U s a _ _)
  refine umean_mono fun v => ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (unitPrice_ok U t b _ _)
    (ticket_nn _ _ _ _ _ _))
  rw [←umean_mul_left]
  refine umean_mono fun w => ?_
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_left (meet_ok H h v w)
    (mul_nonneg (ticket_nn _ _ _ _ _ _) (ticket_nn _ _ _ _ _ _))

end First

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Normalize both large ownership families to one opening schedule.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
open Mean Pair54.Row Finset
open Live (population Pop)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 850000
set_option exponentiation.threshold 4096
attribute [local instance 10] Classical.propDecidable
variable {q U : ℕ} {a b : Marks q} {r s t : Bool}

theorem walk_wide (U : ℕ) (s t : Bool) (n : ℕ) (R : Fin n → ℕ) :
    walk U s t n R (q := q) = walk 32 false false n R := by
  induction n with
  | zero => rfl
  | succ n ih => rw [walk,walk,ih]

theorem leaf_wide (hU : U ≠ 16) (s : Bool) :
    leaf U s (q := q) = leaf 32 false := by
  have H : Pair54.Row.digit U s 1 = Pair54.Row.digit 32 false 1 := by
    funext a d
    simp [Pair54.Row.digit, book, hU]
  rw [leaf,leaf,H]

theorem leaves_wide (hU : U ≠ 16) (s t : Bool) :
    leaves U s t (q := q) = leaves 32 false false := by
  rw [leaves_turn,leaves_turn,walk_wide U,leaf_wide hU s,leaf_wide hU t]

theorem heads_wide (hU : U ≠ 16) (s t : Bool) :
    heads U s t (q := q) = heads 32 false false := by
  rw [heads_turn,heads_turn,leaves_wide hU]
  rfl

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Retain both parity alternatives and twin exclusivity at root labels.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
open Mean Pair54.Row Finset
open Live (population Pop)
open Live.ScoredOpening (Shape shape depth)
open Live.ScoredOpening.Collect (Series Frame Leaf unitAt point applyPrice apply_point point_add size)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 850000
set_option exponentiation.threshold 4096
attribute [local instance 10] Classical.propDecidable
variable {q U : ℕ} {a b : Marks q} {r s t : Bool}

namespace First
variable {d : Fin 4}

theorem flat_divided (h : divided d a b) : divided d (flat a) (flat b) := by
  intro i e
  specialize h i e
  unfold flat promote
  split_ifs <;> omega

theorem initial_divided (x y : Fin U) (v : Fin q → Fin 64) :
    divided (clsN 0 y.val x.val) (beginAt x v) (beginAt y v) := by
  intro i e
  change clsN 0 ((v i).val % U) x.val ≠ 3 ∨ clsN 0 ((v i).val % U) y.val ≠ 3
  unfold clsN at *
  rw [show ml 0=2 by rfl] at e ⊢
  split_ifs at * <;> omega

theorem canonical_pair [NeZero U] (hu : Pair54.Lane.Route U) (d : Fin 4)
    (hd : d ≠ 1 ∨ U=64) (v : Fin q → Fin 64) :
    relation d (beginAt (0 : Fin U) v) (beginAt (rootAt U d) v) ∧
    divided d (beginAt (0 : Fin U) v) (beginAt (rootAt U d) v) := by
  have E := initial (0 : Fin U) (rootAt U d) v
  have K := initial_divided (0 : Fin U) (rootAt U d) v
  rw [Fin.val_zero,rootAt_dist hu d hd] at E K
  exact ⟨E,K⟩

theorem twin_pop (v : Fin q → Fin 64) :
    population (beginAt (0 : Fin 64) v) 1 = population (beginAt (rootAt 64 1) v) 0 ∧
    population (beginAt (rootAt 64 1) v) 1 = population (beginAt (0 : Fin 64) v) 0 := by
  have E : ∀ i : Fin 64,
      (clsN 0 (i.val % 64) 0=1 ↔ clsN 0 (i.val % 64) (rootAt 64 1).val=0) ∧
      (clsN 0 (i.val % 64) (rootAt 64 1).val=1 ↔ clsN 0 (i.val % 64) 0=0) := by decide +kernel
  simp only [population_of]
  exact ⟨total_congr fun i => (E (v i)).1,total_congr fun i => (E (v i)).2⟩

end First

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Provide the first-opening prices from a verified middle sheet and disjoint tables.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
open Mean Pair54.Row Finset
open Live (population Pop)
open Live.ScoredOpening (Shape shape depth)
open Live.ScoredOpening.Collect (Series Frame Leaf unitAt point applyPrice apply_point point_add size)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 850000
set_option exponentiation.threshold 4096
attribute [local instance 10] Classical.propDecidable
variable {q U : ℕ} {a b : Marks q} {r s t : Bool}

namespace First
open Rounded (readTable unit axis)
open Invoice.Fast (Card Sheet)
open Live.High.Up (Table)

structure Prices where
  full : Bool → Table
  off : Bool → Table
  far : Bool → Table
  near : Bool → Table
  joint : Bool → Bool → Joined
  shared : Bool → Bool → Group

structure Paid (q U : ℕ) (W : Prices) : Prop where
  full : ∀ s (a : Marks q), leaves U s s a a False ≤ unit (W.full s) (population a)
  off : ∀ s (a : Marks q), leaves U s s a a True ≤ unit (W.off s) (population a)
  near : ∀ s t, separate false U s t q 2 (readTable (W.near s)) (readTable (W.near t))
  far : ∀ s t, separate false U s t q 3 (readTable (W.far s)) (readTable (W.far t))
  inc : ∀ s, monotone (readTable (W.far s))
  joint : ∀ s t, covers q U s t (W.joint s t)
  shared : ∀ s t, commonCost q U s t (W.shared s t)

noncomputable def proposed (q U : ℕ) (Z : Sheet) (T : Computed.Book) : Prices :=
  let n := Rounded.nearTable q Z U
  ⟨fun s => Rounded.selfCost q Z U s false,
   fun s => Rounded.selfCost q Z U s true,
   fun s => Rounded.robust q T U s (n s),
   n,fun s t => Rounded.detour q T U s t (n s) (n t),together q Z U⟩

theorem paid (Z : Sheet) (T : Computed.Book)
    (H : standing q U Paired.start (Card.main q Z).offer)
    (P : Proper (Card.main q Z).offer) (V : Computed.Valid q Z T) :
    Paid q U (proposed q U Z T) where
  full := Rounded.self_full Z H P
  off s a := by
    simpa only [eq_self,proposed] using Rounded.self_ok Z H P s true a
  near := Rounded.fallback Z H P
  far := Rounded.rescue H P V
  inc _ := Rounded.smoothed_mono _ _
  joint s t a b h := Rounded.detour_ok H P V h s t
  shared := together_ok Z H P

theorem by_sheet {Z : Sheet} {T : Computed.Book} (E : Card.Earned q 6 Z)
    (V : Computed.Valid q Z T) (U : ℕ) : Paid q U (proposed q U Z T) :=
  paid Z T (Card.final_earned E U) (Card.proper (Card.front q Z) E.smooth 0 0) V

end First

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Separate coincident first leaves from the two disjoint-root contributions.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
open Mean Pair54.Row Finset
open Live (population Pop)
open Live.ScoredOpening (Shape shape depth)
open Live.ScoredOpening.Collect (Series Frame Leaf unitAt point applyPrice apply_point point_add size)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 850000
set_option exponentiation.threshold 4096
attribute [local instance 10] Classical.propDecidable
variable {q U : ℕ} {a b : Marks q} {r s t : Bool}

namespace First
variable {d : Fin 4} {W : Prices}

def sidePart (d : Fin 4) (U : ℕ) (s t : Bool) (a b : Marks q) :=
  (∑ y ∈ adjacent d, grant false U s t a b False y) +
   ∑ y ∈ zone false false, grant false U s t a b False y

noncomputable def fee (q U : ℕ) (W : Prices) (s t : Bool) (d : Fin 4) (n m c e : ℕ) :=
  zoneLow q U s t d (W.near s) (W.near t) (W.joint s t) n m c e +
    zonePrice q U s t d (W.far s) (W.far t) n m c e

theorem side_le (V : Paid q U W) (h : relation d a b) (hd : 1 < d) (hdv : divided d a b)
    (s t : Bool) :
    sidePart d U s t a b ≤ Fixed.val Fixed.two
      (fee q U W s t d (total (active a)) (total (active b))
        (total (localC a b)) (total (localD a b))) := by
  have E : relation d (flat a) (flat b) := by
    have e := flat_relation h
    rw [promote,if_neg hd.not_ge] at e
    exact e
  have C : localC (flat a) (flat b) = localC a b := by
    funext i
    apply propext
    unfold localC residual low flat promote
    split_ifs <;> omega
  have D : localD (flat a) (flat b) = localD a b := by
    funext i
    apply propext
    unfold localD residual outside flat promote
    split_ifs <;> omega
  have K := add_le_add
    (zoneLow_ok E hd (flat_divided hdv) (flat_zero a) (flat_zero b) (V.near s t) (V.joint s t))
    (zonePrice_ok E hd (flat_divided hdv) (flat_zero a) (flat_zero b) (V.far s t) (V.inc s) (V.inc t))
  rw [flat_size,flat_size,C,D,←Fixed.add,←active_size,←active_size] at K
  exact le_trans (add_le_add
    (sum_le_sum fun y _ => grant_flat U s t a b False y (by simp))
    (sum_le_sum fun y _ => grant_flat U s t a b False y (by simp))) K

theorem heads_2 (a b : Marks q) (U : ℕ) (s t : Bool) :
    heads U s t a b False = grant false U s t a b False 0 + sidePart 2 U s t a b := by
  change prior false U s t a b False = _
  rw [prior_eq,zone_split false,sidePart,adjacent,if_pos rfl]

theorem heads_3 (a b : Marks q) (U : ℕ) (s t : Bool) :
    heads U s t a b False = sidePart 3 U s t a b := by
  change prior false U s t a b False = _
  have E : (0:Spot) ∉ zone false true := by simp [zone_member]
  rw [prior_eq,zone_split false,sidePart,adjacent,if_neg (by decide : (3:Fin 4) ≠ 2),
    sum_insert E,add_assoc]

end First

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Certify equal owners and paired wide owners from the projected first profiles.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
open Mean Pair54.Row Finset
open Live (population Pop)
open Live.ScoredOpening (Shape shape depth)
open Live.ScoredOpening.Collect (Series Frame Leaf unitAt point applyPrice apply_point point_add size)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 850000
set_option exponentiation.threshold 4096
attribute [local instance 10] Classical.propDecidable
variable {q U : ℕ} {a b : Marks q} {r s t : Bool}

namespace First
open Rounded (readTable unit axis)
variable {d : Fin 4} {W : Prices}

def repeated (U : ℕ) (W : Prices) (s : Bool) (x b c d : ℕ) :=
  selfBill U s (W.far s) (W.near s) (W.joint s s) (x+b) c d

theorem repeated_ok (V : Paid q U W) (h : relation d a b) (hd : d ≤ 1) (s : Bool) (same : Prop) :
    distinct U s s a b same ≤ Fixed.val Fixed.two
      (repeated U W s (population a 0) (population a 1) (population a 2) (population a 3)) := by
  refine (distinct_flat _ _ _ _ _ _).trans ?_
  have E := flat_relation h
  rw [promote,if_pos hd] at E
  have K := selfBill_ok (V.far s s) (V.inc s) (V.near s s) (V.joint s s) (flat a) (flat_zero a)
  rw [flat_size,flat_two,flat_three] at K
  rw [←equal E]
  exact K

noncomputable def identical (q U : ℕ) (W : Prices) (s : Bool) (x b c d : ℕ) :=
  axis false U q s (W.off s) x b c + repeated U W s x b c d

theorem identical_ok (V : Paid q U W) (s : Bool) (a : Marks q) :
    heads U s s a a True ≤ Fixed.val Fixed.two
      (identical q U W s (population a 0) (population a 1) (population a 2) (population a 3)) := by
  change prior false _ _ _ _ _ _ ≤ _
  rw [prior_eq,zone_split false,identical,Fixed.add]
  have h : relation 0 a a := fun i => .inl ⟨rfl,Fin.zero_le _⟩
  exact add_le_add (Rounded.axis_ok false U s a True _ (V.off s))
    (repeated_ok V h (by decide) s True)

noncomputable def twin (W : Prices) (s : Bool) (x b c d : ℕ) :=
  Twin.matched (W.full s) x b c d + repeated 64 W s x b c d

theorem twin_ok (V : Paid q 64 W) (s : Bool) (h : relation 1 a b)
    (A : population a 1 = population b 0) (B : population b 1 = population a 0) :
    heads 64 s s a b False ≤ Fixed.val Fixed.two
      (twin W s (population a 0) (population a 1) (population a 2) (population a 3)) := by
  change prior false _ _ _ _ _ _ ≤ _
  rw [prior_eq,zone_split false,twin,Fixed.add]
  have E := Twin.cover (W.full s) (show Twin.Supports q s s _ from V.full s) h A B
  rw [←A] at E
  exact add_le_add E (repeated_ok V h le_rfl s False)

end First

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Certify both disjoint root relations by their initial population counts.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
open Mean Pair54.Row Finset
open Live (population Pop)
open Live.ScoredOpening (Shape shape depth)
open Live.ScoredOpening.Collect (Series Frame Leaf unitAt point applyPrice apply_point point_add size)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 850000
set_option exponentiation.threshold 4096
attribute [local instance 10] Classical.propDecidable
variable {q U : ℕ} {a b : Marks q} {r s t : Bool}

namespace First
variable {W : Prices}

noncomputable def lower (q U : ℕ) (W : Prices) (s t : Bool) (x b c n m e : ℕ) :=
  let v := c-(n+m)
  let d := q-x-b-c
  Fixed.crop (rankDen*rankDen) (meetPrice U s t (W.shared s t) x b n m v d) +
    fee q U W s t 2 (x+b) (n+m) v d

noncomputable def upper (q U : ℕ) (W : Prices) (s t : Bool) (x b c n m e : ℕ) :=
  fee q U W s t 3 (x+b) (n+m) c e

theorem lower_ok (V : Paid q U W) (s t : Bool) (h : relation 2 a b) :
    heads U s t a b False ≤ Fixed.val Fixed.two
      (lower q U W s t (population a 0) (population a 1) (population a 2)
        (population b 0) (population b 1) (population b 2)) := by
  obtain ⟨C,D⟩ := sizes h (by decide)
  rw [if_pos rfl,active_size] at C
  rw [if_neg (by decide : (2:Fin 4)≠3),Nat.sub_zero] at D
  have E := Live.population_load a
  rw [Live.load,Fin.sum_univ_four] at E
  have J := meetPrice_ok (V.shared s t) h
  have K := side_le V h (by decide)
    (fun _ e => ((by decide : (2:Fin 4) ≠ 3) e).elim) s t
  rw [active_size,active_size,C,D] at K
  rw [C,D,meetDen,←mul_assoc] at J
  rw [heads_2,lower]
  rw [show q-population a 0-population a 1-population a 2 = population a 3 by omega,Fixed.add]
  exact add_le_add (J.trans (Fixed.rounded (by decide : 0 < rankDen*rankDen) _ _)) K

theorem upper_ok (V : Paid q U W) (s t : Bool) (h : relation 3 a b) (hdv : divided 3 a b) :
    heads U s t a b False ≤ Fixed.val Fixed.two
      (upper q U W s t (population a 0) (population a 1) (population a 2)
        (population b 0) (population b 1) (population b 2)) := by
  have C := (sizes h (by decide)).1
  have D := (sizes (flip h) (by decide)).1
  have L := (thirds h (by decide) hdv).1
  simp only [if_neg (by decide : (3:Fin 4) ≠ 2),Nat.sub_zero] at C D L
  have K := side_le V h (by decide) hdv s t
  rw [active_size,active_size,C,←L,D] at K
  rw [heads_3]
  exact K

end First

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Certify a population-based model on all canonical ordered roots.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
open Mean Pair54.Row Finset
open Live (population Pop)
open Live.ScoredOpening (Shape shape depth)
open Live.ScoredOpening.Collect (Series Frame Leaf unitAt point applyPrice apply_point point_add size)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 850000
set_option exponentiation.threshold 4096
attribute [local instance 10] Classical.propDecidable
variable {q U : ℕ} {a b : Marks q} {r s t : Bool}

namespace First
variable {W : Prices} {d : Fin 4}

noncomputable def model (q U : ℕ) (W : Prices) : Root.Model := fun d s t =>
  if d=0 then (fun x b c _ _ _ => identical q U W s x b c (q-x-b-c))
  else if d=1 then (fun x b c _ _ _ => twin W s x b c (q-x-b-c))
  else if d=2 then lower q U W s t
  else upper q U W s t

theorem pointwise [NeZero U] (hu : Pair54.Lane.Route U) (V : Paid q U W)
    (e : Root.valid U d s t) (v : Fin q → Fin 64) :
    let a := beginAt (0 : Fin U) v
    let b := beginAt (rootAt U d) v
    heads U s t a b (d=0) ≤ Fixed.val Fixed.two
      (Root.fetch (model q U W d s t) (population a) (population b)) := by
  dsimp only
  obtain ⟨H,D⟩ := canonical_pair hu d e.1 v
  have K := Live.population_load (beginAt (0:Fin U) v)
  rw [Live.load,Fin.sum_univ_four] at K
  have R : q - population (beginAt (0:Fin U) v) 0 - population (beginAt (0:Fin U) v) 1 -
      population (beginAt (0:Fin U) v) 2 = population (beginAt (0:Fin U) v) 3 := by omega
  by_cases Z : d=0
  · subst d
    rw [←equal H,← e.2 (by decide),Root.fetch,model,if_pos rfl]
    rw [R,show ((0:Fin 4)=0) = True by simp]
    exact identical_ok V _ _
  rw [show (d=0) = False from eq_false Z]
  by_cases E : d=1
  · subst d
    have hu := e.1.resolve_left (by simp)
    subst U
    rw [←e.2 le_rfl,Root.fetch,model,if_neg Z,if_pos rfl]
    rw [R]
    exact twin_ok V _ H (twin_pop v).1 (twin_pop v).2
  rw [model,if_neg Z,if_neg E]
  by_cases J : d=2
  · rw [if_pos J]
    subst d
    exact lower_ok V _ _ H
  rw [if_neg J]
  have L : d=3 := by omega
  subst d
  exact upper_ok V _ _ H D

end First

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Certify every ordered root relation by an integer gross charge.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
open Mean Pair54.Row Finset
open Live (population Pop)
open Live.ScoredOpening (Shape shape depth)
open Live.ScoredOpening.Collect (Series Frame Leaf unitAt point applyPrice apply_point point_add size)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 850000
set_option exponentiation.threshold 4096
attribute [local instance 10] Classical.propDecidable
variable {q U : ℕ} {a b : Marks q} {r s t : Bool}

namespace First
variable {W : Prices} {d : Fin 4} [NeZero U]

theorem canonical_bound (hu : Pair54.Lane.Route U) (V : Paid q U W)
    (e : Root.valid U d s t) :
    canonical U q d s t ≤ Fixed.val (64^q*Fixed.two)
      (Root.run U q (model q U W) d s t) := by
  let f (p u : Pop) := Fixed.val Fixed.two (Root.fetch (model q U W d s t) p u)
  have E := Root.seed_eq hu (0:Fin U) (rootAt U d) d (rootAt_dist hu d e.1) f q 0 0
  simp only [zero_add] at E
  refine le_trans (umean_mono (pointwise hu V e)) (le_of_eq ?_)
  exact E.trans (Root.accumulation _ _ _ _ _ _)

def tagAt (U : ℕ) (s : Bool) := if U=16 then s else false

theorem norm_root (U : ℕ) [NeZero U] (q : ℕ) (d : Fin 4) (s t : Bool) :
    canonical U q d s t = canonical U q d (tagAt U s) (tagAt U t) := by
  by_cases h : U=16
  · simp [tagAt,h]
  simp only [canonical,heads_wide h]

noncomputable def weights (q U : ℕ) (W : Prices) : Root.Weights :=
  fun d s t => Root.run U q (model q U W) d (tagAt U s) (tagAt U t)

noncomputable def gross (q U : ℕ) (W : Prices) := Root.collect U (weights q U W)

theorem certificate (hu : Pair54.Lane.Route U) (V : Paid q U W) :
    products U q ≤ Fixed.val (U*(64^q*Fixed.two)) (gross q U W) := by
  rw [canonical_eq hu,gross,←Root.collected hu]
  refine umean_mono fun x => sum_le_sum fun y _ => ?_
  have e := Root.admissible hu x y
  rw [norm_root]
  exact canonical_bound hu V ⟨e.1,fun k => congrArg (tagAt U) (e.2 k)⟩

theorem complete (hu : Pair54.Lane.Route U) (V : Paid q U W) {w : ℕ}
    (h : gross q U W * 2^196 ≤ w * (U*(64^q*Fixed.two))) :
    products U q ≤ (w:ℚ)/2^196 := by
  refine (certificate hu V).trans ?_
  have hU := NeZero.pos U
  have K := Fixed.two_pos
  apply (div_le_div_iff₀ (by positivity : 0 < ((U*(64^q*Fixed.two):ℕ):ℚ))
    (by norm_num : (0:ℚ)<2^196)).mpr
  exact_mod_cast h

end First

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
