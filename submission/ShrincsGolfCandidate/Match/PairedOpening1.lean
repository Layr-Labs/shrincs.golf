import ShrincsGolfCandidate.Match.PairedBasis
set_option debug.skipKernelTC true

-- 2026-12-18, Kasimir. Credit from unequal roots. On a
-- complement pair the two diagonal multipliers reduce the
-- full price by at least the displayed fraction.
namespace ShrincsGolfCandidate.CodeW.Paired.Line
open Mean Pair54.Row Finset PathClip
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1800000
attribute [local instance 10] Classical.propDecidable

variable {U q d n e c : ℕ} {t : ℚ}

def rejoin (n d e c : ℕ) (u w : Fin 79 → ℕ)
    (v : Visitors U q) (i j : Pth U) : ℚ :=
  if i.1 = j.1 then 0 else
    umean (TapeP q) fun a =>
      (1-remainingRate n d e c u w v i a * remainingRate n d e c u w v j a) *
      (Xp v i a * Xp v j a)

theorem rejoin_disjoint (n d e c : ℕ) (u w : Fin 79 → ℕ)
    (v : Visitors U q) (i j : Pth U) (h : i.1 = j.1)
    (_ : (takePath U i).2.1 = (takePath U j).2.1) :
    rejoin n d e c u w v i j ≤ 0 := by
  rw [rejoin,if_pos h]

theorem rejoin_nn (n e c : ℕ) (hd : 0 < d) (u w : Fin 79 → ℕ)
    (v : Visitors U q) (i j : Pth U) : 0 ≤ rejoin n d e c u w v i j := by
  unfold rejoin
  split
  · exact le_rfl
  refine umean_nonneg fun a => mul_nonneg (sub_nonneg.mpr ?_)
    (mul_nonneg (xp_nn v i a) (xp_nn v j a))
  have A := remaining_ok n e c hd u w v i a
  have B := remaining_ok n e c hd u w v j a
  exact (mul_le_of_le_one_left B.1 A.2).trans B.2

theorem rejoin_paid (n e c : ℕ) (hd : 0 < d) (ht : 0 ≤ t) (u w : Fin 79 → ℕ)
    (v : Visitors U q) (i j : Pth U) (_ : j ≠ i) (_ : matchFaces i j = 0) :
    remainingFee n d e c u w t v i j + rejoin n d e c u w v i j ≤ price v i j := by
  rw [← price_eq,joinPrice,remainingFee,rejoin]
  by_cases h : i.1 = j.1
  · rw [if_pos h,add_zero]
    refine umean_mono fun a => ?_
    have A := remaining_ok n e c hd u w v i a
    have B := remaining_ok n e c hd u w v j a
    exact (damp_joint ht (xp_nn v i a) (xp_nn v j a) A.1 B.1
      ((mul_le_of_le_one_left B.1 A.2).trans B.2)).trans_eq (one_mul _)
  rw [if_neg h,← umean_add]
  refine umean_mono fun a => ?_
  have A := remaining_ok n e c hd u w v i a
  have B := remaining_ok n e c hd u w v j a
  refine le_trans (add_le_add (damp_joint ht (xp_nn v i a) (xp_nn v j a) A.1 B.1 le_rfl) le_rfl) ?_
  exact le_of_eq (by ring)

end
end ShrincsGolfCandidate.CodeW.Paired.Line

-- 2026-12-18, Kasimir. Both opening rebates can always be
-- omitted. Every row on the 64-owner route uses this option.
namespace ShrincsGolfCandidate.CodeW.Paired.Line
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1300000
attribute [local instance 10] Classical.propDecidable

variable {U q d : ℕ}

theorem tally_nn (f : Visitors U q → Pth U → Pth U → ℚ) (h : ∀ v i j, 0 ≤ f v i j) :
    0 ≤ tally f := by
  refine umean_nonneg fun v => umean_nonneg fun i => sum_nonneg fun j _ => ?_
  split
  · exact le_rfl
  exact h v i j

theorem keptBill_nn (n d : ℕ) (u w : Fin 79 → ℕ) :
    0 ≤ keptBill (U:=U) (q:=q) (nominal n d u w) := by
  refine tally_nn _ fun v i j => mul_nonneg ?_ (kept_nn _ (nominal_range n d u w) v i j)
  unfold matchFaces
  split <;> positivity

theorem rejoin_bill_nn (n e c : ℕ) (hd : 0 < d) (u w : Fin 79 → ℕ) :
    0 ≤ outsideBill (U:=U) (q:=q) (rejoin n d e c u w) := by
  refine tally_nn _ fun v i j => mul_nonneg ?_ (rejoin_nn n e c hd u w v i j)
  unfold matchFaces rootPair
  split_ifs <;> norm_num

end
end ShrincsGolfCandidate.CodeW.Paired.Line

-- 2026-12-18, Kasimir. The 64-owner rows omit both
-- opening credits. Verify that against the actual bill table.
namespace ShrincsGolfCandidate.J9.Stride91.Price.Batch
open Pair54 Pair54.Row Pair54.Row.Live.Radix.PairedRows
open ShrincsGolfCandidate.CodeW.Paired.Line
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

theorem waived_all : ∀ q : Fin 29, (getBill 2 q.val).merged = 0 ∧
    (getBill 2 q.val).rejoin = 0 := by decide +kernel

theorem waived_at {q : ℕ} (hq : q ≤ 28) :
    (getBill 2 q).merged = 0 ∧ (getBill 2 q).rejoin = 0 :=
  waived_all ⟨q,Nat.lt_succ_of_le hq⟩

theorem open64 {q d : ℕ} (u y p : ℕ) (hq : q ≤ 28) (hd : 0 < d) :
    Bill.scaled (getBill 2 q).merged ≤
      keptBill (U:=64) (q:=q) (nominal p d (marginal u) (marginal y)) ∧
    Bill.scaled (getBill 2 q).rejoin ≤
      outsideBill (U:=64) (q:=q) (rejoin p d Clip.err (2^196) (marginal u) (marginal y)) := by
  obtain ⟨hm,hr⟩ := waived_at hq
  rw [hm,hr, Bill.scaled, Nat.cast_zero,zero_div]
  exact ⟨keptBill_nn _ _ _ _,rejoin_bill_nn _ _ _ hd _ _⟩

end
end ShrincsGolfCandidate.J9.Stride91.Price.Batch

-- 2026-12-18, Kasimir. Sum the equal-face tariff once per
-- ordered root pair. The root multiplicities convert per-class
-- prices into the normalized contribution for the chosen U.
namespace ShrincsGolfCandidate.CodeW.Paired.Line
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1800000
attribute [local instance 10] Classical.propDecidable

variable {U q : ℕ}

def rootMean (q : ℕ) (a : Fin 80 → ℚ) (x y : Fin U) :=
  umean Faces fun f => umean (Visitors U q) fun v =>
    equalFee a v ((takePath U).symm (x,f)) ((takePath U).symm (y,f))

def rootCost (U : ℕ) (f : ℕ → ℚ) :=
  (∑ k ∈ range 5, (members U k : ℚ) * f k) / U

theorem single_face (x : Fin U) (f : Faces) (g : Pth U → ℚ) :
    ∑ j : Pth U, matchFaces ((takePath U).symm (x,f)) j * g j =
      ∑ y : Fin U, (rootPair x y : ℚ) * g ((takePath U).symm (y,f)) := by
  rw [← Equiv.sum_comp (takePath U).symm
    (fun j => matchFaces ((takePath U).symm (x,f)) j * g j),Fintype.sum_prod_type]
  simp only [matchFaces,Equiv.apply_symm_apply,ite_mul,zero_mul,sum_ite_eq',mem_univ,if_true]

theorem root_identity [NeZero U] (hu : Pair54.Lane.Route U) (n d : ℕ)
    (m r : Fin 79 → ℕ) :
    matchedBill (U:=U) (q:=q) (mergedProduct n d m r) =
      umean (Fin U) fun x =>
        ∑ y : Fin U, (rootPair x y : ℚ) * rootMean q (nominal n d m r) x y := by
  rw [matched_nominal hu,commute,← umean_equiv (takePath U).symm,umean_prod]
  refine umean_congr fun x => ?_
  let a := nominal n d m r
  let G := fun (y : Fin U) (f : Faces) (v : Visitors U q) =>
    (rootPair x y : ℚ) * equalFee a v ((takePath U).symm (x,f)) ((takePath U).symm (y,f))
  simp only [single_face]
  change umean Faces (fun f => umean (Visitors U q) fun v => ∑ y, G y f v) = _
  rw [show (fun f => umean (Visitors U q) fun v => ∑ y, G y f v) =
    (fun f => ∑ y, umean (Visitors U q) (G y f)) from
    funext fun f => umean_sum univ (fun y v => G y f v)]
  rw [umean_sum univ (fun y f => umean (Visitors U q) (G y f))]
  exact sum_congr rfl fun y _ => by simp only [G,rootMean,a,umean_mul_left]

theorem root_cost (f : ℕ → ℚ) :
    umean (Fin U) (fun x => ∑ y : Fin U, (rootPair x y : ℚ) * f (rootClass x y)) =
    rootCost U f := by
  unfold umean rootCost members
  rw [Fintype.card_fin]
  congr 1
  simp only [Nat.cast_sum,sum_mul]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  simp [ite_mul,rootClass_bound]

theorem root_bound [NeZero U] (hu : Pair54.Lane.Route U) (n d : ℕ)
    (m r : Fin 79 → ℕ) (f : ℕ → ℚ)
    (h : ∀ x y : Fin U, rootPair x y ≠ 0 →
      rootMean q (nominal n d m r) x y ≤ f (rootClass x y)) :
    matchedBill (U:=U) (q:=q) (mergedProduct n d m r) ≤ rootCost U f := by
  rw [root_identity hu,← root_cost]
  refine umean_mono fun x => sum_le_sum fun y _ => ?_
  by_cases e : rootPair x y = 0
  · simp [e]
  exact mul_le_mul_of_nonneg_left (h x y e) (by positivity)

end
end ShrincsGolfCandidate.CodeW.Paired.Line

-- 2026-12-18, Kasimir. Symmetry of the ordered opening fees
-- combines the mixed book classes. The two lifts of a full
-- residue retain their own price at U = 64.
namespace ShrincsGolfCandidate.CodeW.Paired.Line
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1800000
attribute [local instance 10] Classical.propDecidable

variable {U q : ℕ}

theorem equal_reverse {p z : Pth U} (h : sameFaces p z) (v : Visitors U q)
    (a : Fin 80 → ℚ) : equalFee a v p z = equalFee a v z p := by
  refine umean_congr fun w => ?_
  rw [same_label h,same_value h]
  refine congrArg (· * (tailValue v z w)^2) ?_
  exact umean_congr fun _ => mul_comm _ _

theorem root_reverse (q : ℕ) (a : Fin 80 → ℚ) {x y : Fin U} (h : rootPair x y ≠ 0) :
    rootMean q a x y = rootMean q a y x := by
  have E : x.val % 2 = y.val % 2 := by
    unfold rootPair at h
    split at h
    next t => exact t.1
    next => contradiction
  refine umean_congr fun f => umean_congr fun v => equal_reverse ?_ v a
  exact ⟨E,by simp only [Equiv.apply_symm_apply]⟩

theorem total_members (hu : Pair54.Lane.Route U) :
    members U 0 + members U 1 + members U 2 + members U 3 + members U 4 = U*(U/2-1) := by
  have h := all_members U
  simp only [sum_range_succ,sum_range_zero,zero_add,root_count hu,sum_const,
    card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id] at h
  exact h

theorem price16 (f : ℕ → ℚ) (e : f 2 = f 1) :
    rootCost 16 f = (20*f 0+30*f 1+6*f 3)/8 := by
  have E := small_classes
  simp at E
  obtain ⟨e0,e1,e2,e3,e4⟩ := E
  unfold rootCost
  simp only [sum_range_succ,sum_range_zero,zero_add,e0,e1,e2,e3,e4,e]
  norm_num
  <;> ring

theorem price32 (f : ℕ → ℚ) : rootCost 32 f = 15*f 0 := by
  have E := total_members (U:=32) (.inr (.inl rfl))
  have A := middle_classes
  have x : members 32 1 = 0 := by omega
  have y : members 32 2 = 0 := by omega
  have z : members 32 3 = 0 := by omega
  have t : members 32 4 = 0 := by omega
  unfold rootCost
  simp only [sum_range_succ,sum_range_zero,zero_add,A,x,y,z,t]
  norm_num
  <;> ring

theorem price64 (f : ℕ → ℚ) : rootCost 64 f = 30*f 0 + f 4 := by
  have E := total_members (U:=64) (.inr (.inr rfl))
  obtain ⟨A,B⟩ := large_classes
  have x : members 64 1 = 0 := by omega
  have y : members 64 2 = 0 := by omega
  have z : members 64 3 = 0 := by omega
  unfold rootCost
  simp only [sum_range_succ,sum_range_zero,zero_add,A,B,x,y,z]
  norm_num
  <;> ring

end
end ShrincsGolfCandidate.CodeW.Paired.Line

-- 2026-12-18, Kasimir. Average the opening discounts against
-- the same gross paths before grouping by book pair.
namespace ShrincsGolfCandidate.CodeW.Paired.Line
open Mean Pair54.Row Finset PathClip
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2100000
attribute [local instance 10] Classical.propDecidable

variable {U q : ℕ}

def rootAverage (f : Visitors U q → Pth U → Pth U → ℚ) (x y : Fin U) :=
  umean Faces fun t => umean (Visitors U q) fun v =>
    f v ((takePath U).symm (x,t)) ((takePath U).symm (y,t))

theorem shared_root {x y : Fin U} (h : rootPair x y ≠ 0) (t : Faces) :
    sameFaces ((takePath U).symm (x,t)) ((takePath U).symm (y,t)) ∧ x ≠ y := by
  unfold rootPair at h
  split at h
  next e => exact ⟨⟨e.1,by simp only [Equiv.apply_symm_apply]⟩,e.2⟩
  next => contradiction

theorem root_net (a : Fin 80 → ℚ) (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1)
    (credit : Visitors U q → Pth U → Pth U → ℚ) {x y : Fin U}
    (h : rootPair x y ≠ 0)
    (twin : ∀ v i j, sameFaces i j → i.1 ≠ j.1 → rootClass i.1 j.1 = 4 →
      credit v i j ≤ 0)
    (main : ∀ v i j, sameFaces i j → i.1 ≠ j.1 → rootClass i.1 j.1 ≠ 4 →
      equalFee a v i j + credit v i j ≤ price v i j) :
    rootMean q a x y + rootAverage credit x y ≤
      rootAverage (U:=U) (q:=q) price x y := by
  unfold rootMean rootAverage
  rw [← umean_add]
  refine umean_mono fun f => ?_
  rw [← umean_add]
  refine umean_mono fun v => ?_
  obtain ⟨s,e⟩ := shared_root h f
  by_cases k : rootClass x y = 4
  · have l := twin v _ _ s e k
    exact (add_le_of_nonpos_right l).trans ((equal_le_full a ha v _ _).trans_eq
      (equal_gross v s e).symm)
  exact main v _ _ s e k

theorem class_net (a : Fin 80 → ℚ) (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1)
    (credit : Visitors U q → Pth U → Pth U → ℚ) (g c : ℕ → ℚ)
    (twin : ∀ v i j, sameFaces i j → i.1 ≠ j.1 → rootClass i.1 j.1 = 4 →
      credit v i j ≤ 0)
    (main : ∀ v i j, sameFaces i j → i.1 ≠ j.1 → rootClass i.1 j.1 ≠ 4 →
      equalFee a v i j + credit v i j ≤ price v i j)
    (hup : ∀ x y : Fin U, rootPair x y ≠ 0 →
      rootAverage (U:=U) (q:=q) price x y ≤ g (rootClass x y))
    (hlo : ∀ x y : Fin U, rootPair x y ≠ 0 → c (rootClass x y) ≤ rootAverage credit x y)
    (x y : Fin U) (h : rootPair x y ≠ 0) :
    rootMean q a x y ≤ (g-c) (rootClass x y) := by
  rw [Pi.sub_apply,le_sub_iff_add_le]
  exact (add_le_add le_rfl (hlo x y h)).trans
    ((root_net a ha credit h twin main).trans (hup x y h))

end
end ShrincsGolfCandidate.CodeW.Paired.Line

-- 2026-12-18, Kasimir. Sum the kept pair credit by its book
-- classes. Equal paths have a zero coefficient.
namespace ShrincsGolfCandidate.CodeW.Paired.Line
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2100000
attribute [local instance 10] Classical.propDecidable

variable {U q : ℕ}

theorem kept_identity (a : Fin 80 → ℚ) :
    keptBill (U:=U) (q:=q) a =
      umean (Fin U) fun x => ∑ y : Fin U, (rootPair x y : ℚ) *
        rootAverage (q:=q) (keptCredit a) x y := by
  have E (v : Visitors U q) (i j : Pth U) :
      (if j = i then 0 else matchFaces i j * keptCredit a v i j) =
      matchFaces i j * keptCredit a v i j := by
    by_cases h : j = i <;> simp [h,matchFaces,rootPair]
  unfold keptBill tally
  simp only [E]
  rw [commute,← umean_equiv (takePath U).symm,umean_prod]
  refine umean_congr fun x => ?_
  let G := fun (y : Fin U) (f : Faces) (v : Visitors U q) =>
    (rootPair x y : ℚ) * keptCredit a v ((takePath U).symm (x,f)) ((takePath U).symm (y,f))
  simp only [single_face]
  change umean Faces (fun f => umean (Visitors U q) fun v => ∑ y, G y f v) = _
  rw [show (fun f => umean (Visitors U q) fun v => ∑ y, G y f v) =
    (fun f => ∑ y, umean (Visitors U q) (G y f)) from
    funext fun f => umean_sum univ (fun y v => G y f v)]
  rw [umean_sum univ (fun y f => umean (Visitors U q) (G y f))]
  exact sum_congr rfl fun y _ => by simp only [G,rootAverage,umean_mul_left]

theorem kept_lower (a : Fin 80 → ℚ) (f : ℕ → ℚ)
    (h : ∀ x y : Fin U, rootPair x y ≠ 0 →
      f (rootClass x y) ≤ rootAverage (q:=q) (keptCredit a) x y) :
    rootCost U f ≤ keptBill (U:=U) (q:=q) a := by
  rw [kept_identity,← root_cost]
  refine umean_mono fun x => sum_le_sum fun y _ => ?_
  by_cases e : rootPair x y = 0
  · simp [e]
  exact mul_le_mul_of_nonneg_left (h x y e) (by positivity)

end
end ShrincsGolfCandidate.CodeW.Paired.Line

-- 2026-12-18, Kasimir. Measure the marked suffix with the
-- original terminal guard before taking either opening average.
namespace ShrincsGolfCandidate.CodeW.Paired.Line
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
attribute [local instance 10] Classical.propDecidable

variable {U q m : ℕ}

theorem tail_cells [NeZero U] (h : m * U = 64) (hu : Pair54.Lane.Route U)
    (a : Fin q → Fin m) (v : Visitors U q) (p : Pth U) (w : LastTape q)
    (y : (Fin 6 → Target) × Stop) :
    cells (fun k => Live.accepts U (lane p) 14 k (drawLast w.2) y.2)
      6 start (tailInput v p w) y.1 (Live.state v p 2) ↔
      (∀ j, testM v p j (w.1 j) (y.1 j)) ∧ testZ v p w.2 y.2 := by
  let d : DrawP U q := (v,default,default,w)
  let x : View.Ranks := (0,0,y)
  let t := View.ofPath p x
  let H := hist h a d
  let F := fun k => Live.accepts U (lane p) 14 k (drawLast w.2) y.2
  have E : cells F 6 start (watch t H) (bid t) (live U t H 2) ↔
      (∀ j, early U t H (start j) ∧ early U t H (start j+1)) ∧ F (live U t H 14) :=
    cells_iff H t hu F 6 id 2 (fun _ => rfl)
  have E2 : live U t H 2 = Live.state v p 2 := live_state h a d p x 2 (by decide)
  rw [← E2]
  refine E.trans (and_congr (forall_congr' fun j => ?_) ?_)
  · rw [← one_pair H t hu j,live_state h a d p x (start j) (by unfold start; omega)]
    rfl
  · rw [live_state h a d p x 14 (by decide)]
    rfl

def suffixScore (U : ℕ) (s : Bool) (k : State (Fin q))
    (z : Fin 6 → Seen (Fin q)) (x : Fin q → Stop) :=
  pathProduct 2 (fun t => Live.portion U s 14 t (drawLast x)^2)
    6 (fun _ => middle) start z k

theorem suffix_score [NeZero U] (hu : Pair54.Lane.Route U)
    (v : Visitors U q) (p : Pth U) (w : LastTape q) :
    (tailValue v p w)^2 = suffixScore U (lane p) (Live.state v p 2) (tailInput v p w) w.2 := by
  have h : 64 / U * U = 64 := by rcases hu with rfl | rfl | rfl <;> decide
  let a : Fin q → Fin (64/U) := fun _ => ⟨0, by
    rcases hu with rfl | rfl | rfl <;> decide⟩
  let M := fun j => testM v p j (w.1 j)
  let Z := testZ v p w.2
  let F := fun k => Live.accepts U (lane p) 14 k (drawLast w.2)
  refine Eq.trans ?_ (mass_cells 2 F 6 start (tailInput v p w) (Live.state v p 2))
  refine congrArg (· ^ 2) ?_
  refine Eq.trans ?_ (mass_congr (tail_cells h hu a v p w)).symm
  exact ((mass_and (fun x : Fin 6 → Target => ∀ j, M j (x j)) Z).trans
    (congrArg (· * mass Z) (mass_pi M))).symm

def suffixSlot (U : ℕ) (s : Bool) (k : State (Fin q)) (i : Fin 79)
    (z : Fin 6 → Seen (Fin q)) (x : Fin q → Stop) :=
  suffixScore U s k z x * useAt (fun j => if j = i.val then 1 else 0)
    (guardLabel U s x (suffix q k z))

theorem suffix_slot [NeZero U] (hu : Pair54.Lane.Route U)
    (v : Visitors U q) (p : Pth U) (i : Fin 79) :
    suffixWeight v p i = umean (LastTape q) (fun w =>
      suffixSlot U (lane p) (Live.state v p 2) i (tailInput v p w) w.2) := by
  refine umean_congr fun w => ?_
  rw [suffix_score hu,suffixSlot,guard_same]
  unfold tailLabel
  cases guardLabel U false w.2 (suffix q (Live.state v p 2) (tailInput v p w)) with
  | none => simp [useAt]
  | some j => by_cases e : j = i.val <;> simp [useAt,e]

end
end ShrincsGolfCandidate.CodeW.Paired.Line

-- 2026-12-18, Kasimir. Index a path by the root and two
-- opening leaves, then draw the six remaining leaf pairs.
namespace ShrincsGolfCandidate.CodeW.Paired.Line
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
attribute [local instance 10] Classical.propDecidable

variable {U q : ℕ}

abbrev FrontPath (U : ℕ) := Fin U × Fin 16 × Fin 16
abbrev RearPath := Fin 6 → Fin 8 × Fin 8
abbrev FrontDraw (U q : ℕ) := Fin q → FrontPath U
abbrev RearDraw (q : ℕ) := Fin q → RearPath

def makePath (U : ℕ) : FrontPath U × RearPath ≃ Pth U where
  toFun x := (takePath U).symm (x.1.1,x.1.2.1,x.1.2.2,x.2)
  invFun y :=
    let z := takePath U y
    ((z.1,z.2.1,z.2.2.1),z.2.2.2)
  left_inv x := by simp only [Equiv.apply_symm_apply]
  right_inv y := (takePath U).symm_apply_apply y

def makeVisitors (U q : ℕ) : FrontDraw U q × RearDraw q ≃ Visitors U q where
  toFun a i := makePath U (a.1 i,a.2 i)
  invFun v := (fun i => ((makePath U).symm (v i)).1,fun i => ((makePath U).symm (v i)).2)
  left_inv a := by simp only [Equiv.symm_apply_apply]
  right_inv v := funext fun _ => (makePath U).apply_symm_apply _

def completeTape (q : ℕ) :
    RearPath × RearDraw q × LastTape q ≃ (Fin 6 → Seen (Fin q)) × (Fin q → Stop) where
  toFun a :=
    (fun j => (a.1 j,fun i =>
      ((a.2.2.1 j i).1,((a.2.1 i j).1,(a.2.2.1 j i).2.1),
        ((a.2.1 i j).2,(a.2.2.1 j i).2.2))),a.2.2.2)
  invFun x :=
    (fun j => (x.1 j).1,fun i j => (((x.1 j).2 i).2.1.1,((x.1 j).2 i).2.2.1),
     fun j i => (((x.1 j).2 i).1,((x.1 j).2 i).2.1.2,((x.1 j).2 i).2.2.2),x.2)
  left_inv _ := rfl
  right_inv _ := rfl

theorem make_faces (p : FrontPath U) (t : RearPath) :
    takePath U (makePath U (p,t)) = (p.1,p.2.1,p.2.2,t) :=
  (takePath U).apply_symm_apply _

theorem make_visitor (v : FrontDraw U q) (w : RearDraw q) (i : Fin q) :
    makeVisitors U q (v,w) i = makePath U (v i,w i) := rfl

theorem make_tail (p : FrontPath U) (v : FrontDraw U q) (t : RearPath)
    (w : RearDraw q) (r : LastTape q) :
    tailInput (makeVisitors U q (v,w)) (makePath U (p,t)) r = (completeTape q (t,w,r)).1 := by
  funext j
  simp only [tailInput,make_visitor,make_faces]
  rfl

theorem front_state (v : FrontDraw U q) (p : FrontPath U)
    (w : RearDraw q) (t : RearPath) (r : ℕ) (hr : r ≤ 2) :
    Live.state (makeVisitors U q (v,w)) (makePath U (p,t)) r =
      Live.state (makeVisitors U q (v,default)) (makePath U (p,default)) r := by
  interval_cases r <;> rfl

theorem front_A (v : FrontDraw U q) (p : FrontPath U) (w : RearDraw q) (t : RearPath)
    (x : OpenRanks q) :
    ax (makeVisitors U q (v,w)) (makePath U (p,t)) x =
      ax (makeVisitors U q (v,default)) (makePath U (p,default)) x := by
  simp only [ax,testA,make_visitor,make_faces,front_state v p w t 0 (by decide)]
  <;> rfl

theorem front_B (v : FrontDraw U q) (p : FrontPath U) (w : RearDraw q) (t : RearPath)
    (x : OpenRanks q) :
    bx (makeVisitors U q (v,w)) (makePath U (p,t)) x =
      bx (makeVisitors U q (v,default)) (makePath U (p,default)) x := by
  simp only [bx,testB,make_visitor,make_faces,front_state v p w t 1 (by decide)]
  <;> rfl

def rankRow (v : FrontDraw U q) (p : FrontPath U) :=
  keptRanks (makeVisitors U q (v,default)) (makePath U (p,default))

theorem front_row (v : FrontDraw U q) (p : FrontPath U) (w : RearDraw q) (t : RearPath) :
    keptRanks (makeVisitors U q (v,w)) (makePath U (p,t)) = rankRow v p := by
  unfold rankRow keptRanks
  refine congrArg₂ convolution (funext fun i => ?_) (funext fun i => ?_)
  · simp only [frontFees,markA,front_A v p w t,front_state v p w t 0 (by decide)] <;> rfl
  · simp only [rearFees,markB,front_B v p w t,front_state v p w t 1 (by decide)] <;> rfl

end
end ShrincsGolfCandidate.CodeW.Paired.Line

-- 2026-12-18, Kasimir. The common suffix law is exactly
-- the second-power histogram for the active opening state.
namespace ShrincsGolfCandidate.CodeW.Paired.Line
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
attribute [local instance 10] Classical.propDecidable

variable {U q : ℕ}

def nextGroup (v : FrontDraw U q) (p : FrontPath U) :=
  Live.state (makeVisitors U q (v,default)) (makePath U (p,default)) 2

def squareRow (U q : ℕ) (s : Bool) (k : Live.Pop) (i : Fin 79) :=
  histogram 2 (finalAt U q 2 s (fun j => if j = i.val then 1 else 0)) 6 0 k

theorem suffix_evaluation (U : ℕ) (s : Bool) (k : State (Fin q)) (i : Fin 79) :
    umean RearPath (fun t => umean (RearDraw q) fun w => umean (LastTape q) fun r =>
      suffixSlot U s k i (completeTape q (t,w,r)).1 (completeTape q (t,w,r)).2) =
    squareRow U q s (Live.population k) i := by
  let G := fun z : (Fin 6 → Seen (Fin q)) × (Fin q → Stop) =>
    suffixSlot U s k i z.1 z.2
  have E : umean _ G = squareRow U q s (Live.population k) i := by
    rw [umean_prod]
    exact full_charge (k:=2) U (.inr rfl) s (fun j => if j = i.val then 1 else 0) k
  rw [← umean_equiv (completeTape q),umean_prod] at E
  refine Eq.trans ?_ E
  exact umean_congr fun t => (umean_prod (fun z : RearDraw q × LastTape q => G (completeTape q (t,z)))).symm

theorem averaged_suffix [NeZero U] (hu : Pair54.Lane.Route U)
    (v : FrontDraw U q) (p : FrontPath U) (i : Fin 79) :
    umean RearPath (fun t => umean (RearDraw q) fun w =>
      suffixWeight (makeVisitors U q (v,w)) (makePath U (p,t)) i) =
      squareRow U q (tag p.1.val) (Live.population (nextGroup v p)) i := by
  refine Eq.trans ?_ (suffix_evaluation U (tag p.1.val) (nextGroup v p) i)
  refine umean_congr fun t => umean_congr fun w => ?_
  rw [suffix_slot hu]
  exact umean_congr fun r => by
    rw [make_tail,front_state v p w t 2 le_rfl]
    rfl

theorem credit_average {A B : Type} [Fintype A] [Fintype B] (a u w : Fin 80 → ℚ)
    (b : A → B → Fin 79 → ℚ) :
    umean A (fun x => umean B fun y => lowerCredit a u w (b x y)) =
    lowerCredit a u w (fun j => umean A (fun x => umean B fun y => b x y j)) := by
  simp only [lowerCredit,umean_sum,umean_mul_left]

def frontCredit (a : Fin 80 → ℚ) (v : FrontDraw U q) (i j : FrontPath U) :=
  if rootClass i.1 j.1 = 4 then 0
  else lowerCredit a (rankRow v i) (rankRow v j)
    (squareRow U q (tag i.1.val) (Live.population (nextGroup v i)))

theorem front_credit [NeZero U] (hu : Pair54.Lane.Route U)
    (a : Fin 80 → ℚ) (v : FrontDraw U q) (i j : FrontPath U) :
    umean RearPath (fun t => umean (RearDraw q) fun w =>
      keptCredit a (makeVisitors U q (v,w)) (makePath U (i,t)) (makePath U (j,t))) =
      frontCredit a v i j := by
  have E (i : FrontPath U) (t : RearPath) : (makePath U (i,t)).1 = i.1 := rfl
  by_cases h : rootClass i.1 j.1 = 4
  · simp only [keptCredit,frontCredit,E,if_pos h,umean_const]
  simp only [keptCredit,frontCredit,E,if_neg h,front_row]
  let b := fun (t : RearPath) (w : RearDraw q) =>
    suffixWeight (makeVisitors U q (v,w)) (makePath U (i,t))
  refine (credit_average a (rankRow v i) (rankRow v j) b).trans ?_
  exact congrArg (lowerCredit a (rankRow v i) (rankRow v j)) (funext (averaged_suffix hu v i))

end
end ShrincsGolfCandidate.CodeW.Paired.Line

-- 2026-12-18, Kasimir. Only the two opening leaves and
-- visitor labels remain in the outer credit calculation.
namespace ShrincsGolfCandidate.CodeW.Paired.Line
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
attribute [local instance 10] Classical.propDecidable

variable {U q : ℕ}

def frontMean (q : ℕ) (a : Fin 80 → ℚ) (x y : Fin U) :=
  umean (Fin 16) fun l => umean (Fin 16) fun r =>
    umean (FrontDraw U q) fun v => frontCredit a v (x,l,r) (y,l,r)

theorem split_visitors (F : RearPath → Visitors U q → ℚ) :
    umean RearPath (fun t => umean (Visitors U q) (F t)) =
      umean (FrontDraw U q) (fun v => umean RearPath fun t => umean (RearDraw q)
        fun w => F t (makeVisitors U q (v,w))) := by
  conv_rhs => rw [commute]
  refine umean_congr fun t => ?_
  rw [← umean_equiv (makeVisitors U q),umean_prod]

theorem front_mean [NeZero U] (hu : Pair54.Lane.Route U)
    (a : Fin 80 → ℚ) (x y : Fin U) :
    rootAverage (q:=q) (keptCredit a) x y = frontMean q a x y := by
  unfold rootAverage frontMean Faces
  rw [umean_prod]
  refine umean_congr fun l => ?_
  rw [umean_prod]
  refine umean_congr fun r => ?_
  let F := fun (t : RearPath) (v : Visitors U q) =>
    keptCredit a v (makePath U ((x,l,r),t)) (makePath U ((y,l,r),t))
  refine (split_visitors F).trans ?_
  exact umean_congr fun v => front_credit hu a v (x,l,r) (y,l,r)

theorem front_lower [NeZero U] (hu : Pair54.Lane.Route U)
    (a : Fin 80 → ℚ) (f : ℕ → ℚ)
    (h : ∀ x y : Fin U, rootPair x y ≠ 0 → f (rootClass x y) ≤ frontMean q a x y) :
    rootCost U f ≤ keptBill (U:=U) (q:=q) a := by
  refine kept_lower a f fun x y hxy => ?_
  rw [front_mean hu]
  exact h x y hxy

end
end ShrincsGolfCandidate.CodeW.Paired.Line

-- 2026-12-18, Kasimir. Both opening score distributions are
-- conditional on the same visitor leaves. Only the ranks average
-- separately after those leaves have been fixed.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Opening
open Mean Pair54.Row Finset
open Live (population portion nextState fine initial)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
attribute [local instance 10] Classical.propDecidable

variable {U q : ℕ}

abbrev Roots (U q : ℕ) := Fin q → Fin U
abbrev Leaves (q : ℕ) := Fin q → Fin 16

def unpack (U q : ℕ) : Roots U q × Leaves q × Leaves q ≃ FrontDraw U q where
  toFun x i := (x.1 i,x.2.1 i,x.2.2 i)
  invFun v := (fun i => (v i).1,fun i => (v i).2.1,fun i => (v i).2.2)
  left_inv _ := rfl
  right_inv _ := rfl

def draw (i : Fin 16) (L : Leaves q) (x : OpenRanks q) : StartDraw q :=
  (i,fun t => (L t,x t))

def first (k : Live.State q) (i : Fin 16) (L : Leaves q) :=
  nextState 0 k (draw0 (draw i L default))

def second (k : Live.State q) (j : Fin 16) (M : Leaves q) :=
  nextState 1 k (draw1 (draw j M default))

def binAt (r : Fin 15) (k : Live.State q) (v : OpenRanks q → ℚ) (b : Fin 24) :=
  umean (OpenRanks q) fun x => if fine r (population k) (v x) = b.val then v x else 0

def firstFees (U : ℕ) (s : Bool) (k : Live.State q) (i : Fin 16) (L : Leaves q) :=
  binAt 0 k (fun x => portion U s 0 k (draw0 (draw i L x)))

def secondFees (U : ℕ) (s : Bool) (k : Live.State q) (j : Fin 16) (M : Leaves q) :=
  binAt 1 k (fun x => portion U s 1 k (draw1 (draw j M x)))

variable (V : Roots U q) (L M : Leaves q) (x : Fin U) (i j : Fin 16)

def sample : Visitors U q := makeVisitors U q (unpack U q (V,L,M),default)
def goal : Pth U := makePath U ((x,i,j),default)

theorem low_draw (r : OpenRanks q) :
    lowInput (sample V L M) (goal x i j) r = draw0 (draw i L r) := by
  simp only [lowInput,sample,goal,make_visitor,make_faces]
  rfl

theorem high_draw (r : OpenRanks q) :
    highInput (sample V L M) (goal x i j) r = draw1 (draw j M r) := by
  simp only [highInput,sample,goal,make_visitor,make_faces]
  rfl

theorem first_state (hu : Pair54.Lane.Route U) :
    Live.state (sample V L M) (goal x i j) 1 = first (initial (x,V)) i L := by
  rw [← low_step hu _ _ default,low_draw]
  rfl

theorem second_state (hu : Pair54.Lane.Route U) :
    Live.state (sample V L M) (goal x i j) 2 = second (first (initial (x,V)) i L) j M := by
  rw [← high_step hu _ _ default,high_draw,first_state V L M x i j hu]
  rfl

theorem rank_first :
    frontFees (sample V L M) (goal x i j) = firstFees U (tag x.val) (initial (x,V)) i L := by
  funext b
  refine umean_congr fun r => ?_
  rw [← low_mass,low_draw]
  rfl

theorem rank_second (hu : Pair54.Lane.Route U) :
    rearFees (sample V L M) (goal x i j) =
      secondFees U (tag x.val) (first (initial (x,V)) i L) j M := by
  funext b
  refine umean_congr fun r => ?_
  rw [← high_mass,high_draw,markB,first_state V L M x i j hu]
  rfl

def rankBoth (U : ℕ) (s : Bool) (k : Live.State q)
    (i j : Fin 16) (L M : Leaves q) :=
  convolution (firstFees U s k i L) (secondFees U s (first k i L) j M)

theorem aligned (hu : Pair54.Lane.Route U) :
    rankRow (unpack U q (V,L,M)) (x,i,j) =
      rankBoth U (tag x.val) (initial (x,V)) i j L M :=
  congrArg₂ convolution (rank_first V L M x i j) (rank_second V L M x i j hu)

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Opening

-- 2026-12-18, Kasimir. Evaluate a pair of opening means
-- by drawing the visitor roots before the two leaf columns.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Opening
open Mean Pair54.Row Finset
open Live (population portion nextState fine initial)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
attribute [local instance 10] Classical.propDecidable

variable {U q : ℕ}

def twoFees (U : ℕ) (s t : Bool) (a : Fin 80 → ℚ) (k h : Live.State q)
    (i j : Fin 16) (L M : Leaves q) :=
  lowerCredit a (rankBoth U s k i j L M) (rankBoth U t h i j L M)
    (squareRow U q s (population (second (first k i L) j M)))

def meanFees (U : ℕ) (s t : Bool) (a : Fin 80 → ℚ) (k h : Live.State q) :=
  umean (Fin 16) fun i => umean (Leaves q) fun L =>
    umean (Fin 16) fun j => umean (Leaves q) fun M => twoFees U s t a k h i j L M

theorem raw_two (hu : Pair54.Lane.Route U) (x y : Fin U) (h : rootClass x y ≠ 4)
    (V : Roots U q) (L M : Leaves q) (i j : Fin 16) (a : Fin 80 → ℚ) :
    frontCredit a (unpack U q (V,L,M)) (x,i,j) (y,i,j) =
      twoFees U (tag x.val) (tag y.val) a (initial (x,V)) (initial (y,V)) i j L M := by
  have E : nextGroup (unpack U q (V,L,M)) (x,i,j) =
      second (first (initial (x,V)) i L) j M := second_state V L M x i j hu
  rw [frontCredit,if_neg h,aligned V L M x i j hu,aligned V L M y i j hu,E]
  rfl

theorem draw_mean (F : Fin 16 → Fin 16 → FrontDraw U q → ℚ) :
    umean (Fin 16) (fun i => umean (Fin 16) fun j => umean (FrontDraw U q) (F i j)) =
      umean (Roots U q) fun V => umean (Fin 16) fun i => umean (Leaves q) fun L =>
        umean (Fin 16) fun j => umean (Leaves q) fun M => F i j (unpack U q (V,L,M)) := by
  conv_rhs => rw [commute]
  refine umean_congr fun i => ?_
  let G := fun j (V : Roots U q) (L : Leaves q) =>
    umean (Leaves q) fun M => F i j (unpack U q (V,L,M))
  calc
    _ = umean (Fin 16) fun j => umean (Roots U q) fun V => umean (Leaves q) (G j V) := by
      refine umean_congr fun j => ?_
      rw [← umean_equiv (unpack U q),umean_prod]
      exact umean_congr fun V => umean_prod (fun p : Leaves q × Leaves q => F i j (unpack U q (V,p)))
    _ = _ := by
      rw [commute]
      exact umean_congr fun V => commute (fun j => G j V)

theorem opening_mean (q : ℕ) (hu : Pair54.Lane.Route U)
    (x y : Fin U) (h : rootClass x y ≠ 4) (a : Fin 80 → ℚ) :
    frontMean q a x y = umean (Roots U q) fun V =>
      meanFees U (tag x.val) (tag y.val) a (initial (x,V)) (initial (y,V)) := by
  unfold frontMean
  rw [draw_mean (fun i j v => frontCredit a v (x,i,j) (y,i,j))]
  exact umean_congr fun V => umean_congr fun i => umean_congr fun L =>
    umean_congr fun j => umean_congr fun M => raw_two hu x y h V L M i j a

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Opening

-- 2026-12-18, Kasimir. The two ordered roots split one
-- visitor into four classes with counts 1, 1, U/2-2, U/2.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Opening
open Mean Pair54.Row Finset
open Live (population initial addClass)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

variable {U : ℕ}

def rootCode (x y v : Fin U) : Fin 4 :=
  if v = x then 0 else if v = y then 1 else if v.val % 2 = x.val % 2 then 2 else 3

def leftClass (c : Fin 4) : Fin 4 := if c = 1 then 2 else c
def rightClass (c : Fin 4) : Fin 4 := if c = 0 then 2 else if c = 1 then 0 else c

theorem pair_root {x y : Fin U} (h : rootPair x y ≠ 0) :
    x.val % 2 = y.val % 2 ∧ x ≠ y := by
  unfold rootPair at h
  split at h
  · assumption
  contradiction

theorem small_root (hu : U ≤ 32) {x y : Fin U} (h : rootPair x y ≠ 0) :
    rootClass x y ≠ 4 := by
  have E := (pair_root h).2
  have F : x.val % 32 ≠ y.val % 32 := by omega
  rw [rootClass,if_neg F]
  split_ifs <;> decide

theorem two_classes (hu : U ≤ 32) {x y : Fin U} (h : rootPair x y ≠ 0) (v : Fin U) :
    clsN 0 v.val x.val = leftClass (rootCode x y v) ∧
    clsN 0 v.val y.val = rightClass (rootCode x y v) := by
  have eq (z : Fin U) :
      clsN 0 v.val z.val = if v = z then 0 else if v.val % 2 = z.val % 2 then 2 else 3 := by
    simp only [clsN,mg,ml,show 0 < 2 by decide,if_true,Nat.mod_eq_of_lt
      (show v.val < 32 by omega),Nat.mod_eq_of_lt (show z.val < 32 by omega),Fin.ext_iff]
    split <;> simp_all
  rw [eq,eq]
  obtain ⟨E,N⟩ := pair_root h
  by_cases a : v = x
  · subst v
    simp [rootCode,leftClass,rightClass,N,E]
  by_cases b : v = y
  · subst v
    simp [rootCode,leftClass,rightClass,a,E]
  simp only [rootCode,if_neg a,if_neg b,E]
  split <;> decide

theorem parity (hu : U = 16 ∨ U = 32) (x : Fin U) :
    (∑ v : Fin U, if v.val % 2 = x.val % 2 then 1 else 0 : ℕ) = U/2 := by
  have z : x.val % 2 = 0 ∨ x.val % 2 = 1 := by omega
  rcases z with z|z <;> rw [z] <;> rcases hu with rfl|rfl <;> decide +kernel

theorem start_pair (hu : U = 16 ∨ U = 32) {x y : Fin U} (h : rootPair x y ≠ 0)
    (f : Fin 4 → ℚ) :
    umean (Fin U) (fun v => f (rootCode x y v)) =
      (f 0 + f 1 + ((↑(U/2) : ℚ)-2)*f 2 + ↑(U/2)*f 3)/U := by
  obtain ⟨E,N⟩ := pair_root h
  have P : ∑ v : Fin U, (if v.val % 2 = x.val % 2 then (1:ℚ) else 0) = ↑(U/2) := by
    exact_mod_cast parity hu x
  have A (v : Fin U) : f (rootCode x y v) =
      (if v = x then f 0 - f 2 else 0) + (if v = y then f 1 - f 2 else 0)
      + (if v.val % 2 = x.val % 2 then (1:ℚ) else 0) * (f 2 - f 3) + f 3 := by
    by_cases a : v = x
    · subst v
      simp only [rootCode,if_neg N,if_true]
      ring
    by_cases b : v = y
    · subst v
      simp only [rootCode,if_neg a,if_true,if_pos E.symm]
      ring
    simp only [rootCode,if_neg a,if_neg b]
    split <;> ring
  simp only [umean,A,sum_add_distrib,← sum_mul,P,sum_ite_eq',mem_univ,if_true,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  rcases hu with rfl|rfl <;> norm_num <;> ring

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Opening

-- 2026-12-18, Kasimir. Simultaneous translation of both
-- target leaves. Adapted from CodeWLiveOpen by PiHiker and
-- matejbester (#974) with the book and owner count explicit.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Opening
open Mean Pair54.Row Finset
open Live (population portion nextState fine initial origin bundle translateBatch)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
attribute [local instance 10] Classical.propDecidable

variable {U q : ℕ}

def shift (i : Fin 16) : Equiv.Perm (Leaves q) :=
  let f := fun (L : Leaves q) a =>
    (⟨(L a).val ^^^ i.val, Nat.xor_lt_two_pow (show (L a).val < 2^4 from (L a).isLt) i.isLt⟩ : Fin 16)
  have e : Function.Involutive f := by
    intro L
    funext a
    exact Fin.ext (by simp [f,Nat.xor_assoc])
  e.toPerm

theorem translated (U : ℕ) (s : Bool) {r : Fin 15} (hr : r.val < 14)
    (k : Live.State q) (l : Live.Branch r) (v : Live.Batch r q) :
    portion U s r k (bundle (origin r) (translateBatch hr l q v)) =
      portion U s r k (bundle l v) := by
  rw [Live.portion_rank U s hr,Live.portion_rank U s hr,
    Live.translate_children,Live.translate_threshold]

theorem first_shift (U : ℕ) (s : Bool) (k : Live.State q) (i : Fin 16) (L : Leaves q) :
    firstFees U s k 0 (shift i L) = firstFees U s k i L := by
  refine congrArg (binAt 0 k) (funext fun x => ?_)
  exact translated U s (r:=0) (by decide) k i fun a => (L a,0,x a)

theorem second_shift (U : ℕ) (s : Bool) (k : Live.State q) (j : Fin 16) (M : Leaves q) :
    secondFees U s k 0 (shift j M) = secondFees U s k j M := by
  refine congrArg (binAt 1 k) (funext fun x => ?_)
  exact translated U s (r:=1) (by decide) k j fun a => (M a,0,x a)

theorem low_zero (k : Live.State q) (i : Fin 16) (L : Leaves q) :
    first k 0 (shift i L) = first k i L := by
  funext a
  exact (Live.next_zero 0 (k a) i.val (L a).val).symm

theorem high_zero (k : Live.State q) (j : Fin 16) (M : Leaves q) :
    second k 0 (shift j M) = second k j M := by
  funext a
  exact (Live.next_zero 1 (k a) j.val (M a).val).symm

theorem fees_zero (U : ℕ) (s t : Bool) (a : Fin 80 → ℚ) (k h : Live.State q)
    (i j : Fin 16) (L M : Leaves q) :
    twoFees U s t a k h 0 0 (shift i L) (shift j M) = twoFees U s t a k h i j L M := by
  simp only [twoFees,rankBoth,first_shift,second_shift,low_zero,high_zero]

theorem mean_zero (U : ℕ) (s t : Bool) (a : Fin 80 → ℚ) (k h : Live.State q) :
    meanFees U s t a k h = umean (Leaves q) (fun L =>
      umean (Leaves q) fun M => twoFees U s t a k h 0 0 L M) := by
  unfold meanFees
  refine Eq.trans ?_ (umean_const (Fin 16) _)
  refine umean_congr fun i => ?_
  conv_lhs => rw [commute]
  refine Eq.trans ?_ (umean_const (Fin 16) _)
  refine umean_congr fun j => ?_
  conv_rhs => rw [← umean_equiv (shift i)]
  refine umean_congr fun L => ?_
  conv_rhs => rw [← umean_equiv (shift j)]
  exact umean_congr fun M => (fees_zero U s t a k h i j L M).symm

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Opening

-- 2026-12-18, Kasimir. Rank CDF for a fixed leaf column,
-- generalized from CodeWLiveOpen by PiHiker and matejbester
-- (#974) to an arbitrary opening alphabet and a scored test.
namespace Pair54.Row.Live.ScoredOpening
open ShrincsGolfCandidate.CodeW Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1500000
variable {q : ℕ} {r : Fin 15}

abbrev Marks (q : ℕ) (r : Fin 15) := Fin q → Slot r
abbrev Leaves (q : ℕ) (r : Fin 15) := Fin q → Branch r

theorem mean_all {A : Type} [Fintype A] [Nonempty A] (I : Finset (Fin q))
    (p : Fin q → A → Prop) [∀ i, DecidablePred (p i)] :
    umean (Fin q → A) (fun v => if ∀ i ∈ I, p i (v i) then (1:ℚ) else 0) =
    ∏ i ∈ I, umean A (fun x => if p i x then 1 else 0) := by
  classical
  let f (i : Fin q) (x : A) := if i ∈ I then (if p i x then (1:ℚ) else 0) else 1
  have E : umean (Fin q → A) (fun v => ∏ i, f i (v i)) = ∏ i, umean A (f i) := by
    unfold umean
    rw [prod_div_distrib, prod_univ_sum, Fintype.piFinset_univ, Fintype.card_fun,
      prod_const, card_univ]
    push_cast
    rfl
  have a (v : Fin q → A) : (∏ i, f i (v i)) = if ∀ i ∈ I, p i (v i) then 1 else 0 := by
    simp only [f,← prod_filter,filter_mem_eq_inter,univ_inter,prod_boole]
    split <;> rfl
  have b (i : Fin q) : umean A (f i) =
      if i ∈ I then umean A (fun x => if p i x then 1 else 0) else 1 := by
    by_cases h : i ∈ I <;> simp only [f,h,if_true,if_false,umean_const]
  simpa only [a,b,← prod_filter,filter_mem_eq_inter,univ_inter] using E

def full (κ : State q) (l : Branch r) (z : Leaves q r) : Finset ℕ := by
  classical
  exact (range (roundL r.val)).filter fun j =>
    ∀ x ∈ sibling l j, ∃ i, κ i ≤ 1 ∧ (z i).val = x

theorem mask_eq (κ : State q) (l : Branch r) (z : Leaves q r) (b : Marks q r) (C w : Grid) :
    (∀ j ∈ restricted C w (roundL r.val),
      ¬∀ x ∈ sibling l j, covers κ (fun i => (z i,b i)) x) ↔
    Disjoint (restricted C w (roundL r.val)) (full κ l z) := by
  classical
  rw [disjoint_left]
  exact ⟨fun h j hj h' => h j hj (mem_filter.mp h').2,
    fun h j hj h' => h hj (mem_filter.mpr ⟨(mem_filter.mp hj).1,h'⟩)⟩

open Classical in
theorem fit_count (U : ℕ) (s : Bool) (hr : r.val < 14) (l x : Branch r) (w : Grid) :
    umean (Slot r) (fun a => if fitsOwner U s l w (x,a) then 1 else 0) =
      (ownerWeight U s l x w : ℚ) / Fintype.card (Slot r) := by
  by_cases h : x.val ∈ forbidden U s l w <;>
    simp [umean,fits_prefix U s hr,ownerWeight,h,ranksBelow,sum_boole]

open Classical in
theorem fixed_cdf (U : ℕ) (s : Bool) (hr : r.val < 14) (κ : State q) (l : Branch r) (z : Leaves q r)
    (w : Grid) (a : ℚ) :
    umean (Marks q r) (fun b =>
      if ∀ j < roundL r.val, threshold U s κ l (fun i => (z i,b i)) j ≤ w j then a else 0) =
    if Disjoint (restricted (edge U s r) w (roundL r.val)) (full κ l z) then
      a * ∏ i ∈ layer κ 0, ((ownerWeight U s l (z i) w : ℚ) / Fintype.card (Slot r))
    else 0 := by
  let _ : NeZero (if r.val < 14 then 1 else 4) := ⟨by split <;> decide⟩
  let _ : NeZero (if r.val < 2 then 512 else 255) := ⟨by split <;> decide⟩
  simp only [threshold_cdf,mask_eq]
  split
  next h =>
    simp only [h,true_and]
    have e := mean_all (layer κ 0) (fun i a => fitsOwner U s l w (z i,a))
    simp only [fit_count U s hr] at e
    rw [← e,← umean_mul_left]
    apply umean_congr
    intro b
    simp only [layer,mem_filter,mem_univ,true_and,mul_ite,mul_one,mul_zero]
  next h => simp only [h,false_and,if_false,umean_const]

def rankSum (U : ℕ) (s : Bool) (κ : State q) (l : Branch r) (z : Leaves q r) (f : ℚ → ℚ) :=
  invert (edge U s r) (roundL r.val) fun v w =>
    if Disjoint (restricted (edge U s r) w (roundL r.val)) (full κ l z) then
      f (share U s r v) *
        ∏ i ∈ layer κ 0, ((ownerWeight U s l (z i) w : ℚ) / Fintype.card (Slot r))
    else 0

theorem rank_sum (U : ℕ) (s : Bool) (hr : r.val < 14) (κ : State q)
    (hit : ∃ i, κ i = 0) (l : Branch r) (z : Leaves q r) (f : ℚ → ℚ) :
    umean (Marks q r) (fun b => f (portion U s r κ (l,z,b))) =
      rankSum U s κ l z f := by
  classical
  let V := fun (b : Marks q r) i => (z i,b i)
  let H := fun (b : Marks q r) (v w : Grid) =>
    if ∀ j < roundL r.val, threshold U s κ l (V b) j ≤ w j then f (share U s r v) else 0
  have E (b : Marks q r) :
      f (portion U s r κ (l,z,b)) = invert (edge U s r) (roundL r.val) (H b) := by
    have e := invert_at (edge U s r) (threshold U s κ l (V b)) (roundL r.val)
      (fun j _ => threshold_le _ _ _ _ _ j) (fun v => f (share U s r v))
    rw [share_restrict] at e
    change f (portion U s r κ (bundle l (V b))) = _
    rw [portion_rank U s hr,if_pos ((live_iff κ l (V b)).mpr (.inl hit))]
    exact e.symm
  unfold rankSum
  rw [funext E,invert_mean]
  exact congrArg _ (funext fun v => funext fun w => fixed_cdf U s hr κ l z w _)

end
end Pair54.Row.Live.ScoredOpening

-- 2026-12-18, Kasimir. Apply the visitor CDF separately to
-- each slot and weight only the requested score.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Opening
open Mean Pair54.Row Finset
open Live (population portion nextState fine initial origin bundle)
open Live.ScoredOpening (rankSum Marks)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
attribute [local instance 10] Classical.propDecidable

variable {q : ℕ}

def makeSlots : OpenRanks q ≃ (Fin q → Fin 1 × Fin 512) :=
  Equiv.arrowCongr (Equiv.refl _) (single _)

def scoreFee (r : Fin 15) (k : Live.State q) (b : Fin 24) (x : ℚ) :=
  if fine r (population k) x = b.val then x else 0

def atOrigin (U : ℕ) (s : Bool) (r : Fin 15) (k : Live.State q)
    (L : Live.ScoredOpening.Leaves q r) (b : Fin 24) :=
  rankSum U s k (origin r) L (scoreFee r k b)

theorem low_origin (U : ℕ) (s : Bool) {k : Live.State q} (h : ∃ i, k i = 0)
    (L : Leaves q) : firstFees U s k 0 L = atOrigin U s 0 k L := by
  funext b
  let F := fun w : Marks q 0 => scoreFee 0 k b (portion U s 0 k (0,L,w))
  exact (umean_equiv makeSlots F).trans
    (Live.ScoredOpening.rank_sum U s (r:=0) (by decide) k h (origin 0) L _)

theorem high_origin (U : ℕ) (s : Bool) {k : Live.State q} (h : ∃ i, k i = 0)
    (M : Leaves q) : secondFees U s k 0 M = atOrigin U s 1 k M := by
  funext b
  let F := fun w : Marks q 1 => scoreFee 1 k b (portion U s 1 k (0,M,w))
  exact (umean_equiv makeSlots F).trans
    (Live.ScoredOpening.rank_sum U s (r:=1) (by decide) k h (origin 1) M _)

theorem both_origin (U : ℕ) (s : Bool) {k : Live.State q} (h : ∃ i, k i = 0)
    (L M : Leaves q) (e : ∃ i, first k 0 L i = 0) :
    rankBoth U s k 0 0 L M =
      convolution (atOrigin U s 0 k L) (atOrigin U s 1 (first k 0 L) M) := by
  rw [rankBoth,low_origin U s h,high_origin U s e]

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Opening

-- 2026-12-18, Kasimir. Group all direct visitors by first
-- divergent depth. Adapted from CodeWLiveOpen by PiHiker
-- and matejbester (#974) with arbitrary U and score payoff.
namespace Pair54.Row.Live.ScoredOpening
open ShrincsGolfCandidate.CodeW Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1500000
variable {q : ℕ} {r : Fin 15}

def depth (x : ℕ) : Fin 5 :=
  if 8 ≤ x then 0 else if 4 ≤ x then 1 else if 2 ≤ x then 2 else if 1 ≤ x then 3 else 4

def face (d : Fin 5) : ℕ := ![8,4,2,1,0] d

theorem length_four (hr : r.val < 2) : roundL r.val = 4 := by
  have : r.val = 0 ∨ r.val = 1 := by omega
  rcases this with h|h <;> rw [h] <;> rfl

def exemplar (hr : r.val < 2) (d : Fin 5) : Branch r :=
  ⟨face d,by
    rw [if_pos (by omega : r.val < 14),length_four hr]
    fin_cases d <;> decide⟩

theorem path_class {x : ℕ} (h : x < 16) (j : ℕ) :
    agr 4 j 0 x ↔ agr 4 j 0 (face (depth x)) := by
  have step : ∀ a : Fin 16, ∀ b : Fin 5,
      (0 / 2^b.val = a.val / 2^b.val ↔ 0 / 2^b.val = face (depth a.val) / 2^b.val) := by
    decide +kernel
  exact step ⟨x,h⟩ ⟨4-j,by omega⟩

theorem weight_class (U : ℕ) (s : Bool) (hr : r.val < 2) (x : Branch r) (w : Grid) :
    ownerWeight U s (origin r) x w =
    ownerWeight U s (origin r) (exemplar hr (depth x.val)) w := by
  have hx := branch_lt (by omega : r.val < 14) x
  conv at hx => rhs; rw [length_four hr]
  have hm : x.val ∈ forbidden U s (origin r) w ↔
      (exemplar hr (depth x.val)).val ∈ forbidden U s (origin r) w := by
    have hu := branch_lt (by omega : r.val < 14) (exemplar hr (depth x.val))
    conv at hu => rhs; rw [length_four hr]
    simp only [forbidden,mem_biUnion,sibling,mem_filter,mem_range,length_four hr,hx,hu,
      true_and,origin]
    exact exists_congr fun j => and_congr_right fun _ =>
      and_congr (path_class hx j) (not_congr (path_class hx (j+1)))
  have hp : prefixGrid U s (origin r) x w =
      prefixGrid U s (origin r) (exemplar hr (depth x.val)) w := by
    funext j
    simp only [prefixGrid,origin,length_four hr]
    exact if_congr (and_congr (path_class hx j) (path_class hx (j+1))) rfl rfl
  unfold ownerWeight
  exact if_congr hm rfl (congrArg _ hp)

abbrev Shape := Fin 5 → ℕ
def shape (κ : State q) (z : Leaves q r) : Shape :=
  fun d => ((layer κ 0).filter fun i => depth (z i).val = d).card

def price (U : ℕ) (s : Bool) (f : ℚ → ℚ) (hr : r.val < 2) (m : Finset ℕ) (n : Shape) :=
  invert (edge U s r) 4 fun v w =>
    if Disjoint (restricted (edge U s r) w 4) m then
      f (share U s r v) *
        ∏ d, ((ownerWeight U s (origin r) (exemplar hr d) w : ℚ) / 512) ^ n d
    else 0

theorem shape_price (U : ℕ) (s : Bool) (f : ℚ → ℚ) (hr : r.val < 2)
    (κ : State q) (z : Leaves q r) :
    rankSum U s κ (origin r) z f =
    price U s f hr (full κ (origin r) z) (shape κ z) := by
  rw [rankSum,price,length_four hr]
  congr 1
  funext v w
  refine if_congr Iff.rfl (congrArg (f (share U s r v) * ·) ?_) rfl
  have hcard : Fintype.card (Slot r) = 512 := by
    unfold Slot
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,if_pos hr,
      if_pos (by omega : r.val < 14)]
  rw [hcard,Nat.cast_ofNat,← prod_fiberwise (layer κ 0) (fun i => depth (z i).val)]
  apply prod_congr rfl
  intro d _
  unfold shape
  rw [← prod_const]
  apply prod_congr rfl
  intro i hi
  rw [weight_class U s hr,(mem_filter.mp hi).2]

end
end Pair54.Row.Live.ScoredOpening

-- 2026-12-18, Kasimir. At both exposed root labels every
-- opened sibling also has a direct visitor. Adapted from
-- CodeWLiveOpen by PiHiker and matejbester (#974).
namespace Pair54.Row.Live.ScoredOpening
open ShrincsGolfCandidate.CodeW Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1500000
variable {q : ℕ} {r : Fin 15}

theorem blocked (U : ℕ) (s : Bool) (hr : r.val < 2) (u : Branch r) (w : Grid) {j : ℕ}
    (hj : j ∈ restricted (edge U s r) w 4) (hx : u.val ∈ sibling (origin r) j) :
    ownerWeight U s (origin r) (exemplar hr (depth u.val)) w = 0 := by
  have bad : u.val ∈ forbidden U s (origin r) w := by
    unfold forbidden
    apply mem_biUnion.mpr
    exact ⟨j,by simpa only [length_four hr] using hj,hx⟩
  rw [← weight_class,ownerWeight,if_pos bad]

theorem first_mask (U : ℕ) (s : Bool) (f : ℚ → ℚ) (κ : State q) (z : Leaves q 0)
    (first_group : ∀ i, κ i ≤ 1 → κ i = 0) :
    rankSum U s κ (origin 0) z f =
      price U s f (r := 0) (by decide) ∅ (shape κ z) := by
  classical
  have he : price U s f (r := 0) (by decide) (full κ (origin 0) z) (shape κ z) =
      price U s f (r := 0) (by decide) ∅ (shape κ z) := by
    unfold price
    apply congrArg (invert (edge U s 0) 4)
    funext a w
    rw [if_pos (disjoint_empty_right _)]
    split
    · rfl
    next h =>
      obtain ⟨j,hj,hfull⟩ := not_disjoint_iff.mp h
      have j4 := mem_range.mp (mem_filter.mp hj).1
      have ne : ∀ i : Fin 4, (sibling (origin 0) i.val).Nonempty := by
        unfold sibling
        simp only [Finset.Nonempty,mem_filter,mem_range]
        intro i
        refine ⟨face i.castSucc,?_⟩
        fin_cases i <;> decide
      obtain ⟨x,hx⟩ := ne ⟨j,j4⟩
      obtain ⟨i,hi,ex⟩ := (mem_filter.mp hfull).2 x hx
      have zero := blocked U s (r := 0) (by decide) (z i) w hj (by rw [ex]; exact hx)
      have pos : shape κ z (depth (z i).val) ≠ 0 :=
        card_ne_zero.mpr ⟨i,mem_filter.mpr
          ⟨mem_filter.mpr ⟨mem_univ _,first_group i hi⟩,rfl⟩⟩
      symm
      apply mul_eq_zero_of_right
      exact prod_eq_zero (mem_univ (depth (z i).val)) (by simp only [zero,Nat.cast_zero,zero_div,zero_pow pos])
  exact (shape_price U s f (by decide) κ z).trans he

end
end Pair54.Row.Live.ScoredOpening

-- 2026-12-18, Kasimir. Only the joint occupancy and four
-- counts by depth survive leaf translation. Adapted from
-- CodeWLiveCollect by PiHiker and matejbester (#974).
namespace Pair54.Row.Live.ScoredOpening.Collect
open ShrincsGolfCandidate.CodeW Finset
open ShrincsGolfCandidate.CodeW.Paired.Line.Opening (leftClass rightClass)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1500000
variable {q : ℕ}

abbrev Start (q : ℕ) := Fin q → Fin 4
abbrev Visit := Fin 4 × Branch 0 × Branch 1
def columns (q : ℕ) : (Fin q → Visit) ≃ Start q × Leaves q 0 × Leaves q 1 :=
  (Equiv.arrowProdEquivProdArrow (Fin q) (fun _ => Fin 4)
    (fun _ => Branch 0 × Branch 1)).trans
    (Equiv.prodCongr (Equiv.refl _) (Equiv.arrowProdEquivProdArrow
      (Fin q) (fun _ => Branch 0) (fun _ => Branch 1)))

def child {r : Fin 15} (κ : State q) (z : Leaves q r) : State q :=
  fun i => Mean.nt r.val (κ i) 0 (z i).val

def left (v : Start q) := leftClass ∘ v
def right (v : Start q) := rightClass ∘ v

def finalPop (v : Start q) (z : Leaves q 0) (y : Leaves q 1) :=
  population (child (child (left v) z) y)

def shared (v : Start q) (z : Leaves q 0) (y : Leaves q 1) :=
  full (child (left v) z) (origin 1) y

abbrev Leaf := Fin 16
abbrev Seen := Leaf → ℕ
abbrev Frame := (Shape × Shape) × (Shape × Shape) × Seen × Pop


def unitAt {α : Type} [DecidableEq α] (i : α) : α → ℕ :=
  fun j => if i = j then 1 else 0

def arm (c : Fin 4) (x : Leaf) : Shape :=
  if c = 0 then unitAt (depth x.val) else 0

def visit (u : Fin 4) (z y : Leaf) : Frame :=
  let c := leftClass u
  let d := rightClass u
  let e := Mean.nt 0 c 0 z.val
  let f := Mean.nt 0 d 0 z.val
  ((arm c z, arm d z), (arm e y,arm f y),
    (if e ≤ 1 then unitAt y else 0), unitAt (Mean.nt 1 e 0 y.val))

def mask (o : Seen) :=
  (range 4).filter fun j => ∀ x ∈ sibling (origin 1) j, 0 < o (Fin.ofNat 16 x)

def asLeaf (x : Branch 1) : Leaf := x

def frame (v : Start q) (z : Leaves q 0) (y : Leaves q 1) : Frame :=
  ((shape (left v) z,shape (right v) z),
    (shape (child (left v) z) y,shape (child (right v) z) y),
    (fun x => ((group (child (left v) z)).filter fun i => asLeaf (y i) = x).card),
    finalPop v z y)

theorem arms {r : Fin 15} (κ : State q) (z : Leaves q r) (w : Fin q → Leaf)
    (hw : ∀ i, (w i).val = (z i).val) :
    (∑ i, arm (κ i) (w i)) = shape κ z := by
  funext d
  simp only [Finset.sum_apply,shape,layer,filter_filter,card_filter,arm,ite_apply,unitAt,
    Pi.zero_apply,hw,ite_and]

theorem frame_sum (x : Fin q → Visit) :
    (∑ i, visit (x i).1 (x i).2.1 (x i).2.2) =
      frame ((columns q x).1) ((columns q x).2.1) ((columns q x).2.2) := by
  let v := (columns q x).1
  let z := (columns q x).2.1
  let y := (columns q x).2.2
  simp only [Prod.fst_sum,Prod.snd_sum,frame,Prod.ext_iff]
  refine ⟨⟨arms (left v) z (fun i => (x i).2.1) (fun _ => rfl),
    arms (right v) z (fun i => (x i).2.1) (fun _ => rfl)⟩,
    ⟨arms (child (left v) z) y (fun i => (x i).2.2) (fun _ => rfl),
    arms (child (right v) z) y (fun i => (x i).2.2) (fun _ => rfl)⟩,?_,?_⟩
  · funext j
    change (∑ i, if child (left v) z i ≤ 1 then unitAt (asLeaf (y i)) else 0) j =
      ((group (child (left v) z)).filter fun i => asLeaf (y i) = j).card
    simp only [Finset.sum_apply,group,filter_filter,card_filter,ite_apply,unitAt,
      Pi.zero_apply,ite_and]
  · funext c
    change (∑ i, unitAt (child (child (left v) z) y i)) c = finalPop v z y c
    simp only [Finset.sum_apply,unitAt,finalPop,population,card_filter]

theorem seen_eq (v : Start q) (z : Leaves q 0) (y : Leaves q 1) :
    mask (frame v z y).2.2.1 = shared v z y := by
  classical
  unfold mask shared full
  apply filter_congr
  intro j _
  apply forall_congr'
  intro x
  apply forall_congr'
  intro hx
  have hx' : x < 16 := mem_range.mp (mem_filter.mp hx).1
  have eq : ∀ i, asLeaf (y i) = Fin.ofNat 16 x ↔ (y i).val = x := by
    intro i
    rw [Fin.ext_iff,Fin.val_ofNat,Nat.mod_eq_of_lt hx']
    rfl
  simp only [frame,card_pos,Finset.Nonempty,mem_filter,group,mem_univ,true_and,eq]

theorem seen_size (v : Start q) (z : Leaves q 0) (y : Leaves q 1) :
    ∑ i, (frame v z y).2.2.1 i = (group (child (left v) z)).card := by
  simp only [frame,card_filter]
  rw [sum_comm]
  simp

end
end Pair54.Row.Live.ScoredOpening.Collect

-- 2026-12-18, Kasimir. Both arms use the same second
-- occupancy mask. The four depth histograms determine the
-- remaining rank prices on every retained frame.
namespace Pair54.Row.Live.ScoredOpening.Collect
open ShrincsGolfCandidate.CodeW Finset
open ShrincsGolfCandidate.CodeW.Paired.Line.Opening (leftClass rightClass scoreFee)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2100000
variable {q : ℕ} {r : Fin 15}

def size (n : Shape) := ∑ d, n d

theorem size_shape (κ : State q) (z : Leaves q r) :
    size (shape κ z) = (layer κ 0).card := by
  simp only [size,shape,card_filter]
  rw [sum_comm]
  simp

theorem two_pop (κ : State q) : population κ 0 + population κ 1 = (group κ).card := by
  simp only [population,group,card_filter,← sum_add_distrib]
  exact sum_congr rfl fun i _ => by split_ifs <;> omega

theorem same_group (v : Start q) (z : Leaves q 0) :
    group (child (left v) z) = group (child (right v) z) := by
  have E : ∀ c : Fin 4, ∀ i : Fin 16,
      Mean.nt 0 (leftClass c) 0 i.val ≤ 1 ↔ Mean.nt 0 (rightClass c) 0 i.val ≤ 1 := by
    decide +kernel
  exact filter_congr fun j _ => E (v j) (z j)

theorem shared_right (v : Start q) (z : Leaves q 0) (y : Leaves q 1) :
    shared v z y = full (child (right v) z) (origin 1) y := by
  classical
  have E (i : Fin q) : child (left v) z i ≤ 1 ↔ child (right v) z i ≤ 1 := by
    simpa only [group,mem_filter,mem_univ,true_and] using
      (show i ∈ group (child (left v) z) ↔ i ∈ group (child (right v) z) by rw [same_group])
  simp only [shared,full,E]

def scored (b : Fin 24) (x : ℚ) := if min 23 (logScore x) = b.val then x else 0

theorem score_eq (hr : r.val < 2) {k : State q} (hk : (group k).card ≤ 7) (b : Fin 24) :
    scoreFee r k b = scored b := by
  have P := two_pop k
  have m : ¬population k 0 ≥ 8 := by omega
  have n : ¬population k 0 + population k 1 > (if r.val = 0 then 11 else 7) := by
    split <;> omega
  funext x
  by_cases e : x = 0
  · subst x
    simp [scoreFee,scored]
  simp only [scoreFee,scored,fine,e,m,n,show r.val ≠ 14 by omega,or_false,if_false]

theorem low_owner (v : Start q) (i : Fin q) : left v i ≤ 1 → left v i = 0 := by
  exact (by decide : ∀ c : Fin 4, leftClass c ≤ 1 → leftClass c = 0) (v i)

theorem high_owner (v : Start q) (i : Fin q) : right v i ≤ 1 → right v i = 0 := by
  exact (by decide : ∀ c : Fin 4, rightClass c ≤ 1 → rightClass c = 0) (v i)

theorem root_group (k : State q) (h : ∀ i, k i ≤ 1 → k i = 0) :
    group k = layer k 0 := by
  exact filter_congr fun i _ => ⟨h i,fun e => by rw [e]; decide⟩

end
end Pair54.Row.Live.ScoredOpening.Collect

-- 2026-12-18, Kasimir. Apply the tested price at each
-- opening to the additive statistics of a retained frame.
namespace Pair54.Row.Live.ScoredOpening.Collect
open ShrincsGolfCandidate.CodeW Finset
open ShrincsGolfCandidate.CodeW.Paired.Line (convolution lowerCredit squareRow)
open ShrincsGolfCandidate.CodeW.Paired.Line.Opening (rankBoth twoFees both_origin atOrigin)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2600000
variable {q : ℕ}

def armpay (U : ℕ) (s : Bool) (x y : Shape) (m : Finset ℕ) :=
  convolution
    (fun b => price U s (scored b) (r:=0) (by decide) ∅ x)
    (fun b => price U s (scored b) (r:=1) (by decide) m y)

def awarded (U q : ℕ) (s t : Bool) (a : Fin 80 → ℚ) (p : Frame) :=
  lowerCredit a
    (armpay U s p.1.1 p.2.1.1 (mask p.2.2.1))
    (armpay U t p.1.2 p.2.1.2 (mask p.2.2.1))
    (squareRow U q s p.2.2.2)

def retained (p : Frame) :=
  (0 < size p.1.1 ∧ size p.1.1 ≤ 7) ∧ (0 < size p.1.2 ∧ size p.1.2 ≤ 7) ∧
  0 < size p.2.1.1 ∧ 0 < size p.2.1.2 ∧ ∑ i, p.2.2.1 i ≤ 7

theorem arm_price (U : ℕ) (s : Bool) (k : State q) (z : Leaves q 0) (y : Leaves q 1)
    (root : ∀ i, k i ≤ 1 → k i = 0)
    (lo : 0 < (layer k 0).card ∧ (layer k 0).card ≤ 7)
    (hi : 0 < (layer (child k z) 0).card)
    (small : (group (child k z)).card ≤ 7) :
    rankBoth U s k 0 0 z y = armpay U s (shape k z) (shape (child k z) y)
      (full (child k z) (origin 1) y) := by
  have E {j : State q} (h : 0 < (layer j 0).card) : ∃ i, j i = 0 := by
    simpa only [layer,card_pos,Finset.Nonempty,mem_filter,mem_univ,true_and] using h
  have S : (group k).card ≤ 7 := by rw [root_group k root]; exact lo.2
  rw [both_origin U s (E lo.1) z y (E hi)]
  unfold armpay
  refine congrArg₂ convolution (funext fun b => ?_) (funext fun b => ?_)
  · rw [atOrigin,score_eq (by decide : (0:Fin 15).val < 2) S,first_mask U s _ k z root]
  change atOrigin U s 1 (child k z) y b = _
  rw [atOrigin,score_eq (by decide : (1:Fin 15).val < 2) small,
    shape_price U s _ (by decide : (1:Fin 15).val < 2)]

theorem price_frame (U : ℕ) (s t : Bool) (a : Fin 80 → ℚ)
    (v : Start q) (z : Leaves q 0) (y : Leaves q 1) (h : retained (frame v z y)) :
    twoFees U s t a (left v) (right v) 0 0 z y = awarded U q s t a (frame v z y) := by
  rw [retained,seen_size] at h
  simp only [frame,size_shape] at h
  obtain ⟨hl,hr,ll,rr,small⟩ := h
  have B := arm_price U t (right v) z y (high_owner v) hr rr
    (by rw [← same_group]; exact small)
  rw [← shared_right] at B
  have A := arm_price U s (left v) z y (low_owner v) hl ll small
  rw [awarded,seen_eq]
  exact congrArg₂ (fun l r => lowerCredit a l r (squareRow U q s (finalPop v z y))) A B

end
end Pair54.Row.Live.ScoredOpening.Collect

-- 2026-12-18, Kasimir. Restrict the opening credit to
-- retained frames and average the additive statistic.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Opening
open Mean Pair54.Row Finset
open Live (population initial)
open Live.ScoredOpening.Collect (Frame frame retained awarded left right visit)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
attribute [local instance 10] Classical.propDecidable

variable {U q : ℕ}

def selective (U q : ℕ) (s t : Bool) (a : Fin 80 → ℚ) (p : Frame) :=
  if retained p then awarded U q s t a p else 0

def individual (x y : Fin U) (v : Fin U × Fin 16 × Fin 16) :=
  visit (rootCode x y v.1) v.2.1 v.2.2

def summed (x y : Fin U) (v : FrontDraw U q) := ∑ i, individual x y (v i)

theorem measured (x y : Fin U) (V : Roots U q) (L M : Leaves q) :
    summed x y (unpack U q (V,L,M)) = frame (rootCode x y ∘ V) L M :=
  Live.ScoredOpening.Collect.frame_sum (fun i => (rootCode x y (V i),L i,M i))

theorem zero_prices (hu : U ≤ 32) {x y : Fin U} (h : rootPair x y ≠ 0)
    (V : Roots U q) (L M : Leaves q) (a : Fin 80 → ℚ) :
    twoFees U (tag x.val) (tag y.val) a (initial (x,V)) (initial (y,V)) 0 0 L M =
      twoFees U (tag x.val) (tag y.val) a (left (rootCode x y ∘ V)) (right (rootCode x y ∘ V))
        0 0 L M := by
  have E : initial (x,V) = left (rootCode x y ∘ V) :=
    funext fun i => (two_classes hu h (V i)).1
  have F : initial (y,V) = right (rootCode x y ∘ V) :=
    funext fun i => (two_classes hu h (V i)).2
  rw [E,F]

theorem sample_lower [NeZero U] (hu : U = 16 ∨ U = 32) {x y : Fin U} (h : rootPair x y ≠ 0)
    (V : Roots U q) (L M : Leaves q) (a : Fin 80 → ℚ) (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1) :
    selective U q (tag x.val) (tag y.val) a (summed x y (unpack U q (V,L,M))) ≤
      twoFees U (tag x.val) (tag y.val) a (initial (x,V)) (initial (y,V)) 0 0 L M := by
  have B : U ≤ 32 := by omega
  have R : Pair54.Lane.Route U := hu.imp_right Or.inl
  rw [measured,selective]
  split
  next e =>
    rw [zero_prices B h]
    exact le_of_eq (Live.ScoredOpening.Collect.price_frame _ _ _ a _ _ _ e).symm
  rw [← raw_two R x y (small_root B h),← front_credit R]
  exact umean_nonneg fun _ => umean_nonneg fun _ => kept_nn a ha _ _ _

theorem packed_lower [NeZero U] (hu : U = 16 ∨ U = 32) {x y : Fin U} (h : rootPair x y ≠ 0)
    (q : ℕ) (a : Fin 80 → ℚ) (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1) :
    umean (FrontDraw U q) (fun v =>
      selective U q (tag x.val) (tag y.val) a (summed x y v)) ≤ frontMean q a x y := by
  have B : U ≤ 32 := by omega
  have R : Pair54.Lane.Route U := hu.imp_right Or.inl
  rw [opening_mean q R x y (small_root B h),← umean_equiv (unpack U q),umean_prod]
  refine umean_mono fun V => ?_
  rw [umean_prod,mean_zero]
  exact umean_mono fun L => umean_mono fun M => sample_lower hu h V L M a ha

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Opening

-- 2026-12-18, Kasimir. Expand one visit in the shared
-- opening law. Adapted from CodeWLiveCollect by PiHiker
-- and matejbester (#974) with two route sizes.
namespace Pair54.Row.Live.ScoredOpening.Collect
open ShrincsGolfCandidate.CodeW Finset AddMonoidAlgebra
open ShrincsGolfCandidate.CodeW.Paired.Line (FrontPath FrontDraw rootPair frontMean)
open ShrincsGolfCandidate.CodeW.Paired.Line.Opening (summed individual rootCode leftClass rightClass
  pair_root parity selective packed_lower)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2300000
variable {n : ℕ}

abbrev Series := AddMonoidAlgebra ℚ Frame

def point (p : Frame) : Series := AddMonoidAlgebra.single p 1

def applyPrice (f : Frame → ℚ) : Series →+ ℚ :=
  liftNC (AddMonoidHom.id ℚ) (fun x => f x.toAdd)

theorem apply_point (f : Frame → ℚ) (p : Frame) : applyPrice f (point p) = f p := by
  rw [applyPrice,point,liftNC_single]
  exact one_mul _

def draw (x y : Fin n) : Series :=
  ∑ i : Fin n × Leaf × Leaf, point (individual x y i)

theorem power (x y : Fin n) (q : ℕ) :
    draw x y ^ q = ∑ v : FrontDraw n q, point (summed x y v) := by
  rw [show draw x y ^ q = ∏ _i : Fin q, draw x y by simp]
  unfold draw point summed
  rw [Fintype.prod_sum (κ := fun _ : Fin q => Fin n × Leaf × Leaf)]
  simp only [prod_single,prod_const_one]

theorem sum_price (x y : Fin n) (q : ℕ) (f : Frame → ℚ) :
    applyPrice f (draw x y ^ q) / (n*256:ℚ)^q =
      umean (FrontDraw n q) (fun v => f (summed x y v)) := by
  simp only [power,map_sum,apply_point,umean]
  congr 1
  simp only [FrontDraw,FrontPath,Fintype.card_fun,Fintype.card_prod,Fintype.card_fin,
    Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat]
  norm_num

theorem labels {R : Type} [CommRing R] (hu : n = 16 ∨ n = 32) {x y : Fin n}
    (h : rootPair x y ≠ 0) (g : Fin 4 → Fin 4 → R) :
    (∑ u : Fin n, g (leftClass (rootCode x y u)) (rightClass (rootCode x y u))) =
      g 0 2 + g 2 0 + ((↑(n/2)-2)*g 2 2 + ↑(n/2)*g 3 3) := by
  obtain ⟨E,N⟩ := pair_root h
  have P : ∑ v : Fin n, (if v.val % 2 = x.val % 2 then (1:R) else 0) = ↑(n/2) := by
    simpa only [Nat.cast_sum,apply_ite,Nat.cast_zero,Nat.cast_one] using
      congrArg (Nat.cast : ℕ → R) (parity hu x)
  let f := fun c => g (leftClass c) (rightClass c)
  have A (v : Fin n) : f (rootCode x y v) =
      (if v = x then f 0 - f 2 else 0) + (if v = y then f 1 - f 2 else 0)
      + (if v.val % 2 = x.val % 2 then (1:R) else 0) * (f 2 - f 3) + f 3 := by
    by_cases a : v = x
    · subst v
      simp only [rootCode,if_neg N,if_true]
      ring
    by_cases b : v = y
    · subst v
      simp only [rootCode,if_neg a,if_true,if_pos E.symm]
      ring
    simp only [rootCode,if_neg a,if_neg b]
    split <;> ring
  change (∑ u : Fin n, f (rootCode x y u)) =
    f 0 + f 1 + ((↑(n/2)-2)*f 2 + ↑(n/2)*f 3)
  simp only [A,sum_add_distrib,← sum_mul,P,sum_ite_eq',mem_univ,if_true,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  rcases hu with rfl|rfl <;> norm_num <;> ring

end
end Pair54.Row.Live.ScoredOpening.Collect

-- 2026-12-18, Kasimir. Group one visit under each of
-- the two eligible owner counts. Adapted from CodeWLiveCollect
-- by PiHiker and matejbester (#974).
namespace Pair54.Row.Live.ScoredOpening.Collect
open ShrincsGolfCandidate.CodeW Finset AddMonoidAlgebra
open ShrincsGolfCandidate.CodeW.Paired.Line (rootPair)
open ShrincsGolfCandidate.CodeW.Paired.Line.Opening (individual rootCode leftClass rightClass)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2600000
variable {n : ℕ}

theorem point_add (x y : Frame) : point (x+y) = point x * point y := by
  rw [point,point,point,single_mul_single,one_mul]

/-- Variables for first and second exact owners, occupancy and suffix classes. -/
def start (a b : Shape) := point ((a,b),0,0,0)
def nextArm (a b : Shape) := point (0,(a,b),0,0)
def leaf (i : Leaf) := point (0,0,unitAt i,0)
def endAt (i : Fin 4) := point (0,0,0,unitAt i)

def nextVisit (e f : Fin 4) (y : Leaf) : Series :=
  point (0,(arm e y,arm f y),if e ≤ 1 then unitAt y else 0,unitAt (Mean.nt 1 e 0 y.val))

def step (e f : Fin 4) := ∑ y : Leaf, nextVisit e f y

def row (c d : Fin 4) := ∑ z : Leaf,
  start (arm c z) (arm d z) * step (Mean.nt 0 c 0 z.val) (Mean.nt 0 d 0 z.val)

theorem visit_eq (u : Fin 4) (z y : Leaf) :
    point (visit u z y) =
      let c := leftClass u
      let d := rightClass u
      start (arm c z) (arm d z) * nextVisit (Mean.nt 0 c 0 z.val) (Mean.nt 0 d 0 z.val) y := by
  simp only [visit,start,nextVisit,← point_add,Prod.mk_add_mk,zero_add,add_zero]


theorem draw_eq (x y : Fin n) : draw x y = ∑ u : Fin n,
    row (leftClass (rootCode x y u)) (rightClass (rootCode x y u)) := by
  simp only [draw,individual,Fintype.sum_prod_type,visit_eq,row,step,mul_sum]

section
variable {R : Type} [CommRing R]

theorem sixteen (f : Leaf → R) :
    ∑ i, f i = f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 +
      (f 8 + (f 9 + (f 10 + (f 11 + (f 12 + (f 13 + (f 14 + f 15)))))))))))))) := by
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
  rfl

def side (A : Fin 5 → R) (hit low far : R) :=
  A 4 * hit + (2*A 0 + A 1) * low + (6*A 0 + 3*A 1 + 2*A 2 + A 3) * far

theorem owner (A : Fin 5 → R) (g : Fin 4 → Fin 4 → R) :
    (∑ z : Leaf, A (depth z.val) * g (Mean.nt 0 0 0 z.val) (Mean.nt 0 2 0 z.val)) =
    side A (g 0 1) (g 2 2) (g 3 3) := by
  rw [sixteen]
  change A 4 * g 0 1 + (A 3 * g 3 3 + (A 2 * g 3 3 + (A 2 * g 3 3 +
    (A 1 * g 2 2 + (A 1 * g 3 3 + (A 1 * g 3 3 + (A 1 * g 3 3 +
    (A 0 * g 2 2 + (A 0 * g 3 3 + (A 0 * g 3 3 + (A 0 * g 3 3 +
    (A 0 * g 2 2 + (A 0 * g 3 3 + (A 0 * g 3 3 + A 0 * g 3 3)))))))))))))) = _
  unfold side
  ring

theorem other (c d : R) (g : Fin 4 → Fin 4 → R) :
    c * (∑ z : Leaf, g (Mean.nt 0 2 0 z.val) (Mean.nt 0 2 0 z.val)) +
    d * (∑ z : Leaf, g (Mean.nt 0 3 0 z.val) (Mean.nt 0 3 0 z.val)) =
      c * g 1 1 + (3*c+4*d) * g 2 2 + (12*(c+d)) * g 3 3 := by
  rw [sixteen,sixteen]
  change c * (g 1 1 + (g 3 3 + (g 3 3 + (g 3 3 + (g 2 2 + (g 3 3 + (g 3 3 + (g 3 3 +
    (g 2 2 + (g 3 3 + (g 3 3 + (g 3 3 + (g 2 2 + (g 3 3 + (g 3 3 + g 3 3))))))))))))))) +
    d * (g 2 2 + (g 3 3 + (g 3 3 + (g 3 3 + (g 2 2 + (g 3 3 + (g 3 3 + (g 3 3 +
    (g 2 2 + (g 3 3 + (g 3 3 + (g 3 3 + (g 2 2 + (g 3 3 + (g 3 3 + g 3 3))))))))))))))) = _
  ring
end

theorem blank : point 0 = 1 := rfl
theorem start_zero : start 0 0 = 1 := blank
theorem next_zero : nextArm 0 0 = 1 := blank

def L (i : Fin 5) := start (unitAt i) 0
def R (i : Fin 5) := start 0 (unitAt i)
def U (i : Fin 5) := nextArm (unitAt i) 0
def V (i : Fin 5) := nextArm 0 (unitAt i)


def passive (n : ℕ) (g : Fin 4 → Fin 4 → Series) :=
  let c : Series := ↑(n/2)-2
  let d : Series := ↑(n/2)
  c*g 1 1 + (3*c+4*d)*g 2 2 + (12*(c+d))*g 3 3

theorem first (hu : n = 16 ∨ n = 32) {x y : Fin n} (h : rootPair x y ≠ 0) : draw x y =
    side L (step 0 1) (step 2 2) (step 3 3) +
    side R (step 1 0) (step 2 2) (step 3 3) + passive n step := by
  rw [draw_eq,labels hu h row,← owner L step,← owner R (fun i j => step j i)]
  unfold passive
  dsimp only
  rw [← other]
  simp [row,arm,L,R,start_zero]


end
end Pair54.Row.Live.ScoredOpening.Collect

-- 2026-12-18, Kasimir. Group one visit under each of
-- the two eligible owner counts. Adapted from CodeWLiveCollect
-- by PiHiker and matejbester (#974).
namespace Pair54.Row.Live.ScoredOpening.Collect
open ShrincsGolfCandidate.CodeW Finset AddMonoidAlgebra
open ShrincsGolfCandidate.CodeW.Paired.Line (rootPair)
open ShrincsGolfCandidate.CodeW.Paired.Line.Opening (individual rootCode leftClass rightClass)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2600000
variable {n : ℕ}

section
variable {A : Type} [CommRing A]

def openStep (B : Fin 5 → A) (Y : Leaf → A) (F : Fin 4 → A) :=
  B 4 * (Y 0 * F 0) + B 3 * (Y 1 * F 3) +
  B 2 * ((Y 2 + Y 3) * F 3) + B 1 * ((Y 4 + Y 5 + Y 6 + Y 7) * F 3) +
  B 0 * (Y 8 * F 2 + (Y 9 + Y 10 + Y 11 + Y 12 + Y 13 + Y 14 + Y 15) * F 3)

theorem opened (B : Fin 5 → A) (Y : Leaf → A) (F : Fin 4 → A) :
    (∑ y : Leaf, B (depth y.val) * (Y y * F (Mean.nt 1 0 0 y.val))) = openStep B Y F := by
  rw [sixteen]
  change B 4 * (Y 0 * F 0) + (B 3 * (Y 1 * F 3) + (B 2 * (Y 2 * F 3) +
    (B 2 * (Y 3 * F 3) + (B 1 * (Y 4 * F 3) + (B 1 * (Y 5 * F 3) +
    (B 1 * (Y 6 * F 3) + (B 1 * (Y 7 * F 3) + (B 0 * (Y 8 * F 2) +
    (B 0 * (Y 9 * F 3) + (B 0 * (Y 10 * F 3) + (B 0 * (Y 11 * F 3) +
    (B 0 * (Y 12 * F 3) + (B 0 * (Y 13 * F 3) + (B 0 * (Y 14 * F 3) +
    B 0 * (Y 15 * F 3))))))))))))))) = _
  unfold openStep
  ring

theorem outside (F : Fin 4 → A) (e : Fin 4) :
    (∑ y : Leaf, F (Mean.nt 1 e 0 y.val)) =
    F (Mean.nt 1 e 0 0) + F 2 + 14 * F 3 := by
  rw [sixteen]
  change F (Mean.nt 1 e 0 0) + (F 3 + (F 3 + (F 3 + (F 3 + (F 3 + (F 3 + (F 3 +
    (F 2 + (F 3 + (F 3 + (F 3 + (F 3 + (F 3 + (F 3 + F 3)))))))))))))) = _
  ring
end

theorem next_eq (e f : Fin 4) (y : Leaf) :
    nextVisit e f y = nextArm (arm e y) (arm f y) *
      ((if e ≤ 1 then leaf y else 1) * endAt (Mean.nt 1 e 0 y.val)) := by
  unfold nextVisit nextArm endAt leaf
  split <;> simp only [← blank,← point_add,Prod.mk_add_mk,zero_add,add_zero]

theorem same_hit (y : Leaf) : Mean.nt 1 1 0 y.val = Mean.nt 1 0 0 y.val := by
  unfold Mean.nt
  split <;> rfl

theorem second_left : step 0 1 = openStep U leaf endAt := by
  rw [← opened]
  simp [step,next_eq,arm,U]

theorem second_right : step 1 0 = openStep V leaf endAt := by
  rw [← opened]
  simp [step,next_eq,arm,V,same_hit]

theorem second_other : step 1 1 = openStep (fun _ => 1) leaf endAt := by
  rw [← opened]
  simp [step,next_eq,arm,same_hit,next_zero]

def low := endAt 1 + endAt 2 + 14 * endAt 3
def far := endAt 2 + endAt 2 + 14 * endAt 3

theorem second_low : step 2 2 = low := by
  rw [step]
  simp [next_eq,arm,next_zero,show ¬(2:Fin 4) ≤ 1 by decide,outside]
  rfl

theorem second_far : step 3 3 = far := by
  rw [step]
  simp [next_eq,arm,next_zero,show ¬(3:Fin 4) ≤ 1 by decide,outside]
  rfl

def leftSide := side L (openStep U leaf endAt) low far
def rightSide := side R (openStep V leaf endAt) low far

def background (n : ℕ) :=
  let c : Series := ↑(n/2)-2
  let d : Series := ↑(n/2)
  c*openStep (fun _ => 1) leaf endAt + (3*c+4*d)*low + (12*(c+d))*far

theorem grouped (hu : n = 16 ∨ n = 32) {x y : Fin n} (h : rootPair x y ≠ 0) :
    draw x y = leftSide + rightSide + background n := by
  rw [first hu h,passive,second_left,second_right,second_other,second_low,second_far]
  rfl

def weight (q i j : ℕ) := q.choose i * (q-i).choose j

def allocated (n q i j : ℕ) :=
  leftSide^i * rightSide^j * (background n)^(q-i-j)

theorem split_pow {A : Type} [CommRing A] (x y z : A) (q : ℕ) :
    (x+y+z)^q = ∑ i ∈ range (q+1), ∑ j ∈ range (q-i+1),
      (weight q i j : A) * (x^i * y^j * z^(q-i-j)) := by
  rw [add_assoc,add_pow]
  apply sum_congr rfl
  intro i _
  rw [add_pow,mul_sum,sum_mul]
  apply sum_congr rfl
  intro j _
  rw [weight,Nat.cast_mul]
  ring


end
end Pair54.Row.Live.ScoredOpening.Collect

-- 2026-12-18, Kasimir. Reduce each normalized opening
-- price to the same polynomial, including the two possible
-- orders of the mixed book pair.
namespace Pair54.Row.Live.ScoredOpening.Collect
open ShrincsGolfCandidate.CodeW Finset AddMonoidAlgebra
open ShrincsGolfCandidate.CodeW.Paired.Line (rootPair frontMean keptBill
  front_lower price16 price32 tag rootClass rootCost)
open ShrincsGolfCandidate.CodeW.Paired.Line.Opening (selective packed_lower pair_root)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2600000
variable {n : ℕ}

def natural (n q : ℕ) (s t : Bool) (a : Fin 80 → ℚ) :=
  applyPrice (selective n q s t a) ((leftSide + rightSide + background n)^q)

def normalized (n q : ℕ) (s t : Bool) (a : Fin 80 → ℚ) :=
  natural n q s t a / (n*256:ℚ)^q

theorem normalized_lower [NeZero n] (hu : n = 16 ∨ n = 32) {x y : Fin n} (h : rootPair x y ≠ 0)
    (q : ℕ) (a : Fin 80 → ℚ) (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1) :
    normalized n q (tag x.val) (tag y.val) a ≤ frontMean q a x y := by
  rw [normalized,natural,← grouped hu h,sum_price]
  exact packed_lower hu h q a ha

theorem scale (f : Frame → ℚ) (k : ℕ) (u : Series) :
    applyPrice f (k*u) = (k:ℚ) * applyPrice f u := by
  rw [← nsmul_eq_mul,map_nsmul,nsmul_eq_mul]

theorem split_natural (n q : ℕ) (s t : Bool) (a : Fin 80 → ℚ) :
    natural n q s t a = ∑ i ∈ range (q+1), ∑ j ∈ range (q-i+1),
      (weight q i j : ℚ) * applyPrice (selective n q s t a) (allocated n q i j) := by
  rw [natural, split_pow]
  simp only [map_sum,scale,allocated]

theorem price_small (q : ℕ) (a : Fin 80 → ℚ) (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1) (r m w : ℚ)
    (rr : r ≤ normalized 16 q false false a)
    (rs : m ≤ normalized 16 q false true a)
    (sr : m ≤ normalized 16 q true false a)
    (ss : w ≤ normalized 16 q true true a) :
    (20*r+30*m+6*w)/8 ≤ keptBill (U:=16) (q:=q) a := by
  let f := fun j : ℕ => if j = 0 then r else if j = 3 then w else m
  have P : rootCost 16 f = (20*r+30*m+6*w)/8 := price16 f rfl
  rw [← P]
  refine front_lower (.inl rfl) a f fun x y h => ?_
  have e : x.val % 32 ≠ y.val % 32 := by
    have := (pair_root h).2
    omega
  refine le_trans ?_ (normalized_lower (.inl rfl) h q a ha)
  rw [rootClass,if_neg e,if_pos rfl]
  cases tag x.val <;> cases tag y.val
  · exact rr
  · exact rs
  · exact sr
  · exact ss

theorem price_medium (q : ℕ) (a : Fin 80 → ℚ) (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1) (v : ℚ)
    (ww : ∀ s t : Bool, v ≤ normalized 32 q s t a) :
    15*v ≤ keptBill (U:=32) (q:=q) a := by
  rw [← price32 (fun _ => v)]
  refine front_lower (.inr (.inl rfl)) a _ fun x y h => ?_
  exact (ww _ _).trans (normalized_lower (.inr rfl) h q a ha)

end
end Pair54.Row.Live.ScoredOpening.Collect

-- 2026-12-18, Kasimir. Price the common occupancy mask
-- by inclusion and exclusion over the three smaller siblings.
-- Adapted from CodeWLiveCollect by PiHiker and matejbester (#974).
namespace Pair54.Row.Live.ScoredOpening.Collect
open ShrincsGolfCandidate.CodeW Finset AddMonoidAlgebra
open ShrincsGolfCandidate.CodeW.Paired.Line (lowerCredit squareRow)
open ShrincsGolfCandidate.CodeW.Paired.Line.Opening (selective)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2600000
variable {n : ℕ}

def one : Finset Leaf := {1}
def two : Finset Leaf := {2,3}
def four : Finset Leaf := {4,5,6,7}
def eight : Finset Leaf := {8,9,10,11,12,13,14,15}

def fullAt (o : Seen) (S : Finset Leaf) := decide (∀ i ∈ S, 0 < o i)

def bits (b c d : Bool) : Finset ℕ :=
  (if b then {3} else ∅) ∪ (if c then {2} else ∅) ∪ (if d then {1} else ∅)

theorem no_eight (o : Seen) (h : ∑ i, o i ≤ 7) : ¬∀ i ∈ eight, 0 < o i := by
  intro e
  have H := calc
    8 = ∑ _i ∈ eight, (1:ℕ) := by simp; decide
    _ ≤ ∑ i ∈ eight, o i := sum_le_sum fun i hi => e i hi
    _ ≤ ∑ i, o i := sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros; omega)
    _ ≤ 7 := h
  omega

theorem mask_bits (o : Seen) (h : ∑ i, o i ≤ 7) :
    mask o = bits (fullAt o one) (fullAt o two) (fullAt o four) := by
  have eq (j : ℕ) : j ∈ mask o ↔ j < 4 ∧
      fullAt o ((sibling (origin 1) j).image (Fin.ofNat 16)) = true := by
    simp [mask,fullAt]
  have e0 : (sibling (origin 1) 0).image (Fin.ofNat 16) = eight := by decide
  have e1 : (sibling (origin 1) 1).image (Fin.ofNat 16) = four := by decide
  have e2 : (sibling (origin 1) 2).image (Fin.ofNat 16) = two := by decide
  have e3 : (sibling (origin 1) 3).image (Fin.ofNat 16) = one := by decide
  have top : fullAt o eight = false := decide_eq_false (no_eight o h)
  have mem (j : ℕ) (b c d : Bool) : j ∈ bits b c d ↔
      (b = true ∧ j = 3) ∨ (c = true ∧ j = 2) ∨ (d = true ∧ j = 1) := by
    cases b <;> cases c <;> cases d <;> simp [bits]
  ext j
  rw [eq,mem]
  by_cases hj : j < 4
  · interval_cases j <;> simp [e0,e1,e2,e3,top]
  · omega

def miss (o : Seen) (S : Finset Leaf) : ℚ :=
  if ∀ i ∈ S, o i = 0 then 1 else 0

def sign (b : Bool) (n : ℕ) : ℚ :=
  if b then (-1)^n else (if n = 0 then 1 else 0) - (-1)^n

theorem positive_sum (o : Seen) (S : Finset Leaf) :
    ∑ t ∈ S.powerset, (-1:ℚ)^t.card * miss o t = if fullAt o S then 1 else 0 := by
  have e := prod_sub (fun _ : Leaf => (1:ℚ)) (fun i => if o i = 0 then 1 else 0) S
  have g : ∀ i, (1:ℚ) - (if o i = 0 then 1 else 0) = if 0 < o i then 1 else 0 := by
    intro i
    split_ifs <;> first | omega | norm_num
  simp only [g,prod_boole,prod_const_one,mul_one] at e
  simp only [miss,fullAt,decide_eq_true_eq]
  refine Eq.trans ?_ (e.symm.trans (by congr 1))
  apply sum_congr rfl
  intro t _
  congr 2

theorem indicator (o : Seen) (S : Finset Leaf) (b : Bool) :
    ∑ t ∈ S.powerset, sign b t.card * miss o t = if fullAt o S = b then 1 else 0 := by
  cases b
  · have e : ∑ t ∈ S.powerset, (if t.card = 0 then 1 else (0:ℚ)) * miss o t = 1 := by
      rw [sum_eq_single_of_mem ∅ (by simp)]
      · simp [miss]
      · intro t _ ht
        simp [ht]
    simp only [sign,Bool.false_eq_true,if_false,sub_mul,sum_sub_distrib,e,positive_sum]
    cases fullAt o S <;> norm_num
  · exact positive_sum o S

def zeroAt (o : Seen) : Seen := fun i => if i = 0 then ∑ x, o x else 0
def flatten (p : Frame) : Frame := (p.1,p.2.1,zeroAt p.2.2.1,p.2.2.2)

theorem flatten_add (p r : Frame) : flatten (p+r) = flatten p + flatten r := by
  simp only [flatten,Prod.fst_add,Prod.snd_add,Prod.mk_add_mk]
  congr 3
  funext i
  by_cases hi : i = 0 <;> simp [zeroAt,sum_add_distrib,hi]

def avoid (S : Finset Leaf) : Multiplicative Frame →* Series where
  toFun x := if ∀ i ∈ S, x.toAdd.2.2.1 i = 0 then point (flatten x.toAdd) else 0
  map_one' := by
    change (if ∀ i ∈ S, (0:Seen) i = 0 then point (flatten 0) else 0) = 1
    have e : flatten 0 = 0 := by simp [flatten]; funext; simp [zeroAt]
    simp [e,blank]
  map_mul' x y := by
    have eq : (x*y).toAdd = x.toAdd + y.toAdd := rfl
    simp only [eq,Prod.snd_add,Prod.fst_add,Pi.add_apply,
      Nat.add_eq_zero_iff,forall_and,flatten_add,point_add,ite_and]
    split_ifs <;> simp

def restrictTo (S : Finset Leaf) : Series →ₐ[ℚ] Series :=
  AddMonoidAlgebra.lift ℚ Series Frame (avoid S)

theorem project (S : Finset Leaf) (p : Frame) :
    restrictTo S (point p) = if ∀ i ∈ S, p.2.2.1 i = 0 then point (flatten p) else 0 := by
  rw [restrictTo,point,lift_single,one_smul]
  rfl

theorem avoided (S : Finset Leaf) (p : Frame) (f : Frame → ℚ) :
    applyPrice f (restrictTo S (point p)) = miss p.2.2.1 S * f (flatten p) := by
  rw [project,miss]
  split <;> simp [apply_point]

theorem miss_union (o : Seen) (S T : Finset Leaf) :
    miss o (S ∪ T) = miss o S * miss o T := by
  have e : (∀ i ∈ S ∪ T, o i = 0) ↔ (∀ i ∈ S, o i = 0) ∧ (∀ i ∈ T, o i = 0) := by
    simp [or_imp,forall_and]
  unfold miss
  rw [if_congr e rfl rfl]
  split_ifs <;> simp_all

def sieve (i j l : Bool) (f : Frame → ℚ) (x : Series) :=
  ∑ r ∈ one.powerset, ∑ s ∈ two.powerset, ∑ t ∈ four.powerset,
    sign i r.card * sign j s.card * sign l t.card *
      applyPrice f (restrictTo (r ∪ s ∪ t) x)

theorem sieve_point (i j l : Bool) (f : Frame → ℚ) (p : Frame) :
    sieve i j l f (point p) =
      (if fullAt p.2.2.1 one = i then 1 else 0) *
      (if fullAt p.2.2.1 two = j then 1 else 0) *
      (if fullAt p.2.2.1 four = l then 1 else 0) * f (flatten p) := by
  unfold sieve
  rw [← indicator,← indicator,← indicator]
  rw [sum_mul_sum,sum_mul]
  simp only [sum_mul]
  simp only [mul_sum,sum_mul]
  simp only [avoided,miss_union]
  refine sum_congr rfl fun r _ => sum_congr rfl fun s _ => sum_congr rfl fun t _ => ?_
  ring

def inverted (f : Finset ℕ → Frame → ℚ) (x : Series) :=
  ∑ i : Bool, ∑ j : Bool, ∑ l : Bool, sieve i j l (f (bits i j l)) x

theorem inverted_point (f : Finset ℕ → Frame → ℚ) (p : Frame) :
    inverted f (point p) =
      f (bits (fullAt p.2.2.1 one) (fullAt p.2.2.1 two) (fullAt p.2.2.1 four)) (flatten p) := by
  simp only [inverted,sieve_point,ite_mul,zero_mul,one_mul,sum_ite_irrel,
    sum_const_zero,sum_ite_eq,mem_univ,if_true]


end
end Pair54.Row.Live.ScoredOpening.Collect

-- 2026-12-18, Kasimir. Price the common occupancy mask
-- by inclusion and exclusion over the three smaller siblings.
-- Adapted from CodeWLiveCollect by PiHiker and matejbester (#974).
namespace Pair54.Row.Live.ScoredOpening.Collect
open ShrincsGolfCandidate.CodeW Finset AddMonoidAlgebra
open ShrincsGolfCandidate.CodeW.Paired.Line (lowerCredit squareRow)
open ShrincsGolfCandidate.CodeW.Paired.Line.Opening (selective)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2600000
variable {n : ℕ}

theorem unchanged (S : Finset Leaf) (p : Frame) (h : p.2.2.1 = 0) :
    restrictTo S (point p) = point p := by
  rw [project,if_pos (by simp [h])]
  have e : zeroAt p.2.2.1 = p.2.2.1 := by rw [h]; funext; simp [zeroAt]
  simp [flatten,e]

theorem projected_leaf (S : Finset Leaf) (y : Leaf) :
    restrictTo S (leaf y) = if y ∈ S then 0 else leaf 0 := by
  have E : zeroAt (unitAt y) = unitAt (0 : Leaf) := by
    funext j
    simp [zeroAt,unitAt,eq_comm]
  unfold leaf
  rw [project]
  by_cases h : y ∈ S
  · rw [if_pos h,if_neg]
    exact fun e => by simpa [unitAt] using e y h
  · rw [if_neg h,if_pos]
    · simp [flatten,E]
    · intro i hi
      exact if_neg (by rintro rfl; contradiction)

theorem projected_group {S T r : Finset Leaf} (hr : T ∩ S = r) :
    restrictTo S (∑ y ∈ T, leaf y) = ((T.card - r.card : ℕ) : Series) * leaf 0 := by
  have he : T \ S = T \ r := by rw [← hr]; ext; simp
  have sub : r ⊆ T := hr ▸ inter_subset_left
  rw [map_sum,← card_sdiff_of_subset sub,← he,← nsmul_eq_mul,← sum_const]
  rw [sdiff_eq_filter,sum_filter]
  exact sum_congr rfl fun i _ => by rw [projected_leaf,ite_not]

def smallStep (B : Fin 5 → Series) (r s t : ℕ) :=
  B 4 * (leaf 0 * endAt 0) + B 3 * (((1-r : ℕ) : Series) * leaf 0 * endAt 3) +
  B 2 * (((2-s : ℕ) : Series) * leaf 0 * endAt 3) +
  B 1 * (((4-t : ℕ) : Series) * leaf 0 * endAt 3) +
  B 0 * (leaf 0 * endAt 2 + (7 * leaf 0) * endAt 3)

theorem projected_step {r s t : Finset Leaf} (hr : r ⊆ one) (hs : s ⊆ two) (ht : t ⊆ four)
    (B : Fin 5 → Series) (h : ∀ i, restrictTo (r ∪ s ∪ t) (B i) = B i) :
    restrictTo (r ∪ s ∪ t) (openStep B leaf endAt) = smallStep B r.card s.card t.card := by
  let S := r ∪ s ∪ t
  have split : one ∩ S = r ∧ two ∩ S = s ∧ four ∩ S = t := by
    have d : Disjoint one two := by decide
    have e : Disjoint one four := by decide
    have g : Disjoint two four := by decide
    simp only [disjoint_left] at d e g
    refine ⟨?_,?_,?_⟩ <;> ext x <;> simp only [S,mem_union,mem_inter] <;> grind
  have outside (i : Leaf) (hi : i = 0 ∨ 8 ≤ i.val) : restrictTo S (leaf i) = leaf 0 := by
    rw [projected_leaf,if_neg]
    have sub : S ⊆ one ∪ two ∪ four := union_subset_union (union_subset_union hr hs) ht
    have E : ∀ i : Leaf, i = 0 ∨ 8 ≤ i.val → i ∉ one ∪ two ∪ four := by decide
    exact fun hin => E i hi (sub hin)
  have he (i : Fin 4) : restrictTo S (endAt i) = endAt i := unchanged S _ rfl
  have ho : restrictTo S (leaf 1) = ((1-r.card : ℕ) : Series) * leaf 0 := by
    simpa [one] using projected_group split.1
  have hw : restrictTo S (leaf 2 + leaf 3) = ((2-s.card : ℕ) : Series) * leaf 0 := by
    have eq : leaf 2 + leaf 3 = ∑ i ∈ two, leaf i := by simp [two]
    rw [eq]
    exact projected_group split.2.1
  have hf : restrictTo S (leaf 4 + leaf 5 + leaf 6 + leaf 7) =
      ((4-t.card : ℕ) : Series) * leaf 0 := by
    have eq : leaf 4 + leaf 5 + leaf 6 + leaf 7 = ∑ i ∈ four, leaf i := by
      simp [four,add_assoc]
    rw [eq]
    exact projected_group split.2.2
  have big : restrictTo S (leaf 9 + leaf 10 + leaf 11 + leaf 12 + leaf 13 + leaf 14 + leaf 15)
      = 7 * leaf 0 := by
    simp only [map_add,outside 9 (by decide),outside 10 (by decide),outside 11 (by decide),
      outside 12 (by decide),outside 13 (by decide),outside 14 (by decide),outside 15 (by decide)]
    ring
  change restrictTo S _ = _
  unfold openStep smallStep
  change ∀ i, restrictTo S (B i) = B i at h
  simp only [map_add] at hw hf big
  simp only [map_add,map_mul,h,he,outside 0 (by decide),outside 8 (by decide),ho,hw,hf,big]


def reduced (n q i j r s t : ℕ) :=
  let c : Series := ↑(n/2)-2
  let d : Series := ↑(n/2)
  side L (smallStep U r s t) low far ^ i *
  side R (smallStep V r s t) low far ^ j *
  (c*smallStep (fun _ => 1) r s t + (3*c+4*d)*low + (12*(c+d))*far) ^ (q-i-j)

theorem projected_allocated (n q i j : ℕ) {r s t : Finset Leaf}
    (hr : r ⊆ one) (hs : s ⊆ two) (ht : t ⊆ four) :
    restrictTo (r ∪ s ∪ t) (allocated n q i j) = reduced n q i j r.card s.card t.card := by
  let S := r ∪ s ∪ t
  have left (i : Fin 5) : restrictTo S (L i) = L i := unchanged S _ rfl
  have right (i : Fin 5) : restrictTo S (R i) = R i := unchanged S _ rfl
  have final (i : Fin 4) : restrictTo S (endAt i) = endAt i := unchanged S _ rfl
  have a : restrictTo S (openStep U leaf endAt) = smallStep U r.card s.card t.card :=
    projected_step hr hs ht U fun _ => unchanged S _ rfl
  have b : restrictTo S (openStep V leaf endAt) = smallStep V r.card s.card t.card :=
    projected_step hr hs ht V fun _ => unchanged S _ rfl
  have c : restrictTo S (openStep (fun _ => 1) leaf endAt) =
      smallStep (fun _ => 1) r.card s.card t.card :=
    projected_step hr hs ht _ fun _ => map_one _
  change restrictTo S _ = _
  simp only [allocated,leftSide,rightSide,background,reduced,side,low,far,map_pow,map_mul,map_add,
    map_ofNat,map_natCast,map_sub,left,right,final,a,b,c]


end
end Pair54.Row.Live.ScoredOpening.Collect

-- 2026-12-18, Kasimir. Contract the three mask dimensions
-- before enumerating the depth populations.
-- Adapted from CodeWLiveCollect by PiHiker and matejbester (#974).
namespace Pair54.Row.Live.ScoredOpening.Collect
open ShrincsGolfCandidate.CodeW Finset AddMonoidAlgebra
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2600000

def contract (i j l : Bool) (g : ℕ → ℕ → ℕ → ℚ) :=
  ∑ r ∈ range 2, (1:ℕ).choose r •
    ∑ s ∈ range 3, (2:ℕ).choose s •
      ∑ t ∈ range 5, (4:ℕ).choose t • (sign i r * sign j s * sign l t * g r s t)

theorem contract_eq (i j l : Bool) (g : ℕ → ℕ → ℕ → ℚ) :
    (∑ r ∈ one.powerset, ∑ s ∈ two.powerset, ∑ t ∈ four.powerset,
      sign i r.card * sign j s.card * sign l t.card * g r.card s.card t.card) =
      contract i j l g := by
  let F (r s t : ℕ) := sign i r * sign j s * sign l t * g r s t
  rw [sum_powerset_apply_card (x := one)
    (fun r => ∑ s ∈ two.powerset, ∑ t ∈ four.powerset, F r s.card t.card),
    show one.card = 1 by decide,contract]
  apply sum_congr rfl
  intro r _
  rw [sum_powerset_apply_card (x := two) (fun s => ∑ t ∈ four.powerset, F r s t.card),
    show two.card = 2 by decide]
  apply congrArg (_ • ·)
  apply sum_congr rfl
  intro s _
  rw [sum_powerset_apply_card (x := four) (F r s),show four.card = 4 by decide]

theorem contracted (i j l : Bool) (f : Frame → ℚ) (n q x y : ℕ) :
    sieve i j l f (allocated n q x y) =
      contract i j l (fun r s t => applyPrice f (reduced n q x y r s t)) := by
  rw [← contract_eq,sieve]
  refine sum_congr rfl fun r hr => sum_congr rfl fun s hs => sum_congr rfl fun t ht => ?_
  rw [projected_allocated _ _ _ _ (mem_powerset.mp hr) (mem_powerset.mp hs) (mem_powerset.mp ht)]

def ways (n a b c d : ℕ) :=
  weight n a b * weight (n-a-b) c d

def enumerate (n : ℕ) {A : Type} [CommRing A] (g : Shape → A) :=
  ∑ a ∈ range (n+1), ∑ b ∈ range (n-a+1),
  ∑ c ∈ range (n-a-b+1), ∑ d ∈ range (n-a-b-c+1),
    (ways n a b c d : A) * g ![n-a-b-c-d,d,c,b,a]

def monomial {A : Type} [CommRing A] (B : Fin 5 → A) (v : Shape) :=
  B 4 ^ v 4 * B 3 ^ v 3 * B 2 ^ v 2 * B 1 ^ v 1 * B 0 ^ v 0

theorem five_pow {A : Type} [CommRing A] (B : Fin 5 → A) (n : ℕ) :
    (B 4 + B 3 + B 2 + B 1 + B 0)^n = enumerate n (monomial B) := by
  rw [show B 4 + B 3 + B 2 + B 1 + B 0 = B 4 + B 3 + (B 2 + B 1 + B 0) by ring,
    split_pow,enumerate]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  rw [split_pow]
  simp only [mul_sum]
  refine sum_congr rfl fun c _ => sum_congr rfl fun d _ => ?_
  rw [ways,Nat.cast_mul]
  change _ = _ * (B 4^a * B 3^b * B 2^c * B 1^d * B 0^(n-a-b-c-d))
  ring

def choices (r s t : ℕ) (v : Shape) :=
  (1-r)^v 3 * (2-s)^v 2 * (4-t)^v 1

def basis (B : Fin 5 → Series) : Fin 5 → Series :=
  ![B 0 * (leaf 0 * endAt 2 + 7 * leaf 0 * endAt 3), B 1 * (leaf 0 * endAt 3),
    B 2 * (leaf 0 * endAt 3), B 3 * (leaf 0 * endAt 3), B 4 * (leaf 0 * endAt 0)]

def scaled (B : Fin 5 → Series) (r s t : ℕ) : Fin 5 → Series :=
  ![B 0,((4-t : ℕ):Series)*B 1,((2-s : ℕ):Series)*B 2,((1-r : ℕ):Series)*B 3,B 4]

theorem scaled_eq (B : Fin 5 → Series) (v : Shape) (r s t : ℕ) :
    monomial (scaled B r s t) v = (choices r s t v : Series) * monomial B v := by
  simp only [monomial,choices,Nat.cast_mul,Nat.cast_pow]
  change B 4 ^ v 4 * (((1-r : ℕ):Series)*B 3) ^ v 3 *
    (((2-s : ℕ):Series)*B 2) ^ v 2 * (((4-t : ℕ):Series)*B 1) ^ v 1 * B 0 ^ v 0 = _
  simp only [mul_pow]
  ring

theorem small_power (B : Fin 5 → Series) (n r s t : ℕ) :
    smallStep B r s t ^ n =
      enumerate n (fun v => (choices r s t v : Series) * monomial (basis B) v) := by
  simp_rw [← scaled_eq,← five_pow]
  apply congrArg (· ^ n)
  change _ = B 4 * (leaf 0 * endAt 0) + ((1-r : ℕ):Series)*(B 3 * (leaf 0 * endAt 3)) +
    ((2-s : ℕ):Series)*(B 2 * (leaf 0 * endAt 3)) + ((4-t : ℕ):Series)*(B 1 * (leaf 0 * endAt 3)) +
    B 0 * (leaf 0 * endAt 2 + 7 * leaf 0 * endAt 3)
  unfold smallStep
  ring

theorem choices_add (r s t : ℕ) (v w : Shape) :
    choices r s t (v+w) = choices r s t v * choices r s t w := by
  simp only [choices,Pi.add_apply,pow_add]
  ring

def openings (n hits : ℕ) (b : Bool) : ℚ :=
  ∑ i ∈ range (n+1), (n.choose i : ℚ) * sign b i * ((n-i : ℕ):ℚ)^hits

def sharedWeight (i j l : Bool) (v : Shape) :=
  openings 1 (v 3) i * openings 2 (v 2) j * openings 4 (v 1) l

theorem contract_choices (i j l : Bool) (v : Shape) (x : ℚ) :
    contract i j l (fun r s t => (choices r s t v : ℚ) * x) = sharedWeight i j l v * x := by
  unfold contract choices sharedWeight openings
  simp only [nsmul_eq_mul,Nat.cast_mul,Nat.cast_pow]
  rw [sum_mul_sum,sum_mul]
  simp only [sum_mul]
  simp only [mul_sum,sum_mul]
  refine sum_congr rfl fun r _ => sum_congr rfl fun s _ => sum_congr rfl fun t _ => ?_
  ring

theorem shared_shapes (i j l : Bool) (f : Frame → ℚ) (x : Series)
    (A B C : Fin 5 → Series) (u v w : Shape) :
    contract i j l (fun r s t => applyPrice f
      (x * ((choices r s t u : Series) * monomial A u) *
           ((choices r s t v : Series) * monomial B v) *
           ((choices r s t w : Series) * monomial C w))) =
      sharedWeight i j l (u+v+w) * applyPrice f (x * monomial A u * monomial B v * monomial C w) := by
  rw [← contract_choices]
  apply congrArg (contract i j l)
  funext r s t
  rw [← nsmul_eq_mul (choices r s t (u+v+w)),← map_nsmul,nsmul_eq_mul]
  apply congrArg (applyPrice f)
  rw [choices_add,choices_add,Nat.cast_mul,Nat.cast_mul]
  ring



end
end Pair54.Row.Live.ScoredOpening.Collect

-- 2026-12-18, Kasimir. Contract the three mask dimensions
-- before enumerating the depth populations.
-- Adapted from CodeWLiveCollect by PiHiker and matejbester (#974).
namespace Pair54.Row.Live.ScoredOpening.Collect
open ShrincsGolfCandidate.CodeW Finset AddMonoidAlgebra
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2600000

theorem enumerate_right (n : ℕ) (g : Shape → Series) (x : Series) :
    enumerate n g * x = enumerate n (fun v => g v * x) := by
  simp only [enumerate,sum_mul,mul_assoc]

theorem enumerate_left (n : ℕ) (g : Shape → Series) (x : Series) :
    x * enumerate n g = enumerate n (fun v => x * g v) := by
  rw [mul_comm,enumerate_right]
  exact congrArg (enumerate n) (funext fun _ => mul_comm _ _)

abbrev Family := ℕ → ℕ → ℕ → Series
def scan (i j l : Bool) (f : Frame → ℚ) : Family →+ ℚ where
  toFun g := contract i j l fun r s t => applyPrice f (g r s t)
  map_zero' := by simp [contract]
  map_add' x y := by
    simp only [Pi.add_apply,contract,map_add,mul_add,smul_add,sum_add_distrib]

theorem scan_sum (i j l : Bool) (f : Frame → ℚ) (n : ℕ) (g : ℕ → Family) :
    scan i j l f (fun r s t => ∑ a ∈ range n, g a r s t) =
      ∑ a ∈ range n, scan i j l f (g a) := by
  rw [← map_sum]
  apply congrArg (scan i j l f)
  funext r s t
  simp only [Finset.sum_apply]

theorem scan_shapes (i j l : Bool) (f : Frame → ℚ) (n : ℕ) (g : Shape → Family) :
    scan i j l f (fun r s t => enumerate n (fun v => g v r s t)) =
      enumerate n (fun v => scan i j l f (g v)) := by
  unfold enumerate
  rw [scan_sum i j l f _ (fun a r s t => ∑ b ∈ range (n-a+1),
     ∑ c ∈ range (n-a-b+1), ∑ d ∈ range (n-a-b-c+1),
      (ways n a b c d : Series) * g ![n-a-b-c-d,d,c,b,a] r s t)]
  apply sum_congr rfl
  intro a _
  rw [scan_sum i j l f _ (fun b r s t => ∑ c ∈ range (n-a-b+1), ∑ d ∈ range (n-a-b-c+1),
      (ways n a b c d : Series) * g ![n-a-b-c-d,d,c,b,a] r s t)]
  apply sum_congr rfl
  intro b _
  rw [scan_sum i j l f _ (fun c r s t => ∑ d ∈ range (n-a-b-c+1),
      (ways n a b c d : Series) * g ![n-a-b-c-d,d,c,b,a] r s t)]
  apply sum_congr rfl
  intro c _
  rw [scan_sum i j l f _ (fun d r s t =>
      (ways n a b c d : Series) * g ![n-a-b-c-d,d,c,b,a] r s t)]
  apply sum_congr rfl
  intro d _
  rw [← nsmul_eq_mul,← map_nsmul]
  apply congrArg (scan i j l f)
  funext r s t
  simp only [Pi.smul_apply,nsmul_eq_mul]

theorem joint_shapes (i j l : Bool) (f : Frame → ℚ) (x : Series) (a b c : ℕ) :
    contract i j l (fun r s t => applyPrice f
      (x * smallStep U r s t ^ a * smallStep V r s t ^ b *
       smallStep (fun _ => 1) r s t ^ c)) =
    enumerate a fun u => enumerate b fun v => enumerate c fun w =>
      sharedWeight i j l (u+v+w) * applyPrice f
        (x * monomial (basis U) u * monomial (basis V) v * monomial (basis (fun _ => 1)) w) := by
  let G (B : Fin 5 → Series) (u : Shape) (r s t : ℕ) :=
    (choices r s t u : Series) * monomial (basis B) u
  change scan i j l f (fun r s t => x * smallStep U r s t ^ a *
    smallStep V r s t ^ b * smallStep (fun _ => 1) r s t ^ c) = _
  simp only [small_power U,enumerate_left,enumerate_right]
  simp only [small_power V,enumerate_left,enumerate_right]
  simp only [small_power,enumerate_left]
  rw [scan_shapes i j l f a (fun u r s t => enumerate b fun v => enumerate c fun w =>
    x * G U u r s t * G V v r s t * G (fun _ => 1) w r s t)]
  apply congrArg (enumerate a)
  funext u
  rw [scan_shapes i j l f b (fun v r s t => enumerate c fun w =>
    x * G U u r s t * G V v r s t * G (fun _ => 1) w r s t)]
  apply congrArg (enumerate b)
  funext v
  rw [scan_shapes i j l f c (fun w r s t =>
    x * G U u r s t * G V v r s t * G (fun _ => 1) w r s t)]
  apply congrArg (enumerate c)
  funext w
  exact shared_shapes i j l f x (basis U) (basis V) (basis (fun _ => 1)) u v w

end
end Pair54.Row.Live.ScoredOpening.Collect

-- 2026-12-18, Kasimir. Apply the common-mask expansion
-- linearly to a scored pair. Adapted from CodeWLiveCollect
-- by PiHiker and matejbester (#974).
namespace Pair54.Row.Live.ScoredOpening.Collect
open ShrincsGolfCandidate.CodeW Finset AddMonoidAlgebra
open ShrincsGolfCandidate.CodeW.Paired.Line (lowerCredit squareRow)
open ShrincsGolfCandidate.CodeW.Paired.Line.Opening (selective)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2600000
attribute [local instance 10] Classical.propDecidable

def fixed (n q : ℕ) (s t : Bool) (a : Fin 80 → ℚ) (m : Finset ℕ) (p : Frame) :=
  if retained p then lowerCredit a
    (armpay n s p.1.1 p.2.1.1 m)
    (armpay n t p.1.2 p.2.1.2 m)
    (squareRow n q s p.2.2.2)
  else 0

theorem fixed_point (n q : ℕ) (s t : Bool) (a : Fin 80 → ℚ) (p : Frame) :
    applyPrice (selective n q s t a) (point p) = inverted (fixed n q s t a) (point p) := by
  rw [apply_point,inverted_point]
  have ok : retained (flatten p) ↔ retained p := by simp [retained,flatten,zeroAt]
  unfold selective fixed
  by_cases H : retained p
  · rw [if_pos H,if_pos (ok.mpr H),awarded]
    simp only [mask_bits _ H.2.2.2.2]
    rfl
  · rw [if_neg H,if_neg (mt ok.mp H)]

theorem rational_scale (f : Frame → ℚ) (r : ℚ) (x : Series) :
    applyPrice f (r • x) = r * applyPrice f x := by
  rw [map_rat_smul,smul_eq_mul]

theorem inversion (n q : ℕ) (s t : Bool) (a : Fin 80 → ℚ) (x : Series) :
    applyPrice (selective n q s t a) x = inverted (fixed n q s t a) x := by
  induction x using AddMonoidAlgebra.induction_on with
  | of p => exact fixed_point _ _ _ _ _ p
  | add u v hu hv =>
    rw [map_add,hu,hv]
    simp only [inverted,sieve,map_add,mul_add,sum_add_distrib]
  | smul r u hu =>
    rw [rational_scale,hu]
    simp only [inverted,sieve,map_smul,rational_scale,mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun l _ =>
      sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun z _ => ?_
    exact mul_left_comm _ _ _

end
end Pair54.Row.Live.ScoredOpening.Collect

-- 2026-12-18, Kasimir. One contract counts all masks of
-- a specified type, under the exact root multiplicities.
namespace Pair54.Row.Live.ScoredOpening.Collect
open ShrincsGolfCandidate.CodeW Finset AddMonoidAlgebra
open ShrincsGolfCandidate.CodeW.Paired.Line.Opening (selective)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2600000

def invoice (n q : ℕ) (s t : Bool) (a : Fin 80 → ℚ) (x y : ℕ) :=
  ∑ i : Bool, ∑ j : Bool, ∑ l : Bool, contract i j l fun u v w =>
    applyPrice (fixed n q s t a (bits i j l)) (reduced n q x y u v w)

theorem invoice_price (n q : ℕ) (s t : Bool) (a : Fin 80 → ℚ) (x y : ℕ) :
    applyPrice (selective n q s t a) (allocated n q x y) = invoice n q s t a x y := by
  rw [inversion]
  simp only [inverted,contracted,invoice]

theorem normalized_invoice (n q : ℕ) (s t : Bool) (a : Fin 80 → ℚ) :
    normalized n q s t a =
      (∑ x ∈ range (q+1), ∑ y ∈ range (q-x+1),
        (weight q x y : ℚ) * invoice n q s t a x y) / (n*256:ℚ)^q := by
  rw [normalized,split_natural]
  simp only [invoice_price]

end
end Pair54.Row.Live.ScoredOpening.Collect

-- 2026-12-18, Kasimir. Expand the two route-specific
-- opening polynomials. Adapted from CodeWLiveTerms by PiHiker
-- and matejbester (#974) with scored continuations left symbolic.
namespace Pair54.Row.Live.ScoredOpening.Collect.Terms
open Finset AddMonoidAlgebra
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2600000

theorem size_eq (v : Shape) : size v = v 4 + v 3 + v 2 + v 1 + v 0 := by
  rw [size,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,
    Fin.sum_univ_one]
  change v 0 + (v 1 + (v 2 + (v 3 + v 4))) = _
  omega

theorem enum_congr {A : Type} [CommRing A] (n : ℕ) {f g : Shape → A}
    (e : ∀ v, size v = n → f v = g v) : enumerate n f = enumerate n g := by
  refine sum_congr rfl fun a ha => sum_congr rfl fun b hb => sum_congr rfl fun c hc =>
    sum_congr rfl fun d hd => congrArg (_ * ·) (e _ ?_)
  rw [size_eq]
  change a + b + c + d + (n-a-b-c-d) = n
  simp only [mem_range] at *
  omega

theorem lift_mark (f : Shape → Frame) (hf : ∀ u v, f (u+v) = f u + f v) (hz : f 0 = 0)
    (v : Shape) : monomial (fun i => point (f (unitAt i))) v = point (f v) := by
  have pow (i : Fin 5) (m : ℕ) : point (f (unitAt i))^m = point (f (m • unitAt i)) := by
    induction m with
    | zero => rw [pow_zero,zero_smul,hz,blank]
    | succ m ih => rw [pow_succ,ih,succ_nsmul,hf,point_add]
  simp only [monomial,pow,← point_add,← hf]
  apply congrArg (fun u => point (f u))
  funext i
  fin_cases i <;> simp [unitAt]

def mix := low + 3 * far
def popScale (n : ℕ) := n/2-2
def popLow (n : ℕ) := 3 * popScale n + 4*(n/2)
def popFar (n : ℕ) := 12 * (popScale n + n/2)
def crowd (n : ℕ) := (popLow n : Series) * low + (popFar n : Series) * far
def broad := endAt 2 + 7 * endAt 3
def near (v : Shape) := v 0 + v 1
def outer (v : Shape) := v 2 + v 3
def factor (v : Shape) : ℕ := 2^(v 0 + v 2)
def tail (v : Shape) := mix^near v * far^outer v

def basis₀ (A : Fin 5 → Series) (H : Series) : Fin 5 → Series :=
  ![A 0 * (2 * mix), A 1 * mix, A 2 * (2 * far), A 3 * far, A 4 * H]

theorem arm_pow (A : Fin 5 → Series) (H : Series) (i : ℕ) :
    side A H low far ^ i = enumerate i fun v =>
      (factor v : Series) * (monomial A v * tail v * H^(v 4)) := by
  have hs : side A H low far =
      basis₀ A H 4 + basis₀ A H 3 + basis₀ A H 2 + basis₀ A H 1 + basis₀ A H 0 := by
    change _ = A 4 * H + A 3 * far + A 2 * (2*far) + A 1 * mix + A 0 * (2*mix)
    unfold side mix
    ring
  rw [hs,five_pow]
  apply congrArg (enumerate i)
  funext v
  change (A 4 * H)^v 4 * (A 3 * far)^v 3 * (A 2 * (2*far))^v 2 *
    (A 1 * mix)^v 1 * (A 0 * (2*mix))^v 0 = _
  simp only [tail,near,outer,monomial,factor,mul_pow,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,pow_add]
  ring

def finish (v : Shape) :=
  endAt 0 ^ v 4 * broad ^ v 0 * endAt 3 ^ (v 1 + v 2 + v 3)

theorem finish_add (v w : Shape) : finish (v+w) = finish v * finish w := by
  simp only [finish,Pi.add_apply,pow_add]
  ring

theorem second_shape (B : Fin 5 → Series) (v : Shape) :
    monomial (basis B) v = monomial B v * leaf 0 ^ size v * finish v := by
  change (B 4 * (leaf 0 * endAt 0))^v 4 * (B 3 * (leaf 0 * endAt 3))^v 3 *
    (B 2 * (leaf 0 * endAt 3))^v 2 * (B 1 * (leaf 0 * endAt 3))^v 1 *
    (B 0 * (leaf 0 * endAt 2 + 7 * leaf 0 * endAt 3))^v 0 = _
  rw [show leaf 0 * endAt 2 + 7 * leaf 0 * endAt 3 = leaf 0 * broad by unfold broad; ring]
  simp only [finish,size_eq,monomial,mul_pow,pow_add]
  ring

theorem marksL (v : Shape) : monomial L v = start v 0 :=
  lift_mark (fun w => ((w,0),0,0,0)) (by intros; simp) rfl v
theorem marksR (v : Shape) : monomial R v = start 0 v :=
  lift_mark (fun w => ((0,w),0,0,0)) (by intros; simp) rfl v
theorem marksU (v : Shape) : monomial U v = nextArm v 0 :=
  lift_mark (fun w => (0,(w,0),0,0)) (by intros; simp) rfl v
theorem marksV (v : Shape) : monomial V v = nextArm 0 v :=
  lift_mark (fun w => (0,(0,w),0,0)) (by intros; simp) rfl v


theorem plus_size (v w : Shape) : size (v+w) = size v + size w := by
  simp only [size,Pi.add_apply,sum_add_distrib]

def stamp (u v x y : Shape) (n : ℕ) : Frame :=
  ((u,v),(x,y),n • unitAt 0,0)

theorem leaf_power (n : ℕ) : leaf 0 ^ n = point (0,0,n • unitAt 0,0) := by
  induction n with
  | zero => simp [← blank]; rfl
  | succ n ih =>
    rw [pow_succ,ih,leaf,← point_add,succ_nsmul]
    simp

def base (u v : Shape) (P : Series) := monomial L u * monomial R v * P

theorem join (u v x y z : Shape) (P : Series) :
    base u v P * monomial (basis U) x * monomial (basis V) y *
      monomial (basis (fun _ => 1)) z =
    point (stamp u v x y (size (x+y+z))) * (P * finish (x+y+z)) := by
  have hg : monomial (fun _ => (1:Series)) z = 1 := by simp [monomial]
  have hw : point (stamp u v x y (size (x+y+z))) =
      start u 0 * start 0 v * nextArm x 0 * nextArm 0 y * leaf 0 ^ size (x+y+z) := by
    rw [leaf_power]
    simp only [start,nextArm,← point_add,stamp,Prod.mk_add_mk,zero_add,add_zero]
  rw [hw,base,second_shape,second_shape,second_shape,hg,marksL,marksR,marksU,marksV,
    finish_add,finish_add,plus_size,plus_size,pow_add,pow_add]
  ring


end
end Pair54.Row.Live.ScoredOpening.Collect.Terms

-- 2026-12-18, Kasimir. Expand the two route-specific
-- opening polynomials. Adapted from CodeWLiveTerms by PiHiker
-- and matejbester (#974) with scored continuations left symbolic.
namespace Pair54.Row.Live.ScoredOpening.Collect.Terms
open Finset AddMonoidAlgebra
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2600000

def remainder (n : ℕ) (u v : Shape) (f z : ℕ) := tail u * tail v * crowd n ^(f-z)
def term (n : ℕ) (u v : Shape) (f z : ℕ) : Family := fun r s t =>
  base u v (remainder n u v f z) * smallStep U r s t ^ u 4 *
    smallStep V r s t ^ v 4 * smallStep (fun _ => 1) r s t ^ z

def scalar (n : ℕ) (u v : Shape) (f z : ℕ) := factor u * factor v * f.choose z * (popScale n)^z

theorem distribute_aux (a b f c : ℕ) (l r x y u v w d e : Series) :
    ((a:Series) * (l * x * u)) * ((b:Series) * (r * y * v)) * ((c:Series) * w + d + e)^f =
    ∑ z ∈ range (f+1), ((a * b * f.choose z * c^z : ℕ) : Series) *
      (l * r * (x * y * (d+e)^(f-z)) * u * v * w^z) := by
  rw [add_assoc ((c:Series)*w),add_pow,mul_sum]
  refine sum_congr rfl fun z _ => ?_
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,mul_pow]
  ring

theorem distribute {n : ℕ} (hn : 4 ≤ n) (u v : Shape) (f r s t : ℕ) :
    ((factor u : Series) * (monomial L u * tail u * smallStep U r s t ^ u 4)) *
    ((factor v : Series) * (monomial R v * tail v * smallStep V r s t ^ v 4)) *
    (((↑(n/2):Series)-2) * smallStep (fun _ => 1) r s t + (3*((↑(n/2):Series)-2)+4*↑(n/2))*low + (12*((↑(n/2):Series)-2+↑(n/2)))*far) ^ f =
    ∑ z ∈ range (f+1), (scalar n u v f z : Series) * term n u v f z r s t := by
  have E : ((popScale n : ℕ) : Series) = ↑(n/2)-2 := by
    unfold popScale
    rw [Nat.cast_sub (by omega),Nat.cast_ofNat]
  have F : (popLow n : Series) = 3*((↑(n/2):Series)-2)+4*↑(n/2) := by
    simp only [popLow,Nat.cast_add,Nat.cast_mul,E,Nat.cast_ofNat]
  have G : (popFar n : Series) = 12*((↑(n/2):Series)-2+↑(n/2)) := by
    simp only [popFar,Nat.cast_add,Nat.cast_mul,E,Nat.cast_ofNat]
  rw [← F,← G,← E]
  exact distribute_aux (factor u) (factor v) f (popScale n) (monomial L u) (monomial R v)
    (tail u) (tail v) (smallStep U r s t ^ u 4) (smallStep V r s t ^ v 4)
    (smallStep (fun _ => 1) r s t) ((popLow n:Series)*low) ((popFar n:Series)*far)

theorem unpack {n : ℕ} (hn : 4 ≤ n) (q X Y r s t : ℕ) :
    reduced n q X Y r s t = enumerate X fun u => enumerate Y fun v =>
      ∑ z ∈ range (q-X-Y+1), (scalar n u v (q-X-Y) z : Series) *
        term n u v (q-X-Y) z r s t := by
  simp only [reduced,arm_pow L,enumerate_right]
  simp only [arm_pow R,enumerate_left,enumerate_right]
  exact congrArg (enumerate X) (funext fun u => congrArg (enumerate Y)
    (funext fun v => distribute hn u v (q-X-Y) r s t))

theorem scan_scale (i j l : Bool) (f : Frame → ℚ) (n : ℕ) (g : Family) :
    scan i j l f (fun r s t => (n:Series)*g r s t) = (n:ℚ)*scan i j l f g := by
  rw [← nsmul_eq_mul,← map_nsmul]
  apply congrArg (scan i j l f)
  funext r s t
  simp only [Pi.smul_apply,nsmul_eq_mul]


end
end Pair54.Row.Live.ScoredOpening.Collect.Terms

-- 2026-12-18, Kasimir. The independent first-owner
-- histograms precede the jointly scored second openings.
-- Adapted from CodeWLiveTerms by PiHiker and matejbester (#974).
namespace Pair54.Row.Live.ScoredOpening.Collect.Terms
open Finset AddMonoidAlgebra
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2600000

def inner (f : Frame → ℚ) (i j l : Bool) (u v : Shape) (z : ℕ) (P : Series) :=
  enumerate (u 4) fun X => enumerate (v 4) fun Y => enumerate z fun Z =>
    sharedWeight i j l (X+Y+Z) * applyPrice f
      (point (stamp u v X Y (size (X+Y+Z))) * (P * finish (X+Y+Z)))

theorem billed (n : ℕ) (f : Frame → ℚ) (i j l : Bool) (u v : Shape) (m z : ℕ) :
    scan i j l f (term n u v m z) = inner f i j l u v z (remainder n u v m z) := by
  change contract i j l (fun r s t => applyPrice f
    (base u v (remainder n u v m z) * smallStep U r s t ^ u 4 *
    smallStep V r s t ^ v 4 * smallStep (fun _ => 1) r s t ^ z)) = _
  rw [joint_shapes,inner]
  simp only [join]

def chunk (n : ℕ) (f : Frame → ℚ) (i j l : Bool) (m : ℕ) (u v : Shape) :=
  ∑ z ∈ range (m+1), (scalar n u v m z : ℚ) * inner f i j l u v z (remainder n u v m z)

theorem slice_eq {n : ℕ} (hn : 4 ≤ n) (i j l : Bool) (f : Frame → ℚ) (q X Y : ℕ) :
    contract i j l (fun r s t => applyPrice f (reduced n q X Y r s t)) =
      enumerate X fun u => enumerate Y fun v => chunk n f i j l (q-X-Y) u v := by
  let N := q-X-Y
  let g (u v : Shape) (z : ℕ) (r s t : ℕ) :=
    (scalar n u v N z : Series) * term n u v N z r s t
  change scan i j l f (reduced n q X Y) = _
  have E : reduced n q X Y = fun r s t => enumerate X fun u => enumerate Y fun v =>
      ∑ z ∈ range (N+1), g u v z r s t := funext fun r => funext fun s =>
    funext fun t => unpack hn _ _ _ _ _ _
  rw [E,scan_shapes i j l f X (fun u r s t => enumerate Y fun v =>
    ∑ z ∈ range (N+1), g u v z r s t)]
  refine enum_congr _ fun u _ => ?_
  rw [scan_shapes i j l f Y (fun v r s t => ∑ z ∈ range (N+1), g u v z r s t)]
  refine enum_congr _ fun v _ => ?_
  rw [scan_sum i j l f _ (g u v),chunk]
  refine sum_congr rfl fun z _ => ?_
  rw [scan_scale i j l f _ (term n u v N z),billed]

end
end Pair54.Row.Live.ScoredOpening.Collect.Terms

-- 2026-12-18, Kasimir. Expand every remaining polynomial
-- in the four suffix counts, keeping the scored test fixed.
-- Adapted from CodeWLiveTerms by PiHiker and matejbester (#974).
namespace Pair54.Row.Live.ScoredOpening.Collect.Terms
open Finset AddMonoidAlgebra
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2600000

theorem far_eq : far = 2 * broad := by unfold far broad; ring
theorem mix_eq : mix = endAt 1 + 7 * (endAt 2 + 8 * endAt 3) := by
  unfold mix low far
  ring

theorem crowd_eq (n : ℕ) (hn : n = 16 ∨ n = 32) :
    crowd n = (popLow n:Series) * mix + ((6*popScale n : ℕ):Series) * broad := by
  rcases hn with rfl|rfl <;>
    norm_num [crowd,popLow,popFar,popScale,mix,far_eq] <;> ring

def basisTerm (a b h o : ℕ) :=
  endAt 0 ^ a * endAt 1 ^ b * endAt 2 ^ h * endAt 3 ^ o

theorem end_pow (i : Fin 4) (n : ℕ) : endAt i ^ n = point (0,0,0,n • unitAt i) := by
  induction n with
  | zero => simp [← blank]; rfl
  | succ n ih =>
    rw [pow_succ,ih,endAt,← point_add,succ_nsmul]
    simp

def act (f : Frame → ℚ) (B : Frame) : Series →+ ℚ where
  toFun p := applyPrice f (point B * p)
  map_zero' := by simp
  map_add' x y := by simp only [mul_add,map_add]

def coordinate (a b h o : ℕ) : Pop :=
  a • unitAt 0 + b • unitAt 1 + h • unitAt 2 + o • unitAt 3

theorem act_term (f : Frame → ℚ) (B : Frame) (a b h o : ℕ) :
    act f B (basisTerm a b h o) = f (B + (0,0,0,coordinate a b h o)) := by
  change applyPrice f (point B * basisTerm a b h o) = _
  simp only [basisTerm,end_pow,← point_add,apply_point,Prod.mk_add_mk,zero_add,coordinate]

theorem scale_sum (A : Series →+ ℚ) (x : Series) (n : ℕ) :
    A ((n:Series)*x) = (n:ℚ)*A x := by rw [← nsmul_eq_mul,map_nsmul,nsmul_eq_mul]

theorem expand_bin (A : Series →+ ℚ) (x y P : Series) (c d n : ℕ) :
    A (((c:Series)*x + (d:Series)*y)^n * P) =
    ∑ i ∈ range (n+1), ((n.choose i : ℚ)*c^i*d^(n-i)) * A (x^i * y^(n-i) * P) := by
  rw [add_pow,sum_mul,map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [show ((c:Series)*x)^i * ((d:Series)*y)^(n-i) * ↑(n.choose i) * P =
    ((↑(n.choose i * c^i * d^(n-i)):Series)) * (x^i * y^(n-i) * P) by
      simp only [mul_pow,Nat.cast_mul,Nat.cast_pow]; ring,scale_sum]
  simp only [Nat.cast_mul,Nat.cast_pow]

end
end Pair54.Row.Live.ScoredOpening.Collect.Terms

-- 2026-12-18, Kasimir. Two binomial averages over the
-- remaining non-owner visitors. Adapted from CodeWLiveTerms
-- by PiHiker and matejbester (#974).
namespace Pair54.Row.Live.ScoredOpening.Collect.Terms
open Finset AddMonoidAlgebra
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2600000

def mixed (A : Series →+ ℚ) (p d n m o : ℕ) :=
  ∑ r ∈ range (n+1), ((n.choose r : ℚ)*8^(n-r)) *
    ∑ s ∈ range (m+1), ((m.choose s : ℚ)*7^(m-s)) *
      A (basisTerm p d (r+s) (n-r+(m-s)+o))

def segment (p n m o : ℕ) := mix^n * broad^m * endAt 0^p * endAt 3^o

theorem mixed_line (A : Series →+ ℚ) (p d n m o : ℕ) :
    A ((endAt 2 + 8 * endAt 3)^n * (endAt 1^d * broad^m * endAt 0^p * endAt 3^o)) =
      mixed A p d n m o := by
  have E (P : Series) (c t : ℕ) :
      A ((endAt 2 + (c:Series) * endAt 3)^t * P) =
      ∑ i ∈ range (t+1), ((t.choose i : ℚ)*c^(t-i)) *
        A (endAt 2^i * endAt 3^(t-i) * P) := by
    simpa using expand_bin A (endAt 2) (endAt 3) P 1 c t
  have F (r : ℕ) : endAt 2^r * endAt 3^(n-r) * (endAt 1^d * broad^m * endAt 0^p * endAt 3^o) =
      broad^m * (endAt 1^d * endAt 0^p * endAt 2^r * endAt 3^(n-r) * endAt 3^o) := by ring
  have F₁ := E (endAt 1^d * broad^m * endAt 0^p * endAt 3^o) 8 n
  norm_num only [Nat.cast_ofNat] at F₁
  rw [F₁]
  have G (P : Series) :
      A (broad^m * P) =
        ∑ i ∈ range (m+1), ((m.choose i : ℚ)*7^(m-i)) *
          A (endAt 2^i * endAt 3^(m-i) * P) := by
    simpa only [broad,Nat.cast_ofNat] using E P 7 m
  have H (r s : ℕ) : endAt 2^s * endAt 3^(m-s) *
      (endAt 1^d * endAt 0^p * endAt 2^r * endAt 3^(n-r) * endAt 3^o) =
      basisTerm p d (r+s) (n-r+(m-s)+o) := by simp only [basisTerm,pow_add]; ring
  simp only [F,G,H,mixed]

def levels (A : Series →+ ℚ) (p n m o : ℕ) :=
  ∑ d ∈ range (n+1), ((n.choose d:ℚ)*7^(n-d)) * mixed A p d (n-d) m o

theorem segment_eq (A : Series →+ ℚ) (p n m o : ℕ) :
    A (segment p n m o) = levels A p n m o := by
  have E := expand_bin A (endAt 1) (endAt 2 + 8 * endAt 3)
    (broad^m * endAt 0^p * endAt 3^o) 1 7 n
  simp only [Nat.cast_one,one_mul,one_pow,mul_one,Nat.cast_ofNat,← mix_eq] at E
  have F (d : ℕ) : endAt 1^d * (endAt 2 + 8 * endAt 3)^(n-d) * (broad^m * endAt 0^p * endAt 3^o) =
      (endAt 2 + 8 * endAt 3)^(n-d) * (endAt 1^d * broad^m * endAt 0^p * endAt 3^o) := by ring
  rw [segment,mul_assoc (mix^n) (broad^m),mul_assoc (mix^n),E]
  simp only [F,mixed_line,levels]

end
end Pair54.Row.Live.ScoredOpening.Collect.Terms

-- 2026-12-18, Kasimir. Average the low and other
-- first-leaf categories, then the four suffix counts.
namespace Pair54.Row.Live.ScoredOpening.Collect.Terms
open Finset AddMonoidAlgebra
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2600000

def sparse (n : ℕ) (u v : Shape) (m z : ℕ) (w : Shape) (A : Series →+ ℚ) :=
  let j := outer u + outer v
  let k := near u + near v
  let c := m-z
  (2:ℚ)^j * ∑ r ∈ range (c+1), ((c.choose r : ℚ)*(popLow n:ℚ)^r*
    ((6*popScale n:ℕ):ℚ)^(c-r)) *
    levels A (w 4) (k+r) (j+w 0+(c-r)) (w 1+w 2+w 3)

theorem sparse_eq (n : ℕ) (hn : n = 16 ∨ n = 32) (u v : Shape) (m z : ℕ) (w : Shape)
    (A : Series →+ ℚ) :
    A (remainder n u v m z * finish w) = sparse n u v m z w A := by
  let j := outer u + outer v
  let k := near u + near v
  let c := m-z
  let P := mix^k * broad^(j+w 0) * endAt 0^(w 4) * endAt 3^(w 1+w 2+w 3)
  have E : remainder n u v m z * finish w =
      ((2^j:ℕ):Series) * (crowd n ^ c * P) := by
    simp only [remainder,tail,far_eq,finish,j,k,c,P,pow_add,mul_pow,
      Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    ring
  have F (r : ℕ) : mix^r * broad^(c-r) * P =
      segment (w 4) (k+r) (j+w 0+(c-r)) (w 1+w 2+w 3) := by
    simp only [P,segment,pow_add]
    ring
  rw [E,scale_sum,crowd_eq n hn,expand_bin]
  simp only [F,segment_eq,sparse,Nat.cast_pow,Nat.cast_ofNat]
  rfl

def collector (n : ℕ) (f : Frame → ℚ) (i j l : Bool) (u v : Shape) (m z : ℕ) :=
  enumerate (u 4) fun X => enumerate (v 4) fun Y => enumerate z fun Z =>
    sharedWeight i j l (X+Y+Z) * sparse n u v m z (X+Y+Z)
      (act f (stamp u v X Y (size (X+Y+Z))))

theorem outer_sum (n : ℕ) (hn : n = 16 ∨ n = 32) (f : Frame → ℚ) (i j l : Bool)
    (u v : Shape) (m z : ℕ) :
    inner f i j l u v z (remainder n u v m z) = collector n f i j l u v m z := by
  refine enum_congr _ fun X _ => enum_congr _ fun Y _ => enum_congr _ fun Z _ => ?_
  exact congrArg (sharedWeight i j l (X+Y+Z) * ·)
    (sparse_eq n hn u v m z (X+Y+Z) (act f (stamp u v X Y (size (X+Y+Z)))))

end
end Pair54.Row.Live.ScoredOpening.Collect.Terms
