-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.Match.CodeWLiveChain

/-! Local rank CDF for the scored single path. A threshold of zero means
no help. Positive thresholds are one plus the largest available digit.
Finite differences apply to an arbitrary continuation, including the
score test, so no independence of scores and child counts is needed. -/
set_option Elab.async false
set_option maxHeartbeats 1500000
namespace Pair54.Row.Live
open ShrincsGolfCandidate.CodeW Mean Finset Function
noncomputable section

abbrev Grid := ℕ → ℕ
open Classical in
def restrictTo (n : ℕ) (u : Grid) : Grid := fun j => if j < n then u j else 0

/-- In H v w, evaluate the test at v and the cumulative probability at w.
The upper edge has a single term. All other terms are forward differences. -/
def invert (C : Grid) : ℕ → (Grid → Grid → ℚ) → ℚ
  | 0, H => H 0 0
  | n+1, H => invert C n fun v w =>
      H (update v n (C n)) (update w n (C n)) +
      ∑ i ∈ range (C n), (H (update v n i) (update w n i) -
        H (update v n (i+1)) (update w n i))

theorem telescope (a b : ℕ) (h : a ≤ b) (f : ℕ → ℚ) :
    f b + ∑ i ∈ range b, ((if a ≤ i then f i else 0) -
      (if a ≤ i then f (i+1) else 0)) = f a := by
  induction b, h using Nat.le_induction with
  | base =>
    rw [sum_eq_zero (fun i hi => by simp [not_le.mpr (mem_range.mp hi)]),add_zero]
  | succ b hb ih =>
    rw [sum_range_succ, if_pos hb, if_pos hb, ← ih]
    ring

open Classical in
theorem invert_at (C x : Grid) (n : ℕ) (h : ∀ j < n, x j ≤ C j) (f : Grid → ℚ) :
    invert C n (fun v w => if ∀ j < n, x j ≤ w j then f v else 0) = f (restrictTo n x) := by
  induction n generalizing f with
  | zero =>
    have e : restrictTo 0 x = 0 := by ext; simp [restrictTo]
    simp [invert,e]
  | succ n ih =>
    have gate (w : Grid) (i : ℕ) :
        (∀ j < n+1, x j ≤ update w n i j) ↔ (∀ j < n, x j ≤ w j) ∧ x n ≤ i := by
      rw [Nat.forall_lt_succ_right,update_self]
      exact and_congr_left fun _ => forall_congr' fun j =>
        forall_congr' fun hj => by rw [update_of_ne (by omega : j ≠ n)]
    have e : restrictTo (n+1) x = update (restrictTo n x) n (x n) := by
      funext j
      by_cases hj : j = n
      · subst j; simp [restrictTo]
      · rw [update_of_ne hj]
        simp only [restrictTo,show j < n+1 ↔ j < n by omega]
    rw [invert,e,← ih (fun j hj => h j (by omega)) (fun v => f (update v n (x n)))]
    apply congrArg (invert C n)
    funext v w
    by_cases hw : ∀ j < n, x j ≤ w j
    · simp only [gate,show (∀ j < n, x j ≤ w j) ↔ True from iff_true_intro hw,true_and,if_true,if_pos (h n (by omega))]
      exact telescope _ _ (h n (by omega)) (fun i => f (update v n i))
    · simp only [gate,hw,false_and,if_false,sub_zero,sum_const_zero,add_zero]

theorem avg_subtract {A : Type} [Fintype A] (f g : A → ℚ) :
    umean A (fun i => f i - g i) = umean A f - umean A g := by
  unfold umean
  rw [sum_sub_distrib,sub_div]

theorem invert_mean {A : Type} [Fintype A] (C : Grid) (n : ℕ) (H : A → Grid → Grid → ℚ) :
    umean A (fun a => invert C n (H a)) =
      invert C n (fun v w => umean A fun a => H a v w) := by
  induction n generalizing H with
  | zero => rfl
  | succ n ih =>
    simp only [invert,ih,umean_add,umean_sum,avg_subtract]

variable {r : Fin 15} {q : ℕ}
abbrev Joint (r : Fin 15) := Branch r × Slot r
abbrev Batch (r : Fin 15) (q : ℕ) := Fin q → Joint r

def bundle (l : Branch r) (v : Batch r q) : Sample q r :=
  (l,fun i => (v i).1,fun i => (v i).2)

def children (κ : State q) (l : Branch r) (v : Batch r q) :=
  popAt (group κ) (branchStep l κ fun i => (v i).1)

def live (a : ℕ) (p : Pop) := 0 < a ∨ 0 < p 0

theorem live_iff (κ : State q) (l : Branch r) (v : Batch r q) :
    live (population κ 0) (children κ l v) ↔
      (∃ i, κ i = 0) ∨ ∃ i, κ i ≤ 1 ∧ (v i).1.val = l.val := by
  simp only [live,population,children,popAt,card_pos,Finset.Nonempty,mem_filter,group,mem_univ,true_and]
  refine or_congr Iff.rfl (exists_congr fun i => and_congr_right fun hi => ?_)
  have hc : κ i = 0 ∨ κ i = 1 := by omega
  have next (x y m : ℕ) (c : Fin 4) (hc : c = 0 ∨ c = 1) :
      nt m c x y = 0 ↔ y = x := by
    rcases hc with rfl|rfl <;> unfold nt <;> split_ifs <;> simp_all
  exact next _ _ _ _ hc

/-- This upper edge also works when some nominal digits have zero weight. -/
def edge (U : ℕ) (s : Bool) (r : Fin 15) : Grid :=
  fun j => univ.sup fun a : Slot r => digit U s r a j + 1

theorem digit_edge (U : ℕ) (s : Bool) (a : Slot r) (j : ℕ) :
    digit U s r a j + 1 ≤ edge U s r j :=
  le_sup (f := fun b : Slot r => digit U s r b j + 1) (mem_univ a)

def sibling (l : Branch r) (j : ℕ) : Finset ℕ := by
  classical
  exact (range (2^roundL r.val)).filter fun x =>
    agr (roundL r.val) j l.val x ∧ ¬agr (roundL r.val) (j+1) l.val x

def covers (κ : State q) (v : Batch r q) (x : ℕ) : Prop :=
  ∃ i, κ i ≤ 1 ∧ (v i).1.val = x

open Classical in
def offered (U : ℕ) (s : Bool) (l : Branch r) (b : Joint r) (j : ℕ) :=
  if agr (roundL r.val) j l.val b.1.val then
    if agr (roundL r.val) (j+1) l.val b.1.val then digit U s r b.2 j + 1
    else edge U s r j
  else 0

theorem offered_le (U : ℕ) (s : Bool) (l : Branch r) (b : Joint r) (j : ℕ) :
    offered U s l b j ≤ edge U s r j := by
  rw [offered]
  split
  · split
    · exact digit_edge _ _ _ _
    · exact le_rfl
  · exact Nat.zero_le _

open Classical in
def threshold (U : ℕ) (s : Bool) (κ : State q) (l : Branch r) (v : Batch r q) : Grid :=
  fun j => if ∀ x ∈ sibling l j, covers κ v x then edge U s r j
    else (layer κ 0).sup fun i => offered U s l (v i) j

theorem threshold_le (U : ℕ) (s : Bool) (κ : State q) (l : Branch r) (v : Batch r q) (j : ℕ) :
    threshold U s κ l v j ≤ edge U s r j := by
  rw [threshold]
  split
  · exact le_rfl
  · exact Finset.sup_le fun i _ => offered_le _ _ _ _ _

theorem threshold_iff (U : ℕ) (s : Bool) (κ : State q) (l : Branch r) (v : Batch r q)
    (a : Slot r) (j : ℕ) :
    digit U s r a j + 1 ≤ threshold U s κ l v j ↔
      (∃ i, κ i = 0 ∧ agr (roundL r.val) j l.val (v i).1.val ∧
        (¬agr (roundL r.val) (j+1) l.val (v i).1.val ∨ digit U s r a j ≤ digit U s r (v i).2 j)) ∨
      ∀ x < 2 ^ roundL r.val, agr (roundL r.val) j l.val x →
        ¬agr (roundL r.val) (j+1) l.val x → covers κ v x := by
  classical
  have full : (∀ x ∈ sibling l j, covers κ v x) ↔
      ∀ x < 2 ^ roundL r.val, agr (roundL r.val) j l.val x →
        ¬agr (roundL r.val) (j+1) l.val x → covers κ v x := by
    simp only [sibling,mem_filter,mem_range,and_imp]
  rw [← full,threshold]
  have bd := digit_edge U s a j
  split
  next h => exact iff_of_true bd (Or.inr h)
  next h =>
    simp only [h,or_false,Nat.succ_le_iff]
    rw [Finset.lt_sup_iff]
    refine exists_congr fun i => ?_
    simp only [layer,mem_filter,mem_univ,true_and,offered]
    by_cases ha : agr (roundL r.val) j l.val (v i).1.val
    · by_cases hb : agr (roundL r.val) (j+1) l.val (v i).1.val <;>
        simp [ha,hb,show digit U s r a j < edge U s r j from bd]
    · simp [ha]

open Classical in
def ranksBelow (U : ℕ) (s : Bool) (r : Fin 15) (u : Grid) :=
  (univ.filter fun a : Slot r => ∀ j < roundL r.val, digit U s r a j + 1 ≤ u j).card

def share (U : ℕ) (s : Bool) (r : Fin 15) (u : Grid) :=
  (ranksBelow U s r u : ℚ) / Fintype.card (Slot r)

open Classical in
theorem portion_rank (U : ℕ) (s : Bool) (hr : r.val < 14) (κ : State q)
    (l : Branch r) (v : Batch r q) :
    portion U s r κ (bundle l v) =
      if live (population κ 0) (children κ l v) then
        share U s r (threshold U s κ l v) else 0 := by
  have e (a : Slot r) :
      accepts U s r κ (bundle l v) a ↔ live (population κ 0) (children κ l v) ∧
        ∀ j < roundL r.val, digit U s r a j + 1 ≤ threshold U s κ l v j := by
    simp only [accepts,bundle,tip,hr,if_true,true_implies,show r.val ≠ 14 by omega,
      false_and,or_false,true_and,live_iff,threshold_iff,covers]
  simp only [portion,umean,e,share,ranksBelow,card_filter,Nat.cast_sum]
  split <;> simp_all

/-! Each restricted depth requires a missing leaf in its sibling set.
First exclude complete siblings, then exclude unvisited leaves in their
union. The inner test now factors over individual visitors. -/
def signedSum (S : Finset ℕ) (f : Finset ℕ → ℚ) : ℚ :=
  ∑ T ∈ S.powerset, (-1 : ℚ)^T.card * f T

open Classical in
theorem signed_all (S : Finset ℕ) (P : ℕ → Prop) [DecidablePred P] (b : ℚ) :
    signedSum S (fun T => if ∀ i ∈ T, P i then b else 0) =
      if ∀ i ∈ S, ¬P i then b else 0 := by
  let z (i : ℕ) : ℚ := if P i then 1 else 0
  have e (i) : 1 - z i = if ¬P i then 1 else 0 := by unfold z; split <;> simp_all
  have h := congrArg (· * b) (prod_sub (fun _ => (1:ℚ)) z S)
  simp only [e,prod_const_one,mul_one,z,prod_boole,sum_mul,mul_assoc,ite_mul,one_mul,zero_mul] at h
  exact h.symm

theorem signed_mean {A : Type} [Fintype A] (S : Finset ℕ) (f : A → Finset ℕ → ℚ) :
    umean A (fun a => signedSum S (f a)) =
      signedSum S fun T => umean A fun a => f a T := by
  simp only [signedSum,umean_sum,umean_mul_left]

def restricted (C w : Grid) (n : ℕ) :=
  (range n).filter fun j => w j < C j

def fitsOwner (U : ℕ) (s : Bool) (l : Branch r) (w : Grid) (b : Joint r) :=
  ∀ j < roundL r.val, offered U s l b j ≤ w j

def pass (U : ℕ) (s : Bool) (l : Branch r) (w : Grid) (T : Finset ℕ)
    (c : Fin 4) (b : Joint r) : Prop :=
  c ≤ 1 → b.1.val ∉ T ∧ (c = 0 → fitsOwner U s l w b)

theorem pass_iff (U : ℕ) (s : Bool) (κ : State q) (l : Branch r) (v : Batch r q)
    (w : Grid) (T : Finset ℕ) :
    (∀ i, pass U s l w T (κ i) (v i)) ↔
      (∀ x ∈ T, ¬ covers κ v x) ∧ (∀ i, κ i = 0 → fitsOwner U s l w (v i)) := by
  constructor
  · intro h
    exact ⟨fun _ hx ⟨i,hi,e⟩ => (h i hi).1 (e.symm ▸ hx),
      fun i hi => (h i (by omega)).2 hi⟩
  · rintro ⟨miss,ok⟩ i hi
    exact ⟨fun he => miss _ he ⟨i,hi,rfl⟩,ok i⟩

theorem threshold_cdf (U : ℕ) (s : Bool) (κ : State q) (l : Branch r) (v : Batch r q)
    (w : Grid) :
    (∀ j < roundL r.val, threshold U s κ l v j ≤ w j) ↔
      (∀ j ∈ restricted (edge U s r) w (roundL r.val), ¬∀ x ∈ sibling l j, covers κ v x) ∧
        (∀ i, κ i = 0 → fitsOwner U s l w (v i)) := by
  constructor
  · intro h
    constructor
    · intro j hj full
      obtain ⟨a,b⟩ := mem_filter.mp hj
      have e := h j (mem_range.mp a)
      rw [threshold,if_pos full] at e
      exact b.not_ge e
    · intro i hi j hj
      refine le_trans ?_ (h j hj)
      rw [threshold]
      split
      · exact offered_le _ _ _ _ _
      · exact le_sup (f := fun t => offered U s l (v t) j) (show i ∈ layer κ 0 by simp [layer,hi])
  · rintro ⟨miss,ok⟩ j hj
    rw [threshold]
    split
    next full =>
      exact le_of_not_gt fun h => miss j (mem_filter.mpr ⟨mem_range.mpr hj,h⟩) full
    next =>
      exact Finset.sup_le fun i hi => ok i (mem_filter.mp hi).2 j hj

def exclude (C : Grid) (l : Branch r) (w : Grid) (f : Finset ℕ → ℚ) :=
  signedSum (restricted C w (roundL r.val)) fun J => signedSum (J.biUnion (sibling l)) f

open Classical in
theorem exclude_eq (U : ℕ) (s : Bool) (κ : State q) (l : Branch r) (v : Batch r q)
    (w : Grid) (b : ℚ) :
    exclude (edge U s r) l w (fun T => if ∀ i, pass U s l w T (κ i) (v i) then b else 0) =
      if ∀ j < roundL r.val, threshold U s κ l v j ≤ w j then b else 0 := by
  have inner (J : Finset ℕ) :
      signedSum (J.biUnion (sibling l))
        (fun T => if ∀ i, pass U s l w T (κ i) (v i) then b else 0) =
      if ∀ j ∈ J, ∀ x ∈ sibling l j, covers κ v x then
        (if ∀ i, κ i = 0 → fitsOwner U s l w (v i) then b else 0) else 0 := by
    have e : (∀ x ∈ J.biUnion (sibling l), ¬¬covers κ v x) ↔
        ∀ j ∈ J, ∀ x ∈ sibling l j, covers κ v x := by
      simp only [not_not,mem_biUnion]
      exact ⟨fun h j hj x hx => h _ ⟨j,hj,hx⟩,fun h x ⟨j,hj,hx⟩ => h j hj x hx⟩
    simp only [pass_iff,ite_and]
    rw [signed_all _ (fun x => ¬covers κ v x)]
    exact if_congr e rfl rfl
  unfold exclude
  simp only [inner]
  rw [signed_all _ (fun j => ∀ x ∈ sibling l j, covers κ v x)]
  simp only [threshold_cdf,ite_and]

/-! Labelled visitors with an individual pass condition. The two operators
commute because the child counters add, including when both hit the same leaf. -/
variable {A : Type} [Fintype A]
open Classical in
def weighted (P : A → Prop) (g : A → Fin 4) (f : Pop → ℚ) (p : Pop) :=
  umean A fun a => if P a then f (addClass p (g a)) else 0

theorem weighted_swap (P Q : A → Prop) (g h : A → Fin 4) :
    Function.Commute (weighted P g) (weighted Q h) := by
  classical
  intro f
  funext p
  have move (R : Prop) (b : A → ℚ) : (if R then umean A b else 0) =
      umean A fun i => if R then b i else 0 := by
    by_cases hr : R
    · simp [hr]
    · simp [hr,umean]
  change weighted P g (weighted Q h f) p = weighted Q h (weighted P g f) p
  simp only [weighted,move]
  rw [commute]
  refine umean_congr fun a => umean_congr fun b => ?_
  have e : addClass (addClass p (g b)) (h a) = addClass (addClass p (h a)) (g b) := by
    ext; simp only [addClass]; omega
  by_cases x : P b <;> by_cases y : Q a <;> simp [x,y,e]

open Classical in
theorem weighted_group [Nonempty A] [DecidableEq A] (κ : State q) (S : Finset (Fin q))
    (hs : S ⊆ group κ) (P : Fin 4 → A → Prop) (g : A → Fin 4) (f : Pop → ℚ) :
    umean (Fin q → A) (fun v =>
      if ∀ i ∈ S, P (κ i) (v i) then f (popAt S (g ∘ v)) else 0) =
      (weighted (P 0) g)^[popAt S κ 0] ((weighted (P 1) g)^[popAt S κ 1] f) 0 := by
  induction S using Finset.induction_on generalizing f with
  | empty =>
    have e (k : State q) : popAt ∅ k = 0 := by ext; simp [popAt]
    simp [e,umean_const]
  | insert i S hi ih =>
    have sub : S ⊆ group κ := fun _ h => hs (mem_insert_of_mem h)
    have cls := (mem_filter.mp (hs (mem_insert_self i S))).2
    have ep (v : Fin q → A) (a : A) :
        popAt (insert i S) (g ∘ update v i a) = addClass (popAt S (g ∘ v)) (g a) := by
      funext c
      simp only [popAt,card_filter,sum_insert hi,comp_apply,update_self,addClass]
      exact congrArg (_ + ·) (sum_congr rfl fun j hj => by
        rw [update_of_ne (show j ≠ i from fun h => hi (h ▸ hj))])
    have test (v : Fin q → A) (a : A) :
        (∀ j ∈ insert i S, P (κ j) (update v i a j)) ↔
        (∀ j ∈ S, P (κ j) (v j)) ∧ P (κ i) a := by
      rw [forall_mem_insert,update_self,and_comm]
      exact and_congr_left fun _ => forall_congr' fun j =>
        forall_congr' fun hj => by rw [update_of_ne (show j ≠ i from fun h => hi (h ▸ hj))]
    have swap (p : (Fin q → A) → ℚ) :
        umean (Fin q → A) p = umean A fun a => umean (Fin q → A) fun v =>
          p (update v i a) := P512S.mean_upd i p
    have ct (c : Fin 4) :
        popAt (insert i S) κ c = (if κ i = c then 1 else 0) + popAt S κ c := by
      simp only [popAt,card_filter,sum_insert hi]
    rw [swap,commute]
    refine Eq.trans (umean_congr fun v => ?_) ((ih sub (weighted (P (κ i)) g f)).trans ?_)
    · simp only [ep,test,ite_and]
      by_cases good : ∀ j ∈ S, P (κ j) (v j)
      · simp only [show (∀ j ∈ S, P (κ j) (v j)) ↔ True from iff_true_intro good,if_true,weighted]
      · simp only [good,if_false,umean_const]
    · rcases (show κ i = 0 ∨ κ i = 1 by omega) with z|z
      · simp only [ct,z,if_true,show (0 : Fin 4) ≠ 1 by decide,if_false,zero_add,
          Nat.one_add,iterate_succ_apply]
        rw [(weighted_swap (P 0) (P 1) g g).iterate_right (popAt S κ 1) f]
      · simp only [ct,z,if_true,show (1 : Fin 4) ≠ 0 by decide,if_false,zero_add,
          Nat.one_add,iterate_succ_apply]

/-- The transition histogram uses classes 0, 2 and 3. Class 1 is
unreachable for a visitor from the current group. -/
def dest (l : Branch r) (b : Joint r) := nt r.val 0 l.val b.1.val

theorem dest_eq (l : Branch r) (b : Joint r) (c : Fin 4) (h : c ≤ 1) :
    nt r.val c l.val b.1.val = dest l b := by
  rcases (show c = 0 ∨ c = 1 by omega) with z|z <;> subst c
  · rfl
  · simp [dest,nt]

open Classical in
def counts (U : ℕ) (s : Bool) (l : Branch r) (w : Grid) (T : Finset ℕ) (c : Fin 4) : Pop :=
  fun j => (univ.filter fun b => pass U s l w T c b ∧ dest l b = j).card

def applyCounts (r : Fin 15) (a : Pop) (f : Pop → ℚ) (p : Pop) : ℚ :=
  (∑ j, (a j : ℚ) * f (addClass p j)) / Fintype.card (Joint r)

theorem weighted_eq (U : ℕ) (s : Bool) (l : Branch r) (w : Grid) (T : Finset ℕ) (c : Fin 4) :
    weighted (pass U s l w T c) (dest l) = applyCounts r (counts U s l w T c) := by
  classical
  funext f p
  simp only [weighted,umean,applyCounts,counts,card_filter,Nat.cast_sum,sum_mul]
  congr 1
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  rw [sum_eq_single (dest l b)]
  · by_cases h : pass U s l w T c b <;> simp [h]
  · intro j _ hj
    simp [Ne.symm hj]
  · simp

theorem counts_one (U : ℕ) (s : Bool) (l : Branch r) (w : Grid) (T : Finset ℕ) (c : Fin 4) :
    counts U s l w T c 1 = 0 := by
  classical
  have e (b : Joint r) : dest l b ≠ 1 := by
    unfold dest nt
    split <;> [decide; split <;> decide]
  simp [counts,e]

def factors (U : ℕ) (s : Bool) (l : Branch r) (w : Grid) (T : Finset ℕ)
    (a b : ℕ) (f : Pop → ℚ) :=
  (applyCounts r (counts U s l w T 0))^[a]
    ((applyCounts r (counts U s l w T 1))^[b] f) 0

open Classical in
theorem factors_eq (U : ℕ) (s : Bool) (κ : State q) (l : Branch r) (w : Grid)
    (T : Finset ℕ) (f : Pop → ℚ) :
    umean (Batch r q) (fun v =>
      if ∀ i, pass U s l w T (κ i) (v i) then f (children κ l v) else 0) =
    factors U s l w T (population κ 0) (population κ 1) f := by
  let _ : NeZero (if r.val < 14 then 2 ^ roundL r.val else 1) := ⟨by split <;> positivity⟩
  let _ : NeZero (if r.val < 14 then 1 else 4) := ⟨by split <;> decide⟩
  let _ : NeZero (if r.val < 2 then 512 else 255) := ⟨by split <;> decide⟩
  have test (v : Batch r q) :
      (∀ i, pass U s l w T (κ i) (v i)) ↔ ∀ i ∈ group κ, pass U s l w T (κ i) (v i) :=
    ⟨fun h i _ => h i,fun h i hi => h i (mem_filter.mpr ⟨mem_univ _,hi⟩) hi⟩
  have e (v : Batch r q) : children κ l v = popAt (group κ) (dest l ∘ v) := by
    funext j
    unfold children popAt
    apply congrArg Finset.card
    apply filter_congr
    intro i hi
    simp only [branchStep,dest_eq l (v i) _ (mem_filter.mp hi).2,comp_apply]
  have ct (c : Fin 4) (hc : c ≤ 1) : popAt (group κ) κ c = population κ c := by
    apply congrArg Finset.card
    ext i
    simp only [group,mem_filter,mem_univ,true_and]
    exact ⟨And.right,fun h => ⟨h.symm ▸ hc,h⟩⟩
  have h := weighted_group κ _ (Subset.refl (group κ)) (pass U s l w T) (dest l) f
  rw [weighted_eq,weighted_eq,ct 0 (by decide),ct 1 (by decide)] at h
  exact Eq.trans (umean_congr fun v => if_congr (test v) (congrArg f (e v)) rfl) h

theorem share_restrict (U : ℕ) (s : Bool) (r : Fin 15) (u : Grid) :
    share U s r (restrictTo (roundL r.val) u) = share U s r u := by
  unfold share ranksBelow
  congr 2
  apply congrArg Finset.card
  apply filter_congr
  intro a _
  exact forall_congr' fun j => forall_congr' fun hj => by rw [restrictTo,if_pos hj]

open Classical in
def gated (U : ℕ) (s : Bool) (r : Fin 15) (a : ℕ) (u : Grid) (p : Pop) :=
  if live a p then share U s r u else 0

def rankLaw (U : ℕ) (s : Bool) (l : Branch r) (a b : ℕ) (F : ℚ → Pop → ℚ) :=
  invert (edge U s r) (roundL r.val) fun u w =>
    exclude (edge U s r) l w fun T =>
      factors U s l w T a b fun p => F (gated U s r a u p) p

theorem rankLaw_eq (U : ℕ) (s : Bool) (hr : r.val < 14) (κ : State q) (l : Branch r)
    (F : ℚ → Pop → ℚ) :
    umean (Batch r q) (fun v => F (portion U s r κ (bundle l v)) (children κ l v)) =
      rankLaw U s l (population κ 0) (population κ 1) F := by
  classical
  let H := fun (v : Batch r q) (u w : Grid) =>
    if ∀ j < roundL r.val, threshold U s κ l v j ≤ w j then
      F (gated U s r (population κ 0) u (children κ l v)) (children κ l v) else 0
  have e (v : Batch r q) : invert (edge U s r) (roundL r.val) (H v) =
      F (portion U s r κ (bundle l v)) (children κ l v) := by
    unfold H
    rw [invert_at _ _ _ (fun j _ => threshold_le _ _ _ _ _ j)
      (fun u => F (gated U s r (population κ 0) u (children κ l v)) (children κ l v))]
    simp only [gated,share_restrict,portion_rank U s hr]
  refine Eq.trans (umean_congr fun v => (e v).symm) ?_
  rw [invert_mean,rankLaw]
  apply congrArg (invert _ _)
  funext u w
  unfold H
  simp only [← exclude_eq,exclude,signed_mean]
  exact congrArg (signedSum _) (funext fun J => congrArg (signedSum _) (funext fun T =>
    factors_eq U s κ l w T (fun p => F (gated U s r (population κ 0) u p) p)))

/-- Every input here is a population or a single-visitor law. The
same label s is used for all visitors and throughout the continuation. -/
def rankStep (U : ℕ) (s : Bool) (r : Fin 15) (p : Pop) (F : ℚ → Pop → ℚ) :=
  umean (Branch r) fun l => rankLaw U s l (p 0) (p 1) fun x =>
    (transfer r 3)^[p 3] ((transfer r 2)^[p 2] (F x))

theorem local_rank (U : ℕ) (s : Bool) (hr : r.val < 14) (κ : State q)
    (F : ℚ → Pop → ℚ) :
    localStep U s r κ F = rankStep U s r (population κ) F := by
  rw [localStep,rankStep,umean_prod]
  apply umean_congr
  intro l
  rw [← umean_equiv (Equiv.arrowProdEquivProdArrow (Fin q) (fun _ => Branch r) (fun _ => Slot r))]
  exact rankLaw_eq U s hr κ l fun x => (transfer r 3)^[population κ 3]
    ((transfer r 2)^[population κ 2] (F x))

theorem suffix_rank (U : ℕ) (s : Bool) (k : ℕ) (rule : Rule) {n : ℕ}
    (rs : Fin (n+1) → Fin 15) (hr : (rs 0).val < 14) (F : ℕ → ℚ) (κ : State q) :
    suffix U q s k rule rs F (population κ) =
    rankStep U s (rs 0) (population κ) (fun x p =>
      x ^ k * suffix U q s k rule (fun i => rs i.succ)
        (fun j => F (rule (rs 0) (population κ) x + j)) p) :=
  (suffix_step U s k rule rs hr F κ).trans (local_rank U s hr κ _)

/-! Each owner contributes the prefix rank count up to its first
divergence. A foreign visitor contributes a whole book or nothing. -/
open Classical in
def prefixGrid (U : ℕ) (s : Bool) (l x : Branch r) (w : Grid) : Grid :=
  fun j => if agr (roundL r.val) j l.val x.val ∧ agr (roundL r.val) (j+1) l.val x.val
    then w j else edge U s r j

def forbidden (U : ℕ) (s : Bool) (l : Branch r) (w : Grid) :=
  (restricted (edge U s r) w (roundL r.val)).biUnion (sibling l)

theorem fits_prefix (U : ℕ) (s : Bool) (hr : r.val < 14) (l x : Branch r) (a : Slot r)
    (w : Grid) :
    fitsOwner U s l w (x,a) ↔ x.val ∉ forbidden U s l w ∧
      ∀ j < roundL r.val, digit U s r a j + 1 ≤ prefixGrid U s l x w j := by
  classical
  have hx : x.val < 2 ^ roundL r.val := by simpa only [if_pos hr] using x.isLt
  constructor
  · intro h
    constructor
    · intro he
      obtain ⟨j,hj,hxj⟩ := mem_biUnion.mp he
      obtain ⟨hj,lt⟩ := mem_filter.mp hj
      obtain ⟨_,ha,hb⟩ := mem_filter.mp hxj
      have le := h j (mem_range.mp hj)
      simp only [offered,if_pos ha,if_neg hb] at le
      exact lt.not_ge le
    · intro j hj
      rw [prefixGrid]
      split
      next he => simpa only [offered,if_pos he.1,if_pos he.2] using h j hj
      next => exact digit_edge _ _ _ _
  · rintro ⟨miss,h⟩ j hj
    rw [offered]
    split
    next ha =>
      split
      next hb => simpa only [prefixGrid,if_pos (And.intro ha hb)] using h j hj
      next hb =>
        refine le_of_not_gt fun lt => miss (mem_biUnion.mpr ⟨j,?_,?_⟩)
        · exact mem_filter.mpr ⟨mem_range.mpr hj,lt⟩
        · exact mem_filter.mpr ⟨mem_range.mpr hx,ha,hb⟩
    next => exact Nat.zero_le _

def ownerWeight (U : ℕ) (s : Bool) (l x : Branch r) (w : Grid) :=
  if x.val ∈ forbidden U s l w then 0 else ranksBelow U s r (prefixGrid U s l x w)

theorem owner_count (U : ℕ) (s : Bool) (hr : r.val < 14) (l : Branch r)
    (w : Grid) (T : Finset ℕ) (hT : T ⊆ forbidden U s l w) (j : Fin 4) :
    counts U s l w T 0 j =
      ∑ x : Branch r, if nt r.val 0 l.val x.val = j then ownerWeight U s l x w else 0 := by
  classical
  rw [counts,card_filter,Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  have e (a) : pass U s l w T 0 (x,a) ↔ fitsOwner U s l w (x,a) := by
    exact ⟨fun h => (h (by decide)).2 rfl,
      fun h _ => ⟨fun ht => ((fits_prefix U s hr l x a w).mp h).1 (hT ht),fun _ => h⟩⟩
  simp only [e,fits_prefix U s hr,dest,ownerWeight,ranksBelow,card_filter]
  by_cases a : x.val ∈ forbidden U s l w <;> by_cases b : nt r.val 0 l.val x.val = j <;> simp [a,b]

theorem foreign_count (U : ℕ) (s : Bool) (l : Branch r) (w : Grid) (T : Finset ℕ) (j : Fin 4) :
    counts U s l w T 1 j =
      (univ.filter fun x : Branch r => x.val ∉ T ∧ nt r.val 0 l.val x.val = j).card *
        Fintype.card (Slot r) := by
  classical
  rw [counts,card_filter,Fintype.sum_prod_type,card_filter,sum_mul]
  refine sum_congr rfl fun x _ => ?_
  by_cases a : x.val ∈ T <;> by_cases b : nt r.val 0 l.val x.val = j <;> simp [pass,dest,a,b]

/-! XOR symmetry lets the table count only the zero target. -/
theorem xorNull (a b : ℕ) : a ^^^ b = 0 ↔ a = b :=
  ⟨fun h => by have := congrArg (· ^^^ b) h; simpa [Nat.xor_assoc] using this,
    fun h => by rw [h,Nat.xor_self]⟩

theorem agree_zero (L j l x : ℕ) : agr L j l x ↔ agr L j 0 (x ^^^ l) := by
  unfold agr
  rw [← Nat.shiftRight_eq_div_pow,← Nat.shiftRight_eq_div_pow,← Nat.shiftRight_eq_div_pow,
    ← Nat.shiftRight_eq_div_pow,Nat.shiftRight_xor_distrib,Nat.zero_shiftRight,
    eq_comm (a := 0),xorNull,eq_comm]

theorem next_zero (r : ℕ) (c : Fin 4) (l x : ℕ) : nt r c l x = nt r c 0 (x ^^^ l) := by
  have pow : ∃ m : ℕ, ml (r+1) = 2^m := by
    unfold ml
    split_ifs <;> first | exact ⟨1,rfl⟩ | exact ⟨2,rfl⟩ | exact ⟨3,rfl⟩
  obtain ⟨m,hm⟩ := pow
  have e : x % 2^m = l % 2^m ↔ (x ^^^ l) % 2^m = 0 % 2^m := by
    rw [Nat.xor_mod_two_pow,Nat.zero_mod,xorNull]
  simp only [nt,hm,e,xorNull]

def origin (r : Fin 15) : Branch r := ⟨0,by split <;> positivity⟩

theorem branch_lt (hr : r.val < 14) (x : Branch r) : x.val < 2 ^ roundL r.val := by
  simpa only [if_pos hr] using x.isLt

def translateBatch (hr : r.val < 14) (l : Branch r) (q : ℕ) : Equiv.Perm (Batch r q) :=
  let t (v : Batch r q) := fun i =>
    ((⟨(v i).1.val ^^^ l.val,by
      simp only [if_pos hr]
      exact Nat.xor_lt_two_pow (branch_lt hr (v i).1) (branch_lt hr l)⟩ : Branch r), (v i).2)
  have e : LeftInverse t t := by
    intro v
    funext i
    exact Prod.ext (Fin.ext (by simp [t,Nat.xor_assoc])) rfl
  ⟨t,t,e,e⟩

theorem translate_children (hr : r.val < 14) (κ : State q) (l : Branch r) (v : Batch r q) :
    children κ (origin r) (translateBatch hr l q v) = children κ l v := by
  apply congrArg (popAt (group κ))
  funext i
  exact (next_zero r.val (κ i) l.val (v i).1.val).symm

theorem sibling_shift (hr : r.val < 14) (l : Branch r) (j x : ℕ) (hx : x < 2^roundL r.val) :
    x ∈ sibling l j ↔ (x ^^^ l.val) ∈ sibling (origin r) j := by
  simp only [sibling,mem_filter,mem_range,hx,Nat.xor_lt_two_pow hx (branch_lt hr l),true_and]
  exact and_congr (agree_zero _ _ _ _) (not_congr (agree_zero _ _ _ _))

theorem translate_threshold (U : ℕ) (s : Bool) (hr : r.val < 14) (κ : State q)
    (l : Branch r) (v : Batch r q) :
    threshold U s κ (origin r) (translateBatch hr l q v) = threshold U s κ l v := by
  classical
  funext j
  have e (x : ℕ) : covers κ (translateBatch hr l q v) (x ^^^ l.val) ↔ covers κ v x := by
    refine exists_congr fun i => and_congr Iff.rfl ?_
    change (v i).1.val ^^^ l.val = x ^^^ l.val ↔ _
    exact ⟨fun h => by simpa [Nat.xor_assoc] using congrArg (· ^^^ l.val) h,
      fun h => congrArg (· ^^^ l.val) h⟩
  have full : (∀ x ∈ sibling (origin r) j, covers κ (translateBatch hr l q v) x) ↔
      (∀ x ∈ sibling l j, covers κ v x) := by
    constructor
    · exact fun h x hx => (e x).mp (h _ ((sibling_shift hr l j x
        (mem_range.mp (mem_filter.mp hx).1)).mp hx))
    · intro h x hx
      have z := sibling_shift hr l j (x ^^^ l.val)
        (Nat.xor_lt_two_pow (mem_range.mp (mem_filter.mp hx).1) (branch_lt hr l))
      simp only [Nat.xor_assoc,Nat.xor_self,Nat.xor_zero] at z
      simpa only [Nat.xor_assoc,Nat.xor_self,Nat.xor_zero] using
        (e _).mpr (h _ (z.mpr hx))
  rw [threshold,threshold]
  refine if_congr full rfl ?_
  apply Finset.sup_congr rfl
  intro i _
  simp only [offered,translateBatch,Equiv.coe_fn_mk,origin,← agree_zero]

theorem rankLaw_zero (U : ℕ) (s : Bool) (hr : r.val < 14) (κ : State q) (l : Branch r)
    (F : ℚ → Pop → ℚ) :
    rankLaw U s l (population κ 0) (population κ 1) F =
      rankLaw U s (origin r) (population κ 0) (population κ 1) F := by
  rw [← rankLaw_eq U s hr κ,← rankLaw_eq U s hr κ]
  conv => rhs; rw [← umean_equiv (translateBatch hr l q)]
  apply umean_congr
  intro v
  rw [portion_rank U s hr,portion_rank U s hr,translate_children,translate_threshold]

theorem rankStep_zero (U : ℕ) (s : Bool) (hr : r.val < 14) (κ : State q)
    (F : ℚ → Pop → ℚ) :
    rankStep U s r (population κ) F =
    rankLaw U s (origin r) (population κ 0) (population κ 1) (fun x =>
      (transfer r 3)^[population κ 3] ((transfer r 2)^[population κ 2] (F x))) := by
  let _ : Nonempty (Branch r) := ⟨origin r⟩
  exact (umean_congr fun l => rankLaw_zero U s hr κ l _).trans (umean_const _ _)

/-! Recover coefficients for the local dot product. Index by hits,
other low-bit agreements and score. This triangular index gives at most
78 times 24 terms even for the first round. -/
abbrev Cell := (Σ _ : ℕ, ℕ) × ℕ
def cells (m : ℕ) : Finset Cell :=
  ((range (m+1)).sigma fun i => range (m+1-i)) ×ˢ range 24

theorem cells_bound {m : ℕ} (hm : m ≤ 11) : (cells m).card ≤ 78*24 := by
  rw [cells,card_product,card_range,card_sigma]
  simp only [card_range]
  apply Nat.mul_le_mul_right
  interval_cases m <;> decide +kernel

def key (x : ℚ) (p : Pop) : Cell := (⟨p 0,p 2⟩, min 23 (logScore x))
def rebuild (m : ℕ) (i : Cell) : Pop :=
  ![i.1.1,0,i.1.2,m-i.1.1-i.1.2]

theorem group_size (κ : State q) : (group κ).card = population κ 0 + population κ 1 := by
  simp only [group,population,card_filter,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  have aux : ∀ c : Fin 4, (if c ≤ 1 then 1 else 0 : ℕ) =
      (if c = 0 then 1 else 0) + (if c = 1 then 1 else 0) := by decide
  exact aux _

theorem child_shape (κ : State q) (l : Branch r) (v : Batch r q) (x : ℚ) :
    let m := population κ 0 + population κ 1
    let p := children κ l v
    key x p ∈ cells m ∧ rebuild m (key x p) = p := by
  let p := children κ l v
  have one : p 1 = 0 := by
    unfold p children popAt
    apply card_eq_zero.mpr
    apply eq_empty_of_forall_notMem
    intro i hi
    obtain ⟨hg,e⟩ := mem_filter.mp hi
    change nt r.val (κ i) l.val (v i).1.val = 1 at e
    rw [dest_eq l (v i) _ (mem_filter.mp hg).2] at e
    unfold dest nt at e
    split at e <;> [contradiction; split at e <;> contradiction]
  have sum : p 0 + p 1 + p 2 + p 3 = population κ 0 + population κ 1 := by
    rw [← group_size,← Fin.sum_univ_four p]
    simp only [p,children,popAt,card_filter]
    rw [sum_comm]
    simp
  change key x p ∈ cells _ ∧ rebuild _ (key x p) = p
  constructor
  · simp only [key,cells,mem_product,mem_sigma,mem_range]
    omega
  · funext i
    fin_cases i <;> simp [key,rebuild,one]
    omega

def massAt (k : ℕ) (i : Cell) (x : ℚ) (p : Pop) : ℚ :=
  if x ≠ 0 ∧ key x p = i then x^k else 0

def coeff (U : ℕ) (s : Bool) (r : Fin 15) (a b k : ℕ) (i : Cell) :=
  rankLaw U s (origin r) a b (massAt k i)

theorem local_dot (U : ℕ) (s : Bool) (hr : r.val < 14) (κ : State q) (k : ℕ)
    (F : ℕ → Pop → ℚ) :
    let a := population κ 0
    let b := population κ 1
    rankLaw U s (origin r) a b (fun x p =>
      if x = 0 then 0 else x^k * F (min 23 (logScore x)) p) =
      ∑ i ∈ cells (a+b), coeff U s r a b k i * F i.2 (rebuild (a+b) i) := by
  dsimp only
  simp only [coeff,← rankLaw_eq U s hr κ,← umean_mul_right,← umean_sum]
  apply umean_congr
  intro v
  let x := portion U s r κ (bundle (origin r) v)
  let p := children κ (origin r) v
  have h := child_shape κ (origin r) v x
  rw [sum_eq_single_of_mem (key x p) h.1]
  · have eq : rebuild (population κ 0 + population κ 1) (key x p) = p := h.2
    rw [eq]
    by_cases zero : x = 0
    · simp [massAt, x] at zero ⊢
      simp [zero]
    · simp only [massAt,show portion U s r κ (bundle (origin r) v) = x from rfl,
        show children κ (origin r) v = p from rfl,zero,if_false,ne_eq,not_false_eq_true,
        and_self,if_true]
      rfl
  · intro j _ hj
    exact mul_eq_zero_of_left (if_neg fun e => hj e.2.symm) _

theorem portion_bounds (U : ℕ) (s : Bool) (κ : State q) (d : Sample q r) :
    0 ≤ portion U s r κ d ∧ portion U s r κ d ≤ 1 := by
  classical
  let _ : NeZero (if r.val < 14 then 1 else 4) := ⟨by split <;> decide⟩
  let _ : NeZero (if r.val < 2 then 512 else 255) := ⟨by split <;> decide⟩
  exact ⟨umean_nonneg fun a => by split <;> norm_num, umean_le_one_of_ind _⟩

theorem coeff_bounds (U : ℕ) (s : Bool) (hr : r.val < 14) (κ : State q) (k : ℕ) :
    let a := population κ 0
    let b := population κ 1
    (∀ i, 0 ≤ coeff U s r a b k i) ∧ (∑ i ∈ cells (a+b), coeff U s r a b k i) ≤ 1 := by
  dsimp only
  constructor
  · intro i
    rw [coeff,← rankLaw_eq U s hr κ]
    apply umean_nonneg
    intro v
    rw [massAt]
    split
    · exact pow_nonneg (portion_bounds _ _ _ _).1 _
    · exact le_rfl
  · have h := local_dot U s hr κ k (fun _ _ => 1)
    simp only [mul_one] at h
    rw [← h,← rankLaw_eq U s hr κ]
    let _ : Nonempty (Branch r) := ⟨origin r⟩
    let _ : NeZero (if r.val < 14 then 1 else 4) := ⟨by split <;> decide⟩
    let _ : NeZero (if r.val < 2 then 512 else 255) := ⟨by split <;> decide⟩
    refine le_trans (umean_mono ?_) (umean_const _ 1).le
    intro v
    have e := portion_bounds U s κ (bundle (origin r) v)
    split
    · norm_num
    · exact pow_le_one₀ e.1 e.2

/-! Scalar rounding of a local convolution. Work in output units of
2⁻¹⁹⁶. A floor of a coefficient costs at most 2²⁰ units, while the
previous absolute error is charged just once for the whole row. -/
def bracket (x : ℚ) (n E : ℕ) : Prop := n ≤ x ∧ x ≤ (n : ℚ) + E

def truncateCoeff (p : ℚ) := ⌊p * 2^176⌋₊

def roundedDot (S : Finset Cell) (c : Cell → ℚ) (v : Cell → ℕ) :=
  (∑ i ∈ S, truncateCoeff (c i) * v i) / 2^176

theorem floor_bracket (x : ℚ) (hx : 0 ≤ x) :
    bracket x ⌊x⌋₊ 1 :=
  ⟨Nat.floor_le hx,by simpa using (Nat.lt_floor_add_one x).le⟩

theorem coeff_error (c y : ℚ) (v E : ℕ) (hc : 0 ≤ c) (hy : y ≤ 2^196)
    (hv : bracket y v E) :
    let t := (↑(truncateCoeff c * v) : ℚ) / 2^176
    t ≤ c*y ∧ c*y ≤ t + c * E + 2^20 := by
  let d : ℚ := truncateCoeff c / (2:ℚ)^176
  have dc : d ≤ c := (div_le_iff₀ (by positivity)).mpr (Nat.floor_le (by positivity))
  have cd : c ≤ d + 1 / 2^176 := by
    unfold d truncateCoeff
    rw [← add_div,le_div_iff₀ (by positivity)]
    exact (Nat.lt_floor_add_one _).le
  have e : (↑(truncateCoeff c * v) : ℚ) / 2^176 = d * v := by
    rw [Nat.cast_mul,div_mul_eq_mul_div]
  dsimp only
  rw [e]
  constructor
  · exact mul_le_mul dc hv.1 (by positivity) hc
  · have vy : (v : ℚ) ≤ 2^196 := hv.1.trans hy
    calc
      c * y ≤ c * (v + (E : ℚ)) := mul_le_mul_of_nonneg_left hv.2 hc
      _ = c * v + c * E := by ring
      _ ≤ (d + 1 / 2^176) * v + c * E :=
        add_le_add_left (mul_le_mul_of_nonneg_right cd (by positivity)) _
      _ ≤ d * v + c * E + 2^20 := by
        rw [add_mul]
        have h : (1 / (2:ℚ)^176) * v ≤ 2^20 :=
          (mul_le_mul_of_nonneg_left vy (by positivity)).trans (by norm_num)
        linarith only [h]

theorem dot_error (S : Finset Cell) (c y : Cell → ℚ) (v : Cell → ℕ) (E : ℕ)
    (hc : ∀ i, 0 ≤ c i) (hs : ∑ i ∈ S, c i ≤ 1)
    (hy : ∀ i ∈ S, y i ≤ 2^196) (hv : ∀ i ∈ S, bracket (y i) (v i) E) :
    bracket (∑ i ∈ S, c i * y i) (roundedDot S c v) (E + S.card * 2^20 + 1) := by
  let t (i : Cell) := (↑(truncateCoeff (c i) * v i) : ℚ) / 2^176
  have e : roundedDot S c v = ⌊∑ i ∈ S, t i⌋₊ := by
    simp only [roundedDot,t,← sum_div,← Nat.cast_sum,
      ← Nat.cast_ofNat (R := ℚ) (n := 2),← Nat.cast_pow,Nat.floor_div_eq_div]
  have z := floor_bracket (∑ i ∈ S, t i) (sum_nonneg fun i _ => by unfold t; positivity)
  have he (i) (hi : i ∈ S) := coeff_error _ _ _ _ (hc i) (hy i hi) (hv i hi)
  rw [e]
  constructor
  · exact z.1.trans (sum_le_sum fun i hi => (he i hi).1)
  · refine (sum_le_sum (s := S) (fun i hi => (he i hi).2)).trans ?_
    have h := mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg (α := ℚ) E)
    have h' := z.2
    unfold t at h' ⊢
    simp only [sum_add_distrib,← sum_mul,sum_const,nsmul_eq_mul]
    push_cast at *
    linarith only [h,h']

def propagate (r : Fin 15) (p : Pop) (f : Pop → ℚ) :=
  (transfer r 3)^[p 3] ((transfer r 2)^[p 2] f)

theorem propagate_mul (r : Fin 15) (p : Pop) (a : ℚ) (f : Pop → ℚ) (b : Pop) :
    propagate r p (fun t => a * f t) b = a * propagate r p f b := by
  have move (c : Fin 4) (n : ℕ) (g : Pop → ℚ) :
      (transfer r c)^[n] (fun t => a * g t) = fun t => a * (transfer r c)^[n] g t := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [iterate_succ_apply',iterate_succ_apply',ih]
      funext t
      simp only [transfer,← mul_div_assoc,mul_sum]
      congr 1
      exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  unfold propagate
  rw [move,move]

/-- End-to-end directed estimate for a retained score at any nonterminal
round. F gives continuation values in scaled units, zero at discarded
labels. The supplied digits v include the low and outsider transforms. -/
theorem fine_step (U : ℕ) (s : Bool) (hr : r.val < 14) (κ : State q) (k E : ℕ)
    (F : ℕ → Pop → ℚ) (v : Cell → ℕ)
    (ha : population κ 0 < 8)
    (hm : population κ 0 + population κ 1 ≤ if r.val = 0 then 11 else 7)
    (drop : ∀ t, F 79 t = 0)
    (bound : ∀ i ∈ cells (population κ 0 + population κ 1),
      let y := propagate r (population κ) (F i.2) (rebuild (population κ 0 + population κ 1) i)
      y ≤ 2^196 ∧ bracket y (v i) E) :
    let a := population κ 0
    let b := population κ 1
    bracket (localStep U s r κ fun x t => x^k * F (fine r (population κ) x) t)
      (roundedDot (cells (a+b)) (coeff U s r a b k) v) (E + 78*24*2^20 + 1) := by
  have eq (x : ℚ) (p : Pop) :
      propagate r (population κ) (fun t => x^k * F (fine r (population κ) x) t) p =
      if x = 0 then 0 else x^k * propagate r (population κ) (F (min 23 (logScore x))) p := by
    rw [propagate_mul]
    by_cases h : x = 0
    · have z : F 79 = (fun _ => (0:ℚ) * 0) := funext fun t => by rw [drop,zero_mul]
      rw [if_pos h,show fine r (population κ) x = 79 by simp [fine,h],z,propagate_mul,zero_mul,mul_zero]
    · simp only [fine,h,ge_iff_le,not_le.mpr ha,not_lt.mpr hm,
        show r.val ≠ 14 by omega,false_or,if_false]
  dsimp only
  rw [local_rank U s hr,rankStep_zero U s hr]
  change bracket (rankLaw _ _ _ _ _ (fun x p => propagate r (population κ)
    (fun t => x^k * F (fine r (population κ) x) t) p)) _ _
  simp only [eq]
  rw [local_dot U s hr κ k (fun j => propagate r (population κ) (F j))]
  obtain ⟨hc,hs⟩ := coeff_bounds U s hr κ k
  have e := dot_error _ _ (fun i => propagate r (population κ) (F i.2)
    (rebuild (population κ 0 + population κ 1) i)) v E hc hs
    (fun i hi => (bound i hi).1) (fun i hi => (bound i hi).2)
  have size := cells_bound (m := population κ 0 + population κ 1) (by split at hm <;> omega)
  exact ⟨e.1,e.2.trans (add_le_add le_rfl (Nat.cast_le.mpr (by omega)))⟩


/-! Each background draw and seed step costs one unit, regardless of
the number of nonzero destinations. Restrict the continuation to the
correct load, as it is supplied by the next round at that load only. -/
def load (b : Pop) := ∑ j, b j

theorem load_add (b : Pop) (j : Fin 4) : load (addClass b j) = load b + 1 := by
  simp [load,addClass,sum_add_distrib,add_comm]

def average (w : Pop) (d : ℕ) (f : Pop → ℚ) (b : Pop) :=
  (∑ j, (w j : ℚ) * f (addClass b j)) / (d : ℚ)

def rounded (w : Pop) (d : ℕ) (v : Pop → ℕ) (b : Pop) :=
  (∑ j, w j * v (addClass b j)) / d

theorem average_error (w : Pop) {d : ℕ} (hd : 0 < d) (hw : load w = d)
    (f : Pop → ℚ) (v : Pop → ℕ) (E : ℕ) (b : Pop)
    (h : ∀ j, bracket (f (addClass b j)) (v (addClass b j)) E) :
    bracket (average w d f b) (rounded w d v b) (E+1) := by
  have pos : (0:ℚ) < d := by positivity
  have lc : ∑ j, (w j : ℚ) = (d : ℚ) := by exact_mod_cast hw
  let x := ∑ j, w j * v (addClass b j)
  have e : rounded w d v b = ⌊(x : ℚ) / d⌋₊ := (Nat.floor_div_eq_div x d).symm
  have lo : (x : ℚ) / d ≤ average w d f b := by
    unfold average x
    push_cast
    exact div_le_div_of_nonneg_right
      (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i).1 (by positivity)) pos.le
  have hi : average w d f b ≤ (x : ℚ) / d + E := by
    unfold average
    rw [show (x : ℚ) / d + E = (x + (d : ℚ) * E) / d by rw [add_div,mul_comm (d : ℚ),mul_div_cancel_right₀ _ pos.ne']]
    apply div_le_div_of_nonneg_right _ pos.le
    refine (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i).2
      (Nat.cast_nonneg (w i))).trans ?_
    unfold x
    simp only [mul_add,sum_add_distrib,← sum_mul,lc,Nat.cast_sum,Nat.cast_mul]
    exact le_of_eq (by ring)
  have hfloor := floor_bracket ((x:ℚ) / d) (by positivity)
  rw [e]
  refine ⟨hfloor.1.trans lo,hi.trans ?_⟩
  have h' := hfloor.2
  push_cast at h' ⊢
  linarith only [h']

theorem iterate_error (w : Pop) {d : ℕ} (hd : 0 < d) (hw : load w = d)
    (f : Pop → ℚ) (v : Pop → ℕ) (E n : ℕ) (b : Pop)
    (h : ∀ p, load p = load b + n → bracket (f p) (v p) E) :
    bracket ((average w d)^[n] f b) ((rounded w d)^[n] v b) (E+n) := by
  induction n generalizing b with
  | zero => exact h b rfl
  | succ n ih =>
    rw [iterate_succ_apply',iterate_succ_apply',Nat.add_succ]
    apply average_error w hd hw
    intro j
    apply ih
    intro p hp
    apply h
    rw [load_add] at hp
    omega

theorem traffic_load (hr : r.val < 14) (c : Fin 4) :
    load (traffic r c) = 2 ^ roundL r.val := by
  unfold traffic roundL
  split_ifs <;> first | decide | omega

def roundedBackground (r : Fin 15) (c : Fin 4) :=
  rounded (traffic r c) (2 ^ roundL r.val)

def propagateNat (r : Fin 15) (p : Pop) (v : Pop → ℕ) :=
  (roundedBackground r 3)^[p 3] ((roundedBackground r 2)^[p 2] v)

theorem propagate_error (hr : r.val < 14) (p : Pop) (f : Pop → ℚ) (v : Pop → ℕ)
    (E : ℕ) (b : Pop) (h : ∀ t, load t = load b + p 3 + p 2 → bracket (f t) (v t) E) :
    bracket (propagate r p f b) (propagateNat r p v b) (E + p 2 + p 3) := by
  have eq (c) : transfer r c = average (traffic r c) (2 ^ roundL r.val) := by
    funext g t
    simp only [transfer,average,Nat.cast_pow,Nat.cast_ofNat]
  unfold propagate propagateNat roundedBackground
  rw [eq,eq]
  apply iterate_error _ (by positivity) (traffic_load hr 3)
  intro t ht
  apply iterate_error _ (by positivity) (traffic_load hr 2)
  rw [ht]
  exact h

theorem seed_error {U : ℕ} (hu : Lane.Route U) (f : Pop → ℚ) (v : Pop → ℕ)
    (n E : ℕ) (b : Pop) (h : ∀ p, load p = load b + n → bracket (f p) (v p) E) :
    bracket (seed U f n b) ((rounded (weights U) 64)^[n] v b) (E+n) := by
  have e (m : ℕ) : seed U f m = (average (weights U) 64)^[m] f := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [iterate_succ_apply',← ih]
      funext t
      simp only [seed,average,Nat.cast_ofNat]
  rw [e]
  exact iterate_error _ (by decide) (by rcases hu with rfl|rfl|rfl <;> decide) _ _ _ _ _ h


theorem population_load (κ : State q) : load (population κ) = q := by
  simp only [load,population,card_filter]
  rw [sum_comm]
  simp

theorem realize (p : Pop) (hp : load p = q) : ∃ κ : State q, population κ = p := by
  let e : Fin q ≃ (Σ i, Fin (p i)) := Fintype.equivOfCardEq (by
    simp [Fintype.card_sigma,← hp,load])
  refine ⟨fun i => (e i).1,?_⟩
  funext j
  simp only [population,card_filter,← Equiv.sum_comp e.symm,e.apply_symm_apply]
  rw [Fintype.sum_sigma]
  rw [sum_eq_single j]
  · simp
  · intro i _ h; simp [h]
  · simp

theorem rebuild_load (m : ℕ) {i : Cell} (hi : i ∈ cells m) : load (rebuild m i) = m := by
  simp only [cells,mem_product,mem_sigma,mem_range] at hi
  simp [load,Fin.sum_univ_four,rebuild]
  omega

theorem transfer_le (hr : r.val < 14) (c : Fin 4) (n : ℕ) (f : Pop → ℚ) (M : ℚ)
    (h : ∀ t, f t ≤ M) (b : Pop) : (transfer r c)^[n] f b ≤ M := by
  induction n generalizing b with
  | zero => exact h _
  | succ n ih =>
    rw [iterate_succ_apply',transfer,div_le_iff₀ (by positivity)]
    refine (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (ih (addClass b i))
      (Nat.cast_nonneg (traffic r c i))).trans ?_
    rw [← sum_mul,← Nat.cast_sum,show ∑ i, traffic r c i = _ from traffic_load hr c]
    push_cast
    exact (mul_comm _ _).le

def localNat (U : ℕ) (s : Bool) (r : Fin 15) (p : Pop) (k : ℕ) (v : ℕ → Pop → ℕ) :=
  if p 0 ≥ 8 ∨ p 0 + p 1 > (if r.val = 0 then 11 else 7) then 0 else
    roundedDot (cells (p 0+p 1)) (coeff U s r (p 0) (p 1) k)
      fun i => propagateNat r p (v i.2) (rebuild (p 0+p 1) i)

/-- Scalar recurrence on populations. Input error is required only on
populations of this load and on the 24 labels read locally. -/
theorem round_error (U : ℕ) (s : Bool) (hr : r.val < 14) (p : Pop) (hp : load p = q)
    (k E : ℕ) (F : ℕ → Pop → ℚ) (v : ℕ → Pop → ℕ)
    (drop : ∀ t, F 79 t = 0)
    (upper : ∀ j < 24, ∀ t, F j t ≤ 2^196)
    (err : ∀ j < 24, ∀ t, load t = q → bracket (F j t) (v j t) E) :
    bracket (localStep U s r (representative q p) fun x t => x^k * F (fine r p x) t)
      (localNat U s r p k v) (E + q + 78*24*2^20 + 1) := by
  have ep : population (representative q p) = p := by
    rw [representative,dif_pos (realize p hp)]
    exact (realize p hp).choose_spec
  have sz : p 0 + p 1 + p 2 + p 3 = q := by rwa [load,Fin.sum_univ_four] at hp
  unfold localNat
  by_cases b : p 0 ≥ 8 ∨ p 0 + p 1 > (if r.val = 0 then 11 else 7)
  · rw [if_pos b]
    have e (x) : fine r p x = 79 := by
      unfold fine
      exact if_pos (.inr b)
    rw [← localStep_eq U s hr]
    simp [e,drop,umean_const,bracket]
    positivity
  · rw [if_neg b]
    push Not at b
    have B (i : Cell) (hi : i ∈ cells (p 0+p 1)) :
        let t := rebuild (p 0+p 1) i
        let y := propagate r p (F i.2) t
        y ≤ 2^196 ∧ bracket y (propagateNat r p (v i.2) t) (E+q) := by
      have j : i.2 < 24 := mem_range.mp (mem_product.mp hi).2
      refine ⟨transfer_le hr _ _ _ _ (transfer_le hr _ _ _ _ (upper _ j)) _,?_⟩
      have h := propagate_error hr p (F i.2) (v i.2) E (rebuild (p 0+p 1) i) (by
        intro t ht
        rw [rebuild_load _ hi] at ht
        exact err _ j t (by omega))
      exact ⟨h.1,h.2.trans (add_le_add le_rfl (Nat.cast_le.mpr (by omega)))⟩
    have h := fine_step U s hr (representative q p) k (E+q) F
      (fun i => propagateNat r p (v i.2) (rebuild (p 0+p 1) i))
    rw [ep] at h
    exact h b.1 b.2 drop B


theorem chain_bounds (U : ℕ) (s : Bool) (k : ℕ) (score : Score q)
    (n : ℕ) (rs : Fin n → Fin 15) (κ : State q) (F : ℕ → ℚ) (M : ℚ)
    (h : ∀ j, 0 ≤ F j ∧ F j ≤ M) :
    0 ≤ chain U s k score n rs κ F ∧ chain U s k score n rs κ F ≤ M := by
  induction n generalizing κ F with
  | zero => exact h _
  | succ n ih =>
    rw [chain]
    have b (d : Sample q (rs 0)) := ih (fun i => rs i.succ) (nextState _ κ d)
      (fun j => F (score (rs 0) κ (portion U s (rs 0) κ d) + j)) (fun _ => h _)
    have : Nonempty (Branch (rs 0)) := ⟨origin _⟩
    let _ : NeZero (if (rs 0).val < 14 then 1 else 4) := ⟨by split <;> decide⟩
    let _ : NeZero (if (rs 0).val < 2 then 512 else 255) := ⟨by split <;> decide⟩
    refine ⟨umean_nonneg fun d => mul_nonneg (pow_nonneg (portion_bounds _ _ _ _).1 _) (b d).1,?_⟩
    refine le_trans (umean_mono ?_) (umean_const _ M).le
    intro d
    have e := portion_bounds U s κ d
    exact (mul_le_of_le_one_left (b d).1 (pow_le_one₀ e.1 e.2)).trans (b d).2

/-- Scalar reference for the 384-bit lanes. The last round still uses
the exact mean. A packed certificate need only match these integers. -/
def scalar (U q : ℕ) (s : Bool) (k : ℕ) :
    (n : ℕ) → (Fin (n+1) → Fin 15) → (ℕ → ℚ) → Pop → ℕ
  | 0, rs, F, p => ⌊suffix U q s k fine rs F p⌋₊
  | n+1, rs, F, p => localNat U s (rs 0) p k fun j =>
      scalar U q s k n (fun i => rs i.succ) (fun t => F (j+t))

def cost (q n : ℕ) := 1 + n*(q+78*24*2^20+1)

theorem scalar_error (U : ℕ) (s : Bool) (k n : ℕ) (rs : Fin (n+1) → Fin 15)
    (hr : ∀ i, i.val < n → (rs i).val < 14)
    (p : Pop) (hp : load p = q) (F : ℕ → ℚ) (ok : ∀ j, 0 ≤ F j ∧ F j ≤ 2^196)
    (drop : ∀ j ≥ 79, F j = 0) :
    bracket (suffix U q s k fine rs F p) (scalar U q s k n rs F p) (cost q n) := by
  induction n generalizing p F with
  | zero =>
    rw [scalar]
    rw [show cost q 0 = 1 by simp [cost]]
    exact floor_bracket _ (chain_bounds U s k (byPop fine) 1 rs (representative q p) F _ ok).1
  | succ n ih =>
    let tail := fun i : Fin (n+1) => rs i.succ
    let A := fun j => suffix U q s k fine tail (fun t => F (j+t))
    let v := fun j => scalar U q s k n tail (fun t => F (j+t))
    have z (t) : A 79 t = 0 := by
      have e := chain_bounds U s k (byPop fine) _ tail (representative q t)
        (fun i => F (79+i)) 0 (fun j => by simp [drop _ (by omega : 79 ≤ 79+j)])
      exact le_antisymm e.2 e.1
    have upper (j : ℕ) (_ : j < 24) (t) : A j t ≤ 2^196 :=
      (chain_bounds U s k (byPop fine) _ tail (representative q t)
        (fun i => F (j+i)) _ (fun _ => ok _)).2
    have e (j : ℕ) (_ : j < 24) (t) (ht : load t = q) : bracket (A j t) (v j t) (cost q n) :=
      ih tail (fun i hi => hr i.succ (by simpa)) t ht _ (fun _ => ok _)
        (fun a ha => drop _ (by omega))
    have first := hr 0 (by simp)
    have eq : population (representative q p) = p := by
      rw [representative,dif_pos (realize p hp)]
      exact (realize p hp).choose_spec
    have step := suffix_step U s k fine rs first F (representative q p)
    rw [eq] at step
    rw [step,scalar,show cost q (n+1) = cost q n + q + 78*24*2^20 + 1 by unfold cost; ring]
    exact round_error U s first p hp k _ A v z upper e


def test (j t : ℕ) : ℚ := 2^196 * if t = j then 1 else 0

def laneNat (U q k j : ℕ) (s : Bool) :=
  (rounded (weights U) 64)^[q] (scalar U q s k 14 id (test j)) 0

def bucketNat (U q k j : ℕ) :=
  (3 * laneNat U q k j true + 5 * laneNat U q k j false) / 8

theorem lane_error {U : ℕ} (hu : Lane.Route U) (s : Bool) (q k j : ℕ) (hj : j < 79) :
    bracket (seed U (eval U q s k fine (test j)) q 0)
      (laneNat U q k j s) (cost q 14 + q) := by
  apply seed_error hu
  intro p hp
  simp [load] at hp
  exact scalar_error U s k 14 id (fun i hi => hi) p hp _ (fun t => by
    unfold test
    split <;> norm_num) (fun t ht => by simp [test,show t ≠ j by omega])

theorem mix_error {x y : ℚ} {v w E : ℕ} (a : bracket x v E) (b : bracket y w E) :
    bracket ((3*x + 5*y)/8) ((3*v + 5*w)/8) (E+1) := by
  have e := floor_bracket (↑(3*v+5*w : ℕ) / (8:ℕ)) (by positivity)
  rw [Nat.floor_div_eq_div] at e
  unfold bracket at *
  push_cast at *
  constructor <;> linarith only [a.1,a.2,b.1,b.2,e.1,e.2]

theorem bucket_error {U : ℕ} (hu : Lane.Route U) (hq : q ≤ 28) (k j : ℕ) (hj : j < 79) :
    bracket (bucket U (q := q) (byPop fine) j k) (bucketNat U q k j) Clip.err := by
  have eq : bucket U (q := q) (byPop fine) j k =
      value U (q := q) k (byPop fine) (test j) := by
    rw [bucket,← score_eq hu,← score_eq hu,← umean_mul_left]
    exact umean_congr fun z => mul_left_comm _ _ _
  rw [eq,value_seed hu]
  have h := mix_error (lane_error hu true q k j hj) (lane_error hu false q k j hj)
  have size : cost q 14 + q + 1 ≤ Clip.err := by unfold cost Clip.err; omega
  exact ⟨h.1,h.2.trans (add_le_add le_rfl (Nat.cast_le.mpr size))⟩


theorem bins_of_scalar {U : ℕ} (hu : Lane.Route U) (hq : q ≤ 28) (active : ℕ → Bool)
    (rs : List ℕ) (packed : ℕ → ℕ)
    (checks : ∀ k ≤ 2, Fold.verifyFine (packed k) k rs = true)
    (digits : ∀ j < 79, ∀ k ≤ 2, Fold.takeBin (packed k) j 384 = bucketNat U q k j) :
    Marginal.Bins (fun z : World U q => X z.1 z.2) (rs.filter active) (Marginal.uniform _) := by
  apply packed_bins hu active rs packed checks
  intro j hj k hk
  dsimp only
  rw [digits j hj k hk,Nat.cast_add]
  exact bucket_error hu hq k j hj

/-- Total error envelope, with a factor five on the starting group and
one extra floor for the mixture of the two lane labels. -/
theorem fine_allowance :
    13*(78*24*2^20 + 30) + 5 + 5*(78*24*2^20 + 29) + 11 ≤ Clip.err := by decide

end
end Pair54.Row.Live
