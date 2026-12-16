-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.S54W.CDF10
import ShrincsGolfCandidate.S54W.Cuts10

section
set_option Elab.async false
set_option maxHeartbeats 3000000
namespace Pair54.Row.CDF
open ShrincsGolfCandidate.CodeW (umean umean_prod umean_const umean_congr)

def box (i j k l : Nat) (w : List Nat) : Nat :=
  if w.getD 0 0 < i ∧ w.getD 1 0 < j ∧ w.getD 2 0 < k ∧ w.getD 3 0 < l then 1 else 0
def tally (ws : Words) (i j k l : Nat) := (ws.map (box i j k l)).sum

theorem atom (i j k l : Nat) (w : List Nat) :
    box (i+1) (j+1) k l w + box i j k l w =
    box (i+1) j k l w + box i (j+1) k l w +
    (if w.getD 0 0 = i ∧ w.getD 1 0 = j ∧ w.getD 2 0 < k ∧ w.getD 3 0 < l then 1 else 0) := by
  unfold box
  split_ifs <;> omega

theorem step (ws : Words) (i j k l : Nat) :
    tally ws (i+1) (j+1) k l + tally ws i j k l =
    tally ws (i+1) j k l + tally ws i (j+1) k l + mass ws i j k l := by
  unfold tally mass
  simp only [List.countP_eq_length_filter, List.filter_filter]
  induction ws with
  | nil => simp
  | cons w ws ih =>
    simp only [List.map_cons, List.sum_cons, List.filter_cons, Bool.and_eq_true, below, atD,
      decide_eq_true_eq, beq_iff_eq] at *
    have eq := atom i j k l w
    split <;> (try simp only [List.length_cons]) <;> split at eq <;> omega

theorem edges (ws : Words) (i j k l : Nat) (h : i = 0 ∨ j = 0) :
    tally ws i j k l = 0 := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    change box i j k l w + tally ws i j k l = 0
    rw [ih]; rcases h with rfl|rfl <;> simp [box]

theorem lookup {ws T A B C D} (g : Grid ws T A B C D) {i j k l : Nat}
    (hi : i < A) (hj : j < B) (hk : k < C) (hl : l < D) :
    read T i j k l = tally ws i j k l := by
  have check (x y : Nat) (hx : x < A) (hy : y < B) := by
    have e := g x hx
    simp only [block,line,List.all_eq_true,List.mem_range] at e
    exact e y hy k hk l hl
  induction i generalizing j with
  | zero =>
    rw [edges _ _ _ _ _ (Or.inl rfl)]
    simpa using check 0 j hi hj
  | succ i ui =>
    induction j with
    | zero =>
      rw [edges _ _ _ _ _ (Or.inr rfl)]
      simpa using check (i+1) 0 hi hj
    | succ j uj =>
      have e := check (i+1) (j+1) hi hj
      simp only [beq_iff_eq, Nat.succ_ne_zero, Bool.or_eq_true, or_self,
        if_false, Nat.add_sub_cancel] at e
      rw [ui (by omega) (by omega), uj (by omega), ui (by omega) hj] at e
      have r := step ws i j k l
      omega

theorem sum_tally {ws : Words} {n : Nat} (h : ws.length = n) (i j k l : Nat) :
    (∑ a : Fin n, box i j k l (ws.getD a.val [])) = tally ws i j k l := by
  subst n
  unfold tally
  have e := List.sum_ofFn (f := box i j k l ∘ ws.get)
  rw [← List.map_ofFn, List.ofFn_get] at e
  rw [e]
  apply Finset.sum_congr rfl
  intro a _
  simp [List.getD_eq_getElem?_getD, a.isLt]

def event (U : Nat) (s : Bool) (r : Fin 15) (i j k l : Nat) (a : Slot r) : ℚ :=
  if digit U s r a 0 < i ∧ digit U s r a 1 < j ∧ digit U s r a 2 < k ∧
     digit U s r a 3 < l then 1 else 0

theorem prob {U : Nat} {s : Bool} {r : Fin 15} (hr : r.val < 2)
    {T A B C D} (g : Grid (book U s r.val) T A B C D) {i j k l : Nat}
    (hi : i < A) (hj : j < B) (hk : k < C) (hl : l < D) :
    umean (Slot r) (event U s r i j k l) = (read T i j k l : ℚ) / 512 := by
  rw [lookup g hi hj hk hl, ← sum_tally (book_size U s r) i j k l, umean_prod]
  have h (x : Fin (if r.val < 14 then 1 else 4)) :
      umean (Fin (if r.val < 2 then 512 else 255)) (fun y => event U s r i j k l (x,y)) =
      (↑(∑ y : Fin (if r.val < 2 then 512 else 255),
        box i j k l ((book U s r.val).getD y.val [])) : ℚ) / 512 := by
    unfold umean
    rw [Fintype.card_fin, Nat.cast_sum]
    congr 1
    · apply Finset.sum_congr rfl
      intro y _
      simp [event, digit, box]
    · simp [hr]
  have : Nonempty (Fin (if r.val < 14 then 1 else 4)) :=
    ⟨⟨0, by split <;> decide⟩⟩
  rw [umean_congr h, umean_const]

theorem heads (U : Nat) (s : Bool) :
    Grid (book U s 0) Head0.ranks 6 8 10 10 ∧
    (if U = 16 then
       (if s then Grid (book U s 1) Split.ranks1 7 8 9 7
        else Grid (book U s 1) Split.ranks0 8 8 9 7)
     else Grid (book U s 1) Head1.ranks 9 9 8 5) := by
  refine ⟨initial,?_⟩
  split_ifs with h e
  · simpa only [book, h, e, if_true, if_false, Nat.one_ne_zero] using narrowSynth
  · simpa [book, h, e] using narrowRaw
  · simpa only [book, h, if_true, if_false, Nat.one_ne_zero] using broad
end Pair54.Row.CDF
end

section
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 512
namespace Pair54.Row
open ShrincsGolfCandidate.CodeW (Pth umean umean_add umean_congr umean_mono
  umean_nonneg umean_mul_left child)
open Loss (weight clip_id gap units floor_loss total credit restricted)
noncomputable section
variable {U q : Nat}

def SplitLe (U q : Nat) (a b c : ℚ) : Prop :=
  ∃ wt : Draw U q → Pth U → ℚ,
    (∀ H p, 0 ≤ wt H p ∧ wt H p ≤ 1) ∧
    umean (Draw U q) (fun H => umean (Pth U) fun p => (1-wt H p) * X H p) ≤ a ∧
    umean (Draw U q) (fun H => umean (Pth U) fun p => (wt H p * X H p)^2) ≤ b ∧
    off (fun H p z => (wt H p * X H p) * (wt H z * X H z)) ≤ c

theorem off_add (f g : Cost U q) :
    off (fun H p r => f H p r + g H p r) = off f + off g := by
  unfold off
  rw [← umean_add]
  apply umean_congr
  intro H
  rw [← umean_add]
  apply umean_congr
  intro p
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun r _ => by by_cases h : r = p <;> simp [h]

def owner2 (p : Pth U) := child 1 (child 0 p.1.val (p.2 0).val) (p.2 1).val
-- These are supersets of the selected families. No loss on the diagonal enters off.
def fork (t : ℚ) : Cost U q := fun H p r =>
  if p.2 13 = r.2 13 then 0 else gap t (X H p) (X H r)
def early (t : ℚ) : Cost U q := fun H p r =>
  if p.2 13 = r.2 13 ∧ owner2 p = owner2 r then gap t (X H p) (X H r) else 0
def late (t : ℚ) : Cost U q := fun H p r =>
  if p.2 13 = r.2 13 ∧ owner2 p ≠ owner2 r then gap t (X H p) (X H r) else 0

def clipped (t : ℚ) : Cost U q := fun H p r => min (X H p) t * min (X H r) t
theorem decompose (t : ℚ) (H : Draw U q) (p r : Pth U) :
    clipped t H p r + fork t H p r + early t H p r + late t H p r =
    X H p * X H r := by
  by_cases h : p.2 13 = r.2 13 <;> by_cases k : owner2 p = owner2 r <;>
    simp [clipped, fork, early, late, gap, h, k]

theorem split_of_losses {t h l raw f a b : ℚ} (ht : 0 ≤ t)
    (mh : umean (Draw U q) (fun H => umean (Pth U) fun p => X H p - min (X H p) t) ≤ h)
    (ml : umean (Draw U q) (fun H => umean (Pth U) fun p => min (X H p) t ^ 2) ≤ l)
    (mp : PairLe U q raw)
    (mf : f ≤ off (U := U) (q := q) (fork t))
    (ma : a ≤ off (U := U) (q := q) (early t))
    (mb : b ≤ off (U := U) (q := q) (late t)) :
    SplitLe U q h l (raw-f-a-b) := by
  refine ⟨fun H p => weight t (X H p), fun _ _ => (clip_id ht).1, ?_, ?_, ?_⟩
  · refine le_trans (le_of_eq (umean_congr fun H => umean_congr fun p => ?_)) mh
    change (1-weight t (X H p)) * X H p = _
    rw [sub_mul, one_mul, (clip_id ht).2]
  · refine le_trans (le_of_eq (umean_congr fun H => umean_congr fun p => ?_)) ml
    exact congrArg (fun z : ℚ => z ^ 2) (clip_id ht).2
  · have total : off (U := U) (q := q) (clipped t) + off (fork t : Cost U q) +
        off (early t : Cost U q) + off (late t : Cost U q) ≤ raw := by
      rw [← off_add, ← off_add, ← off_add]
      exact le_trans (le_of_eq (congrArg (off (U := U) (q := q))
        (funext fun H => funext fun p => funext fun r => decompose t H p r))) mp
    have goal : off (clipped t : Cost U q) ≤ raw-f-a-b := by linarith
    refine le_trans (le_of_eq (umean_congr fun H => umean_congr fun p =>
      Finset.sum_congr rfl fun r _ => ?_)) goal
    by_cases hr : r = p
    · simp [hr]
    simp only [if_neg hr]
    exact congrArg₂ (· * ·) (clip_id (x := X H p) ht).2 (clip_id (x := X H r) ht).2
theorem split_cell {a b raw f x y bound : Nat} {u v w : List Nat} {h l : ℚ}
    (check : Clip.pair a b raw f x y bound u v w = true)
    (mh : umean (Draw U q) (fun H => umean (Pth U) fun p =>
      X H p - min (X H p) ((a : ℚ)/b)) ≤ h)
    (ml : umean (Draw U q) (fun H => umean (Pth U) fun p => min (X H p) ((a : ℚ)/b) ^ 2) ≤ l)
    (mp : PairLe U q (units 320 raw))
    (hf : total a b u ≤ off (fork ((a : ℚ)/b) : Cost U q))
    (he : total a b v ≤ off (early ((a : ℚ)/b) : Cost U q))
    (hl : total a b w ≤ off (late ((a : ℚ)/b) : Cost U q)) :
    SplitLe U q h l (units 320 bound) := by
  simp only [Clip.pair, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at check
  obtain ⟨⟨⟨⟨hb,rfl⟩,rfl⟩,rfl⟩,rfl⟩ := check
  have out := split_of_losses (t := (a : ℚ)/b) (by positivity) mh ml mp
    ((floor_loss a b u hb).trans hf) ((floor_loss a b v hb).trans he)
    ((floor_loss a b w hb).trans hl)
  convert out using 1
  unfold units
  push_cast
  ring
theorem off_mono {f g : Cost U q} (h : ∀ H p r, f H p r ≤ g H p r) :
    off f ≤ off g := by
  refine umean_mono fun H => umean_mono fun p => Finset.sum_le_sum fun r _ => ?_
  by_cases e : r = p
  · simp [e]
  · simpa only [if_neg e] using h H p r

theorem off_nn {f : Cost U q} (h : ∀ H p r, 0 ≤ f H p r) : 0 ≤ off f := by
  refine umean_nonneg fun H => umean_nonneg fun p => Finset.sum_nonneg fun r _ => ?_
  split
  · exact le_rfl
  · exact h H p r

theorem off_mul (c : ℚ) (f : Cost U q) :
    off (fun H p r => c * f H p r) = c * off f := by
  unfold off
  rw [← umean_mul_left]
  apply umean_congr
  intro H
  rw [← umean_mul_left]
  apply umean_congr
  intro p
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun r _ => by by_cases e : r = p <;> simp [e]

def spend (t : ℚ) (w : Cost U q) : Cost U q :=
  fun H p r => w H p r * gap t (X H p) (X H r)

-- A class may use any fraction of the remaining mass of a particular
-- ordered pair. Both moment inequalities must use the same w and z.
def Counts : List Nat → Cost U q → Prop
  | [], left => ∀ H p r, 0 ≤ left H p r
  | n :: ns, left => ∃ w z : Cost U q,
    (∀ H p r, 0 ≤ w H p r) ∧
    (∀ H p r, z H p r ≤ X H p * X H r) ∧
    units 256 (n % 2^264) ≤ off (fun H p r => w H p r * z H p r) ∧
    off (fun H p r => if 0 < z H p r then w H p r else 0) ≤ units 256 (n >>> 264) ∧
    Counts ns (fun H p r => left H p r - w H p r)

theorem spend_nn {t : ℚ} (ht : 0 ≤ t) {w : Cost U q}
    (hw : ∀ H p r, 0 ≤ w H p r) : 0 ≤ off (spend t w) := by
  refine off_nn fun H p r => mul_nonneg (hw H p r) ?_
  exact sub_nonneg.mpr (mul_le_mul (min_le_left _ _) (min_le_left _ _)
    (le_min (nn _ _) ht) (nn _ _))

theorem counted {a b : Nat} {xs : List Nat} {left : Cost U q}
    (hc : Counts xs left) :
    total a b xs ≤ off (spend ((a : ℚ)/b) left) := by
  let t := (a : ℚ)/b
  have ht : 0 ≤ t := by unfold t; positivity
  induction xs generalizing left with
  | nil =>
    rw [Counts] at hc
    exact spend_nn ht hc
  | cons n ns ih =>
    rw [Counts] at hc
    obtain ⟨w,z,hw,hz,hm,hp,rest⟩ := hc
    have one : credit a b n ≤ off (spend t w) := by
      refine max_le (spend_nn ht hw) (sub_le_iff_le_add.mpr ?_)
      refine hm.trans (le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left hp (sq_nonneg t))))
      rw [← off_mul, ← off_add]
      refine off_mono fun H p r => ?_
      have h := restricted ht (nn H p)
        (nn H r) (hz H p r)
      have k := mul_le_mul_of_nonneg_left ((le_max_right _ _).trans h) (hw H p r)
      rw [mul_sub] at k
      unfold spend
      by_cases e : 0 < z H p r
      · simpa only [if_pos e, mul_comm (w H p r) (t^2)] using sub_le_iff_le_add.mp k
      · simpa only [if_neg e, mul_zero] using sub_le_iff_le_add.mp k
    change credit a b n + total a b ns ≤ _
    refine (add_le_add one (ih rest)).trans_eq ?_
    rw [← off_add]
    apply congrArg off
    funext H p r
    unfold spend
    ring

def forkShare : Cost U q := fun _ p r => if p.2 13 = r.2 13 then 0 else 1
def earlyShare : Cost U q := fun _ p r =>
  if p.2 13 = r.2 13 ∧ owner2 p = owner2 r then 1 else 0
def lateShare : Cost U q := fun _ p r =>
  if p.2 13 = r.2 13 ∧ owner2 p ≠ owner2 r then 1 else 0

theorem split_counted {a b raw f x y bound : Nat} {u v w : List Nat} {h l : ℚ}
    (check : Clip.pair a b raw f x y bound u v w = true)
    (mh : umean (Draw U q) (fun H => umean (Pth U) fun p =>
      X H p - min (X H p) ((a : ℚ)/b)) ≤ h)
    (ml : umean (Draw U q) (fun H => umean (Pth U) fun p => min (X H p) ((a : ℚ)/b) ^ 2) ≤ l)
    (mp : PairLe U q (units 320 raw))
    (hf : Counts u (forkShare : Cost U q))
    (he : Counts v (earlyShare : Cost U q))
    (hl : Counts w (lateShare : Cost U q)) :
    SplitLe U q h l (units 320 bound) := by
  refine split_cell check mh ml mp ((counted hf).trans_eq ?_)
    ((counted he).trans_eq ?_) ((counted hl).trans_eq ?_)
  all_goals
    apply congrArg off
    funext H p r
    simp only [spend, forkShare, earlyShare, lateShare, fork, early, late]
    split <;> simp

theorem owner2_eq (p : Pth U) : owner2 p = own p 2 := rfl
end
end Pair54.Row
end

section
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option exponentiation.threshold 512
namespace Pair54.Row
open Window
open Loss (units)
open ShrincsGolfCandidate.CodeW (Pth umean umean_prod)
noncomputable section

def coverage {U q : Nat} (z : Draw U q × Pth U) := X z.1 z.2
def Inputs (U q i : Nat) (s : Source) : Prop :=
  marginal U q 1 ≤ units 200 s.mean ∧ marginal U q 2 ≤ units 232 s.sec ∧
  Marginal.Bins (coverage (U := U) (q := q)) s.bins (Marginal.uniform _) ∧
  (2 ≤ q → Laws U q (selected q i)) ∧
  Counts s.fork (forkShare : Cost U q) ∧
  Counts s.next2 (earlyShare : Cost U q) ∧
  Counts s.next3 (lateShare : Cost U q)

theorem split_entry {U i j a b h l p : Nat} {s : Source} (hu : Lane.Route U)
    (hi : i < 3) (hj : j < 28) (hs : s = source7 i (j+1))
    (hc : Clip.clip a b s.sec s.mean h l s.bins = true)
    (hp : Clip.pair a b s.raw s.f s.x s.y p s.fork s.next2 s.next3 = true)
    (hin : Inputs U (j+1) i s) :
    SplitLe U (j+1) (units 140 h) (units 165 l) (units 320 p) := by
  obtain ⟨hm,hv,hb,law,hf,he,ht⟩ := hin
  have mi : Marginal.Inputs (coverage (U := U) (q := j+1)) s := by
    refine ⟨?_,?_,hb⟩
    · rw [← marginal_eq hu] at hm
      simp only [pow_one] at hm
      exact hm
    · rw [← marginal_eq hu] at hv
      exact hv
  obtain ⟨m,x,y⟩ := Marginal.marginals (x := coverage (U := U) (q := j+1)) hc (fun z => nn z.1 z.2) mi
  obtain ⟨mh,ml⟩ := clip_round (s := s) hc m x y
  rw [umean_prod] at mh ml
  refine split_counted hp mh ml ?_ hf he ht
  rw [hs]
  exact all_raw (by omega) (by omega) hi law

def owners (i : Nat) := 16 * 2^i
def records (i : Nat) := if i == 2 then src2New else if i == 1 then src1New else src0New
def bound (x : List Table) (i j k e : Nat) :=
  units e (((x.getD i []).getD j []).getD k 0)

def Valid (x : List Table) : Prop :=
  ∀ i < 3, ∀ j < 28, SplitLe (owners i) (j+1)
    (bound x i j 0 140) (bound x i j 1 165) (bound x i j 2 320)

def Assumptions : Prop :=
  ∀ i < 3, ∀ j < 28, Inputs (owners i) (j+1) i (source7 i (j+1))

theorem routes (hin : Assumptions) : Valid dataNew := by
  intro i hi j hj
  have h : Lane.Route (owners i) ∧ ∃ a b, linked a b (records i) (dataNew.getD i []) ∧
      (dataNew.getD i []).length = 28 := by
    interval_cases i
    · exact ⟨Or.inl rfl,_,_,link0New,routes9.2.2.2.1⟩
    · exact ⟨Or.inr (Or.inl rfl),_,_,link1New,routes9.2.1.2.1⟩
    · exact ⟨Or.inr (Or.inr rfl),_,_,link2New,routes9.1.2.1⟩
  obtain ⟨hu,a,b,hk,hlen⟩ := h
  obtain ⟨s,h,l,p,hs,hv⟩ := entry9 hk j (by rwa [hlen])
  have eq : source7 i (j+1) = s := by
    unfold source7
    simp only [Nat.add_sub_cancel]
    unfold records at hs
    rw [List.getD_eq_getElem?_getD, hs]; rfl
  obtain ⟨hc,hp⟩ := linked_at hk hs hv
  have facts := hin i hi j hj
  rw [eq] at facts
  have cell := split_entry hu hi hj eq.symm hc hp facts
  have ve : (dataNew.getD i []).getD j [] = [h,l,p] := by
    rw [List.getD_eq_getElem?_getD,hv]; rfl
  unfold bound
  rw [ve]
  exact cell

def Gate (w : Table) (r d c a b weak z limit : ℚ) : Prop :=
  ∃ x, Valid x ∧ fullSize w = true ∧ value9 x w r d c a b weak z limit
def Gates : Prop :=
  Gate weightsG (scaled scaleG rG) (scaled scaleG dG) (scaled scaleG cG) (scaled scaleG aG) (scaled scaleG bG) (scaled scaleG wG) (scaled scaleG fG) (scaled scaleG tG) ∧
  Gate weightsH (scaled scaleH rH) (scaled scaleH dH) (scaled scaleH cH) (scaled scaleH aH) (scaled scaleH bH) (scaled scaleH wH) (scaled scaleH fH) (scaled scaleH tH) ∧
  Gate weightsI (scaled scaleI rI) (scaled scaleI dI) (scaled scaleI cI) (scaled scaleI aI) (scaled scaleI bI) (scaled scaleI wI) (scaled scaleI fI) (scaled scaleI tI) ∧
  Gate weightsJ (scaled scaleJNew rJNew) (scaled scaleJNew dJNew) (scaled scaleJNew cJNew) (scaled scaleJNew aJNew) (scaled scaleJNew bJNew) (scaled scaleJNew wJNew) (scaled scaleJNew fJNew) (scaled scaleJNew tJNew) ∧
  Gate weightsK (scaled scaleKNew rKNew) (scaled scaleKNew dKNew) (scaled scaleKNew cKNew) (scaled scaleKNew aKNew) (scaled scaleKNew bKNew) (scaled scaleKNew wKNew) (scaled scaleKNew fKNew) (scaled scaleKNew tKNew) ∧
  Gate weightsL (scaled scaleLNew rLNew) (scaled scaleLNew dLNew) (scaled scaleLNew cLNew) (scaled scaleLNew aLNew) (scaled scaleLNew bLNew) (scaled scaleLNew wLNew) (scaled scaleLNew fLNew) (scaled scaleLNew tLNew) ∧
  Gate weightsM (scaled scaleMNew rMNew) (scaled scaleMNew dMNew) (scaled scaleMNew cMNew) (scaled scaleMNew aMNew) (scaled scaleMNew bMNew) (scaled scaleMNew wMNew) (scaled scaleMNew fMNew) (scaled scaleMNew tMNew) ∧
  Gate weightsN (scaled scaleNNew rNNew) (scaled scaleNNew dNNew) (scaled scaleNNew cNNew) (scaled scaleNNew aNNew) (scaled scaleNNew bNNew) (scaled scaleNNew wNNew) (scaled scaleNNew fNNew) (scaled scaleNNew tNNew) ∧
  Gate weightsO (scaled scaleONew rONew) (scaled scaleONew dONew) (scaled scaleONew cONew) (scaled scaleONew aONew) (scaled scaleONew bONew) (scaled scaleONew wONew) (scaled scaleONew fONew) (scaled scaleONew tONew)
theorem gates (hin : Assumptions) : Gates := by
  have h := routes hin
  exact ⟨⟨dataNew,h,sizeG,values9.1⟩,
   ⟨dataNew,h,sizeH,values9.2.1⟩,
   ⟨dataNew,h,sizeI,values9.2.2.1⟩,
   ⟨dataNew,h,sizeJ,values9.2.2.2.1⟩,
   ⟨dataNew,h,sizeK,values9.2.2.2.2.1⟩,
   ⟨dataNew,h,sizeL,values9.2.2.2.2.2.1⟩,
   ⟨dataNew,h,sizeM,values9.2.2.2.2.2.2.1⟩,
   ⟨dataNew,h,sizeN,values9.2.2.2.2.2.2.2.1⟩,
   ⟨dataNew,h,sizeO,values9.2.2.2.2.2.2.2.2⟩⟩
end
end Pair54.Row
end

section
set_option Elab.async false
set_option maxHeartbeats 2500000
namespace Pair54.Row
open ShrincsGolfCandidate.CodeW (Pth roundL umean umean_congr umean_equiv umean_const)
open Lane
noncomputable section
namespace CDF
abbrev Box := Fin 4 → Nat
def grid (U : Nat) (s : Bool) (r : Fin 15) :=
  if r.val = 0 then Head0.ranks else if U = 16 then
    (if s then Split.ranks1 else Split.ranks0) else Head1.ranks
def size (U : Nat) (s : Bool) (r : Fin 15) : Box :=
  if r.val = 0 then ![6,8,10,10] else if U = 16 then
    (if s then ![7,8,9,7] else ![8,8,9,7]) else ![9,9,8,5]

theorem good (U : Nat) (s : Bool) (r : Fin 15) (hr : r.val < 2) :
    Grid (book U s r.val) (grid U s r) (size U s r 0) (size U s r 1)
      (size U s r 2) (size U s r 3) := by
  have h := heads U s
  rcases (show r = 0 ∨ r = 1 by omega) with rfl|rfl
  · exact h.1
  · have g := h.2
    unfold grid size
    simp only [Fin.val_one, Nat.one_ne_zero, if_false]
    split_ifs at g ⊢ <;> exact g

def test (U : Nat) (s : Bool) (r : Fin 15) (x : Box) :=
  event U s r (x 0) (x 1) (x 2) (x 3)

theorem both (U : Nat) (s : Bool) (r : Fin 15) (x y : Box) (a : Slot r) :
    test U s r x a * test U s r y a = test U s r (x ⊓ y) a := by
  simp only [test,event,Pi.inf_apply, lt_inf_iff]
  split_ifs <;> first | norm_num; done | tauto

def count (U : Nat) (s : Bool) (r : Fin 15) (x : Box) :=
  read (grid U s r) (x 0) (x 1) (x 2) (x 3)

-- Use the same slot for both tests of a visitor. The book can vary across visitors.
theorem joint_boxes {U q : Nat} {r : Fin 15} (hr : r.val < 2)
    (v : Visitors U q) (x y : Fin q → Box)
    (hb : ∀ i d, (x i ⊓ y i) d < size U (lane (v i)) r d) :
    umean (Fin q → Slot r) (fun b =>
      ∏ i, test U (lane (v i)) r (x i) (b i) * test U (lane (v i)) r (y i) (b i)) =
    ∏ i, (count U (lane (v i)) r (x i ⊓ y i) : ℚ) / 512 := by
  simp only [both]
  rw [pi_mean (A := fun _ : Fin q => Slot r) (fun i => test U (lane (v i)) r (x i ⊓ y i))]
  exact Finset.prod_congr rfl fun i _ =>
    prob hr (good U (lane (v i)) r hr) (hb i 0) (hb i 1) (hb i 2) (hb i 3)
end CDF

-- Includes all seven alternatives of the last fork. Only leaf 13 changes.
def sibling {U : Nat} (p : Pth U) (x : Fin (2 ^ roundL 13)) : Pth U :=
  (p.1,fun j => if e : j.val = 13 then ⟨x.val, by rw [e]; exact x.isLt⟩ else p.2 j)
theorem fork_mix {U q : Nat} (hu : Route U) (x : Fin (2 ^ roundL 13)) (f : ℚ → ℚ → ℚ) :
    umean (Draw U q × Pth U) (fun z => f (X z.1 z.2) (X z.1 (sibling z.2 x))) =
    umean (Draw U q × Pth U) (fun z =>
      (3*f (cov true z.1 z.2) (cov true z.1 (sibling z.2 x)) +
       5*f (cov false z.1 z.2) (cov false z.1 (sibling z.2 x)))/8) := by
  let rot := fun i : Fin 8 => Equiv.prodCongr (sweep hu i q) (move hu i)
  let F := fun z : Draw U q × Pth U => f (X z.1 z.2) (X z.1 (sibling z.2 x))
  calc
    _ = umean (Fin 8) (fun i => umean _ fun z => F (rot i z)) := by
      simp only [umean_equiv, umean_const]; rfl
    _ = _ := by
      rw [commute]
      apply umean_congr
      rintro ⟨H,t⟩
      let g := fun s => f (cov s H t) (cov s H (sibling t x))
      rw [← mixture]
      refine Eq.trans ?_ (umean_equiv (Equiv.addLeft (Fin.ofNat 8 (t.1.val/2)))
        (fun i => if i.val < 3 then g true else g false))
      apply umean_congr
      intro i
      change f (cov (lane (move hu i t)) (sweep hu i q H) (move hu i t))
        (cov (lane (move hu i t)) (sweep hu i q H) (move hu i (sibling t x))) = _
      rw [cov_move, cov_move]
      have e : lane (move hu i t) = decide (((t.1.val/2) + i.val) % 8 < 3) :=
        congrArg (fun n => decide (n < 3)) (invariants hu i.val t.1.val 0 0).2.2.2
      rw [e]
      change g _ = if (t.1.val/2%8+i.val)%8 < 3 then g true else g false
      rw [Nat.mod_add_mod]
      split <;> simp [*]
end
end Pair54.Row
end
