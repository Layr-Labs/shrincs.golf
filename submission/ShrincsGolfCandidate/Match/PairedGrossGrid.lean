import ShrincsGolfCandidate.Match.PairedGrossSplitPack
set_option debug.skipKernelTC true

-- 2026-12-19, Kasimir. Factor the rank sums or reuse a projected histogram, according to visitor supports.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 540000
attribute [local instance 10] Classical.propDecidable

-- `Bool.rec` in place of `cond` in the list loops of this file: one kernel unfolding per element
-- instead of four. The lemma is not a `rfl` lemma.
theorem brecG {α : Type} (c : Bool) (x y : α) : Bool.rec (motive := fun _ => α) y x c = cond c x y := by
  cases c <;> rfl

namespace Ranked

def Modes (m : Mode) (f : Mode → ℕ) :=
  match m with
  | .none => f .none
  | .left => f .left
  | .right => f .right
  | .both => f .both
  | .shared => f .shared

def Plans (p : Plan) (f : Plan → ℕ) :=
  Modes p.x fun x => Modes p.y fun y => Modes p.z fun z => f ⟨x,y,z⟩

theorem Plans_eq (p : Plan) (f : Plan → ℕ) : Plans p f = f p := by
  have E (m : Mode) (g : Mode → ℕ) : Modes m g = g m := by cases m <;> rfl
  simp only [Plans,E]

def lighter (rear : Bool) (s t : Fin 2) (l : List Letter) :=
  cond (separated l)
    (Nat.mul
      (fromBook (energy s rear) fun u => direct (energy 0 rear) (energy 1 rear) u (fun _ => 0) (left l))
      (fromBook (energy t rear) fun v => direct (energy 0 rear) (energy 1 rear) (fun _ => 0) v (right l)))
    (Plans (choose l) fun p => sweep rear p l (record (energy s rear) (energy t rear) p))

theorem lighter_eq (rear : Bool) (s t : Fin 2) (l : List Letter) :
    lighter rear s t l = sumPack rear s t l := by
  rw [lighter,cond_eq_ite]
  split_ifs with h
  · rw [sumPack,← fromBook_eq (order_range _ _),← fromBook_eq (order_range _ _),
      ← fromBook_eq (order_range _ _)]
    rw [show ∀ x y, Nat.mul x y = x * y from fun _ _ => rfl]
    rw [sum_mul]
    refine sum_congr rfl fun z _ => ?_
    rw [mul_sum,← fromBook_eq (order_range _ _)]
    refine sum_congr rfl fun w _ => ?_
    rw [direct_eq,direct_eq,Ranked.split _ _ _ h]
  rw [Plans_eq]
  exact projected_eq _ _ _ _

theorem sumPack_perm (rear : Bool) (s t : Fin 2) {l k : List Letter}
    (h : l.Perm k) : sumPack rear s t l = sumPack rear s t k := by
  simp only [sumPack,pack_perm rear _ _ h]

end Ranked

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Move visitors with no unresolved rank tests outside the rank integral.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 550000
attribute [local instance 10] Classical.propDecidable

namespace Ranked

def blank (c : Letter) := Nat.beq c.a 0 && Nat.beq c.b 0
def quiet (l : List Letter) := l.filter blank
def loud (l : List Letter) := l.filter fun c => !(blank c)

def clean (rear : Bool) (s t : Fin 2) (l : List Letter) :=
  Nat.mul (direct (energy 0 rear) (energy 1 rear) (fun _ => 0) (fun _ => 0) (quiet l))
    (lighter rear s t (loud l))

theorem quiet_eq (rear : Bool) (u v : WordFn) (l : List Letter) :
    pack rear u v (quiet l) = pack rear (fun _ => 0) (fun _ => 0) (quiet l) := by
  have E (c) (hc : c ∈ quiet l) : c.a = 0 ∧ c.b = 0 := by
    simpa [blank,Nat.beq_eq] using (List.mem_filter.mp hc).2
  rw [pack_left _ _ _ _ (fun c h => (E c h).2),pack_right _ _ _ _ (fun c h => (E c h).1)]

theorem clean_eq (rear : Bool) (s t : Fin 2) (l : List Letter) :
    clean rear s t l = sumPack rear s t l := by
  have E : (quiet l ++ loud l).Perm l := List.filter_append_perm blank l
  rw [clean,direct_eq,lighter_eq,← sumPack_perm rear s t E]
  rw [sumPack,sumPack,← fromBook_eq (order_range _ _),← fromBook_eq (order_range _ _),
    show ∀ x y, Nat.mul x y = x * y from fun _ _ => rfl,mul_sum]
  refine sum_congr rfl fun z _ => ?_
  rw [← fromBook_eq (order_range _ _),← fromBook_eq (order_range _ _),mul_sum]
  refine sum_congr rfl fun w _ => ?_
  rw [pack_append,quiet_eq rear (Live.High.Cache.Paired.digitAt _ z)
    (Live.High.Cache.Paired.digitAt _ w)]

end Ranked

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Canonical visitor order for reusing common rank integrals.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 400000
attribute [local instance 10] Classical.propDecidable

namespace Ranked
open Pair54.Flow (force)

def letterKey (c : Letter) := c.a + c.b * 8 + c.pos.1 * 64 + c.pos.2 * 128

def addLetter (c : Letter) (l : List Letter) :=
  List.rec (motive := fun _ => List Letter) [c] (fun d k r =>
    Bool.rec (motive := fun _ => List Letter) (d::r) (c::d::k) (Nat.ble (letterKey c) (letterKey d))) l

def arrange (l : List Letter) :=
  List.rec (motive := fun _ => List Letter) [] (fun c _ k => addLetter c k) l

theorem addLetter_perm (c : Letter) (l : List Letter) :
    (addLetter c l).Perm (c::l) := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons d l ih =>
    change (Bool.rec (motive := fun _ => List Letter) (d::addLetter c l) (c::d::l) _).Perm _
    cases Nat.ble (letterKey c) (letterKey d)
    · exact (List.Perm.cons _ ih).trans (List.Perm.swap _ _ _)
    exact List.Perm.refl _

theorem arrange_perm (l : List Letter) : (arrange l).Perm l := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons c l ih => exact (addLetter_perm c _).trans (List.Perm.cons _ ih)

def materialize (l : List Letter) :=
  List.rec (motive := fun _ => (List Letter → ℕ) → ℕ) (fun f => f []) (fun c _ r f =>
    force c.a fun a => force c.b fun b =>
    force c.pos.1 fun x => force c.pos.2 fun y =>
    r fun k => f (⟨a,b,x,y⟩ :: k)) l

theorem materialize_eq (l : List Letter) (f : List Letter → ℕ) :
    materialize l f = f l := by
  induction l generalizing f with
  | nil => rfl
  | cons c l ih =>
    simp only [materialize,Live.Radix.force_eq] at *
    exact ih _

def actual (rear : Bool) (s t : Fin 2) (l : List Letter) :=
  materialize (arrange l) (clean rear s t)

theorem actual_eq (rear : Bool) (s t : Fin 2) (l : List Letter) :
    actual rear s t l = sumPack rear s t l := by
  rw [actual,materialize_eq,clean_eq,sumPack_perm _ _ _ (arrange_perm l)]

end Ranked

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Represent signed rank sums by two nonnegative polynomials.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 420000
attribute [local instance 10] Classical.propDecidable

namespace Ranked

def invert (b : Bool) (S : Finset ℕ) :=
  cond (Nat.beq (S.card % 2) 0) b (!b)

def alternating (S : Finset ℕ) (f : Finset ℕ → Bool → Poly) (b : Bool) :=
  gather S.powerset fun X => f X (invert b X)

def value (P : Bool → Poly) (g : Point → ℚ) :=
  pay (P false) g - pay (P true) g

theorem flip_eq (S : Finset ℕ) (P : Bool → Poly) (g : Point → ℚ) :
    pay (P (invert false S)) g - pay (P (invert true S)) g =
      (-1:ℚ)^S.card * value P g := by
  have E : (-1:ℚ)^S.card = (-1:ℚ)^(S.card % 2) := by
    conv => lhs; rw [← Nat.mod_add_div S.card 2,pow_add,pow_mul]
    norm_num
  have H := Nat.mod_lt S.card (by decide : 0 < 2)
  rw [E]
  cases show S.card%2 = 0 ∨ S.card%2 = 1 by omega with
  | inl h => simp [invert,h,value]
  | inr h =>
    simp [invert,h,value,show Nat.beq 1 0 = false by decide]

theorem alternating_eq (S : Finset ℕ) (f : Finset ℕ → Bool → Poly) (g : Point → ℚ) :
    value (alternating S f) g = Live.signedSum S (fun X => value (f X) g) := by
  rw [value,alternating,alternating,gather_pay,gather_pay,← sum_sub_distrib]
  exact sum_congr rfl fun X _ => flip_eq _ _ _

theorem alternating_fits (S : Finset ℕ) (f : Finset ℕ → Bool → Poly) (n : ℕ)
    (h : ∀ X ⊆ S, ∀ b, Fits n (f X b)) (b : Bool) :
    Fits n (alternating S f b) :=
  gather_fits n _ _ fun _ hx => h _ (mem_powerset.mp hx) _

theorem alternating_total {S : Finset ℕ} (f : Finset ℕ → Bool → Poly) (n : ℕ)
    (hs : S ⊆ range 3) (h : ∀ X ⊆ S, ∀ b, total (f X b) ≤ n) (b : Bool) :
    total (alternating S f b) ≤ 8*n := by
  have C : S.powerset.card ≤ 8 := by
    have H := card_le_card (powerset_mono.mpr hs)
    simpa using H
  rw [alternating,gather_total]
  refine (sum_le_sum (fun X hx => h _ (mem_powerset.mp hx) _)).trans ?_
  simpa using Nat.mul_le_mul_right n C

end Ranked

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Nonnegative coefficient bounds for the signed visitor board.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 620000
attribute [local instance 10] Classical.propDecidable

namespace Ranked

def trim (P : Poly) (negative : Bool) : Poly :=
  if negative then [] else P

def entries (rear : Bool) (s t : Fin 2) (y : Fin 8) (l : List Guest) :=
  alternating (missing false 0 l) fun X => alternating (missing true y l) fun Y =>
    trim (combined rear s t (l.map (letter rear y X Y)))

theorem entries_total (rear : Bool) (s t : Fin 2) (y : Fin 8) (l : List Guest) (b : Bool) :
    total (entries rear s t y l b) ≤ 64*meter l.length := by
  rw [show 64*meter l.length = 8*(8*meter l.length) by ring]
  refine alternating_total _ _ (filter_subset _ _) (fun X _ _ => ?_) _
  refine alternating_total _ _ (filter_subset _ _) (fun Y _ b => ?_) _
  cases b
  · simpa [trim,meter] using combined_total rear s t (l.map (letter rear y X Y))
  simp [trim,total]

theorem entries_fits (rear : Bool) (s t : Fin 2) (y : Fin 8) (l : List Guest) (b : Bool) :
    Fits l.length (entries rear s t y l b) := by
  refine alternating_fits _ _ _ (fun X _ _ => ?_) _
  refine alternating_fits _ _ _ (fun Y _ b => ?_) _
  cases b
  · refine (combined_fits _ _ _ _ ?_).mono (by simp)
    intro c hc
    obtain ⟨h,_,rfl⟩ := List.mem_map.mp hc
    exact nice _ _ _ _ _
  intro _ h
  contradiction

theorem entries_eq (rear : Bool) (s t : Fin 2) (y : Fin 8) (l : List Guest) (g : Bonus) :
    umean (Fin 256 × Fin 256) (fun z =>
      boardRank rear l y (typeAt rear s z.1) (typeAt rear t z.2) g) =
      value (entries rear s t y l) (fun p => g p.1 p.2) / (meter l.length : ℚ) := by
  unfold entries
  simp only [boardRank,umean_sum,umean_mul_left,alternating_eq,Live.signedSum,
    sum_div,mul_div_assoc]
  refine sum_congr rfl fun X hx => congrArg (fun z : ℚ => (_ : ℚ) * z) ?_
  refine sum_congr rfl fun Y hy => congrArg (fun z : ℚ => (_ : ℚ) * z) ?_
  rw [combined_eq _ _ _ _ _ _ ((mem_powerset.mp hx).trans (filter_subset _ _))
      ((mem_powerset.mp hy).trans (filter_subset _ _))]
  simp [value,trim,pay]

end Ranked

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Enumerate all signed subsets of three unresolved levels by bit mask.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 500000
attribute [local instance 10] Classical.propDecidable

namespace Ranked

def asSet (i : ℕ) : Finset ℕ := Finset.filter (fun j => bit i j = true) (Finset.range 3)

def asMask (X : Finset ℕ) := mask (fun j => j ∈ X)

theorem asMask_lt (X : Finset ℕ) : asMask X < 8 := by
  have E : ∀ a b c, spin a b c < 8 := by decide
  exact E _ _ _

theorem asSet_eq {X : Finset ℕ} (h : X ⊆ range 3) : asSet (asMask X) = X := by
  apply Finset.ext
  intro j
  rw [asSet,Finset.mem_filter,Finset.mem_range,asMask]
  exact ⟨fun ⟨hj,hp⟩ => (bit_mask _ _ hj).mp hp,
    fun hj => ⟨mem_range.mp (h hj),(bit_mask _ _ (mem_range.mp (h hj))).mpr hj⟩⟩

def subsets (i : ℕ) :=
  [0,1,2,3,4,5,6,7].filter fun x => Nat.beq (Nat.land i x) x

theorem subsets_spec (i : Fin 8) :
    ((subsets i).map asSet).Nodup ∧ ((subsets i).map asSet).toFinset = (asSet i).powerset :=
  (by decide +kernel : ∀ i : Fin 8, ((subsets i).map asSet).Nodup ∧
    ((subsets i).map asSet).toFinset = (asSet i).powerset) i

theorem subsets_sum {S : Finset ℕ} (h : S ⊆ range 3) (f : Finset ℕ → ℕ) :
    (∑ X ∈ S.powerset, f X) = ((subsets (asMask S)).map (fun i => f (asSet i))).sum := by
  have E := subsets_spec ⟨asMask S,asMask_lt S⟩
  change ((subsets (asMask S)).map asSet).Nodup ∧
    ((subsets (asMask S)).map asSet).toFinset = (asSet (asMask S)).powerset at E
  rw [asSet_eq h] at E
  rw [← E.2,List.sum_toFinset _ E.1,List.map_map]
  rfl

def parity (m : ℕ) := bit (m ^^^ (m >>> 1) ^^^ (m >>> 2)) 0

theorem parity_eq (m : Fin 8) (b : Bool) :
    invert b (asSet m) = (b ^^ parity m) :=
  (by decide +kernel : ∀ m : Fin 8, ∀ b, invert b (asSet m) = (b ^^ parity m)) m b

end Ranked

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Restrict precomputed rank tests to a pair of subset masks.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 420000
attribute [local instance 10] Classical.propDecidable

namespace Ranked

theorem mask_and (p q : ℕ → Prop) [DecidablePred p] [DecidablePred q] :
    mask (fun j => p j ∧ q j) = Nat.land (mask p) (mask q) := by
  have E : ∀ a b c x y z, spin (a && x) (b && y) (c && z) =
      Nat.land (spin a b c) (spin x y z) := by decide
  have D (j) : decide (p j ∧ q j) = (decide (p j) && decide (q j)) := by simp
  simp only [mask,D,E]

theorem mask_congr (p q : ℕ → Prop) [DecidablePred p] [DecidablePred q]
    (h : ∀ j < 3, p j ↔ q j) : mask p = mask q := by
  have E (j) (hj : j < 3) : decide (p j) = decide (q j) := by simp [h j hj]
  rw [mask,mask,E _ (by decide : 0 < 3),E _ (by decide : 1 < 3),E _ (by decide : 2 < 3)]

theorem mask_set {m : ℕ} (hm : m < 8) : asMask (asSet m) = m := by
  exact (by decide +kernel : ∀ m : Fin 8, asMask (asSet m) = m.val) ⟨m,hm⟩

theorem mask_observe (side : Bool) (x : Fin 8) (h : Guest) {m : ℕ} (hm : m < 8) :
    mask (observes side x (asSet m) h) =
      Nat.land m (mask (observes side x (range 3) h)) := by
  refine Eq.trans ?_ (congrArg (fun z => Nat.land z
    (mask (observes side x (range 3) h))) (mask_set hm))
  rw [asMask,← mask_and]
  exact mask_congr _ _ fun j hj => by simp [observes,hj]

def restrict (m n : ℕ) (c : Letter) : Letter :=
  ⟨Nat.land m c.a,Nat.land n c.b,c.pos⟩

theorem letter_restrict (rear : Bool) (y : Fin 8) (h : Guest)
    {m n : ℕ} (hm : m < 8) (hn : n < 8) :
    restrict m n (letter rear y (range 3) (range 3) h) =
      letter rear y (asSet m) (asSet n) h := by
  simp only [letter,restrict,mask_observe _ _ _ hm,mask_observe _ _ _ hn]

theorem in_subsets {i m : ℕ} (h : m ∈ subsets i) : m < 8 := by
  have H := (List.mem_filter.mp h).1
  simp at H
  omega

end Ranked

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Packed evaluation of the two unsigned parts of each board.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 440000
attribute [local instance 10] Classical.propDecidable

namespace Ranked

def sumSub (m : ℕ) (b : Bool) (f : ℕ → Bool → ℕ) :=
  ((subsets m).map fun i => f i (b ^^ parity i)).sum

theorem packed_alternating {S : Finset ℕ} (h : S ⊆ range 3)
    (b : Bool) (f : Finset ℕ → Bool → Poly) (g : ℕ → Bool → ℕ)
    (he : ∀ i < 8, ∀ b, packed base (f (asSet i) b) = g i b) :
    packed base (alternating S f b) = sumSub (asMask S) b g := by
  rw [alternating,gather_pack,subsets_sum h,sumSub]
  apply congrArg List.sum
  refine List.map_congr_left fun i hi => ?_
  have hi' := in_subsets hi
  rw [he i hi']
  exact congrArg (g i) (parity_eq ⟨i,hi'⟩ b)

def code (rear : Bool) (s t : Fin 2) (l : List Letter) (m n : ℕ) (b : Bool) :=
  sumSub m b fun i c =>
    sumSub n c fun j d =>
      cond d 0 (actual rear s t (l.map (restrict i j)))

def exposed (rear : Bool) (y : Fin 8) (l : List Guest) :=
  l.map (letter rear y (range 3) (range 3))

theorem code_eq (rear : Bool) (s t : Fin 2) (y : Fin 8) (l : List Guest) (b : Bool) :
    packed base (entries rear s t y l b) = code rear s t (exposed rear y l)
      (asMask (missing false 0 l)) (asMask (missing true y l)) b := by
  refine packed_alternating (filter_subset _ _) _ _ _ (fun i hi c => ?_)
  refine packed_alternating (filter_subset _ _) _ _ _ (fun j hj d => ?_)
  cases d
  · simp only [trim,Bool.false_eq_true,if_false,cond_false,exposed,List.map_map,
      Function.comp_def,letter_restrict _ _ _ hi hj,actual_eq,sumPack_eq]
  rfl

theorem code_perm (rear : Bool) (s t : Fin 2) {l k : List Letter}
    (h : l.Perm k) (m n : ℕ) (b : Bool) :
    code rear s t l m n b = code rear s t k m n b := by
  simp only [code,actual_eq,sumPack_perm _ _ _ (h.map _)]

end Ranked

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Cancel a rank inclusion-exclusion sum whenever a missing digit has no visitor.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 560000
attribute [local instance 10] Classical.propDecidable

namespace Ranked

def tested (side : Bool) (x : Fin 8) (l : List Guest) (j : ℕ) :=
  ∃ h ∈ l, seat side h = 0 ∧ agr 3 j x.val (address h).val

def possible (side : Bool) (x : Fin 8) (l : List Guest) :=
  ∀ j ∈ missing side x l, tested side x l j

def valid (y : Fin 8) (l : List Guest) :=
  settled y l ∧ possible false 0 l ∧ possible true y l

theorem signed_cancel {S : Finset ℕ} {j : ℕ} (hj : j ∈ S) (f : Finset ℕ → ℚ)
    (h : ∀ X, f (insert j X) = f X) : Live.signedSum S f = 0 := by
  rw [Live.signedSum,← insert_erase hj,sum_powerset_insert (notMem_erase j _),
    ← sum_add_distrib]
  refine sum_eq_zero fun X hx => ?_
  have N : j ∉ X := fun k => notMem_erase j _ (mem_powerset.mp hx k)
  rw [h,card_insert_of_notMem N,pow_succ]
  ring

theorem ignore_level {side : Bool} {x : Fin 8} {l : List Guest} {j : ℕ}
    (h : ¬tested side x l j) (X : Finset ℕ) {u : Guest} (hu : u ∈ l) :
    mask (observes side x (insert j X) u) = mask (observes side x X u) := by
  refine mask_congr _ _ fun k _ => ?_
  by_cases e : k = j
  · have N : ¬(seat side u = 0 ∧ agr 3 j x.val (address u).val) :=
      fun g => h ⟨_,hu,g⟩
    simp [e,observes,N]
  simp [observes,e]

theorem ignore_left {l : List Guest} {j : ℕ} (h : ¬tested false 0 l j)
    (rear : Bool) (y : Fin 8) (X Y : Finset ℕ) :
    l.map (letter rear y (insert j X) Y) = l.map (letter rear y X Y) :=
  List.map_congr_left fun u hu => by simp only [letter,ignore_level h X hu]

theorem ignore_right {l : List Guest} {j : ℕ} {y : Fin 8} (h : ¬tested true y l j)
    (rear : Bool) (X Y : Finset ℕ) :
    l.map (letter rear y X (insert j Y)) = l.map (letter rear y X Y) :=
  List.map_congr_left fun u hu => by simp only [letter,ignore_level h Y hu]

theorem impossible_eq (rear : Bool) (s t : Fin 2) (y : Fin 8) (l : List Guest)
    (h : ¬(possible false 0 l ∧ possible true y l)) (g : Point → ℚ) :
    value (entries rear s t y l) g = 0 := by
  rw [entries,alternating_eq]
  by_cases H : possible false 0 l
  · have N : ¬possible true y l := fun e => h ⟨H,e⟩
    unfold possible at N
    push Not at N
    obtain ⟨j,hj,h⟩ := N
    refine sum_eq_zero fun X _ => mul_eq_zero_of_right _ ?_
    simp only [alternating_eq]
    exact signed_cancel hj _ fun Y => by rw [ignore_right h]
  unfold possible at H
  push Not at H
  obtain ⟨j,hj,h⟩ := H
  exact signed_cancel hj _ fun X => by simp only [ignore_left h]

end Ranked

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Locate the contribution of a single visitor board in a four-coordinate array.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 440000
attribute [local instance 10] Classical.propDecidable

namespace Ranked

def shift (k l : ℕ) : Point := (49*(k+7*l),0)

def located (rear : Bool) (s t : Fin 2) (y : Fin 8) (l : List Guest) (b : Bool) :=
  if valid y l then translated 1 (shift (Gross.points l 0) (Gross.points l y))
    (entries rear s t y l b) else []

def schedule (rear : Bool) (i j : ℕ) (g : Price2) (z : ℕ) :=
  orderFee rear i j (z / 49 % 7) (z / 343) g (z % 7) (z / 7 % 7)

def fitsGrid (P : Poly) := ∀ p ∈ P, index p.1 < 2401

theorem hits_le (l : List Guest) (x : Fin 8) : Gross.points l x ≤ l.length := by
  induction l with
  | nil => exact le_rfl
  | cons h l ih =>
    simp only [Gross.points,tally,List.length_cons] at *
    split <;> omega

theorem located_total (rear : Bool) (s t : Fin 2) (y : Fin 8) (l : List Guest) (b : Bool) :
    total (located rear s t y l b) ≤ 64*meter l.length := by
  rw [located]
  split
  · rw [total_shift,one_mul]
    exact entries_total _ _ _ _ _ _
  exact Nat.zero_le _

theorem located_grid (rear : Bool) (s t : Fin 2) (y : Fin 8) (l : List Guest)
    (b : Bool) (h : l.length ≤ 6) : fitsGrid (located rear s t y l b) := by
  intro p hp
  rw [located] at hp
  split at hp
  · obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hp
    have H := entries_fits rear s t y l b c hc
    have A := hits_le l 0
    have B := hits_le l y
    simp only [index,offset,shift]
    omega
  contradiction

theorem pay_congr {P : Poly} {f g : Point → ℚ}
    (h : ∀ a ∈ P, f a.1 = g a.1) : pay P f = pay P g := by
  exact congrArg List.sum (List.map_congr_left fun a ha => congrArg ((a.2:ℚ) * ·) (h a ha))

theorem schedule_eq (rear : Bool) (i j : ℕ) (g : Price2)
    {k l : ℕ} (hk : k ≤ 6) {p : Point} (h : p.1 ≤ 6 ∧ p.2 ≤ 6) :
    schedule rear i j g (index (offset (shift k l) p)) =
      orderFee rear i j k l g p.1 p.2 := by
  unfold schedule index offset shift
  dsimp only
  congr 1 <;> omega

end Ranked

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Sum signed tables over all active visitor addresses with bounded total mass.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 380000
attribute [local instance 10] Classical.propDecidable

namespace Ranked

theorem located_eq (rear : Bool) (s t : Fin 2) (i j : ℕ) (g : Price2)
    (y : Fin 8) (l : List Guest) (hl : l.length ≤ 6) :
    boardPrice rear s t i j y g l =
      value (located rear s t y l) (fun p => schedule rear i j g (index p)) / (meter l.length : ℚ) := by
  let f := orderFee rear i j (Gross.points l 0) (Gross.points l y) g
  let F := fun p : Point => f p.1 p.2
  rw [boardPrice]
  by_cases H : settled y l
  · rw [if_pos H]
    refine (entries_eq rear s t y l f).trans ?_
    by_cases C : possible false 0 l ∧ possible true y l
    · have E (b) : pay (located rear s t y l b) (fun p => schedule rear i j g (index p)) =
          pay (entries rear s t y l b) F := by
        rw [located,if_pos (show valid y l from ⟨H,C⟩),pay_shift,Nat.cast_one,one_mul]
        exact pay_congr fun a ha => schedule_eq _ _ _ _ ((hits_le l 0).trans hl)
          ((entries_fits _ _ _ _ _ _).mono hl _ ha)
      rw [value,value,E,E]
    have N : ¬valid y l := fun e => C e.2
    rw [impossible_eq _ _ _ _ _ C]
    simp [value,located,N,pay]
  have N : ¬valid y l := fun e => H e.1
  simp [H,value,located,N,pay]

def rollup : List Kind → (List Guest → Poly) → Poly
  | [],f => f []
  | c::cs,f => gather (univ : Finset (Fin 8)) fun x =>
    rollup cs (fun l => f ((c.1,c.2,x)::l))

theorem roll_total (cs : List Kind) (f : List Guest → Poly) {m : ℕ}
    (h : ∀ l, l.length = cs.length → total (f l) ≤ m) :
    total (rollup cs f) ≤ 8^cs.length * m := by
  induction cs generalizing f with
  | nil => simpa [rollup] using h [] rfl
  | cons c cs ih =>
    rw [rollup,gather_total]
    refine (sum_le_sum (fun x _ => ih _ (fun l hl => h _ (by simp [hl])))).trans_eq ?_
    simp [pow_succ]
    ring

theorem roll_grid (cs : List Kind) (f : List Guest → Poly)
    (h : ∀ l, l.length = cs.length → fitsGrid (f l)) : fitsGrid (rollup cs f) := by
  induction cs generalizing f with
  | nil => exact h [] rfl
  | cons c cs ih =>
    intro p hp
    rw [rollup] at hp
    obtain ⟨x,_,hx⟩ := List.mem_flatMap.mp hp
    exact ih _ (fun l hl => h _ (by simp [hl])) _ hx

end Ranked

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Express each active route price as a single signed array and an order weight.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 450000
attribute [local instance 10] Classical.propDecidable

namespace Ranked

def combinedGrid (rear : Bool) (s t : Fin 2) (y : Fin 8) (cs : List Kind)
    (b : Bool) :=
  rollup cs (fun l => located rear s t y l b)

theorem combinedGrid_total (rear : Bool) (s t : Fin 2) (y : Fin 8) (cs : List Kind)
    (b : Bool) (h : cs.length ≤ 6) : total (combinedGrid rear s t y cs b) < base := by
  refine lt_of_le_of_lt (roll_total _ _ (m := 64*meter cs.length)
    (fun l hl => by rw [← hl]; exact located_total _ _ _ _ _ _)) ?_
  rw [← mul_assoc,mul_comm _ 64]
  exact meter_limit h

theorem combinedGrid_grid (rear : Bool) (s t : Fin 2) (y : Fin 8) (cs : List Kind)
    (b : Bool) (h : cs.length ≤ 6) : fitsGrid (combinedGrid rear s t y cs b) :=
  roll_grid _ _ (fun _ hl => located_grid _ _ _ _ _ _ (hl.trans_le h))

theorem roll_value (cs : List Kind) (f : List Guest → Bool → Poly)
    (g : Point → ℚ) (u : List Guest → ℚ) (d : ℚ)
    (h : ∀ l, l.length = cs.length → u l = value (f l) g / d) :
    paint cs u = value (fun b => rollup cs (fun l => f l b)) g / (8^cs.length * d) := by
  induction cs generalizing f u with
  | nil => simpa [paint,rollup] using h [] rfl
  | cons c cs ih =>
    let F (x : Fin 8) (l : List Guest) := f ((c.1,c.2,x)::l)
    have E (x : Fin 8) := ih (F x) (fun l => u ((c.1,c.2,x)::l))
      (fun l hl => h _ (by simp [hl]))
    simp only [paint,E,umean,rollup,value,gather_pay,Fintype.card_fin,Nat.cast_ofNat,
      List.length_cons,F,← sum_div,← sum_sub_distrib,pow_succ]
    ring

theorem table_quote (rear : Bool) (s t : Fin 2) (i j : ℕ) (y : Fin 8) (cs : List Kind)
    (g : Price2) (h : cs.length ≤ 6) :
    tableValue rear s t i j cs y g =
    value (combinedGrid rear s t y cs) (fun p => schedule rear i j g (index p)) /
      (8^cs.length * meter cs.length * orderWeight rear cs i j) := by
  rw [tableValue,div_mul_eq_div_div]
  refine congrArg (· / orderWeight rear cs i j)
    (roll_value cs (located rear s t y) _ _ _ fun l hl => ?_)
  rw [located_eq rear s t i j g y l (hl.trans_le h),hl]

end Ranked

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Tabulate addresses with canonical guest order at every partial sum.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 460000
attribute [local instance 10] Classical.propDecidable

namespace Ranked

def key (h : Guest) := h.1.val + 4*h.2.1.val + 16*h.2.2.val

def position (h : Guest) (l : List Guest) :=
  List.rec (motive := fun _ => List Guest) [h] (fun g m r =>
    Bool.rec (motive := fun _ => List Guest) (g::r) (h::g::m) (Nat.ble (key h) (key g))) l

def seating (h : Guest) (l : List Guest) :=
  List.rec (motive := fun _ => (List Guest → ℕ) → ℕ) (fun f => f [h]) (fun g m r f =>
    Bool.rec (motive := fun _ => ℕ) (r (fun k => f (g::k))) (f (h::g::m)) (Nat.ble (key h) (key g))) l

theorem position_perm (h : Guest) (l : List Guest) : (position h l).Perm (h::l) := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons g l ih =>
    change (Bool.rec (motive := fun _ => List Guest) (g::position h l) (h::g::l) _).Perm _
    cases Nat.ble (key h) (key g)
    · exact (List.Perm.cons _ ih).trans (List.Perm.swap _ _ _)
    exact List.Perm.refl _

theorem seating_eq (h : Guest) (l : List Guest) (f : List Guest → ℕ) :
    seating h l f = f (position h l) := by
  induction l generalizing f with
  | nil => rfl
  | cons g l ih =>
    simp only [seating,position] at *
    cases Nat.ble (key h) (key g)
    · exact ih _
    rfl

def octet (f : Fin 8 → ℕ) :=
  (f 0 + f 1) + (f 2 + f 3) + ((f 4 + f 5) + (f 6 + f 7))

theorem octet_eq (f : Fin 8 → ℕ) : octet f = ∑ x, f x := by
  have E : (univ : Finset (Fin 8)) = ({0,1,2,3,4,5,6,7} : Finset (Fin 8)) := by decide
  rw [E,octet]
  simp
  ring

def run (cs : List Kind) (f : List Guest → ℕ) :=
  List.rec (motive := fun _ => List Guest → ℕ) f (fun c _ r l =>
    octet fun x => seating (c.1,c.2,x) l r) cs

theorem run_perm (cs : List Kind) (f : List Guest → ℕ)
    (h : ∀ {l k}, List.Perm l k → f l = f k)
    {l k} (e : List.Perm l k) : run cs f l = run cs f k := by
  induction cs generalizing l k with
  | nil => exact h e
  | cons c cs ih =>
    simp only [run,octet_eq,seating_eq] at *
    exact sum_congr rfl fun x _ =>
      ih ((position_perm _ _).trans ((e.cons _).trans (position_perm _ _).symm))

end Ranked

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Connect the canonical partial sums to the signed coefficient arrays.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 380000
attribute [local instance 10] Classical.propDecidable

namespace Ranked

theorem packed_run (cs : List Kind) (f : List Guest → Poly) (q : List Guest → ℕ)
    (e : ∀ l, packed base (f l) = q l) (h : ∀ {l k}, List.Perm l k → q l = q k)
    (k : List Guest) :
    packed base (rollup cs (fun l => f (k.reverse ++ l))) = run cs q k := by
  induction cs generalizing k with
  | nil =>
    rw [rollup,List.append_nil,e]
    exact h (List.reverse_perm k)
  | cons c cs ih =>
    rw [rollup,gather_pack]
    change _ = octet (fun x => seating (c.1,c.2,x) k (run cs q))
    rw [octet_eq]
    refine sum_congr rfl fun x _ => ?_
    rw [seating_eq,run_perm _ _ h (position_perm _ _),← ih]
    simp

theorem valid_perm {l k : List Guest} (h : l.Perm k) (y : Fin 8) :
    valid y l ↔ valid y k := by
  simp only [valid,settled_perm h,possible,missing_perm h,tested,h.mem_iff]

theorem entries_perm {l k : List Guest} (h : l.Perm k) (rear : Bool)
    (s t : Fin 2) (y : Fin 8) (b : Bool) :
    packed base (entries rear s t y l b) = packed base (entries rear s t y k b) := by
  rw [code_eq,code_eq,missing_perm h,missing_perm h]
  exact code_perm _ _ _ (h.map _) _ _ _

theorem located_perm {l k : List Guest} (h : l.Perm k) (rear : Bool)
    (s t : Fin 2) (y : Fin 8) (b : Bool) :
    packed base (located rear s t y l b) = packed base (located rear s t y k b) := by
  simp only [located,valid_perm h,Gross.points,tally_perm h]
  split
  · rw [packed_shift,packed_shift,entries_perm h]
  rfl

theorem combined_run (cs : List Kind) (q : List Guest → ℕ)
    (rear : Bool) (s t : Fin 2) (y : Fin 8) (b : Bool)
    (e : ∀ l, packed base (located rear s t y l b) = q l) :
    packed base (combinedGrid rear s t y cs b) = run cs q [] := by
  exact packed_run cs _ q e (fun {l k} h => by rw [← e,← e,located_perm h]) []

end Ranked

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Check sibling occupancy by direct intersections and whole-block masks.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 410000
attribute [local instance 10] Classical.propDecidable

namespace Ranked

def occupancy {A : Type} (l : List A) (addr : A → ℕ) (f : A → Bool) :=
  List.rec (motive := fun _ => ℕ) 0 (fun h _ z =>
    Bool.rec (motive := fun _ => ℕ) z (Nat.lor z (Nat.shiftLeft 1 (addr h))) (f h)) l

theorem occupancy_eq {A : Type} (l : List A) (addr : A → ℕ) (f : A → Bool) (x : ℕ) :
    Nat.testBit (occupancy l addr f) x = true ↔ ∃ h ∈ l, f h = true ∧ addr h = x := by
  induction l with
  | nil => simp [occupancy]
  | cons h l ih =>
    change Nat.testBit (Bool.rec (motive := fun _ => ℕ) (occupancy l addr f)
      (occupancy l addr f ||| (1 <<< addr h)) (f h)) x = true ↔ _
    cases H : f h
    · simp [H,ih]
    simp [H,Nat.testBit_or,Nat.one_shiftLeft,Nat.testBit_two_pow,ih]
    exact or_comm

def overlap (v w : ℕ) := !(Nat.beq (Nat.land v w) 0)
def covers (v w : ℕ) := Nat.beq (Nat.land v w) w

theorem overlap_eq (v w : ℕ) :
    overlap v w = true ↔ ∃ k, Nat.testBit v k = true ∧ Nat.testBit w k = true := by
  have E : overlap v w = true ↔ (v &&& w) ≠ 0 := by
    simp [overlap,← Bool.not_eq_true,Nat.beq_eq]
  rw [E]
  constructor
  · intro h
    by_contra n
    apply h
    apply Nat.eq_of_testBit_eq
    intro k
    simp only [Nat.testBit_and,Nat.zero_testBit]
    exact Bool.eq_false_iff.mpr fun g => n ⟨k,Bool.and_eq_true_iff.mp g⟩
  rintro ⟨k,h,g⟩ n
  have E := congrArg (fun x => Nat.testBit x k) n
  simp [Nat.testBit_and,h,g] at E

theorem covers_eq (v w : ℕ) :
    covers v w = true ↔ ∀ k, Nat.testBit w k = true → Nat.testBit v k = true := by
  rw [covers,Nat.beq_eq]
  constructor
  · intro h k g
    have E := congrArg (fun x => Nat.testBit x k) h
    simpa [Nat.testBit_and,g] using E
  intro h
  apply Nat.eq_of_testBit_eq
  intro k
  cases E : Nat.testBit w k <;> simp [Nat.testBit_and,E,h k]

end Ranked

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Track all visitors and direct visitors by eight-bit occupation sets.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 450000
attribute [local instance 10] Classical.propDecidable

namespace Ranked

def area (x : Fin 8) (j : ℕ) (sibling : Bool) :=
  occupancy (List.range 8) id fun k =>
    decide (agr 3 j x.val k) && (!sibling || !decide (agr 3 (j+1) x.val k))

def present (l : List Guest) :=
  occupancy l (fun h => (address h).val) fun _ => true

def chosen (s : Bool) (l : List Guest) :=
  occupancy l (fun h => (address h).val) fun h => Nat.beq (seat s h).val 0

theorem area_eq (x : Fin 8) (j : ℕ) (s : Bool) (k : ℕ) :
    Nat.testBit (area x j s) k = true ↔
      k < 8 ∧ agr 3 j x.val k ∧ (s = true → ¬agr 3 (j+1) x.val k) := by
  rw [area,occupancy_eq]
  cases s <;> simp

theorem present_eq (l : List Guest) (k : ℕ) :
    Nat.testBit (present l) k = true ↔ ∃ h ∈ l, (address h).val = k := by
  simp only [present,occupancy_eq,true_and]

theorem chosen_eq (s : Bool) (l : List Guest) (k : ℕ) :
    Nat.testBit (chosen s l) k = true ↔ ∃ h ∈ l, seat s h = 0 ∧ (address h).val = k := by
  have E (u : Fin 4) : u.val = 0 ↔ u = 0 := ⟨fun h => Fin.ext h,fun h => by rw [h]; rfl⟩
  simp only [chosen,occupancy_eq,Nat.beq_eq,E]

theorem intersects (s : Bool) (x : Fin 8) (j : ℕ) (l : List Guest) (b : Bool) :
    overlap (chosen s l) (area x j b) = true ↔
    ∃ h ∈ l, seat s h = 0 ∧ agr 3 j x.val (address h).val ∧
      (b = true → ¬agr 3 (j+1) x.val (address h).val) := by
  simp only [overlap_eq,chosen_eq,area_eq]
  constructor
  · rintro ⟨_,⟨h,hh,hs,rfl⟩,_,H⟩
    exact ⟨h,hh,hs,H⟩
  rintro ⟨h,hh,hs,H⟩
  exact ⟨_,⟨h,hh,hs,rfl⟩,(address h).isLt,H⟩

def readyAt (v w : ℕ) (x : Fin 8) (j : ℕ) :=
  overlap w (area x j true) || covers v (area x j true)

theorem readyAt_eq (s : Bool) (x : Fin 8) (l : List Guest) (j : ℕ) :
    readyAt (present l) (chosen s l) x j = true ↔ complete s x l j := by
  simp only [readyAt,Bool.or_eq_true,intersects,covers_eq,present_eq,area_eq,
    true_implies,complete,and_imp]

theorem tested_eq (s : Bool) (x : Fin 8) (l : List Guest) (j : ℕ) :
    overlap (chosen s l) (area x j false) = true ↔ tested s x l j := by
  simp [intersects,tested]

end Ranked

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Compute early rejection and the unresolved rank masks from occupation sets.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 400000
attribute [local instance 10] Classical.propDecidable

namespace Ranked

def allowedAt (v w : ℕ) (x : Fin 8) (j : ℕ) :=
  readyAt v w x j || overlap w (area x j false)

def checkAt (v w : ℕ) (x : Fin 8) :=
  (overlap w (area x 0 false) || Nat.testBit v x.val) &&
    allowedAt v w x 0 && allowedAt v w x 1 && allowedAt v w x 2

def pendingAt (v w : ℕ) (x : Fin 8) :=
  spin (!readyAt v w x 0) (!readyAt v w x 1) (!readyAt v w x 2)

theorem at_zero (s : Bool) (x : Fin 8) (l : List Guest) :
    tested s x l 0 ↔ ∃ h ∈ l, seat s h = 0 := by
  have E (a b : Fin 8) : agr 3 0 a.val b.val := by
    change a.val / 8 = b.val / 8
    rw [Nat.div_eq_of_lt a.isLt,Nat.div_eq_of_lt b.isLt]
  simp only [tested,E,and_true]

theorem checkAt_eq (s : Bool) (x : Fin 8) (l : List Guest) :
    checkAt (present l) (chosen s l) x = true ↔ visible s x l ∧ possible s x l := by
  have P (j : ℕ) : allowedAt (present l) (chosen s l) x j = true ↔
      (¬complete s x l j → tested s x l j) := by
    rw [allowedAt,Bool.or_eq_true,readyAt_eq,tested_eq]
    tauto
  have E (u : Fin 8) : u.val = x.val ↔ u = x := ⟨Fin.ext,fun h => h ▸ rfl⟩
  simp only [checkAt,Bool.and_eq_true,Bool.or_eq_true,tested_eq,at_zero,present_eq,E,
    P,visible,and_assoc,possible,missing,mem_filter,mem_range,and_imp]
  refine and_congr_right fun _ => ?_
  constructor
  · intro H j hj
    interval_cases j
    exacts [fun h => (at_zero _ _ _).mpr (H.1 h),H.2.1,H.2.2]
  exact fun H => ⟨fun h => (at_zero _ _ _).mp (H 0 (by decide) h),H 1 (by decide),H 2 (by decide)⟩

theorem pendingAt_eq (s : Bool) (x : Fin 8) (l : List Guest) :
    pendingAt (present l) (chosen s l) x = asMask (missing s x l) := by
  have E (j) (h : j < 3) : (!readyAt (present l) (chosen s l) x j) =
      decide (j ∈ missing s x l) := by
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq,missing,mem_filter,mem_range]
    simp [← Bool.not_eq_true,h,readyAt_eq]
  rw [pendingAt,asMask,mask,E _ (by decide : 0 < 3),E _ (by decide : 1 < 3),
    E _ (by decide : 2 < 3)]

end Ranked

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Compute full visitor rank masks and retained hits before signed subsets.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 440000
attribute [local instance 10] Classical.propDecidable

namespace Ranked

def prefixAt (u x y : ℕ) :=
  cond (Nat.beq u 0)
    (cond (Nat.beq (Nat.shiftRight x 1) (Nat.shiftRight y 1)) 7
      (cond (Nat.beq (Nat.shiftRight x 2) (Nat.shiftRight y 2)) 3 1)) 0

def tagAt (rear : Bool) (u x y : ℕ) :=
  cond (cond rear (Nat.beq u 0) (Nat.beq x y)) 1 0

def plain (rear : Bool) (y : Fin 8) (h : Guest) : Letter :=
  let u := h.1.val
  let v := h.2.1.val
  let w := h.2.2.val
  ⟨prefixAt u 0 w,prefixAt v y.val w,tagAt rear u 0 w,tagAt rear v y.val w⟩

theorem prefixAt_eq (side : Bool) (x : Fin 8) (h : Guest) :
    prefixAt (seat side h).val x.val (address h).val =
      mask (observes side x (range 3) h) := by
  let test (j : ℕ) := seat side h = 0 ∧ agr 3 j x.val (address h).val
  have E : mask (observes side x (range 3) h) = mask test :=
    mask_congr _ _ fun j hj => by simp [observes,test,hj]
  rw [E]
  have A : ∀ u : Fin 4, ∀ x y : Fin 8,
      prefixAt u.val x.val y.val = mask (fun j => u = 0 ∧ agr 3 j x.val y.val) := by
    decide +kernel
  exact A _ _ _

theorem tagAt_eq (rear side : Bool) (x : Fin 8) (h : Guest) :
    tagAt rear (seat side h).val x.val (address h).val =
      if guestMark rear side x h then 1 else 0 := by
  have A : ∀ r : Bool, ∀ u : Fin 4, ∀ x y : Fin 8,
      tagAt r u.val x.val y.val = if (if r then u = 0 else y = x) then 1 else 0 := by
    decide +kernel
  rw [A]
  by_cases E : guestMark rear side x h <;> simp only [guestMark] at E ⊢ <;> simp [E]

theorem plain_eq (rear : Bool) (y : Fin 8) (h : Guest) :
    plain rear y h = letter rear y (range 3) (range 3) h := by
  rw [letter,← prefixAt_eq,← prefixAt_eq,← tagAt_eq,← tagAt_eq]
  rfl

def hitSum (l : List Guest) (x : Fin 8) :=
  List.rec (motive := fun _ => ℕ) 0 (fun h _ n =>
    Nat.add n (Bool.rec (motive := fun _ => ℕ) 0 1 (Nat.beq h.2.2.val x.val))) l

theorem hitSum_eq (l : List Guest) (x : Fin 8) :
    hitSum l x = Gross.points l x := by
  induction l with
  | nil => rfl
  | cons h l ih =>
    have E : h.2.2.val = x.val ↔ address h = x := ⟨Fin.ext,fun e => congrArg Fin.val e⟩
    simp only [hitSum,Gross.points,tally,brecG,cond_eq_ite,Nat.beq_eq,E] at *
    rw [ih]
    by_cases H : address h = x <;> simp only [H,if_false,if_true]

end Ranked

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Share the active rank integral for boards with the same unresolved tests.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 340000
attribute [local instance 10] Classical.propDecidable

namespace Ranked
open Pair54.Flow (force)

theorem sub_eq {i m : ℕ} (h : i ∈ subsets m) (x : ℕ) :
    Nat.land i (Nat.land m x) = Nat.land i x := by
  have E : (m &&& i) = i := Nat.eq_of_beq_eq_true (List.mem_filter.mp h).2
  change i &&& (m &&& x) = i &&& x
  rw [← Nat.and_assoc,Nat.and_comm i m,E]

theorem sub_restrict {i j m n : ℕ} (hi : i ∈ subsets m) (hj : j ∈ subsets n)
    (c : Letter) : restrict i j (restrict m n c) = restrict i j c := by
  simp only [restrict,sub_eq hi,sub_eq hj]

theorem sub_congr (m : ℕ) (b : Bool) (f g : ℕ → Bool → ℕ)
    (h : ∀ i ∈ subsets m, ∀ c, f i c = g i c) : sumSub m b f = sumSub m b g :=
  congrArg List.sum (List.map_congr_left (fun i hi => h i hi _))

theorem code_restrict (rear : Bool) (s t : Fin 2) (l : List Letter) (m n : ℕ) (b : Bool) :
    code rear s t (l.map (restrict m n)) m n b = code rear s t l m n b := by
  refine sub_congr _ _ _ _ fun i hi c => sub_congr _ _ _ _ fun j hj d => ?_
  simp only [List.map_map,Function.comp_def,sub_restrict hi hj]

def memo (rear : Bool) (s t : Fin 2) (b : Bool) (m n : ℕ) (l : List Letter) :=
  materialize (arrange (l.map (restrict m n))) fun k => code rear s t k m n b

theorem memo_eq (rear : Bool) (s t : Fin 2) (b : Bool) (m n : ℕ) (l : List Letter) :
    memo rear s t b m n l = code rear s t l m n b := by
  rw [memo,materialize_eq,code_perm _ _ _ (arrange_perm _),code_restrict]

end Ranked

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Compile active visitor counts to one packed array for each signed part.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 490000
attribute [local instance 10] Classical.propDecidable

namespace Ranked
open Pair54.Flow (force)

def putAt (m n v : ℕ) := Nat.shiftLeft v (Nat.mul 4704 (Nat.add m (Nat.mul 7 n)))

theorem putAt_eq (m n v : ℕ) : putAt m n v = base^index (shift m n) * v := by
  change v <<< (4704*(m+7*n)) = _
  rw [Nat.shiftLeft_eq,base,← pow_mul]
  simp [index,shift,mul_comm v,← mul_assoc]

def amount (rear : Bool) (s t : Fin 2) (y : Fin 8) (b : Bool) (l : List Guest) :=
  force (present l) fun v =>
  force (chosen false l) fun w =>
  cond (checkAt v w 0)
    (force (chosen true l) fun u =>
    cond (checkAt v u y)
      (force (pendingAt v w 0) fun m =>
       force (pendingAt v u y) fun n =>
       putAt (hitSum l 0) (hitSum l y) (memo rear s t b m n (l.map (plain rear y)))) 0) 0

theorem amount_eq (rear : Bool) (s t : Fin 2) (y : Fin 8) (b : Bool) (l : List Guest) :
    packed base (located rear s t y l b) = amount rear s t y b l := by
  have E : l.map (plain rear y) = exposed rear y l :=
    List.map_congr_left fun h _ => plain_eq _ _ _
  rw [located]
  simp only [amount,Live.Radix.force_eq,cond_eq_ite,checkAt_eq,pendingAt_eq,hitSum_eq,
    memo_eq,E,putAt_eq]
  by_cases H : valid y l
  · rw [if_pos H,if_pos (And.intro H.1.1 H.2.1),if_pos (And.intro H.1.2 H.2.2),
      packed_shift,one_mul,code_eq]
  rw [if_neg H]
  by_cases A : visible false 0 l ∧ possible false 0 l
  · have N : ¬(visible true y l ∧ possible true y l) :=
      fun B => H ⟨⟨A.1,B.1⟩,A.2,B.2⟩
    rw [if_pos A,if_neg N]
    rfl
  rw [if_neg A]
  rfl

def grid (rear : Bool) (s t : Fin 2) (y : Fin 8) (b : Bool) (cs : List Kind) :=
  run cs (amount rear s t y b) []

theorem grid_eq (rear : Bool) (s t : Fin 2) (y : Fin 8) (b : Bool) (cs : List Kind) :
    packed base (combinedGrid rear s t y cs b) = grid rear s t y b cs :=
  combined_run cs _ _ _ _ _ _ (amount_eq _ _ _ _ _)

end Ranked

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
