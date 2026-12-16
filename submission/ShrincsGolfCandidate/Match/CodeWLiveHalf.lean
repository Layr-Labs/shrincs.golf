-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.Match.CodeWLiveMiddle

/-! Generating function for the number of accepted terminal slots.
Within one half, a positive sibling guard forces the middle threshold
to its maximum. This gives a joint guard term and two single-leaf
corrections, all on the existing three-dimensional CDFs. -/
namespace Pair54.Row.Live.End
open Local11.End15 Finset
open PWL (SigL cnt)
open P512L (sb sb2 sbb bx D3)
open ShrincsGolfCandidate.M167_2832.OccFirewall
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1500000
variable {I : Type} [Fintype I] [DecidableEq I]

def side (l : Fin 4) (y : SigL) := l.val/2 = y.1.val/2
instance (l : Fin 4) : DecidablePred (side l) := fun _ => inferInstanceAs (Decidable (_ = (_ : ℕ)))

def inside (l : Fin 4) (M : Finset I) (h : I → SigL) := ∀ i ∈ M, side l (h i)
instance (l : Fin 4) (M : Finset I) : DecidablePred (inside l M) :=
  fun h => inferInstanceAs (Decidable (∀ i ∈ M, side l (h i)))

theorem outside (l : Fin 4) (y : SigL) (hy : ¬side l y) :
    u0 l y = 10 ∧ u1 l y = 0 ∧ u2 l y = 0 ∧ u2 (sb l) y = 0 := by
  unfold side at hy
  have ne : l ≠ y.1 := by intro e; exact hy (by rw [e])
  have ne' : sb l ≠ y.1 := by intro e; exact hy (by rw [← sb2 l,e])
  simp [u0,u1,u2,hy,ne,ne',sb2]

theorem cut (l : Fin 4) (P : SigL → Prop) [DecidablePred P] (a : ℕ)
    (out : ∀ y, ¬side l y → (P y ↔ 10 ≤ a)) :
    cnt P = cnt (fun y => side l y ∧ P y) + if 10 ≤ a then 510 else 0 := by
  have e (y : SigL) : (if P y then 1 else 0 : ℕ) =
      (if side l y ∧ P y then 1 else 0) + if ¬side l y ∧ 10 ≤ a then 1 else 0 := by
    by_cases h : side l y
    · simp [h]
    · simp [h,out y h]
  unfold cnt
  rw [sum_congr rfl fun y _ => e y,sum_add_distrib]
  apply congrArg (_ + ·)
  rw [Fintype.sum_prod_type,Fin.sum_univ_four]
  fin_cases l <;> simp [side] <;> split <;> rfl

def countA (a b c : ℕ) := nQ a b c + if 13 ≤ b then nQ a (if c = 0 then 12 else 13) 20 else 0
def countS (a c d : ℕ) := nQ a (if d = 0 then 12 else 13) c + nQ a (if c = 0 then 12 else 13) d

theorem ca (l : Fin 4) (a b c : ℕ) :
    cnt (fun y => side l y ∧ u0 l y ≤ a ∧ u1 l y ≤ b ∧ u2 l y ≤ c) = countA a b c := by
  have t := cnt_A l a b c
  rw [cut l _ a (fun y h => by simp [(outside l y h).1,(outside l y h).2.1,(outside l y h).2.2.1])] at t
  exact Nat.add_right_cancel t

theorem cs (l : Fin 4) (a c d : ℕ) :
    cnt (fun y => side l y ∧ u0 l y ≤ a ∧ u2 l y ≤ c ∧ u2 (sb l) y ≤ d) = countS a c d := by
  have t := cnt_S l a c d
  rw [cut l _ a (fun y h => by simp [(outside l y h).1,(outside l y h).2.2.1,(outside l y h).2.2.2])] at t
  exact Nat.add_right_cancel t

theorem restricted (M : Finset I) (l : Fin 4) (f : ℕ → ℕ → ℕ → ℚ)
    {n : ℕ} {v w : SigL → ℕ} (b : ∀ y, v y ≤ n) (c : ∀ y, w y ≤ 20)
    (h1 : ∀ y z, f 11 y z = 0) (h2 : ∀ x z, f x (n+1) z = 0) (h3 : ∀ x y, f x y 21 = 0)
    {g : ℕ → ℕ → ℕ → ℕ}
    (hc : ∀ a b c, cnt (fun y => side l y ∧ u0 l y ≤ a ∧ v y ≤ b ∧ w y ≤ c) = g a b c) :
    umean (I → SigL) (fun h => if inside l M h then
      f (U0 M h l) (M.sup fun i => v (h i)) (M.sup fun i => w (h i)) else 0) =
      bx 10 n 20 f g M.card / 1020^M.card := by
  have join (h : I → SigL) (i j k : ℕ) :
      (if inside l M h then D3 f i j k *
        (if ∀ x ∈ M, u0 l (h x) ≤ i ∧ v (h x) ≤ j ∧ w (h x) ≤ k then 1 else 0) else 0) =
      D3 f i j k * (if ∀ x ∈ M, side l (h x) ∧ u0 l (h x) ≤ i ∧ v (h x) ≤ j ∧ w (h x) ≤ k
        then 1 else 0) := by
    simp only [forall_and]
    by_cases b : inside l M h
    · simp [inside] at b
      simp only [show (∀ i ∈ M, side l (h i)) ↔ True from iff_true_intro b,inside,if_true,true_and]
    · have nb : ¬ ∀ i ∈ M, side l (h i) := b
      simp only [nb,inside,if_false,false_and,mul_zero]
  have pull (p : Prop) [Decidable p] (S : Finset ℕ) (g : ℕ → ℚ) :
      (if p then ∑ x ∈ S, g x else 0) = ∑ x ∈ S, if p then g x else 0 := by
    by_cases b : p <;> simp [b]
  simp only [U0,PWL.ex3 M f (u0_le l) b c h1 h2 h3,pull,
    join,umean_sum,umean_mul_left,bx,sum_div]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  rw [PWL.mean_all M fun y => side l y ∧ u0 l y ≤ i ∧ v y ≤ j ∧ w y ≤ k,hc,div_pow,mul_div_assoc]

def root (free : Bool) (x : ℕ) := if free then 10 else x
def leaf (free : Bool) (M : Finset I) (h : I → SigL) (l : Fin 4) :=
  nQ (root free (U0 M h l)) (U1 M h l) (U2 M h l)
def joint (z : ℚ) (free : Bool) (x y w : ℕ) :=
  if x ≤ 10 ∧ y ≤ 20 ∧ w ≤ 20 then
    z ^ (nQ (root free x) 13 y + nQ (root free x) 13 w) else 0
def adjust (z : ℚ) (free : Bool) (x y w : ℕ) :=
  if x ≤ 10 ∧ y ≤ 13 ∧ w ≤ 20 then
    z ^ nQ (root free x) y w - z ^ nQ (root free x) 13 w else 0
def half (z : ℚ) (free : Bool) (l : Fin 4) (M : Finset I) (h : I → SigL) :=
  if inside l M h then z ^ (leaf free M h l + leaf free M h (sb l)) else 0

theorem half_eq (z : ℚ) (free : Bool) (l : Fin 4) (M : Finset I) (h : I → SigL) :
    half z free l M h =
    (if inside l M h then joint z free (U0 M h l) (U2 M h l) (U2 M h (sb l)) else 0) +
    (if inside l M h then adjust z free (U0 M h l) (U1 M h l) (U2 M h l) else 0) +
    (if inside (sb l) M h then adjust z free (U0 M h (sb l)) (U1 M h (sb l)) (U2 M h (sb l)) else 0) := by
  have e0 : U0 M h (sb l) = U0 M h l := by unfold U0; simp only [(u_sib l _).1]
  have e1 (a : Fin 4) (hz : U2 M h (sb a) ≠ 0) : U1 M h a = 13 := by
    obtain ⟨i,hi,hp⟩ := Finset.lt_sup_iff.mp (Nat.pos_of_ne_zero hz)
    refine le_antisymm (U1_le M h a) ?_
    rw [← ((u_sib a (h i)).2.resolve_left (by omega))]
    exact Finset.le_sup (f := fun i => u1 a (h i)) hi
  have si : inside (sb l) M h ↔ inside l M h := by simp [inside,side,sb2]
  simp only [half,joint,adjust,leaf,si,e0,U0_le,U1_le,U2_le,and_self,if_true]
  by_cases a : inside l M h
  · simp only [if_pos a]
    by_cases b : U2 M h l = 0
    · simp [b,nQ_c0]
    by_cases c : U2 M h (sb l) = 0
    · simp [c,nQ_c0]
    rw [e1 l c,e1 (sb l) (by rwa [sbb])]
    ring
  · simp [a]

def piece (z : ℚ) (free : Bool) (n : ℕ) :=
  bx 10 20 20 (joint z free) countS n + 2 * bx 10 13 20 (adjust z free) countA n

theorem half_mean (z : ℚ) (free : Bool) (l : Fin 4) (M : Finset I) :
    umean (I → SigL) (half z free l M) = piece z free M.card / 1020^M.card := by
  have a (x : Fin 4) := restricted M x (adjust z free) (u1_le x) (u2_le x)
    (fun _ _ => if_neg (by omega)) (fun _ _ => if_neg (by omega))
    (fun _ _ => if_neg (by omega)) (ca x)
  have s := restricted M l (joint z free) (u2_le l) (u2_le (sb l))
    (fun _ _ => if_neg (by omega)) (fun _ _ => if_neg (by omega))
    (fun _ _ => if_neg (by omega)) (cs l)
  rw [umean_congr (half_eq z free l M)]
  simp only [umean_add]
  unfold U1 U2
  rw [s,a,a,piece]
  ring

theorem depends (z : ℚ) (free : Bool) (l : Fin 4) (M : Finset I) :
    P512S.Dep M (half z free l M) := by
  intro h g e
  have si : inside l M h ↔ inside l M g :=
    forall_congr' fun i => forall_congr' fun hi => by rw [e i hi]
  have eq (f : SigL → ℕ) : (M.sup fun i => f (h i)) = M.sup fun i => f (g i) :=
    Finset.sup_congr rfl fun i hi => by rw [e i hi]
  simp only [half,leaf,U0,U1,U2,si,eq]

def hits (M : Finset I) (h : I → SigL) := ∑ l, nU M h l
def located (l : Fin 4) (M : Finset I) (h : I → SigL) := M.filter fun i => side l (h i)

theorem at_side (l : Fin 4) (M : Finset I) (h : I → SigL) :
    nU M h l = leaf (decide (M.card ≠ (located l M h).card)) (located l M h) h l := by
  let T := located l M h
  have sub : T ⊆ M := filter_subset _ _
  have sup (f : SigL → ℕ) (zero : ∀ y, ¬side l y → f y = 0) :
      (M.sup fun i => f (h i)) = T.sup fun i => f (h i) := by
    refine le_antisymm (Finset.sup_le ?_) (sup_mono sub)
    intro i hi
    by_cases inL : side l (h i)
    · exact Finset.le_sup (f := fun i => f (h i)) (show i ∈ T from mem_filter.mpr ⟨hi,inL⟩)
    · rw [zero _ inL]; exact Nat.zero_le _
  have a : U0 M h l = root (decide (M.card ≠ T.card)) (U0 T h l) := by
    by_cases eq : M.card = T.card
    · simp [root,eq,eq_of_subset_of_card_le sub eq.le]
    · have miss : ¬ M ⊆ T := fun s => eq (congrArg card (Subset.antisymm s sub))
      obtain ⟨i,hi,ht⟩ := not_subset.mp miss
      have out : ¬side l (h i) := fun p => ht (mem_filter.mpr ⟨hi,p⟩)
      simp only [root,decide_eq_true eq,if_true]
      refine le_antisymm (U0_le M h l) ?_
      rw [← (outside _ _ out).1]
      exact Finset.le_sup (f := fun i => u0 l (h i)) hi
  unfold nU leaf U1 U2
  rw [a,sup (u1 l) (fun y hy => (outside _ _ hy).2.1),
    sup (u2 l) (fun y hy => (outside _ _ hy).2.2.1)]

theorem two_sides (z : ℚ) (M : Finset I) (h : I → SigL) :
    z ^ hits M h = ∑ T ∈ M.powerset,
      half z (decide (M.card ≠ T.card)) 0 T h *
      half z (decide (M.card ≠ (M \ T).card)) 2 (M \ T) h := by
  have opp (y : SigL) : side 2 y ↔ ¬side 0 y := by
    unfold side; have := y.1.isLt; norm_num; omega
  have split : M \ located 0 M h = located 2 M h := by
    ext i
    simp [located,opp]; exact fun h => .inl h
  rw [sum_eq_single_of_mem (located 0 M h) (mem_powerset.mpr (filter_subset _ _))]
  · have yes (l) : inside l (located l M h) h := fun _ hi => (mem_filter.mp hi).2
    have sib (l) : located (sb l) M h = located l M h := by ext i; unfold located; rw [mem_filter,mem_filter]; simp only [side,sb2]
    rw [split,half,half,if_pos (yes 0),if_pos (yes 2),← pow_add,hits,Fin.sum_univ_four,
      add_assoc (nU M h 0 + nU M h 1)]
    change z ^ (nU M h 0 + nU M h (sb 0) + (nU M h 2 + nU M h (sb 2))) = _
    rw [at_side 0,at_side (sb 0),at_side 2,at_side (sb 2),sib,sib]
  · intro T ht ne
    unfold half
    split
    next left =>
      rw [if_neg,mul_zero]
      intro right
      apply ne
      ext i
      rw [located,mem_filter]
      refine ⟨fun hi => ⟨mem_powerset.mp ht hi,left i hi⟩,?_⟩
      rintro ⟨hi,hl⟩
      by_contra miss
      exact (opp _).mp (right i (mem_sdiff.mpr ⟨hi,miss⟩)) hl
    next => rw [zero_mul]

def whole (z : ℚ) (a : ℕ) :=
  ∑ i ∈ range (a+1), (a.choose i : ℚ) * piece z (decide (a ≠ i)) i *
    piece z (decide (a ≠ a-i)) (a-i)

theorem hits_mean (z : ℚ) (M : Finset I) :
    umean (I → SigL) (fun h => z ^ hits M h) = whole z M.card / 1020^M.card := by
  let f := fun i => piece z (decide (M.card ≠ i)) i *
    piece z (decide (M.card ≠ M.card-i)) (M.card-i) / 1020^M.card
  simp only [two_sides,umean_sum]
  trans ∑ T ∈ M.powerset, f T.card
  · apply sum_congr rfl
    intro T ht
    have s := mem_powerset.mp ht
    rw [P512S.indep (depends _ _ _ _) (depends _ _ _ _) (disjoint_left.mpr fun _ a b => (mem_sdiff.mp b).2 a),
      half_mean,half_mean,div_mul_div_comm,← pow_add,card_sdiff_of_subset s,
      Nat.add_sub_of_le (card_le_card s)]
  rw [sum_powerset_apply_card,whole,sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [nsmul_eq_mul]
  unfold f
  ring

end
end Pair54.Row.Live.End

namespace Pair54.Row.Live.End
open Finset PD0
open P512L (sumG sumG_eq sum_lr D2 D3 bx)
open Local11.End15
noncomputable section
set_option maxHeartbeats 1200000
set_option Elab.async false
set_option maxRecDepth 100000

def tab (i j k : ℕ) := Nat.mod (Nat.shiftRight Local11.End15.NP (8*((i*17+j)*22+k))) 256
def hitsA (i j k : ℕ) := tab i j k + if 13 ≤ j then tab i (if k = 0 then 12 else 13) 20 else 0
def hitsS (i j k : ℕ) := tab i (if k = 0 then 12 else 13) j + tab i (if j = 0 then 12 else 13) k
def pp (f : ℕ → ℕ → ℕ → ℕ) (i j k : ℕ) :=
  fn (Nat.succ i) fun x => fn (Nat.succ j) fun y => fn (Nat.succ k) fun z =>
  Nat.add (Nat.add (f i j k) (f i y z)) (Nat.add (f x j z) (f x y k))
def nn (f : ℕ → ℕ → ℕ → ℕ) (i j k : ℕ) :=
  fn (Nat.succ i) fun x => fn (Nat.succ j) fun y => fn (Nat.succ k) fun z =>
  Nat.add (Nat.add (f i j z) (f i y k)) (Nat.add (f x j k) (f x y z))
def J (free : Bool) (x y w : ℕ) :=
  cond (Nat.ble x 10 && Nat.ble y 20 && Nat.ble w 20) (
    Nat.shiftLeft 1 (Nat.mul 72 (Nat.add (tab (root free x) 13 y) (tab (root free x) 13 w)))) 0
def A (free flip : Bool) (x y w : ℕ) :=
  cond (Nat.ble x 10 && Nat.ble y 13 && Nat.ble w 20) (
    Nat.shiftLeft 1 (Nat.mul 72 (tab (root free x) (if flip then 13 else y) w))) 0

/-- The free root produces the same output for all first coordinates.
Only the boundary term of its first difference survives. -/
def plus (free : Bool) (a : ℕ) (u v : ℕ → ℕ → ℕ → ℕ) (n : ℕ) :=
  sumG (fun i => sumG (fun j => sumG (fun k => Nat.mul (u i j k) (Nat.pow (v i j k) a))
    (List.range 21)) (List.range (n+1))) (if free then [10] else List.range 11)
def sideN (free : Bool) (a : ℕ) (p m : (ℕ → ℕ → ℕ → ℕ) → ℕ → ℕ → ℕ → ℕ) :=
  plus free a (p (J free)) hitsS 20 + 2 * plus free a
    (fun i j k => p (A free false) i j k + m (A free true) i j k) hitsA 13
def eval (f : Bool) a := sideN f a pp nn - sideN f a nn pp
def rad : ℕ := 2^72
def oneSide (n i : ℕ) := fn i fun j => if j = 0 then 1 else if n = j then eval false j else eval true j
def poly (n : ℕ) := sumG (fun i => n.choose i * oneSide n i * oneSide n (n-i)) (List.range (n+1))

theorem tab_eq {i j k : ℕ} (a : i ≤ 10) (b : j ≤ 13) (c : k ≤ 20) :
    tab i j k = nQ i j k := by
  change (NP >>> (8*((i*17+j)*22+k))) % 256 = _
  rw [Nat.shiftRight_eq_div_pow,← tNQ a b c,← np i (by omega) j (by omega) k (by omega)]
  rfl

theorem hitsA_eq {i j k : ℕ} (a : i ≤ 10) (b : j ≤ 13) (c : k ≤ 20) :
    hitsA i j k = countA i j k := by
  unfold hitsA countA
  rw [tab_eq a b c,tab_eq a (show (if k = 0 then 12 else 13) ≤ 13 by split <;> omega) le_rfl]

theorem hitsS_eq {i j k : ℕ} (a : i ≤ 10) (b : j ≤ 20) (c : k ≤ 20) :
    hitsS i j k = countS i j k := by
  unfold hitsS countS
  rw [tab_eq a (show (if k = 0 then 12 else 13) ≤ 13 by split <;> omega) b,
    tab_eq a (show (if j = 0 then 12 else 13) ≤ 13 by split <;> omega) c]

theorem pow_eq (n : ℕ) : ((Nat.shiftLeft 1 (Nat.mul 72 n) : ℕ) : ℚ) = (rad : ℚ)^n := by
  change (↑(1 <<< (72*n) : ℕ) : ℚ) = _
  rw [Nat.shiftLeft_eq,one_mul,pow_mul,Nat.cast_pow]
  rfl

theorem top {i : ℕ} (f : Bool) (hi : i ≤ 10) : root f i ≤ 10 := by
  unfold root; split <;> omega

theorem joint_eq (f : Bool) (i j k : ℕ) :
    (J f i j k : ℚ) = joint rad f i j k := by
  unfold J joint
  by_cases t : i ≤ 10 ∧ j ≤ 20 ∧ k ≤ 20
  · rw [if_pos t,Bool.cond_eq_ite,if_pos (by simp [Bool.and_eq_true,Nat.ble_eq,t]),pow_eq,
      tab_eq (top f t.1) le_rfl t.2.1,tab_eq (top f t.1) le_rfl t.2.2]
    rfl
  · rw [if_neg t,Bool.cond_eq_ite,if_neg (by simp only [Bool.and_eq_true,Nat.ble_eq]; tauto),Nat.cast_zero]

theorem adjust_eq (f : Bool) (i j k : ℕ) :
    (A f false i j k : ℚ) - A f true i j k = adjust rad f i j k := by
  unfold A adjust
  by_cases t : i ≤ 10 ∧ j ≤ 13 ∧ k ≤ 20
  · simp only [Bool.cond_eq_ite,Bool.and_eq_true,Nat.ble_eq,t.1,t.2.1,t.2.2,and_self,if_true,
      Bool.false_eq_true,if_false,pow_eq]
    rw [tab_eq (top f t.1) t.2.1 t.2.2,tab_eq (top f t.1) le_rfl t.2.2]
  · rw [if_neg t]
    have e : ¬ ((i ≤ 10 ∧ j ≤ 13) ∧ k ≤ 20) := by tauto
    simp only [Bool.cond_eq_ite,Bool.and_eq_true,Nat.ble_eq,if_neg e,sub_self]

theorem signed (f : ℕ → ℕ → ℕ → ℕ) (i j k : ℕ) :
    (pp f i j k : ℚ) - nn f i j k = D3 (fun x y z => (f x y z : ℚ)) i j k := by
  change (↑((f i j k + f i (j+1) (k+1)) + (f (i+1) j (k+1) + f (i+1) (j+1) k)) : ℚ) -
    ↑((f i j (k+1) + f i (j+1) k) + (f (i+1) j k + f (i+1) (j+1) (k+1))) = _
  unfold D3 D2
  push_cast
  ring

theorem evaluate (free : Bool) (a n : ℕ) (p m c : ℕ → ℕ → ℕ → ℕ)
    (F : ℕ → ℕ → ℕ → ℚ) (C : ℕ → ℕ → ℕ → ℕ)
    (eq : ∀ i j k, (p i j k : ℚ) - m i j k = D3 F i j k)
    (stable : free = true → ∀ i < 10, F i = F (i+1))
    (agree : ∀ {i j k}, i ≤ 10 → j ≤ n → k ≤ 20 → c i j k = C i j k) :
    (plus free a p c n : ℚ) - plus free a m c n = bx 10 n 20 F C a := by
  have slice (i) (hi : i ≤ 10) :
      (↑(sumG (fun j => sumG (fun k => p i j k * c i j k ^ a)
         (List.range 21)) (List.range (n+1))) : ℚ) -
      ↑(sumG (fun j => sumG (fun k => m i j k * c i j k ^ a)
         (List.range 21)) (List.range (n+1))) =
      ∑ j ∈ range (n+1), ∑ k ∈ range 21, D3 F i j k * (C i j k : ℚ)^a := by
    simp only [sumG_eq,sum_lr,Nat.cast_sum,Nat.cast_mul,Nat.cast_pow,← sum_sub_distrib]
    refine sum_congr rfl fun j hj => sum_congr rfl fun k hk => ?_
    rw [← sub_mul,eq,agree hi (Nat.le_of_lt_succ (mem_range.mp hj)) (Nat.le_of_lt_succ (mem_range.mp hk))]
  unfold plus bx
  split
  next h =>
    rw [sum_eq_single_of_mem 10 (mem_range.mpr (by decide))]
    · simp only [sumG_eq,List.map_singleton,List.sum_singleton]
      simpa only [sumG_eq] using! slice 10 le_rfl
    · intro i hi ne
      have := mem_range.mp hi
      simp only [D3,stable h i (by omega),sub_self,zero_mul,sum_const_zero]
  next =>
    simp only [sumG_eq,sum_lr,Nat.cast_sum,← sum_sub_distrib]
    refine sum_congr rfl fun i hi => ?_
    simpa only [sumG_eq,sum_lr,Nat.cast_sum,← sum_sub_distrib] using!
      slice i (Nat.le_of_lt_succ (mem_range.mp hi))

theorem value_eq (f : Bool) (a : ℕ) :
    (sideN f a pp nn : ℚ) - sideN f a nn pp = piece rad f a := by
  have s := evaluate f a 20 (pp (J f)) (nn (J f)) hitsS (joint rad f) countS
    (fun i j k => by rw [signed]; simp only [joint_eq])
    (by intro h i hi; subst f; funext j k; simp [joint,root,hi.le,hi]) hitsS_eq
  have u := evaluate f a 13
    (fun i j k => pp (A f false) i j k + nn (A f true) i j k)
    (fun i j k => nn (A f false) i j k + pp (A f true) i j k)
    hitsA (adjust rad f) countA (by
      intro i j k
      push_cast
      rw [show ∀ x y z w : ℚ, x+y-(z+w) = (x-z)-(w-y) by intros; ring,
        signed,signed]
      have h : adjust rad f = fun i j k => (A f false i j k : ℚ) - A f true i j k :=
        funext fun i => funext fun j => funext fun k => (adjust_eq f i j k).symm
      rw [h]; unfold D3 D2; ring)
    (by intro h i hi; subst f; funext j k; simp [adjust,root,hi.le,hi]) hitsA_eq
  unfold sideN piece
  push_cast
  linarith only [s,u]

theorem eval_eq (f : Bool) (a : ℕ) : (eval f a : ℚ) = piece rad f a := by
  have e := half_mean rad f 0 (univ : Finset (Fin a))
  rw [card_univ,Fintype.card_fin] at e
  have pos : 0 ≤ piece rad f a := by
    rw [eq_div_iff (by positivity)] at e
    rw [e.symm]
    apply mul_nonneg _ (by positivity)
    apply ShrincsGolfCandidate.M167_2832.OccFirewall.umean_nonneg
    intro h
    unfold half; split <;> positivity
  rw [← value_eq] at pos ⊢
  exact Nat.cast_sub (Nat.cast_le (α := ℚ) |>.mp (sub_nonneg.mp pos))

theorem piece_zero (z : ℚ) (f : Bool) : piece z f 0 = 1 := by
  have t := half_mean z f 0 (∅ : Finset (Fin 1))
  have he : half z f 0 (∅ : Finset (Fin 1)) = fun _ => 1 := by
    funext h
    simp [half,inside,leaf,U2,nQ_c0]
  rw [he,ShrincsGolfCandidate.M167_2832.OccFirewall.umean_const,card_empty,pow_zero,div_one] at t
  exact t.symm

theorem oneSide_eq (n i : ℕ) : (oneSide n i : ℚ) = piece rad (decide (n ≠ i)) i := by
  unfold oneSide
  rw [fn_eq]
  by_cases z : i = 0
  · subst i
    rw [if_pos rfl,Nat.cast_one,piece_zero]
  rw [if_neg z]
  by_cases h : n = i
  · rw [if_pos h,decide_eq_false (not_not.mpr h)]
    exact eval_eq _ _
  rw [if_neg h,decide_eq_true h]
  exact eval_eq _ _

theorem poly_eq (a : ℕ) : (poly a : ℚ) = whole rad a := by
  unfold poly whole
  simp only [sumG_eq,sum_lr,Nat.cast_sum,Nat.cast_mul,oneSide_eq]

end
end Pair54.Row.Live.End

namespace Pair54.Row.Live.End
open Finset PD0 Flow
open P512L (sumG sumG_eq sum_lr)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def field (bits t j : ℕ) := Nat.mod (Nat.shiftRight t (Nat.mul bits j)) (Nat.pow 2 bits)
def tag (x : ℕ) := Nat.log2 (2*1020^5/x^5)/2
def extract (p k : ℕ) :=
  sumG (fun i => fn (Nat.add i 1) fun x =>
    Nat.shiftLeft (Nat.mul (field 72 p x) (Nat.pow x k)) (Nat.mul 96 (tag x))) (List.range 1020)

def rowCheck (a p : ℕ) : Bool := (List.range 3).all fun k =>
  fn (extract p k) fun t =>
  fn (atH (Radix.book k).base a 0 0) fun base =>
  ((List.range 79).all fun j => Nat.beq (field 384 base j)
    (Nat.div (Nat.shiftLeft (field 96 t j) 196) (Nat.pow 1020 (Nat.add a k)))) &&
  (List.range (8-a)).all fun b => atH (Radix.book k).base a b 0 == base

def testRow (a : ℕ) := fn (poly a) (rowCheck a)
theorem check1 : testRow 1 = true := by decide +kernel
theorem check2 : testRow 2 = true := by decide +kernel
theorem check3 : testRow 3 = true := by decide +kernel
theorem check4 : testRow 4 = true := by decide +kernel
theorem check5 : testRow 5 = true := by decide +kernel
theorem check6 : testRow 6 = true := by decide +kernel
theorem check7 : testRow 7 = true := by decide +kernel

theorem all_checks {a : ℕ} (ha : 0 < a) (hu : a ≤ 7) : testRow a = true := by
  interval_cases a
  exacts [check1,check2,check3,check4,check5,check6,check7]

end
end Pair54.Row.Live.End


/-! Decode the terminal histogram twice. First by accepted slot count,
then by score. The bounds below rule out carries in either sum. -/
namespace Pair54.Row.Live.End
open Finset Local11.End15
open PWL (SigL)
open ShrincsGolfCandidate.M167_2832.OccFirewall
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1500000

variable {I : Type} [Fintype I] [DecidableEq I]

theorem field_eq (b t i : ℕ) : field b t i = t/(2^b)^i % (2^b) := by
  change (t >>> (b*i)) % (2^b) = _
  rw [Nat.shiftRight_eq_div_pow,pow_mul]

theorem field_add {b x : ℕ} (h : x < 2^b) (y : ℕ) :
    field b (x+2^b*y) 0 = x ∧ ∀ i, field b (x+2^b*y) (i+1) = field b y i := by
  simp only [field_eq,pow_zero,Nat.div_one,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h]
  refine ⟨trivial,fun i => ?_⟩
  rw [pow_succ',← Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ (by positivity),
    Nat.div_eq_of_lt h,zero_add]

theorem field_sum {α : Type} (S : Finset α) (b : ℕ) (g v : α → ℕ)
    (bound : ∑ i ∈ S, v i < 2^b) (j : ℕ) :
    field b (∑ i ∈ S, (2^b)^(g i) * v i) j =
      ∑ i ∈ S, if g i = j then v i else 0 := by
  let f := fun t => ∑ i ∈ S, if g i = t then v i else 0
  have B (t) : f t < 2^b := lt_of_le_of_lt (sum_le_sum fun i _ => by split <;> omega) bound
  let r := fun t => ∑ i ∈ S, if t ≤ g i then (2^b)^(g i-t) * v i else 0
  have e (t) : r t = f t + 2^b*r (t+1) := by
    unfold r f
    rw [mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rcases lt_trichotomy (g i) t with h|h|h
    · simp [show ¬t ≤ g i by omega,show ¬t+1 ≤ g i by omega,h.ne]
    · simp [h]
    · rw [if_pos h.le,if_neg h.ne',if_pos (show t+1 ≤ g i from h),zero_add,show g i-t = g i-(t+1)+1 by omega,
        pow_succ',mul_assoc]
  have get (t j : ℕ) : field b (r t) j = f (t+j) := by
    induction j generalizing t with
    | zero => rw [e,(field_add (B t) _).1,Nat.add_zero]
    | succ j ih =>
      rw [e,(field_add (B t) _).2,ih,show t+1+j=t+(j+1) by omega]
  simpa only [r,f,Nat.zero_le,if_true,Nat.sub_zero,zero_add] using get 0 j

omit [Fintype I] [DecidableEq I] in
theorem hits_le (M : Finset I) (h : I → SigL) : hits M h ≤ 1020 := by
  have le (l) : nU M h l ≤ 255 := by
    unfold nU nQ
    refine le_trans (sum_le_sum (g := fun _ => 1) fun _ _ => by split <;> omega) ?_
    simp
  refine le_trans (sum_le_sum (fun l _ => le l)) ?_
  simp

theorem restrict_hits (M : Finset I) (F : ℕ → ℚ) :
    umean (I → SigL) (fun h => F (hits M h)) =
    umean (M → SigL) (fun h => F (hits univ h)) := by
  rw [← ShrincsGolfCandidate.M167_2832.OccDPBridge.umean_restrict_finset M
      (fun h : M → SigL => F (hits univ h))]
  apply umean_congr
  intro h
  have e (f : SigL → ℕ) : (univ.sup fun i : M => f (h i)) = M.sup fun i => f (h i) :=
    sup_attach M (fun i => f (h i))
  simp only [hits,nU,U0,U1,U2,e]

omit [Fintype I] in
theorem hit_count (M : Finset I) (ha : M.card ≤ 7) (x : ℕ) :
    field 72 (poly M.card) x =
      (univ.filter fun h : M → SigL => hits univ h = x).card := by
  have t := hits_mean rad (univ : Finset M)
  simp only [umean,card_univ,Fintype.card_coe,Fintype.card_fun,Fintype.card_prod,
    Fintype.card_fin,← poly_eq,← Nat.cast_pow,← Nat.cast_sum] at t
  have sz : Fintype.card (M → SigL) = 1020^M.card := by
    rw [Fintype.card_fun,Fintype.card_coe,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
  have e : poly M.card = ∑ h : M → SigL, (2^72)^(hits univ h) * 1 := by
    simp only [mul_one]
    apply Nat.cast_injective (R := ℚ)
    apply (div_left_inj' (show (1020:ℚ)^M.card ≠ 0 by positivity)).mp
    simpa only [Nat.cast_pow,Nat.cast_ofNat,rad] using! t.symm
  have le : ∑ _ : M → SigL, 1 < 2^72 := by
    rw [sum_const,card_univ,sz,smul_eq_mul,mul_one]
    exact lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) ha) (by decide)
  rw [e,field_sum _ _ _ _ le,← sum_filter,sum_const,smul_eq_mul,mul_one]

omit [Fintype I] in
theorem by_hits (M : Finset I) (ha : M.card ≤ 7) (f : ℕ → ℕ) (hf : f 0 = 0) :
    ∑ h : M → SigL, f (hits univ h) =
      ∑ i ∈ range 1020, field 72 (poly M.card) (i+1) * f (i+1) := by
  have b (h : M → SigL) (_ : h ∈ univ) : hits univ h ∈ range (1020+1) :=
    mem_range.mpr (Nat.lt_succ_of_le (hits_le _ _))
  rw [← sum_fiberwise_of_maps_to b, sum_range_succ']
  have e (x : ℕ) :
      ∑ h : M → SigL with hits univ h = x, f (hits univ h) =
        field 72 (poly M.card) x * f x := by
    rw [hit_count M ha,← smul_eq_mul,← sum_const]
    exact sum_congr rfl fun h hh => congrArg f (mem_filter.mp hh).2
  simp only [e,hf,mul_zero,add_zero]

def numerator (j k x : ℕ) := if x ≠ 0 ∧ tag x = j then x^k else 0
def total (a j k : ℕ) := field 96 (extract (poly a) k) j

theorem extract_eq (p k : ℕ) :
    extract p k = ∑ i ∈ range 1020, (2^96)^(tag (i+1)) * (field 72 p (i+1) * (i+1)^k) := by
  rw [extract,P512L.sumG_eq,P512L.sum_lr]
  apply sum_congr rfl
  intro i _
  rw [PD0.fn_eq]
  change ((field 72 p (i+1) * (i+1)^k) <<< (96 * tag (i+1))) = _
  rw [Nat.shiftLeft_eq,pow_mul,mul_comm]

omit [Fintype I] in
theorem total_eq (M : Finset I) (ha : M.card ≤ 7) (j k : ℕ) (hk : k ≤ 2) :
    total M.card j k = ∑ h : M → SigL, numerator j k (hits univ h) := by
  have lim : (∑ i ∈ range 1020, field 72 (poly M.card) (i+1) * (i+1)^k) < 2^96 := by
    have e := by_hits M ha (fun x => if x = 0 then 0 else x^k) (by simp)
    simp only [Nat.succ_ne_zero,if_false] at e
    rw [← e]
    apply lt_of_le_of_lt (sum_le_sum (g := fun _ => 1020^2) ?_)
    · rw [sum_const,card_univ,Fintype.card_fun,Fintype.card_coe,smul_eq_mul,
        show Fintype.card SigL = 1020 by simp [SigL],← pow_add]
      exact lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (show M.card+2 ≤ 9 by omega)) (by decide)
    intro h _
    split
    · exact Nat.zero_le _
    · exact (Nat.pow_le_pow_left (hits_le _ _) k).trans (Nat.pow_le_pow_right (by decide) hk)
  rw [total,extract_eq,field_sum _ _ _ _ lim,by_hits M ha _ (by simp [numerator])]
  simp [numerator,mul_ite]

theorem average_eq (M : Finset I) (ha : M.card ≤ 7) (j k : ℕ) (hk : k ≤ 2) :
    umean (I → SigL) (fun h => (numerator j k (hits M h) : ℚ) * 2^196 / 1020^k) =
      (↑(total M.card j k * 2^196 : ℕ) : ℚ) / ↑(1020^(M.card+k) : ℕ) := by
  rw [restrict_hits M (fun x => (numerator j k x : ℚ) * 2^196 / 1020^k),total_eq M ha j k hk]
  unfold umean
  rw [← sum_div,← sum_mul,Fintype.card_fun,Fintype.card_coe,show Fintype.card SigL = 1020 by simp [SigL]]
  push_cast
  rw [div_div, pow_add]
  ring

theorem base_eq {a b k j : ℕ} (lo : 0 < a) (hi : a+b ≤ 7) (hk : k ≤ 2) (hj : j < 79) :
    Radix.get (Flow.atH (Radix.book k).base a b 0) j =
      (total a j k * 2^196) / 1020^(a+k) := by
  have t := all_checks lo (show a ≤ 7 by omega)
  rw [testRow,PD0.fn_eq,rowCheck] at t
  have e := List.all_eq_true.mp t k (List.mem_range.mpr (by omega))
  rw [PD0.fn_eq,PD0.fn_eq] at e
  obtain ⟨eq,same⟩ := Bool.and_eq_true_iff.mp e
  have he := Nat.eq_of_beq_eq_true (List.all_eq_true.mp eq j (List.mem_range.mpr hj))
  rw [beq_iff_eq.mp (List.all_eq_true.mp same b (List.mem_range.mpr (by omega)))]
  rw [field_eq] at he
  change _ = (total a j k <<< 196) / 1020^(a+k) at he
  rw [Nat.shiftLeft_eq] at he
  exact he

variable {q k U j : ℕ} {s : Bool}

theorem final_eq (M : Finset (Fin q)) (h : Fin q → SigL) :
    Local11.finalShare M h = (hits M h : ℚ) / 1020 := by
  rw [share_eq,hits,Nat.cast_sum]

theorem term_eq (p : Pop) (hp : p 0+p 1 ≤ 7) (hj : j < 79) (x : ℕ) :
    ((x:ℚ)/1020)^k * test j (fine 14 p ((x:ℚ)/1020)) =
    (numerator j k x : ℚ) * 2^196 / 1020^k := by
  have tagEq : logScore ((x:ℚ)/1020) = tag x := by
    simpa only [Nat.cast_ofNat] using! logScore_ratio x 1020
  by_cases z : x = 0
  · simp [z,test,numerator,fine,show 79 ≠ j by omega]
  have ne : (x:ℚ)/1020 ≠ 0 := div_ne_zero (by exact_mod_cast z) (by norm_num)
  simp only [test,fine,ne,show ¬ p 0 ≥ 8 by omega,show (14 : Fin 15).val = 14 by rfl,
    show (14:ℕ) ≠ 0 by decide,if_false,not_lt.mpr hp,false_or,if_true,tagEq,numerator,z,ne_eq,
    not_false_eq_true,true_and]
  rw [div_pow]
  split <;> push_cast <;> ring

theorem terminal_ok (U : ℕ) (s : Bool) (hk : k ≤ 2) : Radix.terminal U k s := by
  intro q _ _ p hp j hj
  obtain ⟨κ,rfl⟩ := realize p hp
  have sz : population κ 0 + population κ 1 + population κ 2 + population κ 3 = q := by
    rwa [load,Fin.sum_univ_four] at hp
  let M := layer κ 0
  have cm : M.card = population κ 0 := rfl
  rw [last_law]
  change bracket (umean (Fin q → SigL) fun h =>
    Local11.finalShare M h ^ k * test j (fine 14 (population κ) (Local11.finalShare M h)))
    _ _
  have init : Radix.lookup 7 j (Radix.mid q k 0) (population κ) =
      if 0 < population κ 0 ∧ population κ 0 + population κ 1 ≤ 7 then
        Radix.get (Flow.atH (Radix.book k).base (population κ 0) (population κ 1) 0) j else 0 := by
    rw [Radix.lookup,Radix.mid,Radix.iterate]
    split
    next =>
      rw [Radix.at_cells _ _ _ _ _ _ (by omega)]
      split_ifs <;> first | rfl | omega | exact Radix.get_zero _
    next => rw [if_neg (by omega)]
  rw [init]
  split
  next ok =>
    simp only [final_eq,term_eq _ ok.2 hj]
    rw [average_eq M (by omega) j k hk,cm,base_eq ok.1 ok.2 hk hj]
    have h := floor_bracket ((↑(total (population κ 0) j k * 2^196 : ℕ) : ℚ) /
      ↑(1020^(population κ 0+k) : ℕ)) (by positivity)
    rw [Nat.floor_div_eq_div] at h
    exact h
  next off =>
    have zero (h : Fin q → SigL) : fine 14 (population κ) (Local11.finalShare M h) = 79 := by
      by_cases big : population κ 0 + population κ 1 > 7
      · simp [fine,big]
      have empty : M = ∅ := card_eq_zero.mp (by omega)
      simp [fine,final_eq,empty,hits,nU,U2,nQ_c0]
    simp only [zero,test,if_neg (show 79 ≠ j by omega),mul_zero,umean_const,bracket]
    norm_num

end
end Pair54.Row.Live.End
