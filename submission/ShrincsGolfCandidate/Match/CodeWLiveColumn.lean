-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.Match.CodeWLivePacked
import ShrincsGolfCandidate.Match.CodeWLiveTests

/-! Check the initial fork rows and recover the U16 column before
importing the window arguments. The terminal table is shared by every
load. Both powers select exactly the same score interval. -/
namespace Pair54.Row.Live.Pairs.Fork.Run
open Finset Flow Stripe.Column
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000
set_option exponentiation.threshold 100000

variable {q k a b j : ℕ}

def initCheck (k a : ℕ) := (List.range (8-a)).all fun b =>
  Nat.beq (stack a b k 79) (Stripe.BranchTest.base k a b)

theorem init_ok (hk : k = 0 ∨ k = 2) (ha : 0 < a) (hm : a+b ≤ 7) :
    stack a b k 79 = Stripe.BranchTest.base k a b := by
  have h : initCheck k a = true := by
    have hu : a ≤ 7 := by omega
    rcases hk with rfl|rfl <;> interval_cases a <;> decide +kernel
  exact Nat.eq_of_beq_eq_true (List.all_eq_true.mp h b (List.mem_range.mpr (by omega)))

theorem steps_eq (hk : k = 0 ∨ k = 2) (q n : ℕ) :
    hist q k n = Stripe.BranchTest.steps q k n := by
  induction n with
  | zero =>
    rw [hist]
    change _ = Flow.cells q 7 fun a b _ => Stripe.BranchTest.base k a b
    unfold Flow.cells
    apply List.map_congr_left
    intro i hi
    split
    · rfl
    next h =>
      simp only [Bool.or_eq_true,decide_eq_true_eq] at h
      simp only [init_ok (a := i/8) (b := i%8) hk (by omega) (by omega)]
  | succ n ih =>
    rw [hist,ih,applyRows_eq]
    rcases hk with rfl|rfl
    · rw [show (Radix.book 0).law = Packed.Fine0law from rfl, Fine0Law_eq]
      rfl
    · rw [show (Radix.book 2).law = Packed.Fine2law from rfl, Fine2Law_eq]
      rfl

theorem result_eq (hk : k = 0 ∨ k = 2) (q : ℕ) :
    result q k = Stripe.BranchTest.score q k := by
  rw [result,steps_eq hk]
  rcases hk with rfl|rfl <;> rfl

open Stripe.BranchTest (fits checks lo hi)
theorem ranges (l : 14 ≤ q) (u : q ≤ 26) : fits q 2 = true ∧ fits q 0 = true := by
  interval_cases q
  · exact ⟨Stripe.BranchTest.fit14_2,Stripe.BranchTest.fit14_0⟩
  · exact ⟨Stripe.BranchTest.fit15_2,Stripe.BranchTest.fit15_0⟩
  · exact ⟨Stripe.BranchTest.fit16_2,Stripe.BranchTest.fit16_0⟩
  · exact ⟨Stripe.BranchTest.fit17_2,Stripe.BranchTest.fit17_0⟩
  · exact ⟨Stripe.BranchTest.fit18_2,Stripe.BranchTest.fit18_0⟩
  · exact ⟨Stripe.BranchTest.fit19_2,Stripe.BranchTest.fit19_0⟩
  · exact ⟨Stripe.BranchTest.fit20_2,Stripe.BranchTest.fit20_0⟩
  · exact ⟨Stripe.BranchTest.fit21_2,Stripe.BranchTest.fit21_0⟩
  · exact ⟨Stripe.BranchTest.fit22_2,Stripe.BranchTest.fit22_0⟩
  · exact ⟨Stripe.BranchTest.fit23_2,Stripe.BranchTest.fit23_0⟩
  · exact ⟨Stripe.BranchTest.fit24_2,Stripe.BranchTest.fit24_0⟩
  · exact ⟨Stripe.BranchTest.fit25_2,Stripe.BranchTest.fit25_0⟩
  · exact ⟨Stripe.BranchTest.fit26_2,Stripe.BranchTest.fit26_0⟩

theorem prices (l : 14 ≤ q) (u : q ≤ 26) (hj : j ∈ Ico 26 66) :
    lo q j ≤ valueAt q 2 j ∧ valueAt q 0 j ≤ hi q j := by
  obtain ⟨v,w⟩ := ranges l u
  rw [fits,Radix.force_eq,checks,List.all_eq_true] at v w
  have hj := mem_Ico.mp hj
  have e : j-26 ∈ List.range 40 := List.mem_range.mpr (by omega)
  specialize v _ e
  specialize w _ e
  simp only [show j-26+26 = j by omega,show (2:ℕ) ≠ 0 by decide,if_false,if_true,
    Nat.ble_eq] at v w
  rw [valueAt,valueAt,result_eq (.inr rfl),result_eq (.inl rfl)]
  exact ⟨v,w⟩

def num := 3110333757880712215973914390876313878528
def den := 236637227786436943170554815294651165008544921875
def fork176 (q : ℕ) := ([7221934118, 17025602692, 38648767230, 84814009175, 180518954317, 373680403658, 754086327938, 1486494132642, 2867404242422, 5420822057272, 10057259519039, 18333857701312, 32874037045037, 58035622751841, 100961322392281] : List ℕ).getD (q-14) 0

def bid (v w : ℕ) := v * den^2 - (w+Clip.err) * num^2
def offer (q : ℕ) := ∑ j ∈ Ico 26 66, bid (lo q j) (hi q j)

def verified (q : ℕ) := ([7227188813, 17050066352, 38716165522, 84973541579, 180869940639, 374418058312, 755585083575, 1489457271401, 2873125866478, 5431638339964, 10077312564303, 18370367952385, 32939390011524] : List ℕ).getD (q-14) 0

theorem enough (l : 14 ≤ q) (u : q ≤ 26) :
    verified q * 2^17 * den^2 ≤ offer q := by
  interval_cases q <;> decide +kernel

theorem credit26 (q : ℕ) (l : 14 ≤ q) (u : q ≤ 26) :
    Loss.units 176 (verified q) ≤ forks 16 q ((num:ℚ)/den) := by
  apply certify (by omega) (by decide)
  refine (enough l u).trans ?_
  let f := fun j => bid (valueAt q 2 j) (valueAt q 0 j)
  change offer q ≤ ∑ j ∈ range 79, f j
  have sub : Ico 26 66 ⊆ range 79 := fun j hj => mem_range.mpr ((mem_Ico.mp hj).2.trans (by decide))
  refine le_trans ?_ (sum_le_sum_of_subset sub (f := f))
  apply sum_le_sum
  intro j hj
  obtain ⟨v,w⟩ := prices l u hj
  exact tsub_le_tsub (Nat.mul_le_mul_right _ v)
    (Nat.mul_le_mul_right _ (Nat.add_le_add_right w _))

theorem fork26 (q : ℕ) (l : 14 ≤ q) (u : q ≤ 26) :
    Loss.units 176 (fork176 q) ≤ forks 16 q ((num:ℚ)/den) := by
  refine le_trans ?_ (credit26 q l u)
  interval_cases q <;> decide +kernel

end
end Pair54.Row.Live.Pairs.Fork.Run

/-! Early pairs use the ordinary twelve-step middle table. Keep the
two leading draws shared. A selector may drop any set of events but
must retain identical events for mass and product. -/
namespace Pair54.Row.Live.Pairs.Early
open ShrincsGolfCandidate.CodeW Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 500000
variable {q k n j : ℕ}

theorem scale (s : Bool) (k : ℕ) (rs : Fin n → Fin 15)
    (κ : State q) (f : ℕ → ℚ) :
    chain 16 s k (byPop fine) n rs κ (fun j => 2^196 * f j) =
    2^196 * chain 16 s k (byPop fine) n rs κ f := by
  induction n generalizing κ f with
  | zero => rfl
  | succ n ih =>
    rw [chain,chain,← umean_mul_left]
    apply umean_congr
    intro d
    dsimp only
    rw [ih _ _ (fun j => f (byPop fine (rs 0) κ (portion 16 s (rs 0) κ d) + j))]
    exact mul_left_comm _ _ _

def row (q k j : ℕ) (p : Pop) := Radix.lookup 7 j (Radix.mid q k 12) p

theorem suffix_est (l : 2 ≤ q) (u : q ≤ 28) (s : Bool) (hk : k ≤ 2)
    (hj : j < 79) (p : Pop) (hp : load p = q) :
    bracket (2^196 * bin 16 q 13 k s p j) (row q k j p) Clip.err := by
  have h := Axis.suffix_ok 16 s hk l u 12 le_rfl (rounds 13)
    (fun i => by change (15-13+i.val)%15+12=14+i.val; omega) p hp hj
  unfold suffix test at h
  rw [scale s k _ _ (fun i => if i = j then 1 else 0)] at h
  exact ⟨h.1,h.2.trans (add_le_add le_rfl (Nat.cast_le.mpr (by unfold Radix.error Clip.err; omega)))⟩

abbrev Draw (q : ℕ) := (Fin q → Fin 16) × Sample q 0 × Sample q 1
def state (x : Draw q) := population (middle (initial (0,x.1)) x.2.1 x.2.2)
def product (s t : Bool) (x : Draw q) :=
  head 16 s (initial (0,x.1)) x.2.1 x.2.2 * head 16 t (initial (2,x.1)) x.2.1 x.2.2

def moment (keep : Draw q → Bool) (s t : Bool) (k a j : ℕ) (x : Draw q) :=
  let p := state x
  if keep x ∧ p 0 = a then
    if k = 0 then (row q 0 j p : ℚ) + Clip.err else product s t x * row q 2 j p
  else 0

def gain (keep : Draw q → Bool) (s t : Bool) (b : ℚ) (a j : ℕ) (x : Draw q) :=
  moment keep s t 2 a j x - b^2 * moment keep s t 0 a j x

theorem point (l : 2 ≤ q) (u : q ≤ 28) (keep : Draw q → Bool) (s t : Bool)
    (b : ℚ) (x : Draw q) :
    (∑ a ∈ range 8, ∑ j ∈ range 79, max 0 (gain keep s t b a j x)) ≤
      2^196 * credit 16 q 13 s (state x) (product s t x) b := by
  rw [sum_comm,credit,mul_sum]
  apply sum_le_sum
  intro j hj
  have hj := mem_range.mp hj
  have hp : load (state x) = q := population_load _
  have c : 0 ≤ product s t x := by
    unfold product head
    exact mul_nonneg (mul_nonneg (portion_bounds _ _ _ _).1 (portion_bounds _ _ _ _).1)
      (mul_nonneg (portion_bounds _ _ _ _).1 (portion_bounds _ _ _ _).1)
  have bd := sub_le_sub
    (mul_le_mul_of_nonneg_left (suffix_est l u s (by decide : 2 ≤ 2) hj _ hp).1 c)
    (mul_le_mul_of_nonneg_left (suffix_est l u s (by decide : 0 ≤ 2) hj _ hp).2 (sq_nonneg b))
  rw [mul_max_of_nonneg _ _ (by positivity),mul_zero,mul_sub,mul_left_comm _ (product s t x),
    mul_left_comm _ (b^2)]
  by_cases ha : state x 0 < 8
  · rw [sum_eq_single_of_mem (state x 0) (mem_range.mpr ha)]
    · by_cases h : keep x = true
      · simpa only [gain,moment,h,and_self,if_true,if_false,show (2:ℕ) ≠ 0 by decide]
          using max_le_max (le_refl (0:ℚ)) bd
      · simp [gain,moment,h]
    · intro a _ ne
      simp [gain,moment,Ne.symm ne]
  · have z (a : ℕ) (h : a ∈ range 8) : state x 0 ≠ a := by
      have := mem_range.mp h
      omega
    rw [sum_eq_zero (fun a h => by simp [gain,moment,z a h])]
    exact le_max_left _ _

def pooled (keep : Draw q → Bool) (s t : Bool) (k a j : ℕ) :=
  umean (Draw q) (moment keep s t k a j)

theorem collected (l : 2 ≤ q) (u : q ≤ 28) (keep : Draw q → Bool) (s t : Bool) (b : ℚ) :
    (∑ a ∈ range 8, ∑ j ∈ range 79, max 0
      (pooled keep s t 2 a j - b^2 * pooled keep s t 0 a j)) ≤
    2^196 * early q b s t := by
  have h := umean_mono (point l u keep s t b)
  rw [umean_mul_left] at h
  have E : umean (Draw q) (fun x => credit 16 q 13 s (state x) (product s t x) b) =
      early q b s t := by
    rw [umean_prod]
    apply umean_congr
    intro v
    rw [umean_prod]
    rfl
  rw [E] at h
  refine le_trans ?_ h
  simp only [umean_sum]
  refine sum_le_sum fun a _ => sum_le_sum fun j _ => ?_
  unfold pooled
  rw [← umean_mul_left,← avg_subtract]
  have z : (0:ℚ) ≤ umean (Draw q) (fun x => max 0 (gain keep s t b a j x)) :=
    umean_nonneg fun _ => le_max_left _ _
  have v := umean_mono (fun x : Draw q => le_max_right (0:ℚ) (gain keep s t b a j x))
  exact max_le z v

abbrev Select (q : ℕ) := Bool → Bool → Draw q → Bool

def total (keep : Select q) (k a j : ℕ) :=
  ∑ v : Bool × Bool, (multiplicity v : ℚ) *
    pooled (keep v.1 v.2) v.1 v.2 k a j

theorem combined (l : 2 ≤ q) (u : q ≤ 28) (keep : Select q) (b : ℚ) :
    (∑ a ∈ range 8, ∑ j ∈ range 79, max 0
      (total keep 2 a j - b^2 * total keep 0 a j)) ≤
    16 * (2^196 * front q b) := by
  have div16 (x : ℚ) : 16 * (x / 16) = x := by ring
  rw [front,mul_left_comm,div16,mul_sum]
  let piece := fun (v : Bool × Bool) => (multiplicity v : ℚ) * (∑ a ∈ range 8, ∑ j ∈ range 79,
      max 0 (pooled (keep v.1 v.2) v.1 v.2 2 a j -
        b^2 * pooled (keep v.1 v.2) v.1 v.2 0 a j))
  refine le_trans (b := ∑ v, piece v) ?_ ?_
  · unfold piece
    simp only [mul_sum]
    rw [sum_comm (s := univ)]
    refine sum_le_sum fun a _ => ?_
    rw [sum_comm (s := univ)]
    refine sum_le_sum fun j _ => ?_
    unfold total
    rw [mul_sum,← sum_sub_distrib]
    apply max_le
    · exact sum_nonneg fun _ _ => mul_nonneg (by positivity) (le_max_left _ _)
    · apply sum_le_sum
      intro v _
      rw [mul_left_comm (b^2),← mul_sub]
      exact mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)
  · apply sum_le_sum
    intro v _
    unfold piece
    rw [mul_left_comm (2^196 : ℚ)]
    exact mul_le_mul_of_nonneg_left (collected l u _ _ _ b) (by positivity)

end
end Pair54.Row.Live.Pairs.Early
