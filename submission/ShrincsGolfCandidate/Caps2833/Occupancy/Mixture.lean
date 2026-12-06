import ShrincsGolfCandidate.Caps2833.Arithmetic.WeightedMass
import ShrincsGolfCandidate.Caps2833.Arithmetic.Fees

set_option Elab.async false

section

namespace F5Caps2833.Occupancy
open ShrincsGolfCandidate.F5_2871.OccNumeric
open ShrincsGolfCandidate.F5_2871.OccDP
open F5Caps2833.WeightedMass F5Caps2839.BiasedLaw
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

def four (inside lo hi : Array Nat) (q : Nat) : ℚ :=
  let b := interp (atN pBUArr q)
  interp (atN inside q) + b*interp (atN lo q) + b*interp (atN hi q) + b*b

def invoiceAt (mass inside lo hi : Array Nat) (q : Nat) : Nat :=
  let m := atN mass q
  let b := atN pBUArr q
  round (m*atN inside q) + round2 (m*b*atN lo q) + round2 (m*b*atN hi q) + round2 (m*b*b)

def invoice (mass inside lo hi : Array Nat) : Nat :=
  sum 68 (invoiceAt mass inside lo hi) + 2*atN mass 68

private theorem two (x y : Nat) : interp x * interp y ≤ interp (round (x*y)) := by
  apply le_trans _ (interp_round _)
  unfold interp; push_cast; apply le_of_eq; ring

private theorem three (x y z : Nat) : interp x * interp y * interp z ≤ interp (round2 (x*y*z)) := by
  apply le_trans _ (interp_round2 _)
  unfold interp; push_cast; apply le_of_eq; ring

private theorem singleton (mass inside lo hi : Array Nat) (q : Nat) :
    interp (atN mass q) * four inside lo hi q ≤ interp (invoiceAt mass inside lo hi q) := by
  let m := atN mass q
  let b := atN pBUArr q
  have h := add_le_add (add_le_add (add_le_add (two m (atN inside q)) (three m b (atN lo q)))
      (three m b (atN hi q))) (three m b b)
  calc _ = interp m * interp (atN inside q) + interp m * interp b * interp (atN lo q) +
         interp m * interp b * interp (atN hi q) + interp m * interp b * interp b := by
            unfold four; change interp m * _ = _; dsimp only [b]; ring
       _ ≤ _ := h
       _ = interp (invoiceAt mass inside lo hi q) := by
          unfold invoiceAt interp; dsimp only [b,m]; push_cast; ring

/-- Average over the full lifetime, including all loads above the stored matrix cutoff.
The four conditional row bounds are the only forest-specific premise. -/
theorem integrate (mass inside lo hi : Array Nat) (p event : Nat → ℚ)
    (pm0 : ∀ q, 0≤p q) (pm : ∀ q, q<68 → p q ≤ interp (atN mass q))
    (tail : ∀ n : Nat, (∑ i ∈ Finset.range n, p (68+i)) ≤ interp (2*atN mass 68))
    (safe : ∀ q, event q ≤ 1) (body : ∀ q, q<68 → event q ≤ four inside lo hi q) :
    (∑ q ∈ Finset.range (life+1), p q * event q) ≤ interp (invoice mass inside lo hi) := by
  have hhead : (∑ q ∈ Finset.range 68, p q * event q) ≤
      interp (sum 68 (invoiceAt mass inside lo hi)) := by
    have rows (q : Nat) (hq : q ∈ Finset.range 68) : p q * event q ≤ interp (invoiceAt mass inside lo hi q) := by
      have hfour : 0 ≤ four inside lo hi q := by unfold four; exact add_nonneg (add_nonneg (add_nonneg (interp_nonneg _) (mul_nonneg (interp_nonneg _) (interp_nonneg _))) (mul_nonneg (interp_nonneg _) (interp_nonneg _))) (mul_nonneg (interp_nonneg _) (interp_nonneg _))
      exact (mul_le_mul_of_nonneg_left (body q (Finset.mem_range.mp hq)) (pm0 q)).trans
        ((mul_le_mul_of_nonneg_right (pm q (Finset.mem_range.mp hq)) hfour).trans (singleton _ _ _ _ q))
    have h := Finset.sum_le_sum rows
    refine h.trans (le_of_eq ?_)
    unfold interp; rw [sum_eq, Nat.cast_sum, Finset.sum_div]
  have split : life+1=68+(life+1-68) := by decide
  rw [split,Finset.sum_range_add]
  have htail : (∑ i ∈ Finset.range (life+1-68), p (68+i)*event (68+i)) ≤ interp (2*atN mass 68) := by
    refine le_trans (Finset.sum_le_sum (fun i _ => ?_)) (tail _)
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (safe (68+i)) (pm0 (68+i))
  refine (add_le_add hhead htail).trans (le_of_eq ?_)
  unfold invoice interp; push_cast; ring

theorem eight_invoice : invoice Eight.masses Eight.inside Eight.lower Eight.upper =
    1150086366901319585714829352337475 := by decide +kernel
theorem sixteen_invoice : invoice Sixteen.masses Sixteen.inside Sixteen.lower Sixteen.upper =
    1146826798979194391514034768566016 := by decide +kernel

abbrev avgP (a b : Nat) (e : Nat → ℚ) : ℚ := ∑ q ∈ Finset.range (life+1), pmf a b q * e q

def rawPrice : ℚ :=
    ((31*2367:ℚ)*interp 1150086366901319585714829352337475+
      (97*1484:ℚ)*interp 1146826798979194391514034768566016)/(128*2^27)

theorem weighted_integrate (e8 e16 : Nat → ℚ)
    (s8 : ∀ q, e8 q ≤ 1) (s16 : ∀ q, e16 q ≤ 1)
    (b8 : ∀ q, q<68 → e8 q ≤ four Eight.inside Eight.lower Eight.upper q)
    (b16 : ∀ q, q<68 → e16 q ≤ four Sixteen.inside Sixteen.lower Sixteen.upper q) :
    ((31*2367:ℚ)*avgP Eight.a Eight.b e8+
     (97*1484:ℚ)*avgP Sixteen.a Sixteen.b e16)/(128*2^27) ≤ rawPrice := by
  have h8 := integrate Eight.masses _ _ _ _ e8 (fun q => mass_nonneg _ _ q (by decide : 0<Eight.b))
    (fun q hq=>Eight.probability_upper q (by omega)) Eight.complete_tail s8 b8
  have h16 := integrate Sixteen.masses _ _ _ _ e16 (fun q => mass_nonneg _ _ q (by decide : 0<Sixteen.b))
    (fun q hq=>Sixteen.probability_upper q (by omega)) Sixteen.complete_tail s16 b16
  rw [eight_invoice] at h8
  rw [sixteen_invoice] at h16
  exact div_le_div_of_nonneg_right
    (add_le_add (mul_le_mul_of_nonneg_left h8 (by norm_num : (0:ℚ)≤31*2367))
      (mul_le_mul_of_nonneg_left h16 (by norm_num : (0:ℚ)≤97*1484))) (by positivity)

theorem actual_invoice : rawPrice ≤ F5Caps2833.Fees.parentFee*F5Caps2833.Fees.occupancy/1390 := by decide +kernel
#print axioms weighted_integrate
#print axioms actual_invoice
end F5Caps2833.Occupancy
end

section

namespace F5Caps2833.Occupancy
open ShrincsGolfCandidate.F5_2871.OccNumeric
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open Classical

variable {I A : Type*} [Fintype I] [DecidableEq I] [Fintype A]
def hitMask (P : A → Prop) [DecidablePred P] (f : I → A) : Finset I :=
  Finset.univ.filter fun i => P (f i)

abbrev arrangements (P : A → Prop) (s : Finset I) :=
  (s → {a // P a}) × ({i : I // i ∉ s} → {a // ¬P a})

def join (P : A → Prop) (s : Finset I) (x : arrangements P s) (i : I) : A :=
  if hi : i ∈ s then (x.1 ⟨i,hi⟩).val else (x.2 ⟨i,hi⟩).val

theorem join_mask (P : A → Prop) [DecidablePred P] (s : Finset I) (x : arrangements P s) :
  hitMask P (join P s x) = s := by
  ext i
  simp only [hitMask,Finset.mem_filter,Finset.mem_univ,true_and]
  by_cases hi : i∈s
  · rw [join,dif_pos hi]; exact iff_of_true (x.1 ⟨i,hi⟩).property hi
  · rw [join,dif_neg hi]; exact iff_of_false (x.2 ⟨i,hi⟩).property hi

def strataEquiv (P : A → Prop) [DecidablePred P] (s : Finset I) :
  {f : I → A // hitMask P f=s} ≃ arrangements P s where
  toFun f := (fun i => ⟨f.val i.val, by
    have eq := congrArg (fun z : Finset I => i.val ∈ z) f.property
    have mem : i.val ∈ hitMask P f.val := Eq.mpr eq i.property
    exact (Finset.mem_filter.mp mem).2⟩,
    fun i => ⟨f.val i.val, by
      intro hp; apply i.property
      have eq := congrArg (fun z : Finset I => i.val ∈ z) f.property
      exact Eq.mp eq (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp⟩)⟩)
  invFun x := ⟨join P s x,join_mask P s x⟩
  left_inv f := by apply Subtype.ext; funext i; by_cases h : i∈s <;> simp [join,h]
  right_inv x := by
    apply Prod.ext
    · funext i; apply Subtype.ext; simp [join,i.property]
    · funext i; apply Subtype.ext; simp [join,i.property]

def average {X : Type*} [Fintype X] (f : X→ℚ) := (∑ x, f x)/(Fintype.card X:ℚ)

theorem conditional_sum (P : A → Prop) [DecidablePred P] (f : (I → A) → ℚ) :
  (∑ h, f h) = ∑ s ∈ (Finset.univ : Finset I).powerset,
    ∑ x : arrangements P s, f (join P s x) := by
  classical
  calc _ = ∑ s ∈ (Finset.univ : Finset I).powerset,
            ∑ h ∈ Finset.univ.filter (fun h => hitMask P h=s), f h := by
             apply (Finset.sum_fiberwise_of_maps_to (g:=hitMask P) _ _).symm
             intro h _; simp
       _ = _ := by
         apply Finset.sum_congr rfl; intro s _
         rw [Finset.sum_subtype (Finset.univ.filter fun h => hitMask P h=s)
           (fun h => by simp : ∀h : I→A, h ∈ Finset.univ.filter (fun x => hitMask P x=s) ↔ hitMask P h=s)]
         exact ((strataEquiv P s).symm.sum_comp (fun h => f h.val)).symm

def atom (P : A → Prop) [DecidablePred P] : ℚ := (Fintype.card {a // P a}:ℚ)/Fintype.card A

theorem strata_probability (P : A → Prop) [DecidablePred P] [Nonempty {a // P a}] [Nonempty {a // ¬ P a}]
    (s : Finset I) :
    (Fintype.card (arrangements P s):ℚ)/(Fintype.card (I → A):ℚ) =
    atom P ^ s.card * (1-atom P) ^ (Fintype.card I-s.card) := by
  let a := Fintype.card {x // P x}
  let b := Fintype.card {x // ¬P x}
  have ab : a+b=Fintype.card A := by
    have := Fintype.card_subtype_le P; dsimp [a,b]; rw [Fintype.card_subtype_compl]; omega
  have ha : (0:ℚ)<a := by exact_mod_cast Fintype.card_pos (α:={x // P x})
  have hb : (0:ℚ)<b := by exact_mod_cast Fintype.card_pos (α:={x // ¬P x})
  have ht : (0:ℚ)<Fintype.card A := by rw [←ab,Nat.cast_add]; linarith
  have hc : (1:ℚ)-atom P=(b:ℚ)/Fintype.card A := by
    change 1-(a:ℚ)/_=_
    have h : (a:ℚ)+b=Fintype.card A := by exact_mod_cast ab
    field_simp;linarith
  rw [hc]
  have hsc : Fintype.card {i // i∉s} = Fintype.card I-s.card := by rw [Fintype.card_subtype_compl,Fintype.card_coe]
  simp only [arrangements,Fintype.card_prod,Fintype.card_fun,Fintype.card_coe,hsc,
    Nat.cast_mul,Nat.cast_pow,atom,div_pow]
  change ((a:ℚ)^s.card * (b:ℚ)^(_-s.card))/(Fintype.card A:ℚ)^_ = _
  rw [div_mul_div_comm,←pow_add,Nat.add_sub_of_le (Finset.card_le_univ s)]

theorem conditional_average (P : A → Prop) [DecidablePred P] [Nonempty {a // P a}] [Nonempty {a // ¬P a}]
    (f : (I → A) → ℚ) :
    average f = ∑ s ∈ (Finset.univ : Finset I).powerset,
     atom P ^ s.card * (1-atom P) ^ (Fintype.card I - s.card) *
       average (fun x : arrangements P s => f (join P s x)) := by
  rw [average,conditional_sum P f,Finset.sum_div]
  apply Finset.sum_congr rfl; intro s _
  rw [←strata_probability P s]
  unfold average
  have hc : (Fintype.card (arrangements P s):ℚ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card (arrangements P s) ≠ 0)
  field_simp

theorem binomial_integration (P : A → Prop) [DecidablePred P] [Nonempty {a // P a}] [Nonempty {a // ¬P a}]
    (f : (I → A) → ℚ) (e : Nat→ℚ)
    (bound : ∀ s : Finset I, average (fun x : arrangements P s=>f (join P s x)) ≤ e s.card) :
    average f ≤ ∑ q ∈ Finset.range (Fintype.card I+1), binomPmf (atom P) (Fintype.card I) q*e q := by
  rw [conditional_average P f]
  have weights (s : Finset I) : 0 ≤ atom P^s.card * (1-atom P)^(Fintype.card I-s.card) := by
    rw [←strata_probability P s]; positivity
  apply le_trans (Finset.sum_le_sum (fun s _ => mul_le_mul_of_nonneg_left (bound s) (weights s)))
  apply le_of_eq
  rw [←Finset.sum_fiberwise_of_maps_to (g:=Finset.card) (t:=Finset.range (Fintype.card I+1))
    (fun s _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_univ s)))]
  apply Finset.sum_congr rfl; intro q _
  rw [Finset.sum_congr rfl (fun s hs => by rw [(Finset.mem_filter.mp hs).2]),Finset.sum_const,
      ←Finset.powersetCard_eq_filter,Finset.card_powersetCard,Finset.card_univ,nsmul_eq_mul,binomPmf]
  ring

#print axioms strataEquiv
#print axioms binomial_integration
end
end F5Caps2833.Occupancy
end
