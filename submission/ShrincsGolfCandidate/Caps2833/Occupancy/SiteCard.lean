import ShrincsGolfCandidate.Caps2833.Occupancy.SiteCount
import ShrincsGolfCandidate.Caps2833.Occupancy.Mixture
import ShrincsGolfCandidate.F5_2871.DigitsCarry
import ShrincsGolfCandidate.Caps2833.Occupancy.FastLoc
import ShrincsGolfCandidate.Caps2833.Occupancy.Weights0
import ShrincsGolfCandidate.Caps2833.Occupancy.Weights1

set_option Elab.async false

section
namespace F5Caps2833.Occupancy
open F5Caps2833.Address F5Caps2833.PositionMass
open scoped BigOperators
noncomputable section
private theorem weighted_card {I : Type} [Fintype I] (B : I → Type) [∀ i,Fintype (B i)]
    (t total : Nat) (h : (∑ i, Fintype.card (B i))=total) :
    Fintype.card ((Σ i, B i) × Fin t)=total*t := by
  simp only [Fintype.card_prod,Fintype.card_sigma,Fintype.card_fin,h]

private theorem weighted_nat {I : Type} [Fintype I] (p:I→Prop) [DecidablePred p]
    (B : I → Type) [∀i,Fintype (B i)] (a b x y : Nat)
    (card : ∀ i,Fintype.card (B i)=if p i then a else b)
    (eq : (∑ i, if p i then (a:ℚ) else b)=(x:ℚ)*a+y*b) :
    (∑ i,Fintype.card (B i))=x*a+y*b := by
  simp_rw [card]
  exact_mod_cast eq

theorem accepted_card : Fintype.card Accepted = totalAccepted*2^191 :=
 weighted_card Gated _ _ (weighted_nat deep Gated 2367 2968 66571993088 104152956928
    gated_fibers (sum_sites 2367 2968))

end
end F5Caps2833.Occupancy
end

section
namespace F5Caps2833.Occupancy
open F5Caps2833.Address F5Caps2833.PositionMass F5Caps2833.WeightedMass
open F5Caps2839.BiasedLaw ShrincsGolfCandidate.F5_2871.OccNumeric
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open Classical
def siteEquiv (p : Position) : {x : Accepted // fromSite p x} ≃ Gated p × Tail where
  toFun x := (x.property ▸ x.val.1.2,x.val.2)
  invFun x := ⟨(⟨p,x.1⟩,x.2),rfl⟩
  left_inv := by rintro ⟨⟨⟨i,u⟩,v⟩,h⟩; change i=p at h; subst i; rfl
  right_inv := by intro x;rfl

theorem hit_card (p : Position) : Fintype.card {x : Accepted // fromSite p x} =
   (if deep p then 2367 else 2968)*2^191 := by
   rw [Fintype.card_congr (siteEquiv p),Fintype.card_prod,gated_fibers,Fintype.card_fin]

instance hit_pos (p : Position) : Nonempty {x : Accepted // fromSite p x} :=
  Fintype.card_pos_iff.mp (by rw [hit_card];split <;> decide +kernel)

instance miss_pos (p : Position) : Nonempty {x : Accepted // ¬fromSite p x} :=
  Fintype.card_pos_iff.mp (by rw [Fintype.card_subtype_compl,accepted_card,hit_card];split <;> decide +kernel)

theorem atom_site (p : Position) : atom (fromSite p) =
   if deep p then prob Eight.a Eight.b else prob Sixteen.a Sixteen.b := by
  unfold atom;rw [hit_card,accepted_card];split <;> decide +kernel

/-- The probability functional at a fixed target retains all 191 free bits from every donor. -/
theorem site_integration (p : Position) (f : (Fin life → Accepted)→ℚ) (e : Nat→ℚ)
    (bound : ∀ s : Finset (Fin life),
      average (fun x : arrangements (fromSite p) s => f (join (fromSite p) s x)) ≤ e s.card) :
    average f ≤ if deep p then avgP Eight.a Eight.b e else avgP Sixteen.a Sixteen.b e := by
  have h := binomial_integration (fromSite p) f e bound
  rw [atom_site] at h; by_cases side : deep p <;> simpa only [side,↓reduceIte,Fintype.card_fin] using h

/-- List coverage evaluated directly on the sampled words, for a fixed semantic decoder. -/
def loadEvent (decode : Accepted → Receipt) (t : Receipt) (draws : Fin life → Accepted) : ℚ :=
  if bgsCoveredList (List.ofFn (fun i => decode (draws i))) t then 1 else 0

#print axioms atom_site
#print axioms site_integration
end
end F5Caps2833.Occupancy
end

section
namespace F5Caps2833.Occupancy
open F5Caps2833.Address F5Caps2833.PositionMass F5Caps2833.WeightedMass
open F5Caps2839.BiasedLaw ShrincsGolfCandidate.F5_2871.OccNumeric
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
noncomputable section
open Classical

def siteEvent (decode : Accepted → Receipt) (p : Position) (hist : Fin life → Accepted) : ℚ :=
  average fun t : Gated p × Tail => loadEvent decode (decode (⟨p,t.1⟩,t.2)) hist

def freshCoverage (decode : Accepted → Receipt) : ℚ :=
  ∑ p : Position, ((Fintype.card (Gated p):ℚ)/2^65) * average (siteEvent decode p)

def routeFour (deepSide : Bool) (q : Nat) :=
  if deepSide then four Eight.inside Eight.lower Eight.upper q else four Sixteen.inside Sixteen.lower Sixteen.upper q

private theorem average_le_one {A : Type} [Fintype A] (f : A → ℚ) (hf : ∀ a,f a≤1) : average f≤1 := by
  by_cases z : Fintype.card A=0
  · simp [average,z]
  rw [average,div_le_iff₀ (by exact_mod_cast (show 0<Fintype.card A by omega))]
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_ofNat,mul_one,one_mul] using
    Finset.sum_le_sum (fun a (_ : a∈(Finset.univ:Finset A)) => hf a)

def capped (flag : Bool) (q : Nat) := if q<68 then min 1 (routeFour flag q) else 1

/-- It suffices to bound the actual fixed-position history and fresh target together at loads up to 67.
Both routes retain the concrete hit/miss history strata and the 191 free target bits. -/
theorem coverage_of_loads (decode : Accepted → Receipt)
    (bounds : ∀ (p : Position) (s : Finset (Fin life)), s.card<68 →
      average (fun x : arrangements (fromSite p) s => siteEvent decode p (join (fromSite p) s x))
        ≤ routeFour (decide (deep p)) s.card) : freshCoverage decode ≤ rawPrice := by
  have safe (b : Bool) (q : Nat) : capped b q≤1 := by rw [capped]; split <;> simp
  have hd (b : Bool) (q : Nat) (hq : q<68) : capped b q≤routeFour b q := by
    rw [capped,if_pos hq];exact min_le_right _ _
  have within (p : Position) (s : Finset (Fin life)) :
      average (fun x : arrangements (fromSite p) s => siteEvent decode p (join (fromSite p) s x))
        ≤ capped (decide (deep p)) s.card := by
    have base := average_le_one (fun x : arrangements (fromSite p) s => siteEvent decode p (join (fromSite p) s x))
      (fun x => average_le_one _ (fun t => by unfold loadEvent;split <;> norm_num))
    rw [capped]; split
    · exact le_min base (bounds p s (by assumption))
    · exact base
  let e8:=avgP Eight.a Eight.b (capped true)
  let e16:=avgP Sixteen.a Sixteen.b (capped false)
  have bySite (p : Position) : average (siteEvent decode p) ≤ if deep p then e8 else e16 := by
    have h:=site_integration p _ _ (within p)
    by_cases hp : deep p <;> simpa only [hp,↓reduceIte,decide_true,decide_false] using h
  have bulk : freshCoverage decode ≤ ∑ p : Position, if deep p then (2367/2^65:ℚ)*e8 else (2968/2^65:ℚ)*e16 := by
    apply Finset.sum_le_sum;intro p _
    have h:=mul_le_mul_of_nonneg_left (bySite p)
       (show 0≤(Fintype.card (Gated p):ℚ)/2^65 by positivity)
    rw [gated_fibers] at h ⊢;by_cases hp:deep p <;> simpa only [hp,↓reduceIte,Nat.cast_ofNat] using h
  have price := weighted_integrate (capped true) (capped false) (safe _) (safe _)
    (fun q hq=>hd true q hq) (fun q hq=>hd false q hq)
  rw [sum_sites] at bulk
  apply bulk.trans
  change _ ≤ rawPrice
  convert price using 1
  change _ = (31*2367*e8+97*1484*e16)/(128*2^27)
  ring

#print axioms coverage_of_loads
end
end F5Caps2833.Occupancy
end

section
namespace F5Caps2833.Occupancy
open F5Caps2833.Address F5Caps2833.PositionMass F5Caps2833.WeightedMass
open F5Caps2839.BiasedLaw ShrincsGolfCandidate.F5_2871.OccNumeric
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
noncomputable section
open Classical
theorem gate_sum (f:Accepted→ℚ) : (∑a,f a)=∑p:Position,∑ z:Gated p×Tail,f (⟨p,z.1⟩,z.2) := by
   calc _=∑p:Position,∑ a∈Finset.univ.filter (fromSite p),f a := by
             apply (Finset.sum_fiberwise_of_maps_to (g:=fun a:Accepted=>a.1.1) _ _).symm
             intro a _;simp
        _=_ := by
             apply Finset.sum_congr rfl;intro p _
             rw [Finset.sum_subtype (p:=fromSite p) (Finset.univ.filter (fromSite p)) (fun a=>by simp)]
             exact ((siteEquiv p).symm.sum_comp (fun a=>f a.val)).symm

def challengeCharge (dec:Accepted→Receipt) (hist:Fin life→Accepted) :=
   (∑ t:Accepted,loadEvent dec (dec t) hist)/(2^256:ℚ)

theorem sum_charge (dec:Accepted→Receipt) (hist:Fin life→Accepted) :
   challengeCharge dec hist=∑p:Site,((Fintype.card (Gated p):ℚ)/2^65)*siteEvent dec p hist := by
   unfold challengeCharge;rw [gate_sum,Finset.sum_div]
   apply Finset.sum_congr rfl;intro p _
   unfold siteEvent average
   rw [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul]
   have hg: (Fintype.card (Gated p):ℚ)≠0:=by
      rw [gated_fibers];split <;> norm_num
   push_cast
   field_simp [hg]
   ring
theorem exact_challenge_charge (dec:Accepted→Receipt) :
 average (challengeCharge dec)=freshCoverage dec := by
  unfold average freshCoverage
  simp_rw [sum_charge];rw [Finset.sum_comm,Finset.sum_div]
  apply Finset.sum_congr rfl;intro p _
  unfold average
  rw [←Finset.mul_sum]
  ring
#print axioms exact_challenge_charge
end
end F5Caps2833.Occupancy
end

section
namespace F5Caps2833.Occupancy.Thin
open ShrincsGolfCandidate.F5_2871.OccNumeric ShrincsGolfCandidate.F5_2871.OccDP
open F5Caps2833.WeightedMass F5Caps2839.BiasedLaw
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

def anchorsEight : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 28, 36, 57]
def bucketEight : Array Nat := #[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,24,24,28,28,28,28,36,36,36,36,36,36,36,36,57,57,57,57,57,57,57,57,57,57,57,57,57,57,57,57,57,57,57,57,57,68,68,68,68,68,68,68,68,68,68]
theorem coversEight (q : Fin 68) : q.val ≤ atN bucketEight q.val ∧ (atN bucketEight q.val=68 ∨ atN bucketEight q.val∈anchorsEight) := by
  have ck : (List.range 68).all (fun i=> decide (i ≤ atN bucketEight i ∧ (atN bucketEight i=68 ∨ atN bucketEight i∈anchorsEight))) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp ck q.val (List.mem_range.mpr q.isLt))
def anchorsSixteen : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 30, 34, 42, 63]
def bucketSixteen : Array Nat := #[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,28,28,30,30,34,34,34,34,42,42,42,42,42,42,42,42,63,63,63,63,63,63,63,63,63,63,63,63,63,63,63,63,63,63,63,63,63,68,68,68,68]
theorem coversSixteen (q : Fin 68) : q.val ≤ atN bucketSixteen q.val ∧ (atN bucketSixteen q.val=68 ∨ atN bucketSixteen q.val∈anchorsSixteen) := by
  have ck : (List.range 68).all (fun i=> decide (i ≤ atN bucketSixteen i ∧ (atN bucketSixteen i=68 ∨ atN bucketSixteen i∈anchorsSixteen))) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp ck q.val (List.mem_range.mpr q.isLt))

def widen (a mid lo hi : Array Nat) := tab 68 fun i =>
   let k:=atN a i
   if k=68 then unit else
    round (atN mid k*unit + atN pBUArr k*(atN lo k + atN hi k + atN pBUArr k))

theorem at_widen (a mid lo hi : Array Nat) (i : Nat) (h:i<68) :
  atN (widen a mid lo hi) i =
   if atN a i=68 then unit else
    round (atN mid (atN a i)*unit + atN pBUArr (atN a i)*(atN lo (atN a i) + atN hi (atN a i) + atN pBUArr (atN a i))) :=
  tab_get _ _ _ h 0

theorem clip_bound (a mid lo hi : Array Nat) (anchors : List Nat) (e : Nat→ℚ)
    (cov : ∀q:Fin 68, q.val ≤ atN a q.val ∧ (atN a q.val=68 ∨ atN a q.val∈anchors))
    (mon : Monotone e) (safe : ∀q,e q≤1) (anchored : ∀q∈anchors, e q≤four mid lo hi q)
    (q : Nat) (hq : q<68) :
    e q ≤ four (widen a mid lo hi) #[] #[] q := by
   have un : (unit:ℚ)≠0 := by exact_mod_cast (show unit≠0 by decide)
   have hk:=cov ⟨q,hq⟩
   have first : e q ≤ interp (atN (widen a mid lo hi) q) := by
    rw [at_widen _ _ _ _ _ hq]
    split
    · simpa only [interp,div_self un] using safe q
    · rename_i h
      have ha := hk.2.resolve_left h
      have le := (mon hk.1).trans (anchored _ ha)
      apply le.trans
      apply le_trans _ (interp_round _)
      unfold four interp;push_cast;apply le_of_eq;field_simp [un];ring
   apply first.trans
   unfold four
   apply (le_add_of_nonneg_right (mul_nonneg (interp_nonneg _) (interp_nonneg _))).trans
   apply (le_add_of_nonneg_right (mul_nonneg (interp_nonneg _) (interp_nonneg _))).trans
   exact le_add_of_nonneg_right (mul_nonneg (interp_nonneg _) (interp_nonneg _))

theorem invoiceEight : invoice Eight.masses (widen bucketEight Eight.inside Eight.lower Eight.upper) #[] #[] = 1152129831442985315253686067293648 := by decide +kernel
theorem invoiceSixteen : invoice Sixteen.masses (widen bucketSixteen Sixteen.inside Sixteen.lower Sixteen.upper) #[] #[] = 1147679574697410786538493723112038 := by decide +kernel

theorem price (e8 e16 : Nat→ℚ) (m8 : Monotone e8) (m16 : Monotone e16)
    (s8 : ∀q,e8 q≤1) (s16 : ∀q,e16 q≤1)
    (c8 : ∀q∈anchorsEight,e8 q≤four Eight.inside Eight.lower Eight.upper q)
    (c16 : ∀q∈anchorsSixteen,e16 q≤four Sixteen.inside Sixteen.lower Sixteen.upper q) :
    (31*2367*avgP Eight.a Eight.b e8+97*1484*avgP Sixteen.a Sixteen.b e16)/(128*2^27) ≤
      F5Caps2833.Fees.parentFee*F5Caps2833.Fees.occupancy/1390 := by
  have x:=integrate Eight.masses _ #[] #[] _ e8 (fun q=>mass_nonneg _ _ q (by decide : 0<Eight.b))
    (fun q hq=>Eight.probability_upper q (by omega)) Eight.complete_tail s8
    (clip_bound _ _ _ _ _ _ coversEight m8 s8 c8)
  have y:=integrate Sixteen.masses _ #[] #[] _ e16 (fun q=>mass_nonneg _ _ q (by decide : 0<Sixteen.b))
    (fun q hq=>Sixteen.probability_upper q (by omega)) Sixteen.complete_tail s16
    (clip_bound _ _ _ _ _ _ coversSixteen m16 s16 c16)
  rw [invoiceEight] at x
  rw [invoiceSixteen] at y
  apply le_trans (div_le_div_of_nonneg_right
    (add_le_add (mul_le_mul_of_nonneg_left x (by norm_num : (0:ℚ) ≤ 31*2367))
                (mul_le_mul_of_nonneg_left y (by norm_num : (0:ℚ) ≤ 97*1484))) (by positivity))
  decide +kernel
#print axioms price
end F5Caps2833.Occupancy.Thin
end

section
namespace F5Caps2833.Occupancy.DP
open ShrincsGolfCandidate.F5_2871
open OccNumeric OccDP
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1500000
def terminal (n : Nat → Nat → Nat) (d q : Nat) : Mat :=
  tab (q + 1) fun z => tab (z + 1) fun m =>
    round (sum (m + 1) fun v => read (bins d q) m v * n m v)

def guardKernel (n : Nat → Nat → Nat) (q : Nat) : Tensor :=
  tab (q + 1) fun z => tab (z + 1) fun m => tab (z + 1) fun j =>
    round2 (sum (m + 1) fun v =>
      if v ≤ j then read (bins 16 q) m v * n m v * read (bins 16 q) (z - m) (j - v)
      else 0)

/-- Guardless Model E transition tensor `KGL` (`is0 = false`, rounds `1..4, 6..10`) or `K0` (`is0 = true`, round `0`). -/
def ordinaryKernel (n : Nat → Nat → Nat → Nat) (q : Nat) : Tensor :=
  tab (q + 1) fun z => tab (z + 1) fun m => tab (z + 1) fun j =>
    round2 (sum (m + 1) fun v =>
      if v ≤ j then
        read (bins 16 q) m v * n v (m - v) (z - m - (j - v)) * read (bins 16 q) (z - m) (j - v)
      else 0)


theorem terminal_bound (n : Nat → Nat → Nat) (d q z m : Nat) (hd : 1≤d) (hz : z≤q) (hm : m≤z)
    (loc : Nat → Nat → ℚ) (h0 : ∀ v≤m, 0≤loc m v) (hloc : ∀ v≤m,loc m v ≤ interp (n m v)) :
    scoreTerm d loc m ≤ interp (read (terminal n d q) z m) := by
  have hm' : m≤q := hm.trans hz
  have hread : read (terminal n d q) z m = round (sum (m+1) fun v=> bin d m v*n m v) := by
    change ((tab (q+1) _).getD z #[]).getD m 0=_
    rw [tab_get _ _ _ (by omega),tab_get _ _ _ (by omega)]
    congr 1;apply list_sum_congr;intro v hv
    have := List.mem_range.mp hv;rw [read_bins _ _ _ _ hm' (by omega)]
  rw [hread];unfold scoreTerm
  exact sum_mul_round (fun v _=>binomPmf_inv_nonneg d m v hd) (fun v hv=>h0 v (by omega))
    (fun v hv=>bin_spec d m v hd (by omega)) (fun v hv=>hloc v (by omega))

private theorem reindex_va_sum (z m : Nat) (hm : m ≤ z) (F : Nat → Nat → ℚ) (G : Nat → ℚ) :
    (∑ v ∈ Finset.range (m + 1), ∑ a ∈ Finset.range (z - m + 1), F v a * G (v + a)) =
      ∑ j ∈ Finset.range (z + 1),
        (∑ v ∈ Finset.range (m + 1), if v ≤ j ∧ j - v ≤ z - m then F v (j - v) else 0) * G j := by
  simp_rw [Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro v hv
  have hv' : v ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hv)
  have hsplit : (∑ j ∈ Finset.range (z + 1),
      (if v ≤ j ∧ j - v ≤ z - m then F v (j - v) else 0) * G j) =
      ∑ j ∈ (Finset.range (z + 1)).filter (fun j => v ≤ j ∧ j - v ≤ z - m), F v (j - v) * G j := by
    rw [Finset.sum_filter]; apply Finset.sum_congr rfl; intro j _; split_ifs <;> simp
  rw [hsplit]
  refine (Finset.sum_bij (fun a _ => v + a) ?_ ?_ ?_ ?_)
  · intro a ha; have ha' := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, by omega⟩
  · intro a₁ _ a₂ _ h; omega
  · intro j hj
    have hj' := Finset.mem_filter.mp hj
    exact ⟨j - v, Finset.mem_range.mpr (by omega), by omega⟩
  · intro a _; rw [Nat.add_sub_cancel_left]

theorem guard_bound (n : Nat → Nat → Nat) (q z m : Nat) (hz : z ≤ q) (hm : m ≤ z)
    {loc : Nat → Nat → ℚ} {old : Nat → Nat → ℚ} {oldMat : Mat}
    (hloc0 : ∀ v ≤ m, 0 ≤ loc m v)
    (hloc : ∀ v ≤ m, loc m v ≤ interp (n m v))
    (hold0 : ∀ z' ≤ q, ∀ m' ≤ z', 0 ≤ old z' m')
    (hold : ∀ z' ≤ q, ∀ m' ≤ z', old z' m' ≤ interp (read oldMat z' m')) :
    scoreStepG loc old q z m ≤ interp (read (step q (bins 16 q) (guardKernel n q) oldMat) z m) := by
  let tmpQ (j : Nat) : ℚ :=
    ∑ b ∈ Finset.range (q - z + 1), binomPmf (1 / 16) (q - z) b * old (j + b) j
  let tmpN (j : Nat) : Nat :=
    round (sum (q - z + 1) fun b => read (bins 16 q) (q - z) b * read oldMat (j + b) j)
  have htmp0 (j : Nat) (hj : j ≤ z) : 0 ≤ tmpQ j :=
    Finset.sum_nonneg fun b hb => by
      have hb' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
      exact mul_nonneg (binomPmf_inv_nonneg 16 _ _ (by decide)) (hold0 (j + b) (by omega) j (by omega))
  have htmp (j : Nat) (hj : j ≤ z) : tmpQ j ≤ interp (tmpN j) := by
    unfold tmpQ tmpN
    refine sum_mul_round
      (fun b _ => binomPmf_inv_nonneg 16 _ _ (by decide))
      (fun b hb => hold0 (j + b) (by omega) j (by omega))
      (fun b hb => by
        rw [read_bins 16 q (q - z) b (by omega) (by omega)]
        exact bin_spec 16 (q - z) b (by decide) (by omega))
      (fun b hb => hold (j + b) (by omega) j (by omega))
  have hrew : scoreStepG loc old q z m =
      ∑ j ∈ Finset.range (z + 1),
        (∑ v ∈ Finset.range (m + 1),
          if v ≤ j ∧ j - v ≤ z - m then
            binomPmf (1 / 16) m v * loc m v * binomPmf (1 / 16) (z - m) (j - v)
          else 0) * tmpQ j := by
    rw [← reindex_va_sum z m hm (fun v a => binomPmf (1 / 16) m v * loc m v * binomPmf (1 / 16) (z - m) a) tmpQ]
    unfold scoreStepG
    apply Finset.sum_congr rfl; intro v _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro a _
    simp only [tmpQ]; ring
  rw [hrew]
  have hstep_read : read (step q (bins 16 q) (guardKernel n q) oldMat) z m =
      round (sum (z + 1) fun j => read ((guardKernel n q).getD z #[]) m j * tmpN j) := by
    simp only [step, OccNumeric.read, tab_get _ _ _ (Nat.lt_succ_of_le hz), tab_get _ _ _ (Nat.lt_succ_of_le hm)]
    congr 1; apply list_sum_congr; intro j hj
    have hj' := List.mem_range.mp hj
    rw [tab_get _ _ _ hj']; rfl
  rw [hstep_read]
  refine sum_mul_round
    (fun j _ => Finset.sum_nonneg fun v hv => by
      split_ifs
      · exact mul_nonneg (mul_nonneg (binomPmf_inv_nonneg 16 _ _ (by decide)) (hloc0 v (by have := Finset.mem_range.mp hv; omega)))
          (binomPmf_inv_nonneg 16 _ _ (by decide))
      · exact le_rfl)
    (fun j hj => htmp0 j (by omega))
    (fun j hj => ?_)
    (fun j hj => htmp j (by omega))
  have hj' : j ≤ z := by omega
  have hk_read : read ((guardKernel n q).getD z #[]) m j =
      round2 (sum (m + 1) fun v =>
        if v ≤ j then read (bins 16 q) m v * n m v * read (bins 16 q) (z - m) (j - v) else 0) := by
    simp only [guardKernel, OccNumeric.read, tab_get _ _ _ (Nat.lt_succ_of_le hz),
      tab_get _ _ _ (Nat.lt_succ_of_le hm), tab_get _ _ _ (Nat.lt_succ_of_le hj')]
  rw [hk_read]
  have hsum_le :
      (∑ v ∈ Finset.range (m + 1),
        if v ≤ j ∧ j - v ≤ z - m then
          binomPmf (1 / 16) m v * loc m v * binomPmf (1 / 16) (z - m) (j - v)
        else 0) ≤
      ∑ v ∈ Finset.range (m + 1),
        if v ≤ j then
          interp (read (bins 16 q) m v) * interp (n m v) * interp (read (bins 16 q) (z - m) (j - v))
        else 0 := by
    apply Finset.sum_le_sum; intro v hv
    have hv' : v ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hv)
    by_cases hvj : v ≤ j
    · by_cases hzm : j - v ≤ z - m
      · rw [if_pos ⟨hvj, hzm⟩, if_pos hvj, read_bins 16 q m v (by omega) hv',
          read_bins 16 q (z - m) (j - v) (by omega) hzm]
        exact mul_le_mul
          (mul_le_mul (bin_spec 16 m v (by decide) hv') (hloc v hv') (hloc0 v hv') (interp_nonneg _))
          (bin_spec 16 (z - m) (j - v) (by decide) hzm)
          (binomPmf_inv_nonneg 16 _ _ (by decide))
          (mul_nonneg (interp_nonneg _) (interp_nonneg _))
      · rw [if_neg (by omega), if_pos hvj]
        exact mul_nonneg (mul_nonneg (interp_nonneg _) (interp_nonneg _)) (interp_nonneg _)
    · rw [if_neg (by omega), if_neg hvj]
  refine hsum_le.trans ?_
  have hcast :
      (∑ v ∈ Finset.range (m + 1),
        if v ≤ j then
          interp (read (bins 16 q) m v) * interp (n m v) * interp (read (bins 16 q) (z - m) (j - v))
        else 0) =
      ((sum (m + 1) fun v =>
        if v ≤ j then read (bins 16 q) m v * n m v * read (bins 16 q) (z - m) (j - v) else 0 : Nat) : ℚ) /
        ((unit : ℚ) * (unit : ℚ)) / (unit : ℚ) := by
    rw [sum_eq, Nat.cast_sum, Finset.sum_div, Finset.sum_div]
    apply Finset.sum_congr rfl; intro v _
    split_ifs <;> simp [interp] <;> ring
  rw [hcast]
  exact interp_round2 _

theorem ordinary_bound (n : Nat → Nat → Nat → Nat) (q z m : Nat) (hz : z ≤ q) (hm : m ≤ z)
    {loc : Nat → Nat → Nat → ℚ} {old : Nat → Nat → ℚ} {oldMat : Mat}
    (hloc0 : ∀ v ≤ m, ∀ u ≤ z - m, 0 ≤ loc v (m - v) u)
    (hloc : ∀ v ≤ m, ∀ u ≤ z - m, loc v (m - v) u ≤ interp (n v (m - v) u))
    (hold0 : ∀ z' ≤ q, ∀ m' ≤ z', 0 ≤ old z' m')
    (hold : ∀ z' ≤ q, ∀ m' ≤ z', old z' m' ≤ interp (read oldMat z' m')) :
    scoreStepGL loc old q z m ≤ interp (read (step q (bins 16 q) (ordinaryKernel n q) oldMat) z m) := by
  let tmpQ (j : Nat) : ℚ :=
    ∑ b ∈ Finset.range (q - z + 1), binomPmf (1 / 16) (q - z) b * old (j + b) j
  let tmpN (j : Nat) : Nat :=
    round (sum (q - z + 1) fun b => read (bins 16 q) (q - z) b * read oldMat (j + b) j)
  have htmp0 (j : Nat) (hj : j ≤ z) : 0 ≤ tmpQ j :=
    Finset.sum_nonneg fun b hb => by
      have hb' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
      exact mul_nonneg (binomPmf_inv_nonneg 16 _ _ (by decide)) (hold0 (j + b) (by omega) j (by omega))
  have htmp (j : Nat) (hj : j ≤ z) : tmpQ j ≤ interp (tmpN j) := by
    unfold tmpQ tmpN
    refine sum_mul_round
      (fun b _ => binomPmf_inv_nonneg 16 _ _ (by decide))
      (fun b hb => hold0 (j + b) (by omega) j (by omega))
      (fun b hb => by
        rw [read_bins 16 q (q - z) b (by omega) (by omega)]
        exact bin_spec 16 (q - z) b (by decide) (by omega))
      (fun b hb => hold (j + b) (by omega) j (by omega))
  have hrew : scoreStepGL loc old q z m =
      ∑ j ∈ Finset.range (z + 1),
        (∑ v ∈ Finset.range (m + 1),
          if v ≤ j ∧ j - v ≤ z - m then
            binomPmf (1 / 16) m v * loc v (m - v) (z - m - (j - v)) * binomPmf (1 / 16) (z - m) (j - v)
          else 0) * tmpQ j := by
    rw [← reindex_va_sum z m hm (fun v a => binomPmf (1 / 16) m v * loc v (m - v) (z - m - a) * binomPmf (1 / 16) (z - m) a) tmpQ]
    unfold scoreStepGL
    apply Finset.sum_congr rfl; intro v _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro a _
    simp only [tmpQ]; ring
  rw [hrew]
  have hstep_read : read (step q (bins 16 q) (ordinaryKernel n q) oldMat) z m =
      round (sum (z + 1) fun j => read ((ordinaryKernel n q).getD z #[]) m j * tmpN j) := by
    simp only [step, OccNumeric.read, tab_get _ _ _ (Nat.lt_succ_of_le hz), tab_get _ _ _ (Nat.lt_succ_of_le hm)]
    congr 1; apply list_sum_congr; intro j hj
    have hj' := List.mem_range.mp hj
    rw [tab_get _ _ _ hj']; rfl
  rw [hstep_read]
  refine sum_mul_round
    (fun j _ => Finset.sum_nonneg fun v hv => by
      split_ifs with hcond
      · exact mul_nonneg (mul_nonneg (binomPmf_inv_nonneg 16 _ _ (by decide))
          (hloc0 v (by have := Finset.mem_range.mp hv; omega) _ (by omega)))
          (binomPmf_inv_nonneg 16 _ _ (by decide))
      · exact le_rfl)
    (fun j hj => htmp0 j (by omega))
    (fun j hj => ?_)
    (fun j hj => htmp j (by omega))
  have hj' : j ≤ z := by omega
  have hk_read : read ((ordinaryKernel n q).getD z #[]) m j =
      round2 (sum (m + 1) fun v =>
        if v ≤ j then
          read (bins 16 q) m v * n v (m - v) (z - m - (j - v)) * read (bins 16 q) (z - m) (j - v)
        else 0) := by
    simp only [ordinaryKernel, OccNumeric.read, tab_get _ _ _ (Nat.lt_succ_of_le hz),
      tab_get _ _ _ (Nat.lt_succ_of_le hm), tab_get _ _ _ (Nat.lt_succ_of_le hj')]
  rw [hk_read]
  have hsum_le :
      (∑ v ∈ Finset.range (m + 1),
        if v ≤ j ∧ j - v ≤ z - m then
          binomPmf (1 / 16) m v * loc v (m - v) (z - m - (j - v)) * binomPmf (1 / 16) (z - m) (j - v)
        else 0) ≤
      ∑ v ∈ Finset.range (m + 1),
        if v ≤ j then
          interp (read (bins 16 q) m v) * interp (n v (m - v) (z - m - (j - v))) *
            interp (read (bins 16 q) (z - m) (j - v))
        else 0 := by
    apply Finset.sum_le_sum; intro v hv
    have hv' : v ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hv)
    by_cases hvj : v ≤ j
    · by_cases hzm : j - v ≤ z - m
      · rw [if_pos ⟨hvj, hzm⟩, if_pos hvj, read_bins 16 q m v (by omega) hv',
          read_bins 16 q (z - m) (j - v) (by omega) hzm]
        exact mul_le_mul
          (mul_le_mul (bin_spec 16 m v (by decide) hv') (hloc v hv' _ (by omega))
            (hloc0 v hv' _ (by omega)) (interp_nonneg _))
          (bin_spec 16 (z - m) (j - v) (by decide) hzm)
          (binomPmf_inv_nonneg 16 _ _ (by decide))
          (mul_nonneg (interp_nonneg _) (interp_nonneg _))
      · rw [if_neg (by omega), if_pos hvj]
        exact mul_nonneg (mul_nonneg (interp_nonneg _) (interp_nonneg _)) (interp_nonneg _)
    · rw [if_neg (by omega), if_neg hvj]
  refine hsum_le.trans ?_
  have hcast :
      (∑ v ∈ Finset.range (m + 1),
        if v ≤ j then
          interp (read (bins 16 q) m v) * interp (n v (m - v) (z - m - (j - v))) *
            interp (read (bins 16 q) (z - m) (j - v))
        else 0) =
      ((sum (m + 1) fun v =>
        if v ≤ j then
          read (bins 16 q) m v * n v (m - v) (z - m - (j - v)) * read (bins 16 q) (z - m) (j - v)
        else 0 : Nat) : ℚ) / ((unit : ℚ) * (unit : ℚ)) / (unit : ℚ) := by
    rw [sum_eq, Nat.cast_sum, Finset.sum_div, Finset.sum_div]
    apply Finset.sum_congr rfl; intro v _
    split_ifs <;> simp [interp] <;> ring
  rw [hcast]
  exact interp_round2 _


def mixInitial (d e:Nat) (old : Nat → Nat → ℚ) (q : Nat) : ℚ :=
  ∑ z ∈ Finset.range (q+1), binomPmf (1/(d:ℚ)) q z *
    ∑ m ∈ Finset.range (z+1), binomPmf (1/(e:ℚ)) z m * old z m

theorem initial_bound (d e : Nat) (hd : 1≤d) (he : 1≤e) (q : Nat) {old : Nat → Nat → ℚ} {oldMat : Mat}
    (hold0 : ∀ z ≤ q, ∀ m ≤ z, 0 ≤ old z m)
    (hold : ∀ z ≤ q, ∀ m ≤ z, old z m ≤ interp (read oldMat z m)) :
    mixInitial d e old q ≤ interp (initial q (bins d q) (bins e q) oldMat) := by
  have hsum_le :
      mixInitial d e old q ≤
        ∑ z ∈ Finset.range (q + 1),
          ∑ m ∈ Finset.range (z + 1),
            interp (read (bins d q) q z) * interp (read (bins e q) z m) * interp (read oldMat z m) := by
    unfold mixInitial
    apply Finset.sum_le_sum; intro z hz
    have hz' : z ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hz)
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro m hm
    have hm' : m ≤ z := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    rw [← mul_assoc, read_bins d q q z le_rfl hz', read_bins e q z m hz' hm']
    exact mul_le_mul
      (mul_le_mul (bin_spec d q z hd hz') (bin_spec e z m he hm')
        (binomPmf_inv_nonneg e z m he) (interp_nonneg _))
      (hold z hz' m hm')
      (hold0 z hz' m hm')
      (mul_nonneg (interp_nonneg _) (interp_nonneg _))
  refine hsum_le.trans ?_
  have hcast :
      (∑ z ∈ Finset.range (q + 1),
        ∑ m ∈ Finset.range (z + 1),
          interp (read (bins d q) q z) * interp (read (bins e q) z m) * interp (read oldMat z m)) =
      ((sum (q + 1) fun z => sum (z + 1) fun m =>
        read (bins d q) q z * read (bins e q) z m * read oldMat z m : Nat) : ℚ) /
        ((unit : ℚ) * (unit : ℚ)) / (unit : ℚ) := by
    rw [sum_eq, Nat.cast_sum, Finset.sum_div, Finset.sum_div]
    apply Finset.sum_congr rfl; intro z _
    rw [sum_eq, Nat.cast_sum, Finset.sum_div, Finset.sum_div]
    apply Finset.sum_congr rfl; intro m _
    simp only [interp, Nat.cast_mul]; ring
  rw [hcast]
  exact interp_round2 _
#print axioms terminal_bound
#print axioms guard_bound
#print axioms ordinary_bound
#print axioms initial_bound
end F5Caps2833.Occupancy.DP
end

section
namespace F5Caps2833.Occupancy.FastTable
open ShrincsGolfCandidate.F5_2871.OccNumeric ShrincsGolfCandidate.F5_2871.OccDP
set_option autoImplicit false
set_option maxRecDepth 8192
def gl (r:Bool) (j:Nat) (v o u:Nat) := if v+o≤10 ∧ u≤24 then FastLoc.entry r j ((v*(23-v)/2+o)*25+u) else unit
def gu (r:Bool) (j:Nat) (m v:Nat) := if v=0 then 0 else if m≤12 then FastLoc.entry r j ((m-1)*m/2+v-1) else unit
def reg5 (r:Bool) (q offset:Nat) (old:Mat) := (List.range 5).foldl (fun last k=>
 step q (bins 16 q) (DP.ordinaryKernel (gl r (offset+4-k)) q) last) old
def low (r:Bool) (q:Nat) := reg5 r q 6 (DP.terminal (gu r 11) 8 q)
def mid (r:Bool) (q:Nat) := reg5 r q 0
 (step q (bins 16 q) (DP.guardKernel (gu r 5) q) (low r q))
def high (r:Bool) (q:Nat) := reg5 r q 0 (DP.terminal (gu r 5) 16 q)
def initialValue (r:Bool) (q:Nat) (mat:Mat) := initial q (bins (if r then 16 else 8) q) (bins 1 q) mat
def invoice3 (r:Bool) (q:Nat) :=
 (initialValue r q (mid r q),round (sum (q+1) (fun z=>read (bins 16 q) q z * read (low r q) z z)),initialValue r q (high r q))
end F5Caps2833.Occupancy.FastTable
end

section
namespace F5Caps2833.Occupancy.Replay
open ShrincsGolfCandidate.F5_2871.OccNumeric ShrincsGolfCandidate.F5_2871.OccDP
set_option autoImplicit false
set_option maxRecDepth 8192
def row (r:Bool) := if r then routeWeights1 else routeWeights0
def get (a:Array Nat) (i:Nat) := ((a[i/8]?.getD 0) >>> (225*(i%8))) % 2^225
def gl (a:Array Nat) (v o u:Nat) := if v+o≤10 ∧ u≤24 then get a ((v*(23-v)/2+o)*25+u) else unit
def gu (a:Array Nat) (m v:Nat) := if v=0 then 0 else if m≤12 then get a ((m-1)*m/2+v-1) else unit
def reg5 (r:Bool) (q offset:Nat) (old:Mat) := (List.range 5).foldl (fun last k=>
 step q (bins 16 q) (DP.ordinaryKernel (gl (row r (offset+4-k))) q) last) old
def low (r:Bool) (q:Nat) := reg5 r q 6 (DP.terminal (gu (row r 11)) 8 q)
def mid (r:Bool) (q:Nat) := reg5 r q 0
 (step q (bins 16 q) (DP.guardKernel (gu (row r 5)) q) (low r q))
def high (r:Bool) (q:Nat) := reg5 r q 0 (DP.terminal (gu (row r 5)) 16 q)
def initialValue (r:Bool) (q:Nat) (mat:Mat) := initial q (bins (if r then 16 else 8) q) (bins 1 q) mat
def invoice3 (r:Bool) (q:Nat) :=
 (initialValue r q (mid r q),round (sum (q+1) (fun z=>read (bins 16 q) q z * read (low r q) z z)),initialValue r q (high r q))
end F5Caps2833.Occupancy.Replay
end
