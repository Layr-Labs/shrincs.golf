-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Scheme.Prob.EpisodesSchedule
import ShrincsGolfCandidate.CamusA156.Scheme.Prob.G2Adaptive
import ShrincsGolfCandidate.CamusA156.Scheme.Prob.ThinningBernstein
import Std
import ShrincsGolfCandidate.CamusA156.Scheme.Prob.SheetReserve
import ShrincsGolfCandidate.CamusA156.Scheme.Prob.C4Tiers
import ShrincsGolfCandidate.CamusA156.Scheme.Prob.C4DigestRate
import ShrincsGolfCandidate.CamusA156.Scheme.Prob.SamplingFiber
import ShrincsGolfCandidate.CamusA156.Scheme.Prob.RepricingCoverage
import ShrincsGolfCandidate.CamusA156.Scheme.Prob.PinsChronology
import ShrincsGolfCandidate.CamusA156.Scheme.Security.TraceUniform
import ShrincsGolfCandidate.CamusA156.Scheme.Prob.GuardedRoots
import ShrincsGolfCandidate.CamusA156.Scheme.Prob.TailFiniteSieve
import ShrincsGolfCandidate.CamusA156.Scheme.Security.EarlyFalling
import ShrincsGolfCandidate.CamusA156.Scheme.Prob.ThinningB1
import ShrincsGolfCandidate.CamusA156.Scheme.Security.FtsFrozen
import ShrincsGolfCandidate.CamusA156.Scheme.Prob.C4GatesBridge
import ShrincsGolfCandidate.CamusA156.Scheme.Prob.C4GatesFiniteRows
import ShrincsGolfCandidate.CamusText.MathBlocks
set_option autoImplicit false
set_option exponentiation.threshold 1024
set_option maxHeartbeats 1650000
set_option maxRecDepth 7200
section
noncomputable section
namespace A156.G2.ClipBridge.Pop.Weights
open A156.Sampling hiding total
open A156.Tail hiding row
open A156.G2.Thinning A156.G2.Lift A156.G2.Consumer A156.C4Gates
open A156.C4 (Owner)
open Candidate.Scheme.A156.ClipMass Candidate.Scheme.A156.ClipMean
def meanCeil : Table:=fun g q ↦ roundUp (localMean g q)
def marginCeil : Table:=fun g q ↦ roundUp (localPrice g q)
def excessCeil : Table:=fun g q ↦ roundUp (localMean g q - localMean g 28)
theorem mean_rows : MeanRows meanCeil :=
 fun g q _ _ ↦ (round_interval (direct_nonneg (canonical g) q)).1
theorem margin_rows : MarginRows marginCeil :=
 fun g q _ h ↦ (round_interval (nonneg_price g q h)).1
theorem excess_rows : ExcessRows excessCeil :=
 fun g q h _ ↦ (round_interval (Beyond.excess_nn g (Nat.le_trans (by decide) h))).1
def allowance (g : Owner):=factor g * (2*epsilon)
theorem factor_ge (g : Owner) : 1 ≤ factor g:=by cases g <;> decide +kernel
theorem max_price (g : Owner) (q : Nat) (h : q ≤ 28) : localPrice g q ≤ factor g:=by
 rw [localPrice,← margin_split (rep g) q h,← factor_eq,rep_class]
 unfold ellDirectCapMean
 let a:=canonical g
 have k : (listMean a q).run (fun _ ↦ factor g)=factor g:=(listMean a q).const _
 refine Rat.le_trans ?_ (show (listMean a q).run (fun _ ↦ factor g) ≤ factor g from
  by rw [k]; exact Rat.le_refl)
 apply (listMean a q).mono
 intro L
 have h₁ := Rat.mul_nonneg (factor_nn g) (localDirectCap_nonneg 28 a L)
 have h₂ := Rat.mul_le_mul_of_nonneg_left (localDirectCap_le_one 28 a L) (factor_nn g)
 rw [Rat.mul_one] at h₂
 exact Rat.le_trans (ell_le_self frozen_margin_pos h₁) h₂
theorem outer {x y : Rat} (g : Owner) (h : x ≤ y + 1*(2*epsilon)) :
    factor g * x ≤ factor g * y + allowance g:=by
  have hh:=Rat.mul_le_mul_of_nonneg_left h (factor_nn g)
  rw [Rat.one_mul,Rat.mul_add] at hh
  exact hh
theorem mean_close (g : Owner) :
  factor g * clip g (values meanCeil g) ≤ exactMean B1.Y1 g + allowance g :=
 outer g (clip_accuracy g (localMean g) (values meanCeil g) 1 Rat.le_refl
  (fun q _ _ ↦ direct_le_one (canonical g) q)
  (fun q _ _ ↦ (round_interval (direct_nonneg (canonical g) q)).2))
theorem margin_close (g : Owner) :
  clip g (values marginCeil g) ≤ exactMargin B1.Y1 g + allowance g :=
 clip_accuracy g (localPrice g) (values marginCeil g) (factor g) (factor_ge g)
  (fun q _ h ↦ max_price g q h)
  (fun q _ h ↦ (round_interval (nonneg_price g q h)).2)
theorem excess_close (g : Owner) :
   factor g * tail g (values excessCeil g) ≤ exactTail B1.Y1 g + allowance g:=by
 refine Rat.le_trans ?_ (Rat.add_le_add_right.mpr (Beyond.trunc_le _ (Nat.le_refl _) g))
 apply outer
 apply tail_accuracy
 · intro q _ _
   have h : localMean g q ≤ 1:=direct_le_one (canonical g) q
   have n : 0 ≤ localMean g 28:=direct_nonneg (canonical g) 28
   grind
 · exact fun q h _ ↦ (round_interval (Beyond.excess_nn g (Nat.le_trans (by decide) h))).2
def buffer : Rat:=1 / 2^132
theorem room : full allowance + 1 / 2^134 ≤ buffer:=by decide +kernel
theorem full_add (a b : Row) : full (fun g ↦ a g + b g)=full a + full b:=by
 unfold full bill
 grind
theorem within {a b : Row} {cap : Rat} (h : ∀ g,a g ≤ b g + allowance g)
    (u : full b ≤ cap - buffer) : full a ≤ cap - 1 / 2^134:=by
  have le:=full_mono h
  rw [full_add] at le
  have aux {q r s t x y : Rat} (h₁ : q ≤ r+s) (h₂ : r ≤ t-x) (h₃ : s+y ≤ x) :
      q ≤ t-y:=by grind
  exact aux le u room
theorem relax {x y : Rat} (h : x ≤ y - 1 / 2^134) : x ≤ y:=by
  have n : (0 : Rat) ≤ 1 / 2^134:=by decide +kernel
  grind
theorem mean_sufficient (h : Grid exactMean (Frozen.capMean - buffer)) :
  meanTotal meanCeil ≤ meanAllowance :=
 (mean_iff _).mp (relax (within mean_close h))
theorem margin_sufficient (h : Grid exactMargin (marginLimit - buffer)) :
  marginTotal marginCeil ≤ marginAllowance :=
 (margin_iff _).mp (relax (within margin_close h))
theorem excess_sufficient (h : Grid exactTail (Frozen.loss - buffer)) :
  excessTotal excessCeil ≤ excessAllowance :=
 (excess_iff _).mp (within excess_close h)
end A156.G2.ClipBridge.Pop.Weights
end
end
section
noncomputable section
namespace A156.G2.ClipBridge.Pop.First
open A156.Sampling hiding total
open A156.Tail hiding row
open A156.G2.Thinning A156.G2.Lift A156.G2.Consumer A156.C4Gates
open A156.C4 (Owner)
open Weights
def raw (g : Owner):=OneVisit.unit (rep g)
def charged (g : Owner):=ell Frozen.margin (factor g * raw g)
theorem mean (g : Owner) : localMean g 1=raw g :=
 OneVisit.exact_direct baseTarget (rep g)
theorem price (g : Owner) : localPrice g 1=charged g:=by
 rw [localPrice,← margin_split (rep g) 1 (by decide), OneVisit.exact_price,
   ← factor_eq (rep g),rep_class]
 rfl
theorem low (g : Owner) : factor g * raw g ≤ 2 * Frozen.margin:=by
 cases g <;> decide +kernel
def supply (x : Row) (m : Table) : Table :=
 fun g q ↦ if q=1 then roundUp (x g) else m g q
def Remaining (x : Owner→ Nat→ Rat) (m : Table) : Prop :=
 ∀ g q,2 ≤ q→ q ≤ 28→ x g q ≤ values m g q
theorem fill {x : Owner→ Nat→ Rat} {f : Row} {t : Table} (h : Remaining x t)
    (one : ∀ g,x g 1=f g) (nn : ∀ g,0 ≤ x g 1) :
    ∀ g q,1 ≤ q→ q ≤ 28→ x g q ≤ values (supply f t) g q:=by
  intro g q l r
  by_cases eq : q=1
  · subst q
    simp only [values,supply,if_true,← one]
    exact (round_interval (nn g)).1
  · simp only [values,supply,if_neg eq]
    exact h g q (by omega) r
theorem mean_rows {m : Table} (h : Remaining localMean m) : MeanRows (supply raw m) :=
  fill h mean (fun g ↦ direct_nonneg (canonical g) 1)
theorem price_rows {p : Table} (h : Remaining localPrice p) : MarginRows (supply charged p) :=
  fill h price (fun g ↦ nonneg_price g 1 (by decide))
theorem grids {m p : Table} (hm : Remaining localMean m) (hp : Remaining localPrice p)
    (bm : meanTotal (supply raw m) ≤ meanAllowance)
    (bp : marginTotal (supply charged p) ≤ marginAllowance) :
    Grid exactMean Frozen.capMean∧Grid exactMargin marginLimit :=
  ⟨mean_grid _ (mean_rows hm) bm,margin_grid _ (price_rows hp) bp⟩
end A156.G2.ClipBridge.Pop.First
end
end
section
abbrev Candidate.Scheme.Evo.Gc0badc95d927f9244f4961a1c1be8d3cc4092b5128455bcd4a585bc5fd5bb954 : Prop:=(
 (∀ (y : A156.Sampling.Target) (x : A156.Sampling.Position),
    A156.Tail.direct (A156.Tail.law A156.C4Gates.frozenBooks y x) 1=A156.OneVisit.unit x ∧
    (∀ D c : Rat,A156.G2.Lift.ellDirectCapMean 28 D c (A156.Tail.law A156.C4Gates.frozenBooks y x) 1 =
       A156.G2.Lift.ell D (c * A156.OneVisit.unit x)) ∧
    (∀ q : Nat,A156.Tail.direct (A156.Tail.law A156.C4Gates.frozenBooks y x) q =
       1 - (1 - A156.OneVisit.unit x)^q + A156.OneVisit.rest (A156.Tail.law A156.C4Gates.frozenBooks y x) q)) ∧
   (∀ m p : A156.G2.ClipBridge.Pop.Weights.Table,A156.G2.ClipBridge.Pop.First.Remaining A156.G2.ClipBridge.Pop.localMean m→
     A156.G2.ClipBridge.Pop.First.Remaining A156.G2.ClipBridge.Pop.localPrice p→
     A156.G2.ClipBridge.Pop.Weights.meanTotal (A156.G2.ClipBridge.Pop.First.supply A156.G2.ClipBridge.Pop.First.raw m) ≤ A156.G2.ClipBridge.Pop.Weights.meanAllowance→
     A156.G2.ClipBridge.Pop.Weights.marginTotal (A156.G2.ClipBridge.Pop.First.supply A156.G2.ClipBridge.Pop.First.charged p) ≤ A156.G2.ClipBridge.Pop.Weights.marginAllowance→
       A156.G2.ClipBridge.Pop.Grid A156.G2.ClipBridge.Pop.exactMean A156.Frozen.capMean ∧
       A156.G2.ClipBridge.Pop.Grid A156.G2.ClipBridge.Pop.exactMargin A156.G2.ClipBridge.Pop.marginLimit)
)
end
section
theorem Candidate.Scheme.Evo.R046b058b8a12827d4ac056a0adcbd8be7f90e939840970846e9c04af3b8a1b9c : Candidate.Scheme.Evo.Gc0badc95d927f9244f4961a1c1be8d3cc4092b5128455bcd4a585bc5fd5bb954 :=
 show (
 (∀ (y : A156.Sampling.Target) (x : A156.Sampling.Position),
    A156.Tail.direct (A156.Tail.law A156.C4Gates.frozenBooks y x) 1=A156.OneVisit.unit x ∧
    (∀ D c : Rat,A156.G2.Lift.ellDirectCapMean 28 D c (A156.Tail.law A156.C4Gates.frozenBooks y x) 1 =
       A156.G2.Lift.ell D (c * A156.OneVisit.unit x)) ∧
    (∀ q : Nat,A156.Tail.direct (A156.Tail.law A156.C4Gates.frozenBooks y x) q =
       1 - (1 - A156.OneVisit.unit x)^q + A156.OneVisit.rest (A156.Tail.law A156.C4Gates.frozenBooks y x) q)) ∧
   (∀ m p : A156.G2.ClipBridge.Pop.Weights.Table,A156.G2.ClipBridge.Pop.First.Remaining A156.G2.ClipBridge.Pop.localMean m→
     A156.G2.ClipBridge.Pop.First.Remaining A156.G2.ClipBridge.Pop.localPrice p→
     A156.G2.ClipBridge.Pop.Weights.meanTotal (A156.G2.ClipBridge.Pop.First.supply A156.G2.ClipBridge.Pop.First.raw m) ≤ A156.G2.ClipBridge.Pop.Weights.meanAllowance→
     A156.G2.ClipBridge.Pop.Weights.marginTotal (A156.G2.ClipBridge.Pop.First.supply A156.G2.ClipBridge.Pop.First.charged p) ≤ A156.G2.ClipBridge.Pop.Weights.marginAllowance→
       A156.G2.ClipBridge.Pop.Grid A156.G2.ClipBridge.Pop.exactMean A156.Frozen.capMean ∧
       A156.G2.ClipBridge.Pop.Grid A156.G2.ClipBridge.Pop.exactMargin A156.G2.ClipBridge.Pop.marginLimit)
) from (
 ⟨fun y x ↦ ⟨A156.OneVisit.exact_direct y x,
      A156.OneVisit.exact_price y x,A156.OneVisit.split y x⟩,
    fun _ _ ↦ A156.G2.ClipBridge.Pop.First.grids⟩
)
end
section
theorem Candidate.Scheme.Evo.Racdf4bb4fb7a37f192c5bbee36c73018ea39b93b40305f66fc13a7143f14940a : Candidate.Scheme.Evo.Gc0badc95d927f9244f4961a1c1be8d3cc4092b5128455bcd4a585bc5fd5bb954 :=
 @Candidate.Scheme.Evo.R046b058b8a12827d4ac056a0adcbd8be7f90e939840970846e9c04af3b8a1b9c
end
section
noncomputable section
namespace A156.G2.ClipBridge.Pop.Weights.Least
open A156.C4 (Owner)
open A156.G2.Thinning A156.G2.Consumer A156.C4Gates
theorem least {x : Rat} {n : Nat} (h : x ≤ value n) : roundUp x ≤ n:=by
  rw [roundUp,Int.toNat_le,Rat.ceil_le_iff,Rat.intCast_natCast]
  have pos : (0 : Rat) < Beyond.scale:=by decide +kernel
  have a:=Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt pos)
  rwa [value,Rat.div_mul_cancel (Rat.ne_of_gt pos)] at a
theorem dot_mono (a f g : Nat→ Nat) (off n : Nat)
   (h : ∀ i,off ≤ i→ i < off+n→ f i ≤ g i) :
   dot a f off n ≤ dot a g off n:=by
 induction n with
 | zero=>exact Nat.le_refl _
 | succ n ih =>
   rw [dot,dot]
   exact Nat.add_le_add (ih (fun i lo hi ↦ h i lo (by omega)))
     (Nat.mul_le_mul_left _ (h (off+n) (by omega) (by omega)))
theorem prefix_mono {m p : Table} (g : Owner)
    (h : ∀ i,1 ≤ i→ i ≤ 28→ m g i ≤ p g i) :
    prefixInt m g ≤ prefixInt p g :=
  Nat.add_le_add (dot_mono _ _ _ 1 27 (fun i l r ↦ h i l (by omega)))
    (Nat.mul_le_mul_left _ (h 28 (by decide) (by decide)))
theorem total {a b : Owner→ Nat} (h : ∀ g,a g ≤ b g) : census a ≤ census b :=
  Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ (h .u16))
    (Nat.mul_le_mul_left _ (h .u32))) (Nat.mul_le_mul_left _ (h .u64))
theorem weight {a b : Owner→ Nat} (h : ∀ g,a g ≤ b g) :
    census (weighted a) ≤ census (weighted b) :=
  total (fun g ↦ Nat.mul_le_mul_left _ (h g))
theorem mean {m : Table} (h : MeanRows m) : meanTotal meanCeil ≤ meanTotal m :=
  weight (fun g ↦ prefix_mono (m:=meanCeil) (p:=m) g (fun i l r ↦ least (h g i l r)))
theorem margin {p : Table} (h : MarginRows p) : marginTotal marginCeil ≤ marginTotal p :=
  total (fun g ↦ prefix_mono (m:=marginCeil) (p:=p) g (fun i l r ↦ least (h g i l r)))
theorem excess {t : Table} (h : ExcessRows t) : excessTotal excessCeil ≤ excessTotal t :=
  weight (fun g ↦ dot_mono (coeff g) (excessCeil g) (t g) 29 99
    (fun i l r ↦ least (h g i l r)))
def Budgets (m p t : Table) :=
 meanTotal m ≤ meanAllowance∧marginTotal p ≤ marginAllowance∧excessTotal t ≤ excessAllowance
def Feasible :=
 ∃ m p t,MeanRows m∧MarginRows p∧ExcessRows t∧Budgets m p t
theorem optimum : Feasible ↔ Budgets meanCeil marginCeil excessCeil:=by
 constructor
 · rintro ⟨m,p,t,a,b,c,u,v,w⟩
   exact ⟨Nat.le_trans (mean a) u,Nat.le_trans (margin b) v,Nat.le_trans (excess c) w⟩
 · exact fun h ↦ ⟨_,_,_,mean_rows,margin_rows,excess_rows,h⟩
end A156.G2.ClipBridge.Pop.Weights.Least
end
end
section
noncomputable section
namespace A156.G2.ClipBridge.Pop.Subset
open A156.Sampling hiding total
open A156.Tail hiding row
open A156.G2.Thinning A156.G2.Lift A156.G2.Consumer A156.C4Gates
open A156.C4 (Owner)
open A156.OneVisit.Subsets
open Candidate.Scheme.A156.ClipMargin
open A156.G2.ClipBridge.Pop.Weights
def raw (g : Owner):=directRow (rep g)
def charged (g : Owner):=priceRow (rep g) Frozen.margin (factor g)
theorem raw_eq (g : Owner) (q : Nat) : localMean g q=raw g q :=
 direct_eq baseTarget (rep g) q
theorem charged_eq (g : Owner) (q : Nat) : localPrice g q=charged g q:=by
 let p:=rep g
 let a:=law frozenBooks baseTarget p
 let m:=listMean a q
 have split:=split_mean m.run m.add Frozen.margin (a150Weight p) (localDirect a)
 change localPrice g q=priceRow p Frozen.margin (factor g) q
 refine Eq.trans split.symm ?_
 rw [priceRow,← folded baseTarget p q _ (fee_stable p Frozen.margin (factor g))]
 apply m.cong
 intro L
 change ell Frozen.margin (a150Weight p * localDirect a L)=_
 rw [← factor_eq p,show stratum p=g from rep_class g]
 exact local_fee baseTarget p L frozen_margin_pos (factor_nn g)
def means : Table:=fun g q ↦ roundUp (raw g q)
def prices : Table:=fun g q ↦ roundUp (charged g q)
def excesses : Table:=fun g q ↦ roundUp (raw g q - raw g 28)
theorem mean_table : means=meanCeil:=by
 funext g q
 exact congrArg roundUp (raw_eq g q).symm
theorem price_table : prices=marginCeil:=by
 funext g q
 exact congrArg roundUp (charged_eq g q).symm
theorem excess_table : excesses=excessCeil:=by
 funext g q
 simp only [excesses,excessCeil,raw_eq]
def Tests : Prop :=
 meanTotal means ≤ meanAllowance∧marginTotal prices ≤ marginAllowance ∧
  excessTotal excesses ≤ excessAllowance
theorem exact : Least.Feasible ↔ Tests:=by
 rw [Least.optimum,Tests,mean_table,price_table,excess_table]
 rfl
theorem sufficient (m : Grid exactMean (Frozen.capMean - buffer))
  (p : Grid exactMargin (marginLimit - buffer))
  (t : Grid exactTail (Frozen.loss - buffer)) : Tests:=by
 rw [Tests,mean_table,price_table,excess_table]
 exact ⟨mean_sufficient m,margin_sufficient p,excess_sufficient t⟩
end A156.G2.ClipBridge.Pop.Subset
end
end
section
noncomputable section
namespace A156.IndexProduct
open A156.Sampling A156.SubsetFold
open scoped Classical
variable {A B : Type} {m n r : Nat}
def over (n : Nat) (f : Fin n→ Nat):=SubsetFold.sum (List.finRange n) f
def bit (P : Prop) : Nat:=if P then 1 else 0
def count (n : Nat) (P : Fin n→ Prop):=over n (fun i ↦ bit (P i))
theorem identical (xs ys : List A) (h : xs.Perm ys) (f : A→ Nat) :
  SubsetFold.sum xs f=SubsetFold.sum ys f:=by
 induction h with
 | nil=>rfl
 | cons _ _ ih=>simp only [SubsetFold.sum,List.map_cons,List.sum_cons] at ih ⊢; rw [ih]
 | swap=>simp only [SubsetFold.sum,List.map_cons,List.sum_cons]; omega
 | trans _ _ h j=>exact h.trans j
theorem nest (xs : List A) (ys : List B) (g : A × B→ Fin r) (f : Fin r→ Nat) :
  SubsetFold.sum (xs.flatMap (fun i ↦ ys.map (fun j ↦ g (i,j)))) f =
   SubsetFold.sum xs (fun i ↦ SubsetFold.sum ys (fun j ↦ f (g (i,j)))):=by
 induction xs with
 | nil=>rfl
 | cons a xs ih =>
  simp only [SubsetFold.sum,List.flatMap_cons,List.map_append,List.sum_append,
   List.map_cons,List.sum_cons] at ih ⊢
  rw [ih,List.map_map]
  rfl
theorem indexed (code : Fin m × Fin n→ Fin r)
   (inj : ∀ x y,code x=code y→ x=y) (onto : ∀ z,∃ x,code x=z)
   (f : Fin r→ Nat) :
   over r f=over m (fun i ↦ over n (fun j ↦ f (code (i,j)))):=by
 let row (i : Fin m):=(List.finRange n).map (fun j ↦ code (i,j))
 have unique : ((List.finRange m).flatMap row).Nodup:=by
   rw [List.Nodup,List.pairwise_flatMap]
   constructor
   · intro a _
     rw [show row a=_ from rfl,List.pairwise_map]
     apply List.Pairwise.imp _ (List.nodup_finRange n)
     exact fun {i j} ne e ↦ ne (congrArg Prod.snd (inj (a,i) (a,j) e))
   · apply List.Pairwise.imp _ (List.nodup_finRange m)
     intro a b ne x hx y hy eq
     obtain ⟨i,_,rfl⟩:=List.mem_map.mp hx
     obtain ⟨j,_,rfl⟩:=List.mem_map.mp hy
     exact ne (congrArg Prod.fst (inj (a,i) (b,j) eq))
 have perm : (List.finRange r).Perm ((List.finRange m).flatMap row):=by
   apply (List.perm_ext_iff_of_nodup (List.nodup_finRange _) unique).mpr
   intro t
   obtain ⟨⟨a,b⟩,rfl⟩:=onto t
   exact ⟨fun _ ↦ List.mem_flatMap.mpr ⟨a,List.mem_finRange _,
     List.mem_map.mpr ⟨b,List.mem_finRange _,rfl⟩⟩,fun _ ↦ List.mem_finRange _⟩
 exact (identical _ _ perm f).trans (nest _ _ code f)
theorem pair (f : Fin (m*n)→ Nat) :
  over (m*n) f=over m (fun i ↦ over n (fun j ↦ f (packPair (i,j)))) :=
 indexed packPair
  (fun x y h ↦ (split_pack x).symm.trans ((congrArg splitPair h).trans (split_pack y)))
  (fun i ↦ ⟨splitPair i,pack_split i⟩) f
theorem factor (k : Nat) (f : Fin n→ Nat) :
  over n (fun i ↦ k * f i)=k * over n f:=times _ k f
theorem right (k : Nat) (f : Fin n→ Nat) :
  over n (fun i ↦ f i * k)=over n f * k:=by
 rw [Nat.mul_comm _ k,← factor]
 exact congrArg (over n) (funext fun i ↦ Nat.mul_comm _ _)
theorem both (P Q : Prop) : bit (P∧Q)=bit P * bit Q:=by
 by_cases h : P <;> simp [bit,h]
def prod : (n : Nat)→ (Fin n→ Nat)→ Nat
 | 0,_=>1
 | n+1,f=>f 0 * prod n (fun i ↦ f i.succ)
def join (hr : 0 < r) (n : Nat) (a : Fin r × Fin (r^n)) : Fin (r^(n+1)) :=
 Sampling.rank (n+1) (Fin.cases a.1 (digit hr a.2))
theorem join_inj (hr : 0 < r) (n : Nat) (x y : Fin r × Fin (r^n))
   (h : join hr n x=join hr n y) : x=y:=by
 have e:=congrArg (digit hr) h
 simp only [join,digits_rank] at e
 apply Prod.ext
 · exact congrFun e 0
 · have t : digit hr x.2=digit hr y.2:=funext fun i ↦ congrFun e i.succ
   rw [← rank_digits hr n x.2,← rank_digits hr n y.2,t]
theorem join_onto (hr : 0 < r) (n : Nat) (z : Fin (r^(n+1))) : ∃ x,join hr n x=z:=by
 let v:=digit hr z
 refine ⟨(v 0,Sampling.rank n (fun i ↦ v i.succ)),?_⟩
 have e : Fin.cases (v 0) (fun i : Fin n ↦ v i.succ)=v:=by
  funext i
  cases i using Fin.cases <;> rfl
 simp only [join,digits_rank,e,v,rank_digits]
theorem separate (hr : 0 < r) (n : Nat) (P : Fin n→ Fin r→ Prop) :
  count (r^n) (fun z ↦ ∀ j,P j (digit hr z j))=prod n (fun j ↦ count r (P j)):=by
 induction n with
 | zero =>
  have e (z : Fin (r^0)) : (∀ j,P j (digit hr z j)):=fun i ↦ Fin.elim0 i
  simp only [count,over,bit,e,prod,SubsetFold.sum]
  simp [List.finRange_succ]
 | succ n ih =>
  rw [count,indexed (join hr n) (join_inj hr n) (join_onto hr n),prod]
  have e (a : Fin r) (b : Fin (r^n)) :
    bit (∀ j,P j (digit hr (join hr n (a,b)) j)) =
     bit (P 0 a) * bit (∀ j : Fin n,P j.succ (digit hr b j)):=by
   rw [join,digits_rank,Fin.forall_fin_succ,both]
   rfl
  simp only [e]
  have s (a : Fin r):=factor (bit (P 0 a))
   (fun b : Fin (r^n) ↦ bit (∀ j : Fin n,P j.succ (digit hr b j)))
  simp only [s]
  rw [right _ (fun a ↦ bit (P 0 a)),← ih (fun j ↦ P j.succ)]
  rfl
end A156.IndexProduct
end
noncomputable section
namespace A156.BinaryRows
open A156.Sampling A156.IndexProduct
variable {m n : Nat}
abbrev Bits (k : Nat):=Fin k→ Fin 2
def bits (v : Fin (2^n)) : Bits n:=digit (by decide) v
def combine (a : Bits m) (b : Bits n) : Bits (m+n):=Fin.addCases a b
def take (m n : Nat) (r : Bits (m+n)) : Bits m:=fun i ↦ r (i.castAdd n)
def drop (m n : Nat) (r : Bits (m+n)) : Bits n:=fun j ↦ r (j.natAdd m)
theorem front (a : Bits m) (b : Bits n) : take m n (combine a b)=a:=by
 funext i
 simp only [take,combine,Fin.addCases_left]
theorem back (a : Bits m) (b : Bits n) : drop m n (combine a b)=b:=by
 funext i
 simp only [drop,combine,Fin.addCases_right]
theorem assemble (u : Bits (m+n)) : combine (take m n u) (drop m n u)=u:=by
 funext i
 cases i using Fin.addCases with
 | left j=>exact Fin.addCases_left j
 | right j=>exact Fin.addCases_right j
def index (x : Fin (2^m) × Fin (2^n)) :=
 Sampling.rank (m+n) (combine (bits x.1) (bits x.2))
theorem read (x : Fin (2^m) × Fin (2^n)) :
  bits (index x)=combine (bits x.1) (bits x.2):=digits_rank _ _ _
theorem recover (x : Fin (2^n)) : Sampling.rank n (bits x)=x:=rank_digits _ _ _
theorem restore (u : Bits n) : bits (Sampling.rank n u)=u:=digits_rank _ _ _
theorem inj (x y : Fin (2^m) × Fin (2^n)) (h : index x=index y) : x=y:=by
 have e:=congrArg bits h
 rw [read,read] at e
 have l:=congrArg (take m n) e
 have r:=congrArg (drop m n) e
 simp only [front,back] at l r
 apply Prod.ext
 · rw [← recover x.1,← recover y.1,l]
 · rw [← recover x.2,← recover y.2,r]
theorem onto (z : Fin (2^(m+n))) :
  ∃ x : Fin (2^m) × Fin (2^n),index x=z:=by
 refine ⟨(Sampling.rank m (take m n (bits z)),Sampling.rank n (drop m n (bits z))),?_⟩
 simp only [index,restore,assemble,recover]
def total (n : Nat) (f : Bits n→ Nat):=over (2^n) (fun i ↦ f (bits i))
theorem split (m n : Nat) (f : Bits (m+n)→ Nat) :
  total (m+n) f=total m (fun a ↦ total n (fun b ↦ f (combine a b))):=by
 refine Eq.trans (indexed index (inj (m:=m) (n:=n)) onto (fun v ↦ f (bits v))) ?_
 simp only [read]
 rfl
theorem factor (n k : Nat) (f : Bits n→ Nat) :
  total n (fun u ↦ k * f u)=k * total n f :=
 IndexProduct.factor k (fun v ↦ f (bits v))
theorem congr {f g : Bits n→ Nat} (h : ∀ u,f u=g u) : total n f=total n g :=
  congrArg (total n) (funext h)
end A156.BinaryRows
end
noncomputable section
namespace A156.BinaryRows
open A156.Partition
variable {n : Nat}
abbrev Site:=Fin 2053
def step (x : Site) (b : Fin 2) : Site:=⟨(2*x.val+b.val)%2053,Nat.mod_lt _ (by decide)⟩
def side (x : Site) (b : Fin 2):=(2*x.val+(1-b.val))%2053
def walk (x : Site) (u : Bits n) : Nat→ Site
 | 0=>x
 | k+1=>if h : k < n then step (walk x u k) (u ⟨k,h⟩) else x
def state (t : Mark) (i : Nat) : Site:=⟨t.site i,t.bounded i⟩
def reads (t : Mark) (i : Nat) (u : Bits n) := ∀ j : Fin n,t.path (i+j.val)=u j
theorem trace (t : Mark) (i : Nat) (u : Bits n) (h : reads t i u) (k : Nat) (hk : k ≤ n) :
  walk (state t i) u k=state t (i+k):=by
 induction k with
 | zero=>rfl
 | succ k ih =>
  rw [walk,dif_pos (by omega),ih (by omega),← h ⟨k,by omega⟩]
  exact Fin.ext (t.follow (i+k)).symm
theorem sibling (t : Mark) (i : Nat) (u : Bits n) (h : reads t i u) (j : Fin n) :
  side (walk (state t i) u j.val) (u j)=sib t (i+j.val):=by
 rw [trace t i u h _ (Nat.le_of_lt j.isLt),← h j]
 rfl
theorem left_reads {m : Nat} {t : Mark} {i : Nat} {u : Bits (m+n)} (h : reads t i u) :
    reads t i (take m n u) :=
  fun j ↦ h (j.castAdd n)
theorem right_reads {m : Nat} {t : Mark} {i : Nat} {u : Bits (m+n)} (h : reads t i u) :
    reads t (i+m) (drop m n u):=by
  intro j
  rw [Nat.add_assoc]
  exact h (j.natAdd m)
def width : Nat→ Nat
 | 0=>2
 | k+1=>3 + width k
abbrev Row:=Nat→ Site→ Bits 3→ Nat
abbrev EndRow:=Site→ Bits 2→ Nat
variable (R : Row) (E : EndRow)
def weight : (k : Nat)→ Nat→ Site→ Bits (width k)→ Nat
 | 0,_,x,b=>E x b
 | k+1,j,x,b =>
  let a:=take 3 (width k) b
  R j x a * weight k (j+1) (walk x a 3) (drop 3 (width k) b)
def rowSum (R : Row) (j : Nat) (next : Site→ Nat) (x : Site) :=
 total 3 (fun u ↦ R j x u * next (walk x u 3))
def vector : Nat→ Nat→ Site→ Nat
 | 0,_,x=>total 2 (E x)
 | k+1,j,x=>rowSum R j (vector k (j+1)) x
theorem value (k j : Nat) (x : Site) :
  total (width k) (weight R E k j x)=vector R E k j x:=by
 induction k generalizing j x with
 | zero=>rfl
 | succ k ih =>
  refine Eq.trans (split 3 (width k) (weight R E (k+1) j x)) ?_
  rw [vector,rowSum]
  apply congr
  intro u
  simp only [weight,front,back]
  rw [factor (width k) _ (weight R E k (j+1) (walk x u 3)),ih]
end A156.BinaryRows
end
noncomputable section
namespace A156.OneVisit.Blocks
open A156.Partition A156.Sampling A156.Tail A156.C4Gates A156.G2.Lift
variable {p : Position} (a : Fin (owners p)) (r : Fin (2^44))
  (s : Fin 9306) (v : Fin (52^12)) (w : Fin 78)
def target:=observed (atPos p (a,r,s,v,w))
theorem sites_equal (i : Nat) :
  (target a r s v w).site i=(target a r 0 0 0).site i:=by
 induction i with
 | zero=>rw [Mark.start,Mark.start]; rfl
 | succ i ih=>rw [Mark.follow,Mark.follow,ih]; rfl
theorem sib_equal (i : Nat) :
  sib (target a r s v w) i=sib (target a r 0 0 0) i:=by
 rw [sib,sib,sites_equal]
 rfl
variable (L : List Mark)
def gate (i b : Nat) :=
 P (ofList L) (i+1) (sib (target a r 0 0 0) i) ∨
 ∃ j,sib (ofList L j) i=sib (target a r 0 0 0) i∧b ≤ (ofList L j).rank i
def roots (t : Fin 9306):=RootOK (ofList L) (target a r t 0 0)
def triple (j : Fin 12) (t : Fin 52) :=
 ∀ k : Fin 3,gate a r L (3*j.val+k.val) (frozenBooks.triples t k)
def last (t : Fin 78) :=
 Private (ofList L) (target a r 0 0 t) ∧
  gate a r L 36 ((target a r 0 0 t).rank 36)∧gate a r L 37 ((target a r 0 0 t).rank 37)
theorem ring (i : Nat) :
  RingD (ofList L) (target a r s v w) i ↔ gate a r L i ((target a r s v w).rank i):=by
 rw [RingD,gate,sib_equal]
theorem ordinary (j : Fin 12) (k : Fin 3) :
  RingD (ofList L) (target a r s v w) (3*j.val+k.val) ↔
   gate a r L (3*j.val+k.val) (frozenBooks.triples (digit (by decide) v j) k):=by
 rw [ring]
 rw [target,ordinary_at]
 rfl
theorem bottom :
  Private (ofList L) (target a r s v w) ↔ Private (ofList L) (target a r 0 0 w):=by
 unfold Private
 rw [sites_equal a r s v w,sites_equal a r 0 0 w]
 rfl
theorem split :
   Direct (ofList L) (target a r s v w) ↔
     roots a r L s∧(∀ j,triple a r L j (digit (by decide) v j))∧last a r L w:=by
 have b : RootOK (ofList L) (target a r s v w) ↔ roots a r L s:=Iff.rfl
 have e (i : Nat) (h : 36 ≤ i) : (target a r s v w).rank i =
     (target a r 0 0 w).rank i:=by
   simp only [target,observed,Accepted.mark,Accepted.digits,dif_neg (Nat.not_lt.mpr h),atPos]
 rw [Direct,bottom,b,last]
 constructor
 · rintro ⟨h,u,z⟩
   refine ⟨u,?_,h,?_,?_⟩
   · intro j k
     exact (ordinary a r s v w L j k).mp (z _ (by omega))
   · rw [← e 36 (by decide),← ring]
     exact z _ (by decide)
   · rw [← e 37 (by decide),← ring]
     exact z _ (by decide)
 · rintro ⟨u,m,h,i,j⟩
   refine ⟨h,u,?_⟩
   intro k hk
   by_cases lt : k < 36
   · let t : Fin 12 := ⟨k/3,by omega⟩
     let d : Fin 3:=⟨k%3,by omega⟩
     have eq : 3*t.val+d.val=k:=by unfold t d; simp; omega
     have q:=(ordinary a r s v w L t d).mpr (m t d)
     rwa [eq] at q
   · rw [ring,e k (by omega)]
     rcases (show k=36∨k=37 by omega) with rfl | rfl <;> assumption
end A156.OneVisit.Blocks
end
noncomputable section
namespace A156.OneVisit.Blocks
open A156.Partition A156.Sampling A156.C4Gates A156.G2.Lift
open A156.IndexProduct (over pair prod separate both factor right)
open scoped Classical
variable {p : Position} (a : Fin (owners p)) (r : Fin (2^44)) (L : List Mark)
def product :=
 IndexProduct.count 9306 (roots a r L) *
  (prod 12 (fun i ↦ IndexProduct.count 52 (triple a r L i)) *
   IndexProduct.count 78 (last a r L))
def here (s : Fin 9306) (v : Fin (52^12)) (w : Fin 78) :=
 IndexProduct.bit (Direct (ofList L) (target a r s v w))
theorem at_route :
   over 9306 (fun s ↦ over (52^12) (fun v ↦ over 78 (here a r L s v))) =
     product a r L:=by
 let C (s : Fin 9306):=IndexProduct.bit (roots a r L s)
 let V (v : Fin (52^12)) :=
   IndexProduct.bit (∀ j,triple a r L j (digit (by decide) v j))
 let W (w : Fin 78):=IndexProduct.bit (last a r L w)
 have h (s : Fin 9306) (v : Fin (52^12)) :
     here a r L s v=fun w ↦ C s * (V v * W w):=by
   funext w
   rw [here,split,both,both]
 have j (s : Fin 9306) (v : Fin (52^12)) :
     over 78 (here a r L s v)=C s * (V v * over 78 W):=by
   rw [h,factor (C s) (fun w ↦ V v * W w),factor (V v)]
 have k (s : Fin 9306) :
     over (52^12) (fun v ↦ over 78 (here a r L s v)) =
       C s * (over (52^12) V * over 78 W):=by
   simp only [j]
   rw [factor (C s) (fun v ↦ V v * over 78 W),right _ V]
 simp only [k]
 rw [right _ C,product,← separate (by decide : 0 < 52) 12 (triple a r L)]
 rfl
def code (s : Fin 9306) (v : Fin (52^12)) (w : Fin 78) : Fin (card p) :=
 packPair (a,packPair (r,packPair (s,packPair (v,w))))
theorem read_code (s : Fin 9306) (v : Fin (52^12)) (w : Fin 78) :
  value p (code a r s v w)=target a r s v w:=by
 change observed (atPos p ((listing p).read ((listing p).write (a,r,s,v,w))))=_
 rw [Enumeration.read_write]
 rfl
def numerator (p : Position) (L : List Mark) :=
 over (owners p) fun a ↦ over (2^44) fun r ↦ product a r L
theorem reassemble (p : Position) (f : Fin (card p)→ Nat) :
  over (card p) f=over (owners p) (fun a ↦ over (2^44) (fun r ↦ over 9306
   (fun s ↦ over (52^12) (fun v ↦ over 78 (fun w ↦ f (code a r s v w)))))):=by
 refine Eq.trans (pair (m:=owners p) (n:=2^44 * (9306 * (52^12 * 78))) f) ?_
 apply congrArg
 funext i
 rw [IndexProduct.pair]
 apply congrArg
 funext j
 rw [IndexProduct.pair]
 apply congrArg
 funext k
 rw [IndexProduct.pair]
 rfl
theorem total (p : Position) (L : List Mark) :
  Subsets.accepted p L=numerator p L:=by
 let f:=fun i ↦ IndexProduct.bit (Direct (ofList L) (value p i))
 have e : Subsets.accepted p L=over (card p) f:=by
  rw [Subsets.accepted,Subsets.book,SubsetFold.sum,List.map_map]
  rfl
 rw [e,reassemble,numerator]
 apply congrArg
 funext i
 apply congrArg
 funext j
 simp only [f,read_code]
 exact at_route i j L
end A156.OneVisit.Blocks
end
noncomputable section
namespace A156.OneVisit.Rows
open A156.Partition A156.Sampling A156.C4Gates A156.G2.Lift
open A156.BinaryRows A156.OneVisit.Blocks
open scoped Classical
variable (L : List Mark)
def check (e z t : Nat) :=
 P (ofList L) (e+1) z ∨ ∃ j,sib (ofList L j) e=z∧t ≤ (ofList L j).rank e
def group (j : Nat) (x : Site) (b : Bits 3) (v : Fin 52) :=
 ∀ k : Fin 3,check L (3*j+k.val) (side (walk x b k.val) (b k)) (frozenBooks.triples v k)
def ending (x : Site) (b : Bits 2) (w : Fin 78) :=
 (∀ k : Fin 2,∃ j,(ofList L j).site 38=(walk x b 2).val ∧
  Tail.readWord w ⟨2+k.val,by omega⟩ ≤ (ofList L j).bottom k) ∧
 check L 36 (side (walk x b 0) (b 0)) (Tail.readWord w 0) ∧
 check L 37 (side (walk x b 1) (b 1)) (Tail.readWord w 1)
def price : Row:=fun j x b ↦ IndexProduct.count 52 (group L j x b)
def finalPrice : EndRow:=fun x b ↦ IndexProduct.count 78 (ending L x b)
variable {p : Position} (a : Fin (owners p)) (r : Fin (2^44))
def spine:=target a r 0 0 0
theorem group_eq (j : Fin 12) (b : Bits 3) (h : reads (spine a r) (3*j.val) b) :
  group L j.val (state (spine a r) (3*j.val)) b=triple a r L j:=by
 funext v
 unfold group triple
 simp only [fun k ↦ sibling _ _ _ h k]
 rfl
theorem last_eq (b : Bits 2) (h : reads (spine a r) 36 b) :
  ending L (state (spine a r) 36) b=last a r L:=by
 funext w
 have e:=trace _ _ _ h 2 (by decide)
 have u:=sibling _ _ _ h (0 : Fin 2)
 have v:=sibling _ _ _ h (1 : Fin 2)
 change side (walk _ b 0) (b 0)=sib (spine a r) 36 at u
 change side (walk _ b 1) (b 1)=sib (spine a r) 37 at v
 rw [ending,e,u,v,Blocks.last,Private]
 rw [sites_equal a r 0 0 w]
 rfl
def ordinary (j : Nat) :=
 if h : j < 12 then IndexProduct.count 52 (triple a r L ⟨j,h⟩) else 0
theorem row_eq (j : Nat) (hj : j < 12) (b : Bits 3)
  (h : reads (spine a r) (3*j) b) :
  price L j (state (spine a r) (3*j)) b=ordinary L a r j:=by
 rw [price,ordinary,dif_pos hj]
 exact congrArg (IndexProduct.count 52) (group_eq L a r ⟨j,hj⟩ b h)
theorem finish_eq (b : Bits 2) (h : reads (spine a r) 36 b) :
  finalPrice L (state (spine a r) 36) b=IndexProduct.count 78 (last a r L) :=
 congrArg (IndexProduct.count 78) (last_eq L a r b h)
end A156.OneVisit.Rows
end
noncomputable section
namespace A156.OneVisit.Rows
open A156.Partition A156.Sampling A156.C4Gates A156.G2.Lift
open A156.BinaryRows A156.OneVisit.Blocks
variable (L : List Mark) {p : Position} (a : Fin (owners p)) (r : Fin (2^44))
def rest (n j : Nat) :=
 IndexProduct.prod n (fun k ↦ ordinary L a r (j+k.val)) *
  IndexProduct.count 78 (Blocks.last a r L)
theorem next_rest (n j : Nat) :
  rest L a r (n+1) j=ordinary L a r j * rest L a r n (j+1):=by
 rw [rest,IndexProduct.prod,rest,Nat.mul_assoc]
 have eq : (fun k : Fin n ↦ ordinary L a r (j+k.succ.val)) =
   (fun k : Fin n ↦ ordinary L a r (j+1+k.val)):=by
  funext k
  exact congrArg (ordinary L a r) (show j+k.succ.val=j+1+k.val by simp [Fin.val_succ]; omega)
 rw [eq]
 rfl
theorem path (n j : Nat) (h : j+n=12)
  (b : Bits (width n)) (matchBits : reads (spine a r) (3*j) b) :
  weight (price L) (finalPrice L) n j (state (spine a r) (3*j)) b=rest L a r n j:=by
 induction n generalizing j with
 | zero =>
  have hj : j=12:=by omega
  subst j
  rw [rest,IndexProduct.prod,Nat.one_mul]
  exact finish_eq L a r b matchBits
 | succ n ih =>
  let u:=take 3 (width n) b
  let v:=drop 3 (width n) b
  have hu : reads (spine a r) (3*j) u:=left_reads (m:=3) (n:=width n) matchBits
  have hv : reads (spine a r) (3*j+3) v:=right_reads (m:=3) (n:=width n) matchBits
  have e : 3*j+3=3*(j+1):=by omega
  rw [e] at hv
  rw [BinaryRows.weight,next_rest]
  change price L j _ u * weight _ _ _ _ (walk (state _ _) u 3) v=_
  rw [row_eq L a r j (by omega) u hu,trace _ _ _ hu 3 (by decide),e]
  rw [ih (j+1) (by omega) v hv]
theorem full_path (b : Bits (width 12)) (h : reads (spine a r) 0 b) :
  product a r L =
   IndexProduct.count 9306 (roots a r L) *
    weight (price L) (finalPrice L) 12 0 (state (spine a r) 0) b:=by
 have e:=path L a r 12 0 rfl b h
 change weight _ _ 12 0 (state (spine a r) 0) b=rest _ _ _ 12 0 at e
 rw [product,e,rest]
 have agree (k : Fin 12) :
   ordinary L a r (0+k.val)=IndexProduct.count 52 (triple a r L k):=by
  rw [Nat.zero_add,ordinary,dif_pos k.isLt]
 simp only [agree]
end A156.OneVisit.Rows
end
noncomputable section
namespace A156.OneVisit.Rows
open A156.Partition A156.Sampling A156.C4Gates A156.G2.Lift
open A156.BinaryRows A156.OneVisit.Blocks
open scoped Classical
abbrev Body:=Bits 38
def route (u : Bits 6) (b : Body) : Fin (2^44) :=
 Sampling.rank 44 (combine u b)
def initial (u : Bits 6):=route u (fun _ ↦ 0)
variable {p : Position} (a : Fin (owners p)) (u : Bits 6) (b : Body)
theorem route_read :
  bits (n:=44) (route u b)=combine u b:=restore (n:=44) _
theorem root_bit (j : Fin 6) :
  Sampling.bit (atPos p (a,route u b,0,0,0)) j.val=(u j).val:=by
 have h:=congrFun (congrArg (take 6 38) (route_read u b)) j
 rw [front] at h
 exact congrArg Fin.val h
theorem start_leaf (s : Fin 9306) :
   (target a (route u b) s 0 0).leaf=(target a (initial u) s 0 0).leaf:=by
 let d (v : Body):=atPos p (a,route u v,0,0,0)
 have e (j : Nat) (h : j < 6) :
     Sampling.bit (d b) j=Sampling.bit (d (fun _ ↦ 0)) j :=
   (root_bit a u b ⟨j,h⟩).trans (root_bit a u (fun _ ↦ 0) ⟨j,h⟩).symm
 apply Fin.ext
 change Sampling.leaf (d b)=Sampling.leaf (d (fun _ ↦ 0))
 rw [Sampling.leaf,Sampling.leaf,e 0 (by decide),e 1 (by decide),e 2 (by decide),
   e 3 (by decide),e 4 (by decide),e 5 (by decide)]
theorem own (r : Fin (2^44)) (s : Fin 9306) : (target a r s 0 0).owner=a.val:=rfl
theorem start_site :
  state (spine a (route u b)) 0=state (spine a (initial u)) 0:=by
 apply Fin.ext
 change (spine a (route u b)).site 0=(spine a (initial u)).site 0
 simp only [Mark.start,spine,start_leaf a u b 0,own]
theorem root_rank (s : Fin 9306) :
  (target a (route u b) s 0 0).rootRank=(target a (initial u) s 0 0).rootRank:=by
 have v:=congrArg Fin.val (start_leaf a u b s)
 have eq : Accepted.color (atPos p (a,route u b,s,0,0)) =
   Accepted.color (atPos p (a,initial u,s,0,0)) :=
  Fin.ext (congrArg (fun n ↦ n % 2) v)
 exact congrArg (fun c ↦ frozenBooks.roots c s) eq
theorem same_roots (L : List Mark) :
  roots a (route u b) L=roots a (initial u) L:=by
 funext s
 unfold roots RootOK RootD Occupied
 simp only [root_rank a u b s,start_leaf a u b s,own]
theorem body_bits : reads (spine a (route u b)) 0 b:=by
 intro j
 rw [Nat.zero_add]
 have h:=congrFun (congrArg (drop 6 38) (route_read u b)) j
 rw [back] at h
 change Accepted.routeBit (atPos p (a,route u b,0,0,0)) (6+j.val)=b j
 have hj : j.val < 38:=j.isLt
 rw [Accepted.routeBit,dif_pos (by omega)]
 exact h
variable (L : List Mark)
def table:=vector (price L) (finalPrice L) 12 0
def launch :=
 IndexProduct.count 9306 (roots a (initial u) L) * table L (state (spine a (initial u)) 0)
theorem sum_suffix :
  BinaryRows.total (width 12) (fun v ↦ product a (route u v) L)=launch a u L:=by
 rw [launch,table,← BinaryRows.value,← BinaryRows.factor]
 apply BinaryRows.congr
 intro v
 rw [full_path L a (route u v) v (body_bits a u v),same_roots a u v L,start_site a u v]
theorem sum_routes :
   IndexProduct.over (2^44) (fun r ↦ product a r L) =
     BinaryRows.total 6 (fun t ↦ launch a t L):=by
 have ex (z : Fin (2^44)) :
     product a z L=product a (Sampling.rank 44 (bits z)) L:=by rw [BinaryRows.recover]
 have h:=BinaryRows.split 6 (width 12) (fun t ↦ product a (Sampling.rank 44 t) L)
 refine Eq.trans ?_ (h.trans ?_)
 · exact congrArg (IndexProduct.over (2^44)) (funext ex)
 · exact BinaryRows.congr (fun v ↦ sum_suffix a v L)
def fixed (p : Position) (L : List Mark) :=
 IndexProduct.over (owners p) fun i ↦ BinaryRows.total 6 (fun t ↦ launch i t L)
theorem exact_count (p : Position) (L : List Mark) :
  Subsets.accepted p L=fixed p L:=by
 rw [Blocks.total,numerator,fixed]
 exact congrArg (IndexProduct.over (owners p)) (funext fun i ↦ sum_routes i L)
end A156.OneVisit.Rows
end
noncomputable section
namespace A156.G2.ClipBridge.Pop.SharedRows
open A156.Sampling hiding total
open A156.G2.Thinning A156.G2.Consumer A156.C4Gates
open A156.OneVisit A156.OneVisit.Subsets A156.SubsetFold
open A156.G2.ClipBridge.Pop.Weights
open A156.C4 (Owner)
def count (g : Owner) (q : Nat) :=
 compressed (book (rep g)) q (Rows.fixed (rep g))
def paid (g : Owner) (q : Nat) :=
 compressed (book (rep g)) q (fun L ↦
  ClipUnits.units (factor g * unit (rep g)) Frozen.margin (Rows.fixed (rep g) L))
def raw (g : Owner) (q : Nat) :=
 unit (rep g) * (unit (rep g))^q * (count g q : Rat)
def charged (g : Owner) (q : Nat) :=
 ClipUnits.scale (factor g * unit (rep g)) Frozen.margin *
  (unit (rep g))^q * (paid g q : Rat)
theorem mean_eq (g : Owner) (q : Nat) : localMean g q=raw g q:=by
 rw [Subset.raw_eq,Subset.raw,Subsets.directRow,raw,count]
 rw [funext (Rows.exact_count (rep g))]
theorem price_eq (g : Owner) (q : Nat) : localPrice g q=charged g q:=by
 rw [Subset.charged_eq,Subset.charged,Subsets.priceRow,charged,paid]
 have e : fee (rep g) Frozen.margin (factor g)=fun L ↦
   ClipUnits.units (factor g * unit (rep g)) Frozen.margin (Rows.fixed (rep g) L):=by
  funext L
  rw [fee,Rows.exact_count]
 rw [e]
def means : Table:=fun g q ↦ roundUp (raw g q)
def charges : Table:=fun g q ↦ roundUp (charged g q)
def excesses : Table:=fun g q ↦ roundUp (raw g q - raw g 28)
theorem means_eq : means=meanCeil:=by
 funext g q
 simp only [means,meanCeil,mean_eq]
theorem charges_eq : charges=marginCeil:=by
 funext g q
 simp only [charges,marginCeil,price_eq]
theorem excesses_eq : excesses=excessCeil:=by
 funext g q
 simp only [excesses,excessCeil,mean_eq]
def Tests:=Least.Budgets means charges excesses
end A156.G2.ClipBridge.Pop.SharedRows
end
noncomputable section
namespace A156.G2.ClipBridge.Pop.SharedRows
open A156.Sampling hiding total
open A156.Tail hiding row
open A156.G2.Thinning A156.G2.Lift A156.G2.Consumer A156.C4Gates
open A156.G2.ClipBridge.Pop.Weights
open A156.C4 (Owner)
open Candidate.Scheme.A156.ClipMass
def running (g : Owner) (k : Nat) :=
 spanSum (fun q ↦ rate g q * values excesses g q) 29 (k+1)
def boundary (g : Owner) (k : Nat):=rate g k * values means g k
def highRow (g : Owner) (k r : Nat) :=
 dot (coeff g) (excesses g) 29 (k+1-29) + r * (coeff g k * means g k)
theorem representation (g : Owner) (k r : Nat) :
  running g k + (r : Rat) * boundary g k=(highRow g k r : Rat) * plainUnit:=by
 have first : running g k=(dot (coeff g) (excesses g) 29 (k+1-29) : Rat) * plainUnit :=
  dot_eq (coeff g) (excesses g) 29 (k+1-29)
 have last : boundary g k=((coeff g k * means g k : Nat) : Rat) * plainUnit :=
  mul_value _ _
 rw [first,last,highRow,Rat.natCast_add,Rat.natCast_mul r,Rat.add_mul,Rat.mul_assoc]
theorem higher (g : Owner) {k : Nat} (hi : k ≤ 127) :
    ShortTail.explicitSum B1.Y1 g k ≤ running g k:=by
  apply span_le
  intro q lo hq
  apply Weights.product (mass_le g q (by have v : 127 ≤ B1.N := (by decide); omega))
    (Beyond.excess_nn g (by omega)) (rate_nn g q)
  rw [excesses_eq]
  exact excess_rows g q lo (by omega)
theorem edge (g : Owner) {k : Nat} (hi : k ≤ 127) :
    ShortTail.cost B1.Y1 g k ≤ boundary g k:=by
  apply Weights.product (mass_le g k (by have v : 127 ≤ B1.N := (by decide); omega))
    (direct_nonneg (canonical g) k) (rate_nn g k)
  rw [means_eq]
  exact (round_interval (direct_nonneg (canonical g) k)).1
def high (k r : Owner→ Nat) (g : Owner):=highRow g (k g) (r g)
def highTotal (k r : Owner→ Nat):=census (weighted (high k r))
def Accepted (k r : Owner→ Nat) :=
 (highTotal k r : Int) ≤ (Frozen.loss / ownerUnit).floor
theorem floor_iff (k r : Owner→ Nat) :
   Accepted k r ↔ (highTotal k r : Rat) * ownerUnit ≤ Frozen.loss:=by
 have hp : 0 < ownerUnit:=by decide +kernel
 rw [Accepted,Rat.le_floor_iff,Rat.intCast_natCast]
 have e:=Rat.div_mul_cancel (a:=Frozen.loss) (Rat.ne_of_gt hp)
 constructor
 · intro h
   have v:=Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt hp)
   rwa [e] at v
 · intro h
   apply Rat.le_of_mul_le_mul_right _ hp
   rwa [e]
theorem covered (g : Owner) {k r : Nat} (hi : k ≤ 127) :
    ShortTail.cover B1.Y1 g k r ≤ factor g * ((highRow g k r : Rat) * plainUnit):=by
  rw [← representation]
  exact Rat.mul_le_mul_of_nonneg_left
    (rat_add_le_add (higher g hi) (Rat.mul_le_mul_of_nonneg_left (edge g hi)
      Rat.natCast_nonneg)) (factor_nn g)
theorem cover_grid {k r : Owner→ Nat} (range : ∀ g,k g ≤ 127) (h : Accepted k r) :
    full (fun g ↦ ShortTail.cover B1.Y1 g (k g) (r g)) ≤ Frozen.loss:=by
  have total:=(floor_iff _ _).mp h
  rw [highTotal,← census_eq] at total
  apply Rat.le_trans _ total
  apply full_mono
  intro g
  rw [← weighted_eq]
  exact covered g (range g)
end A156.G2.ClipBridge.Pop.SharedRows
end
noncomputable section
namespace A156.G2.ClipBridge.Pop.SharedRows
open A156.G2.Thinning A156.G2.Consumer A156.C4Gates
open A156.G2.ClipBridge.Pop.Weights
open A156.C4 (Owner)
def early : Owner→ Nat
 | .u16=>55
 | .u32=>57
 | .u64=>60
def multiple : Owner→ Nat
 | .u16=>39
 | .u32=>39
 | .u64=>15
theorem fits (g : Owner) : ShortTail.Fits (early g) (multiple g) g:=by
 unfold ShortTail.Fits
 cases g <;> decide +kernel
theorem strict {a b r : Nat} (ha : 0 < a) (h : (r+1)*a ≤ r*b) : a < b:=by
  apply Classical.byContradiction
  intro hb
  have e:=Nat.mul_le_mul_left r (Nat.le_of_not_gt hb)
  rw [Nat.succ_mul] at h
  omega
theorem first (g : Owner) {k r : Nat} (h : ShortTail.Fits k r g) : early g ≤ k:=by
  have p : 0 < B1.N * g.slot:=by cases g <;> decide +kernel
  have u:=h.2
  rw [Nat.mul_assoc,Nat.mul_assoc] at u
  have b:=strict p u
  have last : (early g-46) * (B1.Y1-g.slot) ≤ B1.N * g.slot:=by
    cases g <;> decide +kernel
  apply Classical.byContradiction
  intro he
  have a:=Nat.mul_le_mul_right (B1.Y1-g.slot) (show k+1-46 ≤ early g-46 by omega)
  exact Nat.not_le.mpr b (Nat.le_trans a last)
def Valid (k r : Owner→ Nat) :=
 ∀ g,ShortTail.Fits (k g) (r g) g∧k g ≤ 127
def Low:=meanTotal means ≤ meanAllowance∧marginTotal charges ≤ marginAllowance
theorem low (h : Low) :
  Grid exactMean Frozen.capMean∧Grid exactMargin marginLimit:=by
 rw [Low,means_eq,charges_eq] at h
 exact ⟨mean_grid _ mean_rows h.1,margin_grid _ margin_rows h.2⟩
theorem high_grid {k r : Owner→ Nat} (v : Valid k r) (h : Accepted k r) :
    Grid exactTail Frozen.loss:=by
  apply Rat.le_trans _ (cover_grid (fun g ↦ (v g).2) h)
  apply full_mono
  intro g
  exact ShortTail.bounded (Nat.le_refl _) g (v g).1 (Nat.le_trans (v g).2 (by decide))
theorem by_cut {k r : Owner→ Nat} (v : Valid k r) (lo : Low) (hi : Accepted k r) :
    DirectClipInputsAtFullN frozenBooks B1.Y1 Frozen.loss :=
  clip_from_grid ⟨(low lo).1,(low lo).2,high_grid v hi⟩
theorem earliest (lo : Low) (hi : Accepted early multiple) :
  DirectClipInputsAtFullN frozenBooks B1.Y1 Frozen.loss :=
 by_cut (fun g ↦ ⟨fits g,by cases g <;> decide⟩) lo hi
def Through64:=Accepted (fun _ ↦ 64) ShortTail.multiplier
def Through74:=Accepted (fun _ ↦ 74) (fun _ ↦ 1)
theorem options (lo : Low)
   (hi : Accepted early multiple∨Through64∨Through74) :
   DirectClipInputsAtFullN frozenBooks B1.Y1 Frozen.loss:=by
 rcases hi with h | h | h
 · exact earliest lo h
 · exact by_cut (k:=fun _ ↦ 64) (fun g ↦ ⟨ShortTail.fit64 g,show 64 ≤ 127 by decide⟩) lo h
 · exact by_cut (k:=fun _ ↦ 74) (fun g ↦ ⟨ShortTail.fit74 g,show 74 ≤ 127 by decide⟩) lo h
end A156.G2.ClipBridge.Pop.SharedRows
end
namespace A156.G2.ClipBridge.Pop.SharedRows
open A156.G2.Thinning A156.G2.Consumer A156.C4Gates
open A156.G2.ClipBridge.Pop.Weights
end A156.G2.ClipBridge.Pop.SharedRows
end
section
namespace A156.G2.ClipBridge.Pop.SharedRows
open A156.G2.Consumer A156.G2.Thinning A156.C4Gates
open A156.G2.ClipBridge.Pop.Weights
theorem supplied_mean : First.supply First.raw means=means:=by
 funext g q
 rw [means_eq,First.supply]
 split
 · subst q
   rw [meanCeil,First.mean]
 · rfl
theorem supplied_price : First.supply First.charged charges=charges:=by
 funext g q
 rw [charges_eq,First.supply]
 split
 · subst q
   rw [marginCeil,First.price]
 · rfl
theorem full_counts (lo : Low)
   (hi : Accepted early multiple∨Through64∨Through74) :
   DirectClipInputsAtFullN frozenBooks B1.Y1 Frozen.loss:=by
 have both:=Candidate.Scheme.Evo.Racdf4bb4fb7a37f192c5bbee36c73018ea39b93b40305f66fc13a7143f14940a
 have a : First.Remaining localMean means:=by
   rw [means_eq]
   exact fun g q l h ↦ mean_rows g q (by omega) h
 have b : First.Remaining localPrice charges:=by
   rw [charges_eq]
   exact fun g q l h ↦ margin_rows g q (by omega) h
 have base := both.2 means charges a b (by rw [supplied_mean]; exact lo.1)
   (by rw [supplied_price]; exact lo.2)
 have tail:=Candidate.Scheme.Evo.R4ef639e9afbabb5c01802bb5006b3ba3233621cafe7bf1cc7efa6252f1c68900
 refine ⟨loss_nonneg,mean_from_grid base.1,margin_from_grid base.2,?_⟩
 rcases hi with h | h | h
 · exact tail_from_grid (high_grid (fun g ↦ ⟨fits g,by cases g <;> decide⟩) h)
 · exact tail.2 (Or.inl (cover_grid (k:=fun _ ↦ 64)
     (fun _ ↦ show 64 ≤ 127 by decide) h))
 · exact tail.2 (Or.inr (cover_grid (k:=fun _ ↦ 74)
     (fun _ ↦ show 74 ≤ 127 by decide) h))
end A156.G2.ClipBridge.Pop.SharedRows
end
section
section
namespace A156.G2.ClipBridge.Pop.HighCurve
noncomputable section
open scoped Classical
open A156.Sampling hiding total
open A156.Tail hiding row
open A156.G2.Thinning A156.G2.Lift A156.G2.Consumer A156.C4Gates
open A156.C4 (Owner)
open A156.G2.ClipBridge.Pop.Weights
open Candidate.Scheme.A156.ClipMass
open A156.G2.ClipBridge.Pop
def initial : Owner→ Nat
 | .u16=>4920
 | .u32=>835
 | .u64=>185
def curve (g : Owner) (q : Nat) : Nat :=
 initial g * 2^208 * 7^(q-29) / 5^(q-29) + 1
def expense (g : Owner) : Nat :=
 dot (coeff g) (curve g) 29 36 +
  ShortTail.multiplier g * (coeff g 64 * curve g 64)
def totalFee:=census (weighted expense)
def generous : Rat:=225 / 100000
theorem covered : (totalFee : Rat) * ownerUnit ≤ generous∧generous < Frozen.loss:=by
 constructor <;> decide +kernel
theorem room : (totalFee : Rat) * ownerUnit ≤ Frozen.loss :=
 Rat.le_trans covered.1 (Rat.le_of_lt covered.2)
end
end A156.G2.ClipBridge.Pop.HighCurve
end
section
namespace A156.G2.ClipBridge.Pop.HighCurve
noncomputable section
open scoped Classical
open A156.Sampling hiding total
open A156.Tail hiding row
open A156.G2.Thinning A156.G2.Lift A156.G2.Consumer A156.C4Gates
open A156.C4 (Owner)
open A156.G2.ClipBridge.Pop.Weights
open Candidate.Scheme.A156.ClipMass
open A156.G2.ClipBridge.Pop
def Sufficient (g : Owner) := ∀ q,29 ≤ q→ q ≤ 64→ localMean g q ≤ value (curve g q)
theorem compare {g : Owner} (h : Sufficient g) :
    ShortTail.explicitSum B1.Y1 g 64 ≤
      spanSum (fun q=>rate g q * value (curve g q)) 29 65:=by
  apply span_le
  intro q a b
  have le : q ≤ B1.N+1:=Nat.le_trans (by omega : q ≤ 64) (by decide)
  apply Weights.product (mass_le g q le) (Beyond.excess_nn g (by omega)) (rate_nn _ _)
  have v : 0 ≤ localMean g 28:=direct_nonneg (canonical g) _
  have t:=h q a (by omega)
  grind
theorem last {g : Owner} (h : Sufficient g) :
    ShortTail.cost B1.Y1 g 64 ≤ rate g 64 * value (curve g 64) :=
  Weights.product (mass_le g 64 (by decide)) (direct_nonneg (canonical g) 64)
    (rate_nn _ _) (h 64 (by decide) (by decide))
theorem scaled (g : Owner) :
  spanSum (fun q=>rate g q * value (curve g q)) 29 65 +
   (ShortTail.multiplier g : Rat) * (rate g 64 * value (curve g 64)) =
   (expense g : Rat) * plainUnit:=by
 have first : spanSum (fun q=>rate g q * value (curve g q)) 29 65 =
   (dot (coeff g) (curve g) 29 36 : Rat) * plainUnit :=
  dot_eq (coeff g) (curve g) 29 36
 have fin : rate g 64 * value (curve g 64) =
   (coeff g 64 * curve g 64 : Nat) * plainUnit:=mul_value _ _
 rw [first,fin,expense,Rat.natCast_add,Rat.natCast_mul (ShortTail.multiplier g),
  Rat.add_mul,Rat.mul_assoc]
theorem owner {g : Owner} (h : Sufficient g) :
    ShortTail.at64 B1.Y1 g ≤ (weighted expense g : Rat) * ownerUnit:=by
  rw [← weighted_eq,← scaled]
  exact Rat.mul_le_mul_of_nonneg_left
    (rat_add_le_add (compare h) (Rat.mul_le_mul_of_nonneg_left (last h)
      Rat.natCast_nonneg)) (factor_nn _)
theorem sum (h : ∀ g,Sufficient g) :
  full (ShortTail.at64 B1.Y1) ≤ (totalFee : Rat) * ownerUnit:=by
 rw [totalFee,← census_eq]
 exact full_mono (fun g=>owner (h g))
end
end A156.G2.ClipBridge.Pop.HighCurve
end
section
namespace A156.G2.ClipBridge.Pop.HighCurve
noncomputable section
open scoped Classical
open A156.Sampling hiding total
open A156.Tail hiding row
open A156.G2.Thinning A156.G2.Lift A156.G2.Consumer A156.C4Gates
open A156.C4 (Owner)
open A156.G2.ClipBridge.Pop.Weights
open Candidate.Scheme.A156.ClipMass
open A156.G2.ClipBridge.Pop
def condition (g : Owner) (q : Nat) :=
 localMean g q * ((2^112 * 5^(q-29) : Nat) : Rat) ≤
  ((initial g * 7^(q-29) : Nat) : Rat)
theorem round {x : Rat} {a b c : Nat} (bp : 0 < b) (h : x * ((2^112*b : Nat) : Rat)
    ≤ ((a*c : Nat) : Rat)) : x ≤ value (a * 2^208 * c / b + 1):=by
  have p : 0 < ((b*2^320 : Nat) : Rat) :=
    Rat.natCast_pos.mpr (Nat.mul_pos bp (Nat.two_pow_pos _))
  have e : (2^112 * b) * 2^208=b * 2^320:=by
    rw [Nat.mul_comm (2^112),Nat.mul_assoc,← Nat.pow_add]
  have t:=Rat.mul_le_mul_of_nonneg_right h
    (Rat.natCast_nonneg (a:=2^208))
  rw [Rat.mul_assoc,← Rat.natCast_mul,e,← Rat.natCast_mul,
    show a*c*2^208=a*2^208*c by ac_rfl] at t
  apply Rat.le_of_mul_le_mul_right _ p
  apply Rat.le_trans t
  have v:=Rat.natCast_le_natCast.mpr (Nat.le_of_lt (Nat.lt_mul_div_succ (a*2^208*c) bp))
  apply Rat.le_trans v
  rw [value,Beyond.scale,Rat.natCast_mul,Rat.natCast_mul,
    Rat.mul_comm (b : Rat) ((2^320 : Nat) : Rat),← Rat.mul_assoc,
    Rat.div_mul_cancel (Rat.ne_of_gt (Rat.natCast_pos.mpr (Nat.two_pow_pos _))),
    Rat.mul_comm]
  exact Rat.le_refl
theorem geometric {g : Owner} (a : ∀ q,29 ≤ q→ q ≤ 64→ condition g q) :
    Sufficient g:=fun q l u=>round (Nat.pow_pos (by decide)) (a q l u)
end
end A156.G2.ClipBridge.Pop.HighCurve
end
section
namespace A156.G2.ClipBridge.Pop.HighCurve
noncomputable section
open scoped Classical
open A156.Sampling hiding total
open A156.Tail hiding row
open A156.G2.Thinning A156.G2.Lift A156.G2.Consumer A156.C4Gates
open A156.C4 (Owner)
open A156.G2.ClipBridge.Pop.Weights
open Candidate.Scheme.A156.ClipMass
open A156.G2.ClipBridge.Pop
theorem result :
  (totalFee : Rat) * ownerUnit ≤ generous ∧
  generous < Frozen.loss ∧
  ((∀ g q,29 ≤ q→ q ≤ 64→
   localMean g q * ((2^112 * 5^(q-29) : Nat) : Rat) ≤
    ((initial g * 7^(q-29) : Nat) : Rat))→
   ∀ (y : Target) (E : List Position),E.Nodup→ B1.Y1 ≤ retained E→
    highCharge y E ≤ Frozen.loss) :=
 ⟨covered.1,covered.2,fun h=>ShortTail.field
  (.inl (Rat.le_trans (sum (fun g=>geometric (h g))) room))⟩
end
end A156.G2.ClipBridge.Pop.HighCurve
end
end
section
section
namespace A156.G2.ClipBridge.Pop.Excursion
noncomputable section
open scoped Classical
open A156.Sampling hiding total
open A156.Tail hiding row
open A156.G2.Thinning A156.G2.Lift A156.G2.Consumer A156.C4Gates
open A156.C4 (Owner)
open A156.G2.ClipBridge.Pop.Weights
open Candidate.Scheme.A156.ClipMass
open A156.G2.ClipBridge.Pop
open A156.Partition A156.Geometry A156.Chronology
def Near (x y n : Nat) : Prop :=
 ∃ a b : Nat,x=a % 2053∧y=b % 2053∧a < b + n∧b < a + n
def Opposite (x y : Nat) : Prop :=
 x=(y + 1026) % 2053∨x=(y + 1027) % 2053
variable {x y n s : Nat} {h t : Mark} {i : Nat}
theorem Near.step (p : Near (h.site i) (t.site i) n) :
  Near (h.site (i+1)) (t.site (i+1)) (2*n):=by
 obtain ⟨a,b,ha,hb,v,w⟩:=p
 rw [h.follow,t.follow]
 simp only [normalized,ha,hb,twice_mod]
 exact ⟨_,_,rfl,rfl,by omega,by omega⟩
theorem Near.steps (p : Near (h.site i) (t.site i) n) (k : Nat) :
  Near (h.site (i+k)) (t.site (i+k)) (2^k*n):=by
 induction k with
 | zero=>simpa using p
 | succ k ih =>
  rw [Nat.pow_succ,Nat.mul_comm _ 2,Nat.mul_assoc]
  exact ih.step
theorem Near.exclude (p : Near x y n) (u : n ≤ 1026) : ¬Opposite x y:=by
 obtain ⟨a,b,rfl,rfl,v,w⟩:=p
 rintro (e|e) <;> rw [Nat.mod_add_mod] at e <;> omega
theorem same (p : h.site i=t.site i) :
  Near (h.site i) (t.site i) 1 :=
 ⟨t.site i,t.site i,p.trans (Nat.mod_eq_of_lt (t.bounded i)).symm,
  (Nat.mod_eq_of_lt (t.bounded i)).symm,by omega,by omega⟩
end
end A156.G2.ClipBridge.Pop.Excursion
end
section
namespace A156.G2.ClipBridge.Pop.Excursion
noncomputable section
open scoped Classical
open A156.Sampling hiding total
open A156.Tail hiding row
open A156.G2.Thinning A156.G2.Lift A156.G2.Consumer A156.C4Gates
open A156.C4 (Owner)
open A156.G2.ClipBridge.Pop.Weights
open Candidate.Scheme.A156.ClipMass
open A156.G2.ClipBridge.Pop
open A156.Partition A156.Geometry A156.Chronology
variable {h t : Mark} {i k d : Nat}
theorem delay (p : h.site i=t.site i) (u : k ≤ 10) :
  ¬Opposite (h.site (i+k)) (t.site (i+k)):=by
 apply ((same p).steps k).exclude
 rw [Nat.mul_one]
 exact Nat.le_trans (Nat.pow_le_pow_right (by decide) u) (by decide)
theorem over (p : Opposite (h.site i) (t.site i)) :
   Near (h.site (i+1)) (t.site (i+1)) 3:=by
 rw [h.follow,t.follow]
 rcases p with p|p
 · simp only [normalized,p,twice_mod]
   refine ⟨_,2 * t.site i + (t.path i).val + 2053,rfl,?_,by omega,by omega⟩
   rw [Nat.add_mod_right]
 · simp only [normalized,p,twice_mod]
   refine ⟨_,2 * t.site i + (t.path i).val + 2053,rfl,?_,by omega,by omega⟩
   rw [Nat.add_mod_right]
theorem pause (p : Opposite (h.site i) (t.site i)) (u : 0 < k) (v : k ≤ 9) :
  ¬Opposite (h.site (i+k)) (t.site (i+k)):=by
 obtain ⟨l,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt u)
 rw [show i+l.succ=i+1+l by omega]
 apply ((over p).steps l).exclude
 have g : 2^l ≤ 2^8:=Nat.pow_le_pow_right (by decide) (by omega)
 omega
theorem agree (w : h.owner=t.owner)
  (b : h.leaf.val / 2^(6-d)=t.leaf.val / 2^(6-d)) :
  Near (h.site 0) (t.site 0) (2^(6-d)):=by
 have hu:=Nat.div_add_mod h.leaf.val (2^(6-d))
 have tu:=Nat.div_add_mod t.leaf.val (2^(6-d))
 rw [b] at hu
 have hm:=Nat.mod_lt h.leaf.val (Nat.two_pow_pos (6-d))
 have tm:=Nat.mod_lt t.leaf.val (Nat.two_pow_pos (6-d))
 rw [h.start,t.start,w]
 exact ⟨_,_,rfl,rfl,by omega,by omega⟩
theorem early (w : h.owner=t.owner) (a : d ≤ 6)
   (b : h.leaf.val / 2^(6-d)=t.leaf.val / 2^(6-d)) (v : i ≤ 4+d) :
   ¬Opposite (h.site i) (t.site i):=by
 have p:=(agree w b).steps i
 rw [Nat.zero_add,← Nat.pow_add] at p
 apply p.exclude
 exact Nat.le_trans (Nat.pow_le_pow_right (by decide)
   (show i + (6-d) ≤ 10 by omega)) (by decide)
end
end A156.G2.ClipBridge.Pop.Excursion
end
section
namespace A156.G2.ClipBridge.Pop.Excursion
noncomputable section
open scoped Classical
open A156.Sampling hiding total
open A156.Tail hiding row
open A156.G2.Thinning A156.G2.Lift A156.G2.Consumer A156.C4Gates
open A156.C4 (Owner)
open A156.G2.ClipBridge.Pop.Weights
open Candidate.Scheme.A156.ClipMass
open A156.G2.ClipBridge.Pop
open A156.Partition A156.Geometry A156.Chronology
def parent (x b : Nat):=(x + 1026 + b) % 2053
def incoming (t : Mark) (i : Nat):=parent (t.site i) (t.path i).val
def supplier (t : Mark) (i : Nat):=parent (t.site i) (1 - (t.path i).val)
variable {h t : Mark} {i x y b c : Nat}
theorem single (a : x < 2053) (d : y < 2053) (p : (2*x+b)%2053=(2*y+b)%2053) :
  x=y:=by
 obtain ⟨l,r,g⟩:=Nat.mod_eq_mod_iff.mp p
 have q : (2*x)%2053=(2*y)%2053:=Nat.mod_eq_mod_iff.mpr ⟨l,r,by omega⟩
 have f:=congrArg (fun v : Nat=>1027*v%2053) q
 rw [Nat.mul_mod_mod,Nat.mul_mod_mod,← Nat.mul_assoc,← Nat.mul_assoc] at f
 have g0 (w : Nat) : 1027*2*w%2053=w%2053:=by
  rw [show 1027*2=(2*1027)^1 by decide,cancel]
 rwa [g0,g0,Nat.mod_eq_of_lt a,Nat.mod_eq_of_lt d] at f
theorem eq_parent (a : x < 2053) (d : y < 2053) (u : b < 2) (v : c < 2) :
   (2*x+b)%2053=(2*y+c)%2053 ↔
   x=y∧b=c∨x=parent y c∧b ≠ c:=by
 by_cases z : b=c
 · subst b
   simp only [ne_eq,not_true_eq_false,and_false,or_false,and_true]
   exact ⟨single a d,by rintro rfl; rfl⟩
 have r : (2*parent y c+b)%2053=(2*y+c)%2053:=by
   rw [parent,twice_mod,show 2*(y+1026+c)+b=2*y+c+2053 by omega,Nat.add_mod_right]
 exact ⟨fun e => .inr ⟨single a (Nat.mod_lt _ (by decide)) (e.trans r.symm),z⟩,
   fun e=>by rcases e with ⟨_,f⟩|⟨f,_⟩; exact (z f).elim; rw [f,r]⟩
theorem incoming_ne (t : Mark) (i : Nat) :
   incoming t i ≠ t.site i∧supplier t i ≠ t.site i∧incoming t i ≠ supplier t i:=by
 have z:=t.bounded i
 have a : (t.site i + 1026)%2053 ≠ t.site i:=by omega
 have b : (t.site i + 1027)%2053 ≠ t.site i:=by omega
 have c : (t.site i + 1026)%2053 ≠ (t.site i + 1027)%2053:=by omega
 unfold incoming supplier parent
 have p : (t.path i).val=0∨(t.path i).val=1:=by omega
 rcases p with p|p <;> rw [p]
 · exact ⟨a,b,c⟩
 · exact ⟨b,a,Ne.symm c⟩
theorem sides (h t : Mark) (i : Nat) :
  Opposite (h.site i) (t.site i) ↔
  h.site i=incoming t i∨h.site i=supplier t i:=by
 unfold incoming supplier parent Opposite
 have p : (t.path i).val=0∨(t.path i).val=1:=by omega
 rcases p with p|p <;> rw [p]
 exact or_comm
theorem match_site (h t : Mark) (i : Nat) :
  h.site (i+1)=t.site (i+1) ↔
   h.site i=t.site i∧h.path i=t.path i ∨
   h.site i=incoming t i∧h.path i ≠ t.path i:=by
 rw [h.follow,t.follow]
 exact (eq_parent (h.bounded i) (t.bounded i) (h.path i).isLt (t.path i).isLt).trans
  (by unfold incoming; omega)
theorem ordinary (h t : Mark) (i : Nat) :
  h.site (i+1)=sib t i ↔
   h.site i=t.site i∧h.path i ≠ t.path i ∨
   h.site i=supplier t i∧h.path i=t.path i:=by
 rw [h.follow]
 unfold sib normalized
 rw [eq_parent (h.bounded i) (t.bounded i) (h.path i).isLt (by omega)]
 unfold supplier
 omega
theorem compared (h t : Mark) (i : Nat) :
  sib h i=sib t i ↔
   h.site i=t.site i∧h.path i=t.path i ∨
   h.site i=supplier t i∧h.path i ≠ t.path i:=by
 unfold sib
 rw [eq_parent (h.bounded i) (t.bounded i) (by omega) (by omega)]
 unfold supplier
 omega
end
end A156.G2.ClipBridge.Pop.Excursion
end
section
namespace A156.G2.ClipBridge.Pop.Excursion
noncomputable section
open scoped Classical
open A156.Sampling hiding total
open A156.Tail hiding row
open A156.G2.Thinning A156.G2.Lift A156.G2.Consumer A156.C4Gates
open A156.C4 (Owner)
open A156.G2.ClipBridge.Pop.Weights
open Candidate.Scheme.A156.ClipMass
open A156.G2.ClipBridge.Pop
open A156.Partition A156.Geometry A156.Chronology
variable {q : Nat} {H : Tape q} {t : Mark} {i : Nat}
def leave (H : Tape q) (t : Mark) (i : Nat) :=
 ∃ j,(H j).site i=t.site i∧(H j).path i ≠ t.path i
def wins (H : Tape q) (t : Mark) (i : Nat) :=
 ∃ j,(H j).site i=t.site i∧t.rank i ≤ (H j).rank i
def outside (h t : Mark) (i : Nat) :=
 h.site i=supplier t i∧(h.path i=t.path i∨t.rank i ≤ h.rank i)
theorem ring :
   RingD H t i ↔ leave H t i ∨
     (¬leave H t i∧wins H t i) ∨
     (¬leave H t i ∧ ¬wins H t i ∧ ∃ j,outside (H j) t i):=by
 constructor
 · intro g
   by_cases a : leave H t i
   · exact .inl a
   by_cases b : wins H t i
   · exact .inr (.inl ⟨a,b⟩)
   refine .inr (.inr ⟨a,b,?_⟩)
   rcases g with ⟨j,e⟩|⟨j,e,r⟩
   · rcases (ordinary _ _ _).mp e with p|⟨f,w⟩
     · exact (a ⟨j,p⟩).elim
     · exact ⟨j,f,.inl w⟩
   · rcases (compared _ _ _).mp e with ⟨f,_⟩|⟨f,_⟩
     · exact (b ⟨j,f,r⟩).elim
     · exact ⟨j,f,.inr r⟩
 · rintro (⟨j,p⟩|⟨a,j,f,r⟩|⟨_,_,j,f,w⟩)
   · exact .inl ⟨j,(ordinary _ _ _).mpr (.inl p)⟩
   · have e : (H j).path i=t.path i:=Classical.byContradiction fun e=>a ⟨j,f,e⟩
     exact .inr ⟨j,(compared _ _ _).mpr (.inl ⟨f,e⟩),r⟩
   · by_cases e : (H j).path i=t.path i
     · exact .inl ⟨j,(ordinary _ _ _).mpr (.inr ⟨f,e⟩)⟩
     · exact .inr ⟨j,(compared _ _ _).mpr (.inr ⟨f,e⟩),w.resolve_left e⟩
theorem not_here {h : Mark} (a : outside h t i) :
    h.site i ≠ t.site i∧h.site (i+1) ≠ t.site (i+1):=by
  have r:=incoming_ne t i
  have b : h.site i ≠ t.site i:=a.1 ▸ r.2.1
  refine ⟨b,fun g => ?_⟩
  rcases (match_site h t i).mp g with v|v
  · exact b v.1
  · exact r.2.2 (v.1.symm.trans a.1)
theorem kept (g : ¬leave H t i) (j : Fin q) (p : (H j).site i=t.site i) :
  (H j).site (i+1)=t.site (i+1) :=
 (match_site _ _ _).mpr (.inl ⟨p,Classical.byContradiction fun e=>g ⟨j,p,e⟩⟩)
end
end A156.G2.ClipBridge.Pop.Excursion
end
section
namespace A156.G2.ClipBridge.Pop.Excursion
noncomputable section
open scoped Classical
open A156.Sampling hiding total
open A156.Tail hiding row
open A156.G2.Thinning A156.G2.Lift A156.G2.Consumer A156.C4Gates
open A156.C4 (Owner)
open A156.G2.ClipBridge.Pop.Weights
open Candidate.Scheme.A156.ClipMass
open A156.G2.ClipBridge.Pop
open A156.Partition A156.Geometry A156.Chronology
variable {m n : Nat} {A B : Type}
theorem stacked (hm : 0 < m) (hn : 0 < n) (f : Fin (m*n)→ Rat) :
  (uniform (m*n) (Nat.mul_pos hm hn)).run f =
  (uniform m hm).run (fun i=>(uniform n hn).run (fun j=>f (packPair (i,j)))):=by
 let s:=joint (uniform m hm) (uniform n hn)
 have inj (x y : Fin m × Fin n) (e : packPair x=packPair y) : x=y :=
  (split_pack x).symm.trans ((congrArg splitPair e).trans (split_pack y))
 have onto (v : Fin (m*n)) : ∃ x : Fin m × Fin n,packPair x=v :=
  ⟨splitPair v,pack_split v⟩
 have a (x : Fin m × Fin n) : s.prob (fun y=>y=x)=((m*n : Nat) : Rat)⁻¹ := by
  rcases x with ⟨i,j⟩
  unfold s
  rw [joint_atom,atom,atom,Rat.natCast_mul,Rat.inv_mul_rev,Rat.mul_comm]
 exact (reindex s _ packPair inj onto a f).symm
theorem add_runs (b : Mean B) (l : List A) (f : A→ B→ Rat) :
  A156.C4.ratSum (l.map (fun i=>b.run (f i))) =
  b.run (fun j=>A156.C4.ratSum (l.map (fun i=>f i j))):=by
 induction l with
 | nil=>exact (b.const 0).symm
 | cons i l ih=>simp only [List.map_cons,A156.C4.ratSum,Mean.add,ih]
def Switch (a : Mean A) := ∀ {B : Type} (b : Mean B) (f : A→ B→ Rat),
  a.run (fun i=>b.run (f i))=b.run (fun j=>a.run (fun i=>f i j))
theorem flip_uniform (hm : 0 < m) : Switch (uniform m hm):=by
 intro B b f
 simp only [uniform,Mean.scale,add_runs]
theorem Switch.point (x : A) : Switch (Mean.point x):=by
 intro B b f
 rfl
theorem Switch.bind {a : Mean A} {k : A→ Mean B} (h : Switch a) (g : ∀ i,Switch (k i)) :
    Switch (a.bind k):=by
  intro C c f
  simp only [Mean.bind]
  refine Eq.trans (a.cong fun i=>g i c f) ?_
  exact h c (fun i j=>(k i).run (fun v=>f v j))
theorem Switch.iid {a : Mean A} (h : Switch a) (q : Nat) : Switch (a.iid q):=by
  induction q with
  | zero=>exact Switch.point _
  | succ q ih =>
    simp only [Mean.iid]
    exact h.bind fun i=>ih.bind fun _=>Switch.point _
end
end A156.G2.ClipBridge.Pop.Excursion
end
section
namespace A156.G2.ClipBridge.Pop.Excursion
noncomputable section
open scoped Classical
open A156.Sampling hiding total
open A156.Tail hiding row
open A156.G2.Thinning A156.G2.Lift A156.G2.Consumer A156.C4Gates
open A156.C4 (Owner)
open A156.G2.ClipBridge.Pop.Weights
open Candidate.Scheme.A156.ClipMass
open A156.G2.ClipBridge.Pop
open A156.Partition A156.Geometry A156.Chronology
theorem ownPos (p : Position) : 0 < owners p :=
 Nat.pos_of_mul_pos_right (b:=2^44*(9306*(52^12*78))) (OneVisit.nonzero p).1
abbrev Path (p : Position):=Fin (owners p) × Fin (2^44)
abbrev Ink:=Fin 9306 × Fin (52^12) × Fin 78
def traces (p : Position):=joint (uniform (owners p) (ownPos p))
 (uniform (2^44) (Nat.two_pow_pos 44))
def paints := joint (uniform 9306 (by decide))
  (joint (uniform (52^12) (by decide)) (uniform 78 (by decide)))
def write (p : Position) (x : Path p) (w : Ink) :=
 OneVisit.observed (atPos p (x.1,x.2,w))
theorem path_ink (y : Target) (p : Position) (f : Mark→ Rat) :
   (law frozenBooks y p).run f =
     (traces p).run fun x=>paints.run fun w=>f (write p x w):=by
 rw [OneVisit.run]
 refine (stacked (ownPos p) (show 0 < 2^44*(9306*(52^12*78)) by decide)
   (fun i=>f (OneVisit.value p i))).trans ?_
 apply (uniform _ (ownPos p)).cong
 intro owner
 rw [stacked (Nat.two_pow_pos 44) (by decide)]
 apply (uniform _ (Nat.two_pow_pos 44)).cong
 intro bits
 rw [stacked (show 0 < 9306 by decide) (by decide)]
 apply (uniform 9306 (by decide)).cong
 intro root
 rw [stacked (show 0 < 52^12 by decide) (by decide)]
 simp only [OneVisit.value,OneVisit.listing,together,split_pack]
 rfl
theorem Switch.joint {A B : Type} {a : Mean A} {b : Mean B} (h : Switch a) (g : Switch b) :
    Switch (A156.Tail.joint a b) :=
  h.bind fun _=>g.bind fun _=>Switch.point _
theorem flip_traces (p : Position) : Switch (traces p) :=
 Switch.joint (flip_uniform _) (flip_uniform _)
theorem flip_paints : Switch paints :=
 Switch.joint (flip_uniform _) (Switch.joint (flip_uniform _) (flip_uniform _))
theorem law_split (y : Target) (p : Position) :
  law frozenBooks y p=(traces p).bind (fun x =>
   paints.bind fun w=>Mean.point (write p x w)):=by
 have ext (a b : Mean Mark) (e : ∀ f,a.run f=b.run f) : a=b:=by
  cases a
  cases b
  simp only [Mean.mk.injEq]
  exact funext e
 exact ext _ _ (path_ink y p)
end
end A156.G2.ClipBridge.Pop.Excursion
end
section
namespace A156.G2.ClipBridge.Pop.Excursion
noncomputable section
open scoped Classical
open A156.Sampling hiding total
open A156.Tail hiding row
open A156.G2.Thinning A156.G2.Lift A156.G2.Consumer A156.C4Gates
open A156.C4 (Owner)
open A156.G2.ClipBridge.Pop.Weights
open Candidate.Scheme.A156.ClipMass
open A156.G2.ClipBridge.Pop
open A156.Partition A156.Geometry A156.Chronology
variable {A B C : Type} {m n q : Nat}
def mix (a : Mean A) (b : Mean B) (f : A→ B→ C) : Mean C :=
 a.bind fun i=>b.bind fun j=>Mean.point (f i j)
def applyAt (f : A→ B→ C) (x : Fin n→ A) (y : Fin n→ B) : Fin n→ C :=
 fun j=>f (x j) (y j)
theorem batch (a : Mean A) (b : Mean B) (h : Switch b) (f : A→ B→ C)
  (n : Nat) (g : (Fin n→ C)→ Rat) :
  ((mix a b f).iid n).run g =
  (a.iid n).run fun x=>(b.iid n).run fun y=>g (applyAt f x y):=by
 induction n with
 | zero =>
  simp only [Mean.iid,Mean.point]
  apply congrArg g
  funext j
  exact Fin.elim0 j
 | succ n ih =>
  simp only [Mean.iid,Mean.bind,Mean.point,mix]
  apply a.cong
  intro i
  let G:=fun j=>fun z : Fin n→ C=>g (Fin.cases (f i j) z)
  refine (b.cong (fun j=>ih (G j))).trans ?_
  rw [h (a.iid n)]
  apply (a.iid n).cong
  intro x
  apply b.cong
  intro j
  apply (b.iid n).cong
  intro y
  apply congrArg g
  funext k
  cases k using Fin.cases <;> simp only [applyAt,Fin.cases_zero,Fin.cases_succ]
def approves (H : Fin (q+1)→ Mark) :=
 Direct (fun j : Fin q=>H j.succ) (H 0)
theorem as_family (a : Mean Mark) (q : Nat) :
  direct a q=(a.iid (q+1)).prob approves:=by
 simp only [direct,Tail.sample,joint,Mean.iid,Mean.bind,Mean.point,Mean.prob,
  approves,Fin.cases_zero,Fin.cases_succ]
theorem all_marks (g : Owner) (q : Nat) :
  localMean g q=((traces (rep g)).iid (q+1)).run fun x =>
   (paints.iid (q+1)).prob fun y=>approves (applyAt (write (rep g)) x y):=by
 rw [localMean,as_family,canonical,law_split]
 exact batch _ _ flip_paints (write (rep g)) _ (fun H=>ind (approves H))
end
end A156.G2.ClipBridge.Pop.Excursion
end
end
section
section
namespace A156.G2.ClipBridge.Pop.Excursion
noncomputable section
open scoped Classical
open A156.Sampling hiding total
open A156.Tail hiding row
open A156.G2.Thinning A156.G2.Lift A156.G2.Consumer A156.C4Gates
open A156.C4 (Owner)
open A156.G2.ClipBridge.Pop.Weights
open Candidate.Scheme.A156.ClipMass
open A156.G2.ClipBridge.Pop
open A156.Partition A156.Geometry A156.Chronology
variable {m n : Nat}
def pile (owner : Nat) : (k : Nat)→ (Fin k→ Fin 2)→ Nat
 | 0,_=>owner
 | k+1,f=>2 * pile owner k (fun j=>f j.castSucc) + (f (Fin.last k)).val
theorem pile_lt (x : Fin m) (n : Nat) (f : Fin n→ Fin 2) :
  pile x.val n f < m * 2^n:=by
 induction n with
 | zero=>simpa only [pile,Nat.pow_zero,Nat.mul_one] using x.isLt
 | succ n ih =>
  rw [pile,Nat.pow_succ,← Nat.mul_assoc]
  have e:=ih (fun j=>f j.castSucc)
  omega
theorem pile_inj {x y : Nat} {f g : Fin n→ Fin 2}
    (e : pile x n f=pile y n g) : x=y∧f=g:=by
  induction n with
  | zero =>
    exact ⟨e,funext fun j=>Fin.elim0 j⟩
  | succ n ih =>
    rw [pile,pile] at e
    have p : pile x n (fun j=>f j.castSucc)=pile y n (fun j=>g j.castSucc):=by
      omega
    obtain ⟨a,b⟩:=ih p
    refine ⟨a,?_⟩
    funext i
    cases i using Fin.lastCases with
    | last=>omega
    | cast j=>exact congrFun b j
theorem pile_onto {z : Nat} (e : z < m * 2^n) :
    ∃ x : Fin m,∃ f : Fin n→ Fin 2,pile x.val n f=z:=by
  induction n generalizing z with
  | zero =>
    rw [Nat.pow_zero,Nat.mul_one] at e
    exact ⟨⟨z,e⟩,fun i=>Fin.elim0 i,rfl⟩
  | succ n ih =>
    rw [Nat.pow_succ,← Nat.mul_assoc] at e
    obtain ⟨x,f,s⟩:=ih (z:=z/2) (by omega)
    let b : Fin 2:=⟨z%2,by omega⟩
    refine ⟨x,Fin.lastCases b f,?_⟩
    simp only [pile,Fin.lastCases_castSucc,Fin.lastCases_last,s,b]
    exact Nat.div_add_mod z 2
def number (x : Fin m × Fin (2^n)) : Fin (m*2^n) :=
 ⟨pile x.1.val n (digit (by decide) x.2),pile_lt x.1 _ _⟩
theorem read_number (x y : Fin m × Fin (2^n)) (h : number x=number y) : x=y:=by
 have e:=pile_inj (n:=n) (x:=x.1.val) (y:=y.1.val)
  (f:=digit (by decide) x.2) (g:=digit (by decide) y.2) (congrArg Fin.val h)
 exact Prod.ext (Fin.ext e.1) (by
  have g:=congrArg (Sampling.rank n) e.2
  rwa [rank_digits,rank_digits] at g)
theorem full_number (z : Fin (m*2^n)) : ∃ x : Fin m × Fin (2^n),number x=z:=by
 obtain ⟨x,f,s⟩:=pile_onto (m:=m) (n:=n) z.isLt
 refine ⟨(x,Sampling.rank n f),Fin.ext ?_⟩
 simp only [number,digits_rank,s]
end
end A156.G2.ClipBridge.Pop.Excursion
end
section
namespace A156.G2.ClipBridge.Pop.Excursion
noncomputable section
open scoped Classical
open A156.Sampling hiding total
open A156.Tail hiding row
open A156.G2.Thinning A156.G2.Lift A156.G2.Consumer A156.C4Gates
open A156.C4 (Owner)
open A156.G2.ClipBridge.Pop.Weights
open Candidate.Scheme.A156.ClipMass
open A156.G2.ClipBridge.Pop
open A156.Partition A156.Geometry A156.Chronology
open A156.Accepted
variable {p : Position} {i j : Nat}
def cap (p : Position) (i : Nat):=owners p * 2^(6+i)
theorem cap_pos (p : Position) (i : Nat) : 0 < cap p i :=
 Nat.mul_pos (ownPos p) (Nat.two_pow_pos _)
def ordinal (x : Path p) : Fin (cap p 38):=number (n:=44) x
def rawAt (z i : Nat):=z / 2^(38-i)
theorem numbered (p : Position) (f : Fin (cap p 38)→ Rat) :
  (traces p).run (fun x=>f (ordinal x)) =
   (uniform (cap p 38) (cap_pos _ _)).run f:=by
 refine reindex (traces p) _ ordinal (read_number (n:=44)) (full_number (n:=44)) ?_ f
 rintro ⟨x,y⟩
 rw [traces,joint_atom,atom,atom,cap,Rat.natCast_mul,Rat.inv_mul_rev,Rat.mul_comm]
theorem walk_pile (d : Draw) (e : i ≤ 44) :
  walk d i=pile d.owner.val i (fun j=>routeBit d j.val):=by
 induction i with
 | zero=>rfl
 | succ i ih =>
  rw [walk,pile,ih (by omega)]
  rfl
theorem walk_prefix (d : Draw) (i j : Nat) : walk d (i+j) / 2^j=walk d i:=by
 induction j with
 | zero=>simp
 | succ j ih =>
  rw [Nat.add_succ,walk,Nat.pow_succ',← Nat.div_div_eq_div_mul]
  rw [show (2*walk d (i+j) + (routeBit d (i+j)).val)/2=walk d (i+j) by omega,ih]
def draw (x : Path p) (w : Ink):=atPos p (x.1,x.2,w)
theorem walk_ordinal (x : Path p) (w : Ink) :
  walk (draw x w) 44=(ordinal x).val:=by
 rw [walk_pile _ (by decide)]
 change pile x.1.val 44 (fun j=>routeBit (draw x w) j.val) =
  pile x.1.val 44 (digit (by decide) x.2)
 apply congrArg _
 funext j
 rw [routeBit,dif_pos j.isLt]
 rfl
theorem read_walk (x : Path p) (w : Ink) (v : i ≤ 38) :
  walk (draw x w) (6+i)=rawAt (ordinal x).val i:=by
 have k:=walk_prefix (draw x w) (6+i) (38-i)
 rw [show 6+i+(38-i)=44 by omega,walk_ordinal] at k
 exact k.symm
theorem read_site (x : Path p) (w : Ink) (v : i ≤ 38) :
   (write p x w).site i=rawAt (ordinal x).val i % 2053 :=
 congrArg (· % 2053) (read_walk x w v)
theorem read_bit (x : Path p) (w : Ink) (v : i < 38) :
  ((write p x w).path i).val=rawAt (ordinal x).val (i+1) % 2:=by
 rw [← read_walk x w (show i+1 ≤ 38 by omega),Nat.add_succ,walk]
 change (routeBit (draw x w) (6+i)).val=_
 omega
end
end A156.G2.ClipBridge.Pop.Excursion
end
section
namespace A156.G2.ClipBridge.Pop.Excursion
noncomputable section
open scoped Classical
open A156.Sampling hiding total
open A156.Tail hiding row
open A156.G2.Thinning A156.G2.Lift A156.G2.Consumer A156.C4Gates
open A156.C4 (Owner)
open A156.G2.ClipBridge.Pop.Weights
open Candidate.Scheme.A156.ClipMass
open A156.G2.ClipBridge.Pop
open A156.Partition A156.Geometry A156.Chronology
variable {m n k : Nat}
def numbers (n : Nat) (h : 0 < n) : Mean Nat :=
 (uniform n h).bind fun i=>Mean.point i.val
theorem block (hm : 0 < m) (hn : 0 < n) (e : k=m*n) (hk : 0 < k)
  (f : Nat→ Rat) :
  (numbers k hk).run f =
   (uniform n hn).run (fun i =>
    (uniform m hm).run (fun j=>f (j.val+m*i.val))):=by
 subst k
 refine (stacked hm hn (fun x=>f x.val)).trans ?_
 exact flip_uniform hm (uniform n hn) (fun j i=>f (j.val+m*i.val))
def unit (n : Nat):=(n : Rat)⁻¹
theorem unit_pos (hn : 0 < n) : 0 < unit n :=
 Rat.inv_pos.mpr (Rat.natCast_pos.mpr hn)
theorem one_value (hn : 0 < n) (P : Fin n→ Prop)
   (h : ∀ x y,P x→ P y→ x=y) : (uniform n hn).prob P ≤ unit n:=by
 by_cases p : ∃ x,P x
 · obtain ⟨x,a⟩:=p
   have u:=(uniform n hn).weak (P:=P) (Q:=fun y=>y=x) (fun y b=>h y x b a)
   rwa [atom hn x] at u
 · rw [Mean.empty _ P (fun x a=>p ⟨x,a⟩)]
   exact Rat.le_of_lt (unit_pos hn)
theorem short (hn : 0 < n) (a y : Nat) (z : n ≤ 2053) :
  (uniform n hn).prob (fun i=>(i.val + a) % 2053=y) ≤ unit n:=by
 apply one_value
 intro i j p q
 obtain ⟨l,r,s⟩:=Nat.mod_eq_mod_iff.mp (p.trans q.symm)
 omega
def hitFee (n : Nat):=unit (2^(min n 11))
theorem hitFee_pos (n : Nat) : 0 < hitFee n:=unit_pos (Nat.two_pow_pos _)
theorem long (n a y : Nat) :
  (numbers (2^n) (Nat.two_pow_pos _)).prob (fun i=>(i+a)%2053=y) ≤ hitFee n:=by
 have e : 2^n=2^(min n 11) * 2^(n-min n 11):=by
  rw [← Nat.pow_add,Nat.add_sub_of_le (Nat.min_le_left n 11)]
 rw [Mean.prob,block (Nat.two_pow_pos _) (Nat.two_pow_pos _) e]
 apply Mean.upper
 intro i
 simp only [Nat.add_assoc]
 have h:=Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.min_le_right n 11)
 exact short (Nat.two_pow_pos _) _ _ (Nat.le_trans h (by decide))
end
end A156.G2.ClipBridge.Pop.Excursion
end
section
namespace A156.G2.ClipBridge.Pop.Excursion
noncomputable section
open scoped Classical
open A156.Sampling hiding total
open A156.Tail hiding row
open A156.G2.Thinning A156.G2.Lift A156.G2.Consumer A156.C4Gates
open A156.C4 (Owner)
open A156.G2.ClipBridge.Pop.Weights
open Candidate.Scheme.A156.ClipMass
open A156.G2.ClipBridge.Pop
open A156.Partition A156.Geometry A156.Chronology
variable {m n k N : Nat} {P Q : Nat→ Prop} {r : Rat}
def Known (n : Nat) (P : Nat→ Prop) :=
 ∀ x y : Nat,x / 2^n=y / 2^n→ (P x ↔ P y)
theorem Known.shorter (h : Known n P) (z : m ≤ n) : Known m P:=by
 intro x y f
 apply h
 have e : 2^n=2^m * 2^(n-m):=by
  rw [← Nat.pow_add,Nat.add_sub_of_le z]
 rw [e,← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul,f]
theorem Known.both (h : Known n P) (g : Known n Q) : Known n (fun x=>P x∧Q x) :=
 fun x y e=>and_congr (h x y e) (g x y e)
theorem Known.copy (h : Known n P) (x : Fin (2^n)) (i : Nat) :
  P (x.val + 2^n*i) ↔ P (2^n*i) :=
 h _ _ (by rw [takeHigh x.isLt,Nat.mul_div_cancel_left _ (Nat.two_pow_pos n)])
def examine (n : Nat) (F : Nat→ Prop) : Nat→ Prop:=fun x=>F (x / 2^n)
theorem known_check (n : Nat) (F : Nat→ Prop) : Known n (examine n F) :=
 fun _ _ e=>iff_of_eq (congrArg F e)
theorem drop (u : 0 < N) (v : 0 < m) (t : N=2^n*m) (h : Known n P) :
  (numbers N u).prob P=(uniform m v).run (fun i=>ind (P (2^n*i.val))):=by
 rw [Mean.prob,block (Nat.two_pow_pos _) v t]
 apply Mean.cong
 intro i
 simp only [h.copy,Mean.const]
theorem align (n k i j : Nat) :
  2^n * (j + 2^k*i)=2^n*j + 2^(n+k)*i:=by
 rw [Nat.mul_add,Nat.pow_add,Nat.mul_assoc]
theorem forget (h : Known (n+k) P) (i : Nat) (j : Fin (2^k)) :
  P (2^n * (j.val + 2^k*i)) ↔ P (2^(n+k)*i):=by
 have b : 2^n * j.val < 2^(n+k):=by
  rw [Nat.pow_add]
  exact Nat.mul_lt_mul_of_pos_left j.isLt (Nat.two_pow_pos _)
 rw [align]
 exact h.copy ⟨_,b⟩ i
end
end A156.G2.ClipBridge.Pop.Excursion
end
section
namespace A156.G2.ClipBridge.Pop.Excursion
noncomputable section
open scoped Classical
open A156.Sampling hiding total
open A156.Tail hiding row
open A156.G2.Thinning A156.G2.Lift A156.G2.Consumer A156.C4Gates
open A156.C4 (Owner)
open A156.G2.ClipBridge.Pop.Weights
open Candidate.Scheme.A156.ClipMass
open A156.G2.ClipBridge.Pop
open A156.Partition A156.Geometry A156.Chronology
variable {m n k N : Nat} {P Q : Nat→ Prop} {r : Rat}
theorem window_bound (u : 0 < N) (v : 0 < m) (t : N=2^(n+k)*m)
   (h : Known (n+k) P) (F : Nat→ Prop)
   (b : ∀ i : Fin m,P (2^(n+k)*i.val)→
     (uniform (2^k) (Nat.two_pow_pos _)).prob (fun j=>F (j.val + 2^k*i.val)) ≤ r) :
   (numbers N u).prob (fun z=>P z∧examine n F z) ≤ (numbers N u).prob P*r:=by
 have e : N=2^n * (2^k*m):=by rw [t,Nat.pow_add,Nat.mul_assoc]
 have q:=(h.shorter (Nat.le_add_right n k)).both (known_check n F)
 rw [drop u (Nat.mul_pos (Nat.two_pow_pos _) v) e q,drop u v t h,← Mean.right]
 change (numbers (2^k*m) (Nat.mul_pos (Nat.two_pow_pos k) v)).run
   (fun x=>ind (P (2^n*x)∧examine n F (2^n*x))) ≤ _
 rw [block (Nat.two_pow_pos _) v rfl]
 apply Mean.mono
 intro i
 have s (j : Fin (2^k)) :
     ind (P (2^n*(j.val+2^k*i.val))∧examine n F (2^n*(j.val+2^k*i.val))) =
       ind (P (2^(n+k)*i.val)) * ind (F (j.val+2^k*i.val)):=by
   rw [forget h,examine,Nat.mul_div_cancel_left _ (Nat.two_pow_pos _),ind_and]
 simp only [s,Mean.scale]
 by_cases w : P (2^(n+k)*i.val)
 · simp only [ind,if_pos w,Rat.one_mul]
   exact b i w
 · simp only [ind,if_neg w,Rat.zero_mul,Rat.le_refl]
theorem fixed_site (u : 0 < N) (v : 0 < m) (t : N=2^(n+k)*m)
  (h : Known (n+k) P) (y : Nat) :
  (numbers N u).prob (fun z=>P z∧z/2^n%2053=y) ≤
   (numbers N u).prob P * hitFee k :=
 window_bound u v t h (fun a=>a%2053=y) (fun i _=>long k (2^k*i.val) y)
theorem fixed_bit (u : 0 < N) (v : 0 < m) (t : N=2^(n+1)*m)
  (h : Known (n+1) P) (y : Nat) :
  (numbers N u).prob (fun z=>P z∧z/2^n%2=y) ≤
   (numbers N u).prob P * unit 2:=by
 apply window_bound u v t h (fun a=>a%2=y)
 intro i _
 apply one_value
 intro x z a b
 rw [takeLow x.isLt] at a
 rw [takeLow z.isLt] at b
 exact Fin.ext (a.trans b.symm)
end
end A156.G2.ClipBridge.Pop.Excursion
end
section
namespace A156.G2.ClipBridge.Pop.Excursion
noncomputable section
open scoped Classical
open A156.Sampling hiding total
open A156.Tail hiding row
open A156.G2.Thinning A156.G2.Lift A156.G2.Consumer A156.C4Gates
open A156.C4 (Owner)
open A156.G2.ClipBridge.Pop.Weights
open Candidate.Scheme.A156.ClipMass
open A156.G2.ClipBridge.Pop
open A156.Partition A156.Geometry A156.Chronology
variable {p : Position} {m n i : Nat} {P Q : Path p→ Prop}
def Seen (k : Nat) (P : Path p→ Prop) :=
 ∃ E : Nat→ Prop,Known k E ∧ ∀ x,P x ↔ E (ordinal x).val
theorem Seen.all (p : Position) (k : Nat) : Seen k (p:=p) (fun _=>True) :=
 ⟨fun _=>True,fun _ _ _=>Iff.rfl,fun _=>Iff.rfl⟩
theorem Seen.more (h : Seen n P) (u : m ≤ n) : Seen m P:=by
 obtain ⟨E,a,b⟩:=h
 exact ⟨E,a.shorter u,b⟩
theorem Seen.and (h : Seen n P) (v : Seen n Q) : Seen n (fun x=>P x∧Q x):=by
 obtain ⟨E,a,b⟩:=h
 obtain ⟨F,c,d⟩:=v
 exact ⟨_,a.both c,fun x=>and_congr (b x) (d x)⟩
theorem price (E : Nat→ Prop) (b : ∀ x,P x ↔ E (ordinal x).val) :
  (traces p).prob P=(numbers (cap p 38) (cap_pos _ _)).prob E:=by
 refine ((traces p).cong (f:=fun x=>ind (P x))
  (g:=fun x=>ind (E (ordinal x).val)) (fun x=>congrArg ind (propext (b x)))).trans ?_
 exact numbered p (fun i=>ind (E i.val))
theorem prefix_mass (v : 0 < m) (t : cap p 38=2^n*m) (s : Nat)
   (b : ∀ x,P x ↔ (ordinal x).val / 2^n=s) : (traces p).prob P ≤ unit m:=by
 rw [price (examine n (· = s)) b,drop _ v t (known_check n _)]
 refine Rat.le_trans (Rat.le_refl (a:=(uniform m v).prob
   (fun j=>examine n (· = s) (2^n*j.val)))) ?_
 apply one_value
 intro x y a c
 simp only [examine,Nat.mul_div_cancel_left _ (Nat.two_pow_pos n)] at a c
 exact Fin.ext (a.trans c.symm)
def cursor (x : Path p):=write p x (0,0,0)
def atSite (i y : Nat) (x : Path p):=(cursor x).site i=y
def atBit (i : Nat) (b : Fin 2) (x : Path p):=(cursor x).path i=b
theorem same_route (x : Path p) (w : Ink) :
   (write p x w).owner=(cursor x).owner∧(write p x w).leaf=(cursor x).leaf ∧
   (write p x w).site=(cursor x).site∧(write p x w).path=(cursor x).path:=by
 refine ⟨rfl,rfl,?_,rfl⟩
 funext j
 change A156.Accepted.walk (draw x w) (6+j)%2053 =
   A156.Accepted.walk (draw x (0,0,0)) (6+j)%2053
 exact congrArg (·%2053) (by
   generalize 6+j=k
   induction k with
   | zero=>rfl
   | succ k ih=>rw [A156.Accepted.walk,A156.Accepted.walk,ih]; rfl)
end
end A156.G2.ClipBridge.Pop.Excursion
end
section
namespace A156.G2.ClipBridge.Pop.Excursion
noncomputable section
open scoped Classical
open A156.Sampling hiding total
open A156.Tail hiding row
open A156.G2.Thinning A156.G2.Lift A156.G2.Consumer A156.C4Gates
open A156.C4 (Owner)
open A156.G2.ClipBridge.Pop.Weights
open Candidate.Scheme.A156.ClipMass
open A156.G2.ClipBridge.Pop
open A156.Partition A156.Geometry A156.Chronology
variable {p : Position} {k i j m : Nat} {P : Path p→ Prop}
theorem site_iff (v : i ≤ 38) (y : Nat) (x : Path p) :
  atSite i y x ↔ (ordinal x).val / 2^(38-i) % 2053=y:=by
 rw [atSite,cursor,read_site x _ v,rawAt]
theorem bit_iff (v : i < 38) (b : Fin 2) (x : Path p) :
  atBit i b x ↔ (ordinal x).val / 2^(37-i) % 2=b.val:=by
 rw [atBit,← Fin.val_inj,cursor,read_bit x _ v,rawAt,show 38-(i+1)=37-i by omega]
theorem seen_site (p : Position) (v : i ≤ 38) (y : Nat) :
  Seen (38-i) (p:=p) (atSite i y) :=
 ⟨_,known_check (38-i) (fun a=>a%2053=y),site_iff v y⟩
theorem seen_bit (p : Position) (v : i < 38) (b : Fin 2) :
  Seen (37-i) (p:=p) (atBit i b) :=
 ⟨_,known_check (37-i) (fun a=>a%2=b.val),bit_iff v b⟩
theorem observed_site (v : i ≤ 38) (u : 0 < m) (t : cap p 38=2^(38-i+k)*m)
  (h : Seen (38-i+k) P) (y : Nat) :
  (traces p).prob (fun x=>P x∧atSite i y x) ≤ (traces p).prob P * hitFee k:=by
 obtain ⟨E,a,b⟩:=h
 rw [price (fun z=>E z∧z / 2^(38-i) % 2053=y)
  (fun x=>and_congr (b x) (site_iff v y x)),price _ b]
 exact fixed_site _ u t a y
theorem cap_split (p : Position) (w : j ≤ 38) : cap p 38=2^(38-j)*cap p j:=by
 rw [cap,cap,Nat.mul_comm _ (owners p * _),Nat.mul_assoc,← Nat.pow_add]
 rw [show 6+j+(38-j)=6+38 by omega]
theorem next_site (v : i ≤ 38) (w : j ≤ i) (h : Seen (38-j) P) (y : Nat) :
   (traces p).prob (fun x=>P x∧atSite i y x) ≤
     (traces p).prob P * hitFee (i-j):=by
 have e : 38-i+(i-j)=38-j:=by omega
 exact observed_site v (cap_pos p j) (by rw [e,cap_split p (show j ≤ 38 by omega)])
   (by rw [e]; exact h) y
theorem next_bit (v : i < 38) (h : Seen (38-i) P) (z : Fin 2) :
  (traces p).prob (fun x=>P x∧atBit i z x) ≤ (traces p).prob P * unit 2:=by
 obtain ⟨E,a,b⟩:=h
 rw [price (fun y=>E y∧y / 2^(37-i) % 2=z.val)
  (fun x=>and_congr (b x) (bit_iff v z x)),price _ b]
 exact fixed_bit _ (cap_pos p i) (n:=37-i)
  (by rw [show 37-i+1=38-i by omega,cap_split p (show i ≤ 38 by omega)])
  (by rw [show 37-i+1=38-i by omega]; exact a) _
end
end A156.G2.ClipBridge.Pop.Excursion
end
section
namespace A156.G2.ClipBridge.Pop.Excursion
noncomputable section
open scoped Classical
open A156.Sampling hiding total
open A156.Tail hiding row
open A156.G2.Thinning A156.G2.Lift A156.G2.Consumer A156.C4Gates
open A156.C4 (Owner)
open A156.G2.ClipBridge.Pop.Weights
open Candidate.Scheme.A156.ClipMass
open A156.G2.ClipBridge.Pop
open A156.Partition A156.Geometry A156.Chronology
open A156.Accepted
variable {p : Position} {d i : Nat} {h t : Mark}
def start (t : Mark):=64*t.owner + t.leaf.val
def shared (d : Nat) (h t : Mark):=h.owner=t.owner ∧
 h.leaf.val / 2^(6-d)=t.leaf.val / 2^(6-d)
theorem read_owner (h : Mark) : start h / 64=h.owner:=by
 rw [start,Nat.mul_add_div (by decide : 0 < 64),Nat.div_eq_of_lt h.leaf.isLt,Nat.add_zero]
theorem same_prefix (a : d ≤ 6) :
   shared d h t ↔ start h / 2^(6-d)=start t / 2^(6-d):=by
 have u : 2^(6-d)*2^d=64:=by
   rw [← Nat.pow_add,Nat.sub_add_cancel a]
 have v (z : Mark) : start z / 2^(6-d) =
     2^d*z.owner + z.leaf.val / 2^(6-d):=by
   rw [start,show 64*z.owner = 2^(6-d)*(2^d*z.owner) by rw [← Nat.mul_assoc,u],
     Nat.mul_add_div (Nat.two_pow_pos _)]
 constructor
 · rintro ⟨e,r⟩
   rw [v,v,e,r]
 · intro e
   have c:=congrArg (· / 2^d) e
   simp only [Nat.div_div_eq_div_mul,u,read_owner] at c
   rw [v,v,c] at e
   exact ⟨c,Nat.add_left_cancel e⟩
theorem start_raw (x : Path p) : start (cursor x)=(ordinal x).val / 2^38:=by
 have u:=read_walk x (0,0,0) (show 0 ≤ 38 by decide)
 rw [Nat.add_zero,at_root] at u
 exact u
def rootEvent (t : Mark) (d : Nat) (x : Path p):=shared d (cursor x) t
theorem root_iff (t : Mark) (a : d ≤ 6) (x : Path p) :
  rootEvent t d x ↔ (ordinal x).val / 2^(44-d)=start t / 2^(6-d):=by
 rw [rootEvent,same_prefix a,start_raw,Nat.div_div_eq_div_mul,← Nat.pow_add,
  show 38 + (6-d)=44-d by omega]
theorem known_root (p : Position) (t : Mark) (a : d ≤ 6) :
   Seen (44-d) (p:=p) (rootEvent t d) :=
 ⟨_,known_check (44-d) (· = start t / 2^(6-d)),root_iff t a⟩
theorem prefix_cap (p : Position) (a : d ≤ 6) :
  cap p 38=2^(44-d)*(owners p * 2^d):=by
 rw [cap,Nat.mul_comm _ (owners p * _),Nat.mul_assoc,← Nat.pow_add]
 rw [show d + (44-d)=6+38 by omega]
theorem prefix_price (p : Position) (t : Mark) (a : d ≤ 6) :
  (traces p).prob (rootEvent t d) ≤ unit (owners p * 2^d) :=
 prefix_mass (Nat.mul_pos (ownPos p) (Nat.two_pow_pos d))
  (prefix_cap p a) _ (root_iff t a)
end
end A156.G2.ClipBridge.Pop.Excursion
end
section
namespace A156.G2.ClipBridge.Pop.Excursion
noncomputable section
open scoped Classical
open A156.Sampling hiding total
open A156.Tail hiding row
open A156.G2.Thinning A156.G2.Lift A156.G2.Consumer A156.C4Gates
open A156.C4 (Owner)
open A156.G2.ClipBridge.Pop.Weights
open Candidate.Scheme.A156.ClipMass
open A156.G2.ClipBridge.Pop
open A156.Partition A156.Geometry A156.Chronology
variable {p : Position} {d i y : Nat} {t : Mark}
theorem coupon (p : Position) (a : d ≤ 6) (v : i ≤ 38)
   (r : Opposite y (t.site i)) :
   (traces p).prob (fun x=>rootEvent t d x∧atSite i y x) ≤
     unit (owners p * 2^d) * unit 2048:=by
 by_cases e : i ≤ 4+d
 · rw [Mean.empty _ _ ?_]
   · exact Rat.mul_nonneg
       (Rat.le_of_lt (unit_pos (Nat.mul_pos (ownPos p) (Nat.two_pow_pos _))))
       (Rat.le_of_lt (unit_pos (by decide)))
   rintro x ⟨⟨w,b⟩,z⟩
   exact early w a b e (by rw [show (cursor x).site i=y from z]; exact r)
 have k : 38-i+(6-d+i)=44-d:=by omega
 have f:=observed_site (P:=rootEvent t d) (k:=6-d+i) v
   (Nat.mul_pos (ownPos p) (Nat.two_pow_pos d))
   (by rw [k,prefix_cap p a]) (by rw [k]; exact known_root p t a) y
 rw [hitFee,Nat.min_eq_right (show 11 ≤ 6-d+i by omega)] at f
 exact Rat.le_trans f (Rat.mul_le_mul_of_nonneg_right (prefix_price p t a)
   (Rat.le_of_lt (unit_pos (by decide))))
def width (p : Position) :=
 if owners p=16 then 4 else if owners p=32 then 5 else 6
theorem width_values (p : Position) :
  owners p=2^width p∧4 ≤ width p∧(width p=4→ owners p=16):=by
 have z : owners p=16∨owners p=32∨owners p=64:=by
  unfold owners arity
  split <;> split <;> decide
 rcases z with z|z|z <;> rw [width,z] <;> decide
theorem all_bits (p : Position) : cap p 38=2^(width p+44)*1:=by
 rw [cap,(width_values p).1,← Nat.pow_add,Nat.mul_one]
theorem outer (p : Position) (ht : t.owner < owners p) (v : i ≤ 38)
   (r : Opposite y (t.site i)) : (traces p).prob (atSite i y) ≤ unit 2048:=by
 obtain ⟨_,z,w⟩:=width_values p
 by_cases a : width p + (6+i) < 11
 · have u : i = 0 := by omega
   have o:=w (by omega)
   subst i
   rw [Mean.empty _ _ ?_]
   · exact Rat.le_of_lt (unit_pos (by decide))
   intro x g
   have hx : (cursor x).owner < owners p:=x.1.isLt
   have m : Near ((cursor x).site 0) (t.site 0) 1024:=by
     rw [(cursor x).start,t.start]
     exact ⟨_,_,rfl,rfl,by omega,by omega⟩
   apply m.exclude (by decide)
   rwa [show (cursor x).site 0=y from g]
 have k : 38-i+(width p+(6+i))=width p+44:=by omega
 have b := observed_site (p:=p) (k:=width p+(6+i)) v (show 0 < 1 by decide)
   (by rw [k,all_bits]) (Seen.all p _) y
 simp only [Mean.prob,true_and,ind,if_true,Mean.const,Rat.one_mul,
   hitFee,Nat.min_eq_right (Nat.le_of_not_gt a)] at b
 exact b
end
end A156.G2.ClipBridge.Pop.Excursion
end
end

