import ShrincsGolfCandidate.Caps2833.Occupancy.Compact
import ShrincsGolfCandidate.Caps2833.Occupancy.SiteCard
import ShrincsGolfCandidate.F5_2871.OccComplete
import ShrincsGolfCandidate.Caps2833.Occupancy.RowWeights
import ShrincsGolfCandidate.Caps2833.Occupancy.Diagonal

set_option Elab.async false

section
namespace F5Caps2833.Occupancy.Tape
open F5Caps2833.Address F5Caps2833.PositionMass F5Caps2833.WeightedMass F5Caps2839.BiasedLaw
open ShrincsGolfCandidate.F5_2871.OccNumeric ShrincsGolfCandidate.F5_2871.OccFirewall
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open Classical
private theorem same_to_curve {I:Type} (i k:Fintype I) (p:Site)
 (inst:Fintype (I→{a:Accepted // fromSite p a})) :
 @average _ inst (@sameSiteEvent I i (fieldDecoder physicalFields) p) = @fieldCost I k p (physicalFields p) := by
  cases Subsingleton.elim i k
  letI : Fintype I := i
  have change_instance {X:Type} (a b:Fintype X) (f:X→ℚ):@average X a f=@average X b f := by
    cases Subsingleton.elim a b;rfl
  exact (change_instance _ _ _).trans (conditional_fields (I:=I) p physicalFields)
def baseSite : Site := (0,0)
def loadCurve (r:Bool) := eventCost (toReceipt baseSite r)

theorem local_curve (I:Type) [Fintype I] (p:Site) :
 fieldCost (I:=I) p (physicalFields p)=loadCurve (siteRoute p) (Fintype.card I) := by
 rw [fieldCost_by_card]
 let e:Site≃Site:=Equiv.swap baseSite p
 have f:(fun z=>relocate e (toReceipt baseSite (siteRoute p) z))=physicalFields p := by
     funext z
     change Receipt.mk (e baseSite) _ _ _=Receipt.mk p _ _ _
     rw [show e baseSite=p from Equiv.swap_apply_left ..]
     rfl
 rw [←f]
 exact eventCost_relocated .. 

/-- It suffices to check 27 eight-owner and 32 sixteen-owner scalar loads, including a zero
whose event is impossible. The remaining 170,724,950,016 sites and all non-anchor loads are
covered by actual history permutation, extension and the full binomial tail. -/
theorem physical_price_of_anchors
 (h8:∀q∈Thin.anchorsEight,loadCurve false q≤four Eight.inside Eight.lower Eight.upper q)
 (h16:∀q∈Thin.anchorsSixteen,loadCurve true q≤four Sixteen.inside Sixteen.lower Sixteen.upper q) :
 average physicalCharge ≤ F5Caps2833.Fees.parentFee*F5Caps2833.Fees.occupancy/1390 := by
 rw [physical_challenge_eq]
 let e8:=avgP Eight.a Eight.b (loadCurve false)
 let e16:=avgP Sixteen.a Sixteen.b (loadCurve true)
 have one (p:Site): average (siteEvent freeRead p) ≤ if deep p then e8 else e16 := by
   have h:=site_integration p (siteEvent freeRead p) (loadCurve (siteRoute p)) (fun s=>by
       rw [strata_cost freeRead (fun _=>rfl) p s,physical_field_decoder]
       apply (same_to_curve (I:=s) _ (inferInstance : Fintype s) p _).trans_le
       rw [local_curve,Fintype.card_coe])
   by_cases hh:deep p <;> simpa only [hh,siteRoute,decide_true,decide_false,Bool.not_true,Bool.not_false,↓reduceIte,e8,e16] using h
 have aggregate: freshCoverage freeRead ≤ ∑p:Site,if deep p then (2367/2^65:ℚ)*e8 else (2968/2^65:ℚ)*e16 := by
    apply Finset.sum_le_sum;intro p _
    have h:=mul_le_mul_of_nonneg_left (one p) (show (0:ℚ)≤(Fintype.card (Gated p):ℚ)/2^65 by positivity)
    rw [gated_fibers] at h ⊢
    by_cases hp:deep p <;> simpa only [hp,↓reduceIte,Nat.cast_ofNat] using h
 rw [sum_sites] at aggregate
 apply aggregate.trans
 calc _ = (31*2367*e8+97*1484*e16)/(128*2^27) := by ring
      _ ≤ _ := Thin.price (loadCurve false) (loadCurve true) (eventCost_monotone _) (eventCost_monotone _)
              (eventCost_le_one _) (eventCost_le_one _) h8 h16
#print axioms local_curve
#print axioms physical_price_of_anchors
end
end F5Caps2833.Occupancy.Tape
end

section
namespace F5Caps2833.Occupancy.Round
open ShrincsGolfCandidate.F5_2871
open OccOwner BgsCode OccNumeric OccLocal OccDP OccFirewall
open scoped BigOperators
open Classical
set_option autoImplicit false
set_option maxHeartbeats 2200000
def funProdEquiv (I A B : Type*) : (I → A × B) ≃ (I → A) × (I → B) where
  toFun f := (fun i => (f i).1, fun i => (f i).2)
  invFun p i := (p.1 i, p.2 i)
  left_inv _ := rfl
  right_inv _ := rfl

theorem umean_comm {A B : Type*} [Fintype A] [Fintype B] (f : A → B → ℚ) :
    umean A (fun a => umean B (fun b => f a b)) = umean B (fun b => umean A (fun a => f a b)) := by
  rw [← umean_prod (f := fun p : A × B => f p.1 p.2), ← umean_prod (f := fun p : B × A => f p.2 p.1),
    ← umean_equiv (Equiv.prodComm B A)]
  rfl

theorem umean_fintype_congr {A : Type*} (i1 i2 : Fintype A) (f : A → ℚ) :
    @umean A i1 f = @umean A i2 f := by
  have : i1 = i2 := Subsingleton.elim i1 i2; subst this; rfl

theorem umean_le_of_le {A : Type*} (i1 i2 : Fintype A) {f : A → ℚ} {c : ℚ}
    (h : @umean A i2 f ≤ c) : @umean A i1 f ≤ c :=
  (umean_fintype_congr i1 i2 f).trans_le h

theorem umean_const_le {A B : Type*} (iA : Fintype A) (hA : Nonempty A) (iB1 iB2 : Fintype B)
    {f1 f2 : B → ℚ} (hf : ∀ b, f1 b = f2 b) {c : ℚ} (h : @umean B iB2 f2 ≤ c) :
    @umean A iA (fun _ => @umean B iB1 f1) ≤ c := by
  rw [@umean_const A iA hA _]
  exact ((umean_fintype_congr iB1 iB2 f1).trans (umean_congr hf)).trans_le h

theorem umean2_le_of_le {A B : Type*} (iA1 iA2 : Fintype A) (iB1 iB2 : Fintype B)
    {f : A → B → ℚ} {c : ℚ}
    (h : @umean A iA2 (fun a => @umean B iB2 (fun b => f a b)) ≤ c) :
    @umean A iA1 (fun a => @umean B iB1 (fun b => f a b)) ≤ c :=
  ((umean_fintype_congr iA1 iA2 _).trans (umean_congr fun a => umean_fintype_congr iB1 iB2 _)).trans_le h
def funSplitEquiv {α A : Type*} [DecidableEq α] (S : Finset α) :
    (α → A) ≃ (S → A) × ({i : α // i ∉ S} → A) where
  toFun f := (fun i => f i.val, fun i => f i.val)
  invFun p i := if hi : i ∈ S then p.1 ⟨i, hi⟩ else p.2 ⟨i, hi⟩
  left_inv f := by funext i; by_cases hi : i ∈ S <;> simp [hi]
  right_inv p := by
    apply Prod.ext
    · funext ⟨i, hi⟩; simp [hi]
    · funext ⟨i, hi⟩; simp [hi]

theorem umean_split_finset {α A : Type*} [Fintype α] [DecidableEq α] [Fintype A]
    (S : Finset α) (f : (α → A) → ℚ) :
    umean (α → A) f =
      umean (S → A) fun g1 =>
        umean ({i : α // i ∉ S} → A) fun g2 =>
          f (fun i => if hi : i ∈ S then g1 ⟨i, hi⟩ else g2 ⟨i, hi⟩) := by
  rw [← umean_equiv (funSplitEquiv S).symm, umean_prod]
  rfl

theorem umean_restrict_finset {α A : Type*} [Fintype α] [DecidableEq α] [Fintype A] [Nonempty A]
    (S : Finset α) (f : (S → A) → ℚ) :
    umean (α → A) (fun g => f (fun i => g i.val)) = umean (S → A) f := by
  rw [umean_split_finset S]
  apply umean_congr; intro g1
  have hconst : ∀ g2 : {i : α // i ∉ S} → A,
      f (fun i => if hi : i.val ∈ S then g1 ⟨i.val, hi⟩ else g2 ⟨i.val, hi⟩) = f g1 := by
    intro g2; congr 1; funext ⟨i, hi⟩; simp [hi]
  rw [umean_congr hconst, umean_const]

theorem umean_hit_fiber {α : Type*} [Fintype α] [DecidableEq α] {d : Nat} (hd : 2 ≤ d)
    (e : Fin d) (f : (α → Fin d) → ℚ) :
    umean (α → Fin d) f =
      ∑ H ∈ (Finset.univ : Finset α).powerset,
        ((1 : ℚ) / (d : ℚ)) ^ H.card * ((1 : ℚ) - 1 / (d : ℚ)) ^ (Fintype.card α - H.card) *
          umean ({i : α // i ∉ H} → {x : Fin d // x ≠ e}) fun g =>
            f (fun i => if hi : i ∈ H then e else (g ⟨i, hi⟩).val) := by
  classical
  let hit (r : α → Fin d) : Finset α := Finset.univ.filter fun i => r i = e
  have hsum_part : (∑ r : α → Fin d, f r) =
      ∑ H ∈ (Finset.univ : Finset α).powerset,
        ∑ r ∈ Finset.univ.filter (fun r : α → Fin d => hit r = H), f r := by
    rw [← Finset.sum_biUnion]
    · congr 1; ext r; simp [hit]
    · intro H₁ _ H₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]; intro r h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  unfold umean
  rw [hsum_part, Finset.sum_div]
  apply Finset.sum_congr rfl; intro H _
  have hcard_other : Fintype.card {x : Fin d // x ≠ e} = d - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
  have hcard_compl : Fintype.card {i : α // i ∉ H} = Fintype.card α - H.card := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe]
  have hfib_sum : (∑ r ∈ Finset.univ.filter (fun r : α → Fin d => hit r = H), f r) =
      ∑ g : ({i : α // i ∉ H} → {x : Fin d // x ≠ e}),
        f (fun i => if hi : i ∈ H then e else (g ⟨i, hi⟩).val) := by
    refine Finset.sum_bij (fun r hr => fun i : {i : α // i ∉ H} => ⟨r i.val, by
        intro heq
        have hm : i.val ∈ hit r := Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩
        exact i.property ((Finset.mem_filter.mp hr).2 ▸ hm)⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro r₁ h1 r₂ h2 hfun
      funext i
      by_cases hi : i ∈ H
      · have h1m : i ∈ hit r₁ := (Finset.mem_filter.mp h1).2.symm ▸ hi
        have h2m : i ∈ hit r₂ := (Finset.mem_filter.mp h2).2.symm ▸ hi
        exact (Finset.mem_filter.mp h1m).2.trans (Finset.mem_filter.mp h2m).2.symm
      · exact congrArg Subtype.val (congrFun hfun ⟨i, hi⟩)
    · intro g _
      refine ⟨fun i => if hi : i ∈ H then e else (g ⟨i, hi⟩).val, ?_, ?_⟩
      · rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
        ext i; simp only [hit, Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hi : i ∈ H
        · simp [hi]
        · simp [hi, (g ⟨i, hi⟩).property]
      · funext ⟨i, hi⟩; apply Subtype.ext; simp [hi]
    · intro r hr; congr 1; funext i
      by_cases hi : i ∈ H
      · simp only [hi, ↓reduceDIte]
        have hm : i ∈ hit r := (Finset.mem_filter.mp hr).2.symm ▸ hi
        exact (Finset.mem_filter.mp hm).2
      · simp [hi]
  rw [hfib_sum]
  have hd_pos : (0 : ℚ) < d := by exact_mod_cast (by omega : 0 < d)
  have hd1_pos : (0 : ℚ) < (d - 1 : Nat) := by exact_mod_cast (by omega : 0 < d - 1)
  have hsub : (1 : ℚ) - 1 / (d : ℚ) = ((d - 1 : Nat) : ℚ) / (d : ℚ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]; field_simp [hd_pos.ne']
  have hle : H.card ≤ Fintype.card α := Finset.card_le_univ H
  have hpow : (d : ℚ) ^ H.card * (d : ℚ) ^ (Fintype.card α - H.card) = (d : ℚ) ^ Fintype.card α := by
    rw [← pow_add, Nat.add_sub_of_le hle]
  simp only [Fintype.card_fun, Fintype.card_fin, hcard_other, hcard_compl, Nat.cast_pow, hsub]
  rw [one_div_pow, div_pow]
  have hd1_pow_ne : ((d - 1 : Nat) : ℚ) ^ (Fintype.card α - H.card) ≠ 0 := pow_ne_zero _ hd1_pos.ne'
  have hd_pow_ne : (d : ℚ) ^ Fintype.card α ≠ 0 := pow_ne_zero _ hd_pos.ne'
  field_simp [hd1_pow_ne, hd_pow_ne, pow_ne_zero _ hd_pos.ne']
  rw [mul_assoc, hpow]

theorem umean_hit_count {α : Type*} [Fintype α] [DecidableEq α] {d : Nat} (hd : 2 ≤ d)
    (e : Fin d) (G : Nat → ℚ) :
    umean (α → Fin d) (fun r => G (Finset.univ.filter fun i => r i = e).card) =
      ∑ v ∈ Finset.range (Fintype.card α + 1), binomPmf (1 / (d : ℚ)) (Fintype.card α) v * G v := by
  have hne : Nonempty {x : Fin d // x ≠ e} := by
    refine ⟨⟨⟨if e.val = 0 then 1 else 0, by split_ifs <;> omega⟩, ?_⟩⟩
    intro h; have := congrArg Fin.val h; dsimp at this; split_ifs at this <;> omega
  rw [umean_hit_fiber hd e]
  have hterm (H : Finset α) :
      umean ({i : α // i ∉ H} → {x : Fin d // x ≠ e}) (fun g =>
        G (Finset.univ.filter fun i => (if hi : i ∈ H then e else (g ⟨i, hi⟩).val) = e).card) = G H.card := by
    have hconst : ∀ g : {i : α // i ∉ H} → {x : Fin d // x ≠ e},
        G (Finset.univ.filter fun i => (if hi : i ∈ H then e else (g ⟨i, hi⟩).val) = e).card = G H.card := by
      intro g; congr 2; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hi : i ∈ H
      · simp [hi]
      · simp [hi, (g ⟨i, hi⟩).property]
    rw [umean_congr hconst, umean_const]
  simp_rw [hterm]
  rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (Fintype.card α + 1))
    (fun H _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_univ H)))]
  apply Finset.sum_congr rfl; intro v _
  have hconst : ∑ H ∈ (Finset.univ : Finset α).powerset.filter (fun H => H.card = v),
      ((1 : ℚ) / (d : ℚ)) ^ H.card * ((1 : ℚ) - 1 / (d : ℚ)) ^ (Fintype.card α - H.card) * G H.card =
      ((Finset.univ : Finset α).powersetCard v).card •
        (((1 : ℚ) / (d : ℚ)) ^ v * ((1 : ℚ) - 1 / (d : ℚ)) ^ (Fintype.card α - v) * G v) := by
    rw [Finset.powersetCard_eq_filter]
    rw [Finset.sum_congr rfl (fun H hH => by rw [(Finset.mem_filter.mp hH).2]), Finset.sum_const]
  rw [hconst, Finset.card_powersetCard, Finset.card_univ, nsmul_eq_mul, binomPmf]
  ring

end F5Caps2833.Occupancy.Round
end

section
namespace F5Caps2833.Occupancy.Round
open ShrincsGolfCandidate.F5_2871
open OccOwner BgsCode OccNumeric OccLocal OccDP OccFirewall
open scoped BigOperators
open Classical
set_option autoImplicit false
set_option maxHeartbeats 2200000
structure Exposed (s : GuardShape) (X : Type) where
  pos : Position
  owner : Owner
  edge : Edge s
  rank : X

def prior {X : Type} {s : GuardShape} (digits:X→Coordinate s→Nat) (t o:Exposed s X) (j:Coordinate s) : Prop :=
  if j.val=s.depth then o.edge=t.edge ∧ digits t.rank j ≤ digits o.rank j
  else pathChild j o.edge = (pathChild j t.edge ^^^ 1) ∨ (pathChild j o.edge=pathChild j t.edge ∧ digits t.rank j ≤ digits o.rank j)

def hitG {X : Type} {s : GuardShape} (digits:X→Coordinate s→Nat) (w v:X) (j:Coordinate s) := digits w j ≤ digits v j
def otherG {X : Type} {s : GuardShape} (digits:X→Coordinate s→Nat) (l:Edge s) (w:X) (o:{x:Edge s // x≠l}×X) (j:Coordinate s) : Prop :=
  if j.val=s.depth then False else pathChild j o.1.val=(pathChild j l ^^^ 1) ∨ (pathChild j o.1.val=pathChild j l ∧ digits w j ≤ digits o.2 j)
def covG {I X : Type} (s:GuardShape) (digits:X→Coordinate s→Nat) (p:I→Owner) (t:Owner)
    (l:Edge s) (r:I→Edge s) (w:X) (wi:I→X) : Prop :=
  ∀ j:Coordinate s, ∃ i:I, p i=t ∧ prior digits ⟨⟨0,by decide⟩,t,l,w⟩ ⟨⟨0,by decide⟩,p i,r i,wi i⟩ j
def GuardLocal {X : Type} [Fintype X] (s:GuardShape) (digits:X→Coordinate s→Nat) (n:Nat→Nat→Nat) : Prop :=
  ∀ (l:Edge s) (H O:Type) [Fintype H] [Fintype O],
    umean (X × (H→X) × (O→{x:Edge s // x≠l} × X)) (fun p=>
      if (∀j:Coordinate s,(∃h:H,hitG digits p.1 (p.2.1 h) j) ∨ (∃o:O,otherG digits l p.1 (p.2.2 o) j))
      then (1:ℚ) else 0) ≤ interp (n (Fintype.card H+Fintype.card O) (Fintype.card H))
end F5Caps2833.Occupancy.Round
end

section
namespace F5Caps2833.Occupancy
open ShrincsGolfCandidate.F5_2871.OccOwner ShrincsGolfCandidate.F5_2871.OccLocal ShrincsGolfCandidate.F5_2871.BgsCode
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1500000
abbrev guardShape (last:Bool) := if last then shapeL else shapeG
def guardDiverge (last:Bool) (l:Edge (guardShape last)) (x:{e:Edge (guardShape last) //e≠l}) : Coordinate (guardShape last) :=
 let n:=(guardShape last).depth
 ⟨((List.range n).find? fun i=>x.val.val/2^(n-1-i)=(l.val/2^(n-1-i) ^^^ 1)).getD n % (n+1),Nat.mod_lt _ (Nat.succ_pos _)⟩
private theorem guard_pattern : ∀ (last:Bool) (l:Edge (guardShape last)) (x:{e:Edge (guardShape last) //e≠l}) (j:Coordinate (guardShape last)),
 (j.val≠(guardShape last).depth ∧ pathChild j x.val=(pathChild j l ^^^ 1) ↔ j=guardDiverge last l x) ∧
 (j.val≠(guardShape last).depth ∧ pathChild j x.val=pathChild j l ↔ j<guardDiverge last l x) := by
 intro last;cases last <;> decide +kernel
theorem guard_size (last:Bool) (l:Edge (guardShape last)) (d:Coordinate (guardShape last)) :
 frequency (guardDiverge last l) d=(if d.val=(guardShape last).depth then 0 else 2^((guardShape last).depth-1-d.val)) := by
 revert l d
 cases last <;> decide +kernel

theorem guard_initial_segment {W:Type} (last:Bool) (digits:W→Coordinate (guardShape last)→Nat) (l:Edge (guardShape last)) (t w:W) (x:{e:Edge (guardShape last) //e≠l}) (s:Finset (Coordinate (guardShape last))) :
   (∀ j∈s,¬Round.otherG digits l t (x,w) j) ↔
   (guardDiverge last l x ∉s ∧ ∀j∈s,j<guardDiverge last l x→digits w j<digits t j) := by
   have p:=guard_pattern last l x
   have cc (j:Coordinate (guardShape last)) : Round.otherG digits l t (x,w) j ↔
      j=guardDiverge last l x ∨ (j<guardDiverge last l x ∧ digits t j≤digits w j) := by
       rw [←(p j).1,←(p j).2]
       unfold Round.otherG;split <;> rename_i hh <;> simp [hh]
   simp_rw [cc,not_or,not_and,not_le]
   constructor
   · intro h
     exact ⟨fun hm=>(h _ hm).1 rfl,fun j hj=>(h j hj).2⟩
   · rintro ⟨hn,hs⟩ j hj
     exact ⟨fun eq=>hn (eq ▸ hj),hs j hj⟩

open Classical in
theorem guard_other_rectangles {W:Type} [Fintype W] (last:Bool) (digits:W→Coordinate (guardShape last)→Nat)
 (wt:W→Nat) (l:Edge (guardShape last)) (t:W) (s:Finset (Coordinate (guardShape last))) :
 (∑ e:{x:Edge (guardShape last) //x≠l},∑ w:W,(wt w:ℤ)*(if ∀j∈s,¬Round.otherG digits l t (e,w) j then 1 else 0)) =
 ∑ d:Coordinate (guardShape last),((if d.val=(guardShape last).depth then 0 else 2^((guardShape last).depth-1-d.val)):ℕ)*(if d∈s then (0:ℤ) else
   ∑ w:W,(wt w:ℤ)*(if ∀j∈s,j<d→digits w j<digits t j then 1 else 0)) := by
 let f (d:Coordinate (guardShape last)) : ℤ := if d∈s then 0 else
   ∑ w:W,(wt w:ℤ)*(if ∀j∈s,j<d→digits w j<digits t j then 1 else 0)
 calc _=∑ e:{x:Edge (guardShape last) //x≠l}, f (guardDiverge last l e) := by
         apply Finset.sum_congr rfl;intro e _
         simp_rw [guard_initial_segment]
         unfold f;split <;> rename_i h <;> simp [h]
      _=∑d:Coordinate (guardShape last),(frequency (guardDiverge last l) d:ℤ)*f d := by_frequency (guardDiverge last l) f
      _=_ := by simp only [guard_size,f]
#print axioms guard_other_rectangles
end F5Caps2833.Occupancy
end

section
namespace F5Caps2833.Occupancy.Round
open ShrincsGolfCandidate.F5_2871
open OccOwner BgsCode OccNumeric OccLocal OccDP OccFirewall
open scoped BigOperators
open Classical
set_option autoImplicit false
set_option maxHeartbeats 2200000
theorem termG_round_bound {I X : Type} [Fintype X] [Nonempty X] [Fintype I] [DecidableEq I]
    (s : GuardShape) (hdp:2 ≤ 2^s.depth) (digits:X→Coordinate s→Nat) (n:Nat→Nat→Nat) (hlocal:GuardLocal s digits n) (p : I → Owner) (t : Owner) :
    let q := Fintype.card I
    let z := (sameRecent p t).card
    let m := (sameOwner p t).card
    umean (Edge s) (fun l => umean (I → Edge s) fun r =>
      umean (X) fun w => umean (I → X) fun wi =>
        if covG s digits p t l r w wi then (1 : ℚ) else 0) ≤
      interp (read (DP.terminal n (2^s.depth) q) z m) := by
  intro q z m
  haveI : Nonempty (Edge s) := ⟨⟨0, Nat.two_pow_pos _⟩⟩
  let M := sameOwner p t
  have hM_card : Fintype.card M = m := Fintype.card_coe M
  have hdm : 2 ≤ 2 ^ s.depth := hdp
  have hstep : ∀ l : Edge s,
      umean (I → Edge s) (fun r => umean (X) fun w => umean (I → X) fun wi =>
        if covG s digits p t l r w wi then (1 : ℚ) else 0) ≤
      scoreTerm (2 ^ s.depth) (fun m' v => interp (n m' v)) m := by
    intro l
    have hrest : ∀ r : I → Edge s,
        umean (X) (fun w => umean (I → X) fun wi =>
          if covG s digits p t l r w wi then (1 : ℚ) else 0) =
        umean (X) (fun w => umean (M → X) fun wi =>
          if (∀ j : Coordinate s, ∃ i : M, prior digits
            ⟨⟨0, by decide⟩, t, l, w⟩ ⟨⟨0, by decide⟩, t, r i.val, wi i⟩ j)
          then (1 : ℚ) else 0) := by
      intro r; apply umean_congr; intro w
      rw [← umean_restrict_finset M]
      apply umean_congr; intro wi
      have hiff : covG s digits p t l r w wi ↔
          ∀ j : Coordinate s, ∃ i : M, prior digits
            ⟨⟨0, by decide⟩, t, l, w⟩ ⟨⟨0, by decide⟩, t, r i.val, wi i.val⟩ j := by
        constructor
        · intro hc j; obtain ⟨i, hi, hm⟩ := hc j
          have hmem : i ∈ M := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
          exact ⟨⟨i, hmem⟩, by simpa [hi] using hm⟩
        · intro hc j; obtain ⟨⟨i, hi⟩, hm⟩ := hc j
          have hp : p i = t := (Finset.mem_filter.mp hi).2
          exact ⟨i, hp, by simpa [hp] using hm⟩
      simp only [hiff]
    simp_rw [hrest]
    rw [umean_restrict_finset M (f := fun rM : M → Edge s =>
      umean (X) fun w => umean (M → X) fun wi =>
        if (∀ j : Coordinate s, ∃ i : M, prior digits
          ⟨⟨0, by decide⟩, t, l, w⟩ ⟨⟨0, by decide⟩, t, rM i, wi i⟩ j)
        then (1 : ℚ) else 0)]
    rw [umean_hit_fiber hdm l]
    have hfib_le (H : Finset M) :
        umean ({i : M // i ∉ H} → {x : Edge s // x ≠ l}) (fun g =>
          umean (X) fun w => umean (M → X) fun wi =>
            if (∀ j : Coordinate s, ∃ i : M, prior digits
              ⟨⟨0, by decide⟩, t, l, w⟩ ⟨⟨0, by decide⟩, t, (if hi : i ∈ H then l else (g ⟨i, hi⟩).val), wi i⟩ j)
            then (1 : ℚ) else 0) ≤
        interp (n m H.card) := by
      let O := {i : M // i ∉ H}
      have hHO : Fintype.card H + Fintype.card O = m := by
        have hMc : M.card = m := by rwa [← Fintype.card_coe]
        rw [Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_coe, hMc]
        exact Nat.add_sub_of_le (Finset.card_le_univ H |>.trans_eq hM_card)
      have hHcard : Fintype.card H = H.card := Fintype.card_coe H
      have hreord :
          umean (O → {x : Edge s // x ≠ l}) (fun g =>
            umean (X) fun w => umean (M → X) fun wi =>
              if (∀ j : Coordinate s, ∃ i : M, prior digits
                ⟨⟨0, by decide⟩, t, l, w⟩ ⟨⟨0, by decide⟩, t, (if hi : i ∈ H then l else (g ⟨i, hi⟩).val), wi i⟩ j)
              then (1 : ℚ) else 0) =
          umean (X × (H → X) × (O → {x : Edge s // x ≠ l} × X)) (fun p =>
            if (∀ j : Coordinate s, (∃ h : H, hitG digits p.1 (p.2.1 h) j) ∨
                (∃ o : O, otherG digits l p.1 (p.2.2 o) j))
            then (1 : ℚ) else 0) := by
        let eO : (O → {x : Edge s // x ≠ l}) × (O → X) ≃ (O → {x : Edge s // x ≠ l} × X) :=
          (funProdEquiv O {x : Edge s // x ≠ l} (X)).symm
        let eAll : ((O → {x : Edge s // x ≠ l}) × X × (H → X) × (O → X)) ≃
            (X × (H → X) × (O → {x : Edge s // x ≠ l} × X)) :=
          { toFun := fun ⟨g, w, wH, wO⟩ => (w, wH, eO (g, wO))
            invFun := fun ⟨w, wH, go⟩ => ((eO.symm go).1, w, wH, (eO.symm go).2)
            left_inv := fun ⟨g, w, wH, wO⟩ => by simp [eO]
            right_inv := fun ⟨w, wH, go⟩ => by simp [eO] }
        rw [← umean_equiv eAll]
        simp_rw [umean_split_finset H (A := X), umean_prod]
        apply umean_congr; intro g; apply umean_congr; intro w
        apply umean_congr; intro wH; apply umean_congr; intro wO
        have hiff : (∀ j : Coordinate s, ∃ i : M, prior digits
              ⟨⟨0, by decide⟩, t, l, w⟩ ⟨⟨0, by decide⟩, t,
                (if hi : i ∈ H then l else (g ⟨i, hi⟩).val),
                (if hi : i ∈ H then wH ⟨i, hi⟩ else wO ⟨i, hi⟩)⟩ j) ↔
            (∀ j : Coordinate s, (∃ h : H, hitG digits w (wH h) j) ∨
              (∃ o : O, otherG digits l w (g o, wO o) j)) := by
          apply forall_congr'; intro j
          constructor
          · rintro ⟨i, hi⟩
            by_cases hmem : i ∈ H
            · left; refine ⟨⟨i, hmem⟩, ?_⟩
              simp only [hmem, ↓reduceDIte, prior] at hi
              unfold hitG; split_ifs at hi
              · exact hi.2
              · rcases hi with hxor | ⟨_, hle⟩
                · exfalso; have h0 := congrArg (fun k => Nat.testBit k 0) hxor; simp at h0; omega
                · exact hle
            · right; refine ⟨⟨i, hmem⟩, ?_⟩
              simp only [hmem, ↓reduceDIte, prior] at hi
              unfold otherG; split_ifs at hi ⊢
              · exact (g ⟨i, hmem⟩).property hi.1
              · exact hi
          · rintro (⟨⟨i, hmem⟩, hh⟩ | ⟨⟨i, hmem⟩, ho⟩)
            · refine ⟨i, ?_⟩
              simp only [hmem, ↓reduceDIte, prior]
              unfold hitG at hh; split_ifs
              · exact ⟨by simp, hh⟩
              · exact Or.inr ⟨by simp, hh⟩
            · refine ⟨i, ?_⟩
              simp only [hmem, ↓reduceDIte, prior]
              unfold otherG at ho
              by_cases hjd : j.val = s.depth
              · rw [if_pos hjd] at ho ⊢; exact False.elim ho
              · rw [if_neg hjd] at ho ⊢; exact ho
        simp only [eAll, eO, funProdEquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
        change (if (∀ j : Coordinate s, ∃ i : M, prior digits
              ⟨⟨0, by decide⟩, t, l, w⟩ ⟨⟨0, by decide⟩, t,
                (if hi : i ∈ H then l else (g ⟨i, hi⟩).val),
                (if hi : i ∈ H then wH ⟨i, hi⟩ else wO ⟨i, hi⟩)⟩ j) then (1 : ℚ) else 0) = _
        exact if_congr hiff rfl rfl
      rw [hreord]
      have hloc := hlocal l H O
      rw [hHO, hHcard] at hloc
      exact (umean_fintype_congr _ _ _).trans_le hloc
    calc _ ≤ ∑ H ∈ (Finset.univ : Finset M).powerset,
            ((1 : ℚ) / ((2 ^ s.depth : Nat) : ℚ)) ^ H.card *
            ((1 : ℚ) - 1 / ((2 ^ s.depth : Nat) : ℚ)) ^ (Fintype.card M - H.card) *
            interp (n m H.card) := by
          apply Finset.sum_le_sum; intro H _
          refine mul_le_mul_of_nonneg_left (hfib_le H) ?_
          have h1d : (1 : ℚ) / ((2 ^ s.depth : Nat) : ℚ) ≤ 1 := by
            rw [div_le_one (by exact_mod_cast (by omega : 0 < 2 ^ s.depth))]
            exact_mod_cast (by omega : 1 ≤ 2 ^ s.depth)
          exact mul_nonneg (by positivity) (pow_nonneg (sub_nonneg.mpr h1d) _)
      _ = scoreTerm (2 ^ s.depth) (fun m' v => interp (n m' v)) m := by
          rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (Fintype.card M + 1))
            (fun H _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_univ H)))]
          unfold scoreTerm; rw [hM_card]
          apply Finset.sum_congr rfl; intro v _
          have hc : ∑ H ∈ (Finset.univ : Finset M).powerset.filter (fun H => H.card = v),
              ((1 : ℚ) / ((2 ^ s.depth : Nat) : ℚ)) ^ H.card *
              ((1 : ℚ) - 1 / ((2 ^ s.depth : Nat) : ℚ)) ^ (m - H.card) *
              interp (n m H.card) =
              ((Finset.univ : Finset M).powersetCard v).card •
                (((1 : ℚ) / ((2 ^ s.depth : Nat) : ℚ)) ^ v *
                 ((1 : ℚ) - 1 / ((2 ^ s.depth : Nat) : ℚ)) ^ (m - v) * interp (n m v)) := by
            rw [Finset.powersetCard_eq_filter]
            rw [Finset.sum_congr rfl (fun H hH => by rw [(Finset.mem_filter.mp hH).2]), Finset.sum_const]
          rw [hc, Finset.card_powersetCard, Finset.card_univ, hM_card, nsmul_eq_mul, binomPmf]
          ring
  have h1 := (umean_mono hstep).trans_eq (umean_const _ _)
  have hz : z ≤ q := Finset.card_le_univ _
  have hm : m ≤ z := Finset.card_le_card (sameOwner_subset p t)
  exact h1.trans (DP.terminal_bound n (2^s.depth) q z m (by omega) hz hm (fun m v=>interp (n m v))
    (fun _ _ => interp_nonneg _) (fun _ _ => le_rfl))

#print axioms termG_round_bound
end F5Caps2833.Occupancy.Round
end

section
namespace F5Caps2833.Occupancy.Round
open ShrincsGolfCandidate.F5_2871
open OccOwner BgsCode OccNumeric OccLocal OccDP OccFirewall
open scoped BigOperators
open Classical
set_option autoImplicit false
set_option maxHeartbeats 2200000
theorem stepG_round_bound {I X : Type} [Fintype X] [Nonempty X] [Fintype I] [DecidableEq I]
    (digits:X→Coordinate shapeG→Nat) (n:Nat→Nat→Nat) (hlocal:GuardLocal shapeG digits n)
    (p : I → Owner) (t : Owner) (oldMat : Mat)
    (F : (I → Owner) → Owner → ℚ)
    (hF0 : ∀ p' t', 0 ≤ F p' t')
    (hF : ∀ p' t', F p' t' ≤ interp (read oldMat (sameRecent p' t').card (sameOwner p' t').card)) :
    let q := Fintype.card I
    let z := (sameRecent p t).card
    let m := (sameOwner p t).card
    umean Nibble (fun l => umean (I → Nibble) fun r =>
      umean (X) fun w => umean (I → X) fun wi =>
        (if covG shapeG digits p t l r w wi then (1 : ℚ) else 0) * F (fun i => (p i).shift (r i)) (t.shift l)) ≤
      interp (read (step q (bins 16 q) (DP.guardKernel n q) oldMat) z m) := by
  intro q z m
  let M := sameOwner p t
  let Z := sameRecent p t
  let ZM := Z \ M
  let IZ := Finset.univ \ Z
  have hMsubZ : M ⊆ Z := sameOwner_subset p t
  have hZM_card : Fintype.card ZM = z - m := by
    rw [Fintype.card_coe, Finset.card_sdiff_of_subset hMsubZ]
  have hIZ_card : Fintype.card IZ = q - z := by
    rw [Fintype.card_coe, Finset.card_sdiff_of_subset (Finset.subset_univ Z), Finset.card_univ]
  have hM_card : Fintype.card M = m := Fintype.card_coe M
  -- 3-way split of `I → Nibble` into `M`, `Z \ M`, `I \ Z`
  let eq3 : (I → Nibble) ≃ (M → Nibble) × (ZM → Nibble) × (IZ → Nibble) :=
    { toFun := fun r => (fun i => r i.val, fun i => r i.val, fun i => r i.val)
      invFun := fun ⟨rM, rZM, rIZ⟩ i =>
        if hM : i ∈ M then rM ⟨i, hM⟩
        else if hZ : i ∈ Z then rZM ⟨i, Finset.mem_sdiff.mpr ⟨hZ, hM⟩⟩
        else rIZ ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hZ⟩⟩
      left_inv := fun r => by
        funext i; by_cases hM : i ∈ M
        · simp [hM]
        · by_cases hZ : i ∈ Z <;> simp [hM, hZ]
      right_inv := fun ⟨rM, rZM, rIZ⟩ => by
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · funext ⟨i, hi⟩; simp [hi]
        · funext ⟨i, hi⟩
          have h1 := Finset.mem_sdiff.mp hi; simp [h1.1, h1.2]
        · funext ⟨i, hi⟩
          have h1 := Finset.mem_sdiff.mp hi
          have hM : i ∉ M := fun hm => h1.2 (hMsubZ hm)
          simp [hM, h1.2] }
  have hstep : ∀ l : Nibble,
      umean (I → Nibble) (fun r => umean (X) fun w => umean (I → X) fun wi =>
        (if covG shapeG digits p t l r w wi then (1 : ℚ) else 0) * F (fun i => (p i).shift (r i)) (t.shift l)) ≤
      scoreStepG (fun m' v => interp (n m' v))
        (fun z' m' => interp (read oldMat z' m')) q z m := by
    intro l
    have hF_bound (r : I → Nibble) :
        umean (X) (fun w => umean (I → X) fun wi =>
          (if covG shapeG digits p t l r w wi then (1 : ℚ) else 0) * F (fun i => (p i).shift (r i)) (t.shift l)) ≤
        umean (X) (fun w => umean (M → X) fun wi =>
          if (∀ j : Coordinate shapeG, ∃ i : M, prior digits
            ⟨⟨0, by decide⟩, t, l, w⟩ ⟨⟨0, by decide⟩, t, r i.val, wi i⟩ j)
          then (1 : ℚ) else 0) *
        interp (read oldMat
          ((M ∩ hitSet r l).card + (ZM ∩ hitSet r l).card + (IZ ∩ hitSet r l).card)
          ((M ∩ hitSet r l).card + (ZM ∩ hitSet r l).card)) := by
      simp_rw [umean_mul_right]
      have htrans := owner_transition p t r l
      have hF' : F (fun i => (p i).shift (r i)) (t.shift l) ≤
          interp (read oldMat
            ((M ∩ hitSet r l).card + (ZM ∩ hitSet r l).card + (IZ ∩ hitSet r l).card)
            ((M ∩ hitSet r l).card + (ZM ∩ hitSet r l).card)) := by
        have := hF (fun i => (p i).shift (r i)) (t.shift l)
        rwa [htrans.1, htrans.2] at this
      have hcov_eq : umean (X) (fun w => umean (I → X) fun wi =>
            if covG shapeG digits p t l r w wi then (1 : ℚ) else 0) =
          umean (X) (fun w => umean (M → X) fun wi =>
            if (∀ j : Coordinate shapeG, ∃ i : M, prior digits
              ⟨⟨0, by decide⟩, t, l, w⟩ ⟨⟨0, by decide⟩, t, r i.val, wi i⟩ j)
            then (1 : ℚ) else 0) := by
        apply umean_congr; intro w; rw [← umean_restrict_finset M]; apply umean_congr; intro wi
        have hiff : covG shapeG digits p t l r w wi ↔
            ∀ j : Coordinate shapeG, ∃ i : M, prior digits
              ⟨⟨0, by decide⟩, t, l, w⟩ ⟨⟨0, by decide⟩, t, r i.val, wi i.val⟩ j := by
          constructor
          · intro hc j; obtain ⟨i, hi, hm⟩ := hc j
            exact ⟨⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩, by simpa [hi] using hm⟩
          · intro hc j; obtain ⟨⟨i, hi⟩, hm⟩ := hc j
            have hp : p i = t := (Finset.mem_filter.mp hi).2
            exact ⟨i, hp, by simpa [hp] using hm⟩
        simp only [hiff]
      rw [hcov_eq]
      exact mul_le_mul_of_nonneg_left hF' (umean_nonneg fun _ => umean_nonneg fun _ => by split_ifs <;> norm_num)
    refine (umean_mono hF_bound).trans ?_
    rw [← umean_equiv eq3.symm, umean_prod]
    simp_rw [umean_prod]
    -- Helper: cardinality of `(S ∩ hitSet (eq3.symm (rM, rZM, rIZ)) l)` equals `{i : S | rS i = l}.card`
    have hcM (rM : M → Nibble) (rZM : ZM → Nibble) (rIZ : IZ → Nibble) :
        (M ∩ hitSet (eq3.symm (rM, rZM, rIZ)) l).card = (Finset.univ.filter fun i : M => rM i = l).card := by
      refine Finset.card_bij (fun i hi => ⟨i, (Finset.mem_inter.mp hi).1⟩) ?_ ?_ ?_
      · intro i hi
        have h1 := Finset.mem_inter.mp hi
        have h2 := (Finset.mem_filter.mp h1.2).2
        simp only [eq3, Equiv.coe_fn_symm_mk, h1.1, ↓reduceDIte] at h2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩
      · intro a _ b _ h; exact congrArg Subtype.val h
      · intro ⟨i, hi⟩ h
        have h2 := (Finset.mem_filter.mp h).2
        refine ⟨i, Finset.mem_inter.mpr ⟨hi, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩, rfl⟩
        simp only [eq3, Equiv.coe_fn_symm_mk, hi, ↓reduceDIte]; exact h2
    have hcZM (rM : M → Nibble) (rZM : ZM → Nibble) (rIZ : IZ → Nibble) :
        (ZM ∩ hitSet (eq3.symm (rM, rZM, rIZ)) l).card = (Finset.univ.filter fun i : ZM => rZM i = l).card := by
      refine Finset.card_bij (fun i hi => ⟨i, (Finset.mem_inter.mp hi).1⟩) ?_ ?_ ?_
      · intro i hi
        have h1 := Finset.mem_inter.mp hi
        have hsd := Finset.mem_sdiff.mp h1.1
        have h2 := (Finset.mem_filter.mp h1.2).2
        simp only [eq3, Equiv.coe_fn_symm_mk, hsd.2, hsd.1, ↓reduceDIte] at h2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩
      · intro a _ b _ h; exact congrArg Subtype.val h
      · intro ⟨i, hi⟩ h
        have hsd := Finset.mem_sdiff.mp hi
        have h2 := (Finset.mem_filter.mp h).2
        refine ⟨i, Finset.mem_inter.mpr ⟨hi, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩, rfl⟩
        simp only [eq3, Equiv.coe_fn_symm_mk, hsd.2, hsd.1, ↓reduceDIte]; exact h2
    have hcIZ (rM : M → Nibble) (rZM : ZM → Nibble) (rIZ : IZ → Nibble) :
        (IZ ∩ hitSet (eq3.symm (rM, rZM, rIZ)) l).card = (Finset.univ.filter fun i : IZ => rIZ i = l).card := by
      refine Finset.card_bij (fun i hi => ⟨i, (Finset.mem_inter.mp hi).1⟩) ?_ ?_ ?_
      · intro i hi
        have h1 := Finset.mem_inter.mp hi
        have hsd := Finset.mem_sdiff.mp h1.1
        have hM : i ∉ M := fun hm => hsd.2 (hMsubZ hm)
        have h2 := (Finset.mem_filter.mp h1.2).2
        simp only [eq3, Equiv.coe_fn_symm_mk, hM, hsd.2, ↓reduceDIte] at h2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩
      · intro a _ b _ h; exact congrArg Subtype.val h
      · intro ⟨i, hi⟩ h
        have hsd := Finset.mem_sdiff.mp hi
        have hM : i ∉ M := fun hm => hsd.2 (hMsubZ hm)
        have h2 := (Finset.mem_filter.mp h).2
        refine ⟨i, Finset.mem_inter.mpr ⟨hi, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩, rfl⟩
        simp only [eq3, Equiv.coe_fn_symm_mk, hM, hsd.2, ↓reduceDIte]; exact h2
    have hinner (rM : M → Nibble) (rZM : ZM → Nibble) (rIZ : IZ → Nibble) :
        (umean (X) fun w => umean (M → X) fun wi =>
          if (∀ j : Coordinate shapeG, ∃ i : M, prior digits
            ⟨⟨0, by decide⟩, t, l, w⟩ ⟨⟨0, by decide⟩, t, eq3.symm (rM, rZM, rIZ) i.val, wi i⟩ j)
          then (1 : ℚ) else 0) =
        (umean (X) fun w => umean (M → X) fun wi =>
          if (∀ j : Coordinate shapeG, ∃ i : M, prior digits
            ⟨⟨0, by decide⟩, t, l, w⟩ ⟨⟨0, by decide⟩, t, rM i, wi i⟩ j)
          then (1 : ℚ) else 0) := by
      apply umean_congr; intro w; apply umean_congr; intro wi
      have harg (i : M) : eq3.symm (rM, rZM, rIZ) i.val = rM i := by
        simp [eq3, i.property]
      simp_rw [harg]
    simp_rw [hcM, hcZM, hcIZ, hinner, umean_mul_left]
    -- Evaluate inner `umean` over `IZ` and `ZM` via `umean_hit_count`!
    have hIZ_ev (rM : M → Nibble) (rZM : ZM → Nibble) :
        umean (IZ → Nibble) (fun rIZ =>
          interp (read oldMat
            ((Finset.univ.filter fun i : M => rM i = l).card +
             (Finset.univ.filter fun i : ZM => rZM i = l).card +
             (Finset.univ.filter fun i : IZ => rIZ i = l).card)
            ((Finset.univ.filter fun i : M => rM i = l).card +
             (Finset.univ.filter fun i : ZM => rZM i = l).card))) =
        ∑ b ∈ Finset.range (q - z + 1), binomPmf (1 / 16) (q - z) b *
          interp (read oldMat
            ((Finset.univ.filter fun i : M => rM i = l).card +
             (Finset.univ.filter fun i : ZM => rZM i = l).card + b)
            ((Finset.univ.filter fun i : M => rM i = l).card +
             (Finset.univ.filter fun i : ZM => rZM i = l).card)) := by
      simpa only [hIZ_card, Nat.cast_ofNat] using umean_hit_count (α := IZ) (d := 16) (by decide) l
        (fun b => interp (read oldMat
          ((Finset.univ.filter fun i : M => rM i = l).card +
           (Finset.univ.filter fun i : ZM => rZM i = l).card + b)
          ((Finset.univ.filter fun i : M => rM i = l).card +
           (Finset.univ.filter fun i : ZM => rZM i = l).card)))
    have hZM_ev (rM : M → Nibble) :
        umean (ZM → Nibble) (fun rZM =>
          ∑ b ∈ Finset.range (q - z + 1), binomPmf (1 / 16) (q - z) b *
            interp (read oldMat
              ((Finset.univ.filter fun i : M => rM i = l).card +
               (Finset.univ.filter fun i : ZM => rZM i = l).card + b)
              ((Finset.univ.filter fun i : M => rM i = l).card +
               (Finset.univ.filter fun i : ZM => rZM i = l).card))) =
        ∑ a ∈ Finset.range (z - m + 1), binomPmf (1 / 16) (z - m) a *
          ∑ b ∈ Finset.range (q - z + 1), binomPmf (1 / 16) (q - z) b *
            interp (read oldMat
              ((Finset.univ.filter fun i : M => rM i = l).card + a + b)
              ((Finset.univ.filter fun i : M => rM i = l).card + a)) := by
      simpa only [hZM_card, Nat.cast_ofNat] using umean_hit_count (α := ZM) (d := 16) (by decide) l
        (fun a => ∑ b ∈ Finset.range (q - z + 1), binomPmf (1 / 16) (q - z) b *
          interp (read oldMat
            ((Finset.univ.filter fun i : M => rM i = l).card + a + b)
            ((Finset.univ.filter fun i : M => rM i = l).card + a)))
    simp_rw [hIZ_ev, hZM_ev]
    -- Evaluate outer `umean` over `M` via `umean_hit_fiber` + `guarded_local_umean`!
    rw [umean_hit_fiber (by decide : 2 ≤ 16) l]
    have hM_fib (H : Finset M) :
        umean ({i : M // i ∉ H} → {x : Nibble // x ≠ l}) (fun g =>
          (umean (X) fun w => umean (M → X) fun wi =>
            if (∀ j : Coordinate shapeG, ∃ i : M, prior digits
              ⟨⟨0, by decide⟩, t, l, w⟩ ⟨⟨0, by decide⟩, t, (if hi : i ∈ H then l else (g ⟨i, hi⟩).val), wi i⟩ j)
            then (1 : ℚ) else 0) *
          (∑ a ∈ Finset.range (z - m + 1), binomPmf (1 / 16) (z - m) a *
            ∑ b ∈ Finset.range (q - z + 1), binomPmf (1 / 16) (q - z) b *
              interp (read oldMat
                ((Finset.univ.filter fun i : M => (if hi : i ∈ H then l else (g ⟨i, hi⟩).val) = l).card + a + b)
                ((Finset.univ.filter fun i : M => (if hi : i ∈ H then l else (g ⟨i, hi⟩).val) = l).card + a)))) ≤
        interp (n m H.card) *
          (∑ a ∈ Finset.range (z - m + 1), binomPmf (1 / 16) (z - m) a *
            ∑ b ∈ Finset.range (q - z + 1), binomPmf (1 / 16) (q - z) b *
              interp (read oldMat (H.card + a + b) (H.card + a))) := by
      have hfilt (g : {i : M // i ∉ H} → {x : Nibble // x ≠ l}) :
          (Finset.univ.filter fun i : M => (if hi : i ∈ H then l else (g ⟨i, hi⟩).val) = l) = H := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hi : i ∈ H
        · simp [hi]
        · simp [hi, (g ⟨i, hi⟩).property]
      simp_rw [hfilt, umean_mul_right]
      have htail_nn : 0 ≤ ∑ a ∈ Finset.range (z - m + 1), binomPmf (1 / 16) (z - m) a *
          ∑ b ∈ Finset.range (q - z + 1), binomPmf (1 / 16) (q - z) b *
            interp (read oldMat (H.card + a + b) (H.card + a)) :=
        Finset.sum_nonneg fun a _ => mul_nonneg (binomPmf_inv_nonneg 16 _ _ (by decide))
          (Finset.sum_nonneg fun b _ => mul_nonneg (binomPmf_inv_nonneg 16 _ _ (by decide)) (interp_nonneg _))
      refine mul_le_mul_of_nonneg_right ?_ htail_nn
      let O := {i : M // i ∉ H}
      have hHO : Fintype.card H + Fintype.card O = m := by
        have hMc : M.card = m := by rwa [← Fintype.card_coe]
        rw [Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_coe, hMc]
        exact Nat.add_sub_of_le (Finset.card_le_univ H |>.trans_eq hM_card)
      have hHcard : Fintype.card H = H.card := Fintype.card_coe H
      let eO : (O → {x : Nibble // x ≠ l}) × (O → X) ≃
          (O → {x : Nibble // x ≠ l} × X) :=
        (funProdEquiv O {x : Nibble // x ≠ l} (X)).symm
      let eAll : ((O → {x : Nibble // x ≠ l}) × X × (H → X) × (O → X)) ≃
          (X × (H → X) × (O → {x : Nibble // x ≠ l} × X)) :=
        { toFun := fun ⟨g, w, wH, wO⟩ => (w, wH, eO (g, wO))
          invFun := fun ⟨w, wH, go⟩ => ((eO.symm go).1, w, wH, (eO.symm go).2)
          left_inv := fun ⟨g, w, wH, wO⟩ => by simp [eO]
          right_inv := fun ⟨w, wH, go⟩ => by simp [eO] }
      have hreord :
          umean (O → {x : Nibble // x ≠ l}) (fun g =>
            umean (X) fun w => umean (M → X) fun wi =>
              if (∀ j : Coordinate shapeG, ∃ i : M, prior digits
                ⟨⟨0, by decide⟩, t, l, w⟩ ⟨⟨0, by decide⟩, t, (if hi : i ∈ H then l else (g ⟨i, hi⟩).val), wi i⟩ j)
              then (1 : ℚ) else 0) =
          umean (X × (H → X) × (O → {x : Nibble // x ≠ l} × X)) (fun p =>
            if (∀ j : Coordinate shapeG, (∃ h : H, hitG digits p.1 (p.2.1 h) j) ∨
                (∃ o : O, otherG digits l p.1 (p.2.2 o) j))
            then (1 : ℚ) else 0) := by
        rw [← umean_equiv eAll]
        simp_rw [umean_split_finset H (A := X), umean_prod]
        apply umean_congr; intro g; apply umean_congr; intro w
        apply umean_congr; intro wH; apply umean_congr; intro wO
        have hiff : (∀ j : Coordinate shapeG, ∃ i : M, prior digits
              ⟨⟨0, by decide⟩, t, l, w⟩ ⟨⟨0, by decide⟩, t,
                (if hi : i ∈ H then l else (g ⟨i, hi⟩).val),
                (if hi : i ∈ H then wH ⟨i, hi⟩ else wO ⟨i, hi⟩)⟩ j) ↔
            (∀ j : Coordinate shapeG, (∃ h : H, hitG digits w (wH h) j) ∨
              (∃ o : O, otherG digits l w (g o, wO o) j)) := by
          apply forall_congr'; intro j
          constructor
          · rintro ⟨i, hi⟩
            by_cases hmem : i ∈ H
            · left; refine ⟨⟨i, hmem⟩, ?_⟩
              simp only [hmem, ↓reduceDIte, prior] at hi
              unfold hitG; split_ifs at hi
              · exact hi.2
              · rcases hi with hxor | ⟨_, hle⟩
                · exfalso; have h0 := congrArg (fun k => Nat.testBit k 0) hxor; simp at h0; omega
                · exact hle
            · right; refine ⟨⟨i, hmem⟩, ?_⟩
              simp only [hmem, ↓reduceDIte, prior] at hi
              unfold otherG; split_ifs at hi ⊢
              · exact (g ⟨i, hmem⟩).property hi.1
              · exact hi
          · rintro (⟨⟨i, hmem⟩, hh⟩ | ⟨⟨i, hmem⟩, ho⟩)
            · refine ⟨i, ?_⟩
              simp only [hmem, ↓reduceDIte, prior]
              unfold hitG at hh; split_ifs
              · exact ⟨rfl, hh⟩
              · exact Or.inr ⟨trivial, hh⟩
            · refine ⟨i, ?_⟩
              simp only [hmem, ↓reduceDIte, prior]
              unfold otherG at ho
              by_cases hjd : j.val = shapeG.depth
              · rw [if_pos hjd] at ho ⊢; exact False.elim ho
              · rw [if_neg hjd] at ho ⊢; exact ho
        simp only [eAll, eO, funProdEquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
        change (if (∀ j : Coordinate shapeG, ∃ i : M, prior digits
              ⟨⟨0, by decide⟩, t, l, w⟩ ⟨⟨0, by decide⟩, t,
                (if hi : i ∈ H then l else (g ⟨i, hi⟩).val),
                (if hi : i ∈ H then wH ⟨i, hi⟩ else wO ⟨i, hi⟩)⟩ j) then (1 : ℚ) else 0) = _
        exact if_congr hiff rfl rfl
      rw [hreord]
      have hloc := hlocal l H O
      rw [hHO, hHcard] at hloc
      exact (umean_fintype_congr _ _ _).trans_le hloc
    calc _ ≤ ∑ H ∈ (Finset.univ : Finset M).powerset,
            ((1 : ℚ) / 16) ^ H.card * ((1 : ℚ) - 1 / 16) ^ (Fintype.card M - H.card) *
            (interp (n m H.card) *
              ∑ a ∈ Finset.range (z - m + 1), binomPmf (1 / 16) (z - m) a *
                ∑ b ∈ Finset.range (q - z + 1), binomPmf (1 / 16) (q - z) b *
                  interp (read oldMat (H.card + a + b) (H.card + a))) := by
          apply Finset.sum_le_sum; intro H _
          exact mul_le_mul_of_nonneg_left (hM_fib H) (by positivity)
      _ = scoreStepG (fun m' v => interp (n m' v))
            (fun z' m' => interp (read oldMat z' m')) q z m := by
          rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (Fintype.card M + 1))
            (fun H _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_univ H)))]
          unfold scoreStepG; rw [hM_card]
          apply Finset.sum_congr rfl; intro v _
          have hc : ∑ H ∈ (Finset.univ : Finset M).powerset.filter (fun H => H.card = v),
              ((1 : ℚ) / 16) ^ H.card * ((1 : ℚ) - 1 / 16) ^ (m - H.card) *
              (interp (n m H.card) *
                ∑ a ∈ Finset.range (z - m + 1), binomPmf (1 / 16) (z - m) a *
                  ∑ b ∈ Finset.range (q - z + 1), binomPmf (1 / 16) (q - z) b *
                    interp (read oldMat (H.card + a + b) (H.card + a))) =
              ((Finset.univ : Finset M).powersetCard v).card •
                (((1 : ℚ) / 16) ^ v * ((1 : ℚ) - 1 / 16) ^ (m - v) *
                 (interp (n m v) *
                  ∑ a ∈ Finset.range (z - m + 1), binomPmf (1 / 16) (z - m) a *
                    ∑ b ∈ Finset.range (q - z + 1), binomPmf (1 / 16) (q - z) b *
                      interp (read oldMat (v + a + b) (v + a)))) := by
            rw [Finset.powersetCard_eq_filter]
            rw [Finset.sum_congr rfl (fun H hH => by rw [(Finset.mem_filter.mp hH).2]), Finset.sum_const]
          rw [hc, Finset.card_powersetCard, Finset.card_univ, hM_card, nsmul_eq_mul, binomPmf]
          ring
  have h1 := (umean_mono hstep).trans_eq (umean_const _ _)
  have hz : z ≤ q := Finset.card_le_univ _
  have hm : m ≤ z := Finset.card_le_card hMsubZ
  exact h1.trans (DP.guard_bound n q z m hz hm (fun _ _ => interp_nonneg _) (fun _ _ => le_rfl)
    (fun _ _ _ _ => interp_nonneg _) (fun _ _ _ _ => le_rfl))

#print axioms stepG_round_bound
end F5Caps2833.Occupancy.Round
end

section
namespace F5Caps2833.Occupancy.Round
open ShrincsGolfCandidate.F5_2871
open OccOwner BgsCode OccNumeric OccDP OccFirewall
open scoped BigOperators
open Classical
set_option autoImplicit false

def startOwner {d : Nat} (hd:d≤16) (x:Fin d) : Owner := ⟨0,⟨x.val,x.isLt.trans_le hd⟩⟩
private theorem initial_sets {I : Type} [Fintype I] [DecidableEq I] {d : Nat} (hd:d≤16) (f:I→Fin d) (x:Fin d) :
 (sameRecent (fun i=>startOwner hd (f i)) (startOwner hd x) =
     Finset.univ.filter (fun i=>f i=x)) ∧
 (sameOwner (fun i=>startOwner hd (f i)) (startOwner hd x) =
     Finset.univ.filter (fun i=>f i=x)) := by
  constructor <;> ext i <;> simp [sameRecent,sameOwner,startOwner,Fin.ext_iff]

private theorem at_one (z : Nat) (f : Nat→ℚ) :
   (∑k ∈ Finset.range (z+1), binomPmf 1 z k*f k) = f z := by
 rw [Finset.sum_eq_single z]
 · simp [binomPmf]
 · intro b hb hne
   have b' := Finset.mem_range.mp hb
   have nez:z-b≠0:=by omega
   simp [binomPmf,zero_pow nez]
 · simp

theorem initial_round_bound {I:Type} [Fintype I] [DecidableEq I] (d:Nat) (hd:2≤d) (hd':d≤16)
  (old:Mat) (F:(I→Owner)→Owner→ℚ)
  (bound:∀p t,F p t ≤ interp (read old (sameRecent p t).card (sameOwner p t).card)) :
  umean (Fin d) (fun x=>umean (I→Fin d) fun f=>F (fun i=>startOwner hd' (f i)) (startOwner hd' x)) ≤
     interp (initial (Fintype.card I) (bins d (Fintype.card I)) (bins 1 (Fintype.card I)) old) := by
  haveI : Nonempty (Fin d) := ⟨⟨0,by omega⟩⟩
  let next (z m:Nat):=interp (read old z m)
  have reduced (x:Fin d) : umean (I→Fin d) (fun f=> F (fun i=>startOwner hd' (f i)) (startOwner hd' x))
      ≤ DP.mixInitial d 1 next (Fintype.card I) := by
    calc _ ≤ umean (I→Fin d) (fun f=>next (Finset.univ.filter (fun i=>f i=x)).card (Finset.univ.filter (fun i=>f i=x)).card) := by
           apply umean_mono;intro f
           have h:=bound (fun i=>startOwner hd' (f i)) (startOwner hd' x)
           rw [(initial_sets hd' f x).1,(initial_sets hd' f x).2] at h
           exact h
         _ = _ := by
           rw [umean_hit_count hd x (fun z=>next z z)]
           unfold DP.mixInitial
           apply Finset.sum_congr rfl;intro z _
           simp only [Nat.cast_one,div_one,at_one]
  exact ((umean_mono reduced).trans_eq (umean_const _ _)).trans (DP.initial_bound d 1 (by omega) (by decide)
    _ (fun _ _ _ _=>interp_nonneg _) (fun _ _ _ _=>le_rfl))

#print axioms initial_round_bound
end F5Caps2833.Occupancy.Round
end

section
namespace F5Caps2833.Occupancy.Round
open ShrincsGolfCandidate.F5_2871
open OccOwner BgsCode OccNumeric OccLocal OccDP OccFirewall
open scoped BigOperators
open Classical
set_option autoImplicit false
set_option maxHeartbeats 2200000
def hit {X : Type} (digits:X→Fin 4→Nat) (w v:X) (d:Fin 4) := digits w d ≤ digits v d
def other {X : Type} (digits:X→Fin 4→Nat) (l:Fin 16) (w:X) (o:{x:Fin 16 // x≠l}×X) (d:Fin 4) :=
  inSibBlock d l o.1.val ∨ (inSameSubtree d l o.1.val ∧ digits w d ≤ digits o.2 d)
def covGL {I X : Type} (digits:X→Fin 4→Nat)
    (p : I → Owner) (t : Owner) (l : Nibble) (r : I → Nibble) (w:X) (wi:I→X) : Prop :=
  ∀d:Fin 4,(∃i,p i=t ∧ priorMeetsGL l (digits w) (r i) (digits (wi i)) d) ∨
    (∀x:Fin 16,inSibBlock d l x → ∃i,(p i).recent=t.recent ∧ p i≠t ∧ r i=x)
def OrdinaryLocal {X : Type} [Fintype X] (digits:X→Fin 4→Nat) (n:Nat→Nat→Nat→Nat) : Prop :=
  ∀ (l:Fin 16) (H O U:Type) [Fintype H] [Fintype O] [Fintype U],
    umean (X × (((H → X) × (O → {x : Fin 16 // x ≠ l} × X)) × (U → {x : Fin 16 // x ≠ l}))) (fun p =>
      if (∀ d : Fin 4, (∃ h : H, hit digits p.1 (p.2.1.1 h) d) ∨
          (∃ o : O, other digits l p.1 (p.2.1.2 o) d) ∨ crossCoversBlock l p.2.2 d)
      then (1:ℚ) else 0) ≤ interp (n (Fintype.card H) (Fintype.card O) (Fintype.card U))
theorem stepGL_round_bound {I X : Type} [Fintype X] [Nonempty X] [Fintype I] [DecidableEq I]
    (digits:X→Fin 4→Nat) (n:Nat→Nat→Nat→Nat) (hlocal:OrdinaryLocal digits n) (p : I → Owner) (t : Owner) (oldMat : Mat)
    (F : (I → Owner) → Owner → ℚ)
    (hF0 : ∀ p' t', 0 ≤ F p' t')
    (hF : ∀ p' t', F p' t' ≤ interp (read oldMat (sameRecent p' t').card (sameOwner p' t').card)) :
    let q := Fintype.card I
    let z := (sameRecent p t).card
    let m := (sameOwner p t).card
    umean Nibble (fun l => umean (I → Nibble) fun r =>
      umean (X) fun w => umean (I → X) fun wi =>
        (if covGL digits p t l r w wi then (1 : ℚ) else 0) * F (fun i => (p i).shift (r i)) (t.shift l)) ≤
      interp (read (step q (bins 16 q) (DP.ordinaryKernel n q) oldMat) z m) := by
  intro q z m
  let M := sameOwner p t
  let Z := sameRecent p t
  let ZM := Z \ M
  let IZ := Finset.univ \ Z
  have hMsubZ : M ⊆ Z := sameOwner_subset p t
  have hZM_card : Fintype.card ZM = z - m := by
    rw [Fintype.card_coe, Finset.card_sdiff_of_subset hMsubZ]
  have hIZ_card : Fintype.card IZ = q - z := by
    rw [Fintype.card_coe, Finset.card_sdiff_of_subset (Finset.subset_univ Z), Finset.card_univ]
  have hM_card : Fintype.card M = m := Fintype.card_coe M
  let eq3 : (I → Nibble) ≃ (M → Nibble) × (ZM → Nibble) × (IZ → Nibble) :=
    { toFun := fun r => (fun i => r i.val, fun i => r i.val, fun i => r i.val)
      invFun := fun ⟨rM, rZM, rIZ⟩ i =>
        if hM : i ∈ M then rM ⟨i, hM⟩
        else if hZ : i ∈ Z then rZM ⟨i, Finset.mem_sdiff.mpr ⟨hZ, hM⟩⟩
        else rIZ ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hZ⟩⟩
      left_inv := fun r => by
        funext i; by_cases hM : i ∈ M
        · simp [hM]
        · by_cases hZ : i ∈ Z <;> simp [hM, hZ]
      right_inv := fun ⟨rM, rZM, rIZ⟩ => by
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · funext ⟨i, hi⟩; simp [hi]
        · funext ⟨i, hi⟩; have h1 := Finset.mem_sdiff.mp hi; simp [h1.1, h1.2]
        · funext ⟨i, hi⟩; have h1 := Finset.mem_sdiff.mp hi
          have hM : i ∉ M := fun hm => h1.2 (hMsubZ hm); simp [hM, h1.2] }
  have hstep : ∀ l : Nibble,
      umean (I → Nibble) (fun r => umean (X) fun w =>
        umean (I → X) fun wi =>
          (if covGL digits p t l r w wi then (1 : ℚ) else 0) * F (fun i => (p i).shift (r i)) (t.shift l)) ≤
      scoreStepGL (fun v o u => interp (n v o u))
        (fun z' m' => interp (read oldMat z' m')) q z m := by
    intro l
    have hF_bound (r : I → Nibble) :
        umean (X) (fun w => umean (I → X) fun wi =>
          (if covGL digits p t l r w wi then (1 : ℚ) else 0) * F (fun i => (p i).shift (r i)) (t.shift l)) ≤
        umean (X) (fun w => umean (M → X) fun wi =>
          if (∀ d : Fin 4, (∃ i : M, priorMeetsGL l (digits w) (r i.val) (digits (wi i)) d) ∨
            (∀ x : Fin 16, inSibBlock d l x → ∃ i : ZM, r i.val = x))
          then (1 : ℚ) else 0) *
        interp (read oldMat
          ((M ∩ hitSet r l).card + (ZM ∩ hitSet r l).card + (IZ ∩ hitSet r l).card)
          ((M ∩ hitSet r l).card + (ZM ∩ hitSet r l).card)) := by
      simp_rw [umean_mul_right]
      have htrans := owner_transition p t r l
      have hF' : F (fun i => (p i).shift (r i)) (t.shift l) ≤
          interp (read oldMat
            ((M ∩ hitSet r l).card + (ZM ∩ hitSet r l).card + (IZ ∩ hitSet r l).card)
            ((M ∩ hitSet r l).card + (ZM ∩ hitSet r l).card)) := by
        have := hF (fun i => (p i).shift (r i)) (t.shift l)
        rwa [htrans.1, htrans.2] at this
      have hcov_eq : umean (X) (fun w => umean (I → X) fun wi =>
            if covGL digits p t l r w wi then (1 : ℚ) else 0) =
          umean (X) (fun w => umean (M → X) fun wi =>
            if (∀ d : Fin 4, (∃ i : M, priorMeetsGL l (digits w) (r i.val) (digits (wi i)) d) ∨
              (∀ x : Fin 16, inSibBlock d l x → ∃ i : ZM, r i.val = x))
            then (1 : ℚ) else 0) := by
        apply umean_congr; intro w; rw [← umean_restrict_finset M]; apply umean_congr; intro wi
        have hiff : covGL digits p t l r w wi ↔
            ∀ d : Fin 4, (∃ i : M, priorMeetsGL l (digits w) (r i.val) (digits (wi i.val)) d) ∨
              (∀ x : Fin 16, inSibBlock d l x → ∃ i : ZM, r i.val = x) := by
          apply forall_congr'; intro d; apply or_congr
          · constructor
            · rintro ⟨i, hi, hm⟩; exact ⟨⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩, hm⟩
            · rintro ⟨⟨i, hi⟩, hm⟩; exact ⟨i, (Finset.mem_filter.mp hi).2, hm⟩
          · apply forall_congr'; intro x; apply imp_congr_right; intro _
            constructor
            · rintro ⟨i, hrec, hne, hlf⟩
              refine ⟨⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrec⟩, ?_⟩⟩, hlf⟩
              intro hm; exact hne (Finset.mem_filter.mp hm).2
            · rintro ⟨⟨i, hi⟩, hlf⟩
              have hsd := Finset.mem_sdiff.mp hi
              refine ⟨i, (Finset.mem_filter.mp hsd.1).2, ?_, hlf⟩
              intro heq; exact hsd.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩)
        simp only [hiff]
      rw [hcov_eq]
      exact mul_le_mul_of_nonneg_left hF' (umean_nonneg fun _ => umean_nonneg fun _ => by split_ifs <;> norm_num)
    refine (umean_mono hF_bound).trans ?_
    rw [← umean_equiv eq3.symm, umean_prod]
    simp_rw [umean_prod]
    have hcM (rM : M → Nibble) (rZM : ZM → Nibble) (rIZ : IZ → Nibble) :
        (M ∩ hitSet (eq3.symm (rM, rZM, rIZ)) l).card = (Finset.univ.filter fun i : M => rM i = l).card := by
      refine Finset.card_bij (fun i hi => ⟨i, (Finset.mem_inter.mp hi).1⟩) ?_ ?_ ?_
      · intro i hi
        have h1 := Finset.mem_inter.mp hi; have h2 := (Finset.mem_filter.mp h1.2).2
        simp only [eq3, Equiv.coe_fn_symm_mk, h1.1, ↓reduceDIte] at h2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩
      · intro a _ b _ h; exact congrArg Subtype.val h
      · intro ⟨i, hi⟩ h; have h2 := (Finset.mem_filter.mp h).2
        refine ⟨i, Finset.mem_inter.mpr ⟨hi, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩, rfl⟩
        simp only [eq3, Equiv.coe_fn_symm_mk, hi, ↓reduceDIte]; exact h2
    have hcZM (rM : M → Nibble) (rZM : ZM → Nibble) (rIZ : IZ → Nibble) :
        (ZM ∩ hitSet (eq3.symm (rM, rZM, rIZ)) l).card = (Finset.univ.filter fun i : ZM => rZM i = l).card := by
      refine Finset.card_bij (fun i hi => ⟨i, (Finset.mem_inter.mp hi).1⟩) ?_ ?_ ?_
      · intro i hi
        have h1 := Finset.mem_inter.mp hi; have hsd := Finset.mem_sdiff.mp h1.1
        have h2 := (Finset.mem_filter.mp h1.2).2
        simp only [eq3, Equiv.coe_fn_symm_mk, hsd.2, hsd.1, ↓reduceDIte] at h2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩
      · intro a _ b _ h; exact congrArg Subtype.val h
      · intro ⟨i, hi⟩ h; have hsd := Finset.mem_sdiff.mp hi; have h2 := (Finset.mem_filter.mp h).2
        refine ⟨i, Finset.mem_inter.mpr ⟨hi, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩, rfl⟩
        simp only [eq3, Equiv.coe_fn_symm_mk, hsd.2, hsd.1, ↓reduceDIte]; exact h2
    have hcIZ (rM : M → Nibble) (rZM : ZM → Nibble) (rIZ : IZ → Nibble) :
        (IZ ∩ hitSet (eq3.symm (rM, rZM, rIZ)) l).card = (Finset.univ.filter fun i : IZ => rIZ i = l).card := by
      refine Finset.card_bij (fun i hi => ⟨i, (Finset.mem_inter.mp hi).1⟩) ?_ ?_ ?_
      · intro i hi
        have h1 := Finset.mem_inter.mp hi; have hsd := Finset.mem_sdiff.mp h1.1
        have hM : i ∉ M := fun hm => hsd.2 (hMsubZ hm)
        have h2 := (Finset.mem_filter.mp h1.2).2
        simp only [eq3, Equiv.coe_fn_symm_mk, hM, hsd.2, ↓reduceDIte] at h2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩
      · intro a _ b _ h; exact congrArg Subtype.val h
      · intro ⟨i, hi⟩ h; have hsd := Finset.mem_sdiff.mp hi
        have hM : i ∉ M := fun hm => hsd.2 (hMsubZ hm); have h2 := (Finset.mem_filter.mp h).2
        refine ⟨i, Finset.mem_inter.mpr ⟨hi, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩, rfl⟩
        simp only [eq3, Equiv.coe_fn_symm_mk, hM, hsd.2, ↓reduceDIte]; exact h2
    have hinner (rM : M → Nibble) (rZM : ZM → Nibble) (rIZ : IZ → Nibble) :
        (umean (X) fun w => umean (M → X) fun wi =>
          if (∀ d : Fin 4, (∃ i : M, priorMeetsGL l (digits w) (eq3.symm (rM, rZM, rIZ) i.val) (digits (wi i)) d) ∨
            (∀ x : Fin 16, inSibBlock d l x → ∃ i : ZM, eq3.symm (rM, rZM, rIZ) i.val = x))
          then (1 : ℚ) else 0) =
        (umean (X) fun w => umean (M → X) fun wi =>
          if (∀ d : Fin 4, (∃ i : M, priorMeetsGL l (digits w) (rM i) (digits (wi i)) d) ∨
            (∀ x : Fin 16, inSibBlock d l x → ∃ i : ZM, rZM i = x))
          then (1 : ℚ) else 0) := by
      apply umean_congr; intro w; apply umean_congr; intro wi
      have hargM (i : M) : eq3.symm (rM, rZM, rIZ) i.val = rM i := by simp [eq3, i.property]
      have hargZM (i : ZM) : eq3.symm (rM, rZM, rIZ) i.val = rZM i := by
        have hsd := Finset.mem_sdiff.mp i.property; simp [eq3, hsd.1, hsd.2]
      simp_rw [hargM, hargZM]
    simp_rw [hcM, hcZM, hcIZ, hinner, umean_mul_left]
    -- Evaluate inner `umean` over `IZ` via `umean_hit_count`!
    have hIZ_ev (rM : M → Nibble) (rZM : ZM → Nibble) :
        umean (IZ → Nibble) (fun rIZ =>
          interp (read oldMat
            ((Finset.univ.filter fun i : M => rM i = l).card +
             (Finset.univ.filter fun i : ZM => rZM i = l).card +
             (Finset.univ.filter fun i : IZ => rIZ i = l).card)
            ((Finset.univ.filter fun i : M => rM i = l).card +
             (Finset.univ.filter fun i : ZM => rZM i = l).card))) =
        ∑ b ∈ Finset.range (q - z + 1), binomPmf (1 / 16) (q - z) b *
          interp (read oldMat
            ((Finset.univ.filter fun i : M => rM i = l).card +
             (Finset.univ.filter fun i : ZM => rZM i = l).card + b)
            ((Finset.univ.filter fun i : M => rM i = l).card +
             (Finset.univ.filter fun i : ZM => rZM i = l).card)) := by
      simpa only [hIZ_card, Nat.cast_ofNat] using umean_hit_count (α := IZ) (d := 16) (by decide) l
        (fun b => interp (read oldMat
          ((Finset.univ.filter fun i : M => rM i = l).card +
           (Finset.univ.filter fun i : ZM => rZM i = l).card + b)
          ((Finset.univ.filter fun i : M => rM i = l).card +
           (Finset.univ.filter fun i : ZM => rZM i = l).card)))
    simp_rw [hIZ_ev]
    -- Apply `umean_hit_fiber` on BOTH `M` (giving `H ⊆ M`, `gO : O → {x ≠ l}`) and `ZM` (giving `A ⊆ ZM`, `gU : U → {x ≠ l}`)!
    rw [umean_hit_fiber (by decide : 2 ≤ 16) l]
    simp_rw [umean_hit_fiber (α := ZM) (by decide : 2 ≤ 16) l]
    -- Swap `umean gO` inside `∑ A`!
    simp_rw [umean_sum, umean_mul_left]
    have hHA_le (H : Finset M) (A : Finset ZM) :
        umean ({i : M // i ∉ H} → {x : Nibble // x ≠ l}) (fun gO =>
          umean ({i : ZM // i ∉ A} → {x : Nibble // x ≠ l}) fun gU =>
            (umean (X) fun w => umean (M → X) fun wi =>
              if (∀ d : Fin 4,
                (∃ i : M, priorMeetsGL l (digits w) (if hi : i ∈ H then l else (gO ⟨i, hi⟩).val) (digits (wi i)) d) ∨
                (∀ x : Fin 16, inSibBlock d l x →
                  ∃ i : ZM, (if hi : i ∈ A then l else (gU ⟨i, hi⟩).val) = x))
              then (1 : ℚ) else 0) *
            (∑ b ∈ Finset.range (q - z + 1), binomPmf (1 / 16) (q - z) b *
              interp (read oldMat
                ((Finset.univ.filter fun i : M => (if hi : i ∈ H then l else (gO ⟨i, hi⟩).val) = l).card +
                 (Finset.univ.filter fun i : ZM => (if hi : i ∈ A then l else (gU ⟨i, hi⟩).val) = l).card + b)
                ((Finset.univ.filter fun i : M => (if hi : i ∈ H then l else (gO ⟨i, hi⟩).val) = l).card +
                 (Finset.univ.filter fun i : ZM => (if hi : i ∈ A then l else (gU ⟨i, hi⟩).val) = l).card)))) ≤
        interp (n H.card (m - H.card) (z - m - A.card)) *
          (∑ b ∈ Finset.range (q - z + 1), binomPmf (1 / 16) (q - z) b *
            interp (read oldMat (H.card + A.card + b) (H.card + A.card))) := by
      have hfH (gO : {i : M // i ∉ H} → {x : Nibble // x ≠ l}) :
          (Finset.univ.filter fun i : M => (if hi : i ∈ H then l else (gO ⟨i, hi⟩).val) = l) = H := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hi : i ∈ H
        · simp [hi]
        · simp [hi, (gO ⟨i, hi⟩).property]
      have hfA (gU : {i : ZM // i ∉ A} → {x : Nibble // x ≠ l}) :
          (Finset.univ.filter fun i : ZM => (if hi : i ∈ A then l else (gU ⟨i, hi⟩).val) = l) = A := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hi : i ∈ A
        · simp [hi]
        · simp [hi, (gU ⟨i, hi⟩).property]
      simp_rw [hfH, hfA, umean_mul_right]
      have htail_nn : 0 ≤ ∑ b ∈ Finset.range (q - z + 1), binomPmf (1 / 16) (q - z) b *
          interp (read oldMat (H.card + A.card + b) (H.card + A.card)) :=
        Finset.sum_nonneg fun b _ => mul_nonneg (binomPmf_inv_nonneg 16 _ _ (by decide)) (interp_nonneg _)
      refine mul_le_mul_of_nonneg_right ?_ htail_nn
      let O := {i : M // i ∉ H}
      let U := {i : ZM // i ∉ A}
      have hHc : Fintype.card H = H.card := Fintype.card_coe H
      have hOc : Fintype.card O = m - H.card := by
        have hMc : M.card = m := by rwa [← Fintype.card_coe]
        rw [Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_coe, hMc]
      have hUc : Fintype.card U = z - m - A.card := by
        have hZMc : ZM.card = z - m := by rwa [← Fintype.card_coe]
        rw [Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_coe, hZMc]
      let W := X
      let eO : (O → {x : Nibble // x ≠ l}) × (O → W) ≃ (O → {x : Nibble // x ≠ l} × W) :=
        (funProdEquiv O {x : Nibble // x ≠ l} W).symm
      let eAll : ((O → {x : Nibble // x ≠ l}) × (U → {x : Nibble // x ≠ l}) × W × (H → W) × (O → W)) ≃
          (W × (((H → W) × (O → {x : Nibble // x ≠ l} × W)) × (U → {x : Nibble // x ≠ l}))) :=
        { toFun := fun ⟨gO, gU, w, wH, wO⟩ => (w, ((wH, eO (gO, wO)), gU))
          invFun := fun ⟨w, ((wH, go), gU)⟩ => ((eO.symm go).1, gU, w, wH, (eO.symm go).2)
          left_inv := fun ⟨gO, gU, w, wH, wO⟩ => by simp [eO]
          right_inv := fun ⟨w, ((wH, go), gU)⟩ => by simp [eO] }
      have hreord :
          umean (O → {x : Nibble // x ≠ l}) (fun gO => umean (U → {x : Nibble // x ≠ l}) fun gU =>
            umean W fun w => umean (M → W) fun wi =>
              if (∀ d : Fin 4,
                (∃ i : M, priorMeetsGL l (digits w) (if hi : i ∈ H then l else (gO ⟨i, hi⟩).val) (digits (wi i)) d) ∨
                (∀ x : Fin 16, inSibBlock d l x →
                  ∃ i : ZM, (if hi : i ∈ A then l else (gU ⟨i, hi⟩).val) = x))
              then (1 : ℚ) else 0) =
          umean (W × (((H → W) × (O → {x : Nibble // x ≠ l} × W)) × (U → {x : Nibble // x ≠ l}))) (fun p =>
            if (∀ d : Fin 4, (∃ h : H, hit digits p.1 (p.2.1.1 h) d) ∨
                (∃ o : O, other digits l p.1 (p.2.1.2 o) d) ∨
                crossCoversBlock l p.2.2 d)
            then (1 : ℚ) else 0) := by
        rw [← umean_equiv eAll]
        simp_rw [umean_split_finset H (A := W)]
        rw [umean_prod]; apply umean_congr; intro gO
        rw [umean_prod]; apply umean_congr; intro gU
        rw [umean_prod]; apply umean_congr; intro w
        rw [umean_prod]; apply umean_congr; intro wH
        apply umean_congr; intro wO
        have hiff : (∀ d : Fin 4,
              (∃ i : M, priorMeetsGL l (digits w) (if hi : i ∈ H then l else (gO ⟨i, hi⟩).val)
                (digits (if hi : i ∈ H then wH ⟨i, hi⟩ else wO ⟨i, hi⟩)) d) ∨
              (∀ x : Fin 16, inSibBlock d l x →
                ∃ i : ZM, (if hi : i ∈ A then l else (gU ⟨i, hi⟩).val) = x)) ↔
            (∀ d : Fin 4, (∃ h : H, hit digits w (wH h) d) ∨
              (∃ o : O, other digits l w (gO o, wO o) d) ∨
              crossCoversBlock l gU d) := by
          apply forall_congr'; intro d
          constructor
          · rintro (⟨i, hi⟩ | hcr)
            · by_cases hmem : i ∈ H
              · left; refine ⟨⟨i, hmem⟩, ?_⟩
                simp only [hmem, ↓reduceDIte, priorMeetsGL] at hi
                rcases hi with hsib | ⟨_, hle⟩
                · exact False.elim (inSibBlock_ne l l d hsib rfl)
                · exact hle
              · right; left; refine ⟨⟨i, hmem⟩, ?_⟩
                simp only [hmem, ↓reduceDIte, priorMeetsGL] at hi
                exact hi
            · right; right; intro x hx
              obtain ⟨i, hi⟩ := hcr x hx
              by_cases hmem : i ∈ A
              · simp only [hmem, ↓reduceDIte] at hi
                exact False.elim (inSibBlock_ne l x d hx hi.symm)
              · simp only [hmem, ↓reduceDIte] at hi
                exact ⟨⟨i, hmem⟩, hi⟩
          · rintro (⟨⟨i, hmem⟩, hh⟩ | ⟨⟨i, hmem⟩, ho⟩ | hcr)
            · left; refine ⟨i, ?_⟩
              simp only [hmem, ↓reduceDIte, priorMeetsGL]
              exact Or.inr ⟨rfl, hh⟩
            · left; refine ⟨i, ?_⟩
              simp only [hmem, ↓reduceDIte, priorMeetsGL]
              exact ho
            · right; intro x hx
              obtain ⟨⟨i, hmem⟩, hi⟩ := hcr x hx
              exact ⟨i, by simp only [hmem, ↓reduceDIte]; exact hi⟩
        simp only [eAll, eO, funProdEquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
        exact if_congr hiff rfl rfl
      rw [hreord]
      have hloc := hlocal l H O U
      rw [hHc, hOc, hUc] at hloc
      exact (umean_fintype_congr _ _ _).trans_le hloc
    calc _ ≤ ∑ H ∈ (Finset.univ : Finset M).powerset,
            ((1 : ℚ) / 16) ^ H.card * ((1 : ℚ) - 1 / 16) ^ (Fintype.card M - H.card) *
            ∑ A ∈ (Finset.univ : Finset ZM).powerset,
              ((1 : ℚ) / 16) ^ A.card * ((1 : ℚ) - 1 / 16) ^ (Fintype.card ZM - A.card) *
              (interp (n H.card (m - H.card) (z - m - A.card)) *
                ∑ b ∈ Finset.range (q - z + 1), binomPmf (1 / 16) (q - z) b *
                  interp (read oldMat (H.card + A.card + b) (H.card + A.card))) := by
          apply Finset.sum_le_sum; intro H _
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          apply Finset.sum_le_sum; intro A _
          exact mul_le_mul_of_nonneg_left (hHA_le H A) (by positivity)
      _ = scoreStepGL (fun v o u => interp (n v o u))
            (fun z' m' => interp (read oldMat z' m')) q z m := by
          rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (Fintype.card M + 1))
            (fun H _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_univ H)))]
          unfold scoreStepGL; rw [hM_card]
          apply Finset.sum_congr rfl; intro v _
          have hA_fib (H : Finset M) (hHv : H.card = v) :
              (∑ A ∈ (Finset.univ : Finset ZM).powerset,
                ((1 : ℚ) / 16) ^ A.card * ((1 : ℚ) - 1 / 16) ^ (Fintype.card ZM - A.card) *
                (interp (n H.card (m - H.card) (z - m - A.card)) *
                  ∑ b ∈ Finset.range (q - z + 1), binomPmf (1 / 16) (q - z) b *
                    interp (read oldMat (H.card + A.card + b) (H.card + A.card)))) =
              ∑ a ∈ Finset.range (z - m + 1),
                binomPmf (1 / 16) (z - m) a * interp (n v (m - v) (z - m - a)) *
                  ∑ b ∈ Finset.range (q - z + 1), binomPmf (1 / 16) (q - z) b *
                    interp (read oldMat (v + a + b) (v + a)) := by
            rw [hHv, ← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (Fintype.card ZM + 1))
              (fun A _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_univ A))), hZM_card]
            apply Finset.sum_congr rfl; intro a _
            have hc : ∑ A ∈ (Finset.univ : Finset ZM).powerset.filter (fun A => A.card = a),
                ((1 : ℚ) / 16) ^ A.card * ((1 : ℚ) - 1 / 16) ^ (z - m - A.card) *
                (interp (n v (m - v) (z - m - A.card)) *
                  ∑ b ∈ Finset.range (q - z + 1), binomPmf (1 / 16) (q - z) b *
                    interp (read oldMat (v + A.card + b) (v + A.card))) =
                ((Finset.univ : Finset ZM).powersetCard a).card •
                  (((1 : ℚ) / 16) ^ a * ((1 : ℚ) - 1 / 16) ^ (z - m - a) *
                   (interp (n v (m - v) (z - m - a)) *
                    ∑ b ∈ Finset.range (q - z + 1), binomPmf (1 / 16) (q - z) b *
                      interp (read oldMat (v + a + b) (v + a)))) := by
              rw [Finset.powersetCard_eq_filter]
              rw [Finset.sum_congr rfl (fun A hA => by rw [(Finset.mem_filter.mp hA).2]), Finset.sum_const]
            rw [hc, Finset.card_powersetCard, Finset.card_univ, hZM_card, nsmul_eq_mul, binomPmf]
            ring
          have hcH : ∑ H ∈ (Finset.univ : Finset M).powerset.filter (fun H => H.card = v),
              ((1 : ℚ) / 16) ^ H.card * ((1 : ℚ) - 1 / 16) ^ (m - H.card) *
              (∑ A ∈ (Finset.univ : Finset ZM).powerset,
                ((1 : ℚ) / 16) ^ A.card * ((1 : ℚ) - 1 / 16) ^ (Fintype.card ZM - A.card) *
                (interp (n H.card (m - H.card) (z - m - A.card)) *
                  ∑ b ∈ Finset.range (q - z + 1), binomPmf (1 / 16) (q - z) b *
                    interp (read oldMat (H.card + A.card + b) (H.card + A.card)))) =
              ((Finset.univ : Finset M).powersetCard v).card •
                (((1 : ℚ) / 16) ^ v * ((1 : ℚ) - 1 / 16) ^ (m - v) *
                 ∑ a ∈ Finset.range (z - m + 1),
                   binomPmf (1 / 16) (z - m) a * interp (n v (m - v) (z - m - a)) *
                     ∑ b ∈ Finset.range (q - z + 1), binomPmf (1 / 16) (q - z) b *
                       interp (read oldMat (v + a + b) (v + a))) := by
            rw [Finset.powersetCard_eq_filter]
            rw [Finset.sum_congr rfl (fun H hH => by
              have hHv := (Finset.mem_filter.mp hH).2
              rw [hA_fib H hHv, hHv]), Finset.sum_const]
          rw [hcH, Finset.card_powersetCard, Finset.card_univ, hM_card, nsmul_eq_mul, binomPmf]
          ring
  have h1 := (umean_mono hstep).trans_eq (umean_const _ _)
  have hz : z ≤ q := Finset.card_le_univ _
  have hm : m ≤ z := Finset.card_le_card hMsubZ
  exact h1.trans (DP.ordinary_bound n q z m hz hm (fun _ _ _ _ => interp_nonneg _) (fun _ _ _ _ => le_rfl)
    (fun _ _ _ _ => interp_nonneg _) (fun _ _ _ _ => le_rfl))

#print axioms stepGL_round_bound
end F5Caps2833.Occupancy.Round
end

section
namespace F5Caps2833.Occupancy
open ShrincsGolfCandidate.F5_2871.OccOwner ShrincsGolfCandidate.F5_2871.OccLocal
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1500000
def divergence (l:Fin 16) (e:{x:Fin 16 // x≠l}) := divDepth4 l e.val
private theorem ordinary_pattern : ∀ (l x:Fin 16), x≠l → ∀j:Fin 4,
  (inSibBlock j l x ↔ j=divDepth4 l x) ∧ (inSameSubtree j l x ↔ j<divDepth4 l x) := by decide +kernel
theorem divergence_size (l:Fin 16) (d:Fin 4) : frequency (divergence l) d=2^(3-d.val) := by
   change (Finset.univ.filter fun e:{x:Fin 16 // x≠l}=>divDepth4 l e.val=d).card=_
   revert l d
   decide +kernel
theorem other_initial_segment {W:Type} (digits:W→Fin 4→Nat) (l:Fin 16) (t w:W) (x:{e:Fin 16 //e≠l}) (s:Finset (Fin 4)) :
   (∀ j∈s,¬Round.other digits l t (x,w) j) ↔
   (divergence l x ∉s ∧ ∀j∈s,j<divergence l x→digits w j<digits t j) := by
   have p:=ordinary_pattern l x.val x.property
   change _ ↔ divDepth4 l x.val∉s ∧ _
   constructor
   · intro h
     constructor
     · intro hm
       exact h _ hm (Or.inl ((p _).1.2 rfl))
     · intro j hj hjd
       by_contra! hle
       exact h j hj (Or.inr ⟨(p j).2.2 hjd,hle⟩)
   · rintro ⟨hm,h⟩ j hj (sib|⟨same,le⟩)
     · exact hm ((p j).1.1 sib ▸ hj)
     · exact (Nat.not_le_of_lt (h j hj ((p j).2.1 same))) le

open Classical in
theorem other_rectangles {W:Type} [Fintype W] (digits:W→Fin 4→Nat) (wt:W→Nat) (l:Fin 16) (t:W) (s:Finset (Fin 4)) :
 (∑ e:{x:Fin 16 //x≠l},∑ w:W,(wt w:ℤ)*(if ∀j∈s,¬Round.other digits l t (e,w) j then 1 else 0)) =
 ∑ d:Fin 4,(2^(3-d.val):ℕ)*(if d∈s then (0:ℤ) else
   ∑ w:W,(wt w:ℤ)*(if ∀j∈s,j<d→digits w j<digits t j then 1 else 0)) := by
 let f (d:Fin 4) : ℤ := if d∈s then 0 else
   ∑ w:W,(wt w:ℤ)*(if ∀j∈s,j<d→digits w j<digits t j then 1 else 0)
 calc _=∑ e:{x:Fin 16 //x≠l}, f (divergence l e) := by
         apply Finset.sum_congr rfl;intro e _
         simp_rw [other_initial_segment]
         unfold f;split <;> rename_i h <;> simp [h]
      _=∑d:Fin 4,(frequency (divergence l) d:ℤ)*f d := by_frequency (divergence l) f
      _=_ := by simp only [divergence_size,f]
#print axioms other_rectangles
end F5Caps2833.Occupancy
end

section
namespace F5Caps2833.Occupancy
open ShrincsGolfCandidate.F5_2871.OccOwner
open ShrincsGolfCandidate.F5_2871.BgsCode ShrincsGolfCandidate.F5_2871.OccFirewall
set_option autoImplicit false
set_option maxHeartbeats 1500000
def owner (t:Receipt) : Nat → Owner
 | 0=>⟨0,t.initialOwner⟩
 | k+1=>(owner t k).shift (ed t k)
theorem owner_addr (t:Receipt) : ∀k,(owner t k).addr=ownerNat t k
 | 0=>by simp [owner,Owner.addr,ownerNat]
 | k+1=>by rw [owner,Owner.shift_addr,owner_addr t k];rfl
theorem owner_iff (h t:Receipt) (r:Nat) : owner h r=owner t r ↔ ownerNat h r=ownerNat t r := by
   rw [←owner_addr,←owner_addr]
   exact ⟨congrArg Owner.addr,fun h=>Owner.addr_injective h⟩
theorem recent_addr (h:Receipt) (r:Nat) : (owner h r).recent.val=ownerNat h r%16 := by
   rw [←owner_addr];unfold Owner.addr
   have b:=(owner h r).recent.isLt
   simp [Nat.add_mod,Nat.mod_eq_of_lt b]
def regularDigits (r:Fin 12) (t:Receipt) (k:Fin 4) := t.digit r ⟨k.val,by omega⟩
private theorem ordinary_meets (h t:Receipt) (r:Fin 12) (ne:r.val≠11) (k:Fin 4) :
 meets t h r ⟨k.val,by omega⟩ ↔ priorMeetsGL (t.edge r) (regularDigits r t) (h.edge r) (regularDigits r h) k := by
   have hk:=k.isLt
   simp only [meets,depth,ne,↓reduceIte,Fin.val_mk,show ¬k.val=4 by omega,block,
     show 4-(k.val+1)=3-k.val by omega,priorMeetsGL,inSibBlock,inSameSubtree,regularDigits]
noncomputable def history {I:Type} [Fintype I] (h:I→Receipt) :=
  List.ofFn fun z:Fin (Fintype.card I)=>h ((Fintype.equivFin I).symm z)
theorem ordinary_project {I:Type} [Fintype I] (h:I→Receipt) (t:Receipt) (r:Fin 12)
    (ne:r.val≠11) (all:∀k:Fin 4,rowDirect (history h) t r ⟨k.val,by omega⟩) :
 Round.covGL (regularDigits r) (fun i=>owner (h i) r.val) (owner t r.val)
     (t.edge r) (fun i=>(h i).edge r) t h := by
  intro k
  rcases all k with ⟨d,hd,_,eq,m⟩|⟨_,cs⟩
  · rw [history,List.mem_ofFn] at hd
    rcases hd with ⟨z,rfl⟩
    exact Or.inl ⟨_,(owner_iff ..).2 eq,(ordinary_meets _ _ _ ne k).1 m⟩
  · right;intro x hx
    have hh : block r ⟨k.val,by omega⟩ x=(block r ⟨k.val,by omega⟩ (t.edge r) ^^^ 1) := by
      simpa only [block,depth,ne,↓reduceIte,Fin.val_mk,inSibBlock,show 4-(k.val+1)=3-k.val by omega] using hx
    rcases cs x hh with ⟨d,hd,_,rec,diff,e⟩
    rw [history,List.mem_ofFn] at hd;rcases hd with ⟨z,rfl⟩
    exact ⟨_,Fin.ext (by rwa [recent_addr,recent_addr]),fun same=>diff ((owner_iff ..).1 same),e⟩

#print axioms ordinary_project
end F5Caps2833.Occupancy
end

section
namespace F5Caps2833.Occupancy.Replay
open ShrincsGolfCandidate.F5_2871.OccOwner ShrincsGolfCandidate.F5_2871.OccFirewall
open ShrincsGolfCandidate.F5_2871.BgsCode ShrincsGolfCandidate.F5_2871.OccNumeric ShrincsGolfCandidate.F5_2871.OccLocal
open Round
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open Classical
theorem cutoff_one_price : interp unit = 1 := by unfold interp;exact div_self (ne_of_gt unit_pos)

theorem cutoff_event_le_one {Y:Type} [Fintype Y] (e:Y→Prop) :
 umean Y (fun y=>if e y then (1:ℚ) else 0)≤1 := by
   by_cases h:Fintype.card Y=0
   · unfold umean;simp [h]
   · haveI : Nonempty Y:=Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero h)
     exact umean_le_one_of_ind _

#print axioms cutoff_event_le_one
end
end F5Caps2833.Occupancy.Replay
end

section
namespace F5Caps2833.Occupancy
open ShrincsGolfCandidate.F5_2871.OccOwner ShrincsGolfCandidate.F5_2871.BgsCode
set_option autoImplicit false
set_option maxHeartbeats 1500000
private abbrev gCoord {s:GuardShape} (hs:s.depth<5) (k:Coordinate s) : Fin 5 := ⟨k.val,by have := k.isLt;omega⟩
def gExp (r:Fin 12) {s:GuardShape} (hs:s.depth<5) (t:Receipt) (k:Coordinate s) := t.digit r (gCoord hs k)
def gEdge (r:Fin 12) (s:GuardShape) (t:Receipt) : Edge s :=
 ⟨(t.edge r).val%(2^s.depth),Nat.mod_lt _ (Nat.two_pow_pos _)⟩
theorem guard_project {I:Type} [Fintype I] (h:I→Receipt) (t:Receipt) (r:Fin 12) (s:GuardShape)
 (guard:r.val=5 ∨ r.val=11) (depth_ok:s.depth=depth r) (hs:s.depth<5)
 (tbound:(t.edge r).val<2^s.depth) (hbound:∀ i,((h i).edge r).val<2^s.depth)
 (all:∀k:Coordinate s,rowDirect (history h) t r (gCoord hs k)) :
 Round.covG s (gExp r hs) (fun i=>owner (h i) r.val) (owner t r.val)
     (gEdge r s t) (fun i=>gEdge r s (h i)) t h := by
 intro k
 rcases all k with ⟨d,hd,_,eq,m⟩|⟨bad,_⟩
 · rw [history,List.mem_ofFn] at hd
   rcases hd with ⟨z,rfl⟩
   let i:=(Fintype.equivFin I).symm z
   refine ⟨i,(owner_iff ..).2 eq,?_⟩
   have hsub : s.depth-1-k.val=depth r-(k.val+1) := by omega
   unfold meets at m
   unfold Round.prior
   change (if k.val=s.depth then gEdge r s (h i)=gEdge r s t ∧ _
     else pathChild k (gEdge r s (h i))=(pathChild k (gEdge r s t) ^^^ 1) ∨ _) 
   by_cases terminal:k.val=s.depth
   · rw [if_pos terminal]
     have hkr:(gCoord hs k).val=depth r:=terminal.trans depth_ok
     rw [if_pos hkr] at m
     exact ⟨congrArg (fun e:Fin 16=>(⟨e.val%2^s.depth,Nat.mod_lt _ (Nat.two_pow_pos _)⟩:Edge s)) m.1,m.2⟩
   · rw [if_neg terminal]
     have hkr:(gCoord hs k).val≠depth r:=fun e=>terminal (e.trans depth_ok.symm)
     rw [if_neg hkr] at m
     simpa only [pathChild,gEdge,Fin.val_mk,Nat.mod_eq_of_lt tbound,Nat.mod_eq_of_lt (hbound i),hsub,gExp,gCoord,block] using m
 · rcases guard with h|h
   · exact False.elim (bad.1 h)
   · exact False.elim (bad.2 h)
#print axioms guard_project
end F5Caps2833.Occupancy
end

section
namespace F5Caps2833.Occupancy.Round
open ShrincsGolfCandidate.F5_2871.OccOwner
open ShrincsGolfCandidate.F5_2871.BgsCode ShrincsGolfCandidate.F5_2871.OccFirewall
set_option autoImplicit false
def promote (t p:Owner) : Owner := if p.recent=t.recent then t else p
theorem promote_recent (p t:Owner) : (promote t p).recent=p.recent := by
   unfold promote;split <;> simp_all
theorem promote_eq_iff (p t:Owner) : promote t p=t ↔ p.recent=t.recent := by
   unfold promote;split <;> rename_i h
   · simp [h]
   · refine ⟨fun eq=>by rw [eq],fun rec=>False.elim (h rec)⟩
theorem promote_shift (p t:Owner) (e:Nibble) : (promote t p).shift e=p.shift e :=
  Owner.shift_eq.mpr ⟨promote_recent _ _,rfl⟩
theorem promote_sets {I:Type} [Fintype I] [DecidableEq I] (p:I→Owner) (t:Owner) :
   sameOwner (fun i=>promote t (p i)) t = sameRecent p t ∧
   sameRecent (fun i=>promote t (p i)) t = sameRecent p t := by
   constructor <;> ext i <;> simp [sameOwner,sameRecent,promote_eq_iff,promote_recent]
private theorem nonempty_sibling : ∀ (l:Fin 16) (d:Fin 4),∃x:Fin 16,inSibBlock d l x := by decide +kernel

/-- Promoting matching-recent donors preserves all direct round coverage. In a covered cross
sibling block, any of its promoted donors directly meets the sibling regardless of its rank. -/
theorem promote_round {I X:Type} (digits:X→Fin 4→Nat) (p:I→Owner) (t:Owner) (l:Nibble)
   (edges:I→Nibble) (w:X) (wi:I→X) (ok:covGL digits p t l edges w wi) :
   covGL digits (fun i=>promote t (p i)) t l edges w wi := by
   intro d
   rcases ok d with ⟨i,same,m⟩|all
   · exact Or.inl ⟨i,(promote_eq_iff _ _).2 (congrArg Owner.recent same),m⟩
   · obtain ⟨x,hx⟩:=nonempty_sibling l d
     obtain ⟨i,rec,_,e⟩:=all x hx
     exact Or.inl ⟨i,(promote_eq_iff _ _).2 rec,Or.inl (e ▸ hx)⟩

/-- The suffix after the first ordinary row may depend on all next owners and any auxiliary
values: the shifted states are exactly equal for every sample. -/
theorem promote_suffix {I X:Type} (digits:X→Fin 4→Nat) (p:I→Owner) (t:Owner) (l:Nibble)
   (edges:I→Nibble) (w:X) (wi:I→X) (suffix:(I→Owner)→Owner→Prop)
   (ok:covGL digits p t l edges w wi ∧ suffix (fun i=>(p i).shift (edges i)) (t.shift l)) :
   covGL digits (fun i=>promote t (p i)) t l edges w wi ∧
   suffix (fun i=>(promote t (p i)).shift (edges i)) (t.shift l) := by
   exact ⟨promote_round _ _ _ _ _ _ _ ok.1,by simpa only [promote_shift] using ok.2⟩
#print axioms promote_suffix
end F5Caps2833.Occupancy.Round
end

section
namespace F5Caps2833.Occupancy
open ShrincsGolfCandidate.F5_2871.OccOwner ShrincsGolfCandidate.F5_2871.BgsCode
open scoped BigOperators
open Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

variable {W D:Type} [Fintype W] [Fintype D] [DecidableEq D]
def rectangle (w:W→Nat) (d:W→D→Nat) (t:W) (s:Finset D) :=
    ∑x:W,if ∀i∈s,d x i<d t i then w x else 0
private theorem rectangle_int (w:W→Nat) (d:W→D→Nat) (t:W) (s:Finset D) :
 (rectangle w d t s:ℤ)=∑x:W,(w x:ℤ)*(if ∀i∈s,d x i<d t i then 1 else 0) := by
   unfold rectangle;rw [Nat.cast_sum]
   apply Finset.sum_congr rfl;intro x _
   split <;> simp_all
theorem mass_less (w:W→Nat) (d:W→D→Nat) (t:W) (s:Finset D) :
 mass w (fun x i=>d t i≤d x i) s=(rectangle w d t s:ℤ) := by
   rw [rectangle_int];simp only [mass,not_le]

def otherRectangle {n:Nat} (w:W→Nat) (d:W→Fin n→Nat) (t:W) (s:Finset (Fin n)) (band:Fin n→Nat) :=
 ∑ i:Fin n,band i*(if i∈s then 0 else rectangle w d t (s.filter (fun j => j < i)))

private theorem otherRectangle_int {n:Nat} (w:W→Nat) (d:W→Fin n→Nat) (t:W) (s:Finset (Fin n)) (band:Fin n→Nat) :
 (otherRectangle w d t s band:ℤ)=
  ∑ i:Fin n,(band i:ℤ)*(if i∈s then (0:ℤ) else
       ∑ x:W,(w x:ℤ)*(if ∀ j ∈ s, j < i → d x j < d t j then 1 else 0)) := by
   unfold otherRectangle;rw [Nat.cast_sum]
   apply Finset.sum_congr rfl;intro i _
   rw [Nat.cast_mul]
   split <;> rename_i h
   · simp [h]
   · simp only [h,↓reduceIte,rectangle_int,Finset.mem_filter,and_imp]

theorem ordinary_alternate (w:W→Nat) (d:W→Fin 4→Nat) (l:Fin 16) (t:W) (s:Finset (Fin 4)) :
 (∑ e:{x:Fin 16 // x≠l},mass w (fun x=>Round.other d l t (e,x)) s)=
 (otherRectangle w d t s (fun i=>2^(3-i.val)):ℤ) := by
 rw [otherRectangle_int]
 unfold mass
 convert other_rectangles d w l t s using 1 <;> congr! 8 <;> first | apply Subsingleton.elim | split <;> simp_all

theorem guard_alternate (last:Bool) (w:W→Nat) (d:W→Coordinate (guardShape last)→Nat) (l:Edge (guardShape last))
 (t:W) (s:Finset (Coordinate (guardShape last))) :
 (∑ e:{x:Edge (guardShape last)// x≠l},mass w (fun x=>Round.otherG d l t (e,x)) s)=
 (otherRectangle w d t s (fun i=>if i.val=(guardShape last).depth then 0 else 2^((guardShape last).depth-1-i.val)):ℤ) := by
 rw [otherRectangle_int]
 unfold mass
 convert guard_other_rectangles last d w l t s using 1 <;> congr! 8 <;> first | apply Subsingleton.elim | split <;> simp_all
#print axioms ordinary_alternate
#print axioms guard_alternate
end
end F5Caps2833.Occupancy
end
