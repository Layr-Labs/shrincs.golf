import ShrincsGolfCandidate.Caps2833.Occupancy.SiteCard
import ShrincsGolfCandidate.Caps2833.Occupancy.Filter
import ShrincsGolfCandidate.F5_2871.OccComplete
import ShrincsGolfCandidate.Caps2833.Occupancy.CellAudit1R9B0
import ShrincsGolfCandidate.Caps2833.Occupancy.CDFCore
import ShrincsGolfCandidate.Caps2833.Occupancy.RowWeights
import ShrincsGolfCandidate.Caps2833.Occupancy.RankBounds
import ShrincsGolfCandidate.Caps2833.Occupancy.RawAcceptance

set_option Elab.async false

section
namespace F5Caps2833.Occupancy
open F5Caps2833.Address F5Caps2833.PositionMass
open ShrincsGolfCandidate.F5_2871.OccFirewall ShrincsGolfCandidate.F5_2871.OccNumeric
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
noncomputable section
open Classical

def sameList {I : Type} [Fintype I] (p : Site) (dec:Accepted→Receipt)
    (f:I→{x : Accepted // fromSite p x}) :=
 List.ofFn fun i:Fin (Fintype.card I)=>dec (f ((Fintype.equivFin I).symm i)).val

theorem sameList_mem {I : Type} [Fintype I] (p : Site) (dec:Accepted→Receipt)
    (f:I→{x : Accepted // fromSite p x}) (d : Receipt) : d∈sameList p dec f ↔ ∃i,d=dec (f i).val := by
   simp only [sameList,List.mem_ofFn]
   constructor
   · rintro ⟨i,hi⟩;exact ⟨_,hi.symm⟩
   · rintro ⟨i,rfl⟩;exact ⟨(Fintype.equivFin I) i,by simp⟩

theorem cut_history (dec : Accepted→Receipt) (consistent : ∀a,(dec a).pos=a.1.1)
    (p : Site) (s : Finset (Fin life)) (x : arrangements (fromSite p) s)
    (t : Receipt) (ht : t.pos=p) :
    bgsCoveredList (List.ofFn (fun i=>dec (join (fromSite p) s x i))) t ↔
      bgsCoveredList (sameList p dec x.1) t := by
  apply cover_iff_same_site
  intro d hd
  rw [sameList_mem,List.mem_ofFn]
  constructor
  · rintro ⟨i,rfl⟩
    by_cases hi : i∈s
    · exact ⟨⟨i,hi⟩,by simp [join,hi]⟩
    · exfalso;apply (x.2 ⟨i,hi⟩).property
      rw [consistent,ht] at hd
      simp only [join,hi,↓reduceDIte] at hd
      exact hd
  · rintro ⟨i,rfl⟩;exact ⟨i.val,by simp [join,i.property]⟩

def sameSiteEvent {I : Type} [Fintype I] (dec : Accepted→Receipt) (p : Site)
    (f : I→{a:Accepted // fromSite p a}) : ℚ :=
  average fun t:Gated p×Tail =>
    if bgsCoveredList (sameList p dec f) (dec (⟨p,t.1⟩,t.2)) then 1 else 0

theorem strata_cost (dec : Accepted→Receipt) (consistent : ∀a,(dec a).pos=a.1.1)
    (p : Site) (s : Finset (Fin life)) :
    average (fun x : arrangements (fromSite p) s =>siteEvent dec p (join (fromSite p) s x))=
      average (sameSiteEvent (I:=s) dec p) := by
  change umean _ _=umean _ _
  rw [umean_prod]
  apply umean_congr
  intro f
  calc _ = umean _ (fun _ : {i:Fin life // i∉s}→{a:Accepted // ¬fromSite p a} => sameSiteEvent dec p f) := by
          apply umean_congr;intro g
          unfold siteEvent sameSiteEvent
          change umean _ _=umean _ _
          apply umean_congr;intro t
          unfold loadEvent
          rw [cut_history dec consistent p s (f,g) _ (consistent _)]
       _ = _ := umean_const .. 

/-- All off-site history contents are integrated out. The remaining obligation is exactly
the local game for q independent same-site donors and one fresh same-site target. -/
theorem coverage_of_same_site (dec : Accepted → Receipt) (consistent : ∀a,(dec a).pos=a.1.1)
    (bound : ∀ (p : Site) (s:Finset (Fin life)), s.card<68 →
      average (sameSiteEvent (I:=s) dec p) ≤ routeFour (decide (deep p)) s.card) :
    freshCoverage dec ≤ rawPrice := by
  apply coverage_of_loads;intro p s hs
  exact (strata_cost dec consistent p s).trans_le (bound p s hs)

#print axioms coverage_of_same_site
end
end F5Caps2833.Occupancy
end

section
namespace F5Caps2833.Occupancy
open ShrincsGolfCandidate.F5_2871.OccFirewall
open scoped BigOperators
set_option autoImplicit false
noncomputable section
open Classical
def indicator (p : Prop) : ℚ := if p then 1 else 0
theorem indicator_nonneg (p : Prop) : 0 ≤ indicator p := by unfold indicator;split <;> norm_num

theorem swap_average {A B : Type} [Fintype A] [Fintype B] (f : A → B → ℚ) :
   umean A (fun a=>umean B (fun b=>f a b))=umean B (fun b=>umean A (fun a=>f a b)) := by
   unfold umean
   simp_rw [←Finset.sum_div]
   rw [Finset.sum_comm]
   ring

/-- Only the BU flags must depend on disjoint halves. The direct-coverage events may
depend on every bit of both halves. Their conditional costs are uniform in the indicated half. -/
theorem four_cost {A B : Type} [Fintype A] [Fintype B]
    (good full upper lower : A → B → Prop) (u:A→Prop) (l:B→Prop)
    (b v pU pL : ℚ) (hb : 0≤b) (hU : 0≤pU) (hL : 0≤pL)
    (point : ∀ a t,good a t → full a t ∨ (u a ∧ lower a t) ∨ (l t ∧ upper a t) ∨ (u a ∧ l t))
    (both : umean (A×B) (fun x=>indicator (full x.1 x.2)) ≤ v)
    (ubu : umean A (fun a=>indicator (u a)) ≤ b) (lbu : umean B (fun t=>indicator (l t)) ≤ b)
    (lo : ∀a,umean B (fun t=>indicator (lower a t)) ≤ pL)
    (hi : ∀t,umean A (fun a=>indicator (upper a t)) ≤ pU) :
    umean (A×B) (fun x=>indicator (good x.1 x.2)) ≤ v+b*pL+b*pU+b*b := by
  let fullF : A×B→ℚ:= fun x=>indicator (full x.1 x.2)
  let loF : A×B→ℚ:= fun x=>indicator (u x.1)*indicator (lower x.1 x.2)
  let hiF : A×B→ℚ:= fun x=>indicator (l x.2)*indicator (upper x.1 x.2)
  let buF : A×B→ℚ:= fun x=>indicator (u x.1)*indicator (l x.2)
  have bd (x:A×B) : indicator (good x.1 x.2)≤fullF x+loF x+hiF x+buF x := by
    have := point x.1 x.2
    unfold fullF loF hiF buF indicator
    split_ifs <;> norm_num at * <;> tauto
  have blo : umean (A×B) loF ≤ b*pL := by
    rw [umean_prod];unfold loF
    simp_rw [umean_mul_left]
    calc _ ≤ umean A (fun a=>indicator (u a)*pL) :=
            umean_mono fun a=>mul_le_mul_of_nonneg_left (lo a) (indicator_nonneg _)
         _ = _ := umean_mul_right _ _
         _ ≤ _ := mul_le_mul_of_nonneg_right ubu hL
  have bhi : umean (A×B) hiF ≤ b*pU := by
    rw [umean_prod];unfold hiF
    rw [swap_average]
    simp_rw [umean_mul_left]
    calc _ ≤ umean B (fun t=>indicator (l t)*pU) :=
            umean_mono fun t=>mul_le_mul_of_nonneg_left (hi t) (indicator_nonneg _)
         _ = _ := umean_mul_right _ _
         _ ≤ _ := mul_le_mul_of_nonneg_right lbu hU
  have bbu : umean (A×B) buF ≤ b*b := by
    unfold buF;rw [umean_prod_mul (fun a=>indicator (u a)) (fun t=>indicator (l t))]
    exact mul_le_mul ubu lbu (umean_nonneg fun t=>indicator_nonneg _) hb
  calc _ ≤ umean (A×B) (fun x=>fullF x+loF x+hiF x+buF x) := umean_mono bd
       _ = umean (A×B) fullF +umean (A×B) loF+umean (A×B) hiF+umean (A×B) buF := by
            simp_rw [umean_add]
       _ ≤ _ := add_le_add (add_le_add (add_le_add both blo) bhi) bbu
#print axioms four_cost
end
end F5Caps2833.Occupancy
end

section
namespace F5Caps2833.Occupancy
open F5Caps2833.Address F5Caps2833.PositionMass F5Caps2833.WeightedMass
open F5Caps2839.BiasedLaw ShrincsGolfCandidate.F5_2871.OccFirewall
open scoped BigOperators
open Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
private def fieldFunctionProduct (I A B:Type) : (I→A×B) ≃ (I→A)×(I→B) where
  toFun f:=(fun i=>(f i).1,fun i=>(f i).2)
  invFun z:=fun i=>(z.1 i,z.2 i)
  left_inv _:=rfl
  right_inv _:=rfl

def siteRoute (p:Site) : Bool := !decide (deep p)
def finBits (n:Nat) : Fin (2^n) ≃ BitVec n := ⟨BitVec.ofFin,BitVec.toFin,fun _=>rfl,fun _=>rfl⟩
def siteFields (p:Site) := (finBits 191).trans (Tape.splitEquiv (siteRoute p))
def fieldDecoder (read : (p:Site)→Tape.Fields (siteRoute p)→Receipt) : Accepted→Receipt :=
   fun a=>read a.1.1 (siteFields a.1.1 a.2)
private theorem nonempty_gate (p:Site) : Nonempty (Gated p) := Fintype.card_pos_iff.mp
  (by rw [gated_fibers];split <;> decide)

def fieldHistory {I:Type} [Fintype I] (p:Site) (read:Tape.Fields (siteRoute p)→Receipt)
 (f:I→Tape.Fields (siteRoute p)) :=
 List.ofFn fun i:Fin (Fintype.card I)=>read (f ((Fintype.equivFin I).symm i))
def fieldCost {I:Type} [Fintype I] (p:Site) (read:Tape.Fields (siteRoute p)→Receipt) : ℚ :=
 umean (I→Tape.Fields (siteRoute p)) fun f=>umean (Tape.Fields (siteRoute p)) fun y=>
   if bgsCoveredList (fieldHistory p read f) (read y) then 1 else 0

/-- All gate preimages are retained in the actual conditional measure. Their pushforward to the
concrete decoder fields is the untouched finite product of independent rank, edge and owner draws. -/
theorem conditional_fields {I:Type} [Fintype I] (p:Site)
    (read:(p:Site)→Tape.Fields (siteRoute p)→Receipt) :
    average (sameSiteEvent (I:=I) (fieldDecoder read) p)=fieldCost (I:=I) p (read p) := by
   let K:=Tape.Fields (siteRoute p)
   let E : {a:Accepted // fromSite p a} ≃ Gated p×K := (siteEquiv p).trans ((Equiv.refl _).prodCongr (siteFields p))
   let J : (I→{a:Accepted // fromSite p a}) ≃ (I→Gated p)×(I→K) :=
     (Equiv.arrowCongr (Equiv.refl _) E).trans (fieldFunctionProduct I (Gated p) K)
   haveI : Nonempty (Gated p):=nonempty_gate p
   change umean _ _=_
   rw [←umean_equiv J.symm,umean_prod]
   apply Eq.trans _ (umean_const (I→Gated p) (fieldCost (I:=I) p (read p)))
   apply umean_congr;intro g
   unfold fieldCost
   apply umean_congr;intro f
   unfold sameSiteEvent
   change umean (Gated p×Tail) _=umean K _
   rw [umean_prod]
   apply Eq.trans _ (umean_const (Gated p) _)
   apply umean_congr;intro _
   rw [←umean_equiv (siteFields p).symm]
   apply umean_congr;intro y
   have h: sameList p (fieldDecoder read) (J.symm (g,f)) = fieldHistory p (read p) f := by
      unfold sameList fieldHistory
      congr 1;funext i
      change read p (siteFields p ((siteFields p).symm (f _)))=_
      rw [Equiv.apply_symm_apply];rfl
   rw [h]
   change (if bgsCoveredList _ (read p (siteFields p ((siteFields p).symm y))) then _ else _) = _
   rw [Equiv.apply_symm_apply]

#print axioms conditional_fields
end
end F5Caps2833.Occupancy
end

section
namespace F5Caps2833.Occupancy
set_option autoImplicit false
set_option maxHeartbeats 1500000
abbrev ed (h : Receipt) (i : Nat) := h.edge ⟨i%12,Nat.mod_lt _ (by decide)⟩

theorem subsequent (h : Receipt) (i : Nat) :
    ownerNat h (i+2)=(ed h i).val*16+(ed h (i+1)).val := by
  change ((ownerNat h i %16 *16+(ed h i).val)%16)*16+(ed h (i+1)).val=_
  have b := (ed h i).isLt
  simp [Nat.add_mod,Nat.mod_eq_of_lt b]

def fan (hist : List Receipt) (p : Site) (i : Nat) : Prop :=
  ∃ x : Fin 16, ∀ y : Fin 16, ∃ d ∈ hist, d.pos=p ∧ ed d i=x ∧ ed d (i+1)=y

def upperBU (hist : List Receipt) (p : Site) := ∃ i : Fin 4, fan hist p i.val
def lowerBU (hist : List Receipt) (p : Site) := ∃ i : Fin 4, fan hist p (6+i.val)

theorem fan_of_visited {hist : List Receipt} {p : Site} (i o : Nat)
    (all : ∀y:Fin 16, visited hist p (i+2) (childOwner o y.val)) : fan hist p i := by
  refine ⟨⟨o%16,Nat.mod_lt _ (by decide)⟩,?_⟩
  intro y;rcases all y with ⟨d,hd,hp,ho⟩
  rw [subsequent] at ho;unfold childOwner at ho
  have b := (ed d (i+1)).isLt; have by' := y.isLt
  exact ⟨d,hd,hp,Fin.ext (by change (ed d i).val = o%16;omega), Fin.ext (by omega)⟩

private theorem drop_one (hist : List Receipt) (p : Site) (k : Nat) (small : k≤9) (outside : k+1≠6)
    (ih : ∀o,knownRev hist p k o → visited hist p (11-k) o) (hf : ¬fan hist p (9-k)) :
    ∀o,knownRev hist p (k+1) o → visited hist p (11-(k+1)) o := by
  intro o h;rw [knownRev,if_neg outside,if_pos (by omega : k+1≤11)] at h
  rcases h with direct | all
  · exact direct
  · exfalso;apply hf;apply fan_of_visited (9-k) o
    intro y
    have := ih _ (all y)
    rwa [show 9-k+2=11-k by omega]

theorem lower_known (hist : List Receipt) (p : Site) (none : ¬lowerBU hist p) :
    ∀ k, k≤4 → ∀o,knownRev hist p k o → visited hist p (11-k) o := by
  intro k
  induction k with
  | zero => intro _ _ hk;exact hk
  | succ k ih =>
    intro hk
    apply drop_one hist p k (by omega) (by omega) (ih (by omega))
    intro pair;apply none;use ⟨3-k,by omega⟩
    simpa only [show 6+(3-k)=9-k by omega] using pair

theorem upper_known (hist : List Receipt) (p : Site) (none : ¬upperBU hist p) :
    ∀ i, i≤4 → ∀o,knownRev hist p (6+i) o → visited hist p (5-i) o := by
  intro i
  induction i with
  | zero => intro _ _ hk;simpa only [Nat.add_zero,knownRev,↓reduceIte,Nat.sub_zero] using hk
  | succ i ih =>
    intro hi
    have small : i≤3 := by omega
    have known : ∀o, knownRev hist p (6+i) o → visited hist p (11-(6+i)) o := by
      simpa only [show 11-(6+i)=5-i by omega] using ih (by omega)
    have nf : ¬fan hist p (9-(6+i)) := by intro pair;apply none;exact ⟨⟨_,by omega⟩,pair⟩
    have next:=drop_one hist p (6+i) (by omega) (by omega) known nf
    rw [show 11-(6+i+1)=5-(i+1) by omega] at next
    simpa only [Nat.add_assoc] using next

/-- Each BU event is exactly the stock adjacent-pair surjection on the eleven actual edge fields.
All donor ranks, initial owners, and all other coordinates are unrestricted here. -/
theorem fan_compact {I : Type} [Fintype I] (seq : I → Receipt) (p : Site) (i : Nat) :
    fan (List.ofFn (fun j : Fin (Fintype.card I)=> seq ((Fintype.equivFin I).symm j))) p i ↔
      ShrincsGolfCandidate.F5_2871.OccFirewall.PairSurj
        (fun j : {a : I // (seq a).pos=p}=>ed (seq j.val) i)
        (fun j : {a : I // (seq a).pos=p}=>ed (seq j.val) (i+1)) := by
  classical
  simp only [fan,ShrincsGolfCandidate.F5_2871.OccFirewall.PairSurj,List.mem_ofFn]
  constructor
  · rintro ⟨x,h⟩;use x;intro y
    rcases h y with ⟨_,⟨j,rfl⟩,hp,h1,h2⟩
    exact ⟨⟨_,hp⟩,h1,h2⟩
  · rintro ⟨x,h⟩;use x;intro y
    obtain ⟨j,h1,h2⟩:=h y
    exact ⟨seq j.val, ⟨(Fintype.equivFin I) j.val,by simp⟩,j.property,h1,h2⟩

#print axioms lower_known
#print axioms upper_known
#print axioms fan_compact
end F5Caps2833.Occupancy
end

section
namespace F5Caps2833.Occupancy
open ShrincsGolfCandidate.F5_2871.OccFirewall ShrincsGolfCandidate.F5_2871.OccNumeric
open ShrincsGolfCandidate.F5_2871.OccOwner ShrincsGolfCandidate.F5_2871.OccDP
set_option autoImplicit false
open Classical
noncomputable section
/-- Uniform in every fixed value of the remaining physical coordinates. The proof pays
for the four adjacent pairs in this half without conditioning on any other half. -/
theorem fan_cost {I:Type} [Fintype I] [DecidableEq I] (p:Site) (offset:Nat)
 (draw:(Fin 5→I→Nibble)→I→Receipt)
 (eq: ∀ (f:Fin 5→I→Nibble) (i:I) (j:Fin 5),ed (draw f i) (offset+j.val)=f j i) :
 umean (Fin 5→I→Nibble) (fun f=>if ∃j:Fin 4,fan (List.ofFn fun z:Fin (Fintype.card I)=>draw f ((Fintype.equivFin I).symm z)) p (offset+j.val) then (1:ℚ) else 0)
 ≤ interp (pBUHi (Fintype.card I)) := by
   apply le_trans _ (umean_BU_coords_le I)
   apply umean_mono;intro f
   by_cases h:∃j:Fin 4,fan (List.ofFn fun z:Fin (Fintype.card I)=>draw f ((Fintype.equivFin I).symm z)) p (offset+j.val)
   · obtain ⟨j,hj⟩:=h
     obtain ⟨x,yp⟩:=(fan_compact (draw f) p _).1 hj
     have hh : BU_Upper_Coords f := by
       refine ⟨j,x,?_⟩
       intro y
       obtain ⟨idx,a,b⟩:=yp y
       refine ⟨idx.val,?_,?_⟩
       · exact (eq f idx.val ⟨j.val,by omega⟩).symm.trans a
       · exact (eq f idx.val ⟨j.val+1,by omega⟩).symm.trans (by simpa only [Nat.add_assoc] using b)
     rw [if_pos ⟨j,hj⟩,if_pos hh]
   · rw [if_neg h];split <;> norm_num
#print axioms fan_cost
end
end F5Caps2833.Occupancy
end

section
namespace F5Caps2833.Occupancy
open ShrincsGolfCandidate.F5_2871.OccLocal ShrincsGolfCandidate.F5_2871.OccFirewall
open scoped BigOperators
open Classical
noncomputable section
set_option autoImplicit false
variable {N K E:Type} [Fintype N] [Fintype K] [DecidableEq K] [Fintype E]
theorem localMean2 (H O:Type) [Fintype H] [Fintype O]
 (hit:N→N→K→Prop) (other:N→E×N→K→Prop) :
 umean (N × (H → N) × (O → E × N)) (fun p =>
        if (∀ j : K, (∃ h : H, hit p.1 (p.2.1 h) j) ∨
            (∃ o : O, other p.1 (p.2.2 o) j))
        then (1 : ℚ) else 0) =
      ((∑ w : N,
          (jointGames H O (N) (E × N)
            (hit w) (other w)).card : ℚ) /
        ((Fintype.card N : ℚ) ^ (Fintype.card H + Fintype.card O + 1) *
          (Fintype.card E : ℚ) ^ Fintype.card O)) := by
    unfold umean
    rw [Fintype.sum_prod_type]
    have hnum : (∑ w : N, ∑ q : (H → N) × (O → E × N),
        if (∀ j : K, (∃ h : H, hit w (q.1 h) j) ∨ (∃ o : O, other w (q.2 o) j))
        then (1 : ℚ) else 0) =
        ∑ w : N, ((jointGames H O (N) (E × N)
          (hit w) (other w)).card : ℚ) := by
      apply Finset.sum_congr rfl; intro w _
      rw [Finset.sum_boole]; congr 1

    rw [hnum]
    congr 1
    simp only [Fintype.card_prod, Fintype.card_fun, Nat.cast_mul, Nat.cast_pow]
    rw [mul_pow]; ring

theorem localMean3 (H O U:Type) [Fintype H] [Fintype O] [Fintype U]
 (hit:N→N→K→Prop) (other:N→E×N→K→Prop) (cross:(U→E)→K→Prop) :
 umean (N ×
        (((H → N) ×
          (O → E × N)) ×
         (U → E))) (fun p =>
        if (∀ d : K, (∃ h : H, hit p.1 (p.2.1.1 h) d) ∨
            (∃ o : O, other p.1 (p.2.1.2 o) d) ∨
            cross p.2.2 d)
        then (1 : ℚ) else 0) =
      ((∑ w : N,
          (jointGames3 H O U (N)
            (E × N) E
            (hit w) (other w)
            (cross)).card : ℚ) /
        ((Fintype.card N : ℚ) ^ (Fintype.card H + Fintype.card O + 1) * (Fintype.card E : ℚ) ^ (Fintype.card O + Fintype.card U))) := by
    unfold umean
    rw [Fintype.sum_prod_type]
    have hnum : (∑ w : N,
        ∑ q : (((H → N) ×
          (O → E × N)) ×
          (U → E)),
        if (∀ d : K, (∃ h : H, hit w (q.1.1 h) d) ∨
            (∃ o : O, other w (q.1.2 o) d) ∨
            cross q.2 d)
        then (1 : ℚ) else 0) =
        ∑ w : N,
          ((jointGames3 H O U (N)
            (E × N) E
            (hit w) (other w)
            (cross)).card : ℚ) := by
      apply Finset.sum_congr rfl; intro w _
      rw [Finset.sum_boole]; congr 1

    rw [hnum]
    congr 1
    simp only [Fintype.card_prod, Fintype.card_fun, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [mul_pow, pow_add]; ring

#print axioms localMean2
#print axioms localMean3
end
end F5Caps2833.Occupancy
end

section
namespace F5Caps2833.Occupancy
open ShrincsGolfCandidate.F5_2871.OccFirewall
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
open Classical
private theorem average_four {A O G L S:Type}
 [Fintype A] [Fintype O] [Fintype G] [Fintype L] [Fintype S]
 (f:A→O×G×L×S→ℚ):
 umean A (fun a=>umean (O×G×L×S) (f a)) =
 umean O (fun o=>umean L (fun l=>umean S (fun s=>umean (A×G) (fun v=>f v.1 (o,v.2,l,s))))) := by
   simp_rw [umean_prod]
   rw [swap_average]
   apply umean_congr;intro o
   calc _=umean A (fun a=>umean L (fun l=>umean S (fun s=>umean G (fun g=>f a (o,g,l,s))))) := by
            apply umean_congr;intro a
            rw [swap_average]
            apply umean_congr;intro l
            exact swap_average _
        _=_:=by
          rw [swap_average]
          apply umean_congr;intro l;exact swap_average _

theorem upper_average {A O G L S:Type} [Fintype A] [Fintype O] [Fintype G] [Fintype L] [Fintype S]
 [Nonempty L] [Nonempty S] (f:A→O×G×L×S→ℚ) (cost:O→ℚ)
 (bound:∀o l s,umean (A×G) (fun v=>f v.1 (o,v.2,l,s))≤cost o) :
 umean A (fun a=>umean (O×G×L×S) (f a)) ≤ umean O cost := by
   rw [average_four]
   apply umean_mono;intro o
   apply le_trans _ (le_of_eq (umean_const L (cost o)))
   apply umean_mono;intro l
   apply le_trans _ (le_of_eq (umean_const S (cost o)))
   exact umean_mono (fun s=>bound o l s)

private theorem average_lower {B O G L S:Type}
 [Fintype B] [Fintype O] [Fintype G] [Fintype L] [Fintype S]
 (f:B→O×G×L×S→ℚ):
 umean B (fun b=>umean (O×G×L×S) (f b)) =
 umean O (fun o=>umean G (fun g=>umean S (fun s=>umean (B×L) (fun v=>f v.1 (o,g,v.2,s))))) := by
   simp_rw [umean_prod]
   rw [swap_average]
   apply umean_congr;intro o
   rw [swap_average]
   apply umean_congr;intro g
   calc _=umean B (fun b=>umean S (fun s=>umean L (fun l=>f b (o,g,l,s)))) := by
          apply umean_congr;intro b;exact swap_average _
        _=_:=swap_average _

theorem lower_average {B O G L S:Type} [Fintype B] [Fintype O] [Fintype G] [Fintype L] [Fintype S]
 [Nonempty O] [Nonempty S] (f:B→O×G×L×S→ℚ) (cost:G→ℚ)
 (bound:∀o g s,umean (B×L) (fun v=>f v.1 (o,g,v.2,s))≤cost g) :
 umean B (fun b=>umean (O×G×L×S) (f b)) ≤ umean G cost := by
   rw [average_lower]
   apply le_trans _ (le_of_eq (umean_const O (umean G cost)))
   apply umean_mono;intro o
   apply umean_mono;intro g
   apply le_trans _ (le_of_eq (umean_const S (cost g)))
   exact umean_mono (fun s=>bound o g s)
#print axioms upper_average
#print axioms lower_average
end
end F5Caps2833.Occupancy
end

section
namespace F5Caps2833.Occupancy
open ShrincsGolfCandidate.F5_2871.OccFirewall
set_option autoImplicit false
noncomputable section
open Classical
theorem upper_flexible {A O G L S:Type}
 [a:Fintype A] [o:Fintype O] [g:Fintype G] [l:Fintype L] [s:Fintype S] [Nonempty L] [Nonempty S]
 (ka:Fintype A) (ke:Fintype (O×G×L×S)) (ko:Fintype O) (kt:Fintype (A×G))
 (f:A→O×G×L×S→ℚ) (cost:O→ℚ)
 (bound:∀x b c,@umean _ kt (fun v=>f v.1 (x,v.2,b,c))≤cost x) :
 @umean _ ka (fun v=>@umean _ ke (f v)) ≤ @umean _ ko cost := by
   cases Subsingleton.elim a ka;cases Subsingleton.elim o ko
   cases Subsingleton.elim (@instFintypeProd O _ o (@instFintypeProd G _ g (@instFintypeProd L S l s))) ke
   cases Subsingleton.elim (@instFintypeProd A G a g) kt
   exact upper_average f cost bound

theorem lower_flexible {B O G L S:Type}
 [b:Fintype B] [o:Fintype O] [g:Fintype G] [l:Fintype L] [s:Fintype S] [Nonempty O] [Nonempty S]
 (kb:Fintype B) (ke:Fintype (O×G×L×S)) (kg:Fintype G) (kt:Fintype (B×L))
 (f:B→O×G×L×S→ℚ) (cost:G→ℚ)
 (bound:∀x v c,@umean _ kt (fun z=>f z.1 (x,v,z.2,c))≤cost v) :
 @umean _ kb (fun v=>@umean _ ke (f v)) ≤ @umean _ kg cost := by
   cases Subsingleton.elim b kb;cases Subsingleton.elim g kg
   cases Subsingleton.elim (@instFintypeProd O _ o (@instFintypeProd G _ g (@instFintypeProd L S l s))) ke
   cases Subsingleton.elim (@instFintypeProd B L b l) kt
   exact lower_average f cost bound
#print axioms upper_flexible
#print axioms lower_flexible
end
end F5Caps2833.Occupancy
end

section
namespace F5Caps2833.Occupancy
open ShrincsGolfCandidate.F5_2871.OccFirewall
set_option autoImplicit false
noncomputable section
open Classical

def firstHist {n m : Nat} (h:n≤m) {A : Type} (f:Fin m→A) (i:Fin n) := f ⟨i.val,i.isLt.trans_le h⟩
def splitHist {n m : Nat} (h:n≤m) (A : Type) :
    (Fin m→A) ≃ ((Fin n→A) × (Fin (m-n)→A)) where
  toFun f := (firstHist h f, fun j=>f ⟨n+j.val,by omega⟩)
  invFun x i := if hi : i.val<n then x.1 ⟨i.val,hi⟩ else x.2 ⟨i.val-n,by omega⟩
  left_inv f := by
    funext i;by_cases hi : i.val<n <;> simp [hi,firstHist]
    congr 1;apply Fin.ext;dsimp;omega
  right_inv x := by
    apply Prod.ext
    · funext i;simp [firstHist,i.isLt]
    · funext j
      simp only [show ¬n+j.val<n by omega,↓reduceDIte]
      apply congrArg x.2;apply Fin.ext;dsimp;omega

theorem restrict_average {n m : Nat} (h:n≤m) {A : Type} [Fintype A] [Nonempty A] (x : (Fin n→A)→ℚ) :
   umean (Fin m→A) (fun f=>x (firstHist h f)) = umean (Fin n→A) x := by
  calc _ = umean ((Fin n→A)×(Fin (m-n)→A)) (fun p=>x p.1) :=
         umean_equiv (splitHist h A) _
       _ = _ := by rw [umean_prod];simp_rw [umean_const]

theorem history_mono {n m : Nat} (h : n≤m) {A : Type} [Fintype A] [Nonempty A]
    (decode:A→Receipt) (t:Receipt) :
    umean (Fin n→A) (fun f=>if bgsCoveredList (List.ofFn (fun i=>decode (f i))) t then 1 else 0) ≤
    umean (Fin m→A) (fun f=>if bgsCoveredList (List.ofFn (fun i=>decode (f i))) t then 1 else 0) := by
  rw [←restrict_average h]
  apply umean_mono;intro f
  split
  · rename_i old
    have hc : bgsCoveredList (List.ofFn (fun i=>decode (f i))) t := bgsCoveredList_mono (by
      intro d hd;rw [List.mem_ofFn] at hd ⊢
      obtain ⟨i,rfl⟩:=hd
      exact ⟨⟨i.val,i.isLt.trans_le h⟩,rfl⟩) t old
    simp [hc]
  · split <;> norm_num

#print axioms history_mono
end
end F5Caps2833.Occupancy
end

section
namespace F5Caps2833.Occupancy
open ShrincsGolfCandidate.F5_2871.OccFirewall
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open Classical

private theorem exchange {A B:Type} [Fintype A] [Fintype B] (f:A→B→ℚ) :
 umean A (fun x=>umean B (fun y=>f x y))=umean B (fun y=>umean A (fun x=>f x y)) := by
   unfold umean
   simp only [←Finset.sum_div, div_div]
   rw [Finset.sum_comm,mul_comm (Fintype.card B:ℚ)]

def eventCost {A:Type} [Fintype A] (read:A→Receipt) (q:Nat) : ℚ :=
 umean A (fun t=>umean (Fin q→A) (fun f=>
    if bgsCoveredList (List.ofFn (fun j=>read (f j))) (read t) then 1 else 0))

theorem eventCost_monotone {A:Type} [Fintype A] [Nonempty A] (read:A→Receipt) : Monotone (eventCost read) := by
 intro n m h
 apply umean_mono;intro t
 exact history_mono h read (read t)
theorem eventCost_le_one {A:Type} [Fintype A] [Nonempty A] (read:A→Receipt) (n:Nat) : eventCost read n≤1 := by
  calc _≤umean A (fun _=>1) := by
             apply umean_mono;intro t;exact umean_le_one_of_ind _
       _=1:=umean_const A _
theorem eventCost_relocated {A:Type} [Fintype A] (f:A→Receipt) (e:Site≃Site) (q:Nat) :
 eventCost (fun x=>relocate e (f x)) q=eventCost f q := by
  apply umean_congr;intro t
  apply umean_congr;intro h
  have eq:(List.ofFn (fun j=>relocate e (f (h j))))=(List.ofFn (fun j=>f (h j))).map (relocate e) :=by
    simp [List.map_ofFn,Function.comp_def]
  rw [eq,propext (relocated_coverage ..)]

theorem fieldCost_by_card {I:Type} [Fintype I] (p:Site) (read:Tape.Fields (siteRoute p)→Receipt) :
 fieldCost (I:=I) p read=eventCost read (Fintype.card I) := by
 let K:=Tape.Fields (siteRoute p)
 let e:(I→K)≃(Fin (Fintype.card I)→K):=Equiv.arrowCongr (Fintype.equivFin I) (Equiv.refl _)
 let f:(Fin (Fintype.card I)→K)→K→ℚ:= fun h t=>if bgsCoveredList (List.ofFn (fun j=>read (h j))) (read t) then 1 else 0
 calc _=umean (Fin (Fintype.card I)→K) (fun h=>umean K (f h)) := umean_equiv e (fun h=>umean K (f h))
      _=_:=exchange f
#print axioms fieldCost_by_card
#print axioms eventCost_relocated
end
end F5Caps2833.Occupancy
end

section
namespace F5Caps2833.Occupancy.Collision
open ShrincsGolfCandidate.F5_2871.OccFirewall
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open Classical

def firstOnly (A:Type) : (Fin 1→A) ≃ A where
 toFun f:=f 0
 invFun a:=fun _=>a
 left_inv f:=by funext i;rw [Subsingleton.elim i (0:Fin 1)]
 right_inv _:=rfl

theorem single_mean {A B:Type} [Fintype A] [DecidableEq B] (f:A→B) :
 umean A (fun t=>umean (Fin 1→A) (fun h=>if f (h 0)=f t then 1 else 0)) =
    (Fintype.card (Coin f):ℚ)/(Fintype.card A:ℚ)^2 := by
   have h (t:A):umean (Fin 1→A) (fun h=>if f (h 0)=f t then 1 else 0)=umean A (fun a=>if f a=f t then 1 else 0) :=
       umean_equiv (firstOnly A) (fun a:A=>if f a=f t then (1:ℚ) else 0)
   simp_rw [h]
   rw [←umean_prod (fun p:A×A=>if f p.2=f p.1 then 1 else 0)]
   unfold umean
   rw [Fintype.card_prod,Nat.cast_mul,pow_two]
   apply congrArg (fun z:ℚ=>z/((Fintype.card A:ℚ)*Fintype.card A))
   simp only [Finset.sum_boole]
   have e:{p:A×A//f p.2=f p.1}≃Coin f :=
       ⟨fun p=>⟨p.val,p.property.symm⟩,fun p=>⟨p.val,p.property.symm⟩,fun _=>rfl,fun _=>rfl⟩
   have eq:=Fintype.card_congr e
   rw [Fintype.card_subtype] at eq
   exact_mod_cast eq
#print axioms single_mean
end
end F5Caps2833.Occupancy.Collision
end

section
namespace F5Caps2833.Occupancy
set_option autoImplicit false
set_option maxHeartbeats 1500000

def cross (hist : List Receipt) (t : Receipt) (r : Fin 12) (j : Fin 5) : Prop :=
  ∀ x:Fin 16, block r j x=(block r j (t.edge r) ^^^ 1) →
   ∃ h∈hist,h.pos=t.pos ∧ ownerNat h r.val%16=ownerNat t r.val%16 ∧
     ownerNat h r.val≠ownerNat t r.val ∧ h.edge r=x

def rowDirect (hist : List Receipt) (t : Receipt) (r : Fin 12) (j : Fin 5) :=
 direct hist t r j ∨ ((r.val≠5 ∧ r.val≠11) ∧ cross hist t r j)

def halfDirect (upper : Bool) (hist : List Receipt) (t : Receipt) : Prop :=
  ∀ (r : Fin 12) (j : Fin 5), (if upper then r.val<6 else 6≤r.val) →
     j.val<depth r+(if r.val=5 ∨ r.val=11 then 1 else 0) → rowDirect hist t r j

private theorem from_known (hist : List Receipt) (t : Receipt) (r : Fin 12) (j : Fin 5)
    (hj : j.val<depth r) (rr : r.val≠5 ∧ r.val≠11)
    (kn : ∀o,knownRev hist t.pos (11-(r.val+1)) o → visited hist t.pos (r.val+1) o)
    (paths : bottomUp hist t r j) : rowDirect hist t r j := by
  by_cases found : direct hist t r j
  · exact Or.inl found
  · refine Or.inr ⟨rr,?_⟩
    intro x hx
    rcases kn _ (paths x hx) with ⟨h,hh,hp,ho⟩
    have hh12 := r.isLt
    have rid : (⟨r.val%12,Nat.mod_lt _ (by decide)⟩:Fin 12)=r := Fin.ext (Nat.mod_eq_of_lt hh12)
    change childOwner (ownerNat h r.val) (h.edge ⟨r.val%12,_⟩).val =
        childOwner (ownerNat t r.val) x.val at ho
    rw [rid] at ho
    unfold childOwner at ho
    have e := (h.edge r).isLt;have ex := x.isLt
    have hx' : h.edge r = x := Fin.ext (by omega)
    refine ⟨h,hh,hp,by omega,?_,hx'⟩
    intro same;apply found
    refine ⟨h,hh,hp,same,?_⟩
    rw [meets,if_neg (by omega : j.val≠depth r)]
    exact Or.inl (hx' ▸ hx)

theorem upper_direct (hist : List Receipt) (t : Receipt) (cov : bgsCoveredList hist t)
    (nu : ¬upperBU hist t.pos) : halfDirect true hist t := by
  intro r j half hj
  change r.val<6 at half
  rcases cov r j hj with h | ⟨hr,bu⟩
  · exact Or.inl h
  · have hh : j.val<depth r := by simpa [hr.1,hr.2] using hj
    apply from_known hist t r j hh hr _ bu
    have h5:=hr.1
    have h:=upper_known hist t.pos nu (4-r.val) (by omega)
    simpa only [show 11-(r.val+1)=6+(4-r.val) by omega,show 5-(4-r.val)=r.val+1 by omega] using h

theorem lower_direct (hist : List Receipt) (t : Receipt) (cov : bgsCoveredList hist t)
    (nl : ¬lowerBU hist t.pos) : halfDirect false hist t := by
  intro r j half hj
  change 6≤r.val at half
  rcases cov r j hj with h | ⟨hr,bu⟩
  · exact Or.inl h
  · have hh : j.val<depth r := by simpa [hr.1,hr.2] using hj
    apply from_known hist t r j hh hr _ bu
    have ht:=r.isLt;have n11:=hr.2
    have h:=lower_known hist t.pos nl (11-(r.val+1)) (by omega)
    simpa only [show 11-(11-(r.val+1))=r.val+1 by omega] using h

/-- Four disjoint BU statuses cover every physically covered transcript. -/
theorem partition (hist : List Receipt) (t : Receipt) (h : bgsCoveredList hist t) :
  (halfDirect true hist t ∧ halfDirect false hist t) ∨
  (upperBU hist t.pos ∧ halfDirect false hist t) ∨
  (lowerBU hist t.pos ∧ halfDirect true hist t) ∨
  (upperBU hist t.pos ∧ lowerBU hist t.pos) := by
  by_cases u : upperBU hist t.pos <;> by_cases l : lowerBU hist t.pos
  · exact Or.inr (Or.inr (Or.inr ⟨u,l⟩))
  · exact Or.inr (Or.inl ⟨u,lower_direct _ _ h l⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨l,upper_direct _ _ h u⟩))
  · exact Or.inl ⟨upper_direct _ _ h u,lower_direct _ _ h l⟩

#print axioms partition
end F5Caps2833.Occupancy
end

section
namespace F5Caps2833.Occupancy
set_option autoImplicit false
/-- Surjection to every child in a full fan needs at least sixteen distinct receipts.
The argument allows repeated history entries and arbitrary position/owner dependence. -/
theorem fan_needs_sixteen (q:Nat) (h:Fin q→Receipt) (p:Site) (s:Nat)
 (fanHit:fan (List.ofFn h) p s) : 16≤q := by
   obtain ⟨_,hit⟩:=fanHit
   have onto:Function.Surjective (fun i:Fin q=>ed (h i) (s+1)) := by
     intro y
     obtain ⟨r,hr,_,_,e⟩:=hit y
     obtain ⟨i,hi⟩:=List.mem_ofFn.mp hr
     subst r
     exact ⟨i,e⟩
   simpa only [Fintype.card_fin] using Fintype.card_le_of_surjective _ onto

theorem few_all_direct {q:Nat} (hq:q<16) (h:Fin q→Receipt) (t:Receipt)
 (hit:bgsCoveredList (List.ofFn h) t) :
 halfDirect true (List.ofFn h) t ∧ halfDirect false (List.ofFn h) t := by
   have noFan (s:Nat):¬fan (List.ofFn h) t.pos s :=
      fun x=>(Nat.not_le_of_lt hq) (fan_needs_sixteen q h t.pos s x)
   exact ⟨upper_direct _ _ hit (fun ⟨i,e⟩=>noFan _ e),lower_direct _ _ hit (fun ⟨i,e⟩=>noFan _ e)⟩
#print axioms few_all_direct
end F5Caps2833.Occupancy
end

section
namespace F5Caps2833.Occupancy.Tape
open F5Caps2833.Address F5Caps2833.PositionMass F5Caps2839.BiasedLaw
open ShrincsGolfCandidate.F5_2871.OccNumeric ShrincsGolfCandidate.F5_2871.OccFirewall
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
noncomputable section
open Classical

def physicalCharge (h:Fin life→Hit) : ℚ :=
  (Fintype.card {u:BitVec 256 //selected (bgsCoveredList (List.ofFn (fun i=>rawReceipt (h i)))) u}:ℚ)/2^256

theorem physical_history_charge (h:Fin life→Free) :
  physicalCharge (histories (Fin life) h)=challengeCharge freeRead h := by
   unfold physicalCharge
   simp_rw [history_read]
   rw [raw_cover_card]
   unfold challengeCharge loadEvent
   rw [Fintype.card_subtype,Finset.sum_boole]

theorem physical_challenge_eq :
  average physicalCharge=freshCoverage freeRead := by
   change umean _ _=_
   calc umean _ physicalCharge = umean (Fin life→Free) (fun h=>physicalCharge (histories (Fin life) h)) := (umean_equiv (histories (Fin life)) physicalCharge).symm
        _ = umean _ (challengeCharge freeRead) := umean_congr physical_history_charge
        _ = _ := exact_challenge_charge freeRead

def physicalFields (p:Site) := toReceipt p (siteRoute p)
theorem physical_field_decoder : freeRead=fieldDecoder physicalFields := rfl
#print axioms physical_history_charge
#print axioms physical_challenge_eq
end
end F5Caps2833.Occupancy.Tape
end
