import ShrincsGolfCandidate.Caps2833.Occupancy.PhysicalThin
import ShrincsGolfCandidate.Caps2833.Occupancy.GridPairs
import ShrincsGolfCandidate.Caps2833.Occupancy.Compact
import ShrincsGolfCandidate.Caps2833.Occupancy.GridLedger
import ShrincsGolfCandidate.Caps2833.Occupancy.RowWeights
import ShrincsGolfCandidate.Caps2833.Occupancy.RawAcceptance
import ShrincsGolfCandidate.Caps2833.Occupancy.CellAudit1R9B0

set_option Elab.async false

section
namespace F5Caps2833.Occupancy.Tape
open ShrincsGolfCandidate.F5_2871.OccNumeric ShrincsGolfCandidate.F5_2871.OccFirewall
open F5Caps2833.WeightedMass F5Caps2839.BiasedLaw
set_option autoImplicit false
noncomputable section
open Classical
/-- The selected donor list may depend on the complete independently preassigned accepted
pool and the fresh raw challenge. Repetitions and arbitrary ordering are permitted. -/
theorem selected_price_of_anchors (pick:(Fin life→Hit)→BitVec 256→List Receipt)
 (sub:∀h u,pick h u⊆pool life h)
 (h8:∀q∈Thin.anchorsEight,loadCurve false q≤four Eight.inside Eight.lower Eight.upper q)
 (h16:∀q∈Thin.anchorsSixteen,loadCurve true q≤four Sixteen.inside Sixteen.lower Sixteen.upper q) :
 umean (Fin life→Hit) (selectedCharge pick)≤F5Caps2833.Fees.parentFee*F5Caps2833.Fees.occupancy/1390 :=
 (selected_fresh pick sub).trans (physical_challenge_eq ▸ physical_price_of_anchors h8 h16)
#print axioms selected_price_of_anchors
end
end F5Caps2833.Occupancy.Tape
end

section
namespace F5Caps2833.Occupancy
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
theorem no_single_fan (h : Receipt) (p : Site) (i : Nat) : ¬fan [h] p i := by
   rintro ⟨x,all⟩
   rcases all 0 with ⟨d,hd,_,_,e0⟩
   rcases all 1 with ⟨e,he,_,_,e1⟩
   simp only [List.mem_singleton] at hd he;subst d;subst e
   exact (by decide : (0:Fin 16)≠1) (e0.symm.trans e1)

private theorem full_direct {h t : Receipt} (hc : bgsCoveredList [h] t) (r : Fin 12) (j : Fin 5)
    (hj : j.val<depth r+(if r.val=5 ∨ r.val=11 then 1 else 0)) : rowDirect [h] t r j := by
   by_cases hu : r.val<6
   · exact upper_direct [h] t hc (fun ⟨i,hf⟩=>no_single_fan h _ _ hf) _ _ hu hj
   · exact lower_direct [h] t hc (fun ⟨i,hf⟩=>no_single_fan h _ _ hf) _ _ (by change 6≤r.val;omega) hj

private theorem top_siblings : ∀ (r : Fin 12) (l : Fin 16), r.val≠11 →
  ∃ x y:Fin 16,x≠y ∧ block r 0 x=(block r 0 l ^^^ 1) ∧ block r 0 y=(block r 0 l ^^^ 1) := by
  decide +kernel

theorem single_owner {h t : Receipt} (hc : bgsCoveredList [h] t) (r:Fin 12) :
    h.pos=t.pos ∧ ownerNat h r.val=ownerNat t r.val := by
  have pos : h.pos=t.pos := by
    rcases middle_guard hc with ⟨k,hk,hp,_⟩;simpa only [List.mem_singleton.mp hk] using hp
  refine ⟨pos,?_⟩
  have hj : (0:Fin 5).val<depth r+(if r.val=5 ∨ r.val=11 then 1 else 0) := by
    unfold depth;split_ifs <;> decide
  rcases full_direct hc r 0 hj with ⟨d,hd,_,same,_⟩ | ⟨hr,all⟩
  · simpa only [List.mem_singleton.mp hd] using same
  · obtain ⟨x,y,diff,hx,hy⟩:=top_siblings r (t.edge r) hr.2
    rcases all x hx with ⟨a,ha,_,_,_,ex⟩
    rcases all y hy with ⟨b,hb,_,_,_,ey⟩
    simp only [List.mem_singleton] at ha hb
    subst a;subst b;exact False.elim (diff (ex.symm.trans ey))

theorem single_edge {h t : Receipt} (hc : bgsCoveredList [h] t) (r:Fin 12) : h.edge r=t.edge r := by
  by_cases endRow : r.val=11
  · rcases final_guard hc with ⟨k,hk,_,_,he,_⟩
    have rr : r=11 := Fin.ext endRow;subst r
    simpa only [List.mem_singleton.mp hk] using he
  · have hn := r.isLt
    have eq:=(single_owner hc ⟨r.val+1,by omega⟩).2
    change childOwner _ (h.edge ⟨r.val%12,_⟩).val = childOwner _ (t.edge ⟨r.val%12,_⟩).val at eq
    have rr : (⟨r.val%12,Nat.mod_lt _ (by decide)⟩:Fin 12)=r := Fin.ext (Nat.mod_eq_of_lt hn)
    rw [rr] at eq
    unfold childOwner at eq;have eh:=(h.edge r).isLt;have et:=(t.edge r).isLt
    apply Fin.ext;omega

private theorem exists_sibling : ∀ (r : Fin 12) (l : Fin 16) (j:Fin 5), r.val≠11 → j.val<4 →
   ∃x:Fin 16, block r j x = (block r j l ^^^ 1) := by decide +kernel

private theorem diff_self : ∀(r:Fin 12) (l:Fin 16) (j:Fin 5), block r j l≠(block r j l ^^^ 1) := by decide +kernel

theorem single_digits {h t : Receipt} (hc : bgsCoveredList [h] t) (r:Fin 12) (j:Fin 5)
   (hj : j.val<depth r+(if r.val=5 ∨ r.val=11 then 1 else 0)) :
   t.digit r j≤h.digit r j := by
  rcases full_direct hc r j hj with ⟨d,hd,_,_,meet⟩ | ⟨hr,all⟩
  · simp only [List.mem_singleton] at hd;subst d
    unfold meets at meet
    rw [single_edge hc r] at meet
    split at meet
    · exact meet.2
    · exact meet.elim (fun h=>False.elim (diff_self r (t.edge r) j h)) (fun h=>h.2)
  · have j4 : j.val<4 := by simpa [depth,hr.1,hr.2] using hj
    obtain ⟨x,hx⟩:=exists_sibling r (t.edge r) j hr.2 j4
    rcases all x hx with ⟨d,hd,_,_,dif,_⟩
    simp only [List.mem_singleton] at hd;subst d
    exact False.elim (dif (single_owner hc r).2)

#print axioms single_owner
#print axioms single_edge
#print axioms single_digits
end F5Caps2833.Occupancy
end

section
namespace F5Caps2833.Occupancy
open scoped BigOperators
set_option autoImplicit false
theorem single_word {h t : Receipt} (hc : bgsCoveredList [h] t) (r:Fin 12) (n:Nat)
  (len : n=depth r+(if r.val=5 ∨ r.val=11 then 1 else 0)) (hn:n≤5)
  (weight:(∑ j:Fin n,t.digit r ⟨j.val,j.isLt.trans_le hn⟩)=(∑ j:Fin n,h.digit r ⟨j.val,j.isLt.trans_le hn⟩)) :
  ∀ j:Fin n,t.digit r ⟨j.val,j.isLt.trans_le hn⟩=h.digit r ⟨j.val,j.isLt.trans_le hn⟩ := by
   let f (z:Fin n):=t.digit r ⟨z.val,z.isLt.trans_le hn⟩
   let g (z:Fin n):=h.digit r ⟨z.val,z.isLt.trans_le hn⟩
   have le (z:Fin n) : f z≤g z := single_digits hc r _ (by change z.val<_;rw [←len];exact z.isLt)
   intro j
   apply le_antisymm (le j)
   by_contra! h
   have lt:f j<g j:=h
   have s : ∑z,f z < ∑z,g z := Finset.sum_lt_sum (fun z _=>le z) ⟨j,Finset.mem_univ _,lt⟩
   exact (ne_of_lt s) weight
#print axioms single_word
end F5Caps2833.Occupancy
end

section
namespace F5Caps2833.Occupancy
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1300000
abbrev rowWidth (r:Fin 12) := depth r+(if r.val=5 ∨ r.val=11 then 1 else 0)
theorem rowWidth_le (r:Fin 12) : rowWidth r≤5 := by revert r;decide +kernel

def sameReading (h t:Receipt) : Prop :=
 h.pos=t.pos ∧ h.initialOwner=t.initialOwner ∧ (∀j,h.edge j=t.edge j) ∧
  ∀(r:Fin 12)(k:Fin 5),k.val<rowWidth r→t.digit r k=h.digit r k

theorem same_reading_covers {h t:Receipt} (eq:sameReading h t) : bgsCoveredList [h] t := by
   obtain ⟨p,o,edge,digit⟩:=eq
   have owners:∀ j,ownerNat h j=ownerNat t j := by
     intro n;induction n with
     | zero=>exact congrArg Fin.val o
     | succ n ih=>rw [ownerNat,ownerNat,ih,edge]
   intro r j hj
   left
   refine ⟨h,List.mem_singleton_self _,p,owners _,?_⟩
   unfold meets
   rw [edge,digit r j hj]
   split
   · exact ⟨rfl,le_refl _⟩
   · exact Or.inr ⟨rfl,le_refl _⟩

theorem one_donor_iff {h t:Receipt}
 (w:∀r:Fin 12,(∑j:Fin (rowWidth r),t.digit r ⟨j.val,j.isLt.trans_le (rowWidth_le r)⟩)=
                ∑j:Fin (rowWidth r),h.digit r ⟨j.val,j.isLt.trans_le (rowWidth_le r)⟩) :
 bgsCoveredList [h] t ↔ sameReading h t := by
 constructor
 · intro hc
   refine ⟨(single_owner hc 0).1,Fin.ext ((single_owner hc 0).2),single_edge hc,?_⟩
   intro r k hk
   exact single_word hc r (rowWidth r) rfl (rowWidth_le r) (w r) ⟨k.val,hk⟩
 · exact same_reading_covers
#print axioms one_donor_iff
end F5Caps2833.Occupancy
end

section
namespace F5Caps2833.Occupancy.Tape
open ShrincsGolfCandidate.Caps2833 Forest
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1500000
private theorem dwidth (j:Fin 12) : rowWidth j=(if j.val=5 then 5 else 4) :=by revert j;decide +kernel

private theorem toN_inj {n:Nat} (small:2^n≤16) (a b:BitVec n)
  (eq:a.toNat%16=b.toNat%16) : a=b := by
   apply BitVec.eq_of_toNat_eq
   simpa only [Nat.mod_eq_of_lt (a.isLt.trans_le small),Nat.mod_eq_of_lt (b.isLt.trans_le small)] using eq

theorem reading_reflected (p:Site) (r:Bool) (a b:Fields r) :
 sameReading (toReceipt p r a) (toReceipt p r b) ↔ reflected r a=reflected r b := by
  have bounds (j:Fin 12):2^(edgeWidth j.val)≤16 :=by revert j;decide +kernel
  have ob:2^(ownerWidth r)≤16:=by cases r <;> decide
  constructor
  · rintro ⟨_,own,edges,digits⟩
    refine Prod.ext (toN_inj ob _ _ (congrArg Fin.val own)) ?_
    refine Prod.ext ?_ ?_
    · exact funext fun j=>toN_inj (bounds j) _ _ (congrArg Fin.val (edges j))
    refine Prod.ext ?_ rfl
    funext j
    apply (same_bin_iff_words ..).2
    apply (word_iff_digits ..).2
    intro k hk
    have H:k<rowWidth j:=(dwidth j).symm ▸ hk
    exact (digits j ⟨k,H.trans_le (rowWidth_le j)⟩ H).symm
  · intro equality
    let A:=Owner r × Edges × ((j:Fin 12)→Bin r j) × Unit
    have o:a.1=b.1:=congrArg (fun z:A=>z.1) equality
    have e:a.2.1=b.2.1:=congrArg (fun z:A=>z.2.1) equality
    have k: (fun j=>reflectRank r j (a.2.2.1 j))=(fun j=>reflectRank r j (b.2.2.1 j)) :=
        congrArg (fun z:A=>z.2.2.1) equality
    refine ⟨rfl,?_,?_,?_⟩
    · exact congrArg (fun x:Owner r=>(⟨x.toNat%16,Nat.mod_lt _ (by decide)⟩:Fin 16)) o
    · intro j;exact congrArg (fun x:BitVec (edgeWidth j.val)=>(⟨x.toNat%16,Nat.mod_lt _ (by decide)⟩:Fin 16)) (congrFun e j)
    · intro j i hi
      have W:=(same_bin_iff_words r j _ _).1 (congrFun k j)
      exact ((word_iff_digits r j _ _).1 W i.val (dwidth j ▸ hi)).symm

#print axioms reading_reflected
end F5Caps2833.Occupancy.Tape
end

section
namespace F5Caps2833.Occupancy.Tape
private theorem width_caps: ∀ (r:Bool) (j:Fin 12),rowWidth j=(ShrincsGolfCandidate.Caps2833.Forest.digitCaps r j.val).length := by decide +kernel
theorem single_fields (p:Site) (r:Bool) (a b:Fields r) :
 bgsCoveredList [toReceipt p r a] (toReceipt p r b) ↔ reflected r a=reflected r b := by
   rw [←reading_reflected]
   apply one_donor_iff
   intro j
   change (∑i:Fin (rowWidth j),ShrincsGolfCandidate.Caps2833.Forest.Rows.digit r j.val (b.2.2.1 j).toNat i.val)=
     ∑i:Fin (rowWidth j),ShrincsGolfCandidate.Caps2833.Forest.Rows.digit r j.val (a.2.2.1 j).toNat i.val
   rw [width_caps r j]
   exact (weights r j _).trans (weights r j _).symm
#print axioms single_fields
end F5Caps2833.Occupancy.Tape
end

section
namespace F5Caps2833.Occupancy.Tape
open ShrincsGolfCandidate.F5_2871.OccFirewall
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open Classical

def singleCost (p:Site) (r:Bool) : ℚ :=
 umean (Fields r) (fun t=>umean (Fin 1→Fields r) (fun f=>
    if bgsCoveredList (List.ofFn (fun j=>toReceipt p r (f j))) (toReceipt p r t) then 1 else 0))

private theorem same_card (r:Bool) (i:Fintype (Fields r)) : @Fintype.card _ i=2^191 := by
  apply Eq.trans _ (fields_card r)
  exact congrArg (fun a:Fintype (Fields r)=>@Fintype.card _ a) (Subsingleton.elim _ _)

theorem single_chance (p:Site) (r:Bool) :
 singleCost p r=(Fintype.card (Collision.Coin (reflected r)):ℚ)/(2^382:ℚ) := by
  unfold singleCost
  calc _=umean _ (fun t=>umean (Fin 1→Fields r) (fun h=>if reflected r (h 0)=reflected r t then 1 else 0)) := by
            apply umean_congr;intro t
            apply umean_congr;intro h
            have hh:List.ofFn (fun j=>toReceipt p r (h j))=[toReceipt p r (h 0)] :=by
                rw [List.ofFn_succ,List.ofFn_zero]
            rw [hh,propext (single_fields ..)]
            by_cases e:reflected r (h 0)=reflected r t <;> simp only [e,↓reduceIte]
       _=_:=by
         rw [Collision.single_mean,same_card r]
         apply congrArg (fun den:ℚ=>(Fintype.card (Collision.Coin (reflected r)):ℚ)/den)
         decide +kernel

def singletonUnits (r:Bool) : Nat :=if r then 182710087916411567257946 else 413238914239220632763165

theorem singleton_invoice (p:Site) (r:Bool) : singleCost p r≤(singletonUnits r:ℚ)/2^224 := by
  rw [single_chance,real_pair_cardinal]
  cases r <;> decide +kernel
#print axioms single_chance
#print axioms singleton_invoice
end
end F5Caps2833.Occupancy.Tape
end

section
namespace F5Caps2833.Occupancy.Tape
open F5Caps2833.WeightedMass F5Caps2839.BiasedLaw
open ShrincsGolfCandidate.F5_2871.OccNumeric ShrincsGolfCandidate.F5_2871.OccFirewall
set_option autoImplicit false
noncomputable section
open Classical

theorem zero_curve (r:Bool):loadCurve r 0=0 := by
   unfold loadCurve eventCost
   have no (x:Fields r):¬bgsCoveredList [] (toReceipt baseSite r x) :=
      no_match _ (fun _ hd=>by simp at hd)
   simp only [List.ofFn_zero,if_neg (no _)]
   unfold umean;simp

theorem one_curve (r:Bool):loadCurve r 1≤(singletonUnits r:ℚ)/2^224 := singleton_invoice baseSite r

theorem low_two (r:Bool) (j:Fin 2) :
 loadCurve r j.val≤ if r then four Sixteen.inside Sixteen.lower Sixteen.upper j.val
     else four Eight.inside Eight.lower Eight.upper j.val := by
   fin_cases j
   · change loadCurve r 0 ≤ _
     rw [zero_curve];cases r <;> decide +kernel
   · apply (one_curve r).trans
     cases r <;> decide +kernel

/-- After resolving the exact single-donor collision distribution on each route, only
55 positive loads at or above two remain in the full adaptive-reservoir price. -/
theorem physical_price_of_remaining
 (eight:∀q∈Thin.anchorsEight,1<q→loadCurve false q≤four Eight.inside Eight.lower Eight.upper q)
 (sixteen:∀q∈Thin.anchorsSixteen,1<q→loadCurve true q≤four Sixteen.inside Sixteen.lower Sixteen.upper q) :
 average physicalCharge ≤ F5Caps2833.Fees.parentFee*F5Caps2833.Fees.occupancy/1390 := by
   apply physical_price_of_anchors
   · intro q h;by_cases g:1<q
     · exact eight _ h g
     · exact low_two false ⟨q,by omega⟩
   · intro q h;by_cases g:1<q
     · exact sixteen _ h g
     · exact low_two true ⟨q,by omega⟩
#print axioms physical_price_of_remaining
end
end F5Caps2833.Occupancy.Tape
end
