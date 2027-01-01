-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Scheme.Prob.C4DigestRate
import ShrincsGolfCandidate.CamusA156.Scheme.Security.TraceUniform
import ShrincsGolfCandidate.CamusA156.Scheme.Prob.ThinningBernstein
import Std
import ShrincsGolfCandidate.CamusA156.Scheme.Prob.SheetReserve
import ShrincsGolfCandidate.CamusA156.Scheme.Prob.C4Tiers
import ShrincsGolfCandidate.CamusA156.Scheme.Prob.SamplingFiber
import ShrincsGolfCandidate.CamusA156.Scheme.Prob.RepricingCoverage
import ShrincsGolfCandidate.CamusA156.Scheme.Prob.PinsChronology
import ShrincsGolfCandidate.CamusA156.Scheme.Prob.GuardedRoots
import ShrincsGolfCandidate.CamusA156.Scheme.Security.EarlyFalling
import ShrincsGolfCandidate.CamusA156.Scheme.Security.OfferFresh
import ShrincsGolfCandidate.CamusA156.Scheme.Security.FtsFrozen
import ShrincsGolfCandidate.CamusText.MathBlocks
set_option autoImplicit false
set_option exponentiation.threshold 512
set_option maxHeartbeats 600000
set_option maxRecDepth 5000
section
noncomputable section
namespace A156.Tail
open A156.C4 A156.Partition
def xHit (t h : Mark):=h.site 38=t.site 38
def atS (t h : Mark):=h.site 38=sib t 37
def signs (t h : Mark):=sib h 37=sib t 37
def near (t h : Mark):=xHit t h∨atS t h∨signs t h
def dominates (t h : Mark):=t.rank 37 ≤ h.rank 37 ∧ ∀ k,t.bottom k ≤ h.bottom k
def solo (t h : Mark):=xHit t h∧dominates t h
def cap : Rat:=1/2048
def wordPrice : Rat:=994/7921
structure GeometryCap (a : Mean Mark) : Prop where
 endpoint : ∀ y,a.prob (fun h ↦ h.site 38=y) ≤ cap
 sibling : ∀ y,a.prob (fun h ↦ sib h 37=y) ≤ cap
variable {a : Mean Mark} {q : Nat}
theorem contact (g : GeometryCap a) (t : Mark) : a.prob (near t) ≤ 3*cap:=by
 have hx : a.prob (xHit t) ≤ cap:=g.endpoint (t.site 38)
 have hy : a.prob (atS t) ≤ cap:=g.endpoint (sib t 37)
 have hz : a.prob (signs t) ≤ cap:=g.sibling (sib t 37)
 have hu:=a.union (atS t) (signs t)
 apply Rat.le_trans (a.union (xHit t) (fun h ↦ atS t h∨signs t h))
 grind
def other (t : Mark) (i j : Fin q) (h : Tape q):=xHit t (h i)∧near t (h j)
theorem distinct_pair (g : GeometryCap a) (t : Mark) (i j : Fin q) (ne : j ≠ i) :
  (a.iid q).prob (other t i j) ≤ cap*(3*cap):=by
 unfold other
 rw [a.pair i j (Ne.symm ne) (xHit t) (near t)]
 exact rat_mul_le_mul_both (a.nonneg _) (g.endpoint _) (a.nonneg _) (contact g t)
def others (i : Fin q):=(List.finRange q).erase i
theorem other_mem (i j : Fin q) : j ∈ others i ↔ j ≠ i:=by
 simp [others,(List.nodup_finRange _).mem_erase_iff]
theorem other_len (i : Fin q) : (others i).length=q-1:=by simp [others]
def used (t : Mark) (i : Fin q) (h : Tape q) :=
 solo t (h i) ∨ ∃ j ∈ others i,other t i j h
theorem used_price (g : GeometryCap a) (t : Mark) (i : Fin q) :
  (a.iid q).prob (used t i) ≤ a.prob (solo t) + ((q-1 : Nat) : Rat)*(cap*(3*cap)):=by
 have h:=(a.iid q).cover (xs:=others i) (other t i)
  (fun j m ↦ distinct_pair g t i j ((other_mem i j).mp m))
 rw [other_len] at h
 have one : (a.iid q).prob (fun H ↦ solo t (H i))=a.prob (solo t) :=
  a.iid_one i (fun m ↦ ind (solo t m))
 apply Rat.le_trans ((a.iid q).union (fun H ↦ solo t (H i))
  (fun H ↦ ∃ j ∈ others i,other t i j H))
 rw [one]
 grind
theorem given_target (g : GeometryCap a) (t : Mark) (q : Nat) :
   (a.iid q).prob (fun H ↦ Full H t) ≤
     (q : Rat)*(a.prob (solo t) + ((q-1 : Nat) : Rat)*(cap*(3*cap))):=by
 have h:=(a.iid q).cover (xs:=List.finRange q) (used t)
   (fun i _ ↦ used_price g t i)
 rw [List.length_finRange] at h
 refine Rat.le_trans ((a.iid q).weak ?_) h
 intro H full
 obtain ⟨i,hit,witness⟩:=tail_witness H t full
 refine ⟨i,List.mem_finRange i,?_⟩
 rcases witness with dom|⟨j,ne,n⟩
 · exact .inl ⟨hit,dom⟩
 · exact .inr ⟨j,(other_mem i j).mpr ne,hit,n⟩
def success (a : Mean Mark) (q : Nat) :=
 a.run fun t ↦ (a.iid q).prob (fun H ↦ Full H t)
def extra (a : Mean Mark) (q : Nat) :=
 a.run fun t ↦ (a.iid q).prob (fun H ↦ Extra H t)
theorem base (a : Mean Mark) (small : q ≤ 1) : extra a q=0:=by
 unfold extra
 refine Eq.trans (a.cong (g:=fun _ ↦ 0) ?_) (a.const 0)
 intro t
 apply Mean.empty
 intro H pos
 have:=two_or_more H t pos
 omega
theorem extra_nonneg (a : Mean Mark) (q : Nat) : 0 ≤ extra a q:=by
 rw [← a.const 0]
 exact a.mono (fun _ ↦ Mean.nonneg _ _)
theorem extra_full (a : Mean Mark) (q : Nat) : extra a q ≤ success a q :=
 a.mono fun _ ↦ Mean.weak _ (fun _ h ↦ h.1)
theorem polynomial (q : Nat) :
  (q : Rat)*(cap*wordPrice + ((q-1 : Nat) : Rat)*(cap*(3*cap)))=lastEdgeCap q:=by
 have e : cap*(3*cap)=3/(2048 : Rat)^2:=by decide +kernel
 rw [e]
 unfold lastEdgeCap cap wordPrice
 cases q with
 | zero=>simp; grind
 | succ q=>rw [Nat.succ_sub_one,Rat.natCast_add]; grind
theorem full_price (g : GeometryCap a)
  (words : a.run (fun t ↦ a.prob (solo t)) ≤ cap*wordPrice) (q : Nat) :
  success a q ≤ lastEdgeCap q:=by
 refine Rat.le_trans (a.mono (fun t ↦ given_target g t q)) ?_
 rw [a.scale,a.add,a.const,← polynomial]
 apply rat_mul_le_mul_of_nonneg_left Rat.natCast_nonneg
 grind
end A156.Tail
end
end
section
noncomputable section
namespace A156.Tail
open A156.Partition A156.Sampling A156.Accepted A156.C4
variable {p : Position}
def land (h : Head p) (a : BitEnd):=(h.1.val*2048+a.val)%2053
def side (h : Head p) (a : BitEnd) :=
 (h.1.val*2048+2*(a.val/2)+(1-(a.val%2)))%2053
theorem end_site (β : Books) (h : Head p) (a : BitEnd) (u : Word) :
   (mark β (record h a u)).site 38=land h a :=
 congrArg (· % 2053) (final_code h a u)
theorem end_sib (β : Books) (h : Head p) (a : BitEnd) (u : Word) :
  sib (mark β (record h a u)) 37=side h a:=by
 let d:=record h a u
 have e : 2*walk d 43+(routeBit d 43).val=h.1.val*2048+a.val:=final_code h a u
 have bit:=(routeBit d 43).isLt
 change (2*(walk d 43%2053)+(1-(routeBit d 43).val))%2053=_
 rw [A156.Chronology.twice_mod]
 unfold side
 omega
theorem land_inj (h : Head p) (a b : BitEnd) (eq : land h a=land h b) : a=b:=by
 unfold land at eq
 apply Fin.ext
 omega
theorem side_inj (h : Head p) (a b : BitEnd) (eq : side h a=side h b) : a=b:=by
 let flip (x : BitEnd) : BitEnd:=⟨2*(x.val/2)+(1-x.val%2),by omega⟩
 have e : land h (flip a)=land h (flip b):=by
  simp only [land,flip,← Nat.add_assoc]
  exact eq
 have k:=congrArg Fin.val (land_inj h _ _ e)
 simp only [flip] at k
 apply Fin.ext
 omega
theorem unique_cap (E : BitEnd→ Prop) (one : ∀ x y,E x→ E y→ x=y) :
  tails.prob E ≤ cap:=by
 apply Rat.le_trans (unique_bound (by decide) E one)
 decide +kernel
theorem land_cap (h : Head p) (y : Nat) : tails.prob (fun a ↦ land h a=y) ≤ cap :=
 unique_cap _ (fun a b ha hb ↦ land_inj h a b (ha.trans hb.symm))
theorem side_cap (h : Head p) (y : Nat) : tails.prob (fun a ↦ side h a=y) ≤ cap :=
 unique_cap _ (fun a b ha hb ↦ side_inj h a b (ha.trans hb.symm))
theorem source_cap (β : Books) (p : Position) : GeometryCap (source β p):=by
 constructor
 · intro y
   simp only [Mean.prob,source,Mean.bind,Mean.point,emit,end_site,Mean.const]
   exact Mean.upper _ fun i ↦ land_cap ((heads p).read i) y
 · intro y
   simp only [Mean.prob,source,Mean.bind,Mean.point,emit,end_sib,Mean.const]
   exact Mean.upper _ fun i ↦ side_cap ((heads p).read i) y
end A156.Tail
end
end
section
noncomputable section
namespace A156.Tail
open A156.Partition A156.Sampling A156.Accepted A156.C4
def pinned (β : Books) : Books:={β with terminal:=readWord}
def chances (u : Word):=words.prob (fun v ↦ good (row u) (row v))
theorem sum_bool {A : Type} (xs : List A) (f : A→ Bool) :
    ratSum (xs.map fun x ↦ ind (f x)) =
      (((xs.map fun x ↦ if f x then 1 else 0).sum : Nat) : Rat):=by
  induction xs with
  | nil=>simp [ratSum]
  | cons x xs ih =>
    cases e : f x <;> simp [ind,e,ratSum] at ih ⊢ <;> grind
theorem sum_nat {A : Type} (xs : List A) (f : A→ Nat) :
    ratSum (xs.map fun x ↦ (f x : Rat))=((xs.map f).sum : Rat):=by
  induction xs with
  | nil=>simp [ratSum]
  | cons x xs ih=>simp [ratSum,ih]
theorem use_rows (f : Quad→ Rat) :
  (List.finRange 178).map (fun i ↦ f (row i))=table.map f:=by
 rw [← table_ranks,List.map_map]
 rfl
theorem win_count (u : Word) :
  chances u=(178 : Rat)⁻¹ * (wins (row u) : Rat):=by
 have eq:=sum_bool ((List.finRange 178).map row) (good (row u))
 rw [table_ranks] at eq
 unfold chances Mean.prob words uniform
 simp only
 rw [use_rows (fun x ↦ ind (good (row u) x)),eq]
 rfl
theorem word_average : words.run chances=wordPrice:=by
 have eq:=sum_nat ((List.finRange 178).map row) wins
 rw [table_ranks,total_wins] at eq
 have re : chances=fun i ↦ (178 : Rat)⁻¹ * (wins (row i) : Rat):=funext win_count
 rw [re]
 change (178 : Rat)⁻¹ * ratSum _=_
 rw [ratSum_map_mul_left,
  use_rows (fun x ↦ (wins x : Rat)),eq]
 decide +kernel
variable {p : Position}
theorem dominates_iff (β : Books) (h k : Head p) (a b : BitEnd) (u v : Word) :
   dominates (mark (pinned β) (record h a u)) (mark (pinned β) (record k b v)) ↔
   good (row u) (row v):=by
 rw [good,decide_eq_true_iff]
 constructor
 · rintro ⟨r,z⟩
   exact ⟨r,z 0,z 1⟩
 · rintro ⟨r,x,y⟩
   refine ⟨r,fun i ↦ ?_⟩
   have bit : i=0∨i=1:=by omega
   rcases bit with rfl|rfl
   · exact x
   · exact y
theorem solo_eq (β : Books) (h k : Head p) (a b : BitEnd) (u v : Word) :
  ind (solo (mark (pinned β) (record h a u)) (mark (pinned β) (record k b v))) =
  ind (land k b=land h a) * ind (good (row u) (row v)):=by
 simp only [solo,xHit,end_site,dominates_iff,ind_and]
theorem one_word (β : Books) (h : Head p) (a : BitEnd) (u : Word) :
  (source (pinned β) p).prob (solo (mark (pinned β) (record h a u))) ≤ cap * chances u:=by
 simp only [Mean.prob,source,Mean.bind,Mean.point,emit,solo_eq,Mean.scale,Mean.right]
 exact rat_mul_le_mul_of_nonneg_right (words.nonneg (fun v ↦ good (row u) (row v)))
  ((starts p).upper (fun i ↦ land_cap ((heads p).read i) (land h a)))
theorem single_price (β : Books) (p : Position) :
  (source (pinned β) p).run (fun t ↦ (source (pinned β) p).prob (solo t)) ≤
   cap * wordPrice:=by
 apply (starts p).upper
 intro i
 apply tails.upper
 intro a
 refine Rat.le_trans (words.mono (fun u ↦ one_word β ((heads p).read i) a u)) ?_
 rw [words.scale,word_average]
 exact Rat.le_refl
end A156.Tail
end
end
section
noncomputable section
namespace A156.Tail
open A156.Partition A156.Sampling A156.Accepted A156.C4
def sample (a : Mean Mark) (q : Nat):=joint a (a.iid q)
def direct (a : Mean Mark) (q : Nat) :=
 (sample a q).prob (fun x ↦ Direct x.2 x.1)
def column (a : Mean Mark) (q c : Nat) :=
 (sample a q).prob (fun x ↦ Extra x.2 x.1∧Assigned x.2 x.1 c)
theorem exact_gap (a : Mean Mark) (q : Nat) :
   success a q=direct a q + extra a q:=by
 change (sample a q).run (fun x ↦ ind (Full x.2 x.1)) =
   (sample a q).run (fun x ↦ ind (Direct x.2 x.1)) +
   (sample a q).run (fun x ↦ ind (Extra x.2 x.1))
 rw [← Mean.add]
 apply Mean.cong
 intro x
 by_cases d : Direct x.2 x.1
 · simp [ind,Extra,d,direct_full _ _ d,Rat.add_zero]
 · have e : Extra x.2 x.1 ↔ Full x.2 x.1:=⟨And.left,fun h ↦ ⟨h,d⟩⟩
   rw [e]
   simp [ind,d,Rat.zero_add]
theorem point_indicator {q : Nat} (H : Tape q) (t : Mark) :
    ind (Extra H t) =
      ratSum (selectedCols.map fun c ↦ ind (Extra H t∧Assigned H t c)):=by
  by_cases pos : Extra H t
  · obtain ⟨_,c,mc,ok,one⟩:=pointwise H t ((literal_full H t).mpr pos.1) pos.2
    have ee : (fun j ↦ ind (Extra H t∧Assigned H t j)) =
        (fun j ↦ ind (c=j)*(1 : Rat)):=by
      funext j
      have e : Assigned H t j ↔ c=j:=⟨fun z ↦ (one _ z).symm,fun s ↦ s ▸ ok⟩
      simp only [pos,true_and,e,Rat.mul_one]
    change c ∈ selectedCols at mc
    rw [ee,sum_pick selectedCols (by decide) c (fun _ ↦ 1),if_pos mc]
    simp [ind,pos]
  · simp only [pos,false_and,ratSum_map_const,ind,if_false,Rat.mul_zero]
theorem split_columns (a : Mean Mark) (q : Nat) :
  extra a q=ratSum (selectedCols.map (column a q)):=by
 have e:=commute_sum (sample a q) selectedCols
  (fun x c ↦ ind (Extra x.2 x.1∧Assigned x.2 x.1 c))
 rw [← (show (sample a q).run _=ratSum (selectedCols.map (column a q)) from e)]
 exact (sample a q).cong (fun x ↦ point_indicator x.2 x.1)
theorem low_of_cols (a : Mean Mark) (u : Owner) {q : Nat} (lo : 2 ≤ q) (hi : q < 80)
    (cost : ∀ c ∈ selectedCols,column a q c ≤ colUpper u q c) :
    extra a q ≤ rowUpper u q:=by
  rw [split_columns,← colUpper_sum_eq_rowUpper u lo hi]
  exact ratSum_map_le _ _ _ cost
end A156.Tail
end
end
section
noncomputable section
namespace A156.Deletion
open A156.C4 A156.Partition A156.Tail
open scoped Classical
variable {A : Type} {n : Nat}
theorem first_run (a : Mean A) (n : Nat) (f : (Fin n→ A)→ Rat) :
  (a.iid (n+1)).run (fun H ↦ f (omitAt 0 H))=(a.iid n).run f:=by
 change a.run (fun x ↦ (a.iid n).run (fun H ↦ f (omitAt 0 (Fin.cases x H))))=_
 simp only [omit_first,Mean.const]
theorem omit_run (a : Mean A) (n : Nat) (j : Fin (n+1)) (f : (Fin n→ A)→ Rat) :
  (a.iid (n+1)).run (fun H ↦ f (omitAt j H))=(a.iid n).run f:=by
 induction n with
 | zero =>
  have h : j=0:=by omega
  subst j
  exact first_run a 0 f
 | succ n ih =>
  cases j using Fin.cases with
  | zero=>exact first_run a (n+1) f
  | succ j =>
   change a.run (fun x ↦ (a.iid (n+1)).run
    (fun H ↦ f (omitAt j.succ (Fin.cases x H)))) =
    a.run (fun x ↦ (a.iid n).run (fun H ↦ f (Fin.cases x H)))
   apply a.cong
   intro x
   simp only [omit_later]
   exact ih j (fun H ↦ f (Fin.cases x H))
def bottom (t : Mark) (k : Fin 2) (u : Mark) :=
 u.site 38=t.site 38∧t.bottom k ≤ u.bottom k
def rootCheck (t : Mark) (d : Fin 6) (u : Mark) :=
 u.owner=t.owner∧(window t.leaf d.val u.leaf ∨
  (branch u.leaf d.val=branch t.leaf d.val∧t.rootRank d.val ≤ u.rootRank d.val))
def ringCheck (t : Mark) (e : Fin 38) (u : Mark) :=
 u.site (e.val+1)=sib t e.val ∨
  (sib u e.val=sib t e.val∧t.rank e.val ≤ u.rank e.val)
theorem hits_iff (H : Tape n) (t : Mark) :
   Direct H t ↔ Hits H (bottom t)∧Hits H (rootCheck t)∧Hits H (ringCheck t):=by
 constructor
 · rintro ⟨p,r,d⟩
   refine ⟨p,?_,?_⟩
   · intro i
     rcases r i.val i.isLt with ⟨j,h,w⟩ | ⟨j,h,b⟩
     · exact ⟨j,h,.inl w⟩
     · exact ⟨j,h,.inr b⟩
   · intro i
     rcases d i.val i.isLt with ⟨j,h⟩ | ⟨j,h⟩
     · exact ⟨j,.inl h⟩
     · exact ⟨j,.inr h⟩
 · rintro ⟨p,r,d⟩
   refine ⟨p,?_,?_⟩
   · intro i hi
     obtain ⟨j,h,w | b⟩:=r ⟨i,hi⟩
     · exact .inl ⟨j,h,w⟩
     · exact .inr ⟨j,h,b⟩
   · intro i hi
     obtain ⟨j,h | h⟩:=d ⟨i,hi⟩
     · exact .inl ⟨j,h⟩
     · exact .inr ⟨j,h⟩
def after (H : Tape (n+1)) (t : Mark) (j : Fin (n+1)):=Direct (omitAt j H) t
theorem many (H : Tape (n+1)) (t : Mark) (h : Direct H t) :
  n+1 ≤ 46 + count (after H t):=by
 obtain ⟨p,r,d⟩:=(hits_iff H t).mp h
 obtain ⟨s,ls,ps⟩:=support H _ p
 obtain ⟨u,lu,ru⟩:=support H _ r
 obtain ⟨v,lv,dv⟩:=support H _ d
 have keep (j : Fin (n+1)) (hj : j ∉ s ++ u ++ v) : after H t j:=by
  simp only [List.mem_append,not_or] at hj
  exact (hits_iff _ _).mpr ⟨ps j hj.1.1,ru j hj.1.2,dv j hj.2⟩
 have b:=count_lower (after H t) _ keep
 simpa only [List.length_append,ls,lu,lv] using b
theorem sum_eq_count (P : Fin n→ Prop) :
  ratSum ((List.finRange n).map fun j ↦ ind (P j))=(count P : Rat):=by
 suffices ∀ xs : List (Fin n),ratSum (xs.map fun j ↦ ind (P j)) =
   (((xs.filter (fun j ↦ decide (P j))).length : Nat) : Rat) from this _
 intro xs
 induction xs with
 | nil=>rfl
 | cons j xs ih =>
  by_cases h : P j <;> simp [ind,ratSum,h,Rat.zero_add] at ih ⊢ <;> grind
theorem at_tape (H : Tape (n+1)) (t : Mark) :
   (((n+1 : Nat) : Rat) - 46) * ind (Direct H t) ≤
     ratSum ((List.finRange (n+1)).map fun j ↦ ind (after H t j)):=by
 rw [sum_eq_count]
 by_cases h : Direct H t
 · have a:=Rat.natCast_le_natCast.mpr (many H t h)
   rw [Rat.natCast_add 46,show ((46 : Nat) : Rat)=46 by rfl] at a
   rw [ind,if_pos h,Rat.mul_one]
   grind
 · rw [ind,if_neg h,Rat.mul_zero]
   exact Rat.natCast_nonneg
theorem at_target (a : Mean Mark) (t : Mark) (n : Nat) :
  (((n+1 : Nat) : Rat) - 46) * (a.iid (n+1)).prob (fun H ↦ Direct H t) ≤
   ((n+1 : Nat) : Rat) * (a.iid n).prob (fun H ↦ Direct H t):=by
 have v:=(a.iid (n+1)).mono (fun H ↦ at_tape H t)
 have one (j : Fin (n+1)) :
   (a.iid (n+1)).run (fun H ↦ ind (after H t j)) =
    (a.iid n).prob (fun H ↦ Direct H t) :=
  omit_run a n j (fun H ↦ ind (Direct H t))
 rw [Mean.scale,commute_sum (a.iid (n+1)) _ (fun H j ↦ ind (after H t j))] at v
 simp only [one,ratSum_map_const,List.length_finRange] at v
 exact v
theorem growth (a : Mean Mark) (n : Nat) :
  (((n+1 : Nat) : Rat) - 46) * direct a (n+1) ≤ ((n+1 : Nat) : Rat) * direct a n:=by
 change _ * a.run (fun t ↦ (a.iid (n+1)).prob (fun H ↦ Direct H t)) ≤
  _ * a.run (fun t ↦ (a.iid n).prob (fun H ↦ Direct H t))
 rw [← a.scale,← a.scale]
 exact a.mono fun t ↦ at_target a t n
end A156.Deletion
end
end
section
noncomputable section
namespace A156.FiniteSieve
open A156.Tail A156.Partition A156.Deletion
open scoped Classical
variable {A : Type} (a : Mean A)
theorem inside_mass (B : A→ Prop) (n : Nat) :
   (a.iid n).prob (Inside B)=(a.prob B)^n:=by
 induction n with
 | zero =>
   have z (H : Fin 0→ A) : Inside B H:=fun i ↦ Fin.elim0 i
   simp only [Mean.iid,Mean.point,Mean.prob,ind,z,if_true,Rat.pow_zero]
 | succ n ih =>
   change a.run (fun x ↦ (a.iid n).run (fun H ↦ ind (Inside B (Fin.cases x H))))=_
   simp only [inside_step,ind_and,Mean.scale,Mean.right]
   rw [Rat.pow_succ,Rat.mul_comm ((a.prob B)^n)]
   exact congrArg (a.prob B * ·) ih
theorem event_partition (n : Nat) (B p : A→ Prop) (ps : List (A→ Prop)) :
  (a.iid n).prob (Event B ps)=(a.iid n).prob (Event B (p :: ps)) +
   (a.iid n).prob (Event (without B p) ps):=by
 unfold Mean.prob
 rw [← Mean.add]
 apply Mean.cong
 intro H
 rw [event_cons,event_without]
 by_cases hit : ∃ j,p (H j) <;> simp [ind,hit,Rat.zero_add,Rat.add_zero]
theorem event_mass (n : Nat) (B : A→ Prop) (ps : List (A→ Prop)) :
  (a.iid n).prob (Event B ps)=eval a.prob (fun x ↦ x^n) B ps:=by
 induction ps generalizing B with
 | nil =>
  have e : @Event A n B []=Inside B:=by
   funext H
   simp [Event,Covers]
  rw [e,inside_mass,eval]
 | cons p ps ih =>
  rw [eval,← ih,← ih,event_partition a n B p ps]
  grind
def checks (t : Mark) :=
 (List.finRange 2).map (bottom t) ++ (List.finRange 6).map (rootCheck t) ++
  (List.finRange 38).map (ringCheck t)
theorem size (t : Mark) : (checks t).length=46:=by simp [checks]
theorem checks_iff {n : Nat} (H : Tape n) (t : Mark) :
    Event (fun _ ↦ True) (checks t) H ↔ Direct H t:=by
  simp only [Event,Inside,implies_true,true_and,checks,covers_append,covers_group,
    hits_iff,and_assoc]
variable (law : Mean Mark)
def form (F : Rat→ Rat) :=
 law.run fun t ↦ eval law.prob F (fun _ ↦ True) (checks t)
theorem power (q : Nat) : form law (fun x ↦ x^q)=direct law q:=by
 change form law _=law.run (fun t ↦ (law.iid q).prob (fun H ↦ Direct H t))
 apply law.cong
 intro t
 rw [← event_mass]
 exact congrArg (law.iid q).prob (funext fun H ↦ propext (checks_iff H t))
theorem zero : form law (fun _ ↦ 0)=0:=by
 simp only [form,eval_zero,Mean.const]
theorem add (F G : Rat→ Rat) :
  form law (fun x ↦ F x + G x)=form law F + form law G:=by
 simp only [form,eval_add,Mean.add]
theorem scale (c : Rat) (F : Rat→ Rat) :
  form law (fun x ↦ c * F x)=c * form law F:=by
 simp only [form,eval_scale,Mean.scale]
theorem sub (F G : Rat→ Rat) :
  form law (fun x ↦ F x - G x)=form law F - form law G:=by
 have h:=add law (fun x ↦ F x - G x) G
 have e : (fun x ↦ F x - G x + G x)=F:=by funext x; grind
 rw [e] at h
 grind
end A156.FiniteSieve
end
end
section
noncomputable section
namespace A156.Tail
open A156.Partition A156.Sampling A156.Accepted A156.C4
def law (β : Books) (y : Target) (p : Position):=visits (pinned β) y p
def gap (β : Books) (y : Target) (p : Position):=extra (law β y p)
theorem carry_irrelevant (β : Books) (y z : Target) (p : Position) :
  law β y p=law β z p:=by rw [law,law,source_eq,source_eq]
theorem hBase0 (β : Books) (y : Target) (p : Position) : gap β y p 0=0 :=
 base _ (by decide)
theorem hBase1 (β : Books) (y : Target) (p : Position) : gap β y p 1=0 :=
 base _ (by decide)
theorem hFull (β : Books) (y : Target) (p : Position) (q : Nat) :
  success (law β y p) q ≤ lastEdgeCap q:=by
 rw [law,source_eq]
 exact full_price (source_cap _ _) (single_price β p) q
theorem hTail (β : Books) (y : Target) (p : Position) (q : Nat) :
  gap β y p q ≤ lastEdgeCap q :=
 Rat.le_trans (extra_full _ _) (hFull β y p q)
theorem rows_suffice (β : Books) (y : Target) (t : Tier) (E : List Position)
  (nd : E.Nodup) (floor : t.massFloor ≤ retained E)
  (low : ∀ p ∈ E,∀ q,2 ≤ q→ q < 80→ gap β y p q ≤ rowUpper (stratum p) q) :
  maskExtraCharge E stratum (retained E) (gap β y) ≤ t.displayUp18 ∧
  maskExtraCharge E stratum (retained E) (gap β y) < t.alloc :=
 per_position_extra_bound t E stratum (Rat.natCast_le_natCast.mpr floor)
  (Rat.natCast_le_natCast.mpr (retained_cap E nd)) (class_bound E nd)
  (fun p _ ↦ hBase0 β y p) (fun p _ ↦ hBase1 β y p)
  (fun p hp q lo hi ↦ ⟨extra_nonneg _ _,low p hp q lo hi⟩)
  (fun p _ q _ _ ↦ hTail β y p q)
theorem cols_suffice (β : Books) (y : Target) (t : Tier) (E : List Position)
  (nd : E.Nodup) (floor : t.massFloor ≤ retained E)
  (cols : ∀ p ∈ E,∀ q,2 ≤ q→ q < 80→
   ∀ c ∈ selectedCols,column (law β y p) q c ≤ colUpper (stratum p) q c) :
  maskExtraCharge E stratum (retained E) (gap β y) ≤ t.displayUp18 ∧
  maskExtraCharge E stratum (retained E) (gap β y) < t.alloc :=
 rows_suffice β y t E nd floor
  (fun p hp _ lo hi ↦ low_of_cols _ _ lo hi (cols p hp _ lo hi))
end A156.Tail
end
end
section
noncomputable section
namespace A156.Tail
open A156.C4 A156.Sampling A156.Frequency A156.Window A156.Trace
variable {A B : Type} {n : Nat}
def tally (xs : List A) (f : A→ Rat):=ratSum (xs.map f)
theorem tally_cong (xs : List A) {f g : A→ Rat} (eq : ∀ x ∈ xs,f x=g x) :
    tally xs f=tally xs g:=congrArg ratSum (List.map_congr_left eq)
theorem tally_comm (xs : List A) (ys : List B) (f : A→ B→ Rat) :
  tally xs (fun x ↦ tally ys (f x))=tally ys (fun y ↦ tally xs (fun x ↦ f x y)):=by
 unfold tally
 induction xs with
 | nil=>simp only [List.map_nil,ratSum,ratSum_map_const,Rat.mul_zero]
 | cons x xs ih=>simp only [List.map_cons,ratSum,ih,sum_add]
theorem perm_sum {xs ys : List Rat} (e : xs.Perm ys) : ratSum xs=ratSum ys:=by
  induction e with
  | nil=>rfl
  | cons _ _ ih=>simp only [ratSum,ih]
  | swap=>simp only [ratSum]; grind
  | trans _ _ i j=>exact i.trans j
theorem tally_symmetry (xs : List A) (s : A→ A) (h : (xs.map s).Perm xs) (f : A→ Rat) :
  tally xs (fun x ↦ f (s x))=tally xs f:=by
 simpa only [tally,List.map_map,Function.comp_def] using perm_sum (h.map f)
variable {xs : List A} {v : A→ B} {e : Fin n→ B}
theorem tally_split (inj : ∀ i j,e i=e j→ i=j) (hits : ∀ x ∈ xs,∃ i,e i=v x)
  (f : A→ Rat) :
  tally xs f=tally (List.finRange n) (fun i ↦
   tally xs (fun x ↦ ind (v x=e i) * f x)):=by
 rw [tally_comm (List.finRange n) xs (fun i x ↦ ind (v x=e i)*f x)]
 refine tally_cong xs ?_
 intro x mem
 obtain ⟨j,hj⟩:=hits x mem
 have hh (i : Fin n) : v x=e i ↔ j=i:=by
  rw [← hj]
  exact ⟨inj j i,fun h ↦ h ▸ rfl⟩
 simp only [hh,tally]
 exact (pick j (fun _ ↦ f x)).symm
structure Slice (xs : List World) (x : Query) (e : Fin n→ Answer) : Prop where
 hits : ∀ g ∈ xs,∃ i,e i=g x
 flips : ∀ i j,(xs.map (swap x (e i) (e j))).Perm xs
variable {ws : List World} {x : Query} {lab : Fin n→ Answer}
theorem fiber_sum (hn : 0 < n) (sl : Slice ws x lab) (ij : ∀ i j,lab i=lab j→ i=j)
  (f : World→ Rat) (stable : ∀ g z,f (put g x z)=f g) (i : Fin n) :
  tally ws (fun g ↦ ind (g x=lab i)*f g)=(n : Rat)⁻¹ * tally ws f:=by
 have same (j : Fin n) : tally ws (fun g ↦ ind (g x=lab j)*f g) =
   tally ws (fun g ↦ ind (g x=lab i)*f g):=by
  rw [← tally_symmetry ws _ (sl.flips i j) (fun g ↦ ind (g x=lab i)*f g)]
  refine tally_cong ws ?_
  intro g _
  have hit : swap x (lab i) (lab j) g x=lab i ↔ g x=lab j:=by
   rw [swap,put_self]
   unfold A156.Frequency.flip
   split <;> grind
  rw [hit,swap,stable]
 rw [tally_split (v:=fun g ↦ g x) ij sl.hits f]
 simp only [same]
 unfold tally
 rw [ratSum_map_const,List.length_finRange,← Rat.mul_assoc,
  Rat.inv_mul_cancel _ (rat_ne_zero_of_pos (Rat.natCast_pos.mpr hn)),Rat.one_mul]
end A156.Tail
end
end
section
noncomputable section
namespace A156.Tail
open A156.C4 A156.Sampling A156.Frequency A156.Window A156.Trace
open A156.Accepted A156.Partition
variable {ws : List World} {x : Query} {n : Nat} {lab : Fin n→ Answer}
theorem peel (hn : 0 < n) (sl : Slice ws x lab) (ij : ∀ i j,lab i=lab j→ i=j)
   (f : Answer→ World→ Rat) (stable : ∀ a g z,f a (put g x z)=f a g) :
   tally ws (fun g ↦ f (g x) g) =
     (uniform n hn).run (fun i ↦ tally ws (f (lab i))):=by
 rw [tally_split (v:=fun g ↦ g x) ij sl.hits (fun g ↦ f (g x) g)]
 have one (i : Fin n) : tally ws (fun g ↦ ind (g x=lab i)*f (g x) g) =
     (n : Rat)⁻¹ * tally ws (f (lab i)):=by
   rw [← fiber_sum hn sl ij (f (lab i)) (stable _) i]
   refine tally_cong ws ?_
   intro g _
   by_cases h : g x=lab i
   · rw [h]
   · simp [ind,h,Rat.zero_mul]
 simp only [one]
 simp only [tally,ratSum_map_mul_left]
 rfl
def readMark (β : Books) (z : Answer):=mark (pinned β) (readDraw z)
def observed (β : Books) (addr : Fin n→ Query) (g : World) :=
 fun i ↦ readMark β (g (addr i))
end A156.Tail
end
end
section
noncomputable section
namespace A156.MaskFloor
open A156.Sampling A156.Weights A156.Frequency A156.Leaves A156.Flow A156.Retire A156.Tiers
open A156.Window A156.Trace A156.Accepted A156.C4 A156.Tail
open scoped Classical
theorem retained_eq_totalWeight (E : List Position) :
  Tail.retained E=Weights.totalWeight E:=rfl
end A156.MaskFloor
end
end
section
noncomputable section
namespace A156.C4Gates
open A156.Sampling A156.Accepted A156.Partition A156.C4 A156.Tail A156.Geometry
open A156.Frozen A156.Fts
open scoped Classical
def frozenBooks : Books where
 roots b r i :=
  let full:=Frozen.roots b.val
  (full.getD (r.val * full.length / 8112) []).getD i 0
 triples r i:=(Frozen.triples.getD r.val []).getD i.val 0
 terminal r i:=(Frozen.terminalBook.getD r.val []).getD i.val 0
theorem words_eq_lexWords (cs : List Nat) (s : Nat) :
  Frozen.words cs s=Fts.lexWords cs s:=by
 induction cs generalizing s with
 | nil=>rfl
 | cons c cs ih =>
  unfold Frozen.words Fts.lexWords
  congr 1
  funext j
  rw [ih (s - j)]
theorem roots_eq_rootFullList (b : Fin 2) :
  Frozen.roots b.val=Fts.rootFullList b.val:=by
 unfold Frozen.roots Fts.rootFullList
 rw [words_eq_lexWords]
 have hmod : b.val % 2=b.val:=Nat.mod_eq_of_lt b.isLt
 rw [hmod]
 rfl
theorem frozenBooks_roots_eq_fts (b : Fin 2) (r : Fin 8112) (i : Nat) :
  frozenBooks.roots b r i=(Fts.rootWord b.val r.val).getD i 0:=by
 dsimp only [frozenBooks]
 rw [roots_eq_rootFullList b,Fts.rootWord_eq_getD b.val r]
theorem frozenBooks_terminal_eq_readWord :
  ∀ (r : Fin 178) (i : Fin 4),frozenBooks.terminal r i=Tail.readWord r i:=by
 decide +kernel
end A156.C4Gates
end
end
section
noncomputable section
namespace A156.Two
open A156.Partition A156.Tail A156.C4 A156.Sampling A156.Accepted
open scoped Classical
def Supported {A : Type} (a : Mean A) (ok : A→ Prop) :=
  ∀ f : A→ Rat,∀ c,(∀ x,ok x→ f x=c)→ a.run f=c
theorem supported_tape {a : Mean Mark} {ok : Mark→ Prop} (h : Supported a ok) (q : Nat) :
    Supported (a.iid q) (fun H ↦ ∀ i,ok (H i)):=by
  induction q with
  | zero =>
    intro f c g
    exact g _ (fun i ↦ Fin.elim0 i)
  | succ n ih =>
    intro f c g
    refine h (fun x ↦ (a.iid n).run (fun z ↦ f (Fin.cases x z))) c ?_
    intro x hx
    refine ih _ _ ?_
    intro z hz
    apply g
    intro i
    cases i using Fin.cases with
    | zero=>exact hx
    | succ j=>exact hz j
theorem law_support (β : Books) (y : Target) (p : Position) :
  Supported (law β y p) (fun t ↦ t.owner < owners p):=by
 rw [law,source_eq]
 intro f c g
 simp only [source,Mean.bind,Mean.point]
 apply Eq.trans _ ((starts p).const c)
 apply Mean.cong
 intro i
 apply Eq.trans _ (tails.const c)
 apply Mean.cong
 intro a
 apply Eq.trans _ (words.const c)
 apply Mean.cong
 intro u
 exact g (emit (pinned β) p i a u)
  (record ((heads p).read i) a u).owner.isLt
theorem small_class (p : Position) (s : stratum p ≠ .u64) : owners p ≤ 32:=by
 have e:=(shape_slot p).2
 cases h : stratum p <;> simp [h] at s e <;> omega
theorem gap_zero (β : Books) (y : Target) (p : Position) (s : stratum p ≠ .u64) :
   gap β y p 2=0:=by
 have support:=law_support β y p
 have bound:=small_class p s
 unfold gap extra Mean.prob
 apply support
 intro t ht
 apply supported_tape support 2
 intro H hh
 have no := no_small H t (by decide) (Nat.lt_of_lt_of_le ht bound)
   (fun i ↦ Nat.lt_of_lt_of_le (hh i) bound)
 simp [ind,no]
theorem other_zero (a : Mean Mark) (c : Nat) (nc : c≠32) :
  column a 2 c=0 :=
 Mean.empty _ _ (fun x h ↦ nc (only_32 x.2 x.1 (by decide) h.1 h.2))
theorem last_eq (a : Mean Mark) : column a 2 32=extra a 2:=by
 unfold column Mean.prob
 change _=(sample a 2).run (fun x ↦ ind (Extra x.2 x.1))
 apply Mean.cong
 intro x
 have e : (Extra x.2 x.1∧Assigned x.2 x.1 32) ↔ Extra x.2 x.1 :=
  ⟨And.left,fun h ↦ ⟨h,assignment x.2 x.1 (by decide) h⟩⟩
 exact congrArg ind (propext e)
theorem all_zero (β : Books) (y : Target) (p : Position) (c : Nat)
   (s : stratum p ≠ .u64∨c≠32) : column (law β y p) 2 c=0:=by
 by_cases eq : c=32
 · subst c
   rw [last_eq]
   exact gap_zero β y p (s.resolve_right (fun h ↦ h rfl))
 · exact other_zero _ _ eq
theorem col_ok (β : Books) (y : Target) (p : Position) (c : Nat)
  (s : stratum p ≠ .u64∨c≠32) :
  column (law β y p) 2 c ≤ colUpper (stratum p) 2 c:=by
 rw [all_zero β y p c s,colUpper,Rat.div_def]
 exact Rat.mul_nonneg Rat.natCast_nonneg
  (rat_inv_nonneg_of_pos (Rat.natCast_pos.mpr (Nat.pow_pos (by decide))))
theorem row_ok (β : Books) (y : Target) (p : Position) (s : stratum p ≠ .u64) :
  gap β y p 2 ≤ rowUpper (stratum p) 2 :=
 low_of_cols _ _ (by decide) (by decide) (fun c _ ↦ col_ok β y p c (.inl s))
end A156.Two
end
end
section
noncomputable section
namespace A156.Two
open A156.Partition A156.Tail A156.C4 A156.Sampling A156.Accepted
def paired (a : Mean Mark) :=
 (A156.Tail.sample a 2).prob (fun x ↦ Alias x.2 x.1∧Private x.2 x.1 ∧
  ∀ e,e<38→ P x.2 (e+1) (x.1.site (e+1))∧RingD x.2 x.1 e)
theorem paired_eq (a : Mean Mark) : extra a 2=paired a:=by
 change (A156.Tail.sample a 2).run (fun x ↦ ind (Extra x.2 x.1))=_
 unfold paired Mean.prob
 exact Mean.cong _ (fun x ↦ congrArg ind (propext (reduced x.2 x.1 (by decide))))
theorem grid_reduction (β : Books) (y : Target) (t : Tier) (E : List Position)
   (nd : E.Nodup) (floor : t.massFloor ≤ retained E)
   (alias64 : ∀ p ∈ E,stratum p = .u64→ paired (law β y p) ≤ colUpper .u64 2 32)
   (rest : ∀ p ∈ E,∀ q,3 ≤ q→ q < 80→
     ∀ c ∈ selectedCols,column (law β y p) q c ≤ colUpper (stratum p) q c) :
   maskExtraCharge E stratum (retained E) (gap β y) ≤ t.displayUp18 ∧
   maskExtraCharge E stratum (retained E) (gap β y) < t.alloc:=by
 apply cols_suffice β y t E nd floor
 intro p hp q lo hi c hc
 by_cases q2 : q=2
 · subst q
   by_cases foreign : stratum p = .u64
   · by_cases last : c=32
     · subst c
       rw [last_eq,paired_eq,foreign]
       exact alias64 p hp foreign
     · exact col_ok β y p c (.inr last)
   · exact col_ok β y p c (.inl foreign)
 · exact rest p hp q (by omega) hi c hc
end A156.Two
end
end
section
noncomputable section
namespace A156.G2.Lift
open A156.C4 A156.Partition A156.Sampling A156.Accepted A156.Tail A156.G2.Thinning
open scoped Classical
def ofList (L : List Mark) : Tape L.length:=fun i=>L[i]
def toList {A : Type} : {q : Nat}→ (Fin q→ A)→ List A
  | 0,_=>[]
  | _ + 1,H=>H 0 :: toList (fun i=>H i.succ)
theorem toList_length {A : Type} : ∀ {q : Nat} (H : Fin q→ A),(toList H).length=q
  | 0,_=>rfl
  | _ + 1,H=>by
    simp only [toList,List.length_cons,toList_length]
theorem toList_get {A : Type} :
    ∀ {q : Nat} (H : Fin q→ A) (i : Fin q),
      (toList H)[i.val]'(by rw [toList_length]; exact i.isLt)=H i
  | 0,_,i=>Fin.elim0 i
  | _ + 1,H,i=>by
    cases i using Fin.cases with
    | zero=>rfl
    | succ j=>exact toList_get (fun k=>H k.succ) j
theorem toList_cases {A : Type} {q : Nat} (x : A) (H : Fin q→ A) :
    toList (Fin.cases x H)=x :: toList H:=by
  simp only [toList,Fin.cases_zero,Fin.cases_succ]
theorem included_ofList_toList {q : Nat} (H : Tape q) : Included (ofList (toList H)) H:=by
  intro j
  have hlt : j.val < q:=Nat.lt_of_lt_of_eq j.isLt (toList_length H)
  refine ⟨⟨j.val,hlt⟩,?_⟩
  exact toList_get H ⟨j.val,hlt⟩
theorem included_toList_ofList {q : Nat} (H : Tape q) : Included H (ofList (toList H)):=by
  intro k
  have hlt : k.val < (toList H).length:=by
    rw [toList_length]
    exact k.isLt
  refine ⟨⟨k.val,hlt⟩,?_⟩
  exact (toList_get H k).symm
theorem full_ofList_toList_iff {q : Nat} (H : Tape q) (t : Mark) :
    Full (ofList (toList H)) t ↔ Full H t :=
  ⟨full_included _ _ t (included_ofList_toList H),
   full_included _ _ t (included_toList_ofList H)⟩
theorem direct_ofList_toList_iff {q : Nat} (H : Tape q) (t : Mark) :
    Direct (ofList (toList H)) t ↔ Direct H t :=
  ⟨direct_included _ _ t (included_ofList_toList H),
   direct_included _ _ t (included_toList_ofList H)⟩
theorem extra_ofList_toList_iff {q : Nat} (H : Tape q) (t : Mark) :
    Extra (ofList (toList H)) t ↔ Extra H t:=by
  unfold Extra
  rw [full_ofList_toList_iff,direct_ofList_toList_iff]
theorem included_append_left (L R : List Mark) : Included (ofList L) (ofList (L ++ R)):=by
 intro j
 have hlt : j.val < (L ++ R).length:=by
  rw [List.length_append]
  have hj:=j.isLt
  omega
 refine ⟨⟨j.val,hlt⟩,?_⟩
 simp only [ofList]
 exact (List.getElem_append_left j.isLt).symm
theorem included_take (c : Nat) (L : List Mark) : Included (ofList (L.take c)) (ofList L):=by
 intro j
 have hj:=j.isLt
 have hlen : (L.take c).length=min c L.length:=List.length_take
 have hlt : j.val < L.length:=by omega
 refine ⟨⟨j.val,hlt⟩,?_⟩
 exact List.getElem_take
theorem take_append_single (c : Nat) (L : List Mark) (x : Mark) :
   (L ++ [x]).take c=if L.length < c then L ++ [x] else L.take c:=by
 by_cases h : L.length < c
 · rw [if_pos h,List.take_of_length_le (by simp; omega)]
 · rw [if_neg h,List.take_append_of_le_length (by omega)]
theorem included_take_append (c : Nat) (L : List Mark) (x : Mark) :
   Included (ofList (L.take c)) (ofList ((L ++ [x]).take c)):=by
 rw [take_append_single]
 by_cases h : L.length < c
 · rw [if_pos h, List.take_of_length_le (by omega)]
   exact included_append_left L [x]
 · rw [if_neg h]
   intro j
   exact ⟨j,rfl⟩
def listMean {A : Type} (a : Mean A) : Nat→ Mean (List A)
  | 0=>Mean.point []
  | q + 1=>a.bind fun x=>(listMean a q).bind fun xs=>Mean.point (x :: xs)
theorem listMean_eq_iid {A : Type} (a : Mean A) (q : Nat) (f : List A→ Rat) :
    (listMean a q).run f=(a.iid q).run (fun H=>f (toList H)):=by
  induction q generalizing f with
  | zero=>rfl
  | succ q ih =>
    simp only [listMean,Mean.iid,Mean.bind,Mean.point]
    apply a.cong
    intro x
    rw [ih (fun xs=>f (x :: xs))]
    apply (a.iid q).cong
    intro H
    rw [toList_cases]
theorem listMean_snoc {A : Type} (a : Mean A) (q : Nat) (f : List A→ Rat) :
    (listMean a (q + 1)).run f =
      (listMean a q).run (fun xs=>a.run (fun z=>f (xs ++ [z]))):=by
  induction q generalizing f with
  | zero=>rfl
  | succ q ih =>
    change a.run (fun x=>(listMean a (q + 1)).run (fun ys=>f (x :: ys))) =
      a.run (fun x=>(listMean a q).run (fun xs=>a.run (fun z=>f ((x :: xs) ++ [z]))))
    apply a.cong
    intro x
    rw [ih (fun ys=>f (x :: ys))]
    simp only [List.cons_append]
theorem listMean_rising_of_append {A : Type} (a : Mean A) {F : List A→ Rat}
    (hAppend : ∀ xs z,F xs ≤ F (xs ++ [z])) :
    RisingQ (fun q=>(listMean a q).run F):=by
  intro q
  dsimp only
  rw [listMean_snoc]
  have hconst : (listMean a q).run F=(listMean a q).run (fun xs=>a.run (fun _=>F xs)):=by
    apply (listMean a q).cong
    intro xs
    exact (a.const (F xs)).symm
  rw [hconst]
  exact (listMean a q).mono (fun xs=>a.mono (fun z=>hAppend xs z))
theorem listMean_length_congr {A : Type} (a : Mean A) (q : Nat) {F G : List A→ Rat}
    (h : ∀ L : List A,L.length=q→ F L=G L) :
    (listMean a q).run F=(listMean a q).run G:=by
  rw [listMean_eq_iid,listMean_eq_iid]
  exact (a.iid q).cong (fun H=>h (toList H) (toList_length H))
theorem listMean_congr_of_take_eq {A : Type} (a : Mean A) {c q : Nat} (hcq : c ≤ q)
    (F : List A→ Rat) :
    (listMean a q).run (fun L=>F (L.take c))=(listMean a c).run (fun L=>F (L.take c)):=by
  obtain ⟨d,rfl⟩:=Nat.exists_eq_add_of_le hcq
  clear hcq
  induction d with
  | zero=>simp
  | succ d ih =>
    rw [← Nat.add_assoc,listMean_snoc]
    have hstep : (listMean a (c + d)).run (fun xs=>a.run (fun z=>F ((xs ++ [z]).take c))) =
        (listMean a (c + d)).run (fun xs=>F (xs.take c)):=by
      apply listMean_length_congr a (c + d)
      intro xs hlen
      have hge : c ≤ xs.length:=by omega
      have hcongr : (fun z=>F ((xs ++ [z]).take c))=fun _=>F (xs.take c):=by
        funext z
        rw [List.take_append_of_le_length hge]
      rw [hcongr,a.const]
    rw [hstep,ih]
theorem mean_comm_ratSum {A B : Type} (b : Mean B) (xs : List A) (F : B→ A→ Rat) :
    b.run (fun y=>ratSum (xs.map (fun x=>F y x))) =
      ratSum (xs.map (fun x=>b.run (fun y=>F y x))):=by
  induction xs with
  | nil =>
    simp only [List.map_nil,ratSum]
    exact b.const 0
  | cons x xs ih =>
    simp only [List.map_cons,ratSum]
    rw [b.add,ih]
theorem mean_comm_uniform {B : Type} (b : Mean B) (n : Nat) (hn : 0 < n) (F : B→ Fin n→ Rat) :
    b.run (fun y=>(uniform n hn).run (fun i=>F y i)) =
      (uniform n hn).run (fun i=>b.run (fun y=>F y i)):=by
  simp only [uniform]
  rw [b.scale,mean_comm_ratSum]
theorem mean_comm_visits {B : Type} (b : Mean B) (β : Books) (y : Target) (p : Position)
    (F : B→ Mark→ Rat) :
    b.run (fun z=>(visits β y p).run (fun t=>F z t)) =
      (visits β y p).run (fun t=>b.run (fun z=>F z t)):=by
  simp only [visits,Mean.bind,Mean.point]
  exact mean_comm_uniform b (total p) (positive p)
    (fun z i=>F z (mark β (readDraw (visit y p i))))
theorem mean_comm_law {B : Type} (b : Mean B) (β : Books) (y : Target) (p : Position)
    (F : B→ Mark→ Rat) :
    b.run (fun z=>(law β y p).run (fun t=>F z t)) =
      (law β y p).run (fun t=>b.run (fun z=>F z t)) :=
  mean_comm_visits b (pinned β) y p F
theorem mean_prob_le_one {A : Type} (a : Mean A) (P : A→ Prop) : a.prob P ≤ 1:=by
  apply a.upper
  intro x
  by_cases h : P x <;> simp [ind,h] <;> decide
theorem rat_sq_le_self {x : Rat} (h0 : 0 ≤ x) (h1 : x ≤ 1) : x ^ 2 ≤ x:=by
  have hmul:=Rat.mul_le_mul_of_nonneg_left h1 h0
  have hsq : x ^ 2=x * x:=by rw [Rat.pow_succ,Rat.pow_succ,Rat.pow_zero]; grind
  rw [hsq]
  grind
theorem rat_sq_mono {x y : Rat} (hx : 0 ≤ x) (hxy : x ≤ y) : x ^ 2 ≤ y ^ 2:=by
  have h1:=Rat.mul_le_mul_of_nonneg_left hxy hx
  have hy : 0 ≤ y:=by grind
  have h2:=Rat.mul_le_mul_of_nonneg_right hxy hy
  have hsq1 : x ^ 2=x * x:=by rw [Rat.pow_succ,Rat.pow_succ,Rat.pow_zero]; grind
  have hsq2 : y ^ 2=y * y:=by rw [Rat.pow_succ,Rat.pow_succ,Rat.pow_zero]; grind
  rw [hsq1,hsq2]
  exact Rat.le_trans h1 h2
def localTrue (a : Mean Mark) (L : List Mark) : Rat :=
 a.prob (fun t=>Full (ofList L) t)
def localDirect (a : Mean Mark) (L : List Mark) : Rat :=
 a.prob (fun t=>Direct (ofList L) t)
def localDirectCap (c : Nat) (a : Mean Mark) (L : List Mark) : Rat :=
 localDirect a (L.take c)
def localExtra (a : Mean Mark) (L : List Mark) : Rat :=
 a.prob (fun t=>Extra (ofList L) t)
def localDirectHigh (c : Nat) (a : Mean Mark) (L : List Mark) : Rat :=
 localDirect a L - localDirectCap c a L
theorem localDirect_nil (a : Mean Mark) : localDirect a []=0:=by
 unfold localDirect
 apply a.empty
 intro t h
 have h0 : Full (q:=0) (fun i=>Fin.elim0 i) t :=
  full_included (ofList []) (fun i=>Fin.elim0 i) t (fun j=>Fin.elim0 j) (direct_full _ t h)
 exact A156.Partition.empty t h0
theorem localDirectCap_nil (c : Nat) (a : Mean Mark) : localDirectCap c a []=0:=by
 unfold localDirectCap
 simpa using localDirect_nil a
theorem localTrue_nonneg (a : Mean Mark) (L : List Mark) : 0 ≤ localTrue a L :=
 a.nonneg _
theorem localTrue_le_one (a : Mean Mark) (L : List Mark) : localTrue a L ≤ 1 :=
 mean_prob_le_one a _
theorem localTrue_sq_le (a : Mean Mark) (L : List Mark) :
  localTrue a L ^ 2 ≤ localTrue a L :=
 rat_sq_le_self (localTrue_nonneg a L) (localTrue_le_one a L)
theorem localDirect_nonneg (a : Mean Mark) (L : List Mark) : 0 ≤ localDirect a L :=
 a.nonneg _
theorem localDirect_le_one (a : Mean Mark) (L : List Mark) : localDirect a L ≤ 1 :=
 mean_prob_le_one a _
theorem localDirectCap_nonneg (c : Nat) (a : Mean Mark) (L : List Mark) :
  0 ≤ localDirectCap c a L :=
 localDirect_nonneg a (L.take c)
theorem localDirectCap_le_one (c : Nat) (a : Mean Mark) (L : List Mark) :
  localDirectCap c a L ≤ 1 :=
 localDirect_le_one a (L.take c)
theorem localDirectCap_le_localDirect (c : Nat) (a : Mean Mark) (L : List Mark) :
  localDirectCap c a L ≤ localDirect a L :=
 a.weak (fun t h=>direct_included (ofList (L.take c)) (ofList L) t (included_take c L) h)
theorem localDirect_le_localTrue (a : Mean Mark) (L : List Mark) :
  localDirect a L ≤ localTrue a L :=
 a.weak (fun t h=>direct_full (ofList L) t h)
theorem localTrue_eq_direct_add_extra (a : Mean Mark) (L : List Mark) :
   localTrue a L=localDirect a L + localExtra a L:=by
 unfold localTrue localDirect localExtra Mean.prob
 rw [← a.add]
 apply a.cong
 intro t
 by_cases hd : Direct (ofList L) t
 · simp [ind,Extra,hd,direct_full _ t hd,Rat.add_zero]
 · have he : Extra (ofList L) t ↔ Full (ofList L) t:=⟨And.left,fun h=>⟨h,hd⟩⟩
   dsimp only
   rw [he]
   simp [ind,hd,Rat.zero_add]
theorem localTrue_append_mono (a : Mean Mark) (L : List Mark) (x : Mark) :
  localTrue a L ≤ localTrue a (L ++ [x]) :=
 a.weak (fun t h=>full_included (ofList L) (ofList (L ++ [x])) t (included_append_left L [x]) h)
theorem localDirectCap_append_mono (c : Nat) (a : Mean Mark) (L : List Mark) (x : Mark) :
  localDirectCap c a L ≤ localDirectCap c a (L ++ [x]) :=
 a.weak (fun t h =>
  direct_included (ofList (L.take c)) (ofList ((L ++ [x]).take c)) t
   (included_take_append c L x) h)
theorem success_zero (a : Mean Mark) : success a 0=0:=by
 unfold success
 refine Eq.trans (a.cong (g:=fun _=>0) ?_) (a.const 0)
 intro t
 apply Mean.empty
 intro H h
 have h0 : Full (q:=0) (fun i=>Fin.elim0 i) t :=
  full_included H (fun i=>Fin.elim0 i) t (fun j=>Fin.elim0 j) h
 exact A156.Partition.empty t h0
theorem success_rising (a : Mean Mark) : RisingQ (success a):=by
 intro q
 unfold success
 apply a.mono
 intro t
 have hconst : (a.iid q).prob (fun H=>Full H t) =
   a.run (fun _=>(a.iid q).prob (fun H=>Full H t)):=(a.const _).symm
 rw [hconst]
 simp only [Mean.iid,Mean.prob,Mean.bind,Mean.point]
 apply a.mono
 intro x
 exact (a.iid q).weak (fun H hH =>
  full_included H (Fin.cases x H) t (fun j=>⟨j.succ,rfl⟩) hH)
theorem direct_zero (a : Mean Mark) : direct a 0=0:=by
 unfold direct Tail.sample joint
 simp only [Mean.prob,Mean.bind,Mean.point,Mean.iid]
 refine Eq.trans (a.cong (g:=fun _=>0) ?_) (a.const 0)
 intro t
 have hfalse : ¬ Direct (fun i : Fin 0=>Fin.elim0 i) t :=
  fun h=>A156.Partition.empty t (direct_full _ t h)
 simp [ind,hfalse]
theorem direct_nonneg (a : Mean Mark) : NonnegQ (direct a):=by
 intro q
 exact (Tail.sample a q).nonneg _
theorem direct_le_one (a : Mean Mark) (q : Nat) : direct a q ≤ 1 :=
 mean_prob_le_one (Tail.sample a q) _
theorem direct_rising (a : Mean Mark) : RisingQ (direct a):=by
 intro q
 unfold direct Tail.sample joint
 simp only [Mean.prob,Mean.bind,Mean.point]
 apply a.mono
 intro t
 have hconst : (a.iid q).run (fun H=>ind (Direct H t)) =
   a.run (fun _=>(a.iid q).run (fun H=>ind (Direct H t))):=(a.const _).symm
 rw [hconst]
 simp only [Mean.iid,Mean.bind,Mean.point]
 apply a.mono
 intro x
 exact (a.iid q).weak (fun H hH =>
  direct_included H (Fin.cases x H) t (fun j=>⟨j.succ,rfl⟩) hH)
theorem success_eq_listMean (β : Books) (y : Target) (p : Position) (q : Nat) :
  success (law β y p) q=(listMean (law β y p) q).run (localTrue (law β y p)):=by
 unfold success localTrue Mean.prob
 rw [mean_comm_law (listMean (law β y p) q) β y p (fun L t=>ind (Full (ofList L) t))]
 apply (law β y p).cong
 intro t
 rw [listMean_eq_iid]
 apply ((law β y p).iid q).cong
 intro H
 simp only [full_ofList_toList_iff]
theorem direct_eq_listMean (β : Books) (y : Target) (p : Position) (q : Nat) :
  direct (law β y p) q=(listMean (law β y p) q).run (localDirect (law β y p)):=by
 unfold direct Tail.sample joint localDirect Mean.prob
 simp only [Mean.bind,Mean.point]
 rw [mean_comm_law (listMean (law β y p) q) β y p (fun L t=>ind (Direct (ofList L) t))]
 apply (law β y p).cong
 intro t
 rw [listMean_eq_iid]
 apply ((law β y p).iid q).cong
 intro H
 simp only [direct_ofList_toList_iff]
theorem extra_eq_listMean (β : Books) (y : Target) (p : Position) (q : Nat) :
  extra (law β y p) q=(listMean (law β y p) q).run (localExtra (law β y p)):=by
 unfold extra localExtra Mean.prob
 rw [mean_comm_law (listMean (law β y p) q) β y p (fun L t=>ind (Extra (ofList L) t))]
 apply (law β y p).cong
 intro t
 rw [listMean_eq_iid]
 apply ((law β y p).iid q).cong
 intro H
 simp only [extra_ofList_toList_iff]
def directCapMean (c : Nat) (a : Mean Mark) (q : Nat) : Rat :=
 (listMean a q).run (localDirectCap c a)
theorem directCapMean_zero (c : Nat) (a : Mean Mark) : directCapMean c a 0=0:=by
 simp only [directCapMean,listMean,Mean.point,localDirectCap_nil]
theorem directCapMean_nonneg (c : Nat) (a : Mean Mark) : NonnegQ (directCapMean c a):=by
 intro q
 unfold directCapMean
 rw [← (listMean a q).const 0]
 exact (listMean a q).mono (fun L=>localDirectCap_nonneg c a L)
theorem directCapMean_rising (c : Nat) (a : Mean Mark) : RisingQ (directCapMean c a) :=
 listMean_rising_of_append a (localDirectCap_append_mono c a)
theorem directCapMean_plateau (c : Nat) (a : Mean Mark) {q : Nat} (hcq : c ≤ q) :
    directCapMean c a q=directCapMean c a c :=
  listMean_congr_of_take_eq a hcq (localDirect a)
theorem directCapMean_le_direct (c : Nat) (β : Books) (y : Target) (p : Position) (q : Nat) :
  directCapMean c (law β y p) q ≤ direct (law β y p) q:=by
 rw [direct_eq_listMean]
 unfold directCapMean
 exact (listMean (law β y p) q).mono (fun L=>localDirectCap_le_localDirect c (law β y p) L)
end A156.G2.Lift
end
end
section
noncomputable section
namespace A156.G2.Lift
open A156.C4 A156.Partition A156.Sampling A156.Accepted A156.Tail A156.G2.Thinning
open scoped Classical
theorem rat_sq_eq_mul (x : Rat) : x ^ 2=x * x:=by
 rw [Rat.pow_succ,Rat.pow_succ,Rat.pow_zero]
 grind
theorem rat_sq_nonneg (x : Rat) : 0 ≤ x ^ 2:=by
 rw [rat_sq_eq_mul]
 by_cases hx : 0 ≤ x
 · exact Rat.mul_nonneg hx hx
 · have hnx : 0 ≤ -x := by grind
   have hmul : 0 ≤ (-x) * (-x):=Rat.mul_nonneg hnx hnx
   have heq : (-x) * (-x)=x * x:=by grind
   rw [heq] at hmul
   exact hmul
theorem rat_eq_zero_of_sq_le_zero {x : Rat} (h : x ^ 2 ≤ 0) : x=0:=by
  by_cases hx : x=0
  · exact hx
  · have hpos : 0 < x ^ 2:=by
      rw [rat_sq_eq_mul]
      by_cases hgt : 0 < x
      · exact Rat.mul_pos hgt hgt
      · have hneg : 0 < -x := by grind
        have hm:=Rat.mul_pos hneg hneg
        have heq : (-x) * (-x)=x * x:=by grind
        rw [heq] at hm
        exact hm
    grind
theorem rat_div_self_mul {a b : Rat} (hb : b ≠ 0) : (a * b) / b=a:=by
  rw [Rat.div_def,Rat.mul_assoc,Rat.mul_inv_cancel _ hb,Rat.mul_one]
theorem rat_mul_div_cancel_left {a b : Rat} (hb : b ≠ 0) : b * (a / b)=a:=by
  rw [Rat.div_def]
  have h1 : b * (a * b⁻¹)=a * (b * b⁻¹):=by grind
  rw [h1,Rat.mul_inv_cancel _ hb,Rat.mul_one]
def posPart (x : Rat) : Rat:=max 0 x
def clipD (D x : Rat) : Rat:=min x (2 * D)
def ell (D x : Rat) : Rat :=
 if x ≤ 2 * D then x ^ 2 / (4 * D) else x - D
theorem posPart_eq_ind_mul (x : Rat) : posPart x=ind (0 < x) * x:=by
 unfold posPart ind
 by_cases h : 0 < x <;> simp [h] <;> grind
theorem max_eq_add_posPart (C x : Rat) : max C x=C + posPart (x - C):=by
 unfold posPart
 grind
theorem clipD_le_self (D x : Rat) : clipD D x ≤ x:=by
 unfold clipD
 grind
theorem clipD_mono (D : Rat) {x y : Rat} (hxy : x ≤ y) : clipD D x ≤ clipD D y:=by
  unfold clipD
  grind
theorem clip_identity {D : Rat} (hD : 0 < D) (x : Rat) :
    x - clipD D x + clipD D x ^ 2 / (4 * D)=ell D x:=by
  unfold clipD ell
  by_cases h : x ≤ 2 * D
  · rw [if_pos h]
    have hmin : min x (2 * D)=x:=by grind
    rw [hmin]
    grind
  · rw [if_neg h]
    have hmin : min x (2 * D)=2 * D:=by grind
    rw [hmin]
    have h4D : 4 * D ≠ 0:=by grind
    have hsq : (2 * D) ^ 2=D * (4 * D):=by rw [rat_sq_eq_mul]; grind
    rw [hsq,rat_div_self_mul h4D]
    grind
theorem ell_zero {D : Rat} (hD : 0 < D) : ell D 0=0:=by
  unfold ell
  rw [if_pos (by grind : (0 : Rat) ≤ 2 * D),rat_sq_eq_mul,Rat.div_def]
  grind
theorem ell_nonneg {D : Rat} (hD : 0 < D) (x : Rat) : 0 ≤ ell D x:=by
  unfold ell
  by_cases h : x ≤ 2 * D
  · rw [if_pos h,Rat.div_def]
    exact Rat.mul_nonneg (rat_sq_nonneg x) (Rat.le_of_lt (Rat.inv_pos.mpr (by grind)))
  · rw [if_neg h]
    grind
theorem ell_le_self {D x : Rat} (hD : 0 < D) (hx : 0 ≤ x) : ell D x ≤ x:=by
  unfold ell
  by_cases h : x ≤ 2 * D
  · rw [if_pos h]
    apply rat_div_le_of_le_mul (by grind : 0 < 4 * D)
    rw [rat_sq_eq_mul]
    have h1 : x * x ≤ x * (2 * D):=Rat.mul_le_mul_of_nonneg_left h hx
    have h2 : 0 ≤ x * (2 * D):=Rat.mul_nonneg hx (by grind)
    grind
  · rw [if_neg h]
    grind
theorem ell_mono {D x y : Rat} (hD : 0 < D) (hx : 0 ≤ x) (hxy : x ≤ y) :
    ell D x ≤ ell D y:=by
  unfold ell
  have h4Dpos : (0 : Rat) < 4 * D:=by grind
  have h4Dinv : (0 : Rat) ≤ (4 * D)⁻¹ := Rat.le_of_lt (Rat.inv_pos.mpr h4Dpos)
  by_cases h1 : x ≤ 2 * D
  · rw [if_pos h1]
    by_cases h2 : y ≤ 2 * D
    · rw [if_pos h2,Rat.div_def,Rat.div_def]
      exact Rat.mul_le_mul_of_nonneg_right (rat_sq_mono hx hxy) h4Dinv
    · rw [if_neg h2]
      have hsq : x ^ 2 ≤ (2 * D) ^ 2:=rat_sq_mono hx h1
      have hleD : x ^ 2 / (4 * D) ≤ D:=by
        apply rat_div_le_of_le_mul h4Dpos
        have h2Dsq : (2 * D) ^ 2=D * (4 * D):=by rw [rat_sq_eq_mul]; grind
        rw [h2Dsq] at hsq
        exact hsq
      grind
  · have h2 : ¬ (y ≤ 2 * D) := by grind
    rw [if_neg h1,if_neg h2]
    grind
def clippedDirect (c : Nat) (D α : Rat) (a : Mean Mark) (L : List Mark) : Rat :=
 clipD D (α * localDirectCap c a L)
def ellDirectCapMean (c : Nat) (D α : Rat) (a : Mean Mark) (q : Nat) : Rat :=
 (listMean a q).run (fun L=>ell D (α * localDirectCap c a L))
theorem clippedDirect_append_mono (c : Nat) (D : Rat) {α : Rat} (hα : 0 ≤ α)
    (a : Mean Mark) (L : List Mark) (x : Mark) :
    clippedDirect c D α a L ≤ clippedDirect c D α a (L ++ [x]) :=
  clipD_mono D (Rat.mul_le_mul_of_nonneg_left (localDirectCap_append_mono c a L x) hα)
theorem ellDirectCapMean_zero (c : Nat) {D : Rat} (hD : 0 < D) (α : Rat) (a : Mean Mark) :
    ellDirectCapMean c D α a 0=0:=by
  simp only [ellDirectCapMean,listMean,Mean.point,localDirectCap_nil,Rat.mul_zero,ell_zero hD]
theorem ellDirectCapMean_nonneg (c : Nat) {D : Rat} (hD : 0 < D) (α : Rat)
    (a : Mean Mark) : NonnegQ (ellDirectCapMean c D α a):=by
  intro q
  unfold ellDirectCapMean
  rw [← (listMean a q).const 0]
  exact (listMean a q).mono (fun L=>ell_nonneg hD _)
theorem ellDirectCapMean_rising (c : Nat) {D α : Rat} (hD : 0 < D) (hα : 0 ≤ α)
    (a : Mean Mark) : RisingQ (ellDirectCapMean c D α a):=by
  apply listMean_rising_of_append a
  intro xs z
  exact ell_mono hD (Rat.mul_nonneg hα (localDirectCap_nonneg c a xs))
    (Rat.mul_le_mul_of_nonneg_left (localDirectCap_append_mono c a xs z) hα)
theorem mean_sub {Ω : Type} (μ : Mean Ω) (f g : Ω → Rat) :
    μ.run (fun ω => f ω - g ω) = μ.run f - μ.run g:=by
  have h : (fun ω => f ω - g ω)=fun ω => f ω + (-1 : Rat) * g ω := by
    funext ω; grind
  rw [h,μ.add,μ.scale]
  grind
theorem mean_sumFinQ {Ω : Type} (μ : Mean Ω) :
    ∀ {k : Nat} (F : Fin k→ Ω → Rat),
      μ.run (fun ω => sumFinQ k (fun p=>F p ω))=sumFinQ k (fun p => μ.run (F p))
  | 0,_ => μ.const 0
  | k + 1,F=>by
    simp only [sumFinQ]
    rw [μ.add,mean_sumFinQ μ (fun p=>F p.castSucc)]
theorem mean_sq_nonneg {Ω : Type} (μ : Mean Ω) (f : Ω → Rat) :
    0 ≤ μ.run (fun ω => f ω ^ 2):=by
  rw [← μ.const 0]
  exact μ.mono (fun ω => rat_sq_nonneg (f ω))
def cov {Ω : Type} (μ : Mean Ω) (X Y : Ω → Rat) : Rat :=
  μ.run (fun ω => (X ω - μ.run X) * (Y ω - μ.run Y))
def variance {Ω : Type} (μ : Mean Ω) (Y : Ω → Rat) : Rat :=
  μ.run (fun ω => (Y ω - μ.run Y) ^ 2)
theorem variance_eq_cov {Ω : Type} (μ : Mean Ω) (Y : Ω → Rat) :
    variance μ Y=cov μ Y Y:=by
  unfold variance cov
  apply μ.cong
  intro ω
  exact rat_sq_eq_mul _
theorem cov_eq_sub {Ω : Type} (μ : Mean Ω) (X Y : Ω → Rat) :
    cov μ X Y = μ.run (fun ω => X ω * Y ω) - μ.run X * μ.run Y:=by
  unfold cov
  have hexp : (fun ω => (X ω - μ.run X) * (Y ω - μ.run Y)) =
      fun ω => (X ω * Y ω - μ.run X * Y ω) - (X ω * μ.run Y - μ.run X * μ.run Y):=by
    funext ω; grind
  rw [hexp,mean_sub,mean_sub,mean_sub,μ.scale,μ.right,μ.const]
  grind
theorem variance_eq_sub {Ω : Type} (μ : Mean Ω) (Y : Ω → Rat) :
    variance μ Y = μ.run (fun ω => Y ω ^ 2) - μ.run Y ^ 2:=by
  rw [variance_eq_cov,cov_eq_sub,rat_sq_eq_mul]
  have hsq : (fun ω => Y ω * Y ω)=fun ω => Y ω ^ 2:=by
    funext ω; exact (rat_sq_eq_mul _).symm
  rw [hsq]
theorem variance_le_second_moment {Ω : Type} (μ : Mean Ω) (Y : Ω → Rat) :
    variance μ Y ≤ μ.run (fun ω => Y ω ^ 2):=by
  rw [variance_eq_sub]
  have hsq:=rat_sq_nonneg (μ.run Y)
  grind
theorem variance_ind {Ω : Type} (μ : Mean Ω) (P : Ω → Prop) :
    variance μ (fun ω => ind (P ω)) = μ.prob P * (1 - μ.prob P):=by
  rw [variance_eq_sub,rat_sq_eq_mul]
  have hsq : (fun ω => ind (P ω) ^ 2)=fun ω => ind (P ω):=by
    funext ω
    by_cases h : P ω <;> simp [ind,h] <;> decide
  rw [hsq]
  change μ.prob P - μ.prob P * μ.prob P = μ.prob P * (1 - μ.prob P)
  grind
theorem mean_cauchy_schwarz {Ω : Type} (μ : Mean Ω) (A B : Ω → Rat) :
    μ.run (fun ω => A ω * B ω) ^ 2 ≤
      μ.run (fun ω => A ω ^ 2) * μ.run (fun ω => B ω ^ 2):=by
  let a2 := μ.run (fun ω => A ω ^ 2)
  let ab := μ.run (fun ω => A ω * B ω)
  let b2 := μ.run (fun ω => B ω ^ 2)
  have ha2_nn : 0 ≤ a2:=mean_sq_nonneg μ A
  have hquad : ∀ t : Rat,0 ≤ t ^ 2 * a2 - 2 * t * ab + b2:=by
    intro t
    have h0:=mean_sq_nonneg μ (fun ω => t * A ω - B ω)
    have hexp : (fun ω => (t * A ω - B ω) ^ 2) =
        fun ω => (t ^ 2 * A ω ^ 2 - (2 * t) * (A ω * B ω)) + B ω ^ 2:=by
      funext ω
      rw [rat_sq_eq_mul,rat_sq_eq_mul,rat_sq_eq_mul,rat_sq_eq_mul]
      grind
    rw [hexp,μ.add,mean_sub,μ.scale,μ.scale] at h0
    change 0 ≤ t ^ 2 * a2 - (2 * t) * ab + b2 at h0
    grind
  by_cases ha0 : a2=0
  · by_cases hab0 : ab=0
    · change ab ^ 2 ≤ a2 * b2
      rw [ha0,hab0,rat_sq_eq_mul]
      grind
    · have ht:=hquad ((b2 + 1) / (2 * ab))
      rw [ha0] at ht
      have h2ne : 2 * ab ≠ 0:=by grind
      have hcancel : 2 * ((b2 + 1) / (2 * ab)) * ab=b2 + 1:=by
        have h1 : 2 * ((b2 + 1) / (2 * ab)) * ab=(2 * ab) * ((b2 + 1) / (2 * ab)):=by grind
        rw [h1,rat_mul_div_cancel_left h2ne]
      grind
  · have ha_pos : 0 < a2 := by grind
    have hane : a2 ≠ 0:=ha0
    have ht:=hquad (ab / a2)
    have h1 : (ab / a2) ^ 2 * a2=ab ^ 2 / a2:=by
      rw [rat_sq_eq_mul,rat_sq_eq_mul,Rat.div_def,Rat.div_def]
      have hcancel : ab * a2⁻¹ * (ab * a2⁻¹) * a2=ab * ab * a2⁻¹ * (a2 * a2⁻¹):=by grind
      rw [hcancel,Rat.mul_inv_cancel _ hane,Rat.mul_one]
    have h2 : 2 * (ab / a2) * ab=2 * (ab ^ 2 / a2):=by
      rw [rat_sq_eq_mul,Rat.div_def,Rat.div_def]
      grind
    rw [h1,h2] at ht
    have hdiv : ab ^ 2 / a2 ≤ b2:=by grind
    have hmul:=Rat.mul_le_mul_of_nonneg_left hdiv (Rat.le_of_lt ha_pos)
    rw [rat_mul_div_cancel_left hane] at hmul
    change ab ^ 2 ≤ a2 * b2
    grind
theorem cov_ind_le_young {Ω : Type} (μ : Mean Ω) (Y : Ω → Rat) (P : Ω → Prop)
    {D : Rat} (hD : 0 < D) :
    cov μ Y (fun ω => ind (P ω)) ≤
      D * μ.prob P + (1 - μ.prob P) * (variance μ Y / (4 * D)):=by
  let I : Ω → Rat:=fun ω => ind (P ω)
  let α : Rat := μ.prob P
  have hα0 : 0 ≤ α := μ.nonneg P
  have hα1 : α ≤ 1:=mean_prob_le_one μ P
  by_cases h1 : α = 1
  · have hcs:=mean_cauchy_schwarz μ (fun ω => Y ω - μ.run Y) (fun ω => I ω - α)
    have hvarI : μ.run (fun ω => (I ω - α) ^ 2)=0:=by
      have hv:=variance_ind μ P
      change μ.run (fun ω => (I ω - α) ^ 2) = α * (1 - α) at hv
      rw [hv,h1]
      grind
    rw [hvarI,Rat.mul_zero] at hcs
    have hcov0 : cov μ Y I=0:=rat_eq_zero_of_sq_le_zero hcs
    change cov μ Y I ≤ D * α + (1 - α) * (variance μ Y / (4 * D))
    rw [hcov0,h1]
    grind
  · have h1m_pos : 0 < 1 - α := by grind
    let t : Rat:=(1 - α) / (2 * D)
    have ht_pos : 0 < t:=by
      rw [show t=(1 - α) * (2 * D)⁻¹ from Rat.div_def _ _]
      exact Rat.mul_pos h1m_pos (Rat.inv_pos.mpr (by grind))
    have h0:=mean_sq_nonneg μ (fun ω => t * (Y ω - μ.run Y) - (I ω - α))
    have hexp : (fun ω => (t * (Y ω - μ.run Y) - (I ω - α)) ^ 2) =
        fun ω => (t ^ 2 * (Y ω - μ.run Y) ^ 2 - (2 * t) * ((Y ω - μ.run Y) * (I ω - α))) +
          (I ω - α) ^ 2:=by
      funext ω
      rw [rat_sq_eq_mul,rat_sq_eq_mul,rat_sq_eq_mul,rat_sq_eq_mul]
      grind
    rw [hexp,μ.add,mean_sub,μ.scale,μ.scale] at h0
    have hvarI : μ.run (fun ω => (I ω - α) ^ 2) = α * (1 - α):=variance_ind μ P
    change 0 ≤ t ^ 2 * variance μ Y - (2 * t) * cov μ Y I + μ.run (fun ω => (I ω - α) ^ 2) at h0
    rw [hvarI] at h0
    have h2t_pos : 0 < 2 * t:=by grind
    have h2t_ne : 2 * t ≠ 0:=by grind
    have h2t_eq : 2 * t=(1 - α) / D:=by
      simp only [t,Rat.div_def]
      have h2ne : (2 : Rat) ≠ 0:=by decide
      have hDne : D ≠ 0:=by grind
      have hinv : (2 * D)⁻¹ = (2 : Rat)⁻¹ * D⁻¹ := rat_inv_mul_pos (by decide) hD
      rw [hinv]
      have hc : 2 * ((1 - α) * ((2 : Rat)⁻¹ * D⁻¹))=(2 * (2 : Rat)⁻¹) * ((1 - α) * D⁻¹):=by
        grind
      rw [hc,Rat.mul_inv_cancel _ h2ne,Rat.one_mul]
    have htsq_div : t ^ 2 * variance μ Y=(2 * t) * ((1 - α) * (variance μ Y / (4 * D))):=by
      have h2Dne : 2 * D ≠ 0:=by grind
      have h4Dne : 4 * D ≠ 0:=by grind
      have h2ne : (2 : Rat) ≠ 0:=by decide
      have hDne : D ≠ 0:=by grind
      have hinv2D : (2 * D)⁻¹ = (2 : Rat)⁻¹ * D⁻¹ := rat_inv_mul_pos (by decide) hD
      have hinv4D : (4 * D)⁻¹ = (4 : Rat)⁻¹ * D⁻¹ := rat_inv_mul_pos (by decide) hD
      have h22 : (2 : Rat)⁻¹ * (2 : Rat)⁻¹ = (4 : Rat)⁻¹ := by decide +kernel
      simp only [t,rat_sq_eq_mul,Rat.div_def,hinv2D,hinv4D]
      have hmul : (1 - α) * ((2 : Rat)⁻¹ * D⁻¹) * ((1 - α) * ((2 : Rat)⁻¹ * D⁻¹)) * variance μ Y =
          (1 - α) * (1 - α) * ((2 : Rat)⁻¹ * (2 : Rat)⁻¹) * D⁻¹ * D⁻¹ * variance μ Y:=by grind
      have hmul2 : 2 * ((1 - α) * ((2 : Rat)⁻¹ * D⁻¹)) *
            ((1 - α) * (variance μ Y * ((4 : Rat)⁻¹ * D⁻¹))) =
          (2 * (2 : Rat)⁻¹) * ((1 - α) * (1 - α) * (4 : Rat)⁻¹ * D⁻¹ * D⁻¹ * variance μ Y):=by
        grind
      rw [hmul,h22,hmul2,Rat.mul_inv_cancel _ h2ne,Rat.one_mul]
    have hα_eq : α * (1 - α)=(2 * t) * (D * α):=by
      rw [h2t_eq,Rat.div_def]
      have hDne : D ≠ 0:=by grind
      have hc : (1 - α) * D⁻¹ * (D * α) = α * (1 - α) * (D * D⁻¹):=by grind
      rw [hc,Rat.mul_inv_cancel _ hDne,Rat.mul_one]
    have hbound : (2 * t) * cov μ Y I ≤
        (2 * t) * (D * α + (1 - α) * (variance μ Y / (4 * D))):=by
      rw [Rat.mul_add,← htsq_div,← hα_eq]
      grind
    exact Rat.le_of_mul_le_mul_left hbound h2t_pos
theorem clip_excess_le_of_var {Ω : Type} (μ : Mean Ω) (X Y : Ω → Rat) {C M b : Rat}
    (hXY : ∀ ω,Y ω ≤ X ω) (hM : μ.run X ≤ M) (hD : 0 < C - M + b)
    (hBudget : μ.run (fun ω => X ω - Y ω) + variance μ Y / (4 * (C - M + b)) ≤ b) :
    μ.run (fun ω => posPart (X ω - C)) ≤ b ∧ μ.run (fun ω => max C (X ω)) ≤ C + b:=by
  let D : Rat:=C - M + b
  let I : Ω → Rat:=fun ω => ind (C < X ω)
  let α : Rat := μ.prob (fun ω => C < X ω)
  let R : Ω → Rat:=fun ω => X ω - Y ω
  have hα0 : 0 ≤ α := μ.nonneg _
  have hα1 : α ≤ 1:=mean_prob_le_one μ _
  have hR_nn : ∀ ω,0 ≤ R ω := fun ω => by have:=hXY ω; grind
  have hpos_eq : (fun ω => posPart (X ω - C))=fun ω => I ω * (X ω - C):=by
    funext ω
    have hiff : (0 < X ω - C) ↔ (C < X ω):=by grind
    rw [posPart_eq_ind_mul]
    simp only [I,hiff]
  have hdecomp : μ.run (fun ω => I ω * (X ω - C)) =
      α * (μ.run X - C) + (μ.run (fun ω => I ω * R ω) - α * μ.run R) + cov μ Y I:=by
    rw [cov_eq_sub]
    have hsplit : (fun ω => I ω * (X ω - C)) =
        fun ω => I ω * Y ω + I ω * R ω - C * I ω := by
      funext ω; simp only [R]; grind
    have hXYsum : μ.run X = μ.run Y + μ.run R:=by
      have h1 : X=fun ω => Y ω + R ω := by funext ω; simp only [R]; grind
      rw [h1,μ.add]
    have hcomm : μ.run (fun ω => Y ω * I ω) = μ.run (fun ω => I ω * Y ω) :=
      μ.cong (fun ω => Rat.mul_comm _ _)
    rw [hsplit,mean_sub,μ.add,μ.scale,hcomm,hXYsum]
    change μ.run (fun ω => I ω * Y ω) + μ.run (fun ω => I ω * R ω) - C * α =
      α * (μ.run Y + μ.run R - C) + (μ.run (fun ω => I ω * R ω) - α * μ.run R) +
        (μ.run (fun ω => I ω * Y ω) - μ.run Y * α)
    grind
  have hIR : μ.run (fun ω => I ω * R ω) ≤ μ.run R:=by
    apply μ.mono
    intro ω
    have hI1 : I ω ≤ 1:=by simp only [I,ind]; split <;> decide
    have hmul:=Rat.mul_le_mul_of_nonneg_right hI1 (hR_nn ω)
    grind
  have hcov:=cov_ind_le_young μ Y (fun ω => C < X ω) hD
  have hαMC : α * (μ.run X - C) ≤ α * (M - C) :=
    Rat.mul_le_mul_of_nonneg_left (by grind) hα0
  have h1m_nn : 0 ≤ 1 - α := by grind
  have hbud_mul:=Rat.mul_le_mul_of_nonneg_left hBudget h1m_nn
  have hexcess : μ.run (fun ω => posPart (X ω - C)) ≤ b:=by
    rw [hpos_eq,hdecomp]
    change α * (μ.run X - C) + (μ.run (fun ω => I ω * R ω) - α * μ.run R) + cov μ Y I ≤ b
    have hstep1 : α * (μ.run X - C) + (μ.run (fun ω => I ω * R ω) - α * μ.run R) + cov μ Y I ≤
        α * (M - C) + (1 - α) * μ.run R + (D * α + (1 - α) * (variance μ Y / (4 * D))):=by
      grind
    have hstep2 : α * (M - C) + (1 - α) * μ.run R +
          (D * α + (1 - α) * (variance μ Y / (4 * D))) =
        α * b + (1 - α) * (μ.run R + variance μ Y / (4 * D)):=by
      simp only [D]
      grind
    rw [hstep2] at hstep1
    have hstep3 : α * b + (1 - α) * (μ.run R + variance μ Y / (4 * D)) ≤
        α * b + (1 - α) * b:=by
      change α * b + (1 - α) * (μ.run (fun ω => X ω - Y ω) + variance μ Y / (4 * (C - M + b))) ≤
        α * b + (1 - α) * b
      grind
    have hstep4 : α * b + (1 - α) * b=b:=by grind
    grind
  have hmax : μ.run (fun ω => max C (X ω)) ≤ C + b:=by
    have hcongr : μ.run (fun ω => max C (X ω))=C + μ.run (fun ω => posPart (X ω - C)):=by
      have heq : (fun ω => max C (X ω))=fun ω => C + posPart (X ω - C):=by
        funext ω; exact max_eq_add_posPart C (X ω)
      rw [heq,μ.add,μ.const]
    rw [hcongr]
    grind
  exact ⟨hexcess,hmax⟩
theorem variance_sumFinQ {Ω : Type} (μ : Mean Ω) {k : Nat} (Y : Fin k→ Ω → Rat) :
    variance μ (fun ω => sumFinQ k (fun p=>Y p ω)) =
      sumFinQ k (fun p=>sumFinQ k (fun q=>cov μ (Y p) (Y q))):=by
  rw [variance_eq_sub,mean_sumFinQ,rat_sq_eq_mul,sumFinQ_mul_sumFinQ]
  have hsq : μ.run (fun ω => sumFinQ k (fun p=>Y p ω) ^ 2) =
      sumFinQ k (fun p=>sumFinQ k (fun q => μ.run (fun ω => Y p ω * Y q ω))):=by
    have h1 : (fun ω => sumFinQ k (fun p=>Y p ω) ^ 2) =
        fun ω => sumFinQ k (fun p=>sumFinQ k (fun q=>Y p ω * Y q ω)):=by
      funext ω
      rw [rat_sq_eq_mul,sumFinQ_mul_sumFinQ]
    rw [h1,mean_sumFinQ]
    apply sumFinQ_congr
    intro p
    exact mean_sumFinQ μ (fun q ω => Y p ω * Y q ω)
  rw [hsq]
  have hsub_double : ∀ {n : Nat} (A B : Fin n→ Rat),
      sumFinQ n A - sumFinQ n B=sumFinQ n (fun i=>A i - B i):=by
    intro n
    induction n with
    | zero=>intro A B; unfold sumFinQ; grind
    | succ n ih =>
      intro A B
      simp only [sumFinQ]
      rw [← ih (fun i=>A i.castSucc) (fun i=>B i.castSucc)]
      grind
  rw [hsub_double]
  apply sumFinQ_congr
  intro p
  rw [hsub_double]
  apply sumFinQ_congr
  intro q
  exact (cov_eq_sub μ (Y p) (Y q)).symm
theorem variance_sumFinQ_le_of_cov_nonpos {Ω : Type} (μ : Mean Ω) {k : Nat}
    (Y : Fin k→ Ω → Rat)
    (hneg : ∀ p q : Fin k,p ≠ q→ cov μ (Y p) (Y q) ≤ 0) :
    variance μ (fun ω => sumFinQ k (fun p=>Y p ω)) ≤
      sumFinQ k (fun p => μ.run (fun ω => Y p ω ^ 2)):=by
  rw [variance_sumFinQ]
  apply sumFinQ_le_sumFinQ
  intro p
  have hinner : sumFinQ k (fun q=>cov μ (Y p) (Y q)) ≤
      sumFinQ k (fun q=>((1 : Nat) : Rat) * if q=p then μ.run (fun ω => Y p ω ^ 2) else 0):=by
    apply sumFinQ_le_sumFinQ
    intro q
    by_cases hqp : q=p
    · subst hqp
      simp only [↓reduceIte]
      have hv:=variance_le_second_moment μ (Y q)
      rw [variance_eq_cov] at hv
      grind
    · simp only [hqp,↓reduceIte]
      have hpq : p ≠ q:=fun h=>hqp h.symm
      have hn:=hneg p q hpq
      grind
  rw [sumFinQ_ite_one (fun _=>1) p] at hinner
  grind
theorem clip_sum_le_of_cov_nonpos {Ω : Type} (μ : Mean Ω) {k : Nat}
    (Xp : Fin k→ Ω → Rat) {C M b : Rat}
    (hM : μ.run (fun ω => sumFinQ k (fun p=>Xp p ω)) ≤ M)
    (hD : 0 < C - M + b)
    (hneg : ∀ p q : Fin k,p ≠ q→
      cov μ (fun ω => clipD (C - M + b) (Xp p ω)) (fun ω => clipD (C - M + b) (Xp q ω)) ≤ 0)
    (hEll : sumFinQ k (fun p => μ.run (fun ω => ell (C - M + b) (Xp p ω))) ≤ b) :
    μ.run (fun ω => posPart (sumFinQ k (fun p=>Xp p ω) - C)) ≤ b ∧
    μ.run (fun ω => max C (sumFinQ k (fun p=>Xp p ω))) ≤ C + b:=by
  let D : Rat:=C - M + b
  let X : Ω → Rat:=fun ω => sumFinQ k (fun p=>Xp p ω)
  let Yp : Fin k→ Ω → Rat:=fun p ω => clipD D (Xp p ω)
  let Y : Ω → Rat:=fun ω => sumFinQ k (fun p=>Yp p ω)
  have hXY : ∀ ω,Y ω ≤ X ω := fun ω =>
    sumFinQ_le_sumFinQ (fun p=>clipD_le_self D (Xp p ω))
  have hvar:=variance_sumFinQ_le_of_cov_nonpos μ Yp hneg
  have h4Dpos : 0 < 4 * D:=by grind
  have h4Dinv : 0 ≤ (4 * D)⁻¹ := Rat.le_of_lt (Rat.inv_pos.mpr h4Dpos)
  have hsum_eq : μ.run (fun ω => X ω - Y ω) +
      sumFinQ k (fun p => μ.run (fun ω => Yp p ω ^ 2)) / (4 * D) =
      sumFinQ k (fun p => μ.run (fun ω => ell D (Xp p ω))):=by
    rw [mean_sub,mean_sumFinQ,mean_sumFinQ,Rat.div_def,← sumFinQ_smul_right]
    have hsub : ∀ {n : Nat} (A B : Fin n→ Rat),
        sumFinQ n A - sumFinQ n B=sumFinQ n (fun i=>A i - B i):=by
      intro n
      induction n with
      | zero=>intro A B; unfold sumFinQ; grind
      | succ n ih =>
        intro A B
        simp only [sumFinQ]
        rw [← ih (fun i=>A i.castSucc) (fun i=>B i.castSucc)]
        grind
    rw [hsub,← sumFinQ_add]
    apply sumFinQ_congr
    intro p
    rw [← mean_sub,← μ.right,← μ.add]
    apply μ.cong
    intro ω
    rw [← Rat.div_def]
    exact clip_identity hD (Xp p ω)
  have hBudget : μ.run (fun ω => X ω - Y ω) + variance μ Y / (4 * D) ≤ b:=by
    have hvdiv : variance μ Y / (4 * D) ≤
        sumFinQ k (fun p => μ.run (fun ω => Yp p ω ^ 2)) / (4 * D):=by
      rw [Rat.div_def,Rat.div_def]
      exact Rat.mul_le_mul_of_nonneg_right hvar h4Dinv
    have hle : μ.run (fun ω => X ω - Y ω) + variance μ Y / (4 * D) ≤
        sumFinQ k (fun p => μ.run (fun ω => ell D (Xp p ω))):=by
      rw [← hsum_eq]
      grind
    exact Rat.le_trans hle hEll
  exact clip_excess_le_of_var μ X Y hXY hM hD hBudget
theorem b1_frozen_clip_pins :
   A156.Frozen.price=1749268001 / 2 ^ 34 ∧
   (0 : Rat) < A156.Frozen.ratio ∧
   A156.Frozen.margin =
     A156.Frozen.strike / A156.Frozen.ratio - A156.Frozen.capMean + A156.Frozen.price ∧
   (0 : Rat) < A156.Frozen.margin:=by
 exact ⟨rfl,by decide +kernel,rfl,A156.Frozen.margin_pos⟩
theorem b1_clip_at_frozen_price {Ω : Type} (μ : Mean Ω) {k : Nat}
    (Xp : Fin k→ Ω → Rat)
    (hM : μ.run (fun ω => sumFinQ k (fun p=>Xp p ω)) ≤ A156.Frozen.capMean)
    (hneg : ∀ p q : Fin k,p ≠ q→
      cov μ (fun ω => clipD A156.Frozen.margin (Xp p ω))
            (fun ω => clipD A156.Frozen.margin (Xp q ω)) ≤ 0)
    (hEll : sumFinQ k (fun p => μ.run (fun ω => ell A156.Frozen.margin (Xp p ω))) ≤
      1749268001 / 2 ^ 34) :
    μ.run (fun ω => posPart (sumFinQ k (fun p=>Xp p ω) -
      A156.Frozen.strike / A156.Frozen.ratio)) ≤ 1749268001 / 2 ^ 34 ∧
    μ.run (fun ω => max (A156.Frozen.strike / A156.Frozen.ratio)
      (sumFinQ k (fun p=>Xp p ω))) ≤
      A156.Frozen.strike / A156.Frozen.ratio + 1749268001 / 2 ^ 34:=by
  have ⟨hprice,_,hmargin,hDpos⟩:=b1_frozen_clip_pins
  rw [← hprice] at hEll ⊢
  rw [hmargin] at hDpos hneg hEll
  exact clip_sum_le_of_cov_nonpos μ Xp hM hDpos hneg hEll
theorem max_true_le_cap_add_high_add_extra {C xCap xFull xTrue : Rat}
    (h1 : xCap ≤ xFull) (h2 : xFull ≤ xTrue) :
    max C xTrue ≤ max C xCap + (xFull - xCap) + (xTrue - xFull):=by
  grind
theorem b1_true_max_decompose {Ω : Type} (μ : Mean Ω)
    (xCap xFull xTrue : Ω → Rat) {H G : Rat}
    (h1 : ∀ ω,xCap ω ≤ xFull ω) (h2 : ∀ ω,xFull ω ≤ xTrue ω)
    (hClip : μ.run (fun ω => max (A156.Frozen.strike / A156.Frozen.ratio) (xCap ω)) ≤
      A156.Frozen.strike / A156.Frozen.ratio + 1749268001 / 2 ^ 34)
    (hHigh : μ.run (fun ω => xFull ω - xCap ω) ≤ H)
    (hExtra : μ.run (fun ω => xTrue ω - xFull ω) ≤ G) :
    μ.run (fun ω => max A156.Frozen.strike (A156.Frozen.ratio * xTrue ω)) ≤
      A156.Frozen.strike + A156.Frozen.ratio * (1749268001 / 2 ^ 34 + H + G):=by
  have hrpos : (0 : Rat) < A156.Frozen.ratio:=b1_frozen_clip_pins.2.1
  have hrnn : (0 : Rat) ≤ A156.Frozen.ratio:=Rat.le_of_lt hrpos
  have hrne : A156.Frozen.ratio ≠ 0:=Rat.ne_of_gt hrpos
  have hscale : (fun ω => max A156.Frozen.strike (A156.Frozen.ratio * xTrue ω)) =
      fun ω => A156.Frozen.ratio * max (A156.Frozen.strike / A156.Frozen.ratio) (xTrue ω):=by
    funext ω
    by_cases h : A156.Frozen.strike / A156.Frozen.ratio ≤ xTrue ω
    · have hmul : A156.Frozen.strike ≤ A156.Frozen.ratio * xTrue ω := by
        have hm:=Rat.mul_le_mul_of_nonneg_left h hrnn
        rw [rat_mul_div_cancel_left hrne] at hm
        exact hm
      have hL : max A156.Frozen.strike (A156.Frozen.ratio * xTrue ω) =
          A156.Frozen.ratio * xTrue ω := by grind
      have hR : max (A156.Frozen.strike / A156.Frozen.ratio) (xTrue ω)=xTrue ω := by grind
      rw [hL,hR]
    · have hlt : xTrue ω < A156.Frozen.strike / A156.Frozen.ratio := by grind
      have hmul : A156.Frozen.ratio * xTrue ω ≤ A156.Frozen.strike:=by
        have hm:=Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt hlt) hrnn
        rw [rat_mul_div_cancel_left hrne] at hm
        exact hm
      have hL : max A156.Frozen.strike (A156.Frozen.ratio * xTrue ω) =
          A156.Frozen.strike:=by grind
      have hR : max (A156.Frozen.strike / A156.Frozen.ratio) (xTrue ω) =
          A156.Frozen.strike / A156.Frozen.ratio:=by grind
      rw [hL,hR,rat_mul_div_cancel_left hrne]
  rw [hscale,μ.scale]
  have hA150 : μ.run (fun ω => max (A156.Frozen.strike / A156.Frozen.ratio) (xTrue ω)) ≤
      A156.Frozen.strike / A156.Frozen.ratio + 1749268001 / 2 ^ 34 + H + G:=by
    have hpt : μ.run (fun ω => max (A156.Frozen.strike / A156.Frozen.ratio) (xTrue ω)) ≤
        μ.run (fun ω => max (A156.Frozen.strike / A156.Frozen.ratio) (xCap ω) +
          (xFull ω - xCap ω) + (xTrue ω - xFull ω)) :=
      μ.mono (fun ω => max_true_le_cap_add_high_add_extra (h1 ω) (h2 ω))
    rw [μ.add,μ.add] at hpt
    grind
  have hmul:=Rat.mul_le_mul_of_nonneg_left hA150 hrnn
  have hrhs : A156.Frozen.ratio *
        (A156.Frozen.strike / A156.Frozen.ratio + 1749268001 / 2 ^ 34 + H + G) =
      A156.Frozen.strike + A156.Frozen.ratio * (1749268001 / 2 ^ 34 + H + G):=by
    have h1 : A156.Frozen.ratio * (A156.Frozen.strike / A156.Frozen.ratio) =
        A156.Frozen.strike:=rat_mul_div_cancel_left hrne
    grind
  rw [hrhs] at hmul
  exact hmul
end A156.G2.Lift
end
end
section
namespace A156.Two
open A156.Partition A156.Geometry
variable {q : Nat} (H : Tape q) (t h : Mark)
def rel (e : Nat):=(h.site e + 2053 - t.site e)%2053
def advance (d b : Nat):=(2*d+b)%2053
def active (e : Nat):=advance (rel t h e) (h.path e).val
def signed (e : Nat):=advance (rel t h e) (1-(h.path e).val)
theorem add_cancel (x y z : Nat) :
  (x+z)%2053=(y+z)%2053 ↔ x%2053=y%2053:=by
 constructor <;> intro h <;> obtain ⟨a,b,e⟩:=Nat.mod_eq_mod_iff.mp h <;>
  exact Nat.mod_eq_mod_iff.mpr ⟨a,b,by omega⟩
theorem base_rel (e : Nat) : (rel t h e + t.site e)%2053=h.site e:=by
 have:=t.bounded e
 rw [rel,Nat.mod_add_mod, Nat.sub_add_cancel (by omega),
   Nat.add_mod_right,Nat.mod_eq_of_lt (h.bounded _)]
theorem zero_iff (e : Nat) : rel t h e=0 ↔ h.site e=t.site e:=by
 have r : rel t h e < 2053:=Nat.mod_lt _ (by decide)
 rw [← base_rel t h e]
 constructor
 · intro x
   rw [x,Nat.zero_add,Nat.mod_eq_of_lt (t.bounded _)]
 · intro x
   have z:=(add_cancel (rel t h e) 0 (t.site e)).mp
     (by rw [x,Nat.zero_add,Nat.mod_eq_of_lt (t.bounded _)])
   rwa [Nat.mod_eq_of_lt r] at z
theorem projection (e b : Nat) :
  (advance (rel t h e) b + 2*t.site e)%2053=(2*h.site e+b)%2053:=by
 rw [advance,Nat.mod_add_mod,show 2*rel t h e+b+2*t.site e =
  2*(rel t h e+t.site e)+b by omega,← Nat.mod_add_mod,
  ← Nat.mul_mod_mod,base_rel,Nat.mod_add_mod]
theorem hit (e b c : Nat) (hc : c<2) :
  (2*h.site e+b)%2053=(2*t.site e+c)%2053 ↔ advance (rel t h e) b=c:=by
 have r : advance (rel t h e) b < 2053:=Nat.mod_lt _ (by decide)
 rw [← projection t h e b,Nat.add_comm (2*t.site e) c,add_cancel,
  Nat.mod_eq_of_lt r,Nat.mod_eq_of_lt (show c<2053 by omega)]
theorem update (e : Nat) :
  rel t h (e+1)=(active t h e+2053-(t.path e).val)%2053:=by
 have r : rel t h (e+1)<2053:=Nat.mod_lt _ (by decide)
 have u : (rel t h (e+1) + (t.path e).val + 2*t.site e)%2053 =
   (active t h e + 2*t.site e)%2053:=by
  rw [Nat.add_assoc,Nat.add_comm (t.path e).val,← Nat.add_mod_mod,
   ← show t.site (e+1)=(2*t.site e+(t.path e).val)%2053 from t.follow e,
   base_rel,h.follow,active,projection]
  rfl
 have z:=(add_cancel _ _ _).mp u
 have eq : (rel t h (e+1)+(t.path e).val)%2053 =
   (active t h e+2053-(t.path e).val+(t.path e).val)%2053:=by
  rw [Nat.sub_add_cancel (by omega),Nat.add_mod_right,z]
 simpa only [Nat.mod_eq_of_lt r] using (add_cancel _ _ _).mp eq
def gate (e : Nat) : Prop :=
 (∃ j,active t (H j) e=(t.path e).val) ∧
   ((∃ j,active t (H j) e=1-(t.path e).val) ∨
    ∃ j,signed t (H j) e=1-(t.path e).val∧t.rank e ≤ (H j).rank e)
theorem active_hit (e b : Nat) (hb : b<2) :
  h.site (e+1)=(2*t.site e+b)%2053 ↔ active t h e=b:=by
 rw [h.follow,normalized,hit _ _ _ _ _ hb]
 rfl
theorem gate_iff (e : Nat) :
  P H (e+1) (t.site (e+1))∧RingD H t e ↔ gate H t e:=by
 have hb : 1-(t.path e).val<2:=by omega
 have aa (j) : (H j).site (e+1)=t.site (e+1) ↔ active t (H j) e=(t.path e).val :=
  by rw [t.follow]; exact active_hit _ _ _ _ (t.path e).isLt
 have bb (j) : (H j).site (e+1)=sib t e ↔ active t (H j) e=1-(t.path e).val :=
  active_hit _ _ _ _ hb
 have cc (j) : sib (H j) e=sib t e ↔ signed t (H j) e=1-(t.path e).val :=
  hit _ _ _ _ _ hb
 simp only [RingD,P,aa,bb,cc,gate]
def finalTest : Prop := ∀ k,∃ j,rel t (H j) 38=0∧t.bottom k ≤ (H j).bottom k
theorem check (hq : q ≤ 2) :
  Extra H t ↔ Alias H t∧finalTest H t ∧ ∀ e,e<38→ gate H t e:=by
 rw [reduced H t hq]
 simp only [finalTest,Private,zero_iff,gate_iff]
end A156.Two
end
section
namespace A156.Three
structure Demand (q k : Nat) where
 free : Fin k→ Prop
 eligible : Fin k→ Fin q→ Prop
def meets {q k : Nat} (D : Demand q k) (x : Fin k→ Nat) (h : Fin q→ Fin k→ Nat) :=
  ∀ r,D.free r ∨ ∃ j,D.eligible r j∧x r ≤ h j r
def accepts {q k n : Nat} (D : Demand q k) (ranks : Fin n→ Fin k→ Nat)
    (x : Fin n) (h : Fin q→ Fin n):=meets D (ranks x) (fun i ↦ ranks (h i))
end A156.Three
end
section
noncomputable section
namespace A156.G2.Lift
open A156.C4 A156.Partition A156.Sampling A156.Accepted A156.Tail A156.Frequency A156.Window
open A156.Trace A156.Flow A156.Paid A156.G2.Thinning
open scoped Classical
theorem sumFinNat_cons :
   ∀ {k : Nat} (f : Fin (k + 1)→ Nat),
     sumFinNat (k + 1) f=f 0 + sumFinNat k (fun i=>f i.succ)
 | 0,f=>by simp [sumFinNat]
 | k + 1,f=>by
   change sumFinNat (k + 1) (fun i=>f i.castSucc) + f (Fin.last (k + 1)) =
     f 0 + (sumFinNat k (fun i=>f i.castSucc.succ) + f (Fin.last k).succ)
   have ih:=sumFinNat_cons (fun i : Fin (k + 1)=>f i.castSucc)
   rw [ih]
   have h0 : (0 : Fin (k + 1)).castSucc=(0 : Fin (k + 2)):=rfl
   have hlast : (Fin.last k).succ=Fin.last (k + 1):=rfl
   have hcongr : (fun i : Fin k=>f i.succ.castSucc)=fun i : Fin k=>f i.castSucc.succ:=by
     funext i; rfl
   rw [h0,hlast,hcongr]
   omega
theorem sumFinQ_cons :
   ∀ {k : Nat} (f : Fin (k + 1)→ Rat),
     sumFinQ (k + 1) f=f 0 + sumFinQ k (fun i=>f i.succ)
 | 0,f=>by simp [sumFinQ]; grind
 | k + 1,f=>by
   change sumFinQ (k + 1) (fun i=>f i.castSucc) + f (Fin.last (k + 1)) =
     f 0 + (sumFinQ k (fun i=>f i.castSucc.succ) + f (Fin.last k).succ)
   have ih:=sumFinQ_cons (fun i : Fin (k + 1)=>f i.castSucc)
   rw [ih]
   have h0 : (0 : Fin (k + 1)).castSucc=(0 : Fin (k + 2)):=rfl
   have hlast : (Fin.last k).succ=Fin.last (k + 1):=rfl
   have hcongr : (fun i : Fin k=>f i.succ.castSucc)=fun i : Fin k=>f i.castSucc.succ:=by
     funext i; rfl
   rw [h0,hlast,hcongr]
   grind
theorem slots_pos (p : Position) : 0 < slots p:=by
 unfold slots weight
 split <;> split <;> decide
theorem slots_le_Wmax (p : Position) : slots p ≤ A156.G2.Thinning.B1.Wmax:=by
 unfold slots weight A156.G2.Thinning.B1.Wmax
 split <;> split <;> decide
def slotW (E : List Position) (i : Fin E.length) : Nat:=slots E[i]
theorem slotW_le_Wmax (E : List Position) (i : Fin E.length) :
  slotW E i ≤ A156.G2.Thinning.B1.Wmax :=
 slots_le_Wmax E[i]
theorem sumFinNat_slotW_eq_retained (E : List Position) :
  sumFinNat E.length (slotW E)=retained E:=by
 induction E with
 | nil=>rfl
 | cons p ps ih =>
  change sumFinNat (ps.length + 1) (slotW (p :: ps))=slots p + retained ps
  rw [sumFinNat_cons]
  have h0 : slotW (p :: ps) 0=slots p:=rfl
  have hrest : (fun i : Fin ps.length=>slotW (p :: ps) i.succ)=slotW ps:=by
   funext i; rfl
  rw [h0,hrest,ih]
theorem length_pos_of_retained_pos {E : List Position} (h : 0 < retained E) : 0 < E.length:=by
  cases E with
  | nil=>simp [retained] at h
  | cons _ _=>simp
def maskOf (E : List Position) : Mask:=fun p=>p ∈ E
def totalMask (E : List Position) : Nat:=(E.map total).sum
theorem totalMask_eq (E : List Position) : totalMask E=retained E * unitMass :=
 retained_answers E
theorem unitMass_pos : 0 < unitMass:=by
 unfold unitMass A156.Digest.K A156.Digest.J
 exact Nat.mul_pos
  (Nat.mul_pos
   (Nat.mul_pos
    (Nat.mul_pos
     (Nat.mul_pos (by decide : 0 < 16) (Nat.mul_pos (by decide) (by decide)))
     (Nat.pow_pos (by decide : 0 < 2)))
    (by decide : 0 < 8112))
   (Nat.pow_pos (by decide : 0 < 52)))
  (by decide : 0 < 178)
theorem totalMask_pos {E : List Position} (h : 0 < retained E) : 0 < totalMask E:=by
  rw [totalMask_eq]
  exact Nat.mul_pos h unitMass_pos
theorem visit_pos (y : Target) (p : Position) (v : Fin (total p)) :
  (readDraw (visit y p v)).pos=p :=
 congrArg Draw.pos (read_nth y (atPos p ((allIndices p).read v).1) ((allIndices p).read v).2)
theorem pass_mono {m1 m2 : Mask} {y : Target} {z : Answer}
    (h : ∀ p,m1 p→ m2 p) (hp : Pass m1 y z) : Pass m2 y z :=
  ⟨h _ hp.1,hp.2⟩
def passAt (y : Target) : (E : List Position)→ Fin (totalMask E)→ Answer
 | [],i=>Fin.elim0 i
 | p :: ps,i =>
  if h : i.val < total p then visit y p ⟨i.val,h⟩
  else passAt y ps ⟨i.val - total p,by
   have hi:=i.isLt
   change i.val < total p + totalMask ps at hi
   omega⟩
theorem passAt_mem (y : Target) :
   ∀ (E : List Position) (i : Fin (totalMask E)),Pass (maskOf E) y (passAt y E i)
 | [],i=>Fin.elim0 i
 | p :: ps,i=>by
   unfold passAt
   split
   · rename_i h
     have hp:=((exact_position (maskOf (p :: ps)) y p).2 (visit y p ⟨i.val,h⟩)).mpr
       ⟨List.mem_cons_self,⟨i.val,h⟩,rfl⟩
     exact hp.1
   · exact pass_mono (fun _ hm=>List.mem_cons_of_mem p hm) (passAt_mem y ps _)
theorem passAt_pos_mem (y : Target) (E : List Position) (i : Fin (totalMask E)) :
  (readDraw (passAt y E i)).pos ∈ E :=
 (passAt_mem y E i).1
theorem passAt_inj (y : Target) :
   ∀ (E : List Position),E.Nodup→ ∀ i j,passAt y E i=passAt y E j→ i=j
 | [],_,i,_,_=>Fin.elim0 i
 | p :: ps,nd,i,j,eq=>by
   obtain ⟨hnotmem,nd'⟩:=List.nodup_cons.mp nd
   unfold passAt at eq
   by_cases hi : i.val < total p
   · rw [dif_pos hi] at eq
     by_cases hj : j.val < total p
     · rw [dif_pos hj] at eq
       have hfin : (⟨i.val,hi⟩ : Fin (total p))=⟨j.val,hj⟩ :=
         (exact_position (maskOf (p :: ps)) y p).1 ⟨i.val,hi⟩ ⟨j.val,hj⟩ eq
       have hv : i.val=j.val:=congrArg (Fin.val (n:=total p)) hfin
       exact Fin.ext hv
     · rw [dif_neg hj] at eq
       let j' : Fin (totalMask ps) := ⟨j.val - total p, by
         have hjlt:=j.isLt; change j.val < total p + totalMask ps at hjlt; omega⟩
       have hpos : p=(readDraw (passAt y ps j')).pos:=by
         rw [← visit_pos y p ⟨i.val,hi⟩,eq]
       exact False.elim (hnotmem (hpos ▸ passAt_pos_mem y ps j'))
   · rw [dif_neg hi] at eq
     by_cases hj : j.val < total p
     · rw [dif_pos hj] at eq
       let i' : Fin (totalMask ps) := ⟨i.val - total p, by
         have hilt:=i.isLt; change i.val < total p + totalMask ps at hilt; omega⟩
       have hpos : p=(readDraw (passAt y ps i')).pos:=by
         rw [← visit_pos y p ⟨j.val,hj⟩,← eq]
       exact False.elim (hnotmem (hpos ▸ passAt_pos_mem y ps i'))
     · rw [dif_neg hj] at eq
       have hsub := passAt_inj y ps nd' _ _ eq
       have hval:=congrArg Fin.val hsub
       dsimp only at hval
       exact Fin.ext (by omega)
theorem passAt_exact (y : Target) (E : List Position) (z : Answer) :
   Pass (maskOf E) y z ↔ ∃ i : Fin (totalMask E),passAt y E i=z:=by
 constructor
 · induction E with
   | nil =>
     intro hp
     exact False.elim (List.not_mem_nil hp.1)
   | cons p ps ih =>
     intro hp
     by_cases heq : (readDraw z).pos=p
     · have hex:=((exact_position (maskOf (p :: ps)) y p).2 z).mp ⟨hp,heq⟩
       obtain ⟨_,v,hv⟩:=hex
       have hlt : v.val < totalMask (p :: ps):=by
         change v.val < total p + totalMask ps
         have hvlt:=v.isLt
         omega
       refine ⟨⟨v.val,hlt⟩,?_⟩
       unfold passAt
       rw [dif_pos v.isLt]
       exact hv
     · have hmem : (readDraw z).pos ∈ ps:=by
         rcases List.mem_cons.mp hp.1 with h | h
         · exact False.elim (heq h)
         · exact h
       obtain ⟨j,hj⟩:=ih ⟨hmem,hp.2⟩
       have hlt : total p + j.val < totalMask (p :: ps):=by
         change total p + j.val < total p + totalMask ps
         have hjlt:=j.isLt
         omega
       refine ⟨⟨total p + j.val,hlt⟩,?_⟩
       unfold passAt
       rw [dif_neg (by dsimp only; omega)]
       have hfin : (⟨total p + j.val - total p,by
           change total p + j.val < total p + totalMask ps at hlt; omega⟩ : Fin (totalMask ps))=j :=
         Fin.ext (by simp)
       rw [hfin]
       exact hj
 · rintro ⟨i,rfl⟩
   exact passAt_mem y E i
private theorem ratSum_finRange_cast {n m : Nat} (e : n=m) (g : Fin n→ Rat) :
    ratSum ((List.finRange n).map g) =
      ratSum ((List.finRange m).map (fun k=>g (Fin.cast e.symm k))):=by
  subst e
  rfl
theorem ratSum_finRange_add :
   ∀ (a b : Nat) (f : Fin (a + b)→ Rat),
     ratSum ((List.finRange (a + b)).map f) =
       ratSum ((List.finRange a).map (fun i=>f ⟨i.val,by omega⟩)) +
       ratSum ((List.finRange b).map (fun j=>f ⟨a + j.val,by omega⟩))
 | 0,b,f=>by
   rw [ratSum_finRange_cast (Nat.zero_add b) f]
   simp only [List.finRange_zero,List.map_nil,ratSum,Rat.zero_add]
   congr 1
   apply List.map_congr_left
   intro j _
   apply congrArg f
   exact Fin.ext (by simp [Fin.cast])
 | a + 1,b,f=>by
   have heq : a + 1 + b=(a + b) + 1:=by omega
   have hsplit : ratSum ((List.finRange (a + 1 + b)).map f) =
       f ⟨0,by omega⟩ + ratSum ((List.finRange (a + b)).map (fun k=>f ⟨k.val + 1,by omega⟩)):=by
     rw [ratSum_finRange_cast heq f,List.finRange_succ,List.map_cons,ratSum,List.map_map]
     rfl
   rw [hsplit, ratSum_finRange_add a b (fun k => f ⟨k.val + 1, by omega⟩),
       List.finRange_succ,List.map_cons,ratSum,List.map_map]
   have hL : (List.finRange a).map ((fun i : Fin (a + 1) => f ⟨i.val, by omega⟩) ∘ Fin.succ) =
       (List.finRange a).map (fun i : Fin a=>f ⟨i.val + 1,by omega⟩):=by
     apply List.map_congr_left
     intro i _
     rfl
   have hR : (List.finRange b).map (fun j : Fin b => f ⟨a + j.val + 1, by omega⟩) =
       (List.finRange b).map (fun j : Fin b=>f ⟨a + 1 + j.val,by omega⟩):=by
     apply List.map_congr_left
     intro j _
     apply congrArg f
     exact Fin.ext (by dsimp only; omega)
   rw [hL,hR]
   grind
private theorem passAt_cons_left (y : Target) (p : Position) (ps : List Position)
  (v : Fin (total p)) (h : v.val < totalMask (p :: ps)) :
  passAt y (p :: ps) ⟨v.val,h⟩=visit y p v:=by
 unfold passAt
 rw [dif_pos v.isLt]
private theorem passAt_cons_right (y : Target) (p : Position) (ps : List Position)
  (j : Fin (totalMask ps)) (h : total p + j.val < totalMask (p :: ps)) :
  passAt y (p :: ps) ⟨total p + j.val,h⟩=passAt y ps j:=by
 change (if hlt : total p + j.val < total p then visit y p ⟨total p + j.val,hlt⟩
  else passAt y ps ⟨total p + j.val - total p,by
   change total p + j.val < total p + totalMask ps at h; omega⟩)=passAt y ps j
 rw [dif_neg (by omega)]
 have hfin : (⟨total p + j.val - total p,by
   change total p + j.val < total p + totalMask ps at h; omega⟩ : Fin (totalMask ps))=j :=
  Fin.ext (by simp)
 rw [hfin]
theorem ratSum_passAt_eq (y : Target) :
   ∀ (E : List Position) (f : Answer→ Rat),
     ratSum ((List.finRange (totalMask E)).map (fun u=>f (passAt y E u))) =
       sumFinQ E.length (fun i =>
         ratSum ((List.finRange (total E[i])).map (fun v=>f (visit y E[i] v))))
 | [],_=>rfl
 | p :: ps,f=>by
   let g : Fin (total p + totalMask ps)→ Rat:=fun u=>f (passAt y (p :: ps) u)
   change ratSum ((List.finRange (total p + totalMask ps)).map g) =
     sumFinQ (ps.length + 1) (fun i =>
       ratSum ((List.finRange (total (p :: ps)[i])).map (fun v=>f (visit y (p :: ps)[i] v))))
   rw [ratSum_finRange_add (total p) (totalMask ps) g,sumFinQ_cons]
   have hleft : (List.finRange (total p)).map (fun i => g ⟨i.val, by omega⟩) =
       (List.finRange (total p)).map (fun v=>f (visit y p v)):=by
     apply List.map_congr_left
     intro i _
     exact congrArg f (passAt_cons_left y p ps i (by change i.val < total p + totalMask ps; omega))
   have hright : (List.finRange (totalMask ps)).map
         (fun j=>g ⟨total p + j.val,by omega⟩) =
       (List.finRange (totalMask ps)).map (fun j=>f (passAt y ps j)):=by
     apply List.map_congr_left
     intro j _
     exact congrArg f (passAt_cons_right y p ps j (by change total p + j.val < total p + totalMask ps; omega))
   rw [hleft,hright,ratSum_passAt_eq y ps f]
   rfl
def posDist (E : List Position) (hpos : 0 < retained E) : Mean (Fin E.length) where
 run f:=(retained E : Rat)⁻¹ * sumFinQ E.length (fun i=>(slotW E i : Rat) * f i)
 const c:=by
  rw [sumFinQ_congr (fun i=>Rat.mul_comm _ _),sumFinQ_smul,sumFinQ_natCast,
    sumFinNat_slotW_eq_retained]
  have hne : (retained E : Rat) ≠ 0:=Rat.ne_of_gt (rat_natCast_pos hpos)
  have h1 : (retained E : Rat)⁻¹ * (c * (retained E : Rat)) =
    c * ((retained E : Rat) * (retained E : Rat)⁻¹):=by grind
  rw [h1,Rat.mul_inv_cancel _ hne,Rat.mul_one]
 add f g:=by
  have hcongr : ∀ i : Fin E.length,
    (slotW E i : Rat) * (f i + g i)=(slotW E i : Rat) * f i + (slotW E i : Rat) * g i :=
   fun i=>by grind
  rw [sumFinQ_congr hcongr,sumFinQ_add,Rat.mul_add]
 scale c f:=by
  have hcongr : ∀ i : Fin E.length,
    (slotW E i : Rat) * (c * f i)=c * ((slotW E i : Rat) * f i):=fun i=>by grind
  rw [sumFinQ_congr hcongr,sumFinQ_smul]
  grind
 mono hfg:=by
  apply Rat.mul_le_mul_of_nonneg_left _ (Rat.le_of_lt (Rat.inv_pos.mpr (rat_natCast_pos hpos)))
  apply sumFinQ_le_sumFinQ
  intro i
  exact Rat.mul_le_mul_of_nonneg_left (hfg i) Rat.natCast_nonneg
theorem uniform_passAt_eq (y : Target) (E : List Position) (hpos : 0 < retained E)
  (f : Answer→ Rat) :
  (uniform (totalMask E) (totalMask_pos hpos)).run (fun u=>f (passAt y E u)) =
   (posDist E hpos).run (fun i =>
    (uniform (total E[i]) (positive E[i])).run (fun v=>f (visit y E[i] v))):=by
 change (totalMask E : Rat)⁻¹ *
   ratSum ((List.finRange (totalMask E)).map (fun u=>f (passAt y E u))) =
  (retained E : Rat)⁻¹ * sumFinQ E.length (fun i =>
   (slotW E i : Rat) * ((total E[i] : Rat)⁻¹ *
    ratSum ((List.finRange (total E[i])).map (fun v=>f (visit y E[i] v)))))
 rw [ratSum_passAt_eq y E f,totalMask_eq E,Rat.natCast_mul,
   rat_inv_mul_pos (rat_natCast_pos hpos) (rat_natCast_pos unitMass_pos),
   Rat.mul_assoc,← sumFinQ_smul]
 congr 1
 apply sumFinQ_congr
 intro i
 have hmass : total E[i]=slotW E i * unitMass:=position_mass E[i]
 have hinv : (total E[i] : Rat)⁻¹ = (slotW E i : Rat)⁻¹ * (unitMass : Rat)⁻¹ := by
  rw [hmass,Rat.natCast_mul]
  exact rat_inv_mul_pos (rat_natCast_pos (slots_pos E[i])) (rat_natCast_pos unitMass_pos)
 rw [hinv]
 have hne : (slotW E i : Rat) ≠ 0:=Rat.ne_of_gt (rat_natCast_pos (slots_pos E[i]))
 have hne_s : (slotW E i : Rat) * ((slotW E i : Rat)⁻¹ * (unitMass : Rat)⁻¹)=(unitMass : Rat)⁻¹ := by
  have h1 : (slotW E i : Rat) * ((slotW E i : Rat)⁻¹ * (unitMass : Rat)⁻¹) =
    ((slotW E i : Rat) * (slotW E i : Rat)⁻¹) * (unitMass : Rat)⁻¹ := by grind
  rw [h1,Rat.mul_inv_cancel _ hne,Rat.one_mul]
 calc
  (unitMass : Rat)⁻¹ *
     ratSum ((List.finRange (total E[i])).map (fun v=>f (visit y E[i] v)))
    = ((slotW E i : Rat) * ((slotW E i : Rat)⁻¹ * (unitMass : Rat)⁻¹)) *
      ratSum ((List.finRange (total E[i])).map (fun v=>f (visit y E[i] v))):=by
     rw [hne_s]
  _=(slotW E i : Rat) * ((slotW E i : Rat)⁻¹ * (unitMass : Rat)⁻¹ *
     ratSum ((List.finRange (total E[i])).map (fun v=>f (visit y E[i] v)))):=by
     grind
def findPosIdx : List Position→ Position→ Nat
 | [],_=>0
 | x :: xs,p=>if x=p then 0 else 1 + findPosIdx xs p
theorem findPosIdx_getElem :
  ∀ (E : List Position),E.Nodup→ ∀ (i : Fin E.length),findPosIdx E E[i]=i.val
 | [],_,i=>Fin.elim0 i
 | p :: ps,nd,i=>by
  obtain ⟨hnotmem,nd'⟩:=List.nodup_cons.mp nd
  cases i using Fin.cases with
  | zero =>
   simp [findPosIdx]
  | succ j =>
   change findPosIdx (p :: ps) ps[j]=j.val + 1
   have hne : p ≠ ps[j]:=fun heq=>hnotmem (heq ▸ List.getElem_mem j.isLt)
   simp only [findPosIdx,if_neg hne]
   have ih := findPosIdx_getElem ps nd' j
   omega
def posIdxOf (E : List Position) (hpos : 0 < retained E) (z : Answer) : Fin E.length :=
 if h : findPosIdx E (readDraw z).pos < E.length then
  ⟨findPosIdx E (readDraw z).pos,h⟩
 else
  ⟨0,length_pos_of_retained_pos hpos⟩
theorem posIdxOf_visit (y : Target) (E : List Position) (nd : E.Nodup)
  (hpos : 0 < retained E) (i : Fin E.length) (v : Fin (total E[i])) :
  posIdxOf E hpos (visit y E[i] v)=i:=by
 unfold posIdxOf
 rw [visit_pos,findPosIdx_getElem E nd i,dif_pos i.isLt]
def observedStep (β : Books) (E : List Position) (hpos : 0 < retained E) (z : Answer) :
  Fin E.length × Mark :=
 (posIdxOf E hpos z,readMark β z)
theorem observedStep_visit (β : Books) (y : Target) (E : List Position) (nd : E.Nodup)
  (hpos : 0 < retained E) (i : Fin E.length) (v : Fin (total E[i])) :
  observedStep β E hpos (visit y E[i] v)=(i,readMark β (visit y E[i] v)):=by
 unfold observedStep
 rw [posIdxOf_visit y E nd hpos i v]
structure PaddedBatch (m : Nat) where
 ws : List World
 E : List Position
 nd : E.Nodup
 nonempty : 0 < retained E
 y : Target
 addr : Fin m→ Query
 distinct : ∀ r s,addr r=addr s→ r=s
 unif : ∀ r,Balanced ws (addr r)
 branch : World→ Prop
 stable : ∀ r a b g,Pass (maskOf E) y a→ Pass (maskOf E) y b→
  branch g→ branch (swap (addr r) a b g)
namespace PaddedBatch
variable {m : Nat} (B : PaddedBatch m)
def chosen (g : World) : Prop :=
 B.branch g ∧ ∀ r : Fin m,Pass (maskOf B.E) B.y (g (B.addr r))
def worlds : List World :=
 B.ws.filter (fun g=>decide (B.chosen g))
end PaddedBatch
def multiTapeMean (β : Books) (y : Target) (E : List Position) (hpos : 0 < retained E) :
  (m : Nat)→ Mean (Fin m→ Fin E.length × Mark)
 | 0=>Mean.point (fun i=>Fin.elim0 i)
 | m + 1 =>
  (posDist E hpos).bind fun p =>
   (law β y E[p]).bind fun mk =>
    (multiTapeMean β y E hpos m).bind fun rest =>
     Mean.point (Fin.cases (p,mk) rest)
def extractAt {k : Nat} (p : Fin k) : {m : Nat}→ (Fin m→ Fin k × Mark)→ List Mark
  | 0,_=>[]
  | _ + 1,τ =>
    if (τ 0).1=p then (τ 0).2 :: extractAt p (fun r => τ r.succ)
    else extractAt p (fun r => τ r.succ)
theorem extractAt_cases {k m : Nat} (p i : Fin k) (mk : Mark) (rest : Fin m→ Fin k × Mark) :
    extractAt p (Fin.cases (i,mk) rest) =
      if i=p then mk :: extractAt p rest else extractAt p rest:=rfl
theorem multiExpQ_mean_comm {A : Type} (a : Mean A) {k : Nat} (w : Fin k→ Nat) :
    ∀ (m : Nat) (Φ : A→ (Fin k→ Nat)→ Rat),
      a.run (fun x=>MultiExpQ w m (fun c => Φ x c)) =
        MultiExpQ w m (fun c=>a.run (fun x => Φ x c))
  | 0,_=>rfl
  | m + 1,Φ => by
    simp only [MultiExpQ]
    rw [mean_sumFinQ]
    apply sumFinQ_congr
    intro p
    rw [a.scale,multiExpQ_mean_comm a w m (fun x c => Φ x (bump p c))]
theorem multiTapeMean_single_acc (β : Books) (y : Target) (E : List Position)
   (hpos : 0 < retained E) (p : Fin E.length) (F : List Mark→ Rat) :
   ∀ (m : Nat) (acc : List Mark),
     (multiTapeMean β y E hpos m).run (fun τ => F (acc ++ extractAt p τ)) =
       MultiExpQ (slotW E) m (fun c =>
         (listMean (law β y E[p]) (c p)).run (fun xs=>F (acc ++ xs))) /
         (retained E : Rat) ^ m
 | 0,acc=>by
   simp only [multiTapeMean,Mean.point,extractAt,MultiExpQ,listMean,Rat.pow_zero]
   grind
 | m + 1,acc=>by
   change (posDist E hpos).run (fun i =>
       (law β y E[i]).run (fun mk =>
         (multiTapeMean β y E hpos m).run (fun rest =>
           F (acc ++ extractAt p (Fin.cases (i,mk) rest)))))=_
   have hinner : ∀ i : Fin E.length,
       (law β y E[i]).run (fun mk =>
         (multiTapeMean β y E hpos m).run (fun rest =>
           F (acc ++ extractAt p (Fin.cases (i,mk) rest)))) =
       MultiExpQ (slotW E) m (fun c =>
         (listMean (law β y E[p]) (bump i c p)).run (fun xs=>F (acc ++ xs))) /
         (retained E : Rat) ^ m:=by
     intro i
     by_cases hi : i=p
     · subst hi
       have hcongr : ∀ mk : Mark,
           (multiTapeMean β y E hpos m).run (fun rest =>
             F (acc ++ extractAt i (Fin.cases (i,mk) rest))) =
           MultiExpQ (slotW E) m (fun c =>
             (listMean (law β y E[i]) (c i)).run (fun xs=>F ((acc ++ [mk]) ++ xs))) /
             (retained E : Rat) ^ m:=by
         intro mk
         have heq : (fun rest : Fin m→ Fin E.length × Mark =>
             F (acc ++ extractAt i (Fin.cases (i,mk) rest))) =
             fun rest=>F ((acc ++ [mk]) ++ extractAt i rest):=by
           funext rest
           rw [extractAt_cases,if_pos rfl]
           simp only [List.append_assoc,List.singleton_append]
         rw [heq]
         exact multiTapeMean_single_acc β y E hpos i F m (acc ++ [mk])
       rw [(law β y E[i]).cong hcongr]
       simp only [Rat.div_def]
       rw [(law β y E[i]).right,multiExpQ_mean_comm (law β y E[i]) (slotW E) m]
       congr 1
       have hstep : ∀ c : Fin E.length→ Nat,
           (law β y E[i]).run (fun mk =>
             (listMean (law β y E[i]) (c i)).run (fun xs=>F ((acc ++ [mk]) ++ xs))) =
           (listMean (law β y E[i]) (bump i c i)).run (fun xs=>F (acc ++ xs)):=by
         intro c
         simp only [bump,↓reduceIte,listMean,Mean.bind,Mean.point,
                    List.append_assoc,List.singleton_append]
       have hfun : (fun c=>(law β y E[i]).run (fun mk =>
             (listMean (law β y E[i]) (c i)).run (fun xs=>F ((acc ++ [mk]) ++ xs)))) =
           fun c=>(listMean (law β y E[i]) (bump i c i)).run (fun xs=>F (acc ++ xs)) :=
         funext hstep
       rw [hfun]
     · have hne : p ≠ i:=fun h=>hi h.symm
       have hcongr : ∀ mk : Mark,
           (multiTapeMean β y E hpos m).run (fun rest =>
             F (acc ++ extractAt p (Fin.cases (i,mk) rest))) =
           MultiExpQ (slotW E) m (fun c =>
             (listMean (law β y E[p]) (c p)).run (fun xs=>F (acc ++ xs))) /
             (retained E : Rat) ^ m:=by
         intro mk
         have heq : (fun rest : Fin m→ Fin E.length × Mark =>
             F (acc ++ extractAt p (Fin.cases (i,mk) rest))) =
             fun rest=>F (acc ++ extractAt p rest):=by
           funext rest
           rw [extractAt_cases,if_neg hi]
         rw [heq]
         exact multiTapeMean_single_acc β y E hpos p F m acc
       rw [(law β y E[i]).cong hcongr,(law β y E[i]).const]
       have hfun : (fun c : Fin E.length→ Nat =>
             (listMean (law β y E[p]) (c p)).run (fun xs=>F (acc ++ xs))) =
           fun c=>(listMean (law β y E[p]) (bump i c p)).run (fun xs=>F (acc ++ xs)):=by
         funext c
         simp only [bump,hne,↓reduceIte]
       rw [hfun]
   rw [(posDist E hpos).cong hinner]
   change (retained E : Rat)⁻¹ * sumFinQ E.length (fun i =>
       (slotW E i : Rat) * (MultiExpQ (slotW E) m (fun c =>
         (listMean (law β y E[p]) (bump i c p)).run (fun xs=>F (acc ++ xs))) /
         (retained E : Rat) ^ m)) =
     MultiExpQ (slotW E) (m + 1) (fun c =>
       (listMean (law β y E[p]) (c p)).run (fun xs=>F (acc ++ xs))) /
       (retained E : Rat) ^ (m + 1)
   simp only [MultiExpQ,Rat.div_def]
   have hsmul : sumFinQ E.length (fun i =>
         (slotW E i : Rat) * (MultiExpQ (slotW E) m (fun c =>
           (listMean (law β y E[p]) (bump i c p)).run (fun xs=>F (acc ++ xs))) *
           ((retained E : Rat) ^ m)⁻¹)) =
       sumFinQ E.length (fun i =>
         (slotW E i : Rat) * MultiExpQ (slotW E) m (fun c =>
           (listMean (law β y E[p]) (bump i c p)).run (fun xs=>F (acc ++ xs)))) *
         ((retained E : Rat) ^ m)⁻¹ := by
     rw [← sumFinQ_smul_right]
     apply sumFinQ_congr
     intro i
     grind
   rw [hsmul,Rat.pow_succ,
       rat_inv_mul_pos (Rat.pow_pos (rat_natCast_pos hpos)) (rat_natCast_pos hpos)]
   grind
theorem multiTapeMean_single_eq_multiExpQ (β : Books) (y : Target) (E : List Position)
  (hpos : 0 < retained E) (m : Nat) (p : Fin E.length) (F : List Mark→ Rat) :
  (multiTapeMean β y E hpos m).run (fun τ => F (extractAt p τ)) =
   MultiExpQ (slotW E) m (fun c=>(listMean (law β y E[p]) (c p)).run F) /
    (retained E : Rat) ^ m:=by
 simpa using multiTapeMean_single_acc β y E hpos p F m []
theorem multiTapeMean_pair_acc (β : Books) (y : Target) (E : List Position)
   (hpos : 0 < retained E) {p q : Fin E.length} (hpq : p ≠ q)
   (F G : List Mark→ Rat) :
   ∀ (m : Nat) (accP accQ : List Mark),
     (multiTapeMean β y E hpos m).run
         (fun τ => F (accP ++ extractAt p τ) * G (accQ ++ extractAt q τ)) =
       MultiExpQ (slotW E) m (fun c =>
         (listMean (law β y E[p]) (c p)).run (fun xs=>F (accP ++ xs)) *
         (listMean (law β y E[q]) (c q)).run (fun ys=>G (accQ ++ ys))) /
         (retained E : Rat) ^ m
 | 0,accP,accQ=>by
   simp only [multiTapeMean,Mean.point,extractAt,MultiExpQ,listMean,Rat.pow_zero]
   grind
 | m + 1,accP,accQ=>by
   change (posDist E hpos).run (fun i =>
       (law β y E[i]).run (fun mk =>
         (multiTapeMean β y E hpos m).run (fun rest =>
           F (accP ++ extractAt p (Fin.cases (i,mk) rest)) *
           G (accQ ++ extractAt q (Fin.cases (i,mk) rest)))))=_
   have hinner : ∀ i : Fin E.length,
       (law β y E[i]).run (fun mk =>
         (multiTapeMean β y E hpos m).run (fun rest =>
           F (accP ++ extractAt p (Fin.cases (i,mk) rest)) *
           G (accQ ++ extractAt q (Fin.cases (i,mk) rest)))) =
       MultiExpQ (slotW E) m (fun c =>
         (listMean (law β y E[p]) (bump i c p)).run (fun xs=>F (accP ++ xs)) *
         (listMean (law β y E[q]) (bump i c q)).run (fun ys=>G (accQ ++ ys))) /
         (retained E : Rat) ^ m:=by
     intro i
     by_cases hip : i=p
     · subst hip
       have hcongr : ∀ mk : Mark,
           (multiTapeMean β y E hpos m).run (fun rest =>
             F (accP ++ extractAt i (Fin.cases (i,mk) rest)) *
             G (accQ ++ extractAt q (Fin.cases (i,mk) rest))) =
           MultiExpQ (slotW E) m (fun c =>
             (listMean (law β y E[i]) (c i)).run (fun xs=>F ((accP ++ [mk]) ++ xs)) *
             (listMean (law β y E[q]) (c q)).run (fun ys=>G (accQ ++ ys))) /
             (retained E : Rat) ^ m:=by
         intro mk
         have heq : (fun rest : Fin m→ Fin E.length × Mark =>
             F (accP ++ extractAt i (Fin.cases (i,mk) rest)) *
             G (accQ ++ extractAt q (Fin.cases (i,mk) rest))) =
             fun rest=>F ((accP ++ [mk]) ++ extractAt i rest) * G (accQ ++ extractAt q rest):=by
           funext rest
           rw [extractAt_cases,extractAt_cases,if_pos rfl,if_neg hpq]
           simp only [List.append_assoc,List.singleton_append]
         rw [heq]
         exact multiTapeMean_pair_acc β y E hpos hpq F G m (accP ++ [mk]) accQ
       rw [(law β y E[i]).cong hcongr]
       simp only [Rat.div_def]
       rw [(law β y E[i]).right,multiExpQ_mean_comm (law β y E[i]) (slotW E) m]
       congr 1
       have hstep : ∀ c : Fin E.length→ Nat,
           (law β y E[i]).run (fun mk =>
             (listMean (law β y E[i]) (c i)).run (fun xs=>F ((accP ++ [mk]) ++ xs)) *
             (listMean (law β y E[q]) (c q)).run (fun ys=>G (accQ ++ ys))) =
           (listMean (law β y E[i]) (bump i c i)).run (fun xs=>F (accP ++ xs)) *
             (listMean (law β y E[q]) (bump i c q)).run (fun ys=>G (accQ ++ ys)):=by
         intro c
         rw [(law β y E[i]).right]
         simp only [bump,↓reduceIte,hpq.symm,listMean,Mean.bind,Mean.point,
                    List.append_assoc,List.singleton_append]
       have hfun : (fun c=>(law β y E[i]).run (fun mk =>
             (listMean (law β y E[i]) (c i)).run (fun xs=>F ((accP ++ [mk]) ++ xs)) *
             (listMean (law β y E[q]) (c q)).run (fun ys=>G (accQ ++ ys)))) =
           fun c =>
             (listMean (law β y E[i]) (bump i c i)).run (fun xs=>F (accP ++ xs)) *
             (listMean (law β y E[q]) (bump i c q)).run (fun ys=>G (accQ ++ ys)) :=
         funext hstep
       rw [hfun]
     · by_cases hiq : i=q
       · subst hiq
         have hcongr : ∀ mk : Mark,
             (multiTapeMean β y E hpos m).run (fun rest =>
               F (accP ++ extractAt p (Fin.cases (i,mk) rest)) *
               G (accQ ++ extractAt i (Fin.cases (i,mk) rest))) =
             MultiExpQ (slotW E) m (fun c =>
               (listMean (law β y E[p]) (c p)).run (fun xs=>F (accP ++ xs)) *
               (listMean (law β y E[i]) (c i)).run (fun ys=>G ((accQ ++ [mk]) ++ ys))) /
               (retained E : Rat) ^ m:=by
           intro mk
           have heq : (fun rest : Fin m→ Fin E.length × Mark =>
               F (accP ++ extractAt p (Fin.cases (i,mk) rest)) *
               G (accQ ++ extractAt i (Fin.cases (i,mk) rest))) =
               fun rest=>F (accP ++ extractAt p rest) * G ((accQ ++ [mk]) ++ extractAt i rest):=by
             funext rest
             rw [extractAt_cases,extractAt_cases,if_neg hip,if_pos rfl]
             simp only [List.append_assoc,List.singleton_append]
           rw [heq]
           exact multiTapeMean_pair_acc β y E hpos hpq F G m accP (accQ ++ [mk])
         rw [(law β y E[i]).cong hcongr]
         simp only [Rat.div_def]
         rw [(law β y E[i]).right,multiExpQ_mean_comm (law β y E[i]) (slotW E) m]
         congr 1
         have hstep : ∀ c : Fin E.length→ Nat,
             (law β y E[i]).run (fun mk =>
               (listMean (law β y E[p]) (c p)).run (fun xs=>F (accP ++ xs)) *
               (listMean (law β y E[i]) (c i)).run (fun ys=>G ((accQ ++ [mk]) ++ ys))) =
             (listMean (law β y E[p]) (bump i c p)).run (fun xs=>F (accP ++ xs)) *
               (listMean (law β y E[i]) (bump i c i)).run (fun ys=>G (accQ ++ ys)):=by
           intro c
           rw [(law β y E[i]).scale]
           simp only [bump,↓reduceIte,hpq,listMean,Mean.bind,Mean.point,
                      List.append_assoc,List.singleton_append]
         have hfun : (fun c=>(law β y E[i]).run (fun mk =>
               (listMean (law β y E[p]) (c p)).run (fun xs=>F (accP ++ xs)) *
               (listMean (law β y E[i]) (c i)).run (fun ys=>G ((accQ ++ [mk]) ++ ys)))) =
             fun c =>
               (listMean (law β y E[p]) (bump i c p)).run (fun xs=>F (accP ++ xs)) *
               (listMean (law β y E[i]) (bump i c i)).run (fun ys=>G (accQ ++ ys)) :=
           funext hstep
         rw [hfun]
       · have hnep : p ≠ i:=fun h=>hip h.symm
         have hneq : q ≠ i:=fun h=>hiq h.symm
         have hcongr : ∀ mk : Mark,
             (multiTapeMean β y E hpos m).run (fun rest =>
               F (accP ++ extractAt p (Fin.cases (i,mk) rest)) *
               G (accQ ++ extractAt q (Fin.cases (i,mk) rest))) =
             MultiExpQ (slotW E) m (fun c =>
               (listMean (law β y E[p]) (c p)).run (fun xs=>F (accP ++ xs)) *
               (listMean (law β y E[q]) (c q)).run (fun ys=>G (accQ ++ ys))) /
               (retained E : Rat) ^ m:=by
           intro mk
           have heq : (fun rest : Fin m→ Fin E.length × Mark =>
               F (accP ++ extractAt p (Fin.cases (i,mk) rest)) *
               G (accQ ++ extractAt q (Fin.cases (i,mk) rest))) =
               fun rest=>F (accP ++ extractAt p rest) * G (accQ ++ extractAt q rest):=by
             funext rest
             rw [extractAt_cases,extractAt_cases,if_neg hip,if_neg hiq]
           rw [heq]
           exact multiTapeMean_pair_acc β y E hpos hpq F G m accP accQ
         rw [(law β y E[i]).cong hcongr,(law β y E[i]).const]
         have hfun : (fun c : Fin E.length→ Nat =>
               (listMean (law β y E[p]) (c p)).run (fun xs=>F (accP ++ xs)) *
               (listMean (law β y E[q]) (c q)).run (fun ys=>G (accQ ++ ys))) =
             fun c =>
               (listMean (law β y E[p]) (bump i c p)).run (fun xs=>F (accP ++ xs)) *
               (listMean (law β y E[q]) (bump i c q)).run (fun ys=>G (accQ ++ ys)):=by
           funext c
           simp only [bump,hnep,hneq,↓reduceIte]
         rw [hfun]
   rw [(posDist E hpos).cong hinner]
   change (retained E : Rat)⁻¹ * sumFinQ E.length (fun i =>
       (slotW E i : Rat) * (MultiExpQ (slotW E) m (fun c =>
         (listMean (law β y E[p]) (bump i c p)).run (fun xs=>F (accP ++ xs)) *
         (listMean (law β y E[q]) (bump i c q)).run (fun ys=>G (accQ ++ ys))) /
         (retained E : Rat) ^ m)) =
     MultiExpQ (slotW E) (m + 1) (fun c =>
       (listMean (law β y E[p]) (c p)).run (fun xs=>F (accP ++ xs)) *
       (listMean (law β y E[q]) (c q)).run (fun ys=>G (accQ ++ ys))) /
       (retained E : Rat) ^ (m + 1)
   simp only [MultiExpQ,Rat.div_def]
   have hsmul : sumFinQ E.length (fun i =>
         (slotW E i : Rat) * (MultiExpQ (slotW E) m (fun c =>
           (listMean (law β y E[p]) (bump i c p)).run (fun xs=>F (accP ++ xs)) *
           (listMean (law β y E[q]) (bump i c q)).run (fun ys=>G (accQ ++ ys))) *
           ((retained E : Rat) ^ m)⁻¹)) =
       sumFinQ E.length (fun i =>
         (slotW E i : Rat) * MultiExpQ (slotW E) m (fun c =>
           (listMean (law β y E[p]) (bump i c p)).run (fun xs=>F (accP ++ xs)) *
           (listMean (law β y E[q]) (bump i c q)).run (fun ys=>G (accQ ++ ys)))) *
         ((retained E : Rat) ^ m)⁻¹ := by
     rw [← sumFinQ_smul_right]
     apply sumFinQ_congr
     intro i
     grind
   rw [hsmul,Rat.pow_succ,
       rat_inv_mul_pos (Rat.pow_pos (rat_natCast_pos hpos)) (rat_natCast_pos hpos)]
   grind
theorem multiTapeMean_pair_eq_multiExpQ (β : Books) (y : Target) (E : List Position)
  (hpos : 0 < retained E) (m : Nat) {p q : Fin E.length} (hpq : p ≠ q)
  (F G : List Mark→ Rat) :
  (multiTapeMean β y E hpos m).run (fun τ => F (extractAt p τ) * G (extractAt q τ)) =
   MultiExpQ (slotW E) m (fun c =>
    (listMean (law β y E[p]) (c p)).run F * (listMean (law β y E[q]) (c q)).run G) /
    (retained E : Rat) ^ m:=by
 simpa using multiTapeMean_pair_acc β y E hpos hpq F G m [] []
theorem multiTapeMean_pair_cov_nonpos (β : Books) (y : Target) (E : List Position)
  (hpos : 0 < retained E) (m : Nat) {p q : Fin E.length} (hpq : p ≠ q)
  {F G : List Mark→ Rat}
  (hF : ∀ xs x,F xs ≤ F (xs ++ [x]))
  (hG : ∀ xs x,G xs ≤ G (xs ++ [x])) :
  cov (multiTapeMean β y E hpos m)
   (fun τ => F (extractAt p τ)) (fun τ => G (extractAt q τ)) ≤ 0:=by
 rw [cov_eq_sub,
   multiTapeMean_pair_eq_multiExpQ β y E hpos m hpq F G,
   multiTapeMean_single_eq_multiExpQ β y E hpos m p F,
   multiTapeMean_single_eq_multiExpQ β y E hpos m q G]
 have hf_r : RisingQ (fun j=>(listMean (law β y E[p]) j).run F) :=
  listMean_rising_of_append _ hF
 have hg_r : RisingQ (fun j=>(listMean (law β y E[q]) j).run G) :=
  listMean_rising_of_append _ hG
 have hneg:=multiExpQ_pair_neg (slotW E) m hpq hf_r hg_r
 rw [sumFinNat_slotW_eq_retained] at hneg
 have hSm_pos : (0 : Rat) < (retained E : Rat) ^ m:=Rat.pow_pos (rat_natCast_pos hpos)
 have hcross :
   MultiExpQ (slotW E) m (fun c =>
    (listMean (law β y E[p]) (c p)).run F * (listMean (law β y E[q]) (c q)).run G) *
    ((retained E : Rat) ^ m * (retained E : Rat) ^ m) ≤
   (MultiExpQ (slotW E) m (fun c=>(listMean (law β y E[p]) (c p)).run F) *
    MultiExpQ (slotW E) m (fun c=>(listMean (law β y E[q]) (c q)).run G)) *
    (retained E : Rat) ^ m:=by
  have hm:=Rat.mul_le_mul_of_nonneg_right hneg (Rat.le_of_lt hSm_pos)
  grind
 have hdiv:=rat_div_le_div_of_cross hSm_pos (Rat.mul_pos hSm_pos hSm_pos) hcross
 rw [rat_div_mul_div_pos hSm_pos hSm_pos] at hdiv
 grind
end A156.G2.Lift
end
end

