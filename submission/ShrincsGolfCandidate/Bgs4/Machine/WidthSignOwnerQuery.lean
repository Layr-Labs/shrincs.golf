import ShrincsGolfCandidate.Bgs4.Machine.WidthForestLayerQuery
namespace ShrincsGolfCandidate.Bgs4.Machine.WidthSignForestQuery
open ShrincsGolf OracleComp OracleSpec Security.Circuit Scheme Wire Budgets Codebook WidthForestQuery
open private guard from ShrincsGolfCandidate.Bgs4.Machine.WidthForestLayerQuery
abbrev Safe {α : Type} (p : OracleComp HashSpec α) := OnlyQueries Agrees p

private theorem saved (p s o d idx : Nat) (selected : Option Nat) (v : Node)
    (site : ∀ i<bgsCap d,∀ nd : Node,Agrees (wireBgsGuard p 0 s o d idx i nd))
    (bound : ∀ z,selected=some z → z≤bgsCap d) :
    Safe (bgsGuardWithSave p s o d idx (bgsCap d) selected v) := by
  cases selected with
  | none => exact onlyQueries_bind (guard _ _ _ _ _ site _ _ _ (by omega)) (fun _ => onlyQueries_pure _ _)
  | some z =>
    have zb := bound z rfl
    exact onlyQueries_bind (guard _ _ _ _ _ site _ _ _ (by omega)) (fun mid =>
      onlyQueries_bind (guard _ _ _ _ _ site _ _ _ (by omega)) (fun _ => onlyQueries_pure _ _))

def Children (s : Fin BGS_R) (rs : Option (List Node)) := rs.isSome=decide (s.val+1<BGS_R)

private theorem leafQuery (p : Fin (2^H_TOTAL)) (s : Fin BGS_R) (o lf : Fin BGS_T)
    (rs : Option (List Node)) (children : Children s rs) (target : Option Nat) (cw : Option BgsDigits)
    (cv : validBgsCw cw) (sd : Node) : Safe (bgsLeafOneM p s o lf rs target cw sd) := by
  unfold bgsLeafOneM
  apply onlyQueries_bind (saved _ _ _ _ _ _ _ (fun i hi nd => WidthHooks.answer_frame _
    (frame_siteQuery (.bgsLeafChain p s o lf ⟨i,hi⟩) [nd] rfl)) ?_)
  · rintro ⟨g,sv⟩
    apply onlyQueries_bind ((onlyQueries_hQuery _ _).mpr ?_) (fun _ => onlyQueries_pure _ _)
    let site : Site := .bgsLeaf p s o lf
    cases rs with
    | none =>
      have last : ¬ s.val+1<BGS_R := by simpa [Children] using children.symm
      have e : siteQuery site [g]=wireBgsLeaf p 0 s o lf g none := by simp [site,siteQuery,last]
      exact e ▸ WidthHooks.answer_frame _ (frame_siteQuery site [g] (by simp [site,parents_length_bgsLeaf,last]))
    | some xs =>
      have last : s.val+1<BGS_R := by simpa [Children] using children.symm
      let c := xs.getD lf.val 0
      have e : siteQuery site [g,c]=wireBgsLeaf p 0 s o lf g (some c) := by simp [site,siteQuery,last]
      exact e ▸ WidthHooks.answer_frame _ (frame_siteQuery site [g,c] (by simp [site,parents_length_bgsLeaf,last]))
  · intro z h
    cases target <;> cases cw <;> simp only [reduceCtorEq] at h
    rename_i tl d
    split at h <;> simp_all
    subst z
    exact cv ⟨6,by decide⟩

private theorem mergeQuery (p : Fin (2^H_TOTAL)) (s : Fin BGS_R) (o : Fin BGS_T)
    (h base : Nat) (valid : h<BGS_L) (bd : base<2^(BGS_L-(h+1)))
    (target : Option Nat) (cw : Option BgsDigits) (cv : validBgsCw cw) (a b : Node) (x y : List Node) :
    Safe (bgsMergeEdgeM p s o h base target cw a b x y) := by
  let j : Fin BGS_L := ⟨BGS_L-1-h,by omega⟩
  have j7 : BGS_L-1-h<7 := by have := j.isLt;change BGS_L-1-h<6 at this;omega
  have base' : base<2^j.val := by simpa [j,Nat.sub_sub,Nat.add_comm] using bd
  have big : 2*base+1<2^(j.val+1) := by rw [pow_succ];omega
  have edgeSite (idx : Fin (2^(j.val+1))) (st : Nat) (lim : st<bgsCap j) (v : Node) :=
    WidthHooks.answer_frame WidthProjected.wots (frame_siteQuery (.bgsEdgeChain p s o j idx ⟨st,lim⟩) [v] rfl)
  have sample (which : Nat) : ∀ z,
      (match target,cw with
       | some tl,some d => if tl/2^h=which then some (d ⟨j.val,j7⟩).val else none
       | _,_ => none)=some z → z≤bgsCap j.val := by
    intro z w
    cases target <;> cases cw <;> simp only [reduceCtorEq] at w
    rename_i tl d
    split at w <;> simp_all
    subst z
    exact cv ⟨j.val,j7⟩
  unfold bgsMergeEdgeM
  simp only [dif_pos j7]
  apply onlyQueries_bind (saved _ _ _ _ _ _ _ (edgeSite ⟨2*base,by omega⟩) (sample (2*base+1)))
  rintro ⟨g,x'⟩
  apply onlyQueries_bind (saved _ _ _ _ _ _ _ (edgeSite ⟨2*base+1,big⟩) (sample (2*base)))
  rintro ⟨f,y'⟩
  apply onlyQueries_bind ((onlyQueries_hQuery _ _).mpr (WidthHooks.answer_frame _
    (frame_siteQuery (.bgsNode p s o j ⟨base,base'⟩) [g,f] rfl)))
  intro raw
  cases target with
  | none => trivial
  | some tl => dsimp only;split_ifs <;> apply onlyQueries_pure

theorem owner (sk : BitVec 128) (p : Fin (2^H_TOTAL)) (s : Fin BGS_R) (o : Fin BGS_T)
    (rs : Option (List Node)) (children : Children s rs) (target : Option Nat)
    (cw : Option BgsDigits) (cv : validBgsCw cw) :
    ∀ k base, k<BGS_L → base<2^(BGS_L-(k+1)) →
      Safe (bgsOwnerSubtreeM sk p s o rs target cw k base) := by
  intro k
  induction k with
  | zero =>
    intro i h bound
    change i<32 at bound
    unfold bgsOwnerSubtreeM
    apply onlyQueries_bind ((onlyQueries_hQuery _ _).mpr (WidthHooks.answer_prf _ (queryTag_wireBgsPrf ..)))
    intro raw
    apply onlyQueries_bind (leafQuery p s o ⟨2*i,by change 2*i<64;omega⟩ rs children target cw cv _)
    rintro ⟨a,x⟩
    apply onlyQueries_bind (leafQuery p s o ⟨2*i+1,by change 2*i+1<64;omega⟩ rs children target cw cv _)
    rintro ⟨b,y⟩
    exact mergeQuery p s o 0 i h bound target cw cv a b _ _
  | succ k ih =>
    intro i h bound
    have eq : BGS_L-(k+1)=(BGS_L-(k+1+1))+1 := by omega
    have big : 2*i+1 < 2^(BGS_L-(k+1)) := by rw [eq,pow_succ];omega
    unfold bgsOwnerSubtreeM
    apply onlyQueries_bind (ih (2*i) (by omega) (by omega))
    rintro ⟨a,x⟩
    apply onlyQueries_bind (ih (2*i+1) (by omega) big)
    rintro ⟨b,y⟩
    exact mergeQuery p s o (k+1) i h bound target cw cv a b x y
#print axioms owner
end ShrincsGolfCandidate.Bgs4.Machine.WidthSignForestQuery
