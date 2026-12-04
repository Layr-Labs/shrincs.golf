import ShrincsGolfCandidate.Bgs4.Machine.WidthGateRun
import ShrincsGolfCandidate.Bgs4.Machine.WidthLiftRun
namespace ShrincsGolfCandidate.Bgs4.Machine.WidthForestQuery
open ShrincsGolf OracleComp OracleSpec Security.Circuit Scheme Wire Budgets Codebook
open private two_mul_xor_one two_mul_add_one_xor_one from ShrincsGolfCandidate.Bgs4.Security.Circuit
abbrev Agrees (q : Query) := ∀ a, WidthProject.answer q a=WidthAction.reply WidthProjected.wots q a

private theorem guard (p s o d idx : Nat)
    (site : ∀ i<bgsCap d,∀ nd : Node,Agrees (wireBgsGuard p 0 s o d idx i nd)) :
    ∀ n j (nd : Node),j+n≤bgsCap d → OnlyQueries Agrees (bgsGuardChainM p s o d idx j n nd) := by
  intro n
  induction n with
  | zero => intros;trivial
  | succ n ih =>
    intro j nd lim
    apply onlyQueries_bind (onlyQueries_hQuery _ _ |>.2 (site j (by omega) nd)) (fun a => ih (j+1) _ (by omega))

private theorem sibling {i j : Nat} (ok : i<2^(j+1)) : i^^^1 < 2^(j+1) := by
  apply lt_of_eq_of_lt _ (siblingIdx_lt_pow (by omega : 1≤j+1) ok)
  unfold siblingIdx
  by_cases even : i%2=0
  · obtain ⟨k,rfl⟩ : ∃ k,i=2*k := ⟨i/2,by omega⟩
    rw [two_mul_xor_one];simp
  · obtain ⟨k,rfl⟩ : ∃ k,i=2*k+1 := ⟨i/2,by omega⟩
    rw [two_mul_add_one_xor_one];simp

private theorem edge (p : Fin (2^H_TOTAL)) (s : Fin BGS_R) (o : Fin BGS_T)
    (j : Fin BGS_L) (idx : Fin (2^(j.val+1))) :
    ∀ n k (nd : Node),k+n≤bgsCap j → OnlyQueries Agrees (bgsGuardChainM p s o j idx k n nd) :=
  guard _ _ _ _ _ (fun k lim nd => WidthHooks.answer_frame _
    (frame_siteQuery (.bgsEdgeChain p s o j idx ⟨k,lim⟩) [nd] rfl))

private theorem climb (p : Fin (2^H_TOTAL)) (s : Fin BGS_R) (o : Fin BGS_T) (cw : BgsDigits)
    (hcw : ∀ j : Fin 7,(cw j).val≤bgsCap j.val) (xs : List Node) :
    ∀ n h idx (cur : Node), h+n=BGS_L → idx<2^n →
    OnlyQueries Agrees (bgsVerifyOwnerClimbM p s o cw xs n h idx cur) := by
  intro n
  induction n with
  | zero => intros;trivial
  | succ n ih =>
    intro h idx cur bound idxLim
    let j : Fin BGS_L := ⟨BGS_L-1-h,by omega⟩
    have jn : j.val=n := by dsimp [j];omega
    have j7 : BGS_L-1-h<7 := by have := j.isLt;change BGS_L-1-h<6 at this;omega
    have idxLim' : idx<2^(j.val+1) := by simpa [jn] using idxLim
    have eBound := hcw ⟨j.val,j7⟩
    have half : idx/2 < 2^n := by rw [pow_succ] at idxLim;omega
    have half' : idx/2<2^j.val := by simpa [jn] using half
    unfold bgsVerifyOwnerClimbM
    simp only [dif_pos j7]
    apply onlyQueries_bind (edge p s o j ⟨idx,idxLim'⟩ _ _ _ (by change 0+bgsCap j.val≤bgsCap j.val;omega))
    intro g
    apply onlyQueries_bind (edge p s o j ⟨idx^^^1,sibling idxLim'⟩ _ _ _ (by
      change bgsCap j.val-(cw ⟨j.val,j7⟩).val+(cw ⟨j.val,j7⟩).val≤bgsCap j.val
      exact (Nat.sub_add_cancel eBound).le))
    intro sib
    apply onlyQueries_bind (onlyQueries_hQuery _ _ |>.2 ?_) (fun a => ih (h+1) (idx/2) _ (by omega) half)
    exact WidthHooks.answer_frame _ (frame_siteQuery (.bgsNode p s o j ⟨idx/2,half'⟩)
      [if idx%2=0 then g else sib,if idx%2=0 then sib else g] rfl)

theorem layer (pos : Fin (2^H_TOTAL)) (s : Fin BGS_R) (owner leaf : Fin BGS_T)
    (cw : BgsDigits) (hcw : ∀ j : Fin 7,(cw j).val≤bgsCap j.val)
    (child : Option Node) (hnone : ¬ s.val+1<BGS_R → child=none)
    (hsome : s.val+1<BGS_R → ∃ cr,child=some cr) (xs : List Node) :
    OnlyQueries Agrees (bgsVerifyLayerM pos s owner leaf cw child xs) := by
  unfold bgsVerifyLayerM
  have bd : (cw ⟨6,by decide⟩).val≤bgsCap BGS_L := hcw ⟨6,by decide⟩
  apply onlyQueries_bind (guard _ _ _ _ _ (fun i lim nd => WidthHooks.answer_frame _
    (frame_siteQuery (.bgsLeafChain pos s owner leaf ⟨i,lim⟩) [nd] rfl)) _ _ _ (by omega))
  intro g
  apply onlyQueries_bind (onlyQueries_hQuery _ _ |>.2 ?_)
    (fun a => climb pos s owner cw hcw xs BGS_L 0 leaf _ rfl leaf.isLt)
  let site : Site := .bgsLeaf pos s owner leaf
  by_cases extra : s.val+1<BGS_R
  · obtain ⟨cr,rfl⟩ := hsome extra
    have eq : siteQuery site [g,cr]=wireBgsLeaf pos 0 s owner leaf g (some cr) := by simp [site,siteQuery,extra]
    rw [←eq];exact WidthHooks.answer_frame _ (frame_siteQuery site [g,cr] (by simp [site,parents_length_bgsLeaf,extra]))
  · rw [hnone extra]
    have eq : siteQuery site [g]=wireBgsLeaf pos 0 s owner leaf g none := by simp [site,siteQuery,extra]
    rw [←eq];exact WidthHooks.answer_frame _ (frame_siteQuery site [g] (by simp [site,parents_length_bgsLeaf,extra]))
#print axioms layer
end ShrincsGolfCandidate.Bgs4.Machine.WidthForestQuery
