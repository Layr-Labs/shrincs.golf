import ShrincsGolfCandidate.Bgs4.Machine.WidthSignOwnerQuery
namespace ShrincsGolfCandidate.Bgs4.Machine.WidthSignForestQuery
open ShrincsGolf OracleComp OracleSpec Security.Circuit Scheme Wire Budgets Codebook WidthForestQuery
set_option maxHeartbeats 900000
private def Post {α : Type} (p : OracleComp HashSpec α) (P : α → Prop) :=
  ∀ {β : Type} (k : α → OracleComp HashSpec β),(∀ x,P x → Safe (k x)) → Safe (p >>= k)

private theorem owners (sk : BitVec 128) (p : Fin (2^H_TOTAL)) (s : Fin BGS_R) (rs : Option (List Node))
    (next : Children s rs) (op tl : Nat) (cw : BgsDigits) (cv : validBgsCw (some cw)) :
    ∀ n roots saved,n≤BGS_T → Post (bgsBuildLayerOwnersM sk p s rs op tl cw n roots saved)
    (fun out => out.1.length=roots.length+n) := by
  intro n;induction n with
  | zero => intro roots saved _ _ f ok;simpa [bgsBuildLayerOwnersM] using ok (roots.reverse,saved) (by simp)
  | succ n ih =>
    intro roots saved bd β f ok
    unfold bgsBuildLayerOwnersM
    rw [bind_assoc]
    let o : Fin BGS_T := ⟨BGS_T-(n+1),by omega⟩
    have cv' : validBgsCw (if o.val=op then some cw else none) := by split <;> first | exact cv | trivial
    apply onlyQueries_bind (owner sk p s o rs next _ _ cv' 5 0 (by decide) (by decide))
    rintro ⟨rt,xs⟩
    apply ih (rt::roots) _ (by omega) f
    intro out len
    apply ok
    simp only [List.length_cons] at len;omega

private theorem layers (sk : BitVec 128) (gd : GoodDigest) :
    ∀ n rs sig,n≤BGS_R → rs.isSome=decide (n<BGS_R) →
    (∀ xs,rs=some xs → xs.length=BGS_T) →
    Post (bgsSignLayersM sk gd n rs sig) (fun out => out.1.length=BGS_T) := by
  intro n;induction n with
  | zero =>
    intro rs sig bd tag len β f ok
    cases rs with
    | none => simp [BGS_R] at tag
    | some xs => simpa [bgsSignLayersM] using ok (xs,sig) (len _ rfl)
  | succ n ih =>
    intro rs sig bd tag len β f ok
    let p : Fin (2^H_TOTAL) := ⟨gd.pos.toNat,gd.pos.isLt⟩
    let s : Fin BGS_R := ⟨n,by omega⟩
    unfold bgsSignLayersM
    rw [bind_assoc]
    have hi : n<BGS_R := s.isLt
    simp only [dif_pos hi]
    let op := if _ : n=0 then gd.uIdx.val else if h : n-1<BGS_R then (gd.leaves ⟨n-1,h⟩).val else 0
    let go := fun out : List Node × List Node => bgsSignLayersM sk gd n (some out.1) (sig++out.2) >>= f
    change Safe (bgsBuildLayerOwnersM sk p s rs op (gd.leaves s).val (bgsUnrank (gd.ranks s)) BGS_T [] [] >>= go)
    apply owners sk p s rs tag op _ _ (validBgsCw_unrank (gd.ranks s)) BGS_T [] [] le_rfl go 
    rintro ⟨roots,saved⟩ rlen
    exact ih (some roots) _ (by omega) (by simp [hi]) (by intro xs he;cases he;exact rlen) f ok

private theorem pairs (p : Fin (2^H_TOTAL)) (h : Fin BGS_U) :
    ∀ (cur : List Node) (i : Nat) (acc : List Node), 2*i+cur.length=2^(BGS_U-h.val) → acc.length=i →
    Post (bgsMerklePairM p h i cur acc) (fun out => out.length=2^(BGS_U-1-h.val)) := by
  have upper := h.isLt
  have pow : 2^(BGS_U-h.val) = 2^(BGS_U-1-h.val)*2 := by
    rw [←pow_succ];congr 1;omega
  intro cur
  induction cur using List.twoStepInduction with
  | nil =>
    intro i acc size len β f ok
    rw [bgsMerklePairM,pure_bind]
    apply ok
    simp only [List.length_nil,Nat.add_zero,pow] at size
    rw [List.length_reverse,len];omega
  | singleton x =>
    intro i acc size _
    rw [pow] at size;simp only [List.length_cons,List.length_nil] at size;omega
  | cons_cons x y tail ih =>
    intro i acc size len β f ok
    simp only [List.length_cons,pow] at size
    have ib : i<2^(BGS_U-1-h.val) := by omega
    rw [bgsMerklePairM,bind_assoc]
    apply onlyQueries_bind ((onlyQueries_hQuery _ _).mpr (WidthHooks.answer_frame _
      (frame_siteQuery (.bgsMerkle p h ⟨i,ib⟩) [x,y] rfl)))
    intro raw
    apply ih (i+1) _ (by rw [pow];omega) (by simp [len]) f ok

private theorem reduce (p : Fin (2^H_TOTAL)) :
    ∀ n h i xs auth, n+h=BGS_U → xs.length=2^n → Safe (bgsMerkleReduceM p n h i xs auth) := by
  intro n;induction n with
  | zero => intros;trivial
  | succ n ih =>
    intro h i xs auth lim len
    unfold bgsMerkleReduceM
    apply pairs p ⟨h,by omega⟩ xs 0 [] (by simp only [Nat.mul_zero,Nat.zero_add];rwa [show BGS_U-h=n+1 by omega]) rfl
    intro rt count
    exact ih (h+1) _ _ _ (by omega) (by change rt.length=2^n;change rt.length=2^(BGS_U-1-h) at count;rwa [show BGS_U-1-h=n by omega] at count)

theorem trans_sign (sk : BitVec 128) (gd : GoodDigest) :
    WidthLift.trans (bgsSignFtsM sk gd)=WidthProjected.run (bgsSignFtsM sk gd) := by
  apply WidthLift.trans_typed
  unfold bgsSignFtsM
  apply layers sk gd BGS_R none [] le_rfl (by simp) (by simp)
  rintro ⟨rs,sv⟩ len
  apply onlyQueries_bind (reduce ⟨gd.pos.toNat,gd.pos.isLt⟩ BGS_U 0 gd.uIdx.val rs [] rfl len)
  rintro ⟨rt,xs⟩;trivial
#print axioms trans_sign
end ShrincsGolfCandidate.Bgs4.Machine.WidthSignForestQuery
