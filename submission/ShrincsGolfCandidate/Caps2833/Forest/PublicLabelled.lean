import ShrincsGolfCandidate.Caps2833.Forest.PublicFields
import ShrincsGolfCandidate.Caps2833.Security.LabelForest

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.Security.PublicPlant.ForestRecipe
open ShrincsGolf OracleComp OracleSpec Signer Forest Forest.Evaluation F5Caps2833.Address
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 8192
noncomputable section

private theorem id_map_pure {A:Type} (x:A) : (pure x:Id A)=x:=rfl

theorem labelled_row_eval (h:Hash) (z:Guards) (d:Decoded) (v:Array Nat×Saved) (r:Fin 12) :
    evalWithAnswerFn h (Labelled.row z d v r)=rowWith h z d v r :=by
  simp only [Labelled.row,rowWith,collectTrees,eval_fold,id_fold,evalWithAnswerFn_bind,eval_tree,
    evalWithAnswerFn_pure,id_map_pure]

def signedWith (h:Hash) (z:Guards) (d:Decoded) (salt n:Nat) : Signed :=
  let signed:=materialWith h z d
  ⟨d,salt,signed.1,signed.2,n⟩

theorem labelled_forest_eval (h:Hash) (z:Guards) (seed:BitVec 256) (msg:Message) :
    evalWithAnswerFn h (Labelled.forest seed z msg)=
      (seekSalt (m:=Id) h msg (initialSalt seed) 0 (2^25)).map (fun (salt,n,d)=>signedWith h z d salt n) :=by
  simp only [Labelled.forest,evalWithAnswerFn_bind,eval_seek]
  cases seekSalt (m:=Id) h msg (initialSalt seed) 0 (2^25) with
  | none=>rfl
  | some a=>
    rcases a with ⟨salt,n,d⟩
    simp only [Option.map_some,evalWithAnswerFn_bind,eval_fold,labelled_row_eval,eval_top,evalWithAnswerFn_pure]
    unfold signedWith materialWith fullWith stageWith
    rw [stageRows_full,id_fold]
#print axioms labelled_row_eval
#print axioms labelled_forest_eval
end
end ShrincsGolfCandidate.Caps2833.Security.PublicPlant.ForestRecipe
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.PublicPlant.ForestRecipe
open ShrincsGolf Forest F5Caps2833.Address
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 8192

theorem stages_agreeWith (h:Hash) (z:Guards) (d:Decoded) (raw:BitVec 256) (hit:decode raw=some d)
    (n:Nat) (hn:n≤12) : Agrees (openAt (materialWith h z d).2) (stageWith h z d n).2 :=by
  let op:=openAt (materialWith h z d).2
  have full : Agrees op (stageWith h z d 12).2 :=fun p hp=>agreeFullWith h z d raw hit p
    (top_mem h d 0 (3+d.route.toNat) _ _ p hp)
  have carry (k:Nat) : Agrees op (stageWith h z d (k+1)).2 → Agrees op (stageWith h z d k).2 :=by
    intro all q inside
    apply all q
    rw [stepWith,rowWith,collect_mem]
    exact Or.inl inside
  have climb : ∀gap k,k+gap=12→Agrees op (stageWith h z d k).2 :=by
    intro gap
    induction gap with
    | zero=>intro k hk;rw [show k=12 by omega];exact full
    | succ gap ih=>intro k size;exact carry k (ih (k+1) (by omega))
  exact climb (12-n) n (by omega)

theorem row_agreeWith (h:Hash) (z:Guards) (d:Decoded) (raw:BitVec 256) (hit:decode raw=some d) (r:Fin 12) :
    let a:=(stageWith h z d (11-r.val)).1
    Agrees (openAt (materialWith h z d).2) (treeM (m:=Id) h d r (ownerAt d r) a (z d r) (rowDepth r) 0).2 :=by
  dsimp only
  let i:=11-r.val
  have e:stageRow i=r:=Fin.ext (by change 11-(11-r.val)=r.val;have:=r.isLt;omega)
  have all:=stages_agreeWith h z d raw hit (i+1) (by dsimp[i];omega)
  have limits:=decoded_limits _ _ hit
  have live:=owner_path d limits.1 limits.2.1 r
  intro q inside
  apply all q
  rw [stepWith,e,rowWith,collect_mem]
  exact Or.inr ⟨_,live,inside⟩

theorem material_guardWith (h:Hash) (z:Guards) (g:Location→BitVec 256) (fixed:Fixed h z g)
    (d:Decoded) (raw:BitVec 256) (hit:decode raw=some d) (r:Fin 12) (on:guarded r=true)
    (guards:z d r=z (canonical d.position) r) :
    let p:=d.position
    let o:=ownerAt d r
    let i:=d.leaves r
    let n:=cap p r (rowDepth r)
    let seed:=((z (canonical p) r)[o*2^rowDepth r+i]?).getD 0
    openAt (materialWith h z d).2 (offset r)=chainHead g (flat p) (guardTag r o i 0) 24 seed (n-d.digits r (rowDepth r)) :=by
  let p:=d.position
  let o:=ownerAt d r
  have route : d.route=(canonical p).route := decoded_route raw d hit
  have limits:=decoded_limits _ _ hit
  have own:=owner_path d limits.1 limits.2.1 r
  have live:o<nOwners (canonical p) r:=by simpa only [nOwners,route] using own
  have part:=guard_capture h d r _ (z d r) _ (limits.2.1 r) (row_agreeWith h z d raw hit r)
  rw [guards] at part
  exact labelled_guard h z g fixed d r _ route live (limits.2.1 r) on part
#print axioms material_guardWith
end ShrincsGolfCandidate.Caps2833.Security.PublicPlant.ForestRecipe
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.PublicPlant.ForestRecipe
open ShrincsGolf Forest F5Caps2833.Address
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 8192

theorem stagesWith (h : Hash) (z : Guards) (g : Location→BitVec 256) (fixed : Fixed h z g)
    (p : Position)
    (n : Nat) (hn:n<12) (o : Nat) (ho:o<nOwners (canonical p) (stageRow n)) :
    (stageWith h z (canonical p) (n+1)).1[o]?.getD 0=
      project false (g (headerSite (mergeTag (11-n) o 0 0) (flat p))) := by
  induction n generalizing o with
  | zero=>
    let r:=stageRow 0
    rw [stepWith,rowWith,collect_read _ _ _ _ ho]
    change (treeM (m:=Id) h (canonical p) r o (stageWith h z (canonical p) 0).1 (z (canonical p) r) (rowDepth r) 0).1=_
    have eq:=tree_value h z g fixed p r o ho (stageWith h z (canonical p) 0).1 (fun i _ notLast=>False.elim (notLast rfl))
      (rowDepth r) 0 (Nat.le_refl _) (by simp)
    simp only [treeLabel,show rowDepth r≠0 by decide,if_false,Nat.sub_self] at eq
    rw [show (11-0:Nat)=r.val by rfl]
    exact eq
  | succ n ih=>
    let r:=stageRow (n+1)
    let e:=stageRow n
    have rr:r.val=11-(n+1):=rfl
    have er:e.val=r.val+1:=by change 11-n=(11-(n+1))+1;omega
    let row:=(stageWith h z (canonical p) (n+1)).1
    have read : ∀i<2^rowDepth r,r.val≠11 → row[o%16*16+i]?.getD 0=
      project false (g (headerSite (mergeTag (r.val+1) (o%16*16+i) 0 0) (flat p))) := by
      intro i index _
      have live:=Logical.Count.childOwner_lt (canonical p).route r.val o i (by rwa [←owner_count])
        (lt_of_lt_of_le index (Nat.pow_le_pow_right (by decide) (depth_le_four r)))
      have inside:o%16*16+i<nOwners (canonical p) e:=by rw [owner_count,er];exact live
      change row[o%16*16+i]?.getD 0=_
      rw [←er]
      exact ih (by omega) _ inside
    rw [stepWith,rowWith,collect_read _ _ _ _ ho]
    change (treeM (m:=Id) h (canonical p) r o row (z (canonical p) r) (rowDepth r) 0).1=_
    have eq:=tree_value h z g fixed p r o ho row read (rowDepth r) 0 (Nat.le_refl _) (by simp)
    have dep:rowDepth r≠0:=by unfold rowDepth;split <;>decide
    simp only [treeLabel,if_neg dep,Nat.sub_self] at eq
    rw [←rr]
    exact eq
#print axioms stagesWith
end ShrincsGolfCandidate.Caps2833.Security.PublicPlant.ForestRecipe
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.PublicPlant.ForestRecipe
open ShrincsGolf Forest F5Caps2833.Address
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 8192

theorem root_canonicalWith (h:Hash) (z:Guards) (g:Location→BitVec 256) (fixed:Fixed h z g) (p:Position) :
    (fullWith h z (canonical p)).1=g (headerSite (outerTag 0 0) (flat p)) :=by
  let d:=canonical p
  let H:=3+d.route.toNat
  have pos:0<H:=by dsimp[H];omega
  have sum:0+(H-1+1)=3+d.route.toNat:=by dsimp[H];omega
  change (topBuild (m:=Id) h d 0 (stageWith h z d 12).1 (stageWith h z d 12).2 H).1=_
  rw [show H=(H-1)+1 by omega]
  apply top h z g fixed p 0 (H-1) sum _ (stageWith h z d 12).2
  intro i hi
  have eq:H-1+1=H:=by omega
  rw [eq] at hi ⊢
  rw [outerInput,if_pos (show H=3+(canonical p).route.toNat from rfl)]
  have live:i<nOwners d (stageRow 11):=by
    simp only [nOwners,stageRow,show 11-11=0 by decide,if_true]
    exact hi
  exact stagesWith h z g fixed p 11 (by decide) i live
theorem rootWith (h:Hash) (z:Guards) (g:Location→BitVec 256) (fixed:Fixed h z g) (d:Decoded)
    (route:d.route=(canonical d.position).route) (same:∀r,z d r=z (canonical d.position) r) :
    (materialWith h z d).1=g (headerSite (outerTag 0 0) (flat d.position)) :=by
  let e:=canonical d.position
  let a:=stageWith h z d 12
  let b:=stageWith h z e 12
  have rows:a.1=b.1:=transportWith h z d e route rfl same 12
  have result:=top_value h d e rfl 0 a.1 a.2 b.2 (3+d.route.toNat)
  change (topBuild (m:=Id) h d 0 a.1 a.2 (3+d.route.toNat)).1=_
  calc _ = (topBuild (m:=Id) h e 0 a.1 b.2 (3+d.route.toNat)).1 := result
       _ = (topBuild (m:=Id) h e 0 b.1 b.2 (3+e.route.toNat)).1 := by rw [rows,route]
       _ = _ := root_canonicalWith h z g fixed d.position
#print axioms rootWith
end ShrincsGolfCandidate.Caps2833.Security.PublicPlant.ForestRecipe
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.PublicPlant.ForestRecipe
open ShrincsGolf Forest F5Caps2833.Address
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 8192

theorem outer_side (r:Bool) (j o:Nat) (hj:j<3+r.toNat) (ho:o<2^(3+r.toNat)) :
    ((o>>>j)^^^1)<2^(3+r.toNat-j) :=by
  have check:∀(b:Bool)(i:Fin 4)(o:Fin 16),i.val<3+b.toNat → o.val<2^(3+b.toNat) →
       ((o.val>>>i.val)^^^1)<2^(3+b.toNat-i.val):=by decide +kernel
  have sz:3+r.toNat≤4:=by cases r <;>decide
  have limit:2^(3+r.toNat)≤16:=Nat.pow_le_pow_right (by decide) sz
  exact check r ⟨j,by omega⟩ ⟨o,by omega⟩ hj ho

theorem outer_captured (h:Hash) (z:Guards) (g:Location→BitVec 256) (fixed:Fixed h z g) (d:Decoded)
    (route:d.route=(canonical d.position).route) (owner:d.owner<2^(3+d.route.toNat)) (op:Nat→Nat)
    (j n:Nat) (sum:j+(n+1)=3+d.route.toNat) (v:Array Nat) (saved:Saved)
    (values:∀i<2^(n+1),v[i]?.getD 0=outerInput g d.position (n+1) i)
    (birth:Agrees op (topBuild (m:=Id) h d j v saved (n+1)).2)
    (k:Nat) (hj:j≤k) (hk:k<3+d.route.toNat) :
    op (49+k)=outerInput g d.position (3+d.route.toNat-k) ((d.owner>>>k)^^^1) :=by
  induction n generalizing j v saved with
  | zero=>
    have e:k=j:=by omega
    subst k
    have length:3+d.route.toNat-j=1:=by omega
    have atSide:=outer_side d.route j d.owner hk owner
    rw [length] at atSide ⊢
    exact (birth _ (top_input h d j 0 v saved)).trans (values _ atSide)
  | succ n ih=>
    by_cases atStart:j=k
    · subst k
      have length:3+d.route.toNat-j=n+1+1:=by omega
      have atSide:=outer_side d.route j d.owner hk owner
      rw [length] at atSide ⊢
      exact (birth _ (top_input h d j (n+1) v saved)).trans (values _ atSide)
    · rw [top_unfold,if_neg (Nat.succ_ne_zero _)] at birth
      apply ih (j+1) (by omega) _ _ _ birth (by omega)
      intro i hi
      unfold nextTop
      rw [tabulateTree_read _ _ _ _ hi]
      have past:n+1≠3+(canonical d.position).route.toNat:=by rw[←route];omega
      rw [outerInput,if_neg past]
      exact congrArg (project true) (top_hash h z g fixed d.position j (n+1) i (sum.trans (by rw [route])) hi v values)

theorem material_outerWith (h:Hash) (z:Guards) (g:Location→BitVec 256) (fixed:Fixed h z g)
    (d:Decoded) (raw:BitVec 256) (hit:decode raw=some d) (same:∀r,z d r=z (canonical d.position) r)
    (k:Nat) (hk:k<3+d.route.toNat) :
    openAt (materialWith h z d).2 (49+k) = outerInput g d.position (3+d.route.toNat-k) ((d.owner>>>k)^^^1) :=by
  let p:=d.position
  let e:=canonical p
  let H:=3+d.route.toNat
  have route:d.route=e.route:=decoded_route raw d hit
  have own:= (decoded_limits _ _ hit).1
  have pos:0<H:=by dsimp[H];omega
  have span:0+(H-1+1)=H:=by omega
  have len:H-1+1=H:=by omega
  have ag:=agreeFullWith h z d raw hit
  change Agrees _ (topBuild (m:=Id) h d 0 (stageWith h z d 12).1 (stageWith h z d 12).2 H).2 at ag
  rw [←len] at ag
  apply outer_captured h z g fixed d route own _ 0 (H-1) span _ _ _ ag k (by omega) hk
  intro i hi
  rw [len] at hi ⊢
  have eq:H=3+e.route.toNat:=by dsimp[H];rw[route]
  rw [outerInput,if_pos eq,transportWith h z d e route rfl same 12]
  have live:i<nOwners e (stageRow 11):=by simpa only [nOwners,stageRow,show 11-11=0 by decide,if_true,eq] using hi
  exact stagesWith h z g fixed p 11 (by decide) i live
#print axioms material_outerWith
end ShrincsGolfCandidate.Caps2833.Security.PublicPlant.ForestRecipe
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.PublicPlant.ForestRecipe
open ShrincsGolf Forest F5Caps2833.Address
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 8192

theorem subtreeWith (h:Hash) (z:Guards) (g:Location→BitVec 256) (fixed:Fixed h z g)
    (d:Decoded) (route:d.route=(canonical d.position).route)
    (guards:∀r,z d r=z (canonical d.position) r)
    (r:Fin 12) (o height i:Nat) (ho:o<nOwners (canonical d.position) r)
    (hh:height≤rowDepth r) (hi:i<2^(rowDepth r-height)) :
    let a:=(stageWith h z d (11-r.val)).1
    (treeM (m:=Id) h d r o a (z d r) height i).1=
      treeLabel g d.position r o height i :=by
  let p:=d.position
  let e:=canonical p
  let stage:=11-r.val
  let a:=(stageWith h z d stage).1
  let b:=(stageWith h z e stage).1
  have ae : a=b := transportWith h z d e route rfl guards stage
  have seed : z d r=z e r := guards r
  have read:∀v<2^rowDepth r,r.val≠11 → b[o%16*16+v]?.getD 0=
      project false (g (headerSite (mergeTag (r.val+1) (o%16*16+v) 0 0) (flat p))) :=by
    intro v hv lower
    let j:=10-r.val
    have jr : (stageRow j).val=r.val+1:=by change 11-(10-r.val)=r.val+1;have:=r.isLt;omega
    have step:stage=j+1:=by dsimp[stage,j];have:=r.isLt;omega
    have live:=Logical.Count.childOwner_lt e.route r.val o v (by rwa [←owner_count])
      (lt_of_lt_of_le hv (Nat.pow_le_pow_right (by decide) (depth_le_four r)))
    have inside:o%16*16+v<nOwners e (stageRow j):=by rw [owner_count,jr];exact live
    have out:=stagesWith h z g fixed p j (by dsimp[j];omega) (o%16*16+v) inside
    change (stageWith h z e stage).1[_]?.getD 0=_
    rw [step,←jr]
    exact out
  change (treeM (m:=Id) h d r o a _ height i).1=_
  rw [seed,ae,Forest.tree_value h d e route rfl]
  exact tree_value h z g fixed p r o ho b read height i hh hi
#print axioms subtreeWith
end ShrincsGolfCandidate.Caps2833.Security.PublicPlant.ForestRecipe
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.PublicPlant.ForestRecipe
open ShrincsGolf Forest F5Caps2833.Address
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 8192

theorem side_bound (r:Fin 12) (leaf ht:Nat) (inside:leaf<2^rowDepth r) (lev:ht<rowDepth r) :
    ((leaf>>>ht)^^^1)<2^(rowDepth r-ht) :=by
  have check:∀(r:Fin 12) (leaf:Fin 16) (ht:Fin 4),leaf.val<2^rowDepth r → ht.val<rowDepth r →
    ((leaf.val>>>ht.val)^^^1)<2^(rowDepth r-ht.val) :=by decide +kernel
  have size:2^rowDepth r≤16:=Nat.pow_le_pow_right (by decide) (depth_le_four r)
  exact check r ⟨leaf,by omega⟩ ⟨ht,lt_of_lt_of_le lev (depth_le_four r)⟩ inside lev

theorem material_siblingWith (h:Hash) (z:Guards) (g:Location→BitVec 256) (fixed:Fixed h z g)
    (d:Decoded) (raw:BitVec 256) (hit:decode raw=some d) (r:Fin 12) (n:Nat) (hn:n<rowDepth r)
    (guards:∀r,z d r=z (canonical d.position) r) :
    let k:=rowDepth r-(n+1)
    let i:=(d.leaves r>>>n)^^^1
    let o:=ownerAt d r
    let seed:=treeLabel g d.position r o n i
    openAt (materialWith h z d).2 (offset r+(guarded r).toNat+k)=
      chainHead g (flat d.position) (chainTag r o k i 0) 28 seed (cap d.position r k-d.digits r k) :=by
  let k:=rowDepth r-(n+1)
  let i:=(d.leaves r>>>n)^^^1
  let o:=ownerAt d r
  let a:=(stageWith h z d (11-r.val)).1
  let op:=openAt (materialWith h z d).2
  have route : d.route=(canonical d.position).route := decoded_route raw d hit
  have limits:=decoded_limits _ _ hit
  have own:=owner_path d limits.1 limits.2.1 r
  have live:o<nOwners (canonical d.position) r:=by simpa only [nOwners,route] using own
  have up:i<2^(rowDepth r-n):=side_bound r _ _ (limits.2.1 r) hn
  have vk:k+1=rowDepth r-n:=by dsimp[k];omega
  have inside:i<2^(k+1):=by rwa [vk]
  have ag:=match_sibling h d r a (z d r) op n hn (limits.2.1 r) (row_agreeWith h z d raw hit r)
  have cut:=sibling_cut h d r n _ op ag
  have value:=subtreeWith h z g fixed d route guards r o n i live (Nat.le_of_lt hn) up
  have e:rowLimit d r k=cap d.position r k:=by simp only[rowLimit,cap,route]
  change op _=chainM (m:=Id) h (flat d.position) (chainTag r o k i 0) 28 0
    (treeM (m:=Id) h d r o a (z d r) n i).1 (rowLimit d r k-d.digits r k) at cut
  rw [value,e] at cut
  dsimp only
  apply cut.trans
  have core:=internal_value h z g d.position r o k i (cap d.position r k-d.digits r k) (fun l hl=>
    fixed _ _ (emit_chain z g d.position r o k i l live (by dsimp[k];omega) inside (lt_of_lt_of_le hl (Nat.sub_le ..))))
  by_cases zero:n=0
  · have eq:k+1=rowDepth r:=by omega
    simpa only [treeLabel,if_pos zero,if_pos eq] using core
  · have eq:k+1≠rowDepth r:=by omega
    simpa only [treeLabel,if_neg zero,if_neg eq,←vk] using core
#print axioms material_siblingWith
end ShrincsGolfCandidate.Caps2833.Security.PublicPlant.ForestRecipe
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.PublicPlant.ForestRecipe
open ShrincsGolf Forest F5Caps2833.Address
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 8192

def rowFor (i:Nat) : Fin 12 := ((List.finRange 12).find? fun (r:Fin 12)=>
  decide (offset r ≤ i ∧ i<offset r+(guarded r).toNat+rowDepth r)).getD 0

theorem rowFor_bound (i:Nat) (hi:i<49) :
    let r:=rowFor i
    offset r ≤ i ∧ i<offset r+(guarded r).toNat+rowDepth r :=by
  have check:∀k:Fin 49,let r:=rowFor k;offset r ≤ k.val ∧ k.val<offset r+(guarded r).toNat+rowDepth r:=by decide +kernel
  exact check ⟨i,hi⟩

def guardLabel (z:Guards) (g:Location→BitVec 256) (d:Decoded) (r:Fin 12) : Nat :=
  let p:=d.position
  let o:=ownerAt d r
  let i:=d.leaves r
  let n:=cap p r (rowDepth r)
  let seed:=((z (canonical p) r)[o*2^rowDepth r+i]?).getD 0
  chainHead g (flat p) (guardTag r o i 0) 24 seed (n-d.digits r (rowDepth r))

def siblingLabel (g:Location→BitVec 256) (d:Decoded) (r:Fin 12) (n:Nat) : Nat :=
  let k:=rowDepth r-(n+1)
  let o:=ownerAt d r
  let i:=(d.leaves r>>>n)^^^1
  chainHead g (flat d.position) (chainTag r o k i 0) 28 (treeLabel g d.position r o n i) (cap d.position r k-d.digits r k)

def openingLabel (z:Guards) (g:Location→BitVec 256) (d:Decoded) (i:Nat) : Nat :=
  if i<49 then
    let r:=rowFor i
    if guarded r=true ∧ i=offset r then guardLabel z g d r
    else siblingLabel g d r (rowDepth r-1-(i-(offset r+(guarded r).toNat)))
  else
    let k:=i-49
    outerInput g d.position (3+d.route.toNat-k) ((d.owner>>>k)^^^1)

theorem openingWith (h:Hash) (z:Guards) (g:Location→BitVec 256) (fixed:Fixed h z g)
    (d:Decoded) (raw:BitVec 256) (hit:decode raw=some d) (same:∀r,z d r=z (canonical d.position) r)
    (i:Fin (52+d.route.toNat)) : (materialWith h z d).2 i=openingLabel z g d i.val :=by
  have inside:=i.isLt
  have entry:(materialWith h z d).2 i=openAt (materialWith h z d).2 i.val:=by simp [openAt,inside]
  rw [entry,openingLabel]
  split <;>rename_i range
  · let r:=rowFor i.val
    have window:=rowFor_bound i.val range
    change offset r ≤ i.val ∧ i.val<offset r+(guarded r).toNat+rowDepth r at window
    change _=if guarded r=true ∧ i.val=offset r then _ else _
    split <;>rename_i special
    · calc openAt (materialWith h z d).2 i.val = openAt (materialWith h z d).2 (offset r) := congrArg _ special.2
           _ = guardLabel z g d r := material_guardWith h z g fixed d raw hit r special.1 (same r)
    · let c:=i.val-(offset r+(guarded r).toNat)
      let n:=rowDepth r-1-c
      have low:offset r+(guarded r).toNat ≤ i.val:=by
        cases b:guarded r with
        | false=>simpa only [b,Bool.toNat_false,Nat.add_zero] using window.1
        | true=>
          have ne:i.val≠offset r:=fun eq=>special ⟨b,eq⟩
          change offset r+1 ≤ i.val;omega
      have upper:c<rowDepth r:=by dsimp[c];omega
      have hn:n<rowDepth r:=by dsimp[n];omega
      have col:rowDepth r-(n+1)=c:=by dsimp[n];omega
      have index:offset r+(guarded r).toNat+(rowDepth r-(n+1))=i.val:=by rw[col];dsimp[c];omega
      have result:=material_siblingWith h z g fixed d raw hit r n hn same
      change openAt _ (offset r+(guarded r).toNat+(rowDepth r-(n+1)))=siblingLabel g d r n at result
      rwa [index] at result
  · let k:=i.val-49
    have hk:k<3+d.route.toNat:=by dsimp[k];omega
    have result:=material_outerWith h z g fixed d raw hit same k hk
    rwa [show 49+k=i.val by dsimp[k];omega] at result
#print axioms openingWith
end ShrincsGolfCandidate.Caps2833.Security.PublicPlant.ForestRecipe
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.PublicPlant.ForestRecipe
open ShrincsGolf OracleComp OracleSpec Signer Forest Forest.Evaluation F5Caps2833.Address
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 8192
noncomputable section

/-- Each opening actually issued by the labelled forest is the corresponding public-or-private
table projection at its exact child and phase. Includes the 3/4 Merkle siblings at the end. -/
theorem labelled_pointwise (h:Hash) (z:Guards) (g:Location→BitVec 256) (fixed:Fixed h z g) (seed:BitVec 256)
    (msg:Message) (f:Signed) (issued:evalWithAnswerFn h (Labelled.forest seed z msg)=some f)
    (same:∀r,z f.decode r=z (canonical f.decode.position) r) :
    decode (h (hmsgQuery f.salt msg))=some f.decode ∧
    f.claim=g (headerSite (outerTag 0 0) (flat f.decode.position)) ∧
    (∀ i,f.openings i=openingLabel z g f.decode i.val) ∧
    ∃ k,k<2^25 ∧ f.salt=initialSalt seed^^^k ∧ f.trials=k+1 :=by
  rw [labelled_forest_eval] at issued
  cases s:seekSalt (m:=Id) h msg (initialSalt seed) 0 (2^25) with
  | none=>rw [s] at issued;cases issued
  | some v=>
    obtain ⟨salt,n,d⟩:=v
    rw [s,Option.map_some,Option.some.injEq] at issued
    subst f
    obtain ⟨raw,k,_,hk,low,num⟩:=seek_hit h msg (initialSalt seed) 0 (2^25) salt n d s
    exact ⟨raw,rootWith h z g fixed d (decoded_route _ _ raw) same,
      openingWith h z g fixed d _ raw same,k,hk,low,num⟩
#print axioms labelled_pointwise
end
end ShrincsGolfCandidate.Caps2833.Security.PublicPlant.ForestRecipe
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.PublicPlant.ForestRecipe
open ShrincsGolf Forest F5Caps2833.Address
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 8192

def chainInput (p:Position) (tag stride:Nat) (start:Input) : Nat→Input
  | 0=>start
  | n+1=>outputFrom p (tag+n*2^stride)

def treeInput (p:Position) (r:Fin 12) (o n i:Nat) : Input :=
  outputFrom p (if n=0 then leafTag r o i else mergeTag r o (rowDepth r-n) i)

def guardInput (d:Decoded) (r:Fin 12):Input :=
  let p:=d.position
  let o:=ownerAt d r
  let i:=d.leaves r
  let n:=cap p r (rowDepth r)
  chainInput p (guardTag r o i 0) 24 (.guard p r (o*2^rowDepth r+i)) (n-d.digits r (rowDepth r))

def siblingInput (d:Decoded) (r:Fin 12) (n:Nat):Input :=
  let k:=rowDepth r-(n+1)
  let o:=ownerAt d r
  let i:=(d.leaves r>>>n)^^^1
  chainInput d.position (chainTag r o k i 0) 28 (treeInput d.position r o n i) (cap d.position r k-d.digits r k)

def topInput (p:Position) (n i:Nat):Input :=
  if n=3+(canonical p).route.toNat then outputFrom p (mergeTag 0 i 0 0)
  else outputFrom p (outerTag n i) true

def openingInput (d:Decoded) (i:Nat):Input :=
  if i<49 then
    let r:=rowFor i
    if guarded r=true ∧ i=offset r then guardInput d r
    else siblingInput d r (rowDepth r-1-(i-(offset r+(guarded r).toNat)))
  else
    let k:=i-49
    topInput d.position (3+d.route.toNat-k) ((d.owner>>>k)^^^1)

theorem chain_input_read (z:Guards) (g:Location→BitVec 256) (p:Position) (tag stride:Nat) (start:Input) (n:Nat) :
    (chainInput p tag stride start n).read z g=chainHead g (flat p) tag stride (start.read z g) n :=by cases n <;>rfl

theorem input_read (z:Guards) (g:Location→BitVec 256) (d:Decoded) (i:Nat) :
    (openingInput d i).read z g=openingLabel z g d i :=by
  unfold openingInput openingLabel
  split
  · dsimp only
    split
    · exact chain_input_read .. 
    · exact chain_input_read ..
  · dsimp only
    unfold topInput outerInput
    split <;>rfl
#print axioms input_read
end ShrincsGolfCandidate.Caps2833.Security.PublicPlant.ForestRecipe
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.PublicPlant.ForestRecipe
open Forest F5Caps2833.Address
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 8192

/-- All tag-20 sites plus the sixteen possible bottom inputs (whole row-zero roots). -/
def topSite (a:Location):Bool:= decide (a.1.toNat%256=20 ∨ (a.1.toNat%4096=16 ∧ a.1.toNat<65536))
def Input.topSite : Input→Bool
  | .oracle _ a=>ForestRecipe.topSite a
  | _=>false

theorem top_tag (p:Position) (l i:Nat) (m:Bool) : (outputFrom p (outerTag l i) m).topSite=true :=by
  simp only [outputFrom,Input.topSite,topSite,headerSite,BitVec.toNat_ofNat,decide_eq_true_eq,outerTag]
  left;omega

theorem root_tag (p:Position) (i:Nat) (hi:i<16) : (outputFrom p (mergeTag 0 i 0 0)).topSite=true :=by
  simp only [outputFrom,Input.topSite,topSite,headerSite,BitVec.toNat_ofNat,decide_eq_true_eq,mergeTag]
  right;constructor <;>omega

theorem outer_visible (p:Position) (l i:Nat) (hl:l<3+(canonical p).route.toNat) (hi:i<2^l) :
    (outputFrom p (outerNode p l i).tag true).topSite=true ∧
    (outerNode p l i).x.topSite=true ∧ (outerNode p l i).y.topSite=true :=by
  have hl3:l≤3:=by
    have dh:(canonical p).route.toNat≤1:=by cases (canonical p).route <;>decide
    omega
  have exp:2^l≤8:=Nat.pow_le_pow_right (by decide) hl3
  have child (k:Nat) (hk:k<16) :
      (if l+1=3+(canonical p).route.toNat then outputFrom p (mergeTag 0 k 0 0) else outputFrom p (outerTag (l+1) k) true).topSite=true:=by
    split
    · exact root_tag p k hk
    · exact top_tag p (l+1) k true
  exact ⟨top_tag p l i true,child (2*i) (by omega),child (2*i+1) (by omega)⟩

private theorem not_kind (p:Position) (n k:Nat) (m:Bool) (kind:n%256=k) (a:k≠16) (b:k≠20) :
    (outputFrom p n m).topSite=false :=by
  simp only [outputFrom,Input.topSite,topSite,headerSite,BitVec.toNat_ofNat,decide_eq_false_iff_not]
  omega

theorem guard_secure (d:Decoded) (r:Fin 12) : (guardInput d r).topSite=false :=by
  unfold guardInput
  dsimp only
  cases cap d.position r (rowDepth r)-d.digits r (rowDepth r) with
  | zero=>rfl
  | succ k=>
    apply not_kind _ _ 4 _ _ (by decide) (by decide)
    unfold guardTag;omega

theorem sibling_secure (d:Decoded) (r:Fin 12) (n:Nat) (hn:n<rowDepth r) (ho:ownerAt d r<256)
    (leaf:d.leaves r<2^rowDepth r) : (siblingInput d r n).topSite=false :=by
  let c:=rowDepth r-(n+1)
  let i:=(d.leaves r>>>n)^^^1
  let o:=ownerAt d r
  change (chainInput d.position (chainTag r o c i 0) 28 (treeInput d.position r o n i) (cap d.position r c-d.digits r c)).topSite=false
  cases cap d.position r c-d.digits r c with
  | succ k=>
    apply not_kind _ _ 12 _ _ (by decide) (by decide)
    unfold chainTag;omega
  | zero=>
    change (treeInput d.position r o n i).topSite=false
    unfold treeInput
    split
    · apply not_kind _ _ 8 _ _ (by decide) (by decide)
      unfold leafTag;omega
    · have hpos:0<rowDepth r-n:=by omega
      have depth:=depth_le_four r
      have ord:rowDepth r-n<4:=by omega
      have num:i<16:=lt_of_lt_of_le (side_bound r _ _ leaf hn) (Nat.pow_le_pow_right (by decide) (by omega : rowDepth r-n≤4))
      have known:=merge_parts r o (rowDepth r-n) i r.isLt ho ord num
      simp only [outputFrom,Input.topSite,topSite,headerSite,BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt known.1,decide_eq_false_iff_not,known.2.1]
      unfold mergeTag
      omega

theorem cuts_hidden (d:Decoded) (x:_root_.BitVec 256) (hit:decode x=some d) (i:Fin 49) :
    (openingInput d i).topSite=false :=by
  have limits:=decoded_limits _ _ hit
  let r:=rowFor i
  have pos:d.route=(canonical d.position).route:=decoded_route _ _ hit
  have own:=owner_path d limits.1 limits.2.1 r
  have hb:ownerAt d r<256:=lt_of_lt_of_le own (by simpa only[nOwners,pos] using owner_le_256 d.position r)
  simp only [openingInput,if_pos i.isLt]
  split
  · exact guard_secure ..
  · apply sibling_secure _ _ _ _ hb (limits.2.1 r)
    have h:0<rowDepth r:=by unfold rowDepth;split <;>decide
    change rowDepth r - 1 - (i.val-(offset r+(guarded r).toNat)) < rowDepth r
    omega
#print axioms outer_visible
#print axioms cuts_hidden
end ShrincsGolfCandidate.Caps2833.Security.PublicPlant.ForestRecipe
end
