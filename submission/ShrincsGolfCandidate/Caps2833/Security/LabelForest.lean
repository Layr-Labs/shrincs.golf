import ShrincsGolfCandidate.Caps2833.Signer.ForestEval

set_option Elab.async false
namespace ShrincsGolfCandidate.Caps2833.Security.Labelled
open ShrincsGolf OracleComp OracleSpec Signer Forest Forest.Evaluation
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
noncomputable section

abbrev Guards := Decoded→Fin 12→Array Nat

def row (guards:Guards) (d:Decoded) (s:Array Nat×Saved) (r:Fin 12) : OracleComp HashSpec (Array Nat×Saved) := do
   (List.range (nOwners d r)).foldlM (fun (acc:Array Nat×Saved) ow=>do
      let (z,opened) ← treeM ask d r ow s.1 (guards d r) (rowDepth r) 0
      pure (acc.1.push z,opened++acc.2)) (#[],s.2)

private theorem id_bind {A B:Type} (x:Id A) (f:A→Id B) : (x >>= f)=f x:=rfl
private theorem id_pure {A:Type} (x:A) : (pure x:Id A)=x:=rfl

theorem row_eq (h:Hash) (sk:SecretKey) (guards:Guards) (d:Decoded) (s:Array Nat×Saved) (r:Fin 12)
   (atGuard:guards d r=guardTape (m:=Id) h sk d r) :
   evalWithAnswerFn h (row guards d s r)=signRow (m:=Id) h sk d s r := by
   simp only [row,signRow,id_bind,eval_fold,id_fold,evalWithAnswerFn_bind,evalWithAnswerFn_pure,id_pure,
     atGuard,eval_tree]

def forest (seed:BitVec 256) (guards:Guards) (msg:Message) : OracleComp HashSpec (Option Signed) := do
  let some (salt,n,d) ← seekSalt ask msg (initialSalt seed) 0 (2^25)
    | return none
  let (rowData,inner) ← (List.finRange 12).reverse.foldlM (row guards d) (#[],[])
  let (root,all) ← topBuild ask d 0 rowData inner (3+d.route.toNat)
  let opening := fun (i:Fin (52+d.route.toNat)) =>
    ((all.find? (fun p=>p.1=i.val)).map Prod.snd).getD 0
  return some ⟨d,salt,root,opening,n⟩

theorem forest_eq (h:Hash) (sk:SecretKey) (guards:Guards) (msg:Message)
     (atGuard:∀d r,guards d r=guardTape (m:=Id) h sk d r) :
   evalWithAnswerFn h (forest (h (seedQuery sk msg)) guards msg)=sign h sk msg := by
   simp only [forest,sign,signWith,evalWithAnswerFn_bind,id_bind,eval_seek]
   cases seekSalt (m:=Id) h msg (initialSalt (h (seedQuery sk msg))) 0 (2^25) with
   | none=>rfl
   | some a=>
      rcases a with ⟨salt,n,d⟩
      simp only [evalWithAnswerFn_bind,id_bind,eval_fold,id_fold,
         row_eq h sk guards d _ _ (atGuard d _),eval_top,evalWithAnswerFn_pure,id_pure]

#print axioms forest_eq
end
end ShrincsGolfCandidate.Caps2833.Security.Labelled
