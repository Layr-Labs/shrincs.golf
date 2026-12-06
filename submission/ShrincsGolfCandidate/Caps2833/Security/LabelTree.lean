import ShrincsGolfCandidate.Caps2833.Signer.PoolGeometry

set_option Elab.async false
namespace ShrincsGolfCandidate.Caps2833.Security.Labelled
open ShrincsGolf OracleComp OracleSpec Signer Logical
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
noncomputable section

/-- Only the separately derived private node values enter an addressed WOTS tree. -/
def tree (seeds:StartFn) (r:Bool) (l treeId:Nat) (selected:Option Nat) : OracleComp HashSpec TreeResult := do
  let leaves ← batch (leafProgram seeds r l treeId) (leafCount r l) 0
  let h:=height r l
  let rows ← rowsProgram r l treeId leaves h
  let root:=rows h 0
  match selected with
  | none => pure ⟨root,[],[]⟩
  | some lf =>
    let short := l=3 ∧ 124≤lf
    let d:=if short then 1 else 0
    let idx:=if short then lf-62 else lf
    pure ⟨root,siblings rows (h-d) d idx,((leaves[lf]?).getD default).paths⟩

private theorem leaf_eq (h:Hash) (a b:StartFn) (r:Bool) (l treeId lf:Nat)
   (eq:∀c,c < (params (leafRoute r l lf) l).len→
      a (leafRoute r l lf) l treeId lf c=b (leafRoute r l lf) l treeId lf c) :
    evalWithAnswerFn h (leafProgram a r l treeId lf)=evalWithAnswerFn h (leafProgram b r l treeId lf) := by
   simp only [leafProgram,evalWithAnswerFn_bind,eval_batch,Nat.zero_add,eval_ask,evalWithAnswerFn_pure]
   have chains (c:Fin (params (leafRoute r l lf) l).len) :
       evalWithAnswerFn h (chainProgram l treeId lf c ((params (leafRoute r l lf) l).cap c) 0
           (a (leafRoute r l lf) l treeId lf c))=
       evalWithAnswerFn h (chainProgram l treeId lf c ((params (leafRoute r l lf) l).cap c) 0
           (b (leafRoute r l lf) l treeId lf c)) := by rw [eq c c.isLt]
   rw [show (fun c:Fin (params (leafRoute r l lf) l).len=>_)=(fun c=>_) from funext chains]

theorem tree_eq (h:Hash) (sk:SecretKey) (seeds:StartFn) (r:Bool) (l:Fin 4) (tid:Nat) (sel:Option Nat)
   (eq:∀lf,lf < leafCount r l→∀c,c < (params (leafRoute r l lf) l).len→
     seeds (leafRoute r l lf) l tid lf c=start h sk (leafRoute r l lf) l tid lf c) :
   evalWithAnswerFn h (tree seeds r l tid sel)=evalWithAnswerFn h (treeProgram sk r l tid sel) := by
   have leq (i:Fin (leafCount r l)) :
       evalWithAnswerFn h (leafProgram seeds r l tid i)=
       evalWithAnswerFn h (leafProgram (startsFrom (tapeFor h sk r l tid)) r l tid i) := by
     apply leaf_eq
     intro c hc
     exact (eq i i.isLt c hc).trans (start_tape h sk r l tid i c i.isLt hc).symm
   simp only [tree,treeProgram,evalWithAnswerFn_bind,eval_batch,Nat.zero_add,eval_ask]
   rw [show (fun i:Fin (leafCount r l)=>_)=(fun i=>_) from funext leq]
   rfl

#print axioms tree_eq
end
end ShrincsGolfCandidate.Caps2833.Security.Labelled
