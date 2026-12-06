import ShrincsGolfCandidate.Caps2833.Security.LabelTree
import ShrincsGolfCandidate.Caps2833.Signer.ActiveSites

set_option Elab.async false
namespace ShrincsGolfCandidate.Caps2833.Security.Labelled
open ShrincsGolf OracleComp OracleSpec Signer Logical F5Caps2833
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section

private def layerLeaves (h:Hash) (s:StartFn) (r:Bool) (l tree:Nat) :=
  List.ofFn (fun lf:Fin (leafCount r l)=>evalWithAnswerFn h (leafProgram s r l tree lf))

private theorem rawLeaf (h:Hash) (s:StartFn) (r:Bool) (l:Fin 4) (tid i:Nat) (lt:i<leafCount r l) :
  (((layerLeaves h s r l tid)[i]?).getD default).raw=leafFull h s r l tid i := by
  simp [layerLeaves,List.getElem?_ofFn,lt,leafProgram,evalWithAnswerFn_bind,eval_batch,eval_ask,evalWithAnswerFn_pure,
    List.map_ofFn,Function.comp_def,chain_last,leafFull,endpoints]

private theorem reachHere (h:Hash) (s:StartFn) (r:Bool) (l:Fin 4) (tid d i:Nat) (hd:d≤height r l) (live:Live r l d i) :
 evalWithAnswerFn h (rowsProgram r l tid (layerLeaves h s r l tid) (height r l)) d i=treeRow h s r l tid d i :=
  eval_rows h s r l tid _ (rawLeaf h s r l tid) _ (by omega) d i hd live

theorem readRoot (h:Hash) (s:StartFn) (r:Bool) (l:Fin 4) (tid:Nat) (sel:Option Nat) :
 (evalWithAnswerFn h (tree s r l tid sel)).root=treeRootWith h s r l tid := by
 cases sel <;>simp only [tree,evalWithAnswerFn_bind,eval_batch,Nat.zero_add,eval_ask,evalWithAnswerFn_pure]
 all_goals exact reachHere _ _ _ _ _ _ _ le_rfl (live_root ..)

theorem readAuth (h:Hash) (s:StartFn) (p:Position) (l:Fin 4) :
 (evalWithAnswerFn h (tree s (route p) l (treeId p l) (some (leafId p l)))).auth=authWith h s p l := by
  simp only [tree,evalWithAnswerFn_bind,eval_batch,Nat.zero_add,eval_ask,evalWithAnswerFn_pure,selected_first]
  change siblings _ (height (route p) l-firstLevel p l) (firstLevel p l)
    (if l.val=3 ∧ route p=true then leafId p l-62 else leafId p l) = _
  have ei : (if l.val=3 ∧ route p=true then leafId p l-62 else leafId p l)=pathIndex p l := by
    by_cases ht : l.val=3
    · have el : l=3 := Fin.ext ht
      subst l
      simp [pathIndex,leafId,Address.physical]
    · simp [pathIndex,ht]
  unfold authWith
  rw [ei,← selected_depth p l]
  refine siblings_congr (route p) l _ _ (reachHere h s (route p) l (treeId p l)) _ _ _ ?_ (selected_live p l)
  have := selected_depth p l
  unfold firstLevel height
  split_ifs <;> omega

private theorem cut (h:Hash) (s:StartFn) (r:Bool) (l:Fin 4) (tid lf:Nat)
 (c:Fin (params (leafRoute r l lf) l).len) (d:Nat) (hd:d≤(params (leafRoute r l lf) l).cap c) :
 ((evalWithAnswerFn h (leafProgram s r l tid lf)).paths[c.val]?).bind (fun a=>a[d]?)=
 some (HonestLayer.chain (step h l tid lf c) 0 d (s (leafRoute r l lf) l tid lf c)) := by
  simp only [leafProgram,evalWithAnswerFn_bind,eval_batch,Nat.zero_add,eval_ask,evalWithAnswerFn_pure,List.map_ofFn,
    List.getElem?_ofFn,c.isLt,dif_pos,Option.bind_some,Function.comp_def,Fin.eta,chain_path _ _ _ _ _ _ _ _ _ hd]

theorem readCut (h:Hash) (s:StartFn) (p:Position) (l:Fin 4) (c:Fin (params (route p) l).len)
 (d:Nat) (hd:d≤(params (route p) l).cap c) :
 ((evalWithAnswerFn h (tree s (route p) l (treeId p l) (some (leafId p l)))).paths[c.val]?).bind (fun a=>a[d]?)=
 some (HonestLayer.chain (step h l (treeId p l) (leafId p l) c) 0 d (s (route p) l (treeId p l) (leafId p l) c)) := by
  have hc : c.val < (params (leafRoute (route p) l (leafId p l)) l).len:=by simpa only [leafClass] using c.isLt
  have hd' : d ≤ (params (leafRoute (route p) l (leafId p l)) l).cap c:=by simpa only [leafClass] using hd
  have eq:=cut h s (route p) l (treeId p l) (leafId p l) ⟨c.val,hc⟩ d hd'
  simp only [tree,evalWithAnswerFn_bind,eval_batch,Nat.zero_add,eval_ask,evalWithAnswerFn_pure]
  simp only [List.getElem?_ofFn,selected_lf_lt p l,dif_pos,Option.getD_some]
  simpa only [leafClass] using eq

#print axioms readRoot
#print axioms readAuth
#print axioms readCut
end
end ShrincsGolfCandidate.Caps2833.Security.Labelled
