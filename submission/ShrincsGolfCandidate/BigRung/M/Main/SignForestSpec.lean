import ShrincsGolfCandidate.BigRung.M.Main.SignForestState

namespace ShrincsGolfCandidate.BigRung.M.Main.SignStart

open ShrincsGolf
open ShrincsGolfCandidate.BigRung.Spec

abbrev forestSpec (sk : SecretKey) (d : BitVec 256) :=
  forest frozen sk (fieldsOf d).idx (fieldsOf d).cs (some ((fieldsOf d).ranks.map frozen.unrankCodeword))

abbrev treeRoot (H : Hash) (sk : SecretKey) (d : BitVec 256) (j : Fin FOREST_TREES) :=
  (eval H (treeProg sk d j)).1

abbrev frootInput (H : Hash) (sk : SecretKey) (d : BitVec 256) :=
  frootQuery (BitVec.ofNat 40 (digestIndex d).toNat) (treeRoot H sk d)

abbrev treeTrace (H : Hash) (sk : SecretKey) (d : BitVec 256) :=
  (List.ofFn fun j : Fin FOREST_TREES => qtrace H (treeProg sk d j)).flatten

theorem forest_eval (H : Hash) (sk : SecretKey) (d : BitVec 256) :
    eval H (forestSpec sk d) = (T128 (H (frootInput H sk d)), List.ofFn fun j => (eval H (treeProg sk d j)).2) := by
  have lt : (digestIndex d).toNat < 2^40 := lt_trans (digestIndex d).isLt (by decide)
  unfold forestSpec forest frootInput
  simp only [eval_bind,eval_mapM,eval_ask,eval_pure]
  rw [← froot_bridge _ lt]; rfl

theorem forest_trace (H : Hash) (sk : SecretKey) (d : BitVec 256) :
    qtrace H (forestSpec sk d) = treeTrace H sk d ++ [frootInput H sk d] := by
  have lt : (digestIndex d).toNat < 2^40 := lt_trans (digestIndex d).isLt (by decide)
  unfold forestSpec forest frootInput
  simp only [qtrace_bind,qtrace_mapM,eval_mapM,qtrace_ask_bind,qtrace_pure]
  rw [← froot_bridge _ lt]; rfl

theorem forest_part (H : Hash) (sk : SecretKey) (d : BitVec 256) (j : Fin FOREST_TREES) :
    (eval H (forestSpec sk d)).2.getD j ([],[]) = (eval H (treeProg sk d j)).2 := by
  rw [forest_eval]; simp [List.getD_eq_getElem?_getD]

theorem tree_shape (H : Hash) (sk : SecretKey) (d : BitVec 256) (j : Fin FOREST_TREES) :
    (eval H (treeProg sk d j)).2.1.length = frozen.nsig ∧ (eval H (treeProg sk d j)).2.2.length = frozen.a := by
  unfold treeProg SignContracts.forestProg forestTree
  constructor
  · rw [tree_record _ _ _ _ _ (show digestChild d j < 2^frozen.a from BitVec.isLt _),if_pos rfl]
    exact frozen_childSigLength H sk _ _ _
  · simp [tree]

end ShrincsGolfCandidate.BigRung.M.Main.SignStart

#print axioms ShrincsGolfCandidate.BigRung.M.Main.SignStart.forest_eval
#print axioms ShrincsGolfCandidate.BigRung.M.Main.SignStart.forest_trace
#print axioms ShrincsGolfCandidate.BigRung.M.Main.SignStart.tree_shape
