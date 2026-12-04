import ShrincsGolfCandidate.BigRung.M.Main.SignLayersTree

namespace ShrincsGolfCandidate.BigRung.M.Main.Layers

open ShrincsGolf
open ShrincsGolfCandidate.BigRung.Spec

private theorem layer_h (i : Fin LAYERS) : (frozen.layer i).h = (layer i).height := by rw [frozen_layer]; rfl

private def stepProgram (srch : Prog (Option (ℕ × List ℕ)))
    (tree : List ℕ → Prog (BitVec 128 × List (BitVec 129) × List (BitVec 128)))
    (rest : BitVec 128 → Prog (Option (List Part))) : Prog (Option (List Part)) := do
  match ← srch with
  | none => pure none
  | some (n,ds) =>
    let node ← tree ds
    match ← rest node.1 with
    | none => pure none
    | some xs => pure (some ((n,node.2)::xs))

private theorem splitProgram (sk : SecretKey) (idx : ℕ) (i : Fin LAYERS) (msg : BitVec 128) (fuel : ℕ) :
    layersSign frozen sk idx i msg (fuel+1) = stepProgram (searchProg i (keyIndex idx i) msg) (treeProg sk idx i)
      (fun m => layersSign frozen sk idx (i.val+1) m fuel) := by
  rw [layersSign]; simp only [frozen_off i,layer_h i]; rfl

private theorem step_some (H : Hash) (srch tree rest) (n : ℕ) (ds : List ℕ) (h : eval H srch = some (n, ds)) :
    let tr := tree ds
    let tail := rest (eval H tr).1
    eval H (stepProgram srch tree rest) = (eval H tail).map (fun xs => (n,(eval H tr).2)::xs) ∧
    qtrace H (stepProgram srch tree rest) = qtrace H srch ++ qtrace H tr ++ qtrace H tail := by
  simp only [stepProgram,eval_bind,qtrace_bind,h]
  cases eval H (rest (eval H (tree ds)).1) <;> simp only [eval_pure,qtrace_pure,List.append_nil,List.append_assoc,
    Option.map_none,Option.map_some,and_self]

theorem spec_fail (H : Hash) (sk : SecretKey) (idx : ℕ) (i : Fin LAYERS) (msg : BitVec 128) (fuel : ℕ)
    (h : eval H (searchProg i (keyIndex idx i) msg) = none) :
    eval H (layersSign frozen sk idx i msg (fuel+1)) = none ∧
    qtrace H (layersSign frozen sk idx i msg (fuel+1)) = qtrace H (searchProg i (keyIndex idx i) msg) := by
  unfold searchProg keyIndex at h ⊢
  simp only [layersSign,eval_bind,qtrace_bind,frozen_off i,h,eval_pure,qtrace_pure,List.append_nil,and_self]

theorem spec_found (H : Hash) (sk : SecretKey) (idx : ℕ) (i : Fin LAYERS) (msg : BitVec 128) (fuel n : ℕ)
    (digits : List ℕ) (h : eval H (searchProg i (keyIndex idx i) msg) = some (n,digits)) :
    let p := layersSign frozen sk idx i msg (fuel+1)
    let tr := treeProg sk idx i digits
    let tail := layersSign frozen sk idx (i.val+1) (eval H tr).1 fuel
    eval H p = (eval H tail).map (fun xs => (n,(eval H tr).2)::xs) ∧
    qtrace H p = qtrace H (searchProg i (keyIndex idx i) msg) ++ qtrace H tr ++ qtrace H tail := by
  dsimp only; rw [splitProgram]
  exact step_some H _ _ _ n digits h

def exitMessage (H : Hash) (sk : SecretKey) (start : ℕ) (msg : BitVec 128) :=
  if start = LAYERS then msg else eval H (keygen frozen sk)

private theorem keygen_proj (G : Gen) (H : Hash) (sk : SecretKey) :
    eval H (keygen G sk) = (eval H (otsTree (G.layer (G.d-1)) sk (G.d-1) 0 0 none)).1 := by
  unfold keygen; exact eval_bind H _ _

private theorem digits_ok (i : Fin LAYERS) (digits : List ℕ)
    (valid : ∀ j < (layer i).chains, digits.getD j 0 < (layer i).radix) : DigitsOk (frozen.layer i) digits := by
  rw [frozen_layer]; intro j hj
  simp only [ofLayer,LayerP.l,List.length_replicate] at hj
  simp only [ofLayer,LayerP.radix,List.getD_replicate (layer i).radix hj]
  have := valid j hj; omega

private theorem top_root (H : Hash) (sk : SecretKey) {idx : ℕ} (bound : idx < 2^HYPERTREE_BITS) (i : Fin LAYERS)
    (digits : List ℕ) (valid : ∀ j < (layer i).chains, digits.getD j 0 < (layer i).radix) (last : i.val+1=LAYERS) :
    (eval H (treeProg sk idx i digits)).1 = eval H (keygen frozen sk) := by
  have top : i.val = frozen.d-1 := by rw [frozen_d]; omega
  have factor := (by decide : ∀ j : Fin LAYERS, j.val+1 = LAYERS → HYPERTREE_BITS - offset j - (layer j).height = 0) i last
  have tau := tau_lt bound i; rw [factor,pow_zero] at tau
  have args : (i.val,treeNo (keyIndex idx i) i) = (frozen.d-1,0) := Prod.ext top (by omega)
  exact (otsTree_fst H _ sk i _ _ digits (digits_ok i digits valid)).trans
    ((congrArg (fun p : ℕ × ℕ => (eval H (otsTree (frozen.layer p.1) sk p.1 p.2 0 none)).1) args).trans
      (keygen_proj frozen H sk).symm)

theorem exitMessage_next (H : Hash) (sk : SecretKey) {idx : ℕ} (bound : idx < 2^HYPERTREE_BITS) (i : Fin LAYERS)
    (msg : BitVec 128) (digits : List ℕ) (valid : ∀ j < (layer i).chains, digits.getD j 0 < (layer i).radix) :
    exitMessage H sk (i.val+1) (eval H (treeProg sk idx i digits)).1 = exitMessage H sk i.val msg := by
  by_cases last : i.val+1 = LAYERS
  · exact (if_pos last).trans ((top_root H sk bound i digits valid last).trans (if_neg (Nat.ne_of_lt i.isLt)).symm)
  · exact (if_neg last).trans (if_neg (Nat.ne_of_lt i.isLt)).symm

end ShrincsGolfCandidate.BigRung.M.Main.Layers

#print axioms ShrincsGolfCandidate.BigRung.M.Main.Layers.exitMessage_next
