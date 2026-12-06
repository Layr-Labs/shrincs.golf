import ShrincsGolfCandidate.Caps2833.Forest.Decode
import ShrincsGolfCandidate.Caps2833.Signer.Ordered

set_option Elab.async false

noncomputable section
namespace ShrincsGolfCandidate.Caps2833.Forest.Evaluation
open ShrincsGolf OracleComp OracleSpec Signer
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
private theorem id_bind {α β : Type} (x : Id α) (f : α → Id β) : (x >>= f) = f x := rfl
private theorem id_pure {α : Type} (x : α) : (pure x : Id α) = x := rfl

theorem eval_fold {α β : Type} (h : Hash) (xs : List α) (f : β → α → OracleComp HashSpec β) (z : β) :
    evalWithAnswerFn h (xs.foldlM f z) = xs.foldl (fun a b => evalWithAnswerFn h (f a b)) z := by
  induction xs generalizing z with
  | nil => rfl
  | cons a xs ih => simp only [List.foldlM_cons,List.foldl_cons,evalWithAnswerFn_bind,ih]

theorem id_fold {α β : Type} (xs : List α) (f : β → α → Id β) (z : β) :
    xs.foldlM f z = xs.foldl f z := by
  induction xs generalizing z with
  | nil=>rfl
  | cons a xs ih=>simp only [List.foldlM_cons,List.foldl_cons,id_bind,ih]

private theorem eval_ite {α : Type} (h : Hash) (p : Prop) [Decidable p] (x y : OracleComp HashSpec α) :
    evalWithAnswerFn h (if p then x else y) = if p then evalWithAnswerFn h x else evalWithAnswerFn h y := by
  split <;> rfl

theorem eval_chain (h : Hash) (pos tag shift start node n : Nat) :
    evalWithAnswerFn h (chainM ask pos tag shift start node n)=chainM (m:=Id) h pos tag shift start node n := by
  induction n generalizing start node with
  | zero=>rfl
  | succ n ih=>simp only [chainM,evalWithAnswerFn_bind,eval_ask,id_bind,ih]

theorem eval_row (h : Hash) (d : Decoded) (o : Nat→Nat) (cur : Nat) (r : Fin 12) :
    evalWithAnswerFn h (rowM ask d o cur r)=rowM (m:=Id) h d o cur r := by
  simp only [rowM,evalWithAnswerFn_bind,eval_ask,id_bind,eval_ite,eval_chain,evalWithAnswerFn_pure,id_pure,
    eval_fold,id_fold]

theorem eval_finish (h : Hash) (d : Decoded) (o : Nat→Nat) (j limit cur n : Nat) :
    evalWithAnswerFn h (finishM ask d o j limit cur n)=finishM (m:=Id) h d o j limit cur n := by
  induction n generalizing j cur with
  | zero=>rfl
  | succ n ih=>simp only [finishM,evalWithAnswerFn_bind,eval_ask,id_bind,eval_ite,evalWithAnswerFn_pure,id_pure,ih]

theorem verify_eval (h : Hash) (d : Decoded) (o : Fin (52+d.route.toNat)→Nat) :
    evalWithAnswerFn h (verifyM d o)=verify h d o := by
  simp only [verifyM,verify,verifyWith,evalWithAnswerFn_bind,eval_fold,id_fold,id_bind,eval_row,eval_finish]

theorem eval_guard (h : Hash) (sk : SecretKey) (d : Decoded) (r : Fin 12) :
    evalWithAnswerFn h (guardTape ask sk d r)=guardTape (m:=Id) h sk d r := by
  simp only [guardTape,eval_ite,evalWithAnswerFn_bind,id_bind,evalWithAnswerFn_pure,id_pure,eval_fold,id_fold,eval_ask]

theorem eval_open (h : Hash) (pos tag shift n node : Nat) (save : Option (Nat×Nat)) :
    evalWithAnswerFn h (chainOpen ask pos tag shift n node save) =
      chainOpen (m:=Id) h pos tag shift n node save := by
  cases save with
  | none=>simp only [chainOpen,evalWithAnswerFn_bind,id_bind,evalWithAnswerFn_pure,id_pure,eval_chain]
  | some p=>rcases p with ⟨a,b⟩;simp only [chainOpen,evalWithAnswerFn_bind,id_bind,evalWithAnswerFn_pure,id_pure,eval_chain]

theorem eval_tree (h : Hash) (d : Decoded) (r : Fin 12) (ow : Nat) (next guards : Array Nat)
    (n i : Nat) : evalWithAnswerFn h (treeM ask d r ow next guards n i) =
      treeM (m:=Id) h d r ow next guards n i := by
  induction n generalizing i with
  | zero=>simp only [treeM,evalWithAnswerFn_bind,id_bind,eval_ite,evalWithAnswerFn_pure,id_pure,eval_open,eval_ask]
  | succ n ih=>simp only [treeM,evalWithAnswerFn_bind,id_bind,eval_open,evalWithAnswerFn_pure,id_pure,eval_ask,ih]

theorem eval_signrow (h : Hash) (sk : SecretKey) (d : Decoded) (s : Array Nat × Saved) (r : Fin 12) :
    evalWithAnswerFn h (signRow ask sk d s r)=signRow (m:=Id) h sk d s r := by
  simp only [signRow,evalWithAnswerFn_bind,id_bind,eval_guard,eval_fold,id_fold,eval_tree,evalWithAnswerFn_pure,id_pure]

theorem eval_top (h : Hash) (d : Decoded) (j : Nat) (v : Array Nat) (saved : Saved) (n : Nat) :
    evalWithAnswerFn h (topBuild ask d j v saved n)=topBuild (m:=Id) h d j v saved n := by
  induction n generalizing j v saved with
  | zero=>rfl
  | succ n ih=>simp only [topBuild,evalWithAnswerFn_bind,id_bind,eval_ite,eval_fold,id_fold,evalWithAnswerFn_pure,id_pure,eval_ask,ih]

theorem eval_seek (h : Hash) (msg : Message) (initial j n : Nat) :
    evalWithAnswerFn h (seekSalt ask msg initial j n)=seekSalt (m:=Id) h msg initial j n := by
  induction n generalizing j with
  | zero=>rfl
  | succ n ih=>
    simp only [seekSalt,evalWithAnswerFn_bind,id_bind,eval_ask]
    cases decode (h (hmsgQuery (initial^^^j) msg)) <;> first | rfl | apply ih

theorem sign_eval (h : Hash) (sk : SecretKey) (msg : Message) :
    evalWithAnswerFn h (signM sk msg)=sign h sk msg := by
  simp only [signM,sign,signWith,evalWithAnswerFn_bind,id_bind,eval_ask,eval_seek]
  cases seekSalt (m:=Id) h msg (initialSalt (h (seedQuery sk msg))) 0 (2^25) with
  | none=>rfl
  | some p=>rcases p with ⟨salt,n,d⟩;simp only [evalWithAnswerFn_bind,id_bind,eval_fold,id_fold,eval_signrow,eval_top,evalWithAnswerFn_pure,id_pure]

#print axioms verify_eval
#print axioms sign_eval
end ShrincsGolfCandidate.Caps2833.Forest.Evaluation
