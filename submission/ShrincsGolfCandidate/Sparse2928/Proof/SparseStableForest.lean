import ShrincsGolfCandidate.Sparse2928.Proof.SparseStable

namespace ShrincsGolfCandidate.Sparse2928.PublicSign
open ShrincsGolf OracleComp V3.Requests PublicVerify
set_option maxHeartbeats 600000

theorem stable_leaf {shape} (h g : Hash) (same : SameDomain h g) (sk : SecretKey) (s : Fin 11)
    (r u : OpenRow shape) (pos : r.pos=u.pos) (who i : Nat) (next : Option Table) :
    (run h (guardedLeaf sk s r who i next)).1=(run g (guardedLeaf sk s u who i next)).1 := by
  cases next <;> simp only [run,guardedLeaf,evalWithAnswerFn_bind,evalWithAnswerFn_pure,eval_queryH,eval_expose,pos,
    same _ (domain_seed ..),stable_walk h g same,same _ (domain_step ..),same _ (domain_pair ..)]

theorem stable_guard {shape} (h g : Hash) (same : SameDomain h g) (s : Fin 11)
    (r u : OpenRow shape) (pos : r.pos=u.pos) (who : Nat) (j : Fin shape.depth) (a b : Table × List Label)
    (eq : a.1=b.1) :
    (run h (guardLevel s r who a j)).1=(run g (guardLevel s u who b j)).1 := by
  simp only [run,guardLevel,evalWithAnswerFn_bind,evalWithAnswerFn_pure,PublicKeygen.eval_gather,eval_expose,
    pos,eq,stable_walk h g same]
  apply congrArg (extend zero)
  funext i;apply stable_parent h g same

theorem fold_rel {α β γ : Type} (h g : Hash) (f : α→γ→M α) (k : β→γ→M β) (R : α→β→Prop)
    (step : ∀ a b, R a b → ∀ i,R (run h (f a i)) (run g (k b i))) (xs : List γ) (a : α) (b : β) (ok : R a b) :
    R (run h (xs.foldlM f a)) (run g (xs.foldlM k b)) := by
  induction xs generalizing a b with
  | nil => exact ok
  | cons i rest ih => simp only [run,List.foldlM_cons,evalWithAnswerFn_bind]; exact ih _ _ (step a b ok i)

theorem stable_row {shape} (h g : Hash) (same : SameDomain h g) (sk : SecretKey) (s : Fin 11)
    (r u : OpenRow shape) (pos : r.pos=u.pos) (who : Nat) (next : Option Table) :
    (run h (guardedRow sk s r who next)).1=(run g (guardedRow sk s u who next)).1 := by
  let xs:=fun i : Fin (2^shape.depth)=>run h (guardedLeaf sk s r who i.val next)
  let ys:=fun i : Fin (2^shape.depth)=>run g (guardedLeaf sk s u who i.val next)
  let a : Table × List Label:=(extend zero (fun j=>(xs j).1),[(xs r.edge).2])
  let b : Table × List Label:=(extend zero (fun j=>(ys j).1),[(ys u.edge).2])
  have eq : a.1=b.1 := congrArg (extend zero) (funext fun i=>stable_leaf h g same sk s r u pos who i.val next)
  have e:=fold_rel h g (guardLevel s r who) (guardLevel s u who) (fun x y=>x.1=y.1)
    (fun x y ee j=>stable_guard h g same s r u pos who j x y ee) (List.finRange shape.depth).reverse a b eq
  simp only [run,guardedRow,evalWithAnswerFn_bind,evalWithAnswerFn_pure,PublicKeygen.eval_gather]
  exact congrFun e 0

theorem stable_owners {shape} (h g : Hash) (same : SameDomain h g) (sk : SecretKey) (s : Fin 11)
    (r u : OpenRow shape) (pos : r.pos=u.pos) (n : Nat) (next : Option Table) :
    (run h (owners sk s r n next)).1=(run g (owners sk s u n next)).1 := by
  simp only [run,owners,evalWithAnswerFn_bind,evalWithAnswerFn_pure,PublicKeygen.eval_gather]
  exact congrArg (extend zero) (funext fun i=>stable_row h g same sk s r u pos i.val next)

theorem stable_forest (h g : Hash) (same : SameDomain h g) (sk : SecretKey) (t u : SampleTape.Fields)
    (pos : t.1=u.1) : (run h (forestSign sk t)).1=(run g (forestSign sk u)).1 := by
  let term (v : SampleTape.Fields):=owners sk (Fin.last 10) (SampleTape.terminalRow v) 256 none
  let init:=stable_owners h g same sk (Fin.last 10) (SampleTape.terminalRow t) (SampleTape.terminalRow u) pos 256 none
  have mid (x y : Table × List Label) (eq : x.1=y.1) (s : Fin 10) :
      (run h (forestMiddle sk t x s)).1=(run g (forestMiddle sk u y s)).1 := by
    simp only [run,forestMiddle,evalWithAnswerFn_bind,evalWithAnswerFn_pure,eq]
    exact stable_owners h g same sk s.castSucc (SampleTape.middleRow t s) (SampleTape.middleRow u s) pos _ _
  have all:=fold_rel h g (forestMiddle sk t) (forestMiddle sk u) (fun x y=>x.1=y.1)
    mid (List.finRange 10).reverse (run h (term t)) (run g (term u)) init
  simp only [run,forestSign,evalWithAnswerFn_bind,evalWithAnswerFn_pure,pos]
  apply stable_merkle h g same;intro i _;exact congrFun all i

end ShrincsGolfCandidate.Sparse2928.PublicSign
