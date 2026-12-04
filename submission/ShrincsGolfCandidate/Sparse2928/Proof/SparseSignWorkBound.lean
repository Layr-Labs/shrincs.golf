import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignWorkDirect
open Sparse2928.Digits
namespace ShrincsGolfCandidate.Sparse2928.SignCost
open ShrincsGolf OracleComp V3.Requests PublicVerify PublicSign QueryCost KeygenCost
set_option maxHeartbeats 600000
set_option maxRecDepth 12000

theorem fold_bound {α β : Type} (w : Query→Nat) (h : Hash) (f : α→β→M α) (rate : β→Nat)
    (xs : List β) (initial : α)
    (le : ∀ left a right,xs=left++a::right→
      cost w h (f (evalWithAnswerFn h (left.foldlM f initial)) a)≤rate a) :
    cost w h (xs.foldlM f initial)≤(xs.map rate).sum := by
  induction xs generalizing initial with
  | nil => exact Nat.le_refl 0
  | cons a xs ih =>
    change cost w h (f initial a >>= fun current=>xs.foldlM f current)≤rate a+(xs.map rate).sum
    rw [bind_cost]
    apply Nat.add_le_add (le [] a xs rfl)
    apply ih
    intro left b right e
    have proof:=le (a::left) b right (by simp only [List.cons_append];rw [e])
    simpa only [List.foldlM_cons,evalWithAnswerFn_bind] using proof

noncomputable def ftsRun (h : Hash) (sk : SecretKey) (m : Message) := evalWithAnswerFn h
  (search (_root_.Sparse2928.ftsFor h sk m).query SampleTape.decode (_root_.Sparse2928.trialCount none) 0)

noncomputable def firstAcc (h : Hash) (sk : SecretKey) (t : SampleTape.Fields) : Option Acc :=
  let (root,opening):=evalWithAnswerFn h (forestSign sk t)
  some ⟨root,opening,fun _ => 0⟩

/-- Only the roots of reached, successful prefixes are needed to charge hash-dependent searches. -/
structure RootsAgree (roots : _root_.Sparse2928.Roots) (h : Hash) (sk : SecretKey) (m : Message) : Prop where
  position (c : Nat) (t : SampleTape.Fields) (found : ftsRun h sk m=some (c,t)) :
    t.1=_root_.Sparse2928.ftsTree (_root_.Sparse2928.ftsFor h sk m) h
  before_layer (c : Nat) (t : SampleTape.Fields) (found : ftsRun h sk m=some (c,t))
    (left : List (Fin 4)) (l : Fin 4) (right : List (Fin 4)) (split : List.finRange 4=left++l::right)
    (acc : Acc) (reached : evalWithAnswerFn h (left.foldlM (step sk t.1) (firstAcc h sk t))=some acc) :
    flatten acc.current=roots (_root_.Sparse2928.residual h) sk l (_root_.Sparse2928.layerIndex l t.1)

theorem upper_bound (roots : _root_.Sparse2928.Roots) (h : Hash) (sk : SecretKey)
    (pos : Position) (l : Fin 4) (acc : Acc)
    (matched : flatten acc.current=roots (_root_.Sparse2928.residual h) sk l (_root_.Sparse2928.layerIndex l pos)) :
    cost (weight true) h (upperSign sk pos l acc) ≤
      (_root_.Sparse2928.wotsFor roots h sk l (_root_.Sparse2928.layerIndex l pos)).steps h+
      _root_.Sparse2928.Cost.tree l := by
  unfold upperSign;dsimp only
  rw [bind_cost,upper_trials]
  apply Nat.add_le_add
  · rw [matched];exact Nat.le_refl _
  · split
    next => rw [bind_cost, exact_cost h (tree_blocks _ _ _ _ _)];simp only [pure_cost,Nat.add_zero,le_refl]
    next => exact Nat.zero_le _

theorem sign_cost_le (roots : _root_.Sparse2928.Roots) (h : Hash) (sk : SecretKey) (m : Message)
    (agree : RootsAgree roots h sk m) :
    cost (weight true) h (sign sk m)≤_root_.Sparse2928.signWork roots h sk m := by
  let f:=_root_.Sparse2928.ftsFor h sk m
  let position:=_root_.Sparse2928.ftsTree f h
  let word:=fun l=> (_root_.Sparse2928.wotsFor roots h sk l (_root_.Sparse2928.layerIndex l position)).steps h
  let allowance:=fun l=>word l+_root_.Sparse2928.Cost.tree l
  have budget : _root_.Sparse2928.signWork roots h sk m = 1+(f.steps h+(818431+((List.finRange 4).map allowance).sum)) := by
    unfold _root_.Sparse2928.signWork
    change 3372028+(f.steps h+∑ l,word l)=_
    rw [← Fin.sum_univ_def]
    unfold allowance;rw [Finset.sum_add_distrib]
    have trees : (∑ l : Fin 4, _root_.Sparse2928.Cost.tree l)=2553596 := by decide +kernel
    omega
  rw [budget,sign,map_eq_bind_pure_comp,bind_cost,Function.comp_apply,pure_cost,Nat.add_zero]
  unfold signDecoded
  rw [bind_cost,query_cost]
  apply Nat.add_le_add_left
  change cost (weight true) h ((search f.query SampleTape.decode (_root_.Sparse2928.trialCount none) 0) >>= _)≤_
  rw [bind_cost,fts_trials]
  apply Nat.add_le_add_left
  have firstEq : evalWithAnswerFn h (search f.query SampleTape.decode (_root_.Sparse2928.trialCount none) 0)=ftsRun h sk m := rfl
  rw [firstEq]
  cases found : ftsRun h sk m with
  | none => exact Nat.zero_le _
  | some z =>
    rcases z with ⟨c,t⟩
    rw [bind_cost,exact_cost h (forest_exact true sk t)]
    apply Nat.add_le_add_left
    rcases e : evalWithAnswerFn h (forestSign sk t) with ⟨bottom,opens⟩
    dsimp only
    rw [bind_cost,pure_cost,Nat.add_zero]
    apply fold_bound
    intro left l right split
    cases reached : evalWithAnswerFn h (left.foldlM (step sk t.1) (some ⟨bottom,opens,fun _=>0⟩)) with
    | none => exact Nat.zero_le _
    | some acc =>
      have chk : evalWithAnswerFn h (left.foldlM (step sk t.1) (firstAcc h sk t))=some acc := by
        simpa only [firstAcc,e] using reached
      have bound:=upper_bound roots h sk t.1 l acc (agree.before_layer c t found left l right split acc chk)
      unfold allowance word
      have pos : t.1=position := agree.position c t found
      rw [← pos]
      exact bound

end ShrincsGolfCandidate.Sparse2928.SignCost
#print axioms ShrincsGolfCandidate.Sparse2928.SignCost.sign_cost_le
