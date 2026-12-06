import ShrincsGolfCandidate.F139_2846.Machine.SignTreeIdeal

namespace ShrincsGolfCandidate.F139_2846.Machine.SignWotsPrefixes

open ShrincsGolf OracleComp BigOperators
open ShrincsGolfCandidate.F139_2846.Requests
open ShrincsGolfCandidate.F139_2846.Digits
open ShrincsGolfCandidate.F139_2846.Spec
open ShrincsGolfCandidate.F139_2846.Machine.Base

private def collect (l : Fin 4) (lf : Nat) (tree : BitVec 64) (full : Bool)
    (digs : Fin (htL l) → Nat) (seed : Fin (htL l) → NodeC) :
    (n i : Nat) → i + n ≤ htL l → OracleComp HashSpec (Fin n → NodeC × NodeC)
  | 0, _, _ => pure Fin.elim0
  | n + 1, i, hi => do
    let j : Fin (htL l) := ⟨i, by omega⟩
    let stop := htW l - 1 - digs j
    let partialNode ← VerifyHtIdeal.chain l lf i tree 0 (seed j) stop
    let endpoint ← VerifyHtIdeal.chain l lf i tree stop partialNode (if full then digs j else 0)
    let rest ← collect l lf tree full digs seed n (i + 1) (by omega)
    return Fin.cons (partialNode, endpoint) rest

private theorem eval_collect (h : Hash) (l : Fin 4) (lf : Nat) (tree : BitVec 64)
    (full : Bool) (digs : Fin (htL l) → Nat) (seed : Fin (htL l) → NodeC)
    (hd : ∀ i, digs i < htW l) (n i : Nat) (hi : i + n ≤ htL l) (k : Fin n) :
    let j : Fin (htL l) := ⟨i + k.val, by have := k.isLt; omega⟩
    let stop := htW l - 1 - digs j
    evalWithAnswerFn h (collect l lf tree full digs seed n i hi) k =
      (wotsChainF h l lf j.val tree 0 (seed j) stop,
        wotsChainF h l lf j.val tree 0 (seed j) (if full then htW l - 1 else stop)) := by
  induction n generalizing i with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    refine Fin.cases ?_ (fun k => ?_) k
    · simp only [collect, evalWithAnswerFn_bind, evalWithAnswerFn_pure, Fin.cons_zero,
        VerifyHtIdeal.eval_chain, Fin.val_zero, Nat.add_zero]
      let j : Fin (htL l) := ⟨i, by omega⟩
      let stop := htW l - 1 - digs j
      have he := wotsChainF_add h l lf i tree 0 (seed j) stop (if full then digs j else 0)
      rw [Nat.zero_add] at he
      refine Prod.ext rfl (he.trans ?_)
      have hh := hd j
      have hlen : stop + (if full then digs j else 0) = (if full then htW l - 1 else stop) := by
        cases full <;> simp [stop] <;> omega
      exact congrArg (wotsChainF h l lf i tree 0 (seed j)) hlen
    · simp only [collect, evalWithAnswerFn_bind, evalWithAnswerFn_pure, Fin.cons_succ, ih, Fin.val_succ]
      simp only [Nat.add_assoc, Nat.add_comm 1]

private theorem collect_cost (h : Hash) (l : Fin 4) (lf : Nat) (tree : BitVec 64) (full : Bool)
    (digs : Fin (htL l) → Nat) (seed : Fin (htL l) → NodeC)
    (n i : Nat) (hi : i + n ≤ htL l) :
    let count := ∑ k : Fin n, let d := digs ⟨i + k.val, by have := k.isLt; omega⟩
      (htW l - 1 - d) + (if full then d else 0)
    qBlocks h (collect l lf tree full digs seed n i hi) = count ∧
      Spec.hashCalls h (collect l lf tree full digs seed n i hi) = count := by
  induction n generalizing i with
  | zero => simp [collect]
  | succ n ih =>
    simp only [collect, qBlocks_bind, Base.hashCalls_bind, VerifyHtIdeal.chain_cost, ih, qBlocks_pure,
      Base.hashCalls_pure, Nat.add_zero, Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ]
    simp [Nat.add_comm 1, Nat.add_assoc]

/-- Collect the signed prefix of each chain and, for layers 0–2, its endpoint.
    At layer 3 the cached tree supplies the authentication path and the
    selected leaf only needs prefixes. -/
def chains (seed : Node) (l : Fin 4) (lf : Nat) (tree : BitVec 64)
    (r : Fin (layerCount l)) (full : Bool) : OracleComp HashSpec (Fin (htL l) → NodeC × NodeC) := do
  let seeds ← WotsSeedIdeal.seeds seed l lf tree
  collect l lf tree full (unrankWots l r) seeds (htL l) 0 (by omega)

theorem eval_chains (h : Hash) (seed : Node) (l : Fin 4) (lf : Nat) (tree : BitVec 64)
    (r : Fin (layerCount l)) (full : Bool) (i : Fin (htL l)) :
    let stop := htW l - 1 - unrankWots l r i
    evalWithAnswerFn h (chains seed l lf tree r full) i =
      (wotsChainF h l lf i.val tree 0 (wotsSeedF h seed l tree lf i.val) stop,
        wotsChainF h l lf i.val tree 0 (wotsSeedF h seed l tree lf i.val)
          (if full then htW l - 1 else stop)) := by
  simp only [chains, evalWithAnswerFn_bind]
  simpa only [Nat.zero_add, WotsSeedIdeal.eval_seeds, Fin.eta] using
    eval_collect h l lf tree full (unrankWots l r) (evalWithAnswerFn h (WotsSeedIdeal.seeds seed l lf tree))
      (unrankWots_lt l r) (htL l) 0 (by omega) i

private theorem count (l : Fin 4) (r : Fin (layerCount l)) (full : Bool) :
    (∑ i : Fin (htL l), ((htW l - 1 - unrankWots l r i) + (if full then unrankWots l r i else 0))) =
      if full then htL l * (htW l - 1) else htSignChains l := by
  have he (i : Fin (htL l)) :
      htW l - 1 - unrankWots l r i + unrankWots l r i = htW l - 1 := by
    have := unrankWots_lt l r i
    omega
  have hs : (∑ i : Fin (htL l), (htW l - 1 - unrankWots l r i)) + htTargetSum l =
      htL l * (htW l - 1) := by
    rw [← unrankWots_sum l r, ← Finset.sum_add_distrib]
    simp [he]
  cases full
  · simp only [Bool.false_eq_true, if_false, Nat.add_zero, htSignChains]
    omega
  · simp [he]

/-- Chain queries cost one block, with a fixed total determined by the
    rank's fixed digit sum. The seed extensions are included. -/
theorem chains_cost (h : Hash) (seed : Node) (l : Fin 4) (lf : Nat) (tree : BitVec 64)
    (r : Fin (layerCount l)) (full : Bool) :
    let bill := (htL l + 1) / 2 + 1 + (if full then htL l * (htW l - 1) else htSignChains l)
    qBlocks h (chains seed l lf tree r full) = bill ∧
      Spec.hashCalls h (chains seed l lf tree r full) = bill := by
  simp only [chains, qBlocks_bind, Base.hashCalls_bind, WotsSeedIdeal.seeds_cost, collect_cost,
    Nat.zero_add, Fin.eta, count, and_self]

/-- With the top authentication path already cached, its selected leaf
    recomputes 885 one-block queries to obtain the WOTS signature. -/
theorem top_prefix_cost (h : Hash) (seed : Node) (lf : Nat) (tree : BitVec 64)
    (r : Fin (layerCount 3)) :
    qBlocks h (chains seed 3 lf tree r false) = 885 ∧
      Spec.hashCalls h (chains seed 3 lf tree r false) = 885 := by
  have hc := chains_cost h seed 3 lf tree r false
  change _ = 885 ∧ _ = 885 at hc
  exact hc

private theorem chain_bounded (l : Fin 4) (lf ch : Nat) (ta : BitVec 64)
    (start : Nat) (node : NodeC) (n : Nat) :
    AllQueriesBounded (VerifyHtIdeal.chain l lf ch ta start node n) := by
  induction n generalizing start node with
  | zero => trivial
  | succ n ih =>
    exact allQueriesBounded_bind ⟨show (0 : Nat) < 6 from by decide, fun _ => trivial⟩
      fun _ => ih _ _

private theorem collect_bounded (l : Fin 4) (lf : Nat) (tree : BitVec 64) (full : Bool)
    (digs : Fin (htL l) → Nat) (seed : Fin (htL l) → NodeC)
    (n i : Nat) (hi : i + n ≤ htL l) : AllQueriesBounded (collect l lf tree full digs seed n i hi) := by
  induction n generalizing i with
  | zero => trivial
  | succ n ih =>
    exact allQueriesBounded_bind (chain_bounded l lf i tree _ _ _) fun partialNode =>
      allQueriesBounded_bind (chain_bounded l lf i tree _ partialNode _) fun _ =>
        allQueriesBounded_bind (ih _ _) fun _ => trivial

theorem chains_bounded (seed : Node) (l : Fin 4) (lf : Nat) (tree : BitVec 64)
    (r : Fin (layerCount l)) (full : Bool) :
    AllQueriesBounded (chains seed l lf tree r full) :=
  allQueriesBounded_bind (WotsSeedIdeal.seeds_bounded seed l lf tree) fun seeds =>
    collect_bounded l lf tree full (unrankWots l r) seeds _ _ _

end ShrincsGolfCandidate.F139_2846.Machine.SignWotsPrefixes
