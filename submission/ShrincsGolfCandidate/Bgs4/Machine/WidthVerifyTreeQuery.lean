import ShrincsGolfCandidate.Bgs4.Machine.WidthGateRun
import ShrincsGolfCandidate.Bgs4.Machine.WidthLiftRun
namespace ShrincsGolfCandidate.Bgs4.Machine.WidthVerifyTree
open ShrincsGolf OracleComp OracleSpec Security.Circuit Scheme Wire Budgets
open private div_pow_lt from ShrincsGolfCandidate.Bgs4.Security.Circuit

private def Compatible (q : Query) := ∀ a, WidthProject.answer q a=WidthAction.reply WidthProjected.wots q a

private theorem chain (l : Fin D_LAYERS) (t : Fin (2^htTreeBits l)) (k : Fin (2^htHeight l)) (i : Fin (htL l)) :
    ∀ n j (nd : Node), j+n≤htW l-1 → OnlyQueries Compatible (chainM l t k i j n nd) := by
  intro n
  induction n with
  | zero => intro;intros;trivial
  | succ n ih =>
    intro j nd lim
    apply onlyQueries_bind (onlyQueries_hQuery _ _ |>.2 ?_) (fun a => ih (j+1) _ (by omega))
    let site : Site := .htF l t k i ⟨j,by omega⟩
    exact WidthHooks.answer_frame _ (frame_siteQuery site [nd] rfl)

private theorem auth (l : Fin D_LAYERS) (t : Fin (2^htTreeBits l)) :
    ∀ (xs : List Node) (j i : Nat) (cur : Node), j+xs.length ≤ htHeight l → i < 2^(htHeight l-j) →
    OnlyQueries Compatible (authClimbM l t j i xs cur) := by
  intro xs
  induction xs with
  | nil => intros;trivial
  | cons sib xs ih =>
    intro j i cur lim idx
    simp only [List.length_cons] at lim
    have idx' : i/2 < 2^(htHeight l-(j+1)) := by
      have h := div_pow_lt idx (by omega : 1≤htHeight l-j)
      simpa only [Nat.pow_one,show htHeight l-j-1=htHeight l-(j+1) by omega] using h
    let site : Site := .htH l t ⟨j,by omega⟩ ⟨i/2,by rwa [show htHeight l-1-j=htHeight l-(j+1) by omega]⟩
    let left := if i%2=0 then cur else sib
    let right := if i%2=0 then sib else cur
    apply onlyQueries_bind (onlyQueries_hQuery _ _ |>.2 ?_) (fun a => ih (j+1) (i/2) _ (by omega) idx')
    exact WidthHooks.answer_frame _ (frame_siteQuery site [left,right] rfl)

private theorem chains {α : Type} (l : Fin D_LAYERS) (t : Fin (2^htTreeBits l)) (k : Fin (2^htHeight l))
    (vf : Nat → Nat) (hv : ∀ i<htL l,vf i≤htW l-1) (f : List Node → OracleComp HashSpec α)
    (ok : ∀ xs : List Node,xs.length=htL l → OnlyQueries Compatible (f xs)) :
    ∀ (cs : List Node) i (acc : List Node), i+cs.length=htL l → acc.length=i →
    OnlyQueries Compatible (verifyTreeM.goChains l t k vf (htW l-1) i cs acc >>= f) := by
  intro cs
  induction cs with
  | nil =>
    intro i acc n m
    simp only [verifyTreeM.goChains,pure_bind]
    apply ok
    simp_all
  | cons c cs ih =>
    intro i acc n m
    simp only [List.length_cons] at n
    have lt : i<htL l := by omega
    have h := hv i lt
    rw [verifyTreeM.goChains,bind_assoc]
    exact onlyQueries_bind (chain l t k ⟨i,lt⟩ _ _ _ (by omega)) (fun e => ih (i+1) (e::acc) (by omega) (by simp [m]))

theorem trans_tree (l : Fin D_LAYERS) (t : Fin (2^htTreeBits l)) (k : Fin (2^htHeight l))
    (vf : Nat → Nat) (cs xs : List Node) (hv : ∀ i<htL l,vf i≤htW l-1)
    (cl : cs.length=htL l) (al : xs.length=htHeight l) :
    WidthLift.trans (verifyTreeM l t k (htHeight l) vf cs xs)=
    WidthProjected.run (verifyTreeM l t k (htHeight l) vf cs xs) := by
  apply WidthLift.trans_typed
  unfold verifyTreeM
  apply chains l t k vf hv _ _ cs 0 [] (by simpa using cl) rfl
  intro es len
  apply onlyQueries_bind (onlyQueries_hQuery _ _ |>.2 ?_) (fun a => auth l t xs 0 k _ (by omega) (by simpa using k.isLt))
  let site : Site := .htLeaf l t k
  exact WidthHooks.answer_frame _ (frame_siteQuery site es (by simp [site,len]))
#print axioms trans_tree
end ShrincsGolfCandidate.Bgs4.Machine.WidthVerifyTree
