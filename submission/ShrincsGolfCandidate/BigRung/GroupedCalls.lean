import ShrincsGolfCandidate.BigRung.Spec.Counts
import ShrincsGolfCandidate.ShrincsSecurityFixedCosts

namespace ShrincsGolfCandidate.BigRung.GroupedCalls
open ShrincsGolf OracleComp OracleSpec
open Spec
open ShrincsSecurityFixedCosts (calls calls_bind)

set_option backward.isDefEq.respectTransparency false

private theorem count_eq (h : Hash) {α : Type} (p : Prog α) :
    calls h p = (qtrace h p).length := by
  induction p using OracleComp.inductionOn with
  | pure x => rfl
  | query_bind q f ih =>
    change 1+calls h (f (h q)) = _ 
    change _ = (qtrace h (ask q >>= f)).length
    rw [qtrace_ask_bind, List.length_cons,ih]
    omega

private theorem blocks_dom (h : Hash) {α : Type} (p : Prog α) :
    calls h p ≤ blocks h p := by
  rw [count_eq]
  unfold blocks
  induction qtrace h p with
  | nil => rfl
  | cons q qs ih =>
      simp only [List.length_cons,List.map_cons,List.sum_cons]
      have hpos : 1 ≤ q.blocks := by cases q; simp [Query.blocks]
      omega

private theorem count_mapM (h : Hash) {α β : Type} (f : α → Prog β) (xs : List α) :
    calls h (xs.mapM f) = (xs.map fun x => calls h (f x)).sum := by
  simp only [count_eq, qtrace_mapM, List.length_flatten,List.map_map]
  rfl

private theorem count_walk (h : Hash) (w c : ℕ) :
    ∀ p v n, calls h (walk w c p v n) = n := by
  intro p v n
  induction n generalizing p v with
  | zero => rfl
  | succ n ih =>
    simp only [walk,calls_bind]
    rw [ih]
    change 1+n=n+1
    omega

private theorem count_chain (h : Hash) (ws wc c : ℕ) (sk : SecretKey) (w : ℕ) :
    calls h (chain ws wc c sk w none) = 1+(w-1) := by
  unfold chain
  rw [calls_bind]
  simp only
  rw [calls_bind,count_walk]
  rfl

private def keyCalls (L : LayerP) := ((List.range L.l).map fun c => 1+(L.radix c-1)).sum + 1

private theorem count_ots (h : Hash) (L : LayerP) (sk : SecretKey) (i q : ℕ) :
    calls h (otsKey L sk i q none) = keyCalls L := by
  unfold otsKey keyCalls
  rw [calls_bind,count_mapM]
  simp only [Option.map_none, count_chain]
  rfl

theorem keygen_floor (h : Hash) (sk : SecretKey) :
    300000 ≤ calls h (Skeleton.Spec.program .keygen sk) := by
  change 300000 ≤ calls h (Spec.keygen frozen sk >>= fun pk => pure (some pk))
  rw [calls_bind]
  change 300000 ≤ calls h (Spec.keygen frozen sk)+0
  unfold Spec.keygen
  rw [calls_bind]
  unfold otsTree tree
  rw [calls_bind,count_mapM]
  let L := frozen.layer (frozen.d-1)
  have hsum : ((List.range (2^L.h)).map fun y => calls h (otsKey L sk (frozen.d-1) (0 * 2^L.h+y)
      (if y=0 then none else none))).sum = 2^L.h * keyCalls L := by simp [count_ots]
  change 300000 ≤ ((List.range (2^L.h)).map fun y => calls h (otsKey L sk (frozen.d-1) (0 * 2^L.h+y)
      (if y=0 then none else none))).sum + _ + _ + 0
  rw [hsum]
  have lower : 300000 ≤ 2^L.h * keyCalls L := by decide
  omega

theorem verify_ceiling (h : Hash) (m : Message) (pk : PublicKey) (w : Bytes 3312) :
    calls h (Skeleton.Spec.program .verify (m,pk,w)) ≤ 2185 := by
  refine (blocks_dom _ _).trans ?_
  have hv := Spec.spec_counts.verify h (m,pk,w)
  rw [Spec.traceBlocks_queryTrace] at hv
  exact hv

end ShrincsGolfCandidate.BigRung.GroupedCalls
