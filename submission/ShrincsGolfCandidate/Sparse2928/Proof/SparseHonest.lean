import ShrincsGolfCandidate.Sparse2928.Proof.SparseWork
import ShrincsGolfCandidate.Sparse2928.Proof.SparseLedger
import ShrincsGolfCandidate.Sparse2928.Proof.SparseGateBridge

namespace Sparse2928.Honest
open ShrincsGolf ShrincsGolfCandidate.V3 OracleComp OracleSpec BigOperators
open OracleComp.EvalDist
open scoped ENNReal

def tried (h : Hash) (sk : SecretKey) (p : Position) (l : Fin 4) := wotsFor Circuit.root h sk l (layerIndex l p)

def layerWork (h : Hash) (sk : SecretKey) (p : Position) : List (Fin 4) → Nat
  | [] => 0
  | l :: ls =>
    let q := tried h sk p l
    q.steps h + (if (q.ctr h).isSome then Cost.tree l + layerWork h sk p ls else 0)

theorem layerWork_le (h : Hash) (sk : SecretKey) (p : Position) (ls : List (Fin 4)) :
    layerWork h sk p ls ≤ (ls.map (fun l => Cost.tree l + (tried h sk p l).steps h)).sum := by
  induction ls with
  | nil => exact le_rfl
  | cons l ls ih =>
    simp only [layerWork,List.map_cons,List.sum_cons]
    split <;> omega

/-- Physical memoized setup is performed after the digest hit. A failed word search skips its tree and the remaining layers. -/
def work (h : Hash) (sk : SecretKey) (m : Message) : Nat :=
  let f := ftsFor h sk m
  1 + f.steps h + (if (f.ctr h).isSome then Cost.forest + layerWork h sk (ftsTree f h) [0,1,2,3] else 0)

theorem work_le (h : Hash) (sk : SecretKey) (m : Message) : work h sk m ≤ signWork Circuit.root h sk m := by
  let f := ftsFor h sk m
  let p := ftsTree f h
  let q (l : Fin 4) := (tried h sk p l).steps h
  have u := layerWork_le h sk p [0,1,2,3]
  change layerWork h sk p [0,1,2,3] ≤ (Cost.tree 0+q 0)+((Cost.tree 1+q 1)+((Cost.tree 2+q 2)+((Cost.tree 3+q 3)+0))) at u
  obtain ⟨a,b,c,d⟩ := Cost.upper_blocks
  have forest := Cost.forest_blocks
  change 1+f.steps h+(if (f.ctr h).isSome then Cost.forest+layerWork h sk p [0,1,2,3] else 0) ≤
    3372028+(f.steps h+∑ l : Fin 4,q l)
  rw [Fin.sum_univ_four]
  split <;> omega

theorem lifetime (sk : SecretKey) :
    Pr[fun f => ∃ m, counters Circuit.root (extend ∅ f) sk m = none | drawTable] ≤ FAILURE :=
  all_messages Circuit.root sk

theorem signing (sk : SecretKey) (m : Message) :
    expectedValue drawTable (fun f => (2 : ENNReal) ^ signExponent (work (extend ∅ f) sk m)) ≤
      (2 : ENNReal) ^ COMPRESSION_TAIL_PARAMETER := by
  refine (expectedValue_mono drawTable (fun f => ?_)).trans (signing_moment Circuit.root sk m)
  apply ENNReal.rpow_le_rpow_of_exponent_le (by norm_num)
  unfold signExponent
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  exact_mod_cast work_le (extend ∅ f) sk m
end Sparse2928.Honest
#print axioms Sparse2928.Honest.lifetime
#print axioms Sparse2928.Honest.signing
#print axioms Sparse2928.gate_agrees
