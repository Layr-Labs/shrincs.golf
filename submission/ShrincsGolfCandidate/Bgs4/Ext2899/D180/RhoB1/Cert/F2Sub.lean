import ShrincsGolfCandidate.Bgs4.Ext2899.D180.RhoB1.F2Eval

/-!
# RHO-B1 · `F2` sub-shard helper: `f2EvalList` over an append

Used by the shard aggregators `Cert/F2_i.lean` to recombine their chained sub-shards `Cert/F2_i_j.lean`
(same argument as `foldl_pairAdd_init/append` in `F2Bridge`, restated here so that the certificate shards
do not import `F2Bridge`).
-/

namespace ShrincsGolfCandidate.Bgs4.Ext2899.D180.RhoB1

theorem f2Sub_foldl_pairAdd_init {α : Type} (l : List α) (f : α → Nat × Nat) (init : Nat × Nat) :
    l.foldl (fun acc x => pairAdd acc (f x)) init =
      pairAdd init (l.foldl (fun acc x => pairAdd acc (f x)) (0, 0)) := by
  induction l generalizing init with
  | nil => simp only [List.foldl_nil, pairAdd, Nat.add_zero]
  | cons a t ih =>
    simp only [List.foldl_cons]
    rw [ih (pairAdd init (f a)), ih (pairAdd (0, 0) (f a))]
    rcases init with ⟨i1, i2⟩; rcases f a with ⟨a1, a2⟩
    rcases t.foldl (fun acc x => pairAdd acc (f x)) (0, 0) with ⟨r1, r2⟩
    simp only [pairAdd, Nat.zero_add]; congr 1 <;> omega

theorem f2Sub_foldl_pairAdd_append {α : Type} (l1 l2 : List α) (f : α → Nat × Nat) :
    (l1 ++ l2).foldl (fun acc x => pairAdd acc (f x)) (0, 0) =
      pairAdd (l1.foldl (fun acc x => pairAdd acc (f x)) (0, 0))
        (l2.foldl (fun acc x => pairAdd acc (f x)) (0, 0)) := by
  rw [List.foldl_append, f2Sub_foldl_pairAdd_init]

end ShrincsGolfCandidate.Bgs4.Ext2899.D180.RhoB1
