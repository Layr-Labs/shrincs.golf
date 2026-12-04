import ShrincsGolfCandidate.Sparse2928.Proof.SparseOwnerTransfer
namespace ShrincsGolfCandidate.Sparse2928.SampleTape
open ShrincsGolfCandidate.Bgs4.Security.BgsOccupancy (average)
attribute [local instance] Classical.decEq Classical.propDecidable

variable {I : Type*} [Fintype I]

/-- The actual initial two-symbol owner ensemble at one selected highway position. -/
noncomputable def namedBody (pos : Position) : ℚ :=
  umean (Fin 4) fun a=>umean Nibble fun b=>umean (I→Nibble) fun r=>umean (I→Fin 4) fun x=>
    draw allMiddle (fun k h=>if pass pos allMiddle (fun i=>Owner.initial (x i) (r i)) (Owner.initial a b) k h then 1 else 0)

noncomputable def score (a : LocalPrices I) : ℚ :=
  let U:=bound (Fintype.card I) (lastUpper a) (allMiddle.map fun _=>middleModel a)
  average (1/16) (Fintype.card I) (fun z=>average (1/4) z (U z))

theorem named_le (a : LocalPrices I) (pos : Position) : namedBody (I:=I) pos≤score a := by
  let U:=bound (Fintype.card I) (lastUpper a) (allMiddle.map fun _=>middleModel a)
  let target := score a
  have one (x : Fin 4) (y : Nibble) :
      (umean (I→Nibble) fun r=>umean (I→Fin 4) fun u=>
        draw allMiddle (fun k h=>if pass pos allMiddle (fun i=>Owner.initial (u i) (r i)) (Owner.initial x y) k h then 1 else 0))≤target := by
    apply le_trans _ (le_of_eq (mean_initial (ι:=I) x y U))
    apply umean_mono;intro r;apply umean_mono;intro u
    exact registered_owner_dp a pos _ _ _
  have across (x : Fin 4) :
      (umean Nibble fun y=>umean (I→Nibble) fun r=>umean (I→Fin 4) fun u=>
        draw allMiddle (fun k h=>if pass pos allMiddle (fun i=>Owner.initial (u i) (r i)) (Owner.initial x y) k h then 1 else 0))≤target :=
    (umean_mono (one x)).trans_eq (umean_const (A:=Nibble) target)
  exact (umean_mono across).trans_eq (umean_const (A:=Fin 4) target)

end ShrincsGolfCandidate.Sparse2928.SampleTape
#print axioms ShrincsGolfCandidate.Sparse2928.SampleTape.named_le
