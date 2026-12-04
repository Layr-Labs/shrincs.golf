import ShrincsGolfCandidate.Sparse2928.Proof.SparseTapeThinning
import ShrincsGolfCandidate.Sparse2928.Proof.SparseDrawLaws
namespace ShrincsGolfCandidate.Sparse2928.SampleTape
open ShrincsGolfCandidate.Sparse2928
open scoped BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable
variable {I J : Type*} [Fintype I]

noncomputable def world (rs : List Rounds) (f : (I→Owner)→Owner→Tape rs→(I→Tape rs)→ℚ) : ℚ :=
  umean (Fin 4) fun a=>umean Nibble fun b=>umean (I→Nibble) fun r=>umean (I→Fin 4) fun x=>
    draw rs (f (fun i=>Owner.initial (x i) (r i)) (Owner.initial a b))

theorem world_mono (rs : List Rounds) {f g : (I→Owner)→Owner→Tape rs→(I→Tape rs)→ℚ}
    (h:∀p t k v,f p t k v≤g p t k v) : world rs f≤world rs g := by
  unfold world
  apply umean_mono;intro a;apply umean_mono;intro b;apply umean_mono;intro r;apply umean_mono;intro x
  apply draw_mono;exact fun k v=>h _ _ k v

theorem world_scale (d : ℚ) (rs : List Rounds) (f : (I→Owner)→Owner→Tape rs→(I→Tape rs)→ℚ) :
    world rs (fun p t k v=>d*f p t k v)=d*world rs f := by
  simp only [world,draw_scale,mscale]

theorem world_sum (s : Finset J) (rs : List Rounds) (f : J→(I→Owner)→Owner→Tape rs→(I→Tape rs)→ℚ) :
    world rs (fun p t k v=>∑i∈s,f i p t k v)=∑i∈s,world rs (f i) := by
  simp only [world,draw_sum,msum]

theorem world_body (u : Finset I) (pos : Position) :
    world allMiddle (fun p t k h=>if selectPass pos u allMiddle p t k h then 1 else 0)=namedBody (I:=u) pos := by
  unfold world namedBody
  apply congrArg (umean (Fin 4));funext a
  apply congrArg (umean Nibble);funext b
  apply restricted_mean (Y:=Nibble) u _ _; intro r
  apply restricted_mean (Y:=Fin 4) u _ _; intro x
  exact draw_restrict u allMiddle (fun k h=>if pass pos allMiddle (fun i:u=>Owner.initial (x i.val) (r i.val)) (Owner.initial a b) k h then 1 else 0)

theorem filtered_probability (u : Finset I) (n : Nat) (pos : Position) (hj : 54≤n) (hn : n≤u.card) :
    ((u.card-54).choose (n-54):ℚ)*namedBody (I:=u) pos≤
      ∑s∈u.powersetCard n, namedBody (I:=s) pos := by
  let event (s : Finset I) (p : I→Owner) (t : Owner) (k : Tape allMiddle) (h : I→Tape allMiddle) : ℚ :=
    if selectPass pos s allMiddle p t k h then 1 else 0
  have pr (s : Finset I) : world allMiddle (event s)=namedBody (I:=s) pos:=world_body s pos
  let c := (u.card-54).choose (n-54)
  have mono : world allMiddle (fun p t k h=>(c:ℚ)*event u p t k h)≤
      world allMiddle (fun p t k h=>∑s∈u.powersetCard n,event s p t k h) := by
    apply world_mono
    intro p t k h
    unfold event
    rw [Finset.sum_boole]
    by_cases yes : selectPass pos u allMiddle p t k h
    · rw [if_pos yes,mul_one]
      exact_mod_cast pass_price pos u allMiddle n p t k h (by exact hj) hn yes
    · rw [if_neg yes,mul_zero]; positivity
  simpa only [world_scale,world_sum,pr] using mono

end ShrincsGolfCandidate.Sparse2928.SampleTape
#print axioms ShrincsGolfCandidate.Sparse2928.SampleTape.filtered_probability
