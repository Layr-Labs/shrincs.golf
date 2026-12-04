import ShrincsGolfCandidate.Sparse2928.Proof.SparseTapeLaw
namespace ShrincsGolfCandidate.Sparse2928.SampleTape
open scoped BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable
variable {I J A : Type*} [Fintype I] [Fintype A]

theorem draw_mono (rs : List Rounds) {f g : Tape rs→(I→Tape rs)→ℚ} (h : ∀t v,f t v≤g t v) : draw rs f≤draw rs g := by
  induction rs with
  | nil=>simp only [draw];apply umean_mono;intro e;apply umean_mono;intro r;apply umean_mono;intro w;apply umean_mono;intro x;exact h _ _
  | cons s rs ih=>simp only [draw];apply umean_mono;intro e;apply umean_mono;intro r;apply umean_mono;intro w;apply umean_mono;intro x;apply ih;exact fun _ _=>h _ _

theorem msum (s : Finset J) (f : J→A→ℚ) :
    umean A (fun a=>∑j∈s,f j a)=∑j∈s,umean A (f j) := by unfold umean;rw [Finset.sum_comm,Finset.mul_sum]

theorem mscale (d : ℚ) (f : A→ℚ) : umean A (fun a=>d*f a)=d*umean A f := by unfold umean;rw [←Finset.mul_sum];ring

theorem draw_sum (s : Finset J) (rs : List Rounds) (f : J→Tape rs→(I→Tape rs)→ℚ) :
    draw rs (fun t v=>∑j∈s,f j t v)=∑j∈s,draw rs (f j) := by
  induction rs with
  | nil=>simp only [draw];simp_rw [msum]
  | cons r rs ih=>simp only [draw];simp_rw [ih,msum]

theorem draw_scale (d : ℚ) (rs : List Rounds) (f : Tape rs→(I→Tape rs)→ℚ) :
    draw rs (fun t v=>d*f t v)=d*draw rs f := by
  induction rs with
  | nil=>simp only [draw];simp_rw [mscale]
  | cons r rs ih=>simp only [draw];simp_rw [ih,mscale]

theorem restricted_mean {Y : Type*} [Fintype Y] [Nonempty Y] (u : Finset I)
    (a : Fintype (I→Y)) (b : Fintype (u→Y)) {full : (I→Y)→ℚ} {part : (u→Y)→ℚ}
    (h : ∀x,full x=part (fun i=>x i.val)) : @umean (I→Y) a full=@umean (u→Y) b part := by
  exact (umean_inst a _ h).trans ((restrictMean u part).trans (umean_inst _ b (fun _=>rfl)))

theorem draw_restrict (u : Finset I) (rs : List Rounds) (f : Tape rs→(u→Tape rs)→ℚ) :
    draw rs (fun t v=>f t (fun i=>v i.val))=draw rs f := by
  induction rs with
  | nil=>
    simp only [draw];apply congrArg (umean TerminalBranch);funext e
    apply restricted_mean u _ _;intro r
    apply congrArg (umean (Exponents terminalShape));funext w
    apply restricted_mean u _ _;intro x;rfl
  | cons s rs ih=>
    simp only [draw];apply congrArg (umean Nibble);funext e
    apply restricted_mean u _ _;intro r
    apply congrArg (umean (Exponents middleShape));funext w
    apply restricted_mean u _ _;intro x
    exact ih (fun t v=>f ((e,w),t) (fun i=>((r i.val,x i.val),v i)))

end ShrincsGolfCandidate.Sparse2928.SampleTape
#print axioms ShrincsGolfCandidate.Sparse2928.SampleTape.draw_restrict
