import ShrincsGolfCandidate.Sparse2928.Proof.SparseChronological
import ShrincsGolfCandidate.Sparse2928.Proof.SparseDrawLaws
namespace ShrincsGolfCandidate.Sparse2928.SampleTape
open scoped BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable
set_option maxRecDepth 12000
variable {A B I : Type*} [Fintype A] [Fintype B] [Fintype I]

theorem splitProduct (f : A×B→ℚ) : umean (A×B) f=umean A (fun a=>umean B (fun b=>f (a,b))) := by
  simp only [umean,Fintype.card_prod,Nat.cast_mul,Fintype.sum_prod_type,←Finset.mul_sum,mul_inv_rev];ring

theorem exchange (f : A→B→ℚ) : umean A (fun a=>umean B (f a))=umean B (fun b=>umean A (fun a=>f a b)) := by
  simp only [umean,←Finset.mul_sum]
  rw [Finset.sum_comm];ring

theorem arrows (f : (I→A×B)→ℚ) :
    umean (I→A×B) f=umean (I→A) (fun x=>umean (I→B) (fun y=>f (fun i=>(x i,y i)))) := by
  let e:=Equiv.arrowProdEquivProdArrow I (fun _=>A) (fun _=>B)
  have h:=umean_equiv e.symm f
  exact h.symm.trans (splitProduct _)

noncomputable def joint (A I : Type*) [Fintype A] [Fintype I] (f : A→(I→A)→ℚ) :=
  umean A fun a=>umean (I→A) (f a)

theorem joint_eq (a b : Fintype A) (f : A→(I→A)→ℚ) : @joint A I a _ f=@joint A I b _ f := by
  cases Subsingleton.elim a b;rfl

theorem jointProduct (f : A×B→(I→A×B)→ℚ) :
    joint (A×B) I f=joint A I (fun a x=>joint B I fun b y=>f (a,b) (fun i=>(x i,y i))) := by
  unfold joint;rw [splitProduct]
  apply congrArg (umean A);funext a
  simp_rw [arrows];apply exchange

noncomputable instance tapeFinite : (rs : List Rounds)→Fintype (Tape rs)
  | []=>inferInstanceAs (Fintype (TerminalBranch×Exponents terminalShape))
  | _::rs=>letI:=tapeFinite rs;inferInstanceAs (Fintype ((Nibble×Exponents middleShape)×Tape rs))

theorem uniform_tape (rs : List Rounds) (f : Tape rs→(I→Tape rs)→ℚ) : draw rs f=joint (Tape rs) I f := by
  induction rs with
  | nil=>exact (jointProduct f).symm
  | cons s rs ih=>
    change _=joint ((Nibble×Exponents middleShape)×Tape rs) I f
    rw [jointProduct,jointProduct]
    simp only [draw]
    apply congrArg (umean Nibble);funext e
    apply congrArg (umean (I→Nibble));funext r
    apply congrArg (umean (Exponents middleShape));funext w
    apply congrArg (umean (I→Exponents middleShape));funext x
    exact ih _
end ShrincsGolfCandidate.Sparse2928.SampleTape
#print axioms ShrincsGolfCandidate.Sparse2928.SampleTape.uniform_tape
