import ShrincsGolfCandidate.Sparse2928.Proof.SparseJointTape
import ShrincsGolfCandidate.Sparse2928.Proof.SparseInitialBody
namespace ShrincsGolfCandidate.Sparse2928.SampleTape
attribute [local instance] Classical.decEq Classical.propDecidable
set_option maxRecDepth 18000
set_option maxHeartbeats 4000000
abbrev RestFields := MiddleBranches × TerminalBranch × (Fin 10 → Exponents middleShape) × Exponents terminalShape
abbrev Payload := (Fin 4 × Nibble) × RestFields

def withPos (pos : Position) (u : Payload) : Fields := (pos,u)

def restTape (x : RestFields) : Tape allMiddle := toTape (withPos 0 ((0,0),x)) (List.finRange 10)

def projectRest (t : Tape allMiddle) : RestFields :=
  (![t.1.1,t.2.1.1,t.2.2.1.1,t.2.2.2.1.1,t.2.2.2.2.1.1,t.2.2.2.2.2.1.1,t.2.2.2.2.2.2.1.1,t.2.2.2.2.2.2.2.1.1,t.2.2.2.2.2.2.2.2.1.1,t.2.2.2.2.2.2.2.2.2.1.1], t.2.2.2.2.2.2.2.2.2.2.1,
    ![t.1.2,t.2.1.2,t.2.2.1.2,t.2.2.2.1.2,t.2.2.2.2.1.2,t.2.2.2.2.2.1.2,t.2.2.2.2.2.2.1.2,t.2.2.2.2.2.2.2.1.2,t.2.2.2.2.2.2.2.2.1.2,t.2.2.2.2.2.2.2.2.2.1.2], t.2.2.2.2.2.2.2.2.2.2.2)

def restEquiv : RestFields ≃ Tape allMiddle where
  toFun:=restTape
  invFun:=projectRest
  left_inv:=by
    rintro ⟨m,b,w,z⟩;apply Prod.ext
    · funext j;fin_cases j <;> rfl
    · apply Prod.ext
      · rfl
      · apply Prod.ext
        · funext j;fin_cases j <;> rfl
        · rfl
  right_inv:=by
    rintro ⟨⟨a0,b0⟩,⟨⟨a1,b1⟩,⟨⟨a2,b2⟩,⟨⟨a3,b3⟩,⟨⟨a4,b4⟩,⟨⟨a5,b5⟩,⟨⟨a6,b6⟩,⟨⟨a7,b7⟩,⟨⟨a8,b8⟩,⟨⟨a9,b9⟩,⟨c,d⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩;rfl

theorem toTape_rest (u : Payload) (pos : Position) : toTape (withPos pos u) (List.finRange 10)=restEquiv u.2 := rfl

theorem joint_equiv {A B I : Type*} [Fintype A] [Fintype B] [Fintype I] (e : A≃B) (f : B→(I→B)→ℚ) :
    joint A I (fun a h=>f (e a) (fun i=>e (h i)))=joint B I f := by
  let h:=Equiv.arrowCongr (Equiv.refl I) e
  unfold joint
  calc
    _ = umean A (fun a=>umean (I→B) (f (e a))) := by
      apply congrArg (umean A);funext a;exact umean_equiv h (f (e a))
    _ = _ := umean_equiv e (fun b=>umean (I→B) (f b))

variable {I : Type*} [Fintype I]

noncomputable def uniformCoverage (pos : Position) : ℚ :=
  joint Payload I fun a h=>if registeredRoute (fun i=>withPos pos (h i)) (withPos pos a) then 1 else 0

noncomputable def tapeIndicator (pos : Position) (a : Fin 4×Nibble) (h : I→Fin 4×Nibble)
    (t : Tape allMiddle) (k : I→Tape allMiddle) : ℚ :=
  if pass pos allMiddle (fun i=>Owner.initial (h i).1 (h i).2) (Owner.initial a.1 a.2) t k then 1 else 0

theorem raw_to_event (pos : Position) (a : Payload) (h : I→Payload) :
    (if registeredRoute (fun i=>withPos pos (h i)) (withPos pos a) then (1:ℚ) else 0)=
      tapeIndicator pos a.1 (fun i=>(h i).1) (restEquiv a.2) (fun i=>restEquiv (h i).2) := by
  apply if_congr _ rfl rfl
  exact (chronological (fun i=>withPos pos (h i)) (withPos pos a) pos (fun _=>rfl) rfl).symm

theorem uniform_named (pos : Position) : uniformCoverage (I:=I) pos=namedBody (I:=I) pos := by
  unfold uniformCoverage
  simp_rw [raw_to_event]
  rw [jointProduct]
  simp_rw [joint_equiv]
  rw [jointProduct]
  unfold joint namedBody
  apply congrArg (umean (Fin 4));funext a
  change (umean (I→Fin 4) (fun x=>umean Nibble (fun b=>umean (I→Nibble) (fun r=>joint (Tape allMiddle) I (tapeIndicator pos (a,b) (fun i=>(x i,r i)))))))=_
  rw [exchange]
  apply congrArg (umean Nibble);funext b
  rw [exchange]
  apply congrArg (umean (I→Nibble));funext r
  apply congrArg (umean (I→Fin 4));funext x
  exact (uniform_tape allMiddle (tapeIndicator pos (a,b) (fun i=>(x i,r i)))).symm
end ShrincsGolfCandidate.Sparse2928.SampleTape
#print axioms ShrincsGolfCandidate.Sparse2928.SampleTape.uniform_named
