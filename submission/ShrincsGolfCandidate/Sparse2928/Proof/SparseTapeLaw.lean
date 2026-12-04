import ShrincsGolfCandidate.Sparse2928.Proof.SparseRowMeans

namespace ShrincsGolfCandidate.Sparse2928.SampleTape
open scoped BigOperators
set_option maxRecDepth 6000
attribute [local instance] Classical.decEq Classical.propDecidable
variable {I : Type*} [Fintype I]

/-- One triple-bit terminal row following any list of nibble rows. -/
abbrev Tape : List Rounds → Type
  | [] => TerminalBranch × Exponents terminalShape
  | _::rs => (Nibble × Exponents middleShape) × Tape rs

noncomputable def draw : (rs : List Rounds) → (Tape rs→(I→Tape rs)→ℚ) → ℚ
  | [],f => umean TerminalBranch fun e=>umean (I→TerminalBranch) fun r=>
      umean (Exponents terminalShape) fun w=>umean (I→Exponents terminalShape) fun x=>f (e,w) (fun i=>(r i,x i))
  | _::rs,f => umean Nibble fun e=>umean (I→Nibble) fun r=>
      umean (Exponents middleShape) fun w=>umean (I→Exponents middleShape) fun x=>
        draw rs (fun t h=>f ((e,w),t) (fun i=>((r i,x i),h i)))

def pass (pos : Position) : (rs : List Rounds) → (I→Owner) → Owner → Tape rs → (I→Tape rs) → Prop
  | [],p,t,k,h => CoveredRow (g:=terminalShape) (Fin.last 10) pos p t k.1 (fun i=>(h i).1) k.2 (fun i=>(h i).2)
  | s::rs,p,t,k,h => CoveredRow (g:=middleShape) s pos p t k.1.1 (fun i=>(h i).1.1) k.1.2 (fun i=>(h i).1.2) ∧
      pass pos rs (fun i=>(p i).shift (h i).1.1) (t.shift k.1.1) k.2 (fun i=>(h i).2)

theorem draw_const (rs : List Rounds) (k : ℚ) : draw (I:=I) rs (fun _ _=>k)=k := by
  induction rs with
  | nil => simp only [draw,umean_const]
  | cons s rs ih => simp only [draw,ih,umean_const]

noncomputable def endMass (p : I→Owner) (t : Owner) : ℚ :=
  umean TerminalBranch fun e=>umean (I→TerminalBranch) fun r=>
    rowWeight (g:=terminalShape) e (restrictTo (sameOwner p t) r)

/-- The ten-middle-row recurrence keeps the named owners of all prior openings.
The terminal row uses eight choices and its own four-coordinate codebook. -/
noncomputable def inner : List Rounds → (I→Owner) → Owner → ℚ
  | [],p,t => endMass p t
  | _::rs,p,t => umean Nibble fun e=>umean (I→Nibble) fun r=>
      rowWeight (g:=middleShape) e (restrictTo (sameOwner p t) r) *
      inner rs (fun i=>(p i).shift (r i)) (t.shift e)

theorem registered_eq_inner (pos : Position) (rs : List Rounds) (p : I→Owner) (t : Owner) :
    draw rs (fun k h=>if pass pos rs p t k h then 1 else 0)=inner rs p t := by
  induction rs generalizing p t with
  | nil =>
    simp only [draw,pass,inner,endMass]
    apply congrArg (umean TerminalBranch);funext e
    apply congrArg (umean (I→TerminalBranch));funext r
    have endcase := word_cut (g:=terminalShape) (Fin.last 10) pos p t e r 1
    rw [mul_one] at endcase
    refine Eq.trans ?_ endcase
    apply umean_inst;intro w;apply umean_inst;intro x
    rfl
  | cons s rs ih =>
    simp only [draw,inner]
    apply congrArg (umean Nibble);funext e
    apply congrArg (umean (I→Nibble));funext r
    rw [←word_cut (g:=middleShape) s pos p t e r]
    apply congrArg (umean (Exponents middleShape));funext w
    apply congrArg (umean (I→Exponents middleShape));funext x
    by_cases hc : CoveredRow (g:=middleShape) s pos p t e r w x
    · simpa only [pass,hc,true_and,if_true] using ih (fun i=>(p i).shift (r i)) (t.shift e)
    · simp only [pass,hc,false_and,if_false,draw_const]

def allMiddle : List Rounds := (List.finRange 10).map Fin.castSucc

end ShrincsGolfCandidate.Sparse2928.SampleTape
#print axioms ShrincsGolfCandidate.Sparse2928.SampleTape.registered_eq_inner
