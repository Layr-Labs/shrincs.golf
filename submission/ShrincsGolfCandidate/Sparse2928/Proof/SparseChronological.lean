import ShrincsGolfCandidate.Sparse2928.Proof.SparseTapeLaw
namespace ShrincsGolfCandidate.Sparse2928.SampleTape
attribute [local instance] Classical.decEq Classical.propDecidable
set_option maxRecDepth 12000
set_option maxHeartbeats 1000000
variable {I : Type*}

def toTape (a : Fields) : (js : List (Fin 10)) → Tape (js.map Fin.castSucc)
  | []=>(a.2.2.2.1,a.2.2.2.2.2)
  | j::tail=>((a.2.2.1 j,a.2.2.2.2.1 j),toTape a tail)

def requiredMid (p : I→Fields) (t : Fields) (j : Fin 10) :=
  ∀k,∃i,registered j.castSucc (middleRow (p i) j) (requestedAddr j.castSucc (middleRow t j) k)
    (middleShape.caps k-(middleRow t j).word.val k)

def requiredEnd (p : I→Fields) (t : Fields) :=
  ∀k,∃i,registered (Fin.last 10) (terminalRow (p i)) (requestedAddr (Fin.last 10) (terminalRow t) k)
    (terminalShape.caps k-(terminalRow t).word.val k)

theorem mid_fixed (pos : Position) (p : I→Fields) (t : Fields) (hp : ∀i,(p i).1=pos) (ht : t.1=pos) (j : Fin 10) :
    CoveredRow (g:=middleShape) j.castSucc pos (fun i=>(middleRow (p i) j).owner) (middleRow t j).owner
      (t.2.2.1 j) (fun i=>(p i).2.2.1 j) (t.2.2.2.2.1 j) (fun i=>(p i).2.2.2.2.1 j) ↔ requiredMid p t j := by
  unfold CoveredRow requiredMid;simp only [middleRow,atSite,hp,ht]

theorem end_fixed (pos : Position) (p : I→Fields) (t : Fields) (hp : ∀i,(p i).1=pos) (ht : t.1=pos) :
    CoveredRow (g:=terminalShape) (Fin.last 10) pos (fun i=>(terminalRow (p i)).owner) (terminalRow t).owner
      t.2.2.2.1 (fun i=>(p i).2.2.2.1) t.2.2.2.2.2 (fun i=>(p i).2.2.2.2.2) ↔ requiredEnd p t := by
  unfold CoveredRow requiredEnd;simp only [terminalRow,atSite,hp,ht]

def stage (a : Fields) (r : Fin 11) := owner a.2.1 a.2.2.1 r

theorem step_stage (a : Fields) (j : Fin 10) : (stage a j.castSucc).shift (a.2.2.1 j)=stage a j.succ :=
  (owner_shift a.2.1 a.2.2.1 j).symm

def inputEvent (p : I→Fields) (t : Fields) (pos : Position) (js : List (Fin 10)) (r : Fin 11) :=
  pass pos (js.map Fin.castSucc) (fun i=>stage (p i) r) (stage t r) (toTape t js) (fun i=>toTape (p i) js)

theorem at_end (p : I→Fields) (t : Fields) (pos : Position) (hp : ∀i,(p i).1=pos) (ht : t.1=pos) :
    inputEvent p t pos [] (Fin.last 10) ↔ requiredEnd p t := end_fixed pos p t hp ht

theorem next_event (p : I→Fields) (t : Fields) (pos : Position) (hp : ∀i,(p i).1=pos) (ht : t.1=pos)
    (j : Fin 10) (rest : List (Fin 10)) :
    inputEvent p t pos (j::rest) j.castSucc ↔ requiredMid p t j ∧ inputEvent p t pos rest j.succ := by
  unfold inputEvent;simp only [List.map_cons,pass,toTape,step_stage]
  apply and_congr (mid_fixed _ _ _ hp ht _)
  change pass pos _ (fun i=>(stage (p i) j.castSucc).shift ((p i).2.2.1 j)) ((stage t j.castSucc).shift (t.2.2.1 j)) _ _ ↔ _
  simp_rw [step_stage]

private def tail10 : List (Fin 10) := []
private def tail9 : List (Fin 10) := 9::tail10
private def tail8 : List (Fin 10) := 8::tail9
private def tail7 : List (Fin 10) := 7::tail8
private def tail6 : List (Fin 10) := 6::tail7
private def tail5 : List (Fin 10) := 5::tail6
private def tail4 : List (Fin 10) := 4::tail5
private def tail3 : List (Fin 10) := 3::tail4
private def tail2 : List (Fin 10) := 2::tail3
private def tail1 : List (Fin 10) := 1::tail2
private def tail0 : List (Fin 10) := 0::tail1
theorem chronological (p : I→Fields) (t : Fields) (pos : Position) (hp : ∀i,(p i).1=pos) (ht : t.1=pos) :
    inputEvent p t pos (List.finRange 10) 0 ↔ registeredRoute p t := by
  change inputEvent p t pos tail0 0 ↔ _
  rw [show inputEvent p t pos tail0 0 ↔ requiredMid p t 0 ∧ inputEvent p t pos tail1 1 from next_event p t pos hp ht 0 tail1]
  rw [show inputEvent p t pos tail1 1 ↔ requiredMid p t 1 ∧ inputEvent p t pos tail2 2 from next_event p t pos hp ht 1 tail2]
  rw [show inputEvent p t pos tail2 2 ↔ requiredMid p t 2 ∧ inputEvent p t pos tail3 3 from next_event p t pos hp ht 2 tail3]
  rw [show inputEvent p t pos tail3 3 ↔ requiredMid p t 3 ∧ inputEvent p t pos tail4 4 from next_event p t pos hp ht 3 tail4]
  rw [show inputEvent p t pos tail4 4 ↔ requiredMid p t 4 ∧ inputEvent p t pos tail5 5 from next_event p t pos hp ht 4 tail5]
  rw [show inputEvent p t pos tail5 5 ↔ requiredMid p t 5 ∧ inputEvent p t pos tail6 6 from next_event p t pos hp ht 5 tail6]
  rw [show inputEvent p t pos tail6 6 ↔ requiredMid p t 6 ∧ inputEvent p t pos tail7 7 from next_event p t pos hp ht 6 tail7]
  rw [show inputEvent p t pos tail7 7 ↔ requiredMid p t 7 ∧ inputEvent p t pos tail8 8 from next_event p t pos hp ht 7 tail8]
  rw [show inputEvent p t pos tail8 8 ↔ requiredMid p t 8 ∧ inputEvent p t pos tail9 9 from next_event p t pos hp ht 8 tail9]
  rw [show inputEvent p t pos tail9 9 ↔ requiredMid p t 9 ∧ inputEvent p t pos tail10 10 from next_event p t pos hp ht 9 tail10]
  rw [show inputEvent p t pos tail10 10 ↔ requiredEnd p t from at_end p t pos hp ht]
  constructor
  · rintro ⟨a,b,c,d,e,f,g,h,i,j,z⟩
    refine ⟨?_,z⟩;intro s;fin_cases s <;> assumption
  · rintro ⟨m,z⟩;exact ⟨m 0,m 1,m 2,m 3,m 4,m 5,m 6,m 7,m 8,m 9,z⟩
end ShrincsGolfCandidate.Sparse2928.SampleTape
#print axioms ShrincsGolfCandidate.Sparse2928.SampleTape.chronological
