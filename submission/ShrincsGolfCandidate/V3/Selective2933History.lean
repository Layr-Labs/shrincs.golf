import ShrincsGolfCandidate.V3.SecAdvanceBase

namespace ShrincsGolfCandidate.V3.Selective2933
open ShrincsGolf Requests BgsCode SecAdvance
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 12000

def field (r:Row):Option HMsgDecoded :=
  (stop r).map (fun c=>decodeHMsg (r.2 (Fin.ofNat _ c)))

theorem effective_history (s:SecAdvance.State) (m:Message) (tape:List Row) (r:Row)
    (member:r∈tape):∀ d, field (SecAdvance.effective s m r)=some d → d∈tape.filterMap field := by
  intro d used
  cases found:SecAdvance.stop (SecAdvance.effective s m r) with
  | none=>simp only [field,found,Option.map_none] at used;cases used
  | some k=>
    have win:Selective2933.first (SecAdvance.effective s m r).2=some (Fin.ofNat _ k):=by
      change (SecAdvance.stop _).map (Fin.ofNat _)=_
      rw [found];rfl
    obtain ⟨j,jwin,answerEq⟩:=SecAdvance.effective_covered s m r _ win
    change (SecAdvance.stop r).map (Fin.ofNat _)=some j at jwin
    cases orig:SecAdvance.stop r with
    | none=>rw [orig] at jwin;cases jwin
    | some n=>
      simp only [orig,Option.map_some,Option.some.injEq] at jwin
      rw [←jwin] at answerEq
      apply List.mem_filterMap.mpr
      refine ⟨r,member,?_⟩
      simpa only [field,found,orig,Option.map_some,answerEq] using used

end ShrincsGolfCandidate.V3.Selective2933
#print axioms ShrincsGolfCandidate.V3.Selective2933.effective_history
