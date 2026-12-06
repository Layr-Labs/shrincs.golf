import ShrincsGolfCandidate.Caps2833.Security.PhysicalEvent

set_option Elab.async false
namespace ShrincsGolfCandidate.Caps2833.Security.LabelSession
open ShrincsGolf OracleComp F5_2871.SecPlanting F5_2871.SecTransfer
open F5Caps2833.OracleSites F5Caps2833.PublicOracle PacketHybrid JointCells CoinFamily
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
noncomputable section

/-- The triangular shuffle is a bijection on complete oracle tables, so it
preserves any rational-valued observable, including a measured private-key bill. -/
theorem plant_mean {D R:Type} [Fintype (Words D)] [Fintype (Words R)] (C:Circuit D R) (score:Words R→ℚ) :
  mean score=mean (fun g:Words D=>mean (fun base:Words R=>score (C.overlay g base))) := by
  calc
   _ = mean (fun t:Words R×Words D=>score t.1) := (mean_fst score).symm
   _ = mean (fun t:Words D×Words R=>score (C.overlay t.1 t.2)) := (mean_equiv C.shuffle (fun t=>score t.1)).symm
   _ = _ := mean_prod (fun (g:Words D) (base:Words R)=>score (C.overlay g base))

private theorem mean_cast {A:Type} (i j:Fintype A) (f:A→ℚ) : @mean A i f=@mean A j f := by
  cases Subsingleton.elim i j;rfl

private theorem for_tables {D:Type} [Fintype D] (E:Finset Query) (C:Circuit D E) (score:Hash→ℚ) :
  mean (fun t:E→Digest=>score (PacketHybrid.extend E t))=
  mean (fun g:Words D=>mean (fun base:Words E=>score (F5_2871.SecTransfer.extend E ∅ (C.overlay g base)))) := by
  let eval (t:Words E):=score (F5_2871.SecTransfer.extend E ∅ t)
  calc
   _ = mean (fun v:Words E=>score (PacketHybrid.extend E (tableEquiv E v))) := (mean_equiv (tableEquiv E) _).symm
   _ = mean eval := congrArg mean (funext fun v=>congrArg score (table_agree E v).symm)
   _ = _ := plant_mean C eval

private theorem transpose3 {A B C:Type} [Fintype A] [Fintype B] [Fintype C] (f:A→B→C→ℚ) :
  mean (fun a=>mean (fun b=>mean (f a b)))=mean (fun b=>mean (fun c=>mean (fun a=>f a b c))) := by
  calc
   _ = mean (fun b=>mean (fun a=>mean (f a b))) := commute _
   _ = _ := congrArg (fun k:B→ℚ=>mean k) (funext fun b=>commute (fun a c=>f a b c))

private theorem avg_indicator {X:Type} [Fintype X] (g:X→Bool) :
  F5Caps2833.UniformPackets.avg g=mean (fun x=>indicator (g x)) := rfl

attribute [local irreducible] mean charged F5_2871.SecTransfer.extend PacketHybrid.extend Circuit.overlay

/-- The public oracle can be planted after drawing both independent private
families. The observable includes every hidden-key probe on that same run. -/
theorem ideal_planted {D A:Type} [Fintype D] (E:Finset Query) (C:Seeds→Family→Circuit D E)
   (p:Prepared A) (success:A→Bool) :
   ideal E p success = mean (fun z:Seeds=>mean (fun l:Family=>mean (fun g:Words D=>mean (fun base:Words E=>
     let h:=F5_2871.SecTransfer.extend E ∅ ((C z l).overlay g base)
     indicator (success (evalWithAnswerFn h (p (z,l)))) + charged h (p (z,l)))))) := by
  let run (h:Hash) (z:Seeds) (l:Family):=indicator (success (evalWithAnswerFn h (p (z,l))))+charged h (p (z,l))
  have merge (t:E→Digest) (z:Seeds) :
    F5Caps2833.UniformPackets.avg (fun l:Family=>success (evalWithAnswerFn (PacketHybrid.extend E t) (p (z,l))))
       +mean (fun l:Family=>charged (PacketHybrid.extend E t) (p (z,l)))=
    mean (run (PacketHybrid.extend E t) z) := by
    rw [avg_indicator]
    exact (mean_add (fun l:Family=>indicator (success (evalWithAnswerFn (PacketHybrid.extend E t) (p (z,l)))))
      (fun l:Family=>charged (PacketHybrid.extend E t) (p (z,l)))).symm
  unfold ideal
  simp only [merge]
  rw [transpose3 (fun t z l=>run (PacketHybrid.extend E t) z l)]
  apply congrArg mean;funext z;apply congrArg mean;funext l
  exact for_tables E (C z l) (fun h=>run h z l)

#print axioms plant_mean
#print axioms ideal_planted
end
end ShrincsGolfCandidate.Caps2833.Security.LabelSession
