import ShrincsGolfCandidate.Caps2833.Occupancy.ThreeCost
import ShrincsGolfCandidate.Caps2833.Occupancy.ThreeCost
import ShrincsGolfCandidate.Caps2833.Occupancy.Compact

set_option Elab.async false
namespace F5Caps2833.Occupancy.Tape
open ShrincsGolfCandidate.F5_2871.OccOwner ShrincsGolfCandidate.F5_2871.OccFirewall
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open Classical
private theorem integrate {X S:Type} [Fintype X] (n:Nat) (R:Fin n→Path.Row S) (state:S)
 (draw:X≃((j:Fin n)→(R j).Draw)) (good:X→Prop)
 (h:∀x,good x→Path.pass (Path.sequence n R) state (Path.orderedEquiv n R (draw x))) :
 umean X (fun x=>indicator (good x)) ≤ Path.success (Path.sequence n R) state := by
   let f:=fun v=>if Path.pass (Path.sequence n R) state (Path.orderedEquiv n R v) then (1:ℚ) else 0
   calc _ ≤ umean _ (fun x=>f (draw x)) := by
            apply umean_mono;intro x
            by_cases g:good x
            · unfold indicator f;rw [if_pos g,if_pos (h x g)]
            · unfold indicator;rw [if_neg g]; exact indicator_nonneg _
        _=umean _ f:=umean_equiv draw f
        _=_:=Path.sequence_chance n R state

private theorem high_fixed {I:Type} [Fintype I] [DecidableEq I] (p:Site) (r:Bool) (q:Replay.Quotients r)
 (b:LowerBand I) (o:Batch I (Owner r)) (l:XY I (lastRow 5)) (sp:Batch I (BitVec (spareWidth r))) :
 umean (UpperBand I × XY I (firstRow 5)) (fun v=>indicator (onBand p r (halfDirect true) v.1 b (o,v.2,l,sp))) ≤
 (Replay.highP r q).eval (owner0 r o).1 (owner0 r o).2 := by
   let R (j:Fin 6):=(mark I r true (firstRow j)).row
   let d:UpperBand I × XY I (firstRow 5) ≃ ((j:Fin 6)→(R j).Draw):=(joinUpper I).trans (Equiv.piCongrRight (fun j=>(mark I r true (firstRow j)).draw))
   apply le_trans _ (le_of_eq (show Path.success (Path.sequence 6 R) (owner0 r o)=_ by
     rw [show Path.sequence 6 R=Path.highRows (I:=I) r from mark_upper r]
     exact Path.represents_high r q _))
   apply integrate 6 R (owner0 r o) d
   intro v hit
   let z:=(bands I r).symm (v.1,b,o,v.2,l,sp)
   have h:=upper_sorted p r z hit
   simp only [z,Equiv.apply_symm_apply] at h
   exact h

private theorem low_fixed {I:Type} [Fintype I] [DecidableEq I] (p:Site) (r:Bool) (q:Replay.Quotients r)
 (a:UpperBand I) (o:Batch I (Owner r)) (g:XY I (firstRow 5)) (sp:Batch I (BitVec (spareWidth r))) :
 let s:=lowOwner a g
 umean (LowerBand I × XY I (lastRow 5)) (fun v=>indicator (onBand p r (halfDirect false) a v.1 (o,g,v.2,sp))) ≤
 (Replay.lowP r q).eval (fun i=>Round.promote s.2 (s.1 i)) s.2 := by
   dsimp only
   let R (j:Fin 6):=(mark I r false (lastRow j)).row
   let s:=lowOwner a g
   let dest:Path.OwnerState I:=(fun i=>Round.promote s.2 (s.1 i),s.2)
   let d:LowerBand I × XY I (lastRow 5) ≃ ((j:Fin 6)→(R j).Draw):=(joinLower I).trans (Equiv.piCongrRight (fun j=>(mark I r false (lastRow j)).draw))
   have eq:Path.sequence 6 R=Path.lowRows (I:=I) r:=mark_low r
   apply le_trans _ (le_of_eq (show Path.success (Path.sequence 6 R) dest=_ by
     rw [eq];exact Path.represents_low r q _))
   apply integrate 6 R dest d
   intro v hit
   let z:=(bands I r).symm (a,v.1,o,g,v.2,sp)
   have h:=lower_sorted p r z hit
   simp only [z,Equiv.apply_symm_apply] at h
   let w:=Path.orderedEquiv 6 R (d v)
   have promote : ∀u:Path.Tape (Path.sequence 6 R),Path.pass (Path.sequence 6 R) s u→Path.pass (Path.sequence 6 R) dest u := by
      rw [eq]
      exact fun _ pass=>low_promoted r s _ pass
   exact promote w h
#print axioms high_fixed
#print axioms low_fixed
end
end F5Caps2833.Occupancy.Tape
