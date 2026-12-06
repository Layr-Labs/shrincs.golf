import ShrincsGolfCandidate.Caps2833.Occupancy.Chronology
import ShrincsGolfCandidate.Caps2833.Occupancy.Compact

set_option Elab.async false
namespace F5Caps2833.Occupancy.Tape
open ShrincsGolfCandidate.F5_2871.OccOwner ShrincsGolfCandidate.F5_2871.OccFirewall
open ShrincsGolfCandidate.F5_2871.OccNumeric
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open Classical
def owner0 {I:Type} (r:Bool) (o:Batch I (Owner r)) : Path.OwnerState I :=
 (fun i=>⟨0,⟨(o.2 i).toNat%16,Nat.mod_lt _ (by decide)⟩⟩,⟨0,⟨o.1.toNat%16,Nat.mod_lt _ (by decide)⟩⟩)
def fieldDirect {I:Type} [Fintype I] (p:Site) (r:Bool) (z:Sorted I r) :Prop :=
 ∀j,directAt p r ((byRow I r).symm z) j

theorem full_direct_fixed {I:Type} [Fintype I] [DecidableEq I] (p:Site) (r:Bool)
 (a:Replay.Quotients r) (o:Batch I (Owner r)) (sp:Batch I (BitVec (spareWidth r))) :
 umean ((j:Fin 12)→XY I j) (fun f=>indicator (fieldDirect p r (o,f,sp)))
 ≤(Replay.midP r a).eval (owner0 r o).1 (owner0 r o).2 := by
   let R (j:Fin 12):=(mark I r false j).row
   let e:((j:Fin 12)→XY I j)≃((j:Fin 12)→(R j).Draw):=Equiv.piCongrRight (fun j=>(mark I r false j).draw)
   let pass (v:(j:Fin 12)→(R j).Draw):=indicator (Path.pass (Path.sequence 12 R) (owner0 r o) (Path.orderedEquiv 12 R v))
   calc _ ≤ umean _ (fun x=>pass (e x)) := by
              apply umean_mono;intro f
              by_cases h:fieldDirect p r (o,f,sp)
              · have hp:=full_path p r ((byRow I r).symm (o,f,sp)) h
                simp only [Equiv.apply_symm_apply] at hp
                have concrete : Path.pass (Path.sequence 12 R) (owner0 r o) (Path.orderedEquiv 12 R (e f)) := hp
                change indicator _ ≤ indicator _
                rw [indicator,if_pos h,indicator,if_pos concrete]
              · unfold indicator;rw [if_neg h];exact indicator_nonneg _
        _=umean _ pass:=umean_equiv e pass
        _=Path.success (Path.sequence 12 R) (owner0 r o):=Path.sequence_chance 12 R _
        _=_:=by rw [show Path.sequence 12 R=Path.fullRows (I:=I) r from mark_full r]
                exact Path.represents_full r a _

private def ownerFin (r:Bool) : Owner r ≃ Fin (2^ownerWidth r) := (finBits _).symm
private def firstOwner {I:Type} (r:Bool):Batch I (Owner r) ≃ Fin (2^ownerWidth r) × (I→Fin (2^ownerWidth r)) :=
 (ownerFin r).prodCongr (Equiv.arrowCongr (Equiv.refl _) (ownerFin r))

theorem full_direct_bound {I:Type} [Fintype I] [DecidableEq I] (p:Site) (r:Bool) (a:Replay.Quotients r) :
 umean (Sorted I r) (fun z=>indicator (fieldDirect p r z))
 ≤ interp (initial (Fintype.card I) (bins (2^ownerWidth r) (Fintype.card I)) (bins 1 (Fintype.card I)) (Replay.mid r (Fintype.card I))) := by
   let D:=2^ownerWidth r
   have large:2≤D:=by cases r <;> decide
   have small:D≤16:=by cases r <;> decide
   let P:=Replay.midP (I:=I) r a
   let g (x:Fin D × (I→Fin D)):=P.eval (fun i=>Round.startOwner small (x.2 i)) (Round.startOwner small x.1)
   have convert (o:Batch I (Owner r)):P.eval (owner0 r o).1 (owner0 r o).2=g (firstOwner r o) := by
       have own (v:Owner r): (⟨0,⟨v.toNat%16,Nat.mod_lt _ (by decide)⟩⟩:ShrincsGolfCandidate.F5_2871.OccOwner.Owner)=
             Round.startOwner small (ownerFin r v) := by
          congr 1;apply Fin.ext;exact Nat.mod_eq_of_lt (v.isLt.trans_le small)
       unfold g
       exact congrArg₂ P.eval (funext fun i=>own (o.2 i)) (own o.1)
   have budget:umean (Batch I (Owner r)) (fun o=>P.eval (owner0 r o).1 (owner0 r o).2)≤_ :=
      (le_of_eq ((umean_congr convert).trans ((umean_equiv (firstOwner r) g).trans (umean_prod g)))).trans
       (Round.startPrice D large small P)
   rw [show P.mat=Replay.mid r (Fintype.card I) from Replay.midP_mat r a] at budget
   apply le_trans _ budget
   rw [umean_prod]
   apply umean_mono;intro o
   rw [umean_prod,swap_average]
   haveI:Nonempty (Batch I (BitVec (spareWidth r))):=⟨0,fun _=>0⟩
   apply le_trans _ (le_of_eq (umean_const (Batch I (BitVec (spareWidth r))) _))
   exact umean_mono (fun sp=>full_direct_fixed p r a o sp)
#print axioms full_direct_fixed
#print axioms full_direct_bound
end
end F5Caps2833.Occupancy.Tape
