import ShrincsGolfCandidate.Sparse2928.Proof.SparseLowerHonestIndices
import ShrincsGolfCandidate.Sparse2928.Proof.SparseLowerHonestForest
import ShrincsGolfCandidate.Sparse2928.Proof.SparseLowerBackOuter
namespace ShrincsGolfCandidate.Sparse2928.LowerSecurity.Honest
open ShrincsGolf OracleComp V3.Requests PublicSign PublicVerify
attribute [local irreducible] forestSign plantRef
theorem terminal_slot (w : Words) (base : Hash) (sk : SecretKey) (t : SampleTape.Fields) (j : Fin 4) :
    (run (plantRef (Frames.seed sk) w base) (forestSign sk t)).2.getD j.val zero =
      loNode129 (w (startPoint .terminal (SampleTape.terminalRow t) j)) := by
  rw [forest_eq]
  change (((rowLabels w t .terminal++chunks w t 10)++_).getD j.val zero)=_
  have lt:(rowLabels w t .terminal).length=4:=row_len w t .terminal
  rw [List.getD_append _ _ _ _ (by rw [List.length_append,lt];omega),List.getD_append _ _ _ _ (by omega)]
  exact row_slot w t .terminal j

theorem middle_slot (w : Words) (base : Hash) (sk : SecretKey) (t : SampleTape.Fields) (s : Fin 10) (j : Fin 5) :
    (run (plantRef (Frames.seed sk) w base) (forestSign sk t)).2.getD (4+5*(9-s.val)+j.val) zero =
      loNode129 (w (startPoint (.middle s) (SampleTape.middleRow t s) j)) := by
  rw [forest_eq]
  change (((rowLabels w t .terminal++chunks w t 10)++_).getD _ zero)=_
  have lt:(rowLabels w t .terminal).length=4:=row_len w t .terminal
  have lm: (chunks w t 10).length=50:=chunks_len w t 10
  rw [List.getD_append _ _ _ _ (by rw [List.length_append,lt,lm];omega),List.getD_append_right _ _ _ _ (by omega),
    lt,show 4+5*(9-s.val)+j.val-4=5*(10-1-s.val)+j.val by omega,chunks_at w t s j 10 s.isLt (le_refl _)]
  exact row_slot w t (.middle s) j

theorem outer_slot (w : Words) (base : Hash) (sk : SecretKey) (t : SampleTape.Fields) (j : Fin 6) :
    (run (plantRef (Frames.seed sk) w base) (forestSign sk t)).2.getD (54+j.val) zero=
      outerNode w t.1 j.val (((initialSlot t).val/2^j.val)^^^1) := by
  rw [forest_eq]
  change (((rowLabels w t .terminal++chunks w t 10)++_).getD _ zero)=_
  have len:(rowLabels w t .terminal++chunks w t 10).length=54:=by
    rw [List.length_append,row_len,chunks_len];rfl
  rw [List.getD_append_right _ _ _ _ (by omega),len,show 54+j.val-54=j.val by omega]
  simpa only [Nat.zero_add] using path_at (outerNode w t.1) 6 0 (initialSlot t).val j

theorem outer_slot_at (w : Words) (base : Hash) (sk : SecretKey) (t : SampleTape.Fields) (j : Fin 6) :
    (run (plantRef (Frames.seed sk) w base) (forestSign sk t)).2.getD (54+j.val) zero=
      Frames.asWide (loNode (w (outerAt t.1 (outerMate (outerIndex (initialSlot t) j.val)) j))) := by
  rw [outer_slot]
  exact congrArg (fun s=>Frames.asWide (loNode (w s))) (outer_site_at t.1 j (outerMate (outerIndex (initialSlot t) j.val)))

end ShrincsGolfCandidate.Sparse2928.LowerSecurity.Honest
#print axioms ShrincsGolfCandidate.Sparse2928.LowerSecurity.Honest.terminal_slot
#print axioms ShrincsGolfCandidate.Sparse2928.LowerSecurity.Honest.middle_slot
#print axioms ShrincsGolfCandidate.Sparse2928.LowerSecurity.Honest.outer_slot_at
