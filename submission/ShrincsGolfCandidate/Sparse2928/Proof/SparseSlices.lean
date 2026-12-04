import ShrincsGolfCandidate.Sparse2928.Proof.SparseMoments
namespace ShrincsGolfCandidate.Sparse2928

def part (s : GuardShape) (start count : Nat) :=
  packBatch s (((RankedWords.enumerate s.caps s.weight).drop start).take count)

def rest (s : GuardShape) (start : Nat) :=
  packBatch s ((RankedWords.enumerate s.caps s.weight).drop start)

theorem split_rest (s : GuardShape) (start count : Nat) : rest s start=part s start count+rest s (start+count) := by
  let ws:=RankedWords.enumerate s.caps s.weight
  have h:=congrArg (packBatch s) (List.take_append_drop count (ws.drop start))
  simpa only [rest,part,packBatch,ws,List.map_append,List.sum_append,List.drop_drop,Nat.add_comm] using h.symm

theorem rest_zero {n : Nat} (s : GuardShape) (h : (RankedWords.enumerate s.caps s.weight).length≤n) : rest s n=0 := by
  simp [rest,packBatch,List.drop_eq_nil_iff.mpr h]

theorem root_packed (s : GuardShape) : rest s 0=place schedule (fun c=>directIE s c.1 c.2) := by
  simpa only [rest,List.drop_zero] using packed_list s

end ShrincsGolfCandidate.Sparse2928
