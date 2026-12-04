import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignHtFields
namespace ShrincsGolfCandidate.Sparse2928.SignHtResult
open ShrincsGolf RiscvZkvm.Rv64 V3 Requests SignHtWalk
open _root_.Sparse2928.Digits
set_option maxHeartbeats 650000
set_option maxRecDepth 9000

theorem after (a:Word)(bound:0xfff258≤a.toNat)(s:Fin 180):nonlane a s:=by
  intro k eq;rw [eq,SignHtReduce.sigNat] at bound;have:=s.isLt;have:=k.isLt;omega

/-- All caller RAM remains available around the root, serialized node array and tree-local stack. -/
theorem unchanged (l:Fin 4) (a:Word) (room:a.toNat<0xff7960 ∨
    (0xffdee0≤a.toNat ∧ a.toNat<0xffe0d8) ∨ (0xffe0f0≤a.toNat ∧ a.toNat<0xffe178) ∨ 0xfff258≤a.toNat):
    keep l a:=by
  have away(s:Fin 180):nonlane a s:=by
    by_cases c:a.toNat<0xffe178
    · exact before a c s
    · exact after a (by omega) s
  exact ⟨by unfold external;omega,by unfold SignHtReturn.outside;omega,fun _=>away _,fun _ _=>away _⟩

theorem nodeOutside (l:Fin 4) (i:Fin 180) (k:Fin 3)
    (room:i.val < SignTreeEntry.cursor l ∨ SignTreeEntry.cursor l+htL l+htH l ≤ i.val):
    keep l (lane i k):=by
  have authIndex(j:Fin 10)(hj:j.val<htH l):(SignHtAuth.field l j).val=SignTreeEntry.cursor l+htL l+j.val:=by clear * - l j hj;revert l j;decide +kernel
  have htIndex(j:Fin (htL l)):(SignHtEnds.resultSlot j).val=SignTreeEntry.cursor l+j.val:=rfl
  refine ⟨?_,noRoot _ _,?_,?_⟩
  · unfold external;rw [SignHtReduce.sigNat];omega
  · intro j;apply SignHtReduce.distinctLanes;intro eq;have h:=congrArg Fin.val eq;rw [htIndex] at h;have:=j.isLt;omega
  · intro j hj;apply SignHtReduce.distinctLanes;intro eq;have h:=congrArg Fin.val eq;rw [authIndex j hj] at h;omega

end ShrincsGolfCandidate.Sparse2928.SignHtResult
#print axioms ShrincsGolfCandidate.Sparse2928.SignHtResult.unchanged
#print axioms ShrincsGolfCandidate.Sparse2928.SignHtResult.nodeOutside
