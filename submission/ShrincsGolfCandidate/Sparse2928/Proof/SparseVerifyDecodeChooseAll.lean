import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyDecodeChoose
namespace ShrincsGolfCandidate.Sparse2928.VerifyDecodeChoose
set_option maxRecDepth 32000
set_option maxHeartbeats 3000000
private theorem c0 : ∀ k : Fin 5, ∀ n : Fin 17, checked 0 k.val n.val=true := by decide +kernel
private theorem c1 : ∀ k : Fin 5, ∀ n : Fin 17, checked 1 k.val n.val=true := by decide +kernel
private theorem c2 : ∀ k : Fin 5, ∀ n : Fin 17, checked 2 k.val n.val=true := by decide +kernel
private theorem c3 : ∀ k : Fin 5, ∀ n : Fin 17, checked 3 k.val n.val=true := by decide +kernel
private theorem c4 : ∀ k : Fin 5, ∀ n : Fin 17, checked 4 k.val n.val=true := by decide +kernel
private theorem c5 : ∀ k : Fin 5, ∀ n : Fin 17, checked 5 k.val n.val=true := by decide +kernel
private theorem c6 : ∀ k : Fin 5, ∀ n : Fin 17, checked 6 k.val n.val=true := by decide +kernel
private theorem c7 : ∀ k : Fin 5, ∀ n : Fin 17, checked 7 k.val n.val=true := by decide +kernel
private theorem c8 : ∀ k : Fin 5, ∀ n : Fin 17, checked 8 k.val n.val=true := by decide +kernel
private theorem c9 : ∀ k : Fin 5, ∀ n : Fin 17, checked 9 k.val n.val=true := by decide +kernel
private theorem c10 : ∀ k : Fin 5, ∀ n : Fin 17, checked 10 k.val n.val=true := by decide +kernel
theorem certified (j : Fin 11) (k : Fin 5) (n : Fin 17) : checked j.val k.val n.val=true := by
  fin_cases j
  · exact c0 k n
  · exact c1 k n
  · exact c2 k n
  · exact c3 k n
  · exact c4 k n
  · exact c5 k n
  · exact c6 k n
  · exact c7 k n
  · exact c8 k n
  · exact c9 k n
  · exact c10 k n
end ShrincsGolfCandidate.Sparse2928.VerifyDecodeChoose
#print axioms ShrincsGolfCandidate.Sparse2928.VerifyDecodeChoose.certified
