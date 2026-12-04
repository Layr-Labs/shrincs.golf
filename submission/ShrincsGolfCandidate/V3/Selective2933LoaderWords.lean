import ShrincsGolfCandidate.V3.Selective2933Wire
import ShrincsGolfCandidate.V3.RvCommon

namespace ShrincsGolfCandidate.V3.Selective2933Loader
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Rv RvCommon Selective2933
set_option maxRecDepth 9000
set_option maxHeartbeats 600000
set_option exponentiation.threshold 30000

private theorem parts (s:Public):∃ m:BitVec 23336,∃ t:BitVec 16,∃ r:Salt,s=put m t r:=by
  let p:=splitAt 23336 128 s
  let q:=splitAt 16 112 p.2
  refine ⟨p.1,q.1,q.2,?_⟩
  change s=p.1 ++ (q.1 ++ q.2)
  rw [show q.1 ++ q.2=p.2 from join_split _]
  exact (@join_split 23336 128 s).symm

private theorem same (s:Public) (i:Nat) (hi:i < 112 ∨ (128 ≤ i ∧ i < 23464)):
    (widen s).getLsbD i=s.getLsbD i :=by
  obtain ⟨m,t,r,rfl⟩:=parts s
  rw [widen_put];unfold put
  simp only [BitVec.getLsbD_append]
  rcases hi with h|⟨h,k⟩
  · rw [if_pos (by omega : i<23464),if_pos (by omega : i<128),if_pos h]
    rw [if_pos (by omega : i<128),if_pos h]
  · simp only [if_pos k,if_neg (show ¬i<128 by omega)]

theorem word_other (s:Public) (off:Nat) (align:off%8=0) (bound:off<2935) (salt:off≠8) (last:off≠2928):
    s.extractLsb' (8*off) 64=(widen s).extractLsb' (8*off) 64:=by
  apply BitVec.eq_of_getLsbD_eq;intro i hi
  simp only [BitVec.getLsbD_extractLsb',decide_eq_true hi,Bool.true_and]
  by_cases big:8*off+i<23464
  · exact (same _ _ (by omega)).symm
  · have o1:2928<off:=by omega
    rw [BitVec.getLsbD_of_ge s _ (by omega),BitVec.getLsbD_of_ge _ _ (by omega)]

/-- The loader clears the top 16 bits of the salt word. -/
def headForm (a:Word):Word:=(a <<< (16:Nat)) >>> (16:Nat)
/-- The loader keeps the 40 public bits of the last word and restores the two moved bytes. -/
def lastForm (a b:Word):Word:=((a <<< (24:Nat)) >>> (24:Nat)) ||| ((b >>> (48:Nat)) <<< (40:Nat))

theorem word_head (s:Public):
    headForm (s.extractLsb' 64 64)=(widen s).extractLsb' 64 64 :=by
  obtain ⟨m,t,r,rfl⟩:=parts s
  rw [widen_put];unfold put headForm
  apply BitVec.eq_of_getLsbD_eq;intro i hi
  simp only [BitVec.getLsbD_extractLsb',BitVec.getLsbD_append,BitVec.getLsbD_zero,
    BitVec.getLsbD_ushiftRight,BitVec.getLsbD_shiftLeft]
  by_cases h:i<48
  · simp [h,hi,show 64+i<128 by omega,show 64+i<23464 by omega,show 64+i<112 by omega,
      show 16+i<64 by omega,show ¬16+i<16 by omega]
  · simp [h,hi,show 64+i<128 by omega,show 64+i<23464 by omega,show ¬64+i<112 by omega]
    omega

theorem word_last (s:Public):
    lastForm (s.extractLsb' 23424 64) (s.extractLsb' 64 64)=(widen s).extractLsb' 23424 64 :=by
  obtain ⟨m,t,r,rfl⟩:=parts s
  rw [widen_put];unfold put lastForm
  apply BitVec.eq_of_getLsbD_eq;intro i hi
  simp only [BitVec.getLsbD_extractLsb',BitVec.getLsbD_append,BitVec.getLsbD_or,
    BitVec.getLsbD_ushiftRight,BitVec.getLsbD_shiftLeft]
  interval_cases i <;> simp

end ShrincsGolfCandidate.V3.Selective2933Loader
