import ShrincsGolfCandidate.V3.Selective2940Wire
import ShrincsGolfCandidate.V3.RvCommon

namespace ShrincsGolfCandidate.V3.Selective2940Loader
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Rv RvCommon Selective2940
set_option maxRecDepth 9000
set_option maxHeartbeats 600000
set_option exponentiation.threshold 30000

private theorem parts (s:Public):∃ m:BitVec 23384,∃ t:BitVec 16,∃ r:Salt,s=put m t r:=by
  let p:=splitAt 23384 128 s
  let q:=splitAt 16 112 p.2
  refine ⟨p.1,q.1,q.2,?_⟩
  change s=p.1 ++ (q.1 ++ q.2)
  rw [show q.1 ++ q.2=p.2 from join_split _]
  exact (@join_split 23384 128 s).symm

private theorem same (s:Public) (i:Nat) (hi:i < 112 ∨ (128 ≤ i ∧ i < 23512)):
    (widen s).getLsbD i=s.getLsbD i :=by
  obtain ⟨m,t,r,rfl⟩:=parts s
  rw [widen_put];unfold put
  simp only [BitVec.getLsbD_append]
  rcases hi with h|⟨h,k⟩
  · rw [if_pos (by omega : i<23512),if_pos (by omega : i<128),if_pos h]
    rw [if_pos (by omega : i<128),if_pos h]
  · simp only [if_pos k,if_neg (show ¬i<128 by omega)]

theorem word_other (s:Public) (off:Nat) (align:off%8=0) (bound:off<2941) (salt:off≠8) (last:off≠2936):
    s.extractLsb' (8*off) 64=(widen s).extractLsb' (8*off) 64:=by
  apply BitVec.eq_of_getLsbD_eq;intro i hi
  simp only [BitVec.getLsbD_extractLsb',decide_eq_true hi,Bool.true_and]
  exact (same _ _ (by omega)).symm

private theorem head_replace (a:Word):replaceHalfword a 3 0=(0#16) ++ (a.extractLsb' 0 48):=by
  apply BitVec.eq_of_getLsbD_eq;intro i hi
  simp only [BitVec.getLsbD_append,BitVec.getLsbD_extractLsb',BitVec.getLsbD_zero]
  interval_cases i <;> simp [replaceHalfword]
def tailStored (a b : Word) : Word :=
  let v : Word := (extractHalfword b 3).setWidth 64
  replaceByte (replaceByte a 3 (v.setWidth 8)) 4 ((v >>> (8 : Nat)).setWidth 8)

private theorem tail_replace (a b : Word) :
    tailStored a b=(a.extractLsb' 40 24) ++ ((b.extractLsb' 48 16) ++ (a.extractLsb' 0 24)) := by
  apply BitVec.eq_of_getLsbD_eq;intro i hi
  simp only [BitVec.getLsbD_append,BitVec.getLsbD_extractLsb']
  interval_cases i <;> simp [tailStored,replaceByte,extractHalfword]
theorem word_head (s:Public):
    replaceHalfword (s.extractLsb' 64 64) 3 0=(widen s).extractLsb' 64 64 :=by
  obtain ⟨m,t,r,rfl⟩:=parts s
  rw [head_replace,widen_put];unfold put
  apply BitVec.eq_of_getLsbD_eq;intro i hi
  simp only [BitVec.getLsbD_extractLsb',BitVec.getLsbD_append,BitVec.getLsbD_zero]
  by_cases h:i<48 <;> simp [h,hi,show 64+i<128 by omega,show 64+i<23512 by omega,show 64+i<112 ↔ i<48 by omega]
theorem word_last (s:Public):
    tailStored (s.extractLsb' 23488 64) (s.extractLsb' 64 64)=(widen s).extractLsb' 23488 64 :=by
  obtain ⟨m,t,r,rfl⟩:=parts s
  rw [tail_replace,widen_put];unfold put
  apply BitVec.eq_of_getLsbD_eq;intro i hi
  simp only [BitVec.getLsbD_extractLsb',BitVec.getLsbD_append]
  by_cases low:i<24
  · simp [low,show i<40 by omega,show 23488+i<23512 by omega,show ¬23488+i<128 by omega]
  by_cases middle:i<40
  · have e1:64+(48+(i-24))-112=23488+i-23512:=by omega
    simp [low,middle,show i-24<16 by omega,show 48+(i-24)<64 by omega,
      show 64+(48+(i-24))<128 by omega,show ¬64+(48+(i-24))<112 by omega,
      show ¬23488+i<23512 by omega,show i<64 by omega,e1]
  · have outM:23384≤23488+(40+(i-40))-128:=by omega
    have outT:16≤23488+i-23512:=by omega
    simp [low,middle,show i-40<24 by omega,show 40+(i-40)<64 by omega,
      show ¬23488+(40+(i-40))<128 by omega,show ¬23488+i<23512 by omega,
      BitVec.getLsbD_of_ge _ _ outM,BitVec.getLsbD_of_ge _ _ outT]

end ShrincsGolfCandidate.V3.Selective2940Loader
