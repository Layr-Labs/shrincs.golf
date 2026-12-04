import ShrincsGolfCandidate.Wct5.Machine.GroupedNormalize

namespace ShrincsGolfCandidate.Wct5.Machine.GroupedNormalize
open ShrincsGolf RiscvZkvm.Rv64 GroupedWire GroupedScheme
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

private theorem base_slice (s : Short) (off n i : Nat) (hi : i<n) (hb : off+i<27488) :
    ((baseWire s).extractLsb' off n).getLsbD i = replayBit s (fun _ => 0) (off+i) := by
  simp only [BitVec.getLsbD_extractLsb',hi,decide_true,Bool.true_and,baseWire,bit_amend _ _ _ hb]

theorem normalized_a (s : Short) (a : Word)
    (ha : a = s.extractLsb' 27328 64) :
    word0 a = (baseWire s).extractLsb' 27328 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [base_slice _ _ _ _ hi (by omega),ha]
  interval_cases i <;> simp [word0,word1,word2,BitVec.getLsbD_or,BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_ushiftRight,BitVec.getLsbD_extractLsb',replayBit]

theorem normalized_m (s : Short) (a m : Word)
    (ha : a = s.extractLsb' 27328 64) (hm : m = s.extractLsb' 27392 64) :
    word1 a m = (baseWire s).extractLsb' 27392 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [base_slice _ _ _ _ hi (by omega),ha,hm]
  interval_cases i <;> simp [word0,word1,word2,BitVec.getLsbD_or,BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_ushiftRight,BitVec.getLsbD_extractLsb',replayBit]

theorem normalized_n (s : Short) (m n : Word)
    (hm : m = s.extractLsb' 27392 64) (hn : n.extractLsb' 0 24 = s.extractLsb' 27456 24) :
    (word2 m n).extractLsb' 0 32 = (baseWire s).extractLsb' 27456 32 := by
  have low (i : Nat) (hi : i<24) : n.getLsbD i = s.getLsbD (27456+i) := by
    have h := congrArg (fun v : BitVec 24 => v.getLsbD i) hn
    simpa only [BitVec.getLsbD_extractLsb',hi,decide_true,Bool.true_and,Nat.zero_add] using h
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [base_slice _ _ _ _ hi (by omega),hm]
  interval_cases i <;> simp [word0,word1,word2,BitVec.getLsbD_or,BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_ushiftRight,BitVec.getLsbD_extractLsb',replayBit] <;> first
    | exact low 0 (by decide)
    | exact low 1 (by decide)
    | exact low 2 (by decide)
    | exact low 3 (by decide)
    | exact low 4 (by decide)
    | exact low 5 (by decide)
    | exact low 6 (by decide)
    | exact low 7 (by decide)
    | exact low 8 (by decide)
    | exact low 9 (by decide)
    | exact low 10 (by decide)
    | exact low 11 (by decide)
    | exact low 12 (by decide)
    | exact low 13 (by decide)
    | exact low 14 (by decide)
    | exact low 15 (by decide)
    | exact low 16 (by decide)
    | exact low 17 (by decide)
    | exact low 18 (by decide)
    | exact low 19 (by decide)
    | exact low 20 (by decide)
    | exact low 21 (by decide)
    | exact low 22 (by decide)
    | exact low 23 (by decide)

end ShrincsGolfCandidate.Wct5.Machine.GroupedNormalize
