import ShrincsGolfCandidate.V3.LongSpec

namespace ShrincsGolfCandidate.V3.Spec

open ShrincsGolf Requests RiscvZkvm.Rv64

open private extract_word_encodeSigLong from ShrincsGolfCandidate.V3.LongSpec
attribute [local irreducible] Spec.encodeSigLong Requests.packWords

theorem prefixWords (s : Sig) :
    (encodeSigLong s).extractLsb' 0 23296 =
      packWords 364 (fun k => sigWord s ⟨k.val, by have := k.isLt; omega⟩) := by
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  let i : Fin 364 := ⟨b / 64, by omega⟩
  let j : Fin 368 := ⟨i.val, by have := i.isLt; omega⟩
  have full := extract_word_encodeSigLong s j
  have low := unpackWord_packWords (fun k : Fin 364 => sigWord s ⟨k.val, by have := k.isLt; omega⟩) i
  have same := congrArg (fun x : Word => x.getLsbD (b % 64)) (full.trans low.symm)
  change (((encodeSigLong s).extractLsb' (64 * (b / 64)) 64).getLsbD (b % 64)) =
    (((packWords 364 _).extractLsb' (64 * (b / 64)) 64).getLsbD (b % 64)) at same
  simpa only [BitVec.getLsbD_extractLsb', show b % 64 < 64 by omega, hb, decide_true,
    Bool.true_and, Nat.zero_add, show 64 * (b / 64) + b % 64 = b by omega] using same


end ShrincsGolfCandidate.V3.Spec
