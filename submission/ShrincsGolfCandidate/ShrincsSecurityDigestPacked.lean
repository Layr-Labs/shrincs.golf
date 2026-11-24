import ShrincsGolfCandidate.ShrincsForsParsing
import ShrincsGolfCandidate.ShrincsSecretSampling

/-! Joint law of the addresses and FORS leaf indices parsed from an actual fresh
256-bit H_msg answer. The 81 discarded bits remain available to the adversary. -/
namespace ShrincsGolfCandidate.ShrincsSecurityDigestUniform
open ShrincsGolf OracleComp OracleSpec ShrincsForsIndices
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000

abbrev Position := BitVec 36 × BitVec 9
abbrev Indices := Fin 10 → BitVec 13
abbrev Fields := Position × Indices

def parse (a : BitVec 256) : Fields :=
  (((ShrincsVerifyDigest.treeWord (a.extractLsb' 128 64)).setWidth 36,
    (ShrincsVerifyDigest.leafWord (a.extractLsb' 128 64)).setWidth 9),
   fun i => (digestBits a).extractLsb' (136 - 13 * (i.val + 1)) 13)

def discarded (a : BitVec 256) : BitVec 81 :=
  a.extractLsb' 192 64 ++ a.extractLsb' 177 7 ++ a.extractLsb' 140 4 ++ a.extractLsb' 128 6

private def recover (field : Fields) (extra : BitVec 81) : BitVec 256 :=
  let w := field.2 0 ++ field.2 1 ++ field.2 2 ++ field.2 3 ++ field.2 4 ++
    field.2 5 ++ field.2 6 ++ field.2 7 ++ field.2 8 ++ field.2 9 ++ extra.extractLsb' 0 6
  let t := field.1.1
  let l := field.1.2
  extra.extractLsb' 17 64 ++ l.extractLsb' 0 8 ++ extra.extractLsb' 10 7 ++ l.extractLsb' 8 1 ++
  t.extractLsb' 0 8 ++ t.extractLsb' 8 8 ++ t.extractLsb' 16 8 ++ t.extractLsb' 24 8 ++
  extra.extractLsb' 6 4 ++ t.extractLsb' 32 4 ++
  w.extractLsb' 0 8 ++ w.extractLsb' 8 8 ++ w.extractLsb' 16 8 ++ w.extractLsb' 24 8 ++
  w.extractLsb' 32 8 ++ w.extractLsb' 40 8 ++ w.extractLsb' 48 8 ++ w.extractLsb' 56 8 ++
  w.extractLsb' 64 8 ++ w.extractLsb' 72 8 ++ w.extractLsb' 80 8 ++ w.extractLsb' 88 8 ++
  w.extractLsb' 96 8 ++ w.extractLsb' 104 8 ++ w.extractLsb' 112 8 ++ w.extractLsb' 120 8 ++ w.extractLsb' 128 8

private theorem recover_parse (a : BitVec 256) : recover (parse a) (discarded a) = a := by
  have h0 : (parse a).2 0 = (digestBits a).extractLsb' 123 13 := rfl
  have h1 : (parse a).2 1 = (digestBits a).extractLsb' 110 13 := rfl
  have h2 : (parse a).2 2 = (digestBits a).extractLsb' 97 13 := rfl
  have h3 : (parse a).2 3 = (digestBits a).extractLsb' 84 13 := rfl
  have h4 : (parse a).2 4 = (digestBits a).extractLsb' 71 13 := rfl
  have h5 : (parse a).2 5 = (digestBits a).extractLsb' 58 13 := rfl
  have h6 : (parse a).2 6 = (digestBits a).extractLsb' 45 13 := rfl
  have h7 : (parse a).2 7 = (digestBits a).extractLsb' 32 13 := rfl
  have h8 : (parse a).2 8 = (digestBits a).extractLsb' 19 13 := rfl
  have h9 : (parse a).2 9 = (digestBits a).extractLsb' 6 13 := rfl
  unfold recover
  rw [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9]
  have last : (discarded a).extractLsb' 0 6 = (digestBits a).extractLsb' 0 6 := by
    simp (config := {index := false}) (disch := decide) only [discarded, digestBits,
      BitVec.extractLsb'_append_eq_of_add_le, ShrincsDigestPosition.extract_extract,
      Nat.reduceAdd]
  rw [last]
  simp (config := {index := false}) (disch := decide) only [BitVec.extractLsb'_append_extractLsb'_eq_extractLsb',
    BitVec.extractLsb'_eq_self, Nat.reduceAdd]
  simp (config := {index := false}) (disch := decide) only [parse, discarded, digestBits,
    ShrincsVerifyDigest.treeWord, ShrincsVerifyDigest.leafWord, Nat.reduceAdd, Nat.reduceSub,
    BitVec.extractLsb'_setWidth_of_le, BitVec.extractLsb'_append_eq_of_add_le,
    BitVec.extractLsb'_append_eq_of_le, ShrincsDigestPosition.extract_extract, BitVec.extractLsb'_eq_self,
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb']

/-- These exact fields and the unused bits constitute a permutation of all
oracle replies. In particular, observing discarded bits adds no correlation. -/
theorem fields_and_discarded_uniform :
    𝒮[(fun a => (parse a, discarded a)) <$> ($ᵗ BitVec 256)] = 𝒮[$ᵗ (Fields × BitVec 81)] := by
  apply evalSPMF_map_bijective_uniform_cross
  apply (Fintype.bijective_iff_injective_and_card _).2
  constructor
  · intro a b eq
    have h := congrArg (fun p : Fields × BitVec 81 => recover p.1 p.2) eq
    simpa only [recover_parse] using h
  · norm_num [Fields, Position, Indices, Fintype.card_pi, Fintype.card_prod]

/-- Joint distribution used by the FORS occupancy model. -/
theorem fields_uniform : 𝒮[parse <$> ($ᵗ BitVec 256)] = 𝒮[$ᵗ Fields] := by
  have h := congrArg (fun d => Prod.fst <$> d) fields_and_discarded_uniform
  calc
    _ = 𝒮[Prod.fst <$> ((fun a => (parse a, discarded a)) <$> ($ᵗ BitVec 256))] := by
      simp only [Functor.map_map, Function.comp_def]
    _ = 𝒮[Prod.fst <$> ($ᵗ (Fields × BitVec 81))] := by simpa only [evalSPMF_map] using h
    _ = _ := evalSPMF_map_fst_uniformSample_prod

end ShrincsGolfCandidate.ShrincsSecurityDigestUniform
#print axioms ShrincsGolfCandidate.ShrincsSecurityDigestUniform.fields_uniform
