import ShrincsGolfCandidate.ShrincsSha2
import ShrincsGolfCandidate.ShrincsSecretSampling

/-! Joint law of the addresses and FORS leaf indices parsed from an actual fresh
256-bit H_msg answer. The 83 discarded bits remain available to the adversary. -/
namespace ShrincsGolfCandidate.ShrincsSecurityDigestUniform
open LegacyGolf OracleComp OracleSpec
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000

abbrev Position := BitVec 36 × BitVec 9
abbrev Indices := Fin 8 → BitVec 16
abbrev Fields := Position × Indices

/-- FIPS 205 digest split for (k, a) = (8, 16): message-digest bytes 0..15 in
big-endian order, tree bytes 16..20, leaf bytes 21..22. -/
def mdBits (a : BitVec 256) : BitVec 128 :=
  a.extractLsb' 0 8 ++ a.extractLsb' 8 8 ++ a.extractLsb' 16 8 ++ a.extractLsb' 24 8 ++ a.extractLsb' 32 8 ++ a.extractLsb' 40 8 ++ a.extractLsb' 48 8 ++ a.extractLsb' 56 8 ++ a.extractLsb' 64 8 ++ a.extractLsb' 72 8 ++ a.extractLsb' 80 8 ++ a.extractLsb' 88 8 ++ a.extractLsb' 96 8 ++ a.extractLsb' 104 8 ++ a.extractLsb' 112 8 ++ a.extractLsb' 120 8

def treeBits (a : BitVec 256) : BitVec 40 :=
  a.extractLsb' 128 8 ++ a.extractLsb' 136 8 ++ a.extractLsb' 144 8 ++ a.extractLsb' 152 8 ++ a.extractLsb' 160 8

def leafBits (a : BitVec 256) : BitVec 16 :=
  a.extractLsb' 168 8 ++ a.extractLsb' 176 8

def parse (a : BitVec 256) : Fields :=
  (((treeBits a).setWidth 36, (leafBits a).setWidth 9),
   fun i => (mdBits a).extractLsb' (128 - 16 * (i.val + 1)) 16)

def discarded (a : BitVec 256) : BitVec 83 :=
  a.extractLsb' 184 72 ++ a.extractLsb' 169 7 ++ a.extractLsb' 132 4

private def recover (field : Fields) (extra : BitVec 83) : BitVec 256 :=
  let w := field.2 0 ++ field.2 1 ++ field.2 2 ++ field.2 3 ++ field.2 4 ++
    field.2 5 ++ field.2 6 ++ field.2 7
  let t := field.1.1
  let l := field.1.2
  extra.extractLsb' 11 72 ++ l.extractLsb' 0 8 ++ extra.extractLsb' 4 7 ++ l.extractLsb' 8 1 ++
  t.extractLsb' 0 8 ++ t.extractLsb' 8 8 ++ t.extractLsb' 16 8 ++ t.extractLsb' 24 8 ++
  extra.extractLsb' 0 4 ++ t.extractLsb' 32 4 ++
  w.extractLsb' 0 8 ++ w.extractLsb' 8 8 ++ w.extractLsb' 16 8 ++ w.extractLsb' 24 8 ++ w.extractLsb' 32 8 ++ w.extractLsb' 40 8 ++ w.extractLsb' 48 8 ++ w.extractLsb' 56 8 ++ w.extractLsb' 64 8 ++ w.extractLsb' 72 8 ++ w.extractLsb' 80 8 ++ w.extractLsb' 88 8 ++ w.extractLsb' 96 8 ++ w.extractLsb' 104 8 ++ w.extractLsb' 112 8 ++ w.extractLsb' 120 8

private theorem recover_parse (a : BitVec 256) : recover (parse a) (discarded a) = a := by
  have extract_extract {w start outer len inner : Nat} (x : BitVec w)
      (h : inner + len ≤ outer) :
      (x.extractLsb' start outer).extractLsb' inner len =
        x.extractLsb' (start + inner) len := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp [hi, show inner + i < outer by omega, Nat.add_assoc]
  have h0 : (parse a).2 0 = (mdBits a).extractLsb' 112 16 := rfl
  have h1 : (parse a).2 1 = (mdBits a).extractLsb' 96 16 := rfl
  have h2 : (parse a).2 2 = (mdBits a).extractLsb' 80 16 := rfl
  have h3 : (parse a).2 3 = (mdBits a).extractLsb' 64 16 := rfl
  have h4 : (parse a).2 4 = (mdBits a).extractLsb' 48 16 := rfl
  have h5 : (parse a).2 5 = (mdBits a).extractLsb' 32 16 := rfl
  have h6 : (parse a).2 6 = (mdBits a).extractLsb' 16 16 := rfl
  have h7 : (parse a).2 7 = (mdBits a).extractLsb' 0 16 := rfl
  unfold recover
  rw [h0, h1, h2, h3, h4, h5, h6, h7]
  simp (config := {index := false}) (disch := decide) only [
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb',
    BitVec.extractLsb'_eq_self, Nat.reduceAdd]
  simp (config := {index := false}) (disch := decide) only [
    parse, discarded, mdBits, treeBits, leafBits, Nat.reduceAdd, Nat.reduceSub,
    BitVec.extractLsb'_setWidth_of_le, BitVec.extractLsb'_append_eq_of_add_le,
    BitVec.extractLsb'_append_eq_of_le, extract_extract, BitVec.extractLsb'_eq_self,
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb']

/-- These exact fields and the unused bits constitute a permutation of all
oracle replies. In particular, observing discarded bits adds no correlation. -/
theorem fields_and_discarded_uniform :
    𝒮[(fun a => (parse a, discarded a)) <$> ($ᵗ BitVec 256)] = 𝒮[$ᵗ (Fields × BitVec 83)] := by
  apply evalSPMF_map_bijective_uniform_cross
  apply (Fintype.bijective_iff_injective_and_card _).2
  constructor
  · intro a b eq
    have h := congrArg (fun p : Fields × BitVec 83 => recover p.1 p.2) eq
    simpa only [recover_parse] using h
  · norm_num [Fields, Position, Indices, Fintype.card_pi, Fintype.card_prod]

/-- Joint distribution used by the FORS occupancy model. -/
theorem fields_uniform : 𝒮[parse <$> ($ᵗ BitVec 256)] = 𝒮[$ᵗ Fields] := by
  have h := congrArg (fun d => Prod.fst <$> d) fields_and_discarded_uniform
  calc
    _ = 𝒮[Prod.fst <$> ((fun a => (parse a, discarded a)) <$> ($ᵗ BitVec 256))] := by
      simp only [Functor.map_map, Function.comp_def]
    _ = 𝒮[Prod.fst <$> ($ᵗ (Fields × BitVec 83))] := by simpa only [evalSPMF_map] using h
    _ = _ := evalSPMF_map_fst_uniformSample_prod

end ShrincsGolfCandidate.ShrincsSecurityDigestUniform
#print axioms ShrincsGolfCandidate.ShrincsSecurityDigestUniform.fields_uniform
