import ShrincsGolfCandidate.V3.Compact2943.Colex
import Mathlib.Data.BitVec

namespace ShrincsGolfCandidate.V3.Compact2943.Counters
open ShrincsGolfCandidate.V3.Compact2943.Colex
set_option maxHeartbeats 800000

structure Raw where
  c0 : Nat
  c1 : Nat
  c2 : Nat
  c3 : Nat
  deriving DecidableEq, Repr

/-- The fields are in increasing bit order on the wire. -/
structure Packed where
  l0 : BitVec 13
  l1 : BitVec 13
  l2 : BitVec 13
  l3 : BitVec 13
  mixed : BitVec 34
  deriving DecidableEq, Repr

def highs (v : Raw) : Highs := ⟨v.c0/376832,v.c1/458752,v.c2/425984,v.c3/270336⟩
def packable (v : Raw) : Prop := Fits (highs v)
instance (v : Raw) : Decidable (packable v) := inferInstanceAs (Decidable (Fits _))

def word (v : Raw) : Nat := (v.c0/8192)%46 + 46*((v.c1/8192)%56 +
  56*((v.c2/8192)%52 + 52*((v.c3/8192)%33 + 33*rank (bars (highs v)))))

def encode (v : Raw) : Packed := ⟨BitVec.ofNat 13 v.c0, BitVec.ofNat 13 v.c1,
  BitVec.ofNat 13 v.c2, BitVec.ofNat 13 v.c3, BitVec.ofNat 34 (word v)⟩

def decode (p : Packed) : Raw :=
  let u := p.mixed.toNat
  let h := Colex.decode (u/4420416)
  ⟨p.l0.toNat + 8192*(u%46+46*h.h0), p.l1.toNat + 8192*(u/46%56+56*h.h1),
   p.l2.toNat + 8192*(u/2576%52+52*h.h2), p.l3.toNat + 8192*(u/133952%33+33*h.h3)⟩

theorem decode_encode (v : Raw) (good : packable v) : decode (encode v)=v := by
  have r := bounded _ good
  change rank (bars (highs v)) < 3876 at r
  have size : word v < 2^34 := by unfold word;omega
  have split : word v / 4420416 = rank (bars (highs v)) := by unfold word;omega
  simp only [decode,encode,BitVec.toNat_ofNat,Nat.mod_eq_of_lt size,split,decode_rank _ good]
  cases v
  simp only [word,highs,Raw.mk.injEq]
  omega

def valid (p : Packed) : Prop := p.mixed.toNat / 4420416 < 3876
instance (p : Packed) : Decidable (valid p) := inferInstanceAs (Decidable (_ < _))

theorem encode_decode (p : Packed) (good : valid p) : encode (decode p) = p := by
  let h := Colex.decode (p.mixed.toNat / 4420416)
  have spec := decode_spec _ good
  have spec2 : rank (bars h) = p.mixed.toNat/4420416 := spec.2
  have small0 := p.l0.isLt
  have small1 := p.l1.isLt
  have small2 := p.l2.isLt
  have small3 := p.l3.isLt
  have sm := p.mixed.isLt
  have hi : highs (decode p) = h := by
    cases eh : h with
    | mk a b c d =>
      change Colex.decode (p.mixed.toNat / 4420416) = _ at eh
      simp only [decode,eh,highs,Highs.mk.injEq]; omega
  have w : word (decode p) = p.mixed.toNat := by
    unfold word
    rw [hi,spec2]
    simp only [decode]; omega
  cases p with | mk a b c d m =>
    unfold encode
    rw [Packed.mk.injEq]
    refine ⟨BitVec.eq_of_toNat_eq ?_,BitVec.eq_of_toNat_eq ?_,BitVec.eq_of_toNat_eq ?_,
      BitVec.eq_of_toNat_eq ?_,BitVec.eq_of_toNat_eq ?_⟩
    all_goals first | (rw [w]; exact BitVec.toNat_ofNat _ _ |>.trans (Nat.mod_eq_of_lt sm)) | (simp only [BitVec.toNat_ofNat,decode]; omega)

theorem valid_encode (v : Raw) (hv : packable v) : valid (encode v) := by
  have rankBound := bounded _ hv
  change rank (bars (highs v)) < 3876 at rankBound
  have sm : word v < 2^34 := by unfold word;omega
  unfold valid encode
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt sm]
  unfold word
  omega

theorem packable_decode (p : Packed) (hp : valid p) : packable (decode p) := by
  have a := p.l0.isLt
  have b := p.l1.isLt
  have c := p.l2.isLt
  have d := p.l3.isLt
  have same : highs (decode p) = Colex.decode (p.mixed.toNat / 4420416) := by
    cases eq : Colex.decode (p.mixed.toNat / 4420416) with
    | mk x y z t =>
      simp only [decode,eq,highs,Highs.mk.injEq]
      omega
  unfold packable
  rw [same]
  exact (decode_spec _ hp).1

end ShrincsGolfCandidate.V3.Compact2943.Counters
