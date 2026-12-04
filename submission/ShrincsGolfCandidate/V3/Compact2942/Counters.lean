import ShrincsGolfCandidate.V3.Compact2942.Colex
import Mathlib.Data.BitVec

namespace ShrincsGolfCandidate.V3.Compact2942.Counters
open ShrincsGolfCandidate.V3.Compact2942.Colex
set_option maxHeartbeats 800000

structure Raw where
  c0 : Nat
  c1 : Nat
  c2 : Nat
  c3 : Nat
  deriving DecidableEq, Repr

/-- The fields are in increasing bit order on the wire. -/
structure Packed where
  l0 : BitVec 11
  l1 : BitVec 11
  l2 : BitVec 11
  l3 : BitVec 11
  mixed : BitVec 34
  deriving DecidableEq, Repr

def highs (v : Raw) : Highs := ⟨v.c0 / 409600, v.c1 / 434176, v.c2 / 475136, v.c3 / 311296⟩
def packable (v : Raw) : Prop := Fits (highs v)
instance (v : Raw) : Decidable (packable v) := inferInstanceAs (Decidable (Fits _))

def word (v : Raw) : Nat := (v.c0 / 8192) % 50 + 50 * ((v.c1 / 8192) % 53 +
  53 * ((v.c2 / 8192) % 58 + 58 * ((v.c3 / 16384) % 19 + 19 * rank (bars (highs v)))))

def encode (v : Raw) : Packed := ⟨BitVec.ofNat 11 (v.c0 / 4), BitVec.ofNat 11 (v.c1 / 4),
  BitVec.ofNat 11 (v.c2 / 4), BitVec.ofNat 11 (v.c3 / 8), BitVec.ofNat 34 (word v)⟩

/-- Base counters (multiples of 4, 4, 4, 8 respectively) decoded from the compact trailer. -/
def decode (p : Packed) : Raw :=
  let u := p.mixed.toNat
  let h := Colex.decode (u / 2920300)
  ⟨4 * p.l0.toNat + 8192 * (u % 50 + 50 * h.h0),
   4 * p.l1.toNat + 8192 * (u / 50 % 53 + 53 * h.h1),
   4 * p.l2.toNat + 8192 * (u / 2650 % 58 + 58 * h.h2),
   8 * p.l3.toNat + 16384 * (u / 153700 % 19 + 19 * h.h3)⟩

def decodeWith (p : Packed) (o0 o1 o2 : Fin 4) (o3 : Fin 8) : Raw :=
  let b := decode p
  ⟨b.c0 + o0.val, b.c1 + o1.val, b.c2 + o2.val, b.c3 + o3.val⟩

theorem decode_mod (p : Packed) :
    (decode p).c0 % 4 = 0 ∧ (decode p).c1 % 4 = 0 ∧ (decode p).c2 % 4 = 0 ∧ (decode p).c3 % 8 = 0 := by
  simp only [decode]
  omega

theorem decodeWith_encode (v : Raw) (good : packable v) :
    decodeWith (encode v) ⟨v.c0 % 4, Nat.mod_lt _ (by decide)⟩ ⟨v.c1 % 4, Nat.mod_lt _ (by decide)⟩
      ⟨v.c2 % 4, Nat.mod_lt _ (by decide)⟩ ⟨v.c3 % 8, Nat.mod_lt _ (by decide)⟩ = v := by
  have r := bounded _ good
  change rank (bars (highs v)) < 3876 at r
  have size : word v < 2 ^ 34 := by unfold word; omega
  have split : word v / 2920300 = rank (bars (highs v)) := by unfold word; omega
  simp only [decodeWith, decode, encode, BitVec.toNat_ofNat, Nat.mod_eq_of_lt size, split, decode_rank _ good]
  cases v
  simp only [word, highs, Raw.mk.injEq]
  omega

theorem decode_encode (v : Raw) (good : packable v) :
    decode (encode v) = ⟨v.c0 - v.c0 % 4, v.c1 - v.c1 % 4, v.c2 - v.c2 % 4, v.c3 - v.c3 % 8⟩ := by
  have h := decodeWith_encode v good
  cases hd : decode (encode v) with
  | mk a b c d =>
    cases v with
    | mk v0 v1 v2 v3 =>
      simp only [decodeWith, hd, Raw.mk.injEq] at h ⊢
      omega

def valid (p : Packed) : Prop := p.mixed.toNat / 2920300 < 3876
instance (p : Packed) : Decidable (valid p) := inferInstanceAs (Decidable (_ < _))

theorem encode_decodeWith (p : Packed) (good : valid p) (o0 o1 o2 : Fin 4) (o3 : Fin 8) :
    encode (decodeWith p o0 o1 o2 o3) = p := by
  let h := Colex.decode (p.mixed.toNat / 2920300)
  have spec := decode_spec _ good
  have spec2 : rank (bars h) = p.mixed.toNat / 2920300 := spec.2
  have small0 := p.l0.isLt; have small1 := p.l1.isLt; have small2 := p.l2.isLt; have small3 := p.l3.isLt
  have ho0 := o0.isLt; have ho1 := o1.isLt; have ho2 := o2.isLt; have ho3 := o3.isLt
  have sm := p.mixed.isLt
  have hi : highs (decodeWith p o0 o1 o2 o3) = h := by
    cases eh : h with
    | mk a b c d =>
      change Colex.decode (p.mixed.toNat / 2920300) = _ at eh
      simp only [decodeWith, decode, eh, highs, Highs.mk.injEq]; omega
  have w : word (decodeWith p o0 o1 o2 o3) = p.mixed.toNat := by
    unfold word
    rw [hi, spec2]
    simp only [decodeWith, decode]; omega
  cases p with | mk a b c d m =>
    unfold encode
    rw [Packed.mk.injEq]
    refine ⟨BitVec.eq_of_toNat_eq ?_, BitVec.eq_of_toNat_eq ?_, BitVec.eq_of_toNat_eq ?_,
      BitVec.eq_of_toNat_eq ?_, BitVec.eq_of_toNat_eq ?_⟩
    all_goals first
      | (rw [w]; exact BitVec.toNat_ofNat _ _ |>.trans (Nat.mod_eq_of_lt sm))
      | (simp only [BitVec.toNat_ofNat, decodeWith, decode]; omega)

theorem valid_encode (v : Raw) (hv : packable v) : valid (encode v) := by
  have rankBound := bounded _ hv
  change rank (bars (highs v)) < 3876 at rankBound
  have sm : word v < 2 ^ 34 := by unfold word; omega
  unfold valid encode
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt sm]
  unfold word
  omega

theorem packable_decodeWith (p : Packed) (hp : valid p) (o0 o1 o2 : Fin 4) (o3 : Fin 8) :
    packable (decodeWith p o0 o1 o2 o3) := by
  have a := p.l0.isLt; have b := p.l1.isLt; have c := p.l2.isLt; have d := p.l3.isLt
  have ho0 := o0.isLt; have ho1 := o1.isLt; have ho2 := o2.isLt; have ho3 := o3.isLt
  have same : highs (decodeWith p o0 o1 o2 o3) = Colex.decode (p.mixed.toNat / 2920300) := by
    cases eq : Colex.decode (p.mixed.toNat / 2920300) with
    | mk x y z t =>
      simp only [decodeWith, decode, eq, highs, Highs.mk.injEq]
      omega
  unfold packable
  rw [same]
  exact (decode_spec _ hp).1

end ShrincsGolfCandidate.V3.Compact2942.Counters
