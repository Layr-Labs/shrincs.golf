/-
SPEC-B: the frozen parameter set A39-3312 as a generic parameter record, its consistency with the
skeleton's parameters (`Skeleton/Params.lean`), and the three programs at the frozen set, in the types of
the contract. `Skeleton/Spec.lean` defines `layerMessage`, `Spec.keygen`, `Spec.sign`, `Spec.verify` as
these (M1).

Provisional: `frozen` belongs with SPEC-A's `Spec.Params`; it cites the skeleton's numerals and retypes
none of `big/SPEC.md` 9-11.
-/
import ShrincsGolfCandidate.BigRung.Spec.Verify
import ShrincsGolfCandidate.BigRung.Skeleton.Params

namespace ShrincsGolfCandidate.BigRung.Spec

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.BigRung.Skeleton (Layer layer LAYERS)

/-- A frozen layer: one radix for every chain, 128 pinned bits. -/
def ofLayer (L : Layer) : LayerP where
  h := L.height
  radices := List.replicate L.chains L.radix
  V := L.digitSum
  split := L.split
  ctrBits := L.counterBits
  loBits := 64
  hiBits := 64

/-- The frozen set A39-3312. -/
def frozen : Gen where
  layers := List.ofFn fun i : Fin LAYERS => ofLayer (layer i)
  kt := Skeleton.FOREST_TREES
  a := Skeleton.FOREST_HEIGHT
  child := Skeleton.child
  gateBits := Skeleton.GATE_BITS
  tau := Skeleton.GATE_THRESHOLD
  dctrBits := Skeleton.DIGEST_COUNTER_BITS
  S := Skeleton.SIGNATURE_BYTES
  pad := 8

theorem frozen_layer (i : Fin LAYERS) : frozen.layer i = ofLayer (layer i) := by
  revert i; decide

theorem frozen_d : frozen.d = LAYERS := rfl

theorem frozen_off (i : Fin LAYERS) : frozen.off i = Skeleton.offset i := by
  revert i; decide

theorem frozen_Htot : frozen.Htot = Skeleton.HYPERTREE_BITS := by decide

/-- The generic counts at the frozen set are SPEC-A's `NG`, `NH`, `NSETS` (`Spec/ChildCodec`). -/
theorem frozen_ncode : frozen.nsets = 21 ∧ frozen.ng = 528 ∧ frozen.nh = 20176 ∧
    frozen.ncode = Skeleton.CODEWORDS := by
  have hg : frozen.ng = 528 := ng_eq
  have hh : frozen.nh = 20176 := nh_eq
  have hs : frozen.nsets = 21 := nsets_eq
  refine ⟨hs, hg, hh, ?_⟩
  unfold Gen.ncode; rw [hg, hh, hs]; decide

theorem frozen_rb : frozen.rb = Skeleton.RANK_BITS := by
  unfold Gen.rb; rw [frozen_ncode.2.2.2]; decide

theorem frozen_layout :
    frozen.nslots = Skeleton.SLOTS ∧ frozen.tailBits = Skeleton.TAIL_BITS ∧
      frozen.S = frozen.pad * ((16 * frozen.nslots + (frozen.tailBits + 7) / 8 + frozen.pad - 1) / frozen.pad) := by
  decide

/-- `keygen` at the frozen set. -/
def keygenF (sk : SecretKey) : OracleComp HashSpec PublicKey := keygen frozen sk

/-- `sign` at the frozen set. -/
def signF (sk : SecretKey) (msg : Message) :
    OracleComp HashSpec (Option (Bytes Skeleton.SIGNATURE_BYTES)) := sign frozen sk msg

/-- `verify` at the frozen set. -/
def verifyF (msg : Message) (pk : PublicKey) (sig : Bytes Skeleton.SIGNATURE_BYTES) :
    OracleComp HashSpec Bool := verify frozen msg pk sig

/-- `layerMessage` at the frozen set. -/
def layerMessageF (hash : Hash) (sk : SecretKey) (i q : ℕ) : BitVec 128 := layerMessage frozen hash sk i q

end ShrincsGolfCandidate.BigRung.Spec
