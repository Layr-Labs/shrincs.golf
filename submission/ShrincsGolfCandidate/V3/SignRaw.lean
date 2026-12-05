import ShrincsGolfCandidate.V3.Spec
import ShrincsGolfCandidate.V3.WireViews
import ShrincsGolfCandidate.V3.SignCommon
import ShrincsGolfCandidate.V3.RvCommon

namespace ShrincsGolfCandidate.V3.SignWire

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Spec CounterWire SignCommon Requests

set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

attribute [local irreducible] CounterWire.readLong Spec.encodeSigLong Spec.sigFtsTop Spec.sigWotsTop

def sigRaw (s : Sig) : Raw :=
  ⟨s.ctrFts, (s.ht 0).ctr, (s.ht 1).ctr, (s.ht 2).ctr, (s.ht 3).ctr⟩

def sigPayload (s : Sig) : Payload :=
  ⟨(encodeSigLong s).extractLsb' 0 23296, sigWotsTop s 2 ++ sigWotsTop s 0,
    sigWotsTop s 3 ++ sigWotsTop s 1, sigFtsTop s⟩

private theorem sameRaw (x y : Raw) (eq : ∀ i, raw x i = raw y i) : x = y :=
  Raw.ext (BitVec.eq_of_toNat_eq (eq 0)) (BitVec.eq_of_toNat_eq (eq 1))
    (BitVec.eq_of_toNat_eq (eq 2)) (BitVec.eq_of_toNat_eq (eq 3)) (BitVec.eq_of_toNat_eq (eq 4))

private theorem sigRaw_counter (s : Sig) (i : Fin 5) : raw (sigRaw s) i = counterAt s i := rfl

theorem raw_encoding (s : Sig) : (readLong (encodeSigLong s)).2 = sigRaw s :=
  sameRaw _ _ (fun i => (raw_long (encodeSigLong s) i).trans
    ((congrArg (fun t : Sig => counterAt t i) (decodeSigLong_encodeSigLong s)).trans (sigRaw_counter s i).symm))

end ShrincsGolfCandidate.V3.SignWire
