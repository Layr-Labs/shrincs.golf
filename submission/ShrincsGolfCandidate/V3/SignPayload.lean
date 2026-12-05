import ShrincsGolfCandidate.V3.SignRaw

namespace ShrincsGolfCandidate.V3.SignWire

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Spec CounterWire SignCommon Requests

set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

attribute [local irreducible] CounterWire.readLong Spec.encodeSigLong Spec.sigFtsTop Spec.sigWotsTop

open private tailWord_encodeSigLong from ShrincsGolfCandidate.V3.LongSpec

private theorem samePayload (p q : Payload) (n : p.nodes = q.nodes) (x : p.w02 = q.w02)
    (y : p.w13 = q.w13) (z : p.bgs = q.bgs) : p = q := by
  cases p; cases q; dsimp only at n x y z; subst_vars; rfl

private theorem payload_of_words (b : Bytes 2944) (x : BitVec 41) (y : BitVec 44) (z : BitVec 55)
    (a0 : (b.extractLsb' 23296 64).extractLsb' 0 41 = x)
    (a1 : (b.extractLsb' 23360 64).extractLsb' 0 44 = y)
    (a3 : (b.extractLsb' 23488 64).extractLsb' 0 55 = z) :
    (readLong b).1 = ⟨b.extractLsb' 0 23296, x, y, z⟩ :=
  samePayload (readLong b).1 ⟨b.extractLsb' 0 23296, x, y, z⟩ (readLong_nodes b)
    ((readLong_w02 b).trans ((extract_inside b 23296 64 0 41 (by decide)).symm.trans a0))
    ((readLong_w13 b).trans ((extract_inside b 23360 64 0 44 (by decide)).symm.trans a1))
    ((readLong_bgs b).trans ((extract_inside b 23488 64 0 55 (by decide)).symm.trans a3))

private theorem tail0At (s : Sig) :
    (encodeSigLong s).extractLsb' 23296 64 = sigTailWord s 0 := by
  let b := encodeSigLong s
  have align (v : Bytes 2944) :
      v.extractLsb' 23296 64 = v.extractLsb' (8*(2912+8*(0 : Fin 4).val)) 64 := rfl
  exact (align b).trans (tailWord_encodeSigLong s 0)

private theorem tail0Flags (s : Sig) :
    (sigTailWord s 0).extractLsb' 0 41 = sigWotsTop s 2 ++ sigWotsTop s 0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [sigTailWord, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and,
    Nat.zero_add, BitVec.getLsbD_cast, BitVec.getLsbD_append, show i < 41 by omega, ↓reduceIte]
  exact (BitVec.getLsbD_append (x := sigWotsTop s 2) (y := sigWotsTop s 0) (i := i)).symm

private theorem flag0 (s : Sig) :
    ((encodeSigLong s).extractLsb' 23296 64).extractLsb' 0 41 = sigWotsTop s 2 ++ sigWotsTop s 0 :=
  (congrArg (fun x : BitVec 64 => x.extractLsb' 0 41) (tail0At s)).trans (tail0Flags s)

private theorem tail1At (s : Sig) :
    (encodeSigLong s).extractLsb' 23360 64 = sigTailWord s 1 := by
  let b := encodeSigLong s
  have align (v : Bytes 2944) :
      v.extractLsb' 23360 64 = v.extractLsb' (8*(2912+8*(1 : Fin 4).val)) 64 := rfl
  exact (align b).trans (tailWord_encodeSigLong s 1)

private theorem tail1Flags (s : Sig) :
    (sigTailWord s 1).extractLsb' 0 44 = sigWotsTop s 3 ++ sigWotsTop s 1 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [sigTailWord, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and,
    Nat.zero_add, BitVec.getLsbD_cast, BitVec.getLsbD_append, show i < 44 by omega, ↓reduceIte]
  exact (BitVec.getLsbD_append (x := sigWotsTop s 3) (y := sigWotsTop s 1) (i := i)).symm

private theorem flag1 (s : Sig) :
    ((encodeSigLong s).extractLsb' 23360 64).extractLsb' 0 44 = sigWotsTop s 3 ++ sigWotsTop s 1 :=
  (congrArg (fun x : BitVec 64 => x.extractLsb' 0 44) (tail1At s)).trans (tail1Flags s)

open private extract_t3_ft from ShrincsGolfCandidate.V3.LongSpec

private theorem flag3 (s : Sig) :
    ((encodeSigLong s).extractLsb' 23488 64).extractLsb' 0 55 = sigFtsTop s :=
  (congrArg (fun x : BitVec 64 => x.extractLsb' 0 55) (tailWord_encodeSigLong s 3)).trans (extract_t3_ft s)

theorem payload_encoding (s : Sig) : (readLong (encodeSigLong s)).1 = sigPayload s :=
  payload_of_words (encodeSigLong s) (sigWotsTop s 2 ++ sigWotsTop s 0)
    (sigWotsTop s 3 ++ sigWotsTop s 1) (sigFtsTop s) (flag0 s) (flag1 s) (flag3 s)

private theorem pack_form (b : Bytes 2944) : CounterWire.pack b =
    writeShort (readLong b).1 (compress (readLong b).2) := by
  unfold CounterWire.pack
  cases readLong b
  rfl

theorem encoded (s : Sig) : encodeSig s = writeShort (sigPayload s) (compress (sigRaw s)) :=
  (pack_form (encodeSigLong s)).trans (congrArg₂ writeShort (payload_encoding s) (congrArg compress (raw_encoding s)))

end ShrincsGolfCandidate.V3.SignWire
