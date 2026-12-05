import ShrincsGolfCandidate.V3.Selective2940Wire
import ShrincsGolfCandidate.V3.ShortVerify
import ShrincsGolfCandidate.V3.WireViews

namespace ShrincsGolfCandidate.V3.Selective2940HonestWire
open ShrincsGolf Requests Spec Selective2940

theorem pack_prefix (w : Bytes 2938) (i : Nat) (hi : i < 23296) :
    (CounterWire.pack w).getLsbD i = w.getLsbD i := by
  unfold CounterWire.pack CounterWire.writeShort
  repeat (rw [BitVec.getLsbD_append]; rw [if_pos (by omega)])
  rw [CounterWire.readLong_nodes]
  simp (discharger := omega) [BitVec.getLsbD_extractLsb', hi]

theorem normalized_of_sign (h : Hash) (sk : SecretKey) (msg : Message) (p : Sig)
    (hp : v3SignStructF h sk msg = some p) : normalized (encodeSig p) := by
  have ran : p.rand = saltNode (h (reqPrfMsg (skPrfOf sk) msg)) := (v3_sign_path h sk msg p hp).1
  have word : (sigPayload p).nodes.extractLsb' 64 64 = p.rand.2 := by
    change (packWords 364 (sigWord p)).extractLsb' (64 * (1 : Fin 364).val) 64 = _
    exact (unpackWord_packWords (sigWord p) (1 : Fin 364)).trans (by rfl)
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp (discharger := omega) only [normalized, CounterWire.splitAt, BitVec.getLsbD_extractLsb',
    Nat.zero_add, Bool.true_and, decide_true, BitVec.getLsbD_zero, hi, show 112 + i < 128 by omega,
    show 112 + i < 23464 by omega]
  rw [show ((0 : BitVec 16).getLsbD i) = false from BitVec.getLsbD_zero]
  rw [encodeSig_eq]
  change (CounterWire.writeShort (sigPayload p) (CounterWire.compress (sigRaw p))).getLsbD (112 + i) = false
  have hpref : (CounterWire.writeShort (sigPayload p) (CounterWire.compress (sigRaw p))).getLsbD (112 + i) =
      (sigPayload p).nodes.getLsbD (112 + i) := by
    unfold CounterWire.writeShort
    repeat (rw [BitVec.getLsbD_append]; rw [if_pos (by omega)])
  rw [hpref]
  have eq := congrArg (fun v : BitVec 64 => v.getLsbD (48 + i)) word
  simp (discharger := omega) only [BitVec.getLsbD_extractLsb', show 48 + i < 64 by omega, decide_true,
    Bool.true_and, show 64 + (48 + i) = 112 + i by omega] at eq
  rw [eq, ran]
  simp (discharger := omega) [saltNode, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft]

end ShrincsGolfCandidate.V3.Selective2940HonestWire
