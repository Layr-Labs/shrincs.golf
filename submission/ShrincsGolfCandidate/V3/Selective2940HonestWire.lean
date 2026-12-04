import ShrincsGolfCandidate.V3.Selective2940Wire
import ShrincsGolfCandidate.V3.ShortVerify

namespace ShrincsGolfCandidate.V3.Selective2940HonestWire
open ShrincsGolf Requests Spec Selective2940
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

theorem pack_prefix (w:Bytes 2944) (i:Nat) (hi:i<23296) :
    (CounterWire.pack w).getLsbD i=w.getLsbD i := by
  simp (discharger := omega) only [CounterWire.pack,CounterWire.writeShort,CounterWire.readLong,
    CounterWire.splitAt,BitVec.getLsbD_append,BitVec.getLsbD_extractLsb',hi,if_pos,decide_true,Bool.true_and,Nat.zero_add]
  simp (discharger := omega) only [if_true,Nat.reduceAdd,
    show i<23337 by omega,show i<23360 by omega,show i<23404 by omega,show i<23427 by omega,show i<23450 by omega,show i<23472 by omega,show i<23488 by omega,show i<23543 by omega,decide_true,Bool.true_and]

theorem normalized_of_sign (h:Hash) (sk:SecretKey) (msg:Message) (p:Sig)
    (hp:v3SignStructF h sk msg=some p) : normalized (encodeSig p) := by
  have ran: p.rand=saltNode (h (reqPrfMsg (skPrfOf sk) msg)) := (v3_sign_path h sk msg p hp).1
  have word:(encodeSigLong p).extractLsb' 64 64=p.rand.2 := by
    change (packWords 368 (sigWord p)).extractLsb' (64 * (1:Fin 368).val) 64=_
    exact (unpackWord_packWords (sigWord p) (1:Fin 368)).trans (by rfl)
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp (discharger := omega) only [normalized,CounterWire.splitAt,BitVec.getLsbD_extractLsb',
    Nat.zero_add, Bool.true_and, decide_true,BitVec.getLsbD_zero,hi,show 112+i<128 by omega,
    show 112+i<23520 by omega]
  rw [show ((0:BitVec 16).getLsbD i)=false from BitVec.getLsbD_zero]
  change (CounterWire.pack (encodeSigLong p)).getLsbD (112+i)=false
  rw [pack_prefix _ _ (by omega)]
  have eq:=congrArg (fun v:BitVec 64=>v.getLsbD (48+i)) word
  simp (discharger := omega) only [BitVec.getLsbD_extractLsb',show 48+i<64 by omega,decide_true,
    Bool.true_and,show 64+(48+i)=112+i by omega] at eq
  rw [eq,ran]
  simp (discharger := omega) [saltNode,BitVec.getLsbD_ushiftRight,BitVec.getLsbD_shiftLeft]

end ShrincsGolfCandidate.V3.Selective2940HonestWire
#print axioms ShrincsGolfCandidate.V3.Selective2940HonestWire.normalized_of_sign
