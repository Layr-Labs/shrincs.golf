import ShrincsGolfCandidate.V3.Selective2933Wire
import ShrincsGolfCandidate.V3.Spec

namespace ShrincsGolfCandidate.V3.Selective2933HonestWire
open ShrincsGolf Requests Spec Selective2933
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

/-- Honest signatures carry the 112-bit salt of the PRF response. -/
theorem sign_rand (h:Hash) (sk:SecretKey) (msg:Message) (p:Sig)
    (hp:v3SignStructF h sk msg=some p) : p.rand=saltNode (h (reqPrfMsg (skPrfOf sk) msg)) := by
  unfold v3SignStructF at hp
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hp
  obtain ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩ := hp
  rfl

private theorem rand_word (p:Sig) : (encodeSig p).extractLsb' 64 64=p.rand.2 := by
  have e : (encodeSig p).extractLsb' 64 64 = (Requests.packWords 367 (sigWord p)).extractLsb' (64 * (1:Fin 367).val) 64 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [encodeSig, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, Nat.zero_add]
    simp only [show 64 + i < 8 * 2935 by omega, decide_true, Bool.true_and]
    rfl
  rw [e]
  exact (Requests.unpackWord_packWords (sigWord p) (1 : Fin 367)).trans (by rfl)

theorem normalized_of_sign (h:Hash) (sk:SecretKey) (msg:Message) (p:Sig)
    (hp:v3SignStructF h sk msg=some p) : normalized (encodeSig p) := by
  have ran := sign_rand h sk msg p hp
  have word := rand_word p
  unfold normalized
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp (discharger := omega) only [splitAt,BitVec.getLsbD_extractLsb',
    Nat.zero_add, Bool.true_and, decide_true,BitVec.getLsbD_zero,hi,show 112+i<128 by omega,
    show 112+i<23464 by omega]
  rw [show ((0:BitVec 16).getLsbD i)=false from BitVec.getLsbD_zero]
  have eq:=congrArg (fun v:BitVec 64=>v.getLsbD (48+i)) word
  simp (discharger := omega) only [BitVec.getLsbD_extractLsb',show 48+i<64 by omega,decide_true,
    Bool.true_and,show 64+(48+i)=112+i by omega] at eq
  rw [eq,ran]
  simp (discharger := omega) [saltNode,BitVec.getLsbD_ushiftRight,BitVec.getLsbD_shiftLeft]

end ShrincsGolfCandidate.V3.Selective2933HonestWire
