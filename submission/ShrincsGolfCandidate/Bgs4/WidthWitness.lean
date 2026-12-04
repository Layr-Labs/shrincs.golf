import ShrincsGolfCandidate.Bgs4.WidthSigner
import ShrincsGolfCandidate.Bgs4.WidthFit
namespace ShrincsGolfCandidate.Bgs4.WidthSigner
open ShrincsGolf OracleComp OracleSpec Wire Scheme Codebook Security.Circuit
set_option exponentiation.threshold 30000
set_option maxRecDepth 10000
set_option maxHeartbeats 800000

/-- The same fields drive the public codec, the honest circuit nodes and the five actual retry searches. -/
structure Honest (h : Hash) (sk : SecretKey) (msg : Message) (v : CircuitVals) (long : WidthWire.Long)
    (f : Nat) (gd : GoodDigest) (cs : Counters) (cw : Words) : Prop where
  digest : MessageDigest h sk msg f gd
  words : Digests h (WidthAction.values v) (position gd) cs cw
  layout : long = encodeSig ⟨salt h sk msg,canonicalSigNodes (WidthAction.values v) gd cw,
    BitVec.ofNat 26 f,fun l => BitVec.ofNat 24 (cs l)⟩
  emitted : evalWithAnswerFn h (WidthPublic.sign (sk,msg)) = WidthWire.pack (WidthFlags.mask gd cw) long

theorem honest (h : Hash) (sk : SecretKey) (msg : Message) (v : CircuitVals) (long : WidthWire.Long)
    (hag : AgreesOnCircuit (WidthProjected.hash h) (skSeedOf sk) (WidthAction.values v))
    (hs : evalWithAnswerFn h (WidthProjected.sign (sk,msg))=some long) :
    ∃ f gd cs cw, Honest h sk msg v long f gd cs cw := by
  have old := hs
  rw [WidthProjected.sign,WidthAction.eval_run] at old
  obtain ⟨f,gd,cs,cw,hm,hd,enc⟩ := eval_signIdeal_honest hag old
  rw [WidthProjected.hash_prfmsg] at hm enc
  rw [WidthProjected.eval_search_mdig] at hm
  have raw : Digests h (WidthAction.values v) (position gd) cs cw := by
    intro l
    have hw := hd l
    dsimp only at hw ⊢
    rw [WidthProjected.eval_search_wots h l] at hw
    exact hw
  exact ⟨f,gd,cs,cw,hm,raw,enc,emit h sk msg _ hag _ _ _ _ hm raw _ hs⟩

theorem filtered (h : Hash) (sk : SecretKey) (msg : Message) (good : WidthBudget.Filtered h sk msg) :
    let v := WidthEval.assignment h (skSeedOf sk)
    ∃ long f gd cs cw, Honest h sk msg v long f gd cs cw ∧
      WidthWire.Packable (WidthFlags.mask gd cw) long ∧
      evalWithAnswerFn h (WidthPublic.sign (sk,msg))=some (WidthWire.compress (WidthFlags.mask gd cw) long) := by
  obtain ⟨p,ep,ef,es,hs⟩ := good
  let v := WidthEval.assignment h (skSeedOf sk)
  obtain ⟨f,gd,cs,cw,H⟩ := honest h sk msg v _ (WidthEval.agrees h (skSeedOf sk)) hs
  have tail := WidthFit.encoded p ep ef es
  have clean : WidthBits.clean (WidthFlags.mask gd cw) (WidthWire.long (encodeSig p)).2.1.toNat := by
    rw [H.layout];exact WidthFlagsClean.clean .. 
  have ok : WidthWire.Packable (WidthFlags.mask gd cw) (encodeSig p) :=
    ⟨WidthFlags.mask_len _ _, WidthFlags.mask_lanes _ _ (valid H.words), clean,tail⟩
  exact ⟨_,f,gd,cs,cw,H,ok,H.emitted.trans (if_pos ok)⟩

#print axioms honest
#print axioms filtered
end ShrincsGolfCandidate.Bgs4.WidthSigner
