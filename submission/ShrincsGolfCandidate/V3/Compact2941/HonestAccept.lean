import ShrincsGolfCandidate.V3.Selective2940HonestWire

namespace ShrincsGolfCandidate.V3.Compact2941.Honest
open ShrincsGolf
set_option maxHeartbeats 900000
set_option maxRecDepth 65000
theorem acceptsBase (h : Hash) (sk : SecretKey) (m : Message) (s : Spec.Sig) (w : Wire.Short)
    (honest : Spec.v3SignStructF h sk m=some s) (packed : Wire.pack (Spec.encodeSig s)=some w) :
    ShortModel.accepts h m (Spec.v3KeygenF h sk) (Selective2940.widen (Selective2940.compact w)) = true := by
  obtain ⟨ok,same⟩:=ShortModel.pack_base s w packed
  have canon:=Selective2940.widen_compact (Selective2940HonestWire.normalized_of_sign h sk m s w honest packed)
  have pass : ShortModel.accepts h m (Spec.v3KeygenF h sk) w =
      Spec.v3VerifyRecF h m (Spec.v3KeygenF h sk) (ShortModel.signature w) := if_pos ok
  have identified := congrArg (Spec.v3VerifyRecF h m (Spec.v3KeygenF h sk)) same
  exact (congrArg (ShortModel.accepts h m (Spec.v3KeygenF h sk)) canon).trans (pass.trans
    (identified.trans (Spec.honest_recovers h sk m s honest ⟨s.ctrFts.isLt,fun l => (s.ht l).ctr.isLt⟩)))


end ShrincsGolfCandidate.V3.Compact2941.Honest
