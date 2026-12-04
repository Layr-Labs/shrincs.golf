import ShrincsGolfCandidate.V3.Compact2941.HonestProgram
import ShrincsGolfCandidate.V3.Compact2941.HonestPack
import ShrincsGolfCandidate.V3.Compact2941.HonestAccept
import ShrincsGolfCandidate.V3.Compact2941.Lifetime

namespace ShrincsGolfCandidate.V3.Compact2941.Honest
open ShrincsGolf
set_option maxHeartbeats 900000
set_option maxRecDepth 65000
attribute [local irreducible] Wire.pack Spec.encodeSig Spec.v3SignStructF

theorem receipt (h : Hash) (sk : SecretKey) (m : Message) (s : Spec.Sig)
    (honest : Spec.v3SignStructF h sk m=some s) (fit : CompactLifetime.Fits s) :
    ∃ b : Selective2940.Public,
      (Spec.v3SignStructF h sk m).bind (fun v => Selective2940.reduceWire (Spec.encodeSig v))=some b ∧
      ShortModel.accepts h m (Spec.v3KeygenF h sk) (Selective2940.widen b)=true := by
  obtain ⟨w,packed⟩:=exists_pack (Spec.encodeSig s) (Lifetime.fits_of_joint s fit)
  refine ⟨Selective2940.compact w,?_,acceptsBase h sk m s w honest packed⟩
  exact signed (Spec.v3SignStructF h sk m) (fun v => Wire.pack (Spec.encodeSig v)) Selective2940.compact s w honest packed

end ShrincsGolfCandidate.V3.Compact2941.Honest
