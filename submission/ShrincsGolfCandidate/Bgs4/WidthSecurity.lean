import ShrincsGolfCandidate.Bgs4.WidthCoupleFinal

namespace ShrincsGolfCandidate.Bgs4.WidthSecurity
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open Wire Codebook Scheme Security Security.FiniteTable Security.Circuit Security.BlindGame WidthBlind WidthFull
open scoped ENNReal

theorem ideal_secure : IdealSecure (sizes := bgs4Sizes) WidthFull.projectedProgram := by
  intro adv Q _
  have hb := WidthCount.blind_bound_domain (mFts := M_FTS) (mWots := M_WOTS) adv Q
      (WidthFull.projectedDomain Q adv) (WidthCouple.fullDomain_projectedDomain Q adv)
  have hsame (st : BlindState M_FTS M_WOTS) (ω : FullSecrets M_FTS M_WOTS) :
      blindBad st (WidthCouple.extend st ω) = blindBad st (extendSecrets st ω) :=
    WidthCount.bad_congr st rfl rfl rfl rfl
  have hc := WidthCouple.detached_le_blind (mFts := M_FTS) (mWots := M_WOTS) adv Q
  simp only [hsame] at hc
  exact (WidthFull.projected_le_trimmed adv Q).trans
      ((WidthDetach.trimmed_le_detached_shared adv Q).trans (hc.trans hb))

end ShrincsGolfCandidate.Bgs4.WidthSecurity

#print axioms ShrincsGolfCandidate.Bgs4.WidthSecurity.ideal_secure
