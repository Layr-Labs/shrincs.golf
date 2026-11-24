import ShrincsGolfCandidate.ShrincsSecurityBlindPayload
import ShrincsGolfCandidate.ShrincsSecretPrfEncoding
/-! Joint independent lower labels and high halves for all secret and public circuit sites. -/
namespace ShrincsGolfCandidate.ShrincsSecurityCircuitLabels
open ShrincsGolf OracleComp OracleSpec
open ShrincsSecurityHashSites ShrincsSecurityHashProgram
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option maxRecDepth 8192

abbrev SecretRows := SecretSite → BitVec 256
abbrev Half := Source → BitVec 128

def halves : SecretRows × Rows ≃ Half × Half :=
  (Equiv.sumArrowEquivProdArrow SecretSite Site (BitVec 256)).symm |>.trans
    ((Equiv.arrowCongr (Equiv.refl Source) ShrincsRawSecurity.splitAnswer).trans
      (Equiv.arrowProdEquivProdArrow Source (fun _ => BitVec 128) (fun _ => BitVec 128)))

theorem low_secret (s : SecretRows) (r : Rows) (k : SecretSite) :
    (halves (s,r)).1 (.inl k) = (s k).extractLsb' 0 128 := rfl

theorem low_public (s : SecretRows) (r : Rows) (k : Site) :
    (halves (s,r)).1 (.inr k) = (r k).extractLsb' 0 128 := rfl

theorem uniform {α : Type} (k : SecretRows × Rows → ProbComp α) :
    𝒮[($ᵗ (SecretRows × Rows)) >>= k] = 𝒮[($ᵗ (Half × Half)) >>= fun x => k (halves.symm x)] := by
  have h : 𝒮[halves.symm <$> ($ᵗ (Half × Half))] = 𝒮[$ᵗ (SecretRows × Rows)] :=
    evalSPMF_map_bijective_uniform_cross (α := Half × Half) halves.symm halves.symm.bijective
  rw [evalSPMF_bind,←h,←evalSPMF_bind,bind_map_left]

/-- Each distinct typed secret address uses its own private PRF coordinate. -/
def privateKey (v : SecretSite) : ShrincsSecretPrfEncoding.Address := ShrincsRawOracle.addressBytes (secretAddress v)

theorem private_inj : Function.Injective privateKey := by
  intro u v e
  exact secret_injective (ShrincsRawEncoding.addressBytes_injective
    (ShrincsRawEncoding.compactFits_addressFits (secret_fits u)) (ShrincsRawEncoding.compactFits_addressFits (secret_fits v)) e)

theorem private_rows : 𝒮[do let g ← $ᵗ (ShrincsSecretPrfEncoding.Address → BitVec 256); pure (g ∘ privateKey)] = 𝒮[$ᵗ SecretRows] :=
  evalSPMF_uniformSample_map_comp_injective private_inj

end ShrincsGolfCandidate.ShrincsSecurityCircuitLabels
#print axioms ShrincsGolfCandidate.ShrincsSecurityCircuitLabels.uniform
#print axioms ShrincsGolfCandidate.ShrincsSecurityCircuitLabels.private_rows
