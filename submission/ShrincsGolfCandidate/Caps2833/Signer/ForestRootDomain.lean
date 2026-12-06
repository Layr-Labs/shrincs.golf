import ShrincsGolfCandidate.Caps2833.Signer.ForestDomain

set_option Elab.async false

namespace ShrincsGolfCandidate.Caps2833.Forest.Domain
open ShrincsGolf
set_option autoImplicit false
open private signrow_congr top_congr from ShrincsGolfCandidate.Caps2833.Signer.ForestDomain

/-- The complete signer root ignores every digest-query answer even when no message
ever selects the supplied public position or any of its permitted opening digits. -/
theorem root_terms_congr {a b : Hash} (hb : Agree a b) (sk : SecretKey) (d : Decoded) :
    let root (h : Hash) :=
      let row:=((List.finRange 12).reverse.foldlM (signRow (m:=Id) h sk d) (#[],[])).1
      (topBuild (m:=Id) h d 0 row [] (3+d.route.toNat)).1
    root a=root b := by
  dsimp only
  have f : signRow (m:=Id) a sk d=signRow (m:=Id) b sk d :=
    funext (fun z=>funext (signrow_congr hb sk d z))
  rw [f,top_congr hb]

#print axioms root_terms_congr
end ShrincsGolfCandidate.Caps2833.Forest.Domain
