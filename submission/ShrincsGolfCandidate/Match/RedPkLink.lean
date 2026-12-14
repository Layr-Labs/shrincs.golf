import ShrincsGolfCandidate.Match.RedPkC2

/-! The first-read table supplies the dependency and injectivity laws
for the overlay plan. -/

namespace ShrincsGolfCandidate.S2769.Red.PkLink

open ShrincsGolf ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Red

theorem keyLoc_dep (sk : SecretKey) (t t' : HTab) (k : HKey) (h : ∀ j, keyRk j < keyRk k → t j = t' j) : keyLoc sk t k = keyLoc sk t' k :=
  Memo.keyLoc_dep h sk
theorem keyEnc_dep (t t' : HTab) (k : HKey) (h : ∀ j, keyRk j < keyRk k → t j = t' j) : keyEnc t k = keyEnc t' k :=
  Memo.keyEnc_dep t t' k h

theorem keyLoc_inj (sk : SecretKey) (t : HTab) (k k' : HKey) (q : Query) (h : keyLoc sk t k = some q) (h' : keyLoc sk t k' = some q) : k = k' :=
  PkACD.keyLoc_inj sk t k k' q h h'

end ShrincsGolfCandidate.S2769.Red.PkLink
