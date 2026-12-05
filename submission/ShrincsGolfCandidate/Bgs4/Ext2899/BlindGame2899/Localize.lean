import ShrincsGolfCandidate.Bgs4.Ext2899.BlindGame2899.CoverGT

/-!
# `S = 2,888 B` blind game, §2-pre: verification-run invariant and forgery localization (`BlindGame2899/Localize.lean`)

With Layer-7 `wireBgsLeaf` restored (`gtRouteB = 0`), `GoodVerificationRun2899` is `Security.Circuit.GoodVerificationRun`
and `localize_forgery2899` is `Security.Circuit.localize_forgery` verbatim.
-/

namespace ShrincsGolfCandidate.Bgs4.Ext2899.BlindGame2899

open ShrincsGolfCandidate.Bgs4.Security.Circuit

abbrev GoodVerificationRun2899 := Security.Circuit.GoodVerificationRun

abbrev localize_forgery2899 := @Security.Circuit.localize_forgery

end ShrincsGolfCandidate.Bgs4.Ext2899.BlindGame2899
