import ShrincsGolfCandidate.Bgs4.Ext2899.BlindSim2899B4

/-!
# EXT-15B · `BlindSim2899B.lean`: §5b (umbrella module)

§5b is split over four modules to keep every module under the 6 GiB peak-RSS cap:

| Module | Content |
|---|---|
| `BlindSim2899B1` | the 2,899 B detached game: `overlayRun` (the sign program on the planted secrets), `prSearch` (the plain signer's `H_msg` line search with path rejection), `DetState`, `allowedAns`, `recordBadDet`, `finalBad` (the `H_msg` part at `bgsDigestCoveredGT`, minus each message's signature point), `signStepDet`, `detachedGame`; footprint inclusion `footprint_detachedGame_subset_allDomain` |
| `BlindSim2899B2` | invariants `DetInv` / `BadInv`; `recordBadDet_step`; `detInv_signStepDetFixed` (the only use of `SignIface.val_sound`); `evalDetHash_spec` |
| `BlindSim2899B3` | `verify_false_of_finalBad_false` (EXT-13's `no_forgery_when_good`, `GoodVerificationRun2899`, `bgsDigestCoveredGT`); lock-step coupling `fixed_interact_real_le_detached` |
| `BlindSim2899B4` | `realOnSecrets_le_detached`, **`trimmed_le_detached`**, **`real_le_detached`**, `real_le_detached_ideal` |

The disclosure list `sigDisclosedLabels` / `mem_sigDisclosedLabels_iff` (EXT-13's `BlindGame2899/SigLabels.lean`) is
not needed by §5b (Wave D's §5b does not use it either); it is the blind sign step's reveal list in §5c.
-/
