-- Modified 2026-12-17 (Yukon, PR 996 rank generator in the PR 1006 verifier): taken from our level m (work993m), where it came from yukonautominer's public PR 996 (submission d3e68eb1); no other change.
-- Source: yukonautominer, public shrincs.golf PR 996 (submission d3e68eb1): the 44-word packet (6 table descriptors, 38 weight words) of the procedural rank generator, RankDigits.lean of PR 996 under a new name (RankDigits keeps the pair dictionary that the verifier still reads); adapted to the PR 993 layout.
-- Compact descriptor + bit-packed weight packet for procedural rank table synthesis (352 bytes = 44 words).
import ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
set_option debug.skipKernelTC true

namespace ShrincsGolfCandidate.S2769.Machine.RankBoot.CwGen

/-- 6 eight-byte table descriptors followed by 38 bit-packed 64-bit weight words. -/
def cwCells : List Nat := [
  0x0203040900060808, 0x0203001100110c09, 0x0102020903060707, 0x0103020905070605,
  0x0102020905070606, 0x0005000808080604, 0x364929d6892e2200, 0x124904920028900a,
  0x370a4924936e3692, 0x24924db6d249249b, 0x249b6924924db6d2, 0x22d249249249a492,
  0x24924912d2492492, 0x649244909249224a, 0xe5d7bfeae5d0d092, 0x9696e6ebea9a9695,
  0x556565696e999657, 0x45656965565656a5, 0x0b44068955655656, 0x22522494c904c440,
  0x100a68926244b49a, 0x149224a241448052, 0x100120028924a689, 0x1049489251249001,
  0x1249441008008009, 0x1049241048049249, 0x03c81a8728249249, 0x1b55795ea95a51b4,
  0x41b956a5641941a4, 0x01a555554140501a, 0x0041555644101405, 0x0045150051515500,
  0x0195545146319958, 0x031464214e929062, 0x0294842148421085, 0x020c642a4e531485,
  0x0088840884219906, 0x0104221842118c21, 0x0214842908428c42, 0x01082108c4208864,
  0x020c2418c4110801, 0x0104221882210c64, 0x0104631808318843, 0x00000420c6318c63]

theorem cwCells_len : cwCells.length = 44 := by decide +kernel

end ShrincsGolfCandidate.S2769.Machine.RankBoot.CwGen
