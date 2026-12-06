/-!
# n2868 a1: machine code lists of the rank-decode unranker (mver)

Literal, position-independent code (relative branches and `jal` only; data addresses by `lui`/`addi`), shared by
both images. `AutoLayout` places them; the specs (`Machine/UnrankL.lean`) are `{image} {base}`-generic.
Assembly listings: `strategy/shrincs/st1/n2868/mver/wots_build_dp.lst`, `unrankl.lst`; n2852 constants (tt):
`strategy/shrincs/st1/n2852/tt/a1_src_n52.s`; n2851 (L2 V 469, S₂ = 623): `strategy/shrincs/st1/n2851/tt/a1_src_n51.s`;
n2850 (three tables at `DpData.ADDR_DP`, rank form on all layers): `strategy/shrincs/st1/n2850/tt/a1_src_n50.s`.
-/

namespace ShrincsGolfCandidate.F5_2871.Machine.UnrankLCode

-- n2852: `WOTS_BUILD_DP_CODE` (48 words) is defined once, in `AutoLayout` (msign's n52 images, same words as
-- `strategy/shrincs/st1/n2852/tt/WOTS_BUILD_DP_n52.hex`); only `UNRANKL_CODE` lives here.

/-- n2850: `wots_unrank` (entry, word 0; three parameter sets: L01 for `l < 2`, L2, L3) + `divmod128_64` (word 79)
    + `unrank_half` (word 94): 113 words (`strategy/shrincs/st1/n2850/tt/a1_n50.lst`, words 102..214 of
    `WOTS_EVAL_BLOCK_n50`). -/
def UNRANKL_CODE : List (BitVec 32) := [
    0x00008f93#32, 0x00200293#32, 0x02556663#32, 0x04551663#32, 0x03400813#32, 0x00b00313#32, 0x1d400413#32, 0x00a00393#32,
    0x00fe6737#32, 0x29070713#32, 0x000017b7#32, 0x08078793#32, 0x0480006f#32, 0x02a00813#32, 0x00b00313#32, 0x1a000413#32,
    0x00b00393#32, 0x00fdb737#32, 0x2e870713#32, 0x000017b7#32, 0xe8078793#32, 0x0240006f#32, 0x04400813#32, 0x00a00313#32,
    0x20e00413#32, 0x00a00393#32, 0x00ff3737#32, 0xab870713#32, 0x000017b7#32, 0x30078793#32, 0x02f386b3#32, 0x00e686b3#32,
    0x02f30eb3#32, 0x00ee8eb3#32, 0x00341293#32, 0x005e8eb3#32, 0x00000893#32, 0x0006b283#32, 0x000eb303#32, 0x026283b3#32,
    0x0262be33#32, 0x03c66663#32, 0x01c61463#32, 0x0275e263#32, 0x0075b2b3#32, 0x407585b3#32, 0x41c60633#32, 0x40560633#32,
    0x00868693#32, 0xff8e8e93#32, 0x00188893#32, 0xfc9ff06f#32, 0x00050e13#32, 0x00060513#32, 0x00030613#32, 0x060000ef#32,
    0x00058613#32, 0x411405b3#32, 0x00050f13#32, 0x00a00513#32, 0x00a00413#32, 0x00300293#32, 0x005e0a63#32, 0x00b00513#32,
    0x00200293#32, 0x005e0463#32, 0x00b00413#32, 0x00341693#32, 0x000012b7#32, 0x005686b3#32, 0x50068693#32, 0x05c000ef#32,
    0x00040513#32, 0x00088593#32, 0x000f0613#32, 0x000016b7#32, 0x50068693#32, 0x044000ef#32, 0x000f8067#32, 0x00000293#32,
    0x04000313#32, 0x03f5d393#32, 0x00159593#32, 0x00151513#32, 0x00756533#32, 0x00129293#32, 0x00c56663#32, 0x40c50533#32,
    0x00128293#32, 0xfff30313#32, 0xfc031ee3#32, 0x00050593#32, 0x00028513#32, 0x00008067#32, 0x04050463#32, 0xfff50513#32,
    0x02f502b3#32, 0x00e282b3#32, 0x00359313#32, 0x006282b3#32, 0x00000393#32, 0x0002be03#32, 0x01c66a63#32, 0x41c60633#32,
    0x00138393#32, 0xff828293#32, 0xfedff06f#32, 0x40780eb3#32, 0x01d6b023#32, 0x00868693#32, 0x407585b3#32, 0xfbdff06f#32,
    0x00008067#32]

theorem UNRANKL_CODE_length : UNRANKL_CODE.length = 113 := rfl

end ShrincsGolfCandidate.F5_2871.Machine.UnrankLCode
