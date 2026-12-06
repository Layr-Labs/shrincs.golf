/-!
# n2868 a1: machine code list of the `wots_eval_digest` rank path (tt)

Literal, position-independent code (relative branches and `jal` only; data addresses by `lui`/`addi`), shared by
both images inside `WOTS_EVAL_BLOCK` (n2851: block words 64..151, right before `UNRANKL_CODE`). `AutoLayout` places it;
the spec is `Machine/WotsEvalRank.lean` (`{image} {base}`-generic). Listing: `strategy/shrincs/st1/n2868/tt/`; n2852 constants (T 41230 / 34835, ercument layerCount L2·L3):
`strategy/shrincs/st1/n2852/tt/rankasm_n52.py` (emulated 20,000 trials); n2851 (Radix-19 merkleWords header + 4 nops,
T 39772 / 33093, N₂ at S₂ = 623): `strategy/shrincs/st1/n2851/tt/rankasm_n51.py`; n2850 (`WOTS_EVAL_BLOCK` = this list ++
`UNRANKL_CODE`, T 46611 / 46611 / 40393 / 33093): `strategy/shrincs/st1/n2850/tt/asm50.py`, `a1_n50.lst`.
-/

namespace ShrincsGolfCandidate.F5_2871.Machine.WotsRankCode

/-- n2850: the rank path (102 words; three parameter sets `T`, `N` for L01 (`l < 2`), L2, L3; no pad nops). -/
def WOTS_RANK_CODE : List (BitVec 32) := [
  0x000012b7#32, 0x04028293#32, 0x0002be03#32, 0x0082be83#32, 0x005e9e93#32, 0x005ede93#32, 0x0102b303#32, 0x01300f13#32,
  0x03e37333#32, 0x03b31313#32, 0x006eeeb3#32, 0x00200f13#32, 0x05e56663#32, 0x09e51663#32, 0x0000a7b7#32, 0xdc978793#32,
  0x02df7837#32, 0xcb780813#32, 0x00d81813#32, 0x14180813#32, 0x00c81813#32, 0x93380813#32, 0x00c81813#32, 0xa2c80813#32,
  0x000f78b7#32, 0x9bd88893#32, 0x00e89893#32, 0xb9188893#32, 0x00e89893#32, 0xfbb88893#32, 0x0880006f#32, 0x0000b7b7#32,
  0x61378793#32, 0x0062f837#32, 0xb8580813#32, 0x00e81813#32, 0x57980813#32, 0x00d81813#32, 0x07380813#32, 0x00d81813#32,
  0x33c80813#32, 0x00d5b8b7#32, 0x61f88893#32, 0x00c89893#32, 0xb6988893#32, 0x00c89893#32, 0x1c088893#32, 0x0440006f#32,
  0x000087b7#32, 0x14578793#32, 0x0085a837#32, 0x8d980813#32, 0x00c81813#32, 0xc5580813#32, 0x00c81813#32, 0x27180813#32,
  0x00e81813#32, 0x32280813#32, 0x012d08b7#32, 0x25b88893#32, 0x00c89893#32, 0x34f88893#32, 0x00c89893#32, 0x7a888893#32,
  0x02fed6b3#32, 0x02fef333#32, 0x02031313#32, 0x020e5393#32, 0x00736333#32, 0x02f35733#32, 0x02f37333#32, 0x02031313#32,
  0x020e1393#32, 0x0203d393#32, 0x00736333#32, 0x02f353b3#32, 0x02f37fb3#32, 0x02071713#32, 0x00776733#32, 0x0116e663#32,
  0x05169663#32, 0x05077463#32, 0x00058463#32, 0x04cf9063#32, 0x000012b7#32, 0x5e82b023#32, 0x5e12b423#32, 0x5ec2b823#32,
  0x5ff2bc23#32, 0x00070593#32, 0x00068613#32, 0x02c000ef#32, 0x000012b7#32, 0x5e02b403#32, 0x5e82b083#32, 0x5f02b603#32,
  0x5f82b583#32, 0x00100513#32, 0x00008067#32, 0x00000513#32, 0x00000593#32, 0x00008067#32]

end ShrincsGolfCandidate.F5_2871.Machine.WotsRankCode
