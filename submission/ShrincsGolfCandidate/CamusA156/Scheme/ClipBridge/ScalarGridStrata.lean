-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Scheme.ClipBridge.ScalarGridUpper
import ShrincsGolfCandidate.CamusA156.Scheme.Prob.EpisodesSchedule
import ShrincsGolfCandidate.CamusA156.Scheme.Prob.CalendarWindow
import ShrincsGolfCandidate.CamusA156.Scheme.Prob.C4GatesFiniteRows
import ShrincsGolfCandidate.CamusText.MathBlocks
set_option autoImplicit false
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2900000
set_option maxRecDepth 8000
section
namespace A156.G2.ClipBridge.Pop.ScalarGrid
theorem at37_09 : ledger 37 9 RankCycle.initial =
    ⟨0x8129f1921eb3fb7cccd2235b199f6,
     0x97aacf3f51c125f2af3159578f3a585,
     0xbac9a22d5fea4477c27b5dce166d06bd,
     0x3003f52e8df7d5681a1e5dcb8c15892c4,
     0xb0bff3471a5cef74bcb5998f7a945f7b0⟩ :=
 chain (by decide) (by decide) at37_12 (by decide +kernel)
theorem at37_06 : ledger 37 6 RankCycle.initial =
    ⟨0x138de7c92890b7fe3c7bf352d6d2,
     0x18c90b7c85eefd77c0442de360a692,
     0x1d724d21bed5bc0dd3400c3e5b80f5c,
     0x75590311dc9f7f50250a864cc95143b,
     0x1b41e528db07b9df1314e35508c9a220⟩ :=
 chain (by decide) (by decide) at37_09 (by decide +kernel)
theorem at37_03 : ledger 37 3 RankCycle.initial =
    ⟨0x1f09fd813188a45041378f4490,
     0x376677b6c569f3d26877db122375,
     0x48a6d6765b4501f250859ff231998,
     0x122b1b792054efb603a939caae89f5,
     0x44620c58b97ccbcde3f7e60c110330⟩ :=
 chain (by decide) (by decide) at37_06 (by decide +kernel)
theorem at37_00 : ledger 37 0 RankCycle.initial =
    ⟨0x442dbd89884d9c067573abca,
     0x78fbc3132dff16a29031e18b29,
     0xa75fad01a96e020456433665bbf,
     0x2b211072bc4081fd97dbba82ae3b,
     0xa11d31220b6650923248fe050210⟩ :=
 chain (by decide) (by decide) at37_03 (by decide +kernel)
theorem cost37 : FirstCost.interval 36 37 :=
 FirstCost.interval_of 36 (by decide) at37_00 (by decide +kernel)
end A156.G2.ClipBridge.Pop.ScalarGrid
end
section
namespace A156.G2.ClipBridge.Pop.ScalarGrid
theorem at40_36 : ledger 40 36 RankCycle.initial =
    ⟨0x2547e7aae92b3ee7f143b0d7d055f0000000000000001,
     0x1ab58af032dcefefe4f09727b06371aeb75555555555556,
     0x1c82b66e43985b6b90d6fd8baa7efd751d4e38e38e38e38f,
     0x3dc3b762508a076d0272f7c2b3ed90f7cefe38e38e38e38f,
     0x136e94731fcf86d1200000000000000000000000000000000⟩ :=
 by decide +kernel
theorem at40_33 : ledger 40 33 RankCycle.initial =
    ⟨0x3ad0f1fe5e8b40ef6a61ed51fd6dffe647e9a1f6fb9,
     0x38fb8f0a172759fcd234fd1040b0e7f6b038c72dc4c71,
     0x46a5f35e29bbac86309926666279bc4dfb6caf9a5da398,
     0x10516336f8fcb0e2d30e6b0afd3839000220a51e5c5910c,
     0x41b523be4b6778eed6463774b97a1621edb8583f0b7ff40⟩ :=
 chain (by decide) (by decide) at40_36 (by decide +kernel)
theorem at40_30 : ledger 40 30 RankCycle.initial =
    ⟨0x8498e3a04024e0f3bd4f9be2e889c4d1eb6edec23,
     0x804d36b0a0c26f63fad24881df5ca8c3cac3892deab,
     0xa63bba4d876f1732be84f5e2988c17b8b9c7cb2eb2df,
     0x29099c433161814f00e846b25c8c5eabdc775094d494a,
     0x9e79666940a044315e106e6937af1eed0589bdcdbc780⟩ :=
 chain (by decide) (by decide) at40_33 (by decide +kernel)
theorem at40_27 : ledger 40 27 RankCycle.initial =
    ⟨0x148455173350ff93f0eb9dac3397e33607d308c7,
     0x127c6938c798084ac6e6aa0d44a8bd3cf926400dbd,
     0x18174adb221ef3e3f526be4cfd21deb0878c3be9186,
     0x607c537b291abc9c14981d45c25fec9166729067269,
     0x171a43f6d23ea562b9270185f2df87e50eb0116105d0⟩ :=
 chain (by decide) (by decide) at40_30 (by decide +kernel)
theorem at40_24 : ledger 40 24 RankCycle.initial =
    ⟨0x315f64644586e467d24a27bf7938c0f3580464,
     0x2bf062836aeae50fc1bad26611de227e159dd961,
     0x38fe962699a8aa35f168f24242755703df067e20b,
     0xe881164564fb6c9fde97f68d1f26349d0b8be37f5,
     0x362e007b196897d64420b301bf3f3a22442683baa0⟩ :=
 chain (by decide) (by decide) at40_27 (by decide +kernel)
end A156.G2.ClipBridge.Pop.ScalarGrid
end
section
namespace A156.G2.ClipBridge.Pop.ScalarGrid
theorem at40_21 : ledger 40 21 RankCycle.initial =
    ⟨0x753328444daefd700fdd6865946b98baeff8,
     0x684f96c363a1c4c7530dda7dff893e021f937d,
     0x872f8bcd440e6b08bfba00691fcb412516ca73b,
     0x227e81c28d50313db5106ba7d40b771288966003,
     0x806cfe54774138fb18080a52f526759195084250⟩ :=
 chain (by decide) (by decide) at40_24 (by decide +kernel)
theorem at40_18 : ledger 40 18 RankCycle.initial =
    ⟨0x116260aac8ae3d9573ad745b376706c62fa,
     0xf78daf30d8ccae71beea124fd1dec79d076b,
     0x140c517c58982607bacbe122b00da7f52abaf7,
     0x51d71cf910bb56e606bbd19084fa5442d3036e,
     0x130b114e125c021cd7592876ac29a2e6e8c4850⟩ :=
 chain (by decide) (by decide) at40_21 (by decide +kernel)
theorem at40_15 : ledger 40 15 RankCycle.initial =
    ⟨0x294116b4adc8ba19958352f0c53e643ac,
     0x24b75b919f72aa3decab7822687b714063b,
     0x2f92d348b6d2155ad19f4af3d0ca56c80579,
     0xc23218a7b760cc8fc33f8d3b6eeb949acf17,
     0x2d301461cd2aac4bb7aa60ba7ec734d2892b0⟩ :=
 chain (by decide) (by decide) at40_18 (by decide +kernel)
theorem at40_12 : ledger 40 12 RankCycle.initial =
    ⟨0x61e5c1a643544bbc0c6ea059ad72b90,
     0x5720e71da9cb5d07124d91e1a6d4fa521,
     0x70e45f7819c5639badde0736bcfa54c69c,
     0x1ccd22a08a59bc72bc6ec5c4d6f7d11beb1,
     0x6b3ae8fbb92b4e1afd18ace2e8544623ae0⟩ :=
 chain (by decide) (by decide) at40_15 (by decide +kernel)
end A156.G2.ClipBridge.Pop.ScalarGrid
end
section
namespace A156.G2.ClipBridge.Pop.ScalarGrid
theorem at40_09 : ledger 40 9 RankCycle.initial =
    ⟨0xe78435481f74604e3f8dee561547e,
     0xf0b35a05fe088afb92d0c0a363f8daa,
     0x116937f60fb8ae52d29c92f90b0df73a6,
     0x45f998231887abcf6a8989e25c4868309,
     0x10246e89addca476ebfe8933586b9999b0⟩ :=
 chain (by decide) (by decide) at40_12 (by decide +kernel)
theorem at40_06 : ledger 40 6 RankCycle.initial =
    ⟨0x256b2081486b2c0186a41dca245b,
     0x29785934b7436e852d5897e615b3f8,
     0x2e32270ad3021bfa78a61dd9ce8a0d6,
     0xb3d126ac587c7d52819acae68bedf2c,
     0x29e01ed78526e790992739c3d648dd30⟩ :=
 chain (by decide) (by decide) at40_09 (by decide +kernel)
theorem at40_03 : ledger 40 3 RankCycle.initial =
    ⟨0x3e903bcf203e0d2e37e05155ba,
     0x6159fa880d42882c845f6607d64c,
     0x77ce14576ab5009710673058740a8,
     0x1d45393ffdf3cb2fa4e0ac6eaa5ce0,
     0x6e850fe80c646abb85d8b0515e6730⟩ :=
 chain (by decide) (by decide) at40_06 (by decide +kernel)
theorem at40_00 : ledger 40 0 RankCycle.initial =
    ⟨0x9031648a187958d726fbb5ce,
     0xdecf1747ada250ed6c2b273e0e,
     0x1214c54d304bb78d05e075d6fbdf,
     0x48de38c8a02e672b29fb9b32764c,
     0x111079647b9d64d7140815dd5ca90⟩ :=
 chain (by decide) (by decide) at40_03 (by decide +kernel)
theorem cost40 : FirstCost.interval 38 40 :=
 FirstCost.interval_of 38 (by decide) at40_00 (by decide +kernel)
theorem band40 : FirstCost.interval 33 40 :=
 FirstCost.merge (FirstCost.merge (FirstCost.merge (cost33) cost35) cost37) cost40
end A156.G2.ClipBridge.Pop.ScalarGrid
end
section
namespace A156.G2.ClipBridge.Pop.ScalarGrid
theorem at45_36 : ledger 45 36 RankCycle.initial =
    ⟨0x2b0924d8e510a807332aa76ddc22c6000000000000001,
     0x1c8723b6cc0f1dc7f287685558277ab8d1c71c71c71c71d,
     0x1cc6b73a7f5003e3b05275d89d7f5e355078e38e38e38e39,
     0x3e46cb1d7705af1e796efdb528399eb98700000000000001,
     0x136e94731fcf86d1200000000000000000000000000000000⟩ :=
 by decide +kernel
theorem at45_33 : ledger 45 33 RankCycle.initial =
    ⟨0x4a9eefeab7356984f65fb5fc1fbc71f7105de08f969,
     0x4228e3599a88e4ad9946f16568483a1fef5bf52d120d5,
     0x4b7e531ff7dd5f923e8e33f291b1f4f553763147e1aee3,
     0x110c4b65b6548591ff3fd783977798cf9210060357953e7,
     0x4487fbca834df7200f881b0cf48ba70c0c8c5969b9c3ca0⟩ :=
 chain (by decide) (by decide) at45_36 (by decide +kernel)
theorem at45_30 : ledger 45 30 RankCycle.initial =
    ⟨0xb4eb103219591329816d335fbe795867be25f84c1,
     0xa076b21e2f189b89ab036432111d455717c5d28808e,
     0xbe0ef03c89c85ce130fa8bc77bcf9fca478c4d35ec99,
     0x2d83089bf6f7c04340fb351821779bc756fb57019595d,
     0xb0250751f5484a723c3a8aaccd92869b789934d3edf20⟩ :=
 chain (by decide) (by decide) at45_33 (by decide +kernel)
theorem at45_27 : ledger 45 27 RankCycle.initial =
    ⟨0x1e1f44177e955b129157f1b184e61ee23097b11f,
     0x18d938ec1c03313fe19131665cdacbb5ee30c34f9b,
     0x1d889c87310f302fcdd03910e0452b6b731a962c1e3,
     0x727936edd9e2dd19890e2eda21e7801dee9c3cbe55d,
     0x1b8114a5dcabdf95c9851fd281a9f295c932d95cd470⟩ :=
 chain (by decide) (by decide) at45_30 (by decide +kernel)
theorem at45_24 : ledger 45 24 RankCycle.initial =
    ⟨0x4dfb4b5ee00cb0eb55081074616426f3dfb1fe,
     0x3f8e9e889197d47803c5e1541abe429f2690521b,
     0x4b14c40a8827812cadbcbaa1ee0643512f51b4f26,
     0x1281bbf1c51582e0a93253fb0b0f7d9978925158a6,
     0x45426c4ef75b10b7dd03d9d268708885f5e31f02c0⟩ :=
 chain (by decide) (by decide) at45_27 (by decide +kernel)
end A156.G2.ClipBridge.Pop.ScalarGrid
end
section
namespace A156.G2.ClipBridge.Pop.ScalarGrid
theorem at45_21 : ledger 45 21 RankCycle.initial =
    ⟨0xc71997ef1afca5ed89739a7f6e4b71189f08,
     0xa245d912883b51815d12f3557bff6602e50057,
     0xbf7c1ace756625ab90d02f055329b12fcc9d287,
     0x2f3563871fe876d59d82f17941fbf1dca9defbe1,
     0xb07dac6693790c62ff11dc1550070ad72f346100⟩ :=
 chain (by decide) (by decide) at45_24 (by decide +kernel)
theorem at45_18 : ledger 45 18 RankCycle.initial =
    ⟨0x1fc24ad3de40bd9da849eaba2f6546143b9,
     0x19e23efc608eb2af6f80108d65ae77a6a474d,
     0x1e8955c04a12851c73c4e152fd6eff5c74ce21,
     0x786e5223af2b8dbfab9f0d374dacaf943b4a1d,
     0x1c2413553550060ac694562f7bdbd975ad5fed0⟩ :=
 chain (by decide) (by decide) at45_21 (by decide +kernel)
theorem at45_15 : ledger 45 15 RankCycle.initial =
    ⟨0x510bd2dd4fd0ab5468a8fee2f5ee1dae0,
     0x420d833cff3eaa9a90d3304a64929742345,
     0x4dec0a1923cf3dae6760574e5c00073f263e,
     0x1334b15c9ddc05bc7c4972ab08fe790eeb067,
     0x47ce884943ca3e7bb88983f43b37f90818390⟩ :=
 chain (by decide) (by decide) at45_18 (by decide +kernel)
theorem at45_12 : ledger 45 12 RankCycle.initial =
    ⟨0xced15e5900282263077d744e945fed6,
     0xa88e806def535565918fd16688aacc149,
     0xc6d7c24ad3b2f7419b3b1015f1cd05e040,
     0x3102505b38996f5cfac63d8123e3f9ab83b,
     0xb73c83b92ff6bde8efd0a886da3a4a11ec0⟩ :=
 chain (by decide) (by decide) at45_15 (by decide +kernel)
end A156.G2.ClipBridge.Pop.ScalarGrid
end
section
namespace A156.G2.ClipBridge.Pop.ScalarGrid
theorem at45_09 : ledger 45 9 RankCycle.initial =
    ⟨0x24a719e9e560ae71045e78b6475f10,
     0x1f7607bb938769f7c68892952991b45b,
     0x2116d8c259e8ef80fc105344618cdbe54,
     0x805fd75ce37ac6ce088a3a4f42f5896dd,
     0x1db479b562fd687f64fd52e09fd8db8280⟩ :=
 chain (by decide) (by decide) at45_12 (by decide +kernel)
theorem at45_06 : ledger 45 6 RankCycle.initial =
    ⟨0x681f718c331844ee024cbfc92b05,
     0x5e3e1dfcfcfabb6e33b67b603ab1f7,
     0x5f2f2b7db6b25fd14e7736b5e1ec87f,
     0x165633d34c3bd80f05e8d30e8e50a377,
     0x537e132e759a41218e0c1e2a31f0b820⟩ :=
 chain (by decide) (by decide) at45_09 (by decide +kernel)
theorem at45_03 : ledger 45 3 RankCycle.initial =
    ⟨0xbd08d98a89018e57b1fa6f646d,
     0xef1a0ea59d25e7275c0d5541ce95,
     0x10b2be35932c91f2fb002db03d6e36,
     0x3efc724e4c965aefe822ef80b010a5,
     0xeedcf913b93c26e655754808dc48e0⟩ :=
 chain (by decide) (by decide) at45_06 (by decide +kernel)
theorem at45_00 : ledger 45 0 RankCycle.initial =
    ⟨0x1d6201fdc08127f789d81fa6d,
     0x24d7a5a3b3893b12a7028f3c75e,
     0x2b72463f5853848132e82214818d,
     0xa914176d25c2893101c332e3462a,
     0x27c23fd547dacca4f5c9c530029d0⟩ :=
 chain (by decide) (by decide) at45_03 (by decide +kernel)
theorem cost45 : FirstCost.interval 41 45 :=
 FirstCost.interval_of 41 (by decide) at45_00 (by decide +kernel)
end A156.G2.ClipBridge.Pop.ScalarGrid
end
section
namespace A156.G2.ClipBridge.Pop.ScalarGrid
theorem at52_36 : ledger 52 36 RankCycle.initial =
    ⟨0x33a8ee52fb8cc739fec92c65e7c6e0000000000000001,
     0x1f1b7ab3e7c7dfe68f0d7e6f92d88296b2aaaaaaaaaaaab,
     0x1d26a7f240c1cd1d3ff8b62a49f93b5c3238e38e38e38e39,
     0x3effbecec86438a94873fc10ec41e2a1828e38e38e38e38f,
     0x136e94731fcf86d1200000000000000000000000000000000⟩ :=
 by decide +kernel
theorem at52_33 : ledger 52 33 RankCycle.initial =
    ⟨0x656ceab6398d435f2d6d8410f67a836b88915d012c2,
     0x504ac4a155c3b8cb472181bdf9045e89ff7935c204370,
     0x528c244fcad11e9fa0f712fb5b49633ff85778161f847d,
     0x121a3099d28476e2a127bd9ee86fb18c2d88fce9668e6d6,
     0x48955455a3d5af215e8f3fe18176c2d695eb4016cdf2430⟩ :=
 chain (by decide) (by decide) at52_36 (by decide +kernel)
theorem at52_30 : ledger 52 30 RankCycle.initial =
    ⟨0x10fa123f13acfda6d5434f14e45264865ff493cd55,
     0xd69d979c8f99f13a84a6384d512a188c2abd093f812,
     0xe3332159373a16a5b9b74f66a14feedf411b5db4de26,
     0x34574095c2914321305da4b7a245e0c5cd1645f145d77,
     0xcb0605634ce28c6ec8bb4b8caf06410c27b148f371df0⟩ :=
 chain (by decide) (by decide) at52_33 (by decide +kernel)
theorem at52_27 : ledger 52 27 RankCycle.initial =
    ⟨0x31997d592a66bc8c2575930d4b3dce32995b7c46,
     0x24874f16840552d932234d64b8ad68fb2d2794277c,
     0x26b41d406d67f7dc26a545ebedbbf372151101b46d4,
     0x8fefd12a182f6157ae3c8b2f877fd6e4f7b54c47b6b,
     0x22b5297991e82d55623ecb00e45e9b18386ab3bb2c80⟩ :=
 chain (by decide) (by decide) at52_30 (by decide +kernel)
theorem at52_24 : ledger 52 24 RankCycle.initial =
    ⟨0x8d076dd4080947b3717def17de0b8e15ff0ce4,
     0x66d687bd6eb4a4aed53cb7936db5db5ca770ffa9,
     0x6c27fd4f4385ddf9304c81e51b1f0a49201496179,
     0x198c7c24358c270ba5a9579506e90eef682defddf0,
     0x5ffc0fc82b40349e880d4a7bd210138e94c48b5120⟩ :=
 chain (by decide) (by decide) at52_27 (by decide +kernel)
end A156.G2.ClipBridge.Pop.ScalarGrid
end
section
namespace A156.G2.ClipBridge.Pop.ScalarGrid
theorem at52_21 : ledger 52 21 RankCycle.initial =
    ⟨0x18c190ea9fda0224ca177f75a03c4d018677f,
     0x120d897e9750323ac0660a17a1491ce1982ea3f,
     0x12f67c482f4dc668987a9f672806db15116df095,
     0x47a736b1a5565ae6c5d2b9b4b3ca3b3970d636cf,
     0x10cfe64475c26511becdaf1eba3dbe08de3155910⟩ :=
 chain (by decide) (by decide) at52_24 (by decide +kernel)
theorem at52_18 : ledger 52 18 RankCycle.initial =
    ⟨0x458072724c7b75b300528a0f1be39a147b9,
     0x32ae8b8a8ddb621a5e7bd30839fcbaebd172d,
     0x353937770c51c34d1579d4a7d78b20d93a30d7,
     0xc90ecdcfda1df27ffb804c3fc6d4f724447342,
     0x2f2db7c15d66f471fc4701911353ccfc9ecf150⟩ :=
 chain (by decide) (by decide) at52_21 (by decide +kernel)
theorem at52_15 : ledger 52 15 RankCycle.initial =
    ⟨0xc31a075025cee3923a144e7bab6d365cb,
     0x8e45564efff656aa67a3688d84fbba76be3,
     0x9565df064d5315da9c298eb3804a40a9fa24,
     0x234543f5c894503076cb67de2c581b1f1e887,
     0x846cd5f14320d6c04680d1e55d0832317b590⟩ :=
 chain (by decide) (by decide) at52_18 (by decide +kernel)
theorem at52_12 : ledger 52 12 RankCycle.initial =
    ⟨0x223aa90b1c9bb49f56814ba841c55711,
     0x18f5d9382cac5bd92058d0f5e30128801c,
     0x1a35df7200ab9a464d761c84a34640642f2,
     0x63012e1222265c49a1ee778aef4d15dfcd0,
     0x173b881b8d1d01e15bbc8be97ff4108bf870⟩ :=
 chain (by decide) (by decide) at52_15 (by decide +kernel)
end A156.G2.ClipBridge.Pop.ScalarGrid
end
section
namespace A156.G2.ClipBridge.Pop.ScalarGrid
theorem at52_09 : ledger 52 9 RankCycle.initial =
    ⟨0x79748c3b19eeaa4650225923015c5c,
     0x52804290e6cb46a99d06337c7dd81d3b,
     0x4d1bb6d6de359122bd5023bcbae1d906a,
     0x11e47bd24e1560fa147984d9b331d4e48e,
     0x4269d8e2dbda9874cc3651d9c32561b870⟩ :=
 chain (by decide) (by decide) at52_12 (by decide +kernel)
theorem at52_06 : ledger 52 6 RankCycle.initial =
    ⟨0x1861cc11c91eefde75d5221cd20b7,
     0x1136ddf86350abd6ff4d811f07bfe49,
     0xf6856e95e60f63e410130a145b221fa,
     0x37508f91750e17cc06161eebfe34de6f,
     0xcf57e1a4155846643333015bf9da5f40⟩ :=
 chain (by decide) (by decide) at52_09 (by decide +kernel)
theorem at52_03 : ledger 52 3 RankCycle.initial =
    ⟨0x31518d52aff1a342be88c40c350,
     0x305ab0dcf229804fdb132b648d2f2,
     0x2ff40773f47a4b234f4db91dc3fdf0,
     0xad06f463b9f4e317dbcc4e61c3ffe8,
     0x2931d05d8337036184b9b3b64d51ad0⟩ :=
 chain (by decide) (by decide) at52_06 (by decide +kernel)
theorem at52_00 : ledger 52 0 RankCycle.initial =
    ⟨0x877a41f9f60af58ebed9ab629,
     0x8366b08c9fd90853ccb3093ea40,
     0x89931f66afda9334b8ec8ef37a79,
     0x20085f50656fbdc93c47175212af4,
     0x79081d61de1bb7cb5daba09ae2a00⟩ :=
 chain (by decide) (by decide) at52_03 (by decide +kernel)
theorem cost52 : FirstCost.interval 46 52 :=
 FirstCost.interval_of 46 (by decide) at52_00 (by decide +kernel)
end A156.G2.ClipBridge.Pop.ScalarGrid
end
section
namespace A156.G2.ClipBridge.Pop.ScalarGrid
theorem at64_36 : ledger 64 36 RankCycle.initial =
    ⟨0x444d9b3c15c7be98d3774023d5a880000000000000001,
     0x239fe3fda6788da71044629cf9c3be97460000000000001,
     0x1dcd3bb3cb97c5421dd88175a87687ba97a38e38e38e38e4,
     0x4040db14496cd4c4797c54f1a127425615fe38e38e38e38f,
     0x13b6ae0c5c113502a2950b35e800000000000000000000000⟩ :=
 by decide +kernel
theorem at64_33 : ledger 64 33 RankCycle.initial =
    ⟨0xa209c99084be1f7c7b290109f5bd2898b72b9e673df,
     0x6c343a657afedb39cc72345ddb762792bb7173653c570,
     0x5f69cbf08fb0b25f02a80ed3f526314a07bc39c01454a7,
     0x14008cc7b4e57e754430fd73a3920d5a761929c4352ee70,
     0x4fcffa5348bdcf072c94289b5e966bc35ffa13f1df53ef0⟩ :=
 chain (by decide) (by decide) at64_36 (by decide +kernel)
theorem at64_30 : ledger 64 30 RankCycle.initial =
    ⟨0x1f8e21d70eb3f811b7cd75129da879d0ec98fd92e0,
     0x14fdd729e6b5a7c3aa0dc34c9b63eca920bb0e6f24f4,
     0x12e206de34995c8044621d7b681b0fa7c9573b6b9f390,
     0x41b609b20e92d80ccc3fa99a6b03a82b745d8a4820869,
     0xff59893b3a8cb23ecd4dacd27e50b4f3c00027e5b8490⟩ :=
 chain (by decide) (by decide) at64_33 (by decide +kernel)
theorem at64_27 : ledger 64 27 RankCycle.initial =
    ⟨0x6a4b9fb151c5de4f41e4ea924396c5971bd44521,
     0x4230e4408f87cf41e34f0dc6750100f2a1bc5a1725,
     0x3b699406bb8d7e49060d015b440d820be58b5ee1dd5,
     0xcfedf702437e9c1a558457c5360b1b3f931b650b754,
     0x324fde5246e1e0d38e88046ff948037ed8e73b62cf30⟩ :=
 chain (by decide) (by decide) at64_30 (by decide +kernel)
theorem at64_24 : ledger 64 24 RankCycle.initial =
    ⟨0x15d91001cce09165a967921f9dd5df38758d36c,
     0xd8379a5b6bd925402b2bea50b7d8c78268cd3e19,
     0xc06431213762bf0ce81780bf1eef0fa6d0fa169d4,
     0x2ab511787c69adbf985eab78f47480082d9835eec1,
     0xa10bb4d4b4583ea2664a6821f3d26876cea4f4c390⟩ :=
 chain (by decide) (by decide) at64_27 (by decide +kernel)
end A156.G2.ClipBridge.Pop.ScalarGrid
end
section
namespace A156.G2.ClipBridge.Pop.ScalarGrid
theorem at64_21 : ledger 64 21 RankCycle.initial =
    ⟨0x4727462b1e82d1fcbf4ff0ac13f970d52eb53,
     0x2c0472ec269ee5b8df34a652ea0d1e092b9c39f,
     0x271dccfc06a9ce36ca4be39cf8803f04deb44e13,
     0x8ad56259270b3b19aa2a241380e3a8c30b45b9e6,
     0x20b4e8c632150ad8bd07d405f06aaa7e04d5d6500⟩ :=
 chain (by decide) (by decide) at64_24 (by decide +kernel)
theorem at64_18 : ledger 64 18 RankCycle.initial =
    ⟨0xe7a59bebc30a4b959a5d7e56692f783a46c,
     0x8f4de2310dcaae8c20743f761d7ff925efe04,
     0x7f51a3ee5f5320f643733e5e1430035e9860e6,
     0x1c3c027c22023dc06d816f98606f44b6a26a7b3,
     0x6a6fcbfdd232f8310303e4481b850fa4a8dafa0⟩ :=
 chain (by decide) (by decide) at64_21 (by decide +kernel)
theorem at64_15 : ledger 64 15 RankCycle.initial =
    ⟨0x2f2157cbae27354313841f31e66400a781,
     0x1d2805ea78cebca068f1731eaf3ed62b7aee,
     0x19e71f57f6acb39c956f52d823fcc1b92e24b,
     0x5be6e0af7f9aa26af3745c489110391cb9a4c,
     0x15a754da037a730efbd12a78f2838c114f1820⟩ :=
 chain (by decide) (by decide) at64_18 (by decide +kernel)
theorem at64_12 : ledger 64 12 RankCycle.initial =
    ⟨0x996bd5219d00504d030b8f74840b71b8,
     0x5ee958e278d5b4a6046a223e53e440fb9b,
     0x5451d7570aa49470ebf2f1d8b1b881b808a,
     0x12b2869f6306510d2e78b824f3bf48b82cdd,
     0x467cb553e677a4019a1c8e572d1c51671ed0⟩ :=
 chain (by decide) (by decide) at64_15 (by decide +kernel)
end A156.G2.ClipBridge.Pop.ScalarGrid
end
section
namespace A156.G2.ClipBridge.Pop.ScalarGrid
theorem at64_09 : ledger 64 9 RankCycle.initial =
    ⟨0x2f2ce5f153e88d85b5ee95f745d4dc4,
     0x16f0e1cde095fb8fc39ea562246b60f84,
     0x121b21f7f75f7fc5915cb23e18c0c073d3,
     0x3f0f177f1926d1eb366ca731dc074b9d80,
     0xea606ce31ba44fcf683d63349f2f3625c0⟩ :=
 chain (by decide) (by decide) at64_12 (by decide +kernel)
theorem at64_06 : ledger 64 6 RankCycle.initial =
    ⟨0xb7c4fde61d5f09f8c21321ccb586e,
     0x5abb8eab3b298721bccf73243e883bd,
     0x443576a54d9092b3a70e0830d45b4d08,
     0xe575932166f0f371ea713643a20464ad,
     0x35d788418dfa4ff961987d824b2049540⟩ :=
 chain (by decide) (by decide) at64_09 (by decide +kernel)
theorem at64_03 : ledger 64 3 RankCycle.initial =
    ⟨0x1b8af42d9eede7b1b20150ac1d0f,
     0x12b007e3f8eadeb34ba95ddfc2b5eb,
     0xf95bba6d604df49ed4f6bbd116fe99,
     0x34b76d033ca377a0a95809ce6a5527e,
     0xc9b1af2369fd229ff172508e911e800⟩ :=
 chain (by decide) (by decide) at64_06 (by decide +kernel)
theorem at64_00 : ledger 64 0 RankCycle.initial =
    ⟨0x585d74f61ca62a0430406ad3cb,
     0x3b2571ccf6a5c6830a3592c22401,
     0x3419d013adb49dc948d7147d44fa7,
     0xb61274dcf1764c24f8e2b50916ac0,
     0x2b2d3cbfa57b1818a469e31ac71ee0⟩ :=
 chain (by decide) (by decide) at64_03 (by decide +kernel)
theorem cost64 : FirstCost.interval 53 64 :=
 FirstCost.interval_of 53 (by decide) at64_00 (by decide +kernel)
theorem band64 : FirstCost.interval 41 64 :=
 FirstCost.merge (FirstCost.merge (cost45) cost52) cost64
end A156.G2.ClipBridge.Pop.ScalarGrid
end
section
namespace A156.G2.ClipBridge.Pop.ScalarGrid
theorem all_rates : FirstCost.interval 29 64 :=
 FirstCost.merge (FirstCost.merge band32 band40) band64
theorem high_le :
  ∀ (y : A156.Sampling.Target) (E : List A156.Sampling.Position),E.Nodup→
  A156.G2.Thinning.B1.Y1 ≤ A156.Tail.retained E→
   (A156.G2.Thinning.sumFinQ E.length fun i =>
    A156.G2.Consumer.a150Weight E[i] *
     ((A156.G2.Thinning.MultiExpQ (A156.G2.Lift.slotW E) A156.G2.Thinning.B1.N fun c =>
      A156.Tail.direct (A156.Tail.law A156.C4Gates.frozenBooks y E[i]) (c i) -
       A156.G2.Lift.directCapMean 28 (A156.Tail.law A156.C4Gates.frozenBooks y E[i]) (c i)) /
      (A156.Tail.retained E : Rat) ^ A156.G2.Thinning.B1.N)) ≤ A156.Frozen.loss :=
 HighCurve.result.2.2 all_rates
end A156.G2.ClipBridge.Pop.ScalarGrid
end
section
noncomputable section
namespace A156.Episodes.Strata
open A156.Partition A156.Three A156.Accepted A156.Sampling A156.Tail A156.C4
def representative : Owner→ Position
 | .u16=>slot16
 | .u32=>⟨0,960,0,0⟩
 | .u64=>⟨0,960,0,312⟩
theorem stratum_representative (u : Owner) : stratum (representative u)=u:=by
 cases u <;> rfl
def noCarry : Target:=fun _ ↦ ⟨0,by decide⟩
theorem all_laws (β : Books) (y : Target) (p : Position) :
  law β y p=law β noCarry (representative (stratum p)) :=
 same_law (stratum_representative _).symm ..
theorem collapse (β : Books) (y : Target) (p : Position) (q : Nat) :
  gap β y p q=gap β noCarry (representative (stratum p)) q:=by
 rw [gap,gap,all_laws β y p]
theorem all_rows (β : Books) {q : Nat} (P : Owner→ Rat)
    (h : ∀ u,gap β noCarry (representative u) q≤P u) :
    ∀ y p,gap β y p q≤P (stratum p):=by
  intro y p
  rw [collapse]
  exact h (stratum p)
end A156.Episodes.Strata
end
end
section
noncomputable section
namespace A156.Episodes.Window
open A156.Partition A156.Cone A156.Three A156.U16Q17 A156.Tail A156.Episodes
open A156.C4 A156.Sampling A156.Prices A156.Accepted A156.Calendar
variable {p : Position} {q : Nat} (β : Books) (d n : Nat)
def strict (g : Fin 2) (r : GroupRoot (q+1)) :=
 ∀ i : Fin q,i.val<n→ β.roots g (r i.succ) d < β.roots g (r 0) d
def cdf (g : Fin 2) (x : Fin 9306) :=
 roots.prob (fun y ↦ β.roots g y d < β.roots g x d)
def rate (g : Fin 2):=roots.run (fun x ↦ cdf β d g x ^ n)
def cap:=if rate β d n 0 ≤ rate β d n 1 then rate β d n 1 else rate β d n 0
theorem iid_count (P : Fin 9306→ Prop) {q n : Nat} (h : n≤q) :
    (roots.iid q).prob (fun H ↦ ∀ i : Fin q,i.val<n→ P (H i))=roots.prob P ^ n:=by
  induction q generalizing n with
  | zero =>
    have z : n=0:=by omega
    subst n
    simp [Mean.prob,Mean.iid,Mean.point,ind,Rat.pow_zero]
  | succ q ih =>
    cases n with
    | zero =>
      simp only [Nat.not_lt_zero,false_implies,implies_true,Mean.prob,ind,if_true,
        Mean.const,Rat.pow_zero]
    | succ n =>
      have htest (x : Fin 9306) (H : Fin q→ Fin 9306) :
          (∀ i : Fin (q+1),i.val<n+1→ P (Fin.cases x H i)) ↔
          P x ∧ ∀ i : Fin q,i.val<n→ P (H i):=by
        constructor
        · exact fun f ↦ ⟨f 0 (Nat.succ_pos _),fun i j ↦ f i.succ (Nat.succ_lt_succ j)⟩
        · rintro ⟨l,r⟩ i
          cases i using Fin.cases
          · exact fun _ ↦ l
          · exact fun j ↦ r _ (Nat.lt_of_succ_lt_succ j)
      rw [Rat.pow_succ,Rat.mul_comm,←ih (n:=n) (by omega)]
      simp only [Mean.prob,Mean.iid,Mean.bind,Mean.point,htest,ind_and,Mean.scale,Mean.right]
theorem strict_rate (g : Fin 2) (hn : n≤q) :
  (roots.iid (q+1)).prob (strict β d n g)=rate β d n g:=by
 simp only [strict,Mean.prob,Mean.iid,Mean.bind,Mean.point,Fin.cases_zero,Fin.cases_succ]
 apply Mean.cong
 intro x
 exact iid_count (fun y ↦ β.roots g y d < β.roots g x d) hn
theorem cap_le (g : Fin 2) : rate β d n g ≤ cap β d n:=by
 have h : g=0∨g=1:=by omega
 unfold cap
 rcases h with rfl|rfl <;> split <;> grind
theorem cap_nonneg : 0 ≤ cap β d n:=by
 refine Rat.le_trans ?_ (cap_le β d n 0)
 rw [←strict_rate β d n 0 (Nat.le_refl n)]
 exact Mean.nonneg ..
end A156.Episodes.Window
end
end
section
noncomputable section
namespace A156.Episodes.DirectRoot
open A156.Partition A156.Three A156.U16Q17 A156.Tail A156.Episodes
open A156.C4 A156.Sampling A156.Prices A156.Accepted A156.Calendar
open scoped Classical
abbrev Label:=Fin 11
variable {p : Position} (t x : Pair p)
def agrees (l : Label) := ∀ r,r≤10→ (serial 4 x r=serial 4 t r ↔ r≤l.val)
theorem restrict {a b : Nat} (le : a≤b) (h : serial 4 x b=serial 4 t b) :
    serial 4 x a=serial 4 t a:=by
  induction b with
  | zero=>rw [show a=0 by omega];exact h
  | succ b ih =>
    by_cases e : a=b+1
    · rwa [e]
    apply ih (by omega)
    rw [serial_step,serial_step] at h
    have:=serial_bound 4 x b
    have:=serial_bound 4 t b
    omega
theorem classified (hp : owners p=16) : ∃ l,agrees t x l:=by
 rcases first_bad (fun i ↦ serial 4 x (i+1)=serial 4 t (i+1)) 10 with all|⟨a,w,b,v⟩
 · refine ⟨10,?_⟩
   have eq:=all 9 (by decide)
   intro r hr
   exact ⟨fun _ ↦ hr,fun _ ↦ restrict t x hr eq⟩
 · refine ⟨⟨a,by omega⟩,?_⟩
   intro r hr
   change _ ↔ r≤a
   constructor
   · intro h
     exact Classical.byContradiction (fun no ↦ b (restrict t x (by omega) h))
   · intro h
     cases r with
     | zero=>rw [serial_zero 4 x hp,serial_zero 4 t hp]
     | succ r=>exact v r (by omega)
def paid (l : Label):=min 10 (l.val+1)
theorem fixed (l : Label) (y : Pair p) (a : agrees t x l) (b : agrees t y l) :
   serial 4 x (paid l)=serial 4 y (paid l):=by
 have same {i} (h : i≤l.val) : serial 4 x i=serial 4 y i :=
   ((a i (by omega)).mpr h).trans ((b i (by omega)).mpr h).symm
 unfold paid
 by_cases top : l.val=10
 · exact same (by omega)
 have h : l.val+1≤10:=by omega
 rw [Nat.min_eq_right h]
 have u:=(not_congr (a _ h)).mpr (Nat.not_succ_le_self _)
 have v:=(not_congr (b _ h)).mpr (Nat.not_succ_le_self _)
 have eq:=(a l.val (by omega)).mpr (Nat.le_refl _)
 have er:=(b l.val (by omega)).mpr (Nat.le_refl _)
 rw [serial_step,serial_step] at u v ⊢
 have:=serial_bound 4 x l.val
 have:=serial_bound 4 y l.val
 have:=serial_bound 4 t l.val
 omega
def cursor (p : Position) (l : Label) : Cursor p 4 0 :=
 ⟨Sheet.start (paid l) (fun t x ↦ agrees t x l) (fun t x y ↦ fixed t x l y),
  Nat.min_le_left 10 _⟩
theorem base_cost (l : Label) :
  ((cursor p l).sheet).paid=paid l∧((cursor p l).sheet).clock=paid l:=by
 simp [cursor,Sheet.start,Sheet.add,Sheet.blank]
theorem power (r : Nat) (h : r≤10) :
   serial 4 x r=(64*x.1.val+(pairLeaf x).val)/2^(10-r):=by
 have eq:=growth 4 x r (10-r)
 rw [Nat.add_sub_of_le h,serial4_ten] at eq
 have z:=Nat.two_pow_pos (10-r)
 have a:=(Nat.le_div_iff_mul_le z).mpr eq.1
 have b := (Nat.div_lt_iff_lt_mul z).mpr (by rw [Nat.add_mul,Nat.one_mul];exact eq.2 :
   64*x.1.val+(pairLeaf x).val < (serial 4 x r+1)*2^(10-r))
 omega
theorem same_band {l : Label} (a : agrees t x l) (e : x.1.val=t.1.val)
    (r : Nat) (h : r≤6) :
    (pairLeaf x).val/2^(6-r)=(pairLeaf t).val/2^(6-r) ↔ 4+r≤l.val:=by
  have ax:=a (4+r) (by omega)
  rw [power x _ (by omega),power t _ (by omega),e,show 10-(4+r)=6-r by omega] at ax
  have z : 64=2^(6-r)*2^r:=by rw [←Nat.pow_add,Nat.sub_add_cancel h]
  have mul : 64*t.1.val=2^(6-r)*(2^r*t.1.val):=by rw [z,Nat.mul_assoc]
  rw [mul,Nat.mul_add_div (Nat.two_pow_pos _),
    Nat.mul_add_div (Nat.two_pow_pos _),Nat.add_right_inj] at ax
  exact ax
theorem color_eq {l : Label} (a : agrees t x l) (same : l.val=10) :
    pairColor x=pairColor t:=by
  have w:=(a 10 (Nat.le_refl _)).mpr (by omega)
  rw [serial4_ten,serial4_ten] at w
  have le : (pairLeaf x).val=(pairLeaf t).val:=by omega
  exact Fin.ext (congrArg (· % 2) le)
end A156.Episodes.DirectRoot
end
end
section
noncomputable section
namespace A156.Episodes.DirectRoot
open A156.Partition A156.Three A156.U16Q17 A156.Tail A156.Episodes
open A156.C4 A156.Sampling A156.Prices A156.Accepted A156.Calendar
open scoped Classical
variable {p : Position} {q : Nat} {l : Label} {t x : Pair p}
theorem owner (a : agrees t x l) : x.1.val=t.1.val ↔ 4≤l.val:=by
 simpa [owner_start 4 _ 4 (by decide)] using a 4 (by decide)
theorem direction (a : agrees t x l) {d : Nat} (hd : d<6) :
    (x.1.val=t.1.val∧branch (pairLeaf x) d=branch (pairLeaf t) d) ↔ 4+d<l.val:=by
  have z (e : x.1.val=t.1.val) :
      branch (pairLeaf x) d=branch (pairLeaf t) d ↔ 4+d<l.val:=by
    unfold branch
    rw [show 5-d=6-(d+1) by omega,same_band t x a e (d+1) (by omega)]
    omega
  exact ⟨fun h ↦ (z h.1).mp h.2,fun h ↦
    let u:=(owner a).mpr (by omega)
    ⟨u,(z u).mpr h⟩⟩
theorem opposite (a : agrees t x l) {d : Nat} (hd : d<6) :
    (x.1.val=t.1.val∧window (pairLeaf t) d (pairLeaf x)) ↔ l.val=4+d:=by
  constructor
  · rintro ⟨e,u,w⟩
    have exactLow:=(same_band t x a e d (by omega)).mp u
    have exactHigh : ¬4+d<l.val:=fun v ↦ w ((direction a hd).mpr v).2
    omega
  · intro h
    have same:=(owner a).mpr (by omega)
    exact ⟨same,(same_band t x a same d (by omega)).mpr (by omega),
      fun bad ↦ by have:=(direction a hd).mp ⟨same,bad⟩;omega⟩
def oppositeColor (g : Fin 2) : Fin 2:=⟨1-g.val,by omega⟩
theorem neighbor_color (a : agrees t x l) (same : l.val=9) :
  pairColor x=oppositeColor (pairColor t):=by
 have w:=(opposite a (d:=5) (by decide)).mpr (by omega)
 obtain ⟨_,u,v⟩:=w
 change (pairLeaf x).val/2=(pairLeaf t).val/2 at u
 unfold branch at v
 simp only [Nat.sub_self,Nat.pow_zero,Nat.div_one] at v
 apply Fin.ext
 change (pairLeaf x).val%2=1-(pairLeaf t).val%2
 omega
abbrev Profile (q : Nat):=Fin q→ Label
abbrev Palette (q : Nat):=Fin (q+1)→ Fin 2
def fixedColor (a : Label) (g u : Fin 2) :=
 if a.val=10 then g else if a.val=9 then oppositeColor g else u
theorem getColor (h : agrees t x l) :
   fixedColor l (pairColor t) (pairColor x)=pairColor x:=by
 unfold fixedColor
 split
 · exact (color_eq _ _ h ‹_›).symm
 split
 · exact (neighbor_color h ‹_›).symm
 rfl
variable (β : Books) (a : Profile q)
def good (g : Palette q) (r : GroupRoot (q+1)) := ∀ d,d<6→
 (∃ i,(a i).val=4+d) ∨ ∃ i,4+d<(a i).val ∧
   β.roots (g 0) (r 0) d ≤ β.roots (fixedColor (a i) (g 0) (g i.succ)) (r i.succ) d
def colors (v : Group (Entry p) (q+1)) : Palette q :=
 fun i ↦ pairColor (route (v i))
def fits (v : Group (Entry p) (q+1)) :=
 ∀ i,agrees (route (v 0)) (route (v i.succ)) (a i)
theorem exactly (v : Group (Entry p) (q+1)) (r : GroupRoot (q+1)) (w : fits a v) :
  (∀ d,d<6→ RouteRootD β v r d) ↔ good β a (colors v) r:=by
 unfold RouteRootD good colors
 apply forall_congr'
 intro d
 apply forall_congr'
 intro hd
 refine or_congr (exists_congr fun i ↦ opposite (w i) hd) (exists_congr fun i ↦ ?_)
 rw [getColor (w i),←and_assoc]
 exact and_congr (direction (w i) hd) Iff.rfl
end A156.Episodes.DirectRoot
end
end
section
noncomputable section
namespace A156.Episodes.DirectRoot
open A156.Partition A156.Three A156.U16Q17 A156.Tail A156.Episodes
open A156.C4 A156.Sampling A156.Prices A156.Accepted A156.Calendar
open scoped Classical
variable {p : Position} {q : Nat} (β : Books) (a : Profile q)
def supremum : List Rat→ Rat
 | []=>0
 | x::xs=>max x (supremum xs)
theorem upper {r : Rat} {xs : List Rat} (mem : r∈xs) : r≤supremum xs:=by
  induction xs with
  | nil=>contradiction
  | cons x xs ih =>
    rw [supremum,Rat.max_def]
    rcases List.mem_cons.mp mem with rfl|m
    · split <;> grind
    · have h:=ih m
      split <;> grind
def allColors (q : Nat) : List (Palette q) :=
 (List.finRange (2^(q+1))).map (digit (by decide : 0<2))
def charge (g : Palette q):=(roots.iid (q+1)).prob (good β a g)
def premium:=supremum ((allColors q).map (charge β a))
theorem bound (g : Palette q) : charge β a g ≤ premium β a:=by
 apply upper
 exact List.mem_map.mpr ⟨g,List.mem_map.mpr
  ⟨rank _ g,List.mem_finRange _,digits_rank _ _ _⟩,rfl⟩
def seed (p : Position) : Prefix p 4 q where
 target:=Compass.empty
 name:=fun i ↦ cursor p (a i)
 guard:=fun v r ↦ ∀ d,d<6→ RouteRootD β v r d
 rootPrice:=premium β a
theorem start_iff (v : Group (Entry p) (q+1)) :
  (seed β a p).start v ↔ fits a v:=by
 simp [Prefix.start,seed,Compass.empty,cursor,Sheet.start,Sheet.add,Sheet.blank,fits]
theorem valid (p : Position) : (seed β a p).valid:=by
 refine ⟨Rat.le_trans (Mean.nonneg ..) (bound β a (fun _ ↦ 0)),?_⟩
 intro v h
 refine Rat.le_trans ?_ (bound β a (colors v))
 apply Mean.weak
 intro r
 exact (exactly β a v r ((start_iff β a v).mp h)).mp
def labelAt (hp : owners p=16) (v : Group (Entry p) (q+1)) : Profile q :=
 fun i ↦ Classical.choose (classified (route (v 0)) (route (v i.succ)) hp)
theorem obtained (hp : owners p=16) (v : Group (Entry p) (q+1)) :
  fits (labelAt hp v) v :=
 fun i ↦ Classical.choose_spec (classified (route (v 0)) (route (v i.succ)) hp)
theorem roots_succeed {H : Tape q} {t} {c} (h : Assigned H t c) (e : c<27) :
    RootOK H t:=by
  cases h.2.2 with
  | root=>omega
  | spill r | fast r | mixed r | two r | deep r=>exact r
def policy (hp : owners p=16) (q c : Nat) : Policy p 4 q β c :=
 if h : c<27 then {
   seed:=fun x ↦ seed β (labelAt hp x.1) p
   safe:=fun x hx ↦ ⟨valid _ _ _,(start_iff ..).mpr (obtained hp x.1),roots_succeed hx.2 h⟩ }
 else Policy.free
theorem recording (hp : owners p=16) {c} (h : c<27) (x : Layout p (q+1)) :
    (policy β hp q c).seed x=seed β (labelAt hp x.1) p:=by
  rw [policy,dif_pos h]
end A156.Episodes.DirectRoot
end
end
section
noncomputable section
namespace A156.Episodes.FoldWord
open A156.Three A156.Tail A156.C4
open scoped Classical
abbrev LocalTest (A : Type) (q : Nat):=Fin q→ A→ Prop
structure Test (A : Type) (q : Nat) where
 waived : Prop
 mandatory : LocalTest A q
 hit : LocalTest A q
variable {q : Nat} {A : Type}
def Test.pass (c : Test A q) (w : Fin q→ A) :=
 (∀ i,c.mandatory i (w i))∧(c.waived ∨ ∃ i,c.hit i (w i))
def passes (L : List (Test A q)) (w : Fin q→ A) := ∀ c ∈ L,c.pass w
def outcome (L : List (Test A q)) (g : LocalTest A q) (w : Fin q→ A) :=
 (∀ i,g i (w i))∧passes L w
def restrict (c : Test A q) (g : LocalTest A q) : LocalTest A q :=
 fun i y ↦ g i y∧c.mandatory i y
def deny (c : Test A q) (g : LocalTest A q) : LocalTest A q :=
 fun i y ↦ restrict c g i y ∧ ¬ c.hit i y
def solve (a : Mean A) : List (Test A q)→ LocalTest A q→ Rat
 | [],g=>times q (fun i ↦ a.prob (g i))
 | c::L,g =>
  let rest:=solve a L (restrict c g)
  if c.waived then rest else rest-solve a L (deny c g)
theorem row (c : Test A q) (L : List (Test A q)) (g : LocalTest A q) (w : Fin q→ A) :
  outcome (c::L) g w ↔ outcome L (restrict c g) w∧(c.waived ∨ ∃ i,c.hit i (w i)):=by
 simp only [outcome,passes,Test.pass,List.forall_mem_cons,restrict,forall_and]
 grind
theorem minus (c : Test A q) (L : List (Test A q)) (g : LocalTest A q) (w : Fin q→ A) :
  outcome L (deny c g) w ↔ outcome L (restrict c g) w ∧ ¬∃ i,c.hit i (w i):=by
 simp only [outcome,deny,forall_and,not_exists]
 grind
theorem split {X : Type} (a : Mean X) (P R : X→ Prop) :
    a.prob (fun w ↦ P w∧R w)=a.prob P - a.prob (fun w ↦ P w ∧ ¬R w):=by
  have e : a.prob P=a.prob (fun w ↦ P w∧R w) + a.prob (fun w ↦ P w ∧ ¬R w):=by
    unfold Mean.prob
    rw [←Mean.add]
    apply Mean.cong
    intro w
    by_cases h : R w <;> simp [ind,h,Rat.zero_add,Rat.add_zero]
  rw [e,Rat.add_sub_cancel]
theorem correct (a : Mean A) (L : List (Test A q)) (g : LocalTest A q) :
   (a.iid q).prob (outcome L g)=solve a L g:=by
 induction L generalizing g with
 | nil =>
   have e : outcome [] g=fun w ↦ ∀ i,g i (w i):=by
     funext x
     simp [outcome,passes]
   rw [e,solve]
   exact independent_rows a q g
 | cons c L ih =>
   have e : outcome (c::L) g=fun w ↦ outcome L (restrict c g) w ∧
       (c.waived ∨ ∃ i,c.hit i (w i)):=funext fun w ↦ propext (row ..)
   rw [e,solve]
   by_cases h : c.waived
   · simp only [h,true_or,and_true,ite_true,ih]
   · simp only [h,false_or,ite_false]
     have r : outcome L (deny c g)=fun w ↦ outcome L (restrict c g) w ∧
         ¬∃ i,c.hit i (w i):=funext fun w ↦ propext (minus ..)
     rw [split _ (outcome L (restrict c g)) (fun w ↦ ∃ i,c.hit i (w i)),←r,ih,ih]
def price (a : Mean A) (f : A→ List (Test A q)) :=
 a.run (fun x ↦ solve a (f x) (fun _ _ ↦ True))
theorem exact_price (a : Mean A) (f : A→ List (Test A q))
  (P : (Fin (q+1)→ A)→ Prop) (h : ∀ v,P v ↔ passes (f (v 0)) (fun i ↦ v i.succ)) :
  (a.iid (q+1)).prob P=price a f:=by
 simp only [Mean.prob,Mean.iid,Mean.bind,Mean.point,price]
 apply Mean.cong
 intro x
 rw [←correct]
 apply Mean.cong
 intro w
 simp only [h,Fin.cases_zero,Fin.cases_succ,outcome,implies_true,true_and]
theorem indexes {k : Nat} (f : Fin k→ Test A q) (w : Fin q→ A) :
    passes ((List.finRange k).map f) w ↔ ∀ i,(f i).pass w:=by
  simp [passes]
theorem join (L M : List (Test A q)) (w : Fin q→ A) :
  passes (L++M) w ↔ passes L w∧passes M w:=by
 simp [passes];grind
end A156.Episodes.FoldWord
end
end
section
noncomputable section
namespace A156.Episodes.FoldWord
open A156.Three A156.Tail A156.C4 A156.Accepted A156.Partition A156.Episodes
open scoped Classical
variable {q : Nat} {A : Type} (s : Schedule q)
def meets (e : Nat) (f : A→ Nat) (x : A) (i : Fin q) (y : A) :=
 (s.role i e).plain=true∨(s.role i e).signed=true∧f x ≤ f y
def main (e : Nat) (f : A→ Nat) (x : A) : Test A q where
 waived:=s.miss e=true
 mandatory:=fun i y ↦ (s.role i e=.sign→ f x ≤ f y) ∧
   (s.miss e=true→ ¬meets s e f x i y)
 hit:=meets s e f x
def last (f : A→ Nat) (x : A) : Test A q where
 waived:=False
 mandatory:=fun _ _ ↦ True
 hit:=fun i y ↦ (s.role i 37).forward=true∧f x ≤ f y
theorem role_test (e : Nat) (f : A→ Nat) (x : A) (H : Fin q→ A) :
   s.priced e (f x) (fun i ↦ f (H i)) ↔ (main s e f x).pass H:=by
 have eq : s.supported e (f x) (fun i ↦ f (H i)) ↔
     ∃ i,meets s e f x i (H i):=by
   simp only [Schedule.supported,meets,exists_or]
 rw [Schedule.priced,eq]
 simp only [Test.pass,main,forall_and]
 constructor
 · rintro ⟨a,h⟩
   refine ⟨⟨a,fun i z w ↦ h.mp z ⟨i,w⟩⟩,?_⟩
   by_cases ex : ∃ i,meets s e f x i (H i)
   · exact .inr ex
   · exact .inl (h.mpr ex)
 · rintro ⟨⟨a,h⟩,b⟩
   exact ⟨a,fun z ⟨i,u⟩ ↦ h i z u,fun r ↦ b.resolve_right r⟩
theorem private_test (f : A→ Nat) (x : A) (H : Fin q→ A) :
  s.finalOK (f x) (fun i ↦ f (H i)) ↔ (last s f x).pass H:=by
 simp [Schedule.finalOK,Test.pass,last]
variable (β : Books)
def trip (w : Fin 12) (x : Fin 52) :=
 (List.finRange 3).map (fun d ↦ main s (3*w.val+d.val) (fun y ↦ β.triples y d) x)
def ending (x : Fin 78) :=
 ((List.finRange 2).map (fun d ↦ main s (36+d.val)
  (fun y ↦ β.terminal y ⟨d.val,by omega⟩) x)) ++
 ((List.finRange 2).map (fun d ↦ last s
  (fun y ↦ β.terminal y ⟨2+d.val,by omega⟩) x))
theorem ordinary (w : Fin 12) :
  (c52.iid (q+1)).prob (s.ordinary β w)=price c52 (trip s β w):=by
 apply exact_price
 intro v
 rw [trip,indexes]
 exact forall_congr' (fun d ↦ role_test s (3*w.val+d.val)
  (fun y ↦ β.triples y d) (v 0) (fun i ↦ v i.succ))
theorem terminal : (words.iid (q+1)).prob (s.terminal β)=price words (ending s β):=by
 apply exact_price
 intro v
 rw [ending,join,indexes,indexes]
 exact and_congr (forall_congr' (fun d ↦ role_test s (36+d.val)
  (fun y ↦ β.terminal y ⟨d.val,by omega⟩) (v 0) (fun i ↦ v i.succ)))
  (forall_congr' (fun d ↦ private_test s
   (fun y ↦ β.terminal y ⟨2+d.val,by omega⟩) (v 0) (fun i ↦ v i.succ)))
def product:=times 12 (fun w ↦ price c52 (trip s β w)) * price words (ending s β)
variable (a : DirectRoot.Profile q) (g : DirectRoot.Palette q)
def atRoot (x : Fin 9306) (d : Fin 6) : Test (Fin 9306) q where
 waived := ∃ i,(a i).val=4+d.val
 mandatory:=fun _ _ ↦ True
 hit:=fun i y ↦ 4+d.val<(a i).val ∧
  β.roots (g 0) x d.val ≤ β.roots (DirectRoot.fixedColor (a i) (g 0) (g i.succ)) y d.val
def root (x : Fin 9306):=(List.finRange 6).map (atRoot β a g x)
theorem root_cost :
  DirectRoot.charge β a g=price roots (root β a g):=by
 apply exact_price
 intro v
 rw [root,indexes]
 unfold DirectRoot.good
 simp only [atRoot,Test.pass,implies_true,true_and]
 exact ⟨fun h d ↦ h d.val d.isLt,fun h d l ↦ h ⟨d,l⟩⟩
end A156.Episodes.FoldWord
end
end
section
noncomputable section
namespace A156.Episodes.FoldWord
open A156.Three A156.Tail A156.C4
open scoped Classical
variable {N q : Nat} (pos : 0<N)
def number (P : Fin N→ Prop) : Nat:=A156.Coverage.mass (List.finRange N) (fun _ ↦ 1) P
def multiply : (q : Nat)→ (Fin q→ Nat)→ Nat
 | 0,_=>1
 | n+1,f=>f 0 * multiply n (fun j ↦ f j.succ)
def unit (N n : Nat):=((N^n:Nat):Rat)⁻¹
theorem unit_step (N q : Nat) : unit N (q+1)=(N:Rat)⁻¹*unit N q:=by
 rw [unit,Nat.pow_succ,Rat.natCast_mul,Rat.inv_mul_rev];rfl
theorem individual (P : Fin N→ Prop) :
  (uniform N pos).prob P=(N:Rat)⁻¹*(number P:Rat):=by
 simp only [uniform,Mean.prob,mass_rat,number]
theorem unsigned (q : Nat) (P : LocalTest (Fin N) q) :
  times q (fun i ↦ (uniform N pos).prob (P i)) =
   unit N q * (multiply q (fun i ↦ number (P i)):Rat):=by
 induction q with
 | zero =>
  simp only [times,multiply,unit,Nat.pow_zero]
  change (1:Rat)=1⁻¹*1
  decide +kernel
 | succ q ih =>
  rw [times,ih (fun i ↦ P i.succ),individual,multiply,Rat.natCast_mul,unit_step]
  grind
def signed : List (Test (Fin N) q)→ LocalTest (Fin N) q→ Int
 | [],g=>Int.ofNat (multiply q (fun i ↦ number (g i)))
 | c::L,g =>
  let rest:=signed L (restrict c g)
  if c.waived then rest else rest - signed L (deny c g)
theorem factor (L : List (Test (Fin N) q)) (g : LocalTest (Fin N) q) :
   solve (uniform N pos) L g=unit N q*(signed L g:Rat):=by
 induction L generalizing g with
 | nil =>
   rw [solve,signed,unsigned]
   simp only [Int.ofNat_eq_natCast,Rat.intCast_natCast]
 | cons c L ih =>
   rw [solve,signed]
   by_cases h : c.waived
   · simp only [h,ite_true,ih]
   · simp only [h,ite_false,ih,Rat.intCast_sub]
     grind
include pos in
theorem nonnegative (L : List (Test (Fin N) q)) (g : LocalTest (Fin N) q) :
  0 ≤ signed L g:=by
 have r:=Mean.nonneg ((uniform N pos).iid q) (outcome L g)
 rw [correct,factor] at r
 have u : 0 < unit N q:=Rat.inv_pos.mpr (Rat.natCast_pos.mpr (Nat.pow_pos pos))
 apply Rat.intCast_nonneg.mp
 exact Rat.le_of_mul_le_mul_left (by rwa [Rat.mul_zero]) u
def numerator (f : Fin N→ List (Test (Fin N) q)) : Int :=
 ((List.finRange N).map (fun r ↦ signed (f r) (fun _ _ ↦ True))).sum
theorem sum_cast {X : Type} (xs : List X) (f : X→ Int) :
    ratSum (xs.map fun x ↦ (f x:Rat))=((xs.map f).sum:Rat):=by
  induction xs with
  | nil=>simp [ratSum]
  | cons x xs ih=>simp only [List.map_cons,List.sum_cons,ratSum,ih,Rat.intCast_add]
theorem one_count (f : Fin N→ List (Test (Fin N) q)) :
  price (uniform N pos) f=unit N (q+1)*(numerator f:Rat):=by
 unfold price numerator
 simp only [factor]
 change (N:Rat)⁻¹*ratSum _=_
 rw [ratSum_map_mul_left,sum_cast,unit_step,Rat.mul_assoc]
end A156.Episodes.FoldWord
end
end
section
noncomputable section
namespace A156.Episodes.FoldWord
open A156.Three A156.Tail A156.C4 A156.Sampling A156.Accepted A156.Episodes
variable {p : Position} {k q : Nat} (β : Books) (s : Schedule q)
theorem root_fraction (a : DirectRoot.Profile q) (g : DirectRoot.Palette q) :
  DirectRoot.charge β a g=unit 9306 (q+1)*(numerator (root β a g):Rat) :=
 (root_cost β a g).trans (one_count (by decide) _)
def rankFee :=
 times 12 (fun w ↦ unit 52 (q+1)*(numerator (trip s β w):Rat)) *
  (unit 78 (q+1)*(numerator (ending s β):Rat))
end A156.Episodes.FoldWord
end
end
section
noncomputable section
namespace A156.Episodes.Eight
open A156.Three A156.Tail A156.Fts A156.C4 A156.Accepted A156.Episodes
open A156.Partition A156.Sampling A156.Prices A156.U16Q17 A156.Calendar
open scoped Classical
def columns:=[4,5,12,19,22,30,31,32]
theorem zeros (β : Books) (y : Target) (p : Position) (hu : stratum p=.u16)
   (q : Nat) (hq : q≤17) :
   column (law β y p) q 27=0∧column (law β y p) q 28=0∧column (law β y p) q 29=0 :=
 ⟨u16_col27_zero β y p hu q (by omega),u16_col28_zero β y p hu q (by omega),
   Col29.u16_col29_zero β y p hu q hq⟩
theorem selected_sum (a : Nat→ Rat) (h : a 27=0∧a 28=0∧a 29=0) :
  ratSum (selectedCols.map a)=ratSum (columns.map a):=by
 simp only [selectedCols,columns,List.map_cons,List.map_nil,ratSum,h.1,h.2.1,h.2.2,Rat.zero_add]
theorem exactly_eight (y : Target) (p : Position) (hu : stratum p=.u16) :
  gap A156.Close.books y p 17 =
   ratSum (columns.map (column (law A156.Close.books Strata.noCarry slot16) 17)):=by
 rw [Strata.collapse,hu,show Strata.representative .u16=slot16 from rfl,gap,split_columns]
 exact selected_sum _ (zeros _ _ _ rfl _ (Nat.le_refl 17))
theorem separate (h : ∀ c ∈ columns,column (law A156.Close.books Strata.noCarry slot16) 17 c ≤
   colUpper .u16 17 c) :
   ∀ y p,stratum p=.u16→ gap A156.Close.books y p 17 ≤ rowUpper .u16 17:=by
 intro y p hu
 rw [Strata.collapse,hu,show Strata.representative .u16=slot16 from rfl]
 apply low_of_cols _ _ (by decide) (by decide)
 intro c hc
 by_cases v : c=27∨c=28∨c=29
 · rcases v with rfl|rfl|rfl
   · exact u16_q17_col27_le_colUpper _ _ _ rfl
   · exact u16_q17_col28_le_colUpper _ _ _ rfl
   · exact Col29.u16_q17_col29_le_colUpper _ _ _ rfl
 exact h c (by simp [columns,selectedCols] at hc ⊢;grind)
end A156.Episodes.Eight
end
end
section
namespace A156.Episodes.Fast
open A156.Partition A156.Prices A156.Three A156.Two A156.Chronology A156.Geometry
open A156.Calendar A156.Cone
variable {q : Nat} {H : Tape q} {t a : Mark} {S : Pool q}
variable {i : Fin q} {e f : Nat}
def newRole (H : Tape q) (t : Mark) (S : Pool q) (i : Fin q) (e : Nat) :=
 Start t (H i) e∨S (i,e)
def optionalRole (H : Tape q) (t : Mark) (S : Pool q) (i : Fin q) (e : Nat) :=
 Start t (H i) e ∧ ¬ S (i,e)
def Far (a t : Mark) (e : Nat):=farPin (t.site e) (a.site e)
theorem far_live (h : Far a t e) : ¬live a t e:=by
 change 1025 ≤ rel t a e∧rel t a e ≤ 1028 at h
 rw [(offsets a t e).1]
 omega
theorem far_start (h : Start t a e) : Far a t e:=by
 rcases (isolated ..).mp h with j|r|s
 · exact far_at_gate (.inl j.1)
 · exact far_at_gate (.inr r.1)
 · exact far_at_gate (.inr s.1)
theorem far_new (b : Basis H t S) (c : Assigned H t 19)
   (h : newRole H t S i e) : Far (H i) t e:=by
 rcases h with r|s
 · exact far_start r
 obtain ⟨d,p,rfl,alt⟩:=(b.fast_exact c _ _).mp ⟨i,s,rfl⟩
 obtain ⟨l,r⟩:=at_sibling (t.bounded (d+1)) (Nat.mod_lt _ (by decide)) (edge_pair t d)
 unfold Far
 rcases alt with u|u
 · rw [u]
   exact l
 · rw [u]
   exact r
theorem next_young (h : live a t e∨Far a t e) : young a t (e+1) 4:=by
 change live a t e∨(1025≤rel t a e∧rel t a e≤1028) at h
 rw [(offsets a t e).1] at h
 unfold young bound
 rw [update,active,advance]
 have u : rel t a e=0∨rel t a e=1025∨rel t a e=1026∨rel t a e=1027∨rel t a e=1028:=by omega
 rcases u with b|b|b|b|b <;> rw [b] <;> omega
theorem apart (l : live a t e∨Far a t e) (r : Far a t f) (p : e<f) : e+9≤f:=by
 apply Classical.byContradiction
 intro h
 have w:=blackout a t (e+1) (next_young l) (g:=f-(e+1)) (age_rule.2.2 (by omega))
 rw [Nat.add_sub_of_le p] at w
 exact w r
theorem distinct_dates (b : Basis H t S) (c : Assigned H t 19)
  (x : newRole H t S i e) (y : newRole H t S i f)
  (l : e≤f+8) (u : f≤e+8) : e=f:=by
 have a:=apart (.inr (far_new b c x)) (far_new b c y)
 have a' := apart (.inr (far_new b c y)) (far_new b c x)
 omega
theorem live_excluded (b : Basis H t S) (c : Assigned H t 19)
   (x : live (H i) t e) (y : newRole H t S i f) (l : e≤f) (u : f≤e+8) : False:=by
 have z:=far_new b c y
 rcases Nat.eq_or_lt_of_le l with h|h
 · subst f
   exact far_live z x
 have:=apart (.inl x) z h
 omega
theorem selected (b : Basis H t S) (c : Assigned H t 19) (h : Hole H t e) :
  ∃ i j,i≠j∧(∀ l,S (l,e+1) ↔ l=i∨l=j) ∧
   (H i).site (e+1)=aim t e true true ∧
   (H j).site (e+1)=aim t e true false ∧
   observe (H j) t (e+1)=.idle ∧
   (∃ r : Role,r.fits (H i) t (e+1) ∧
    (r.change=true ↔ (t.path (e+1)).val≠previous t (e+1))):=by
 obtain ⟨i,j,ne,both,x,y⟩:=b.oriented c h
 obtain ⟨u,v⟩:=aim_position t e
 refine ⟨i,j,ne,both,x,y,?_,near_role (H i) t (e+1) (x.trans u)⟩
 apply Cone.outside
 change shift _ _=1025∨shift _ _=1028
 rw [y]
 exact v
theorem duty (b : Basis H t S) (c : Assigned H t 19) :
   (∃ i,S (i,e+1)) ↔ Hole H t e:=by
 constructor
 · rintro ⟨i,w⟩
   obtain ⟨d,h,id,_⟩:=(b.fast_exact c _ _).mp ⟨i,w,rfl⟩
   exact Nat.succ.inj id ▸ h
 · intro h
   obtain ⟨i,j,_,slots,_⟩:=selected b c h
   exact ⟨i,(slots i).mpr (.inl rfl)⟩
theorem no_predecessor (b : Basis H t S) (c : Assigned H t 19) : ¬ S (i,0):=by
 intro s
 obtain ⟨d,_,eq,_⟩:=(b.fast_exact c _ _).mp ⟨i,s,rfl⟩
 omega
end A156.Episodes.Fast
end
section
namespace A156.Episodes.Fast
open A156.Partition A156.Prices A156.Three A156.Two A156.Chronology A156.Geometry
open A156.Calendar A156.Cone
open scoped Classical
variable {q : Nat} {H : Tape q} {t a : Mark} {S : Pool q}
variable {i : Fin q} {e f j : Nat}
inductive Exit where
 | ordinary | signed | outer
 deriving DecidableEq,Inhabited
def Exit.radius : Exit→ Nat
 | .ordinary=>1
 | .signed=>2
 | .outer=>4
def Exit.wait : Exit→ Nat
 | .ordinary=>11
 | .signed=>10
 | .outer=>9
def Exit.consumed : Exit→ Nat
 | .ordinary | .signed=>1
 | .outer=>0
def Exit.rate : Exit→ Nat
 | .ordinary=>2
 | .signed | .outer=>4
def Exit.free (b : Exit) (e f : Nat):=min 11 (f-(e+b.consumed))
def Exit.dead (b : Exit) (a t : Mark) (e : Nat) :=
 released a t (e+1) b.radius
variable {b : Exit}
theorem first_return (x : b.dead a t e) (w : Far a t f) (lt : e<f) :
  e+b.wait≤f:=by
 have u : ¬ (b.radius+1)*2^(f-(e+1))≤1025:=by
  intro h
  have z:=blackout a t (e+1) x.2 h
  rw [Nat.add_sub_of_le lt] at z
  exact z w
 obtain ⟨s1,s2,s4⟩:=age_rule (g:=f-(e+1))
 cases b <;> simp only [Exit.wait,Exit.radius] at * <;> omega
def fee (b : Exit) (j f : Nat) :=
 if j+9≤f∧f<j+15 then b.rate else 1
theorem nominal (x : b.dead a t e) (w : Far a t f) (lt : e<f)
  (u : j≤e) (v : e<j+3) :
  j+9 ≤ f∧(b.free e f < 11→ f<j+15) ∧
  (b.free e f ≥ 11∨(b=.ordinary∧10≤b.free e f)∨(b≠.ordinary∧9≤b.free e f)):=by
 have bound:=first_return x w lt
 cases b <;> simp [Exit.free,Exit.wait,Exit.consumed] at * <;> omega
theorem late (x : b.dead a t e) (w : Far a t f) (lt : e<f)
  (u : 30≤e) (v : f<38) : False:=by
 have h:=first_return x w lt
 cases b <;> simp [Exit.wait] at h <;> omega
theorem ending (u : At a t e .leave∨At a t e .raw) : Exit.ordinary.dead a t e:=by
 rcases u with h|h
 · exact (launch a t e).1 h.1 h.2
 · exact (launch a t e).2.2.1 h.1 h.2
theorem signed (u : At a t e .sign) : Exit.signed.dead a t e :=
 (launch a t e).2.2.2.1 u.1 u.2.1
theorem outer (eq : a.site (e+1)=aim t e true false) : Exit.outer.dead a t (e+1):=by
 apply (launch a t (e+1)).2.2.2.2
 change shift _ _=1025∨shift _ _=1028
 rw [eq]
 exact (aim_position t e).2
noncomputable def nearAct (a t : Mark) (e : Nat) : Role→ Act
 | .join => .enter
 | .miss => .idle
 | .raw => .raw
 | .sign=>if Prices.signs a t e then .sign else .idle
theorem near_act {r : Role} (u : r.fits a t e) : observe a t e=nearAct a t e r:=by
  apply roles_unique (at_observe ..)
  have notlive:=(Role.properties u).2.1
  have exc:=(exclusive a t e).2
  cases r
  · exact u
  · change At a t e .idle
    refine ⟨notlive,?_⟩
    rw [isolated]
    simp only [Role.fits] at u
    grind
  · exact u
  · rw [nearAct]
    simp only [Role.fits] at u
    split
    · exact ⟨u.1,u.2,‹_›⟩
    · refine ⟨notlive,?_⟩
      rw [isolated]
      grind
def nearExit (a t : Mark) (e : Nat) : Role→ Prop
 | .join=>live a t (e+1)
 | .miss | .raw=>Exit.ordinary.dead a t e
 | .sign=>Exit.signed.dead a t e
theorem near_exit {r : Role} (u : r.fits a t e) : nearExit a t e r:=by
  cases r
  · exact gate_in u.1 u.2
  · exact (launch a t e).2.1 u.1 u.2
  · exact (launch a t e).2.2.1 u.1 u.2
  · exact (launch a t e).2.2.2.1 u.1 u.2
end A156.Episodes.Fast
end
section
namespace A156.Episodes.Fast
open A156.Partition A156.Prices A156.Three A156.Two A156.Chronology A156.Geometry
open A156.Calendar A156.Cone A156.Accepted A156.Sampling A156.Tail A156.U16Q17
open DirectRoot
variable {p : Position} {q e : Nat} {t a : Pair p} {l : Label}
theorem far_serial (u v : Nat) (x : u<v+1024) (y : v<u+1024) :
  ¬farPin (u%2053) (v%2053):=by
 intro h
 unfold farPin shift rot at h
 have b:=Nat.mod_add_div u 2053
 have c:=Nat.mod_add_div v 2053
 omega
theorem prefix_cut (h : agrees t a l)
  (f : farPin (here 4 t e) (here 4 a e)) : l.val<e:=by
 apply Classical.byContradiction
 intro no
 have same:=(h e (by omega)).mpr (by omega)
 have y:=growth 4 t e 10
 have x:=growth 4 a e 10
 rw [same] at x
 unfold here at f
 rw [show 4+6+e=e+10 by omega] at f
 exact far_serial _ _ (by omega) (by omega) f
theorem new_cut {β : Books} {x : Layout p (q+1)} {i : Fin q} {S : Pool q}
    (b : Basis (marks β (rest x)) (mark β (target x)) S)
    (c : Assigned (marks β (rest x)) (mark β (target x)) 19)
    (u : newRole (marks β (rest x)) (mark β (target x)) S i e)
    (h : agrees (route (x.1 0)) (route (x.1 i.succ)) l) :
    l.val<e:=by
  apply prefix_cut h
  rw [now_read β,now_read β]
  exact far_new b c u
def born (consumed e : Nat):=consumed + min 11 (10+e-consumed)
def hotMass (e : Nat) (l : Fin 10) :=
 if l.val<e then 2^(9-l.val+(if l.val+1=e then 1 else 0)) else 0
theorem total_hot :
  ∀ e : Fin 10,((List.finRange 10).map (hotMass (e.val+1))).sum=1024:=by
 decide +kernel
end A156.Episodes.Fast
end
section
namespace A156.Episodes.Fast.Trial
open A156.Partition A156.Prices A156.Three A156.Sampling A156.Accepted A156.Tail
open A156.Episodes.Unit17
open scoped Classical
def x : Layout slot16 18 :=
 (fun i ↦ ((if i=0 ∨ i=1 ∨ i=4 ∨ i=5 then ⟨0,by decide⟩ else ⟨1,by decide⟩),
   (if i=2 then 221065 else if i=3 then 100982665 else if i=4 then 0xc0180300601
     else if i=5 then 3852052467201 else 0),⟨0,count_pos slot16⟩),
  fun _ ↦ 0,fun w i ↦ if w=3∧i=1 then 1 else 0,fun _ ↦ 0)
def hist:=marks Row17.books (rest x)
def aim:=mark Row17.books (target x)
theorem neutral_name (i : Fin 17) (hi : 5≤i.val) : hist i=neutral:=by
 have h1 : i.succ≠1:=by intro h; have:=congrArg Fin.val h;change i.val+1=1 at this;omega
 have h4 : i.succ≠4:=by intro h; have:=congrArg Fin.val h;change i.val+1=4 at this;omega
 have h5 : i.succ≠5:=by intro h; have:=congrArg Fin.val h;change i.val+1=5 at this;omega
 have b : ¬(i.succ=0∨i.succ=1∨i.succ=4∨i.succ=5):=by
  simp [h1,h4,h5,Fin.succ_ne_zero]
 have h2 : i.succ≠2:=by intro h;have u:=congrArg Fin.val h;change i.val+1=2 at u;omega
 have h3 : i.succ≠3:=by intro h;have u:=congrArg Fin.val h;change i.val+1=3 at u;omega
 have empty : rank 12 (fun _ ↦ (0:Fin 52))=0:=by decide +kernel
 simp only [hist,marks,rest,readAt,sourceAt,x,if_neg b]
 simp only [if_neg h2,if_neg h3,if_neg h4,if_neg h5,
  h1,and_false,if_false,empty]
 rfl
theorem inactive :
  ∀ e : Fin 39,neutral.site e.val ≠ aim.site e.val ∧
   neutral.site (e.val+1) ≠ aim.site (e.val+1) ∧
   neutral.site (e.val+1) ≠ sib aim e.val ∧
   sib neutral e.val ≠ sib aim e.val:=by decide +kernel
theorem quiet_start (s) (hs : s<39) : ¬Start aim neutral s:=by
 obtain ⟨_,m,a,b⟩:=inactive ⟨s,hs⟩
 rintro ⟨_,u|u|⟨u,_⟩⟩
 · exact m u
 · exact a u
 · exact b u
theorem wide_limit (s : Nat) (hs : s≤36) :
   Width hist aim s 2≤5∧Width hist aim s 3≤5:=by
 let ok:=fun i : Fin 17 ↦ decide (i.val<5)
 have h:=visible_count (fun j ↦ (hist j).site s == aim.site s)
   (fun j ↦ decide (Start aim (hist j) s))
   (fun j ↦ decide (Start aim (hist j) (s+1)))
   (fun j ↦ decide (Start aim (hist j) (s+2))) ok (List.finRange 17)
 have b : ((List.finRange 17).filter ok).length=5:=by decide +kernel
 rw [b] at h
 have count:=h (by
   intro j
   by_cases z : j.val<5
   · rw [if_pos (show ok j=true by simp [ok,z])]
     exact one_name aim (hist j) s
   · have r : neutral.site s ≠ aim.site s := (inactive ⟨s,by omega⟩).1
     rw [neutral_name j (by omega)]
     simp [beq_eq_false_iff_ne.mpr r,quiet_start s (by omega),quiet_start (s+1) (by omega),
       quiet_start (s+2) (by omega)])
 simp only [Width,show List.range 2 = [0,1] by decide,show List.range 3 = [0,1,2] by decide,
   List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero]
 omega
theorem miss : Hole hist aim 11:=by
 have h : ∀ i,(hist i).site 12≠sib aim 11 ∧
     (sib (hist i) 11=sib aim 11→ (hist i).rank 11<aim.rank 11):=by decide +kernel
 refine ⟨by decide,?_⟩
 rintro (⟨i,b⟩|⟨i,b,r⟩)
 · exact (h i).1 b
 · exact Nat.not_le_of_lt ((h i).2 b) r
theorem success : trial Row17.books 19 x:=by
 have a : ∀ i,(hist 0).site 38=aim.site 38∧aim.bottom i≤(hist 0).bottom i :=
   by decide +kernel
 have pv : Private hist aim:=fun i ↦ ⟨0,a i⟩
 have roots : RootOK hist aim:=fun _ _ ↦ .inr ⟨0,rfl,rfl,Nat.le_refl _⟩
 have direct : ∀ j : Fin 38,j.val≠11→ sib (hist 0) j.val=sib aim j.val ∧
     aim.rank j.val≤(hist 0).rank j.val:=by decide +kernel
 have fast : ∀ e,Hole hist aim e→ Repair hist aim e 1:=by
   intro e f
   have eq : e=11:=Classical.byContradiction fun ne ↦ f.2 (.inr ⟨0,direct ⟨e,f.1⟩ ne⟩)
   subst e
   apply (raw_one hist 12 (sib aim 11) (Nat.mod_lt _ (by decide))).mpr
   exact .inr ⟨⟨1,by decide +kernel⟩,⟨2,by decide +kernel⟩⟩
 have rings : RingOK hist aim:=by
   intro e l
   by_cases d : e=11
   · subst e
     exact .inr (raw_mono hist (by decide : 1≤37-11) (fast 11 miss))
   · exact .inl (.inr ⟨0,direct ⟨e,l⟩ d⟩)
 have narrow : ¬Spill hist aim:=by
   rintro ⟨j,hj,v⟩
   have u:=wide_limit (3*j) (by omega)
   split at v <;> omega
 exact ⟨⟨⟨pv,fun d l ↦ .inl (roots d l),rings⟩,
   fun d ↦ miss.2 (d.2.2 11 miss.1)⟩,
   ⟨pv,rings,.fast roots narrow ⟨11,miss⟩ fast⟩⟩
def atFee (i : Fin 17) (b : Exit) (r f : Nat) :=
 b.dead (hist i) aim r∧Far (hist i) aim f∧r+b.wait=f ∧
  dyadic (b.free r f)=(b.rate:Rat)/2048
def net :=
 atFee 3 .ordinary 5 16∧atFee 4 .signed 5 15∧atFee 2 .outer 12 21 ∧
 (hist 1).site 12=Calendar.aim aim 11 true true ∧
 (hist 2).site 12=Calendar.aim aim 11 true false ∧
 (hist 3).site 5=(hist 4).site 5∧(hist 3).path 5≠(hist 4).path 5 ∧
 hotMass 5 4=64 ∧
 ((hist 3).owner=aim.owner∧(hist 4).owner=aim.owner)
theorem hot : net:=by
 unfold net atFee Exit.dead Far released young bound live farPin
 decide +kernel
def chargedStarts :=
 At (hist 3) aim 5 .raw∧At (hist 3) aim 16 .raw∧At (hist 3) aim 27 .raw ∧
 At (hist 4) aim 5 .sign∧At (hist 4) aim 15 .sign∧At (hist 4) aim 25 .sign ∧
 At (hist 4) aim 35 .sign∧At (hist 1) aim 12 .raw∧At (hist 2) aim 21 .raw
theorem required : chargedStarts:=by
 unfold chargedStarts At Prices.side keep Prices.signs
 decide +kernel
def critical (i : Fin 17):=DirectRoot.agrees (route (x.1 0)) (route (x.1 i.succ)) 4
end A156.Episodes.Fast.Trial
end

