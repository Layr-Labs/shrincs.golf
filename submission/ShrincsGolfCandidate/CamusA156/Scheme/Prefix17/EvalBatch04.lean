-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Scheme.Prefix17.Hist0LowTo1
import ShrincsGolfCandidate.CamusA156.Scheme.Prefix17.Hist1Eval
import ShrincsGolfCandidate.CamusA156.Scheme.Prefix17.Check0Main
import ShrincsGolfCandidate.CamusA156.Scheme.Prefix17.Check1Main
import ShrincsGolfCandidate.CamusA156.Scheme.Prefix17.Hist0Mid
import ShrincsGolfCandidate.CamusA156.Scheme.Prefix17.Hist1Mid
import ShrincsGolfCandidate.CamusText.MathBlocks
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
section
namespace A156.Prefix17
open A156.Accepted A156.Episodes.DirectRoot A156.Fts A156.GuardedRoots A156.RootProj
noncomputable def valGrid_0_25 : Grid6 :=
 ⟨⟨0,0x73621,0xb73ad5b83,0xed176ed9464f9,0x1214bea8926860cadb,0x158d20f477f26385d71da9,0x1963ab30e7cd37b43243acf11b,0x1db62b5ebb2106f8f9ecbe0e4ac729,0x22a0711e26fe0a2f131f0fd1710afe68bb,0x283f95472574abd9c6f4ec1cfb945c67b5c9e9,0x2eb36db4f6d7cb0c4cd7ffd3858cb8e83edfe601db,0x361f851b819999fa64e959bf8b975aa8e91ed2bc68a5a9,0x3eabfe74846832f66c34190300ebfca818ef4d9ab9e04e9efb,0x48868184e9330055fecda9d144c5e054793ac24bdb463e72dbf169,0x53e33a3e01e7313336167d06b05ef5111d1d8a9f2a0d08ee2440c2261b⟩,
 ⟨0x73746,0x5c388f28f,0x50000d6d66519,0x499ade4e8d919df9f,0x468d2cae3dfdb397b5fd9,0x459deb8bd015fcd23332f5167,0x462e4da3c45405faf73f046b24051,0x47ec00c0b272ef6f1ff1fc4a391a048ff,0x4aacb33b80dc4084f7794fa646c8af26b61a9,0x4e5c941bee4eeb0beb246b25b04e6de815618de97,0x52f5b0de04d6362340a84bd83a437b34c567779de3b41,0x587b91f188bb2946b68c613a9fdb07d12e92bed23abd61cef,0x5ef8f2f85324ac123533dfd379d69cb8a3376b0682ae0a47f1299,0x667e956a8bc6169a13357a18733c354ffb337ab86c0a57576f2a33907,0x6f22b1a353aeee60438b28b77c517017eb1c8ae9247028356046e8316b3b1⟩,
 ⟨0x12575a4e,0xf71ec22377f,0xddd8616e57cacd1,0xd06938c3f9d849bc7c3,0xca45ca4ff25a1ce82540fe9,0xc91dad2b66fad7bdf8631045ffb,0xcbba013c1a403aa18cbd772f05b5b21,0xd17593321dc615fe5c21ccc6787cc402053,0xd9fbb819ca25aaef25fd2fffe9701806fd57259,0xe5282e26ee22bc15be8410490dce9cdeaf90aea19eb,0xf2f6c238d17f25220032fac7a9f0b7ddf713f45bf37c351,0x1037abe7a6a779f16161502584d7d989691fe61c48a991bce343,0x116da6115bf2c86bfd43128626c782d551b2e3950e5a33226d1af909,0x12d4c8cbabc5d851554daa8ab2ea5c3428e07f8fce01ce7fac8e9fdfa05b,0x14717ce111d54bd434b838e1762a553268f4e83985813f7f4d2f018eda90b581⟩,
 ⟨0x3a9332229e,0x332e8a19b0132f,0x2f0906aeffea6e2ae1,0x2cd53e3f4104e8939c2ec7,0x2be98f25fc457e75a58715f961,0x2bec89284ca7053dc71b82d05504ef,0x2cadc0a57d25e23a7b8e1de461d3090ef9,0x2e13106e18285714b55e993b9b5ee9dcb5e8a7,0x300f62129eea10cf17337bceeb4297275022615f71,0x329dfe4980aa5c4723467c656b3c606604c3d380c2555f,0x35c0162de465f136909be1dd79d8cae9cf6fbcfd1f4462ca29,0x397b6fc1d87a7a7de6d8fcd03f40a03fed8e4eba9dd07ec2afdad7,0x3dd9b0922fabf71ac381b987a614eb6bb7d721c22d1908d294a2aa00a1,0x42e804cc68d18df442b87cc1ba74d26d94cc325bb258430ef471f6c0f2b20f,0x48b7013ef1b12c2b7296d41f613853793ebec9f4b1cfeeaf10ce4063df43e456d9⟩,
 ⟨0xd507f9ef5c76,0xbf487559c8cad917,0xb2e152400befa5e96c29,0xac7089b3f10b3de0b6fb4ffb,0xaa2de04674e01766634c56ecf4e1,0xab2062cb4a6e67ea4b2d5af7b5367773,0xaebdd17b2fe53810f96f956668d1f0a83819,0xb4bb52ecc67c432e0f5e04c28126a69640fa514b,0xbcf58076e0f310bec2bd1669cf56e19e9a5569ad47d1,0xc763d11f82207c4ec8928ee3e0f13a23ff0ae1977202ff63,0xd411c680d3c3eba5bf9dd7dcc65ff760ec1a1960f47f08136149,0xe31b2d23769157c5c23bbcd26d52be7c0a1dff42fb118b2732bd8b3b,0xf4aa1f33e2bad1fa1cc71395656970f597ccaab9379a7c5be4de68d2d581,0x108f61e520d9c3e46cddcf28da493c57538f9f24a6745394cc575718e9060f4d3,0x12043ea2f057775cd098c1384fcd3f9af4c469e38955f25607727cc8e8b740cfefe79⟩,
 ⟨0x34af9ff988a3026,0x304b084bd38e7cda87f,0x2dc794125051d43644c7bd1,0x2c8a254417c86ed8c6f8d66e927,0x2c3e04bee1b5614fb9df5846d7caaf1,0x2cb3823deba535ed91971ba88cd9096c5cf,0x2dcfb0c6798328cfc8d093d6ff6d9987e0378c9,0x2f84361f9485f5934c319e766c1fbb86176e601cfc7,0x31cb020835db5fdd5ff58c18a7043c737d291367f31c601,0x34a3fa7f00fe1036a4b494cdefa4765a75c30489d7a33d9c3bf,0x3813afc1606966596379e26b3903681bbc2fbb96f405605aca7fd79,0x3c22a416714bcdaf1f3a72f1a16a96cf2da3a8d24667794ec909fffce77,0x40dcecde3e2632d415ac0a27f3b77c1f3a5f5509411506b9d782d5bad1e7eb1,0x46520e2f0db81639b6d6f03c559acb2ff059c28289aa4a033c98f8991a8e998ccef,0x4c950045880e20630d4b07da7ff814e0d6670fe15cd026a174aa582ea59bfd1454dc5a9⟩⟩
private theorem eval_0_25 : Grid6.beq (walkLo 2 litH_0_25 litC_0_25 litC_1_25 (BStack.cons ⟨12,12,litC_0_1,litC_1_1⟩ (BStack.cons ⟨0,0,zeroTree 1,zeroTree 1⟩ (BStack.nil))) 0 0 0 Grid6.zero) valGrid_0_25=true :=
 by decide +kernel
theorem maskPair_0_25 :
   (∀ n t,1 ≤ n→ n ≤ 5→ t < 15→ maskSum A156.Close.books 0 25 n t=valGrid_0_25.get n t) ∧
   (∀ t,1 ≤ t→ t < 15→ maskDiff0 A156.Close.books 0 25 t=valGrid_0_25.get 0 t):=by
 have hopp : oppositeColor 0=1:=by decide
 refine maskSum_diff0_of_walkLo 0 25 2 (by decide)
   litH_0_25 litC_0_25 litC_1_25 (BStack.cons ⟨12,12,litC_0_1,litC_1_1⟩ (BStack.cons ⟨0,0,zeroTree 1,zeroTree 1⟩ (BStack.nil))) 0 0 0 valGrid_0_25
   rfl (by decide) sem_h_0_25 sem_c_0_25 (by rw [hopp]; exact sem_c_1_25) ?_ eval_0_25
 intro x
 rw [countB_eq_of_bits 0 x 57 true false false true true true 0 1 1 1 9 25 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,hopp]
 simp only [Bool.false_eq_true,↓reduceIte,BStack.eval,countA]
 rw [lookupTree_take_eq_countStrict 0 0 x 25 1 0 litC_0_1 rfl rfl (by decide) sem_c_0_1,
     lookupTree_take_eq_countStrict 0 1 x 25 1 0 litC_1_1 rfl rfl (by decide) sem_c_1_1]
 first | done | omega
noncomputable def valGrid_1_25 : Grid6 :=
 ⟨⟨0,0x7214d,0xb4d85ae61,0xe9ce327234d13,0x11d28cb71ba6e6961d,0x153c510a681fb9ac272183,0x19020bc9bcee6c28618f54d0c5,0x1d40d97a13883801f810604c105a0b,0x22142aed9f02e15595a2a79a18fa02ce1d,0x2798e6bb7ccf69af8fd5b3a9b6202c34b5c2b3,0x2deec23191bd2b93ba71f9fdbe134985e849196875,0x3539278b83faaa794552a05d0f223b94abc9b57eef319b,0x3da00e1349d1ef73029f8d57753ee3875cbf71a2d9be92350d,0x4750df441a1982f35b1325ac4317b273e5044e34f12bb7dd724d43,0x527f70fe242c7f2f3d6a32733dd297d0f0803d05685e7d894b765e06e5⟩,
 ⟨0x72cce,0x5b759e355,0x4f3da8cdf1629,0x48dda59ef3b6dbd39,0x45d1ed503546f1c91e121,0x44dfb79b72a5bfcb61b183df9,0x4568a055754261403873071508a11,0x471b4d3cf82fafc7ac0a82a2312b06a09,0x49ce5cfb535a8b47f9678d29346e48b2f5b61,0x4d6eb8d1a8842e587c3061244547257ae8d0dc759,0x51f6ebce054561097d02e60ab9931f54d2f0ee3060331,0x576ac606fff7994b1f0b70ac0fbfc96d802af3b91d74aa4a9,0x5dd51e5e200e7a0f8bc44d43097da1e755400885ae32d132c1401,0x6546ada6ea649ac84f4d7a0cc310d632cfd4e2a3d97fc254dcc77c4f9,0x6dd586238240fd552e28794a75bec63e3ed8832972cc54a0e10cef584abd1⟩,
 ⟨0x1221b2a2,0xf3de61e6803,0xda9b288eaca16ff,0xcd17f7034b8358c6283,0xc6cb56b1d4aff59bf1c120f,0xc566f7e5026b58b7a30d1536453,0xc7b56db92e8276314165766a9493e3f,0xcd122b59fd6bee54b470471b5d8c4a36b63,0xd5286a34806fc58f54e029a7773531629426cef,0xdfd321055814c13924871f11d6bb12a5af80c0a8c73,0xed0cbd8c9b844cbe699d599f807d9990edec17a1ff6749f,0xfce6a13056c0b225fdca81e1f5579c5eff063fc166bc2bbfb83,0x10f849f008a4fc93a89b2842a0311dfe54da2cf51632a93d7ffa594f,0x1251aad7dbda4c52da59e33a77f48e13c836a4b46029439b66ae48f2b893,0x13debe80dce84608008ee88c6724125428880aef28027b9d626e9c6da30e9eff⟩,
 ⟨0x3a0def6efe,0x32a27f6da2bbd7,0x2e731a4a107cf72acf,0x2c32dbf9f1aab236bbdce7,0x2b382bedfa3a36884ab7c308df,0x2b2965c0e63de0c805548579218f97,0x2bd5c8a298dccbb38859abe87cb9ace16f,0x2d22c50dfb8a714b9c8d9e6a8f659bedfd88e7,0x2f02c946b61dd57b798212e142fd37df4793fa487f,0x31709242d51468aa99c6ff11aea99d231444c380d020b7,0x346cb39b8b85e839855d3e5379ac03455c8ca55f8f2ef5208f,0x37fc41c6163e93a2e8e6c23bb78110aff2a7a66786534bb7647787,0x3c2819cfd70c08bedd970640b990c865029c72cb20568ec95e862a019f,0x40fc8511370461aac5a5727c3aee06d49624d04997ddc388aad0e33a4f2f57,0x4689175702c37e9a87edbc7da2186aaf4a9a5c930746ab99451530b865566e4faf⟩,
 ⟨0xd456867547aa,0xbe491a2e2781f7a7,0xb19c20e1dc9977f97d6b,0xaae9b16974404ee4036768af,0xa865765af20a6cff2daf2a52cf8b,0xa912a9ecad6e1c652e1b18669997451f,0xac6397705ad6b21ff337d7205e3fa717b07b,0xb20a3d0f708cbce52c94ed8c711130a1632b7e2f,0xb9e03abe32149194c66ec5bc29debf90b7896a6530ab,0xc3da1e4687cdb50f472fa0baf9212df23565b1330fb38abf,0xd000736a902ff6d444b95ba2aba81bca7d2e54eed4abab8318db,0xde6bea42bd7f9c7121e2c70ba04b5969afd62069c263c38269d93b4f,0xef434244235c10ee5f79cd8addfd56cb3dd618e17902ab18ba0d1e9d6e0b,0x102ba4ddcaa67dbf0794b4817342b02f8e2991f273030d5dc20c3c4d790f6d1df,0x11911b37c755f72ba816328f1b2aa9b09d1e632a7fc113a5fd35b2a6d790025eb383b⟩,
 ⟨0x34cc66c461b48c6,0x304c4bb1ebd7c18417f,0x2db342aea0649d8b8a79eb7,0x2c63f4e21a5ba43479d18f8b1bf,0x2c07cf714b635a4e3fa065c2de320e7,0x2c6d9c124f22204f484a053426e82ff0eef,0x2d792bc345d74f64e48d61aae479676972d60b7,0x2f1b13621d00315b8796c091f0af96c3c6f66485e7f,0x314c52052d07339a97e4f2d1b4265b999b64e0bd9414787,0x340bef1d6cee4849c3d62850513185890569a84b90c2cfad98f,0x375da2cedcbf0b27848b1739c14e88e7087a04f31b2691f550da357,0x3b4914110b55a810d71809e6968c198244a1e8df3914d66366df0cdcd9f,0x3fd97185f3900014bcbdfcb896f68173659d6cd3b4a8e36a9d4f42068758a27,0x451d45d5a18dbd4242c9c1a6832a7bcd3bfd109845cd002a679d28c79e4801040af,0x4b26766bfa0f106bd3323c9f82c52df364b6c6a70a9fc1fb92eb8ec7b125632eec9a7f7⟩⟩
private theorem eval_1_25 : Grid6.beq (walkLo 2 litH_1_25 litC_1_25 litC_0_25 (BStack.cons ⟨12,12,litC_1_1,litC_0_1⟩ (BStack.cons ⟨0,0,zeroTree 1,zeroTree 1⟩ (BStack.nil))) 0 0 0 Grid6.zero) valGrid_1_25=true :=
 by decide +kernel
theorem maskPair_1_25 :
   (∀ n t,1 ≤ n→ n ≤ 5→ t < 15→ maskSum A156.Close.books 1 25 n t=valGrid_1_25.get n t) ∧
   (∀ t,1 ≤ t→ t < 15→ maskDiff0 A156.Close.books 1 25 t=valGrid_1_25.get 0 t):=by
 have hopp : oppositeColor 1=0:=by decide
 refine maskSum_diff0_of_walkLo 1 25 2 (by decide)
   litH_1_25 litC_1_25 litC_0_25 (BStack.cons ⟨12,12,litC_1_1,litC_0_1⟩ (BStack.cons ⟨0,0,zeroTree 1,zeroTree 1⟩ (BStack.nil))) 0 0 0 valGrid_1_25
   rfl (by decide) sem_h_1_25 sem_c_1_25 (by rw [hopp]; exact sem_c_0_25) ?_ eval_1_25
 intro x
 rw [countB_eq_of_bits 1 x 57 true false false true true true 0 1 1 1 9 25 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,hopp]
 simp only [Bool.false_eq_true,↓reduceIte,BStack.eval,countA]
 rw [lookupTree_take_eq_countStrict 1 1 x 25 1 0 litC_1_1 rfl rfl (by decide) sem_c_1_1,
     lookupTree_take_eq_countStrict 1 0 x 25 1 0 litC_0_1 rfl rfl (by decide) sem_c_0_1]
 first | done | omega
noncomputable def valGrid_0_36 : Grid5 :=
 ⟨⟨0x18ee60,0x406710fc24,0xa6773364129350,0x1ae87a37be27a5ecae0,0x45a21e0ecdb54fc8e7ff080,0xb44d80fb3087475eccca4502780,0x1d321120bbc67953f76d1eaeea5c4400,0x4baed214bfdda1e7deb43189b0a77e6daa00,0xc44cec215fb443b872b5e8a2fe879ffae4efa800,0x1fd6e215cf5d0dd3df719c9f01d8e8a007bdb09eb1800,0x52ac52aa593e21e70311f8ea5bf435d3ff4f9ef20bec30000,0xd6c818b3883bb1a0081d7b7f2bddcb6ebb85cc7758adeb08c2000,0x22e4a1730dc36299f1adb89b14a3500bf921999b301b5a59a46ca18000,0x5abefd17ee7c9ad600a119699eef7e6fd0f0ffe43a002018d0299c3a778000,0xec1f8599e4f546dfb417839ef43d55a5007c7cc7067686069641bac9cbbe2c0000⟩,
 ⟨0x76b8e1ac,0x13464866a9ca8,0x321748063f90049b8,0x823caf486e3f4c6bcce30,0x152c596f654d41fbdfd9812920,0x3719b2d3128ded4f59c6aaf78108c0,0x8f744f33db85e1efad6fcbff74e6fd5680,0x175a5a5859579dce4b79adab33797850ad86f00,0x3cda22271ff52f54242fc421114b97c51397c61f200,0x9ea1f171a30e5abc31f80685d2c97f28fef0442cf462c00,0x19db430d921fd05776d51cbd8bf07e53d6b67ad689da86202800,0x4375abaa72a9a1208fc4a8351b336fd3b8fe46ffb73c7c06c2387000,0xb012b6b3607061a4430e7c9d7d54fc2cfc98d08f6cc01a788f6edb462000,0x1cbbdc44d99e32b432b23ba87a54d61c47da8ab40b55d52775993b950d968c000,0x4b0e3742a515300cf3e6544222817e9d950c40159774cf1fb5db87111372abbfe8000⟩,
 ⟨0x29f80ab66c0,0x6d6ef6928147e9c,0x11d73525fdc1e3f6b200,0x2e8d906001ec1ff96d220b00,0x79846d022708819f184052104740,0x13d4eb08beca212f51835ef1a572dba00,0x33cd77ba97fe6512e1536b7deeaa277982b00,0x875c254e913152404ddb607780a2cd8ec95e38c00,0x161d01724c27df5646fe2f6907dbecd8014da750b5b400,0x39d1fa2b64b8c17f800d295032239392b26655f27c250f0000,0x973ba2e5b27621be1264f6d2dbdc08178f518a26ae2a59ce72f000,0x18bafccbd8480f3ae14e8356ce69731121ef28628ef4a5c538d5a714000,0x40b9a0591b6b9ae22c5e93062cbf3d60e565f4b8281aac5ac969b3927484000,0xa973da661bac43d113fdea667278c4cad15bd52876899c982ac970880d6c4320000,0x1bbc47993df08b9aa6dd8a8b8df536ba9e10e649b65f1295f72812186ffc3b072e830000⟩,
 ⟨0x1090ddf8b0a4e4,0x2b5061a0abff33b758,0x7148af2bbaf86d74b67618,0x1285e8c56da7011499e8e616670,0x307921c990d803fd3db9ca6e92736a0,0x7ee29f11c6a506300412bcdc15913b49dc0,0x14c3b393e67ee01aa0d15b60da7b731f315d2480,0x3662365aa128cff62c84c72d7c3bc37f296ade8f7300,0x8e7914c481b4c4c8d2e039f461d34b487f0451d0b77f0a00,0x17558986ddecd0b69a874cda74c9c835dd121927112c18eb4fc00,0x3d298e4d36146015f1e51c830cf629528990674f29951a62088f80800,0xa05b689ba0e95a0d03aae078101c0eb906a7a70c909b2490b60e2f8c6b000,0x1a489003eee262e28ca43190e45bfbb672c29a2a9744cdd1162b05005dfa43a000,0x44f203b4ea4af5b15695a528d1767376f8d0cac5e049feff79fef18121b579108dc000,0xb4e601e898fb3278b6bd53714ec71d761c9c8463df238bfadf2364acd1609fd3fe12ac8000⟩,
 ⟨0x70fa61b4bd774ef8,0x12803e24926f83e44474c,0x307c776d90e61009569d95960,0x7f19931962725c46468687ab9ebc0,0x14d40befe0adcbb72d95dbc7afb27334c0,0x369fbb1efffb5dcf5406926d3f770caa940d00,0x8f49dacc8b3e47e34e5b41412043e583efb1b08100,0x177f4d1bc3472b4351678894bf006507ba92deffd881800,0x3daa4a0d4ee2198c445f69f65716d28a155d8b51f47587b8c00,0xa1ddef50de0e872be568e0bfe3feb0812108f6aa3087ce5e8f63000,0x1a8fb573e24374912cd070a3ff529abd857db8a1917b62e2d009524c5000,0x45c0769d9b2ad269ea85647e42100171e3349c630964395de8d2d5e8e8820000,0xb7361a808dc6b62963f6963a3fd48bfd1623a0c2f5b98feef606713555df56f5c000,0x1e15396a284273659a06d7b67ac3f65d14fe7ecff89934a1d6333d62af2826f44aec50000,0x4f0c8e333138a86bb29e8ebc70d1982a9decd7084ba77f9550e2b8d05ebc40a7e0a9743590000⟩⟩
private theorem eval_0_36 : Grid5.beq (walkHi 0 1 litH_0_36 litC_0_36 (BStack.cons ⟨3,3,litC_0_4,litC_1_4⟩ (BStack.nil)) 156672 Grid5.zero) valGrid_0_36=true :=
 by decide +kernel
theorem maskPos_0_36 :
   ∀ n t,1 ≤ n→ n ≤ 5→ t < 15→ maskSum A156.Close.books 0 36 n t=valGrid_0_36.get n t:=by
 have hopp : oppositeColor 0=1:=by decide
 refine maskSum_of_walkHi 0 36 0 1
   litH_0_36 litC_0_36 (BStack.cons ⟨3,3,litC_0_4,litC_1_4⟩ (BStack.nil)) 156672 valGrid_0_36
   rfl (by decide) sem_h_0_36 sem_c_0_36 ?_ eval_0_36
 intro x
 rw [countB_eq_of_bits 0 x 36 false false true false false true 0 0 0 4 4 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,hopp]
 simp only [Bool.false_eq_true,↓reduceIte,BStack.eval,countStrict_zero]
 rw [lookupTree_take_eq_countStrict 0 0 x 36 4 0 litC_0_4 rfl rfl (by decide) sem_c_0_4,
     lookupTree_take_eq_countStrict 0 1 x 36 4 0 litC_1_4 rfl rfl (by decide) sem_c_1_4]
 first | done | omega
noncomputable def valGrid_1_36 : Grid5 :=
 ⟨⟨0x18fcde,0x408d5d65fc,0xa6dc55d6178550,0x1af928562c195c64ee0,0x45ce1b73507cdfc226f4780,0xb4c1739c701eb42cccb7e4ca180,0x1d45287e43bb5e46de58dd58449ad000,0x4be117dceb24ab0b1d05cbfe012ac6997200,0xc4d14013ef801129bda87cb7ceb371f15ba7d800,0x1feca517f54057bd8545171a5179c26198902e99b3800,0x52e5909f3b1556ca556c27340c54dc59d7a3de23b96e3c000,0xd75e9f3a1a33db95742dfb887254a7d86ec0aaffeaac23f70a000,0x22fd5d0bc12e6a5a4c306d7d59c6ecdaa75fa06f4acfadc9d09f348000,0x5afffec89e087755a3319361d0fed5a00b445969510d768597bf55dfb98000,0xecca591ed60521a7ee74062f0c60ff6f938cca3c1f06bfb7a864feaf634bf80000⟩,
 ⟨0x76d8a9dc,0x134b7f5271e5c,0x3224f56311f538c50,0x826087ec542c67bc404e0,0x15323792f706b4c6b9f94b9b80,0x37290e978f85b72fbd830643d43980,0x8f9c7cb63421d3e3d6c70fe8ad436f6000,0x1760eb3386df16cda22b3d63a995c2fde265200,0x3ceb4b34eea9b4a7e6b6e01a64a95190b9b8a371800,0x9ecec6a804c876f7218dafe9a3f6f84e6d5ff461b10b800,0x19e2947fda6e1176eee6a98906ce0279df0e57250272a274c000,0x4388c72690c86f009eaddf8cc18f54ff2d1846e9161b1b51ee8ea000,0xb0449700a89c13db41e310ea7939ca16085db1efa16a41507cce1e488000,0x1cc3feeac126a2e2ec06ac520c2222a4bb34abd19de2d825779db1103ec518000,0x4b237194aed9e3427d85f8d78dbb88799fa158c9b78daacd190aa78b56785e9880000⟩,
 ⟨0x29f9cfd1704,0x6d73359d8972998,0x11d7d6c648be75c94b18,0x2e8f0d13bb987c593c445270,0x7987e3181860481a957b0404f120,0x13d56a0cbe6eb3afbbcb4993c3fdef3c0,0x33ce95a507c2f37793fd322812811b51e5280,0x875e9934dfeede8eda9bb47dc3206b9eb4ba70300,0x161d54b7ec142e53d8fab3fef933397da67b9e9911f200,0x39d2a203c22dadc440a53bb34bf7ac6c6b61fe75821fc11c00,0x973cd95bbd71aa561776449e0b83a95250e61a4c0249bd92b46800,0x18bb1aebc5fadc340aa5b6e69782bd44c9c00aa341e94f1ee60ad7ab000,0x40b9ba4ddccd359c1b732a4a23441a201d943300428b8005f18a59e7c902000,0xa973974431e1cf82f48d922712b537e72eab712b5388cba27abe6032b29949bc000,0x1bbc271cde71661b0ec05d5d950ea902f226c7905969a2f3d1b3546f2442fba7562a8000⟩,
 ⟨0x108edd9583ebc0,0x2b4ad01e692259cfd4,0x713941dbbaf9252e4f3e60,0x12833f787d8dbee34a83a786c00,0x3071cf8377e72ebb470adede679f0c0,0x7ece8a4a823a7cc0c216aa4df3dff1bc600,0x14c044b2eb89d76c047d356647dd349dc0e75d00,0x3658d8314f96ad8a19b6c6aecf758c06e08d43d3f400,0x8e5f93c0de701a2f26cb3054e0f3795d558c97bd1f89ec00,0x175134e0153010a45453930ef4dbb56e2b71eb55d5a1226ba0000,0x3d1dd0065c3cc52afa4c2333ec92ee34d501b8a838e5f41a494539000,0xa03b9f24df60fb2e667e8d15d09bdadf0c8fc82a560532f5de175c1f6c000,0x1a4331a1d972536d34db61bcd7ba2351c4f65d75659c567b8b445081d68b21c000,0x44e3876fe8aec4544520edfa4bef545c856be295f0e340440b0e8d4cf7dbee7a1e0000,0xb4befb1bf582ebcb77096a82a9d8b1330a952ca6e665d6bf157d84cbb45b1cbf26e3a50000⟩,
 ⟨0x70d97e5da718de5c,0x127a9b2b0c1fc82f636f8,0x306d0afc441ff3b06142ffad8,0x7eef740964bd84fff891110efc3f0,0x14ccdeb926d5271d4deec55a5cd16d1020,0x368c32fcb3c46d5da00a7202b07fbdc5ef89c0,0x8f14c72c7d694f3db5b52a5ee59063c11cb05cee80,0x17764c9ea153e52687a5a793ac7aab987d93c7b33699b00,0x3d91e4adeb743d929d0f7ff89d2a9fff02e2ec6e3d84282e200,0xa19be65f93bc2c36943686e0fee08bf28d1fb3473d2ea9b04247c00,0x1a848cd03e6611e61bc744d869aceb7950d1f08333ccaa30e18ca3822800,0x45a25348e73ba6605d6299376d61dfccf960aebc0b2ca061de8d9d69880c3000,0xb6e4c9738589145c84aeda9965109b3e8360cf0d9a3d64aa02d1f5fb83bae22f2000,0x1e0786433a1f00371f722e05fdb0d7c65ea94bb276f297ddba15baae26d7247e5c971c000,0x4ee7a8bb4b6eefb0cb669580b03a774161cfe24fd3109a437f1b9fa70ea46e6ef65eccf468000⟩⟩
private theorem eval_1_36 : Grid5.beq (walkHi 0 1 litH_1_36 litC_1_36 (BStack.cons ⟨3,3,litC_1_4,litC_0_4⟩ (BStack.nil)) 156672 Grid5.zero) valGrid_1_36=true :=
 by decide +kernel
theorem maskPos_1_36 :
   ∀ n t,1 ≤ n→ n ≤ 5→ t < 15→ maskSum A156.Close.books 1 36 n t=valGrid_1_36.get n t:=by
 have hopp : oppositeColor 1=0:=by decide
 refine maskSum_of_walkHi 1 36 0 1
   litH_1_36 litC_1_36 (BStack.cons ⟨3,3,litC_1_4,litC_0_4⟩ (BStack.nil)) 156672 valGrid_1_36
   rfl (by decide) sem_h_1_36 sem_c_1_36 ?_ eval_1_36
 intro x
 rw [countB_eq_of_bits 1 x 36 false false true false false true 0 0 0 4 4 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,hopp]
 simp only [Bool.false_eq_true,↓reduceIte,BStack.eval,countStrict_zero]
 rw [lookupTree_take_eq_countStrict 1 1 x 36 4 0 litC_1_4 rfl rfl (by decide) sem_c_1_4,
     lookupTree_take_eq_countStrict 1 0 x 36 4 0 litC_0_4 rfl rfl (by decide) sem_c_0_4]
 first | done | omega
noncomputable def valGrid_0_43 : Grid5 :=
 ⟨⟨0x109b2,0x24299791,0x61eada0d90d,0x138932fdeafa2bb,0x471271d0eefb8357d9,0x11f5948a37727ddf5887c3,0x4f0d2ffc5e5a0a0f16e984089,0x1744faf45a71dafac065e5edfdc43,0x739356f839f074567d0e3b77976a2a49,0x2564d70f32fa8e162a18e31eac60636c9ca3,0xc7e617630f5e337ec77d8574b9685c57fe58149,0x447b44bc0f5f1351109a127745616dde8a590423983,0x17ed66e91f0dd702fbdd281d9ef2c91c30ac85e54908c49,0x87e28b4f76785351236ccdbb419048d2ab16200968ee111d63,0x30da31bd44e9bc2c4751a8e383a49799e50d97df95cd89b60bb249⟩,
 ⟨0xcfd41a,0x2006aca7b3,0x5be9749f8112b,0x1284e3e0ef8642911,0x4197db86f48907cd054f,0xfba397a30b2977e9483db69,0x40b8535784817c86038f168847f,0x11b8a5638e6fb92d20893798f13f689,0x52178e6b9556fd6377d191f7b2f1b8c7df,0x18f5c8d5749d14c4a58984eb65278b6aeeacc9,0x7ea3ba4b1070563a8882eed6cc87f9a0a5118f4ff,0x299a52926cadb0d67d6196275b8fac3b3bce39c2e0489,0xe1280edc9a1e6219684a0c0db1f63623fa24e2534f0d481f,0x4e00553eddaef4f354915e9dcd474c6927f21f59aa4cf1757749,0x1b8d8dcc14e4cf7b1494432f3a18218acba3ce59ece432bda0a3063f⟩,
 ⟨0xd26368b4,0x234254299ff3,0x69d2fa5e2dc6297,0x15a4350c6e0a83fd231,0x4be6de79c0abb6fa4df01b,0x11a586b710140761dc82ded0a9,0x45315398c93812fcae2233a97338b,0x11cff42324d9c324e06fb701c0346a149,0x4ceabfb0eb790392179b79e0e7bbd44cf82b,0x15ba8407f842ecf65347cb35878259af2954be89,0x6697e70163b58d895d636634fab9c1367e548ae588b,0x1f8987f81533214b154af43785ae3bedaecc04668f9b749,0xa0fc87bba74d9cc705a2d5ae7b8c4564cae27e1ab9748c48eb,0x35140d6757ef1238c262130f7f0933e02f832fa0e5be92ea87ef09,0x1201045fce81f419635448c3330463777c25477a80d05443d6f0e75e4b⟩,
 ⟨0xf8fc628496,0x2c7196dabd043f,0x8a8e469899e040c87,0x1ce0a0cdc8f0f73d537b5,0x659bc561aac51d532674b23b,0x175e7f1c609785334e91cf70972d,0x5972e53561f9c40a7f324e5146c176b,0x16313b1ca03ca32c99ad2855b1057d61a8d,0x5b4090c6e5b156e28699f5956c10f69482848b,0x184a47abbba7d3de51be5b3681d2adf9e9978c4d8d,0x6b3542a903f13cd5f9677d93905ae8d848a780e71926b,0x1eaa1a70f676c952e1bdd237a6c1f336cf95164766875700d,0x9186a0c32cd2e23b4d1a81804d7d35cf09f2eb230483e995524b,0x2cbad4697bc5cb7752e9ba65853735481bb2d46cfdc3a521385e418d,0xe392a9dd46609036f4a21d3bda713768ccadec155fc88170881a560ad2b⟩,
 ⟨0x146a6da280c74,0x3d4169c839c014f3,0xc5365df11b61ff17cd7,0x29e818ea4e2a1a39deb3831,0x94ce4757e1eacc05d2c90bdadb,0x223b3376e53b7a73d913a32e02ee29,0x81f22a4cc2c24e958996344412b35fb4b,0x1fb319f49526670efb4bda21797fdb22a8549,0x7f00b6dd29e768719b868ccadaa70be814692eeb,0x20a02c8e5b12902b4bf7ae7564a74bf0323a200ce909,0x899d8548ea715d7c29a127470f7926176dd33a890481e4b,0x2543f26f9562ecb9114b2a5b273b40ca15b1983cdc83e481c49,0xa6128ddff8005b5c11a0cf2769a7a4d89fa22dfb8d71013b2d35ab,0x2fa546d2ff8cf96e1eb0cd8088beb1e8e56fe9fcf195cc28c02abc3289,0xe18c1089675461da9a7068318b26de369fec2049967c5de51e7816e13aa0b⟩⟩
private theorem eval_0_43 : Grid5.beq (walkHi 0 3 litH_0_43 litC_0_43 (BStack.cons ⟨0,0,zeroTree 0,zeroTree 0⟩ (BStack.cons ⟨4,4,litC_0_3,litC_1_3⟩ (BStack.cons ⟨1,1,litC_0_11,litC_1_11⟩ (BStack.nil)))) 0 Grid5.zero) valGrid_0_43=true:=by
 rw [← strictTreeP_eq 3 litH_0_43 (fun h=>Grid5.beq (walkHi 0 3 h litC_0_43 (BStack.cons ⟨0,0,zeroTree 0,zeroTree 0⟩ (BStack.cons ⟨4,4,litC_0_3,litC_1_3⟩ (BStack.cons ⟨1,1,litC_0_11,litC_1_11⟩ (BStack.nil)))) 0 Grid5.zero) valGrid_0_43)]
 rw [← strictTreeP_eq 3 litC_0_43 (fun c=>strictTreeP 3 litH_0_43 (fun h=>Grid5.beq (walkHi 0 3 h c (BStack.cons ⟨0,0,zeroTree 0,zeroTree 0⟩ (BStack.cons ⟨4,4,litC_0_3,litC_1_3⟩ (BStack.cons ⟨1,1,litC_0_11,litC_1_11⟩ (BStack.nil)))) 0 Grid5.zero) valGrid_0_43))]
 decide +kernel
theorem maskPos_0_43 :
   ∀ n t,1 ≤ n→ n ≤ 5→ t < 15→ maskSum A156.Close.books 0 43 n t=valGrid_0_43.get n t:=by
 have hopp : oppositeColor 0=1:=by decide
 refine maskSum_of_walkHi 0 43 0 3
   litH_0_43 litC_0_43 (BStack.cons ⟨0,0,zeroTree 0,zeroTree 0⟩ (BStack.cons ⟨4,4,litC_0_3,litC_1_3⟩ (BStack.cons ⟨1,1,litC_0_11,litC_1_11⟩ (BStack.nil)))) 0 valGrid_0_43
   rfl (by decide) sem_h_0_43 sem_c_0_43 ?_ eval_0_43
 intro x
 rw [countB_eq_of_bits 0 x 43 true true false true false true 0 1 3 3 11 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,hopp]
 simp only [Bool.false_eq_true,↓reduceIte,BStack.eval]
 rw [lookupTree_take_eq_countStrict 0 0 x 43 3 1 litC_0_3 rfl rfl (by decide) sem_c_0_3,
     lookupTree_take_eq_countStrict 0 1 x 43 3 1 litC_1_3 rfl rfl (by decide) sem_c_1_3,
     lookupTree_take_eq_countStrict 0 0 x 43 11 2 litC_0_11 rfl rfl (by decide) sem_c_0_11,
     lookupTree_take_eq_countStrict 0 1 x 43 11 2 litC_1_11 rfl rfl (by decide) sem_c_1_11]
 first | done | omega
noncomputable def valGrid_1_43 : Grid5 :=
 ⟨⟨0xfec0,0x22f996fc,0x5f8b6f902c2,0x1353945c224a19c,0x47c82e490ffede205a,0x12a03f62fe1010f3de5f64,0x546455c12ba941e2e731a4f92,0x1988d191365ce7bf0fb25734d4a8c,0x81cb9214c4b1a42e8b8d6df225c3c48a,0x2ab819e183e116b350fa4465947a8c68b4f4,0xe6c634d4112e53e2eaa77ae1257ca42115d57c2,0x4f60283ac9ceda418275010106bd334dcd7f7dcf01c,0x1bad9062e53c6c0b6167d74f3e70808448f45802c08f13a,0x9c05f805a031c85acf047cc4ce925cd800a9abe72a8129e004,0x37694130064aee77f62f96bdd61cf13d4cb8813528be834ba8e2f2⟩,
 ⟨0xc6bbbc,0x1edc882604,0x58b67e630e8f2,0x11e066b27db0b8df0,0x3f83e6dbcba751f27bc2,0xf5f4abcd0761bebffe719e8,0x404ecfc0a1bb7c02d67d4f1569a,0x11ff676567aad0e85e6621f338b4430,0x5561436eb032e29035e7e3267079469a52,0x1a8828dd5224a9c222d16b3b8f3e20677b9878,0x88dd64a8617922a765c52fbe81e78274a041b56ca,0x2d62934f6603a93d7692d6bef1775b2a9c02d23e10580,0xf5f4a5354d2215d25b5ac9b0780d2aeabec1c2f92e671182,0x54a4bbbc7dd0220e6b9294a04b93d058a0e427e26707364d0448,0x1d7b6aa210d21b57c2565a785ef5bf2857f253959e7a6015e7c9ca7a⟩,
 ⟨0xca3a75c6,0x2200d6e47790,0x654d5f3eeb6be8a,0x146fe6756a52760fed0,0x46a50852891165746a3df2,0x10418271743f3d76cd9f0ba728,0x3f9cf8f356366f2b10025986063fa,0x1083d6670a9feaa164dbad5c957ed6780,0x48a389a6304ea07c578f1ac6d9d0b59739c2,0x150bd795eb1e2e6747c31dbf942afc5111b0cb18,0x662842dee90d9e639fb8e4c602c8fd4b67912648a4a,0x2033b029651eb5ab42b19f1297e76ad5162e1f1faa5c0f0,0xa777fbc16fc345a6602f9da6bc8c7f5f8ea445a5aaeecd9f92,0x37bf761b937d3016c9c5dc89e099ec4559e776738460c438e31f08,0x12e64d416336dff94d5b062f5247ca9bbb5983d774cf4b87a90c66bf9a⟩,
 ⟨0xf13962fd38,0x2ad81fac1c3a1c,0x831dde6fc8b8e9702,0x1a959d10fc3fc1ed4d578,0x5aa26715267e738f315c0f12,0x14386083f5d6ca75ecc2e9704b90,0x4b8851106a1ffbfe080f3e0dacd614a,0x127ac2dd35e7bc6b88ef6ed3e364b214cf8,0x4bf113881c8e6dadcd2ced73efb8508efdf4e2,0x147e74a41d1e7a86e8bf021efd35de0948a2012960,0x5cddc3236e9167fd8483729b70d19f56de11ab2f34a3a,0x1b811ecf169654a701f4587bf11e10c3abccfd028fa8f9f88,0x878f6a6fa6097db4d47ab3a5c1697afd64be3ccbdaee83b438d2,0x2b275fa0120a1c055f9455598420ed1f38119e471a6ac6bf71d7f070,0xe1affe46edd2d87c6b7d035f6737983c67cf5c0cabc8d4945eb392db0aa⟩,
 ⟨0x13e62eb07c89e,0x3ac769c1d2a3bb50,0xb7a4cfb396fb492c09a,0x257df9f3ca14d2ace314d40,0x7f2e35a971f81abb50b208b822,0x1be8975cfa669c5abe7602b4430cd8,0x65582dc377f96c669148879dcb91a592a,0x17d10bf5e5012cb2235d7dfdeab29c747de30,0x5cf6170e0e12493e588758ba2797548272a4cb72,0x179cda75ebd59cbdc0880fc830144d28c28b58f47dc8,0x642d5208d5da850c5d18e64a2b6581f11ccebf97f95667a,0x1bc24d82594ec4aaac6754d6924a3d5b83e2d28a3f63f572fa0,0x8079fa1c952ca6f1bb46bcd51d85780f709c6d93ef69d906053642,0x26aae537fa62ceb28be3934eec9c5a11f3b3ae292371987b66a02e1db8,0xc0c5bb479aa4bd13b5b8f11010e788c61a93d41c8cced39f745528f2c08ca⟩⟩
private theorem eval_1_43 : Grid5.beq (walkHi 0 3 litH_1_43 litC_1_43 (BStack.cons ⟨0,0,zeroTree 0,zeroTree 0⟩ (BStack.cons ⟨4,4,litC_1_3,litC_0_3⟩ (BStack.cons ⟨1,1,litC_1_11,litC_0_11⟩ (BStack.nil)))) 0 Grid5.zero) valGrid_1_43=true:=by
 rw [← strictTreeP_eq 3 litH_1_43 (fun h=>Grid5.beq (walkHi 0 3 h litC_1_43 (BStack.cons ⟨0,0,zeroTree 0,zeroTree 0⟩ (BStack.cons ⟨4,4,litC_1_3,litC_0_3⟩ (BStack.cons ⟨1,1,litC_1_11,litC_0_11⟩ (BStack.nil)))) 0 Grid5.zero) valGrid_1_43)]
 rw [← strictTreeP_eq 3 litC_1_43 (fun c=>strictTreeP 3 litH_1_43 (fun h=>Grid5.beq (walkHi 0 3 h c (BStack.cons ⟨0,0,zeroTree 0,zeroTree 0⟩ (BStack.cons ⟨4,4,litC_1_3,litC_0_3⟩ (BStack.cons ⟨1,1,litC_1_11,litC_0_11⟩ (BStack.nil)))) 0 Grid5.zero) valGrid_1_43))]
 decide +kernel
theorem maskPos_1_43 :
   ∀ n t,1 ≤ n→ n ≤ 5→ t < 15→ maskSum A156.Close.books 1 43 n t=valGrid_1_43.get n t:=by
 have hopp : oppositeColor 1=0:=by decide
 refine maskSum_of_walkHi 1 43 0 3
   litH_1_43 litC_1_43 (BStack.cons ⟨0,0,zeroTree 0,zeroTree 0⟩ (BStack.cons ⟨4,4,litC_1_3,litC_0_3⟩ (BStack.cons ⟨1,1,litC_1_11,litC_0_11⟩ (BStack.nil)))) 0 valGrid_1_43
   rfl (by decide) sem_h_1_43 sem_c_1_43 ?_ eval_1_43
 intro x
 rw [countB_eq_of_bits 1 x 43 true true false true false true 0 1 3 3 11 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,hopp]
 simp only [Bool.false_eq_true,↓reduceIte,BStack.eval]
 rw [lookupTree_take_eq_countStrict 1 1 x 43 3 1 litC_1_3 rfl rfl (by decide) sem_c_1_3,
     lookupTree_take_eq_countStrict 1 0 x 43 3 1 litC_0_3 rfl rfl (by decide) sem_c_0_3,
     lookupTree_take_eq_countStrict 1 1 x 43 11 2 litC_1_11 rfl rfl (by decide) sem_c_1_11,
     lookupTree_take_eq_countStrict 1 0 x 43 11 2 litC_0_11 rfl rfl (by decide) sem_c_0_11]
 first | done | omega
noncomputable def valGrid_0_45 : Grid5 :=
 ⟨⟨0x127d9,0x9a1b86d4,0x57d0dea70404,0x3574e5e6e1fb1e32,0x2217ac2a45d6428e6230,0x1679606d815b4d1906a1406a,0xf2e0a4792134810701dcc283fe0,0xa721c111f87d68723a416de271778fa,0x74b8c7a2e752d16b3522ef1552efe9b93e0,0x52817582ac4d7e45e0aec41854e4d14e14df96a,0x3ae88d036f2275857311d3ea434b542a19d29802720,0x2a6b22fee2c50886097ab0531988f6c7641bee2c7da4ada,0x1ec4517b315ab87aacae491634c64c8898ccbb355825868f160,0x1674b5033cc752259943df7636701819e002bdb12bc33388061e1ca,0x107ac0b329361694ded8562e70a72625ae49883b5d80f32f7f7a258c5a0⟩,
 ⟨0xd7b595,0x753f4cb6e0,0x449acf78b9ba18,0x2a5bf54ae04b1d7e4a,0x1b306b5821fc0695ed069c,0x11f5cbb15d7b556c27264a3462,0xc20ced540f26f4fe80566123fff3c,0x855b1409301ef81ec3471ba3d0df77442,0x5cf7bd6258e2670c331d16fdac070eb757b8c,0x41973b81200e139dbf9a3d638ada2092a5b4be142,0x2ebef2322825c92fe5b595eddb4be3799ed76809a221c,0x219ac7338219a3a54496b99a82eb782fe210c8ce3f5f2dbc2,0x1856a7da7ccb1dd5fce9f4b4cbe82f025742ee4ee98287effb12c,0x11bdfc41c06e010291db142f3e31176e71f58d10db95c0195a5b97142,0xd01d87a14e62ab37613ec6f2adca865d461c47d364b131813c4f27cb59bc⟩,
 ⟨0xc2fe2f5f,0x6d34eb2a3704,0x40fe0bf2cf6ccd30,0x28733c222c8ad740ba36,0x1a07d9e513e132fb2a011704,0x11301dfecae9261038b7d84e139e,0xb9591f0482c50b277970c16688b5274,0x7f096979d51b572744c0544d1a741afebee,0x584d536495333ea7632127941ba593b7f9ec614,0x3e1ceed24f6e17e5bd47a8ce94de6684404c269f95e,0x2c238d58d40fad790f520a279746a57390267ba0a68c674,0x1fa4a8f4ffb6a4f96a0ae6137a5cde979a281af4090733969ce,0x16dbf05b0af4f4be6926eb0b1d578e1aea172f04703bee04c13b1d4,0x109fd089310d648fd8e2129f566621e0f76697a1dbe4868ea2529009cbe,0xc294a292fb107134cf18888347ee60f8a3a56305c44c2886599a4bd05e6534⟩,
 ⟨0xc87a8eb589,0x72b3739b2339d0,0x4503d99900713fbe10,0x2b22ff811935f4cc9d56c2,0x1bc4b5814b236c45cb3b309024,0x124d416880772338f2f1555354d67a,0xc4c74564afcaeb6429285b1c09a83c704,0x86672e63101abd5f99072c2c29852c9fd2c9a,0x5d1442937e30796970d18a8fbd963c0012db83154,0x413b38a836731685d6be3a8ae61a71ca68da97672b65a,0x2e2feb0a207a6e4a8492e15b2e8a694ebf348e16b9d9ceee4,0x20ff13d0e734c5dbccb35e2b2165e44d898dda160242e55f0b79a,0x17c1f902bf188166d938e3ab54034d7b69c962916f3fc03a4698172f4,0x11394160f470bc73d8b315d79797b8695f4ea9541b6dcc217be5a9cf60bda,0xc900a5308dbe0785774d07fc0ec1d85dd557f716657af895728e590c87021284⟩,
 ⟨0xe04c0f69971f,0x8242e5504dd553cc,0x4eecaa2087986fc574c8,0x316d69bc0e73f691f5d4cb4e,0x1fc9c09185f5045273724b82347c,0x14e5d2e13a7d49202f4670518ec5f376,0xdfeca2d07122b4328376d9d139d13eae8ec,0x985b66cff62d797dd3c62afd99bb6cf749ad7c6,0x69169dbcf5e979bfea6d7337ab4a2c0054c284b4c0c,0x49592843456931522eba014159cd3ee8221c339fdb8fe36,0x33b9cf32ae39b419c854b845860e1521e7b6e9710aa8f61a9ec,0x24cefed9f624d624c69e4c3257d848995c18a6b02d2faf2a71283a6,0x1a66ff3a0ad2aaa6230c5e6988c1eed4667bef1a4f306f6c04b5d0b8ecc,0x13125006464f8ce40371c07c76a78ccf1c8d55030c37064c18743379ed46396,0xddcc1fe8ab7d629dc6fa4a6a56034dff21f86d2c30c8662d5a3b5856f11b1bafac⟩⟩
private theorem eval_0_45 : Grid5.beq (walkHi 0 3 litH_0_45 litC_0_45 (BStack.cons ⟨8,8,litC_0_1,litC_1_1⟩ (BStack.cons ⟨0,0,zeroTree 1,zeroTree 1⟩ (BStack.cons ⟨1,1,litC_0_13,litC_1_13⟩ (BStack.nil)))) 0 Grid5.zero) valGrid_0_45=true:=by
 rw [← strictTreeP_eq 3 litH_0_45 (fun h=>Grid5.beq (walkHi 0 3 h litC_0_45 (BStack.cons ⟨8,8,litC_0_1,litC_1_1⟩ (BStack.cons ⟨0,0,zeroTree 1,zeroTree 1⟩ (BStack.cons ⟨1,1,litC_0_13,litC_1_13⟩ (BStack.nil)))) 0 Grid5.zero) valGrid_0_45)]
 rw [← strictTreeP_eq 3 litC_0_45 (fun c=>strictTreeP 3 litH_0_45 (fun h=>Grid5.beq (walkHi 0 3 h c (BStack.cons ⟨8,8,litC_0_1,litC_1_1⟩ (BStack.cons ⟨0,0,zeroTree 1,zeroTree 1⟩ (BStack.cons ⟨1,1,litC_0_13,litC_1_13⟩ (BStack.nil)))) 0 Grid5.zero) valGrid_0_45))]
 decide +kernel
theorem maskPos_0_45 :
   ∀ n t,1 ≤ n→ n ≤ 5→ t < 15→ maskSum A156.Close.books 0 45 n t=valGrid_0_45.get n t:=by
 have hopp : oppositeColor 0=1:=by decide
 refine maskSum_of_walkHi 0 45 0 3
   litH_0_45 litC_0_45 (BStack.cons ⟨8,8,litC_0_1,litC_1_1⟩ (BStack.cons ⟨0,0,zeroTree 1,zeroTree 1⟩ (BStack.cons ⟨1,1,litC_0_13,litC_1_13⟩ (BStack.nil)))) 0 valGrid_0_45
   rfl (by decide) sem_h_0_45 sem_c_0_45 ?_ eval_0_45
 intro x
 rw [countB_eq_of_bits 0 x 45 true false true true false true 0 1 1 5 13 13 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,hopp]
 simp only [Bool.false_eq_true,↓reduceIte,BStack.eval]
 rw [lookupTree_take_eq_countStrict 0 0 x 45 1 0 litC_0_1 rfl rfl (by decide) sem_c_0_1,
     lookupTree_take_eq_countStrict 0 1 x 45 1 0 litC_1_1 rfl rfl (by decide) sem_c_1_1,
     lookupTree_take_eq_countStrict 0 0 x 45 13 2 litC_0_13 rfl rfl (by decide) sem_c_0_13,
     lookupTree_take_eq_countStrict 0 1 x 45 13 2 litC_1_13 rfl rfl (by decide) sem_c_1_13]
 first | done | omega
noncomputable def valGrid_1_45 : Grid5 :=
 ⟨⟨0x11e66,0x96249b43,0x55fa73ca8975,0x348731056297ec6f,0x21978ad54854ee00c205,0x163137affde4539552192df7,0xf04358c333f9c0f71fe7079d71d,0xa595b1e6b541a01149ac58a0ad2be5f,0x73ca3932c3d0f0840f35bdc472149512555,0x51eefc8c8fbfb51cfb9632ee2ae8ee6b9edbc07,0x3a8c6d8ca0933c2593e342c25254e6ed235c9140a4d,0x2a2f5d98eb39e3ea97cb38692ba39cd0f4b1fe245c0c46f,0x1e9c0378be91f21d0505e9e3bf2e02b831b397334e8cc919885,0x16584ec99c7bf2d23b1d1454f35556f7a4c7da4164d16cfb011a397,0x1065d1544a51b80b1311b9c8cd3aad27ad6feb02cfa6da888304b5c97fd⟩,
 ⟨0xd29b9c,0x7335aa4153,0x43ad3ef7e8cc41,0x29e2820a2b154608ab,0x1aed2a788e15af4ad475a9,0x11cec6a6973523d0a5958b9163,0xc099099342f3217756997f32a5a61,0x8479616bbbe68f11e4514ec300f85d48b,0x5c6bf713bc423c6a7881294b30ec1ddf3c059,0x413e37362cf5aab7c5b138650b75b5e300827b733,0x2e840575fc5e41c71e7be3f2ebcd1fdbe2fad783beb91,0x2171d80938199891c35b6c55639aadcd1b3b991687fc5d59b,0x1838aea643ee56db58d2e7a6ec06ed0fe89452373f0b90fab8809,0x11a6ec1d8e552ef7981eaae55f92f53616ae0a50f9445c9868acdf6c3,0xcef5e6058e0a31912a5e27bc4b7fa52dd4f762d6968f92818bf98a7463c1⟩,
 ⟨0xc1bc3778,0x6d2dd3d73d25,0x41378aeca6675f33,0x28af25368bf54537c761,0x1a39ad884f4cbf8df2a81483,0x115749ef264d666d91c6998c48e9,0xbb3cb7fceb7afe4e1cb2db350c7dbbb,0x807aa776ed5143fa02b2fda9f4dfd8c45d1,0x59647f49e69e57d6c55ddb06034f4dc24edc993,0x3eedcc834d55822aeac2b99a1c956d1926ec090f5f9,0x2cbe1a83f0dcf97abb940dcab0665378671c75ae8c6912b,0x2015be31367bb126a0283bb647f12093b2420fe21a5774820e1,0x172dc04de91d15da3803e617aff91db06814d1552c46abdcfa31b03,0x10da559b8728f55801fb32be910c4fc11bb74ae21bef2b192117388c289,0xc52aa0cd7bf3ce6c7eecd2372894dcfdc7ab26bab77e8f39377d9a735c471b⟩,
 ⟨0xcb554f2530,0x75133b3a77b7e7,0x46be4546ccd76dddcd,0x2c5b61d0bec4dcd036d0bf,0x1ca15ed397ca2f2f6bd8edf1b5,0x12ea84c8d72370ba214a13d9f1e277,0xcbd92d401cf80d67b28f1bf9af11e042d,0x8b86400fca4a0825704296be5588d421b969f,0x60ce5dad7787f02a0c46900649818589752f4c6e5,0x43f3685867dffc0db27b97e6a2dfe1c9a3992765a8a47,0x302c970140755016c13d6c7798d7f18e7af1c40c4f2f930dd,0x2272f1213504a9850717a6a074823125a9370a9dcf59a918ac1af,0x18d1db3557198dd493c404970603aa2c2d985fd9ae78be7e203f52a15,0x12000766807da4f6b0b609a72fb1c776dd915a7d883052193e683e53cd3d7,0xd215aa2ba50b51bb24533db033ca495e1aad1ca6cf311308b2cb5cde8391108d⟩,
 ⟨0xe853b0081800,0x87d4fb287a0e2ead,0x52b80746d1bb19ea809b,0x3406a391da6f2cfe7eec96d9,0x21972b884d80ed670756f1c5170b,0x162a2ed516ebef36c94da0c4088e8f21,0xee5709fce559b66409531064f8b8aadff43,0xa2b396ed7302d31f473c2c0c4942bf5620c0909,0x70902059f5c67b77c2f1ca71442600f3e6ae439b19b,0x4ec713e1658749eddec7e008f3e67124dbc01d19c06db31,0x37af7f6327b9b9d32509d19dd540d97a82594f9535c75599bb3,0x27b4af2f141dffcc2f95b396ef438d3312da418d0a2d4e330aa1819,0x1c87245b7b1c49751e02c211cbf122102075035b390ba35d420dd89300b,0x14a27b4f1d8e27eb68e09acfd9e6ceda81c0e2f30491cb5600f86daf888a7c1,0xf03b16fac489b7457217c63597d1e50f829773d9a6a9e3b97bca231aacbbe916a3⟩⟩
private theorem eval_1_45 : Grid5.beq (walkHi 0 3 litH_1_45 litC_1_45 (BStack.cons ⟨8,8,litC_1_1,litC_0_1⟩ (BStack.cons ⟨0,0,zeroTree 1,zeroTree 1⟩ (BStack.cons ⟨1,1,litC_1_13,litC_0_13⟩ (BStack.nil)))) 0 Grid5.zero) valGrid_1_45=true:=by
 rw [← strictTreeP_eq 3 litH_1_45 (fun h=>Grid5.beq (walkHi 0 3 h litC_1_45 (BStack.cons ⟨8,8,litC_1_1,litC_0_1⟩ (BStack.cons ⟨0,0,zeroTree 1,zeroTree 1⟩ (BStack.cons ⟨1,1,litC_1_13,litC_0_13⟩ (BStack.nil)))) 0 Grid5.zero) valGrid_1_45)]
 rw [← strictTreeP_eq 3 litC_1_45 (fun c=>strictTreeP 3 litH_1_45 (fun h=>Grid5.beq (walkHi 0 3 h c (BStack.cons ⟨8,8,litC_1_1,litC_0_1⟩ (BStack.cons ⟨0,0,zeroTree 1,zeroTree 1⟩ (BStack.cons ⟨1,1,litC_1_13,litC_0_13⟩ (BStack.nil)))) 0 Grid5.zero) valGrid_1_45))]
 decide +kernel
theorem maskPos_1_45 :
   ∀ n t,1 ≤ n→ n ≤ 5→ t < 15→ maskSum A156.Close.books 1 45 n t=valGrid_1_45.get n t:=by
 have hopp : oppositeColor 1=0:=by decide
 refine maskSum_of_walkHi 1 45 0 3
   litH_1_45 litC_1_45 (BStack.cons ⟨8,8,litC_1_1,litC_0_1⟩ (BStack.cons ⟨0,0,zeroTree 1,zeroTree 1⟩ (BStack.cons ⟨1,1,litC_1_13,litC_0_13⟩ (BStack.nil)))) 0 valGrid_1_45
   rfl (by decide) sem_h_1_45 sem_c_1_45 ?_ eval_1_45
 intro x
 rw [countB_eq_of_bits 1 x 45 true false true true false true 0 1 1 5 13 13 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,hopp]
 simp only [Bool.false_eq_true,↓reduceIte,BStack.eval]
 rw [lookupTree_take_eq_countStrict 1 1 x 45 1 0 litC_1_1 rfl rfl (by decide) sem_c_1_1,
     lookupTree_take_eq_countStrict 1 0 x 45 1 0 litC_0_1 rfl rfl (by decide) sem_c_0_1,
     lookupTree_take_eq_countStrict 1 1 x 45 13 2 litC_1_13 rfl rfl (by decide) sem_c_1_13,
     lookupTree_take_eq_countStrict 1 0 x 45 13 2 litC_0_13 rfl rfl (by decide) sem_c_0_13]
 first | done | omega
noncomputable def valGrid_0_47 : Grid5 :=
 ⟨⟨0x7a7,0x3e168,0x3570b18,0x414ce6dc2,0x64c30267754,0xb770af73a192a,0x177677de83561514,0x33ef5177a8510090fa,0x78cf77fc4ddf011c1c24,0x121a1bfc90accdf9d56096a,0x2c2e6ae3e7d201dec30addb74,0x6cf8db808d0b70a9317df92525a,0x10e70089817e9bc217433b219e3ec4,0x2a194d1caceea0ad89edef3f0934d34a,0x69146fe4bd44242ac595393e186485bd14⟩,
 ⟨0x56ef,0x30df8e,0x2c7f5716,0x396dec0b3c,0x5e0f79b2ceaa,0xb51f360fbc6904,0x183b2431610b3c81a,0x375f12df3cb7c970024,0x8384b84d0742c81803eba,0x13f6fbc125927ea1021a5524,0x311da23fa8647cd7568e2d809a,0x79b8cd5725ed6e33fe0bf7722724,0x12ef139671c0993db5280aff4853dfa,0x2f3d461241c98a2c0140ab0ca60809ea4,0x7607ffb91c96fb298759e5aace18d541bda⟩,
 ⟨0x494d3,0x2c809c4,0x2a06024d4,0x37f54e8dede,0x5eeab36528140,0xbcfa90f62714db6,0x19f5a9f0e5b5d67510,0x3c6cb7d0aaa2f16afe76,0x913d4b8a318923067dc230,0x1635f9cbb17abb6574a4e5356,0x36e2e196d60333e4afc97115e10,0x88636eeb485c6c1bbfe8b24a1e236,0x153fd6f91ce589af5415f528ffb9e670,0x35113bc62ee6d18e1c91ba19217422ce96,0x84ab4cf261cef356cfdc5e57ddfef0ba5e50⟩,
 ⟨0x45d747,0x2d075b96,0x2b81b8f96e,0x3aabf1e50584,0x64ffaf2e2b2fe2,0xcc4cd2c9e6c6bbac,0x1c718edcbd58815f272,0x42da327f98b6fc02776ac,0xa1b93dbe303c3514cc35232,0x18d4ef86586ac77d0e0308248c,0x3d83e1b42fadeef8e772908e0632,0x991712b605662880d8f8bc8cee8e6c,0x17df7eec024e73e590ebb1ec2865432b2,0x3ba6dd59ed7c15abbc6ec86ffcf7dea4ccc,0x952dd082623e899bf744384e6527d51e9d4b2⟩,
 ⟨0x48b7c93,0x3127bd49c,0x301876c268c,0x40c152e886896,0x6f6013645df6a38,0xe1f474a8aa0cf21ae,0x1f999b3280574c48e748,0x4a93231cc67802714ce2ae,0xb4f3fa840a60ae1ce1bddda8,0x1bd75a11c42cc20267fc36dd1ce,0x450f89f5f588ea4f533e388fca4c8,0xac0227bdcb8842ce63bba09a2e7ccee,0x1ad62873176f858dbd63112a30d7ecb268,0x4313bf1b29ef23d5b1131db80f961166878e,0xa7c77808cdb7bdef498c26967d25e05d799988⟩⟩
private theorem eval_0_47 : Grid5.beq (walkHi 0 4 litH_0_47 litC_0_47 (BStack.cons ⟨0,0,zeroTree 0,zeroTree 0⟩ (BStack.cons ⟨0,0,zeroTree 1,zeroTree 1⟩ (BStack.cons ⟨0,0,zeroTree 2,zeroTree 2⟩ (BStack.cons ⟨1,1,litC_0_15,litC_1_15⟩ (BStack.nil))))) 0 Grid5.zero) valGrid_0_47=true:=by
 rw [← strictTreeP_eq 4 litH_0_47 (fun h=>Grid5.beq (walkHi 0 4 h litC_0_47 (BStack.cons ⟨0,0,zeroTree 0,zeroTree 0⟩ (BStack.cons ⟨0,0,zeroTree 1,zeroTree 1⟩ (BStack.cons ⟨0,0,zeroTree 2,zeroTree 2⟩ (BStack.cons ⟨1,1,litC_0_15,litC_1_15⟩ (BStack.nil))))) 0 Grid5.zero) valGrid_0_47)]
 rw [← strictTreeP_eq 4 litC_0_47 (fun c=>strictTreeP 4 litH_0_47 (fun h=>Grid5.beq (walkHi 0 4 h c (BStack.cons ⟨0,0,zeroTree 0,zeroTree 0⟩ (BStack.cons ⟨0,0,zeroTree 1,zeroTree 1⟩ (BStack.cons ⟨0,0,zeroTree 2,zeroTree 2⟩ (BStack.cons ⟨1,1,litC_0_15,litC_1_15⟩ (BStack.nil))))) 0 Grid5.zero) valGrid_0_47))]
 decide +kernel
theorem maskPos_0_47 :
   ∀ n t,1 ≤ n→ n ≤ 5→ t < 15→ maskSum A156.Close.books 0 47 n t=valGrid_0_47.get n t:=by
 have hopp : oppositeColor 0=1:=by decide
 refine maskSum_of_walkHi 0 47 0 4
   litH_0_47 litC_0_47 (BStack.cons ⟨0,0,zeroTree 0,zeroTree 0⟩ (BStack.cons ⟨0,0,zeroTree 1,zeroTree 1⟩ (BStack.cons ⟨0,0,zeroTree 2,zeroTree 2⟩ (BStack.cons ⟨1,1,litC_0_15,litC_1_15⟩ (BStack.nil))))) 0 valGrid_0_47
   rfl (by decide) sem_h_0_47 sem_c_0_47 ?_ eval_0_47
 intro x
 rw [countB_eq_of_bits 0 x 47 true true true true false true 0 1 3 7 15 15 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,hopp]
 simp only [Bool.false_eq_true,↓reduceIte,BStack.eval]
 rw [lookupTree_take_eq_countStrict 0 0 x 47 15 3 litC_0_15 rfl rfl (by decide) sem_c_0_15,
     lookupTree_take_eq_countStrict 0 1 x 47 15 3 litC_1_15 rfl rfl (by decide) sem_c_1_15]
 first | done | omega
noncomputable def valGrid_1_47 : Grid5 :=
 ⟨⟨0x704,0x3ce73,0x407608f,0x6b1664d9d,0xe2a766862f3,0x21fc87225f19f5,0x57701ef25894f053,0xeabccd0a17c8774565,0x287fb4c9759d8ebf768a3,0x71f4f3f2604d798c0178e35,0x1450c9df2e79390dc0c823adb3,0x3a861b63abbecbb7957d84929585,0xa9d37aee3dadb9cd1f712c4eba4ec3,0x1ef7e0db7abe7167bf1ca439e2543ffd5,0x5ab9618a52e4d0a0027b00e337aabe4f0d3⟩,
 ⟨0x50da,0x37b9fb,0x498a0d7b,0x8c999f86cd,0x13d6a25e7487f,0x30a1c5fe7c2c3f5,0x7d53859063bdf1bcf,0x14e6b9000d0d61ff9f95,0x393c4623273c9035e349cf,0x9fd7f59f64aeaedc6324ba95,0x1c5235cdf935f0be94c6af4c00f,0x5134a339c7ceea66c1fbdd69f0895,0xeada3199538da2654b7427a3bf788cf,0x2ab9e19e3ba59e14319e68bb5eff2ff415,0x7cf95d6f81fa03e870c15809909bd198d10f⟩,
 ⟨0x4cb9e,0x44770ad,0x6b8479a39,0xdc08123e67f,0x1f64a9d57a80bd,0x4bfa6813ff7322b7,0xbfab3362e5bf9752fd,0x1f40addd6da41098f9aa7,0x53da6d34e7ab48e6673372d,0xe63f7b41fb263cd7fae6a0b77,0x2841d2d58670fbbdbb7002a9221d,0x7247ea56a505f047cf3518656785c7,0x1481a32311ab840da4356f44d00087f0d,0x3b61722fe29447cb0d2b27382e1cc27ec17,0xad0e9efc19c2250203ff828f92ad6e03ddafd⟩,
 ⟨0x5de24e,0x6a9c26bf,0xbb0bb22a1f,0x1871850cd06f1,0x36f503f5699e083,0x811c1c0b5017f05d9,0x13a8d6b67081c9e2d253,0x3188be960012afd687beb9,0x80bf75ebdefa9e1a10efbf53,0x15810419bf282ae6cdbe72d94f9,0x3ad976ef7719ba81d467c437cd093,0xa43b1338008b6c9efef328db4fc1e39,0x1d17cb070c2714a8c4aac8a9498c055e53,0x53744f949f82001b4552768712f086e49cf9,0xf192f2c9739a87fadff58117f7ebea0bba2d93⟩,
 ⟨0x8eb42b6,0xc3643535d,0x16c69c084b79,0x2fa38dade2e19f,0x68a8d5bf892caf9d,0xeda27bfe1a63c993d7,0x22c66d30cf236fe6a131d,0x540a5d96f20766200868a07,0xd1c16904940c95d203075a10d,0x21c3a075897b1279dfa2557fb417,0x5983d15d426223009801a3c6ec2dbd,0xf367bed17f81b19f9e905ee9987a4da7,0x2a3f8d53209a6cbd7e150228683c15b126d,0x775424449517f9ab2a7da25693a04e61a3537,0x1557bbffeb063225d517f4159d8aaa5bf019c41d⟩⟩
private theorem eval_1_47 : Grid5.beq (walkHi 0 4 litH_1_47 litC_1_47 (BStack.cons ⟨0,0,zeroTree 0,zeroTree 0⟩ (BStack.cons ⟨0,0,zeroTree 1,zeroTree 1⟩ (BStack.cons ⟨0,0,zeroTree 2,zeroTree 2⟩ (BStack.cons ⟨1,1,litC_1_15,litC_0_15⟩ (BStack.nil))))) 0 Grid5.zero) valGrid_1_47=true:=by
 rw [← strictTreeP_eq 4 litH_1_47 (fun h=>Grid5.beq (walkHi 0 4 h litC_1_47 (BStack.cons ⟨0,0,zeroTree 0,zeroTree 0⟩ (BStack.cons ⟨0,0,zeroTree 1,zeroTree 1⟩ (BStack.cons ⟨0,0,zeroTree 2,zeroTree 2⟩ (BStack.cons ⟨1,1,litC_1_15,litC_0_15⟩ (BStack.nil))))) 0 Grid5.zero) valGrid_1_47)]
 rw [← strictTreeP_eq 4 litC_1_47 (fun c=>strictTreeP 4 litH_1_47 (fun h=>Grid5.beq (walkHi 0 4 h c (BStack.cons ⟨0,0,zeroTree 0,zeroTree 0⟩ (BStack.cons ⟨0,0,zeroTree 1,zeroTree 1⟩ (BStack.cons ⟨0,0,zeroTree 2,zeroTree 2⟩ (BStack.cons ⟨1,1,litC_1_15,litC_0_15⟩ (BStack.nil))))) 0 Grid5.zero) valGrid_1_47))]
 decide +kernel
theorem maskPos_1_47 :
   ∀ n t,1 ≤ n→ n ≤ 5→ t < 15→ maskSum A156.Close.books 1 47 n t=valGrid_1_47.get n t:=by
 have hopp : oppositeColor 1=0:=by decide
 refine maskSum_of_walkHi 1 47 0 4
   litH_1_47 litC_1_47 (BStack.cons ⟨0,0,zeroTree 0,zeroTree 0⟩ (BStack.cons ⟨0,0,zeroTree 1,zeroTree 1⟩ (BStack.cons ⟨0,0,zeroTree 2,zeroTree 2⟩ (BStack.cons ⟨1,1,litC_1_15,litC_0_15⟩ (BStack.nil))))) 0 valGrid_1_47
   rfl (by decide) sem_h_1_47 sem_c_1_47 ?_ eval_1_47
 intro x
 rw [countB_eq_of_bits 1 x 47 true true true true false true 0 1 3 7 15 15 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,hopp]
 simp only [Bool.false_eq_true,↓reduceIte,BStack.eval]
 rw [lookupTree_take_eq_countStrict 1 1 x 47 15 3 litC_1_15 rfl rfl (by decide) sem_c_1_15,
     lookupTree_take_eq_countStrict 1 0 x 47 15 3 litC_0_15 rfl rfl (by decide) sem_c_0_15]
 first | done | omega
noncomputable def valGrid_0_52 : Grid5 :=
 ⟨⟨0x50a43,0xcaa2057f0,0x1fd4fb42b5da00,0x5007e7c08101e46c00,0xc9444de426abf1011f3800,0x1fa4c6697253e9d78caac114000,0x4f9f925e80fc586518f3dcebe628000,0xc8682d23f109936507959e288cf51e00000,0x1f88c87567a824b0e41a6c627ade025baaf80000,0x4f69b7202ebb58d39ad62856296afe60ec8751c00000,0xc80a288ecd3e5fe1fad9249e8b82a9c84bf8c8337c800000,0x1f807e33c43d14244ae7b3bf66ff5068ec7befa76323c78000000,0x4f6521ebd2b75ca6a8c96a6aa34f88f103b45c3e4875ecc5518000000,0xc8276f9525c211a5e9cb2cd557ff46ea9e0dd128a2afe31cb291b40000000,0x1f8b7ed0fa44665c49838f53a36414661fd7f2853d57b1b082cf948b0e80000000⟩,
 ⟨0x7a14f1d,0x1336b2130c48,0x3064d2177c908b20,0x79eb33517fe8d6da3980,0x133389551a8b183035d78ba00,0x3065697d7693f67e17e215250d800,0x7a021dd0b4f486edb4ffec248c223a000,0x133a808ad4bc228800a6cb00586161ebc58000,0x307f61dff4a14a19b489a6e96af4831f98999a0000,0x7a58adb994d8cd737ab8d8d9006df167c2320d20d80000,0x134b72d99eac14b09803dac9510f1a769d593e6e7f267a00000,0x30b268667663fff1b5ff5d87728e1ce4faec1137a1747c015800000,0x7aee2b3c82d8c6cf5269092abf7ccdf150ccd18033878624fab5a000000,0x13664730f989cd2375462b31da2d892333df0b9d8d96012cb325d5c9d8000000,0x30fe4796a57458cfd3bab1070907b1b26bad38dcb5b345ff6e71bfb48223a0000000⟩,
 ⟨0xea2345335,0x24e55006313330,0x5d0b321c1761e61c00,0xeaaf140f6106bef25fca00,0x2500ee4e488209342e733b46800,0x5d5edc583bc51bb571bc59f5466e000,0xeba54662a24850816e7cda22317c6888000,0x252d43d2945116af4d7450e85bfba6f61ede0000,0x5ddc91278d57d69405a98fcc5bab4acbecd43a880000,0xed0541ae7d00ff2d9ad442aec3bc29d6258b8ce447e00000,0x256a3e1f79fe1a93255cd4f33c4f35b576951ecdbee00a0800000,0x5e8430bc1767a8534004c08c0a7a56b3a70a0c1c5254994ce5e000000,0xeeceda8830068113842c88d48f55c5c8165902ee52621448bc25188000000,0x25b7dc1c56ba44ff4100308cb5924ae9339aaae7ad5f6f59b35601eaabe0000000,0x5f55c6b174abc331060067dc79809397fda723db4d6c3cbe76faf10429a1b080000000⟩,
 ⟨0x207b5b401e29,0x51f4d7c5a74eee28,0xced2cff90b90bbb467a0,0x20a065d58338e037c39eedb80,0x525d24bccca0ec2231f76f7142200,0xcff54021cad4ec0ff5867a299cadf7800,0x20d27d3795cb1d72f1937c532b415e35bc2000,0x52e65589af80b8b8918f8a69778630a67925078000,0xd16a9d93f23052142ff06d3ed4d75434d0368abc420000,0x2111a75c5c35be29609c0531ae1d3e1899fdb24d49f1a780000,0x539083897d1b93e1836a4bd1c151f806df2a7bf642d0c7ab4200000,0xd3334229ac33dbe99222137208280fa8687f0e3dc6bb0e2c77dc7800000,0x215df67bde1ab7694da44ca28cbc06cd644f18ce1d4927d76ea3a16b42000000,0x545be6db891f982458bff50c79c02ffc1ffb84655a321ecd776d7299c49278000000,0xd54fd4f6ef9982091369fe36939bc9379ec5f394b5f3cbd588286f5fd2f0bce420000000⟩,
 ⟨0x4f826190057415,0xc8b23d77eb1fa70c30,0x1faac1cdf9dd1ebb836a600,0x4ff5395574d17b028626f759200,0xc9ebcb4d8c0f4b272b51a3cf8304800,0x1fdff381ee2cdeb0d8ca062fe1cd0ef96000,0x5084e4175e4b60ad2cdc2b28c43e37c08cc68000,0xcb6e205b1337b069bcb207777f02adf4341c09c60000,0x2020a269dd3693d87e58755f1bcd76f959ce23775e1680000,0x51319684f4ed526dfd1f9e1ae95043eee3836f9b76ed88a600000,0xcd39d619a49301d1c58f177f529b21dd039a5f0964192c10b7e800000,0x206ce9f367ecc421eb68b4cc55f988500c3b987ad59e238320f593c6000000,0x51fb9def07b9bfb103330b04d178b7d13d8e0886f40be7f8b9a5ebed0e68000000,0xcf4fc403ceeecd2a6e7d36702a8ec23b82aa3d622e5144d69238ae23753fb660000000,0x20c4ef4ef62af67d131476a4d1b4b01bd97ae8a7000aa133685fb38f5b426df3bee80000000⟩⟩
private theorem eval_0_52 : Grid5.beq (walkHi 1 1 litH_0_52 litC_0_52 (BStack.cons ⟨2,2,litC_0_4,litC_1_4⟩ (BStack.nil)) 156672 Grid5.zero) valGrid_0_52=true :=
 by decide +kernel
theorem maskPos_0_52 :
   ∀ n t,1 ≤ n→ n ≤ 5→ t < 15→ maskSum A156.Close.books 0 52 n t=valGrid_0_52.get n t:=by
 have hopp : oppositeColor 0=1:=by decide
 refine maskSum_of_walkHi 0 52 1 1
   litH_0_52 litC_0_52 (BStack.cons ⟨2,2,litC_0_4,litC_1_4⟩ (BStack.nil)) 156672 valGrid_0_52
   rfl (by decide) sem_h_0_52 sem_c_0_52 ?_ eval_0_52
 intro x
 rw [countB_eq_of_bits 0 x 52 false false true false true true 0 0 0 4 4 20 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,hopp]
 simp only [Bool.false_eq_true,↓reduceIte,BStack.eval,countStrict_zero]
 rw [lookupTree_take_eq_countStrict 0 0 x 52 4 0 litC_0_4 rfl rfl (by decide) sem_c_0_4,
     lookupTree_take_eq_countStrict 0 1 x 52 4 0 litC_1_4 rfl rfl (by decide) sem_c_1_4]
 first | done | omega
noncomputable def valGrid_1_52 : Grid5 :=
 ⟨⟨0x517f3,0xccb17a2c8,0x20243f81402500,0x50c626dd7ae5e66400,0xcb0bfa8e3a344641689c00,0x1fe8d53b1152788341f518ec000,0x5041cac3c6fdfb4940923c4c87e4000,0xc9e9b7af383e672636a487ba400339e0000,0x1fc1dcf563e2a636ffd04a2286c35966685c0000,0x4ff06b7d576158c63d35bc2985f234b25bc53c800000,0xc946acd93b6759b6cbd21b46000d092ab845492e85400000,0x1faebe03a8f4906717997519429ce7fd6e29cc082749be2000000,0x4fd09f7057e42ea5a4453bb53ed4a4db06f8d3d726b16eb950c000000,0xc91f841bc699acaa8f9d733ddc14f16ac0b01729231fea959afc4c0000000,0x1faefac61db523d3adaeb6de7aecaf2397e1bdf48d6a6c0d4a0756255840000000⟩,
 ⟨0x7a58be9,0x133ed412b250,0x3072eb74e98c30e0,0x79fea66da35b43ae3480,0x1334123173cfd74d1b1455a00,0x3060645b588c375f79a424ca3c800,0x79e56bd9ccaf3ae3ae5b07f4141a62000,0x133374318da42bffbf72da6cb05445d4de8000,0x30673d4657a62d068ff1956509aa4f622a709a0000,0x7a0bb9138dd9b27949585a9a2f70cd0fb8570c7f880000,0x133cc8615bfe5b8ec86da9954ef7d59fd0c7528321055200000,0x3087033dba658216005152884c172c5a81d0bbee055ef2a42800000,0x7a7085dd9062f7690f2943b8b3cc4ad48b318b6aedc911602e9ca000000,0x134fe9180a9f125420b3c1d0b54b881427fd0a7410585a47d92501f1c8000000,0x30bf61323f585973c69ba02e8e078155259c38ee40b9a7039311a080ded020000000⟩,
 ⟨0xe7960bca7,0x2479a1e8a5fc80,0x5befb03e19b4074660,0xe7c5d4bcf933b4bbfbca80,0x2486ab8316f96d7d33bcb612a00,0x5c1e5d89dc8b755f051ab8a6085a800,0xe85e239b91e32d31d07ad25fead6f222000,0x24a41991d209a27e2aef0cb8a49e235912288000,0x5c7631ca2dc35487c969a8d0943f46b8353e4faa0000,0xe95dce0cdc780f1d2a5c2096eac8d7233a7a2eec5de80000,0x24d1c30650b12cf40a132b2a151c49c9c678da90631465b200000,0x5cf6d4508fa76024ad74fd40ccab7cd5d7a17fa85e352516de4800000,0xeac4196eca3025cb374c9eaf80dbc15ab5194785dc912b23fadbffa000000,0x250f9039c86c831cd1482f740a765ecf08df0b395bceb7b5b93bc111f5a8000000,0x5da017d7cdd0f114cfb55895f78f76b7b6e86c01d8224f2e1e93e94d57283820000000⟩,
 ⟨0x1fa789d32491,0x4fd50b1683e52440,0xc95ed51b469b4f4ae8a0,0x1fc07061ae51a23825f81ed80,0x501e4cda4b91fc8f19c04cb4c2600,0xca31dc54e2a500e7d3dff1bc91fde5800,0x1fe5d4757c4b96d644cdf391494f02c7dce000,0x5086fabb853219c214820098314e30e486010f8000,0xcb53f8f7c430d454fb3ba7f5c36720604d9ee34ce60000,0x2017aa79a99a8156a25d30573162793fe607f0353299d180000,0x510f01b30801df869fa6f4f22c5dcb1a1e6430a1102c42c87e00000,0xccc5147479fe195967dfd279d0005756c94ec993d66ad6cc7e003800000,0x2055f2d895c747ce66aa3a4556aba260a664d8ac76cc42b7a8aaa998d6000000,0x51b66cbb524bf139a0ac1ffe83176e636ffefec540c9ee3b9a5d21a08b9858000000,0xce8563532c183410f254a05cb234e6edcb456d1ba62823b88cc5e27bb4bde80ee0000000⟩,
 ⟨0x4c556d713b3777,0xc09b439443f8db4fa0,0x1e60facc37b9fa307bba0e0,0x4cace81d097153d82f784c52080,0xc18e45862c40481275a2801caacb200,0x1e8ace5bc10b7c75b6ac8d1ad1acbcc50800,0x4d1f43a68c08398910a31a9a0091d6ce2a8ea000,0xc2c5088b93d47be7279bfd8bf91e8e7b6179f8ee8000,0x1ebf4fa45e3eb775cffc092449714904278b2b82d2d320000,0x4dac8f7eff332b11da15c740153252e7fad4a93e40b51db480000,0xc43fc7422d72e94d7749acd0ed1e2a3176460a07e1161a43c1fa00000,0x1efe8af7d8d949d389abb05c92312a43822cfdf147ad7da05250974a800000,0x4e54f270d71e5c202ae4a7bea32bf5f3c27bc766f960eb4976dcd19b0502000000,0xc5fef6dc1a1d6e9bffa5da523c060a17c968d3b7067fb02b52ecd920285afd08000000,0x1f4895d8d29f67d1e775a257e2ecf467983c8b123d2d0a89d12eba4ae40666cf934a0000000⟩⟩
private theorem eval_1_52 : Grid5.beq (walkHi 1 1 litH_1_52 litC_1_52 (BStack.cons ⟨2,2,litC_1_4,litC_0_4⟩ (BStack.nil)) 156672 Grid5.zero) valGrid_1_52=true :=
 by decide +kernel
theorem maskPos_1_52 :
   ∀ n t,1 ≤ n→ n ≤ 5→ t < 15→ maskSum A156.Close.books 1 52 n t=valGrid_1_52.get n t:=by
 have hopp : oppositeColor 1=0:=by decide
 refine maskSum_of_walkHi 1 52 1 1
   litH_1_52 litC_1_52 (BStack.cons ⟨2,2,litC_1_4,litC_0_4⟩ (BStack.nil)) 156672 valGrid_1_52
   rfl (by decide) sem_h_1_52 sem_c_1_52 ?_ eval_1_52
 intro x
 rw [countB_eq_of_bits 1 x 52 false false true false true true 0 0 0 4 4 20 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,hopp]
 simp only [Bool.false_eq_true,↓reduceIte,BStack.eval,countStrict_zero]
 rw [lookupTree_take_eq_countStrict 1 1 x 52 4 0 litC_1_4 rfl rfl (by decide) sem_c_1_4,
     lookupTree_take_eq_countStrict 1 0 x 52 4 0 litC_0_4 rfl rfl (by decide) sem_c_0_4]
 first | done | omega
end A156.Prefix17
end


