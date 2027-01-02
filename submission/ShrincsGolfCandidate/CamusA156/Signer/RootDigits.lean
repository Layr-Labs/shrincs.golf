-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Signer.Constant
import ShrincsGolfCandidate.CamusA156.Signer.Emit
import ShrincsGolfCandidate.CamusA156.Signer.Exec
import ShrincsGolfCandidate.CamusA156.Signer.Frame
import ShrincsGolfCandidate.CamusA156.Signer.Half
import ShrincsGolfCandidate.CamusA156.Scheme.Prob.SamplingFiber

/-! Compute root digits from suffix counts, using the same order as the abstract unranking. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 12000
namespace A156.Sign.RootDigits
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Pack
open A156.Fts (rootWord rootCount root_class_sizes unrankRootFull pickDigit)

abbrev rootMax := A156.Fts.rootCap
theorem rootMax_le (p : Nat) (_hp : p < 6) : rootMax p ≤ 10 := (A156.Fts.rootCap_bounds p).2.trans (by decide)

variable {s t : MachineState} {off goal p n a b r j i m q u : Nat}

def count (p a b : Nat) := min 65536 (rootCount (p+1) (5-p) a b)
def bankSize (g : Nat) := if g=0 then 6102 else 6106
def data (i : Nat) := count (5-i/36) (i%36/2) (i%2)

theorem data_eq (hp : p<6) (ha : a≤17) (hb : b<2) :
    data (36*(5-p)+2*a+b) = count p a b := by
  unfold data
  congr 1 <;> omega

private def slots : Nat :=
  (Nat.add 0x1941c305080c10101841c305080c101016e284880e10181015c20385080c101014c1c305080c1010136244070c10182011e2c4070c14182010a203860a1018200f4203860a1018100ce4870d0c1410100ac4078e101818200884070d1624282006c3460b141c182004050991180c10100243460b142420200004478d1218181 (Nat.shiftLeft
  (Nat.add 0x2d0385090c1420202be1c305080c10102a62c4880a0c10102824070d16243020270203860a101810258283860a10101023a3860a0e18181022a1c305080c101021a1c305080c101020a1c305080c10101fa1c305080c10101ea1c305080c10101d820386080c10101c81c305080c10101b81c305080c10101a4244070a10181 (Nat.shiftLeft
  (Nat.add 0x42a1c305080c101041a1c305080c1010408203860a1010103f81c305080c10103e81c305080c10103d6203860a0c10103c420305080c10103b41c305080c1010398345880e18203038620385080c101036c3058a12203860352284860a1010103421c305080c1010326305891014201030c28488080c10102f23058a121c301 (Nat.shiftLeft
  (Nat.add 0x586244070a101810574203860a1018205543c70b122020105441c305080c10105263868b101c284050c30407080c10104f42c509101c30404d23868a121420104c21c305080c10104ac284070c1420304942c5080e1810104841c305080c1010472203860a1010104621c305080c101044c284880e14181043a20305080c101 (Nat.shiftLeft
  (Nat.add 0x6ce1c305080c10106a24c6890c1420106921c305080c10106783058a101c203065e30407080c101064e1c305080c101063c203860a10182062a20305080c101061a1c305080c101060a1c305080c10105fa1c305080c10105ea1c305080c10105d624406080c10105c2244070c1420205ae24385080c101059c20386080c101 (Nat.shiftLeft
  (Nat.add 0x7ec243860a1010107dc1c305080c10107ca203860a1018207ba1c305080c10107aa1c305080c101079a1c305080c101078a1c305080c101077a1c305080c101076820385080c101075620385080c1010744203860a101010732203860a10182071e244070c14181070e1c305080c10106fc20386080c10106de346090c14202 (Nat.shiftLeft
  (Nat.add 0x90c1c305080c10108fc1c305080c10108ec1c305080c10108dc1c305080c10108cc1c305080c10108bc1c305080c10108ac1c305080c101089a203860a1010108881c305080c10108781c305080c1010864244070c1420308541c305080c101083c244070c10182082824405080c1010816203860a101810800244070a10181 (Nat.shiftLeft
  (Nat.add 0xa1a1c305080c1010a0a1c305080c10109fa1c305080c10109e8203860a1018209d620305080c10109c61c305080c10109b61c305080c10109a61c305080c10109961c305080c10109861c305080c101097420386080c10109641c305080c101094e284870c14182093c20386080c101092c1c305080c101091c1c305080c101 (Nat.shiftLeft
  (Nat.add 0xb1c1c305080c1010b0c1c305080c1010afc1c305080c1010aec1c305080c1010adc1c305080c1010acc1c305080c1010abc1c305080c1010aac1c305080c1010a9a203860a0c1010a8a1c305080c1010a7a1c305080c1010a6a1c305080c1010a5a1c305080c1010a4a1c305080c1010a3a1c305080c1010a2a1c305080c101 (Nat.shiftLeft
  (Nat.add 0xc56203860a101820c40244070c142010c243450910101010c1220305080c1010bf4385080a101820bd83460b121c2030bc61c305080c1010bb41c305080c1010ba2203860a101810b8c284060a0c1010b7c1c305080c1010b6c1c305080c1010b5c1c305080c1010b4c1c305080c1010b3c1c305080c1010b2c1c305080c101 (Nat.shiftLeft
  (Nat.add 0xd9e1c305080c1010d8c1c305080c1010d7c1c305080c1010d6c1c305080c1010d5c1c305080c1010d48243860a101010d381c305080c1010d1e305070c0c1010d0e1c305080c1010cea4480d0e101810cda1c305080c1010cc03058a10142010ca8244070a101820c981c305080c1010c802c5080e142010c6824405080c101 (Nat.shiftLeft
  (Nat.add 0xf6e24405080c1010f5e1c305080c1010f4e1c305080c1010f3a244060a0c1010f104478e18284880ee05ca1322407830ec03c60b14244050e9c385090a101810e6864c0e0e181010e502c50910182830e265088d18203830e161c305080c1010de25088d18203830dd21c305080c1010dc0203860a101010dae20385080c101 (Nat.shiftLeft
  (Nat.add 0x11b24c88d0e0c101118a4c911203458811722c386080c101113c445090a10181112a203860a1018211084068c122020310f81c305080c10110e4244070c1420310b45cb151e34601107670c8f182c50610306cd162a241010ffa60b962a4c2840fde345090c142030fae4858a0c141010f9e1c305080c1010f823460b101c203 (Nat.shiftLeft
  (Nat.add 0x141660b96221418213e84888e0c1018213ca3458a0e1820313a0445880e14201138a284880e182831370304880a10181135e203860a10181132078e1b284878812ee549921e1418112c44070d1614182128e64c0c0a101811278284880e18283125c345091018281124a20305080c101121268c982e4478411da4c8901c34401 (Nat.shiftLeft
  (Nat.add 0x157a1c305080c1011566244060a10101155224406080c10115421c305080c10115321c305080c10115221c305080c10115121c305080c10115021c305080c10114ee243860a1018114d62c407080c10114aa407070a0c1011492284870a101811480203860a0c101146c203860a0c101145a203860a10181144a1c305080c101 (Nat.shiftLeft
  (Nat.add 0x16f01c305080c10116d82c4870c1010116c2284880e1828216a62c5070c0c1011680488901e38504166a20386080c101164a3c70d1620384163030407080c10116123868c162848315f43858a0c1410115e41c305080c10115d0244070c1420315ba284870c1410115aa1c305080c101159a1c305080c101158a1c305080c101 (Nat.shiftLeft
  (Nat.add 0x18d440609101018218c41c305080c10118a24070c1424382186a6cc961e34606183858a942444281180264c172c5428417d060a94264840117b820386080c10117924880d1824284177830405080c1011766203860a1018117443868a121420117321c305080c10117221c305080c10117121c305080c1011700203860a10181 (Nat.shiftLeft
  (Nat.add 0x1c443868c16182031c204470d18282011bd4911a242804811bac4478a12141821b687ce991e182811b3a5868b0e101821ad0d19a1405478b1a9864b141c2c3831a6660b962a242841a444068c16284821a262c4070c0c10119d69d3254860b0f198890d972634588194a78e1a3214201191468c971220203190024305080c101 (Nat.shiftLeft
  (Nat.add 0x1e701c305080c1011e444480b0e101821e32203860a101821e0a4480d12202031dfa1c305080c1011ddc3868b141c2031dc628305080c1011db61c305080c1011da4203860a101821d90244070a101821d801c305080c1011d584c9060a101811d402c4870c142011cf0992a242645841cd43458910182031c68d19af4e8c483 (Nat.shiftLeft
  (Nat.add 0x2068305870c0c10120581c305080c1011ffa9ce191e284871fc85cb1528202011f906cd1912202031f5e60b9624302841f4c20385080c1011f284480d18242841f1424305080c1011f041c305080c1011ef41c305080c1011ee220305080c1011ecc284880c142011eb03460b14203051e962c4880e181011e82244060a10182 (Nat.shiftLeft
  (Nat.add 0x24263058a101c20324161c305080c10123f44078e1a302812394bd72d4e906812330bd6aa509d30322bed55274c8c60222768d12022385092222950a03e74e0321e05078e182c18121b234587080c1012192384880c14202215674c982e58a9420fc78c982e2840620d84078d0e1420220a2687070c1410120843868c1218282 (Nat.shiftLeft
  (Nat.add 0x259c6870a1214201257c3c70d1418201256620386080c10125561c305080c10125461c305080c10125361c305080c1012520284880e1810125082c4880e1018124e83c6070a1018224d0284870c1420324bc20305080c10124925098b121410124801c305080c10124662c5080e101822450283860a1010124401c305080c101 (Nat.shiftLeft
  (Nat.add 0x29541c305080c10129441c305080c10129341c305080c10129241c305080c10129141c305080c10128f82c5080e182822876c1529509d20727faedc9c20346072780e91a1346448727584888c141c28126feb158c162030126c66cc16264070a268264c142648383264080f9d386cd1426046cb11182c48725d25cb0a0c0c101 (Nat.shiftLeft
  (Nat.add 0x2b383c5070a101812b124480f121c2032ab4b96ab54947042a823858a101c2832a662c4880e142012a561c305080c1012a38305880e101822a281c305080c1012a181c305080c1012a081c305080c10129de3c68c161c10129b6448070c1018129a0284880e18284298e203860a10101297e1c305080c1012964305070a10181 (Nat.shiftLeft
  (Nat.add 0x2db830585080c1012da81c305080c1012d8c304070c101822d7824386080c1012d5e2c5090c101812d4e1c305080c1012d3c203860a101012d2c1c305080c1012d1c1c305080c1012d0c1c305080c1012cfc1c305080c1012cec1c305080c1012ccc3868c16181822c4ef1d2a4278e9a2bd6b96aa50503842b5acd82f583c503 (Nat.shiftLeft
  (Nat.add 0xf4284870c1018200ce3860a121410100b8284880e18203008a54992203868b006e3458a122030500484070c16243830032244060a10182000060b9324385812f9a203860a0c1012f3ab96ab3e74c882e9151c3762b09042e6058a911c305092e1a88d0f1c202832dfa3c70a0e181012de6243860a101822dd2243860a10101 (Nat.shiftLeft
  (Nat.add 0x2121c305080c10102021c305080c10101f21c305080c10101e21c305080c10101d21c305080c10101c21c305080c10101b0203860a1018201a01c305080c10101901c305080c10101801c305080c101016c244070a10181015c1c305080c101014c1c305080c1010136284070a10101011a2c5090c14181010a1c305080c101 (Nat.shiftLeft
  (Nat.add 0x3923c70d1824181038020305080c10103682c5091018201034e284860a10101033a1c305080c101031a3c68b142038403022c4070c1010102ec284880e1410102d6284860a1018102b63c708080c1010298386080e1818202783860b121c20302661c305080c101024e203860a0c1010232305890e1418202221c305080c101 (Nat.shiftLeft
  (Nat.add 0x4c84060b0e1810104b81c305080c101049a3858910142010480284880c1010104701c305080c10104601c305080c101044c244070c14202043c1c305080c101042c1c305080c101041c1c305080c101040c1c305080c10103fc1c305080c10103ec1c305080c10103dc1c305080c10103c23058a101420103b21c305080c101 (Nat.shiftLeft
  (Nat.add 0x626203860a0c10106141c305080c10106041c305080c10105f41c305080c10105e41c305080c10105d41c305080c10105c41c305080c10105b0244060a10181059c24305080c101058034589101c18105701c305080c101054e3c70c1220281053a20305080c101051c3868a121c203050424407080c10104ee284880e18201 (Nat.shiftLeft
  (Nat.add 0x7701c305080c10107601c305080c101074e20385080c101073c20305080c101072820305080c1010714244070c1420106fc24385080c10106e8244070a1018206d0284880a1010106c01c305080c10106a4345880e18284068a30407080c1010674284880e182830658345090c1420106481c305080c10106381c305080c101 (Nat.shiftLeft
  (Nat.add 0x8901c305080c10108801c305080c101086e203860a0c101085e1c305080c101084e1c305080c101083a244060a0c10108222c509101820308121c305080c10107f83058a121418107e2283860a0c10107d21c305080c10107c21c305080c10107b0203860a1018107a01c305080c10107901c305080c10107801c305080c101 (Nat.shiftLeft
  (Nat.add 0x99a1c305080c101098a1c305080c101097a1c305080c101096a1c305080c101095a1c305080c1010948203860a10101093620385080c10109261c305080c10109161c305080c1010904203860a0c10108f41c305080c10108e41c305080c10108d41c305080c10108c0244070c1418208b01c305080c10108a01c305080c101 (Nat.shiftLeft
  (Nat.add 0xa9e1c305080c1010a8e1c305080c1010a7e1c305080c1010a6e1c305080c1010a5e1c305080c1010a4e1c305080c1010a3e1c305080c1010a2e1c305080c1010a1e1c305080c1010a0e1c305080c10109fe1c305080c10109ee1c305080c10109de1c305080c10109ca20305080c10109ba1c305080c10109aa1c305080c101 (Nat.shiftLeft
  (Nat.add 0xba6203860a101820b8e284880e181810b7e1c305080c1010b6e1c305080c1010b5e1c305080c1010b4e1c305080c1010b3e1c305080c1010b2e1c305080c1010b1e1c305080c1010b0e1c305080c1010afe1c305080c1010aee1c305080c1010ade1c305080c1010ace1c305080c1010abe1c305080c1010aae1c305080c101 (Nat.shiftLeft
  (Nat.add 0xd222c5090c101810d121c305080c1010cfc284880e182830ce2304880a101810cd0203860a101820caa445880e101820c9a1c305080c1010c84284880e182030c643c60b0e181010c541c305080c1010c304470c16202030c1630587080c1010c00284880e182820be82c5090e142020bcc2c385080c1010bb8243860a10101 (Nat.shiftLeft
  (Nat.add 0xea0606080a101810e784c9111e302810e5e24405080c1010e2e5cb131a182810e181c305080c1010df44470d14182810dd62c407080c1010dc4203860a0c1010db0244070c142030d9a284070c101820d8a1c305080c1010d7a1c305080c1010d6a1c305080c1010d5a1c305080c1010d4a1c305080c1010d3a1c305080c101 (Nat.shiftLeft
  (Nat.add 0x109478e122024383106260a921c20201103060b961c182810ff864c172c302840fe620385080c1010fc04470d14182810fa624305080c1010f90284880e182030f76304880e101820f661c305080c1010f561c305080c1010f461c305080c1010f2c3050910141820f0a4078e1a303010ef22c4880e182820ed2304880a10181 (Nat.shiftLeft
  (Nat.add 0x12d64c90f1a3050812a05ca13244480412882c3860a0c10112644478e1014201125220305080c10112323c70d1824182120e2c4060a1010111dc54992161418111a068a0c1624386117a345890c14201114a5cb14141828111361c305080c10111163c70d161c203110224405080c10110f21c305080c10110d23868c1420382 (Nat.shiftLeft
  (Nat.add 0x14ee1c305080c10114d8284880c0c10114aa58a942630201148e284060a0c1011478284070a1010114681c305080c1011454244070c1418214324078e162848113f260b131e3050713d23460b141818113b23c68c1628488139a2c4860a1018113784078e1a2820113661c305080c10113404878e1a30581130078c15161c302 (Nat.shiftLeft
  (Nat.add 0x162c2c4070c0c1011616284880e1828315f24470a121420115e21c305080c10115c83058a0e1420115a8346080e1018115981c305080c10115881c305080c10115781c305080c10115681c305080c1011554244070c14202153e20386080c101152e1c305080c101151e1c305080c101150e1c305080c10114fe1c305080c101 (Nat.shiftLeft
  (Nat.add 0x17be60b96281828117984078c16284861772305870c0c10117621c305080c1011746346091014201173224305080c10117221c305080c10117121c305080c10117021c305080c10116f21c305080c10116dc284880e1828316c624407080c10116a63c70d16242831692243860a10182166c4880d1824284164a4078d182c509 (Nat.shiftLeft
  (Nat.add 0x1abe5078e1a283041a8668c1222402841a50687070c141011a2e4078e16203841a1430407080c10119a4ddb333c4c48819765490e1018201193a7458a0c14101190468809101018218f0244070c1420318cc4470a121420118b81c305080c10118a6203860a0c101186e6ca93241c303182a60a94263860117f064c0c1014203 (Nat.shiftLeft
  (Nat.add 0x1db41c305080c1011d9e284880c141011d8c1c305080c1011d66488901e383011d5224386080c1011d383058a12101011cf08d11f3c181811cce405890c101821cb4305090e181811c58b480f14142011c34446070c141821c0e488890c141011baac179a2e203011b668501e2a202011b3e4c9111e202811aea992a44484688 (Nat.shiftLeft
  (Nat.add 0x1f1e304880e101821f0e1c305080c1011efe1c305080c1011eec203860a0c1011eda203860a0c1011ec6244060a101821eae284880e142031e943058910182021e7c20305080c1011e66284880a0c1011e443458910101821e1c4c91120343831e0824405080c1011df6203860a101821dd44068c12202031dc41c305080c101 (Nat.shiftLeft
  (Nat.add 0x2208acf0f101828121d06cb8e1828482219a4888d182c50521802c4860a101012114d520e0c1418120e064b95202020120a86cd19122020320804c911201c283206c24405080c101204c3c70d18284821ff69109524141811fc84880d12142021f94646860a101811f645cb1414182811f501c305080c1011f382c5090e14181 (Nat.shiftLeft
  (Nat.add 0x24dc24405080c10124be3458a122028324ae1c305080c101248a4480a1218101247820305080c101245a3868c162820124461c305080c10124361c305080c1012424203860a101012412203860a1010124021c305080c10123dc4888a1210182237cbd62a52a0809231cb968f0e1420122bcbd3a442244012264a53112024304 (Nat.shiftLeft
  (Nat.add 0x276680c9618203832746386890a1018126ac7cf1c2224304268e3058a1220181266a385090a101812610a129e384830325ce80f9c2e54984259470c1716101822582203860a10182255e3c70b0e18101254c1c305080c101253c1c305080c101252c1c305080c101251c1c305080c1012506244060a1010124f4203860a10101 (Nat.shiftLeft
  (Nat.add 0x2a141c305080c10129f83460b0c1018129e0284870c0c10129c4344880e1818229a63868b1424406299220386080c10129821c305080c1012968304880a1010129581c305080c10129481c305080c1012936203860a1018129261c305080c101290a3460b141818228ce6cc96121c10128176ecd66eb562927a8d95a84e90283 (Nat.shiftLeft
  (Nat.add 0x2d0c203860a0c1012cfc1c305080c1012cec1c305080c1012cd8244060a0c1012cb64078e18202832c30c16a84e8c3862bb4edca320346032b44d4b121e345812b203c70c16241812ae868c972c4c90a2aa270c8d14244032a8c244070a101012a662c4070a101822a4e2c509101c2032a342c508080c1012a241c305080c101 (Nat.shiftLeft
  (Nat.add 0x2fa2203860a101812f40c16ab446c2812ee6ad52950202832e88b562b343c4032e683c68c141c1812e16a0f9e2e5470a2df03c70d10141812dce3c58a121c3042db23460b14243852da21c305080c1012d883058a12201812d6c3460b0a0c1012d52284870c101812d421c305080c1012d30203860a101812d1e1c305080c101 (Nat.shiftLeft 0 1024)) 1024)) 1024)) 1024)) 1024)) 1024)) 1024)) 1024)) 1024)) 1024)) 1024)) 1024)) 1024)) 1024)) 1024)) 1024)) 1024)) 1024)) 1024)) 1024)) 1024)) 1024)) 1024)) 1024)) 1024)) 1024)) 1024)) 1024)) 1024)) 1024)) 1024)) 1024)) 1024)) 1024)) 1024)) 1024)) 1024)) 1024)) 1024)) 1024)) 1024)) 1024)) 1024)) 1024)) 1024)) 1024)) 1024)) 1024)) 1024)) 1024)) 1024))

def packed (k : Nat) : Nat :=
  if k<54 then
   data (4*k) + 65536 * (data (4*k+1) + 65536 * (data (4*k+2) + 65536 * data (4*k+3)))
  else (slots >>> (64*(k-54))) % 2^64

def unpackRank (i y : Word) :=
  let step := ((i &&& signExtend12 7) * w 7).toNat % 64
  (y >>> (49:Nat)) + (((y <<< (7:Nat)) >>> step) &&& signExtend12 127)

set_option maxHeartbeats 16000000 in
theorem unpack_bank : ∀ i : Fin 6528,
    unpackRank (w i.val) (w (packed (54+i.val/8))) =
      w (A156.slotRank (bankSize (i.val/3264)) (i.val%3264)) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
theorem aligned_bank : ∀ i : Fin 6528,
    w i.val &&& signExtend12 (-8) = w (8*(i.val/8)) := by decide +kernel

set_option maxHeartbeats 16000000 in
theorem unpack_count : ∀ j : Fin 216,
    (extractHalfword (w (packed (j.val/4))) (j.val%4)).toNat = data j.val := by
  decide +kernel

structure Book (s : MachineState) (off : Nat) : Prop where
  al : off%8=0
  high : off+6960 ≤ 2^24
  read : ∀ i, i<870 → rd s (off+8*i) = w (packed i)

theorem Book.room (h : Book s off) (i : Nat) (hi : i<216) :
    accessValid (w (off+2*i)) 2 = true :=
  A156.Sign.access (by have := h.high;omega) (by have := h.al;omega)

theorem Book.lookup (h : Book s off) (i : Nat) (hi : i<216) :
    (s.getHalfword (w (off+2*i))).zeroExtend 64 = w (data i) := by
  have al := h.al
  have lim := h.high
  have addr : off+2*i < 2^64 := by omega
  have eq : off+2*i-(off+2*i)%8=off+8*(i/4) := by omega
  have idx : (off+2*i)%8/2=i%4 := by omega
  rw [read_half,rh_eq addr,eq,idx,h.read _ (by omega)]
  exact congrArg w (unpack_count ⟨i,hi⟩)

structure Stable (s t : MachineState) : Prop where
  sp : t.getReg .x2 = s.getReg .x2
  mem : ∀ i, rd t i = rd s i

theorem Stable.trans {v : MachineState} (e : Stable s t) (f : Stable t v) : Stable s v :=
  ⟨f.sp.trans e.sp,fun k => (f.mem k).trans (e.mem k)⟩

theorem Book.copy (h : Book s off) (e : Stable s t) : Book t off :=
  ⟨h.al,h.high,fun k hk => (e.mem (off+8*k)).trans (h.read k hk)⟩

theorem sub (h : b≤a) : w a - w b = w (a-b) := by
  conv => lhs; lhs; rw [← Nat.sub_add_cancel h,← w_add]
  exact add_sub_cancel_right ..

theorem parity (h : a<2^64) : w a &&& w 1 = w (a%2) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and,w_nat h,w_nat (by decide : 1<2^64),w_nat (by omega),
    show 1=2^1-1 from rfl,Nat.and_two_pow_sub_one_eq_mod]

def row (off p : Nat) := off+72*(5-p)

structure State (s : MachineState) (off goal p a b r : Nat) : Prop where
  book : Book s off
  tableBase : s.getReg .x9=w off
  limit : s.getReg .x8=w goal
  left : s.getReg .x6=w (6-p)
  sum : s.getReg .x7=w a
  par : s.getReg .x4=w b
  rank : s.getReg .x5=w r

structure Scan (s : MachineState) (off goal p a b r j : Nat) extends
    State s off goal (p+1) a b r where
  ptr : s.getReg .x3=w (row off p)
  odd : s.getReg .x10=w (p%2)
  digit : s.getReg .x18=w j
  bound : s.getReg .x12=w (rootMax p-1)

def beginRow := many [
  immediate .ANDI .x10 .x6 1, li .x18 0, li .x11 1, binary .SUB .x6 .x6 .x11,
  li .x11 72, binary .MUL .x3 .x11 .x6, binary .ADD .x3 .x9 .x3,
  li .x12 0x568887, shl .x11 .x6 2, binary .SRL .x12 .x12 .x11,
  immediate .ANDI .x12 .x12 15]
def probe := many [
  shl .x11 .x7 1,binary .ADD .x11 .x11 .x4,shl .x11 .x11 1,binary .ADD .x11 .x3 .x11,
  load .two .x15 .x11 0, binary .SLTU .x16 .x5 .x15, immediate .SLTIU .x17 .x7 1,
  binary .ADD .x16 .x16 .x17,binary .SLTU .x17 .x12 .x18,
  binary .ADD .x16 .x16 .x17]
def advance := many [
  binary .SUB .x5 .x5 .x15,li .x11 1,binary .SUB .x7 .x7 .x11,
  immediate .ADDI .x18 .x18 1,binary .ADD .x4 .x4 .x10,immediate .ANDI .x4 .x4 1]

def found : Cond := ⟨.ne,.x16,.x0,by decide,by decide⟩
def target : Cond := ⟨.eq,.x6,.x8,by decide,by decide⟩
def attempt := probe.reserve 13 ++ fork found [] (advance.reserve 8)
def seek := cycle found attempt
def step := beginRow.reserve 17 ++ seek
def unrank := cycle target step

theorem begin_run (h : Hash) (x : State s off goal p a b r) (hp : p<6) :
    Exec h (beginRow.reserve 17) s (beginRow.next s) 17 0 0 ∧ Stable s (beginRow.next s) ∧
    Scan (beginRow.next s) off goal p a b r 0 := by
  have d : (beginRow.next s).getReg .x6=w (5-p) := by
    change s.getReg .x6-w 1=_
    rw [x.left,sub (by omega),show 6-p-1=5-p by omega]
  refine ⟨Pack.exec h (by exact ⟨trivial,trivial,trivial,trivial,trivial,trivial,trivial,⟨trivial,trivial⟩,trivial,trivial,trivial,trivial⟩)
    (by decide) (by decide),⟨rfl,fun _ => rfl⟩,
    ⟨⟨x.book.copy ⟨rfl,fun _ => rfl⟩,x.tableBase,x.limit,?_,x.sum,x.par,x.rank⟩,?_,?_,rfl,?_⟩⟩
  · rw [show 6-(p+1)=5-p by omega];exact d
  · change s.getReg .x9 + w 72 * (beginRow.next s).getReg .x6=_
    rw [x.tableBase,d,w_mul,w_add];rfl
  · change s.getReg .x6 &&& w 1=_
    rw [x.left,parity (by omega),show (6-p)%2=p%2 by omega]

  · simp only [beginRow,many,List.foldr_cons,List.foldr_nil,seq,skip,shl,binary,immediate,id_eq]
    simp +decide only [li,if_true,if_false,seq,immediate,high,MachineState.getReg_setReg_eq,
      MachineState.getReg_setReg_ne,ne_eq,Binary.eval,Immediate.eval]
    rw [x.left,show s.getReg .x0 = 0 from rfl]
    match p,hp with
    | 0,_ | 1,_ | 2,_ | 3,_ | 4,_ | 5,_ => decide

def less (x y : Word) : Word := if x.ult y then 1 else 0

theorem probe_run (h : Hash) (x : Scan s off goal p a b r j)
    (hp : p<6) (ha : a≤17) (hb : b<2) (hr : r<65536) (hj : j≤rootMax p) :
    let t:=probe.next s
    Exec h (probe.reserve 13) s t 13 0 0 ∧ Stable s t ∧ Scan t off goal p a b r j ∧
    t.getReg .x15=w (count p a b) ∧
    (found.read t=true ↔ r < count p a b ∨ a=0 ∨ j=rootMax p) := by
  have l : 36*(5-p)+2*a+b<216 := by omega
  have e : s.getReg .x3+(((s.getReg .x7 <<< (1:Nat))+s.getReg .x4) <<< (1:Nat))+w 0 =
      w (off+2*(36*(5-p)+2*a+b)) := by
    rw [x.ptr,x.sum,x.par,w_shl,w_add,w_shl,w_add,w_add]
    exact congrArg w (by unfold row;omega)
  have ok : probe.ok s := by
    change True ∧ True ∧ True ∧ True ∧
      accessValid (s.getReg .x3+(((s.getReg .x7 <<< (1:Nat))+s.getReg .x4) <<< (1:Nat))+w 0)
        2=true ∧ True ∧ True ∧ True ∧ True ∧ True ∧ True
    rw [e]
    exact ⟨trivial,trivial,trivial,trivial,x.book.room (36*(5-p)+2*a+b) (by omega),trivial,trivial,trivial,trivial,trivial,trivial⟩
  have q : (probe.next s).getReg .x15=w (count p a b) := by
    change (s.getHalfword (s.getReg .x3+(((s.getReg .x7 <<< (1:Nat))+s.getReg .x4) <<< (1:Nat))+w 0)).zeroExtend 64=_
    rw [e,x.book.lookup (36*(5-p)+2*a+b) (by omega),data_eq hp ha hb]
  refine ⟨Pack.exec h ok (by decide) (by decide),⟨rfl,fun _ => rfl⟩,
    ⟨⟨x.book.copy ⟨rfl,fun _ => rfl⟩,x.tableBase,x.limit,x.left,x.sum,x.par,x.rank⟩,
      x.ptr,x.odd,x.digit,x.bound⟩,q,?_⟩
  change (less (s.getReg .x5) ((probe.next s).getReg .x15) + less (s.getReg .x7) (w 1) +
    less (s.getReg .x12) (s.getReg .x18) != (0:Word))=true ↔ _
  have tiny : count p a b < 2^64 := (min_le_left _ _).trans_lt (by decide)
  have upper := rootMax_le p hp
  have pos : 0 < rootMax p := by
    match p,hp with
    | 0,_ | 1,_ | 2,_ | 3,_ | 4,_ | 5,_ => decide
  rw [q,x.rank,x.sum,x.digit,x.bound]
  simp only [less,w_ult (by omega : r<2^64) tiny,w_ult (by omega : a<2^64) (by decide : 1<2^64),
    w_ult (by omega : rootMax p-1<2^64) (by omega : j<2^64),decide_eq_true_eq]
  split_ifs <;> simp +decide <;> omega


def phase (p b j : Nat) := (b + if p%2=1 then j else 0)%2
def size (p a b j : Nat) := rootCount (p+1) (5-p) (a-j) (phase p b j)

theorem advance_run (h : Hash) (x : Scan s off goal p (a-j) (phase p b j) r j)
    (word : s.getReg .x15=w (size p a b j)) (le : size p a b j ≤ r) (small : j<a) :
    Exec h (advance.reserve 8) s (advance.next s) 8 0 0 ∧ Stable s (advance.next s) ∧
    Scan (advance.next s) off goal p (a-(j+1)) (phase p b (j+1)) (r-size p a b j) (j+1) := by
  refine ⟨Pack.exec h ⟨trivial,trivial,trivial,trivial,trivial,trivial,trivial⟩
    (by decide) (by decide),⟨rfl,fun _ => rfl⟩,
    ⟨⟨x.book.copy ⟨rfl,fun _ => rfl⟩,x.tableBase,x.limit,x.left,?_,?_,?_⟩,x.ptr,x.odd,?_,x.bound⟩⟩
  · change s.getReg .x7-w 1=_
    rw [x.sum,sub (by omega),Nat.sub_sub]
  · change (s.getReg .x4+s.getReg .x10) &&& w 1=_
    rw [x.par,x.odd,w_add,parity (by unfold phase;omega)]
    apply congrArg w
    unfold phase
    split <;> omega
  · change s.getReg .x5-s.getReg .x15=_
    rw [x.rank,word,sub le]
  · change s.getReg .x18+w 1=_
    rw [x.digit,w_add]

theorem pick_le (c : Nat → Nat) (n j r : Nat) : (pickDigit c n j r).2 ≤ r := by
  induction n generalizing j r with
  | zero => exact le_rfl
  | succ n ih =>
    rw [pickDigit]
    split
    · exact le_rfl
    · exact (ih _ _).trans (Nat.sub_le _ _)

theorem seek_run (h : Hash) (x : Scan s off goal p (a-j) (phase p b j) r j)
    (hp : p<6) (ha : a≤17) (hr : r<65536) (k : n+j=min (rootMax p) a) :
    let z := pickDigit (size p a b) n j r
    ∃ t, Exec h seek s t (39*(n+1)) 0 0 ∧ Stable s t ∧
      Scan t off goal p (a-z.1) (phase p b z.1) z.2 z.1 := by
  induction n generalizing j r s with
  | zero =>
    obtain ⟨v,m,g,_,e⟩:=probe_run h x hp (by omega) (by unfold phase;omega) hr (by omega)
    have yes := e.mpr (by omega)
    have f := Exec.yes (l':=advance.reserve 8) yes (by decide) (Exec.nil (h:=h))
    exact ⟨_,(Exec.last (v.pre f) yes).relax (by decide),m,g⟩
  | succ n ih =>
    obtain ⟨v,m,g,wrd,e⟩:=probe_run h x hp (by omega) (by unfold phase;omega) hr (by omega)
    have test : found.read (probe.next s)=true ↔ r < size p a b j := by
      rw [e]
      unfold count size
      omega
    dsimp only
    rw [pickDigit]
    split
    · rename_i lt
      have yes := test.mpr lt
      have f := Exec.yes (l':=advance.reserve 8) yes (by decide) (Exec.nil (h:=h))
      exact ⟨_,(Exec.last (v.pre f) yes).relax (by omega),m,g⟩
    · rename_i ge
      have no := Bool.eq_false_iff.mpr (mt test.mp ge)
      have val : count p (a-j) (phase p b j)=size p a b j :=
        min_eq_right ((Nat.le_of_not_lt ge).trans hr.le)
      rw [val] at wrd
      obtain ⟨move,st,next⟩:=advance_run h g wrd (Nat.le_of_not_lt ge) (by omega)
      have f := Exec.no (l:=[]) no (by decide) move
      obtain ⟨t,run,keep,z⟩:=ih next (by omega) (by omega)
      refine ⟨t,?_,(m.trans st).trans keep,z⟩
      exact (Exec.again (l:=attempt) (by decide +kernel) (v.pre f)
        (show found.read (advance.next (probe.next s))=false from no) run).relax (by omega)

theorem step_run (h : Hash) (x : State s off goal p a b r)
    (hp : p<6) (ha : a≤17) (hb : b<2) (hr : r<65536) :
    let z := pickDigit (size p a b) (min (rootMax p) a) 0 r
    ∃ t, Exec h step s t 452 0 0 ∧ Stable s t ∧
      Scan t off goal p (a-z.1) (phase p b z.1) z.2 z.1 := by
  have cap := rootMax_le p hp
  obtain ⟨v,m,g⟩:=begin_run h x hp
  have e : phase p b 0=b := by unfold phase;split <;> omega
  have x₀ : Scan (beginRow.next s) off goal p (a-0) (phase p b 0) r 0 := by rw [e];exact g
  obtain ⟨t,q,u,z⟩:=seek_run (n:=min (rootMax p) a) h x₀ hp ha hr rfl
  exact ⟨t,(v.pre q).relax (by omega),m.trans u,z⟩

theorem unrank_run (h : Hash) (x : State s off goal p a b r)
    (hp : p+n=6) (ha : a≤17) (hb : b<2) (hr : r<65536) (hj : j<n) (endAt : goal+j+1=n) :
    ∃ t, Exec h unrank s t (456*(j+1)) 0 0 ∧ Stable s t ∧
      t.getReg .x18=w ((unrankRootFull p n a b r).getD j 0) := by
  induction j generalizing p n a b r s with
  | _ =>
    cases n with
    | zero => omega
    | succ n =>
      have eq : n=5-p:=by omega
      obtain ⟨t,v,m,g⟩:=step_run h x (by omega) ha hb hr
      have test : target.read t=true ↔ n=goal := by
        change (t.getReg .x6==t.getReg .x8)=true ↔ _
        rw [g.left,g.limit,beq_iff_eq,w_eq (by omega) (by omega)]
        omega
      rw [unrankRootFull]
      dsimp only
      all_goals
        first
        | exact ⟨t,Exec.last v (test.mpr (by omega)),m,by rw [eq]; exact g.digit⟩
        | skip
      all_goals
        rename_i j ih
        obtain ⟨u,z,y,d⟩:=ih g.toState (n:=n) (by omega) (by omega)
          (by unfold phase;omega) ((pick_le ..).trans_lt hr) (by omega) (by omega)
        have no := Bool.eq_false_iff.mpr (mt test.mp (by omega))
        refine ⟨u,(Exec.again (l:=step) (by decide +kernel) v no z).relax (by omega),m.trans y,?_⟩
        rw [List.getD_cons_succ]
        rw [eq] at d ⊢
        exact d

def offset := 7096
def constants (j : Nat) := many [
  li .x3 3264, li .x6 6, li .x7 15,
  immediate .ADDI .x8 .x0 (BitVec.ofNat 12 (5-j)),li .x9 offset,binary .ADD .x9 .x2 .x9]
def reduce := many [
  binary .DIVU .x4 .x19 .x3, immediate .ANDI .x11 .x19 (-8),
  binary .ADD .x11 .x9 .x11, load .eight .x5 .x11 432,
  immediate .ANDI .x11 .x19 7, li .x12 7, binary .MUL .x11 .x11 .x12,
  shr .x12 .x5 49, shl .x5 .x5 7, binary .SRL .x5 .x5 .x11,
  immediate .ANDI .x5 .x5 127, binary .ADD .x5 .x12 .x5]
def init (j : Nat) := (constants j).seq reduce
private theorem initRegs (s : MachineState) (j : Nat) :
    let t := (init j).next s
    let p := s.getReg .x2+(w 8192+signExtend12 (BitVec.ofNat 12 offset))
    let a := s.getReg .x19
    t.getReg .x4=rv64_divu a (w 4096+signExtend12 (BitVec.ofNat 12 3264)) ∧
    t.getReg .x5=unpackRank a (s.getMem (p+(a &&& signExtend12 (-8))+signExtend12 432)) ∧
    t.getReg .x9=p ∧ t.getReg .x8=(0:Word)+signExtend12 (BitVec.ofNat 12 (5-j)) ∧
    t.getReg .x6=w 6 ∧ t.getReg .x7=w 15 := by
  simp only [init,reduce,constants,many,List.foldr_cons,List.foldr_nil,seq,skip,binary,li,
    immediate,load,shl,shr,offset,id_eq]
  simp +decide only [if_true,if_false,high,
    MachineState.getReg_setReg_eq,MachineState.getReg_setReg_ne,ne_eq,
    Binary.eval,Immediate.eval,Span.read,true_and]
  repeat' first | rfl | constructor

def program (j : Nat) := (init j).reserve 40 ++ unrank

theorem div (hx : a<2^64) : rv64_divu (w a) (w 3264)=w (a/3264) := by
  apply BitVec.eq_of_toNat_eq
  rw [rv64_divu,if_neg (by decide),BitVec.toNat_udiv,w_nat hx,w_nat (by decide : 3264<2^64),
    w_nat (by omega)]

theorem run (h : Hash) (sp : s.getReg .x2=w off)
    (book : Book s (off+offset)) (x : s.getReg .x19=w (b*3264+r))
    (hb : b<2) (hr : r<3264) (hj : j<6) :
    ∃ t, Exec h (program j) s t 2800 0 0 ∧ Stable s t ∧
      t.getReg .x18=w ((rootWord b r).getD j 0) := by
  let t:=(init j).next s
  have small : b*3264+r<6528 := by omega
  have bound : 54+(b*3264+r)/8<870 := by omega
  have ptr : s.getReg .x2+(w 8192+signExtend12 (BitVec.ofNat 12 offset))=w (off+offset) := by
    rw [show w 8192+signExtend12 (BitVec.ofNat 12 offset)=w offset by decide,sp,w_add]
  have address : s.getReg .x2+(w 8192+signExtend12 (BitVec.ofNat 12 offset))+
      (s.getReg .x19 &&& signExtend12 (-8))+signExtend12 432=w (off+offset+8*(54+(b*3264+r)/8)) := by
    have eq : w (b*3264+r) &&& signExtend12 (-8) = w (8*((b*3264+r)/8)) := aligned_bank ⟨_,small⟩
    rw [ptr,x,eq,show signExtend12 432=w 432 by decide,w_add,w_add]
    exact congrArg w (by omega)
  have pre : Exec h ((init j).reserve 40) s t 40 0 0 := by
    apply Pack.exec h _ (by decide) _
    · refine ⟨?_,trivial,trivial,trivial,?_,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial⟩
      · repeat' first | exact True.intro | constructor
      · change accessValid (s.getReg .x2+(w 8192+signExtend12 (BitVec.ofNat 12 offset))+
          (s.getReg .x19 &&& signExtend12 (-8))+signExtend12 432) 8 = true
        rw [address]
        exact A156.Sign.access (by have := book.high;omega) (by have := book.al;omega)
    · change (init 0).cost + 2 ≤ 40; decide +kernel
  have st : Stable s t := ⟨rfl,fun _=>rfl⟩
  obtain ⟨arg,v,p9,p8,p6,p7⟩:=initRegs s j
  rw [x,show w 4096+signExtend12 (BitVec.ofNat 12 3264)=w 3264 by decide,
    div (by omega),show (b*3264+r)/3264=b by omega] at arg
  have cnt : rootCount 0 6 15 b = bankSize b := by
    rcases (show b=0 ∨ b=1 by omega) with rfl|rfl
    · exact root_class_sizes.1
    · exact root_class_sizes.2
  have hn : 3264 ≤ bankSize b := by unfold bankSize;split <;> decide
  have hlt := (A156.slotRank_spec hn hr).1
  have rank : t.getReg .x5=w (A156.slotRank (bankSize b) r) := by
    have tab := book.read _ bound
    unfold rd at tab
    rw [address,tab,x] at v
    have eq := unpack_bank ⟨_,small⟩
    dsimp only at eq
    rw [show (b*3264+r)/3264=b by omega,show (b*3264+r)%3264=r by omega] at eq
    exact v.trans eq
  have a : State t (off+offset) (5-j) 0 15 b (A156.slotRank (bankSize b) r) := by
    refine ⟨book.copy st,p9.trans ptr,?_,p6,p7,arg,rank⟩
    rw [Pack.digit (by omega),zero_add] at p8
    exact p8
  obtain ⟨u,v,m,d⟩:=unrank_run h a (n:=6) rfl (by decide) hb
    (hlt.trans (by unfold bankSize;split <;> decide)) hj (by omega)
  refine ⟨u,(pre.pre v).relax (by omega),st.trans m,?_⟩
  simp only [rootWord,Nat.mod_eq_of_lt hb,cnt]
  exact d

theorem valid : ∀ j : Fin 6, Emit.valid (program j.val)=true ∧ (program j.val).length≤125 := by
  decide +kernel


end A156.Sign.RootDigits

