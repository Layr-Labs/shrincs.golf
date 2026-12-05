import ShrincsGolfCandidate.Bgs4.Machine.CodebookHelpers
import ShrincsGolfCandidate.Bgs4.TokData

/-!
# The D180 select table, decoded in place (`SelGen.lean`)

The sign and verify images do not carry the `10,704`-byte select table. Each carries the `1,952`-byte token
stream `tokData` as its data (at `dataBase = 0xfff860 = 2^24 - 1952`) and the 19-instruction decoder
`genCode` at the end of its code; word 0 of `_start` calls the decoder, which writes the table to
`[SEL_BASE, 2^24)` over the tokens it has already read, restores `sp = SEL_BASE` and jumps to `init_tables`.

Token `b = 16 z + o`: `o = 0` adds `16 z` to the running rank; `o > 0` adds `z` and writes `o` consecutive
ranks as halfwords. `tokOK_all` checks the whole stream in the kernel (entries equal `d180SelN`, writes never
reach an unread token, the loop ends exactly after the last token); `gen_spec` is the machine run
(`42,381` instructions, all single-cycle).
-/

namespace ShrincsGolfCandidate.Bgs4.Machine.SelGen

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Codebook
open ShrincsGolfCandidate.Bgs4.Machine.Rv
open ShrincsGolfCandidate.Bgs4.Machine.Base
open ShrincsGolfCandidate.Bgs4.Machine.Images
open ShrincsGolfCandidate.Bgs4.Machine.CodebookHelpers

/-! ### 1. The token stream and its kernel check -/

/-- `tokData` as a little-endian number (byte `i` at bits `[8i, 8i + 8)`). -/
def tokNat : Nat := 0x4142611140f0f0f0323333233081903132242435d2232324152626c2f21071a0f0f032232535f131424111c1717024241012131415161712a21614122212221317157123332131526243415032333310211314151617a5111424112212321221146721243411416233fa30f0f031103132232535e23132332435f460232425e3111314151617961b122212221317772324252221213317f12051711013141525a61e191787213232434343145731424253524313462234113262432317b13132731022232434c31213141516179621223343536113663142525262522245415252626251114461a150f0f0f03233522230f1f0f0f0314252520110b1105190213132333434e2222324342535b342d0f0f0b1f14210525351a012231221105161114142239424241122134171429150435210112223141617a521223311321141526b312311411151614313552281b140f0f05122111131f1313243333453c170710120711241a110115161185242212121122342131129f2507101205111e95161616232365141616162522235423353625232e951811031232424d311321712221217269132424253622247414152716162414852626162912352e261019051d1104132536280333331102223242426d322233324263571605121111225449111211412121213172661212233114111414215572211212131113252432421501121142526621423434243137a3242526162324b41616162523249335362524212a53132a2711221121415253571142343425312ca5161716142a9617171b158516271111056526262c11e14151635711e25121214176121324252626152353142527171d1c571712110556271611064719110d2b0f0f03141334210222223232535e2324152415262b16032333310222213151626b4142314161717b4011061a1b0f0f05144321041422335447170e110c111411212d291114111415218624224112263114223335032244402101214151213179621233211411151611366314242115161432354c1c120f0f081201142718131414223354452517071b12031a21071611311453223212112121142250c6061c12046511071615215121071616241484253524333294120512213152544711122313343241316c45161716132aa61717161414852627111101244436361f191a0519290711032332426e2415141233544b27062e110614213a2107161334532326111416233185240112071206134d2107151981071614158515262524222b810711271107171207123d3107161971071d1451071211055626162a1211d141525356214234362512e3141516171716117107171d145107121106561716110275362a161734031321310141314151635711614151617a5142314252635026012111314151626621e2515245921223343434314573132114111516143231221309271161324141c642241515162328c5161716142a9617161a24952626162912313223132a271192512123114217381516161525a10717161971071e144107121105562715110021f1516356211314151615262d91071711620e1f4206410611055626111101c243434042f32516162716117107171d1c5102110641061106471911026352110e390f041324371103233334491504152101113141516c41b151617a51423142526262240221434b31112131a162671020f1f692b2425345d12171312141211161c106110312343e11213141516a6091f178716244343431457312334535243134641625110416230f05132711032333344817031231425447116141516264461322314163635624081101413141516266211172424344f2122334343431438322334434334147620313243417114061f1762112222334343133a313242526162424a41527161523249334452534212164121222323347114131a1626623d4343137a32425271614217514152716162414852627161a156626162f161703132333301106132332435817031231425447111141415162635612111231112162626645071141111121112121617732222333343241b413132436242343b424253523324c52041a171161423241b954151616142eb61716152a8617171d15651526262812c31323252711f16132673314151617151ea61717171961071e144107121105562714110010f1f2662143342525232ec6171717116107171e14410712110e4716110556192106240131424e1141314151626711b1516172661142311122212222226444011214432711413021f178222223333431459213232436252231621324242115171422365201121132461621411233333021f614151616152ea617171511215107171d15651627101102b31233252712a5242152243111061716112d61071911420e1c410311054627161102d1151321135522131a1e161d910719124300230d320647191103a424253133d41c17171611720e11430e220e39110161ae363f3211314941212061f71070f6f1e15074f1724434343143832424253624223851113031011091f620b0f4f223242426232154631426171614213454261716162414852627101101112061f2562012f24021fb15161716112d61071911420e1c410311054627161102d33334e21e1617161125620a12330126063719110132232515262615920a12330c28063b110223242526261521820f113300230912071b1100e0f

set_option maxRecDepth 100000 in
theorem tokData_eq : tokData = natToBytes tokNat 1952 := by decide +kernel

/-- Token byte `j`. -/
def tokB (j : Nat) : Nat := (tokNat >>> (8 * j)) % 256

/-- Entries written before token `j` (`1953` LE `UInt16` values). -/
def genKNat : Nat := 0x14e814e714e514e414e314e314e314e314e314e114de14db14d814d814d714d714d614d414d014cc14c714c514c214bf14bb14b614b014aa14a814a614a614a514a514a514a514a314a0149b149614951494149214911490148f148e148e148a1486148614841481147d14781472146b146914671461145d145b1459145714551452144b144614451442143f143e143d143b143914361435143514331430142d142d142c142914251420141a1413140e140d1409140514041402140013fe13fc13fb13f713f013ef13eb13e713e613e513e313e013d613d613d613d613d513d513d413d213cf13ca13c513c313c213c013bd13b913b413b013b013ad13a913a413a113a0139d13991394138e138713811376137413721370136e136b1364135d135a13561351134f134e134d134a134313421342134113401340133d13391334132f1329131b1312130b13041303130112ff12fc12f912f612f212eb12ea12e812e612e312e112de12db12d512d312cf12ce12cc12ca12c712c412bd12bc12bb12b912b612b612b412b112ad12a912a612a412a1129d12981292128b128512841282127f127c127912781275126f126e126c126a1268126612641262125d125c125a12581256125412531252124e124d124c124c124c124c124c124a124712451243124312421242124212421241123f123d123b123a123a12391239123812381237123612341231122d1229122712251222121e121a12151210120d120b120b120b120b120a120912071207120512021201120111ff11fc11fa11f911f911f811f711f611f511f311f011ec11e811e411e311e111de11dd11dc11da11d911d911d611d411d411d311d111ce11ca11c411bd11b811b711b511b211b111af11ae11ad11ab11a0119f119c119b119a11991198119711941191118c118a118911881188118811881187118511841183118211811180117e117b11781174117111701170116f116e116e116d116b116a11691169116811671166115e115c115a115911581157115511521150114d114c1143114111411140113f113f113e113d1134113311321131112f112d112711261125112411231121111f111d1118111611131110110e110c110a1101110010ff10ff10fe10fb10f710f310f010ef10ed10e610e410e210e010d910d310d210d010ce10cc10c910c710c510be10bd10bc10ba10b910b810b610b510ad10ab10a910a810a610a510a210a0109e109d109c109c109b109a109a10991097109410921092108f108c108b108b108910861082107e1078107510731070106d10691063105e105d105d105c105b105a10581053104f104e104d104c1048104610441042103f1038103210311030102e102b102a1029102810271025102010191017101610151014101310121010100e100b1007100610061005100410000ffb0ff50ff30fef0fec0fe90fe70fe40fe10fd70fd50fd30fd10fd00fce0fcc0fc10fc00fbf0fbe0fbc0fba0fb80faf0fac0fa90fa70fa50fa30fa10f9c0f9b0f990f970f960f940f930f910f8d0f880f830f7e0f7d0f790f760f730f710f6e0f6c0f620f610f600f5f0f5e0f5c0f530f520f510f500f4f0f470f460f440f430f420f420f3c0f3a0f380f360f350f270f230f1e0f180f130f120f040eff0efd0efb0ef70ef00eef0eee0eec0eea0ee80ee60ee50ee30ede0edd0edb0ed90ed80ed70ed60ed10ed00ecf0ece0ece0ec90ec70ec60ec50ec50ec10ec00ebf0ebf0ebd0ebd0ebd0ebd0ebc0ebb0eb80eb60eb60eb40eb20eaf0eac0ea70ea20ea00e9e0e9d0e9b0e9a0e980e960e950e950e930e900e8d0e8d0e8b0e890e860e810e7b0e750e710e6d0e6a0e660e600e590e520e4e0e4d0e4d0e4c0e4b0e4b0e4b0e4b0e4a0e460e440e440e430e410e3e0e390e350e340e340e330e330e320e310e300e2e0e2c0e2a0e290e280e270e260e250e230e1b0e190e170e130e120e100e0d0e0c0e0a0e070e040e040e020dfe0dfa0df80df80df60df20ded0deb0de80de10ddb0dda0dd70dd50dd40dd30dd20dd10dd00dcd0dc70dc60dc40dc20dc10dc00dbf0dbc0db90db50db40db30db30db30db30db20db20db10daf0dae0dad0dac0dab0da90da60da10d9d0d9b0d9a0d9a0d990d980d980d970d950d950d940d930d900d8f0d8a0d880d850d840d830d810d7f0d7e0d7c0d770d6b0d6b0d6a0d690d690d630d620d620d610d600d5e0d590d570d570d560d550d530d520d4a0d480d450d430d400d3d0d340d330d330d320d300d2d0d280d230d1f0d1e0d1d0d1b0d1a0d170d140d100d0d0d070d030d020d010d000cff0cfd0cf30cf20cf10cf00cef0cee0ce60ce40ce20ce10ce00ce00cde0cda0cd70cd40cd30cd20cd10cd10cd00cce0cce0ccd0ccd0ccb0cc80cc40cbe0cbc0cbb0cba0cb90cb60cb10cad0cab0cab0ca90ca80ca80ca70ca50ca20ca00ca00c9f0c9e0c9b0c960c940c920c910c900c8f0c8d0c8a0c820c800c800c7f0c7f0c7e0c7e0c7d0c790c770c770c760c750c6d0c6d0c6c0c6b0c6a0c620c610c5f0c5d0c5b0c590c570c4f0c4f0c4e0c4c0c4b0c4b0c4a0c490c490c480c450c420c420c410c400c390c390c380c370c320c320c310c300c300c2b0c290c280c260c250c240c170c130c0e0c090c040c020bfe0bfb0bf80bf60bf50be70be60be50be40be30be20be10be00bd90bd90bd80bd70bd60bd10bd10bd00bcf0bcf0bca0bc90bc80bc70bc70bc00bbd0bbb0bba0bb90bb60bb60bb50bb30bb00bb00bac0ba90ba50ba00b9a0b950b940b8e0b8a0b850b7f0b780b730b6f0b6c0b680b630b5d0b580b560b560b540b530b500b4c0b470b410b3b0b390b2b0b260b210b1d0b140b130b110b0e0b0b0b080b050b010afa0af90af70af60af50af40af30af20aef0aec0aea0ae90ae90ae70ae60ae00add0ad90ad50ac90ac50ac30ac20ac10ac00abe0abc0ab00aaf0aae0aad0aac0aaa0aa10aa00a9f0a9e0a9c0a930a910a8f0a8e0a8c0a8b0a880a850a830a820a800a7e0a7d0a740a6f0a6d0a6b0a6a0a660a650a620a610a600a5f0a5e0a5c0a520a520a510a500a4f0a480a480a470a460a420a420a410a400a400a3b0a390a380a370a370a350a260a210a1b0a160a140a130a120a110a100a0f0a0d0a0b0a020a020a010a0009fa09fa09f909f509f509f109f109f009f009eb09e909e809e709e709db09d709d309cf09cb09bc09ba09b909b809b609b509b409ad09ad09ac09ab09aa09a509a509a409a409a009a0099f099f099b099a099909990993098e098d098d098a098a098a098909870984098309830981097e097b0977097609760975097309730972096f096b09660960095c0951094c0946093f093a09360933092f092a0924091e091c091c091a09160912090f090e090c090908ff08f908f308f208f008e108d208c908be08ba08b508b108a408a2089b0898089608920890088f0889087d087d087c087c087b0878087508740872086f086b08660860085a08510842083b0834082e082a082708240821081d081608150812080e080b08090806080307fd07fc07fa07f907f907f807f607f607f607f507f307f207f207f007ed07ea07e607e507e507e407e107dd07d807d407d307cd07c907c407be07b807b407b307b107ae07aa07a4079e079907970797079607960792078f078b07860780077a077807770770076c07680764075507540752074f074c074907460742073a073807350731072e072b07270723071d071d071c071a0717071607150711070b06fc06f506f306f206f006ee06eb06e806e506e206d806d706d506d306d106d006ce06cc06c206c106bf06be06bd06bb06b906b006ad06a906a706a406a206a0069a06990698069606930690068c068b06870684067a0674066e066c065f065c06590656064c064a06480646064506440642063b063a063906370636063506330632062a06280626062506240623061d061b061a0618061706160616061506130610060d060c060c060b06090606060205fd05fc05fc05fb05f805f405ef05eb05ea05e905e505e105dc05d605d005cb05ca05c905c805c505c405c205bc05b605b005ac05ac05ab05a705a605a505a305a205a0059e05980591058e058c058a058705840581057d057205710570056e056b0569056705630558055605540551054f054c054805430543054205410540053a05360533052f0524051f051e051d051c051b0519050e050d050c050b05090501050004ff04fe04fd04f704f604f404f204f004ef04e304e204e004de04dc04db04cc04c604c304bd04ba04b904b804b704b604b504b404aa04a904a804a704a604a004a0049f049e049a049a049904980498049304910490048f048f048e047f0470046a046804640461045f045d045b0459044d044c044b044a044904430443044204410440043c043c043b043a043a0436043504340434042f042e042c042c042a042a04270423041f041e041a04170413040e04080402040103f603f103eb03e403de03dd03d903d603d503d303d103cf03cd03cb03c503c103c103c003bf03bb03b903b803b403b103af03a003990397039503930390038d038a0386037d037c037a0378037503730371036e036803670365036303610360035f035e035c03590354035403530352034f034b034a0348034403430340033d033a03380329032803270326032503240322031803170316031503140312030d030d030c030b030a030403030301030002ff02ff02f402f302f002ee02ec02eb02e102df02dd02d802d602d302d202d202d102d002cf02cd02c702c702c602c502c102c102c002bc02bc02bb02bb02b702b502b402b302b302a602a502a402a202a1029c029a02990298029702960295028c028c028b028a028602860284028402810281027d027c027b027b0271026f026d026a0267025a02590258025702560255024e024e024d0249024902470247024402430243023d02330230022d022a022902260222021e021c021a02140205020401fd01ee01df01d101cc01c501b601af01ab01a801a501a2019e0196019401920190018d018b0189018601810180017d017a017a017901700161015f015401450136013401320130012e012c012a0125011f011e011c011b011a011901170114010f010d010c010b010a0108010700ff00fd00fb00fa00f900f900f800f600f000e100dc00da00d900ca00c600c400b500b400b300b200b100b000ae00a800a800a700a600a200a200a1009d009d009c009c009800960095009400940087008400810073007200710070006f006e006c0066006600650062006200600060005d005c005b005b00580056005400530051004f004e00450045004400410041003f003f003c003b003b003900370035003300310030002e0026002600250022002200200020001f001f001e001d001d000f0000
/-- Rank `t1` before token `j` (`1953` LE `UInt16` values). -/
def genRNat : Nat := 0x661e66196613660c660a65ca64da63ea62fa62f562ef62e962e462b462ab621b62176212620c620661fe61ef61ea61e561df61d961d161c961bb61aa619a619260f260025f125f0d5f085f015ef95ee95ee55edf5eda5ed85ecb5ec35e535e4d5e475e375e345e305e2b5e255e1e5e165e135e075e005dfb5df85df45df15ded5de95de15ddb5dd35dce5dc85dc55dc15dba5db25dab5da65d565d515d4b5d455d355d325d2e5d295d235d1c5d145d055d035cfe5cf85cf65cf25cef5cea5ce75ce45cdf5cd25ccf5cc95cc25cc05cbb5cb35cad5c945c645b745a845a805a705a6c5a675a625a5b5a535a435a3f5a3a5a345a2e5a265a1359b359ae59a859a15990598e598a5985597f59785970596159555952594e594b59475943593b592d59285922591b591759145911590b590358f358d358cd58c558b558b158ac58a6589f588f58805876586e585f585c58575852584b5844583d5838582c58285822581c5814580d5806580257f857f457ed57eb57e657de57d757d257ca57be57ba57b557ab579b57975792578c578557765773576f576a5764575d575557465743573f57395732572a5723571f5713570f5709570256fb56f356ec56e856df56da56d356cc56c456bc56b656b456ac56a5569a564a555a546a537a5375536f53685364533453245234514450545050504a5043503c503b502b501f500f50094f794f764f724f6d4f674f604f594f494f454f404f3a4f334f2c4f244f164f104e404d504c604c544c444c3e4c2e4c274c1f4c194b794b764b714b6e4b6b4b5b4b554b4e4b4c4b474b414b3c4b2f4b294b234b214b1d4b194b144b0c4b064afc4aac4aa54a9e4a8e4a8c4a884a834a7e4a774a6f4a604a5d4a594a534a514a4c4a4a4a454a3e4a2d4a294a244a224a1d4a1b4a154a0e4a074a0349f949f549ec49e049a048b047c047ba47b647b447b247ae479e479a4795478e478847814779476c46fc46f446f346d346cb46c846c346b846a846a646a046994690468946834680467d467a46774672466c46684666465b464a45fa45f245f145d145cb45c945b245ac45a5459e4596459145884582457d4576456f45674560455c4554454e4548454045384531452c4515450f450644f644f244ed44e744e144d144cf44ca44c244bf44bb44b844b044a8449e44994493448d4485447d4479446e44694464445d4455444e444644414435442e4426441f4417440d4408440143f143ea43e943594353434543354330432b4323431b429b4295428f428b427b42774272426c4266425e424e424a4245423f423942314229422141c141bb41b841b641b341ac41a4419a419841954190418d418a41874183417b4173416c41694165415f415d415841564151414b41454139413541334130412d412941274122411b4114410e410b40bb40b940b640b140aa40a2409a4095409040894083407c407840674062405c4055404e404640414032402d4026401f40174010400b3ffe3ff83ff03fe83fe13fdb3fd83fc93fc53fc03fb43fac3fa93fa63fa33f9e3f983f913f893f813f7c3f773f703f6a3f623f5f3f493f433f3c3f343f2d3f273f143f0d3f053efd3ef13ee43ede3ed63ece3ecc3ebc3eb13eaa3ea23e9a3e8d3e7e3e793e733e6c3e643e5c3e4d3e463e433e403e3b3e333e2c3e293e243e1e3e173e0f3e083e013df93df53def3de83de03dd83dca3db93db13da93da63d963d8c3d843d7c3d753d653d5b3d533d493d393d2a3c7a3b8a3a9a3a963a913a8b3a853a753a713a6d3a683a633a5c3a543a443a3f3a3a3a333a2e3a273a1f3a1339b339ae39a839a23992398e398a39863980397939713962395d39583953394c3944393c392d392c391c3915390a385a376a367a3674366c366736573652364c3647363f3637362f35bf35b035a035933591358c358935863577356d356b35663564355f3558354f35473541353b35393535352c352a3524351f351934c934c434be34b634b434a434a1349c34963493348f3487347834753470346b346934643462345c3455345134453441343b34353433342d3426341f341a3411340433f733d732e731f731ee31ce31cc31c631be31b531b131ac31a631a131993191318a31843114310c310030e030dc30d030c030b830b130ad30ab30a2309d309830953092308f308c308a3084307d30713011300a2ffd2fdd2fd32fcd2fbd2fb52fae2fa72fa12f9e2f8e2f862f7f2f772f722f662f602f582f512f4a2f442f392f342f142f0e2f0a2f062f002ef92ef12ee92ee72ee32edf2ed92ed22ecc2ec82ec12eb12eab2ea42e9c2e952e902e7c2e752e6d2e652e5e2e592e4d2e462e3e2e362e342e242e212e192e122e092e022df22de82d482d422d372ca72c9f2c8f2c8a2c842c7e2c762c662c612c5b2c562c512c492c412c342bc42bbc2bad2b9d2b962b902b8c2b802b702b682b612b5b2b522b4d2b482b412b3f2b3a2b322b2c2b232b1c2adc2ada2aba2ab22a922a8b2a842a752a652a5d2a572a462a362a2e2a272a222a152a0f2a082a0029f929f329ef29dc29cc29c429c129b929a929a1299929792971296c295c294c2944293d292d291d2915290728fe28ee28e628e328d328c928c128ba28b228a728a428962891288b2884287c2874286f286a2863285b285528452841283c2836282f2827281f28182810280027f827f027e227d927c927c127be27ae27a3279c2794278d277d2774276c27642759275227482708270426ff26fb26eb26e626e226dd26d726d026c826c026b926b426ae26a7269f2690268b26862681267a2672266a266826082605260325ff25fa25f425ed25e525dd25ce25c725c125bb25ad25aa25a625a025992592258b2586257a25762571256f256a25682562255b2554254f254c25492519250e250624ff24fb24f524f024e324d924d524d024ca24c424bc24b724a3249d2496248e24872481246e2467245f2458244c243f243824302429242124172412240e240a2406240123f523ed23e323dc23d923d623d223cd23ca23c023b723b123aa23a3239c238d237d2375236d236623562346233e232f23272317230f230c22fc22f222ea22e222dc22cc22ca22ba22b422ad22a5229d229b22972292228c2285227e2276226022502248224022392219220a21f721d721cd21bd21b621a6219c2194218d218b217b216e21682161215a215621452140213a2133212b2123211c2114210420fc20f420e620d520c520c220b220a82098209120812077206f20652055204d20452042203220211f911ea11e9c1e971e901e881e781e731e6d1e671e5f1e551e051e001df91de91de71de31dde1dd81dd11dc11db51daf1da81da01d911d8c1d871d821d7b1d731d6b1d671d271d231d1e1d171d091d071d041d001cf51cee1ce61cde1cdc1ccd1cbd1cae1ca11c9b1c941c8d1c7b1c781c701c6c1c691c641c611c5f1c581c4b1c3b1c341c241c201c1b1c141c051c021bfe1bf91bf31bec1bdc1bd31bc31bbb1bac1ba51b9f1b981b911b8a1b851b791b751b701b691b611b5a1b531b4f1b451b401b381b321b221b1d1b151ae519f519ef19ea19e219d219cd19c719c119b919b01940193c19371932192b1923191b1914190f1909190218fa18f218eb18e618e118dc18d518cc18c418bc187c18731863185e185a1855184f1848184018381836182e18281822181b18081805180117fb17f417ed17e617e117d617d117cc17c517be17b717b017ab179e177e177a1775176e17691761175c17561746173e173617341730172c1726171f171817141707170316fe16f816f116ea16e216dc16ce16c916c216ba16b316ac16a7169a1694168c1685167d16771674166d166816651661165c1657165016481643163f1634162d1625161d160d160615ff15fb15ea15e515df15d815d015c915c315bb15b515b015a915a1159a1592158d1581157a1572156a15631558154d1545153e15361526151f14af14ab14a614a0149a149914891482147d147714711469146013f013ec13e713e213db13d313cb13c913c413bf13b913b213aa13a2139b139813961391138f138c1385137d1375136b131b1313130e130c130a13071305130212ff12f812f012e612e212de12d812d212cb12c512b912b412b012ab12a4129c1296128f1281127b1275126d12661260125a12491229122412191211120a1205120011fa11ee11e011db11d511ce11c711c111a811a111991192118b11791172116a1162115411491143113c1134112c112311151111110c1107110010f810e810e110dd10d510cb10c710c210bc10b510ad10a7108f1088108010781070106110511049103a10321022101a101710070ffd0ff50fed0fe80fd80fd70fc80fb80fb00fa80fa30f9d0f970f900f890f840f6a0f630f5b0f530f4b0f440f340f2c0f240f150f0d0efd0ef50ef20ee20ed00ec80ec10eb10ea70ea00e950e850e7d0e3d0e390e340e2e0e1f0e1a0e160e110e0b0e040dfc0df40de80de20ddb0dd30dcb0dc40dbf0dba0db80db50db10dae0daa0da60d9e0d960d560d540d510d490d440d3c0d370d330d310d210d190d0f0d0b0d070d010cfb0cf40cef0ce10cde0cd90cd40ccd0cc50cbe0cb90cb20caf0caa0ca40c9e0c9c0c960c8e0c880c830c780c580c560c530c4f0c490c420c3a0c350c330c2e0c280c220c200c100c090c040bfe0bf70bf00be90bd10bca0bc20bba0bb40bb10bab0b9b0b930b8b0b7d0b720b6c0b640b5c0b5b0b4b0b3e0b3a0b350b300b290b210b150b0e0b080b020afe0af70af50ae50ade0ad60acf0acc0ab90aa90aa10a970a920a720a630a530a430a3f0a2f0a260a1e0a160a0f09ff09f009ee09e809e309e109d909d209cf09cb09c009b109aa09940984097c0972096c093c093a090a08fa08da08d008c808be08ae08a1089b0895088d0889087908740867085f08570850084808280819081407e407d407b407a307990789078207770766075d074b07480744073f0732072f072c07260716070e070706f806e306d406ce06c706b406ac06a6069f06980691068c0681067c0676067006680660065a0655064806460642063f062f062d06240614060c060105f205df05db05d605d005ca05c205bd05b705ad05a905a3059c0594058d05870583057a0574056d0565055e055605510545053e0536052e052d051d051b05180512050204fb04f304f204e104db04d904c904bd04b704b004a804a1049e048b047b04730469046404440435042504150411040103f803f003e803e103d103c203bc03b603a403a10392038b0383037c0379036e034e0343033e030e030b02ab02a2029a02900280027c02780273026d0266025e025702490229021e021901e901db015b0152014601360132012d0127012001180111010a010100e100d100cd009d009b006b006100410039002d001d000f0000

def gK (j : Nat) : Nat := (genKNat >>> (16 * j)) % 2 ^ 16
def gR (j : Nat) : Nat := (genRNat >>> (16 * j)) % 2 ^ 16

/-- The `o` entries of an emitting token are the select-table entries `k, …, k + o - 1`. -/
def entOK (k r z o : Nat) : Bool := (List.range o).all fun m => r + z + m == d180SelN (k + m)

/-- Local check of token `j`: state update, entry values, no overrun of unread tokens, loop exit. -/
def tokOK (j : Nat) : Bool :=
  if j < 1952 then
    if tokB j % 16 = 0 then
      (gK (j + 1) == gK j) && (gR (j + 1) == gR j + 16 * (tokB j / 16)) && decide (j + 1 < 1952)
    else
      (gK (j + 1) == gK j + tokB j % 16) && (gR (j + 1) == gR j + tokB j / 16 + tokB j % 16) &&
      entOK (gK j) (gR j) (tokB j / 16) (tokB j % 16) &&
      decide (2 * (gK j + tokB j % 16) ≤ 8753 + j) &&
      (if j + 1 < 1952 then (2 * (gK j + tokB j % 16) != 8753 + j)
       else (2 * (gK j + tokB j % 16) == 10704))
  else true

theorem tokOK_all : allBelow tokOK 0 11 = true := by decide +kernel

theorem gK_zero : gK 0 = 0 := by decide +kernel
theorem gR_zero : gR 0 = 0 := by decide +kernel

/-! ### 2. What the kernel check says about one token -/

theorem tokOK_of {j : Nat} (hj : j < 1952) : tokOK j = true := by
  have h := allBelow_spec tokOK 11 0 tokOK_all j (Nat.lt_of_lt_of_le hj (by decide))
  rwa [Nat.zero_add] at h

theorem tokB_lt (j : Nat) : tokB j < 256 := Nat.mod_lt _ (by decide)

theorem tok_skip {j : Nat} (hj : j < 1952) (h0 : tokB j % 16 = 0) :
    gK (j + 1) = gK j ∧ gR (j + 1) = gR j + 16 * (tokB j / 16) ∧ j + 1 < 1952 := by
  have h := tokOK_of hj
  unfold tokOK at h
  rw [if_pos hj, if_pos h0] at h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

theorem tok_emit {j : Nat} (hj : j < 1952) (h0 : tokB j % 16 ≠ 0) :
    gK (j + 1) = gK j + tokB j % 16 ∧ gR (j + 1) = gR j + tokB j / 16 + tokB j % 16 ∧
    (∀ m < tokB j % 16, gR j + tokB j / 16 + m = d180SelN (gK j + m)) ∧
    2 * (gK j + tokB j % 16) ≤ 8753 + j ∧
    (j + 1 < 1952 → 2 * (gK j + tokB j % 16) ≠ 8753 + j) ∧
    (¬ j + 1 < 1952 → 2 * (gK j + tokB j % 16) = 10704) := by
  have h := tokOK_of hj
  unfold tokOK at h
  rw [if_pos hj, if_neg h0] at h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  refine ⟨h1, h2, fun m hm => ?_, h4, fun hlt => ?_, fun hlt => ?_⟩
  · unfold entOK at h3
    rw [List.all_eq_true] at h3
    exact beq_iff_eq.mp (h3 m (List.mem_range.mpr hm))
  · rw [if_pos hlt] at h5; exact bne_iff_ne.mp h5
  · rw [if_neg hlt] at h5; exact beq_iff_eq.mp h5

/-! ### 3. The decoder and its single steps -/

/-- The decoder, words `0..17`; word `18` is `j init_tables` (`jw`, image specific).
```
        lui  t0, 0xffd        ; addi t0, t0, 0x630     t0 = 0xffd630 (write pointer)
LOOP:   lbu  t2, 0(sp)        ; addi sp, sp, 1         sp = read pointer (starts at dataBase)
        srli t3, t2, 4        ; andi t2, t2, 15        b = 16 z + o
        bnez t2, EMIT         ; slli t3, t3, 4         o = 0: t1 += 16 z
EMIT:   add  t1, t1, t3       ; beqz t2, LOOP          o > 0: t1 += z
INNER:  sh   t1, 0(t0)        ; addi t0, t0, 2         then write t1, t1 + 1, …, o times
        addi t1, t1, 1        ; addi t2, t2, -1
        bnez t2, INNER        ; bne  t0, sp, LOOP      stop when the writes reach the reads
        lui  sp, 0xffd        ; addi sp, sp, 0x630     sp = SEL_BASE
        j    init_tables
```
-/
theorem genCode_length (jw : BitVec 32) : (genCode jw).length = 19 := rfl

/-- First byte of the token stream (`dataBase` of an image with `1,952` data bytes). -/
def DB_N : Nat := 16775264

theorem se0 : signExtend12 0#12 = 0#64 := by decide
theorem se1 : signExtend12 1#12 = 1#64 := by decide
theorem se2 : signExtend12 2#12 = 2#64 := by decide
theorem se15 : signExtend12 15#12 = 15#64 := by decide
theorem seM1 : signExtend12 0xfff#12 = 0xffffffffffffffff#64 := by decide
theorem sh4 : (BitVec.zeroExtend 64 (4#6 : BitVec 6)).toNat % 64 = 4 := by decide
theorem lui_sel : luiVal 0xffd#20 + 0 + signExtend12 0x630#12 = BitVec.ofNat 64 SEL_LO := by decide

theorem pc_next (G : Word) (n : Nat) :
    G + BitVec.ofNat 64 (4 * n) + 4 = G + BitVec.ofNat 64 (4 * (n + 1)) := by
  rw [BitVec.add_assoc, show (4 : Word) = BitVec.ofNat 64 4 from rfl, bv_ofNat_add,
    show 4 * n + 4 = 4 * (n + 1) by omega]

theorem pc_next' (G : Word) (n : Nat) :
    G + BitVec.ofNat 64 (4 * n) + 4#64 = G + BitVec.ofNat 64 (4 * (n + 1)) := pc_next G n

theorem pc_off (G : Word) (n m : Nat) (off : Word)
    (h : BitVec.ofNat 64 (4 * n) + off = BitVec.ofNat 64 (4 * m)) :
    G + BitVec.ofNat 64 (4 * n) + off = G + BitVec.ofNat 64 (4 * m) := by
  rw [BitVec.add_assoc, h]

theorem ofNat_inj {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (h : BitVec.ofNat 64 a = BitVec.ofNat 64 b) : a = b := by
  have := congrArg BitVec.toNat h
  rwa [bv_ofNat_toNat_of_lt ha, bv_ofNat_toNat_of_lt hb] at this

theorem bv_and15 {b : Nat} (hb : b < 2 ^ 64) :
    BitVec.ofNat 64 b &&& 15#64 = BitVec.ofNat 64 (b % 16) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, bv_ofNat_toNat_of_lt hb, show (15#64 : Word).toNat = 2 ^ 4 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, bv_ofNat_toNat_of_lt (by omega)]

theorem getByte_of_mem {s t : MachineState} (h : ∀ a, t.getMem a = s.getMem a) (b : Word) :
    t.getByte b = s.getByte b := by
  unfold MachineState.getByte; rw [h]

theorem getHalfword_of_mem {s t : MachineState} (h : ∀ a, t.getMem a = s.getMem a) (b : Word) :
    t.getHalfword b = s.getHalfword b := by
  unfold MachineState.getHalfword; rw [h]

theorem getReg_setHalfword (s : MachineState) (a : Word) (v : BitVec 16) (r : Reg) :
    (s.setHalfword a v).getReg r = s.getReg r := by
  cases r <;> rfl

/-- A halfword store leaves every byte outside its two bytes alone. -/
theorem getByte_setHalfword_ne (s : MachineState) (A b : Word) (h : BitVec 16)
    (hA : A.toNat % 2 = 0) (hne : b.toNat < A.toNat ∨ A.toNat + 2 ≤ b.toNat) :
    (s.setHalfword A h).getByte b = s.getByte b := by
  simp only [MachineState.getByte, MachineState.setHalfword]
  by_cases hal : alignToDword b = alignToDword A
  · rw [hal, MachineState.getMem_setMem_eq]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [extractByte_getLsbD, extractByte_getLsbD]
    have hbo := byteOffset_lt_8 b
    have hpos : byteOffset A / 2 < 4 := by have := byteOffset_lt_8 A; omega
    rw [replaceHalfword_getLsbD _ _ _ hpos _ (by omega)]
    have h1 := alignToDword_add_byteOffset A
    have h2 := alignToDword_add_byteOffset b
    rw [hal] at h2
    have hb2 : byteOffset A % 2 = 0 := by rw [byteOffset_eq]; omega
    have hnot : ¬ (byteOffset A / 2 * 16 ≤ byteOffset b * 8 + i ∧
        byteOffset b * 8 + i < byteOffset A / 2 * 16 + 16) := by omega
    rw [if_neg hnot]
  · rw [MachineState.getMem_setMem_ne hal]

section Steps
variable {img : Image} {G : Word} {jw : BitVec 32}

theorem fetchI (hc : CodeAt img G (genCode jw)) (idx : Nat) (w : BitVec 32)
    (hw : (genCode jw)[idx]? = some w) (i : Instruction) (hd : decodeInstruction w = some i)
    (s : MachineState) (hpc : s.pc = G + BitVec.ofNat 64 (4 * idx)) : fetch img s = some i := by
  rw [CodeAt.fetch_at hc idx w hw s hpc, hd]

theorem steps_alu {s : MachineState} {i : Instruction} {rd : Reg} {op : BinOp} {a b : Src}
    (hf : fetch img s = some i) (hm : classify i = some (.alu rd op a b))
    (hcy : instructionCycles i = 1) :
    Steps img s 1 1 ((s.setReg rd (op.eval (a.eval s) (b.eval s))).setPC (s.pc + 4)) :=
  Steps.of_eq (Steps.step hf (classify_sound hm s) (Steps.refl _)) rfl (by rw [hcy])

theorem steps_br {s : MachineState} {i : Instruction} {op : CmpOp} {r1 r2 : Reg} {off : Word}
    (hf : fetch img s = some i) (hm : classify i = some (.branch op r1 r2 off))
    (hcy : instructionCycles i = 1) :
    Steps img s 1 1
      (s.setPC (if op.eval (s.getReg r1) (s.getReg r2) then s.pc + off else s.pc + 4)) :=
  Steps.of_eq (Steps.step hf (classify_sound hm s) (Steps.refl _)) rfl (by rw [hcy])

theorem steps_j0 {s : MachineState} {off : BitVec 21}
    (hf : fetch img s = some (.base (.JAL .x0 off))) :
    Steps img s 1 1 (s.setPC (s.pc + signExtend21 off)) :=
  Steps.of_eq (Steps.step hf (classify_sound (m := .jal .x0 (signExtend21 off)) rfl s)
    (Steps.refl _)) rfl rfl

/-- `t` is `s` with `rd ← v` and `pc ← p`; memory and the other registers unchanged. -/
structure AluPost (s : MachineState) (rd : Reg) (v p : Word) (t : MachineState) : Prop where
  pc : t.pc = p
  mem : ∀ a, t.getMem a = s.getMem a
  val : t.getReg rd = v
  oth : ∀ r, r ≠ rd → t.getReg r = s.getReg r

theorem AluPost.mk' (s : MachineState) {rd : Reg} (hrd : rd ≠ .x0) (v p : Word) :
    AluPost s rd v p ((s.setReg rd v).setPC p) :=
  ⟨rfl, fun a => by simp, by rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq hrd],
    fun r hr => by rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hr)]⟩

theorem w0 (hc : CodeAt img G (genCode jw)) (s : MachineState)
    (hpc : s.pc = G + BitVec.ofNat 64 (4 * 0)) :
    ∃ t, Steps img s 1 1 t ∧ AluPost s .x5 (luiVal 0xffd#20 + 0) (G + BitVec.ofNat 64 (4 * 1)) t := by
  have h := steps_alu (fetchI hc 0 _ rfl (.base (.LUI .x5 0xffd#20)) rfl s hpc) rfl rfl
  rw [hpc, pc_next] at h
  exact ⟨_, h, AluPost.mk' s (by decide) _ _⟩

theorem w1 (hc : CodeAt img G (genCode jw)) (s : MachineState)
    (hpc : s.pc = G + BitVec.ofNat 64 (4 * 1)) :
    ∃ t, Steps img s 1 1 t ∧
      AluPost s .x5 (s.getReg .x5 + signExtend12 0x630#12) (G + BitVec.ofNat 64 (4 * 2)) t := by
  have h := steps_alu (fetchI hc 1 _ rfl (.base (.ADDI .x5 .x5 0x630#12)) rfl s hpc) rfl rfl
  rw [hpc, pc_next] at h
  exact ⟨_, h, AluPost.mk' s (by decide) _ _⟩

theorem w2 (hc : CodeAt img G (genCode jw)) (s : MachineState)
    (hpc : s.pc = G + BitVec.ofNat 64 (4 * 2))
    (hv : accessValid (s.getReg .x2 + signExtend12 0#12) 1 = true) :
    ∃ t, Steps img s 1 1 t ∧ AluPost s .x7
      ((s.getByte (s.getReg .x2 + signExtend12 0#12)).zeroExtend 64) (G + BitVec.ofNat 64 (4 * 3)) t := by
  have h := Steps.of_lbu (fetchI hc 2 _ rfl (.base (.LBU .x7 .x2 0#12)) rfl s hpc) hv
  rw [hpc, pc_next'] at h
  exact ⟨_, h, AluPost.mk' s (by decide) _ _⟩

theorem w3 (hc : CodeAt img G (genCode jw)) (s : MachineState)
    (hpc : s.pc = G + BitVec.ofNat 64 (4 * 3)) :
    ∃ t, Steps img s 1 1 t ∧
      AluPost s .x2 (s.getReg .x2 + signExtend12 1#12) (G + BitVec.ofNat 64 (4 * 4)) t := by
  have h := steps_alu (fetchI hc 3 _ rfl (.base (.ADDI .x2 .x2 1#12)) rfl s hpc) rfl rfl
  rw [hpc, pc_next] at h
  exact ⟨_, h, AluPost.mk' s (by decide) _ _⟩

theorem w4 (hc : CodeAt img G (genCode jw)) (s : MachineState)
    (hpc : s.pc = G + BitVec.ofNat 64 (4 * 4)) :
    ∃ t, Steps img s 1 1 t ∧ AluPost s .x28
      (s.getReg .x7 >>> ((BitVec.zeroExtend 64 (4#6 : BitVec 6)).toNat % 64))
      (G + BitVec.ofNat 64 (4 * 5)) t := by
  have h := steps_alu (fetchI hc 4 _ rfl (.base (.SRLI .x28 .x7 4#6)) rfl s hpc) rfl rfl
  rw [hpc, pc_next] at h
  exact ⟨_, h, AluPost.mk' s (by decide) _ _⟩

theorem w5 (hc : CodeAt img G (genCode jw)) (s : MachineState)
    (hpc : s.pc = G + BitVec.ofNat 64 (4 * 5)) :
    ∃ t, Steps img s 1 1 t ∧
      AluPost s .x7 (s.getReg .x7 &&& signExtend12 15#12) (G + BitVec.ofNat 64 (4 * 6)) t := by
  have h := steps_alu (fetchI hc 5 _ rfl (.base (.ANDI .x7 .x7 15#12)) rfl s hpc) rfl rfl
  rw [hpc, pc_next] at h
  exact ⟨_, h, AluPost.mk' s (by decide) _ _⟩

theorem w6_ne (hc : CodeAt img G (genCode jw)) (s : MachineState)
    (hpc : s.pc = G + BitVec.ofNat 64 (4 * 6)) (h7 : s.getReg .x7 ≠ 0#64) :
    Steps img s 1 1 (s.setPC (G + BitVec.ofNat 64 (4 * 8))) := by
  have h := steps_br (fetchI hc 6 _ rfl (.base (.BNE .x7 .x0 8#13)) rfl s hpc) rfl rfl
  have hcond : CmpOp.ne.eval (s.getReg .x7) (s.getReg .x0) = true := by
    show (s.getReg .x7 != 0#64) = true
    exact bne_iff_ne.mpr h7
  rw [if_pos hcond, hpc, pc_off G 6 8 (signExtend13 8#13) (by decide)] at h
  exact h

theorem w6_eq (hc : CodeAt img G (genCode jw)) (s : MachineState)
    (hpc : s.pc = G + BitVec.ofNat 64 (4 * 6)) (h7 : s.getReg .x7 = 0#64) :
    Steps img s 1 1 (s.setPC (G + BitVec.ofNat 64 (4 * 7))) := by
  have h := steps_br (fetchI hc 6 _ rfl (.base (.BNE .x7 .x0 8#13)) rfl s hpc) rfl rfl
  have hcond : ¬ (CmpOp.ne.eval (s.getReg .x7) (s.getReg .x0) = true) := by
    show ¬ ((s.getReg .x7 != 0#64) = true)
    rw [h7]; decide
  rw [if_neg hcond, hpc, pc_next] at h
  exact h

theorem w7 (hc : CodeAt img G (genCode jw)) (s : MachineState)
    (hpc : s.pc = G + BitVec.ofNat 64 (4 * 7)) :
    ∃ t, Steps img s 1 1 t ∧ AluPost s .x28
      (s.getReg .x28 <<< ((BitVec.zeroExtend 64 (4#6 : BitVec 6)).toNat % 64))
      (G + BitVec.ofNat 64 (4 * 8)) t := by
  have h := steps_alu (fetchI hc 7 _ rfl (.base (.SLLI .x28 .x28 4#6)) rfl s hpc) rfl rfl
  rw [hpc, pc_next] at h
  exact ⟨_, h, AluPost.mk' s (by decide) _ _⟩

theorem w8 (hc : CodeAt img G (genCode jw)) (s : MachineState)
    (hpc : s.pc = G + BitVec.ofNat 64 (4 * 8)) :
    ∃ t, Steps img s 1 1 t ∧
      AluPost s .x6 (s.getReg .x6 + s.getReg .x28) (G + BitVec.ofNat 64 (4 * 9)) t := by
  have h := steps_alu (fetchI hc 8 _ rfl (.base (.ADD .x6 .x6 .x28)) rfl s hpc) rfl rfl
  rw [hpc, pc_next] at h
  exact ⟨_, h, AluPost.mk' s (by decide) _ _⟩

theorem w9_eq (hc : CodeAt img G (genCode jw)) (s : MachineState)
    (hpc : s.pc = G + BitVec.ofNat 64 (4 * 9)) (h7 : s.getReg .x7 = 0#64) :
    Steps img s 1 1 (s.setPC (G + BitVec.ofNat 64 (4 * 2))) := by
  have h := steps_br (fetchI hc 9 _ rfl (.base (.BEQ .x7 .x0 0x1fe4#13)) rfl s hpc) rfl rfl
  have hcond : CmpOp.eq.eval (s.getReg .x7) (s.getReg .x0) = true := by
    show (s.getReg .x7 == 0#64) = true
    rw [h7]; decide
  rw [if_pos hcond, hpc, pc_off G 9 2 (signExtend13 0x1fe4#13) (by decide)] at h
  exact h

theorem w9_ne (hc : CodeAt img G (genCode jw)) (s : MachineState)
    (hpc : s.pc = G + BitVec.ofNat 64 (4 * 9)) (h7 : s.getReg .x7 ≠ 0#64) :
    Steps img s 1 1 (s.setPC (G + BitVec.ofNat 64 (4 * 10))) := by
  have h := steps_br (fetchI hc 9 _ rfl (.base (.BEQ .x7 .x0 0x1fe4#13)) rfl s hpc) rfl rfl
  have hcond : ¬ (CmpOp.eq.eval (s.getReg .x7) (s.getReg .x0) = true) := by
    show ¬ ((s.getReg .x7 == 0#64) = true)
    rw [beq_iff_eq]; exact h7
  rw [if_neg hcond, hpc, pc_next] at h
  exact h

theorem w10 (hc : CodeAt img G (genCode jw)) (s : MachineState)
    (hpc : s.pc = G + BitVec.ofNat 64 (4 * 10))
    (hv : accessValid (s.getReg .x5 + signExtend12 0#12) 2 = true) :
    Steps img s 1 1 ((s.setHalfword (s.getReg .x5 + signExtend12 0#12)
      ((s.getReg .x6).truncate 16)).setPC (G + BitVec.ofNat 64 (4 * 11))) := by
  have h := Steps.of_sh (fetchI hc 10 _ rfl (.base (.SH .x5 .x6 0#12)) rfl s hpc) hv
  rw [hpc, pc_next'] at h
  exact h

theorem w11 (hc : CodeAt img G (genCode jw)) (s : MachineState)
    (hpc : s.pc = G + BitVec.ofNat 64 (4 * 11)) :
    ∃ t, Steps img s 1 1 t ∧
      AluPost s .x5 (s.getReg .x5 + signExtend12 2#12) (G + BitVec.ofNat 64 (4 * 12)) t := by
  have h := steps_alu (fetchI hc 11 _ rfl (.base (.ADDI .x5 .x5 2#12)) rfl s hpc) rfl rfl
  rw [hpc, pc_next] at h
  exact ⟨_, h, AluPost.mk' s (by decide) _ _⟩

theorem w12 (hc : CodeAt img G (genCode jw)) (s : MachineState)
    (hpc : s.pc = G + BitVec.ofNat 64 (4 * 12)) :
    ∃ t, Steps img s 1 1 t ∧
      AluPost s .x6 (s.getReg .x6 + signExtend12 1#12) (G + BitVec.ofNat 64 (4 * 13)) t := by
  have h := steps_alu (fetchI hc 12 _ rfl (.base (.ADDI .x6 .x6 1#12)) rfl s hpc) rfl rfl
  rw [hpc, pc_next] at h
  exact ⟨_, h, AluPost.mk' s (by decide) _ _⟩

theorem w13 (hc : CodeAt img G (genCode jw)) (s : MachineState)
    (hpc : s.pc = G + BitVec.ofNat 64 (4 * 13)) :
    ∃ t, Steps img s 1 1 t ∧
      AluPost s .x7 (s.getReg .x7 + signExtend12 0xfff#12) (G + BitVec.ofNat 64 (4 * 14)) t := by
  have h := steps_alu (fetchI hc 13 _ rfl (.base (.ADDI .x7 .x7 0xfff#12)) rfl s hpc) rfl rfl
  rw [hpc, pc_next] at h
  exact ⟨_, h, AluPost.mk' s (by decide) _ _⟩

theorem w14_ne (hc : CodeAt img G (genCode jw)) (s : MachineState)
    (hpc : s.pc = G + BitVec.ofNat 64 (4 * 14)) (h7 : s.getReg .x7 ≠ 0#64) :
    Steps img s 1 1 (s.setPC (G + BitVec.ofNat 64 (4 * 10))) := by
  have h := steps_br (fetchI hc 14 _ rfl (.base (.BNE .x7 .x0 0x1ff0#13)) rfl s hpc) rfl rfl
  have hcond : CmpOp.ne.eval (s.getReg .x7) (s.getReg .x0) = true := by
    show (s.getReg .x7 != 0#64) = true
    exact bne_iff_ne.mpr h7
  rw [if_pos hcond, hpc, pc_off G 14 10 (signExtend13 0x1ff0#13) (by decide)] at h
  exact h

theorem w14_eq (hc : CodeAt img G (genCode jw)) (s : MachineState)
    (hpc : s.pc = G + BitVec.ofNat 64 (4 * 14)) (h7 : s.getReg .x7 = 0#64) :
    Steps img s 1 1 (s.setPC (G + BitVec.ofNat 64 (4 * 15))) := by
  have h := steps_br (fetchI hc 14 _ rfl (.base (.BNE .x7 .x0 0x1ff0#13)) rfl s hpc) rfl rfl
  have hcond : ¬ (CmpOp.ne.eval (s.getReg .x7) (s.getReg .x0) = true) := by
    show ¬ ((s.getReg .x7 != 0#64) = true)
    rw [h7]; decide
  rw [if_neg hcond, hpc, pc_next] at h
  exact h

theorem w15_ne (hc : CodeAt img G (genCode jw)) (s : MachineState)
    (hpc : s.pc = G + BitVec.ofNat 64 (4 * 15)) (h : s.getReg .x5 ≠ s.getReg .x2) :
    Steps img s 1 1 (s.setPC (G + BitVec.ofNat 64 (4 * 2))) := by
  have hs := steps_br (fetchI hc 15 _ rfl (.base (.BNE .x5 .x2 0x1fcc#13)) rfl s hpc) rfl rfl
  have hcond : CmpOp.ne.eval (s.getReg .x5) (s.getReg .x2) = true := by
    show (s.getReg .x5 != s.getReg .x2) = true
    exact bne_iff_ne.mpr h
  rw [if_pos hcond, hpc, pc_off G 15 2 (signExtend13 0x1fcc#13) (by decide)] at hs
  exact hs

theorem w15_eq (hc : CodeAt img G (genCode jw)) (s : MachineState)
    (hpc : s.pc = G + BitVec.ofNat 64 (4 * 15)) (h : s.getReg .x5 = s.getReg .x2) :
    Steps img s 1 1 (s.setPC (G + BitVec.ofNat 64 (4 * 16))) := by
  have hs := steps_br (fetchI hc 15 _ rfl (.base (.BNE .x5 .x2 0x1fcc#13)) rfl s hpc) rfl rfl
  have hcond : ¬ (CmpOp.ne.eval (s.getReg .x5) (s.getReg .x2) = true) := by
    show ¬ ((s.getReg .x5 != s.getReg .x2) = true)
    rw [h, bne_iff_ne]; exact fun h' => h' rfl
  rw [if_neg hcond, hpc, pc_next] at hs
  exact hs

theorem w16 (hc : CodeAt img G (genCode jw)) (s : MachineState)
    (hpc : s.pc = G + BitVec.ofNat 64 (4 * 16)) :
    ∃ t, Steps img s 1 1 t ∧ AluPost s .x2 (luiVal 0xffd#20 + 0) (G + BitVec.ofNat 64 (4 * 17)) t := by
  have h := steps_alu (fetchI hc 16 _ rfl (.base (.LUI .x2 0xffd#20)) rfl s hpc) rfl rfl
  rw [hpc, pc_next] at h
  exact ⟨_, h, AluPost.mk' s (by decide) _ _⟩

theorem w17 (hc : CodeAt img G (genCode jw)) (s : MachineState)
    (hpc : s.pc = G + BitVec.ofNat 64 (4 * 17)) :
    ∃ t, Steps img s 1 1 t ∧
      AluPost s .x2 (s.getReg .x2 + signExtend12 0x630#12) (G + BitVec.ofNat 64 (4 * 18)) t := by
  have h := steps_alu (fetchI hc 17 _ rfl (.base (.ADDI .x2 .x2 0x630#12)) rfl s hpc) rfl rfl
  rw [hpc, pc_next] at h
  exact ⟨_, h, AluPost.mk' s (by decide) _ _⟩

theorem w18 (hc : CodeAt img G (genCode jw)) {off : BitVec 21}
    (hjw : decodeInstruction jw = some (.base (.JAL .x0 off))) {target : Word}
    (htgt : G + BitVec.ofNat 64 (4 * 18) + signExtend21 off = target) (s : MachineState)
    (hpc : s.pc = G + BitVec.ofNat 64 (4 * 18)) :
    Steps img s 1 1 (s.setPC target) := by
  have h := steps_j0 (fetchI hc 18 jw rfl _ hjw s hpc)
  rw [hpc, htgt] at h
  exact h

end Steps

/-! ### 4. Loop invariants -/

/-- At `LOOP`, before token `j`. -/
structure LInv (G : Word) (s0 : MachineState) (j : Nat) (s : MachineState) : Prop where
  pc : s.pc = G + BitVec.ofNat 64 (4 * 2)
  sp : s.getReg .x2 = BitVec.ofNat 64 (DB_N + j)
  wp : s.getReg .x5 = BitVec.ofNat 64 (SEL_LO + 2 * gK j)
  rk : s.getReg .x6 = BitVec.ofNat 64 (gR j)
  tab : ∀ m < gK j, (s.getHalfword (BitVec.ofNat 64 (SEL_LO + 2 * m))).toNat = d180SelN m
  tok : ∀ i, j ≤ i → i < 1952 → (s.getByte (BitVec.ofNat 64 (DB_N + i))).toNat = tokB i
  mem : MemEqOutside [(SEL_LO, 2 ^ 24)] s0 s
  regs : RegsPreserved [.x2, .x5, .x6, .x7, .x28] s0 s

/-- Inside emitting token `j` with `c` of its entries written; `pcv` is `INNER` or the exit test. -/
structure TInv (pcv : Word) (s0 : MachineState) (j c : Nat) (s : MachineState) : Prop where
  pc : s.pc = pcv
  sp : s.getReg .x2 = BitVec.ofNat 64 (DB_N + (j + 1))
  wp : s.getReg .x5 = BitVec.ofNat 64 (SEL_LO + 2 * (gK j + c))
  rk : s.getReg .x6 = BitVec.ofNat 64 (gR j + tokB j / 16 + c)
  cnt : s.getReg .x7 = BitVec.ofNat 64 (tokB j % 16 - c)
  tab : ∀ m < gK j + c, (s.getHalfword (BitVec.ofNat 64 (SEL_LO + 2 * m))).toNat = d180SelN m
  tok : ∀ i, j + 1 ≤ i → i < 1952 → (s.getByte (BitVec.ofNat 64 (DB_N + i))).toNat = tokB i
  mem : MemEqOutside [(SEL_LO, 2 ^ 24)] s0 s
  regs : RegsPreserved [.x2, .x5, .x6, .x7, .x28] s0 s

/-- After the last token, at word 16. -/
structure EInv (G : Word) (s0 : MachineState) (s : MachineState) : Prop where
  pc : s.pc = G + BitVec.ofNat 64 (4 * 16)
  tab : ∀ m < 5352, (s.getHalfword (BitVec.ofNat 64 (SEL_LO + 2 * m))).toNat = d180SelN m
  mem : MemEqOutside [(SEL_LO, 2 ^ 24)] s0 s
  regs : RegsPreserved [.x2, .x5, .x6, .x7, .x28] s0 s

theorem not_mem_clob {r : Reg} (hr : r ∉ [.x2, .x5, .x6, .x7, .x28]) :
    r ≠ .x2 ∧ r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x28 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  exact hr

/-- Words `0..9` and `16..17` touch only registers; the `16`-bit store pieces the table together. -/
theorem selTable_of_halfwords {s : MachineState}
    (h : ∀ m < 5352, (s.getHalfword (BitVec.ofNat 64 (SEL_LO + 2 * m))).toNat = d180SelN m) :
    SelTableAt s := by
  intro i hi
  have hm : i / 2 < 5352 := by omega
  have hh := h (i / 2) hm
  rw [getHalfword_toNat_bytes s _ (by
      rw [bv_ofNat_toNat_of_lt (by unfold SEL_LO; omega)]; unfold SEL_LO; omega),
    ← d180SelByte_eq _ hm] at hh
  unfold ShrincsGolfCandidate.Bgs4.d180Sel at hh
  have hb0 : (s.getByte (BitVec.ofNat 64 (SEL_LO + 2 * (i / 2)))).toNat < 256 :=
    (s.getByte (BitVec.ofNat 64 (SEL_LO + 2 * (i / 2)))).isLt
  have hb1 : (s.getByte (BitVec.ofNat 64 (SEL_LO + 2 * (i / 2)) + 1#64)).toNat < 256 :=
    (s.getByte (BitVec.ofNat 64 (SEL_LO + 2 * (i / 2)) + 1#64)).isLt
  have hd0 : (d180SelData.getD (2 * (i / 2)) 0#8).toNat < 256 := (d180SelData.getD (2 * (i / 2)) 0#8).isLt
  have hd1 : (d180SelData.getD (2 * (i / 2) + 1) 0#8).toNat < 256 :=
    (d180SelData.getD (2 * (i / 2) + 1) 0#8).isLt
  have e0 : (s.getByte (BitVec.ofNat 64 (SEL_LO + 2 * (i / 2)))).toNat =
      (d180SelData.getD (2 * (i / 2)) 0#8).toNat := by omega
  have e1 : (s.getByte (BitVec.ofNat 64 (SEL_LO + 2 * (i / 2)) + 1#64)).toNat =
      (d180SelData.getD (2 * (i / 2) + 1) 0#8).toNat := by omega
  have haddr : SEL_BASE + BitVec.ofNat 64 i = BitVec.ofNat 64 (SEL_LO + i) := by
    rw [show SEL_BASE = BitVec.ofNat 64 SEL_LO from rfl, bv_ofNat_add]
  rw [haddr]
  apply BitVec.eq_of_toNat_eq
  by_cases hp : i % 2 = 0
  · rw [show SEL_LO + i = SEL_LO + 2 * (i / 2) by omega, e0, show 2 * (i / 2) = i by omega]
  · rw [show BitVec.ofNat 64 (SEL_LO + i) = BitVec.ofNat 64 (SEL_LO + 2 * (i / 2)) + 1#64 by
        rw [bv_ofNat_add]; exact congrArg (BitVec.ofNat 64) (by omega),
      e1, show 2 * (i / 2) + 1 = i by omega]

section Run
variable {img : Image} {G : Word} {jw : BitVec 32}

/-- Words `2..5` of token `j`: `t2 ← b`, `sp += 1`, `t3 ← b >> 4`, `t2 ← b & 15`. -/
theorem token_head (hc : CodeAt img G (genCode jw)) {s0 s : MachineState} {j : Nat} (hj : j < 1952)
    (hL : LInv G s0 j s) :
    ∃ t, Steps img s 4 4 t ∧ t.pc = G + BitVec.ofNat 64 (4 * 6) ∧ (∀ a, t.getMem a = s.getMem a) ∧
      t.getReg .x2 = BitVec.ofNat 64 (DB_N + (j + 1)) ∧
      t.getReg .x7 = BitVec.ofNat 64 (tokB j % 16) ∧
      t.getReg .x28 = BitVec.ofNat 64 (tokB j / 16) ∧
      (∀ r, r ≠ .x2 → r ≠ .x7 → r ≠ .x28 → t.getReg r = s.getReg r) := by
  have hb := tokB_lt j
  have haddr : s.getReg .x2 + signExtend12 0#12 = BitVec.ofNat 64 (DB_N + j) := by
    rw [hL.sp, se0, BitVec.add_zero]
  have hv : accessValid (s.getReg .x2 + signExtend12 0#12) 1 = true := by
    rw [haddr]
    apply accessValid_of_nat
    · rw [bv_ofNat_toNat_of_lt (by unfold DB_N; omega)]; unfold DB_N MEMORY_BYTES; omega
    · exact Nat.mod_one _
  obtain ⟨t1, st1, p1⟩ := w2 hc s hL.pc hv
  obtain ⟨t2, st2, p2⟩ := w3 hc t1 p1.pc
  obtain ⟨t3, st3, p3⟩ := w4 hc t2 p2.pc
  obtain ⟨t4, st4, p4⟩ := w5 hc t3 p3.pc
  have hx7_1 : t1.getReg .x7 = BitVec.ofNat 64 (tokB j) := by
    rw [p1.val, haddr]
    apply BitVec.eq_of_toNat_eq
    rw [bv_zeroExtend8_toNat, hL.tok j le_rfl hj, bv_ofNat_toNat_of_lt (by omega)]
  refine ⟨t4, Steps.of_eq (st1.trans (st2.trans (st3.trans st4))) rfl rfl, p4.pc,
    fun a => by rw [p4.mem, p3.mem, p2.mem, p1.mem], ?_, ?_, ?_, ?_⟩
  · rw [p4.oth .x2 (by decide), p3.oth .x2 (by decide), p2.val, p1.oth .x2 (by decide), hL.sp, se1,
      bv_ofNat_add, Nat.add_assoc]
  · rw [p4.val, p3.oth .x7 (by decide), p2.oth .x7 (by decide), hx7_1, se15, bv_and15 (by omega)]
  · rw [p4.oth .x28 (by decide), p3.val, p2.oth .x7 (by decide), hx7_1, sh4, bv_ofNat_shr (by omega),
      show tokB j / 2 ^ 4 = tokB j / 16 from rfl]
  · intro r h2 h7 h28
    rw [p4.oth r h7, p3.oth r h28, p2.oth r h2, p1.oth r h7]

/-- A token with `o = 0`: `t1 += 16 z`, back to `LOOP` (8 instructions). -/
theorem token_skip (hc : CodeAt img G (genCode jw)) {s0 s : MachineState} {j : Nat} (hj : j < 1952)
    (hL : LInv G s0 j s) (h0 : tokB j % 16 = 0) :
    ∃ t, Steps img s 8 8 t ∧ LInv G s0 (j + 1) t := by
  obtain ⟨hK, hR, _⟩ := tok_skip hj h0
  have hb := tokB_lt j
  obtain ⟨t4, st4, pc4, mem4, x2_4, x7_4, x28_4, oth4⟩ := token_head hc hj hL
  have hx7 : t4.getReg .x7 = 0#64 := by rw [x7_4, h0]
  have st5 := w6_eq hc t4 pc4 hx7
  obtain ⟨t6, st6, p6⟩ := w7 hc (t4.setPC (G + BitVec.ofNat 64 (4 * 7))) rfl
  obtain ⟨t7, st7, p7⟩ := w8 hc t6 p6.pc
  have hx7' : t7.getReg .x7 = 0#64 := by
    rw [p7.oth .x7 (by decide), p6.oth .x7 (by decide), MachineState.getReg_setPC, hx7]
  have st8 := w9_eq hc t7 p7.pc hx7'
  have hmem : ∀ a, (t7.setPC (G + BitVec.ofNat 64 (4 * 2))).getMem a = s.getMem a := fun a => by
    rw [MachineState.getMem_setPC, p7.mem, p6.mem, MachineState.getMem_setPC, mem4]
  have hreg : ∀ r, r ≠ .x2 → r ≠ .x6 → r ≠ .x7 → r ≠ .x28 →
      (t7.setPC (G + BitVec.ofNat 64 (4 * 2))).getReg r = s.getReg r := fun r h2 h6 h7 h28 => by
    rw [MachineState.getReg_setPC, p7.oth r h6, p6.oth r h28, MachineState.getReg_setPC,
      oth4 r h2 h7 h28]
  refine ⟨t7.setPC (G + BitVec.ofNat 64 (4 * 2)),
    Steps.of_eq (st4.trans (st5.trans (st6.trans (st7.trans st8)))) rfl rfl,
    ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [MachineState.getReg_setPC, p7.oth .x2 (by decide), p6.oth .x2 (by decide),
      MachineState.getReg_setPC, x2_4]
  · rw [hreg .x5 (by decide) (by decide) (by decide) (by decide), hL.wp, hK]
  · rw [MachineState.getReg_setPC, p7.val, p6.oth .x6 (by decide), p6.val, MachineState.getReg_setPC,
      MachineState.getReg_setPC, oth4 .x6 (by decide) (by decide) (by decide), x28_4, hL.rk, sh4,
      bv_ofNat_shl, bv_ofNat_add, hR]
    all_goals exact congrArg (BitVec.ofNat 64) (by omega)
  · intro m hm
    rw [getHalfword_of_mem hmem]
    exact hL.tab m (by omega)
  · intro i hi1 hi2
    rw [getByte_of_mem hmem]
    exact hL.tok i (by omega) hi2
  · intro a ha
    rw [hmem a]
    exact hL.mem a ha
  · intro r hr
    obtain ⟨h2, _, h6, h7, h28⟩ := not_mem_clob hr
    rw [hreg r h2 h6 h7 h28]
    exact hL.regs r hr

/-- A token with `o > 0`, words `2..9`: `t1 += z`, on to `INNER` with nothing written yet. -/
theorem token_emit_head (hc : CodeAt img G (genCode jw)) {s0 s : MachineState} {j : Nat}
    (hj : j < 1952) (hL : LInv G s0 j s) (h0 : tokB j % 16 ≠ 0) :
    ∃ t, Steps img s 7 7 t ∧ TInv (G + BitVec.ofNat 64 (4 * 10)) s0 j 0 t := by
  have hb := tokB_lt j
  obtain ⟨t4, st4, pc4, mem4, x2_4, x7_4, x28_4, oth4⟩ := token_head hc hj hL
  have hx7 : t4.getReg .x7 ≠ 0#64 := by
    rw [x7_4]; intro h
    exact h0 (ofNat_inj (by omega) (by decide) h)
  have st5 := w6_ne hc t4 pc4 hx7
  obtain ⟨t6, st6, p6⟩ := w8 hc (t4.setPC (G + BitVec.ofNat 64 (4 * 8))) rfl
  have hx7' : t6.getReg .x7 ≠ 0#64 := by
    rw [p6.oth .x7 (by decide), MachineState.getReg_setPC]; exact hx7
  have st7 := w9_ne hc t6 p6.pc hx7'
  have hmem : ∀ a, (t6.setPC (G + BitVec.ofNat 64 (4 * 10))).getMem a = s.getMem a := fun a => by
    rw [MachineState.getMem_setPC, p6.mem, MachineState.getMem_setPC, mem4]
  refine ⟨t6.setPC (G + BitVec.ofNat 64 (4 * 10)),
    Steps.of_eq (st4.trans (st5.trans (st6.trans st7))) rfl rfl,
    ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [MachineState.getReg_setPC, p6.oth .x2 (by decide), MachineState.getReg_setPC, x2_4]
  · rw [MachineState.getReg_setPC, p6.oth .x5 (by decide), MachineState.getReg_setPC,
      oth4 .x5 (by decide) (by decide) (by decide), hL.wp, Nat.add_zero]
  · rw [MachineState.getReg_setPC, p6.val, MachineState.getReg_setPC, MachineState.getReg_setPC,
      oth4 .x6 (by decide) (by decide) (by decide), x28_4, hL.rk, bv_ofNat_add, Nat.add_zero]
  · rw [MachineState.getReg_setPC, p6.oth .x7 (by decide), MachineState.getReg_setPC, x7_4,
      Nat.sub_zero]
  · intro m hm
    rw [getHalfword_of_mem hmem]
    exact hL.tab m (by omega)
  · intro i hi1 hi2
    rw [getByte_of_mem hmem]
    exact hL.tok i (by omega) hi2
  · intro a ha
    rw [hmem a]
    exact hL.mem a ha
  · intro r hr
    obtain ⟨h2, _, h6, h7, h28⟩ := not_mem_clob hr
    rw [MachineState.getReg_setPC, p6.oth r h6, MachineState.getReg_setPC, oth4 r h2 h7 h28]
    exact hL.regs r hr

/-- One pass of `INNER` (words `10..14`): write entry `c`, then loop or fall to the exit test. -/
theorem inner_step (hc : CodeAt img G (genCode jw)) {s0 s : MachineState} {j c : Nat}
    (hj : j < 1952) (h0 : tokB j % 16 ≠ 0) (hco : c < tokB j % 16)
    (hI : TInv (G + BitVec.ofNat 64 (4 * 10)) s0 j c s) :
    ∃ t, Steps img s 5 5 t ∧
      TInv (if c + 1 < tokB j % 16 then G + BitVec.ofNat 64 (4 * 10) else G + BitVec.ofNat 64 (4 * 15))
        s0 j (c + 1) t := by
  obtain ⟨_, _, hent, hbound, _, _⟩ := tok_emit hj h0
  have hb := tokB_lt j
  have hKo : gK j + tokB j % 16 ≤ 5352 := by omega
  have hAn : SEL_LO + 2 * (gK j + c) < 2 ^ 64 := by unfold SEL_LO; omega
  have hAt : (BitVec.ofNat 64 (SEL_LO + 2 * (gK j + c))).toNat = SEL_LO + 2 * (gK j + c) :=
    bv_ofNat_toNat_of_lt hAn
  have hA2 : (BitVec.ofNat 64 (SEL_LO + 2 * (gK j + c))).toNat % 2 = 0 := by
    rw [hAt]; unfold SEL_LO; omega
  have haddr : s.getReg .x5 + signExtend12 0#12 = BitVec.ofNat 64 (SEL_LO + 2 * (gK j + c)) := by
    rw [hI.wp, se0, BitVec.add_zero]
  have hv : accessValid (s.getReg .x5 + signExtend12 0#12) 2 = true := by
    rw [haddr]
    apply accessValid_of_nat
    · rw [hAt]; unfold SEL_LO MEMORY_BYTES; omega
    · exact hA2
  have st1 := w10 hc s hI.pc hv
  rw [haddr] at st1
  obtain ⟨t2, st2, p2⟩ := w11 hc ((s.setHalfword (BitVec.ofNat 64 (SEL_LO + 2 * (gK j + c)))
    ((s.getReg .x6).truncate 16)).setPC (G + BitVec.ofNat 64 (4 * 11))) rfl
  obtain ⟨t3, st3, p3⟩ := w12 hc t2 p2.pc
  obtain ⟨t4, st4, p4⟩ := w13 hc t3 p3.pc
  have r2 : t4.getReg .x2 = s.getReg .x2 := by
    rw [p4.oth .x2 (by decide), p3.oth .x2 (by decide), p2.oth .x2 (by decide),
      MachineState.getReg_setPC, getReg_setHalfword]
  have r5 : t4.getReg .x5 = BitVec.ofNat 64 (SEL_LO + 2 * (gK j + (c + 1))) := by
    rw [p4.oth .x5 (by decide), p3.oth .x5 (by decide), p2.val, MachineState.getReg_setPC,
      getReg_setHalfword, hI.wp, se2, bv_ofNat_add]
    all_goals exact congrArg (BitVec.ofNat 64) (by omega)
  have r6 : t4.getReg .x6 = BitVec.ofNat 64 (gR j + tokB j / 16 + (c + 1)) := by
    rw [p4.oth .x6 (by decide), p3.val, p2.oth .x6 (by decide), MachineState.getReg_setPC,
      getReg_setHalfword, hI.rk, se1, bv_ofNat_add]
    all_goals exact congrArg (BitVec.ofNat 64) (by omega)
  have r7 : t4.getReg .x7 = BitVec.ofNat 64 (tokB j % 16 - (c + 1)) := by
    rw [p4.val, p3.oth .x7 (by decide), p2.oth .x7 (by decide), MachineState.getReg_setPC,
      getReg_setHalfword, hI.cnt, seM1, show tokB j % 16 - c = tokB j % 16 - (c + 1) + 1 by omega]
    exact bv_ofNat_add_neg1 (by omega)
  have hm4 : ∀ a, t4.getMem a = (s.setHalfword (BitVec.ofNat 64 (SEL_LO + 2 * (gK j + c)))
      ((s.getReg .x6).truncate 16)).getMem a := fun a => by
    rw [p4.mem, p3.mem, p2.mem, MachineState.getMem_setPC]
  have htab : ∀ m < gK j + (c + 1),
      (t4.getHalfword (BitVec.ofNat 64 (SEL_LO + 2 * m))).toNat = d180SelN m := by
    intro m hm
    rw [getHalfword_of_mem hm4]
    by_cases hmc : m = gK j + c
    · subst hmc
      have hlt : gR j + tokB j / 16 + c < 2 ^ 16 := by
        rw [hent c hco]; unfold d180SelN; exact Nat.mod_lt _ (by decide)
      rw [getHalfword_setHalfword_eq, hI.rk, bv_truncate16_ofNat_toNat hlt]
      exact hent c hco
    · have hlt : m < gK j + c := by omega
      have hmn : SEL_LO + 2 * m < 2 ^ 64 := by unfold SEL_LO; omega
      have hm2 : (BitVec.ofNat 64 (SEL_LO + 2 * m)).toNat % 2 = 0 := by
        rw [bv_ofNat_toNat_of_lt hmn]; unfold SEL_LO; omega
      have hne : BitVec.ofNat 64 (SEL_LO + 2 * m) ≠ BitVec.ofNat 64 (SEL_LO + 2 * (gK j + c)) := by
        intro h; have := ofNat_inj hmn hAn h; omega
      rw [getHalfword_setHalfword_ne s _ _ _ hA2 hm2 hne]
      exact hI.tab m hlt
  have htok : ∀ i, j + 1 ≤ i → i < 1952 →
      (t4.getByte (BitVec.ofNat 64 (DB_N + i))).toNat = tokB i := by
    intro i hi1 hi2
    have hle : (BitVec.ofNat 64 (SEL_LO + 2 * (gK j + c))).toNat + 2 ≤
        (BitVec.ofNat 64 (DB_N + i)).toNat := by
      rw [hAt, bv_ofNat_toNat_of_lt (by unfold DB_N; omega)]; unfold DB_N SEL_LO; omega
    rw [getByte_of_mem hm4, getByte_setHalfword_ne s _ _ _ hA2 (Or.inr hle)]
    exact hI.tok i hi1 hi2
  have hfr : MemEqOutside [(SEL_LO, 2 ^ 24)] s0 t4 := by
    intro a ha
    have ha' := ha (SEL_LO, 2 ^ 24) (List.mem_singleton_self _)
    rw [hm4 a, getMem_setHalfword_ne s _ _ a (by
      intro h; rw [h, alignToDword_toNat, hAt] at ha'; unfold SEL_LO at ha'; omega)]
    exact hI.mem a ha
  have hT : ∀ p, TInv p s0 j (c + 1) (t4.setPC p) := by
    intro p
    refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [MachineState.getReg_setPC, r2, hI.sp]
    · rw [MachineState.getReg_setPC, r5]
    · rw [MachineState.getReg_setPC, r6]
    · rw [MachineState.getReg_setPC, r7]
    · intro m hm
      rw [getHalfword_of_mem (s := t4) (t := t4.setPC p) (fun a => MachineState.getMem_setPC)]
      exact htab m hm
    · intro i hi1 hi2
      rw [getByte_of_mem (s := t4) (t := t4.setPC p) (fun a => MachineState.getMem_setPC)]
      exact htok i hi1 hi2
    · intro a ha
      rw [MachineState.getMem_setPC]
      exact hfr a ha
    · intro r hr
      obtain ⟨_, h5, h6, h7, _⟩ := not_mem_clob hr
      rw [MachineState.getReg_setPC, p4.oth r h7, p3.oth r h6, p2.oth r h5, MachineState.getReg_setPC,
        getReg_setHalfword]
      exact hI.regs r hr
  by_cases hlast : c + 1 < tokB j % 16
  · have hne : t4.getReg .x7 ≠ 0#64 := by
      rw [r7]; intro h; have := ofNat_inj (by omega) (by decide) h; omega
    have st5 := w14_ne hc t4 p4.pc hne
    refine ⟨t4.setPC (G + BitVec.ofNat 64 (4 * 10)),
      Steps.of_eq (st1.trans (st2.trans (st3.trans (st4.trans st5)))) rfl rfl, ?_⟩
    rw [if_pos hlast]
    exact hT _
  · have heq : t4.getReg .x7 = 0#64 := by
      rw [r7, show tokB j % 16 - (c + 1) = 0 by omega]
    have st5 := w14_eq hc t4 p4.pc heq
    refine ⟨t4.setPC (G + BitVec.ofNat 64 (4 * 15)),
      Steps.of_eq (st1.trans (st2.trans (st3.trans (st4.trans st5)))) rfl rfl, ?_⟩
    rw [if_neg hlast]
    exact hT _

theorem inner_loop (hc : CodeAt img G (genCode jw)) {s0 : MachineState} {j : Nat} (hj : j < 1952)
    (h0 : tokB j % 16 ≠ 0) :
    ∀ n c s, c + n = tokB j % 16 → 0 < n → TInv (G + BitVec.ofNat 64 (4 * 10)) s0 j c s →
      ∃ t, Steps img s (5 * n) (5 * n) t ∧
        TInv (G + BitVec.ofNat 64 (4 * 15)) s0 j (tokB j % 16) t := by
  intro n
  induction n with
  | zero => intro c s _ hn _; exact absurd hn (Nat.lt_irrefl 0)
  | succ n ih =>
    intro c s hcn _ hI
    obtain ⟨t, st, hT⟩ := inner_step hc hj h0 (by omega) hI
    by_cases hlast : c + 1 < tokB j % 16
    · rw [if_pos hlast] at hT
      obtain ⟨u, su, hU⟩ := ih (c + 1) t (by omega) (by omega) hT
      exact ⟨u, Steps.of_eq (st.trans su) (by omega) (by omega), hU⟩
    · rw [if_neg hlast] at hT
      have hc1 : c + 1 = tokB j % 16 := by omega
      rw [hc1] at hT
      exact ⟨t, Steps.of_eq st (by omega) (by omega), hT⟩

/-- A token with `o > 0`: words `2..9`, `o` passes of `INNER`, the exit test (`8 + 5 o` instructions). -/
theorem token_emit (hc : CodeAt img G (genCode jw)) {s0 s : MachineState} {j : Nat} (hj : j < 1952)
    (hL : LInv G s0 j s) (h0 : tokB j % 16 ≠ 0) :
    ∃ t, Steps img s (8 + 5 * (tokB j % 16)) (8 + 5 * (tokB j % 16)) t ∧
      (j + 1 < 1952 → LInv G s0 (j + 1) t) ∧ (¬ j + 1 < 1952 → EInv G s0 t) := by
  obtain ⟨hK1, hR1, _, hbound, hmid, hlast⟩ := tok_emit hj h0
  have hb := tokB_lt j
  obtain ⟨t1, st1, hT1⟩ := token_emit_head hc hj hL h0
  obtain ⟨t2, st2, hT2⟩ := inner_loop hc hj h0 (tokB j % 16) 0 t1 (by omega) (by omega) hT1
  have hW : SEL_LO + 2 * (gK j + tokB j % 16) < 2 ^ 64 := by unfold SEL_LO; omega
  have hD : DB_N + (j + 1) < 2 ^ 64 := by unfold DB_N; omega
  by_cases hl : j + 1 < 1952
  · have hne : t2.getReg .x5 ≠ t2.getReg .x2 := by
      rw [hT2.wp, hT2.sp]; intro h
      have := ofNat_inj hW hD h
      exact hmid hl (by unfold DB_N SEL_LO at this; omega)
    have st3 := w15_ne hc t2 hT2.pc hne
    refine ⟨t2.setPC (G + BitVec.ofNat 64 (4 * 2)),
      Steps.of_eq (st1.trans (st2.trans st3)) (by omega) (by omega),
      fun _ => ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun h => absurd hl h⟩
    · rw [MachineState.getReg_setPC, hT2.sp]
    · rw [MachineState.getReg_setPC, hT2.wp, hK1]
    · rw [MachineState.getReg_setPC, hT2.rk, hR1]
    · intro m hm
      rw [getHalfword_of_mem (s := t2) (t := t2.setPC (G + BitVec.ofNat 64 (4 * 2)))
        (fun a => MachineState.getMem_setPC)]
      exact hT2.tab m (by omega)
    · intro i hi1 hi2
      rw [getByte_of_mem (s := t2) (t := t2.setPC (G + BitVec.ofNat 64 (4 * 2)))
        (fun a => MachineState.getMem_setPC)]
      exact hT2.tok i hi1 hi2
    · intro a ha
      rw [MachineState.getMem_setPC]
      exact hT2.mem a ha
    · intro r hr
      rw [MachineState.getReg_setPC]
      exact hT2.regs r hr
  · have h2 := hlast hl
    have heq : t2.getReg .x5 = t2.getReg .x2 := by
      rw [hT2.wp, hT2.sp]
      exact congrArg (BitVec.ofNat 64) (by unfold DB_N SEL_LO; omega)
    have st3 := w15_eq hc t2 hT2.pc heq
    refine ⟨t2.setPC (G + BitVec.ofNat 64 (4 * 16)),
      Steps.of_eq (st1.trans (st2.trans st3)) (by omega) (by omega),
      fun h => absurd h hl, fun _ => ⟨rfl, ?_, ?_, ?_⟩⟩
    · intro m hm
      rw [getHalfword_of_mem (s := t2) (t := t2.setPC (G + BitVec.ofNat 64 (4 * 16)))
        (fun a => MachineState.getMem_setPC)]
      exact hT2.tab m (by omega)
    · intro a ha
      rw [MachineState.getMem_setPC]
      exact hT2.mem a ha
    · intro r hr
      rw [MachineState.getReg_setPC]
      exact hT2.regs r hr

/-- Instructions from token `j` to the end of the stream. -/
def CNT (j : Nat) : Nat := 8 * (1952 - j) + 5 * (5352 - gK j)

theorem run_from (hc : CodeAt img G (genCode jw)) {s0 : MachineState} :
    ∀ n j s, 1952 - j = n → j < 1952 → LInv G s0 j s →
      ∃ t, Steps img s (CNT j) (CNT j) t ∧ EInv G s0 t := by
  intro n
  induction n with
  | zero => intro j s hn hj _; exact (by omega : False).elim
  | succ n ih =>
    intro j s hn hj hL
    by_cases h0 : tokB j % 16 = 0
    · obtain ⟨hK, _, hj1⟩ := tok_skip hj h0
      obtain ⟨t, st, hT⟩ := token_skip hc hj hL h0
      obtain ⟨u, su, hU⟩ := ih (j + 1) t (by omega) hj1 hT
      refine ⟨u, Steps.of_eq (st.trans su) ?_ ?_, hU⟩ <;> (unfold CNT; rw [hK]; omega)
    · obtain ⟨hK, _, _, hbound, _, hlast⟩ := tok_emit hj h0
      obtain ⟨t, st, hmid, hend⟩ := token_emit hc hj hL h0
      by_cases hl : j + 1 < 1952
      · obtain ⟨u, su, hU⟩ := ih (j + 1) t (by omega) hl (hmid hl)
        refine ⟨u, Steps.of_eq (st.trans su) ?_ ?_, hU⟩ <;> (unfold CNT; rw [hK]; omega)
      · have h2 := hlast hl
        refine ⟨t, Steps.of_eq st ?_ ?_, hend hl⟩ <;> (unfold CNT; omega)

/-- Instructions (= cycles) of one decoder run, from its first word to `init_tables`. -/
def GEN_STEPS : Nat := 42381

/-- **The decoder.** From `pc = G` with `sp` at the token stream, `t1 = 0` and the tokens in memory, it
runs `42,381` single-cycle instructions and reaches `target` with `sp = SEL_BASE` and the select table
in place; it writes only `[SEL_LO, 2^24)` and the registers `sp, t0, t1, t2, t3`. -/
theorem gen_spec (hc : CodeAt img G (genCode jw)) {off : BitVec 21}
    (hjw : decodeInstruction jw = some (.base (.JAL .x0 off))) {target : Word}
    (htgt : G + BitVec.ofNat 64 (4 * 18) + signExtend21 off = target)
    (s0 : MachineState) (hpc : s0.pc = G)
    (hsp : s0.getReg .x2 = BitVec.ofNat 64 DB_N) (hx6 : s0.getReg .x6 = 0#64)
    (htok : ∀ i < 1952, (s0.getByte (BitVec.ofNat 64 (DB_N + i))).toNat = tokB i) :
    ∃ t, Steps img s0 GEN_STEPS GEN_STEPS t ∧ t.pc = target ∧ t.getReg .x2 = SEL_BASE ∧
      SelTableAt t ∧ MemEqOutside [(SEL_LO, 2 ^ 24)] s0 t ∧
      RegsPreserved [.x2, .x5, .x6, .x7, .x28] s0 t := by
  have hpc0 : s0.pc = G + BitVec.ofNat 64 (4 * 0) := by rw [hpc]; exact (BitVec.add_zero G).symm
  obtain ⟨t1, st1, p1⟩ := w0 hc s0 hpc0
  obtain ⟨t2, st2, p2⟩ := w1 hc t1 p1.pc
  have hL : LInv G s0 0 t2 := by
    refine ⟨p2.pc, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [p2.oth .x2 (by decide), p1.oth .x2 (by decide), hsp]
      all_goals rfl
    · rw [p2.val, p1.val, lui_sel, gK_zero]
      all_goals rfl
    · rw [p2.oth .x6 (by decide), p1.oth .x6 (by decide), hx6, gR_zero]
    · intro m hm; rw [gK_zero] at hm; exact absurd hm (Nat.not_lt_zero m)
    · intro i _ hi
      rw [getByte_of_mem (s := s0) (t := t2) (fun a => by rw [p2.mem, p1.mem])]
      exact htok i hi
    · intro a _
      rw [p2.mem, p1.mem]
    · intro r hr
      obtain ⟨_, h5, _, _, _⟩ := not_mem_clob hr
      rw [p2.oth r h5, p1.oth r h5]
  obtain ⟨t3, st3, hE⟩ := run_from hc (1952 - 0) 0 t2 rfl (by decide) hL
  obtain ⟨t4, st4, p4⟩ := w16 hc t3 hE.pc
  obtain ⟨t5, st5, p5⟩ := w17 hc t4 p4.pc
  have st6 := w18 hc hjw htgt t5 p5.pc
  have hcnt : CNT 0 = 42376 := by unfold CNT; rw [gK_zero]
  refine ⟨t5.setPC target,
    Steps.of_eq (st1.trans (st2.trans (st3.trans (st4.trans (st5.trans st6)))))
      (by unfold GEN_STEPS; omega) (by unfold GEN_STEPS; omega), rfl, ?_, ?_, ?_, ?_⟩
  · rw [MachineState.getReg_setPC, p5.val, p4.val, lui_sel]
    all_goals rfl
  · apply selTable_of_halfwords
    intro m hm
    rw [getHalfword_of_mem (s := t3) (t := t5.setPC target)
      (fun a => by rw [MachineState.getMem_setPC, p5.mem, p4.mem])]
    exact hE.tab m hm
  · intro a ha
    rw [MachineState.getMem_setPC, p5.mem, p4.mem]
    exact hE.mem a ha
  · intro r hr
    obtain ⟨h2, _, _, _, _⟩ := not_mem_clob hr
    rw [MachineState.getReg_setPC, p5.oth r h2, p4.oth r h2]
    exact hE.regs r hr

/-- `jal ra, G` at word 0, then the decoder: `ra = 0x1004`, `sp = SEL_BASE`, the select table written, memory
below `SEL_LO` untouched. -/
theorem jal_gen_spec (hc : CodeAt img G (genCode jw)) {off : BitVec 21}
    (hjw : decodeInstruction jw = some (.base (.JAL .x0 off))) {target : Word}
    (htgt : G + BitVec.ofNat 64 (4 * 18) + signExtend21 off = target)
    (s0 : MachineState) (hj : Steps img s0 1 1 ((s0.setReg .x1 0x1004#64).setPC G))
    (hsp : s0.getReg .x2 = BitVec.ofNat 64 DB_N) (hx6 : s0.getReg .x6 = 0#64)
    (htok : ∀ i < 1952, (s0.getByte (BitVec.ofNat 64 (DB_N + i))).toNat = tokB i) :
    ∃ t, Steps img s0 (1 + GEN_STEPS) (1 + GEN_STEPS) t ∧ t.pc = target ∧ t.getReg .x1 = 0x1004#64 ∧
      t.getReg .x2 = SEL_BASE ∧ SelTableAt t ∧ (∀ a : Word, a.toNat < SEL_LO → t.getMem a = s0.getMem a) ∧
      MemEqOutside [(SEL_LO, 2 ^ 24)] s0 t := by
  have hmA : ∀ a, ((s0.setReg .x1 0x1004#64).setPC G).getMem a = s0.getMem a := fun a => by
    rw [MachineState.getMem_setPC, MachineState.getMem_setReg]
  have hrA : ∀ r, r ≠ .x1 → ((s0.setReg .x1 0x1004#64).setPC G).getReg r = s0.getReg r := fun r hr => by
    rw [MachineState.getReg_setPC]
    exact MachineState.getReg_setReg_ne _ .x1 r _ (Ne.symm hr)
  obtain ⟨t, st, hpct, hspt, hselt, hmemt, hregst⟩ := gen_spec hc hjw htgt _ rfl
    (by rw [hrA .x2 (by decide)]; exact hsp) (by rw [hrA .x6 (by decide)]; exact hx6)
    (fun i hi => by rw [getByte_of_mem hmA]; exact htok i hi)
  have hmem : MemEqOutside [(SEL_LO, 2 ^ 24)] s0 t := fun a ha => (hmemt a ha).trans (hmA a)
  refine ⟨t, hj.trans st, hpct, ?_, hspt, hselt, fun a ha => hmem a ?_, hmem⟩
  · rw [hregst .x1 (by decide), MachineState.getReg_setPC]
    exact MachineState.getReg_setReg_eq (by decide)
  · intro rng hrng
    simp only [List.mem_singleton] at hrng
    subst hrng
    exact Or.inl ha

end Run

/-! ### 5. Loading the tokens -/

theorem tokData_getElem_toNat (i : Nat) (hi : i < tokData.length) : (tokData[i]).toNat = tokB i := by
  have h := natToBytes_getD tokNat 1952 i (by rw [tokData_length] at hi; exact hi)
  rw [← tokData_eq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] at h
  rw [h, BitVec.toNat_ofNat]
  rfl

theorem byte_setReg (s : MachineState) (r : Reg) (v a : Word) : (s.setReg r v).getByte a = s.getByte a := by
  unfold MachineState.getByte; rw [MachineState.getMem_setReg]

/-- A write that ends `8` bytes below `a` leaves the byte at `a` alone. -/
theorem getByte_writeBytesAsWords_above (s : MachineState) (base : Word) (bs : List (BitVec 8)) (a : Word)
    (h : base.toNat + bs.length + 8 ≤ a.toNat) :
    (s.writeBytesAsWords base bs).getByte a = s.getByte a := by
  unfold MachineState.getByte
  rw [getMem_writeBytesAsWords_ne s base bs (alignToDword a) (by
    intro k hk heq
    have h1 := congrArg BitVec.toNat heq
    rw [alignToDword_toNat, BitVec.toNat_add, BitVec.toNat_ofNat] at h1
    have := a.isLt
    omega)]

/-- The tokens as `initialState` loads them at `dataBase = DB_N`. -/
theorem tok_of_load (s : MachineState) (i : Nat) (hi : i < 1952) :
    ((s.writeBytesAsWords (BitVec.ofNat 64 DB_N) tokData).getByte (BitVec.ofNat 64 (DB_N + i))).toNat =
      tokB i := by
  have hlen := tokData_length
  rw [← bv_ofNat_add, getByte_writeBytesAsWords_eq s (BitVec.ofNat 64 DB_N) tokData (by decide)
    (by rw [hlen]; decide) i (by omega)]
  exact tokData_getElem_toNat i (by omega)

end ShrincsGolfCandidate.Bgs4.Machine.SelGen
