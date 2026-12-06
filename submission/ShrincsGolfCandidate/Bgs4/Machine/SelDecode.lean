import ShrincsGolfCandidate.Bgs4.Machine.Base

/-!
# In-place select-table decoder (`selc`)

`signImage`/`verifyImage` ship `selStreamData` (616 B: Elias-gamma coded gaps, 63 data bits per dword followed by a
sentinel bit; only the leading zeros of a code may continue into the next dword) instead of the 4600-byte `d180SelData`. A 23-word decoder run at entry expands the stream in place
into `[0xffee00, 0xfffff8)`, which is exactly `SelTableAt`. This file contains the Nat model of the stream, the
kernel-checked model facts and the machine-level proof of the decoder.
-/

namespace ShrincsGolfCandidate.Bgs4.Machine.SelDecode

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Machine.Rv ShrincsGolfCandidate.Bgs4.Machine.Base
open ShrincsGolfCandidate.Bgs4.Machine.Images

set_option linter.constructorNameAsVariable false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! ### Nat model -/

def bytesNat : List Byte → Nat
  | [] => 0
  | b :: bs => b.toNat + 256 * bytesNat bs

def STREAM : Nat := 0xa028706bc1030a400830000000000000b515add811de40d189d7af5bac4f5eb713d7aead456b7020af5ebf88f5ebd7ffb6a028706bc157afbd6ec575eb7090085ebab43592044ebdaff2af5ebd7fe65feb485ee0ffebd7afe55ebd7fff997af5b299f593eb24b7fffac2005c01de4eb29301377d7add9c9a569d2aaccfaf5bb107c4ffefd7ffe55f592e8b5ebd3ed98dfff72ca592faff954dc80b3ff925937a92fffe4d7fffff99b27fdcb2964bffebe42ca6317f24a631fadc6180a4fb0165c04926bd7add9c9a89d27596faf48204a5fff7bffff7af4426f9652d4c585410298b25ffc862c975069fd4b2ca5bff93b25d3ebd3952f98d9fca6316427fc862cb298c5fc9298c59e5bebad59895a93dfdcb26bfdfffffff63164ff24a62c97f631b90a6318bf299d4cfadd84815739556a67d6e048d7add91d7af5d7ccbd7aff2d7af5d4b33ee04f2937ffc9ffbdf5ff2497596fbc1c93fb25ffc92964ba7d7fdcb298b27f92531fe4924bacb26f05f6314a4ff298b211f318bf298c6297f95faeb4e625b2f214dc595b7d7f5d7fe5a531823f94c15fe52f9ca63178a3185fdebfffffff26bffffa63164bff925937fa3185fca63185fe48fc494c68d318d88fcb5ebffe65d6a08abd7affff2d7ffffffff96bffff98179fffffffffffe4fffaffff60befeb264f96493ffff5ffffdf2c9fe494c592fff7bd7ffcc1ff92594d5312ebffaffffefa297f94c63109ff254b294c6317e5318dfffe4d7ffff33d6bc27f94c625d7ff5fc3398c608f5298c4afffff8d318d8a31a6312ebfffffffdf967305fa318c3ff9fc798d1a6198a304ff7924dfffffffffc44182fd4a6318470818798d1a128b08

def TABLE : Nat := 0x1a931a7f1a7c1a5c1a5b1a5a1a591a241a231a221a2119d119cf19ce198d1973196f196e196d196a19231920191f191c191b191a191819171916190c190b19091906190519021901190018fe18fd18fc18fb18fa18f818f718f618f518ec18eb18ea18e818e718e418e318e218e018df18de18dd18dc18da18d918d818d718d618d418d318d218d1188d188c188918881887188518841883187918781876187318721870186f186e186d186b186a18691868186718651864186318621859185818571856185518541853185218511850184f184d184c184b184a18491847184618451844184318411840183f183e183d183518341833183218311830182f182e182c182b182a18291828182618251824182318221820181f181e181d181c181a181918181817181617ec17eb17ea17e917b417b317b217b11761175f175e16a816961695169216911690168e168d168c168b168a1688168716861685167b167816771674167316721670166f166e166d166c166a16691668166716661664166316621661161d161c161816151608160616031602160015ff15fe15fd15fb15fa15f915f815f715f515f415f315f215f115ef15e915e815e715e615e515e415e315e215e115e015df15dd15dc15db15da15d915d715d615d515d415d315d115d015cf15ce15cd15cb15c615c515c415c315c215c115c015bf15be15bc15bb15ba15b915b815b615b515b415b315b215b015af15ae15ad15ac15aa15a915a815a715a615a5156615651562156115601555155315511550154f154d154c154b154a15481547154615451544154215411540153f153e153c1536153515341533153215311530152f152e152d152c152b152a152915281527152615241523152215211520151e151d151c151b151a15181513151215111510150f150e150d150c150b150a150915081505150414ff14fe14fa14f914f814f614f514f414f314f214f114ed14ec14eb14e914e814e714e614e314dd14d814d714d214d114d014ce14cd14cc14cb14c713d8137c136c136b136a1368136713661365136213611360135c135513521351134e134d134c134a13491348134713461344134313421341133e133d133c12ef12e912e012dd12dc12d912d812d712d512d412d312d212d112cf12ce12cd12cc12c912c312c212c112bf12be12bc12bb12b912b712b612b312b112ae12ad12ab12aa12a912a812a712a512a0129f129e129d129c129b129a129912981297129612951294129312921290128f128e128d128c1289128812871286128512841283128212811280127f127e127a123c12361230122d122a1229122812271224122212211220121f121e121c121b121a12191218121612151210120e120d120a12091205120411ff11fa11f911f811f711f611f511f411f311f211f111ef11ee11ed11ec11e911e811e411e311de11d911d811d311d211cf11ce11cd11cc11cb11ca11c911c811c711c611c511c211c111c011bd11bc11bb11b711b611b111b011ac11ab11aa11a911a811a711a611a511a411a311a211a1117511711170116d116c116b116711611160115f115e115d115c115b115a1159115811571156115511541153115211511150114f114e114d114c114b114a114911471146114511411140113f113e113d113c113b113a11391138113711361135113411311130112c112b112a112811271126112511241123112211211120111f111e111d111a111911151114110f110a110911041103110010ff10fe10fd10fc10fb10fa10f910f810f710f310f210ed10e710e110dc10db10d710d610d510d410d310d210d110cc10c610c010bb10ba10b510b110b010af10ae0ffc0ff90ff80ff70ff60ff30fa10f9b0f8f0f8e0f8b0f8a0f890f870f860f850f840f810f800f7f0f7b0f740f710f700f6d0f6c0f6b0f690f680f670f660f650f630f620f610f600f5f0f5d0f5c0f5b0f570f0e0f080ef80ef60ef40ef30ef20ef10ef00eee0eed0eec0eeb0ee80ee70ee20ee10ee00ede0edd0eda0ed80ed60ed50ed20ed00ecc0eca0ec90ec80ec70ec60ec40ec30ec20ebf0ebe0ebd0ebc0ebb0eba0eb90eb80eb70eb60eb50eb40eb30eb20eb10eb00eaf0eac0eab0eaa0ea70ea60ea50ea40ea30ea20ea10ea00e9f0e9e0e9d0e9c0e990e700e5b0e5a0e550e4f0e4e0e4c0e4b0e460e410e400e3b0e3a0e390e380e350e340e330e2f0e2d0e2c0e290e280e240e230e1e0e180e140e130e120e110e100e0f0e0e0e0d0e0c0e0b0e080e070e030e020dfd0df70df20df10ded0dec0deb0dea0de90de80de70de60de50de40de10de00ddb0dd60dd50dd00dcf0dca0dc90dc70dc60dc50dc40dc30dc20dc10dc00d8c0d860d800d7f0d7e0d7d0d7c0d7b0d790d770d720d710d6e0d6c0d6b0d6a0d690d680d660d650d640d630d600d5e0d5d0d5a0d590d550d540d4f0d490d450d440d430d420d410d400d3f0d3e0d3d0d3c0d380d340d330d2e0d280d220d1d0d1c0d1b0d1a0d190d180d170d160d120d110d0c0d060d000cfb0cfa0cf60cf50cf40cf30cf20cf10cf00ceb0ce50cdf0cda0cd90cd40cd10cd00ccf0cce0ccd0cc90cc80cc60cc50cc40cc20cc10cbd0cb70cb40cb30cb10cb00caf0cad0cac0cab0caa0ca80ca70ca60ca50ca20ca10c9c0c9b0c9a0c990c980c970c960c950c940c930c920c910c900c8f0c8e0c8d0c8c0c8b0c8a0c890c880c870c860c850c840c830c820c810c800c7f0c7c0c7b0c7a0c790c780c770c760c750c740c720c710c700c6c0c6b0c660c650c620c610c600c5f0c5e0c5d0c5c0c5b0c5a0c590c580c550c540c500c4f0c4a0c440c3f0c3e0c3a0c390c380c370c360c350c340c330c320c2e0c2d0c280c220c1c0c160c110c100c0f0c0e0c0d0c0c0c070c010bfb0bf50bf00bec0beb0bea0be90be30bdd0bd70bd20bcb0bca0bc90bc80b9e0b8c0b890b880b850b840b830b810b800b7f0b7e0b7b0b750b740b720b6f0b6e0b6b0b6a0b690b670b660b650b640b630b610b600b5f0b170b160b130b120b110b0f0b0e0b0d0b0c0b090b030b020b000afd0afc0afa0af90af80af70af50af40af30af20af10aef0aee0aed0aec0aeb0ae90ae30ae20ae10ae00adf0ade0adc0adb0ada0ad90ad70ad60ad50ad40ad30ad10ad00acf0ace0acd0acb0aca0ac90ac80a800a7f0a7c0a7b0a7a0a790a760a700a6f0a6a0a690a670a660a650a640a620a610a600a5f0a5e0a5c0a5b0a5a0a590a580a560a550a500a4f0a4e0a4d0a4c0a4b0a4a0a490a480a460a450a440a430a400a3f0a3e0a3b0a3a0a390a380a370a360a350a340a330a320a310a2d0a2c0a2b0a2a0a290a280a270a260a250a240a230a220a1f0a1e0a1d0a190a140a130a120a110a100a0f0a0e0a0d0a0c0a0b0a0709ce09cd09cc09c909c809c709c609c309c209bd09bc09bb09b909b809b509b409b009af09ab09aa09a909a809a709a609a509a309a209a109a0099d099b099a0997099609920991098c09870986098209810980097f097e097d097c097b097a09790976097509710970096b09650960095f095b095a0959095809570956095509540953094f094e09490943093e093d0938093709340933093209310930092f092e08ff08fe08fd08fa08f908f808f408f308ee08ed08ec08ea08e908e608e508e108e008dc08db08d708d608d508d408d308d208d108d008cf08ce08cb08c708c308c208bd08b708b208b108b008af08ae08ad08ac08ab08aa08a608a1089c08960890088b088a088908880887088608850884087f087a0874086e08680863086208610860085f085e08590853084d08470842083e083d083c083b083608330830082f082b082508240821081f081e081d081b081a0819081808160815081408130810080f080a080908080807080608050804080308020801080007fe07fd07fc07fb07f907f807f707f607f507f407f307f207f007ef07ee07ed07ea07e707e407df07de07d907d307ce07cd07cc07cb07ca07c907c807c707b207ac07a707a607a507a407a307a207a10790078a0784077f077e077d077c077b077a076f0769076307590758075707560751074b074507400739073807370736073507340733073207310730072f072e072d072c072b072a072907280727072607250724072307210720071f071b071a0719071807170716071507140713071207110710070f070e070d070c070b070a070907080707070607050704070307020701070006ff06fe06fd06fb06fa06f906f806f706f606f506f406f106f006ef06eb06ea06e506e406e006df06de06dd06dc06db06da06d906d806d706d406d306cf06ce06c906c306bd06b806b706b606b506b406b306b206a706a1069b06950690068f068e068d068c068b0680067a0674066a066906680662065c0656064906480642063c0637062e062d062c062b062a06070606060406030602060005ff05fe05fd05fb05f505f405f305f205f105f005ef05ee05ed05ec05eb05ea05e905e805e605e505e405e305e205e005df05da05d905d805d705d605d505d405d305d205d105d005cf05ce05cd05cc05cb05ca05c905c805c705c605c505c405c305c205c005bf05ba05b905b805b705b605b505b405b305b205b105b005af05ae05ad05ac05ab05aa05a805a705a605a505a405a205a105a0059f059e059c05970568056205610560055f055e055d055c055b055a0559055805570556055505540553055205510550054f054d054c05470546054505440543054205410540053f053e053d053c053b053a0539053805370536053505340533053205310530052f052e052d052c052b05270526052505240523052205210520051f051e051d051c051b051a0519051805170516051505140513051205110510050f050e050d050c050b050a050905080507050605050504050305020501050004ff04fe04fd04fc04fb04fa04f904f804f704f604f504f104f004ef04eb04ea04e904e704e604e504e404e304e204df04de04af04ac04ab04aa04a904a804a704a604a504a404a304a204a104a0049f049e049d049c049a04990498049704940493049204910490048f048e048d048c048b048a048904880487048604850484048304820481047f047e047d047c047b047a0479047804770476047504740473047204710470046f046e046d0469046804640463045e045d045a0459045804570456045504540453045204510450044d044c044804470442043c04370436043204310430042f042e042d042c042b042a042604250420041a04150414040f040e040a0409040804070406040503e603e003df03de03dd03dc03db03da03d903d803d703d603d503d403d303d103d003cf03ce03cd03cb03ca03c903c803c503c403c303c203c103c003bf03be03bd03bc03bb03ba03b903b803b703b603b503b403b303b203b003af03ae03ad03ac03ab03aa03a903a803a703a603a503a303a2039f039e039a0394038f038e038a038903880387038603850384038303820381037d03790373036d0367036203610360035f035e035d035c035b03560351034b0345033f033a033903380337033603350330032a0324031e03190314031303120310030e030d030b030a0309030703060305030202fc02fb02fa02f902f802f702f602f502f402f302f202f102f002ef02ee02ed02ec02eb02ea02e902e702e602e502e102e002df02de02dd02dc02db02da02d902d802d702d602d502d402d302d202d102d002cf02ce02cc02cb02ca02c902c802c702c602c502c402c302c202c102bf02be02bb02ba02b602b002aa02a502a402a302a202a102a0029f029e0295028f02890283027e027d027b027a0279027802670261025b025502540253025202460240023a0230022f022e02280222021c020f020e020d020c020b020a020902080207020602050204020302020201020001ff01fe01fd01fc01fb01fa01f801f701f601f501f201f101f001ef01ee01ed01ec01eb01ea01e901e801e701e601e501e401e301e201e101e001df01de01dd01dc01db01da01d901d801d701d601d501d401d301d201d001cf01cc01cb01c701c101bb01b601b501b401b301b201b101b001af01a0019a0194018e018c018b018a01890172016c0165016401630151014b01410140013f0133012d0120011f011901130104010301020101010000ff00fe00fd00fc00fb00fa00f900f800f700f600f500f400f300f200f100f000ef00ee00ed00ec00eb00ea00e900e800e700e600e500e400e300e200e100e000df00de00dd00dc00d900d800d700d300d200ce00cd00cc00c900c800c700c600c500c400c300c200c100c000bf00b700b100ab00a500a0009f009d009c009b009a0083007d00750074005c00510050003e00310030002a00240015000f

set_option maxRecDepth 100000 in
theorem bytesNat_stream : bytesNat selStreamData = STREAM := by decide +kernel

set_option maxRecDepth 100000 in
theorem bytesNat_table : bytesNat d180SelData = TABLE := by decide +kernel

theorem getD_toNat (l : List Byte) (i : Nat) (hi : i < l.length) :
    (l.getD i 0#8).toNat = (bytesNat l >>> (8 * i)) % 256 := by
  induction l generalizing i with
  | nil => simp at hi
  | cons b bs ih =>
    cases i with
    | zero =>
      simp only [List.getD_cons_zero, bytesNat, Nat.mul_zero, Nat.shiftRight_zero]
      have := b.isLt; omega
    | succ i =>
      simp only [List.getD_cons_succ, bytesNat]
      rw [ih i (by simp at hi; omega), Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
        show 8 * (i + 1) = 8 + 8 * i by omega, Nat.pow_add, ← Nat.div_div_eq_div_mul]
      congr 2
      have := b.isLt
      omega

def SL : Nat := 0xffee00
def SE : Nat := 0xfffff8
def SB : Nat := 0xfffd90
def NENT : Nat := 2300
def SENT : Nat := 9223372036854775808

/-- The stream dword at address `p` (`p ≥ SB`). -/
def dwAt (p : Nat) : Nat := (STREAM >>> (8 * (p - SB))) % 2 ^ 64

/-- Table entry `k`. -/
def tabAt (k : Nat) : Nat := (TABLE >>> (16 * k)) % 65536

/-- Decoder state at `Z` (word 9): read address `p`, buffer `b`, running value `acc`, entries written `n`,
leading zeros of the current code consumed so far `c`. -/
abbrev St := Nat × Nat × Nat × Nat × Nat

def stP (s : St) : Nat := s.1
def stB (s : St) : Nat := s.2.1
def stA (s : St) : Nat := s.2.2.1
def stN (s : St) : Nat := s.2.2.2.1
def stC (s : St) : Nat := s.2.2.2.2

/-- Value and new buffer of a code read with `c` leading zeros, the rest of the code at the top of `b1`. -/
def gX (c b1 : Nat) : Nat := b1 >>> (63 - c)
def gB (c b1 : Nat) : Nat := (b1 <<< (c + 1)) % 2 ^ 64

def refillOk (p n : Nat) : Bool :=
  decide (SB ≤ p) && decide (p + 8 ≤ SE) && decide (p % 8 = 0) && decide (SL + 2 * n ≤ p)

/-- One step from `Z`: a refill (only the sentinel left), one leading zero, or one code. -/
def sok (s : St) : Bool :=
  decide (stB s < 2 ^ 64) && decide (stA s < 2 ^ 64) && decide (stP s ≤ SE) && decide (stC s ≤ 62) &&
  (if stB s = SENT then refillOk (stP s) (stN s)
   else if stB s < SENT then decide (stC s < 62)
   else decide (stN s < NENT) && ((stA s + gX (stC s) (stB s)) % 2 ^ 64 % 65536 == tabAt (stN s)) &&
     decide (SL + 2 * stN s + 2 ≤ stP s))

def sfin (s : St) : Bool := decide (SENT < stB s) && (SL + 2 * (stN s + 1) == stP s)

def snext (s : St) : St :=
  if stB s = SENT then (stP s + 8, dwAt (stP s), stA s, stN s, stC s)
  else if stB s < SENT then (stP s, 2 * stB s % 2 ^ 64, stA s, stN s, stC s + 1)
  else (stP s, gB (stC s) (stB s), (stA s + gX (stC s) (stB s)) % 2 ^ 64, stN s + 1, 0)

def scyc (s : St) : Nat := if stB s = SENT then 3 else if stB s < SENT then 5 else 10

def chk : Nat → St → Nat → Bool
  | 0, _, _ => false
  | f + 1, s, c => sok s && decide (scyc s ≤ c) &&
      (if sfin s then stN (snext s) == NENT && c == scyc s
       else chk f (snext s) (c - scyc s))

def LOOP_CYCLES : Nat := 29358

def ST0 : St := (SB + 8, dwAt SB, 18446744073709551615, 0, 0)

theorem chk_ok : chk 10000 ST0 LOOP_CYCLES = true := by decide +kernel

/-! ### Model step lemmas -/

theorem sok_base {s : St} (h : sok s = true) :
    stB s < 2 ^ 64 ∧ stA s < 2 ^ 64 ∧ stP s ≤ SE ∧ stC s ≤ 62 := by
  unfold sok at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2⟩

theorem sok_ref {s : St} (h : sok s = true) (hs : stB s = SENT) : refillOk (stP s) (stN s) = true := by
  unfold sok at h
  simp only [Bool.and_eq_true] at h
  exact (if_pos hs).symm.trans h.2

theorem sok_zero {s : St} (h : sok s = true) (hs : stB s < SENT) : stC s < 62 := by
  unfold sok at h
  simp only [Bool.and_eq_true] at h
  have h2 := (if_pos hs).symm.trans ((if_neg (show ¬ stB s = SENT by omega)).symm.trans h.2)
  exact of_decide_eq_true h2

theorem sok_one {s : St} (h : sok s = true) (hs : SENT < stB s) :
    stN s < NENT ∧ (stA s + gX (stC s) (stB s)) % 2 ^ 64 % 65536 = tabAt (stN s) ∧
      SL + 2 * stN s + 2 ≤ stP s := by
  unfold sok at h
  simp only [Bool.and_eq_true] at h
  have h2 := (if_neg (show ¬ stB s < SENT by omega)).symm.trans
    ((if_neg (show ¬ stB s = SENT by omega)).symm.trans h.2)
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h2
  exact ⟨h2.1.1, h2.1.2, h2.2⟩

theorem snext_ref {s : St} (hs : stB s = SENT) :
    snext s = (stP s + 8, dwAt (stP s), stA s, stN s, stC s) := by
  unfold snext; exact if_pos hs

theorem snext_zero {s : St} (hs : stB s < SENT) :
    snext s = (stP s, 2 * stB s % 2 ^ 64, stA s, stN s, stC s + 1) := by
  unfold snext; exact (if_neg (show ¬ stB s = SENT by omega)).trans (if_pos hs)

theorem snext_one {s : St} (hs : SENT < stB s) :
    snext s = (stP s, gB (stC s) (stB s), (stA s + gX (stC s) (stB s)) % 2 ^ 64, stN s + 1, 0) := by
  unfold snext
  exact (if_neg (show ¬ stB s = SENT by omega)).trans (if_neg (show ¬ stB s < SENT by omega))

theorem scyc_ref {s : St} (hs : stB s = SENT) : scyc s = 3 := by unfold scyc; exact if_pos hs

theorem scyc_zero {s : St} (hs : stB s < SENT) : scyc s = 5 := by
  unfold scyc; exact (if_neg (show ¬ stB s = SENT by omega)).trans (if_pos hs)

theorem scyc_one {s : St} (hs : SENT < stB s) : scyc s = 10 := by
  unfold scyc
  exact (if_neg (show ¬ stB s = SENT by omega)).trans (if_neg (show ¬ stB s < SENT by omega))

theorem sfin_low {s : St} (hs : stB s ≤ SENT) : sfin s = false := by
  unfold sfin; simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; left; omega

theorem sfin_t {s : St} (hs : SENT < stB s) (hf : SL + 2 * (stN s + 1) = stP s) : sfin s = true := by
  unfold sfin; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]; exact ⟨hs, hf⟩

theorem sfin_f {s : St} (hf : SL + 2 * (stN s + 1) ≠ stP s) : sfin s = false := by
  unfold sfin; simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]; right; exact hf


/-! ### Instruction steppers -/


section steppers
variable {img : Image} {s : MachineState} {rd rs rt : Reg}

theorem step1 {i : Instruction} {t : MachineState} (hf : fetch img s = some i) (hs : ordinaryStep s i = some t)
    (hc : instructionCycles i = 1) : Steps img s 1 1 t :=
  Steps.of_eq (Steps.step hf hs (Steps.refl t)) rfl (by rw [hc])

theorem st_srli {sh : BitVec 6} (hf : fetch img s = some (.base (.SRLI rd rs sh))) :
    Steps img s 1 1 ((s.setReg rd (s.getReg rs >>> sh.toNat)).setPC (s.pc + 4#64)) :=
  step1 hf (by simp [ordinaryStep, execInstrBr, memoryArgumentsValid, memAccess]) rfl
theorem st_slli {sh : BitVec 6} (hf : fetch img s = some (.base (.SLLI rd rs sh))) :
    Steps img s 1 1 ((s.setReg rd (s.getReg rs <<< sh.toNat)).setPC (s.pc + 4#64)) :=
  step1 hf (by simp [ordinaryStep, execInstrBr, memoryArgumentsValid, memAccess]) rfl
theorem st_andi {i : BitVec 12} (hf : fetch img s = some (.base (.ANDI rd rs i))) :
    Steps img s 1 1 ((s.setReg rd (s.getReg rs &&& signExtend12 i)).setPC (s.pc + 4#64)) :=
  step1 hf (by simp [ordinaryStep, execInstrBr, memoryArgumentsValid, memAccess]) rfl
theorem st_addi {i : BitVec 12} (hf : fetch img s = some (.base (.ADDI rd rs i))) :
    Steps img s 1 1 ((s.setReg rd (s.getReg rs + signExtend12 i)).setPC (s.pc + 4#64)) :=
  step1 hf (by simp [ordinaryStep, execInstrBr, memoryArgumentsValid, memAccess]) rfl
theorem st_srl (hf : fetch img s = some (.base (.SRL rd rs rt))) :
    Steps img s 1 1 ((s.setReg rd (s.getReg rs >>> ((s.getReg rt).toNat % 64))).setPC (s.pc + 4#64)) :=
  step1 hf (by simp [ordinaryStep, execInstrBr, memoryArgumentsValid, memAccess]) rfl
theorem st_or (hf : fetch img s = some (.base (.OR rd rs rt))) :
    Steps img s 1 1 ((s.setReg rd (s.getReg rs ||| s.getReg rt)).setPC (s.pc + 4#64)) :=
  step1 hf (by simp [ordinaryStep, execInstrBr, memoryArgumentsValid, memAccess]) rfl
theorem st_add (hf : fetch img s = some (.base (.ADD rd rs rt))) :
    Steps img s 1 1 ((s.setReg rd (s.getReg rs + s.getReg rt)).setPC (s.pc + 4#64)) :=
  step1 hf (by simp [ordinaryStep, execInstrBr, memoryArgumentsValid, memAccess]) rfl
theorem st_lui {i : BitVec 20} (hf : fetch img s = some (.base (.LUI rd i))) :
    Steps img s 1 1 ((s.setReg rd (BitVec.signExtend 64 (BitVec.setWidth 32 i <<< 12))).setPC (s.pc + 4#64)) :=
  step1 hf (by simp [ordinaryStep, execInstrBr, memoryArgumentsValid, memAccess]) rfl
theorem st_bne_taken {o : BitVec 13} (hf : fetch img s = some (.base (.BNE rs rt o)))
    (hne : s.getReg rs ≠ s.getReg rt) : Steps img s 1 1 (s.setPC (s.pc + signExtend13 o)) :=
  step1 hf (by simp [ordinaryStep, execInstrBr, memoryArgumentsValid, memAccess, hne]) rfl
theorem st_bne_fall {o : BitVec 13} (hf : fetch img s = some (.base (.BNE rs rt o)))
    (heq : s.getReg rs = s.getReg rt) : Steps img s 1 1 (s.setPC (s.pc + 4#64)) :=
  step1 hf (by simp [ordinaryStep, execInstrBr, memoryArgumentsValid, memAccess, heq]) rfl
theorem st_jal {o : BitVec 21} (hf : fetch img s = some (.base (.JAL rd o))) :
    Steps img s 1 1 ((s.setReg rd (s.pc + 4#64)).setPC (s.pc + signExtend21 o)) :=
  step1 hf (by simp [ordinaryStep, execInstrBr, memoryArgumentsValid, memAccess]) rfl

theorem st_beq_taken {o : BitVec 13} (hf : fetch img s = some (.base (.BEQ rs rt o)))
    (heq : s.getReg rs = s.getReg rt) : Steps img s 1 1 (s.setPC (s.pc + signExtend13 o)) :=
  step1 hf (by simp [ordinaryStep, execInstrBr, memoryArgumentsValid, memAccess, heq]) rfl
theorem st_beq_fall {o : BitVec 13} (hf : fetch img s = some (.base (.BEQ rs rt o)))
    (hne : s.getReg rs ≠ s.getReg rt) : Steps img s 1 1 (s.setPC (s.pc + 4#64)) :=
  step1 hf (by simp [ordinaryStep, execInstrBr, memoryArgumentsValid, memAccess, hne]) rfl
theorem st_sub (hf : fetch img s = some (.base (.SUB rd rs rt))) :
    Steps img s 1 1 ((s.setReg rd (s.getReg rs - s.getReg rt)).setPC (s.pc + 4#64)) :=
  step1 hf (by simp [ordinaryStep, execInstrBr, memoryArgumentsValid, memAccess]) rfl
theorem st_sll (hf : fetch img s = some (.base (.SLL rd rs rt))) :
    Steps img s 1 1 ((s.setReg rd (s.getReg rs <<< ((s.getReg rt).toNat % 64))).setPC (s.pc + 4#64)) :=
  step1 hf (by simp [ordinaryStep, execInstrBr, memoryArgumentsValid, memAccess]) rfl
theorem st_blt_taken {o : BitVec 13} (hf : fetch img s = some (.base (.BLT rs rt o)))
    (h : BitVec.slt (s.getReg rs) (s.getReg rt) = true) : Steps img s 1 1 (s.setPC (s.pc + signExtend13 o)) :=
  step1 hf (by simp [ordinaryStep, execInstrBr, memoryArgumentsValid, memAccess, h]) rfl
theorem st_blt_fall {o : BitVec 13} (hf : fetch img s = some (.base (.BLT rs rt o)))
    (h : BitVec.slt (s.getReg rs) (s.getReg rt) = false) : Steps img s 1 1 (s.setPC (s.pc + 4#64)) :=
  step1 hf (by simp [ordinaryStep, execInstrBr, memoryArgumentsValid, memAccess, h]) rfl
theorem st_ld {o : BitVec 12} (hf : fetch img s = some (.base (.LD rd rs o)))
    (hv : accessValid (s.getReg rs + signExtend12 o) 8 = true) :
    Steps img s 1 1 ((s.setReg rd (s.getMem (s.getReg rs + signExtend12 o))).setPC (s.pc + 4#64)) :=
  step1 hf (by simp [ordinaryStep, execInstrBr, memoryArgumentsValid, memAccess, hv]) rfl

end steppers


@[simp] theorem pc_setPC' (s : MachineState) (v : Word) : (s.setPC v).pc = v := rfl

theorem fetchI {img : Image} {pc : Word} {code : List (BitVec 32)} (hcode : CodeAt img pc code)
    (idx : Nat) (w : BitVec 32) (hw : code[idx]? = some w) {i : Instruction} (hd : decodeInstruction w = some i)
    (s : MachineState) (hpc : s.pc = pc + BitVec.ofNat 64 (4 * idx)) : fetch img s = some i := by
  rw [CodeAt.fetch_at hcode idx w hw s hpc, hd]

/-! ### Bytes of a halfword store -/

theorem getByte_setHalfword (s : MachineState) (b a : Word) (h : BitVec 16) (hb : b.toNat % 2 = 0) :
    (s.setHalfword b h).getByte a =
      if a.toNat = b.toNat then h.extractLsb' 0 8
      else if a.toNat = b.toNat + 1 then h.extractLsb' 8 8 else s.getByte a := by
  have ha := alignToDword_add_byteOffset a
  have hb' := alignToDword_add_byteOffset b
  have hoa := byteOffset_lt_8 a
  have hob := byteOffset_lt_8 b
  have hal8 := alignToDword_toNat a
  have hbl8 := alignToDword_toNat b
  simp only [MachineState.getByte, MachineState.setHalfword]
  by_cases hal : alignToDword a = alignToDword b
  · rw [hal, MachineState.getMem_setMem_eq]
    have hal' := congrArg BitVec.toNat hal
    have hbo : byteOffset b % 2 = 0 := by omega
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [extractByte_getLsbD, replaceHalfword_getLsbD _ _ _ (by omega) _ (by omega)]
    split_ifs with h1 h2 h3 h3 <;> simp [hi] <;> first | omega | (congr 1; omega) | skip
    all_goals (rw [← BitVec.getLsbD_eq_getElem, extractByte_getLsbD]; simp [hi])
  · rw [MachineState.getMem_setMem_ne hal]
    have hal' : (alignToDword a).toNat ≠ (alignToDword b).toNat := fun h => hal (BitVec.eq_of_toNat_eq h)
    rw [if_neg (by omega), if_neg (by omega)]

/-! ### Decoder code -/

/-- Words `0..21` (before the tail `jal` to `init_tables`, the last word). -/
def decA : List (BitVec 32) := [
  0x00010313#32, 0x00fff137#32, 0xe0010113#32, 0x00010293#32, 0xfff00393#32, 0x03f39f13#32,
  0x03f00e93#32, 0x00033e03#32, 0x00830313#32, 0xffee0ce3#32, 0x000e4863#32, 0x001e1e13#32,
  0xfffe8e93#32, 0xff1ff06f#32, 0x01de5fb3#32, 0x41d00eb3#32, 0x01de1e33#32, 0x01f383b3#32,
  0x00729023#32, 0x00228293#32, 0x03f00e93#32, 0xfc6298e3#32]

theorem d_mv6 : decodeInstruction 0x00010313#32 = some (.base (.ADDI .x6 .x2 0#12)) := rfl
theorem d_lui2 : decodeInstruction 0x00fff137#32 = some (.base (.LUI .x2 0xfff#20)) := rfl
theorem d_addi2 : decodeInstruction 0xe0010113#32 = some (.base (.ADDI .x2 .x2 3584#12)) := rfl
theorem d_mv5 : decodeInstruction 0x00010293#32 = some (.base (.ADDI .x5 .x2 0#12)) := rfl
theorem d_li7 : decodeInstruction 0xfff00393#32 = some (.base (.ADDI .x7 .x0 4095#12)) := rfl
theorem d_sent : decodeInstruction 0x03f39f13#32 = some (.base (.SLLI .x30 .x7 63#6)) := rfl
theorem d_li29 : decodeInstruction 0x03f00e93#32 = some (.base (.ADDI .x29 .x0 63#12)) := rfl
theorem d_ld : decodeInstruction 0x00033e03#32 = some (.base (.LD .x28 .x6 0#12)) := rfl
theorem d_inc6 : decodeInstruction 0x00830313#32 = some (.base (.ADDI .x6 .x6 8#12)) := rfl
theorem d_beqR : decodeInstruction 0xffee0ce3#32 = some (.base (.BEQ .x28 .x30 8184#13)) := rfl
theorem d_blt : decodeInstruction 0x000e4863#32 = some (.base (.BLT .x28 .x0 16#13)) := rfl
theorem d_shl : decodeInstruction 0x001e1e13#32 = some (.base (.SLLI .x28 .x28 1#6)) := rfl
theorem d_dec29 : decodeInstruction 0xfffe8e93#32 = some (.base (.ADDI .x29 .x29 4095#12)) := rfl
theorem d_jZ : decodeInstruction 0xff1ff06f#32 = some (.base (.JAL .x0 2097136#21)) := rfl
theorem d_srl : decodeInstruction 0x01de5fb3#32 = some (.base (.SRL .x31 .x28 .x29)) := rfl
theorem d_neg : decodeInstruction 0x41d00eb3#32 = some (.base (.SUB .x29 .x0 .x29)) := rfl
theorem d_sll : decodeInstruction 0x01de1e33#32 = some (.base (.SLL .x28 .x28 .x29)) := rfl
theorem d_add31 : decodeInstruction 0x01f383b3#32 = some (.base (.ADD .x7 .x7 .x31)) := rfl
theorem d_sh : decodeInstruction 0x00729023#32 = some (.base (.SH .x5 .x7 0#12)) := rfl
theorem d_inc5 : decodeInstruction 0x00228293#32 = some (.base (.ADDI .x5 .x5 2#12)) := rfl
theorem d_bneZ : decodeInstruction 0xfc6298e3#32 = some (.base (.BNE .x5 .x6 8144#13)) := rfl

theorem lo_byte (X : Nat) : X % 65536 % 256 = X % 256 := Nat.mod_mod_of_dvd _ (by decide)
theorem hi_byte (X : Nat) : ((X % 65536) >>> 8) % 256 = (X >>> 8) % 256 := by
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, show (2 : Nat) ^ 8 = 256 from rfl,
    show (65536 : Nat) = 256 * 256 from rfl, Nat.mod_mul_right_div_self, Nat.mod_mod]

/-! ### Invariants -/

def CLOB : List Reg := [.x2, .x5, .x6, .x7, .x28, .x29, .x30, .x31]

/-- The stream is in place at `SB = 0xfffd90`. -/
def StreamAt (s : MachineState) : Prop :=
  ∀ i < 616, (s.getByte (BitVec.ofNat 64 (SB + i))).toNat = (STREAM >>> (8 * i)) % 256

/-- Memory after `n` entries: table prefix written, the rest of the top range untouched, nothing else changed. -/
structure MemInv (s0 : MachineState) (n : Nat) (t : MachineState) : Prop where
  done : ∀ i < 2 * n, (t.getByte (BitVec.ofNat 64 (SL + i))).toNat = (TABLE >>> (8 * i)) % 256
  rest : ∀ a : Word, SL + 2 * n ≤ a.toNat → a.toNat < SE → t.getByte a = s0.getByte a
  out : MemEqOutside [(SL, SE)] s0 t

theorem MemInv.of_getMem {s0 t t' : MachineState} {n : Nat} (h : MemInv s0 n t)
    (hm : ∀ a, t'.getMem a = t.getMem a) : MemInv s0 n t' :=
  ⟨fun i hi => by unfold MachineState.getByte; rw [hm]; exact h.done i hi,
    fun a h1 h2 => by unfold MachineState.getByte; rw [hm]; exact h.rest a h1 h2,
    fun a ha => by rw [hm]; exact h.out a ha⟩

theorem gR (u : MachineState) (r r' : Reg) (v p : Word) (h : r' ≠ r) :
    ((u.setReg r v).setPC p).getReg r' = u.getReg r' := by
  rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm h)]
theorem gR' (u : MachineState) (r : Reg) (v p : Word) (h : r ≠ .x0) :
    ((u.setReg r v).setPC p).getReg r = v := by
  rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq h]
theorem gM (u : MachineState) (r : Reg) (v p a : Word) : ((u.setReg r v).setPC p).getMem a = u.getMem a := by
  rw [MachineState.getMem_setPC, MachineState.getMem_setReg]

theorem storeStep {s0 u : MachineState} {n v : Nat} (hn : n < NENT) (hv : v % 65536 = tabAt n)
    (hm : MemInv s0 n u) :
    MemInv s0 (n + 1) (u.setHalfword (BitVec.ofNat 64 (SL + 2 * n)) ((BitVec.ofNat 64 v).truncate 16)) := by
  have hn' : n < 2300 := hn
  have hbn : (BitVec.ofNat 64 (SL + 2 * n)).toNat = SL + 2 * n := by
    rw [BitVec.toNat_ofNat]; unfold SL; omega
  have hbe : (BitVec.ofNat 64 (SL + 2 * n)).toNat % 2 = 0 := by rw [hbn]; unfold SL; omega
  have hh : ((BitVec.ofNat 64 v).truncate 16).toNat = tabAt n := by
    rw [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat, ← hv]
    rw [Nat.mod_mod_of_dvd _ (by decide : 2 ^ 16 ∣ 2 ^ 64)]; rfl
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    rw [getByte_setHalfword _ _ _ _ hbe, hbn]
    have hai : (BitVec.ofNat 64 (SL + i)).toNat = SL + i := by rw [BitVec.toNat_ofNat]; unfold SL; omega
    rw [hai]
    by_cases hi1 : i = 2 * n
    · subst hi1
      rw [if_pos rfl, BitVec.extractLsb'_toNat, hh]
      unfold tabAt
      rw [show (8 * (2 * n)) = 16 * n by omega, ← lo_byte (TABLE >>> (16 * n))]
      simp only [Nat.shiftRight_zero]; try omega
    · rw [if_neg (by omega)]
      by_cases hi2 : i = 2 * n + 1
      · subst hi2
        rw [if_pos (by omega), BitVec.extractLsb'_toNat, hh]
        unfold tabAt
        rw [show 8 * (2 * n + 1) = 16 * n + 8 by omega, Nat.shiftRight_add, ← hi_byte (TABLE >>> (16 * n))]
      · rw [if_neg (by omega)]; exact hm.done i (by omega)
  · intro a ha1 ha2
    rw [getByte_setHalfword _ _ _ _ hbe, hbn, if_neg (by omega), if_neg (by omega)]
    exact hm.rest a (by omega) ha2
  · intro a ha
    have ha' := ha (SL, SE) (by simp)
    rw [getMem_setHalfword_ne]
    · exact hm.out a ha
    · intro heq
      have := congrArg BitVec.toNat heq
      rw [alignToDword_toNat, hbn] at this
      unfold SL at ha' this; ((try unfold SE at *); omega)

/-! ### The run-of-ones loop (words 9..14) -/

theorem sx4095 : signExtend12 4095#12 = -1#64 := by decide +kernel

theorem dec_one (j : Nat) : BitVec.ofNat 64 (j + 1) + -1#64 = BitVec.ofNat 64 j := by
  rw [← BitVec.sub_eq_add_neg, BitVec.ofNat_add]; simp


theorem pc_add (base a b c : Word) (h : a + b = c) : base + a + b = base + c := by rw [BitVec.add_assoc, h]

theorem sx4089 : signExtend12 4089#12 = -7#64 := by decide +kernel

theorem ofNat_add_mod (x y : Nat) :
    BitVec.ofNat 64 x + BitVec.ofNat 64 y = BitVec.ofNat 64 ((x + y) % 2 ^ 64) := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

theorem addr_step (k : Nat) (hk : k ≤ NENT) :
    BitVec.ofNat 64 (SL + 2 * k) + 2#64 = BitVec.ofNat 64 (SL + 2 * (k + 1)) := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; unfold SL NENT at *; omega

/-! ### One token (words 5..20 and 22..27) -/


theorem neg1_lit : (0#64 : Word) + -1#64 = BitVec.ofNat 64 18446744073709551615 := by decide


/-! ### Word arithmetic facts -/

theorem ofNat_ne {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : a ≠ b) :
    BitVec.ofNat 64 a ≠ BitVec.ofNat 64 b := by
  intro e; apply h; have := congrArg BitVec.toNat e; simp only [BitVec.toNat_ofNat] at this; omega

theorem slt0 (b : Nat) (hb : b < 2 ^ 64) : (BitVec.ofNat 64 b).slt 0#64 = decide (SENT ≤ b) := by
  unfold SENT
  rw [BitVec.slt, BitVec.toInt_eq_toNat_cond]
  simp only [BitVec.toNat_ofNat, BitVec.toInt_zero]
  rw [Nat.mod_eq_of_lt hb]
  by_cases h : 2 * b < 2 ^ 64
  · rw [if_pos h]; simp only [decide_eq_decide]; omega
  · rw [if_neg h]; simp only [decide_eq_decide]; omega

theorem shl1 (b : Nat) (hb : b < 2 ^ 64) :
    BitVec.ofNat 64 b <<< (1#6).toNat = BitVec.ofNat 64 (2 * b % 2 ^ 64) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt hb]; simp only [Nat.mod_mod]; congr 1; show b * 2 ^ 1 = 2 * b; omega

theorem dec29 (c : Nat) (hc : c < 63) :
    BitVec.ofNat 64 (63 - c) + signExtend12 4095#12 = BitVec.ofNat 64 (63 - (c + 1)) := by
  rw [sx4095, show 63 - c = (63 - (c + 1)) + 1 by omega, dec_one]

theorem srl_amt (c : Nat) (hc : c ≤ 63) : (BitVec.ofNat 64 (63 - c)).toNat % 64 = 63 - c := by
  rw [BitVec.toNat_ofNat]; omega

theorem neg_amt (c : Nat) (hc : c ≤ 62) : (0#64 - BitVec.ofNat 64 (63 - c)).toNat % 64 = c + 1 := by
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; simp only [BitVec.toNat_ofNat]; omega

theorem srl_val (b1 c : Nat) (hb : b1 < 2 ^ 64) :
    BitVec.ofNat 64 b1 >>> (63 - c) = BitVec.ofNat 64 (gX c b1) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, gX]
  rw [Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.shiftRight_le _ _) hb)]

theorem sll_val (b1 c : Nat) (hb : b1 < 2 ^ 64) :
    BitVec.ofNat 64 b1 <<< (c + 1) = BitVec.ofNat 64 (gB c b1) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, gB]
  rw [Nat.mod_eq_of_lt hb, Nat.mod_mod]

theorem sent_val : (BitVec.ofNat 64 18446744073709551615) <<< (63#6).toNat = BitVec.ofNat 64 SENT := by
  unfold SENT; decide

theorem byte_of_dw (X j : Nat) (hj : j < 8) : ((X % 2 ^ 64) >>> (j * 8)) % 2 ^ 8 = (X >>> (j * 8)) % 2 ^ 8 := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  by_cases hi : i < 8
  · simp only [hi, decide_true, Bool.true_and]
    simp [show j * 8 + i < 64 by omega]
  · simp [hi]

/-! ### Reading the stream -/

theorem eq_of_bytes {w1 w2 : Word}
    (h : ∀ j, j < 8 → extractByte w1 j = extractByte w2 j) : w1 = w2 := by
  apply BitVec.eq_of_getLsbD_eq
  intro p hp
  have hmod : p % 8 < 8 := Nat.mod_lt _ (by decide)
  have h2 : p / 8 * 8 + p % 8 = p := by omega
  have hbit := congrArg (fun bb => bb.getLsbD (p % 8)) (h (p / 8) (by omega))
  simp only [extractByte, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, h2, hmod,
    decide_true, Bool.true_and, BitVec.truncate_eq_setWidth] at hbit
  exact hbit

theorem streamByte {s0 u : MachineState} {n p : Nat} (hS : StreamAt s0) (hm : MemInv s0 n u)
    (h1 : SL + 2 * n ≤ p) (h2 : SB ≤ p) (h3 : p < SE) :
    (u.getByte (BitVec.ofNat 64 p)).toNat = (STREAM >>> (8 * (p - SB))) % 256 := by
  have hp : (BitVec.ofNat 64 p).toNat = p := by rw [BitVec.toNat_ofNat]; ((try unfold SE at *); omega)
  rw [hm.rest _ (by rw [hp]; exact h1) (by rw [hp]; exact h3)]
  have := hS (p - SB) (by unfold SB at h2 ⊢; ((try unfold SE at *); omega))
  rw [show SB + (p - SB) = p by omega] at this
  exact this

theorem readDw {s0 u : MachineState} {n p : Nat} (hS : StreamAt s0) (hm : MemInv s0 n u)
    (h1 : SL + 2 * n ≤ p) (h2 : SB ≤ p) (h3 : p + 8 ≤ SE) (h4 : p % 8 = 0) :
    u.getMem (BitVec.ofNat 64 p) = BitVec.ofNat 64 (dwAt p) := by
  apply eq_of_bytes
  intro j hj
  have hb := streamByte hS hm (p := p + j) (by omega) (by omega) (by omega)
  have ha : alignToDword (BitVec.ofNat 64 (p + j)) = BitVec.ofNat 64 p := by
    apply BitVec.eq_of_toNat_eq; rw [alignToDword_toNat]; simp only [BitVec.toNat_ofNat]; omega
  have ho : byteOffset (BitVec.ofNat 64 (p + j)) = j := by
    rw [byteOffset_eq]; simp only [BitVec.toNat_ofNat]; omega
  unfold MachineState.getByte at hb; rw [ha, ho] at hb
  apply BitVec.eq_of_toNat_eq
  rw [hb]
  unfold extractByte dwAt
  generalize STREAM = X
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat]
  rw [Nat.mod_mod_of_dvd _ (by decide : 2 ^ 64 ∣ 2 ^ 64), byte_of_dw _ _ hj, ← Nat.shiftRight_add]
  rw [show 8 * (p + j - SB) = 8 * (p - SB) + j * 8 by omega]; rfl

/-! ### Loop invariant, refill and one event -/

structure LInv (s0 : MachineState) (st : St) (t : MachineState) : Prop where
  x5 : t.getReg .x5 = BitVec.ofNat 64 (SL + 2 * stN st)
  x6 : t.getReg .x6 = BitVec.ofNat 64 (stP st)
  x7 : t.getReg .x7 = BitVec.ofNat 64 (stA st)
  x28 : t.getReg .x28 = BitVec.ofNat 64 (stB st)
  x29 : t.getReg .x29 = BitVec.ofNat 64 (63 - stC st)
  x30 : t.getReg .x30 = BitVec.ofNat 64 SENT
  x2 : t.getReg .x2 = SEL_BASE
  regs : RegsPreserved CLOB s0 t
  mem : MemInv s0 (stN st) t

theorem LInv.mk' {s0 u t : MachineState} {st st' : St} (hi : LInv s0 st u)
    (h5 : t.getReg .x5 = BitVec.ofNat 64 (SL + 2 * stN st')) (h6 : t.getReg .x6 = BitVec.ofNat 64 (stP st'))
    (h7 : t.getReg .x7 = BitVec.ofNat 64 (stA st')) (h28 : t.getReg .x28 = BitVec.ofNat 64 (stB st'))
    (h29 : t.getReg .x29 = BitVec.ofNat 64 (63 - stC st'))
    (hr : ∀ r, r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x28 → r ≠ .x29 → r ≠ .x31 → t.getReg r = u.getReg r)
    (hm : MemInv s0 (stN st') t) : LInv s0 st' t := by
  refine ⟨h5, h6, h7, h28, h29, ?_, ?_, ?_, hm⟩
  · rw [hr _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hi.x30
  · rw [hr _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hi.x2
  · intro r hr'
    have hr'' := hr'
    simp only [CLOB, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr''
    obtain ⟨_, n5, n6, n7, n28, n29, _, n31⟩ := hr''
    rw [hr r n5 n6 n7 n28 n29 n31]; exact hi.regs r hr'

theorem LInv.mk2 {s0 u t : MachineState} {st : St} {p b acc n c : Nat} (hi : LInv s0 st u)
    (h5 : t.getReg .x5 = BitVec.ofNat 64 (SL + 2 * n)) (h6 : t.getReg .x6 = BitVec.ofNat 64 p)
    (h7 : t.getReg .x7 = BitVec.ofNat 64 acc) (h28 : t.getReg .x28 = BitVec.ofNat 64 b)
    (h29 : t.getReg .x29 = BitVec.ofNat 64 (63 - c))
    (hr : ∀ r, r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x28 → r ≠ .x29 → r ≠ .x31 → t.getReg r = u.getReg r)
    (hm : MemInv s0 n t) : LInv s0 (p, b, acc, n, c) t := hi.mk' h5 h6 h7 h28 h29 hr hm

theorem dwAt_lt (p : Nat) : dwAt p < 2 ^ 64 := Nat.mod_lt _ (by decide)

theorem refill {img : Image} {base : Word} (hA : CodeAt img base decA) (s0 : MachineState) (hS : StreamAt s0)
    (u : MachineState) (n p : Nat) (hpc : u.pc = base + 28#64) (h6 : u.getReg .x6 = BitVec.ofNat 64 p)
    (hm : MemInv s0 n u) (hok : refillOk p n = true) :
    ∃ t, Steps img u 2 2 t ∧ t.pc = base + 36#64 ∧ t.getReg .x28 = BitVec.ofNat 64 (dwAt p) ∧
      t.getReg .x6 = BitVec.ofNat 64 (p + 8) ∧ (∀ r, r ≠ .x28 → r ≠ .x6 → t.getReg r = u.getReg r) ∧
      (∀ a, t.getMem a = u.getMem a) := by
  unfold refillOk at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hok
  have h0e : signExtend12 0#12 = 0#64 := by decide
  have hpn : (BitVec.ofNat 64 p).toNat = p := by rw [BitVec.toNat_ofNat]; ((try unfold SE at *); omega)
  have hv : accessValid (u.getReg .x6 + signExtend12 0#12) 8 = true := by
    rw [h6, h0e, BitVec.add_zero]
    exact accessValid_of_nat _ _ (by rw [hpn]; unfold MEMORY_BYTES; ((try unfold SE at *); omega)) (by rw [hpn]; ((try unfold SE at *); omega))
  have e1 := st_ld (fetchI hA 7 _ rfl d_ld u (by rw [hpc]; try rfl)) hv
  rw [h6, h0e, BitVec.add_zero, readDw hS hm h4 h1 h2 h3] at e1
  generalize hu1 : (u.setReg .x28 (BitVec.ofNat 64 (dwAt p))).setPC (u.pc + 4#64) = u1 at e1
  have p1 : u1.pc = base + BitVec.ofNat 64 (4 * 8) := by
    rw [← hu1, pc_setPC', hpc]; exact pc_add _ _ _ _ (by decide)
  have e2 := st_addi (fetchI hA 8 _ rfl d_inc6 u1 p1)
  refine ⟨_, Steps.of_eq (e1.trans e2) rfl rfl, ?_, ?_, ?_, ?_, ?_⟩
  · rw [pc_setPC', p1]; exact pc_add _ _ _ _ (by decide)
  · rw [gR _ _ _ _ _ (by decide), ← hu1, gR' _ _ _ _ (by decide)]
  · rw [gR' _ _ _ _ (by decide), ← hu1, gR _ _ _ _ _ (by decide), h6,
      show signExtend12 8#12 = BitVec.ofNat 64 8 from by decide, ofNat_add_mod]
    congr 1; ((try unfold SE at *); omega)
  · intro r a1 a2; rw [gR _ _ _ _ _ a2, ← hu1, gR _ _ _ _ _ a1]
  · intro a; rw [gM, ← hu1, gM]

/-! ### One step from `Z` (word 9) -/

theorem lt64_of_le24 {p : Nat} (h : p ≤ SE) : p < 2 ^ 64 := by ((try unfold SE at *); omega)
theorem sl_lt64 {n : Nat} (h : n < NENT) : SL + 2 * (n + 1) < 2 ^ 64 := by unfold SL NENT at *; omega
theorem sent_lt : SENT < 2 ^ 64 := by unfold SENT; decide
theorem li63 : (0#64 : Word) + signExtend12 63#12 = BitVec.ofNat 64 (63 - 0) := by decide
theorem sl_toNat {n : Nat} (h : n < NENT) : (BitVec.ofNat 64 (SL + 2 * n)).toNat = SL + 2 * n := by
  rw [BitVec.toNat_ofNat]; unfold SL NENT at *; omega
theorem av_sl {n : Nat} (h : n < NENT) : accessValid (BitVec.ofNat 64 (SL + 2 * n)) 2 = true := by
  have := sl_toNat h
  exact accessValid_of_nat _ _ (by rw [this]; unfold SL NENT MEMORY_BYTES at *; omega) (by rw [this]; unfold SL; omega)
theorem se0 : signExtend12 0#12 = 0#64 := by decide
theorem se2 : signExtend12 2#12 = 2#64 := by decide

-- Refill step: only the sentinel is left.
set_option maxRecDepth 100000 in
theorem rRun {img : Image} {base : Word} (hA : CodeAt img base decA)
    (s0 : MachineState) (hS : StreamAt s0) (p b acc n c : Nat) (u : MachineState) (hpc : u.pc = base + 36#64)
    (hi : LInv s0 (p, b, acc, n, c) u) (hok : sok (p, b, acc, n, c) = true) (hs : b = SENT) :
    ∃ u', Steps img u 3 3 u' ∧ u'.pc = base + 36#64 ∧ LInv s0 (p + 8, dwAt p, acc, n, c) u' := by
  have hi6 : u.getReg .x6 = BitVec.ofNat 64 p := hi.x6
  have hi28 : u.getReg .x28 = BitVec.ofNat 64 b := hi.x28
  have hx30 : u.getReg .x30 = BitVec.ofNat 64 SENT := hi.x30
  have him : MemInv s0 n u := hi.mem
  have f1 := st_beq_taken (fetchI hA 9 _ rfl d_beqR u (by rw [hpc]; try rfl)) (by rw [hi28, hx30, hs])
  generalize hw1 : u.setPC (u.pc + signExtend13 8184#13) = w1 at f1
  have pw1 : w1.pc = base + 28#64 := by rw [← hw1, pc_setPC', hpc]; exact pc_add _ _ _ _ (by decide)
  have rw1 : ∀ r, w1.getReg r = u.getReg r := fun r => by rw [← hw1, MachineState.getReg_setPC]
  have mw1 : ∀ a, w1.getMem a = u.getMem a := fun a => by rw [← hw1, MachineState.getMem_setPC]
  obtain ⟨t, f2, pt, h28t, h6t, hrt, hmt⟩ := refill hA s0 hS w1 n p pw1 (by rw [rw1, hi6])
    (him.of_getMem mw1) (sok_ref hok hs)
  refine ⟨t, Steps.of_eq (f1.trans f2) rfl rfl, pt, ?_⟩
  refine hi.mk2 ?_ h6t ?_ h28t ?_ ?_ (him.of_getMem fun a => by rw [hmt, mw1])
  · rw [hrt _ (by decide) (by decide), rw1]; exact hi.x5
  · rw [hrt _ (by decide) (by decide), rw1]; exact hi.x7
  · rw [hrt _ (by decide) (by decide), rw1]; exact hi.x29
  · intro r a5 a6 a7 a28 a29 a31; rw [hrt r a28 a6, rw1]

-- Zero step: one leading zero.
set_option maxRecDepth 100000 in
theorem zRun {img : Image} {base : Word} (hA : CodeAt img base decA)
    (s0 : MachineState) (p b acc n c : Nat) (u : MachineState) (hpc : u.pc = base + 36#64)
    (hi : LInv s0 (p, b, acc, n, c) u) (hok : sok (p, b, acc, n, c) = true) (hs : b < SENT) :
    ∃ u', Steps img u 5 5 u' ∧ u'.pc = base + 36#64 ∧ LInv s0 (p, 2 * b % 2 ^ 64, acc, n, c + 1) u' := by
  have hi28 : u.getReg .x28 = BitVec.ofNat 64 b := hi.x28
  have hi29 : u.getReg .x29 = BitVec.ofNat 64 (63 - c) := hi.x29
  have hx30 : u.getReg .x30 = BitVec.ofNat 64 SENT := hi.x30
  have him : MemInv s0 n u := hi.mem
  obtain ⟨hb, -, -, -⟩ := sok_base hok
  have hb : b < 2 ^ 64 := hb
  have hc : c < 62 := sok_zero hok hs
  have hx0 : ∀ t : MachineState, t.getReg .x0 = 0#64 := fun t => rfl
  have e0 := st_beq_fall (fetchI hA 9 _ rfl d_beqR u (by rw [hpc]; try rfl))
    (by rw [hi28, hx30]; exact ofNat_ne hb sent_lt (by omega))
  generalize hu0 : u.setPC (u.pc + 4#64) = u0 at e0
  have p0 : u0.pc = base + BitVec.ofNat 64 (4 * 10) := by
    rw [← hu0, pc_setPC', hpc]; exact pc_add _ _ _ _ (by decide)
  have r0 : ∀ r, u0.getReg r = u.getReg r := fun r => by rw [← hu0, MachineState.getReg_setPC]
  have e1 := st_blt_fall (fetchI hA 10 _ rfl d_blt u0 p0)
    (by rw [r0, r0, hi28, hx0, slt0 _ hb]; exact decide_eq_false (by omega))
  generalize hu1 : u0.setPC (u0.pc + 4#64) = u1 at e1
  have p1 : u1.pc = base + BitVec.ofNat 64 (4 * 11) := by
    rw [← hu1, pc_setPC', p0]; exact pc_add _ _ _ _ (by decide)
  have e2 := st_slli (fetchI hA 11 _ rfl d_shl u1 p1)
  generalize hu2 : (u1.setReg .x28 (u1.getReg .x28 <<< (1#6).toNat)).setPC (u1.pc + 4#64) = u2 at e2
  have p2 : u2.pc = base + BitVec.ofNat 64 (4 * 12) := by
    rw [← hu2, pc_setPC', p1]; exact pc_add _ _ _ _ (by decide)
  have e3 := st_addi (fetchI hA 12 _ rfl d_dec29 u2 p2)
  generalize hu3 : (u2.setReg .x29 (u2.getReg .x29 + signExtend12 4095#12)).setPC (u2.pc + 4#64) = u3 at e3
  have p3 : u3.pc = base + BitVec.ofNat 64 (4 * 13) := by
    rw [← hu3, pc_setPC', p2]; exact pc_add _ _ _ _ (by decide)
  have hr3 : ∀ r, r ≠ .x28 → r ≠ .x29 → u3.getReg r = u.getReg r := by
    intro r a1 a2
    rw [← hu3, gR _ _ _ _ _ a2, ← hu2, gR _ _ _ _ _ a1, ← hu1, MachineState.getReg_setPC, r0]
  have hm3 : ∀ a, u3.getMem a = u.getMem a := by
    intro a; rw [← hu3, gM, ← hu2, gM, ← hu1, MachineState.getMem_setPC, ← hu0, MachineState.getMem_setPC]
  have h28_3 : u3.getReg .x28 = BitVec.ofNat 64 (2 * b % 2 ^ 64) := by
    rw [← hu3, gR _ _ _ _ _ (by decide), ← hu2, gR' _ _ _ _ (by decide), ← hu1, MachineState.getReg_setPC,
      r0, hi28, shl1 _ hb]
  have h29_3 : u3.getReg .x29 = BitVec.ofNat 64 (63 - (c + 1)) := by
    rw [← hu3, gR' _ _ _ _ (by decide), ← hu2, gR _ _ _ _ _ (by decide), ← hu1, MachineState.getReg_setPC,
      r0, hi29, dec29 _ (by omega)]
  have e4 := st_jal (fetchI hA 13 _ rfl d_jZ u3 p3)
  rw [show u3.setReg .x0 (u3.pc + 4#64) = u3 from rfl] at e4
  generalize hu4 : u3.setPC (u3.pc + signExtend21 2097136#21) = u4 at e4
  have p4 : u4.pc = base + 36#64 := by
    rw [← hu4, pc_setPC', p3]; exact pc_add _ _ _ _ (by decide)
  have r4 : ∀ r, u4.getReg r = u3.getReg r := fun r => by rw [← hu4, MachineState.getReg_setPC]
  refine ⟨u4, Steps.of_eq (e0.trans (e1.trans (e2.trans (e3.trans e4)))) rfl rfl, p4, ?_⟩
  refine hi.mk2 ?_ ?_ ?_ ?_ ?_ ?_ (him.of_getMem fun a => by rw [← hu4, MachineState.getMem_setPC, hm3])
  · rw [r4, hr3 _ (by decide) (by decide)]; exact hi.x5
  · rw [r4, hr3 _ (by decide) (by decide)]; exact hi.x6
  · rw [r4, hr3 _ (by decide) (by decide)]; exact hi.x7
  · rw [r4, h28_3]
  · rw [r4, h29_3]
  · intro r a5 a6 a7 a28 a29 a31; rw [r4, hr3 r a28 a29]

-- Code step: the top bit is set, the code's value bits are at the top of the buffer.
set_option maxRecDepth 100000 in
theorem oRun {img : Image} {base : Word} (hA : CodeAt img base decA)
    (s0 : MachineState) (p b acc n c : Nat) (u : MachineState) (hpc : u.pc = base + 36#64)
    (hi : LInv s0 (p, b, acc, n, c) u) (hok : sok (p, b, acc, n, c) = true) (hs : SENT < b) :
    ∃ u', Steps img u 10 10 u' ∧
      u'.pc = (if SL + 2 * (n + 1) = p then base + 88#64 else base + 36#64) ∧
      LInv s0 (p, gB c b, (acc + gX c b) % 2 ^ 64, n + 1, 0) u' := by
  have hi5 : u.getReg .x5 = BitVec.ofNat 64 (SL + 2 * n) := hi.x5
  have hi6 : u.getReg .x6 = BitVec.ofNat 64 p := hi.x6
  have hi7 : u.getReg .x7 = BitVec.ofNat 64 acc := hi.x7
  have hi28 : u.getReg .x28 = BitVec.ofNat 64 b := hi.x28
  have hi29 : u.getReg .x29 = BitVec.ofNat 64 (63 - c) := hi.x29
  have hx30 : u.getReg .x30 = BitVec.ofNat 64 SENT := hi.x30
  have him : MemInv s0 n u := hi.mem
  obtain ⟨hb, -, hp, hc62⟩ := sok_base hok
  have hb : b < 2 ^ 64 := hb
  have hp : p ≤ SE := hp
  have hc62 : c ≤ 62 := hc62
  obtain ⟨hnN, htab, hroom⟩ := sok_one hok hs
  have hnN : n < NENT := hnN
  have htab : (acc + gX c b) % 2 ^ 64 % 65536 = tabAt n := htab
  have hroom : SL + 2 * n + 2 ≤ p := hroom
  have hnN' : n < 2300 := hnN
  have hx0 : ∀ t : MachineState, t.getReg .x0 = 0#64 := fun t => rfl
  have e0 := st_beq_fall (fetchI hA 9 _ rfl d_beqR u (by rw [hpc]; try rfl))
    (by rw [hi28, hx30]; exact ofNat_ne hb sent_lt (by omega))
  generalize hu0 : u.setPC (u.pc + 4#64) = u0 at e0
  have p0 : u0.pc = base + BitVec.ofNat 64 (4 * 10) := by
    rw [← hu0, pc_setPC', hpc]; exact pc_add _ _ _ _ (by decide)
  have r0 : ∀ r, u0.getReg r = u.getReg r := fun r => by rw [← hu0, MachineState.getReg_setPC]
  have m0 : ∀ a, u0.getMem a = u.getMem a := fun a => by rw [← hu0, MachineState.getMem_setPC]
  have e1 := st_blt_taken (fetchI hA 10 _ rfl d_blt u0 p0)
    (by rw [r0, r0, hi28, hx0, slt0 _ hb]; exact decide_eq_true (by omega))
  generalize hu2 : u0.setPC (u0.pc + signExtend13 16#13) = u2 at e1
  have p2 : u2.pc = base + 56#64 := by rw [← hu2, pc_setPC', p0]; exact pc_add _ _ _ _ (by decide)
  have r2 : ∀ r, u2.getReg r = u.getReg r := fun r => by rw [← hu2, MachineState.getReg_setPC, r0]
  have hm2' : ∀ a, u2.getMem a = u.getMem a := fun a => by rw [← hu2, MachineState.getMem_setPC, m0]
  have e2 := e0.trans e1
  clear e0 e1
  have e3 := st_srl (fetchI hA 14 _ rfl d_srl u2 (by rw [p2]; try rfl))
  generalize hu3 : (u2.setReg .x31 (u2.getReg .x28 >>> ((u2.getReg .x29).toNat % 64))).setPC
    (u2.pc + 4#64) = u3 at e3
  have p3 : u3.pc = base + BitVec.ofNat 64 (4 * 15) := by
    rw [← hu3, pc_setPC', p2]; exact pc_add _ _ _ _ (by decide)
  have h31_3 : u3.getReg .x31 = BitVec.ofNat 64 (gX c b) := by
    rw [← hu3, gR' _ _ _ _ (by decide), r2, r2, hi28, hi29, srl_amt _ (by omega), srl_val _ _ hb]
  have e4 := st_sub (fetchI hA 15 _ rfl d_neg u3 p3)
  generalize hu4 : (u3.setReg .x29 (u3.getReg .x0 - u3.getReg .x29)).setPC (u3.pc + 4#64) = u4 at e4
  have p4 : u4.pc = base + BitVec.ofNat 64 (4 * 16) := by
    rw [← hu4, pc_setPC', p3]; exact pc_add _ _ _ _ (by decide)
  have h29_4 : u4.getReg .x29 = 0#64 - BitVec.ofNat 64 (63 - c) := by
    rw [← hu4, gR' _ _ _ _ (by decide), hx0, ← hu3, gR _ _ _ _ _ (by decide), r2, hi29]
  have e5 := st_sll (fetchI hA 16 _ rfl d_sll u4 p4)
  generalize hu5 : (u4.setReg .x28 (u4.getReg .x28 <<< ((u4.getReg .x29).toNat % 64))).setPC
    (u4.pc + 4#64) = u5 at e5
  have p5 : u5.pc = base + BitVec.ofNat 64 (4 * 17) := by
    rw [← hu5, pc_setPC', p4]; exact pc_add _ _ _ _ (by decide)
  have h28_5 : u5.getReg .x28 = BitVec.ofNat 64 (gB c b) := by
    rw [← hu5, gR' _ _ _ _ (by decide), h29_4, neg_amt _ hc62, ← hu4, gR _ _ _ _ _ (by decide),
      ← hu3, gR _ _ _ _ _ (by decide), r2, hi28, sll_val _ _ hb]
  have e6 := st_add (fetchI hA 17 _ rfl d_add31 u5 p5)
  generalize hu6 : (u5.setReg .x7 (u5.getReg .x7 + u5.getReg .x31)).setPC (u5.pc + 4#64) = u6 at e6
  have p6 : u6.pc = base + BitVec.ofNat 64 (4 * 18) := by
    rw [← hu6, pc_setPC', p5]; exact pc_add _ _ _ _ (by decide)
  have h31_5 : u5.getReg .x31 = BitVec.ofNat 64 (gX c b) := by
    rw [← hu5, gR _ _ _ _ _ (by decide), ← hu4, gR _ _ _ _ _ (by decide), h31_3]
  have h7_5 : u5.getReg .x7 = BitVec.ofNat 64 acc := by
    rw [← hu5, gR _ _ _ _ _ (by decide), ← hu4, gR _ _ _ _ _ (by decide), ← hu3, gR _ _ _ _ _ (by decide),
      r2, hi7]
  have h7_6 : u6.getReg .x7 = BitVec.ofNat 64 ((acc + gX c b) % 2 ^ 64) := by
    rw [← hu6, gR' _ _ _ _ (by decide), h7_5, h31_5, ofNat_add_mod]
  have h5_6 : u6.getReg .x5 = BitVec.ofNat 64 (SL + 2 * n) := by
    rw [← hu6, gR _ _ _ _ _ (by decide), ← hu5, gR _ _ _ _ _ (by decide), ← hu4, gR _ _ _ _ _ (by decide),
      ← hu3, gR _ _ _ _ _ (by decide), r2, hi5]
  have hr6 : ∀ r, r ≠ .x7 → r ≠ .x28 → r ≠ .x29 → r ≠ .x31 → u6.getReg r = u.getReg r := by
    intro r a1 a2 a3 a4
    rw [← hu6, gR _ _ _ _ _ a1, ← hu5, gR _ _ _ _ _ a2, ← hu4, gR _ _ _ _ _ a3, ← hu3, gR _ _ _ _ _ a4, r2]
  have hm6 : ∀ a, u6.getMem a = u.getMem a := by
    intro a; rw [← hu6, gM, ← hu5, gM, ← hu4, gM, ← hu3, gM, hm2']
  have hv7 : accessValid (u6.getReg .x5 + signExtend12 0#12) 2 = true := by
    rw [h5_6, se0, BitVec.add_zero]; exact av_sl hnN
  have e7 := Steps.of_sh (fetchI hA 18 _ rfl d_sh u6 p6) hv7
  rw [h5_6, h7_6, se0, BitVec.add_zero] at e7
  generalize hu7 : (u6.setHalfword (BitVec.ofNat 64 (SL + 2 * n))
    ((BitVec.ofNat 64 ((acc + gX c b) % 2 ^ 64)).truncate 16)).setPC (u6.pc + 4#64) = u7 at e7
  have p7 : u7.pc = base + BitVec.ofNat 64 (4 * 19) := by
    rw [← hu7, pc_setPC', p6]; exact pc_add _ _ _ _ (by decide)
  have r7 : ∀ r, u7.getReg r = u6.getReg r := fun r => by rw [← hu7, MachineState.getReg_setPC]; rfl
  have hm7 : MemInv s0 (n + 1) u7 := by
    have := storeStep (s0 := s0) (u := u6) (n := n) (v := (acc + gX c b) % 2 ^ 64) hnN htab
      (him.of_getMem hm6)
    exact this.of_getMem (fun a => by rw [← hu7, MachineState.getMem_setPC])
  have e8 := st_addi (fetchI hA 19 _ rfl d_inc5 u7 p7)
  generalize hu8 : (u7.setReg .x5 (u7.getReg .x5 + signExtend12 2#12)).setPC (u7.pc + 4#64) = u8 at e8
  have p8 : u8.pc = base + BitVec.ofNat 64 (4 * 20) := by
    rw [← hu8, pc_setPC', p7]; exact pc_add _ _ _ _ (by decide)
  have h5_8 : u8.getReg .x5 = BitVec.ofNat 64 (SL + 2 * (n + 1)) := by
    rw [← hu8, gR' _ _ _ _ (by decide), r7, h5_6, se2,
      addr_step _ (by unfold NENT; omega)]
  have hr8 : ∀ r, r ≠ .x5 → r ≠ .x7 → r ≠ .x28 → r ≠ .x29 → r ≠ .x31 → u8.getReg r = u.getReg r := by
    intro r a0 a1 a2 a3 a4; rw [← hu8, gR _ _ _ _ _ a0, r7, hr6 r a1 a2 a3 a4]
  have h7_8 : u8.getReg .x7 = BitVec.ofNat 64 ((acc + gX c b) % 2 ^ 64) := by
    rw [← hu8, gR _ _ _ _ _ (by decide), r7, h7_6]
  have h28_8 : u8.getReg .x28 = BitVec.ofNat 64 (gB c b) := by
    rw [← hu8, gR _ _ _ _ _ (by decide), r7, ← hu6, gR _ _ _ _ _ (by decide), h28_5]
  have hm8 : MemInv s0 (n + 1) u8 := hm7.of_getMem (fun a => by rw [← hu8, gM])
  have e9 := st_addi (fetchI hA 20 _ rfl d_li29 u8 p8)
  generalize hu9 : (u8.setReg .x29 (u8.getReg .x0 + signExtend12 63#12)).setPC (u8.pc + 4#64) = u9 at e9
  have p9 : u9.pc = base + BitVec.ofNat 64 (4 * 21) := by
    rw [← hu9, pc_setPC', p8]; exact pc_add _ _ _ _ (by decide)
  have h29_9 : u9.getReg .x29 = BitVec.ofNat 64 (63 - 0) := by
    rw [← hu9, gR' _ _ _ _ (by decide), hx0, li63]
  have r9 : ∀ r, r ≠ .x29 → u9.getReg r = u8.getReg r := fun r h => by rw [← hu9, gR _ _ _ _ _ h]
  have hm9 : MemInv s0 (n + 1) u9 := hm8.of_getMem (fun a => by rw [← hu9, gM])
  have h5_9 : u9.getReg .x5 = BitVec.ofNat 64 (SL + 2 * (n + 1)) := by rw [r9 _ (by decide), h5_8]
  have h6_9 : u9.getReg .x6 = BitVec.ofNat 64 p := by
    rw [r9 _ (by decide), hr8 _ (by decide) (by decide) (by decide) (by decide) (by decide), hi6]
  have E := e2.trans (e3.trans (e4.trans (e5.trans (e6.trans (e7.trans (e8.trans e9))))))
  clear e2 e3 e4 e5 e6 e7 e8 e9
  by_cases hfin : SL + 2 * (n + 1) = p
  · have f1 := st_bne_fall (fetchI hA 21 _ rfl d_bneZ u9 p9) (by rw [h5_9, h6_9, hfin])
    refine ⟨_, Steps.of_eq (E.trans f1) rfl rfl, ?_, ?_⟩
    · rw [if_pos hfin, pc_setPC', p9]; exact pc_add _ _ _ _ (by decide)
    · refine hi.mk2 ?_ ?_ ?_ ?_ ?_ ?_ (hm9.of_getMem fun a => MachineState.getMem_setPC)
      · rw [MachineState.getReg_setPC, h5_9]
      · rw [MachineState.getReg_setPC, h6_9]
      · rw [MachineState.getReg_setPC, r9 _ (by decide), h7_8]
      · rw [MachineState.getReg_setPC, r9 _ (by decide), h28_8]
      · rw [MachineState.getReg_setPC, h29_9]
      · intro r a5 a6 a7 a28 a29 a31
        rw [MachineState.getReg_setPC, r9 _ a29, hr8 r a5 a7 a28 a29 a31]
  · have hne : u9.getReg .x5 ≠ u9.getReg .x6 := by
      rw [h5_9, h6_9]; exact ofNat_ne (sl_lt64 hnN) (lt64_of_le24 hp) hfin
    have f1 := st_bne_taken (fetchI hA 21 _ rfl d_bneZ u9 p9) hne
    refine ⟨_, Steps.of_eq (E.trans f1) rfl rfl, ?_, ?_⟩
    · rw [if_neg hfin, pc_setPC', p9]; exact pc_add _ _ _ _ (by decide)
    · refine hi.mk2 ?_ ?_ ?_ ?_ ?_ ?_ (hm9.of_getMem fun a => MachineState.getMem_setPC)
      · rw [MachineState.getReg_setPC, h5_9]
      · rw [MachineState.getReg_setPC, h6_9]
      · rw [MachineState.getReg_setPC, r9 _ (by decide), h7_8]
      · rw [MachineState.getReg_setPC, r9 _ (by decide), h28_8]
      · rw [MachineState.getReg_setPC, h29_9]
      · intro r a5 a6 a7 a28 a29 a31
        rw [MachineState.getReg_setPC, r9 _ a29, hr8 r a5 a7 a28 a29 a31]

/-- One model step from `Z`. -/
theorem sRun {img : Image} {base : Word} (hA : CodeAt img base decA)
    (s0 : MachineState) (hS : StreamAt s0) (s : St) (u : MachineState) (hpc : u.pc = base + 36#64)
    (hi : LInv s0 s u) (hok : sok s = true) :
    ∃ u', Steps img u (scyc s) (scyc s) u' ∧
      u'.pc = (if sfin s = true then base + 88#64 else base + 36#64) ∧ LInv s0 (snext s) u' := by
  obtain ⟨p, b, acc, n, c⟩ := s
  rcases Nat.lt_trichotomy b SENT with hs | hs | hs
  · obtain ⟨u', e, pu, hu⟩ := zRun hA s0 p b acc n c u hpc hi hok hs
    refine ⟨u', ?_, ?_, ?_⟩
    · rw [scyc_zero (s := (p, b, acc, n, c)) hs]; exact e
    · rw [sfin_low (s := (p, b, acc, n, c)) (Nat.le_of_lt hs), if_neg (by decide)]; exact pu
    · rw [snext_zero (s := (p, b, acc, n, c)) hs]; exact hu
  · obtain ⟨u', e, pu, hu⟩ := rRun hA s0 hS p b acc n c u hpc hi hok hs
    refine ⟨u', ?_, ?_, ?_⟩
    · rw [scyc_ref (s := (p, b, acc, n, c)) hs]; exact e
    · rw [sfin_low (s := (p, b, acc, n, c)) (Nat.le_of_eq hs), if_neg (by decide)]; exact pu
    · rw [snext_ref (s := (p, b, acc, n, c)) hs]; exact hu
  · obtain ⟨u', e, pu, hu⟩ := oRun hA s0 p b acc n c u hpc hi hok hs
    refine ⟨u', ?_, ?_, ?_⟩
    · rw [scyc_one (s := (p, b, acc, n, c)) hs]; exact e
    · by_cases hf : SL + 2 * (n + 1) = p
      · rw [sfin_t (s := (p, b, acc, n, c)) hs hf, if_pos rfl, pu, if_pos hf]
      · rw [sfin_f (s := (p, b, acc, n, c)) hf, if_neg (by decide), pu, if_neg hf]
    · rw [snext_one (s := (p, b, acc, n, c)) hs]; exact hu

/-! ### The event loop -/

theorem loopRun {img : Image} {base : Word} (hA : CodeAt img base decA)
    (s0 : MachineState) (hS : StreamAt s0) :
    ∀ (f : Nat) (st : St) (c : Nat) (u : MachineState), u.pc = base + 36#64 → LInv s0 st u →
      chk f st c = true →
      ∃ u' st', Steps img u c c u' ∧ u'.pc = base + 88#64 ∧ stN st' = NENT ∧ LInv s0 st' u' := by
  intro f
  induction f with
  | zero => intro st c u _ _ h; simp [chk] at h
  | succ f ih =>
    intro st c u hpc hi h
    unfold chk at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hok, hcl⟩, h⟩ := h
    obtain ⟨u1, e1, p1, hi1⟩ := sRun hA s0 hS st u hpc hi hok
    by_cases hF : sfin st = true
    · rw [if_pos hF] at h p1
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨hn, hc⟩ := h
      exact ⟨u1, _, Steps.of_eq e1 hc.symm hc.symm, p1, hn, hi1⟩
    · rw [if_neg hF] at h p1
      obtain ⟨u2, st2, e2, p2, hn2, hi2⟩ := ih _ _ u1 p1 hi1 h
      exact ⟨u2, st2, Steps.of_eq (e1.trans e2) (by omega) (by omega), p2, hn2, hi2⟩

/-! ### Setup (words 0..6, then the first refill) -/

theorem LInv.mk0 {s0 t : MachineState} {p b acc n c : Nat}
    (h5 : t.getReg .x5 = BitVec.ofNat 64 (SL + 2 * n)) (h6 : t.getReg .x6 = BitVec.ofNat 64 p)
    (h7 : t.getReg .x7 = BitVec.ofNat 64 acc) (h28 : t.getReg .x28 = BitVec.ofNat 64 b)
    (h29 : t.getReg .x29 = BitVec.ofNat 64 (63 - c))
    (h30 : t.getReg .x30 = BitVec.ofNat 64 SENT) (h2 : t.getReg .x2 = SEL_BASE)
    (hr : RegsPreserved CLOB s0 t) (hm : MemInv s0 n t) : LInv s0 (p, b, acc, n, c) t :=
  ⟨h5, h6, h7, h28, h29, h30, h2, hr, hm⟩

theorem refill0 : refillOk SB 0 = true := by unfold refillOk SB SL; decide
theorem sb_lit : (0xfffd90#64 : Word) + signExtend12 0#12 = BitVec.ofNat 64 SB := by unfold SB; decide
theorem sel_lit : BitVec.signExtend 64 (BitVec.setWidth 32 0xfff#20 <<< 12) + signExtend12 3584#12 = SEL_BASE := by
  decide
theorem sl_lit : SEL_BASE + signExtend12 0#12 = BitVec.ofNat 64 (SL + 2 * 0) := by unfold SL; decide

theorem setupRun {img : Image} {base : Word} (hA : CodeAt img base decA) (s0 : MachineState) (hS : StreamAt s0)
    (hpc : s0.pc = base) (hsp : s0.getReg .x2 = 0xfffd90#64) :
    ∃ t, Steps img s0 9 9 t ∧ t.pc = base + 36#64 ∧ LInv s0 ST0 t := by
  have e1 := st_addi (fetchI hA 0 _ rfl d_mv6 s0 (by rw [hpc]; simp))
  generalize hu1 : (s0.setReg .x6 (s0.getReg .x2 + signExtend12 0#12)).setPC (s0.pc + 4#64) = u1 at e1
  have p1 : u1.pc = base + BitVec.ofNat 64 (4 * 1) := by rw [← hu1, pc_setPC', hpc]; try rfl
  have e2 := st_lui (fetchI hA 1 _ rfl d_lui2 u1 p1)
  generalize hu2 : (u1.setReg .x2 (BitVec.signExtend 64 (BitVec.setWidth 32 0xfff#20 <<< 12))).setPC
    (u1.pc + 4#64) = u2 at e2
  have p2 : u2.pc = base + BitVec.ofNat 64 (4 * 2) := by rw [← hu2, pc_setPC', p1, BitVec.add_assoc]; try rfl
  have e3 := st_addi (fetchI hA 2 _ rfl d_addi2 u2 p2)
  generalize hu3 : (u2.setReg .x2 (u2.getReg .x2 + signExtend12 3584#12)).setPC (u2.pc + 4#64) = u3 at e3
  have p3 : u3.pc = base + BitVec.ofNat 64 (4 * 3) := by rw [← hu3, pc_setPC', p2, BitVec.add_assoc]; try rfl
  have e4 := st_addi (fetchI hA 3 _ rfl d_mv5 u3 p3)
  generalize hu4 : (u3.setReg .x5 (u3.getReg .x2 + signExtend12 0#12)).setPC (u3.pc + 4#64) = u4 at e4
  have p4 : u4.pc = base + BitVec.ofNat 64 (4 * 4) := by rw [← hu4, pc_setPC', p3, BitVec.add_assoc]; try rfl
  have e5 := st_addi (fetchI hA 4 _ rfl d_li7 u4 p4)
  generalize hu5 : (u4.setReg .x7 (u4.getReg .x0 + signExtend12 4095#12)).setPC (u4.pc + 4#64) = u5 at e5
  have p5 : u5.pc = base + BitVec.ofNat 64 (4 * 5) := by rw [← hu5, pc_setPC', p4, BitVec.add_assoc]; try rfl
  have e6 := st_slli (fetchI hA 5 _ rfl d_sent u5 p5)
  generalize hu6 : (u5.setReg .x30 (u5.getReg .x7 <<< (63#6).toNat)).setPC (u5.pc + 4#64) = u6 at e6
  have p6 : u6.pc = base + 24#64 := by rw [← hu6, pc_setPC', p5, BitVec.add_assoc]; try rfl
  have hx2_3 : u3.getReg .x2 = SEL_BASE := by
    rw [← hu3, gR' _ _ _ _ (by decide), ← hu2, gR' _ _ _ _ (by decide), sel_lit]
  have hx7_5 : u5.getReg .x7 = BitVec.ofNat 64 18446744073709551615 := by
    rw [← hu5, gR' _ _ _ _ (by decide), sx4095, show u4.getReg .x0 = 0#64 from rfl, neg1_lit]
  have hx2_6 : u6.getReg .x2 = SEL_BASE := by
    rw [← hu6, gR _ _ _ _ _ (by decide), ← hu5, gR _ _ _ _ _ (by decide), ← hu4, gR _ _ _ _ _ (by decide), hx2_3]
  have hx5_6 : u6.getReg .x5 = BitVec.ofNat 64 (SL + 2 * 0) := by
    rw [← hu6, gR _ _ _ _ _ (by decide), ← hu5, gR _ _ _ _ _ (by decide), ← hu4, gR' _ _ _ _ (by decide), hx2_3,
      sl_lit]
  have hx6_6 : u6.getReg .x6 = BitVec.ofNat 64 SB := by
    rw [← hu6, gR _ _ _ _ _ (by decide), ← hu5, gR _ _ _ _ _ (by decide), ← hu4, gR _ _ _ _ _ (by decide),
      ← hu3, gR _ _ _ _ _ (by decide), ← hu2, gR _ _ _ _ _ (by decide), ← hu1, gR' _ _ _ _ (by decide), hsp, sb_lit]
  have hx7_6 : u6.getReg .x7 = BitVec.ofNat 64 18446744073709551615 := by
    rw [← hu6, gR _ _ _ _ _ (by decide), hx7_5]
  have hx30_6 : u6.getReg .x30 = BitVec.ofNat 64 SENT := by
    rw [← hu6, gR' _ _ _ _ (by decide), hx7_5, sent_val]
  have hr6 : ∀ r, r ≠ .x2 → r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x30 → u6.getReg r = s0.getReg r := by
    intro r n2 n5 n6 n7 n30
    rw [← hu6, gR _ _ _ _ _ n30, ← hu5, gR _ _ _ _ _ n7, ← hu4, gR _ _ _ _ _ n5, ← hu3, gR _ _ _ _ _ n2,
      ← hu2, gR _ _ _ _ _ n2, ← hu1, gR _ _ _ _ _ n6]
  have hm6 : ∀ a, u6.getMem a = s0.getMem a := by
    intro a; rw [← hu6, gM, ← hu5, gM, ← hu4, gM, ← hu3, gM, ← hu2, gM, ← hu1, gM]
  have hmi : MemInv s0 0 u6 :=
    ⟨fun i hi => absurd (show i < 0 from hi) (Nat.not_lt_zero _),
      fun a _ _ => by unfold MachineState.getByte; rw [hm6], fun a _ => hm6 a⟩
  have e6b := st_addi (fetchI hA 6 _ rfl d_li29 u6 (by rw [p6]; try rfl))
  generalize hu7 : (u6.setReg .x29 (u6.getReg .x0 + signExtend12 63#12)).setPC (u6.pc + 4#64) = u7 at e6b
  have p7 : u7.pc = base + 28#64 := by rw [← hu7, pc_setPC', p6]; exact pc_add _ _ _ _ (by decide)
  have r7 : ∀ r, r ≠ .x29 → u7.getReg r = u6.getReg r := fun r h => by rw [← hu7, gR _ _ _ _ _ h]
  have hx29_7 : u7.getReg .x29 = BitVec.ofNat 64 (63 - 0) := by
    rw [← hu7, gR' _ _ _ _ (by decide), show u6.getReg .x0 = 0#64 from rfl, li63]
  have hmi7 : MemInv s0 0 u7 := hmi.of_getMem (fun a => by rw [← hu7, gM])
  obtain ⟨t, e7, pt, h28t, h6t, hrt, hmt⟩ := refill hA s0 hS u7 0 SB p7 (by rw [r7 _ (by decide), hx6_6])
    hmi7 refill0
  refine ⟨t, Steps.of_eq (e1.trans (e2.trans (e3.trans (e4.trans (e5.trans (e6.trans (e6b.trans e7)))))))
    rfl rfl, pt, ?_⟩
  show LInv s0 (SB + 8, dwAt SB, 18446744073709551615, 0, 0) t
  refine LInv.mk0 ?_ h6t ?_ h28t ?_ ?_ ?_ ?_ (hmi7.of_getMem hmt)
  · rw [hrt _ (by decide) (by decide), r7 _ (by decide), hx5_6]
  · rw [hrt _ (by decide) (by decide), r7 _ (by decide), hx7_6]
  · rw [hrt _ (by decide) (by decide), hx29_7]
  · rw [hrt _ (by decide) (by decide), r7 _ (by decide), hx30_6]
  · rw [hrt _ (by decide) (by decide), r7 _ (by decide), hx2_6]
  · intro r hr
    have hr' := hr
    simp only [CLOB, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr'
    obtain ⟨n2, n5, n6, n7, n28, n29, n30, _⟩ := hr'
    rw [hrt r n28 n6, r7 r n29, hr6 r n2 n5 n6 n7 n30]

/-! ### Decoder specification -/

def DEC_CYCLES : Nat := 9 + LOOP_CYCLES + 1

theorem decoder_spec {img : Image} {base : Word} {wj : BitVec 32} {off : BitVec 21}
    (hA : CodeAt img base decA) (hjal : CodeAt img (base + 88#64) [wj])
    (hdj : decodeInstruction wj = some (.base (.JAL .x0 off)))
    (s0 : MachineState) (hpc : s0.pc = base) (hsp : s0.getReg .x2 = 0xfffd90#64) (hS : StreamAt s0) :
    ∃ t, Steps img s0 DEC_CYCLES DEC_CYCLES t ∧ t.pc = base + 88#64 + signExtend21 off ∧
      t.getReg .x2 = SEL_BASE ∧ SelTableAt t ∧ RegsPreserved CLOB s0 t ∧ MemEqOutside [(SL, SE)] s0 t := by
  obtain ⟨u, e1, p1, hi1⟩ := setupRun hA s0 hS hpc hsp
  obtain ⟨v, st, e2, p2, hn, hi2⟩ := loopRun hA s0 hS 10000 _ LOOP_CYCLES u p1 hi1 chk_ok
  have e3 := st_jal (fetchI hjal 0 wj rfl hdj v (by rw [p2]; simp))
  have hm := hi2.mem
  rw [hn] at hm
  refine ⟨_, Steps.of_eq (e1.trans (e2.trans e3)) rfl rfl, ?_, ?_, ?_, ?_, ?_⟩
  · rw [pc_setPC', p2]
  · rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]; exact hi2.x2
  · intro i hi
    have hd := hm.done i (by unfold NENT; omega)
    unfold MachineState.getByte; rw [MachineState.getMem_setPC, MachineState.getMem_setReg]
    change v.getByte _ = _
    apply BitVec.eq_of_toNat_eq
    rw [getD_toNat _ _ (by rw [d180SelData_length]; exact hi), bytesNat_table, ← hd]
    congr 2
    apply BitVec.eq_of_toNat_eq; rw [sel_addr_toNat i hi, BitVec.toNat_ofNat]; unfold SL SEL_LO; omega
  · intro r hr
    rw [MachineState.getReg_setPC, show v.setReg .x0 (v.pc + 4#64) = v from rfl]; exact hi2.regs r hr
  · intro a ha; rw [MachineState.getMem_setPC, MachineState.getMem_setReg]; exact hm.out a ha

/-! ### Loading the stream -/

theorem StreamAt.of_getMem_eq {s t : MachineState} (h : StreamAt s)
    (heq : ∀ a : Word, 0xfffd90 ≤ a.toNat → t.getMem a = s.getMem a) : StreamAt t := by
  intro i hi
  rw [← h i hi]
  unfold MachineState.getByte
  rw [heq]
  rw [alignToDword_toNat, BitVec.toNat_ofNat]; unfold SB; omega

theorem StreamAt.setReg {s : MachineState} (h : StreamAt s) (r : Reg) (v : Word) : StreamAt (s.setReg r v) :=
  h.of_getMem_eq fun _ _ => MachineState.getMem_setReg

theorem StreamAt.setPC {s : MachineState} (h : StreamAt s) (p : Word) : StreamAt (s.setPC p) :=
  h.of_getMem_eq fun _ _ => MachineState.getMem_setPC

theorem StreamAt.of_writeBytesAsWords (s : MachineState) :
    StreamAt (s.writeBytesAsWords 0xfffd90#64 selStreamData) := by
  intro i hi
  have hlen := selStreamData_length
  have haddr : BitVec.ofNat 64 (SB + i) = 0xfffd90#64 + BitVec.ofNat 64 i := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; unfold SB; omega
  rw [haddr, getByte_writeBytesAsWords_eq s _ selStreamData (by decide) (by rw [hlen]; decide) i (by omega),
    ← bytesNat_stream, ← getD_toNat _ _ (by omega), List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by omega), Option.getD_some]

theorem StreamAt.writeBytesAsWords_below {s : MachineState} (h : StreamAt s)
    (base : Word) (bs : List (BitVec 8)) (hb : base.toNat + bs.length ≤ 0xfffd90) :
    StreamAt (s.writeBytesAsWords base bs) := by
  refine h.of_getMem_eq fun a ha => getMem_writeBytesAsWords_ne s base bs a fun k hk heq => ?_
  have h1 := congrArg BitVec.toNat heq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 8 * k < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega)] at h1
  omega


end ShrincsGolfCandidate.Bgs4.Machine.SelDecode
