import ShrincsGolfCandidate.Bgs4.Machine.Base

/-!
# In-place select-table decoder (`selc`)

`signImage`/`verifyImage` ship `selStreamData` (1232 B: a nibble-coded gap stream) instead of the 4600-byte
`d180SelData`. A 46-word decoder run at entry expands the stream in place into `[0xffee00, 0xfffff8)`, which
is exactly `SelTableAt`. This file contains the Nat model of the stream, the kernel-checked model facts and
the machine-level proof of the decoder.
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

/-- Little-endian value of a byte list. -/
def bytesNat : List Byte → Nat
  | [] => 0
  | b :: bs => b.toNat + 256 * bytesNat bs

def STREAM : Nat := 0x140302001110350111050021041001a04113047031311211a1231311211112111911213112111121111211104401311211a1231211121111211191111111111211112111121111811111112111121111211112111102a011103501110500210b6001201311211112111a31311211112111121110440143d23121112111121111261111111111211112111121111251111111121111211112111121111103f01311b22112111211112111126111111111111111121111211112511111111111315141121111141121113651511211140ef005c00100112111311473131121111211131104d0693131121111211136112121221323121111251111111111111121111311111111111403e066331113211112111121521314155111111111211131415515131111111111311311415141111111111102c04131146111111111111111111111111211411111111111113141121111111111131415515131111111114156651411111156651541110b203111305206c131121113114731311211112111121140490601002211112111315112132213242111121131111111111111111311311111111111302900150156121551511131142131415641111111113141565141111111113155151512111111103406611111225132111121113213141564111111111441566511111114156651411111156651531111412112146312112111211131511111111111111111111111111111311111111211415131111111111314156514111111114156665111115666541116665711102a001203131121113612313112111121104801311211136123121112111121111261111121112111121111211104801311136151211121111211112151111111121113113111111111141111111111131145111111111403901131113151121314141111112111321314155141111111113141565141111111141565151311111102f01131141511213141414111111111344156511111111455665111111155666511111566654111533146132112111211131511111111112111211111112111333515651111111015065111111011066511111b66a1115665711111111111111111111112114111111111111111111111111111111211111113114151411111111131415665111111b666511111b66a11666d16659111102301211211126111111111111121111215111111111111111111111111215111111111111111121111211112502f06111111111111111111121511111111111111111111111111114111111111111111111111111111111111111111111111111114114112111113102f031111111111111111211131111111111111111111211111111111111111141415131111111111314156514111111114156515141111101f06111111111111121111211131111111111111111111211111111111213146514111111111446665111111155666511111566655112212112113611111111111111111112114111111111111111111121111111111121314665111111196665121110110666111c66a11666d1111111111111111111112111311111111111111111111111111111111213146651111111f66621110170671101206a11c6d166f11111111111111111111111111111111111111113114141131111111111866651211101706810180b10120d166f6010000000000000000000000000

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
def SB : Nat := 0xfffb30
def QB : Nat := 2 * SB
def Q0 : Nat := QB + 23
def NENT : Nat := 2300

def nibAt (q : Nat) : Nat := (STREAM >>> (4 * (q - QB))) % 16

def escVal (q : Nat) : Nat := nibAt (q + 1) ||| (nibAt (q + 2) <<< 4) ||| (nibAt (q + 3) <<< 8)

def decStep (p : Nat × Nat) : Nat × Nat :=
  if nibAt p.1 ≠ 0 then (p.1 + 1, (p.2 + nibAt p.1) % 2 ^ 64)
  else (p.1 + 4, (p.2 + escVal p.1) % 2 ^ 64)

/-- Cycles of one loop iteration. -/
def iterCycles (q : Nat) : Nat := if nibAt q ≠ 0 then 15 else 58

/-- Per-entry facts. -/
def entryOk (k : Nat) (p : Nat × Nat) : Bool :=
  decide (2 * (SL + 2 * k) ≤ p.1) && decide (if nibAt p.1 ≠ 0 then p.1 < 2 ^ 25 else p.1 + 3 < 2 ^ 25) &&
    ((decStep p).2 % 65536 == (TABLE >>> (16 * k)) % 65536)

def chk : Nat → Nat → Nat × Nat → Nat → Bool
  | 0, _, _, c => c == 0
  | f + 1, k, p, c => entryOk k p && decide (iterCycles p.1 ≤ c) && chk f (k + 1) (decStep p) (c - iterCycles p.1)

def LOOP_CYCLES : Nat := 36521

theorem chk_ok : chk NENT 0 (Q0, 2 ^ 64 - 1) LOOP_CYCLES = true := by decide +kernel

/-! ### Model facts from `chk_ok` -/

def decIter : Nat → Nat × Nat
  | 0 => (Q0, 2 ^ 64 - 1)
  | k + 1 => decStep (decIter k)

def cycTo : Nat → Nat
  | 0 => 0
  | k + 1 => cycTo k + iterCycles (decIter k).1

theorem chk_gen (f k c : Nat) (h : chk f k (decIter k) c = true) :
    (∀ j, k ≤ j → j < k + f → entryOk j (decIter j) = true) ∧ cycTo k + c = cycTo (k + f) := by
  induction f generalizing k c with
  | zero => simp [chk] at h; subst h; exact ⟨fun j h1 h2 => by omega, by simp⟩
  | succ f ih =>
    simp only [chk, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨he, hc⟩, hr⟩ := h
    obtain ⟨ih1, ih2⟩ := ih (k + 1) _ hr
    refine ⟨fun j hj1 hj2 => ?_, ?_⟩
    · rcases Nat.eq_or_lt_of_le hj1 with rfl | hlt
      · exact he
      · exact ih1 j hlt (by omega)
    · rw [show k + (f + 1) = k + 1 + f by omega, ← ih2]; simp only [cycTo]; omega

theorem entry_ok (k : Nat) (hk : k < NENT) : entryOk k (decIter k) = true :=
  (chk_gen NENT 0 LOOP_CYCLES chk_ok).1 k (Nat.zero_le _) (by omega)

theorem cycTo_total : cycTo NENT = LOOP_CYCLES := by
  have := (chk_gen NENT 0 LOOP_CYCLES chk_ok).2; simpa [cycTo] using this.symm

theorem decIter_acc_lt (k : Nat) : (decIter k).2 < 2 ^ 64 := by
  cases k with
  | zero => simp [decIter]
  | succ k => simp only [decIter, decStep]; split <;> exact Nat.mod_lt _ (by decide)

theorem nib_gen (X q sb : Nat) (hq : 2 * sb ≤ q) :
    (((X >>> (8 * (q / 2 - sb))) % 256) >>> (4 * (q % 2))) % 16 = (X >>> (4 * (q - 2 * sb))) % 16 := by
  rw [show 4 * (q - 2 * sb) = 8 * (q / 2 - sb) + 4 * (q % 2) by omega, Nat.shiftRight_add]
  generalize X >>> (8 * (q / 2 - sb)) = y
  rcases Nat.mod_two_eq_zero_or_one q with h | h <;> rw [h]
  · simp only [Nat.mul_zero, Nat.shiftRight_zero]; exact Nat.mod_mod_of_dvd _ (by decide)
  · rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
      show (2 : Nat) ^ (4 * 1) = 16 from rfl, show (256 : Nat) = 16 * 16 from rfl]
    rw [Nat.mod_mul_right_div_self, Nat.mod_mod]

theorem nib_nat (q : Nat) (hq : QB ≤ q) :
    (((STREAM >>> (8 * (q / 2 - SB))) % 256) >>> (4 * (q % 2))) % 16 = nibAt q :=
  nib_gen STREAM q SB hq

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
theorem st_sll (hf : fetch img s = some (.base (.SLL rd rs rt))) :
    Steps img s 1 1 ((s.setReg rd (s.getReg rs <<< ((s.getReg rt).toNat % 64))).setPC (s.pc + 4#64)) :=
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
theorem st_blt_taken {o : BitVec 13} (hf : fetch img s = some (.base (.BLT rs rt o)))
    (hlt : BitVec.slt (s.getReg rs) (s.getReg rt) = true) : Steps img s 1 1 (s.setPC (s.pc + signExtend13 o)) :=
  step1 hf (by simp [ordinaryStep, execInstrBr, memoryArgumentsValid, memAccess, hlt]) rfl
theorem st_blt_fall {o : BitVec 13} (hf : fetch img s = some (.base (.BLT rs rt o)))
    (hge : BitVec.slt (s.getReg rs) (s.getReg rt) = false) : Steps img s 1 1 (s.setPC (s.pc + 4#64)) :=
  step1 hf (by simp [ordinaryStep, execInstrBr, memoryArgumentsValid, memAccess, hge]) rfl
theorem st_jal {o : BitVec 21} (hf : fetch img s = some (.base (.JAL rd o))) :
    Steps img s 1 1 ((s.setReg rd (s.pc + 4#64)).setPC (s.pc + signExtend21 o)) :=
  step1 hf (by simp [ordinaryStep, execInstrBr, memoryArgumentsValid, memAccess]) rfl
theorem st_jalr {i : BitVec 12} (hf : fetch img s = some (.base (.JALR .x0 rs i))) :
    Steps img s 1 1 (s.setPC ((s.getReg rs + signExtend12 i) &&& ~~~1#64)) :=
  step1 hf (by simp [ordinaryStep, execInstrBr, memoryArgumentsValid, memAccess, MachineState.setReg]) rfl

end steppers

@[simp] theorem pc_setPC' (s : MachineState) (v : Word) : (s.setPC v).pc = v := rfl

theorem fetchI {img : Image} {pc : Word} {code : List (BitVec 32)} (hcode : CodeAt img pc code)
    (idx : Nat) (w : BitVec 32) (hw : code[idx]? = some w) {i : Instruction} (hd : decodeInstruction w = some i)
    (s : MachineState) (hpc : s.pc = pc + BitVec.ofNat 64 (4 * idx)) : fetch img s = some i := by
  rw [CodeAt.fetch_at hcode idx w hw s hpc, hd]

/-! ### Nibble read block (7 instructions) -/

theorem dec_andi29 : decodeInstruction 0x00137e93#32 = some (.base (.ANDI .x29 .x6 1#12)) := rfl
theorem dec_slli29 : decodeInstruction 0x002e9e93#32 = some (.base (.SLLI .x29 .x29 2#6)) := rfl
theorem dec_addi6 : decodeInstruction 0x00130313#32 = some (.base (.ADDI .x6 .x6 1#12)) := rfl

theorem nibRead {img : Image} {pc : Word} (rd : Reg) (w0 w1 w4 w5 : BitVec 32)
    (hcode : CodeAt img pc [w0, w1, 0x00137e93#32, 0x002e9e93#32, w4, w5, 0x00130313#32])
    (h0 : decodeInstruction w0 = some (.base (.SRLI rd .x6 1#6)))
    (h1 : decodeInstruction w1 = some (.base (.LBU rd rd 0#12)))
    (h4 : decodeInstruction w4 = some (.base (.SRL rd rd .x29)))
    (h5 : decodeInstruction w5 = some (.base (.ANDI rd rd 15#12)))
    (hrd0 : rd ≠ .x0) (hrd6 : rd ≠ .x6) (hrd29 : rd ≠ .x29)
    (s : MachineState) (hpc : s.pc = pc) (q : Nat) (hq : s.getReg .x6 = BitVec.ofNat 64 q)
    (hq1 : QB ≤ q) (hq2 : q < 2 ^ 25)
    (hbyte : (s.getByte (BitVec.ofNat 64 (q / 2))).toNat = (STREAM >>> (8 * (q / 2 - SB))) % 256) :
    ∃ t, Steps img s 7 7 t ∧ t.pc = pc + 28#64 ∧ t.getReg rd = BitVec.ofNat 64 (nibAt q) ∧
      t.getReg .x6 = BitVec.ofNat 64 (q + 1) ∧ RegsPreserved [rd, .x29, .x6] s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have e0 := st_srli (fetchI hcode 0 w0 rfl h0 s (by rw [hpc]; simp))
  generalize hs1 : (s.setReg rd (s.getReg .x6 >>> (1#6).toNat)).setPC (s.pc + 4#64) = s1 at e0
  have p1 : s1.pc = pc + 4#64 := by rw [← hs1, pc_setPC', hpc]
  have hs1rd : s1.getReg rd = BitVec.ofNat 64 (q / 2) := by
    rw [← hs1, MachineState.getReg_setPC, MachineState.getReg_setReg_eq hrd0, hq]
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    omega
  have hs1x6 : s1.getReg .x6 = BitVec.ofNat 64 q := by
    rw [← hs1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hrd6, hq]
  have hs1m : ∀ a, s1.getMem a = s.getMem a := by intro a; rw [← hs1]; simp
  have h0e : signExtend12 0#12 = 0#64 := by decide
  have hv : accessValid (s1.getReg rd + signExtend12 0#12) 1 = true := by
    rw [hs1rd, h0e, BitVec.add_zero]; refine accessValid_of_nat _ _ ?_ (Nat.mod_one _)
    rw [BitVec.toNat_ofNat]; unfold MEMORY_BYTES; omega
  have e1 := Steps.of_lbu (fetchI hcode 1 w1 rfl h1 s1 (by rw [p1]; try rfl)) hv
  have hB : (s1.getByte (s1.getReg rd + signExtend12 0#12)).toNat = (STREAM >>> (8 * (q / 2 - SB))) % 256 := by
    rw [hs1rd, h0e, BitVec.add_zero, ← hbyte]; unfold MachineState.getByte; rw [hs1m]
  generalize s1.getByte (s1.getReg rd + signExtend12 0#12) = B at e1 hB
  generalize hs2 : (s1.setReg rd (B.zeroExtend 64)).setPC (s1.pc + 4#64) = s2 at e1
  have p2 : s2.pc = pc + 8#64 := by rw [← hs2, pc_setPC', p1, BitVec.add_assoc]; try rfl
  have hs2rd : s2.getReg rd = B.zeroExtend 64 := by
    rw [← hs2, MachineState.getReg_setPC, MachineState.getReg_setReg_eq hrd0]
  have hs2x6 : s2.getReg .x6 = BitVec.ofNat 64 q := by
    rw [← hs2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hrd6, hs1x6]
  have e2 := st_andi (fetchI hcode 2 _ rfl dec_andi29
    s2 (by rw [p2]; try rfl))
  generalize hs3 : (s2.setReg .x29 (s2.getReg .x6 &&& signExtend12 1#12)).setPC (s2.pc + 4#64) = s3 at e2
  have p3 : s3.pc = pc + 12#64 := by rw [← hs3, pc_setPC', p2, BitVec.add_assoc]; try rfl
  have hs3x29 : s3.getReg .x29 = BitVec.ofNat 64 (q % 2) := by
    rw [← hs3, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hs2x6]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show signExtend12 1#12 = 1#64 from by decide]
    simp only [BitVec.toNat_ofNat]; rw [Nat.and_one_is_mod]; omega
  have hs3rd : s3.getReg rd = B.zeroExtend 64 := by
    rw [← hs3, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hrd29), hs2rd]
  have hs3x6 : s3.getReg .x6 = BitVec.ofNat 64 q := by
    rw [← hs3, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs2x6]
  have e3 := st_slli (fetchI hcode 3 _ rfl dec_slli29
    s3 (by rw [p3]; try rfl))
  generalize hs4 : (s3.setReg .x29 (s3.getReg .x29 <<< (2#6).toNat)).setPC (s3.pc + 4#64) = s4 at e3
  have p4 : s4.pc = pc + 16#64 := by rw [← hs4, pc_setPC', p3, BitVec.add_assoc]; try rfl
  have hs4x29 : s4.getReg .x29 = BitVec.ofNat 64 (4 * (q % 2)) := by
    rw [← hs4, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hs3x29]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft]; simp only [BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    rcases Nat.mod_two_eq_zero_or_one q with h | h <;> rw [h] <;> rfl
  have hs4rd : s4.getReg rd = B.zeroExtend 64 := by
    rw [← hs4, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hrd29), hs3rd]
  have hs4x6 : s4.getReg .x6 = BitVec.ofNat 64 q := by
    rw [← hs4, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs3x6]
  have e4 := st_srl (fetchI hcode 4 w4 rfl h4 s4 (by rw [p4]; try rfl))
  generalize hs5 : (s4.setReg rd (s4.getReg rd >>> ((s4.getReg .x29).toNat % 64))).setPC (s4.pc + 4#64) = s5 at e4
  have p5 : s5.pc = pc + 20#64 := by rw [← hs5, pc_setPC', p4, BitVec.add_assoc]; try rfl
  have hs5rd : (s5.getReg rd).toNat = ((STREAM >>> (8 * (q / 2 - SB))) % 256) >>> (4 * (q % 2)) := by
    rw [← hs5, MachineState.getReg_setPC, MachineState.getReg_setReg_eq hrd0, hs4rd, hs4x29,
      BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, ← hB]
    have : 4 * (q % 2) % 2 ^ 64 % 64 = 4 * (q % 2) := by omega
    rw [this]; simp only [BitVec.toNat_setWidth, BitVec.truncate_eq_setWidth]
    rw [Nat.mod_eq_of_lt (by have := B.isLt; omega)]
  have hs5x6 : s5.getReg .x6 = BitVec.ofNat 64 q := by
    rw [← hs5, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hrd6, hs4x6]
  have e5 := st_andi (fetchI hcode 5 w5 rfl h5 s5 (by rw [p5]; try rfl))
  generalize hs6 : (s5.setReg rd (s5.getReg rd &&& signExtend12 15#12)).setPC (s5.pc + 4#64) = s6 at e5
  have p6 : s6.pc = pc + 24#64 := by rw [← hs6, pc_setPC', p5, BitVec.add_assoc]; try rfl
  have hs6rd : s6.getReg rd = BitVec.ofNat 64 (nibAt q) := by
    rw [← hs6, MachineState.getReg_setPC, MachineState.getReg_setReg_eq hrd0]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, hs5rd, show signExtend12 15#12 = 15#64 from by decide, ← nib_nat q hq1]
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, show (15 : Nat) % 2 ^ 64 = 2 ^ 4 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
    have : (((STREAM >>> (8 * (q / 2 - SB))) % 256) >>> (4 * (q % 2))) % 16 < 16 := Nat.mod_lt _ (by decide)
    omega
  have hs6x6 : s6.getReg .x6 = BitVec.ofNat 64 q := by
    rw [← hs6, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hrd6, hs5x6]
  have e6 := st_addi (fetchI hcode 6 _ rfl dec_addi6
    s6 (by rw [p6]; try rfl))
  generalize hs7 : (s6.setReg .x6 (s6.getReg .x6 + signExtend12 1#12)).setPC (s6.pc + 4#64) = s7 at e6
  refine ⟨s7, e0.trans (e1.trans (e2.trans (e3.trans (e4.trans (e5.trans e6))))), ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hs7, pc_setPC', p6, BitVec.add_assoc]; try rfl
  · rw [← hs7, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hrd6), hs6rd]
  · rw [← hs7, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hs6x6,
      show signExtend12 1#12 = 1#64 from by decide]
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  · intro r hr
    have h1 : r ≠ rd := fun h => hr (by simp [h])
    have h2 : r ≠ .x29 := fun h => hr (by simp [h])
    have h3 : r ≠ .x6 := fun h => hr (by simp [h])
    rw [← hs7, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm h3),
      ← hs6, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm h1),
      ← hs5, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm h1),
      ← hs4, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm h2),
      ← hs3, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm h2),
      ← hs2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm h1),
      ← hs1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm h1)]
  · intro a
    rw [← hs7, ← hs6, ← hs5, ← hs4, ← hs3, ← hs2]; simp only [MachineState.getMem_setPC, MachineState.getMem_setReg]
    exact hs1m a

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

/-! ### Decoder code and loop invariant -/

def decPre : List (BitVec 32) := [
  0x00fff137#32, 0xe0010113#32, 0x00010293#32, 0x01fff337#32, 0x67730313#32, 0xfff00393#32, 0x01000f37#32,
  0xff8f0f13#32,
  0x03c0066f#32, 0x00050e13#32, 0x020e1063#32,
  0x00000593#32, 0x02c0066f#32, 0x00b51533#32, 0x00ae6e33#32, 0x00458593#32, 0x00c00f93#32, 0xfff5c6e3#32,
  0x01c383b3#32, 0x00729023#32, 0x00228293#32, 0xfde296e3#32]

def decNib : List (BitVec 32) := [
  0x00135513#32, 0x00054503#32, 0x00137e93#32, 0x002e9e93#32, 0x01d55533#32, 0x00f57513#32, 0x00130313#32,
  0x00060067#32]

def decCode (wj : BitVec 32) : List (BitVec 32) := decPre ++ [wj] ++ decNib

theorem decPre_length : decPre.length = 22 := rfl
theorem decNib_length : decNib.length = 8 := rfl

theorem dec_srli10 : decodeInstruction 0x00135513#32 = some (.base (.SRLI .x10 .x6 1#6)) := rfl
theorem dec_lbu10 : decodeInstruction 0x00054503#32 = some (.base (.LBU .x10 .x10 0#12)) := rfl
theorem dec_srl10 : decodeInstruction 0x01d55533#32 = some (.base (.SRL .x10 .x10 .x29)) := rfl
theorem dec_andi10 : decodeInstruction 0x00f57513#32 = some (.base (.ANDI .x10 .x10 15#12)) := rfl
theorem dec_jalr12 : decodeInstruction 0x00060067#32 = some (.base (.JALR .x0 .x12 0#12)) := rfl
theorem dec_jal_loop : decodeInstruction 0x03c0066f#32 = some (.base (.JAL .x12 60#21)) := rfl
theorem dec_mv28_10 : decodeInstruction 0x00050e13#32 = some (.base (.ADDI .x28 .x10 0#12)) := rfl
theorem dec_bne28 : decodeInstruction 0x020e1063#32 = some (.base (.BNE .x28 .x0 32#13)) := rfl
theorem dec_li11 : decodeInstruction 0x00000593#32 = some (.base (.ADDI .x11 .x0 0#12)) := rfl
theorem dec_jal_esc : decodeInstruction 0x02c0066f#32 = some (.base (.JAL .x12 44#21)) := rfl
theorem dec_sll10 : decodeInstruction 0x00b51533#32 = some (.base (.SLL .x10 .x10 .x11)) := rfl
theorem dec_or28 : decodeInstruction 0x00ae6e33#32 = some (.base (.OR .x28 .x28 .x10)) := rfl
theorem dec_addi11 : decodeInstruction 0x00458593#32 = some (.base (.ADDI .x11 .x11 4#12)) := rfl
theorem dec_li31 : decodeInstruction 0x00c00f93#32 = some (.base (.ADDI .x31 .x0 12#12)) := rfl
theorem dec_blt11 : decodeInstruction 0xfff5c6e3#32 = some (.base (.BLT .x11 .x31 8172#13)) := rfl
theorem dec_add : decodeInstruction 0x01c383b3#32 = some (.base (.ADD .x7 .x7 .x28)) := rfl
theorem dec_sh : decodeInstruction 0x00729023#32 = some (.base (.SH .x5 .x7 0#12)) := rfl
theorem dec_addi5 : decodeInstruction 0x00228293#32 = some (.base (.ADDI .x5 .x5 2#12)) := rfl
theorem dec_bne5 : decodeInstruction 0xfde296e3#32 = some (.base (.BNE .x5 .x30 8140#13)) := rfl
theorem dec_lui2 : decodeInstruction 0x00fff137#32 = some (.base (.LUI .x2 0xfff#20)) := rfl
theorem dec_addi2 : decodeInstruction 0xe0010113#32 = some (.base (.ADDI .x2 .x2 3584#12)) := rfl
theorem dec_mv5 : decodeInstruction 0x00010293#32 = some (.base (.ADDI .x5 .x2 0#12)) := rfl
theorem dec_lui6 : decodeInstruction 0x01fff337#32 = some (.base (.LUI .x6 0x1fff#20)) := rfl
theorem dec_addi6q : decodeInstruction 0x67730313#32 = some (.base (.ADDI .x6 .x6 1655#12)) := rfl
theorem dec_li7 : decodeInstruction 0xfff00393#32 = some (.base (.ADDI .x7 .x0 4095#12)) := rfl
theorem dec_lui30 : decodeInstruction 0x01000f37#32 = some (.base (.LUI .x30 0x1000#20)) := rfl
theorem dec_addi30 : decodeInstruction 0xff8f0f13#32 = some (.base (.ADDI .x30 .x30 4088#12)) := rfl

def CLOB : List Reg := [.x2, .x5, .x6, .x7, .x10, .x11, .x12, .x28, .x29, .x30, .x31]

/-- The stream is in place at `0xfffb30`. -/
def StreamAt (s : MachineState) : Prop :=
  ∀ i < 1232, (s.getByte (BitVec.ofNat 64 (SB + i))).toNat = (STREAM >>> (8 * i)) % 256

structure Inv (s0 : MachineState) (k q acc : Nat) (t : MachineState) : Prop where
  x5 : t.getReg .x5 = BitVec.ofNat 64 (SL + 2 * k)
  x6 : t.getReg .x6 = BitVec.ofNat 64 q
  x7 : t.getReg .x7 = BitVec.ofNat 64 acc
  x30 : t.getReg .x30 = BitVec.ofNat 64 0xfffff8
  x2 : t.getReg .x2 = SEL_BASE
  regs : RegsPreserved CLOB s0 t
  done : ∀ i < 2 * k, (t.getByte (BitVec.ofNat 64 (SL + i))).toNat = (TABLE >>> (8 * i)) % 256
  rest : ∀ a : Word, SL + 2 * k ≤ a.toNat → a.toNat < 2 ^ 24 → t.getByte a = s0.getByte a
  out : MemEqOutside [(SL, 2 ^ 24)] s0 t

theorem Inv.setPC {s0 t : MachineState} {k q acc : Nat} (h : Inv s0 k q acc t) (p : Word) :
    Inv s0 k q acc (t.setPC p) :=
  ⟨h.x5, h.x6, h.x7, h.x30, h.x2, fun r hr => by rw [MachineState.getReg_setPC]; exact h.regs r hr,
    fun i hi => by unfold MachineState.getByte; rw [MachineState.getMem_setPC]; exact h.done i hi,
    fun a h1 h2 => by unfold MachineState.getByte; rw [MachineState.getMem_setPC]; exact h.rest a h1 h2,
    fun a ha => by rw [MachineState.getMem_setPC]; exact h.out a ha⟩

theorem lo_byte (X : Nat) : X % 65536 % 256 = X % 256 := Nat.mod_mod_of_dvd _ (by decide)
theorem hi_byte (X : Nat) : ((X % 65536) >>> 8) % 256 = (X >>> 8) % 256 := by
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, show (2 : Nat) ^ 8 = 256 from rfl,
    show (65536 : Nat) = 256 * 256 from rfl, Nat.mod_mul_right_div_self, Nat.mod_mod]

/-- `add x7,x7,x28; sh x7,0(x5); addi x5,x5,2; bne x5,x30,LOOP`. -/
theorem tailBlock {img : Image} {base : Word} {wj : BitVec 32} (hcode : CodeAt img base (decCode wj))
    (s0 u : MachineState) (k q acc v : Nat) (hk : k < NENT) (hpc : u.pc = base + 72#64)
    (hx5 : u.getReg .x5 = BitVec.ofNat 64 (SL + 2 * k)) (hx6 : u.getReg .x6 = BitVec.ofNat 64 q)
    (hx7 : u.getReg .x7 = BitVec.ofNat 64 acc) (hx28 : u.getReg .x28 = BitVec.ofNat 64 v)
    (hx30 : u.getReg .x30 = BitVec.ofNat 64 0xfffff8) (hx2 : u.getReg .x2 = SEL_BASE)
    (hregs : RegsPreserved CLOB s0 u)
    (hdone : ∀ i < 2 * k, (u.getByte (BitVec.ofNat 64 (SL + i))).toNat = (TABLE >>> (8 * i)) % 256)
    (hrest : ∀ a : Word, SL + 2 * k ≤ a.toNat → a.toNat < 2 ^ 24 → u.getByte a = s0.getByte a)
    (hout : MemEqOutside [(SL, 2 ^ 24)] s0 u)
    (htab : (acc + v) % 2 ^ 64 % 65536 = (TABLE >>> (16 * k)) % 65536) :
    ∃ t, Steps img u 4 4 t ∧ t.pc = (if k + 1 < NENT then base + 32#64 else base + 88#64) ∧
      Inv s0 (k + 1) q ((acc + v) % 2 ^ 64) t := by
  have hk' : k < 2300 := hk
  have e0 := st_add (fetchI hcode 18 _ rfl dec_add u (by rw [hpc]; try rfl))
  generalize hs1 : (u.setReg .x7 (u.getReg .x7 + u.getReg .x28)).setPC (u.pc + 4#64) = s1 at e0
  have p1 : s1.pc = base + 76#64 := by rw [← hs1, pc_setPC', hpc, BitVec.add_assoc]; try rfl
  have h1x7 : s1.getReg .x7 = BitVec.ofNat 64 ((acc + v) % 2 ^ 64) := by
    rw [← hs1, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hx7, hx28]
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have h1x5 : s1.getReg .x5 = BitVec.ofNat 64 (SL + 2 * k) := by
    rw [← hs1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hx5]
  have hbn : (BitVec.ofNat 64 (SL + 2 * k)).toNat = SL + 2 * k := by
    rw [BitVec.toNat_ofNat]; unfold SL; omega
  have h0e : signExtend12 0#12 = 0#64 := by decide
  have hv : accessValid (s1.getReg .x5 + signExtend12 0#12) 2 = true := by
    rw [h1x5, h0e, BitVec.add_zero]; refine accessValid_of_nat _ _ ?_ ?_ <;> rw [hbn] <;> simp only [SL, MEMORY_BYTES] <;> omega
  have e1 := Steps.of_sh (fetchI hcode 19 _ rfl dec_sh s1 (by rw [p1]; try rfl)) hv
  rw [h1x5, h1x7, h0e, BitVec.add_zero] at e1
  generalize hs2 : (s1.setHalfword (BitVec.ofNat 64 (SL + 2 * k))
    ((BitVec.ofNat 64 ((acc + v) % 2 ^ 64)).truncate 16)).setPC (s1.pc + 4#64) = s2 at e1
  have p2 : s2.pc = base + 80#64 := by rw [← hs2, pc_setPC', p1, BitVec.add_assoc]; try rfl
  have e2 := st_addi (fetchI hcode 20 _ rfl dec_addi5 s2 (by rw [p2]; try rfl))
  generalize hs3 : (s2.setReg .x5 (s2.getReg .x5 + signExtend12 2#12)).setPC (s2.pc + 4#64) = s3 at e2
  have p3 : s3.pc = base + 84#64 := by rw [← hs3, pc_setPC', p2, BitVec.add_assoc]; try rfl
  have h2r : ∀ r, s2.getReg r = s1.getReg r := by
    intro r; rw [← hs2, MachineState.getReg_setPC]; rfl
  have h3x5 : s3.getReg .x5 = BitVec.ofNat 64 (SL + 2 * (k + 1)) := by
    rw [← hs3, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), h2r, h1x5,
      show signExtend12 2#12 = 2#64 from by decide]
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; unfold SL; omega
  have h3r : ∀ r, r ≠ .x5 → s3.getReg r = s1.getReg r := by
    intro r hr; rw [← hs3, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hr), h2r]
  have h1r : ∀ r, r ≠ .x7 → s1.getReg r = u.getReg r := by
    intro r hr; rw [← hs1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hr)]
  have h3x30 : s3.getReg .x30 = BitVec.ofNat 64 0xfffff8 := by
    rw [h3r _ (by decide), h1r _ (by decide), hx30]
  -- memory of s3
  have h3m : ∀ a, s3.getMem a = s2.getMem a := by intro a; rw [← hs3]; simp
  have h3b : ∀ a, s3.getByte a = (s1.setHalfword (BitVec.ofNat 64 (SL + 2 * k))
      ((BitVec.ofNat 64 ((acc + v) % 2 ^ 64)).truncate 16)).getByte a := by
    intro a; unfold MachineState.getByte; rw [h3m, ← hs2, MachineState.getMem_setPC]
  have h1b : ∀ a, s1.getByte a = u.getByte a := by
    intro a; unfold MachineState.getByte; rw [← hs1]; simp
  have hbe : (BitVec.ofNat 64 (SL + 2 * k)).toNat % 2 = 0 := by rw [hbn]; unfold SL; omega
  have hinv : Inv s0 (k + 1) q ((acc + v) % 2 ^ 64) s3 := by
    refine ⟨h3x5, ?_, ?_, h3x30, ?_, ?_, ?_, ?_, ?_⟩
    · rw [h3r _ (by decide), h1r _ (by decide), hx6]
    · rw [h3r _ (by decide), h1x7]
    · rw [h3r _ (by decide), h1r _ (by decide), hx2]
    · intro r hr
      have h5 : r ≠ .x5 := fun h => hr (by simp [h, CLOB])
      have h7 : r ≠ .x7 := fun h => hr (by simp [h, CLOB])
      rw [h3r _ h5, h1r _ h7, hregs r hr]
    · intro i hi
      rw [h3b, getByte_setHalfword _ _ _ _ hbe, hbn]
      have hai : (BitVec.ofNat 64 (SL + i)).toNat = SL + i := by rw [BitVec.toNat_ofNat]; unfold SL; omega
      rw [hai]
      by_cases hi1 : i = 2 * k
      · subst hi1
        rw [if_pos rfl, BitVec.extractLsb'_toNat, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth,
          BitVec.toNat_ofNat]
        rw [show (8 * (2 * k)) = 16 * k by omega, ← lo_byte (TABLE >>> (16 * k)), ← htab]
        simp only [Nat.shiftRight_zero]; omega
      · rw [if_neg (by omega)]
        by_cases hi2 : i = 2 * k + 1
        · subst hi2
          rw [if_pos (by omega), BitVec.extractLsb'_toNat, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth,
            BitVec.toNat_ofNat]
          rw [show 8 * (2 * k + 1) = 16 * k + 8 by omega, Nat.shiftRight_add, ← hi_byte (TABLE >>> (16 * k)),
            ← htab]
          congr 2; omega
        · rw [if_neg (by omega), h1b]; exact hdone i (by omega)
    · intro a ha1 ha2
      rw [h3b, getByte_setHalfword _ _ _ _ hbe, hbn, if_neg (by omega), if_neg (by omega), h1b]
      exact hrest a (by omega) ha2
    · intro a ha
      have ha' := ha (SL, 2 ^ 24) (by simp)
      rw [h3m, ← hs2, MachineState.getMem_setPC, getMem_setHalfword_ne]
      · rw [← hs1]; simp only [MachineState.getMem_setPC, MachineState.getMem_setReg]; exact hout a ha
      · intro heq
        have := congrArg BitVec.toNat heq
        rw [alignToDword_toNat, hbn] at this
        unfold SL at ha' this; omega
  by_cases hlast : k + 1 < NENT
  · have hne : s3.getReg .x5 ≠ s3.getReg .x30 := by
      rw [h3x5, h3x30]; intro h; have := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat] at this; unfold SL NENT at *; omega
    have e3 := st_bne_taken (fetchI hcode 21 _ rfl dec_bne5 s3 (by rw [p3]; try rfl)) hne
    refine ⟨_, e0.trans (e1.trans (e2.trans e3)), ?_, ?_⟩
    · rw [if_pos hlast, pc_setPC', p3, BitVec.add_assoc,
        show (84#64 : Word) + signExtend13 8140#13 = 32#64 from by decide]
    · exact hinv.setPC _
  · have heq : s3.getReg .x5 = s3.getReg .x30 := by
      rw [h3x5, h3x30]; congr 1; unfold SL NENT at *; omega
    have e3 := st_bne_fall (fetchI hcode 21 _ rfl dec_bne5 s3 (by rw [p3]; try rfl)) heq
    refine ⟨_, e0.trans (e1.trans (e2.trans e3)), ?_, ?_⟩
    · rw [if_neg hlast, pc_setPC', p3, BitVec.add_assoc]; try rfl
    · exact hinv.setPC _

/-! ### One loop iteration -/

theorem decIter_q_ge (k : Nat) : QB ≤ (decIter k).1 := by
  induction k with
  | zero => simp [decIter, Q0]
  | succ k ih => simp only [decIter, decStep]; split <;> simp only <;> omega

theorem nibAt_lt (q : Nat) : nibAt q < 16 := Nat.mod_lt _ (by decide)

theorem escVal_lt (q : Nat) : escVal q < 2 ^ 12 := by
  unfold escVal
  have h1 := nibAt_lt (q + 1); have h2 := nibAt_lt (q + 2); have h3 := nibAt_lt (q + 3)
  have a2 : nibAt (q + 2) <<< 4 < 2 ^ 12 := by rw [Nat.shiftLeft_eq]; omega
  have a3 : nibAt (q + 3) <<< 8 < 2 ^ 12 := by rw [Nat.shiftLeft_eq]; omega
  exact Nat.or_lt_two_pow (Nat.or_lt_two_pow (by omega) a2) a3

theorem or_shl (a b n : Nat) (ha : a < 2 ^ 12) (hb : b < 16) (hn : n ≤ 8) :
    (BitVec.ofNat 64 a ||| (BitVec.ofNat 64 b <<< n)) = BitVec.ofNat 64 (a ||| (b <<< n)) := by
  have hbn : b <<< n < 2 ^ 12 := by
    rw [Nat.shiftLeft_eq]
    have : 2 ^ n ≤ 2 ^ 8 := Nat.pow_le_pow_right (by decide) hn
    have : b * 2 ^ n < 16 * 2 ^ 8 := by
      calc b * 2 ^ n < 16 * 2 ^ n := Nat.mul_lt_mul_of_pos_right hb (Nat.two_pow_pos n)
        _ ≤ 16 * 2 ^ 8 := Nat.mul_le_mul_left _ this
    omega
  have hor := Nat.or_lt_two_pow ha hbn
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show a < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show b < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show b <<< n < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show a ||| b <<< n < 2 ^ 64 by omega)]

/-- Byte at nibble position `q'`, read from any state whose memory equals that of `t`. -/
theorem streamByte {s0 t u : MachineState} {k q acc : Nat} (hS : StreamAt s0) (hinv : Inv s0 k q acc t)
    (hm : ∀ a, u.getMem a = t.getMem a) (q' : Nat) (h1 : 2 * (SL + 2 * k) ≤ q') (h2 : QB ≤ q') (h3 : q' < 2 ^ 25) :
    (u.getByte (BitVec.ofNat 64 (q' / 2))).toNat = (STREAM >>> (8 * (q' / 2 - SB))) % 256 := by
  have hn : (BitVec.ofNat 64 (q' / 2)).toNat = q' / 2 := by rw [BitVec.toNat_ofNat]; omega
  unfold MachineState.getByte; rw [hm]
  change (t.getByte _).toNat = _
  rw [hinv.rest _ (by rw [hn]; omega) (by rw [hn]; omega)]
  have := hS (q' / 2 - SB) (by unfold QB SB at *; omega)
  rwa [show SB + (q' / 2 - SB) = q' / 2 by unfold QB SB at *; omega] at this

private theorem and_not1_of_mod4 {a b : Word} (ha : a.toNat % 4 = 0) (hb : b.toNat % 4 = 0) :
    (a + b) &&& ~~~1#64 = a + b := by
  have hev : (a + b).toNat % 2 = 0 := by rw [BitVec.toNat_add]; omega
  apply BitVec.eq_of_getElem_eq; intro i hi
  rw [BitVec.getElem_and]
  cases i with
  | zero =>
    have h0 : (a + b)[0] = false := by
      rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero]; exact decide_eq_false (by omega)
    simp [h0]
  | succ i' =>
    have h1 : (~~~1#64 : Word)[i' + 1] = true := by
      rw [BitVec.getElem_not, BitVec.getElem_eq_testBit_toNat]
      have hlt : 1 / 2 ^ (i' + 1) = 0 := Nat.div_eq_of_lt (Nat.one_lt_two_pow (by omega))
      simp [Nat.testBit, Nat.shiftRight_eq_div_pow, hlt]
    rw [h1]; simp

theorem callReadNib_spec {img : Image} {base : Word} {wj wjCall : BitVec 32}
    (hcode : CodeAt img base (decCode wj)) (s0 : MachineState) (_hS : StreamAt s0)
    (callIdx : Nat) (off : BitVec 21) (hcj : (decCode wj)[callIdx]? = some wjCall)
    (hdj : decodeInstruction wjCall = some (.base (.JAL .x12 off)))
    (hoff : BitVec.ofNat 64 (4 * callIdx) + signExtend21 off = 92#64)
    (t : MachineState) (hpc : t.pc = base + BitVec.ofNat 64 (4 * callIdx))
    (q' : Nat) (hx6 : t.getReg .x6 = BitVec.ofNat 64 q') (hq1 : QB ≤ q') (hq2 : q' < 2 ^ 25)
    (hbyte : (t.getByte (BitVec.ofNat 64 (q' / 2))).toNat = (STREAM >>> (8 * (q' / 2 - SB))) % 256) :
    ∃ u, Steps img t 9 9 u ∧ u.pc = base + BitVec.ofNat 64 (4 * (callIdx + 1)) ∧
      u.getReg .x10 = BitVec.ofNat 64 (nibAt q') ∧
      u.getReg .x6 = BitVec.ofNat 64 (q' + 1) ∧
      RegsPreserved [.x10, .x12, .x29, .x6] t u ∧
      (∀ a, u.getMem a = t.getMem a) := by
  have e0 := st_jal (fetchI hcode callIdx wjCall hcj hdj t hpc)
  generalize hs1 : (t.setReg .x12 (t.pc + 4#64)).setPC (t.pc + signExtend21 off) = s1 at e0
  have p1 : s1.pc = base + 92#64 := by
    rw [← hs1, pc_setPC', hpc, BitVec.add_assoc, hoff]
  have hs1x12 : s1.getReg .x12 = base + BitVec.ofNat 64 (4 * (callIdx + 1)) := by
    rw [← hs1, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hpc, BitVec.add_assoc]
    congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hs1x6 : s1.getReg .x6 = BitVec.ofNat 64 q' := by
    rw [← hs1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hx6]
  have hs1m : ∀ a, s1.getMem a = t.getMem a := fun a => by
    rw [← hs1, MachineState.getMem_setPC, MachineState.getMem_setReg]
  have hnib : CodeAt img (base + 92#64) [0x00135513#32, 0x00054503#32, 0x00137e93#32,
      0x002e9e93#32, 0x01d55533#32, 0x00f57513#32, 0x00130313#32] :=
    CodeAt.sub hcode 23 7 (by simp [decCode, decPre_length, decNib_length])
  obtain ⟨s2, e1, p2, h2x10, h2x6, h2r, h2m⟩ := nibRead .x10 _ _ _ _ hnib dec_srli10 dec_lbu10 dec_srl10 dec_andi10
    (by decide) (by decide) (by decide) s1 p1 q' hs1x6 hq1 hq2
    (by unfold MachineState.getByte; rw [hs1m]; exact hbyte)
  have p2' : s2.pc = base + BitVec.ofNat 64 (4 * 30) := by
    rw [p2, BitVec.add_assoc]; rfl
  have hjalr_idx : (decCode wj)[30]? = some 0x00060067#32 := by
    simp [decCode, decPre, decNib]
  have e2 := st_jalr (fetchI hcode 30 _ hjalr_idx dec_jalr12 s2 p2')
  generalize hs3 : s2.setPC ((s2.getReg .x12 + signExtend12 0#12) &&& ~~~1#64) = s3 at e2
  have h2x12 : s2.getReg .x12 = base + BitVec.ofNat 64 (4 * (callIdx + 1)) := by
    rw [h2r _ (by decide), hs1x12]
  have p3 : s3.pc = base + BitVec.ofNat 64 (4 * (callIdx + 1)) := by
    rw [← hs3, pc_setPC', h2x12, show signExtend12 0#12 = 0#64 by decide, BitVec.add_zero]
    exact and_not1_of_mod4 hcode.2.1 (by simp [BitVec.toNat_ofNat])
  refine ⟨s3, Steps.of_eq (e0.trans (e1.trans e2)) rfl rfl, p3, ?_, ?_, ?_, ?_⟩
  · rw [← hs3, MachineState.getReg_setPC]; exact h2x10
  · rw [← hs3, MachineState.getReg_setPC]; exact h2x6
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    obtain ⟨n10, n12, n29, n6⟩ := hr
    rw [← hs3, MachineState.getReg_setPC, h2r r (by simp [n10, n29, n6]), ← hs1, MachineState.getReg_setPC,
      MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm n12)]
  · intro a; rw [← hs3, MachineState.getMem_setPC, h2m, hs1m]

theorem shl_or_lt12 (a b sh : Nat) (ha : a < 2 ^ sh) (hb : b < 16) (_hsh : sh ≤ 8) :
    a ||| (b <<< sh) < 2 ^ (sh + 4) := by
  have hb' : b <<< sh < 2 ^ (sh + 4) := by
    rw [Nat.shiftLeft_eq, Nat.pow_add, Nat.mul_comm]
    exact Nat.mul_lt_mul_of_pos_left hb (Nat.two_pow_pos sh)
  exact Nat.or_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by omega))) hb'

private theorem escStep {img : Image} {base : Word} {wj : BitVec 32}
    (hcode : CodeAt img base (decCode wj)) (s0 t : MachineState) (hS : StreamAt s0)
    (k q acc : Nat) (_hk : k < NENT) (hinv : Inv s0 k q acc t)
    (hlo : 2 * (SL + 2 * k) ≤ q) (hQB : QB ≤ q) (hq3 : q + 3 < 2 ^ 25)
    (idx : Nat) (sA : MachineState) (val : Nat) (hidx : idx < 3) (hval : val < 2 ^ (4 * idx))
    (hpA : sA.pc = base + BitVec.ofNat 64 (4 * 12))
    (hx11A : sA.getReg .x11 = BitVec.ofNat 64 (4 * idx))
    (hx28A : sA.getReg .x28 = BitVec.ofNat 64 val)
    (hx6A : sA.getReg .x6 = BitVec.ofNat 64 (q + 1 + idx))
    (hmA : ∀ a, sA.getMem a = t.getMem a) :
    ∃ sB, Steps img sA 14 14 sB ∧
      sB.pc = (if idx + 1 < 3 then base + BitVec.ofNat 64 (4 * 12) else base + 72#64) ∧
      sB.getReg .x11 = BitVec.ofNat 64 (4 * (idx + 1)) ∧
      sB.getReg .x28 = BitVec.ofNat 64 (val ||| (nibAt (q + 1 + idx) <<< (4 * idx))) ∧
      sB.getReg .x6 = BitVec.ofNat 64 (q + 1 + (idx + 1)) ∧
      RegsPreserved [.x10, .x11, .x12, .x28, .x29, .x31, .x6] sA sB ∧
      (∀ a, sB.getMem a = t.getMem a) := by
  have hcj12 : (decCode wj)[12]? = some 0x02c0066f#32 := by simp [decCode, decPre]
  obtain ⟨b1, eb1, pb1, hb1x10, hb1x6, hb1r, hb1m⟩ := callReadNib_spec hcode s0 hS 12 44#21 hcj12 dec_jal_esc
    (by decide) sA hpA (q + 1 + idx) hx6A (by omega) (by omega)
    (streamByte hS hinv hmA (q + 1 + idx) (by omega) (by omega) (by omega))
  have hb1x11 : b1.getReg .x11 = BitVec.ofNat 64 (4 * idx) := by rw [hb1r _ (by decide), hx11A]
  have hb1x28 : b1.getReg .x28 = BitVec.ofNat 64 val := by rw [hb1r _ (by decide), hx28A]
  have eb2 := st_sll (fetchI hcode 13 _ (by simp [decCode, decPre]) dec_sll10 b1 (by rw [pb1]))
  generalize hb2_def : (b1.setReg .x10 (b1.getReg .x10 <<< ((b1.getReg .x11).toNat % 64))).setPC (b1.pc + 4#64) = b2 at eb2
  have pb2 : b2.pc = base + BitVec.ofNat 64 (4 * 14) := by rw [← hb2_def, pc_setPC', pb1, BitVec.add_assoc]; rfl
  have hb2x10 : b2.getReg .x10 = BitVec.ofNat 64 (nibAt (q + 1 + idx) <<< (4 * idx)) := by
    rw [← hb2_def, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hb1x10, hb1x11]
    apply BitVec.eq_of_toNat_eq
    have hnlt := nibAt_lt (q + 1 + idx)
    have hpow : 2 ^ (4 * idx) ≤ 2 ^ 8 := Nat.pow_le_pow_right (by decide) (by omega)
    have hprod : nibAt (q + 1 + idx) * 2 ^ (4 * idx) < 16 * 2 ^ 8 :=
      Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hnlt (Nat.two_pow_pos _)) (by omega)
    have hshlt : nibAt (q + 1 + idx) <<< (4 * idx) < 2 ^ 64 := by rw [Nat.shiftLeft_eq]; omega
    simp [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (show nibAt (q + 1 + idx) < 18446744073709551616 by omega),
      Nat.mod_eq_of_lt (show 4 * idx < 64 by omega)]
  have eb3 := st_or (fetchI hcode 14 _ (by simp [decCode, decPre]) dec_or28 b2 pb2)
  generalize hb3_def : (b2.setReg .x28 (b2.getReg .x28 ||| b2.getReg .x10)).setPC (b2.pc + 4#64) = b3 at eb3
  have pb3 : b3.pc = base + BitVec.ofNat 64 (4 * 15) := by rw [← hb3_def, pc_setPC', pb2, BitVec.add_assoc]; rfl
  have hb3x28 : b3.getReg .x28 = BitVec.ofNat 64 (val ||| (nibAt (q + 1 + idx) <<< (4 * idx))) := by
    rw [← hb3_def, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hb2x10,
      ← hb2_def, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hb1x28]
    apply BitVec.eq_of_toNat_eq
    have hlt1 : val < 2 ^ 64 := lt_of_lt_of_le hval (Nat.pow_le_pow_right (by decide) (by omega))
    have hnlt := nibAt_lt (q + 1 + idx)
    have hpow : 2 ^ (4 * idx) ≤ 2 ^ 8 := Nat.pow_le_pow_right (by decide) (by omega)
    have hprod : nibAt (q + 1 + idx) * 2 ^ (4 * idx) < 16 * 2 ^ 8 :=
      Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hnlt (Nat.two_pow_pos _)) (by omega)
    have hlt2 : nibAt (q + 1 + idx) <<< (4 * idx) < 2 ^ 64 := by rw [Nat.shiftLeft_eq]; omega
    have hlt3 := Nat.or_lt_two_pow hlt1 hlt2
    simp [BitVec.toNat_or, BitVec.toNat_ofNat]
  have eb4 := st_addi (fetchI hcode 15 _ (by simp [decCode, decPre]) dec_addi11 b3 pb3)
  generalize hb4_def : (b3.setReg .x11 (b3.getReg .x11 + signExtend12 4#12)).setPC (b3.pc + 4#64) = b4 at eb4
  have pb4 : b4.pc = base + BitVec.ofNat 64 (4 * 16) := by rw [← hb4_def, pc_setPC', pb3, BitVec.add_assoc]; rfl
  have hb4x11 : b4.getReg .x11 = BitVec.ofNat 64 (4 * (idx + 1)) := by
    rw [← hb4_def, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide),
      ← hb3_def, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
      ← hb2_def, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hb1x11]
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, show signExtend12 4#12 = 4#64 by decide]; omega
  have eb5 := st_addi (fetchI hcode 16 _ (by simp [decCode, decPre]) dec_li31 b4 pb4)
  generalize hb5_def : (b4.setReg .x31 (b4.getReg .x0 + signExtend12 12#12)).setPC (b4.pc + 4#64) = b5 at eb5
  have pb5 : b5.pc = base + BitVec.ofNat 64 (4 * 17) := by rw [← hb5_def, pc_setPC', pb4, BitVec.add_assoc]; rfl
  have hb5x11 : b5.getReg .x11 = BitVec.ofNat 64 (4 * (idx + 1)) := by
    rw [← hb5_def, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hb4x11]
  have hb5x31 : b5.getReg .x31 = BitVec.ofNat 64 12 := by
    rw [← hb5_def, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)]; rfl
  have hslt : BitVec.slt (b5.getReg .x11) (b5.getReg .x31) = decide (idx + 1 < 3) := by
    rw [hb5x11, hb5x31, BitVec.slt]
    have h1 : (BitVec.ofNat 64 (4 * (idx + 1))).toInt = 4 * (idx + 1) := by
      rw [BitVec.toInt_eq_toNat_cond]; simp [BitVec.toNat_ofNat]; omega
    have h2 : (BitVec.ofNat 64 12).toInt = 12 := rfl
    rw [h1, h2]; simp [decide_eq_decide]; omega
  have hb5r : ∀ r, r ∉ [Reg.x10, .x11, .x12, .x28, .x29, .x31, .x6] → b5.getReg r = sA.getReg r := by
    intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    obtain ⟨n10, n11, n12, n28, n29, n31, n6⟩ := hr
    rw [← hb5_def, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm n31),
      ← hb4_def, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm n11),
      ← hb3_def, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm n28),
      ← hb2_def, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm n10),
      hb1r r (by simp [n10, n12, n29, n6])]
  have hb5x28 : b5.getReg .x28 = BitVec.ofNat 64 (val ||| (nibAt (q + 1 + idx) <<< (4 * idx))) := by
    rw [← hb5_def, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
      ← hb4_def, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hb3x28]
  have hb5x6 : b5.getReg .x6 = BitVec.ofNat 64 (q + 1 + (idx + 1)) := by
    rw [← hb5_def, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
      ← hb4_def, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
      ← hb3_def, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
      ← hb2_def, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hb1x6]
    congr 1
  have hb5m : ∀ a, b5.getMem a = t.getMem a := fun a => by
    rw [← hb5_def, MachineState.getMem_setPC, MachineState.getMem_setReg,
      ← hb4_def, MachineState.getMem_setPC, MachineState.getMem_setReg,
      ← hb3_def, MachineState.getMem_setPC, MachineState.getMem_setReg,
      ← hb2_def, MachineState.getMem_setPC, MachineState.getMem_setReg, hb1m, hmA]
  by_cases hlt3 : idx + 1 < 3
  · have eb6 := st_blt_taken (fetchI hcode 17 _ (by simp [decCode, decPre]) dec_blt11 b5 pb5)
      (by rw [hslt, decide_eq_true hlt3])
    refine ⟨_, Steps.of_eq (eb1.trans (eb2.trans (eb3.trans (eb4.trans (eb5.trans eb6))))) rfl rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [if_pos hlt3, pc_setPC', pb5, BitVec.add_assoc,
        show (68#64 : Word) + signExtend13 8172#13 = 48#64 from by decide]
    · rw [MachineState.getReg_setPC]; exact hb5x11
    · rw [MachineState.getReg_setPC]; exact hb5x28
    · rw [MachineState.getReg_setPC]; exact hb5x6
    · intro r hr; rw [MachineState.getReg_setPC]; exact hb5r r hr
    · intro a; rw [MachineState.getMem_setPC]; exact hb5m a
  · have eb6 := st_blt_fall (fetchI hcode 17 _ (by simp [decCode, decPre]) dec_blt11 b5 pb5)
      (by rw [hslt, decide_eq_false hlt3])
    refine ⟨_, Steps.of_eq (eb1.trans (eb2.trans (eb3.trans (eb4.trans (eb5.trans eb6))))) rfl rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [if_neg hlt3, pc_setPC', pb5, BitVec.add_assoc,
        show (BitVec.ofNat 64 (4 * 17) + 4#64 : Word) = 72#64 by decide]
    · rw [MachineState.getReg_setPC]; exact hb5x11
    · rw [MachineState.getReg_setPC]; exact hb5x28
    · rw [MachineState.getReg_setPC]; exact hb5x6
    · intro r hr; rw [MachineState.getReg_setPC]; exact hb5r r hr
    · intro a; rw [MachineState.getMem_setPC]; exact hb5m a

private theorem iterStepFast {img : Image} {base : Word} {wj : BitVec 32} (hcode : CodeAt img base (decCode wj))
    (s0 t u2 : MachineState) (_hS : StreamAt s0) (k q acc : Nat) (hk : k < NENT)
    (hinv : Inv s0 k q acc t) (htab : (decStep (q, acc)).2 % 65536 = (TABLE >>> (16 * k)) % 65536)
    (e12 : Steps img t 10 10 u2) (p2 : u2.pc = base + BitVec.ofNat 64 (4 * 10))
    (h2x28 : u2.getReg .x28 = BitVec.ofNat 64 (nibAt q))
    (h2x6 : u2.getReg .x6 = BitVec.ofNat 64 (q + 1))
    (h2r : ∀ r, r ∉ [Reg.x28, .x10, .x12, .x29, .x6] → u2.getReg r = t.getReg r)
    (h2m : ∀ a, u2.getMem a = t.getMem a) (hnz : nibAt q ≠ 0) :
    ∃ t', Steps img t (iterCycles q) (iterCycles q) t' ∧
      t'.pc = (if k + 1 < NENT then base + 32#64 else base + 88#64) ∧
      Inv s0 (k + 1) (decStep (q, acc)).1 (decStep (q, acc)).2 t' := by
  have hne : u2.getReg .x28 ≠ u2.getReg .x0 := by
    rw [h2x28]; intro h; have := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat, MachineState.getReg] at this
    have hlt16 := nibAt_lt q; rw [Nat.mod_eq_of_lt (by omega)] at this
    exact hnz (by simpa using this)
  have e3 := st_bne_taken (fetchI hcode 10 _ (by simp [decCode, decPre]) dec_bne28 u2 p2) hne
  have hp3 : (u2.setPC (u2.pc + signExtend13 32#13)).pc = base + 72#64 := by
    rw [pc_setPC', p2, BitVec.add_assoc]; rfl
  have hr3 : ∀ r, r ∉ [Reg.x28, .x10, .x12, .x29, .x6] →
      (u2.setPC (u2.pc + signExtend13 32#13)).getReg r = t.getReg r :=
    fun r hr => by rw [MachineState.getReg_setPC]; exact h2r r hr
  have hm3 : ∀ a, (u2.setPC (u2.pc + signExtend13 32#13)).getMem a = t.getMem a :=
    fun a => by rw [MachineState.getMem_setPC]; exact h2m a
  obtain ⟨t', e4, p4, hinv'⟩ := tailBlock hcode s0 (u2.setPC (u2.pc + signExtend13 32#13)) k (q + 1) acc (nibAt q)
    hk hp3 (by rw [hr3 _ (by decide)]; exact hinv.x5) (by rw [MachineState.getReg_setPC]; exact h2x6)
    (by rw [hr3 _ (by decide)]; exact hinv.x7) (by rw [MachineState.getReg_setPC]; exact h2x28)
    (by rw [hr3 _ (by decide)]; exact hinv.x30) (by rw [hr3 _ (by decide)]; exact hinv.x2)
    (fun r hr' => by
      rw [hr3 r (fun hm => hr' (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl | rfl | rfl <;> decide))]
      exact hinv.regs r hr')
    (fun i hi => by unfold MachineState.getByte; rw [hm3]; exact hinv.done i hi)
    (fun a h1 h2 => by unfold MachineState.getByte; rw [hm3]; exact hinv.rest a h1 h2)
    (fun a ha => by rw [hm3]; exact hinv.out a ha)
    (by simp only [decStep, if_pos hnz] at htab; exact htab)
  refine ⟨t', Steps.of_eq (e12.trans (e3.trans e4)) ?_ ?_, p4, ?_⟩
  · simp [iterCycles, hnz]
  · simp [iterCycles, hnz]
  · simp only [decStep, if_pos hnz]; exact hinv'

private theorem escLoop2 {img : Image} {base : Word} {wj : BitVec 32}
    (hcode : CodeAt img base (decCode wj)) (s0 t : MachineState) (hS : StreamAt s0)
    (k q acc : Nat) (hk : k < NENT) (hinv : Inv s0 k q acc t)
    (hlo : 2 * (SL + 2 * k) ≤ q) (hQB : QB ≤ q) (hq3 : q + 3 < 2 ^ 25)
    (u4 : MachineState) (p4 : u4.pc = base + BitVec.ofNat 64 (4 * 12))
    (h4x11 : u4.getReg .x11 = BitVec.ofNat 64 0)
    (h4x28 : u4.getReg .x28 = BitVec.ofNat 64 0)
    (h4x6 : u4.getReg .x6 = BitVec.ofNat 64 (q + 1))
    (h4m : ∀ a, u4.getMem a = t.getMem a) :
    ∃ u6, Steps img u4 28 28 u6 ∧ u6.pc = base + BitVec.ofNat 64 (4 * 12) ∧
      u6.getReg .x11 = BitVec.ofNat 64 (4 * 2) ∧
      u6.getReg .x28 = BitVec.ofNat 64 (nibAt (q + 1) ||| (nibAt (q + 2) <<< 4)) ∧
      u6.getReg .x6 = BitVec.ofNat 64 (q + 1 + 2) ∧
      RegsPreserved [.x10, .x11, .x12, .x28, .x29, .x31, .x6] u4 u6 ∧
      (∀ a, u6.getMem a = t.getMem a) := by
  obtain ⟨u5, e5, p5, h5x11, h5x28, h5x6, h5r, h5m⟩ :=
    escStep hcode s0 t hS k q acc hk hinv hlo hQB hq3 0 u4 0 (by decide) (by decide) p4 h4x11 h4x28 h4x6 h4m
  rw [if_pos (by decide)] at p5
  obtain ⟨u6, e6, p6, h6x11, h6x28, h6x6, h6r, h6m⟩ :=
    escStep hcode s0 t hS k q acc hk hinv hlo hQB hq3 1 u5 (0 ||| nibAt (q + 1 + 0) <<< (4 * 0)) (by decide)
      (by rw [Nat.mul_zero, Nat.shiftLeft_zero, Nat.zero_or, show 2 ^ (4 * 1) = 16 from rfl]; exact nibAt_lt _)
      p5 h5x11 h5x28 h5x6 h5m
  rw [if_pos (by decide)] at p6
  refine ⟨u6, e5.trans e6, p6, h6x11, ?_, h6x6, ?_, h6m⟩
  · rw [h6x28]; apply congrArg (BitVec.ofNat 64)
    rw [Nat.mul_zero, Nat.shiftLeft_zero, Nat.zero_or, Nat.add_zero, Nat.mul_one, Nat.add_assoc]
  · intro r hr; rw [h6r r hr, h5r r hr]

private theorem escLoop3 {img : Image} {base : Word} {wj : BitVec 32}
    (hcode : CodeAt img base (decCode wj)) (s0 t : MachineState) (hS : StreamAt s0)
    (k q acc : Nat) (hk : k < NENT) (hinv : Inv s0 k q acc t)
    (hlo : 2 * (SL + 2 * k) ≤ q) (hQB : QB ≤ q) (hq3 : q + 3 < 2 ^ 25)
    (u4 : MachineState) (p4 : u4.pc = base + BitVec.ofNat 64 (4 * 12))
    (h4x11 : u4.getReg .x11 = BitVec.ofNat 64 0)
    (h4x28 : u4.getReg .x28 = BitVec.ofNat 64 0)
    (h4x6 : u4.getReg .x6 = BitVec.ofNat 64 (q + 1))
    (h4m : ∀ a, u4.getMem a = t.getMem a) :
    ∃ u7, Steps img u4 42 42 u7 ∧ u7.pc = base + 72#64 ∧
      u7.getReg .x28 = BitVec.ofNat 64 (escVal q) ∧
      u7.getReg .x6 = BitVec.ofNat 64 (q + 4) ∧
      RegsPreserved [.x10, .x11, .x12, .x28, .x29, .x31, .x6] u4 u7 ∧
      (∀ a, u7.getMem a = t.getMem a) := by
  obtain ⟨u6, e56, p6, h6x11, h6x28, h6x6, h6r, h6m⟩ :=
    escLoop2 hcode s0 t hS k q acc hk hinv hlo hQB hq3 u4 p4 h4x11 h4x28 h4x6 h4m
  obtain ⟨u7, e7, p7, _, h7x28, h7x6, h7r, h7m⟩ :=
    escStep hcode s0 t hS k q acc hk hinv hlo hQB hq3 2 u6
      (nibAt (q + 1) ||| (nibAt (q + 2) <<< 4)) (by decide)
      (shl_or_lt12 _ _ 4 (nibAt_lt _) (nibAt_lt _) (by decide)) p6 h6x11 h6x28 h6x6 h6m
  rw [if_neg (by decide)] at p7
  refine ⟨u7, e56.trans e7, p7, ?_, h7x6, ?_, h7m⟩
  · rw [h7x28]; unfold escVal; apply congrArg (BitVec.ofNat 64)
    rw [show 4 * 2 = 8 by rfl, Nat.add_assoc q 1 2]
  · intro r hr; rw [h7r r hr, h6r r hr]

private theorem iterStepEsc {img : Image} {base : Word} {wj : BitVec 32} (hcode : CodeAt img base (decCode wj))
    (s0 t u2 : MachineState) (hS : StreamAt s0) (k q acc : Nat) (hk : k < NENT)
    (hinv : Inv s0 k q acc t) (hlo : 2 * (SL + 2 * k) ≤ q) (hQB : QB ≤ q) (hq3 : q + 3 < 2 ^ 25)
    (htab : (decStep (q, acc)).2 % 65536 = (TABLE >>> (16 * k)) % 65536)
    (e12 : Steps img t 10 10 u2) (p2 : u2.pc = base + BitVec.ofNat 64 (4 * 10))
    (h2x28 : u2.getReg .x28 = BitVec.ofNat 64 (nibAt q))
    (h2x6 : u2.getReg .x6 = BitVec.ofNat 64 (q + 1))
    (h2r : ∀ r, r ∉ [Reg.x28, .x10, .x12, .x29, .x6] → u2.getReg r = t.getReg r)
    (h2m : ∀ a, u2.getMem a = t.getMem a) (hnz : ¬(nibAt q ≠ 0)) :
    ∃ t', Steps img t (iterCycles q) (iterCycles q) t' ∧
      t'.pc = (if k + 1 < NENT then base + 32#64 else base + 88#64) ∧
      Inv s0 (k + 1) (decStep (q, acc)).1 (decStep (q, acc)).2 t' := by
  have hz : nibAt q = 0 := by simpa using hnz
  have heq0 : u2.getReg .x28 = u2.getReg .x0 := by rw [h2x28, hz]; rfl
  have e3 := st_bne_fall (fetchI hcode 10 _ (by simp [decCode, decPre]) dec_bne28 u2 p2) heq0
  generalize hu3 : u2.setPC (u2.pc + 4#64) = u3 at e3
  have p3 : u3.pc = base + BitVec.ofNat 64 (4 * 11) := by rw [← hu3, pc_setPC', p2, BitVec.add_assoc]; rfl
  have e4 := st_addi (fetchI hcode 11 _ (by simp [decCode, decPre]) dec_li11 u3 p3)
  generalize hu4 : (u3.setReg .x11 (u3.getReg .x0 + signExtend12 0#12)).setPC (u3.pc + 4#64) = u4 at e4
  have p4 : u4.pc = base + BitVec.ofNat 64 (4 * 12) := by rw [← hu4, pc_setPC', p3, BitVec.add_assoc]; rfl
  have h4x11 : u4.getReg .x11 = BitVec.ofNat 64 0 := by
    rw [← hu4, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)]; rfl
  have h4x28 : u4.getReg .x28 = BitVec.ofNat 64 0 := by
    rw [← hu4, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
      ← hu3, MachineState.getReg_setPC, h2x28, hz]
  have h4x6 : u4.getReg .x6 = BitVec.ofNat 64 (q + 1) := by
    rw [← hu4, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
      ← hu3, MachineState.getReg_setPC, h2x6]
  have h4r : ∀ r, r ∉ [Reg.x28, .x10, .x11, .x12, .x29, .x6] → u4.getReg r = t.getReg r := by
    intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    obtain ⟨n28, n10, n11, n12, n29, n6⟩ := hr
    rw [← hu4, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm n11),
      ← hu3, MachineState.getReg_setPC, h2r r (by simp [n28, n10, n12, n29, n6])]
  have h4m : ∀ a, u4.getMem a = t.getMem a := fun a => by
    rw [← hu4, MachineState.getMem_setPC, MachineState.getMem_setReg, ← hu3, MachineState.getMem_setPC, h2m]
  obtain ⟨u7, e57, p7, h7x28', h7x6', h7r, h7m⟩ :=
    escLoop3 hcode s0 t hS k q acc hk hinv hlo hQB hq3 u4 p4 h4x11 h4x28 h4x6 h4m
  have h7r' : ∀ r, r ∉ [Reg.x28, .x10, .x11, .x12, .x29, .x31, .x6] → u7.getReg r = t.getReg r := by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    obtain ⟨n28, n10, n11, n12, n29, n31, n6⟩ := hr
    have hc1 : r ∉ [Reg.x10, .x11, .x12, .x28, .x29, .x31, .x6] := by simp [n10, n11, n12, n28, n29, n31, n6]
    have hc2 : r ∉ [Reg.x28, .x10, .x11, .x12, .x29, .x6] := by simp [n28, n10, n11, n12, n29, n6]
    rw [h7r r hc1, h4r r hc2]
  obtain ⟨t', e8, p8, hinv'⟩ := tailBlock hcode s0 u7 k (q + 4) acc (escVal q)
    hk p7 (by rw [h7r' _ (by decide)]; exact hinv.x5) h7x6'
    (by rw [h7r' _ (by decide)]; exact hinv.x7) h7x28'
    (by rw [h7r' _ (by decide)]; exact hinv.x30) (by rw [h7r' _ (by decide)]; exact hinv.x2)
    (fun r hr' => by
      rw [h7r' r (fun hm => hr' (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide))]
      exact hinv.regs r hr')
    (fun i hi => by unfold MachineState.getByte; rw [h7m]; exact hinv.done i hi)
    (fun a h1 h2 => by unfold MachineState.getByte; rw [h7m]; exact hinv.rest a h1 h2)
    (fun a ha => by rw [h7m]; exact hinv.out a ha)
    (by simp only [decStep, if_neg hnz] at htab; exact htab)
  refine ⟨t', Steps.of_eq (e12.trans (e3.trans (e4.trans (e57.trans e8)))) ?_ ?_, p8, ?_⟩
  · simp [iterCycles, hz]
  · simp [iterCycles, hz]
  · simp only [decStep, if_neg hnz]; exact hinv'

theorem iterStep {img : Image} {base : Word} {wj : BitVec 32} (hcode : CodeAt img base (decCode wj))
    (s0 : MachineState) (hS : StreamAt s0) (k : Nat) (hk : k < NENT) (t : MachineState) (hpc : t.pc = base + 32#64)
    (hinv : Inv s0 k (decIter k).1 (decIter k).2 t) :
    ∃ t', Steps img t (iterCycles (decIter k).1) (iterCycles (decIter k).1) t' ∧
      t'.pc = (if k + 1 < NENT then base + 32#64 else base + 88#64) ∧
      Inv s0 (k + 1) (decIter (k + 1)).1 (decIter (k + 1)).2 t' := by
  have hent := entry_ok k hk
  have hQB := decIter_q_ge k
  have hacc := decIter_acc_lt k
  simp only [decIter]
  generalize decIter k = p at hent hQB hacc hinv ⊢
  obtain ⟨q, acc⟩ := p
  simp only [entryOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hent
  obtain ⟨⟨hlo, hhi⟩, htab⟩ := hent
  simp only at hQB hacc hinv hlo hhi htab ⊢
  have hq25 : q < 2 ^ 25 := by split at hhi <;> omega
  have hcj8 : (decCode wj)[8]? = some 0x03c0066f#32 := by simp [decCode, decPre]
  obtain ⟨u1, e1, p1, h1x10, h1x6, h1r, h1m⟩ := callReadNib_spec hcode s0 hS 8 60#21 hcj8 dec_jal_loop
    (by decide) t (by rw [hpc]) q hinv.x6 hQB hq25 (streamByte hS hinv (fun _ => rfl) q hlo hQB hq25)
  have e2 := st_addi (fetchI hcode 9 _ (by simp [decCode, decPre]) dec_mv28_10 u1 (by rw [p1]))
  generalize hu2 : (u1.setReg .x28 (u1.getReg .x10 + signExtend12 0#12)).setPC (u1.pc + 4#64) = u2 at e2
  have p2 : u2.pc = base + BitVec.ofNat 64 (4 * 10) := by rw [← hu2, pc_setPC', p1, BitVec.add_assoc]; rfl
  have h2x28 : u2.getReg .x28 = BitVec.ofNat 64 (nibAt q) := by
    rw [← hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), h1x10,
      show signExtend12 0#12 = 0#64 by decide, BitVec.add_zero]
  have h2x6 : u2.getReg .x6 = BitVec.ofNat 64 (q + 1) := by
    rw [← hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), h1x6]
  have h2r : ∀ r, r ∉ [Reg.x28, .x10, .x12, .x29, .x6] → u2.getReg r = t.getReg r := by
    intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    obtain ⟨n28, n10, n12, n29, n6⟩ := hr
    rw [← hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm n28),
      h1r r (by simp [n10, n12, n29, n6])]
  have h2m : ∀ a, u2.getMem a = t.getMem a := fun a => by
    rw [← hu2, MachineState.getMem_setPC, MachineState.getMem_setReg, h1m]
  by_cases hnz : nibAt q ≠ 0
  · exact iterStepFast hcode s0 t u2 hS k q acc hk hinv htab (e1.trans e2) p2 h2x28 h2x6 h2r h2m hnz
  · have hq3 : q + 3 < 2 ^ 25 := by rw [if_neg hnz] at hhi; exact hhi
    exact iterStepEsc hcode s0 t u2 hS k q acc hk hinv hlo hQB hq3 htab (e1.trans e2) p2 h2x28 h2x6 h2r h2m hnz

/-! ### The loop -/

theorem cycTo_mono {j k : Nat} (h : j ≤ k) : cycTo j ≤ cycTo k := by
  induction k with
  | zero => rw [Nat.le_zero.mp h]
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le h with rfl | hlt
    · exact le_rfl
    · exact (ih (by omega)).trans (by simp only [cycTo]; omega)

theorem loopRun {img : Image} {base : Word} {wj : BitVec 32} (hcode : CodeAt img base (decCode wj))
    (s0 : MachineState) (hS : StreamAt s0) (n : Nat) : ∀ k t, k + n + 1 = NENT → t.pc = base + 32#64 →
    Inv s0 k (decIter k).1 (decIter k).2 t →
    ∃ t', Steps img t (cycTo NENT - cycTo k) (cycTo NENT - cycTo k) t' ∧ t'.pc = base + 88#64 ∧
      Inv s0 NENT (decIter NENT).1 (decIter NENT).2 t' := by
  induction n with
  | zero =>
    intro k t hk hpc hinv
    obtain ⟨t', e, p, hi⟩ := iterStep hcode s0 hS k (by omega) t hpc hinv
    rw [if_neg (by omega)] at p
    have hk' : k + 1 = NENT := by omega
    rw [hk'] at hi
    refine ⟨t', Steps.of_eq e ?_ ?_, p, hi⟩ <;> (rw [← hk']; simp only [cycTo]; omega)
  | succ n ih =>
    intro k t hk hpc hinv
    obtain ⟨t1, e1, p1, hi1⟩ := iterStep hcode s0 hS k (by omega) t hpc hinv
    rw [if_pos (by omega)] at p1
    obtain ⟨t', e2, p2, hi2⟩ := ih (k + 1) t1 (by omega) p1 hi1
    have hm := cycTo_mono (show k + 1 ≤ NENT by omega)
    refine ⟨t', Steps.of_eq (e1.trans e2) ?_ ?_, p2, hi2⟩ <;> (simp only [cycTo] at hm ⊢; omega)

/-! ### Setup (8 instructions) -/

theorem setupRun {img : Image} {base : Word} {wj : BitVec 32} (hcode : CodeAt img base (decCode wj))
    (s0 : MachineState) (hpc : s0.pc = base) :
    ∃ t, Steps img s0 8 8 t ∧ t.pc = base + 32#64 ∧ Inv s0 0 (decIter 0).1 (decIter 0).2 t := by
  have e1 := st_lui (fetchI hcode 0 _ (by simp [decCode, decPre]) dec_lui2 s0 (by rw [hpc]; simp))
  generalize hu1 : (s0.setReg .x2 (BitVec.signExtend 64 (BitVec.setWidth 32 0xfff#20 <<< 12))).setPC
    (s0.pc + 4#64) = u1 at e1
  have p1 : u1.pc = base + BitVec.ofNat 64 (4 * 1) := by rw [← hu1, pc_setPC', hpc]; try rfl
  have e2 := st_addi (fetchI hcode 1 _ (by simp [decCode, decPre]) dec_addi2 u1 p1)
  generalize hu2 : (u1.setReg .x2 (u1.getReg .x2 + signExtend12 3584#12)).setPC (u1.pc + 4#64) = u2 at e2
  have p2 : u2.pc = base + BitVec.ofNat 64 (4 * 2) := by rw [← hu2, pc_setPC', p1, BitVec.add_assoc]; try rfl
  have e3 := st_addi (fetchI hcode 2 _ (by simp [decCode, decPre]) dec_mv5 u2 p2)
  generalize hu3 : (u2.setReg .x5 (u2.getReg .x2 + signExtend12 0#12)).setPC (u2.pc + 4#64) = u3 at e3
  have p3 : u3.pc = base + BitVec.ofNat 64 (4 * 3) := by rw [← hu3, pc_setPC', p2, BitVec.add_assoc]; try rfl
  have e4 := st_lui (fetchI hcode 3 _ (by simp [decCode, decPre]) dec_lui6 u3 p3)
  generalize hu4 : (u3.setReg .x6 (BitVec.signExtend 64 (BitVec.setWidth 32 0x1fff#20 <<< 12))).setPC
    (u3.pc + 4#64) = u4 at e4
  have p4 : u4.pc = base + BitVec.ofNat 64 (4 * 4) := by rw [← hu4, pc_setPC', p3, BitVec.add_assoc]; try rfl
  have e5 := st_addi (fetchI hcode 4 _ (by simp [decCode, decPre]) dec_addi6q u4 p4)
  generalize hu5 : (u4.setReg .x6 (u4.getReg .x6 + signExtend12 1655#12)).setPC (u4.pc + 4#64) = u5 at e5
  have p5 : u5.pc = base + BitVec.ofNat 64 (4 * 5) := by rw [← hu5, pc_setPC', p4, BitVec.add_assoc]; try rfl
  have e6 := st_addi (fetchI hcode 5 _ (by simp [decCode, decPre]) dec_li7 u5 p5)
  generalize hu6 : (u5.setReg .x7 (u5.getReg .x0 + signExtend12 4095#12)).setPC (u5.pc + 4#64) = u6 at e6
  have p6 : u6.pc = base + BitVec.ofNat 64 (4 * 6) := by rw [← hu6, pc_setPC', p5, BitVec.add_assoc]; try rfl
  have e7 := st_lui (fetchI hcode 6 _ (by simp [decCode, decPre]) dec_lui30 u6 p6)
  generalize hu7 : (u6.setReg .x30 (BitVec.signExtend 64 (BitVec.setWidth 32 0x1000#20 <<< 12))).setPC
    (u6.pc + 4#64) = u7 at e7
  have p7 : u7.pc = base + BitVec.ofNat 64 (4 * 7) := by rw [← hu7, pc_setPC', p6, BitVec.add_assoc]; try rfl
  have e8 := st_addi (fetchI hcode 7 _ (by simp [decCode, decPre]) dec_addi30 u7 p7)
  generalize hu8 : (u7.setReg .x30 (u7.getReg .x30 + signExtend12 4088#12)).setPC (u7.pc + 4#64) = u8 at e8
  have p8 : u8.pc = base + 32#64 := by rw [← hu8, pc_setPC', p7, BitVec.add_assoc]; try rfl
  -- register file
  have g : ∀ (u : MachineState) (r r' : Reg) (v p : Word), r' ≠ r → ((u.setReg r v).setPC p).getReg r' = u.getReg r' :=
    fun u r r' v p h => by rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm h)]
  have g' : ∀ (u : MachineState) (r : Reg) (v p : Word), r ≠ .x0 → ((u.setReg r v).setPC p).getReg r = v :=
    fun u r v p h => by rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq h]
  have hx2_2 : u2.getReg .x2 = SEL_BASE := by
    rw [← hu2, g' _ _ _ _ (by decide), ← hu1, g' _ _ _ _ (by decide)]; decide
  have hx2_8 : u8.getReg .x2 = SEL_BASE := by
    rw [← hu8, g _ _ _ _ _ (by decide), ← hu7, g _ _ _ _ _ (by decide), ← hu6, g _ _ _ _ _ (by decide),
      ← hu5, g _ _ _ _ _ (by decide), ← hu4, g _ _ _ _ _ (by decide), ← hu3, g _ _ _ _ _ (by decide), hx2_2]
  have hx5_8 : u8.getReg .x5 = BitVec.ofNat 64 (SL + 2 * 0) := by
    rw [← hu8, g _ _ _ _ _ (by decide), ← hu7, g _ _ _ _ _ (by decide), ← hu6, g _ _ _ _ _ (by decide),
      ← hu5, g _ _ _ _ _ (by decide), ← hu4, g _ _ _ _ _ (by decide), ← hu3, g' _ _ _ _ (by decide), hx2_2]; decide
  have hx6_8 : u8.getReg .x6 = BitVec.ofNat 64 (decIter 0).1 := by
    rw [← hu8, g _ _ _ _ _ (by decide), ← hu7, g _ _ _ _ _ (by decide), ← hu6, g _ _ _ _ _ (by decide),
      ← hu5, g' _ _ _ _ (by decide), ← hu4, g' _ _ _ _ (by decide)]; decide
  have hx7_8 : u8.getReg .x7 = BitVec.ofNat 64 (decIter 0).2 := by
    rw [← hu8, g _ _ _ _ _ (by decide), ← hu7, g _ _ _ _ _ (by decide), ← hu6, g' _ _ _ _ (by decide)]
    simp only [MachineState.getReg]; decide
  have hx30_8 : u8.getReg .x30 = BitVec.ofNat 64 0xfffff8 := by
    rw [← hu8, g' _ _ _ _ (by decide), ← hu7, g' _ _ _ _ (by decide)]; decide
  have hr8 : RegsPreserved CLOB s0 u8 := by
    intro r hr
    simp only [CLOB, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    obtain ⟨n2, n5, n6, n7, _, _, _, _, _, n30, _⟩ := hr
    rw [← hu8, g _ _ _ _ _ n30, ← hu7, g _ _ _ _ _ n30, ← hu6, g _ _ _ _ _ n7, ← hu5, g _ _ _ _ _ n6,
      ← hu4, g _ _ _ _ _ n6, ← hu3, g _ _ _ _ _ n5, ← hu2, g _ _ _ _ _ n2, ← hu1, g _ _ _ _ _ n2]
  have hm8 : ∀ a, u8.getMem a = s0.getMem a := by
    intro a; rw [← hu8, ← hu7, ← hu6, ← hu5, ← hu4, ← hu3, ← hu2, ← hu1]; simp
  refine ⟨u8, Steps.of_eq (e1.trans (e2.trans (e3.trans (e4.trans (e5.trans (e6.trans (e7.trans e8))))))) rfl rfl, p8,
    hx5_8, hx6_8, hx7_8, hx30_8, hx2_8, hr8, fun i hi => absurd hi (by omega), ?_, fun a _ => hm8 a⟩
  intro a _ _; unfold MachineState.getByte; rw [hm8]

/-! ### Decoder specification -/

def DEC_CYCLES : Nat := 8 + LOOP_CYCLES + 1

theorem decoder_spec {img : Image} {base : Word} {wj : BitVec 32} {off : BitVec 21}
    (hcode : CodeAt img base (decCode wj))
    (hdj : decodeInstruction wj = some (.base (.JAL .x0 off)))
    (s0 : MachineState) (hpc : s0.pc = base) (hS : StreamAt s0) :
    ∃ t, Steps img s0 DEC_CYCLES DEC_CYCLES t ∧ t.pc = base + 88#64 + signExtend21 off ∧
      t.getReg .x2 = SEL_BASE ∧ SelTableAt t ∧ RegsPreserved CLOB s0 t ∧ MemEqOutside [(SL, 2 ^ 24)] s0 t := by
  obtain ⟨u, e1, p1, hi1⟩ := setupRun hcode s0 hpc
  obtain ⟨v, e2, p2, hi2⟩ := loopRun hcode s0 hS (NENT - 1) 0 u (by decide) p1 hi1
  have hj_idx : (decCode wj)[22]? = some wj := by simp [decCode, decPre]
  have e3 := st_jal (fetchI hcode 22 wj hj_idx hdj v (by rw [p2]))
  refine ⟨_, Steps.of_eq (e1.trans (e2.trans e3)) ?_ ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [cycTo_total]; simp [cycTo, DEC_CYCLES]; omega
  · rw [cycTo_total]; simp [cycTo, DEC_CYCLES]; omega
  · rw [pc_setPC', p2]
  · rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]; exact hi2.x2
  · intro i hi
    have hd := hi2.done i (by unfold NENT; omega)
    unfold MachineState.getByte; rw [MachineState.getMem_setPC, MachineState.getMem_setReg]
    change v.getByte _ = _
    apply BitVec.eq_of_toNat_eq
    rw [getD_toNat _ _ (by rw [d180SelData_length]; exact hi), bytesNat_table, ← hd]
    congr 2
    apply BitVec.eq_of_toNat_eq; rw [sel_addr_toNat i hi, BitVec.toNat_ofNat]; unfold SL SEL_LO; omega
  · intro r hr
    rw [MachineState.getReg_setPC]; exact hi2.regs r hr
  · intro a ha; rw [MachineState.getMem_setPC, MachineState.getMem_setReg]; exact hi2.out a ha

/-! ### Loading the stream -/

theorem StreamAt.of_getMem_eq {s t : MachineState} (h : StreamAt s)
    (heq : ∀ a : Word, 0xfffb30 ≤ a.toNat → t.getMem a = s.getMem a) : StreamAt t := by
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
    StreamAt (s.writeBytesAsWords 0xfffb30#64 selStreamData) := by
  intro i hi
  have hlen := selStreamData_length
  have haddr : BitVec.ofNat 64 (SB + i) = 0xfffb30#64 + BitVec.ofNat 64 i := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; unfold SB; omega
  rw [haddr, getByte_writeBytesAsWords_eq s _ selStreamData (by decide) (by rw [hlen]; decide) i (by omega),
    ← bytesNat_stream, ← getD_toNat _ _ (by omega), List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by omega), Option.getD_some]

theorem StreamAt.writeBytesAsWords_below {s : MachineState} (h : StreamAt s)
    (base : Word) (bs : List (BitVec 8)) (hb : base.toNat + bs.length ≤ 0xfffb30) :
    StreamAt (s.writeBytesAsWords base bs) := by
  refine h.of_getMem_eq fun a ha => getMem_writeBytesAsWords_ne s base bs a fun k hk heq => ?_
  have h1 := congrArg BitVec.toNat heq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 8 * k < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega)] at h1
  omega

end ShrincsGolfCandidate.Bgs4.Machine.SelDecode
