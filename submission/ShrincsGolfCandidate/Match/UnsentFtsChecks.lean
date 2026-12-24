-- 2026-12-19, Kasimir. Round up the final endpoint price once.
-- Modified 2026-12-18 by Kasimir. Check the stopped-list prices on the paired searches.
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3.
-- Adapted from UnsentBudMain, UnsentSignChecks and UnsentHtChecks of PR 1008.
import ShrincsGolfCandidate.Match.UnsentBudMain
set_option debug.skipKernelTC true

namespace Next60.Cost.Fraction.Stopped.Price4
open ShrincsGolfCandidate.Match.Pair
open ShrincsGolfCandidate.Match.Cost
noncomputable section
set_option maxRecDepth 150000
set_option Elab.async false
set_option maxHeartbeats 3000000

open ShrincsGolfCandidate.Match (Shp)
open ShrincsGolfCandidate.Match.Weighted (tip_bound)
open ShrincsGolfCandidate.S2769.Scheme (ftsWeight)
open ShrincsGolfCandidate.S2769.BudU (zr_one)
open ShrincsGolfCandidate.S2769.Signer (zS_rate)

def ownShape : Shp := double 1 788 (double 1 29 (double 1 6 (.tip 3)))
def quarterRow := zeroRow (pwU rate 4 9) 3 (6) t0 t0
def halfRow := zeroRow (pwU rate 4 7) (6) (29)
  (quarterRow) (quarterRow)
def ownerRow := zeroRow (pwU rate 4 5) (29) (788)
  (halfRow) (halfRow)

theorem owner_bd {z : ℝ} (hz : 1 ≤ z) (hu : z * S ≤ rate) :
    Tb (ownerRow) ∧ 788 < (ownerRow).length ∧
      FBound z ownShape 3 (ownerRow) := by
  have t : 3 < t0.length := by rw [t0,List.length_replicate]; decide
  have qp : 0 < 6 := by decide
  have hp : 0 < 29 := by decide
  have e : FBound z (.tip 3) 0 t0 := by
    unfold FBound
    rw [draws, pow_zero]
    exact tip_bound _ _ _ _ _ _ (by decide)
  have q : Bounds 1 3 (6) (z ^ ftsWeight 0) t0 t0 (quarterRow) :=
    zeroRow_ok (one_le_pow₀ hz) (pwU_ge (zero_le_one.trans hz) hu 4 9 (by decide))
      t0_tb t0_tb (by decide) t t
  have quarter : FBound z (double 1 (6) (.tip 3)) 1 (quarterRow) :=
    q.weighted hz t0_tb t0_tb t t rfl rfl (by decide) (one_dvd _) e e
  have h : Bounds 1 (6) (29) (z ^ ftsWeight 1) (quarterRow) (quarterRow) (halfRow) :=
    zeroRow_ok (one_le_pow₀ hz) (pwU_ge (zero_le_one.trans hz) hu 4 7 (by decide))
      q.1 q.1 qp q.2.1 q.2.1
  have half : FBound z (double 1 (29) (double 1 (6) (.tip 3))) 2 (halfRow) :=
    h.weighted hz q.1 q.1 q.2.1 q.2.1 rfl rfl (by decide) (one_dvd _) quarter quarter
  have own : Bounds 1 (29) (788) (z ^ ftsWeight 2)
      (halfRow) (halfRow) (ownerRow) :=
    zeroRow_ok (one_le_pow₀ hz) (pwU_ge (zero_le_one.trans hz) hu 4 5 (by decide))
      h.1 h.1 hp h.2.1 h.2.1
  exact ⟨own.1, own.2.1, own.weighted hz h.1 h.1 h.2.1 h.2.1 rfl rfl (by decide) (one_dvd _) half half⟩

def x0 : Input := ⟨ownShape, ownerRow⟩
theorem bound0 : F x0 3 := by
  obtain ⟨t,h,b⟩ := owner_bd zr_one zS_rate.1
  exact ⟨⟨t,h⟩,b⟩

def t1 : Envelope := ⟨432, 0, 0x0, 44, 0x1adfb4c7de4000163c66a2b405585e94f985b9a045e0118af002f829001759055e0a053a114bc42082f440f026aa5543837e0019bdaa65c304fbacdfb8176b303d802430ae9d9eef001b07261e0d04da73957ecd4e483d5023bbafdef4ce001c611b392804b791078f65c7bc3d400e2d21323afb001dcc5c959e049d7c11f33d31082c300bd257c90b79001f49c79d1a0485db2d3d68731025b00c223910de730020da44cb5c046f041a5056cc0822a0098e392dfc8000227ec83bee04594cb57a8d3b581f702d9ca46a5089002438523eee044352b14364bbc01d701df7fc195010002607eff547042f4ae09be81d501a9018c037c3e5c50027eebbf4be041ad269affaf25419a014b65ce73d650035837108d803889ef887613d2c19901ecbab369af800383069e2e303764595401bcf5410201fecd03796d2003affa2616f036827eab1332ec00bf053106736612400410bc1bea0034b404220efb2fc0b104d61a46a92bd00444c583b5c033c8adc8bfa870c0ad048075138867d005b86b1ad6d02d37e5d9ef85d080ac0117a34c4080f00601a3a8fb302c5243f148a656007f0139900cc3f520064e85716e302bbcb80431a8a6404a0117394fabbbb0069f3f50b3c02b3294f492afed404205619b2e01b7a0074d029ae50029fc473078c4c8c040048f48c54abdf007aa75ef70802972266495c34ac03a041788812096f008dfcb261c1027a8edbc9315a680390444e3cd6de0200951621b372027010877b161744038052bdde3b58fb009c8a702f9f02650be2291323b003701269d6331c1400a45e28fece025dcfb027aebdd402800bf1fd9fe1ee00ac961171f20257295ff49622b40200979ee0df593700be46bae9ca02470af5925e5f6c01e094550711416600c7ca44424802416ed91418351001706c82e0287d7e00d1c79478cc023ca5ba92ba6080015057ae291a520200dc44c24ba402379f5a8ae45e20014043a5f84fd46101191feef368021a77eada557c9001305bf77e2376860135f0a585f6020ca9fe2387ed980120836e7eb8bf7d01456fe0ffdc02053d6e49563a40011101185028aab00155b5790ca801fd71d73dd4cf9000e0d55f959357510166cb58b3b101f9a0ca915e8c6800a0a9886a860fe70178bbe9efe101f68b29d8c15ba800809dcbddeb0624019f596a3c5001f03896050f7854007089109d21dd0101c9ec2e15b301ead8efacaf296400607e8a92f9a5dc01e0d196c9fc01e8647c06204d100050923ae59b4e82048525c5bc2b01ade62426b634740040efdeb41cc976053b8afd82d4019e23fa5a3e61c400307a8b2d558b7608f312afe425019d9e2b4528b260001⟩
def x1 : Input := x0.join x0 1118 t1

theorem early1 : Prefix (x0.gridAt x0) t1 := by
  intro j hp hu
  change j ≤ 0 at hu
  omega

theorem late1 : t1.tree.validM t1.b (x0.gridAt x0) = true := by
  apply Bundle.sound <;> decide +kernel
theorem ok1 : Check x0 x0 1118 t1 := ⟨early1, fun _ => late1⟩

theorem bound1 : F x1 4 :=
  bound0.join ok1 (by decide) (by decide) (by decide)

def t2 : Envelope := ⟨320, 0, 0x0, 86, 0xc180ba30abe00167927cfeb1027156f5996a71cd1d0155d86940ce0001798d033ea0fe120a5822922dcc6d00bad83647e6b0018c6da9ce90f9b857fa6ea567cbd401a414b8f900b001a03ff24c20f53026bd9a40e08bac01dde8aa48dc0001b50ff19cc0f0b1e3335d26e98b0c01714159f64c0001caea574b00ec6bb2a866f8c4ca08011bf59184c18001e1dc754200e85ad787cd2309891600d9cdefa1acf001f9f447ebc0e47cb01c8455bfc83b026ccf83c354d00213407eb790e0c4675ffdee64477b01e8986b180860022dd0850d90dd43d8edd8cc1f86c5011d93ec8cb7300249b48bb4b0d9e6c490de845e8633016517317ce4a00266fd92b0f0d692da24d79f2f05d0011a205ca8b4800285bd73a030d36844684aa64f054803359d83550aa002a606ec9b70d057e34ab59cf344cf02c0a2311ce82002c7edaba340cd6883107d301a8472029ed57a667bb002eb865a9ea0ca8a1e2807bf13442201b9a144879ca00310e6abf360c7c716dbd77bed03ce020edd3508311003382567bf90c50b8ab65da8e0038f014c7e48b5422003615a79bc60c271efa75113a9033f01732e0907de00038c9effd2a0bfe029e5804502830a00ed5b867d76b003ba0d596a00bd64ac4224afc7c2cf012542df202a5003e9c1377c20baec983228432482a6047bac2b889e80041bd7ad7590b879fe9d3aeee28273030aa521c993a004506f42eeb0b631565877a2da023f01eb50334683f00487a8064770b3ebbb1a42674b022004e03f2565e0d004c1a3a03170b184af85646b058215047929739f80c004fe856833f0af179a7b726a1d820c0544ee05de3f40053e727a3690ac8e26e10eff14020602489c1731f5a0058191cd1fc0aa004b72aaa62b41fc0400a4fd4f442005c80c4a9490a7529609601ae401ee037f76839e240006120ce7e8d0a4c618cafd4ec801c502f3f829b38d10065fc0c04e10a259891123b066819b027d52e469a34006b157305200a00b6486b765a7417402187e1d992eb0070701f2bc909dda3a8849e2da815101c369ad3943900760f53edfa09bc4a699903379c131017b1d1860ddc007bf67e86ad099c963e2204ae9811407d0d0b65900f008229380d69097be80ef94d7b0c10106439c4652f3b0088ab47a7af095f22562ade5c1c0e6050f501c4c68d008f80a4d67809435174b162b3d40d305a6a512de4380096ad79e13209279ac8b8319f080c50534264e04eb5009e36265fa8090d3c31fded66980b4049062b31769300a61f41e47108f42c29e6f767740a403fd84c42b0ff00ae6d9ec97708dc5b0fd46f1160094036cc1491a6c000b7264d205708c5ba393b36335808602ba56e8fb31c00c04e9dc85c08b03b4b46755dc407a0257d43ba4ea700c9ec25abfb089b40ceed3f7dec0710b98af6202f7c00de9e979cf9086e32108b88c18806a09a6c8fa8473700e9c01f31a008595e501f2a0bd806307e64e079d6d900f57020c0e9084443c03170ed5005f0718bcd0293520101b5bbfdc2082e53a17a5e914c05d074e31f1f3be6010e986bca7308174ab46d5776e805c08ac53b71905d011c200ac7c607ff1b2bb4eee32805b0b6224b9002a5012a54d81e9007e5fe32a9fc348005910dc3f565b2c501393f7c867e07cbf73a647f99e4055141e20ec489a00148e90f8d3807b2eb7e2647b04c05013c3d9744731201595b1d2115079b225f7f27fc3404b1230795eb2c2d016a9fab62bd07848b9ed7aa0f4c045104faa922f1d5017cc140c147076f1b5e85ccb73803e0e30fb34e55ec018fcaea648b075ac4966a8cbfc40390c2e43e4485cf01a3c842e992074760dc418ed0200330c3b6192a45d801b8c57975400733d4117181b9fc0300c1b62b15a2a001cecf59218407211413e4a85d1c02c0b815cf9c0d0b01e5f350c998070f4fa1da61ecdc0280a98a575fcaab01fe3f7b3a1306fe7ae204bf1ae002409ac1ed8497be0217c2a7c9c806ee8c92e7229ab802108d102ac53afd02328c6360ac06df78d5f598b25801e0806554a411de024ead01f24f06d13978913a86b401b074874b551a06026c35a871a006c3c2119f36c444018068f7db04d388028b3857441c06b70e18408f98ac01605df495c51ea602abc7f53ab806ab12bb1ea1d80401405313bd6c2bce02cdf85b1742069fc864f64f570801204a50f29467ac02f1de5fa5390694e55b15391ed8010323eaf1386f82039455015c93065a8ee9dabb43f000f315b6bb9be4f403c2260e3ace064fa3628593bc0400d304f411c182ba0424c4d616980639e3d5e0b8710400c2e24b9360f73d0459cead97ba062fb1107337950c00b2cb9ad5e60a4804cbf8fb8bc3061ac06cde09feb800a3474348d907c8058d8821ea7805f8912bc86873a40093b7a2b7a83749061f3d2045b505e18bbb4aeb1f580083d3fba063bc8306bfe178b34205cd20d52aa567580073ab4d67c225090770fd0ff3b805bb3af78298781c00636d6936fd0c3608343ff6112f05aaeee9a1b07844005314cece9cae7a097f4d3e3ac005957f89f8ae6b140042a7270e279acd0c1f068be1240578eb4518d3208400327972b88567470ebbbf39dad4056669c1157ebaf40022354305caabe1202940293751054dd3756c10bac0001⟩
def x2 : Input := x1.join x1 3357 t2

theorem early2 : Prefix (x1.gridAt x1) t2 := by
  intro j hp hu
  change j ≤ 0 at hu
  omega

private theorem piece2_2 : (first t2.tree).validM t2.b (x1.gridAt x1) = true := by
  apply Bundle.sound <;> decide +kernel
private theorem piece2_3 : (second t2.tree).validM t2.b (x1.gridAt x1) = true := by
  apply Bundle.sound <;> decide +kernel
theorem late2 : t2.tree.validM t2.b (x1.gridAt x1) = true :=
  (fork_ok (h:=t2.tree) piece2_2 piece2_3)
theorem ok2 : Check x1 x1 3357 t2 := ⟨early2, fun _ => late2⟩

theorem bound2 : F x2 5 :=
  bound1.join ok2 (by decide) (by decide) (by decide)

def t3 : Envelope := ⟨1080, 0, 0x0, 104, 0x191a9b1371450006b0b3ac522fd84df607241c1655701f941fcf4d720007065641bd2f12579f799e473230e01295f5e7715e00076040f83a2e501953cebb1cde0cf01c11dd55c9050007beaa9e3d2d8f6eb23b850c75ef0019b4dafa62b0000821ccbfc12cd3d74562d44945cb701397bc79476b000889e3c9582c1ee1b13ccd7381a6400d2fae85074d0008f72f2d032b70f94d4184407982800cde733cf6b9000969f188dd2ac6d71053ba1e0d67e0160abc5ef4880009e270cfb52a2475487ed094dd46d0236574a72092000a60f673b229851740b7363a0131601b4588f5d43b000ae5cf931528ecd843f7d469411670178cd3066828000b714d273d28592cda29e136ed0110137000b0f25e000c03c4360127c99cbbabb8db6cee10289cb72193c9000c9d8e0582273f8a11519740dcd9700d8a7e3c768d000d3f08529626b8e47ad6628f80cb10294ba032c5fe000de89589eb26371f5898ead548b9302d0284e4a19f000e9a9d040425b8ea3e2e81e5a4ac0023f7b3830d43000f558b4438253f0589db4130789e801d1fcae9cae6001019d23ad524c8da8e563abbd092501681b3340e530010e7e98a9324556e27d25cdac48820189d26ab58930011c04ed18123e443aef68a51e47ef0145108c179360012a385f5952376d3727325304875004034bd5e3deb001392197510230c55258f1a60286bb00f32fc690e9500148c9abaeb22a5baad3cff9e7864302ebab189e9e3001593a2777722417ac157a8c9bc5c10413f282815b50016a7d0fd7121df899ddcbda66c55e028f76c503d950017c9cea3b721818da5fd9e36744f00328223a86a0d0018fa4c2be72124c90376e13aa049e020d94435d5f6001a3a032e1920cb51fe8a2bc2bc4430279df1376989001b89b68a012072f9c096be7bc03fd01e5556d73000001cea32ddb5201db5782386a2483ae01c185518576e001e5c4f02651fca5c6823b76d2c36b01670a2200aa2001fe0ec8f511f78ff412a854e9032e01777caa786e6002178f863491f28f2b413c71c3c2fa0153aea70c1dc0023256b350d1edb375bf703be142c106251a866bad70024e74a2ae81e8e05784c1afa9029107673104acffd0026bfa779db1e4398c6bc750ca4262058a3f0b78c470028afa30cc01dfba14edc0fd7a0238068a0fe089f17002ab86b33ca1db44e941dcf69c0213045de5fd12199002cdb3d5cc81d6ff3c8531cf1b41ea052bd92845011002f1966d49f1d2bb96e9533f92c1cd0419d28af5c2a0031744592741ce98283602c51081ad04a542a5211ca0033ed490cfa1ca7dbd797d695fc192034218d5c5e5d003685f31a6d1c68dd7e4902ba4c17304098004b1deb00393fd8dbc01c29e76473a257e015e02ded1036ba1c003c1ca3b38a1bede84b637ad53c14003031bd9ef6de003f1e1249511bb238817808300812e023d171eb70fb004245f999c91b7843520808117811801eb561aa23d80045964614ad1b3e0acbba3d362c10b01c69a37ec884004910fcc8e91b031c29f5b0533c10201c3eb960c003004cb83c9fc21ac71b204625f1380fa01e2700e0c10300508e3fa7bf1a8a12e015449f140f2020bc251be5330054955c70231a4c61fbfb044bf40e9026452249ffb30058d00775bf1a0e86812dda0afc0de023ef79d313bc005d40d4a20919d25eaa1f7f2f540ce126ec4f7adb020061ea78dd571991b8a964f040340c615330c5c1b1500066cfcbb5351957329aa78393900b4119215a8e1f3e006bf3c917df191f808182fe73bc0a810f95d75c91f10071599325de18e8864a63f7e6d809b119e391bcdfe8007704741af618b28132b35d7c7c0910e3691945fe8d007cf7e04f83187f132053b480780860f08615a849d000833778537d184b7ef7783f94ac07d0e730cad7a38e0089c70b24771819aa1b54d926b80740c1565757339f0090aa987fe417e9e1eaa1edd89406b0ce2a3e86ca2c0097e653531617b9c4153fdc8f480650bd752bc1c905009f7ea44a71178bca74c7f6505805d0a8cdad7a39e200a7782c815e175f264a83ccde9c0560ade755e7cbc200afd7c854a3173281cb3b9a8a4805109b5e5517b8e900b8a29258df1708173a5e3c3fac04a08f9c8e16954400c1dde676eb16de3887c96e638804608a51b75fcc8e00cb8f65301116b4ff0f56b902c004108418480288f400d5bcf70c12168cd6a7db76c91403d08699ef67f45f00e06cd033131664c765a07f58e803907bc2f935c7b400eba57435a1163ec23a1619862003406ef9f72bc92000f76dba051d1619e40e345dd80c03006c89189ace260103ccd01ef915f4f84c1ba16cb402e0623cf82d83600110ca40ed5315d1deece2e37b9402a05f97e7000abd011e6df75f9815aea77bd9d87d98028059a8ab5b41e8012cc043bdfa158c99b41438820402505769b6af99cb013bc9e0baad156ac8205f8022b8023055335bdfe064014b93f8c4031549afeaccc0e5fc02004e847513c2e5015c282b9a9d152a1f17f886063401d04d90e495d56f016d90942f25150a3cd783c522f401c0491ca1c08228017fd7cecb1b14ebd6d4984e5b0401a043f13c4c17f0019308ff887614ce84f0cd7e8d7c01852de8d5d29e1001d29045c373145b59c8ed7f64dc01752bb47c78583e01e9e449406c143eddc72ec3e9d40134f9f2ec8a8842020262e683a51423dd9e43e2fd240124de51270a9925021c1b0ba3d414091e731ea131300114ca908b9195ee02371c65d26c13eecf1dc6a31fa800f492e124b713980253776ae9bf13d5da04cc0b41cc00e44b0e69e6cc1c029080753b4f13a4a9eedf955c4c00d41eefef807e7502b153ae4b13138d0ef97cf6947800c3fe082ce266f702d3cb109ba113758175cf19c4b400b3c90900c623cb0345e191a864132f0e951bb1938400a3ae3d4e2e670a036fc6728a6a13186ede0dae22f80093868fc33c089f03fa7322bd3b12d41953181d37c00083e0173d70f40104d5ee99d8b61273d2a739ee043800743725853d2db605990fa26aa7122bbd8076b6f038006467c22adc8fc6067af283cb2711e7d39a1ebbe580005464ad380b104907e075f99eb411962ab987c9fd9800442c8a28fd86f10993055023b21151628497bfb7100033e1c992abe5be0cd49a2b96f61100ed0ed9957748002384881f37ece515f1c8d2bdef10c1a1c1c96d524c001⟩
def x3 : Input := x2.join x2 9559 t3

theorem early3 : Prefix (x2.gridAt x2) t3 := by
  intro j hp hu
  change j ≤ 0 at hu
  omega

private theorem piece3_8 : (first (first (first t3.tree))).validM t3.b (x2.gridAt x2) = true := by
  apply Bundle.sound <;> decide +kernel
private theorem piece3_9 : (second (first (first t3.tree))).validM t3.b (x2.gridAt x2) = true := by
  apply Bundle.sound <;> decide +kernel
private theorem piece3_10 : (first (second (first t3.tree))).validM t3.b (x2.gridAt x2) = true := by
  apply Bundle.sound <;> decide +kernel
private theorem piece3_11 : (second (second (first t3.tree))).validM t3.b (x2.gridAt x2) = true := by
  apply Bundle.sound <;> decide +kernel
private theorem piece3_12 : (first (first (second t3.tree))).validM t3.b (x2.gridAt x2) = true := by
  apply Bundle.sound <;> decide +kernel
private theorem piece3_13 : (second (first (second t3.tree))).validM t3.b (x2.gridAt x2) = true := by
  apply Bundle.sound <;> decide +kernel
private theorem piece3_14 : (first (second (second t3.tree))).validM t3.b (x2.gridAt x2) = true := by
  apply Bundle.sound <;> decide +kernel
private theorem piece3_15 : (second (second (second t3.tree))).validM t3.b (x2.gridAt x2) = true := by
  apply Bundle.sound <;> decide +kernel
theorem late3 : t3.tree.validM t3.b (x2.gridAt x2) = true :=
  (fork_ok (h:=t3.tree) (fork_ok (h:=(first t3.tree)) (fork_ok (h:=(first (first t3.tree))) piece3_8 piece3_9) (fork_ok (h:=(second (first t3.tree))) piece3_10 piece3_11)) (fork_ok (h:=(second t3.tree)) (fork_ok (h:=(first (second t3.tree))) piece3_12 piece3_13) (fork_ok (h:=(second (second t3.tree))) piece3_14 piece3_15)))
theorem ok3 : Check x2 x2 9559 t3 := ⟨early3, fun _ => late3⟩

theorem bound3 : F x3 6 :=
  bound2.join ok3 (by decide) (by decide) (by decide)


open ShrincsGolfCandidate.S2769.BudU (zr)

def price : ℕ := 20270382649128134776

theorem major3 : Major 9559 (row t3.eval 9559) t3.eval :=
  Envelope.of_cuts (by decide +kernel) (part (by decide +kernel)) (by decide +kernel)
private theorem cost_15362 : Credit 0 19118 (halfPrice t3 t3) price 15362 26593257482605 373921974615433427112515109212869250919 :=
  Credit.finish (by decide +kernel) (by decide +kernel)
private theorem cost_14978 : Credit 0 19118 (halfPrice t3 t3) price 14978 50910985185813 373921448213083928332789733530922268355 :=
  Credit.extend (k:=384) cost_15362 (by decide) (by decide) (by decide +kernel)
private theorem cost_14594 : Credit 0 19118 (halfPrice t3 t3) price 14594 96652589990201 373920459873696339566939497447089925739 :=
  Credit.extend (k:=384) cost_14978 (by decide) (by decide) (by decide +kernel)
private theorem cost_14210 : Credit 0 19118 (halfPrice t3 t3) price 14210 181148303945675 373918637582001977058864798274815771200 :=
  Credit.extend (k:=384) cost_14594 (by decide) (by decide) (by decide +kernel)
private theorem cost_13826 : Credit 0 19118 (halfPrice t3 t3) price 13826 334473089375925 373915337074950837770125576531943496550 :=
  Credit.extend (k:=384) cost_14210 (by decide) (by decide) (by decide +kernel)
private theorem cost_13442 : Credit 0 19118 (halfPrice t3 t3) price 13442 607805994737364 373909464280086446983501581835307072991 :=
  Credit.extend (k:=384) cost_13826 (by decide) (by decide) (by decide +kernel)
private theorem cost_13058 : Credit 0 19118 (halfPrice t3 t3) price 13058 1086532687550351 373899197979591988269120676375728000874 :=
  Credit.extend (k:=384) cost_13442 (by decide) (by decide) (by decide +kernel)
private theorem cost_12674 : Credit 0 19118 (halfPrice t3 t3) price 12674 1910280953414016 373881566471766144298248354774720599165 :=
  Credit.extend (k:=384) cost_13058 (by decide) (by decide) (by decide +kernel)
private theorem cost_12290 : Credit 0 19118 (halfPrice t3 t3) price 12290 3302791212159581 373851818224045702332524865808938201425 :=
  Credit.extend (k:=384) cost_12674 (by decide) (by decide) (by decide +kernel)
private theorem cost_11906 : Credit 0 19118 (halfPrice t3 t3) price 11906 5615277651659112 373802512388104289012862664218150736650 :=
  Credit.extend (k:=384) cost_12290 (by decide) (by decide) (by decide +kernel)
private theorem cost_11522 : Credit 0 19118 (halfPrice t3 t3) price 11522 9387632614353539 373722236896569901077108191645185285549 :=
  Credit.extend (k:=384) cost_11906 (by decide) (by decide) (by decide +kernel)
private theorem cost_11138 : Credit 0 19118 (halfPrice t3 t3) price 11138 15432270756632870 373593861299630377919117947394695825482 :=
  Credit.extend (k:=384) cost_11522 (by decide) (by decide) (by decide +kernel)
private theorem cost_10754 : Credit 0 19118 (halfPrice t3 t3) price 10754 24945345439471510 373392226129195594131526679492385985038 :=
  Credit.extend (k:=384) cost_11138 (by decide) (by decide) (by decide +kernel)
private theorem cost_10370 : Credit 0 19118 (halfPrice t3 t3) price 10370 39649124994085290 373081192888556865306861317978801297666 :=
  Credit.extend (k:=384) cost_10754 (by decide) (by decide) (by decide +kernel)
private theorem cost_9986 : Credit 0 19118 (halfPrice t3 t3) price 9986 61967115879968357 372610050661692626542706314867921733360 :=
  Credit.extend (k:=384) cost_10370 (by decide) (by decide) (by decide +kernel)
private theorem cost_9602 : Credit 0 19118 (halfPrice t3 t3) price 9602 95229635875353980 371909299403146920527632093616059072464 :=
  Credit.extend (k:=384) cost_9986 (by decide) (by decide) (by decide +kernel)
private theorem cost_9218 : Credit 0 19118 (halfPrice t3 t3) price 9218 143901691142409615 370886041068910742188198009127670256697 :=
  Credit.extend (k:=384) cost_9602 (by decide) (by decide) (by decide +kernel)
private theorem cost_8834 : Credit 0 19118 (halfPrice t3 t3) price 8834 213817122319648651 369419236727748633760379879022914011963 :=
  Credit.extend (k:=384) cost_9218 (by decide) (by decide) (by decide +kernel)
private theorem cost_8450 : Credit 0 19118 (halfPrice t3 t3) price 8450 312393365686679259 367355517288945863717696913341231407413 :=
  Credit.extend (k:=384) cost_8834 (by decide) (by decide) (by decide +kernel)
private theorem cost_8066 : Credit 0 19118 (halfPrice t3 t3) price 8066 448790675448608171 364506106831054363085321555913438662300 :=
  Credit.extend (k:=384) cost_8450 (by decide) (by decide) (by decide +kernel)
private theorem cost_7682 : Credit 0 19118 (halfPrice t3 t3) price 7682 633969737042241856 360646034563340626613793010577610688832 :=
  Credit.extend (k:=384) cost_8066 (by decide) (by decide) (by decide +kernel)
private theorem cost_7298 : Credit 0 19118 (halfPrice t3 t3) price 7298 880594352560005496 355516448168979358065979527539586840447 :=
  Credit.extend (k:=384) cost_7682 (by decide) (by decide) (by decide +kernel)
private theorem cost_6914 : Credit 0 19118 (halfPrice t3 t3) price 6914 1202723853696909624 348831403425968127109554447466934686871 :=
  Credit.extend (k:=384) cost_7298 (by decide) (by decide) (by decide +kernel)
private theorem cost_6530 : Credit 0 19118 (halfPrice t3 t3) price 6530 1615245755422244747 340289920531547912701382731279354637676 :=
  Credit.extend (k:=384) cost_6914 (by decide) (by decide) (by decide +kernel)
private theorem cost_6146 : Credit 0 19118 (halfPrice t3 t3) price 6146 2133015176642153553 329594081279166753947103769233391553972 :=
  Credit.extend (k:=384) cost_6530 (by decide) (by decide) (by decide +kernel)
private theorem cost_5762 : Credit 0 19118 (halfPrice t3 t3) price 5762 2769694917723588944 316472843190859175655251976203408989723 :=
  Credit.extend (k:=384) cost_6146 (by decide) (by decide) (by decide +kernel)
private theorem cost_5378 : Credit 0 19118 (halfPrice t3 t3) price 5378 3536328274022019714 300711435769963168932426704035544765167 :=
  Credit.extend (k:=384) cost_5762 (by decide) (by decide) (by decide +kernel)
private theorem cost_4994 : Credit 0 19118 (halfPrice t3 t3) price 4994 4439722877005944774 282184098836143869319914598276326966159 :=
  Credit.extend (k:=384) cost_5378 (by decide) (by decide) (by decide +kernel)
private theorem cost_4610 : Credit 0 19118 (halfPrice t3 t3) price 4610 5480772834324476033 260887568760659982170371090385115911083 :=
  Credit.extend (k:=384) cost_4994 (by decide) (by decide) (by decide +kernel)
private theorem cost_4226 : Credit 0 19118 (halfPrice t3 t3) price 4226 6652890733421416610 236972102804192959157622307089743812642 :=
  Credit.extend (k:=384) cost_4610 (by decide) (by decide) (by decide +kernel)
private theorem cost_3842 : Credit 0 19118 (halfPrice t3 t3) price 3842 7940751931628756709 210765696199845463872723453806682907950 :=
  Credit.extend (k:=384) cost_4226 (by decide) (by decide) (by decide +kernel)
private theorem cost_3458 : Credit 0 19118 (halfPrice t3 t3) price 3458 9319562313805117350 182786752871333045128220882272028871886 :=
  Credit.extend (k:=384) cost_3842 (by decide) (by decide) (by decide +kernel)
private theorem cost_3074 : Credit 0 19118 (halfPrice t3 t3) price 3074 10755040582215339935 153742255844656586700088156808959996947 :=
  Credit.extend (k:=384) cost_3458 (by decide) (by decide) (by decide +kernel)
private theorem cost_2690 : Credit 0 19118 (halfPrice t3 t3) price 2690 12204254053693319254 124508769310548234013187850423608627695 :=
  Credit.extend (k:=384) cost_3074 (by decide) (by decide) (by decide +kernel)
private theorem cost_2306 : Credit 0 19118 (halfPrice t3 t3) price 2306 13617364898025549513 96094811005654354518301430186704457536 :=
  Credit.extend (k:=384) cost_2690 (by decide) (by decide) (by decide +kernel)
private theorem cost_1922 : Credit 0 19118 (halfPrice t3 t3) price 1922 14940239515899784486 69586267725751397895242641202733269876 :=
  Credit.extend (k:=384) cost_2306 (by decide) (by decide) (by decide +kernel)
private theorem cost_1538 : Credit 0 19118 (halfPrice t3 t3) price 1538 16117760346158389318 46078013462869905264974383986822309854 :=
  Credit.extend (k:=384) cost_1922 (by decide) (by decide) (by decide +kernel)
private theorem cost_1154 : Credit 0 19118 (halfPrice t3 t3) price 1154 17097573416468904876 26597592726570573147109621625761063202 :=
  Credit.extend (k:=384) cost_1538 (by decide) (by decide) (by decide +kernel)
private theorem cost_770 : Credit 0 19118 (halfPrice t3 t3) price 770 17833923926851084362 12027354521720478310325762463622707439 :=
  Credit.extend (k:=384) cost_1154 (by decide) (by decide) (by decide +kernel)
private theorem cost_386 : Credit 0 19118 (halfPrice t3 t3) price 386 18291191284832995947 3032974413613880123948674089963125750 :=
  Credit.extend (k:=384) cost_770 (by decide) (by decide) (by decide +kernel)
private theorem cost_2 : Credit 0 19118 (halfPrice t3 t3) price 2 18446744073709551616 0 :=
  Credit.extend (k:=384) cost_386 (by decide) (by decide) (by decide +kernel)

theorem paid : Paid 0 19118 (point rate t3.eval t3.eval) price 2 S 0 :=
  Credit.root cost_2

theorem tilted_price : ShrincsGolfCandidate.Match.tilted (expRow 0).b 19118 (tiltedRate 0)
    (cost zr x3.table x3.table) ≤ (price : ℝ) / S :=
  Paid.root (C:=9559) (by decide) (by decide) (by decide)
    bound3.tb.1 bound3.tb.1 bound3.len bound3.len major3 major3 paid

end
end Next60.Cost.Fraction.Stopped.Price4
