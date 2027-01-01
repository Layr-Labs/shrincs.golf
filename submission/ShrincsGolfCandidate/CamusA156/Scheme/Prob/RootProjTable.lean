-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Scheme.Prob.RootMissFormula
import ShrincsGolfCandidate.CamusText.MathBlocks
set_option autoImplicit false
set_option exponentiation.threshold 512
set_option maxHeartbeats 2000000
set_option maxRecDepth 24000
section
namespace A156.RootProj
open A156.Partition A156.Three A156.Tail A156.C4 A156.Sampling A156.Accepted
open A156.Episodes A156.Episodes.DirectRoot A156.Fts A156.GuardedRoots
def Q192 : Nat:=2 ^ 192
def rootPrefix6Table : List (List Nat) :=
[
 [0x0,0xe9f43fcb76cb13fada25f69463e021302da7ed554ffdd,0x94a224a15b2225967306c42590027b8d319b860741f923,0x1bcad0eec37698e4a5f6b736cc690e4dc21a571f1316848,0x3560a8f0c9fb7b163d73167582d832d53542bffa52b095a,0x5414756e30492c4100b356e2e4e6b409e9ed325786dfc51,0x76d378b630ba0f806e6b542d92a122f2625d27911901190,0x9cdbd4bb92726a0369aa2b4e461666604bde6f5607275ce,0xc592406eb034ac6f3835d6dc057aca5b96360803c7a991f,0xf0766ac6b504731e030f9f48a2b4b0ce6fcb64c2f6df917,0x11d1de62a8a14f590797ac92424c397de52dbb404b6cf00c,0x14b304e666d9d58861096b7cda673e0aab44d8fa6a12c0f4,0x17a63e746354067843c8f05bca52f2f680a3f3650b232b20,0x1aa7abe4a6e34cf47f95334cdc0bfe47fb74965de1fc81cf,0x1db405a1184d4bdd8b0f65ed30471f78c32bf77bec8aed2f],
 [0x814327e3b94f462f76a8a59e0b1bc56d91ecd00814328,0x4043e142ea547d694c6611d397662fbf99e1a091a50fe38,0xc996dda0c50f39ea3595f584297b0b968bf19b0051231c0,0x15ed805480d1c0b1f0ddef670e550592b0bbfb097140b710,0x1ed8d759030dfa28414fe309714880b49119d1bb71d341ef,0x2739a240fd78d2bb57028bd4bcf47a7c905f60a552752fd3,0x2f1627cd0b3e695457ca9cc611d775d96577888af407fbd1,0x367897b1b0eec40daba37e822168aff6ca9235c394b8758d,0x3d6ac081f0e8f169dcbf2be1a5f6fd0cfb81b63d1c4fa113,0x43f5df0a947aa25d5cd3243a70b6493d8cba242ff0598889,0x4a22a02a8448f0a7dc917d53b8f047f5c9a5a6a0ee77d085,0x4ff90d64c70ddae8799e04b83d3427c58ea8295469a10f34,0x55807b0876770e7b427fe18379fe7be704b35712200fe33c,0x5abf82f18ef32d0980445c67b736e8bddc12324f5d2d8963,0x5fbc0b41b9d1331d857d79ecd6f500b37e6268e95b1ae716],
 [0xa3814232a6541fab13bb1a661a4724343869a695e37a942,0x1bc226b2651a5c2aec94c9eaa64ecf3f30b55677c7a75ea3,0x2cb3136ddae106f15be87f29c8c59693ae67b3dc2ee35595,0x3abb68f2355eecc35184e687e04ab7db2666383369c72bd3,0x4677f676bda8346bb9e31c346b607f45d14f73778341c19c,0x508ff73684e5a00528ef1739d843d50cdbac8c1b40e838fe,0x596f3857a07fb590721e9bff9a274464a86f51fb2df0fbf6,0x615a2c842f507c4d1ea128533caec8a39b94ee090e768e51,0x687f1b18d7a84bf31fe7e1ab323d96071f5b99798edd7789,0x6eff6ed6a240322d58df60da62a846d9e4b1449549daa0db,0x74f4804f31ffdc45ac68a876161a7001be6831bfac89c4f5,0x7a722ca0a37f06805d503eef9fbbb19d37e01fe54fce9c4e,0x7f885c4c3de61bdab66131a8905700567288e8bdd155f81c,0x8443ff9d3ab9e0e093b16729dfa2e13652759422dc424f6e,0x88afbdd853768f3e022b9826a739f8e65cb65f8971227b4b],
 [0x248ee917af91b03ad2fb51eb3a592d810e8a460678e586cc,0x3c473198f58ff4dda614d78a188ba5197cdd9d1de05e2f34,0x4ed261db7df36c0aeae0a0da7ef88f2071a8e81400ec3586,0x5d03b72703ab71413906e15e6096d3cf101992ef30e406c3,0x685de05a08e680a0e1052fa70b69de98b26bfe563cb5d1c3,0x71d420fd29979fa3bb81f9d2bceabebfd9fb950b1ddb2347,0x79f2e69ddbc780770b677d9d904c5aaa90cbf05a4d55d773,0x810f1cb52976559d5561f70f123d08876bbe4e35ee47f196,0x8760143f0d3204d292671659727f8b84d4718a94b6df5409,0x8d0c5feb30d90446305d568541800fd0f0ff67c98e8cccd0,0x92305396e40cf646184d6f2e893c798234edbf8b4d012890,0x96e182fb5679678ad948b876e50bd9fa089f057dcbfbd99f,0x9b30caf5ed246e21b918a411bfc4ed5f8ec85f8a36d70fcc,0x9f2b99f3fbd983c1dc6dd223a8e390c60a9fc4d0a4b8498d,0xa2dccc8924184eb79e881910a4858687fa5975d885ca255e],
 [0x4128326f0e69ffeede9b54affa6cfbcc8a17d1a593c12eff,0x59675ff50b42014d3d3b51c1202c29935589ed99e8324bd8,0x6ae4175ea109d35946f4276164317ba6d08940604c8a940c,0x77dadfb6a0bbce19f5cf4fcff711d9dd70f2426d162f7c38,0x82075ad6e8c5c2903052c0c52c85ea6067e6fb4d922bac23,0x8a64552eb0728513c733ccc284c9a3b86b191c09f813983a,0x917e1359255277278289de5b333096e8ec1550e6106ec7ba,0x97a8096e77ae0278c0309b61a672a0fbc6d9f755e6dc5502,0x9d17d707c2c63233a953bbd48acd04c3f7bc01790c2fcb06,0xa1f26385e958cd777390c329d7991bae7df646109b8caf3b,0xa65274b8486e0495afb3f0e93433f7a00ca44c87ae3ecb70,0xaa4c370b7ed09cabbd8ca7e5f3bf4f2c67e4410da054e5a8,0xadef49155f67937a365a4d9f8572b038e18655f9489b37bf,0xb148023410628c1cd9d8b78c02d3ecd323325261562ccd8c,0xb4604b5e8ac4c75ce193ee614a0a6c28f9e7b1b4237f931c],
 [0x5a7da5b42bb5decd26712c90183236f883a64f3109cc24a7,0x712b0316496f893460c8ffbe661634538dfb6fe04119e2da,0x80ebf3801330ee235f84e247a28e3f7a97519cee3927d060,0x8c6db277eaaf05122b9c8e031cb517aeb6f059325ad274d9,0x95607a13ea021b821f338a73ace1f5f6bd85ade5b23109ce,0x9caec8ae673377ff4891bb5627df9268a4105830634e0079,0xa2da2acac4d4ab6797c6d45dc620d48da07f58b215b19158,0xa82f34e4bb815a98f4b4743f11d3075630e989991884f6db,0xacded177fb9fcf933e897d31e599ada75fcfe1a6d1f11972,0xb10a76dffdddecc78a2e59b5da60053bd50c5b1fd7c76483,0xb4ca48a1dbc1f008c7f6ffd5aaa9fd6355a8de21f76ce719,0xb8305fcb2e62b39397c57d895cac15a24d9131b12c368fa6,0xbb4ab013e2081557ee26f671a9d839c90ddb83187d76d212,0xbe24351223a674296dbf9611bb6a8d5d0610fe01a52f2ba7,0xc0c5b90e811f25c8086ab3ed26fcc0a86af95844e52c71a9]
]
def replayIeNumTable : List (List Nat) :=
[
 [0x0,0x1c3a52,0x8bd8b18d6cc,0xcbea07943abf6a16,0xbee03c697dafb53ff91ec,0x9289f9fbaafcf8d76f3439f866,0x64ef5250480f9099c5b789fc4e3acec,0x40f06cd729d4374a5930fbc4d0a0604f3096,0x27dd68aea020f11168780b39ca0ee2dc8e5f51a2c,0x17a5b95ab709134bee5a987b646e5679c897a80bce69c6,0xdaa60528e0f36cd9d9a9f11ed02a8a8b17ccef74ec6298e36c,0x7bc8f2032cbf63f3252fe745722b3f16ab2397850d84b30adc23b76,0x44edc6fae2ed0ba765c10370637ea900a6427cfea7a3c88bfde7871e93ac,0x25dd356baa5e6e77f7d2640f5b2449c0ee9be6da2681f1cb44511ee760afa8ba6,0x14908d3d09b71b0c28eb0eab6b66e5bbc38185b2b15ab958deec6ef6a42c9109b422ec],
 [0x3f60,0xf5b3eb84dd,0x177a394851cd3ee9,0x13ea112ba775e83acfd85,0xda75fd8b50897add626721c39,0x87645f9558c826975a39faa7591b8d,0x4f366cd64f2853775a98f9c08c4f4f0ce11,0x2ca94e71011969dbc80d23886308f87a7c99bf75,0x188af18a43a34689577211716325627edcb3437954249,0xd3c6f9b52a5b3ad482b369b5aacfc27c920e4aa091452a61d,0x709826138859e98691c663ef5aea1c6d81cee893cb3074cd47afc1,0x3b328b8d00ad57265767dafc20e21ca6a0baee031899791ab1e76abcd05,0x1ed8ade8f5f73d9cb6cd72abd4a019d3eac0d76b4c2c5fac306360a0a989f7f9,0xff4d6c16ed443d7291bf99507536bea347f4f16130d2780c39497b7d4c0cdd2bcc2d,0x8344494e723e0d844e5ddb939b6aab9b2b7431999582619a84010e55ea8773ad289b6c6f1],
 [0x9ec2e87f0,0xd22ec77fc3701b,0xa4f54d8b270df6b439b,0x69a301e0f149df221dc91a73,0x3dc6146fc64c28e890c128852f24b,0x226b7bd8872983c3a2fd04a0d4ef57051b,0x129f7ec8f636eacb9e87f447aa1f7673ba550a3,0x9e14c3531b821aa39051d58798e3cca2b95a3471663,0x52b324db18a522d316e8caade5050f1d1a6141be4d8024db,0x2ad0602e9120d0707dfc02fc8eb37eac208b5225e44d064ff0f6b,0x15fc945d353122da9cd8e437b9285bf5891d04c5775e00fa72abab0d53,0xb380e4524c56f34afc8b2d58fb1c122f962199d8f1f46f2df7873328bf1eb3,0x5b1ef754242fac9a7c8e0f8e648aad6d356a7526cd49dec57d40b294985fe76898b,0x2e0f0c314cd64840246f74442ca88acf7f1a1871f4d5f32d07345466e92db815c01d983b,0x1732cfefa6773c3e432f8b3371cfe69c5249cd9ee3814815ff094ce898dbf7d085bb640416d83],
 [0x464d4c092fa8c,0x387eb9484349669da5,0x2401566733abf8985b4a90d,0x14b540619a5385f07d21d8350981,0xb531120801598c430890a0eb9ffc74f5,0x6050c73fb85bfc09557b7402dba476e9b4919,0x324a852448d29e2b0a5c238300e57f9ae80f83baed,0x19f0a599d021b353f86c4339aba0be64e00ba2ffafe8961,0xd42ec7a2bba7077e8159c574a31f587f4869860e6f968c47fe5,0x6bbf5b08174b7b7b1abe15abd53b9591e3bfe225aaa47055592fc9a9,0x366d8c622936f08a26b8253b8151ea50cf56cb80770eb7efbeecf8e75c19d,0x1b60e94650c0a96e77e51867d23be9162c9627b07b22cf400f51d5b4ee85fe1531,0xdb99556e41641dc98c22b7714d839875a341ee1ddc7bb237b5cc514916bd807bcd4115,0x6dc5e3630d9b86aa23b39e083f1d92b7ecd250dbb5fdc35540ab3ad0438c947ca777c110af9,0x36be0802f58ba5038a79b3b2f78689644255e0ceced6d77d17a6b7065b14b906d4d2c230163eb84d],
 [0xf825f2d71aaa3088,0xa5f2f01f9da8002060fd3,0x60b34c7429791892cf24f673cb,0x34d890cc83327174e6ba8a00c892e83,0x1bf140bff5a0eea160f849461f283e38864b,0xe7e9864dc7b585b9a51b1e0d2caaf3977ccccc8b,0x76d43139db83abf424d6c4646019286301bea036854e3,0x3c5e593ba0f186520cbbb284b6f6d319a3f3ca6b2568ac3193,0x1e7a2d052cd769ddb01a86fa1e90f1eeaf809e03ac895bcf299b21b,0xf501f3ed2383d4305e35fe67f1b06ea8760eebb582a24c8404030e85fdb,0x7aa35f528946703e9ca28414b6a73d9d3a283d07d8c0d05fb3f01d570f7b9093,0x3d3342f616fed21f7e5a0afa495db9a6ed66b68047d6910a352c6074dc49f5b64e263,0x1e7700daff22ab47686318c3f2985bb108042d80c3134fd58c4ab4b4be1bdabd7875adf8cb,0xf2238688bd76bc36aa99c83defa6a0bdd3ade6b5585b2417748230a67df6bc2acfa023efd4df2b,0x7812f49042da257a1f2eae07b975a0ad1d19496174ab9629fe636c245ecc4a4bb8fe026bd2ca62542c3],
 [0x2aa87f6cfd244a2b2614,0x1a004269267878a8a1b3c676d,0xe6fbcbc1b9b959d87df4c20399b85,0x7a9fff4bc4b6dbe7a625d6c4f7cb7fb3d9,0x3f92cc1e366b48062f47c900f952f202f7246cd,0x207ff995149e3a6056f37694a2ebb8aca5d2bb9a0cb1,0x1076aa4b5465eb3ee897012383cd77f81dfd169313aa168c5,0x84967d28646cea951f89cd215a858110bf8bf82ce0d25ebb0d4f9,0x426bd868fe19453d02e00caf32f56981586832f84d74beb94d70cad83d,0x2127486d51d388429e3659cd21f6365d263e6884a0632e9f3f7d7de9915ac41,0x1080246225cc72e6b3bc6bd624f027feac8bc0e68f8b0113146f0dfacddfe2cfc675,0x831787a0990169fc2019f85ecc951225f8bbecf545e87b51b18e48dac3d822bdca31b6c9,0x40f7cf2135d5d8818078b0e0835e44cfb941461feec4515638ea4134b9f74421c0b5fe49b126d,0x20255cc99079bf580db5624e724e496c78b4adb9b0d819dd52999dee5be7aeeb444cfa5c2fb5ca3791,0xfe254cd58d6d78b1436ccd13dab7cb68f8f4d4825ca420cc4a1816e26fd86cfca10ceb28bbaab96c1b6e25]
]
def rootPrefix6 (n t : Nat) : Nat :=
 if n < 6∧t < 15 then (rootPrefix6Table.getD n []).getD t Q192 else Q192
def rootPrefix6Rat (n t : Nat) : Rat :=
 (rootPrefix6 n t : Rat) / (Q192 : Rat)
def replayIeNum (n t : Nat) : Nat :=
 (replayIeNumTable.getD n []).getD t 0
theorem replayIeTable_checked :
  ∀ n : Fin 6,∀ t : Fin 15,
   replayIeNum n.val t.val ≤ ieDen n.val t.val ∧
   rootPrefix6 n.val t.val ≤ Q192 ∧
   replayIeNum n.val t.val * Q192 ≤ rootPrefix6 n.val t.val * ieDen n.val t.val ∧
   ((n.val=0∧t.val=0) ∨
    (rootPrefix6 n.val t.val - 1) * ieDen n.val t.val < replayIeNum n.val t.val * Q192):=by
 decide +kernel
theorem balancedDirectProb_le_rootPrefix6_of_ieNum (n : Fin 6) (t : Fin 15)
  (hie : ieSum A156.Close.books n.val t.val=(replayIeNum n.val t.val : Int)) :
  balancedDirectProb A156.Close.books n.val t.val ≤ rootPrefix6Rat n.val t.val:=by
 have hchk:=(replayIeTable_checked n t).2.2.1
 unfold rootPrefix6Rat Q192
 apply balancedDirectProb_le_ceil192
 rw [hie]
 exact_mod_cast hchk
theorem ieSum_zero_zero (β : Books) : ieSum β 0 0=0:=by
 unfold ieSum
 have h64 : ((List.finRange 64).map fun m=>ieSign m.val * (1 : Int) * (1 : Int)).sum=0:=by
   decide +kernel
 have hinner : ∀ (g : Fin 2) (x : Fin 8112),
     ((List.finRange 64).map fun m =>
       ieSign m.val * ((countA β g x m.val : Int) ^ 0) * ((countB β g x m.val : Int) ^ 0)).sum=0:=by
   intro g x
   simpa only [Int.pow_zero] using h64
 have hzeroList : ∀ {α : Type} (xs : List α) (f : α → Int),(∀ a ∈ xs,f a=0)→ (xs.map f).sum=0:=by
   intro α xs f hf
   induction xs with
   | nil=>rfl
   | cons a xs ih =>
     simp only [List.map_cons,List.sum_cons,hf a List.mem_cons_self,Int.zero_add]
     exact ih (fun b hb=>hf b (List.mem_cons_of_mem a hb))
 exact hzeroList _ _ fun g _=>hzeroList _ _ fun x _=>hinner g x
theorem cell_0_0_exact (β : Books) :
  balancedDirectProb β 0 0=0 ∧
  balancedDirectProb β 0 0 ≤ rootPrefix6Rat 0 0:=by
 have h0 : balancedDirectProb β 0 0=0:=by
  rw [directRoot_balanced_avg_eq_ie,ieSum_zero_zero]
  have : ((0 : Int) : Rat)=0:=rfl
  rw [this,Rat.div_def,Rat.zero_mul]
 have hrat : rootPrefix6Rat 0 0=0:=by
  unfold rootPrefix6Rat rootPrefix6 rootPrefix6Table
  have : ((0 : Nat) : Rat)=0:=rfl
  simp [this,Rat.div_def,Rat.zero_mul]
 exact ⟨h0,by rw [h0,hrat]; exact Rat.le_refl⟩
private theorem books_all6_iff_eq (g : Fin 2) (x y : Fin 8112) :
   (∀ d,d < 6→ A156.Close.books.roots g x d ≤ A156.Close.books.roots g y d) ↔ y=x:=by
 have hget : ∀ (r : Fin 8112) (d : Nat),A156.Close.books.roots g r d=(rootWord g.val r.val).getD d 0 :=
   fun _ _=>rfl
 constructor
 · intro hle
   have hxs:=rootWord_spec g.val x
   have hys:=rootWord_spec g.val y
   have hsum6 : ∀ (w : List Nat),w.length=6→
       w.getD 0 0 + w.getD 1 0 + w.getD 2 0 + w.getD 3 0 + w.getD 4 0 + w.getD 5 0=w.sum:=by
     intro w hw
     rcases w with _ | ⟨a,_ | ⟨b,_ | ⟨c,_ | ⟨d,_ | ⟨e,_ | ⟨f,_ | _⟩⟩⟩⟩⟩⟩ <;> simp at hw
     simp [Nat.add_assoc]
   have hxsum:=hsum6 (rootWord g.val x.val) hxs.1
   have hysum:=hsum6 (rootWord g.val y.val) hys.1
   have h0:=hle 0 (by decide); rw [hget,hget] at h0
   have h1:=hle 1 (by decide); rw [hget,hget] at h1
   have h2:=hle 2 (by decide); rw [hget,hget] at h2
   have h3:=hle 3 (by decide); rw [hget,hget] at h3
   have h4:=hle 4 (by decide); rw [hget,hget] at h4
   have h5:=hle 5 (by decide); rw [hget,hget] at h5
   have hweq : rootWord g.val y.val=rootWord g.val x.val:=by
     have hxl:=hxs.1
     have hyl:=hys.1
     have hx16:=hxs.2.1
     have hy16:=hys.2.1
     rcases hx : rootWord g.val x.val with _ | ⟨a0,_ | ⟨a1,_ | ⟨a2,_ | ⟨a3,_ | ⟨a4,_ | ⟨a5,_ | _⟩⟩⟩⟩⟩⟩ <;>
       simp [hx] at hxl
     rcases hy : rootWord g.val y.val with _ | ⟨b0,_ | ⟨b1,_ | ⟨b2,_ | ⟨b3,_ | ⟨b4,_ | ⟨b5,_ | _⟩⟩⟩⟩⟩⟩ <;>
       simp [hy] at hyl
     simp [hx,hy] at h0 h1 h2 h3 h4 h5 hxsum hysum hx16 hy16
     have ha0 : b0=a0:=by omega
     have ha1 : b1=a1:=by omega
     have ha2 : b2=a2:=by omega
     have ha3 : b3=a3:=by omega
     have ha4 : b4=a4:=by omega
     have ha5 : b5=a5:=by omega
     subst ha0; subst ha1; subst ha2; subst ha3; subst ha4; subst ha5
     rfl
   exact A156.Fts.rootWord_injective g.val hweq
 · intro heq d _
   rw [heq]
   exact Nat.le_refl _
theorem cell_1_0_exact :
   balancedDirectProb A156.Close.books 1 0=(1 : Rat) / (8112 : Rat) ∧
   balancedDirectProb A156.Close.books 1 0 ≤ rootPrefix6Rat 1 0:=by
 have heq : balancedDirectProb A156.Close.books 1 0=(1 : Rat) / (8112 : Rat):=by
   unfold balancedDirectProb
   have hperG : ∀ g : Fin 2,
       (uniform63.iid 0).run (fun bs =>
         DirectRoot.charge A156.Close.books (mkProfile 1 0 bs) (mkPalette 1 0 g bs)) =
       (1 : Rat) / (8112 : Rat):=by
     intro g
     simp only [Mean.iid,Mean.point,DirectRoot.charge,Mean.prob,Mean.bind]
     have hinner : ∀ x : Fin 8112,
         roots.run (fun y =>
           ind (DirectRoot.good A156.Close.books (mkProfile 1 0 Fin.elim0) (mkPalette 1 0 g Fin.elim0)
             (Fin.cases x (Fin.cases y Fin.elim0))))=(1 : Rat) / (8112 : Rat):=by
       intro x
       have hiff : ∀ y : Fin 8112,
           DirectRoot.good A156.Close.books (mkProfile 1 0 Fin.elim0) (mkPalette 1 0 g Fin.elim0)
             (Fin.cases x (Fin.cases y Fin.elim0)) ↔ y=x:=by
         intro y
         have hvec : Fin.cases y (Fin.elim0 : Fin 0→ Fin 8112) =
             vecAppend (Fin.cases y Fin.elim0) Fin.elim0:=by
           funext i
           have hi : i=0:=Fin.ext (by omega)
           subst hi; rfl
         rw [hvec,directRoot_good_iff_digitHit]
         have hd : (∀ d,d < 6→ digitHit A156.Close.books g x (Fin.cases y Fin.elim0)
             (fun j : Fin 0=>(Fin.elim0 j,Fin.elim0 j)) d) ↔
             ∀ d,d < 6→ A156.Close.books.roots g x d ≤ A156.Close.books.roots g y d:=by
           apply forall_congr'
           intro d
           apply imp_congr_right
           intro _
           unfold digitHit
           constructor
           · rintro (⟨j,_⟩ | ⟨i,hi⟩ | ⟨j,_⟩)
             · exact Fin.elim0 j
             · have hi0 : i = 0 := Fin.ext (by omega)
               subst hi0; exact hi
             · exact Fin.elim0 j
           · intro hle
             exact Or.inr (Or.inl ⟨⟨0,by decide⟩,by simpa using hle⟩)
         rw [hd]
         exact books_all6_iff_eq g x y
       rw [roots.cong (fun y=>congrArg ind (propext (hiff y)))]
       have hcnt : roots.prob (fun y=>y=x)=(1 : Rat) / (8112 : Rat):=by
         unfold roots
         rw [uniform_prob_eq_count (by decide)]
         have hlen : ∀ (inst : ∀ y : Fin 8112,Decidable (y=x)),
             ((List.finRange 8112).filter fun y => @decide (y=x) (inst y)).length=1:=by
           intro inst
           have haux : ∀ (xs : List (Fin 8112)),xs.Nodup→
               (xs.filter fun y => @decide (y=x) (inst y)).length=if x ∈ xs then 1 else 0:=by
             intro xs hnd
             induction xs with
             | nil=>rfl
             | cons a xs ih =>
               have hc:=List.nodup_cons.mp hnd
               simp only [List.filter_cons,List.mem_cons]
               by_cases hax : a=x
               · subst hax
                 simp [hc.1,ih hc.2]
               · have hne : x ≠ a:=fun h=>hax h.symm
                 simp [hax,hne,ih hc.2]
           rw [haux _ (List.nodup_finRange 8112),if_pos (List.mem_finRange x)]
         exact congrArg (fun k : Nat=>(k : Rat) / (8112 : Rat)) (hlen _)
       exact hcnt
     rw [roots.cong hinner,roots.const]
   rw [uniform2.cong hperG,uniform2.const]
 refine ⟨heq,?_⟩
 rw [heq]
 have hchk : 1 * Q192 ≤ rootPrefix6 1 0 * 8112:=by decide +kernel
 unfold rootPrefix6Rat
 have h1 : (1 : Rat) * (Q192 : Rat) ≤ (rootPrefix6 1 0 : Rat) * (8112 : Rat):=by
   have hnat : ((1 * Q192 : Nat) : Rat) ≤ ((rootPrefix6 1 0 * 8112 : Nat) : Rat) :=
     Rat.natCast_le_natCast.mpr hchk
   have hone : ((1 : Nat) : Rat)=1:=rfl
   have h8 : ((8112 : Nat) : Rat)=8112:=rfl
   rw [Rat.natCast_mul,Rat.natCast_mul,hone,h8] at hnat
   exact hnat
 have h8pos : (0 : Rat) < (8112 : Rat):=by
   have : ((0 : Nat) : Rat) < ((8112 : Nat) : Rat):=Rat.natCast_lt_natCast.mpr (by decide)
   simpa using this
 have hqpos : (0 : Rat) < (Q192 : Rat):=by
   have : ((0 : Nat) : Rat) < (Q192 : Rat):=Rat.natCast_lt_natCast.mpr (by decide)
   simpa using this
 have hinv1 : (0 : Rat) ≤ (8112 : Rat)⁻¹ := Rat.le_of_lt (Rat.inv_pos.mpr h8pos)
 have hinv2 : (0 : Rat) ≤ (Q192 : Rat)⁻¹ := Rat.le_of_lt (Rat.inv_pos.mpr hqpos)
 have h2:=Rat.mul_le_mul_of_nonneg_right (Rat.mul_le_mul_of_nonneg_right h1 hinv1) hinv2
 have hc1 : (8112 : Rat) * (8112 : Rat)⁻¹ = 1:=Rat.mul_inv_cancel (8112 : Rat) (by decide)
 have hc2 : (Q192 : Rat) * (Q192 : Rat)⁻¹ = 1:=Rat.mul_inv_cancel (Q192 : Rat) (by decide)
 rw [Rat.div_def,Rat.div_def]
 grind
end A156.RootProj
end


