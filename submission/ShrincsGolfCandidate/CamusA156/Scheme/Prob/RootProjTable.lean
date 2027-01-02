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
 [0x0,
  0xe812dc1f4a1356814a8db881c4efb8fc26f0335e276aa,
  0x9b71d511815893d8874fa20bef88911e36c1865747d295,
  0x1c2272f679278ade1f47ffa03e99107f65d61b215722870,
  0x354e4fbc8308907de8f95e233710a04510031805d806167,
  0x538db30a53b93379548cfc153e89088bb0d4790f512cc88,
  0x75e21ae8365807ee1ba070ecfaf2ca4463afedd4add78ed,
  0x9b8f38d15e74885780dc51d893c0d565013ce7e76af854f,
  0xc3fb954d46f41ce4c132e87e02d6154dcffe6a9b0e85b4e,
  0xeea6fe2100267761ffeef4c9a9455e4d9f545547463ac2f,
  0x11b2603b29070b64d3edc3668e20c69faf25ee974522b802,
  0x1491e8e856583982e796bed83b49d01f034d2ed4612e259b,
  0x17844dda6b8e80c1281ff5cebbb20b6e2616b1bf00150fdd,
  0x1a858ed6b6e1b4d495a97d065cc587eaf9d37ca27d91980c,
  0x1d92450cee03b4c8f6d62cfbebb60366f59438782387e0ff],
 [0x1414141414141414141414141414141414141414141415,
  0x40b0d08d5223105b0724f57ccb218402df1ccc2e47270f1,
  0xbeac583d9370ac57d350a17cc45fb1a181b681f6cfffae5,
  0x148b2aaca87bf162ac6df2748484118d0549847ac062554e,
  0x1cfe4fa0879ef9c2379bf8eafea7d438406b73e7318a15ce,
  0x251571de3e6458ef45a25332b0e69f54c13208bc24022e5f,
  0x2cc8a58923e0cdcf76ab28ce674950335e50dc4dbaba6597,
  0x341896637e2a740872a3c681e3c5d9c1c77b2eb1d8fa54aa,
  0x3b089b9b12b39271d60bc805c9a37fb2506759c63681d1a9,
  0x419d49d41e59170a6cfa6252a708b02754a5e7b960360b1f,
  0x47dbd7235486d881c2557974884e8089d4b2459acc06877c,
  0x4dc9b3c2163287cbe4a5c247c23c3481749431a5c45825a9,
  0x536c427d8ac5d3d9e10b685750c5022cb7ab473d129e2392,
  0x58c8abeae9161607fb4ffbe44d054340e0c1b3d171df787e,
  0x5de3c66e2bbae1b402c45ccf34930445bb831f0c209b1f06],
 [0x98a59609c8d328c9b5ed703e57bc6c67ae401d45b97882e,
  0x19f258fc2c220d753dc1311c8850af53c4e7147eb4bb6f0a,
  0x29a4a41f53b801c9a76928830a3c4ac36c9a0ebca801cb48,
  0x3703ec0edc3a01d72351173b6957ca678d966159a8d52415,
  0x4279a9704a1b28e82edd2775ef08b59290fb6229376ee5eb,
  0x4c7f7234ec4ff8e4de070d728b6b8c777c1e0ea184722231,
  0x55693089027c3a89ff019a346b304971689576dc8f666a38,
  0x5d6f07bf3653ec88bfc626bd9272707ff75c9a1a1f6fd917,
  0x64b859878bb7a261f79652d72a5233dc2c62ff1c8e44bcca,
  0x6b625cad4f34fc382156dc9b7e64e6f1ff8779dbd0f7dfd4,
  0x7183b705112d0d0b08adf1efbd81b1e18eb611fcd7952289,
  0x772e80ce949bcd6d3d8f8aa2628ce35117258803c90af58b,
  0x7c7179e52c391f656a4a32f588cbb0b02dcfe0a8db99724f,
  0x8158d38da8fff8bd18d0413d137bcbb6dfe46e9f9c2be4e8,
  0x85eebe212ebdd059434aa1c91345585d64d845dff3baae26],
 [0x21134920d26cb36a5537d5f353baecacbee6e88787acba75,
  0x3811c6e6e7b1bfc928e1ae424e91163cc6173cfc123a3c2f,
  0x4a1abaa6a555adc12ebd56563ad7e5ff641c9a611206316d,
  0x58384c9cee6288962b72c89f4a441c7ba3200b48d4b64918,
  0x63b4a4a97f96e96082b0120070c3ae4315cffea9a4486b41,
  0x6d6270c57f12e7cbf53dd631fcd11033586ca7e79b067395,
  0x75c02584515692ea8a41667c83d6688de617c59c40c067b8,
  0x7d1cc544dbab96bd3306227f4f9212be446a881bc415e961,
  0x83acf23272b96a4f71dc96c4cc81ba45e725c72f99f627ea,
  0x8995efe73e890f1512f14d80c298db6862a83ceeea35edc6,
  0x8ef36d16396f186ba8812bd3cf4623609315628a1dc319e2,
  0x93dab55a633e570ba60fc595a8a2572e12ea4cb65612450f,
  0x985c9478f75a8c1d5c9677bd77e1932272198cfe961286b9,
  0x9c86890096473ff2711a2cc4f17a6a1febb98b76e68ac585,
  0xa06393326d6f233a10de0261d9afda0c30fd208370ce28f5],
 [0x3bb69fc2809dd20cc4f92f75600c1dc0a80eb6ea7ac09c77,
  0x5415d2590e03e9b9437a6b5959fa02c15624c601ea782ee4,
  0x65bef95fbb848066a25d5584d04188871cbab015add417a0,
  0x730b9ac383e83d65df441f2eeca1a3c22dcb48116be92e3e,
  0x7d98a296c0245f2fe24122db932206b5e696bf89f6f5ffe6,
  0x8652b793d9ac386879a794624995eb72e3c6bbec004be6e2,
  0x8dc225ba69204cdff6ceee325f5b8bed0e6b5f83234e87e3,
  0x9439f43264e4cfe95002022936916e38039c3431bfce1e8b,
  0x99f04b1758e6abf684fe552da9f833f6b3e6aa99f7160d93,
  0x9f0ac5b7ec1630de039473f523224b7dd0e3edf92b4b659c,
  0xa3a4d680a674474c760eafaab180de6a31351fc9ad989931,
  0xa7d34645fe99fde21238c73e9a4a134edb82f5fdb6d0d92a,
  0xaba6403233e5cdf56e612097f4964d49179367a50cf075a9,
  0xaf2a99eba46597dd8c239a852fffbe680095f92fbbe9200b,
  0xb26aada6299331b3117db5a8f936beddb14631d68e01b6bd],
 [0x542d4cfb3c6c938192db6363810a324e0fc38b9c792f9481,
  0x6ba1c00c2f0fdf49e19258a0296d5f08fe7fcfb1f272b5cb,
  0x7bfc937db2b1c3ed2260a147dd695c401c4d8d8af48f822e,
  0x880d09c34cda7a16dd569d9cdcdd1c6039e0eb2692268c01,
  0x917cac370bb55e42ee5ff46bbffb79589c1f6563d8bdeddf,
  0x99358b99b3d5501e25a45a39617c2011a9ca7287dc146fe0,
  0x9fbbfe283092f2bad1ab3ddbcaaa5d491ceb343682e6ff99,
  0xa55f9b397b4b211ccade2ba71503276b909c59b6540ab684,
  0xaa53b77a0102cd5c938e8bbab00567ebe3d619d3563211c4,
  0xaebb982c84f9826aa417377dc31d01fe2fb4cc3877858bcc,
  0xb2b0bc7ed939cd1937b58004009305b3b3b71b9f62eee064,
  0xb64649b6388912d6b513aa1b61607211922da73fae446058,
  0xb98b08bdd157bcaddcd5a6313361c74b5e081c408ae7ddc8,
  0xbc8aa2db1c72fbf1ad6d68a2cf1b20441406bf373532fc67,
  0xbf4e725e2c80d7042d63bd6c05eccaa250598375cdf667c5]
]

def replayIeNumTable : List (List Nat) :=
[
 [0x0,
  0x48888,
  0x987083eea4,
  0x56923137ae1551c,
  0x202a86924a1210d97aa4,
  0x9e327bb32803d12a3b2f8594,
  0x2bc520d242897fd003d45b8e26e0c,
  0xb53b172c6ae744a4ad83c8385e32326bc,
  0x2cc6a0f16940e54f71c156d39c1c58dd4ff3d4,
  0xab14d7c2309e4b2c9445c38edf6b1b9ffcc20214e4,
  0x27ce301e5b324f03e8acc1641ce50399eb59f629c73155c,
  0x912cd442b597c6ccef5549c069413d93f45ac6023ebbbf4574c,
  0x208c5bbf806be833f2515cf98ca099d3cc384822be3145e5a14e5224,
  0x732d0b45b18da1e8355b3258d633e295e8d7a8dbe015683121aa8e5e58f4,
  0x192f120d369c9716acd8e7e918cc1a7068f2b4da5d6f122f8e22e3477bfccbe2c],
 [0x1980,
  0x101c9c2447,
  0x95015a0ecfe979,
  0x325f8b35eed4a8151a7,
  0xdf10cdbff8ecd51447aeff1,
  0x37f3772fc0f0d1ac442636f9367f,
  0xd4027c793dcda56de04f06ede3df1469,
  0x305d6c37cf55b9fff12e0fc091f6e6cbb1d37,
  0xabf6a2180689106c3af30e75fc44f602032a3ac21,
  0x257b7a1bc43e03bd8737ab84a99930e2babf203e6318af,
  0x80ccf2f2761ce243e487a60515301eabc636855d1828efaa19,
  0x1b57b97e6ce54cf96468ae1cc6cd523a19b1616741f3e971cb38f67,
  0x5c020349b0eed6538f60d2100bc6f3da2f61c30f1540d96f0f220352a51,
  0x1333eac89e06a01ce1467283f636ac00991fc63d567aba0cf0266954deffb55f,
  0x3fb7b4e2cee4b81a4f497f2bf6dac611672b4433fc36927ea2196744bdea56386ac9],
 [0x9a7c58b4,
  0x5264bd121deaf,
  0x19eebcbc0d1886c6f5,
  0x6b7f3f23089250a5ed9833,
  0x1978d743b6fd0d988ca66f2e255,
  0x5bf9440fbc0800014f377d9225b6a2b,
  0x14235ab17cf513da6557791b2afff3dbf57d,
  0x451f5e44e248e5a9c55b54e11122460932020b53,
  0xe9cc9873dbbafc7c3c82f5005738ac35db21f477c705,
  0x30e20e0403a54e7dfa0587c26e26cbd24b21c35739a264efb,
  0xa222d7ff14d8452839d1d69356a5755bcff65dcb536410faa9ecd,
  0x21621c59f123fecaaf10fab28f0b53373c38065bcbba0f6164c5563163,
  0x6d5eeb9081cb16761da8109d1fa79ddcf0c0fad2b40e429c121379ff0b7455,
  0x164b1e8cf352f09267408241cf125614c7797f2f8ce3566392197932961db45698b,
  0x486e0c44679ff4447c3d43e318bdba8b2af2943d02954e5a54ad8cc86ebad1bb30e5f9d],
 [0x1aaca70d650a,
  0x8de1d57281b2fc99,
  0x24c60c240a86cee7fe86b,
  0x895cede51d7655841df9893d5,
  0x1e71e0ba4d2adf7aa8f8ffa9bff19b,
  0x68ccc206a7251d979f1da1cbfcb838308d,
  0x161fad42b433428b6095f7817abcce099efd543,
  0x49c1ef75a580b0b1a99327290f0251f2313ccecf595,
  0xf391b17669ef2af5f9302c6e6d44954dd8ace9ccd1a4c0b,
  0x31e8c4c66abdeb4ca73238b5a6d51d8ae285ff81c87b04b04c9d,
  0xa2b4e9874ae5a29770b63cd64ece9266bbe7193d563af18684e4fe13,
  0x210092b02f03a3927f466583a1f02e9d3869ab7d04c159994a85032975365,
  0x6ab52bced70efacbe232ab087fc89cc971d45723be9a9214a264cdcbf14d7d3db,
  0x157f76839d1a19ce0c03d8b7f486d0ca90b21c2d18edff0a9b4f6493deee07198ca6ed,
  0x451e695702afaf3dceba875d538d0ef8d8afbe120b3a6e72b6cf308f9cfc57985f485d3163],
 [0x2660188a43dc008,
  0xa98e2cb3fe1af05e533,
  0x283c0fe0c17ab70b6c85bbd9,
  0x8ebed6eb419d053d4a321561b5ff,
  0x1e8f7e29a220a4b0cb96f8df8f48b3709,
  0x668d671b160ad059d1b10f4c2db35b099cb77,
  0x15396f20d6b2c69f731bcd6e39345c9d0f9ae67c91,
  0x45a2543371dceaa6fdfe91fe63f62d5ff59cdd453520bf,
  0xe2e92010a69447e2e2a21ef5a9839d38727c6bba44c0cdeeb9,
  0x2df94873dfbf05913d66a64fa297ead75c9e232b0e5694e28fc6e07,
  0x946ceeea066060f2b2dddde951b5291b35552a49b9cb71df630fc6e4721,
  0x1dd9d27792f33439c6c7fd2649a095661d6a1019bf5fa1b7ea63db17f22e530f,
  0x5fcc12f22602a628e81a69b1070146ef510351748243aa29b9cd17fbd46882c3a449,
  0x132bdb66d5d486b53889e98db51c5824660df2da6e79a0a6cbb2e5ca12b260104c1c4ecd7,
  0x3d451a582d91d49b95d19d0fd44ce07be1d769d494a0cd85caa24711b64c79c75653efa000231],
 [0x2b1bd07fcabb1f8e92,
  0xacf36ba14b76a27a6975b9,
  0x2712043cfdfade790f5c5df9f3b,
  0x8684f9f6d571717eee9f635037c56e5,
  0x1c35af1a8f0c24a0948caacb2ca78d5b870b,
  0x5d3629736f88d7060465dbe0dcf2686d9df7a01d,
  0x130ed00ff29a33f8e03e7153766f667483939c6bf2273,
  0x3de8a7d2f9e967a4778fcaf1720a1507815fefc109d2f2565,
  0xc811ccd5541d055388f7dcc98976f9afc2be20d49c9c5192ef17b,
  0x283fec1e166e46e93594bc6a76243df0e435fbf90596d11e190ab3c9ad,
  0x8126d5de62a85fdddcab5d8c0d9c63412a4e12a3e9f58483fd3578e5d513c3,
  0x19d5df381431e9f85b21ed2ec353e891e2529ffe5a74fe0c558bf000f8f97a80fb5,
  0x528471d585cc7516fdaf0278b321da14d5d74e94760900028312f489bca772adb7a6fcb,
  0x1071936bf27db66202cdfa6855ea36c2820bf9926cb6f8d9199cf3e366b6e25e8c381332587d,
  0x345a0fd12db962fde6e60adb32f15c0adc3293f3fd3a2a8fdb5b1b78098298f34641ef3e6a86f193]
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
 have hinner : ∀ (g : Fin 2) (x : Fin 3264),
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
private theorem books_all6_iff_eq (g : Fin 2) (x y : Fin 3264) :
   (∀ d,d < 6→ A156.Close.books.roots g x d ≤ A156.Close.books.roots g y d) ↔ y=x:=by
 have hget : ∀ (r : Fin 3264) (d : Nat),A156.Close.books.roots g r d=(rootWord g.val r.val).getD d 0 :=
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
   balancedDirectProb A156.Close.books 1 0=(1 : Rat) / (3264 : Rat) ∧
   balancedDirectProb A156.Close.books 1 0 ≤ rootPrefix6Rat 1 0:=by
 have heq : balancedDirectProb A156.Close.books 1 0=(1 : Rat) / (3264 : Rat):=by
   unfold balancedDirectProb
   have hperG : ∀ g : Fin 2,
       (uniform63.iid 0).run (fun bs =>
         DirectRoot.charge A156.Close.books (mkProfile 1 0 bs) (mkPalette 1 0 g bs)) =
       (1 : Rat) / (3264 : Rat):=by
     intro g
     simp only [Mean.iid,Mean.point,DirectRoot.charge,Mean.prob,Mean.bind]
     have hinner : ∀ x : Fin 3264,
         roots.run (fun y =>
           ind (DirectRoot.good A156.Close.books (mkProfile 1 0 Fin.elim0) (mkPalette 1 0 g Fin.elim0)
             (Fin.cases x (Fin.cases y Fin.elim0))))=(1 : Rat) / (3264 : Rat):=by
       intro x
       have hiff : ∀ y : Fin 3264,
           DirectRoot.good A156.Close.books (mkProfile 1 0 Fin.elim0) (mkPalette 1 0 g Fin.elim0)
             (Fin.cases x (Fin.cases y Fin.elim0)) ↔ y=x:=by
         intro y
         have hvec : Fin.cases y (Fin.elim0 : Fin 0→ Fin 3264) =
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
       have hcnt : roots.prob (fun y=>y=x)=(1 : Rat) / (3264 : Rat):=by
         unfold roots
         rw [uniform_prob_eq_count (by decide)]
         have hlen : ∀ (inst : ∀ y : Fin 3264,Decidable (y=x)),
             ((List.finRange 3264).filter fun y => @decide (y=x) (inst y)).length=1:=by
           intro inst
           have haux : ∀ (xs : List (Fin 3264)),xs.Nodup→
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
           rw [haux _ (List.nodup_finRange 3264),if_pos (List.mem_finRange x)]
         exact congrArg (fun k : Nat=>(k : Rat) / (3264 : Rat)) (hlen _)
       exact hcnt
     rw [roots.cong hinner,roots.const]
   rw [uniform2.cong hperG,uniform2.const]
 refine ⟨heq,?_⟩
 rw [heq]
 have hchk : 1 * Q192 ≤ rootPrefix6 1 0 * 3264:=by decide +kernel
 unfold rootPrefix6Rat
 have h1 : (1 : Rat) * (Q192 : Rat) ≤ (rootPrefix6 1 0 : Rat) * (3264 : Rat):=by
   have hnat : ((1 * Q192 : Nat) : Rat) ≤ ((rootPrefix6 1 0 * 3264 : Nat) : Rat) :=
     Rat.natCast_le_natCast.mpr hchk
   have hone : ((1 : Nat) : Rat)=1:=rfl
   have h8 : ((3264 : Nat) : Rat)=3264:=rfl
   rw [Rat.natCast_mul,Rat.natCast_mul,hone,h8] at hnat
   exact hnat
 have h8pos : (0 : Rat) < (3264 : Rat):=by
   have : ((0 : Nat) : Rat) < ((3264 : Nat) : Rat):=Rat.natCast_lt_natCast.mpr (by decide)
   simpa using this
 have hqpos : (0 : Rat) < (Q192 : Rat):=by
   have : ((0 : Nat) : Rat) < (Q192 : Rat):=Rat.natCast_lt_natCast.mpr (by decide)
   simpa using this
 have hinv1 : (0 : Rat) ≤ (3264 : Rat)⁻¹ := Rat.le_of_lt (Rat.inv_pos.mpr h8pos)
 have hinv2 : (0 : Rat) ≤ (Q192 : Rat)⁻¹ := Rat.le_of_lt (Rat.inv_pos.mpr hqpos)
 have h2:=Rat.mul_le_mul_of_nonneg_right (Rat.mul_le_mul_of_nonneg_right h1 hinv1) hinv2
 have hc1 : (3264 : Rat) * (3264 : Rat)⁻¹ = 1:=Rat.mul_inv_cancel (3264 : Rat) (by decide)
 have hc2 : (Q192 : Rat) * (Q192 : Rat)⁻¹ = 1:=Rat.mul_inv_cancel (Q192 : Rat) (by decide)
 rw [Rat.div_def,Rat.div_def]
 grind
end A156.RootProj
end


