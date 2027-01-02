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
 [0,
  0x83c21c1015ed1e5c4021d6fb3fecb3ccd30f3df4d9bb1,
  0x8ade4eb9ee4fcb14c0fc77cd43c8ea047c99a7af563332,
  0x1bdbb0181f9f41fa5903adafd232147bef7e118e224d4a9,
  0x3632ae1caed706d97f59f468b4e76a3691f9ada9adeb10b,
  0x558d54c7fd5cddd1378b04582b53aa6c855faff3c8dff42,
  0x78d49b47c07f490f007c27b73da1c1980e4ecef49e3bf1a,
  0x9f4a7a39368ea935f894f0868dae7d993e0b79b7ea2f134,
  0xc85888fd816d4cd2859d692b274a9f171ebc8dded308592,
  0xf382b936e5c445b4e25a547675a7f07b70da4a0fc2a413c,
  0x12062015c0c5de7d1f70e568e91bf123b5ed184dc7bdc58c,
  0x14ea0a01c625ba1c383ac51ce026b59c78ade6ffa2a2e2ea,
  0x17df6e7cb80e55ae716d76641567232befa2d462af2a5a32,
  0x1ae28865cc2c23e0c29615822078da530a8a1d4094e3f0eb,
  0x1df0251003f92a4d8e812cd5047ce24f8cc794c21f22468e],
 [0x70ad6ae686cb752246c0e4e0412441cd45ed9fb7d0e79,
  0x4cbd56b8f357ea31931d9ed527237b5de968a03d8cbabb7,
  0xef05cbfd45306761244d2c3a6507320289cfbaea2960d35,
  0x193fc76e9634604f523581ab32376c3ea11ff65b8dd046d7,
  0x22b82215315bdca3a6d79bb81351edefe735bbd97e93603f,
  0x2b64586b1c9d74431b2a46aba6478a8b7c4138cb1232b5cb,
  0x336524a36074e267acdacf0ae857b0d8f609641c8d6da280,
  0x3ad3ddbcaa87f64b8b919c62ef77baa0bef77e051ec876f4,
  0x41c33f54c8c06fa41cebd7964ed79e6913ab228985dfd1cc,
  0x4841f8502bae4f08153dad217e3254d265cdf74123866077,
  0x4e5c253d9ba6cf2e112a3ec738c2507c1209732a69a50092,
  0x541c0baecca476c01a1fe889ef3af51d443f537b865f2ddc,
  0x598a7d969bd8524a6f300f752e56173a5958f412e3f26ecb,
  0x5eaf18b240d2fc18fbdb8777d3803c2454e08fa484aa662b,
  0x639076d03ba35870370bafaca443d7c86f1bb7ae3f4ce80f],
 [0x96444b4dabe0ca8afbe432c7c0c7e44e1fa3628ef67d3cf,
  0x1da9a70599e04d4ea1f2dfad7fba9a42229f9c8f4d43e4dc,
  0x303972eff9b7967920ea4b953806399f8630e1c9060d2876,
  0x3ef5f438da43969b9fb0e481f63803cbf8394ebcfad4ba0b,
  0x4af354edc0308c7a5ab78a66378970037206bfdeeedc6338,
  0x551478a601c0e2878a7c3ca1830c7058ab2c1f01a9102f4b,
  0x5de1b5a50c191cf0860503d8030922709580906be7ba125e,
  0x65ad8f927e3fe58bc8d4463b51a9fe85e47b2ab39a7d569f,
  0x6cad73ad95fd37f0fbeca9e148bf0f1ddd008e83045f8f7e,
  0x7306844378df0710e23149feb2b234a80c187a14356a6856,
  0x78d40fc79ccca98fcad886f4eac2d8db41d4a8860d502289,
  0x7e2afc822c0b17d6d685240149d547fbd175f9d73dfd2778,
  0x831bbc4fea6fb3d44ddaf78eb02f258db329f206f683bade,
  0x87b38241c998cc52cae05e4c88830324584c3f3b7e2a03f7,
  0x8bfd10abba70bf550d2d407951a2c4f22b9cb75603ff01b0],
 [0x2281ce16c831994fdd7abc92b9f36cd69c9aac8aa5397214,
  0x3da623b4a04893c026ed48a015444bc9ac4609edff2fccf7,
  0x51c3ba0ac2dab562c29bdecef01d2317274fd77ee60ab745,
  0x6099a41a13378161187395f15eb4cea43e40e748899071b6,
  0x6c2bc10454db4797d83f34e1b0379de6c0b901da07c325f7,
  0x75a791ce3f281cf3d29c1703bf3aaea5d07c4e6ec2a9162b,
  0x7db46bb85c454f54dcd657c09b6a4f16cd10748f46c7b364,
  0x84b413db00ab5d65758d958ede34a28a1fcfa0f3f8997f1c,
  0x8ae424072b998a1cc2a25b59b15774493c8780e658d6715f,
  0x906e4c9f25d34be3b26aade1f41a8eb6d248fcf8c20cc2ea,
  0x95706dc188219e2a9646c71df476f8a0f4ce30d27d742afb,
  0x9a00dc8502f3e023082aaf8c07ed8dcbae2cf420bd07a08b,
  0x9e30ceb985bb04d9a91853cc709087c83988a2d1e78168d3,
  0xa20dd5356af9305938a41fd0b93461867149b1509c5f0594,
  0xa5a2d23aa89a12d8112b49db635616f26e5a0eff8b704e70],
 [0x3e4474abf3dec2dcc381b4b461d9b884016b45f85ad2d1aa,
  0x5a0893f9a987ed5945e7d8fc0ea463a06bd10392c2f252c9,
  0x6d13ec5aebf97e9ef320453b52d9d6f1daa73a6ebf397e31,
  0x7ab44946d835519a8f014b648a23e123e0be457d3016f83d,
  0x852193bfda5eb9ed25c568bb28b771a3b00b1931f03b3400,
  0x8d8e2c9faf07e705261179223c987e9f13d2f65c4449f83b,
  0x94a030f25de3f6180725d9aa9c570adf083069e131332583,
  0x9ab77c2bb8c25f6171289deb0cda7cfd78e7b8c73717938e,
  0xa00fc49072ad9f08cd1c58503d4579af97ca2a71ef98555d,
  0xa4d0faf61ecac33b87ec179740328969c130b05f09c23fa3,
  0xa9176c8b80e9bb955dfdb13d12146460de3f46ae454f8880,
  0xacf80a5d989e144e8fbb4f0f20e9eb7c23d4b9ac7d9d7132,
  0xb082d369d120c028b74999777ead85b529bda706e3d5aee7,
  0xb3c44add8530e7f777a8b69d3185f51bbf01bce0db0971ac,
  0xb6c6696a8e2055c62ff60b6b0e95c26bdbbb663b6048a4cb],
 [0x5714af00dd2e373776424da46f475d15b0d8405d1be280c5,
  0x71347b4a768af02d8e8b4667c347af1beac033ca78867bb2,
  0x82819e0ba63926437dc0c1a375d5b76555cacc04802f73d5,
  0x8eb4346a9906bedebd5c9e6c0cb91d2e5a7a0606e254765a,
  0x97f1b1637af984b449962c16d3c8305c7e05906034410f2a,
  0x9f59bf909786373c297a0ffa63e92e64f75ee0d97036e48f,
  0xa587021bb07276c89bdc8bcfc9ded62cd6d3fd12418687da,
  0xaad23d49319fd8e45e18b11057ebfbef945705c46a3de5d3,
  0xaf726a518cce5eab4e920330dfa06e668b7847d37b05e317,
  0xb38c124cbfb2bedd17761740d7de8248781623155c3dd0c2,
  0xb738ef659a8f895d92976a319c9c73da09da9e27dd033151,
  0xba8bf00a74dcbba41622b73e69fad3337347249a04c3d8af,
  0xbd9378abe0379a0430b594f26bf8e20eb31e84c4fdd9955d,
  0xc05abfc6c65353033423ca0e3641efb4ec07a9090b49c8d7,
  0xc2eaacf74141985b6b2fea7e9ab408f0440e4fd6b40fdf43]
]
def replayIeNumTable : List (List Nat) :=
[
 [0x0,
  0x14ebed,
  0xc5431f353cd,
  0x16202c2d4947410fb,
  0x181147326ff8e4ce71bf11,
  0x153dc8f3de491fb6f816ac71833,
  0x10c61880507ed11702cce2724fe4d371,
  0xc5d1e2f0d8eeca10bf5c1f1bb083fe52c733,
  0x8b1c881c6335725a1ba470c521b2ebca1960822c1,
  0x5e899a8402b55ff686b53cd5506edae857f508a035b653,
  0x3e990bd7a10f50b6c534360164ce0e1d7c6e7cade97e339c651,
  0x289cb0d655ee70e629116c665a367bf395fd12e59b141219fdcbbcf3,
  0x19eb4b7d8493e6c2c7a1a59b0989ed6120d6c06c1a0dfe65d71c0e5ad9761,
  0x105202002dfd65681cc7fcd78cbb5cdbffaa8b690789ce0924dc1c291518bcb893,
  0xa294995061231f8e550f63f47a727da70145550e3a0422a16b9483233d5f4a3e2f46f1],
 [0x48b4,
  0x1baf46f72c6,
  0x30367c0daaac020a,
  0x2d8fa1646ade3d91293c4,
  0x23074baaba73020704ab6edcd6,
  0x187a323d92247227c2308bc927e5da4,
  0x1035bb0742a31826c2b4a091d1f78cf814ce,
  0xa5fb9986c117c19f6279c12121809278ebe6cb5c,
  0x67be9942692948d92b28ae914f01c29d0a37d908e33f6,
  0x3fbbfd39f95c75330a2535350eb0572ba2c1e38c52135df1b4,
  0x26a4fab3bc40171bd170fd26799a7287971e46390496433582d659e,
  0x173134519f94846528a42c59ff309f168d01fbf1f431fac1209df6a90ecc,
  0xdcdf6efa98c0051b18f00c7bb7481a3818c3fcf381bdb86d8bebd22d57047d06,
  0x829650f7b28b7a20881a8e3496e3aae24e4e7025724b2981b3d93c6a53079991d5924,
  0x4cc6ed02bf9d54aaf4c300e8c15c459cac4baffc09a1612b93d399833fa12c1cde83cdf12e],
 [0xdc489db5c,
  0x18500f262ee3e68,
  0x16199e0afebb1d0a7ac0,
  0x1021e8353c65c5a77fd90ec8a,
  0xabcd5b3988823821d62ee4e007614,
  0x6d0a2ffe55c933c0350a5211b32e87f0ca,
  0x4345f20d5569dec2ddf0a880e93266884bd473c,
  0x28bcbdfa6b60fe22d27d7d96467d6e9bfce0f73475f2,
  0x18584d930c8ca4a4ed7a9b7816b618383d2672c3b94858f34,
  0xe6821a237d272d20402cb55b79d3b5c7f80e08866e3e854609e7a,
  0x87621e7c9642d92223a13455a1c4b296c7db6346deaf42ece01de54dac,
  0x4f0a52f2ca604d8948e272f36c6d0d4f670a022d9875e52b8be37d3f8024342,
  0x2dec62709c539efaf4713c515407b472a045255d5c99df973b6ae4f730844cade764,
  0x1a9379d34df1811ab4f3c62a6089ff9b9de0400572cb95375e88f37dd0e6248549e9e51ca,
  0xf5421122e74678b7ee76bd775bd1ba98f9c93333750fd06c2339f88f74d40136138b1286f855c],
 [0x72eddde1eaee0,
  0x72cd7c2708e5c3a79a,
  0x5521e4ec490531f81c76e46,
  0x383c501e36e6dd226a4a85c6fa18,
  0x233560eef30a4d1676152b5ccb4271702,
  0x15696043ddcaba4422d8897cdcfc5d1986e3e8,
  0xcca6f19658f0191542e881008bc627376b58da646a,
  0x78cb9e1acd0c80299d6c2cbe428004868b3c8928a389230,
  0x46b0299b2fb41f73fbb3f124aeadcec9eaddeb7ea282546f7b02,
  0x291972a8a02a470101ca7887f956f269ad5e2b0b9db27df646b403e18,
  0x17c6b98c4d96eed1921633804880b186bfde5aa015f9f86154864412157f9a,
  0xdb323d59bd906ca17c593c896e7615f900e55636df20b9e96e73a81c92fd33b340,
  0x7de38e7c1634391b55e1907f9756e89472006f9e4e6dd9c9f47a4fb5374fd44d0f56372,
  0x481b14e292cd63e8b7b6d0c3332c04a7fb1baebe57eeb7efd581d9cb54031eaf934a4c124228,
  0x2934eff63edb09d1db8519f1563b2d73436468d548c2905b888f778fbfbe09b923b0ed7e9ba71298a],
 [0x1d72dec4f323b7ea4,
  0x17ceb6dcfbdaea89a5b6e0,
  0x102078d063a320630af5063adb8,
  0xa24aa8e66eae5e6c7e9030af5cd8f82,
  0x62737255abc5c76d0601d7a8900c098b93ac,
  0x3a87654503773f93b1adc53a61103294b9cfe2422,
  0x225bed6991cb7e2067f37e2e5e08b3d675e2185c0e1ab4,
  0x13ff83174ed5eda7979911360c0c67287c46119a30d72a796ea,
  0xb914c3f186ebdc79aa9942bf8853ffcaf055ad8415663d82d7ae18c,
  0x6a8e65d975e759460c4c9f459672beeb7f9f1a5869c69fed776a92e4f312,
  0x3d1f77e7c63c14258d8e2f9987957d705ea276d2bff6b810b902de3c37dd519e4,
  0x22f567012bc4ec0c61ad6e8f1d03b292e9f772ae856aa67ef46e2b5c93915221cf1c7a,
  0x13f23e6813806ec29fb750fb6ab9ce447e2fd31aca69ad00b1de998a8bd101c72eac448407c,
  0xb5ba77ef121ff67de4886e0bd0f1839cb2e2280c0c3598574c458b6cdb84da6427bf62280d534a2,
  0x674ed93961e90c2bfaf156d420d4b254022450efd81b204de019269934aaea92994df8476c71635aa654],
 [0x5d919c4be884d4b55470,
  0x4402c476c6e898fbf12eadcaa,
  0x2bd672079c8bdc673dcaa24f33f476,
  0x1acd20f4a25d56bc05848235ac45d0fc0d8,
  0xff494036bcc7894455f6ffdad225f8d43366252,
  0x95b1562aa69633a33753583fdbc449fac21746151928,
  0x56f0afd853faf3dff1408cb1452ae5165b951ded858d8ebfa,
  0x322a1b355008d376d6d59d4d6252959dc41316bc9cb85a96f92d30,
  0x1cceb0f26bf9b3fb020cc19a02121a095e688e25dfe3f6deb7e459a4152,
  0x107baff09433c38d425872764c52ecea78e9967227ada3c8c5c51271648aa5d8,
  0x967991f404742f74f31fdb5b22d115d13d2acdcfe5b12b4e35b60bff573e240d48aa,
  0x55a8e1ef873782a3ba4fa8e223da43ec1b65b63a6b562a5b25f4145413050d7389f5765c0,
  0x30abf2f7ae4d47508091d99fcfb06bed3ed67cf49e742f3d43c2617fed3c09dc2ca75518913942,
  0x1b9cb0026ef349119dea4c9ba95dbdc3a594a112d57e4867b2dfeb4409745993b05bd875ca2a636e968,
  0xfa4e08c39be6d2e16f63c8d6e0465738b9f35f2ac04af72234a1cb838a9e56457224f31cdfb8679f6965e1a]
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
 have hinner : ∀ (g : Fin 2) (x : Fin 9306),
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
private theorem books_all6_iff_eq (g : Fin 2) (x y : Fin 9306) :
   (∀ d,d < 6→ A156.Close.books.roots g x d ≤ A156.Close.books.roots g y d) ↔ y=x:=by
 have hget : ∀ (r : Fin 9306) (d : Nat),A156.Close.books.roots g r d=(rootWord g.val r.val).getD d 0 :=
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
   balancedDirectProb A156.Close.books 1 0=(1 : Rat) / (9306 : Rat) ∧
   balancedDirectProb A156.Close.books 1 0 ≤ rootPrefix6Rat 1 0:=by
 have heq : balancedDirectProb A156.Close.books 1 0=(1 : Rat) / (9306 : Rat):=by
   unfold balancedDirectProb
   have hperG : ∀ g : Fin 2,
       (uniform63.iid 0).run (fun bs =>
         DirectRoot.charge A156.Close.books (mkProfile 1 0 bs) (mkPalette 1 0 g bs)) =
       (1 : Rat) / (9306 : Rat):=by
     intro g
     simp only [Mean.iid,Mean.point,DirectRoot.charge,Mean.prob,Mean.bind]
     have hinner : ∀ x : Fin 9306,
         roots.run (fun y =>
           ind (DirectRoot.good A156.Close.books (mkProfile 1 0 Fin.elim0) (mkPalette 1 0 g Fin.elim0)
             (Fin.cases x (Fin.cases y Fin.elim0))))=(1 : Rat) / (9306 : Rat):=by
       intro x
       have hiff : ∀ y : Fin 9306,
           DirectRoot.good A156.Close.books (mkProfile 1 0 Fin.elim0) (mkPalette 1 0 g Fin.elim0)
             (Fin.cases x (Fin.cases y Fin.elim0)) ↔ y=x:=by
         intro y
         have hvec : Fin.cases y (Fin.elim0 : Fin 0→ Fin 9306) =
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
       have hcnt : roots.prob (fun y=>y=x)=(1 : Rat) / (9306 : Rat):=by
         unfold roots
         rw [uniform_prob_eq_count (by decide)]
         have hlen : ∀ (inst : ∀ y : Fin 9306,Decidable (y=x)),
             ((List.finRange 9306).filter fun y => @decide (y=x) (inst y)).length=1:=by
           intro inst
           have haux : ∀ (xs : List (Fin 9306)),xs.Nodup→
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
           rw [haux _ (List.nodup_finRange 9306),if_pos (List.mem_finRange x)]
         exact congrArg (fun k : Nat=>(k : Rat) / (9306 : Rat)) (hlen _)
       exact hcnt
     rw [roots.cong hinner,roots.const]
   rw [uniform2.cong hperG,uniform2.const]
 refine ⟨heq,?_⟩
 rw [heq]
 have hchk : 1 * Q192 ≤ rootPrefix6 1 0 * 9306:=by decide +kernel
 unfold rootPrefix6Rat
 have h1 : (1 : Rat) * (Q192 : Rat) ≤ (rootPrefix6 1 0 : Rat) * (9306 : Rat):=by
   have hnat : ((1 * Q192 : Nat) : Rat) ≤ ((rootPrefix6 1 0 * 9306 : Nat) : Rat) :=
     Rat.natCast_le_natCast.mpr hchk
   have hone : ((1 : Nat) : Rat)=1:=rfl
   have h8 : ((9306 : Nat) : Rat)=9306:=rfl
   rw [Rat.natCast_mul,Rat.natCast_mul,hone,h8] at hnat
   exact hnat
 have h8pos : (0 : Rat) < (9306 : Rat):=by
   have : ((0 : Nat) : Rat) < ((9306 : Nat) : Rat):=Rat.natCast_lt_natCast.mpr (by decide)
   simpa using this
 have hqpos : (0 : Rat) < (Q192 : Rat):=by
   have : ((0 : Nat) : Rat) < (Q192 : Rat):=Rat.natCast_lt_natCast.mpr (by decide)
   simpa using this
 have hinv1 : (0 : Rat) ≤ (9306 : Rat)⁻¹ := Rat.le_of_lt (Rat.inv_pos.mpr h8pos)
 have hinv2 : (0 : Rat) ≤ (Q192 : Rat)⁻¹ := Rat.le_of_lt (Rat.inv_pos.mpr hqpos)
 have h2:=Rat.mul_le_mul_of_nonneg_right (Rat.mul_le_mul_of_nonneg_right h1 hinv1) hinv2
 have hc1 : (9306 : Rat) * (9306 : Rat)⁻¹ = 1:=Rat.mul_inv_cancel (9306 : Rat) (by decide)
 have hc2 : (Q192 : Rat) * (Q192 : Rat)⁻¹ = 1:=Rat.mul_inv_cancel (Q192 : Rat) (by decide)
 rw [Rat.div_def,Rat.div_def]
 grind
end A156.RootProj
end


