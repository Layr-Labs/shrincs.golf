import ShrincsGolfCandidate.Sparse2928.Proof.BatchQ011
import ShrincsGolfCandidate.Sparse2928.Proof.NumericGlobal48
import ShrincsGolfCandidate.Sparse2928.Proof.NumericRootRows

set_option Elab.async false

namespace ShrincsGolfCandidate.Sparse2928.Numeric
open Lane Q044R10S
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 1500000
def sums44 : Vec := #[0x0, 0x11e13b003f909507d5e368f96cf0b40000000000000000000000000000000000000000000000000000000, 0x15c82c8add57d365d8edf9ca7cf0df320000000000000000000000000000000000000000000000000000000, 0x8caa0fc73083d6d1961431a1562dba9f4000000000000000000000000000000000000000000000000000000, 0x1c504a95c4173cd3e938fb01278ce5ed20000000000000000000000000000000000000000000000000000000, 0x42c87ee62ea1a9a64c14232fb1f88462efc00000000000000000000000000000000000000000000000000000, 0x83825bcf6b3ca7108d42c57ab9665cb36e300000000000000000000000000000000000000000000000000000, 0xe5f3b81ba32f13665f1a11304e16688518c80000000000000000000000000000000000000000000000000000, 0x1717e9a5899db90b588e182a06a2980a492500000000000000000000000000000000000000000000000000000, 0x22d46c17a696b6d64c7b6ba6ba38dafa3396f0000000000000000000000000000000000000000000000000000, 0x320143a1f0781a56c6f4272727d65d0ffa94d7000000000000000000000000000000000000000000000000000, 0x45040290a8ffc58e5c1e3b0afbbe97ad3c463c000000000000000000000000000000000000000000000000000, 0x5c3a9517ffa13405350e069daecf6a6b891152a00000000000000000000000000000000000000000000000000, 0x77fae4badda83bea1e4be45a4b7c7f27fd3c3d580000000000000000000000000000000000000000000000000, 0x9892bcc0b831e1db2befb2cdacdba60872f902ad0000000000000000000000000000000000000000000000000, 0xbe47dc54b0a35b6cd2fd560156cfda733cb075590000000000000000000000000000000000000000000000000, 0xe95829a45db713e33ab5a774df61f32a01f5a4745000000000000000000000000000000000000000000000000, 0x119fa00d3ae45fbeeb6e8c19116924e92c35f43f39000000000000000000000000000000000000000000000000, 0x1505ca207abdffb1e13627007afcce7b072fd19f92f00000000000000000000000000000000000000000000000, 0x18ca8ca7f9cb66619f671dd357512ee0d81e37aed6900000000000000000000000000000000000000000000000, 0x1cf018c39b75050a40e4db3b2b69cd396cd2867495df0000000000000000000000000000000000000000000000, 0x217857c023af9cd881e8efd388671886d052ed4c13814000000000000000000000000000000000000000000000, 0x266504d32c38707232c3e87a1a75691c17d9aec39bcf4000000000000000000000000000000000000000000000, 0x2bb7cebb72b41fc43d4f8acbba22030525f4a07a0ec42800000000000000000000000000000000000000000000, 0x31728182e0308c0ad3d6451f8ad4a4b8223edf3adc8e3500000000000000000000000000000000000000000000, 0x379737878f1654dbe3eb1cb42b3fc1641a82584ce5c3a0c0000000000000000000000000000000000000000000, 0x3e288fb29ffdbdd06e614b1febc6c968c06261cd8e0fdbf0000000000000000000000000000000000000000000, 0x4529e58eab7080461f138c93f0572ee97d49d0561d77f890000000000000000000000000000000000000000000, 0x4c9f86f4f4a99c1570816d4e0db96eaa8940bfb6194d09f2000000000000000000000000000000000000000000, 0x548ee27192e03b010f7582126a6516c962f5807305ca181dc00000000000000000000000000000000000000000, 0x5cfea966ce1771217ad8104efbd4c622832e55a6451cc8d5f00000000000000000000000000000000000000000, 0x65f6e168513b64199b6a3aba541a4fe2e5613000e05f4611180000000000000000000000000000000000000000, 0x6f80e136bae0ebc75fbe04c3256fbc11e57bc975a83762df7e0000000000000000000000000000000000000000, 0x79a7371acda81fa4ed7105d48617b67b25d7c7697933103b020000000000000000000000000000000000000000, 0x847577f8f334eb9d9557e30227e98f86a3cd1fb3a7fe15657e2000000000000000000000000000000000000000, 0x8ff7f827f9c0e837d9ab8789a561045af394be245251822026e400000000000000000000000000000000000000, 0x9c3b70b6ac2c0d338e5516722459b2a6aa1aa0d40ba90bd14d7c00000000000000000000000000000000000000, 0xa94c95357a78e6bfb8441e86d6f682f5c55f6ed0a243fec4786ec0000000000000000000000000000000000000, 0xb7379f2e7d4c41ea61bd18b2caeeddd963daa1427e6e4a32695110000000000000000000000000000000000000, 0xc607d523c583cea13dca3bb9b8d47c0380b97c78de5cb10c5176ac000000000000000000000000000000000000, 0xd5c7132a5746790b5f2a6a256b09e2e994dc5198229cdf7c70fb1e000000000000000000000000000000000000, 0xe67d5b0a21605edf22ec59b4acdfe69d323126e08e90c13bcf5c43800000000000000000000000000000000000, 0xf830713c5a411116ca0c25fb7f734bfcb6938005ec023b6d0e59c8b00000000000000000000000000000000000, 0x10ae38b4438d0320333c9fd6c5c0c4200b910928baba23e740ce12d680000000000000000000000000000000000, 0x11e9712c8704fdc89a7c0901e55f8eb9c6c52de6815834f184c0926a30000000000000000000000000000000000]
theorem start44part0 : rangeCheck 0 8 (fun z=>StartOK z (s0.getD z 0) (Data.ends.getD 0 0))=true := by decide +kernel
theorem start44part8 : rangeCheck 8 8 (fun z=>StartOK z (s0.getD z 0) (Data.ends.getD 0 0))=true := by decide +kernel
theorem start44part16 : rangeCheck 16 8 (fun z=>StartOK z (s0.getD z 0) (Data.ends.getD 0 0))=true := by decide +kernel
theorem start44part24 : rangeCheck 24 8 (fun z=>StartOK z (s0.getD z 0) (Data.ends.getD 0 0))=true := by decide +kernel
theorem start44part32 : rangeCheck 32 8 (fun z=>StartOK z (s0.getD z 0) (Data.ends.getD 0 0))=true := by decide +kernel
theorem start44part40 : rangeCheck 40 5 (fun z=>StartOK z (s0.getD z 0) (Data.ends.getD 0 0))=true := by decide +kernel
theorem start44 : rangeCheck 0 45 (fun z=>StartOK z (s0.getD z 0) (Data.ends.getD 0 0))=true := (concatenate 0 32 13 (concatenate 0 16 16 (concatenate 0 8 8 start44part0 start44part8) (concatenate 16 8 8 start44part16 start44part24)) (concatenate 32 8 5 start44part32 start44part40))
theorem rr44part0 : rangeCheck 0 3 (fun z=>rootRowOK z Data.a s10 sums44)=true := by decide +kernel
theorem rr44part3 : rangeCheck 3 3 (fun z=>rootRowOK z Data.a s10 sums44)=true := by decide +kernel
theorem rr44part6 : rangeCheck 6 3 (fun z=>rootRowOK z Data.a s10 sums44)=true := by decide +kernel
theorem rr44part9 : rangeCheck 9 3 (fun z=>rootRowOK z Data.a s10 sums44)=true := by decide +kernel
theorem rr44part12 : rangeCheck 12 3 (fun z=>rootRowOK z Data.a s10 sums44)=true := by decide +kernel
theorem rr44part15 : rangeCheck 15 3 (fun z=>rootRowOK z Data.a s10 sums44)=true := by decide +kernel
theorem rr44part18 : rangeCheck 18 3 (fun z=>rootRowOK z Data.a s10 sums44)=true := by decide +kernel
theorem rr44part21 : rangeCheck 21 3 (fun z=>rootRowOK z Data.a s10 sums44)=true := by decide +kernel
theorem rr44part24 : rangeCheck 24 3 (fun z=>rootRowOK z Data.a s10 sums44)=true := by decide +kernel
theorem rr44part27 : rangeCheck 27 3 (fun z=>rootRowOK z Data.a s10 sums44)=true := by decide +kernel
theorem rr44part30 : rangeCheck 30 3 (fun z=>rootRowOK z Data.a s10 sums44)=true := by decide +kernel
theorem rr44part33 : rangeCheck 33 3 (fun z=>rootRowOK z Data.a s10 sums44)=true := by decide +kernel
theorem rr44part36 : rangeCheck 36 3 (fun z=>rootRowOK z Data.a s10 sums44)=true := by decide +kernel
theorem rr44part39 : rangeCheck 39 3 (fun z=>rootRowOK z Data.a s10 sums44)=true := by decide +kernel
theorem rr44part42 : rangeCheck 42 3 (fun z=>rootRowOK z Data.a s10 sums44)=true := by decide +kernel
theorem rr44 : rangeCheck 0 45 (fun z=>rootRowOK z Data.a s10 sums44)=true := (concatenate 0 24 21 (concatenate 0 12 12 (concatenate 0 6 6 (concatenate 0 3 3 rr44part0 rr44part3) (concatenate 6 3 3 rr44part6 rr44part9)) (concatenate 12 6 6 (concatenate 12 3 3 rr44part12 rr44part15) (concatenate 18 3 3 rr44part18 rr44part21))) (concatenate 24 12 9 (concatenate 24 6 6 (concatenate 24 3 3 rr44part24 rr44part27) (concatenate 30 3 3 rr44part30 rr44part33)) (concatenate 36 6 3 (concatenate 36 3 3 rr44part36 rr44part39) rr44part42)))
theorem root44 : rootRaw 44 Data.p Data.a s10=29931462220707278057575412501335713258 := by
  rw [root_rows 44 Data.p Data.a s10 sums44 (fun z hz=>checked_range rr44 (by omega) (by omega))]
  decide +kernel
theorem replay_44 : inside 44=29931462220707278057575412501335713258 := by
  have ok:=setup48.down (by decide : 44≤48)
  let p:=bins 16 44
  let k:=kernels p 44
  have hp : WeightsCorrect 44 p Data.p:=fun z hz j _=>weights_full Data.p ok.weights z hz j
  have hk:=kernel_correct (by decide : 44≤113) Data.p Data.rows Data.cols ok.weights ok.kernel
  have h0:=start_correct 44 s0 (Data.ends.getD 0 0) ok.term (fun z hz=>checked_range start44 (by omega) (by omega))
  have run1:=mat_step (by decide : 44≤113) p k Data.p s0 d1 t1 s1 Data.cols hp hk h1
  have run2:=mat_step (by decide : 44≤113) p k Data.p s1 d2 t2 s2 Data.cols hp hk h2
  have run3:=mat_step (by decide : 44≤113) p k Data.p s2 d3 t3 s3 Data.cols hp hk h3
  have run4:=mat_step (by decide : 44≤113) p k Data.p s3 d4 t4 s4 Data.cols hp hk h4
  have run5:=mat_step (by decide : 44≤113) p k Data.p s4 d5 t5 s5 Data.cols hp hk h5
  have run6:=mat_step (by decide : 44≤113) p k Data.p s5 d6 t6 s6 Data.cols hp hk h6
  have run7:=mat_step (by decide : 44≤113) p k Data.p s6 d7 t7 s7 Data.cols hp hk h7
  have run8:=mat_step (by decide : 44≤113) p k Data.p s7 d8 t8 s8 Data.cols hp hk h8
  have run9:=mat_step (by decide : 44≤113) p k Data.p s8 d9 t9 s9 Data.cols hp hk h9
  have run10:=mat_step (by decide : 44≤113) p k Data.p s9 d10 t10 s10 Data.cols hp hk h10
  change initial 44 p (bins 4 44) (iterate 44 p k 10 (termRows (bins 8 44) 44))=_
  change termRows (bins 8 44) 44=matrix 44 s0 at h0
  rw [h0]
  simp only [iterate]
  rw [run1, run2, run3, run4, run5, run6, run7, run8, run9, run10]
  exact (root_correct Data.p Data.a s10 ok.weights ok.initial).trans root44
end ShrincsGolfCandidate.Sparse2928.Numeric
#print axioms ShrincsGolfCandidate.Sparse2928.Numeric.replay_44

namespace ShrincsGolfCandidate.Sparse2928.Numeric
open Lane Q045R10S
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 1500000
def sums45 : Vec := #[0x0, 0x15805292b475acf7f457d8063f8a980000000000000000000000000000000000000000000000000000000, 0x1a153786150419fcb32fdfef23a98dcc0000000000000000000000000000000000000000000000000000000, 0xa86143e0e096ef9cf22fec08cc29e492c000000000000000000000000000000000000000000000000000000, 0x21e2d818584ad20051575b7a7b7378515e000000000000000000000000000000000000000000000000000000, 0x4feab8ad6dc73c3a842396b7cc9a970d0f000000000000000000000000000000000000000000000000000000, 0x9d5b957e12f4a1347a637b3528b140c452f00000000000000000000000000000000000000000000000000000, 0x11321b7e9d01e9619b3a1b481915e8570f4e00000000000000000000000000000000000000000000000000000, 0x1ba1201abbe9333337700e2db0f14622e2fe60000000000000000000000000000000000000000000000000000, 0x29ab74b317f828fd07cabcfcafc1a1edeb6138000000000000000000000000000000000000000000000000000, 0x3bd2f540a29601e5a765db78cd300929091d54000000000000000000000000000000000000000000000000000, 0x52913dfd41e7c1b64963b21239f62f73057e8e800000000000000000000000000000000000000000000000000, 0x6e56d0b3910aaac471ec8557692390e13fbd3b800000000000000000000000000000000000000000000000000, 0x8f8aa67d19bb39d95d64c329116883d1042013a00000000000000000000000000000000000000000000000000, 0xb68a0efb8e4a0cb1ab071cd141160ef4b2c1ebd10000000000000000000000000000000000000000000000000, 0xe3a8c5ed072213a8a77c1ca3dbd77ae8d90be7d88000000000000000000000000000000000000000000000000, 0x117313007b94a8fb7a8189ac7422d0d5a8465fb56f000000000000000000000000000000000000000000000000, 0x15164b900950e2d6afcae19af57b1a9a5ec877cf18c00000000000000000000000000000000000000000000000, 0x1927c56b4e71a16fc96bfa5ac05d0fab765abd1a1ca00000000000000000000000000000000000000000000000, 0x1daa93fdd803a5097de26c8d3cb0075c6ffe0c03bd140000000000000000000000000000000000000000000000, 0x22a15edb5fc25f43561c3282ecad1bd3273fbc4dfd2a0000000000000000000000000000000000000000000000, 0x280e7854523db44e8def78283107996817ae813e5ed38000000000000000000000000000000000000000000000, 0x2df3fc43fab3ca8be5eb8e57a544a0127f36a3fdaefaf000000000000000000000000000000000000000000000, 0x3453f857e34023568bae69c9fef6363508771c9af9873800000000000000000000000000000000000000000000, 0x3b309e1bbaa5ffe2eb6485fa7d314e91711c498a3bd88400000000000000000000000000000000000000000000, 0x428c7dc56840e410dfdb5fe238092101f5d815c492d3c280000000000000000000000000000000000000000000, 0x4a6ac73f1ba68515b2666bf18dbb27e5547de2357a96f7a0000000000000000000000000000000000000000000, 0x52cf8d7a5318d191f863b0ac1e4c193d94f54813a9a54628000000000000000000000000000000000000000000, 0x5bc006e9a41daeb5d5af1f5f1e9c44a1b1fcf8d86f126cc2000000000000000000000000000000000000000000, 0x6542c5492af67639fc966844ad680d3fda04dd72aee8d7f5800000000000000000000000000000000000000000, 0x6f5fdebfa2fd48850133f9d8288cf56cc44835f01d2c5a5da00000000000000000000000000000000000000000, 0x7a2102e7b19e023a53dfd51626ed0ffb3ba3012a2ff9e906b80000000000000000000000000000000000000000, 0x8591776f67c679eb43d670edf036a14f6c2d61c129788d00720000000000000000000000000000000000000000, 0x91bdf995f334eb0fd652deb26b352f011f964bb08f255c49638000000000000000000000000000000000000000, 0x9eb483b9c60405c1835c6cd240d5a2bcc2897708a5a311eaced000000000000000000000000000000000000000, 0xac83f831e4794f5fe1eacdeef4b01b2c9d345f8a89a09480d0a800000000000000000000000000000000000000, 0xbb3bb4a0f07a3872cdc5079104d80ec7ae529134594ec71b7d7900000000000000000000000000000000000000, 0xcaeb12a2c96175e2a40aaf42c72bc46796b627c8bf891319b4bc80000000000000000000000000000000000000, 0xdba0dc02e6e0b9752ddeedb9b39e6915d78e7da0293283b5749a60000000000000000000000000000000000000, 0xed6ab97b2c35ba17b532e58486822bcb2d0eb14847b4673eea53a0000000000000000000000000000000000000, 0x10054a347584bc5d545f05e6ed125be3af112fd2fe3a7a6b1ad6a2e000000000000000000000000000000000000, 0x114685aa394535a836e26ed3096ee8264c85cb4e0ba59a15049dfda000000000000000000000000000000000000, 0x129acf2a2c97b16889671bf720ce6930b993e5ca7866800de10641a700000000000000000000000000000000000, 0x140266dc12d3000212e5edf4538e378eafd910f83a46b24fe01750df80000000000000000000000000000000000, 0x157d5744baa9564b865ad7964dcba69657e5691a10f14fa19776958c30000000000000000000000000000000000, 0x170b7264248042065419638649ae6a7706b2f12db0f59247247da02584000000000000000000000000000000000]
theorem start45part0 : rangeCheck 0 8 (fun z=>StartOK z (s0.getD z 0) (Data.ends.getD 0 0))=true := by decide +kernel
theorem start45part8 : rangeCheck 8 8 (fun z=>StartOK z (s0.getD z 0) (Data.ends.getD 0 0))=true := by decide +kernel
theorem start45part16 : rangeCheck 16 8 (fun z=>StartOK z (s0.getD z 0) (Data.ends.getD 0 0))=true := by decide +kernel
theorem start45part24 : rangeCheck 24 8 (fun z=>StartOK z (s0.getD z 0) (Data.ends.getD 0 0))=true := by decide +kernel
theorem start45part32 : rangeCheck 32 8 (fun z=>StartOK z (s0.getD z 0) (Data.ends.getD 0 0))=true := by decide +kernel
theorem start45part40 : rangeCheck 40 6 (fun z=>StartOK z (s0.getD z 0) (Data.ends.getD 0 0))=true := by decide +kernel
theorem start45 : rangeCheck 0 46 (fun z=>StartOK z (s0.getD z 0) (Data.ends.getD 0 0))=true := (concatenate 0 32 14 (concatenate 0 16 16 (concatenate 0 8 8 start45part0 start45part8) (concatenate 16 8 8 start45part16 start45part24)) (concatenate 32 8 6 start45part32 start45part40))
theorem rr45part0 : rangeCheck 0 3 (fun z=>rootRowOK z Data.a s10 sums45)=true := by decide +kernel
theorem rr45part3 : rangeCheck 3 3 (fun z=>rootRowOK z Data.a s10 sums45)=true := by decide +kernel
theorem rr45part6 : rangeCheck 6 3 (fun z=>rootRowOK z Data.a s10 sums45)=true := by decide +kernel
theorem rr45part9 : rangeCheck 9 3 (fun z=>rootRowOK z Data.a s10 sums45)=true := by decide +kernel
theorem rr45part12 : rangeCheck 12 3 (fun z=>rootRowOK z Data.a s10 sums45)=true := by decide +kernel
theorem rr45part15 : rangeCheck 15 3 (fun z=>rootRowOK z Data.a s10 sums45)=true := by decide +kernel
theorem rr45part18 : rangeCheck 18 3 (fun z=>rootRowOK z Data.a s10 sums45)=true := by decide +kernel
theorem rr45part21 : rangeCheck 21 3 (fun z=>rootRowOK z Data.a s10 sums45)=true := by decide +kernel
theorem rr45part24 : rangeCheck 24 3 (fun z=>rootRowOK z Data.a s10 sums45)=true := by decide +kernel
theorem rr45part27 : rangeCheck 27 3 (fun z=>rootRowOK z Data.a s10 sums45)=true := by decide +kernel
theorem rr45part30 : rangeCheck 30 3 (fun z=>rootRowOK z Data.a s10 sums45)=true := by decide +kernel
theorem rr45part33 : rangeCheck 33 3 (fun z=>rootRowOK z Data.a s10 sums45)=true := by decide +kernel
theorem rr45part36 : rangeCheck 36 3 (fun z=>rootRowOK z Data.a s10 sums45)=true := by decide +kernel
theorem rr45part39 : rangeCheck 39 3 (fun z=>rootRowOK z Data.a s10 sums45)=true := by decide +kernel
theorem rr45part42 : rangeCheck 42 3 (fun z=>rootRowOK z Data.a s10 sums45)=true := by decide +kernel
theorem rr45part45 : rangeCheck 45 1 (fun z=>rootRowOK z Data.a s10 sums45)=true := by decide +kernel
theorem rr45 : rangeCheck 0 46 (fun z=>rootRowOK z Data.a s10 sums45)=true := (concatenate 0 24 22 (concatenate 0 12 12 (concatenate 0 6 6 (concatenate 0 3 3 rr45part0 rr45part3) (concatenate 6 3 3 rr45part6 rr45part9)) (concatenate 12 6 6 (concatenate 12 3 3 rr45part12 rr45part15) (concatenate 18 3 3 rr45part18 rr45part21))) (concatenate 24 12 10 (concatenate 24 6 6 (concatenate 24 3 3 rr45part24 rr45part27) (concatenate 30 3 3 rr45part30 rr45part33)) (concatenate 36 6 4 (concatenate 36 3 3 rr45part36 rr45part39) (concatenate 42 3 1 rr45part42 rr45part45))))
theorem root45 : rootRaw 45 Data.p Data.a s10=38252321214593340559155067543029870933 := by
  rw [root_rows 45 Data.p Data.a s10 sums45 (fun z hz=>checked_range rr45 (by omega) (by omega))]
  decide +kernel
theorem replay_45 : inside 45=38252321214593340559155067543029870933 := by
  have ok:=setup48.down (by decide : 45≤48)
  let p:=bins 16 45
  let k:=kernels p 45
  have hp : WeightsCorrect 45 p Data.p:=fun z hz j _=>weights_full Data.p ok.weights z hz j
  have hk:=kernel_correct (by decide : 45≤113) Data.p Data.rows Data.cols ok.weights ok.kernel
  have h0:=start_correct 45 s0 (Data.ends.getD 0 0) ok.term (fun z hz=>checked_range start45 (by omega) (by omega))
  have run1:=mat_step (by decide : 45≤113) p k Data.p s0 d1 t1 s1 Data.cols hp hk h1
  have run2:=mat_step (by decide : 45≤113) p k Data.p s1 d2 t2 s2 Data.cols hp hk h2
  have run3:=mat_step (by decide : 45≤113) p k Data.p s2 d3 t3 s3 Data.cols hp hk h3
  have run4:=mat_step (by decide : 45≤113) p k Data.p s3 d4 t4 s4 Data.cols hp hk h4
  have run5:=mat_step (by decide : 45≤113) p k Data.p s4 d5 t5 s5 Data.cols hp hk h5
  have run6:=mat_step (by decide : 45≤113) p k Data.p s5 d6 t6 s6 Data.cols hp hk h6
  have run7:=mat_step (by decide : 45≤113) p k Data.p s6 d7 t7 s7 Data.cols hp hk h7
  have run8:=mat_step (by decide : 45≤113) p k Data.p s7 d8 t8 s8 Data.cols hp hk h8
  have run9:=mat_step (by decide : 45≤113) p k Data.p s8 d9 t9 s9 Data.cols hp hk h9
  have run10:=mat_step (by decide : 45≤113) p k Data.p s9 d10 t10 s10 Data.cols hp hk h10
  change initial 45 p (bins 4 45) (iterate 45 p k 10 (termRows (bins 8 45) 45))=_
  change termRows (bins 8 45) 45=matrix 45 s0 at h0
  rw [h0]
  simp only [iterate]
  rw [run1, run2, run3, run4, run5, run6, run7, run8, run9, run10]
  exact (root_correct Data.p Data.a s10 ok.weights ok.initial).trans root45
end ShrincsGolfCandidate.Sparse2928.Numeric
#print axioms ShrincsGolfCandidate.Sparse2928.Numeric.replay_45

namespace ShrincsGolfCandidate.Sparse2928.Numeric
open Lane Q046R10S
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 1500000
def sums46 : Vec := #[0x0, 0x19c6cce74f3d5e02b3e069893d73780000000000000000000000000000000000000000000000000000000, 0x1f2457e0b8d61f5e5461febfd557c1e70000000000000000000000000000000000000000000000000000000, 0xc8f892f643e4b7750096b72ced0538fec000000000000000000000000000000000000000000000000000000, 0x28701096ffb4ef731dc44bea96dc695c86000000000000000000000000000000000000000000000000000000, 0x5f5b4d612a950323fe505a1467e0f8b19b800000000000000000000000000000000000000000000000000000, 0xbbbe1076df2482b7906c449ea6a8e65369e00000000000000000000000000000000000000000000000000000, 0x1483ca270b01586776e3196471428d22717d40000000000000000000000000000000000000000000000000000, 0x20f5fb89354bf8c1061bed91c5a307761f4710000000000000000000000000000000000000000000000000000, 0x31b5841fe2fe0bfb890fa66133ea49781b02fc000000000000000000000000000000000000000000000000000, 0x475d5bbc9612fa122f7e3e442a9215df29ab9e000000000000000000000000000000000000000000000000000, 0x627eaff76cf671747427ae666f78135989f83cc00000000000000000000000000000000000000000000000000, 0x839fe06d4c4a0e9ca07ceef7b50edf6cb1452ea00000000000000000000000000000000000000000000000000, 0xab3bfbd48246f4db3e609e6633129bf5613fe3740000000000000000000000000000000000000000000000000, 0xd9c2991676a5e4794097a530977a0b74413158980000000000000000000000000000000000000000000000000, 0x10f97f0f0621bb9fe515376b2dd5c611116692b564000000000000000000000000000000000000000000000000, 0x14d152634770f26f22bae315c0e6a88106bba2a4ab000000000000000000000000000000000000000000000000, 0x19288b5757f22c3b9655bf6a83f5ac7976bfe5aa3a800000000000000000000000000000000000000000000000, 0x1e03710ee7fea9990fc2ae98247e6b1d1a426ec3d9700000000000000000000000000000000000000000000000, 0x2365b79ecd322b94bb5236c7ee9b6d2c6c07368e37700000000000000000000000000000000000000000000000, 0x2952933c957cc59e59e73005e167cf1155c4291d24f10000000000000000000000000000000000000000000000, 0x2fccd32c8b6910e899826e6c52ce3bf8ad86d0fe81268000000000000000000000000000000000000000000000, 0x36d7068681601d4c7783c4366ba6f419f3989c293478b000000000000000000000000000000000000000000000, 0x3e73ac510a8798a245e6d505550cc842640b2504c1e6a400000000000000000000000000000000000000000000, 0x46a56f4f27a44a62bf6e776ecf3646daba3cb60556caaf00000000000000000000000000000000000000000000, 0x4f6f6c4b63482149129e30e79acd8ab50debef9f041dabc0000000000000000000000000000000000000000000, 0x58d57fe2d3ef277c8449c76579c4e0fc8380eb64ad81f7e0000000000000000000000000000000000000000000, 0x62dc9716d08fde35a5d698bddacf9873b89debf360a73c9c000000000000000000000000000000000000000000, 0x6d8afc835a367aa27f8ccb714281bfcc66acef39d72177e3000000000000000000000000000000000000000000, 0x78e89b3db6710bba2267e635602aa1c0214d36187bca45dac00000000000000000000000000000000000000000, 0x84ff3039ab30c8b558bf28c584729b1f1849cd534d278867d00000000000000000000000000000000000000000, 0x91da63b202f9940751689fd34d6cb6dde3b40137802785e2b80000000000000000000000000000000000000000, 0x9f87c5661f8764fbee40c442d63e19c0056da40e4069f4d7d10000000000000000000000000000000000000000, 0xae16a8675b9ef39108587a1d22ad68bab769ffa38d1cbb456e8000000000000000000000000000000000000000, 0xbd97dd7a652ce82610571c6b6b4d83f9abf83e93b78197da31a000000000000000000000000000000000000000, 0xce1d4d7e9ce9db0c2e7576dc07519efff53ac4e81bfcc49c19d400000000000000000000000000000000000000, 0xdfb977a3700be81d50c9b0b32368097ad23345784b720a934aef00000000000000000000000000000000000000, 0xf27ed93b8e95e7c923c0a71f8cd3b920b9c845d217a9e1398f5280000000000000000000000000000000000000, 0x1067f468d9754fdfb7ceeb9061db4882d496ce019f50f89c0b70df0000000000000000000000000000000000000, 0x11bcb3cfdf6a8fc871b092d2ca638a77ef610afa9c2905793f13f64000000000000000000000000000000000000, 0x13271374ad3a8f24920853a449185ec451d178a1b6652492ee134f9000000000000000000000000000000000000, 0x14a7d0c549bab995c7cc88b6ab473f4c4982b54f508cb73aa0e2a89800000000000000000000000000000000000, 0x163f7602469f8491f3addb0becabd4b04825b518bb72d5156f019e9200000000000000000000000000000000000, 0x17ee52da729ba54b12a3587e528aa1a9216af8fd4f93be49a9c5d3da00000000000000000000000000000000000, 0x19b476e08d8bf89099787ae4b20050089c8a92cb992052fef5d3ef3220000000000000000000000000000000000, 0x1b91ae0e1239e27c477998f555ab34810e543327df3e1b5d742095b3f8000000000000000000000000000000000, 0x1d857f69b4f135a37807a39c828083f17f43966c04d3c0034190bcb8b5000000000000000000000000000000000]
theorem start46part0 : rangeCheck 0 8 (fun z=>StartOK z (s0.getD z 0) (Data.ends.getD 0 0))=true := by decide +kernel
theorem start46part8 : rangeCheck 8 8 (fun z=>StartOK z (s0.getD z 0) (Data.ends.getD 0 0))=true := by decide +kernel
theorem start46part16 : rangeCheck 16 8 (fun z=>StartOK z (s0.getD z 0) (Data.ends.getD 0 0))=true := by decide +kernel
theorem start46part24 : rangeCheck 24 8 (fun z=>StartOK z (s0.getD z 0) (Data.ends.getD 0 0))=true := by decide +kernel
theorem start46part32 : rangeCheck 32 8 (fun z=>StartOK z (s0.getD z 0) (Data.ends.getD 0 0))=true := by decide +kernel
theorem start46part40 : rangeCheck 40 7 (fun z=>StartOK z (s0.getD z 0) (Data.ends.getD 0 0))=true := by decide +kernel
theorem start46 : rangeCheck 0 47 (fun z=>StartOK z (s0.getD z 0) (Data.ends.getD 0 0))=true := (concatenate 0 32 15 (concatenate 0 16 16 (concatenate 0 8 8 start46part0 start46part8) (concatenate 16 8 8 start46part16 start46part24)) (concatenate 32 8 7 start46part32 start46part40))
theorem rr46part0 : rangeCheck 0 3 (fun z=>rootRowOK z Data.a s10 sums46)=true := by decide +kernel
theorem rr46part3 : rangeCheck 3 3 (fun z=>rootRowOK z Data.a s10 sums46)=true := by decide +kernel
theorem rr46part6 : rangeCheck 6 3 (fun z=>rootRowOK z Data.a s10 sums46)=true := by decide +kernel
theorem rr46part9 : rangeCheck 9 3 (fun z=>rootRowOK z Data.a s10 sums46)=true := by decide +kernel
theorem rr46part12 : rangeCheck 12 3 (fun z=>rootRowOK z Data.a s10 sums46)=true := by decide +kernel
theorem rr46part15 : rangeCheck 15 3 (fun z=>rootRowOK z Data.a s10 sums46)=true := by decide +kernel
theorem rr46part18 : rangeCheck 18 3 (fun z=>rootRowOK z Data.a s10 sums46)=true := by decide +kernel
theorem rr46part21 : rangeCheck 21 3 (fun z=>rootRowOK z Data.a s10 sums46)=true := by decide +kernel
theorem rr46part24 : rangeCheck 24 3 (fun z=>rootRowOK z Data.a s10 sums46)=true := by decide +kernel
theorem rr46part27 : rangeCheck 27 3 (fun z=>rootRowOK z Data.a s10 sums46)=true := by decide +kernel
theorem rr46part30 : rangeCheck 30 3 (fun z=>rootRowOK z Data.a s10 sums46)=true := by decide +kernel
theorem rr46part33 : rangeCheck 33 3 (fun z=>rootRowOK z Data.a s10 sums46)=true := by decide +kernel
theorem rr46part36 : rangeCheck 36 3 (fun z=>rootRowOK z Data.a s10 sums46)=true := by decide +kernel
theorem rr46part39 : rangeCheck 39 3 (fun z=>rootRowOK z Data.a s10 sums46)=true := by decide +kernel
theorem rr46part42 : rangeCheck 42 3 (fun z=>rootRowOK z Data.a s10 sums46)=true := by decide +kernel
theorem rr46part45 : rangeCheck 45 2 (fun z=>rootRowOK z Data.a s10 sums46)=true := by decide +kernel
theorem rr46 : rangeCheck 0 47 (fun z=>rootRowOK z Data.a s10 sums46)=true := (concatenate 0 24 23 (concatenate 0 12 12 (concatenate 0 6 6 (concatenate 0 3 3 rr46part0 rr46part3) (concatenate 6 3 3 rr46part6 rr46part9)) (concatenate 12 6 6 (concatenate 12 3 3 rr46part12 rr46part15) (concatenate 18 3 3 rr46part18 rr46part21))) (concatenate 24 12 11 (concatenate 24 6 6 (concatenate 24 3 3 rr46part24 rr46part27) (concatenate 30 3 3 rr46part30 rr46part33)) (concatenate 36 6 5 (concatenate 36 3 3 rr46part36 rr46part39) (concatenate 42 3 2 rr46part42 rr46part45))))
theorem root46 : rootRaw 46 Data.p Data.a s10=48678755685482224484168995041940024801 := by
  rw [root_rows 46 Data.p Data.a s10 sums46 (fun z hz=>checked_range rr46 (by omega) (by omega))]
  decide +kernel
theorem replay_46 : inside 46=48678755685482224484168995041940024801 := by
  have ok:=setup48.down (by decide : 46≤48)
  let p:=bins 16 46
  let k:=kernels p 46
  have hp : WeightsCorrect 46 p Data.p:=fun z hz j _=>weights_full Data.p ok.weights z hz j
  have hk:=kernel_correct (by decide : 46≤113) Data.p Data.rows Data.cols ok.weights ok.kernel
  have h0:=start_correct 46 s0 (Data.ends.getD 0 0) ok.term (fun z hz=>checked_range start46 (by omega) (by omega))
  have run1:=mat_step (by decide : 46≤113) p k Data.p s0 d1 t1 s1 Data.cols hp hk h1
  have run2:=mat_step (by decide : 46≤113) p k Data.p s1 d2 t2 s2 Data.cols hp hk h2
  have run3:=mat_step (by decide : 46≤113) p k Data.p s2 d3 t3 s3 Data.cols hp hk h3
  have run4:=mat_step (by decide : 46≤113) p k Data.p s3 d4 t4 s4 Data.cols hp hk h4
  have run5:=mat_step (by decide : 46≤113) p k Data.p s4 d5 t5 s5 Data.cols hp hk h5
  have run6:=mat_step (by decide : 46≤113) p k Data.p s5 d6 t6 s6 Data.cols hp hk h6
  have run7:=mat_step (by decide : 46≤113) p k Data.p s6 d7 t7 s7 Data.cols hp hk h7
  have run8:=mat_step (by decide : 46≤113) p k Data.p s7 d8 t8 s8 Data.cols hp hk h8
  have run9:=mat_step (by decide : 46≤113) p k Data.p s8 d9 t9 s9 Data.cols hp hk h9
  have run10:=mat_step (by decide : 46≤113) p k Data.p s9 d10 t10 s10 Data.cols hp hk h10
  change initial 46 p (bins 4 46) (iterate 46 p k 10 (termRows (bins 8 46) 46))=_
  change termRows (bins 8 46) 46=matrix 46 s0 at h0
  rw [h0]
  simp only [iterate]
  rw [run1, run2, run3, run4, run5, run6, run7, run8, run9, run10]
  exact (root_correct Data.p Data.a s10 ok.weights ok.initial).trans root46
end ShrincsGolfCandidate.Sparse2928.Numeric
#print axioms ShrincsGolfCandidate.Sparse2928.Numeric.replay_46

namespace ShrincsGolfCandidate.Sparse2928.Numeric
open Lane Q047R10S
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 1500000
def sums47 : Vec := #[0x0, 0x1ecf67bea9b8c433899f7cbc5144580000000000000000000000000000000000000000000000000000000, 0x2513de43dc976bd60609d81674e04d2e0000000000000000000000000000000000000000000000000000000, 0xef328c77db59e6d485318a2d1b7b52db8000000000000000000000000000000000000000000000000000000, 0x301efcb7d44ab312cc9e4d9735a4ac4c02000000000000000000000000000000000000000000000000000000, 0x717619e40e9d3e16905c993801d023d72f800000000000000000000000000000000000000000000000000000, 0xdf5e671be7e88bfc6d063558d70497b807200000000000000000000000000000000000000000000000000000, 0x1867fe4444d42e19efa600e11da83dffd91700000000000000000000000000000000000000000000000000000, 0x2736228d99be46159bbdb2de3d4f7792310730000000000000000000000000000000000000000000000000000, 0x3b225027d9348c2ffb5837b30fffa5459ee52c000000000000000000000000000000000000000000000000000, 0x54e4f0fb63c5c6aecce47182163ec19a988281000000000000000000000000000000000000000000000000000, 0x752ad8693e395683abae93bf393059b88ae3ae800000000000000000000000000000000000000000000000000, 0x9c940f9467cf90d90f3f7ffe08b3873b9d3e2a900000000000000000000000000000000000000000000000000, 0xcbb33a580b474d3ed869f64ed824a3a5017a26940000000000000000000000000000000000000000000000000, 0x1030d693cbf66973a85b836c792e1cd00c81475050000000000000000000000000000000000000000000000000, 0x1431a37d41d9bd9cac663008badd689ba5c1228db0000000000000000000000000000000000000000000000000, 0x18c442248094af69979a9217f34fabf22001cf24ba000000000000000000000000000000000000000000000000, 0x1dee909a12adde5de4f2f809a170d5dfe4f47d5f56c00000000000000000000000000000000000000000000000, 0x23b5aec98bcd4414976899a30c863136a5e4adf7bf800000000000000000000000000000000000000000000000, 0x2a1e0e99efa6036286c370ee4a6dbc9937ad729d8cf80000000000000000000000000000000000000000000000, 0x312b8ab9643a8b0d10299583e57a858744bbff0c484c0000000000000000000000000000000000000000000000, 0x38e186a45dae54437ff2f424acddc5f2a15348ca1a03c000000000000000000000000000000000000000000000, 0x41431a690efe3c548719aa34cf9fcad76fdadfb84b1fc000000000000000000000000000000000000000000000, 0x4a534bf2534ea0a525fb7660f280dcd603e37cefb3b06400000000000000000000000000000000000000000000, 0x5415564a0a49e7f526895195237083daf028d8579c2bec00000000000000000000000000000000000000000000, 0x5e8cfd6514b3ac6772574646cac9263b02dfecbd43f12440000000000000000000000000000000000000000000, 0x69beeaeae729eb46a1550897dcc08b0fc0322f17612827e0000000000000000000000000000000000000000000, 0x75b10e596164e5a7c1124d39c95ff8ce43cab389126d5068000000000000000000000000000000000000000000, 0x826af936ae33632c436f0230b248ac33dfce7deaf6dc5e3b000000000000000000000000000000000000000000, 0x8ff62efd3787991b7c631ca0d67ddfaf14cad35f775acdd2400000000000000000000000000000000000000000, 0x9e5e60400e9d2c4193ca8f29838da0e1b9c54b5e1199a327c00000000000000000000000000000000000000000, 0xadb189411f6f60c0505247e9a7acb3596c0d06f338e1e019f80000000000000000000000000000000000000000, 0xbdffedc79b36180205c07735a3e8e862796cd4e8c4920683d90000000000000000000000000000000000000000, 0xcf5bee4aa051639cbd232cd0a0cb0e847dc2c851c8f94876c68000000000000000000000000000000000000000, 0xe1d9b53d241ce0b2bd129efa4de0a7d7bf8bce694de9eee5441000000000000000000000000000000000000000, 0xf58ebe2d2d1058ba6763c4b7dfb101ca8c3dd129a2de25386bc000000000000000000000000000000000000000, 0x10a913b3179617618fbfb05a1ecd16593297b8ba20ac355a5ddd300000000000000000000000000000000000000, 0x120f75f8d613b9963f4141c2cdc5d157679f60709ef16a0e2e3b5c0000000000000000000000000000000000000, 0x138d69850ac69305333a9ef83459ce162008f88d02cca915b919b30000000000000000000000000000000000000, 0x15242bce7754d889f647564619f940a73c1774da1db637c6b042000000000000000000000000000000000000000, 0x16d4d41ff3f2fcc11a90499277db3d3c1b9392453075d99c3445c67000000000000000000000000000000000000, 0x18a0478de3cb0a5507d0f04f7c14ba62d50d292e15bab35187251ae000000000000000000000000000000000000, 0x1a872e45bc2d8fe43c9e17f8bc1bea5848569f2127ab013df789909600000000000000000000000000000000000, 0x1c89eab33de4ca3a7f5fead4968e36d2eb6666e605cc69b13455c1a0c0000000000000000000000000000000000, 0x1ea892d99ee68796132cc66e9156912c0e45f6b51755229b87456ad050000000000000000000000000000000000, 0x20e2ec1dff63e2a89ef5721982a8aff60e73a02d38b4a26d2351c045d4000000000000000000000000000000000, 0x2338699ea098aca87f8bbf8fb7dc5513e676e7deef8460626ca7ed494c000000000000000000000000000000000, 0x25a82d11afb7a773f8c1e882adb544507ac04cf714be6170f8e3b82212800000000000000000000000000000000]
theorem start47part0 : rangeCheck 0 8 (fun z=>StartOK z (s0.getD z 0) (Data.ends.getD 0 0))=true := by decide +kernel
theorem start47part8 : rangeCheck 8 8 (fun z=>StartOK z (s0.getD z 0) (Data.ends.getD 0 0))=true := by decide +kernel
theorem start47part16 : rangeCheck 16 8 (fun z=>StartOK z (s0.getD z 0) (Data.ends.getD 0 0))=true := by decide +kernel
theorem start47part24 : rangeCheck 24 8 (fun z=>StartOK z (s0.getD z 0) (Data.ends.getD 0 0))=true := by decide +kernel
theorem start47part32 : rangeCheck 32 8 (fun z=>StartOK z (s0.getD z 0) (Data.ends.getD 0 0))=true := by decide +kernel
theorem start47part40 : rangeCheck 40 8 (fun z=>StartOK z (s0.getD z 0) (Data.ends.getD 0 0))=true := by decide +kernel
theorem start47 : rangeCheck 0 48 (fun z=>StartOK z (s0.getD z 0) (Data.ends.getD 0 0))=true := (concatenate 0 32 16 (concatenate 0 16 16 (concatenate 0 8 8 start47part0 start47part8) (concatenate 16 8 8 start47part16 start47part24)) (concatenate 32 8 8 start47part32 start47part40))
theorem rr47part0 : rangeCheck 0 3 (fun z=>rootRowOK z Data.a s10 sums47)=true := by decide +kernel
theorem rr47part3 : rangeCheck 3 3 (fun z=>rootRowOK z Data.a s10 sums47)=true := by decide +kernel
theorem rr47part6 : rangeCheck 6 3 (fun z=>rootRowOK z Data.a s10 sums47)=true := by decide +kernel
theorem rr47part9 : rangeCheck 9 3 (fun z=>rootRowOK z Data.a s10 sums47)=true := by decide +kernel
theorem rr47part12 : rangeCheck 12 3 (fun z=>rootRowOK z Data.a s10 sums47)=true := by decide +kernel
theorem rr47part15 : rangeCheck 15 3 (fun z=>rootRowOK z Data.a s10 sums47)=true := by decide +kernel
theorem rr47part18 : rangeCheck 18 3 (fun z=>rootRowOK z Data.a s10 sums47)=true := by decide +kernel
theorem rr47part21 : rangeCheck 21 3 (fun z=>rootRowOK z Data.a s10 sums47)=true := by decide +kernel
theorem rr47part24 : rangeCheck 24 3 (fun z=>rootRowOK z Data.a s10 sums47)=true := by decide +kernel
theorem rr47part27 : rangeCheck 27 3 (fun z=>rootRowOK z Data.a s10 sums47)=true := by decide +kernel
theorem rr47part30 : rangeCheck 30 3 (fun z=>rootRowOK z Data.a s10 sums47)=true := by decide +kernel
theorem rr47part33 : rangeCheck 33 3 (fun z=>rootRowOK z Data.a s10 sums47)=true := by decide +kernel
theorem rr47part36 : rangeCheck 36 3 (fun z=>rootRowOK z Data.a s10 sums47)=true := by decide +kernel
theorem rr47part39 : rangeCheck 39 3 (fun z=>rootRowOK z Data.a s10 sums47)=true := by decide +kernel
theorem rr47part42 : rangeCheck 42 3 (fun z=>rootRowOK z Data.a s10 sums47)=true := by decide +kernel
theorem rr47part45 : rangeCheck 45 3 (fun z=>rootRowOK z Data.a s10 sums47)=true := by decide +kernel
theorem rr47 : rangeCheck 0 48 (fun z=>rootRowOK z Data.a s10 sums47)=true := (concatenate 0 24 24 (concatenate 0 12 12 (concatenate 0 6 6 (concatenate 0 3 3 rr47part0 rr47part3) (concatenate 6 3 3 rr47part6 rr47part9)) (concatenate 12 6 6 (concatenate 12 3 3 rr47part12 rr47part15) (concatenate 18 3 3 rr47part18 rr47part21))) (concatenate 24 12 12 (concatenate 24 6 6 (concatenate 24 3 3 rr47part24 rr47part27) (concatenate 30 3 3 rr47part30 rr47part33)) (concatenate 36 6 6 (concatenate 36 3 3 rr47part36 rr47part39) (concatenate 42 3 3 rr47part42 rr47part45))))
theorem root47 : rootRaw 47 Data.p Data.a s10=61693639739636632738343005587570736321 := by
  rw [root_rows 47 Data.p Data.a s10 sums47 (fun z hz=>checked_range rr47 (by omega) (by omega))]
  decide +kernel
theorem replay_47 : inside 47=61693639739636632738343005587570736321 := by
  have ok:=setup48.down (by decide : 47≤48)
  let p:=bins 16 47
  let k:=kernels p 47
  have hp : WeightsCorrect 47 p Data.p:=fun z hz j _=>weights_full Data.p ok.weights z hz j
  have hk:=kernel_correct (by decide : 47≤113) Data.p Data.rows Data.cols ok.weights ok.kernel
  have h0:=start_correct 47 s0 (Data.ends.getD 0 0) ok.term (fun z hz=>checked_range start47 (by omega) (by omega))
  have run1:=mat_step (by decide : 47≤113) p k Data.p s0 d1 t1 s1 Data.cols hp hk h1
  have run2:=mat_step (by decide : 47≤113) p k Data.p s1 d2 t2 s2 Data.cols hp hk h2
  have run3:=mat_step (by decide : 47≤113) p k Data.p s2 d3 t3 s3 Data.cols hp hk h3
  have run4:=mat_step (by decide : 47≤113) p k Data.p s3 d4 t4 s4 Data.cols hp hk h4
  have run5:=mat_step (by decide : 47≤113) p k Data.p s4 d5 t5 s5 Data.cols hp hk h5
  have run6:=mat_step (by decide : 47≤113) p k Data.p s5 d6 t6 s6 Data.cols hp hk h6
  have run7:=mat_step (by decide : 47≤113) p k Data.p s6 d7 t7 s7 Data.cols hp hk h7
  have run8:=mat_step (by decide : 47≤113) p k Data.p s7 d8 t8 s8 Data.cols hp hk h8
  have run9:=mat_step (by decide : 47≤113) p k Data.p s8 d9 t9 s9 Data.cols hp hk h9
  have run10:=mat_step (by decide : 47≤113) p k Data.p s9 d10 t10 s10 Data.cols hp hk h10
  change initial 47 p (bins 4 47) (iterate 47 p k 10 (termRows (bins 8 47) 47))=_
  change termRows (bins 8 47) 47=matrix 47 s0 at h0
  rw [h0]
  simp only [iterate]
  rw [run1, run2, run3, run4, run5, run6, run7, run8, run9, run10]
  exact (root_correct Data.p Data.a s10 ok.weights ok.initial).trans root47
end ShrincsGolfCandidate.Sparse2928.Numeric
#print axioms ShrincsGolfCandidate.Sparse2928.Numeric.replay_47
