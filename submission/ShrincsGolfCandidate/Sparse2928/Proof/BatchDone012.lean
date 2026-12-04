import ShrincsGolfCandidate.Sparse2928.Proof.BatchQ012
import ShrincsGolfCandidate.Sparse2928.Proof.NumericGlobal48
import ShrincsGolfCandidate.Sparse2928.Proof.NumericGlobal60
import ShrincsGolfCandidate.Sparse2928.Proof.NumericRootRows

set_option Elab.async false

namespace ShrincsGolfCandidate.Sparse2928.Numeric
open Lane Q048R10S
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 1500000
def sums48 : Vec := #[0x0, 0x24b8a0373f2f487b9c6182a37289980000000000000000000000000000000000000000000000000000000, 0x2c06442829668d820d75ab7685a77b2b0000000000000000000000000000000000000000000000000000000, 0x11bec649ce1b6e6c6414649a65db1ddfc8000000000000000000000000000000000000000000000000000000, 0x391bfc261ef4a7b0118a4433575567d5f2000000000000000000000000000000000000000000000000000000, 0x86a38a01544da773bf303314f204f392b8000000000000000000000000000000000000000000000000000000, 0x10909e11c3089783f86894d082b2510a772c00000000000000000000000000000000000000000000000000000, 0x1cf51ff0a9803aea7a09cf7422683fae5484c0000000000000000000000000000000000000000000000000000, 0x2e858e2be1bbc13dadf44b63773168ce89a170000000000000000000000000000000000000000000000000000, 0x462812112671825455c884d5ad9c502611d62c000000000000000000000000000000000000000000000000000, 0x64b787e89aba469b03fb569052cb1c29bb95e9000000000000000000000000000000000000000000000000000, 0x8b011d93b05dfa1a7cc9e0cb832a07f8993a74800000000000000000000000000000000000000000000000000, 0xb9c2e6f84452f415e485625304e65296445abcf00000000000000000000000000000000000000000000000000, 0xf1ab26e056cb67aafe4ac9f80d57d3bb58fe79bc0000000000000000000000000000000000000000000000000, 0x13358189f90bb47f804a8d9380bc4158d8afbcb1b0000000000000000000000000000000000000000000000000, 0x17f5813f23e99be6e6fd8d97d99618628eecae063c000000000000000000000000000000000000000000000000, 0x1d629f20c123d337079c7ede4ee5107d7203897e9b000000000000000000000000000000000000000000000000, 0x2383da9e0373d91686dba7a12d512b4bc095d7b204800000000000000000000000000000000000000000000000, 0x2a5f52aa9479ab5752d7aa285ae021dde3b53b1e43f00000000000000000000000000000000000000000000000, 0x31fa58d54f0c9a3f1462373b7a77ab0b946a83e732080000000000000000000000000000000000000000000000, 0x3a598c4b8eac023d7ea86282184bc5655585567328670000000000000000000000000000000000000000000000, 0x4380ffd66f30da9979051151c38e654f2d78333ab6908000000000000000000000000000000000000000000000, 0x4d746dcd672c8f893e2bd445ef34f0c3751259db43d66000000000000000000000000000000000000000000000, 0x58377c2242b726ad64354ef1658aab841fc606c84711f800000000000000000000000000000000000000000000, 0x63ce110e3913b93ddf425ed06ea007f41e6798f4213ba300000000000000000000000000000000000000000000, 0x703cb6b02738d63a061512461a80754644a1f3a702931fc0000000000000000000000000000000000000000000, 0x7d89096502661e5d5bde2acde25c2d20bb54da3d5d921fa0000000000000000000000000000000000000000000, 0x8bba2a2deedd233710ec23077d514519e898c3f09b21e310000000000000000000000000000000000000000000, 0x9ad92c76315366c1e1f8d661ea085251f73fab53201216eb000000000000000000000000000000000000000000, 0xaaf17552a9fb3aec11ccc6b3a0f5fb83020c928528ee9172400000000000000000000000000000000000000000, 0xbc11021c827b5aa7c36ad30faa0c2c2f98c0efe655df599c300000000000000000000000000000000000000000, 0xce488d251b2f86ea3ddf7442e90000dfb12c9cf69bb3df49fc0000000000000000000000000000000000000000, 0xe1ab89210618079cc44f0e5593ef1f3addffdc75073b8cce730000000000000000000000000000000000000000, 0xf64fee99c7a25cbc7481b4e71a09c5efa0be5997ca255dfa100000000000000000000000000000000000000000, 0x10c4dd9f1ab3c365ccd337acee3b575bca3a1e492c1e646a0e79000000000000000000000000000000000000000, 0x123befbf58ef2383b05ab6a4320b7ec47cd3e8a913b629128157400000000000000000000000000000000000000, 0x13cbde2488d0f35ac221e06f6be4588f67edaca649fe2426748bd00000000000000000000000000000000000000, 0x157651fd852f1d480fd31e55ea933f23842c229dd9f82022aefa840000000000000000000000000000000000000, 0x173ce5fc2b5eea75051b2d6c44e499d0e9b0b63172b2dffecbae850000000000000000000000000000000000000, 0x192116e7ea1f627f9533be725480a153eb6882de63deadf1cdcd5ac000000000000000000000000000000000000, 0x1b24345a338688642d1eed9b8ac16e90b50a0297647bfc70a187783000000000000000000000000000000000000, 0x1d475265495332c281ca2c1797821587c91a5ba043cd680f3113ffb800000000000000000000000000000000000, 0x1f8b3cd4509a5f231561e33ecffd5b8a2bdf045e0cf2e931a955fca300000000000000000000000000000000000, 0x21f06c980262e3a03537a400ab2ac65c9b91b1727ff1f92246bc7f5080000000000000000000000000000000000, 0x2476ffd07abd7450a5b4f5630656f35d9ec2e9515ef90266834fc5dfd0000000000000000000000000000000000, 0x271eb4bd9ffbf3bdd40e0ff37ba79596f5dfba81036e9200c868db9dd4000000000000000000000000000000000, 0x29e6e7b758f12bc107fafd4da592b4d3c1bae172e36bc773c54705f868000000000000000000000000000000000, 0x2cce9427fac6c30eed83af6c93ef5a1d235da5f8b31195c2424eb8c47f800000000000000000000000000000000, 0x2fd45860386e90ec1a5af3c863bc75fa3c90a0817d6c78fb8dc832e0b1d00000000000000000000000000000000]
theorem start48part0 : rangeCheck 0 8 (fun z=>StartOK z (s0.getD z 0) (Data.ends.getD 0 0))=true := by decide +kernel
theorem start48part8 : rangeCheck 8 8 (fun z=>StartOK z (s0.getD z 0) (Data.ends.getD 0 0))=true := by decide +kernel
theorem start48part16 : rangeCheck 16 8 (fun z=>StartOK z (s0.getD z 0) (Data.ends.getD 0 0))=true := by decide +kernel
theorem start48part24 : rangeCheck 24 8 (fun z=>StartOK z (s0.getD z 0) (Data.ends.getD 0 0))=true := by decide +kernel
theorem start48part32 : rangeCheck 32 8 (fun z=>StartOK z (s0.getD z 0) (Data.ends.getD 0 0))=true := by decide +kernel
theorem start48part40 : rangeCheck 40 8 (fun z=>StartOK z (s0.getD z 0) (Data.ends.getD 0 0))=true := by decide +kernel
theorem start48part48 : rangeCheck 48 1 (fun z=>StartOK z (s0.getD z 0) (Data.ends.getD 0 0))=true := by decide +kernel
theorem start48 : rangeCheck 0 49 (fun z=>StartOK z (s0.getD z 0) (Data.ends.getD 0 0))=true := (concatenate 0 32 17 (concatenate 0 16 16 (concatenate 0 8 8 start48part0 start48part8) (concatenate 16 8 8 start48part16 start48part24)) (concatenate 32 16 1 (concatenate 32 8 8 start48part32 start48part40) start48part48))
theorem rr48part0 : rangeCheck 0 3 (fun z=>rootRowOK z Data.a s10 sums48)=true := by decide +kernel
theorem rr48part3 : rangeCheck 3 3 (fun z=>rootRowOK z Data.a s10 sums48)=true := by decide +kernel
theorem rr48part6 : rangeCheck 6 3 (fun z=>rootRowOK z Data.a s10 sums48)=true := by decide +kernel
theorem rr48part9 : rangeCheck 9 3 (fun z=>rootRowOK z Data.a s10 sums48)=true := by decide +kernel
theorem rr48part12 : rangeCheck 12 3 (fun z=>rootRowOK z Data.a s10 sums48)=true := by decide +kernel
theorem rr48part15 : rangeCheck 15 3 (fun z=>rootRowOK z Data.a s10 sums48)=true := by decide +kernel
theorem rr48part18 : rangeCheck 18 3 (fun z=>rootRowOK z Data.a s10 sums48)=true := by decide +kernel
theorem rr48part21 : rangeCheck 21 3 (fun z=>rootRowOK z Data.a s10 sums48)=true := by decide +kernel
theorem rr48part24 : rangeCheck 24 3 (fun z=>rootRowOK z Data.a s10 sums48)=true := by decide +kernel
theorem rr48part27 : rangeCheck 27 3 (fun z=>rootRowOK z Data.a s10 sums48)=true := by decide +kernel
theorem rr48part30 : rangeCheck 30 3 (fun z=>rootRowOK z Data.a s10 sums48)=true := by decide +kernel
theorem rr48part33 : rangeCheck 33 3 (fun z=>rootRowOK z Data.a s10 sums48)=true := by decide +kernel
theorem rr48part36 : rangeCheck 36 3 (fun z=>rootRowOK z Data.a s10 sums48)=true := by decide +kernel
theorem rr48part39 : rangeCheck 39 3 (fun z=>rootRowOK z Data.a s10 sums48)=true := by decide +kernel
theorem rr48part42 : rangeCheck 42 3 (fun z=>rootRowOK z Data.a s10 sums48)=true := by decide +kernel
theorem rr48part45 : rangeCheck 45 3 (fun z=>rootRowOK z Data.a s10 sums48)=true := by decide +kernel
theorem rr48part48 : rangeCheck 48 1 (fun z=>rootRowOK z Data.a s10 sums48)=true := by decide +kernel
theorem rr48 : rangeCheck 0 49 (fun z=>rootRowOK z Data.a s10 sums48)=true := (concatenate 0 48 1 (concatenate 0 24 24 (concatenate 0 12 12 (concatenate 0 6 6 (concatenate 0 3 3 rr48part0 rr48part3) (concatenate 6 3 3 rr48part6 rr48part9)) (concatenate 12 6 6 (concatenate 12 3 3 rr48part12 rr48part15) (concatenate 18 3 3 rr48part18 rr48part21))) (concatenate 24 12 12 (concatenate 24 6 6 (concatenate 24 3 3 rr48part24 rr48part27) (concatenate 30 3 3 rr48part30 rr48part33)) (concatenate 36 6 6 (concatenate 36 3 3 rr48part36 rr48part39) (concatenate 42 3 3 rr48part42 rr48part45)))) rr48part48)
theorem root48 : rootRaw 48 Data.p Data.a s10=77879699012798269340534781479159297472 := by
  rw [root_rows 48 Data.p Data.a s10 sums48 (fun z hz=>checked_range rr48 (by omega) (by omega))]
  decide +kernel
theorem replay_48 : inside 48=77879699012798269340534781479159297472 := by
  have ok:=setup48.down (by decide : 48≤48)
  let p:=bins 16 48
  let k:=kernels p 48
  have hp : WeightsCorrect 48 p Data.p:=fun z hz j _=>weights_full Data.p ok.weights z hz j
  have hk:=kernel_correct (by decide : 48≤113) Data.p Data.rows Data.cols ok.weights ok.kernel
  have h0:=start_correct 48 s0 (Data.ends.getD 0 0) ok.term (fun z hz=>checked_range start48 (by omega) (by omega))
  have run1:=mat_step (by decide : 48≤113) p k Data.p s0 d1 t1 s1 Data.cols hp hk h1
  have run2:=mat_step (by decide : 48≤113) p k Data.p s1 d2 t2 s2 Data.cols hp hk h2
  have run3:=mat_step (by decide : 48≤113) p k Data.p s2 d3 t3 s3 Data.cols hp hk h3
  have run4:=mat_step (by decide : 48≤113) p k Data.p s3 d4 t4 s4 Data.cols hp hk h4
  have run5:=mat_step (by decide : 48≤113) p k Data.p s4 d5 t5 s5 Data.cols hp hk h5
  have run6:=mat_step (by decide : 48≤113) p k Data.p s5 d6 t6 s6 Data.cols hp hk h6
  have run7:=mat_step (by decide : 48≤113) p k Data.p s6 d7 t7 s7 Data.cols hp hk h7
  have run8:=mat_step (by decide : 48≤113) p k Data.p s7 d8 t8 s8 Data.cols hp hk h8
  have run9:=mat_step (by decide : 48≤113) p k Data.p s8 d9 t9 s9 Data.cols hp hk h9
  have run10:=mat_step (by decide : 48≤113) p k Data.p s9 d10 t10 s10 Data.cols hp hk h10
  change initial 48 p (bins 4 48) (iterate 48 p k 10 (termRows (bins 8 48) 48))=_
  change termRows (bins 8 48) 48=matrix 48 s0 at h0
  rw [h0]
  simp only [iterate]
  rw [run1, run2, run3, run4, run5, run6, run7, run8, run9, run10]
  exact (root_correct Data.p Data.a s10 ok.weights ok.initial).trans root48
end ShrincsGolfCandidate.Sparse2928.Numeric
#print axioms ShrincsGolfCandidate.Sparse2928.Numeric.replay_48

namespace ShrincsGolfCandidate.Sparse2928.Numeric
open Lane Q049R10S
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 1500000
def sums49 : Vec := #[0x0, 0x2ba52789709b4329777e34afdfb0e40000000000000000000000000000000000000000000000000000000, 0x3422aadc46b3739c49e6a690ca724d040000000000000000000000000000000000000000000000000000000, 0x15021209128c2efbfe9d95ce22aded559c000000000000000000000000000000000000000000000000000000, 0x43996830351a421123eeca5ec2062c8fe8000000000000000000000000000000000000000000000000000000, 0x9f5a169a0732f5d1cf9319ab262384711d800000000000000000000000000000000000000000000000000000, 0x139a9620ef01cb46a72b9bdb06eca653ec8200000000000000000000000000000000000000000000000000000, 0x22449a77475e4610761801514bbc245a8b2880000000000000000000000000000000000000000000000000000, 0x370d0d304879520b40c381b9d97b4d82a5f470000000000000000000000000000000000000000000000000000, 0x53044c967ea1d8a1658b88f47afd0cb3e9b3dc000000000000000000000000000000000000000000000000000, 0x772d688a0007fa0f6e3493c7cfaabe7203f2b1000000000000000000000000000000000000000000000000000, 0xa47b5411463e192378524d00496af0d4c3d39a000000000000000000000000000000000000000000000000000, 0xdbcf38d43e9f20f0cc8703cbe6d55390d5f42a800000000000000000000000000000000000000000000000000, 0x11df79f59433167a762b14d9c45834b2f49f723b00000000000000000000000000000000000000000000000000, 0x16bb02f043ebd414c1eab5a2a592bc1137488cd240000000000000000000000000000000000000000000000000, 0x1c5a1d85f24c707cc961a82ab27b6441034fd24a70000000000000000000000000000000000000000000000000, 0x22c634c2bbe6c7dff2bb0b3afdc878ce52bf84b47d000000000000000000000000000000000000000000000000, 0x2a079b393bbc6182196c33d11be2b495076cf85ffa000000000000000000000000000000000000000000000000, 0x32259b1e7b66eace30f0529ffec1f359c50e156c0bf00000000000000000000000000000000000000000000000, 0x3b268cd3a8fcf871bea00cf64950a7f335a87503d11c0000000000000000000000000000000000000000000000, 0x450ff6d3bb4c8ffc6a946a46665d1582e5aca2a4679c0000000000000000000000000000000000000000000000, 0x4fe6baa4e24cb5f31af9fdc56ecdf9973b12fee362a68000000000000000000000000000000000000000000000, 0x5baf5258c32a986f87e435aa43a0a7b1050b44a56078e000000000000000000000000000000000000000000000, 0x686e2127ad0d824b7aad2355fabecf892fac8094d4463400000000000000000000000000000000000000000000, 0x7627d7caae707c1b498ca9a836525e04fa11bb341278c200000000000000000000000000000000000000000000, 0x84e1ea97c0e830a64921332c61209c9e795e213543db4280000000000000000000000000000000000000000000, 0x94a3146432da24c246aee3bb30c55fdc9220eb18db242c20000000000000000000000000000000000000000000, 0xa573de466cecdec162b836419ae938142d66196120713fc0000000000000000000000000000000000000000000, 0xb75f21eea5a7a70c423387ff9a3a46e3695a98c43415bb1c000000000000000000000000000000000000000000, 0xca727ad9f2871ac9031318afa9259c5bef695e673f66a7cfc00000000000000000000000000000000000000000, 0xdebe9a5ebf95ebb5f548dd7fdec3a1cba11f1d14a277d40eb00000000000000000000000000000000000000000, 0xf4577394dc4165cd48c8a496a07121e84baff8fb457e9a3ce80000000000000000000000000000000000000000, 0x10b5436520c4991f16ff06182ab20642956c30a385221a837cd0000000000000000000000000000000000000000, 0x123cf13a44ea40bc522cd36b16fe54ef42d0422b3dc22f4d4a38000000000000000000000000000000000000000, 0x13de4ca071b105fa5cc4dec45ac3a1eab7f79aa6485a723f1704000000000000000000000000000000000000000, 0x159b3fba47628dce6adbedabf0a0a821e6380304d63bd60c9703000000000000000000000000000000000000000, 0x1775c54e08a5d7f1d5fcbc230bceadadd7205e92bac8791fe00ea00000000000000000000000000000000000000, 0x196fd8cdbaf4cd1d3cfa72eff4517f420c4c8cc40914b521eb6e040000000000000000000000000000000000000, 0x1b8b64c3c2661fd42858ff519a731591cf43bf37d34a8ca643a1f30000000000000000000000000000000000000, 0x1dca3083fd8a211b166a5987bec018a928c5a189665777dda362910000000000000000000000000000000000000, 0x202dce0bb2a4f87021c0ec6c685160a926341adbc016a0dfb02615a000000000000000000000000000000000000, 0x22b788f49e02cf50af514a5e5322e6973b0b6807ac4f73eec1d7f39400000000000000000000000000000000000, 0x2568574acf09d0d8e308db9e7660ef81757e48e4099c42caf85186c600000000000000000000000000000000000, 0x2840ccf46fa89d46db0cb1d824b351e84be83b99ba8b28907177c8c900000000000000000000000000000000000, 0x2b411231636f614a3ad63bc5df4664cf95b26f84b8024b147f429cff50000000000000000000000000000000000, 0x2e68dd8a78545254287ba2f1e262cce150dfd2bb7107493e55be405b50000000000000000000000000000000000, 0x31b77158307bd5f0264f26e2ebf0fed636c66388addbc9007325b0cf50000000000000000000000000000000000, 0x352b9cdb292d2d03b3b6f1fd233c6482759515e5713fb51226e424df3a000000000000000000000000000000000, 0x38c3c0b675be087a565fd7e6773e738f7f1b855f20c2f0867ea91b03bd300000000000000000000000000000000, 0x3c7dd678edf19bf446ab89cfad7c13f6fe2a3fe7af32cef0fba167b9c7880000000000000000000000000000000]
theorem start49part0 : rangeCheck 0 8 (fun z=>StartOK z (s0.getD z 0) (Data.ends.getD 0 0))=true := by decide +kernel
theorem start49part8 : rangeCheck 8 8 (fun z=>StartOK z (s0.getD z 0) (Data.ends.getD 0 0))=true := by decide +kernel
theorem start49part16 : rangeCheck 16 8 (fun z=>StartOK z (s0.getD z 0) (Data.ends.getD 0 0))=true := by decide +kernel
theorem start49part24 : rangeCheck 24 8 (fun z=>StartOK z (s0.getD z 0) (Data.ends.getD 0 0))=true := by decide +kernel
theorem start49part32 : rangeCheck 32 8 (fun z=>StartOK z (s0.getD z 0) (Data.ends.getD 0 0))=true := by decide +kernel
theorem start49part40 : rangeCheck 40 8 (fun z=>StartOK z (s0.getD z 0) (Data.ends.getD 0 0))=true := by decide +kernel
theorem start49part48 : rangeCheck 48 2 (fun z=>StartOK z (s0.getD z 0) (Data.ends.getD 0 0))=true := by decide +kernel
theorem start49 : rangeCheck 0 50 (fun z=>StartOK z (s0.getD z 0) (Data.ends.getD 0 0))=true := (concatenate 0 32 18 (concatenate 0 16 16 (concatenate 0 8 8 start49part0 start49part8) (concatenate 16 8 8 start49part16 start49part24)) (concatenate 32 16 2 (concatenate 32 8 8 start49part32 start49part40) start49part48))
theorem rr49part0 : rangeCheck 0 3 (fun z=>rootRowOK z Data.a s10 sums49)=true := by decide +kernel
theorem rr49part3 : rangeCheck 3 3 (fun z=>rootRowOK z Data.a s10 sums49)=true := by decide +kernel
theorem rr49part6 : rangeCheck 6 3 (fun z=>rootRowOK z Data.a s10 sums49)=true := by decide +kernel
theorem rr49part9 : rangeCheck 9 3 (fun z=>rootRowOK z Data.a s10 sums49)=true := by decide +kernel
theorem rr49part12 : rangeCheck 12 3 (fun z=>rootRowOK z Data.a s10 sums49)=true := by decide +kernel
theorem rr49part15 : rangeCheck 15 3 (fun z=>rootRowOK z Data.a s10 sums49)=true := by decide +kernel
theorem rr49part18 : rangeCheck 18 3 (fun z=>rootRowOK z Data.a s10 sums49)=true := by decide +kernel
theorem rr49part21 : rangeCheck 21 3 (fun z=>rootRowOK z Data.a s10 sums49)=true := by decide +kernel
theorem rr49part24 : rangeCheck 24 3 (fun z=>rootRowOK z Data.a s10 sums49)=true := by decide +kernel
theorem rr49part27 : rangeCheck 27 3 (fun z=>rootRowOK z Data.a s10 sums49)=true := by decide +kernel
theorem rr49part30 : rangeCheck 30 3 (fun z=>rootRowOK z Data.a s10 sums49)=true := by decide +kernel
theorem rr49part33 : rangeCheck 33 3 (fun z=>rootRowOK z Data.a s10 sums49)=true := by decide +kernel
theorem rr49part36 : rangeCheck 36 3 (fun z=>rootRowOK z Data.a s10 sums49)=true := by decide +kernel
theorem rr49part39 : rangeCheck 39 3 (fun z=>rootRowOK z Data.a s10 sums49)=true := by decide +kernel
theorem rr49part42 : rangeCheck 42 3 (fun z=>rootRowOK z Data.a s10 sums49)=true := by decide +kernel
theorem rr49part45 : rangeCheck 45 3 (fun z=>rootRowOK z Data.a s10 sums49)=true := by decide +kernel
theorem rr49part48 : rangeCheck 48 2 (fun z=>rootRowOK z Data.a s10 sums49)=true := by decide +kernel
theorem rr49 : rangeCheck 0 50 (fun z=>rootRowOK z Data.a s10 sums49)=true := (concatenate 0 48 2 (concatenate 0 24 24 (concatenate 0 12 12 (concatenate 0 6 6 (concatenate 0 3 3 rr49part0 rr49part3) (concatenate 6 3 3 rr49part6 rr49part9)) (concatenate 12 6 6 (concatenate 12 3 3 rr49part12 rr49part15) (concatenate 18 3 3 rr49part18 rr49part21))) (concatenate 24 12 12 (concatenate 24 6 6 (concatenate 24 3 3 rr49part24 rr49part27) (concatenate 30 3 3 rr49part30 rr49part33)) (concatenate 36 6 6 (concatenate 36 3 3 rr49part36 rr49part39) (concatenate 42 3 3 rr49part42 rr49part45)))) rr49part48)
theorem root49 : rootRaw 49 Data.p Data.a s10=97938018975594367612403614003125874740 := by
  rw [root_rows 49 Data.p Data.a s10 sums49 (fun z hz=>checked_range rr49 (by omega) (by omega))]
  decide +kernel
theorem replay_49 : inside 49=97938018975594367612403614003125874740 := by
  have ok:=setup60.down (by decide : 49≤60)
  let p:=bins 16 49
  let k:=kernels p 49
  have hp : WeightsCorrect 49 p Data.p:=fun z hz j _=>weights_full Data.p ok.weights z hz j
  have hk:=kernel_correct (by decide : 49≤113) Data.p Data.rows Data.cols ok.weights ok.kernel
  have h0:=start_correct 49 s0 (Data.ends.getD 0 0) ok.term (fun z hz=>checked_range start49 (by omega) (by omega))
  have run1:=mat_step (by decide : 49≤113) p k Data.p s0 d1 t1 s1 Data.cols hp hk h1
  have run2:=mat_step (by decide : 49≤113) p k Data.p s1 d2 t2 s2 Data.cols hp hk h2
  have run3:=mat_step (by decide : 49≤113) p k Data.p s2 d3 t3 s3 Data.cols hp hk h3
  have run4:=mat_step (by decide : 49≤113) p k Data.p s3 d4 t4 s4 Data.cols hp hk h4
  have run5:=mat_step (by decide : 49≤113) p k Data.p s4 d5 t5 s5 Data.cols hp hk h5
  have run6:=mat_step (by decide : 49≤113) p k Data.p s5 d6 t6 s6 Data.cols hp hk h6
  have run7:=mat_step (by decide : 49≤113) p k Data.p s6 d7 t7 s7 Data.cols hp hk h7
  have run8:=mat_step (by decide : 49≤113) p k Data.p s7 d8 t8 s8 Data.cols hp hk h8
  have run9:=mat_step (by decide : 49≤113) p k Data.p s8 d9 t9 s9 Data.cols hp hk h9
  have run10:=mat_step (by decide : 49≤113) p k Data.p s9 d10 t10 s10 Data.cols hp hk h10
  change initial 49 p (bins 4 49) (iterate 49 p k 10 (termRows (bins 8 49) 49))=_
  change termRows (bins 8 49) 49=matrix 49 s0 at h0
  rw [h0]
  simp only [iterate]
  rw [run1, run2, run3, run4, run5, run6, run7, run8, run9, run10]
  exact (root_correct Data.p Data.a s10 ok.weights ok.initial).trans root49
end ShrincsGolfCandidate.Sparse2928.Numeric
#print axioms ShrincsGolfCandidate.Sparse2928.Numeric.replay_49

namespace ShrincsGolfCandidate.Sparse2928.Numeric
open Lane Q050R10S
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 1500000
def sums50 : Vec := #[0x0, 0x33bc63f267b1ab083ec0fd61cf1bc80000000000000000000000000000000000000000000000000000000, 0x3d95678f082527b8b377d1e5d9d08de90000000000000000000000000000000000000000000000000000000, 0x18ced15b482866e755453613a348f6b4a0000000000000000000000000000000000000000000000000000000, 0x4fd047032c4465489f1d06eabc0c94d870000000000000000000000000000000000000000000000000000000, 0xbc1fead902f59c959034c526febd8b5463800000000000000000000000000000000000000000000000000000, 0x17244a4aba6b6c5e6d3acb296e1f457518a200000000000000000000000000000000000000000000000000000, 0x2873368df7ebb8ccb881a1e8ee18696c872400000000000000000000000000000000000000000000000000000, 0x40fad4f6ff8c1807b60c1d8792060296b9e830000000000000000000000000000000000000000000000000000, 0x61fca6101fd4210da05b2873aaab550e71bf18000000000000000000000000000000000000000000000000000, 0x8caa890c28becd8fe17581737d915b4db4b42c000000000000000000000000000000000000000000000000000, 0xc2236ed2585a544740a9d06d1faa257858b2d6400000000000000000000000000000000000000000000000000, 0x103716228f83e8b73801fe02bb90b81da36e42f800000000000000000000000000000000000000000000000000, 0x151888a1c0d128aaebb50a9dac2c0d45bbed358200000000000000000000000000000000000000000000000000, 0x1ad46dece957addf087cc433443cc79fa014e74430000000000000000000000000000000000000000000000000, 0x217745b3406fbe5bb051f1e8c8e3cd74bd46319700000000000000000000000000000000000000000000000000, 0x290c3890585dc82095128e39b2ea651f28119e898d000000000000000000000000000000000000000000000000, 0x319d259507a32f8facb0bb81fd5620d9dd314ca6cc000000000000000000000000000000000000000000000000, 0x3b32b53b9e443ec9263bb7be69625ea8706fe415d3500000000000000000000000000000000000000000000000, 0x45d473f373da8a5ed6dd1600c2685086b089d3efa5dc0000000000000000000000000000000000000000000000, 0x5188f7c5df6fb0a6732f2bec130a05178b70e3ab806a0000000000000000000000000000000000000000000000, 0x5e56155f893ef66e74c9a0eab82f8519bd320ca296e00000000000000000000000000000000000000000000000, 0x6c4128b0cdf8be457e6e6f73ac617e471436acf1b3cd8000000000000000000000000000000000000000000000, 0x7b4f742b35a757b962b6ddbb824d9b9332abf17ad2241c00000000000000000000000000000000000000000000, 0x8b8697613a28c7ef5e52144170ddefdd18a115f0077b8c00000000000000000000000000000000000000000000, 0x9ced1ab284ecbc796a92fa08ec4f8623eae7607401123d40000000000000000000000000000000000000000000, 0xaf8b0a23b5342fe7a46c492cd79104b4e5eb5af615b035b0000000000000000000000000000000000000000000, 0xc36a960cc179d036f90302c80840e6776981cb66c543f080000000000000000000000000000000000000000000, 0xd898ad76fb4aa25f14f122e29a72f468e1fb41bb95f9306e000000000000000000000000000000000000000000, 0xef258449d7f1ed014c021963ebd5c56c60cd22945dbe1fb9c00000000000000000000000000000000000000000, 0x10724f7127b39468c707846f3014008128528d9355407299d900000000000000000000000000000000000000000, 0x120aebf6202580fdae66d19f4fc2b5af5be1c965e9b22a1d9cc0000000000000000000000000000000000000000, 0x13bde6e5a69a503fec6a3f4b2ecb35265162889114c4c8f94da0000000000000000000000000000000000000000, 0x158d326c538cd24f7804659763e1463b96ab9f65fbdae6397cdc000000000000000000000000000000000000000, 0x177af1494cbdcf0b89f5ce7225b19cb16200ec1a8b723e8be0a6000000000000000000000000000000000000000, 0x19896a482b92caacdd056e7e137563f7f295a880cb4e2f642769000000000000000000000000000000000000000, 0x1bbaf8323b03dfe1f1c3dc0fc585208a5a6f972ce5132c767f31e00000000000000000000000000000000000000, 0x1e11f6ed7e1fb78418d818aa8b1cf14de2a283b50dd53acf1ae5880000000000000000000000000000000000000, 0x2090aeb2224d39e2435056aa862dbbbe6dfe155ef7ecb7f4791afc0000000000000000000000000000000000000, 0x23393e5f06f45a0503f1d18750452b89b15b646ccf94da5cfe278e8000000000000000000000000000000000000, 0x260d860262f14b1187b9dd24a8736a6d634ac3d5cca46114253217d000000000000000000000000000000000000, 0x290f12a4a84e792d41d3540488c6085d789fb9ba16e2faf176df8c6400000000000000000000000000000000000, 0x2c3f0c4b9029f495070fc37360fcd93fe6c2053a5457baf59c9b5ea000000000000000000000000000000000000, 0x2f9e2704de2ba9fe844e84f0bd842e78bfda6e6fbe3795332d3c095bc0000000000000000000000000000000000, 0x332c9797d8df3761a23c07d0d069fd9aa94c2c1387b4d44bdf517111f0000000000000000000000000000000000, 0x36ea0c45e7eadafb856c42907d75e74a6731f3184e7fbb46915f730c84000000000000000000000000000000000, 0x3ad5a9ca6be145a57466fe69a04188c01cf1894b7321fd1f2f25aaa98a000000000000000000000000000000000, 0x3eee0c9378fe1feb543426c022e9f6bb93a9399de2babaa168a6491118800000000000000000000000000000000, 0x43314dfbc998bc7ea6ec02e7ab8a12d8e957b745898ff643177abee220600000000000000000000000000000000, 0x479d0d245dd43f4ecbdd2205ce47ef22a51b40a8320f8433603db9f3f3ac0000000000000000000000000000000, 0x4c2e7aeb62768e5b3979a37304c555a380135de02ae235d9b8598163726e0000000000000000000000000000000]
theorem start50part0 : rangeCheck 0 8 (fun z=>StartOK z (s0.getD z 0) (Data.ends.getD 0 0))=true := by decide +kernel
theorem start50part8 : rangeCheck 8 8 (fun z=>StartOK z (s0.getD z 0) (Data.ends.getD 0 0))=true := by decide +kernel
theorem start50part16 : rangeCheck 16 8 (fun z=>StartOK z (s0.getD z 0) (Data.ends.getD 0 0))=true := by decide +kernel
theorem start50part24 : rangeCheck 24 8 (fun z=>StartOK z (s0.getD z 0) (Data.ends.getD 0 0))=true := by decide +kernel
theorem start50part32 : rangeCheck 32 8 (fun z=>StartOK z (s0.getD z 0) (Data.ends.getD 0 0))=true := by decide +kernel
theorem start50part40 : rangeCheck 40 8 (fun z=>StartOK z (s0.getD z 0) (Data.ends.getD 0 0))=true := by decide +kernel
theorem start50part48 : rangeCheck 48 3 (fun z=>StartOK z (s0.getD z 0) (Data.ends.getD 0 0))=true := by decide +kernel
theorem start50 : rangeCheck 0 51 (fun z=>StartOK z (s0.getD z 0) (Data.ends.getD 0 0))=true := (concatenate 0 32 19 (concatenate 0 16 16 (concatenate 0 8 8 start50part0 start50part8) (concatenate 16 8 8 start50part16 start50part24)) (concatenate 32 16 3 (concatenate 32 8 8 start50part32 start50part40) start50part48))
theorem rr50part0 : rangeCheck 0 3 (fun z=>rootRowOK z Data.a s10 sums50)=true := by decide +kernel
theorem rr50part3 : rangeCheck 3 3 (fun z=>rootRowOK z Data.a s10 sums50)=true := by decide +kernel
theorem rr50part6 : rangeCheck 6 3 (fun z=>rootRowOK z Data.a s10 sums50)=true := by decide +kernel
theorem rr50part9 : rangeCheck 9 3 (fun z=>rootRowOK z Data.a s10 sums50)=true := by decide +kernel
theorem rr50part12 : rangeCheck 12 3 (fun z=>rootRowOK z Data.a s10 sums50)=true := by decide +kernel
theorem rr50part15 : rangeCheck 15 3 (fun z=>rootRowOK z Data.a s10 sums50)=true := by decide +kernel
theorem rr50part18 : rangeCheck 18 3 (fun z=>rootRowOK z Data.a s10 sums50)=true := by decide +kernel
theorem rr50part21 : rangeCheck 21 3 (fun z=>rootRowOK z Data.a s10 sums50)=true := by decide +kernel
theorem rr50part24 : rangeCheck 24 3 (fun z=>rootRowOK z Data.a s10 sums50)=true := by decide +kernel
theorem rr50part27 : rangeCheck 27 3 (fun z=>rootRowOK z Data.a s10 sums50)=true := by decide +kernel
theorem rr50part30 : rangeCheck 30 3 (fun z=>rootRowOK z Data.a s10 sums50)=true := by decide +kernel
theorem rr50part33 : rangeCheck 33 3 (fun z=>rootRowOK z Data.a s10 sums50)=true := by decide +kernel
theorem rr50part36 : rangeCheck 36 3 (fun z=>rootRowOK z Data.a s10 sums50)=true := by decide +kernel
theorem rr50part39 : rangeCheck 39 3 (fun z=>rootRowOK z Data.a s10 sums50)=true := by decide +kernel
theorem rr50part42 : rangeCheck 42 3 (fun z=>rootRowOK z Data.a s10 sums50)=true := by decide +kernel
theorem rr50part45 : rangeCheck 45 3 (fun z=>rootRowOK z Data.a s10 sums50)=true := by decide +kernel
theorem rr50part48 : rangeCheck 48 3 (fun z=>rootRowOK z Data.a s10 sums50)=true := by decide +kernel
theorem rr50 : rangeCheck 0 51 (fun z=>rootRowOK z Data.a s10 sums50)=true := (concatenate 0 48 3 (concatenate 0 24 24 (concatenate 0 12 12 (concatenate 0 6 6 (concatenate 0 3 3 rr50part0 rr50part3) (concatenate 6 3 3 rr50part6 rr50part9)) (concatenate 12 6 6 (concatenate 12 3 3 rr50part12 rr50part15) (concatenate 18 3 3 rr50part18 rr50part21))) (concatenate 24 12 12 (concatenate 24 6 6 (concatenate 24 3 3 rr50part24 rr50part27) (concatenate 30 3 3 rr50part30 rr50part33)) (concatenate 36 6 6 (concatenate 36 3 3 rr50part36 rr50part39) (concatenate 42 3 3 rr50part42 rr50part45)))) rr50part48)
theorem root50 : rootRaw 50 Data.p Data.a s10=122709607137799305257438905729378414897 := by
  rw [root_rows 50 Data.p Data.a s10 sums50 (fun z hz=>checked_range rr50 (by omega) (by omega))]
  decide +kernel
theorem replay_50 : inside 50=122709607137799305257438905729378414897 := by
  have ok:=setup60.down (by decide : 50≤60)
  let p:=bins 16 50
  let k:=kernels p 50
  have hp : WeightsCorrect 50 p Data.p:=fun z hz j _=>weights_full Data.p ok.weights z hz j
  have hk:=kernel_correct (by decide : 50≤113) Data.p Data.rows Data.cols ok.weights ok.kernel
  have h0:=start_correct 50 s0 (Data.ends.getD 0 0) ok.term (fun z hz=>checked_range start50 (by omega) (by omega))
  have run1:=mat_step (by decide : 50≤113) p k Data.p s0 d1 t1 s1 Data.cols hp hk h1
  have run2:=mat_step (by decide : 50≤113) p k Data.p s1 d2 t2 s2 Data.cols hp hk h2
  have run3:=mat_step (by decide : 50≤113) p k Data.p s2 d3 t3 s3 Data.cols hp hk h3
  have run4:=mat_step (by decide : 50≤113) p k Data.p s3 d4 t4 s4 Data.cols hp hk h4
  have run5:=mat_step (by decide : 50≤113) p k Data.p s4 d5 t5 s5 Data.cols hp hk h5
  have run6:=mat_step (by decide : 50≤113) p k Data.p s5 d6 t6 s6 Data.cols hp hk h6
  have run7:=mat_step (by decide : 50≤113) p k Data.p s6 d7 t7 s7 Data.cols hp hk h7
  have run8:=mat_step (by decide : 50≤113) p k Data.p s7 d8 t8 s8 Data.cols hp hk h8
  have run9:=mat_step (by decide : 50≤113) p k Data.p s8 d9 t9 s9 Data.cols hp hk h9
  have run10:=mat_step (by decide : 50≤113) p k Data.p s9 d10 t10 s10 Data.cols hp hk h10
  change initial 50 p (bins 4 50) (iterate 50 p k 10 (termRows (bins 8 50) 50))=_
  change termRows (bins 8 50) 50=matrix 50 s0 at h0
  rw [h0]
  simp only [iterate]
  rw [run1, run2, run3, run4, run5, run6, run7, run8, run9, run10]
  exact (root_correct Data.p Data.a s10 ok.weights ok.initial).trans root50
end ShrincsGolfCandidate.Sparse2928.Numeric
#print axioms ShrincsGolfCandidate.Sparse2928.Numeric.replay_50

namespace ShrincsGolfCandidate.Sparse2928.Numeric
open Lane Q051R10S
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 1500000
def sums51 : Vec := #[0x0, 0x3d2afee0f0701661fa94d78d024f080000000000000000000000000000000000000000000000000000000, 0x48909d7e422bbf4912e59b4a8628619f0000000000000000000000000000000000000000000000000000000, 0x1d391c31c7dbd8c6b33dd2e3cf3affd91c000000000000000000000000000000000000000000000000000000, 0x5e0110f4477e751c4c335eb9af077cc45d000000000000000000000000000000000000000000000000000000, 0xdd8cb3cd32b01fe58c1166605c2a5ed1f4800000000000000000000000000000000000000000000000000000, 0x1b405c93d5fd7f68c6bda81583ea255a8bfc00000000000000000000000000000000000000000000000000000, 0x2fa17da2b71f47b1737094b61492247f67c140000000000000000000000000000000000000000000000000000, 0x4c8320c2e00f75901afd41823e0751332a1770000000000000000000000000000000000000000000000000000, 0x735fd88bdf2735237a1381deb4d9bcf8207a58000000000000000000000000000000000000000000000000000, 0xa59fe6479ac61e0322fa8e4a0444350091a775000000000000000000000000000000000000000000000000000, 0xe4955a8662992236f7ea9a171dcf86a2649383800000000000000000000000000000000000000000000000000, 0x13179c61faf701e933041cc3af6a0b49449107cf00000000000000000000000000000000000000000000000000, 0x18d6d10d2973863a15007ad3069523e27cbe077d00000000000000000000000000000000000000000000000000, 0x1f975212aa78b34c5391448d8fbf31b9d2aa31be20000000000000000000000000000000000000000000000000, 0x2767e16d7a89684a21a6e88a32b79e060635a2b718000000000000000000000000000000000000000000000000, 0x3055aeecf3c3a9ea4854eb1f06b2c9c4c6c2542eb6000000000000000000000000000000000000000000000000, 0x3a6c68152f66d821467db28c7ef2a9ce7e53b81bff800000000000000000000000000000000000000000000000, 0x45b64e5ebc2bbd684353f1f1d1c10edfadfad8ba32f00000000000000000000000000000000000000000000000, 0x523c56676d0a5304be372c72920838f4c5154edf58680000000000000000000000000000000000000000000000, 0x6006543951dd206cdd4ebb34e26b49b66106d0b6b61e0000000000000000000000000000000000000000000000, 0x6f1b39ba1326428e1257ab6e229d8e1afe8769f8f2758000000000000000000000000000000000000000000000, 0x7f816c38ddc2765243bde26d1e17876e797e4b25972bd000000000000000000000000000000000000000000000, 0x913f34af0c6aeef77bddf675aecfad55db983c2bdd494800000000000000000000000000000000000000000000, 0xa45b4ba019089b3611178709bde189589878ddcc5e1e6700000000000000000000000000000000000000000000, 0xb8dd7ddbfb01067299e8805c4ac2b89de2f072ec60aab880000000000000000000000000000000000000000000, 0xcecf633917bf2e48459cc2e9b39fde21aefc52875f2cb020000000000000000000000000000000000000000000, 0xe63d1c477f8bd8ee3adeadc0d37df4aaf2d7a3a2867880f4000000000000000000000000000000000000000000, 0xff3608aa12e8c982a17ba7c270412847140123f3ea78883f000000000000000000000000000000000000000000, 0x119cd65b6d7b44f465495ab6e9d340a4990cdc318526fb1bb400000000000000000000000000000000000000000, 0x1361ac49b1e74ff7a23aed05abfe1dc68930c3c143df811ddb00000000000000000000000000000000000000000, 0x1543a48a3e6a8c93fb8a70ec2fffaa056cc0373b9b84299b86c0000000000000000000000000000000000000000, 0x1744ca15c1110a9302ff36a9c7e4eeaf5e089a02b383889029c0000000000000000000000000000000000000000, 0x19676b8a0072d7c4e9adbcbaad76d366f160b7b35277393412b0000000000000000000000000000000000000000, 0x1bae1121a95eec35c5e606ae67d39e73745495b3666bb51d80a5000000000000000000000000000000000000000, 0x1e1b6df4d67d5243de13583da427a27f68f3fed850c94c3f4cf4400000000000000000000000000000000000000, 0x20b24d0c397c83cbb9495306e2fc91dc679fc0becc7660540149800000000000000000000000000000000000000, 0x23757b1d79a8d3547ce0af91ce0ea312adbacfc912cb6b6e6690280000000000000000000000000000000000000, 0x2667ae02b8405635ece0f429d8ba1c5940c777bcbbc236fd7caa060000000000000000000000000000000000000, 0x298b6b25230799f82b2f9818ffbc35a717a4f3971f27c550b151fcc000000000000000000000000000000000000, 0x2ce2ee214cc8a2e188f1f8e035e12c200dbe66fb01848449bdf321c000000000000000000000000000000000000, 0x307010e4175c558e8a650237f14733fb31a4a4d486d05a8c378819dc00000000000000000000000000000000000, 0x34343662a17e1cd2d73f0efd613f779f210cdd4c6484d098cbb6c6fb00000000000000000000000000000000000, 0x383038e29c4e9592e434fca7ca464b91533028fa9a1437240f9a15af80000000000000000000000000000000000, 0x3c645c8f469ffb83b28dd958a5c24ce29404bef08cb595f6db089f7a50000000000000000000000000000000000, 0x40d046d70d0e490899bf734a67fdc2bc63dc7ffcf0708be3d078a07014000000000000000000000000000000000, 0x4572facb5d43fdcaba34ecf27d31c93a44d2aefcab2ce3018fcc4bfe86000000000000000000000000000000000, 0x4a4ada7c0985a4f5326c7ff4f7d2fdacf3f43f52fd9600112708c8f808400000000000000000000000000000000, 0x4f55ad0d5c18ac0c62dc22aa810ddb3fe8ebc9734a5e2f5eb4760021ce400000000000000000000000000000000, 0x5490a9167e8b04acea126498cc92f98ee98dd49e8dadde355cedeaf0cf540000000000000000000000000000000, 0x59f882aef78773a025dbfd2dbd81ea80825de706e25d40b80e54f552ee2b0000000000000000000000000000000, 0x5f897c76a350f8ea97de3ea54132776ae367393c07a33090a733534f6f6d4000000000000000000000000000000]
theorem start51part0 : rangeCheck 0 8 (fun z=>StartOK z (s0.getD z 0) (Data.ends.getD 0 0))=true := by decide +kernel
theorem start51part8 : rangeCheck 8 8 (fun z=>StartOK z (s0.getD z 0) (Data.ends.getD 0 0))=true := by decide +kernel
theorem start51part16 : rangeCheck 16 8 (fun z=>StartOK z (s0.getD z 0) (Data.ends.getD 0 0))=true := by decide +kernel
theorem start51part24 : rangeCheck 24 8 (fun z=>StartOK z (s0.getD z 0) (Data.ends.getD 0 0))=true := by decide +kernel
theorem start51part32 : rangeCheck 32 8 (fun z=>StartOK z (s0.getD z 0) (Data.ends.getD 0 0))=true := by decide +kernel
theorem start51part40 : rangeCheck 40 8 (fun z=>StartOK z (s0.getD z 0) (Data.ends.getD 0 0))=true := by decide +kernel
theorem start51part48 : rangeCheck 48 4 (fun z=>StartOK z (s0.getD z 0) (Data.ends.getD 0 0))=true := by decide +kernel
theorem start51 : rangeCheck 0 52 (fun z=>StartOK z (s0.getD z 0) (Data.ends.getD 0 0))=true := (concatenate 0 32 20 (concatenate 0 16 16 (concatenate 0 8 8 start51part0 start51part8) (concatenate 16 8 8 start51part16 start51part24)) (concatenate 32 16 4 (concatenate 32 8 8 start51part32 start51part40) start51part48))
theorem rr51part0 : rangeCheck 0 3 (fun z=>rootRowOK z Data.a s10 sums51)=true := by decide +kernel
theorem rr51part3 : rangeCheck 3 3 (fun z=>rootRowOK z Data.a s10 sums51)=true := by decide +kernel
theorem rr51part6 : rangeCheck 6 3 (fun z=>rootRowOK z Data.a s10 sums51)=true := by decide +kernel
theorem rr51part9 : rangeCheck 9 3 (fun z=>rootRowOK z Data.a s10 sums51)=true := by decide +kernel
theorem rr51part12 : rangeCheck 12 3 (fun z=>rootRowOK z Data.a s10 sums51)=true := by decide +kernel
theorem rr51part15 : rangeCheck 15 3 (fun z=>rootRowOK z Data.a s10 sums51)=true := by decide +kernel
theorem rr51part18 : rangeCheck 18 3 (fun z=>rootRowOK z Data.a s10 sums51)=true := by decide +kernel
theorem rr51part21 : rangeCheck 21 3 (fun z=>rootRowOK z Data.a s10 sums51)=true := by decide +kernel
theorem rr51part24 : rangeCheck 24 3 (fun z=>rootRowOK z Data.a s10 sums51)=true := by decide +kernel
theorem rr51part27 : rangeCheck 27 3 (fun z=>rootRowOK z Data.a s10 sums51)=true := by decide +kernel
theorem rr51part30 : rangeCheck 30 3 (fun z=>rootRowOK z Data.a s10 sums51)=true := by decide +kernel
theorem rr51part33 : rangeCheck 33 3 (fun z=>rootRowOK z Data.a s10 sums51)=true := by decide +kernel
theorem rr51part36 : rangeCheck 36 3 (fun z=>rootRowOK z Data.a s10 sums51)=true := by decide +kernel
theorem rr51part39 : rangeCheck 39 3 (fun z=>rootRowOK z Data.a s10 sums51)=true := by decide +kernel
theorem rr51part42 : rangeCheck 42 3 (fun z=>rootRowOK z Data.a s10 sums51)=true := by decide +kernel
theorem rr51part45 : rangeCheck 45 3 (fun z=>rootRowOK z Data.a s10 sums51)=true := by decide +kernel
theorem rr51part48 : rangeCheck 48 3 (fun z=>rootRowOK z Data.a s10 sums51)=true := by decide +kernel
theorem rr51part51 : rangeCheck 51 1 (fun z=>rootRowOK z Data.a s10 sums51)=true := by decide +kernel
theorem rr51 : rangeCheck 0 52 (fun z=>rootRowOK z Data.a s10 sums51)=true := (concatenate 0 48 4 (concatenate 0 24 24 (concatenate 0 12 12 (concatenate 0 6 6 (concatenate 0 3 3 rr51part0 rr51part3) (concatenate 6 3 3 rr51part6 rr51part9)) (concatenate 12 6 6 (concatenate 12 3 3 rr51part12 rr51part15) (concatenate 18 3 3 rr51part18 rr51part21))) (concatenate 24 12 12 (concatenate 24 6 6 (concatenate 24 3 3 rr51part24 rr51part27) (concatenate 30 3 3 rr51part30 rr51part33)) (concatenate 36 6 6 (concatenate 36 3 3 rr51part36 rr51part39) (concatenate 42 3 3 rr51part42 rr51part45)))) (concatenate 48 3 1 rr51part48 rr51part51))
theorem root51 : rootRaw 51 Data.p Data.a s10=153200454026017134866503823712633384429 := by
  rw [root_rows 51 Data.p Data.a s10 sums51 (fun z hz=>checked_range rr51 (by omega) (by omega))]
  decide +kernel
theorem replay_51 : inside 51=153200454026017134866503823712633384429 := by
  have ok:=setup60.down (by decide : 51≤60)
  let p:=bins 16 51
  let k:=kernels p 51
  have hp : WeightsCorrect 51 p Data.p:=fun z hz j _=>weights_full Data.p ok.weights z hz j
  have hk:=kernel_correct (by decide : 51≤113) Data.p Data.rows Data.cols ok.weights ok.kernel
  have h0:=start_correct 51 s0 (Data.ends.getD 0 0) ok.term (fun z hz=>checked_range start51 (by omega) (by omega))
  have run1:=mat_step (by decide : 51≤113) p k Data.p s0 d1 t1 s1 Data.cols hp hk h1
  have run2:=mat_step (by decide : 51≤113) p k Data.p s1 d2 t2 s2 Data.cols hp hk h2
  have run3:=mat_step (by decide : 51≤113) p k Data.p s2 d3 t3 s3 Data.cols hp hk h3
  have run4:=mat_step (by decide : 51≤113) p k Data.p s3 d4 t4 s4 Data.cols hp hk h4
  have run5:=mat_step (by decide : 51≤113) p k Data.p s4 d5 t5 s5 Data.cols hp hk h5
  have run6:=mat_step (by decide : 51≤113) p k Data.p s5 d6 t6 s6 Data.cols hp hk h6
  have run7:=mat_step (by decide : 51≤113) p k Data.p s6 d7 t7 s7 Data.cols hp hk h7
  have run8:=mat_step (by decide : 51≤113) p k Data.p s7 d8 t8 s8 Data.cols hp hk h8
  have run9:=mat_step (by decide : 51≤113) p k Data.p s8 d9 t9 s9 Data.cols hp hk h9
  have run10:=mat_step (by decide : 51≤113) p k Data.p s9 d10 t10 s10 Data.cols hp hk h10
  change initial 51 p (bins 4 51) (iterate 51 p k 10 (termRows (bins 8 51) 51))=_
  change termRows (bins 8 51) 51=matrix 51 s0 at h0
  rw [h0]
  simp only [iterate]
  rw [run1, run2, run3, run4, run5, run6, run7, run8, run9, run10]
  exact (root_correct Data.p Data.a s10 ok.weights ok.initial).trans root51
end ShrincsGolfCandidate.Sparse2928.Numeric
#print axioms ShrincsGolfCandidate.Sparse2928.Numeric.replay_51
