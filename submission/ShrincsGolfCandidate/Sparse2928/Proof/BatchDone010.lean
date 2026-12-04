import ShrincsGolfCandidate.Sparse2928.Proof.BatchQ010
import ShrincsGolfCandidate.Sparse2928.Proof.NumericGlobal48
import ShrincsGolfCandidate.Sparse2928.Proof.NumericRootRows

set_option Elab.async false

namespace ShrincsGolfCandidate.Sparse2928.Numeric
open Lane Q040R10S
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 1500000
def sums40 : Vec := #[0x0, 0x845106555d2200ce314e310b202c40000000000000000000000000000000000000000000000000000000, 0xa441e5d632a7e21d2cd064d1dfe7bd30000000000000000000000000000000000000000000000000000000, 0x4266278625a6fef6c954170436bf00a5c000000000000000000000000000000000000000000000000000000, 0xd603fb931df3681b8eb955e6bb8e7ed37000000000000000000000000000000000000000000000000000000, 0x1f9131b3d8af8473053dc2de77ef9052ea000000000000000000000000000000000000000000000000000000, 0x3e2fc3bb686d41fd4ab92845fbcd7f2f61c00000000000000000000000000000000000000000000000000000, 0x6cc4ac5bbc27939b648ca7a4fee94c2130900000000000000000000000000000000000000000000000000000, 0xaecebcdee295737a8f8c60916c828244e6580000000000000000000000000000000000000000000000000000, 0x107ae7c4b6df6353f35939039e53b91c25b3cc000000000000000000000000000000000000000000000000000, 0x17a98015ac87651b6e6d5cc9f4c0d3073f323c000000000000000000000000000000000000000000000000000, 0x20a89b212ff0e056d16f4b4ec74e26bd46aa6f000000000000000000000000000000000000000000000000000, 0x2ba46bb13502d3d3b397ada43001194e75394a600000000000000000000000000000000000000000000000000, 0x38c54442770232212c9d64da34e862c2e497f9a00000000000000000000000000000000000000000000000000, 0x482f89b31db138444716f54a6154203dcae35d470000000000000000000000000000000000000000000000000, 0x5a03bc050c7e87deed1d7beb26cc84df891a550dc000000000000000000000000000000000000000000000000, 0x6e5e8f15a93e4bc53e3ebde407d6cb15cab197720000000000000000000000000000000000000000000000000, 0x855910baaa5eba8236b3a30259cada917bfb95724c00000000000000000000000000000000000000000000000, 0x9f08ddae4694c71c7a763b15ebe3b6f4a08a0d953100000000000000000000000000000000000000000000000, 0xbb806acf488b4c2dcdba123b43773c79c338014b1600000000000000000000000000000000000000000000000, 0xdacf6bc16cb11226ab478d0fafe21ff677cdbbe81c20000000000000000000000000000000000000000000000, 0xfd0362055eae7a835b7d5024cbfde9e00a2a99f221d8000000000000000000000000000000000000000000000, 0x122285f519991d5ee4ca398a4f9f8c27f0d92679c7ba9000000000000000000000000000000000000000000000, 0x14a4a02ca4ed20b57168589e95c09c2ba50df802b4f57400000000000000000000000000000000000000000000, 0x17574b2b4d15eceaacf802856964318ffd900d9f4ffcb600000000000000000000000000000000000000000000, 0x1a3b70c09853927cf888d986cec9c1764427efa7a27c0f00000000000000000000000000000000000000000000, 0x1d52377f44e2094a3f3d0d036e5da291c4b89813cf093610000000000000000000000000000000000000000000, 0x209d1ce4f5b557de37e1b909f4fcf3863c1391153f251304000000000000000000000000000000000000000000, 0x241e0e4de6b7e98aababe449856f5484d89bf5479a305449000000000000000000000000000000000000000000, 0x27d77e6bec5fdcf9ccb5628cadab57f14d8a7510070daf5b400000000000000000000000000000000000000000, 0x2bcc74eec0e4cabfeb9156978790ed82815e2fedc6209fbc700000000000000000000000000000000000000000, 0x300096426d0b446eac007afbc3b8331023ddac9a74aeff661c0000000000000000000000000000000000000000, 0x347821bb0bd9bd1f9f345c76c607d72a119d2410152022291e0000000000000000000000000000000000000000, 0x3937e5276b6c1b3281a49868b5b0e0b1502c72013f00fe5c9f8000000000000000000000000000000000000000, 0x3e45258500cd4f67c4c9817ebcb0b9aec4a5ed4062ffe723f8b000000000000000000000000000000000000000, 0x43a57d5b7845515c0db067ca154cab63bc29fe546c9868fade1c00000000000000000000000000000000000000, 0x495eb2090148561a1b8d054ec7c88317d27922c3598ab42a6a1500000000000000000000000000000000000000, 0x4f7681f0af22fbe7f7a08996d4290f97dcdaf1085dbc6d348b8cc0000000000000000000000000000000000000, 0x55f26dfc3c99d94deabda1b99eb68caca7a8687468525db25cee00000000000000000000000000000000000000, 0x5cd781317dda8b3d4a1f445aec6869d87469d4864a1c6168f8ed2c000000000000000000000000000000000000, 0x642a193660c1e35a56a5f7c3d3e15801a30672b76f0d8b52d1354a000000000000000000000000000000000000]
theorem start40part0 : rangeCheck 0 8 (fun z=>StartOK z (s0.getD z 0) (Data.ends.getD 0 0))=true := by decide +kernel
theorem start40part8 : rangeCheck 8 8 (fun z=>StartOK z (s0.getD z 0) (Data.ends.getD 0 0))=true := by decide +kernel
theorem start40part16 : rangeCheck 16 8 (fun z=>StartOK z (s0.getD z 0) (Data.ends.getD 0 0))=true := by decide +kernel
theorem start40part24 : rangeCheck 24 8 (fun z=>StartOK z (s0.getD z 0) (Data.ends.getD 0 0))=true := by decide +kernel
theorem start40part32 : rangeCheck 32 8 (fun z=>StartOK z (s0.getD z 0) (Data.ends.getD 0 0))=true := by decide +kernel
theorem start40part40 : rangeCheck 40 1 (fun z=>StartOK z (s0.getD z 0) (Data.ends.getD 0 0))=true := by decide +kernel
theorem start40 : rangeCheck 0 41 (fun z=>StartOK z (s0.getD z 0) (Data.ends.getD 0 0))=true := (concatenate 0 32 9 (concatenate 0 16 16 (concatenate 0 8 8 start40part0 start40part8) (concatenate 16 8 8 start40part16 start40part24)) (concatenate 32 8 1 start40part32 start40part40))
theorem rr40part0 : rangeCheck 0 3 (fun z=>rootRowOK z Data.a s10 sums40)=true := by decide +kernel
theorem rr40part3 : rangeCheck 3 3 (fun z=>rootRowOK z Data.a s10 sums40)=true := by decide +kernel
theorem rr40part6 : rangeCheck 6 3 (fun z=>rootRowOK z Data.a s10 sums40)=true := by decide +kernel
theorem rr40part9 : rangeCheck 9 3 (fun z=>rootRowOK z Data.a s10 sums40)=true := by decide +kernel
theorem rr40part12 : rangeCheck 12 3 (fun z=>rootRowOK z Data.a s10 sums40)=true := by decide +kernel
theorem rr40part15 : rangeCheck 15 3 (fun z=>rootRowOK z Data.a s10 sums40)=true := by decide +kernel
theorem rr40part18 : rangeCheck 18 3 (fun z=>rootRowOK z Data.a s10 sums40)=true := by decide +kernel
theorem rr40part21 : rangeCheck 21 3 (fun z=>rootRowOK z Data.a s10 sums40)=true := by decide +kernel
theorem rr40part24 : rangeCheck 24 3 (fun z=>rootRowOK z Data.a s10 sums40)=true := by decide +kernel
theorem rr40part27 : rangeCheck 27 3 (fun z=>rootRowOK z Data.a s10 sums40)=true := by decide +kernel
theorem rr40part30 : rangeCheck 30 3 (fun z=>rootRowOK z Data.a s10 sums40)=true := by decide +kernel
theorem rr40part33 : rangeCheck 33 3 (fun z=>rootRowOK z Data.a s10 sums40)=true := by decide +kernel
theorem rr40part36 : rangeCheck 36 3 (fun z=>rootRowOK z Data.a s10 sums40)=true := by decide +kernel
theorem rr40part39 : rangeCheck 39 2 (fun z=>rootRowOK z Data.a s10 sums40)=true := by decide +kernel
theorem rr40 : rangeCheck 0 41 (fun z=>rootRowOK z Data.a s10 sums40)=true := (concatenate 0 24 17 (concatenate 0 12 12 (concatenate 0 6 6 (concatenate 0 3 3 rr40part0 rr40part3) (concatenate 6 3 3 rr40part6 rr40part9)) (concatenate 12 6 6 (concatenate 12 3 3 rr40part12 rr40part15) (concatenate 18 3 3 rr40part18 rr40part21))) (concatenate 24 12 5 (concatenate 24 6 6 (concatenate 24 3 3 rr40part24 rr40part27) (concatenate 30 3 3 rr40part30 rr40part33)) (concatenate 36 3 2 rr40part36 rr40part39)))
theorem root40 : rootRaw 40 Data.p Data.a s10=10715907961033953485380066075883696045 := by
  rw [root_rows 40 Data.p Data.a s10 sums40 (fun z hz=>checked_range rr40 (by omega) (by omega))]
  decide +kernel
theorem replay_40 : inside 40=10715907961033953485380066075883696045 := by
  have ok:=setup48.down (by decide : 40≤48)
  let p:=bins 16 40
  let k:=kernels p 40
  have hp : WeightsCorrect 40 p Data.p:=fun z hz j _=>weights_full Data.p ok.weights z hz j
  have hk:=kernel_correct (by decide : 40≤113) Data.p Data.rows Data.cols ok.weights ok.kernel
  have h0:=start_correct 40 s0 (Data.ends.getD 0 0) ok.term (fun z hz=>checked_range start40 (by omega) (by omega))
  have run1:=mat_step (by decide : 40≤113) p k Data.p s0 d1 t1 s1 Data.cols hp hk h1
  have run2:=mat_step (by decide : 40≤113) p k Data.p s1 d2 t2 s2 Data.cols hp hk h2
  have run3:=mat_step (by decide : 40≤113) p k Data.p s2 d3 t3 s3 Data.cols hp hk h3
  have run4:=mat_step (by decide : 40≤113) p k Data.p s3 d4 t4 s4 Data.cols hp hk h4
  have run5:=mat_step (by decide : 40≤113) p k Data.p s4 d5 t5 s5 Data.cols hp hk h5
  have run6:=mat_step (by decide : 40≤113) p k Data.p s5 d6 t6 s6 Data.cols hp hk h6
  have run7:=mat_step (by decide : 40≤113) p k Data.p s6 d7 t7 s7 Data.cols hp hk h7
  have run8:=mat_step (by decide : 40≤113) p k Data.p s7 d8 t8 s8 Data.cols hp hk h8
  have run9:=mat_step (by decide : 40≤113) p k Data.p s8 d9 t9 s9 Data.cols hp hk h9
  have run10:=mat_step (by decide : 40≤113) p k Data.p s9 d10 t10 s10 Data.cols hp hk h10
  change initial 40 p (bins 4 40) (iterate 40 p k 10 (termRows (bins 8 40) 40))=_
  change termRows (bins 8 40) 40=matrix 40 s0 at h0
  rw [h0]
  simp only [iterate]
  rw [run1, run2, run3, run4, run5, run6, run7, run8, run9, run10]
  exact (root_correct Data.p Data.a s10 ok.weights ok.initial).trans root40
end ShrincsGolfCandidate.Sparse2928.Numeric
#print axioms ShrincsGolfCandidate.Sparse2928.Numeric.replay_40

namespace ShrincsGolfCandidate.Sparse2928.Numeric
open Lane Q041R10S
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 1500000
def sums41 : Vec := #[0x0, 0xa14b02083dec7f59c2e29c9cf240c0000000000000000000000000000000000000000000000000000000, 0xc73a511072a742dcf6b5f7fdcca23f80000000000000000000000000000000000000000000000000000000, 0x5080ab9fd7751b1bee0350b4eb0cb8c80000000000000000000000000000000000000000000000000000000, 0x1036b1b0dd5c072f3971cac8ff7eb66f8c000000000000000000000000000000000000000000000000000000, 0x26422da43431ecf74547d23fa4d20f1221800000000000000000000000000000000000000000000000000000, 0x4b5c4a41bcefedf440ab198cf0e39ac001f00000000000000000000000000000000000000000000000000000, 0x83cce384fce8c21c09b4d1a9973ba64a14100000000000000000000000000000000000000000000000000000, 0xd3d002b50acb5d0633d349a1cbcc27166b900000000000000000000000000000000000000000000000000000, 0x13f7d40fc08a157bd87ef68a5b5eb09e897a14000000000000000000000000000000000000000000000000000, 0x1cab6b5868da2dff78094d88b28dc325f68568000000000000000000000000000000000000000000000000000, 0x2791dcd1e63d56a4993a05dbf9ca7ae216e08e000000000000000000000000000000000000000000000000000, 0x34e0c9e2154a43bf0f770d94fbc81c11423b92000000000000000000000000000000000000000000000000000, 0x44c928a3b9d0920cce5ad97ecbd4fd9a86e6b9c40000000000000000000000000000000000000000000000000, 0x577733da8fdcd79930287fb5921fffce3cd5e1e90000000000000000000000000000000000000000000000000, 0x6d127580a0166327d857337e5a2be4748074f7d9c000000000000000000000000000000000000000000000000, 0x85bde48d82cb9bb947b596b3bd6ff2c1b501697de000000000000000000000000000000000000000000000000, 0xa19812e5fee4965c0d50afb5c5ab7fb744bb5de7f400000000000000000000000000000000000000000000000, 0xc0bb6d3556dbdfe6aec51b5501a14424c94fa3034600000000000000000000000000000000000000000000000, 0xe33e936b8fc867cb314f3d99d40c8617ca0693e50540000000000000000000000000000000000000000000000, 0x10934d4e58409abd68bd00ee91682316ee9f0e7934680000000000000000000000000000000000000000000000, 0x132aeddbfac4ec8a44e8ccfdbd75af7ea469b6c04bc8c000000000000000000000000000000000000000000000, 0x15fbba277c1d845b663f728dee1b8560fb796fffe2f32000000000000000000000000000000000000000000000, 0x19069932ad4597b15f9db251f66bea426c03f36c30fa7000000000000000000000000000000000000000000000, 0x1c4c8187447dd057e59a371ad31d443dc11d386c3a79b400000000000000000000000000000000000000000000, 0x1fce951f63e8589713c76cdf37901b1347788c8389f95700000000000000000000000000000000000000000000, 0x238e403401361e3016099cba71a94ddd1bc0d9d862997860000000000000000000000000000000000000000000, 0x278d590d0ecb17ad40079015e2fe491f51765dc47a7238c0000000000000000000000000000000000000000000, 0x2bce3e61923d44377bbbc4f609fbe36140420ebac32f9eb5000000000000000000000000000000000000000000, 0x3053f18159480e1e378ea4c27f2b5fe465406ed04d86b1aac00000000000000000000000000000000000000000, 0x352229761ca6e54c1389157cb52df2b7b9ece9fc00a6bd0af00000000000000000000000000000000000000000, 0x3a3d5c8bc0ead8a5c032d0b8a723931c74a2dd6b86f73e9e180000000000000000000000000000000000000000, 0x3faabe39c3b4643007223138ecbb1f584498a7ba4aed268ffd0000000000000000000000000000000000000000, 0x4570302c7656118088f6041505b2f21b3c1141666a93a4d1674000000000000000000000000000000000000000, 0x4b942616b1691a9c32451291214fce1005d503adc1e978a63bc000000000000000000000000000000000000000, 0x521d7cec294d7946bcf573e99a9ad80bb2490223c7f695e1402000000000000000000000000000000000000000, 0x591347115d993b0c8952d791871609331e28a5c2c2de2f226ae700000000000000000000000000000000000000, 0x607c8fdadca56a05e9c852caa376c24ed6d841f15d0fb7c5edd080000000000000000000000000000000000000, 0x68601951a00aa612329b7dce700e85e8524569cb7747b965ce7590000000000000000000000000000000000000, 0x70c41792ffa0a876805678ce91ed88703a814fe51a8621498d1edc000000000000000000000000000000000000, 0x79aded43df6881659b25e0fa28a7885891b7c266b70f81af215dda000000000000000000000000000000000000, 0x8321ec7213851d6f9b63d7f9d2194bfa548c5bbc9f2086bb06226e000000000000000000000000000000000000]
theorem start41part0 : rangeCheck 0 8 (fun z=>StartOK z (s0.getD z 0) (Data.ends.getD 0 0))=true := by decide +kernel
theorem start41part8 : rangeCheck 8 8 (fun z=>StartOK z (s0.getD z 0) (Data.ends.getD 0 0))=true := by decide +kernel
theorem start41part16 : rangeCheck 16 8 (fun z=>StartOK z (s0.getD z 0) (Data.ends.getD 0 0))=true := by decide +kernel
theorem start41part24 : rangeCheck 24 8 (fun z=>StartOK z (s0.getD z 0) (Data.ends.getD 0 0))=true := by decide +kernel
theorem start41part32 : rangeCheck 32 8 (fun z=>StartOK z (s0.getD z 0) (Data.ends.getD 0 0))=true := by decide +kernel
theorem start41part40 : rangeCheck 40 2 (fun z=>StartOK z (s0.getD z 0) (Data.ends.getD 0 0))=true := by decide +kernel
theorem start41 : rangeCheck 0 42 (fun z=>StartOK z (s0.getD z 0) (Data.ends.getD 0 0))=true := (concatenate 0 32 10 (concatenate 0 16 16 (concatenate 0 8 8 start41part0 start41part8) (concatenate 16 8 8 start41part16 start41part24)) (concatenate 32 8 2 start41part32 start41part40))
theorem rr41part0 : rangeCheck 0 3 (fun z=>rootRowOK z Data.a s10 sums41)=true := by decide +kernel
theorem rr41part3 : rangeCheck 3 3 (fun z=>rootRowOK z Data.a s10 sums41)=true := by decide +kernel
theorem rr41part6 : rangeCheck 6 3 (fun z=>rootRowOK z Data.a s10 sums41)=true := by decide +kernel
theorem rr41part9 : rangeCheck 9 3 (fun z=>rootRowOK z Data.a s10 sums41)=true := by decide +kernel
theorem rr41part12 : rangeCheck 12 3 (fun z=>rootRowOK z Data.a s10 sums41)=true := by decide +kernel
theorem rr41part15 : rangeCheck 15 3 (fun z=>rootRowOK z Data.a s10 sums41)=true := by decide +kernel
theorem rr41part18 : rangeCheck 18 3 (fun z=>rootRowOK z Data.a s10 sums41)=true := by decide +kernel
theorem rr41part21 : rangeCheck 21 3 (fun z=>rootRowOK z Data.a s10 sums41)=true := by decide +kernel
theorem rr41part24 : rangeCheck 24 3 (fun z=>rootRowOK z Data.a s10 sums41)=true := by decide +kernel
theorem rr41part27 : rangeCheck 27 3 (fun z=>rootRowOK z Data.a s10 sums41)=true := by decide +kernel
theorem rr41part30 : rangeCheck 30 3 (fun z=>rootRowOK z Data.a s10 sums41)=true := by decide +kernel
theorem rr41part33 : rangeCheck 33 3 (fun z=>rootRowOK z Data.a s10 sums41)=true := by decide +kernel
theorem rr41part36 : rangeCheck 36 3 (fun z=>rootRowOK z Data.a s10 sums41)=true := by decide +kernel
theorem rr41part39 : rangeCheck 39 3 (fun z=>rootRowOK z Data.a s10 sums41)=true := by decide +kernel
theorem rr41 : rangeCheck 0 42 (fun z=>rootRowOK z Data.a s10 sums41)=true := (concatenate 0 24 18 (concatenate 0 12 12 (concatenate 0 6 6 (concatenate 0 3 3 rr41part0 rr41part3) (concatenate 6 3 3 rr41part6 rr41part9)) (concatenate 12 6 6 (concatenate 12 3 3 rr41part12 rr41part15) (concatenate 18 3 3 rr41part18 rr41part21))) (concatenate 24 12 6 (concatenate 24 6 6 (concatenate 24 3 3 rr41part24 rr41part27) (concatenate 30 3 3 rr41part30 rr41part33)) (concatenate 36 3 3 rr41part36 rr41part39)))
theorem root41 : rootRaw 41 Data.p Data.a s10=13954431035135467566903594173210187302 := by
  rw [root_rows 41 Data.p Data.a s10 sums41 (fun z hz=>checked_range rr41 (by omega) (by omega))]
  decide +kernel
theorem replay_41 : inside 41=13954431035135467566903594173210187302 := by
  have ok:=setup48.down (by decide : 41≤48)
  let p:=bins 16 41
  let k:=kernels p 41
  have hp : WeightsCorrect 41 p Data.p:=fun z hz j _=>weights_full Data.p ok.weights z hz j
  have hk:=kernel_correct (by decide : 41≤113) Data.p Data.rows Data.cols ok.weights ok.kernel
  have h0:=start_correct 41 s0 (Data.ends.getD 0 0) ok.term (fun z hz=>checked_range start41 (by omega) (by omega))
  have run1:=mat_step (by decide : 41≤113) p k Data.p s0 d1 t1 s1 Data.cols hp hk h1
  have run2:=mat_step (by decide : 41≤113) p k Data.p s1 d2 t2 s2 Data.cols hp hk h2
  have run3:=mat_step (by decide : 41≤113) p k Data.p s2 d3 t3 s3 Data.cols hp hk h3
  have run4:=mat_step (by decide : 41≤113) p k Data.p s3 d4 t4 s4 Data.cols hp hk h4
  have run5:=mat_step (by decide : 41≤113) p k Data.p s4 d5 t5 s5 Data.cols hp hk h5
  have run6:=mat_step (by decide : 41≤113) p k Data.p s5 d6 t6 s6 Data.cols hp hk h6
  have run7:=mat_step (by decide : 41≤113) p k Data.p s6 d7 t7 s7 Data.cols hp hk h7
  have run8:=mat_step (by decide : 41≤113) p k Data.p s7 d8 t8 s8 Data.cols hp hk h8
  have run9:=mat_step (by decide : 41≤113) p k Data.p s8 d9 t9 s9 Data.cols hp hk h9
  have run10:=mat_step (by decide : 41≤113) p k Data.p s9 d10 t10 s10 Data.cols hp hk h10
  change initial 41 p (bins 4 41) (iterate 41 p k 10 (termRows (bins 8 41) 41))=_
  change termRows (bins 8 41) 41=matrix 41 s0 at h0
  rw [h0]
  simp only [iterate]
  rw [run1, run2, run3, run4, run5, run6, run7, run8, run9, run10]
  exact (root_correct Data.p Data.a s10 ok.weights ok.initial).trans root41
end ShrincsGolfCandidate.Sparse2928.Numeric
#print axioms ShrincsGolfCandidate.Sparse2928.Numeric.replay_41

namespace ShrincsGolfCandidate.Sparse2928.Numeric
open Lane Q042R10S
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 1500000
def sums42 : Vec := #[0x0, 0xc3e8ae5e1aeb47c18a4623854701c0000000000000000000000000000000000000000000000000000000, 0xf0d38b8e60fe091040cf9b6ec16154d0000000000000000000000000000000000000000000000000000000, 0x6145f9e60a3dca9d118d24471f4dbf264000000000000000000000000000000000000000000000000000000, 0x13965b042bbc1aab910a86674956da022b000000000000000000000000000000000000000000000000000000, 0x2e36764cc9c183c5a23b021f68a8c1733d400000000000000000000000000000000000000000000000000000, 0x5b04f4fefd2e9771e36ec2f8068ad88119200000000000000000000000000000000000000000000000000000, 0x9f2cce2007d5cee969d7591193bdc17060340000000000000000000000000000000000000000000000000000, 0xffcae34a58b1df1f99857eaf83ccdd6f23d80000000000000000000000000000000000000000000000000000, 0x181d063cb42bdbf0b597734253505adbe67a28000000000000000000000000000000000000000000000000000, 0x229ee4572bc9136d3e84a414e5b6f1cf2d79a7000000000000000000000000000000000000000000000000000, 0x2fc87daad2aaa91b212f66f042f0b150f32ee4800000000000000000000000000000000000000000000000000, 0x3fdaacdd2dd09e4d2361f1aaf2b6daa459e610500000000000000000000000000000000000000000000000000, 0x5310b153a1e97644ed84b31b1df2f2f69229fe980000000000000000000000000000000000000000000000000, 0x69a01bede55be62f45667d6526a2d0e7684aff620000000000000000000000000000000000000000000000000, 0x83b8dbb260d4f67f4cdfd4570c9ff28b49a602f44000000000000000000000000000000000000000000000000, 0xa185619167ad80a7af47df6ac5a3df7e64fb7fb65000000000000000000000000000000000000000000000000, 0xc32ad79607de3820ebdff489c51d1cc6f2231417bc00000000000000000000000000000000000000000000000, 0xe8c96daf0142e83b6ba71b0997d9538ecb93a4d20900000000000000000000000000000000000000000000000, 0x1127cc43eb5c732075c5a9cffb81a5185e706e93a2640000000000000000000000000000000000000000000000, 0x1405c81d0f613f86a2cf6642ef6bd86b56a0957fad050000000000000000000000000000000000000000000000, 0x1727d2458992491d6e72d5b41a0d4b98d5dff2ecd43c4000000000000000000000000000000000000000000000, 0x1a8f11de8dfd23aec8b27eb0a3313361865ef01782745000000000000000000000000000000000000000000000, 0x1e3ca483c72cfa49eb96f5dd7d8c4cf142a5c16f3b48fc00000000000000000000000000000000000000000000, 0x2231bb18d0dc8a92e15f62dbb1a0cd8c0e828c02595ac100000000000000000000000000000000000000000000, 0x266fbb92ac1d1108be172bfbba45d28bba5faa7816f8d4c0000000000000000000000000000000000000000000, 0x2af86648af82d6a5187d7e3c5b29b522dc1bc90c745a4130000000000000000000000000000000000000000000, 0x2fcdfc83e7834eada335beed8fbe133f7532f7da3ee256e0000000000000000000000000000000000000000000, 0x34f36557e60b5008c6907d75514202bafdef0c97ccf06015000000000000000000000000000000000000000000, 0x3a6c4d692101c670aaa71ae824cbd5c29c23d3edfcb1dd4a800000000000000000000000000000000000000000, 0x403d3e35dfaff94c895c9976be51194a702efd670bcb0d61e00000000000000000000000000000000000000000, 0x466ba9c5aaee5d972de8f3e2a5d812ae76c00d6a104ee083440000000000000000000000000000000000000000, 0x4cfde849f36b11475aa141fa5397d48bd27b165e258306b09b0000000000000000000000000000000000000000, 0x53fb2627f94aaf65aac5644b8553abb1798fbff7362c711cd00000000000000000000000000000000000000000, 0x5b6b41feeb8001d4d52f0905d7c53e17ebbcee7527c8c7614f0000000000000000000000000000000000000000, 0x63569b68acf9a1b494006ef4405ece919bfa68cd14d2f606792800000000000000000000000000000000000000, 0x6bc5d452888153b206b05bba90eea6810cf322e75331f4fc78d100000000000000000000000000000000000000, 0x74c187c36d2dd25938aa861383d72ae9427c93b665cd61142127c0000000000000000000000000000000000000, 0x7e51f9a2e997f5cab3915ffdde9e220965baec040501fd2a8821b0000000000000000000000000000000000000, 0x887ec38a1773929436f6e206acb13d5f750feafbf4e31c0225c74c000000000000000000000000000000000000, 0x934e82d0cb9ea84abe64deef0cda56e8d06e713264e1c5a0543378000000000000000000000000000000000000, 0x9ec68be7b2ffb723c005ec4ff17574ba2d3104893abaf935dfde81800000000000000000000000000000000000, 0xaaeaa6abb7b299030f6895a29d54e742f62bbabdc6aed64e92eee0100000000000000000000000000000000000]
theorem start42part0 : rangeCheck 0 8 (fun z=>StartOK z (s0.getD z 0) (Data.ends.getD 0 0))=true := by decide +kernel
theorem start42part8 : rangeCheck 8 8 (fun z=>StartOK z (s0.getD z 0) (Data.ends.getD 0 0))=true := by decide +kernel
theorem start42part16 : rangeCheck 16 8 (fun z=>StartOK z (s0.getD z 0) (Data.ends.getD 0 0))=true := by decide +kernel
theorem start42part24 : rangeCheck 24 8 (fun z=>StartOK z (s0.getD z 0) (Data.ends.getD 0 0))=true := by decide +kernel
theorem start42part32 : rangeCheck 32 8 (fun z=>StartOK z (s0.getD z 0) (Data.ends.getD 0 0))=true := by decide +kernel
theorem start42part40 : rangeCheck 40 3 (fun z=>StartOK z (s0.getD z 0) (Data.ends.getD 0 0))=true := by decide +kernel
theorem start42 : rangeCheck 0 43 (fun z=>StartOK z (s0.getD z 0) (Data.ends.getD 0 0))=true := (concatenate 0 32 11 (concatenate 0 16 16 (concatenate 0 8 8 start42part0 start42part8) (concatenate 16 8 8 start42part16 start42part24)) (concatenate 32 8 3 start42part32 start42part40))
theorem rr42part0 : rangeCheck 0 3 (fun z=>rootRowOK z Data.a s10 sums42)=true := by decide +kernel
theorem rr42part3 : rangeCheck 3 3 (fun z=>rootRowOK z Data.a s10 sums42)=true := by decide +kernel
theorem rr42part6 : rangeCheck 6 3 (fun z=>rootRowOK z Data.a s10 sums42)=true := by decide +kernel
theorem rr42part9 : rangeCheck 9 3 (fun z=>rootRowOK z Data.a s10 sums42)=true := by decide +kernel
theorem rr42part12 : rangeCheck 12 3 (fun z=>rootRowOK z Data.a s10 sums42)=true := by decide +kernel
theorem rr42part15 : rangeCheck 15 3 (fun z=>rootRowOK z Data.a s10 sums42)=true := by decide +kernel
theorem rr42part18 : rangeCheck 18 3 (fun z=>rootRowOK z Data.a s10 sums42)=true := by decide +kernel
theorem rr42part21 : rangeCheck 21 3 (fun z=>rootRowOK z Data.a s10 sums42)=true := by decide +kernel
theorem rr42part24 : rangeCheck 24 3 (fun z=>rootRowOK z Data.a s10 sums42)=true := by decide +kernel
theorem rr42part27 : rangeCheck 27 3 (fun z=>rootRowOK z Data.a s10 sums42)=true := by decide +kernel
theorem rr42part30 : rangeCheck 30 3 (fun z=>rootRowOK z Data.a s10 sums42)=true := by decide +kernel
theorem rr42part33 : rangeCheck 33 3 (fun z=>rootRowOK z Data.a s10 sums42)=true := by decide +kernel
theorem rr42part36 : rangeCheck 36 3 (fun z=>rootRowOK z Data.a s10 sums42)=true := by decide +kernel
theorem rr42part39 : rangeCheck 39 3 (fun z=>rootRowOK z Data.a s10 sums42)=true := by decide +kernel
theorem rr42part42 : rangeCheck 42 1 (fun z=>rootRowOK z Data.a s10 sums42)=true := by decide +kernel
theorem rr42 : rangeCheck 0 43 (fun z=>rootRowOK z Data.a s10 sums42)=true := (concatenate 0 24 19 (concatenate 0 12 12 (concatenate 0 6 6 (concatenate 0 3 3 rr42part0 rr42part3) (concatenate 6 3 3 rr42part6 rr42part9)) (concatenate 12 6 6 (concatenate 12 3 3 rr42part12 rr42part15) (concatenate 18 3 3 rr42part18 rr42part21))) (concatenate 24 12 7 (concatenate 24 6 6 (concatenate 24 3 3 rr42part24 rr42part27) (concatenate 30 3 3 rr42part30 rr42part33)) (concatenate 36 6 1 (concatenate 36 3 3 rr42part36 rr42part39) rr42part42)))
theorem root42 : rootRaw 42 Data.p Data.a s10=18081453803447395127969134763467768975 := by
  rw [root_rows 42 Data.p Data.a s10 sums42 (fun z hz=>checked_range rr42 (by omega) (by omega))]
  decide +kernel
theorem replay_42 : inside 42=18081453803447395127969134763467768975 := by
  have ok:=setup48.down (by decide : 42≤48)
  let p:=bins 16 42
  let k:=kernels p 42
  have hp : WeightsCorrect 42 p Data.p:=fun z hz j _=>weights_full Data.p ok.weights z hz j
  have hk:=kernel_correct (by decide : 42≤113) Data.p Data.rows Data.cols ok.weights ok.kernel
  have h0:=start_correct 42 s0 (Data.ends.getD 0 0) ok.term (fun z hz=>checked_range start42 (by omega) (by omega))
  have run1:=mat_step (by decide : 42≤113) p k Data.p s0 d1 t1 s1 Data.cols hp hk h1
  have run2:=mat_step (by decide : 42≤113) p k Data.p s1 d2 t2 s2 Data.cols hp hk h2
  have run3:=mat_step (by decide : 42≤113) p k Data.p s2 d3 t3 s3 Data.cols hp hk h3
  have run4:=mat_step (by decide : 42≤113) p k Data.p s3 d4 t4 s4 Data.cols hp hk h4
  have run5:=mat_step (by decide : 42≤113) p k Data.p s4 d5 t5 s5 Data.cols hp hk h5
  have run6:=mat_step (by decide : 42≤113) p k Data.p s5 d6 t6 s6 Data.cols hp hk h6
  have run7:=mat_step (by decide : 42≤113) p k Data.p s6 d7 t7 s7 Data.cols hp hk h7
  have run8:=mat_step (by decide : 42≤113) p k Data.p s7 d8 t8 s8 Data.cols hp hk h8
  have run9:=mat_step (by decide : 42≤113) p k Data.p s8 d9 t9 s9 Data.cols hp hk h9
  have run10:=mat_step (by decide : 42≤113) p k Data.p s9 d10 t10 s10 Data.cols hp hk h10
  change initial 42 p (bins 4 42) (iterate 42 p k 10 (termRows (bins 8 42) 42))=_
  change termRows (bins 8 42) 42=matrix 42 s0 at h0
  rw [h0]
  simp only [iterate]
  rw [run1, run2, run3, run4, run5, run6, run7, run8, run9, run10]
  exact (root_correct Data.p Data.a s10 ok.weights ok.initial).trans root42
end ShrincsGolfCandidate.Sparse2928.Numeric
#print axioms ShrincsGolfCandidate.Sparse2928.Numeric.replay_42

namespace ShrincsGolfCandidate.Sparse2928.Numeric
open Lane Q043R10S
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 1500000
def sums43 : Vec := #[0x0, 0xed21e3ff950df4bb1f86995100f840000000000000000000000000000000000000000000000000000000, 0x12229c05b385c1ab87b9b24b96ada5f00000000000000000000000000000000000000000000000000000000, 0x75282c2f58559b7da1e2e2b940e9c8584000000000000000000000000000000000000000000000000000000, 0x1796231764105dd22fc8fcfd87677aaeb1000000000000000000000000000000000000000000000000000000, 0x37a3f7c5e2055ca50a7da67b47001bf5d9800000000000000000000000000000000000000000000000000000, 0x6d93ce2bbd3ae96dc347a8c8293baf8753500000000000000000000000000000000000000000000000000000, 0xbf9da870e1398cab3a3a6d218f22e1dea5940000000000000000000000000000000000000000000000000000, 0x133e8ce600844f02a45e8bf5206b6fbd8db370000000000000000000000000000000000000000000000000000, 0x1d068498c281a29151f2fe18c98b910e50e664000000000000000000000000000000000000000000000000000, 0x29ac249028b33288a5e876aca8bde33f3cadc8000000000000000000000000000000000000000000000000000, 0x398400de016507958eddd362238e567421ce34400000000000000000000000000000000000000000000000000, 0x4cdc4500925c73777629f136fec093616dc0ada00000000000000000000000000000000000000000000000000, 0x63fc66571392f27e0761b272ace38f90991a99c80000000000000000000000000000000000000000000000000, 0x7f250d0f1d3bb84a8415e98e14a185b04805eb3c0000000000000000000000000000000000000000000000000, 0x9e902351c3298636d2b7b1373a2c3e516d79cfb80000000000000000000000000000000000000000000000000, 0xc27100156fb22e0b509b8995d900185f9e27daf50000000000000000000000000000000000000000000000000, 0xeaf4a9398e71421b6c90ecc2587f2b2a84752ea47400000000000000000000000000000000000000000000000, 0x118422f957275503fa91ec969d7a6ebfa932be7738200000000000000000000000000000000000000000000000, 0x14a7b2ee401df6d019c7c154128705f9d6ac00b021ec0000000000000000000000000000000000000000000000, 0x181bc81b7716a87421d708020ac9f42ae8dcaeaf91a10000000000000000000000000000000000000000000000, 0x1be1f3d43d2228985ef9d8dd3e09ca1bd1c003a285b54000000000000000000000000000000000000000000000, 0x1ffba084d567efbb29025b8741ab597177d207578ac6f000000000000000000000000000000000000000000000, 0x246a2daf3ba0158c87771cd9691d558b8c7c5d501963a400000000000000000000000000000000000000000000, 0x292f12a776800f0a1488f2e91c33f0aebbdf50c021d27200000000000000000000000000000000000000000000, 0x2e4c075846cfae909bad3362dfebf7e5f8f8e71059d0ffc0000000000000000000000000000000000000000000, 0x33c331503035866b5a22e4c444b8a0ab6017f01ca0f33ee0000000000000000000000000000000000000000000, 0x3997525625b832a9569e126f1144d55033a613af86b00cf0000000000000000000000000000000000000000000, 0x3fcbf4f52f36b0980d00fe810359b7a1e7c1a91e8c5b6b85000000000000000000000000000000000000000000, 0x466592f18aec87c8361f73e9727f2c9897596c236b04040d400000000000000000000000000000000000000000, 0x4d69b186b2ef619b4103b2a6fe44e54308b25b8db37ef8ab500000000000000000000000000000000000000000, 0x54deefac05192666a53d8fa5d3488ba1bab895b11a9b6ff9080000000000000000000000000000000000000000, 0x5ccd03661c25fb85ecd2170ab8cb566bf8d3db58c3e63080310000000000000000000000000000000000000000, 0x653ca4488eb1a7dfbba42e0ef7b46c98e1cb8552d2c340e2ca0000000000000000000000000000000000000000, 0x6e3762a0ac115b9148c3e65b680c9c22b9ad528dc8722074916000000000000000000000000000000000000000, 0x77c76c2afb297bfcccf001365c96534a6338b398a82d885cd90400000000000000000000000000000000000000, 0x81f7408f8bee18b5722a1e59461ca8d6feb8acf43ecb6c1824d000000000000000000000000000000000000000, 0x8cd1590d4f23538a800eb484edfcc955b1596a6a4b3b0a5d724280000000000000000000000000000000000000, 0x985fc7a2402a09d053950e33b874d5676cb2d601fd8c827b1a9910000000000000000000000000000000000000, 0xa4abd28d8feade9f190706abb42a06e47cab7f6109266ab971ada4000000000000000000000000000000000000, 0xb1bd913bcacfeda887548275da901bbce19a4ea16af996f849d5ac000000000000000000000000000000000000, 0xbf9b8f8583d5e868790542d14fe9303e72c71957e7e60ff549c83d800000000000000000000000000000000000, 0xce4a7bb12923e284d3bf4f95e27126c8c7f394388e0fd7ddd111ff700000000000000000000000000000000000, 0xddcce2ef9743995fc2f67f0dcde2f620ab0abbda0479331ff59c40580000000000000000000000000000000000]
theorem start43part0 : rangeCheck 0 8 (fun z=>StartOK z (s0.getD z 0) (Data.ends.getD 0 0))=true := by decide +kernel
theorem start43part8 : rangeCheck 8 8 (fun z=>StartOK z (s0.getD z 0) (Data.ends.getD 0 0))=true := by decide +kernel
theorem start43part16 : rangeCheck 16 8 (fun z=>StartOK z (s0.getD z 0) (Data.ends.getD 0 0))=true := by decide +kernel
theorem start43part24 : rangeCheck 24 8 (fun z=>StartOK z (s0.getD z 0) (Data.ends.getD 0 0))=true := by decide +kernel
theorem start43part32 : rangeCheck 32 8 (fun z=>StartOK z (s0.getD z 0) (Data.ends.getD 0 0))=true := by decide +kernel
theorem start43part40 : rangeCheck 40 4 (fun z=>StartOK z (s0.getD z 0) (Data.ends.getD 0 0))=true := by decide +kernel
theorem start43 : rangeCheck 0 44 (fun z=>StartOK z (s0.getD z 0) (Data.ends.getD 0 0))=true := (concatenate 0 32 12 (concatenate 0 16 16 (concatenate 0 8 8 start43part0 start43part8) (concatenate 16 8 8 start43part16 start43part24)) (concatenate 32 8 4 start43part32 start43part40))
theorem rr43part0 : rangeCheck 0 3 (fun z=>rootRowOK z Data.a s10 sums43)=true := by decide +kernel
theorem rr43part3 : rangeCheck 3 3 (fun z=>rootRowOK z Data.a s10 sums43)=true := by decide +kernel
theorem rr43part6 : rangeCheck 6 3 (fun z=>rootRowOK z Data.a s10 sums43)=true := by decide +kernel
theorem rr43part9 : rangeCheck 9 3 (fun z=>rootRowOK z Data.a s10 sums43)=true := by decide +kernel
theorem rr43part12 : rangeCheck 12 3 (fun z=>rootRowOK z Data.a s10 sums43)=true := by decide +kernel
theorem rr43part15 : rangeCheck 15 3 (fun z=>rootRowOK z Data.a s10 sums43)=true := by decide +kernel
theorem rr43part18 : rangeCheck 18 3 (fun z=>rootRowOK z Data.a s10 sums43)=true := by decide +kernel
theorem rr43part21 : rangeCheck 21 3 (fun z=>rootRowOK z Data.a s10 sums43)=true := by decide +kernel
theorem rr43part24 : rangeCheck 24 3 (fun z=>rootRowOK z Data.a s10 sums43)=true := by decide +kernel
theorem rr43part27 : rangeCheck 27 3 (fun z=>rootRowOK z Data.a s10 sums43)=true := by decide +kernel
theorem rr43part30 : rangeCheck 30 3 (fun z=>rootRowOK z Data.a s10 sums43)=true := by decide +kernel
theorem rr43part33 : rangeCheck 33 3 (fun z=>rootRowOK z Data.a s10 sums43)=true := by decide +kernel
theorem rr43part36 : rangeCheck 36 3 (fun z=>rootRowOK z Data.a s10 sums43)=true := by decide +kernel
theorem rr43part39 : rangeCheck 39 3 (fun z=>rootRowOK z Data.a s10 sums43)=true := by decide +kernel
theorem rr43part42 : rangeCheck 42 2 (fun z=>rootRowOK z Data.a s10 sums43)=true := by decide +kernel
theorem rr43 : rangeCheck 0 44 (fun z=>rootRowOK z Data.a s10 sums43)=true := (concatenate 0 24 20 (concatenate 0 12 12 (concatenate 0 6 6 (concatenate 0 3 3 rr43part0 rr43part3) (concatenate 6 3 3 rr43part6 rr43part9)) (concatenate 12 6 6 (concatenate 12 3 3 rr43part12 rr43part15) (concatenate 18 3 3 rr43part18 rr43part21))) (concatenate 24 12 8 (concatenate 24 6 6 (concatenate 24 3 3 rr43part24 rr43part27) (concatenate 30 3 3 rr43part30 rr43part33)) (concatenate 36 6 2 (concatenate 36 3 3 rr43part36 rr43part39) rr43part42)))
theorem root43 : rootRaw 43 Data.p Data.a s10=23317307806346340406082703473238486647 := by
  rw [root_rows 43 Data.p Data.a s10 sums43 (fun z hz=>checked_range rr43 (by omega) (by omega))]
  decide +kernel
theorem replay_43 : inside 43=23317307806346340406082703473238486647 := by
  have ok:=setup48.down (by decide : 43≤48)
  let p:=bins 16 43
  let k:=kernels p 43
  have hp : WeightsCorrect 43 p Data.p:=fun z hz j _=>weights_full Data.p ok.weights z hz j
  have hk:=kernel_correct (by decide : 43≤113) Data.p Data.rows Data.cols ok.weights ok.kernel
  have h0:=start_correct 43 s0 (Data.ends.getD 0 0) ok.term (fun z hz=>checked_range start43 (by omega) (by omega))
  have run1:=mat_step (by decide : 43≤113) p k Data.p s0 d1 t1 s1 Data.cols hp hk h1
  have run2:=mat_step (by decide : 43≤113) p k Data.p s1 d2 t2 s2 Data.cols hp hk h2
  have run3:=mat_step (by decide : 43≤113) p k Data.p s2 d3 t3 s3 Data.cols hp hk h3
  have run4:=mat_step (by decide : 43≤113) p k Data.p s3 d4 t4 s4 Data.cols hp hk h4
  have run5:=mat_step (by decide : 43≤113) p k Data.p s4 d5 t5 s5 Data.cols hp hk h5
  have run6:=mat_step (by decide : 43≤113) p k Data.p s5 d6 t6 s6 Data.cols hp hk h6
  have run7:=mat_step (by decide : 43≤113) p k Data.p s6 d7 t7 s7 Data.cols hp hk h7
  have run8:=mat_step (by decide : 43≤113) p k Data.p s7 d8 t8 s8 Data.cols hp hk h8
  have run9:=mat_step (by decide : 43≤113) p k Data.p s8 d9 t9 s9 Data.cols hp hk h9
  have run10:=mat_step (by decide : 43≤113) p k Data.p s9 d10 t10 s10 Data.cols hp hk h10
  change initial 43 p (bins 4 43) (iterate 43 p k 10 (termRows (bins 8 43) 43))=_
  change termRows (bins 8 43) 43=matrix 43 s0 at h0
  rw [h0]
  simp only [iterate]
  rw [run1, run2, run3, run4, run5, run6, run7, run8, run9, run10]
  exact (root_correct Data.p Data.a s10 ok.weights ok.initial).trans root43
end ShrincsGolfCandidate.Sparse2928.Numeric
#print axioms ShrincsGolfCandidate.Sparse2928.Numeric.replay_43
