import ShrincsGolfCandidate.Sparse2928.Proof.BatchQ009
import ShrincsGolfCandidate.Sparse2928.Proof.NumericGlobal36
import ShrincsGolfCandidate.Sparse2928.Proof.NumericGlobal48
import ShrincsGolfCandidate.Sparse2928.Proof.NumericRootRows

set_option Elab.async false

namespace ShrincsGolfCandidate.Sparse2928.Numeric
open Lane Q036R10
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 1500000
theorem start36 : rangeCheck 0 37 (fun z=>StartOK z (s0.getD z 0) (Data.ends.getD 0 0))=true := by decide +kernel
theorem root36 : rootRaw 36 Data.p Data.a s10=3529819181281488140049535553023071621 := by decide +kernel
theorem replay_36 : inside 36=3529819181281488140049535553023071621 := by
  have ok:=setup36.down (by decide : 36≤36)
  let p:=bins 16 36
  let k:=kernels p 36
  have hp : WeightsCorrect 36 p Data.p:=fun z hz j _=>weights_full Data.p ok.weights z hz j
  have hk:=kernel_correct (by decide : 36≤113) Data.p Data.rows Data.cols ok.weights ok.kernel
  have h0:=start_correct 36 s0 (Data.ends.getD 0 0) ok.term (fun z hz=>checked_range start36 (by omega) (by omega))
  have run1:=mat_step (by decide : 36≤113) p k Data.p s0 d1 t1 s1 Data.cols hp hk h1
  have run2:=mat_step (by decide : 36≤113) p k Data.p s1 d2 t2 s2 Data.cols hp hk h2
  have run3:=mat_step (by decide : 36≤113) p k Data.p s2 d3 t3 s3 Data.cols hp hk h3
  have run4:=mat_step (by decide : 36≤113) p k Data.p s3 d4 t4 s4 Data.cols hp hk h4
  have run5:=mat_step (by decide : 36≤113) p k Data.p s4 d5 t5 s5 Data.cols hp hk h5
  have run6:=mat_step (by decide : 36≤113) p k Data.p s5 d6 t6 s6 Data.cols hp hk h6
  have run7:=mat_step (by decide : 36≤113) p k Data.p s6 d7 t7 s7 Data.cols hp hk h7
  have run8:=mat_step (by decide : 36≤113) p k Data.p s7 d8 t8 s8 Data.cols hp hk h8
  have run9:=mat_step (by decide : 36≤113) p k Data.p s8 d9 t9 s9 Data.cols hp hk h9
  have run10:=mat_step (by decide : 36≤113) p k Data.p s9 d10 t10 s10 Data.cols hp hk h10
  change initial 36 p (bins 4 36) (iterate 36 p k 10 (termRows (bins 8 36) 36))=_
  change termRows (bins 8 36) 36=matrix 36 s0 at h0
  rw [h0]
  simp only [iterate]
  rw [run1, run2, run3, run4, run5, run6, run7, run8, run9, run10]
  exact (root_correct Data.p Data.a s10 ok.weights ok.initial).trans root36
end ShrincsGolfCandidate.Sparse2928.Numeric
#print axioms ShrincsGolfCandidate.Sparse2928.Numeric.replay_36

namespace ShrincsGolfCandidate.Sparse2928.Numeric
open Lane Q037R10S
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 1500000
def sums37 : Vec := #[0x0, 0x4760b680e515bb6f0b9f0838fee940000000000000000000000000000000000000000000000000000000, 0x5a142895a4e5f49a57eb58ae709596f0000000000000000000000000000000000000000000000000000000, 0x24761adedc4e7f93425b310b07c108e44000000000000000000000000000000000000000000000000000000, 0x759a43606397e6d47ea4120d032588b48000000000000000000000000000000000000000000000000000000, 0x115abcfa61724aac3ce3a7750d23a21b6dc00000000000000000000000000000000000000000000000000000, 0x22330b26d3616d8d63fe2dce990a73a845f00000000000000000000000000000000000000000000000000000, 0x3bd4da403bc0a5d7a9f803d1704cad3621a00000000000000000000000000000000000000000000000000000, 0x602cc4d346c57b82c8aff8da8a514098f7f90000000000000000000000000000000000000000000000000000, 0x91165785d1bb41c776f740050a33c06a48308000000000000000000000000000000000000000000000000000, 0xd0542c970e37d194696cfbeae1bad90b45569000000000000000000000000000000000000000000000000000, 0x11f8ac13eaf7dea38466717ae10e6f730f7753800000000000000000000000000000000000000000000000000, 0x1803d5db69ff454524edb11599eef58728c8eeb00000000000000000000000000000000000000000000000000, 0x1f3cc84ec5e7ba1bde2612796b0b6176092d5a740000000000000000000000000000000000000000000000000, 0x27b757d3571046067860f98bc4de3bb4a2a3198e0000000000000000000000000000000000000000000000000, 0x318529eea991d3301aff10fb02ea5c7c4d6645b00000000000000000000000000000000000000000000000000, 0x3cb5c3219b50c3bd42ca60e2c970d481a0708897c000000000000000000000000000000000000000000000000, 0x49569c3d48f300cdbc8158ab722682290c3939e01c00000000000000000000000000000000000000000000000, 0x57733fea0c6eeab574ab16bd8ddc7f85811dfca14500000000000000000000000000000000000000000000000, 0x671573585c8c5b7c8d33729cfc1c67b4db1775d46e00000000000000000000000000000000000000000000000, 0x78456f014ad0cf9ce2679c0b00f9ec8fdc682bc20760000000000000000000000000000000000000000000000, 0x8b0a2d7872c65aa01f9b07cf28b299bcd0532720c9d8000000000000000000000000000000000000000000000, 0x9f69d6238db2c5ca41f46f7e54cffecb9782bb48e0de000000000000000000000000000000000000000000000, 0xb56a47ed2f43830d9ea6e42eea6c2cda43495002ef1d800000000000000000000000000000000000000000000, 0xcd11c4bd26af1cf81380e4c1a1c11fc84183d0002289500000000000000000000000000000000000000000000, 0xe667ba019b02b9b7a632b644c4e42c29662b00bf019c080000000000000000000000000000000000000000000, 0x101759d7dccc6a5c5ac2f9ef9903336a500654a39d467250000000000000000000000000000000000000000000, 0x11e47d0ac1fb27c858172a222f0254724e365fd6bb45392c000000000000000000000000000000000000000000, 0x13cee79118c8f31ee7c274656b56bba5e6a3c516d59831bc000000000000000000000000000000000000000000, 0x15d7e3991684958c25936343cb0b0087a83ac736ccceb469000000000000000000000000000000000000000000, 0x18010b88e9be817c3ad5bf329318661c6d2e84d208eb5977600000000000000000000000000000000000000000, 0x1a4c4e095ece64e6ab89edada7e6e64aa20ac33e7beb2eb7e80000000000000000000000000000000000000000, 0x1cbbecd436a89342ce3f6be226265c42bbb300007116f2a05c0000000000000000000000000000000000000000, 0x1f5275baa4619d68e23d06d348cb2e4a8be2ac965d78ca33988000000000000000000000000000000000000000, 0x2212b5c231a4f5359ebc72a97fde5815e490daec841421912bb000000000000000000000000000000000000000, 0x24ffa6a5acbd3b2c88310d90340e22791c546bb647d439f8a3dc00000000000000000000000000000000000000, 0x281c5771dc9c054fdc8a1c66eff2b3fcf2e3783e6792836b537600000000000000000000000000000000000000, 0x2b6bd150ee7981e2e848b5e83e9b51a0d4752277cb92bac04f3b00000000000000000000000000000000000000]
theorem start37part0 : rangeCheck 0 8 (fun z=>StartOK z (s0.getD z 0) (Data.ends.getD 0 0))=true := by decide +kernel
theorem start37part8 : rangeCheck 8 8 (fun z=>StartOK z (s0.getD z 0) (Data.ends.getD 0 0))=true := by decide +kernel
theorem start37part16 : rangeCheck 16 8 (fun z=>StartOK z (s0.getD z 0) (Data.ends.getD 0 0))=true := by decide +kernel
theorem start37part24 : rangeCheck 24 8 (fun z=>StartOK z (s0.getD z 0) (Data.ends.getD 0 0))=true := by decide +kernel
theorem start37part32 : rangeCheck 32 6 (fun z=>StartOK z (s0.getD z 0) (Data.ends.getD 0 0))=true := by decide +kernel
theorem start37 : rangeCheck 0 38 (fun z=>StartOK z (s0.getD z 0) (Data.ends.getD 0 0))=true := (concatenate 0 32 6 (concatenate 0 16 16 (concatenate 0 8 8 start37part0 start37part8) (concatenate 16 8 8 start37part16 start37part24)) start37part32)
theorem rr37part0 : rangeCheck 0 3 (fun z=>rootRowOK z Data.a s10 sums37)=true := by decide +kernel
theorem rr37part3 : rangeCheck 3 3 (fun z=>rootRowOK z Data.a s10 sums37)=true := by decide +kernel
theorem rr37part6 : rangeCheck 6 3 (fun z=>rootRowOK z Data.a s10 sums37)=true := by decide +kernel
theorem rr37part9 : rangeCheck 9 3 (fun z=>rootRowOK z Data.a s10 sums37)=true := by decide +kernel
theorem rr37part12 : rangeCheck 12 3 (fun z=>rootRowOK z Data.a s10 sums37)=true := by decide +kernel
theorem rr37part15 : rangeCheck 15 3 (fun z=>rootRowOK z Data.a s10 sums37)=true := by decide +kernel
theorem rr37part18 : rangeCheck 18 3 (fun z=>rootRowOK z Data.a s10 sums37)=true := by decide +kernel
theorem rr37part21 : rangeCheck 21 3 (fun z=>rootRowOK z Data.a s10 sums37)=true := by decide +kernel
theorem rr37part24 : rangeCheck 24 3 (fun z=>rootRowOK z Data.a s10 sums37)=true := by decide +kernel
theorem rr37part27 : rangeCheck 27 3 (fun z=>rootRowOK z Data.a s10 sums37)=true := by decide +kernel
theorem rr37part30 : rangeCheck 30 3 (fun z=>rootRowOK z Data.a s10 sums37)=true := by decide +kernel
theorem rr37part33 : rangeCheck 33 3 (fun z=>rootRowOK z Data.a s10 sums37)=true := by decide +kernel
theorem rr37part36 : rangeCheck 36 2 (fun z=>rootRowOK z Data.a s10 sums37)=true := by decide +kernel
theorem rr37 : rangeCheck 0 38 (fun z=>rootRowOK z Data.a s10 sums37)=true := (concatenate 0 24 14 (concatenate 0 12 12 (concatenate 0 6 6 (concatenate 0 3 3 rr37part0 rr37part3) (concatenate 6 3 3 rr37part6 rr37part9)) (concatenate 12 6 6 (concatenate 12 3 3 rr37part12 rr37part15) (concatenate 18 3 3 rr37part18 rr37part21))) (concatenate 24 12 2 (concatenate 24 6 6 (concatenate 24 3 3 rr37part24 rr37part27) (concatenate 30 3 3 rr37part30 rr37part33)) rr37part36))
theorem root37 : rootRaw 37 Data.p Data.a s10=4699613975264284543408068120709213367 := by
  rw [root_rows 37 Data.p Data.a s10 sums37 (fun z hz=>checked_range rr37 (by omega) (by omega))]
  decide +kernel
theorem replay_37 : inside 37=4699613975264284543408068120709213367 := by
  have ok:=setup48.down (by decide : 37≤48)
  let p:=bins 16 37
  let k:=kernels p 37
  have hp : WeightsCorrect 37 p Data.p:=fun z hz j _=>weights_full Data.p ok.weights z hz j
  have hk:=kernel_correct (by decide : 37≤113) Data.p Data.rows Data.cols ok.weights ok.kernel
  have h0:=start_correct 37 s0 (Data.ends.getD 0 0) ok.term (fun z hz=>checked_range start37 (by omega) (by omega))
  have run1:=mat_step (by decide : 37≤113) p k Data.p s0 d1 t1 s1 Data.cols hp hk h1
  have run2:=mat_step (by decide : 37≤113) p k Data.p s1 d2 t2 s2 Data.cols hp hk h2
  have run3:=mat_step (by decide : 37≤113) p k Data.p s2 d3 t3 s3 Data.cols hp hk h3
  have run4:=mat_step (by decide : 37≤113) p k Data.p s3 d4 t4 s4 Data.cols hp hk h4
  have run5:=mat_step (by decide : 37≤113) p k Data.p s4 d5 t5 s5 Data.cols hp hk h5
  have run6:=mat_step (by decide : 37≤113) p k Data.p s5 d6 t6 s6 Data.cols hp hk h6
  have run7:=mat_step (by decide : 37≤113) p k Data.p s6 d7 t7 s7 Data.cols hp hk h7
  have run8:=mat_step (by decide : 37≤113) p k Data.p s7 d8 t8 s8 Data.cols hp hk h8
  have run9:=mat_step (by decide : 37≤113) p k Data.p s8 d9 t9 s9 Data.cols hp hk h9
  have run10:=mat_step (by decide : 37≤113) p k Data.p s9 d10 t10 s10 Data.cols hp hk h10
  change initial 37 p (bins 4 37) (iterate 37 p k 10 (termRows (bins 8 37) 37))=_
  change termRows (bins 8 37) 37=matrix 37 s0 at h0
  rw [h0]
  simp only [iterate]
  rw [run1, run2, run3, run4, run5, run6, run7, run8, run9, run10]
  exact (root_correct Data.p Data.a s10 ok.weights ok.initial).trans root37
end ShrincsGolfCandidate.Sparse2928.Numeric
#print axioms ShrincsGolfCandidate.Sparse2928.Numeric.replay_37

namespace ShrincsGolfCandidate.Sparse2928.Numeric
open Lane Q038R10S
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 1500000
def sums38 : Vec := #[0x0, 0x5809282a17dcbf037b312cd7cc0b80000000000000000000000000000000000000000000000000000000, 0x6e7712a1d1acb6db7e4f9ebe7872bf90000000000000000000000000000000000000000000000000000000, 0x2cb155c944ecfc0d397c01acee5153ff4000000000000000000000000000000000000000000000000000000, 0x901e15b09b100377f0306236e1dcca245000000000000000000000000000000000000000000000000000000, 0x1543860b7732d6503a0a0a93efe58df020c00000000000000000000000000000000000000000000000000000, 0x29e5fb148f6a31440ff14a4710f9ebe131d00000000000000000000000000000000000000000000000000000, 0x494b67dfb5c9d57bbc9411146bf80eeb12540000000000000000000000000000000000000000000000000000, 0x75cf16039d2fd7ea4fa0a8fc5046cfd0f19e0000000000000000000000000000000000000000000000000000, 0xb1b795714ecb88e7fdb32fdc4da8bba8f8e60000000000000000000000000000000000000000000000000000, 0xff2d1d35b35fdebfca2a2e1a9a7bcf1c32ec0000000000000000000000000000000000000000000000000000, 0x160333fa04f4cc26af1a82341ea59bb686714a000000000000000000000000000000000000000000000000000, 0x1d6a5257406c3c7b785aabf20eeb34fbb88952600000000000000000000000000000000000000000000000000, 0x26433a66033b51cc4440517ee86cb10d61bd4f180000000000000000000000000000000000000000000000000, 0x30a64b7bba7158a12b34994cb148a9c11f89a8800000000000000000000000000000000000000000000000000, 0x3ca93cc27e09f1ff32e179e1175200da8f59b2714000000000000000000000000000000000000000000000000, 0x4a5f2e15ffc8a1690b3a517da39032091caa51ab0000000000000000000000000000000000000000000000000, 0x59d8c1fd3dc0a12a5fee8d42d79bc17b215f43813c00000000000000000000000000000000000000000000000, 0x6b2441a915eb4df249fb1c8c0d0fc03db864d59cd600000000000000000000000000000000000000000000000, 0x7e4dcea1cdd049d7062d0de91132d0ea2d61016d01c0000000000000000000000000000000000000000000000, 0x935fa82c18ab7d031187817fdbbea93f21bc1a9a1c90000000000000000000000000000000000000000000000, 0xaa628bcbaca4ad4768dccb8057799aef249cbe414cfc000000000000000000000000000000000000000000000, 0xc35e3812b66beee3837ab16f828ab47cb1c7693bc738000000000000000000000000000000000000000000000, 0xde5a16ca7edbb7aa02bb38f0c7b42041c2b7927284e4400000000000000000000000000000000000000000000, 0xfb5e0f77a9c3f7da449d2fab8d92c0b8f80dd50ee3cf300000000000000000000000000000000000000000000, 0x11a737db7176789b642f4afa0d4cb118715ddc84567ed180000000000000000000000000000000000000000000, 0x13ba640b0a31324c6b8c9f7696489fe05e354b11a6b81b30000000000000000000000000000000000000000000, 0x15f05d2d521d0bcbfd562e7e56e0b113293b221ff4a14d24000000000000000000000000000000000000000000, 0x184a65443bf4907d2b66bbf6002331f093f033220e4e159a000000000000000000000000000000000000000000, 0x1aca16f57585aabf1c611ecc42309ff887fdad70eeac486d400000000000000000000000000000000000000000, 0x1d716fe852eeaf41d6dbeb4f7f88f1b80d504aa0ab2072c1500000000000000000000000000000000000000000, 0x2042d5d0eebebed2207f3f711cb5037b1a7a990a3387d5f3640000000000000000000000000000000000000000, 0x2341150e191ab713282868943872e171f0a21160ed0dd188030000000000000000000000000000000000000000, 0x266f582d156c37d22fc2941054a3bfd3ad101d0e38288a24064000000000000000000000000000000000000000, 0x29d11827e5ccf14f154dfc93d455989acf7620e09cd5d21f471000000000000000000000000000000000000000, 0x2d6a05bba62fee3d86744f77d39b11c5eb3e95b775c725935c1c00000000000000000000000000000000000000, 0x313decb6e7d8ce2bea53a24180f1e756514e8313ef9a881c7b6400000000000000000000000000000000000000, 0x355092904b16e5a37bcbf6448ba7740bd30ba37879a17c07148cc0000000000000000000000000000000000000, 0x39a591eaa3870ad068e4dcbc64bed7d56c68408f01db33e77b5d80000000000000000000000000000000000000]
theorem start38part0 : rangeCheck 0 8 (fun z=>StartOK z (s0.getD z 0) (Data.ends.getD 0 0))=true := by decide +kernel
theorem start38part8 : rangeCheck 8 8 (fun z=>StartOK z (s0.getD z 0) (Data.ends.getD 0 0))=true := by decide +kernel
theorem start38part16 : rangeCheck 16 8 (fun z=>StartOK z (s0.getD z 0) (Data.ends.getD 0 0))=true := by decide +kernel
theorem start38part24 : rangeCheck 24 8 (fun z=>StartOK z (s0.getD z 0) (Data.ends.getD 0 0))=true := by decide +kernel
theorem start38part32 : rangeCheck 32 7 (fun z=>StartOK z (s0.getD z 0) (Data.ends.getD 0 0))=true := by decide +kernel
theorem start38 : rangeCheck 0 39 (fun z=>StartOK z (s0.getD z 0) (Data.ends.getD 0 0))=true := (concatenate 0 32 7 (concatenate 0 16 16 (concatenate 0 8 8 start38part0 start38part8) (concatenate 16 8 8 start38part16 start38part24)) start38part32)
theorem rr38part0 : rangeCheck 0 3 (fun z=>rootRowOK z Data.a s10 sums38)=true := by decide +kernel
theorem rr38part3 : rangeCheck 3 3 (fun z=>rootRowOK z Data.a s10 sums38)=true := by decide +kernel
theorem rr38part6 : rangeCheck 6 3 (fun z=>rootRowOK z Data.a s10 sums38)=true := by decide +kernel
theorem rr38part9 : rangeCheck 9 3 (fun z=>rootRowOK z Data.a s10 sums38)=true := by decide +kernel
theorem rr38part12 : rangeCheck 12 3 (fun z=>rootRowOK z Data.a s10 sums38)=true := by decide +kernel
theorem rr38part15 : rangeCheck 15 3 (fun z=>rootRowOK z Data.a s10 sums38)=true := by decide +kernel
theorem rr38part18 : rangeCheck 18 3 (fun z=>rootRowOK z Data.a s10 sums38)=true := by decide +kernel
theorem rr38part21 : rangeCheck 21 3 (fun z=>rootRowOK z Data.a s10 sums38)=true := by decide +kernel
theorem rr38part24 : rangeCheck 24 3 (fun z=>rootRowOK z Data.a s10 sums38)=true := by decide +kernel
theorem rr38part27 : rangeCheck 27 3 (fun z=>rootRowOK z Data.a s10 sums38)=true := by decide +kernel
theorem rr38part30 : rangeCheck 30 3 (fun z=>rootRowOK z Data.a s10 sums38)=true := by decide +kernel
theorem rr38part33 : rangeCheck 33 3 (fun z=>rootRowOK z Data.a s10 sums38)=true := by decide +kernel
theorem rr38part36 : rangeCheck 36 3 (fun z=>rootRowOK z Data.a s10 sums38)=true := by decide +kernel
theorem rr38 : rangeCheck 0 39 (fun z=>rootRowOK z Data.a s10 sums38)=true := (concatenate 0 24 15 (concatenate 0 12 12 (concatenate 0 6 6 (concatenate 0 3 3 rr38part0 rr38part3) (concatenate 6 3 3 rr38part6 rr38part9)) (concatenate 12 6 6 (concatenate 12 3 3 rr38part12 rr38part15) (concatenate 18 3 3 rr38part18 rr38part21))) (concatenate 24 12 3 (concatenate 24 6 6 (concatenate 24 3 3 rr38part24 rr38part27) (concatenate 30 3 3 rr38part30 rr38part33)) rr38part36))
theorem root38 : rootRaw 38 Data.p Data.a s10=6220208591216029637625843364665709449 := by
  rw [root_rows 38 Data.p Data.a s10 sums38 (fun z hz=>checked_range rr38 (by omega) (by omega))]
  decide +kernel
theorem replay_38 : inside 38=6220208591216029637625843364665709449 := by
  have ok:=setup48.down (by decide : 38≤48)
  let p:=bins 16 38
  let k:=kernels p 38
  have hp : WeightsCorrect 38 p Data.p:=fun z hz j _=>weights_full Data.p ok.weights z hz j
  have hk:=kernel_correct (by decide : 38≤113) Data.p Data.rows Data.cols ok.weights ok.kernel
  have h0:=start_correct 38 s0 (Data.ends.getD 0 0) ok.term (fun z hz=>checked_range start38 (by omega) (by omega))
  have run1:=mat_step (by decide : 38≤113) p k Data.p s0 d1 t1 s1 Data.cols hp hk h1
  have run2:=mat_step (by decide : 38≤113) p k Data.p s1 d2 t2 s2 Data.cols hp hk h2
  have run3:=mat_step (by decide : 38≤113) p k Data.p s2 d3 t3 s3 Data.cols hp hk h3
  have run4:=mat_step (by decide : 38≤113) p k Data.p s3 d4 t4 s4 Data.cols hp hk h4
  have run5:=mat_step (by decide : 38≤113) p k Data.p s4 d5 t5 s5 Data.cols hp hk h5
  have run6:=mat_step (by decide : 38≤113) p k Data.p s5 d6 t6 s6 Data.cols hp hk h6
  have run7:=mat_step (by decide : 38≤113) p k Data.p s6 d7 t7 s7 Data.cols hp hk h7
  have run8:=mat_step (by decide : 38≤113) p k Data.p s7 d8 t8 s8 Data.cols hp hk h8
  have run9:=mat_step (by decide : 38≤113) p k Data.p s8 d9 t9 s9 Data.cols hp hk h9
  have run10:=mat_step (by decide : 38≤113) p k Data.p s9 d10 t10 s10 Data.cols hp hk h10
  change initial 38 p (bins 4 38) (iterate 38 p k 10 (termRows (bins 8 38) 38))=_
  change termRows (bins 8 38) 38=matrix 38 s0 at h0
  rw [h0]
  simp only [iterate]
  rw [run1, run2, run3, run4, run5, run6, run7, run8, run9, run10]
  exact (root_correct Data.p Data.a s10 ok.weights ok.initial).trans root38
end ShrincsGolfCandidate.Sparse2928.Numeric
#print axioms ShrincsGolfCandidate.Sparse2928.Numeric.replay_38

namespace ShrincsGolfCandidate.Sparse2928.Numeric
open Lane Q039R10S
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 1500000
def sums39 : Vec := #[0x0, 0x6c23bf45dd727571ecda11a280d600000000000000000000000000000000000000000000000000000000, 0x86f30791711cef0fad72dfb9d2bff960000000000000000000000000000000000000000000000000000000, 0x36931eacae9c761a9040b7e0f83390910000000000000000000000000000000000000000000000000000000, 0xaff1522a91db2502bf1b17cd2e88cb614000000000000000000000000000000000000000000000000000000, 0x19f4910f19bbf98d79bbf2994a314d8990800000000000000000000000000000000000000000000000000000, 0x33230f0764e6d8c8b2cce95993ce6f0c70c00000000000000000000000000000000000000000000000000000, 0x5972e0cea20dc3f8d33c589209141933edd80000000000000000000000000000000000000000000000000000, 0x8fc41682819323fc72b917cf45ce2496b3230000000000000000000000000000000000000000000000000000, 0xd8dda73d2730c75b6eed94dfffda50f96334c000000000000000000000000000000000000000000000000000, 0x13761c0ebe0b861c40e99a12f6b2f9ffa5f3a3000000000000000000000000000000000000000000000000000, 0x1adc62313291d9592b0f30d2b19b3161600b45000000000000000000000000000000000000000000000000000, 0x23e4f8ba864a5697a2ff7e89f84d9e09048998800000000000000000000000000000000000000000000000000, 0x2eb0f6775ef3994e01575ca537ddfb0ded9700e80000000000000000000000000000000000000000000000000, 0x3b5e321db138d69978f460ac2e45a6fca1ed62490000000000000000000000000000000000000000000000000, 0x4a07498c25d16038f55b286139e88107273bd50e4000000000000000000000000000000000000000000000000, 0x5ac3b63d790bd815b4dd99d00e7da84aae030ddcf000000000000000000000000000000000000000000000000, 0x6da7eccd093ed3e8c960ccae2b11455e5cdd57896800000000000000000000000000000000000000000000000, 0x82c588af5a1fe3b778b0cb9c15c96fd3cbdb49912300000000000000000000000000000000000000000000000, 0x9a2b889fef76e21088b4f1e1e83ce8651a8420c87b00000000000000000000000000000000000000000000000, 0xb3e6a32ba5f6c0f77b66f3f2fb8906898bc07ae2a660000000000000000000000000000000000000000000000, 0xd001bc6b07c3f452dd0d168a92e76093b6d1a03b5ea0000000000000000000000000000000000000000000000, 0xee8685be9cf409fe9d21ecf83c08b468bc39315ddf30000000000000000000000000000000000000000000000, 0x10f7e4dc3ee0366306374c75c1576b40cb9b60fe4d41f400000000000000000000000000000000000000000000, 0x132f301cabc3929be6172e01d0c12d43c5007a97551a3400000000000000000000000000000000000000000000, 0x158f05b51b2229deef4c774ac902bd6c86d088f03ed57f40000000000000000000000000000000000000000000, 0x181852c6bfa484d6fde944747b6343ff6f3feac1db00aaf0000000000000000000000000000000000000000000, 0x1acc4b68de74a6fae5fafd565a4984abfd91812af07b2ff8000000000000000000000000000000000000000000, 0x1dac7f14bba707d84061334a07113208f8ab700d05d08206000000000000000000000000000000000000000000, 0x20baea310584ab71954585c6e201c94236b64b4725950efb400000000000000000000000000000000000000000, 0x23fa02d5f708703e167d3e5378d049934ebcbe6f63f73f25b00000000000000000000000000000000000000000, 0x276cbf10d7e65e59b6c2b56b0d3249ddfe7080b08c292f4df80000000000000000000000000000000000000000, 0x2b16934bd56e4a16020ac9b97bb2f6dfc130d78294efbcc6940000000000000000000000000000000000000000, 0x2efb6804a8cb7a2279555c999e53c5f689a22e198393b39fe20000000000000000000000000000000000000000, 0x331f869b034798106221d6554ae157c4151da5b3092f43bb89e000000000000000000000000000000000000000, 0x37877da6fe615d6b2fc4b8856e3084690f4e7eb1a1bee85d61e400000000000000000000000000000000000000, 0x3c37fde78457d734f4fd98cf62de7bb39142fb83cd9e27427f9f00000000000000000000000000000000000000, 0x4135b1625c335d1ad0ceca8fc62bfe0449c77a959dfd980b20d500000000000000000000000000000000000000, 0x46850eb80bf3c76e88d3ee0f0d5a9a450178da626f04d262459bb0000000000000000000000000000000000000, 0x4c2a2aee0363d8215463cff5d70c93b3d78424263efd5dcb6a6a00000000000000000000000000000000000000]
theorem start39part0 : rangeCheck 0 8 (fun z=>StartOK z (s0.getD z 0) (Data.ends.getD 0 0))=true := by decide +kernel
theorem start39part8 : rangeCheck 8 8 (fun z=>StartOK z (s0.getD z 0) (Data.ends.getD 0 0))=true := by decide +kernel
theorem start39part16 : rangeCheck 16 8 (fun z=>StartOK z (s0.getD z 0) (Data.ends.getD 0 0))=true := by decide +kernel
theorem start39part24 : rangeCheck 24 8 (fun z=>StartOK z (s0.getD z 0) (Data.ends.getD 0 0))=true := by decide +kernel
theorem start39part32 : rangeCheck 32 8 (fun z=>StartOK z (s0.getD z 0) (Data.ends.getD 0 0))=true := by decide +kernel
theorem start39 : rangeCheck 0 40 (fun z=>StartOK z (s0.getD z 0) (Data.ends.getD 0 0))=true := (concatenate 0 32 8 (concatenate 0 16 16 (concatenate 0 8 8 start39part0 start39part8) (concatenate 16 8 8 start39part16 start39part24)) start39part32)
theorem rr39part0 : rangeCheck 0 3 (fun z=>rootRowOK z Data.a s10 sums39)=true := by decide +kernel
theorem rr39part3 : rangeCheck 3 3 (fun z=>rootRowOK z Data.a s10 sums39)=true := by decide +kernel
theorem rr39part6 : rangeCheck 6 3 (fun z=>rootRowOK z Data.a s10 sums39)=true := by decide +kernel
theorem rr39part9 : rangeCheck 9 3 (fun z=>rootRowOK z Data.a s10 sums39)=true := by decide +kernel
theorem rr39part12 : rangeCheck 12 3 (fun z=>rootRowOK z Data.a s10 sums39)=true := by decide +kernel
theorem rr39part15 : rangeCheck 15 3 (fun z=>rootRowOK z Data.a s10 sums39)=true := by decide +kernel
theorem rr39part18 : rangeCheck 18 3 (fun z=>rootRowOK z Data.a s10 sums39)=true := by decide +kernel
theorem rr39part21 : rangeCheck 21 3 (fun z=>rootRowOK z Data.a s10 sums39)=true := by decide +kernel
theorem rr39part24 : rangeCheck 24 3 (fun z=>rootRowOK z Data.a s10 sums39)=true := by decide +kernel
theorem rr39part27 : rangeCheck 27 3 (fun z=>rootRowOK z Data.a s10 sums39)=true := by decide +kernel
theorem rr39part30 : rangeCheck 30 3 (fun z=>rootRowOK z Data.a s10 sums39)=true := by decide +kernel
theorem rr39part33 : rangeCheck 33 3 (fun z=>rootRowOK z Data.a s10 sums39)=true := by decide +kernel
theorem rr39part36 : rangeCheck 36 3 (fun z=>rootRowOK z Data.a s10 sums39)=true := by decide +kernel
theorem rr39part39 : rangeCheck 39 1 (fun z=>rootRowOK z Data.a s10 sums39)=true := by decide +kernel
theorem rr39 : rangeCheck 0 40 (fun z=>rootRowOK z Data.a s10 sums39)=true := (concatenate 0 24 16 (concatenate 0 12 12 (concatenate 0 6 6 (concatenate 0 3 3 rr39part0 rr39part3) (concatenate 6 3 3 rr39part6 rr39part9)) (concatenate 12 6 6 (concatenate 12 3 3 rr39part12 rr39part15) (concatenate 18 3 3 rr39part18 rr39part21))) (concatenate 24 12 4 (concatenate 24 6 6 (concatenate 24 3 3 rr39part24 rr39part27) (concatenate 30 3 3 rr39part30 rr39part33)) (concatenate 36 3 1 rr39part36 rr39part39)))
theorem root39 : rootRaw 39 Data.p Data.a s10=8186390184357379272414810653176948108 := by
  rw [root_rows 39 Data.p Data.a s10 sums39 (fun z hz=>checked_range rr39 (by omega) (by omega))]
  decide +kernel
theorem replay_39 : inside 39=8186390184357379272414810653176948108 := by
  have ok:=setup48.down (by decide : 39≤48)
  let p:=bins 16 39
  let k:=kernels p 39
  have hp : WeightsCorrect 39 p Data.p:=fun z hz j _=>weights_full Data.p ok.weights z hz j
  have hk:=kernel_correct (by decide : 39≤113) Data.p Data.rows Data.cols ok.weights ok.kernel
  have h0:=start_correct 39 s0 (Data.ends.getD 0 0) ok.term (fun z hz=>checked_range start39 (by omega) (by omega))
  have run1:=mat_step (by decide : 39≤113) p k Data.p s0 d1 t1 s1 Data.cols hp hk h1
  have run2:=mat_step (by decide : 39≤113) p k Data.p s1 d2 t2 s2 Data.cols hp hk h2
  have run3:=mat_step (by decide : 39≤113) p k Data.p s2 d3 t3 s3 Data.cols hp hk h3
  have run4:=mat_step (by decide : 39≤113) p k Data.p s3 d4 t4 s4 Data.cols hp hk h4
  have run5:=mat_step (by decide : 39≤113) p k Data.p s4 d5 t5 s5 Data.cols hp hk h5
  have run6:=mat_step (by decide : 39≤113) p k Data.p s5 d6 t6 s6 Data.cols hp hk h6
  have run7:=mat_step (by decide : 39≤113) p k Data.p s6 d7 t7 s7 Data.cols hp hk h7
  have run8:=mat_step (by decide : 39≤113) p k Data.p s7 d8 t8 s8 Data.cols hp hk h8
  have run9:=mat_step (by decide : 39≤113) p k Data.p s8 d9 t9 s9 Data.cols hp hk h9
  have run10:=mat_step (by decide : 39≤113) p k Data.p s9 d10 t10 s10 Data.cols hp hk h10
  change initial 39 p (bins 4 39) (iterate 39 p k 10 (termRows (bins 8 39) 39))=_
  change termRows (bins 8 39) 39=matrix 39 s0 at h0
  rw [h0]
  simp only [iterate]
  rw [run1, run2, run3, run4, run5, run6, run7, run8, run9, run10]
  exact (root_correct Data.p Data.a s10 ok.weights ok.initial).trans root39
end ShrincsGolfCandidate.Sparse2928.Numeric
#print axioms ShrincsGolfCandidate.Sparse2928.Numeric.replay_39
