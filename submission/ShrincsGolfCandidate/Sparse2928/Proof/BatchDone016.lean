import ShrincsGolfCandidate.Sparse2928.Proof.BatchQ016
import ShrincsGolfCandidate.Sparse2928.Proof.NumericGlobal66
import ShrincsGolfCandidate.Sparse2928.Proof.NumericRootRows

set_option Elab.async false

namespace ShrincsGolfCandidate.Sparse2928.Numeric
open Lane Q064R10S
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 1500000
def sums64 : Vec := #[0x0, 0x1b8cdc4a8cb943287eb7a388de4c0280000000000000000000000000000000000000000000000000000000, 0x1f8d0ea5ff1aec0eb2ea24450f7e0ba380000000000000000000000000000000000000000000000000000000, 0xcaaced6c7b5375c89fbd012a3f1cc8669c000000000000000000000000000000000000000000000000000000, 0x28ae725e1c48d0c3312255c8300d1c7596e000000000000000000000000000000000000000000000000000000, 0x5fc598dd3112e03bcb82fbc421be7632059c00000000000000000000000000000000000000000000000000000, 0xbc55403435204fcc881da2ec32a6c070ee6200000000000000000000000000000000000000000000000000000, 0x148fb39128ac0c7f835847871f9e937b9b11940000000000000000000000000000000000000000000000000000, 0x2103e5d297d0086347a155e14a5a786fe1c0fd0000000000000000000000000000000000000000000000000000, 0x31c550b9189922961bef4b1c2c2b6a3f084ef44000000000000000000000000000000000000000000000000000, 0x476fd8c2726870931f1e8f5694d4c16f5618cd3000000000000000000000000000000000000000000000000000, 0x62964560921705dc9eb6e0b15a4844960db2d4b800000000000000000000000000000000000000000000000000, 0x83c14c780888c0dd97415b8623655bd1b1241fde00000000000000000000000000000000000000000000000000, 0xab6f17dbc174fa84d5aa89915c7fbd00500e7d6000000000000000000000000000000000000000000000000000, 0xda1321543dbd1ec122bba72e2a72f2c1c2b5504330000000000000000000000000000000000000000000000000, 0x110164af3da4f40005257bd564827d6e5cefb407aa0000000000000000000000000000000000000000000000000, 0x14dd722f1e31c7d5bc8d76edf3294d74b75f5f08262000000000000000000000000000000000000000000000000, 0x193aa4ceac7d9ae086028126794fedd6f519e01a181c00000000000000000000000000000000000000000000000, 0x1e1db167ce49953b3cac8bc3251fe9f0a01ca9afc00500000000000000000000000000000000000000000000000, 0x238ac49de428024ec13c26f6e1a8b11ec42ae059986280000000000000000000000000000000000000000000000, 0x298595c136ff22c98f95dc6681a61f5fa0aa0ac9d6a510000000000000000000000000000000000000000000000, 0x301181b03a10a117b4a25495946d0fae98197a48eb9448000000000000000000000000000000000000000000000, 0x3731aff076f4f53d79c17e0461c80a06ad8e0c245e9c47000000000000000000000000000000000000000000000, 0x3ee943a09d77854fd01da08e55cb6aadbada7749f028e3800000000000000000000000000000000000000000000, 0x473b98bda32684b7c769b0c6dd5563333799e3b8da4157f00000000000000000000000000000000000000000000, 0x502c8c9ada5412130e8aaae2b44db694a95b9b117e09ebb00000000000000000000000000000000000000000000, 0x59c0ce965d88bed239c731eae443bf2121dcd6b7d96fa0850000000000000000000000000000000000000000000, 0x63fe3445488e39658507247a45b7a6202828948cf896d5440000000000000000000000000000000000000000000, 0x6eec0ad5a2a66d1499e30dbf4753b62439b685b9acb2698d2000000000000000000000000000000000000000000, 0x7a935e742c1c3e939c44c26a10417ca90fec1973b8e00b7fc400000000000000000000000000000000000000000, 0x86ff304c217d6cbdf946b3ff75305a14378f8d6dd2eef95a4a00000000000000000000000000000000000000000, 0x943c94469b8625aec4d1a2feff72b208d58d12f1c1c2861bfac0000000000000000000000000000000000000000, 0xa25ab0fc162b922ea08231479a3b2bbe57c635e91720a184fc70000000000000000000000000000000000000000, 0xb16a9e33134bf657f326566b5758f8c9f39cb2b83d2f547df208000000000000000000000000000000000000000, 0xc17f2097c3db530cc550401f1d6eed76e5e2e846c0732ebdcebc000000000000000000000000000000000000000, 0xd2ac43d5c9f7d1773db949dad09d20f16ba3fd0fc3d1d43d750b000000000000000000000000000000000000000, 0xe506d6a8d628e114bbf669b0277806710bb908a847f0ba2fbcb3300000000000000000000000000000000000000, 0xf8a3ce9b4f8cd3e71c2cff809bad8f2b182a1f465571e41a4daa4c0000000000000000000000000000000000000, 0x10d979ad6f15815ce555f367933cc5c3edc798692fd3a266869d0800000000000000000000000000000000000000, 0x123f56e849d7d67e8e209f005e079cf49e3a29152f7625ec78e87530000000000000000000000000000000000000, 0x13bce8bb0e2113d84f3dfe211a01a56470a49e44dc5205d64f8e87fd000000000000000000000000000000000000, 0x1553197837d2e6d8d168a45e54fd7bf473f40efdddba6d06730abf4a000000000000000000000000000000000000, 0x17029ffe06c64c4da76644a1b727590ab25c8413d003737bc8e50fdf700000000000000000000000000000000000, 0x18cbf7959cb6b9aaa5033c93d2d08ae25fd47132c0bba1d6efa67208e80000000000000000000000000000000000, 0x1aaf59ad28190305b431b57dc5cb0814fff1bbe98242f76f8aaf249c860000000000000000000000000000000000, 0x1cacb9a750404c7711b798561dfc1d3677003744097da2194b11fb09068000000000000000000000000000000000, 0x1ec3c2dd180c8f371124aa7aa85aa6fd5c8347b55db73b15bf87c09fa7c000000000000000000000000000000000, 0x20f3d8d32e16513fc540032bdeefaf0ec8bab40916b0b54c6bd05b7cc9dc00000000000000000000000000000000, 0x233c1989c9c4156837fdabc5e84349f8b18a8617e0907d0aa70a52a026f200000000000000000000000000000000, 0x259b61b807fe2cfab53bd0f922c3488a8bd44daf8e9311d1a7795843ffef40000000000000000000000000000000, 0x281052b21286ade379fb1ba74f78d291d36dc3bccee1acea5a4a1f028c8060000000000000000000000000000000, 0x2a9959acac65bc6038f6d6ae0bc836ce2a1b443a6ce8d1cc15e007c38ca584000000000000000000000000000000, 0x2d34b8091782725e46ae07e1531adb7238aabd9691a8d1d3dcf04e7281c377000000000000000000000000000000, 0x2fe08c516e2368445b46d1dd79ad4ae5cc3491ea1941cd2205329148ca4369400000000000000000000000000000, 0x329adb8f02969797d5c941c51d715cc6139569ce4431f5253110183e9cb294300000000000000000000000000000, 0x35619aa9775deed7e2c50059788a82c0b8a264d18d65ff6c7c3d6d6b6e39bbd40000000000000000000000000000, 0x3832b7854895b7f901bdde60e87c68d84442619dc32f31b8fb2b4fcebbf22cc90000000000000000000000000000, 0x3b0c21a29fc325f436e6e9275f81507cccc51acfdbb271af971e6e48dbc9e5b14000000000000000000000000000, 0x3debd208bdd2095cbec8e1f982f7bb8fb8367bda8790a3bc9185b35ff5f4915ba000000000000000000000000000, 0x40cfd25652afabda6dc3e0402c57d5e00ffb5f5532b202687ac181660454c7a95800000000000000000000000000, 0x43b642db1c4db815063c9302e3b9e7031a8ceeca153c94ed82dbcde0edf4ed01b200000000000000000000000000, 0x469d5faa9924cb5bd6dbe3129fa5b4bdb0cfdf26c4159042f3cbc0a88794a5f46dc0000000000000000000000000, 0x498384a2139313aa61a90d3435b39b143cca01d5e6050ae6bad1593f7a861d697830000000000000000000000000, 0x4c6730658091442d882a4138e4be28b2e1d10bf87b6bfa92c51fdcb13278b64285a8000000000000000000000000, 0x4f47065e6e3b7ae97663137233283423ef6cce626e1d3fe94fd9d09f5b7d5e14e8d6000000000000000000000000]
theorem start64part0 : rangeCheck 0 8 (fun z=>StartOK z (s0.getD z 0) (Data.ends.getD 0 0))=true := by decide +kernel
theorem start64part8 : rangeCheck 8 8 (fun z=>StartOK z (s0.getD z 0) (Data.ends.getD 0 0))=true := by decide +kernel
theorem start64part16 : rangeCheck 16 8 (fun z=>StartOK z (s0.getD z 0) (Data.ends.getD 0 0))=true := by decide +kernel
theorem start64part24 : rangeCheck 24 8 (fun z=>StartOK z (s0.getD z 0) (Data.ends.getD 0 0))=true := by decide +kernel
theorem start64part32 : rangeCheck 32 8 (fun z=>StartOK z (s0.getD z 0) (Data.ends.getD 0 0))=true := by decide +kernel
theorem start64part40 : rangeCheck 40 8 (fun z=>StartOK z (s0.getD z 0) (Data.ends.getD 0 0))=true := by decide +kernel
theorem start64part48 : rangeCheck 48 8 (fun z=>StartOK z (s0.getD z 0) (Data.ends.getD 0 0))=true := by decide +kernel
theorem start64part56 : rangeCheck 56 8 (fun z=>StartOK z (s0.getD z 0) (Data.ends.getD 0 0))=true := by decide +kernel
theorem start64part64 : rangeCheck 64 1 (fun z=>StartOK z (s0.getD z 0) (Data.ends.getD 0 0))=true := by decide +kernel
theorem start64 : rangeCheck 0 65 (fun z=>StartOK z (s0.getD z 0) (Data.ends.getD 0 0))=true := (concatenate 0 64 1 (concatenate 0 32 32 (concatenate 0 16 16 (concatenate 0 8 8 start64part0 start64part8) (concatenate 16 8 8 start64part16 start64part24)) (concatenate 32 16 16 (concatenate 32 8 8 start64part32 start64part40) (concatenate 48 8 8 start64part48 start64part56))) start64part64)
theorem rr64part0 : rangeCheck 0 3 (fun z=>rootRowOK z Data.a s10 sums64)=true := by decide +kernel
theorem rr64part3 : rangeCheck 3 3 (fun z=>rootRowOK z Data.a s10 sums64)=true := by decide +kernel
theorem rr64part6 : rangeCheck 6 3 (fun z=>rootRowOK z Data.a s10 sums64)=true := by decide +kernel
theorem rr64part9 : rangeCheck 9 3 (fun z=>rootRowOK z Data.a s10 sums64)=true := by decide +kernel
theorem rr64part12 : rangeCheck 12 3 (fun z=>rootRowOK z Data.a s10 sums64)=true := by decide +kernel
theorem rr64part15 : rangeCheck 15 3 (fun z=>rootRowOK z Data.a s10 sums64)=true := by decide +kernel
theorem rr64part18 : rangeCheck 18 3 (fun z=>rootRowOK z Data.a s10 sums64)=true := by decide +kernel
theorem rr64part21 : rangeCheck 21 3 (fun z=>rootRowOK z Data.a s10 sums64)=true := by decide +kernel
theorem rr64part24 : rangeCheck 24 3 (fun z=>rootRowOK z Data.a s10 sums64)=true := by decide +kernel
theorem rr64part27 : rangeCheck 27 3 (fun z=>rootRowOK z Data.a s10 sums64)=true := by decide +kernel
theorem rr64part30 : rangeCheck 30 3 (fun z=>rootRowOK z Data.a s10 sums64)=true := by decide +kernel
theorem rr64part33 : rangeCheck 33 3 (fun z=>rootRowOK z Data.a s10 sums64)=true := by decide +kernel
theorem rr64part36 : rangeCheck 36 3 (fun z=>rootRowOK z Data.a s10 sums64)=true := by decide +kernel
theorem rr64part39 : rangeCheck 39 3 (fun z=>rootRowOK z Data.a s10 sums64)=true := by decide +kernel
theorem rr64part42 : rangeCheck 42 3 (fun z=>rootRowOK z Data.a s10 sums64)=true := by decide +kernel
theorem rr64part45 : rangeCheck 45 3 (fun z=>rootRowOK z Data.a s10 sums64)=true := by decide +kernel
theorem rr64part48 : rangeCheck 48 3 (fun z=>rootRowOK z Data.a s10 sums64)=true := by decide +kernel
theorem rr64part51 : rangeCheck 51 3 (fun z=>rootRowOK z Data.a s10 sums64)=true := by decide +kernel
theorem rr64part54 : rangeCheck 54 3 (fun z=>rootRowOK z Data.a s10 sums64)=true := by decide +kernel
theorem rr64part57 : rangeCheck 57 3 (fun z=>rootRowOK z Data.a s10 sums64)=true := by decide +kernel
theorem rr64part60 : rangeCheck 60 3 (fun z=>rootRowOK z Data.a s10 sums64)=true := by decide +kernel
theorem rr64part63 : rangeCheck 63 2 (fun z=>rootRowOK z Data.a s10 sums64)=true := by decide +kernel
theorem rr64 : rangeCheck 0 65 (fun z=>rootRowOK z Data.a s10 sums64)=true := (concatenate 0 48 17 (concatenate 0 24 24 (concatenate 0 12 12 (concatenate 0 6 6 (concatenate 0 3 3 rr64part0 rr64part3) (concatenate 6 3 3 rr64part6 rr64part9)) (concatenate 12 6 6 (concatenate 12 3 3 rr64part12 rr64part15) (concatenate 18 3 3 rr64part18 rr64part21))) (concatenate 24 12 12 (concatenate 24 6 6 (concatenate 24 3 3 rr64part24 rr64part27) (concatenate 30 3 3 rr64part30 rr64part33)) (concatenate 36 6 6 (concatenate 36 3 3 rr64part36 rr64part39) (concatenate 42 3 3 rr64part42 rr64part45)))) (concatenate 48 12 5 (concatenate 48 6 6 (concatenate 48 3 3 rr64part48 rr64part51) (concatenate 54 3 3 rr64part54 rr64part57)) (concatenate 60 3 2 rr64part60 rr64part63)))
theorem root64 : rootRaw 64 Data.p Data.a s10=2078771680337480239497648225559042202318 := by
  rw [root_rows 64 Data.p Data.a s10 sums64 (fun z hz=>checked_range rr64 (by omega) (by omega))]
  decide +kernel
theorem replay_64 : inside 64=2078771680337480239497648225559042202318 := by
  have ok:=setup66.down (by decide : 64≤66)
  let p:=bins 16 64
  let k:=kernels p 64
  have hp : WeightsCorrect 64 p Data.p:=fun z hz j _=>weights_full Data.p ok.weights z hz j
  have hk:=kernel_correct (by decide : 64≤113) Data.p Data.rows Data.cols ok.weights ok.kernel
  have h0:=start_correct 64 s0 (Data.ends.getD 0 0) ok.term (fun z hz=>checked_range start64 (by omega) (by omega))
  have run1:=mat_step (by decide : 64≤113) p k Data.p s0 d1 t1 s1 Data.cols hp hk h1
  have run2:=mat_step (by decide : 64≤113) p k Data.p s1 d2 t2 s2 Data.cols hp hk h2
  have run3:=mat_step (by decide : 64≤113) p k Data.p s2 d3 t3 s3 Data.cols hp hk h3
  have run4:=mat_step (by decide : 64≤113) p k Data.p s3 d4 t4 s4 Data.cols hp hk h4
  have run5:=mat_step (by decide : 64≤113) p k Data.p s4 d5 t5 s5 Data.cols hp hk h5
  have run6:=mat_step (by decide : 64≤113) p k Data.p s5 d6 t6 s6 Data.cols hp hk h6
  have run7:=mat_step (by decide : 64≤113) p k Data.p s6 d7 t7 s7 Data.cols hp hk h7
  have run8:=mat_step (by decide : 64≤113) p k Data.p s7 d8 t8 s8 Data.cols hp hk h8
  have run9:=mat_step (by decide : 64≤113) p k Data.p s8 d9 t9 s9 Data.cols hp hk h9
  have run10:=mat_step (by decide : 64≤113) p k Data.p s9 d10 t10 s10 Data.cols hp hk h10
  change initial 64 p (bins 4 64) (iterate 64 p k 10 (termRows (bins 8 64) 64))=_
  change termRows (bins 8 64) 64=matrix 64 s0 at h0
  rw [h0]
  simp only [iterate]
  rw [run1, run2, run3, run4, run5, run6, run7, run8, run9, run10]
  exact (root_correct Data.p Data.a s10 ok.weights ok.initial).trans root64
end ShrincsGolfCandidate.Sparse2928.Numeric
#print axioms ShrincsGolfCandidate.Sparse2928.Numeric.replay_64

namespace ShrincsGolfCandidate.Sparse2928.Numeric
open Lane Q065R10S
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 1500000
def sums65 : Vec := #[0x0, 0x1fa49ac3d54278b49fe9a3078fb12100000000000000000000000000000000000000000000000000000000, 0x2428b70084f97de42980344d7d0437f840000000000000000000000000000000000000000000000000000000, 0xe83b370979b5ca026e02be108f1c57042c000000000000000000000000000000000000000000000000000000, 0x2e9befb76eb59018f29366e805313e2834d000000000000000000000000000000000000000000000000000000, 0x6db8130bb2fe2a42de0d504e3da3b6e00bf800000000000000000000000000000000000000000000000000000, 0xd7bfac9554377e92344b15db31b7f87b82f900000000000000000000000000000000000000000000000000000, 0x178db71a07c026196d0960c0be630540cf3c800000000000000000000000000000000000000000000000000000, 0x25d1a021f2d042c72181fb38e0ef9711fbee5b0000000000000000000000000000000000000000000000000000, 0x3902e298419c728a3bc0af1ff9f6d5f81b048f0000000000000000000000000000000000000000000000000000, 0x51d419947f268e9b821a88dce499519dcd31ca3000000000000000000000000000000000000000000000000000, 0x70ed784361cf764050cc7acf0779d4bc56288c9c00000000000000000000000000000000000000000000000000, 0x96ebb297d3551e829856ab1c17dee89df65217d500000000000000000000000000000000000000000000000000, 0xc45f71614a35c7f64b1847a0b6d6a159bd0a448140000000000000000000000000000000000000000000000000, 0xf9cd293f4c987207c20fb034c6d8b9276549366b30000000000000000000000000000000000000000000000000, 0x137ad36722698baa1774527f08b6901e6175c093b2c000000000000000000000000000000000000000000000000, 0x17e6c2a6019b345b0376e14b6228b40fe9c6dc60f35000000000000000000000000000000000000000000000000, 0x1ce6b43d681668d4e666de1c9c86229e39d817a2565400000000000000000000000000000000000000000000000, 0x2280118eabf64470dfe15a61fac938b6daffc08961f700000000000000000000000000000000000000000000000, 0x28b7a87dcbdda49207717342afc6598542ba7cf51ee4c0000000000000000000000000000000000000000000000, 0x2f91c1107237febbcd77175d5253fab2157430738a51e0000000000000000000000000000000000000000000000, 0x37123c375d2d7a656f9b3c2343233f750c68ca80658eb0000000000000000000000000000000000000000000000, 0x3f3cbe507e0832dd065f5e5b43e54c66e18e58a342513f000000000000000000000000000000000000000000000, 0x4814e741a3f2d01b7b00b811d3fda76556a25bc5a717cc400000000000000000000000000000000000000000000, 0x519e98b8cd2077ab5ef5a18878b4ece899940db23aea5b000000000000000000000000000000000000000000000, 0x5bde49492722267ba7da43c9c403cfd7a953a2d633b8fd540000000000000000000000000000000000000000000, 0x66d96100225afaf22a8d791ec9bad02fab48c776d816124c0000000000000000000000000000000000000000000, 0x729699fc0c5ecdd48020b803e8d1ceb8d3de432761cff7658000000000000000000000000000000000000000000, 0x7f1e5dd790750530a7b627ec106f13952a7515e7fd98c38da000000000000000000000000000000000000000000, 0x8c7b17a9ea281cd76f3507d59e94d48f83bcb6380a8c6d8a3c00000000000000000000000000000000000000000, 0x9ab9721a5eff78b1db28d73798bef8b5005de06fbb636ea5ad00000000000000000000000000000000000000000, 0xa9e879a9535c29260720fa7776f43df1d7e89adab06bf7506800000000000000000000000000000000000000000, 0xba199cce322ee43ba7a03c06a353d3e8ee9fa57d237c4ab7c370000000000000000000000000000000000000000, 0xcb6085b8c64cf9484074590ccbe2a12c6392ee854994a2530848000000000000000000000000000000000000000, 0xddd2cc2c3013acfb8af97fac33f69e57f359fcec1356a9d5df54000000000000000000000000000000000000000, 0xf18780c42c30113fcff8c4e199cb2f1cf9a3a45fdf253a3e4193800000000000000000000000000000000000000, 0x1069695bc39d35f31b09ddc18146c2b19bac9eaab90f121abc412400000000000000000000000000000000000000, 0x11d182bc3599bdf198e34401e4f4eea482ecbd42f4130598550a1d00000000000000000000000000000000000000, 0x13523cb539905c023713d47f393ed07e482605431962284df731d030000000000000000000000000000000000000, 0x14ecf94484784e2ed9321bbd6f12d0cc90c94c0b7474485a9f91fdcc000000000000000000000000000000000000, 0x16a2f6df8be162ac9b33e2de8d482301b1bff4573b5b577911ca943c000000000000000000000000000000000000, 0x1875441f1ddba045aac8ac5cf7b1799cb54d46e98c2d061408662193400000000000000000000000000000000000, 0x1a64b4a96cecab49cc9476bfbd66aa83aac68e2ae135efd1e3bbf702f00000000000000000000000000000000000, 0x1c71d7d96b3bb9e9cf766658ec3e5fef2f730dace624b13ea2470fded80000000000000000000000000000000000, 0x1e9cf18650ee41c63afe47b2169381c8cb2c8d7149bece7b7a16467cc40000000000000000000000000000000000, 0x20e5f52e5192899c0ddc7426a9ce48bd95178bac491e02b4f2499d56f80000000000000000000000000000000000, 0x234c83a64746ac480fdf25272350d562ff3d28acec73bd4a7f6a3d64af4000000000000000000000000000000000, 0x25cfeb4fb60093e2a12308fb62a7de8efa33fddbef9be63f44f4b8b6bfa000000000000000000000000000000000, 0x286f2ab8e223b874ba096f4f2549be85c2c0b7a04cd77f677c2c57900ff700000000000000000000000000000000, 0x2b28f5713fa6dcd7656de260cf2de59c602cb826c75f63a115a8590f077480000000000000000000000000000000, 0x2dfbbac8357505cfad1181d5867b47995058f63cf6b94566ae0cde60e01370000000000000000000000000000000, 0x30e5ae1d9719754f12e366b63ced48a9817d2edcac3cdfb2445152d4874854000000000000000000000000000000, 0x33e4d06263f62e285e06b1632c9fa1dbb9874dadd22a3ad5ce48929136ce84000000000000000000000000000000, 0x36f6fa6509cd0ca225897e4f4e423544bbab079ae4a8bb5a12b3ca58997903000000000000000000000000000000, 0x3a19e7860aaa610874439476773443ff8eee0434dde613a22961fd41ab54eea00000000000000000000000000000, 0x3d4b4077bbdc2030236ad29c67017dfec3c2d925b5b5606f95826a9856d1e8240000000000000000000000000000, 0x4088a5b4fe190b56b49dad9b81f503dcdd7e0af2619ea235f3752cc2acf15dbc0000000000000000000000000000, 0x43cfb9666487c12ac9e2693c8d7a97e4c98127193520e4015a6727dbc403c723c000000000000000000000000000, 0x471e287a5bb998e4778cd3cc093ee4a159da9ccd0adeb34210871bbe779a10c5d000000000000000000000000000, 0x4a71b2c2aeac44aca2b8c32549687bb1f70761c9334ecec1a62ce2ef7e561aa45400000000000000000000000000, 0x4dc831f78c35bb7fb7d11bd1463f665e64477d9a4b4c2cb7319c18e9ae1e561a3000000000000000000000000000, 0x511f9f8d501e9bb8f1f4f8eb0f26704b3f34fb35d6cddf7d72246a6eecb39c81fd40000000000000000000000000, 0x5476195657fdcb5d4b454f8d88901d0f167acfd60ee15b0f876cb9435c897807f630000000000000000000000000, 0x57c9e4f4be3381bd2ea2b953e21803aa156053177bcac6f6b8666a2bfeded1717e18000000000000000000000000, 0x5b197228bf032fb8f052c073e3f55424fffbb4f1c1091f03795c8e666d87947c2012000000000000000000000000, 0x5e635c0fb39199792a5118164990907ce3291426e6ceac2b06cc9bb82f19e28e7131c00000000000000000000000]
theorem start65part0 : rangeCheck 0 8 (fun z=>StartOK z (s0.getD z 0) (Data.ends.getD 0 0))=true := by decide +kernel
theorem start65part8 : rangeCheck 8 8 (fun z=>StartOK z (s0.getD z 0) (Data.ends.getD 0 0))=true := by decide +kernel
theorem start65part16 : rangeCheck 16 8 (fun z=>StartOK z (s0.getD z 0) (Data.ends.getD 0 0))=true := by decide +kernel
theorem start65part24 : rangeCheck 24 8 (fun z=>StartOK z (s0.getD z 0) (Data.ends.getD 0 0))=true := by decide +kernel
theorem start65part32 : rangeCheck 32 8 (fun z=>StartOK z (s0.getD z 0) (Data.ends.getD 0 0))=true := by decide +kernel
theorem start65part40 : rangeCheck 40 8 (fun z=>StartOK z (s0.getD z 0) (Data.ends.getD 0 0))=true := by decide +kernel
theorem start65part48 : rangeCheck 48 8 (fun z=>StartOK z (s0.getD z 0) (Data.ends.getD 0 0))=true := by decide +kernel
theorem start65part56 : rangeCheck 56 8 (fun z=>StartOK z (s0.getD z 0) (Data.ends.getD 0 0))=true := by decide +kernel
theorem start65part64 : rangeCheck 64 2 (fun z=>StartOK z (s0.getD z 0) (Data.ends.getD 0 0))=true := by decide +kernel
theorem start65 : rangeCheck 0 66 (fun z=>StartOK z (s0.getD z 0) (Data.ends.getD 0 0))=true := (concatenate 0 64 2 (concatenate 0 32 32 (concatenate 0 16 16 (concatenate 0 8 8 start65part0 start65part8) (concatenate 16 8 8 start65part16 start65part24)) (concatenate 32 16 16 (concatenate 32 8 8 start65part32 start65part40) (concatenate 48 8 8 start65part48 start65part56))) start65part64)
theorem rr65part0 : rangeCheck 0 3 (fun z=>rootRowOK z Data.a s10 sums65)=true := by decide +kernel
theorem rr65part3 : rangeCheck 3 3 (fun z=>rootRowOK z Data.a s10 sums65)=true := by decide +kernel
theorem rr65part6 : rangeCheck 6 3 (fun z=>rootRowOK z Data.a s10 sums65)=true := by decide +kernel
theorem rr65part9 : rangeCheck 9 3 (fun z=>rootRowOK z Data.a s10 sums65)=true := by decide +kernel
theorem rr65part12 : rangeCheck 12 3 (fun z=>rootRowOK z Data.a s10 sums65)=true := by decide +kernel
theorem rr65part15 : rangeCheck 15 3 (fun z=>rootRowOK z Data.a s10 sums65)=true := by decide +kernel
theorem rr65part18 : rangeCheck 18 3 (fun z=>rootRowOK z Data.a s10 sums65)=true := by decide +kernel
theorem rr65part21 : rangeCheck 21 3 (fun z=>rootRowOK z Data.a s10 sums65)=true := by decide +kernel
theorem rr65part24 : rangeCheck 24 3 (fun z=>rootRowOK z Data.a s10 sums65)=true := by decide +kernel
theorem rr65part27 : rangeCheck 27 3 (fun z=>rootRowOK z Data.a s10 sums65)=true := by decide +kernel
theorem rr65part30 : rangeCheck 30 3 (fun z=>rootRowOK z Data.a s10 sums65)=true := by decide +kernel
theorem rr65part33 : rangeCheck 33 3 (fun z=>rootRowOK z Data.a s10 sums65)=true := by decide +kernel
theorem rr65part36 : rangeCheck 36 3 (fun z=>rootRowOK z Data.a s10 sums65)=true := by decide +kernel
theorem rr65part39 : rangeCheck 39 3 (fun z=>rootRowOK z Data.a s10 sums65)=true := by decide +kernel
theorem rr65part42 : rangeCheck 42 3 (fun z=>rootRowOK z Data.a s10 sums65)=true := by decide +kernel
theorem rr65part45 : rangeCheck 45 3 (fun z=>rootRowOK z Data.a s10 sums65)=true := by decide +kernel
theorem rr65part48 : rangeCheck 48 3 (fun z=>rootRowOK z Data.a s10 sums65)=true := by decide +kernel
theorem rr65part51 : rangeCheck 51 3 (fun z=>rootRowOK z Data.a s10 sums65)=true := by decide +kernel
theorem rr65part54 : rangeCheck 54 3 (fun z=>rootRowOK z Data.a s10 sums65)=true := by decide +kernel
theorem rr65part57 : rangeCheck 57 3 (fun z=>rootRowOK z Data.a s10 sums65)=true := by decide +kernel
theorem rr65part60 : rangeCheck 60 3 (fun z=>rootRowOK z Data.a s10 sums65)=true := by decide +kernel
theorem rr65part63 : rangeCheck 63 3 (fun z=>rootRowOK z Data.a s10 sums65)=true := by decide +kernel
theorem rr65 : rangeCheck 0 66 (fun z=>rootRowOK z Data.a s10 sums65)=true := (concatenate 0 48 18 (concatenate 0 24 24 (concatenate 0 12 12 (concatenate 0 6 6 (concatenate 0 3 3 rr65part0 rr65part3) (concatenate 6 3 3 rr65part6 rr65part9)) (concatenate 12 6 6 (concatenate 12 3 3 rr65part12 rr65part15) (concatenate 18 3 3 rr65part18 rr65part21))) (concatenate 24 12 12 (concatenate 24 6 6 (concatenate 24 3 3 rr65part24 rr65part27) (concatenate 30 3 3 rr65part30 rr65part33)) (concatenate 36 6 6 (concatenate 36 3 3 rr65part36 rr65part39) (concatenate 42 3 3 rr65part42 rr65part45)))) (concatenate 48 12 6 (concatenate 48 6 6 (concatenate 48 3 3 rr65part48 rr65part51) (concatenate 54 3 3 rr65part54 rr65part57)) (concatenate 60 3 3 rr65part60 rr65part63)))
theorem root65 : rootRaw 65 Data.p Data.a s10=2494327457549163058634416859059663878507 := by
  rw [root_rows 65 Data.p Data.a s10 sums65 (fun z hz=>checked_range rr65 (by omega) (by omega))]
  decide +kernel
theorem replay_65 : inside 65=2494327457549163058634416859059663878507 := by
  have ok:=setup66.down (by decide : 65≤66)
  let p:=bins 16 65
  let k:=kernels p 65
  have hp : WeightsCorrect 65 p Data.p:=fun z hz j _=>weights_full Data.p ok.weights z hz j
  have hk:=kernel_correct (by decide : 65≤113) Data.p Data.rows Data.cols ok.weights ok.kernel
  have h0:=start_correct 65 s0 (Data.ends.getD 0 0) ok.term (fun z hz=>checked_range start65 (by omega) (by omega))
  have run1:=mat_step (by decide : 65≤113) p k Data.p s0 d1 t1 s1 Data.cols hp hk h1
  have run2:=mat_step (by decide : 65≤113) p k Data.p s1 d2 t2 s2 Data.cols hp hk h2
  have run3:=mat_step (by decide : 65≤113) p k Data.p s2 d3 t3 s3 Data.cols hp hk h3
  have run4:=mat_step (by decide : 65≤113) p k Data.p s3 d4 t4 s4 Data.cols hp hk h4
  have run5:=mat_step (by decide : 65≤113) p k Data.p s4 d5 t5 s5 Data.cols hp hk h5
  have run6:=mat_step (by decide : 65≤113) p k Data.p s5 d6 t6 s6 Data.cols hp hk h6
  have run7:=mat_step (by decide : 65≤113) p k Data.p s6 d7 t7 s7 Data.cols hp hk h7
  have run8:=mat_step (by decide : 65≤113) p k Data.p s7 d8 t8 s8 Data.cols hp hk h8
  have run9:=mat_step (by decide : 65≤113) p k Data.p s8 d9 t9 s9 Data.cols hp hk h9
  have run10:=mat_step (by decide : 65≤113) p k Data.p s9 d10 t10 s10 Data.cols hp hk h10
  change initial 65 p (bins 4 65) (iterate 65 p k 10 (termRows (bins 8 65) 65))=_
  change termRows (bins 8 65) 65=matrix 65 s0 at h0
  rw [h0]
  simp only [iterate]
  rw [run1, run2, run3, run4, run5, run6, run7, run8, run9, run10]
  exact (root_correct Data.p Data.a s10 ok.weights ok.initial).trans root65
end ShrincsGolfCandidate.Sparse2928.Numeric
#print axioms ShrincsGolfCandidate.Sparse2928.Numeric.replay_65

namespace ShrincsGolfCandidate.Sparse2928.Numeric
open Lane Q066R10S
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 1500000
def sums66 : Vec := #[0x0, 0x24488bc78de21feee45f8585906296c0000000000000000000000000000000000000000000000000000000, 0x295face85bef2f0d5482f62b63d44ab7b0000000000000000000000000000000000000000000000000000000, 0x109ac2274cbd524ea4b731a684d1a34d7ec000000000000000000000000000000000000000000000000000000, 0x3550c0372b5cd69e6bc351380fdc4ed17ae000000000000000000000000000000000000000000000000000000, 0x7d7f48efd9a49d411e35926df27729a80f4800000000000000000000000000000000000000000000000000000, 0xf6c31d0803fe2ccbb0221e2ae87c4d10606300000000000000000000000000000000000000000000000000000, 0x1af03900dce1cf5130aa03db576204cbdc39b40000000000000000000000000000000000000000000000000000, 0x2b40a605d59efda352de62168da4effd3a389b0000000000000000000000000000000000000000000000000000, 0x41338ac782b2ba3124d1f24fda4b1b27fc5245c000000000000000000000000000000000000000000000000000, 0x5d9534a16517a6fe409d2f0c5770d9912e50a10000000000000000000000000000000000000000000000000000, 0x812613d844726881d48924135a774155bac8e5dc00000000000000000000000000000000000000000000000000, 0xac997d06c5908421ddc062c658a00ae0a7d6e93f00000000000000000000000000000000000000000000000000, 0xe0950994aa13a1bc06f20c04175cb0ccc799eabf40000000000000000000000000000000000000000000000000, 0x11db068f18d7330c50e532eda597a70a984e4287ea0000000000000000000000000000000000000000000000000, 0x16475805599b22f4bc309b2416802d31f129f27f3c4000000000000000000000000000000000000000000000000, 0x1b560c32ec29d13b0db8ba8e764e6c3b9c209190bcb000000000000000000000000000000000000000000000000, 0x210e1bc50b741ffb6ffacdcf806ed13979b50ccea23c00000000000000000000000000000000000000000000000, 0x2775bcfd88c9c7b47cdbaa532ab7448d5382feeda45c00000000000000000000000000000000000000000000000, 0x2e9274e4a7a08a853e8ae4aa85f121aa41ff32005c1640000000000000000000000000000000000000000000000, 0x36692ffefa691d6c145377933e0c043035f84a12a5a5f0000000000000000000000000000000000000000000000, 0x3efe6581ff514838fb71cbdcdefa4a8d8d6e9c07a2f7d8000000000000000000000000000000000000000000000, 0x485647f595c50ec17d189e51de193794c132fd48824793000000000000000000000000000000000000000000000, 0x52750568dd012671fa9ed035a61c5b4cee1a8636689d16800000000000000000000000000000000000000000000, 0x5d5f17dd79a96c131449837b77ad193631232e4cc41077700000000000000000000000000000000000000000000, 0x6919a4723248889d0cf740851a246c0973b2392f64ec34e40000000000000000000000000000000000000000000, 0x75aae56bee8d3597b1b9e9267ee3bc1acb41a914757926000000000000000000000000000000000000000000000, 0x831a98dd20260de3f18187b3aae7c66d81531cbbad5ab3d80000000000000000000000000000000000000000000, 0x91726bb57f925cbb9e5aed9a9556cb317daacd60719d166ea000000000000000000000000000000000000000000, 0xa0be57c7bc20a5881619e4efbddf5314f44d4c934da5088f9c00000000000000000000000000000000000000000, 0xb10ceb072113e2d1877ab78fb0bc16e6049b563856304ad10800000000000000000000000000000000000000000, 0xc26f6ef9a8132244ce57ad54ca7feac41142c39373fc2442d400000000000000000000000000000000000000000, 0xd4f9e90e128bb78c6d71dc6715a574a8eb181a33b00e875cfe00000000000000000000000000000000000000000, 0xe8c2ef0554adacf4e36cbc26d4163333427b966a33b23e968d04000000000000000000000000000000000000000, 0xfde34da8236f351fa94d9012445f9a6f4e05d42d2dd2377eccd4000000000000000000000000000000000000000, 0x114758345b9815e223e4418de724a67c3a4a76a2fe5cbcd05981a800000000000000000000000000000000000000, 0x12c9512a6ffcbf96e0feaf8a8cc6541447a069775f8700dc18b4c000000000000000000000000000000000000000, 0x1465db5efedfeb631cc5dc2be38fd1881cf514a90edde29ffdf2dd00000000000000000000000000000000000000, 0x161ea7b1dbbabd6aa95b830410d2be9d2310832fb47823402cc9c3b0000000000000000000000000000000000000, 0x17f54d544327ee9c70ec40052285aaf4398634236cb9ae08aca617cc000000000000000000000000000000000000, 0x19eb3ae4cee2ce2d3f4c21fe441f464472fa51f9b0d00ca1426c3356000000000000000000000000000000000000, 0x1c01a84ca8b7333148cd30ce2b02cc10d768664189b8f712602375b6400000000000000000000000000000000000, 0x1e398a08309dea08183fc984b1b3906255d5d92a8d610865449db4ff100000000000000000000000000000000000, 0x2093866c89b18f0a2bf1a7081f0960453fc5496884af75194279a4426c0000000000000000000000000000000000, 0x230fed5b811f6f4036f68070c557ee5950336094f6787a0f9c664ec6790000000000000000000000000000000000, 0x25aeb2b2d57a7e523dd34aa65c23bba3520d522cd52207cf02cbad94234000000000000000000000000000000000, 0x286f6b9dda6d32e782178efcd992607627c8a10fc0ad04453dcd4f5ae23000000000000000000000000000000000, 0x2b514ecb5de9de4d48a666694f54fde7780c44d4ade918d25043da7f31a400000000000000000000000000000000, 0x2e533767bb6acdae29c40888d0c12e0fe34f471793c15baf230e13a79de700000000000000000000000000000000, 0x3173aa9dda6e8a6fc2cdf4584b61a70b33d8e35cabe9eb675e116e5ae12f80000000000000000000000000000000, 0x34b0df4a8f639e4b96f55cc825ce320fdca9e7c99e789059583841b1675aa0000000000000000000000000000000, 0x3808c77d115950677c3db4b962cb50f657af9cd88834aba38f9477151f8794000000000000000000000000000000, 0x3b791b550e1b02125fe93fb72fc1aed4c87e6b862d269ca3a646aec9b2795c000000000000000000000000000000, 0x3eff64cb0b3da2b82574ecdf047ed810b7759bf989608da465912fb0be0815800000000000000000000000000000, 0x42990bf193c42200b32d1cc99e21be500ea915266760e0ad7ffd929d718437c00000000000000000000000000000, 0x4643634453b1a626fabbc15da5d5921e407b6144aed051c8d1629d5fec76504c0000000000000000000000000000, 0x49fbb3a4b6e971d49d9770a283f94a89dbf3d7b94fc844e8c4337da16e7386640000000000000000000000000000, 0x4dbf47b0dbc198b37e816d70f5d4569b0e01297a03bf91f7ea57dddccb602a590000000000000000000000000000, 0x518b7630a55d731703b34a65646e4259500a468f5e0dd6fd624c3e783c85ff02a000000000000000000000000000, 0x555dab64833fe5cb962e7e77862f766499697905fb52c3572b34160c1b3c1ba65800000000000000000000000000, 0x593371114522851a52d6ccc6e7742295656e7316f4c384686d21803d45d584aa3a00000000000000000000000000, 0x5d0a75335a95f1726cae5a8de8ebb33ec1a558175a7d0542f2e7d8119617246d5600000000000000000000000000, 0x60e08f51a2d9d1822e438563a2cbf5e383ab2bd665f3f6e2155aa6a25c1c8c05ed50000000000000000000000000, 0x64b3c4740f6b5c8865014abaf12a653d31388d4043c51c8ec418ed9ac65977158ed0000000000000000000000000, 0x688249cc94a87ff4e850602353f1c5bc260147fe3202625989ff6790b19ff5befefc000000000000000000000000, 0x6c4a86291a64b6da84fc9dc2825bf215bd895808983ce2738178bbf552e10e8a13dc000000000000000000000000, 0x700b124b518e82fe8226e9975f96961dd9033c66b650557dd8d756013b0805e25c05500000000000000000000000]
theorem start66part0 : rangeCheck 0 8 (fun z=>StartOK z (s0.getD z 0) (Data.ends.getD 0 0))=true := by decide +kernel
theorem start66part8 : rangeCheck 8 8 (fun z=>StartOK z (s0.getD z 0) (Data.ends.getD 0 0))=true := by decide +kernel
theorem start66part16 : rangeCheck 16 8 (fun z=>StartOK z (s0.getD z 0) (Data.ends.getD 0 0))=true := by decide +kernel
theorem start66part24 : rangeCheck 24 8 (fun z=>StartOK z (s0.getD z 0) (Data.ends.getD 0 0))=true := by decide +kernel
theorem start66part32 : rangeCheck 32 8 (fun z=>StartOK z (s0.getD z 0) (Data.ends.getD 0 0))=true := by decide +kernel
theorem start66part40 : rangeCheck 40 8 (fun z=>StartOK z (s0.getD z 0) (Data.ends.getD 0 0))=true := by decide +kernel
theorem start66part48 : rangeCheck 48 8 (fun z=>StartOK z (s0.getD z 0) (Data.ends.getD 0 0))=true := by decide +kernel
theorem start66part56 : rangeCheck 56 8 (fun z=>StartOK z (s0.getD z 0) (Data.ends.getD 0 0))=true := by decide +kernel
theorem start66part64 : rangeCheck 64 3 (fun z=>StartOK z (s0.getD z 0) (Data.ends.getD 0 0))=true := by decide +kernel
theorem start66 : rangeCheck 0 67 (fun z=>StartOK z (s0.getD z 0) (Data.ends.getD 0 0))=true := (concatenate 0 64 3 (concatenate 0 32 32 (concatenate 0 16 16 (concatenate 0 8 8 start66part0 start66part8) (concatenate 16 8 8 start66part16 start66part24)) (concatenate 32 16 16 (concatenate 32 8 8 start66part32 start66part40) (concatenate 48 8 8 start66part48 start66part56))) start66part64)
theorem rr66part0 : rangeCheck 0 3 (fun z=>rootRowOK z Data.a s10 sums66)=true := by decide +kernel
theorem rr66part3 : rangeCheck 3 3 (fun z=>rootRowOK z Data.a s10 sums66)=true := by decide +kernel
theorem rr66part6 : rangeCheck 6 3 (fun z=>rootRowOK z Data.a s10 sums66)=true := by decide +kernel
theorem rr66part9 : rangeCheck 9 3 (fun z=>rootRowOK z Data.a s10 sums66)=true := by decide +kernel
theorem rr66part12 : rangeCheck 12 3 (fun z=>rootRowOK z Data.a s10 sums66)=true := by decide +kernel
theorem rr66part15 : rangeCheck 15 3 (fun z=>rootRowOK z Data.a s10 sums66)=true := by decide +kernel
theorem rr66part18 : rangeCheck 18 3 (fun z=>rootRowOK z Data.a s10 sums66)=true := by decide +kernel
theorem rr66part21 : rangeCheck 21 3 (fun z=>rootRowOK z Data.a s10 sums66)=true := by decide +kernel
theorem rr66part24 : rangeCheck 24 3 (fun z=>rootRowOK z Data.a s10 sums66)=true := by decide +kernel
theorem rr66part27 : rangeCheck 27 3 (fun z=>rootRowOK z Data.a s10 sums66)=true := by decide +kernel
theorem rr66part30 : rangeCheck 30 3 (fun z=>rootRowOK z Data.a s10 sums66)=true := by decide +kernel
theorem rr66part33 : rangeCheck 33 3 (fun z=>rootRowOK z Data.a s10 sums66)=true := by decide +kernel
theorem rr66part36 : rangeCheck 36 3 (fun z=>rootRowOK z Data.a s10 sums66)=true := by decide +kernel
theorem rr66part39 : rangeCheck 39 3 (fun z=>rootRowOK z Data.a s10 sums66)=true := by decide +kernel
theorem rr66part42 : rangeCheck 42 3 (fun z=>rootRowOK z Data.a s10 sums66)=true := by decide +kernel
theorem rr66part45 : rangeCheck 45 3 (fun z=>rootRowOK z Data.a s10 sums66)=true := by decide +kernel
theorem rr66part48 : rangeCheck 48 3 (fun z=>rootRowOK z Data.a s10 sums66)=true := by decide +kernel
theorem rr66part51 : rangeCheck 51 3 (fun z=>rootRowOK z Data.a s10 sums66)=true := by decide +kernel
theorem rr66part54 : rangeCheck 54 3 (fun z=>rootRowOK z Data.a s10 sums66)=true := by decide +kernel
theorem rr66part57 : rangeCheck 57 3 (fun z=>rootRowOK z Data.a s10 sums66)=true := by decide +kernel
theorem rr66part60 : rangeCheck 60 3 (fun z=>rootRowOK z Data.a s10 sums66)=true := by decide +kernel
theorem rr66part63 : rangeCheck 63 3 (fun z=>rootRowOK z Data.a s10 sums66)=true := by decide +kernel
theorem rr66part66 : rangeCheck 66 1 (fun z=>rootRowOK z Data.a s10 sums66)=true := by decide +kernel
theorem rr66 : rangeCheck 0 67 (fun z=>rootRowOK z Data.a s10 sums66)=true := (concatenate 0 48 19 (concatenate 0 24 24 (concatenate 0 12 12 (concatenate 0 6 6 (concatenate 0 3 3 rr66part0 rr66part3) (concatenate 6 3 3 rr66part6 rr66part9)) (concatenate 12 6 6 (concatenate 12 3 3 rr66part12 rr66part15) (concatenate 18 3 3 rr66part18 rr66part21))) (concatenate 24 12 12 (concatenate 24 6 6 (concatenate 24 3 3 rr66part24 rr66part27) (concatenate 30 3 3 rr66part30 rr66part33)) (concatenate 36 6 6 (concatenate 36 3 3 rr66part36 rr66part39) (concatenate 42 3 3 rr66part42 rr66part45)))) (concatenate 48 12 7 (concatenate 48 6 6 (concatenate 48 3 3 rr66part48 rr66part51) (concatenate 54 3 3 rr66part54 rr66part57)) (concatenate 60 6 1 (concatenate 60 3 3 rr66part60 rr66part63) rr66part66)))
theorem root66 : rootRaw 66 Data.p Data.a s10=2986171179819814182556129013101805554167 := by
  rw [root_rows 66 Data.p Data.a s10 sums66 (fun z hz=>checked_range rr66 (by omega) (by omega))]
  decide +kernel
theorem replay_66 : inside 66=2986171179819814182556129013101805554167 := by
  have ok:=setup66.down (by decide : 66≤66)
  let p:=bins 16 66
  let k:=kernels p 66
  have hp : WeightsCorrect 66 p Data.p:=fun z hz j _=>weights_full Data.p ok.weights z hz j
  have hk:=kernel_correct (by decide : 66≤113) Data.p Data.rows Data.cols ok.weights ok.kernel
  have h0:=start_correct 66 s0 (Data.ends.getD 0 0) ok.term (fun z hz=>checked_range start66 (by omega) (by omega))
  have run1:=mat_step (by decide : 66≤113) p k Data.p s0 d1 t1 s1 Data.cols hp hk h1
  have run2:=mat_step (by decide : 66≤113) p k Data.p s1 d2 t2 s2 Data.cols hp hk h2
  have run3:=mat_step (by decide : 66≤113) p k Data.p s2 d3 t3 s3 Data.cols hp hk h3
  have run4:=mat_step (by decide : 66≤113) p k Data.p s3 d4 t4 s4 Data.cols hp hk h4
  have run5:=mat_step (by decide : 66≤113) p k Data.p s4 d5 t5 s5 Data.cols hp hk h5
  have run6:=mat_step (by decide : 66≤113) p k Data.p s5 d6 t6 s6 Data.cols hp hk h6
  have run7:=mat_step (by decide : 66≤113) p k Data.p s6 d7 t7 s7 Data.cols hp hk h7
  have run8:=mat_step (by decide : 66≤113) p k Data.p s7 d8 t8 s8 Data.cols hp hk h8
  have run9:=mat_step (by decide : 66≤113) p k Data.p s8 d9 t9 s9 Data.cols hp hk h9
  have run10:=mat_step (by decide : 66≤113) p k Data.p s9 d10 t10 s10 Data.cols hp hk h10
  change initial 66 p (bins 4 66) (iterate 66 p k 10 (termRows (bins 8 66) 66))=_
  change termRows (bins 8 66) 66=matrix 66 s0 at h0
  rw [h0]
  simp only [iterate]
  rw [run1, run2, run3, run4, run5, run6, run7, run8, run9, run10]
  exact (root_correct Data.p Data.a s10 ok.weights ok.initial).trans root66
end ShrincsGolfCandidate.Sparse2928.Numeric
#print axioms ShrincsGolfCandidate.Sparse2928.Numeric.replay_66
