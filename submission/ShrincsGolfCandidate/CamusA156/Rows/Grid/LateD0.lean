-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Rows.Grid.LateW1

set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 30000

noncomputable section
namespace A156.RowsClosed.Calendar8.Grid

-- Row i = 0 (e = 28): 78 independent len=1 kernel theorems
snap_opt_nat d0_00 := some 0x40100c0806c544922b25df10855cd3f1a81630f97f048b00000000040202c1e1f1a38e7005d947fb9a54826055bfccbf000000100c0806c54493ec51a4225804f3210af110ad0aad22
theorem d0_00_ok : packDeeperContSlice 0 0 1 = some d0_00 := by decide +kernel
snap_opt_nat d0_01 := some 0x602428a8b37e1b2c0297616e61b3e8db2ec34a16d1c89a000000000d8a34f77cc4b4ce355d1bec0c473c07fbd4eb84460000002428a8b37e1b59096a66728f75931a75292f827d92b6
theorem d0_01_ok : packDeeperContSlice 0 1 1 = some d0_01 := by decide +kernel
snap_opt_nat d0_02 := some 0x80406080d9524a2c4cfd8556db6d34aeb253c1531c3d0d0000000020205878f9a51f43b41c4a96478aa7a61021d58ecb000000406080d9524beea6141705641ea4748f41d8bc6ad1a4
theorem d0_02_ok : packDeeperContSlice 0 2 1 = some d0_02 := by decide +kernel
snap_opt_nat d0_03 := some 0xa064bcbb183aaab1e1e53eadbbf832a1da04e81880de83000000003ecf2e5c6be1254ec1c584dcfba5f5ed802a78b59e00000064bcbb183ab531afe52f345e0b8315704037d39069cb
theorem d0_03_ok : packDeeperContSlice 0 3 1 = some d0_03 := by decide +kernel
snap_opt_nat d0_04 := some 0xc091468e775a71ff0ceb7ebb0dc838e4dfa5f59643e913000000006ca4a1a797a144cf820ba6228fefd5a8590f6d277d00000091468e775a9f334ca57b40b3c2dc4cd0341f7cc0349c
theorem d0_04_ok : packDeeperContSlice 0 4 1 = some d0_04 := by decide +kernel
snap_opt_nat d0_05 := some 0xe0c6073e7f604f8d2a75f711ca0e669b0aa63abfb5a16100000000acb1d20202c0cf27e238710901edda48785daea78d000000c6073e7f60eae7d5f89b1bf1c368b5c2314eff509f97
theorem d0_05_ok : packDeeperContSlice 0 5 1 = some d0_05 := by decide +kernel
private def dg0_0 := mergeDC6 d0_00 d0_01 d0_02 d0_03 d0_04 d0_05
private theorem dg0_0_ok : packDeeperContSlice 0 0 6 = some dg0_0 :=
  packDC_merge6 d0_00_ok d0_01_ok d0_02_ok d0_03_ok d0_04_ok d0_05_ok

snap_opt_nat d0_06 := some 0x10103081b55262e9f003d8fa9b2fbb62c3189801390a6fe00000001020b1e7da8482bf6c0217b39a656a1ec9e25ce0d7b00000103081b5527f3576cfcf9f4df41a45437e48fc77076d3
theorem d0_06_ok : packDeeperContSlice 0 6 1 = some d0_06 := by decide +kernel
snap_opt_nat d0_07 := some 0x121485281d490567c5475373285bb42b92678e77c480cbb000000016fc83076a09d5acd7fe7ff60fdbd153df1090ee363000001485281d494e199b18e9161bf33f8359e49e823a64ee0
theorem d0_07_ok : packDeeperContSlice 0 7 1 = some d0_07 := by decide +kernel
snap_opt_nat d0_08 := some 0x14195efdbabaca5e9c599c1ff63747fd671cd3e96dc3ec800000001f904068a119b70e149097812c2a9d19287eedb913f00000195efdbabb73776784aa9697880fddd5f21f9041c4b6b
theorem d0_08_ok : packDeeperContSlice 0 8 1 = some d0_08 := by decide +kernel
snap_opt_nat d0_09 := some 0x161ebe99f7612a7dbc9f542f29e7b9d72bceb4375c97b4000000002a0dcffa4bae2b4c7291c205e1064a8d2132ab5b90c000001ebe99f7629571c943c34cb272418be50c1586d056d72
theorem d0_09_ok : packDeeperContSlice 0 9 1 = some d0_09 := by decide +kernel
snap_opt_nat d0_10 := some 0x1824a4950d88540d311dd318208648dbc74699ee31d8e76000000036a74e62973d8ae05d6f2abfc0b734c1bb53bd0ee7f0000024a4950d8b2d0fe02639bcef95c09064a1e50ab5a04f1
theorem d0_10_ok : packDeeperContSlice 0 10 1 = some d0_10 := by decide +kernel
snap_opt_nat d0_11 := some 0x1a2b118809cd6b5c3540c40313ded392930f6da5c15c6ff0000000458f0fb2ff1fa135e4e9c4ba5bcc5d9ee29b1630bf4000002b118809d2d43861387a00f84d360be60452ec15f7ac2
theorem d0_11_ok : packDeeperContSlice 0 11 1 = some d0_11 := by decide +kernel
private def dg0_1 := mergeDC6 d0_06 d0_07 d0_08 d0_09 d0_10 d0_11
private theorem dg0_1_ok : packDeeperContSlice 0 6 6 = some dg0_1 :=
  packDC_merge6 d0_06_ok d0_07_ok d0_08_ok d0_09_ok d0_10_ok d0_11_ok

snap_opt_nat d0_12 := some 0x1c32060ccce0fcedbd9a6b195857142933d95af8f040655000000056f7a01dc2f500c1a8b3076f95619d11f983cf9ebcd0000032060ccceac9b0aa9a2201fb25604f5ac2c51280711e5
theorem d0_12_ok : packDeeperContSlice 0 12 1 = some d0_12 := by decide +kernel
snap_opt_nat d0_13 := some 0x1e3982be0d4dada02f90c74b111ae83ca5d90dafbc32e9900000006b13c4aceca0ec9c432f8d4d27291ed1181eb4edc58000003982be0d5eb830d57d25600556d969c78ee66ca2e6ce0
theorem d0_13_ok : packDeeperContSlice 0 13 1 = some d0_13 := by decide +kernel
snap_opt_nat d0_14 := some 0x204188375943352531d446023c2784bb060e4124e0751c1000000082167bfaeb79d2bfae3e86c01fce6e14e8c8338bb6d00000418837595fcdc9c445c183f2f7be8b95ed4143adfb481
theorem d0_14_ok : packDeeperContSlice 0 14 1 = some d0_14 := by decide +kernel
snap_opt_nat d0_15 := some 0x224a17151865af369054fa429c9b5ff2c76125cbff2775d00000009c32feecca683fbacfc2d0dd0db73817c62185c640d000004a17151894310652a85189aa97bf9d024a407888c7cc3
theorem d0_15_ok : packDeeperContSlice 0 15 1 = some d0_15 := by decide +kernel
snap_opt_nat d0_16 := some 0x24532ff48da1500d79cf781be9946efe26de4ee1c81b72a0000000b99cc16e06c0769fd0515751138b20aa18fc996c4cc00000532ff48deae15d6dd0aafdb8af5e234cac2d3e1c9dc4d
theorem d0_16_ok : packDeeperContSlice 0 16 1 = some d0_16 := by decide +kernel
snap_opt_nat d0_17 := some 0x265cd373d90288b9e39a8b921e804beebe42e5a76f9a3350000000da87732e0db76f63e5316e4fcb376a4b0fb6b4ee624000005cd373d97410b7f48ba6e527edb9f9ff474111c4cdc0a
theorem d0_17_ok : packDeeperContSlice 0 17 1 = some d0_17 := by decide +kernel
private def dg0_2 := mergeDC6 d0_12 d0_13 d0_14 d0_15 d0_16 d0_17
private theorem dg0_2_ok : packDeeperContSlice 0 12 6 = some dg0_2 :=
  packDC_merge6 d0_12_ok d0_13_ok d0_14_ok d0_15_ok d0_16_ok d0_17_ok

snap_opt_nat d0_18 := some 0x28670231f992a810a2bcb2ccb15aef90b153ffb16052f6a0000000ff27005f6668ec2a1c712cb6e05b8da83255acba55a00000670231fa3e03fad4905d4da5cee38c242b653eab62c7f
theorem d0_18_ok : packDeeperContSlice 0 18 1 = some d0_18 := by decide +kernel
snap_opt_nat d0_19 := some 0x2a71bccecf3904ffc81f071b67c6efa62b294a1ca863fdf000000127af92788e799c5b601ca0edf204732e1435298f0a80000071bcced03688b3ebe226df2a269637bc3b3fddfd826a7
theorem d0_19_ok : packDeeperContSlice 0 19 1 = some d0_19 := by decide +kernel
snap_opt_nat d0_20 := some 0x2c7d03eb1ca0bf32099859ddd7f3ff698993f100fc7ce7d0000001545590f68f75e456dd40c1d1cb1399c3ade7b03f792000007d03eb1e110e36c55ac015b29d3a27c8cd119b8246a73
theorem d0_20_ok : packDeeperContSlice 0 20 1 = some d0_20 := by decide +kernel
snap_opt_nat d0_21 := some 0x2e88d828892323037b2dcb64358ea06c7f6c53bce576d910000001854da2215323db4f9d70562d0bb732622bb62db1ac90000088d8288b3170a557465f52f41ad149a32713610e59c06
theorem d0_21_ok : packDeeperContSlice 0 21 1 = some d0_21 := by decide +kernel
snap_opt_nat d0_22 := some 0x30953a29a2b6bde393eef0792efd6f585afc5f4303d68e90000001baccabd1bd1567fcaa1c93cfdf754ea2920bfd3ac4a00000953a29a59b84907c291a15227c73ee1e4be6bfcbe1534
theorem d0_22_ok : packDeeperContSlice 0 22 1 = some d0_22 := by decide +kernel
snap_opt_nat d0_23 := some 0x32a22a91dfe3305a70ed76d83ac6e83332d28f8e04dc75c0000001f507d4398fde1984ba32059fd4c16607d6de586ce3900000a22a91e3e7720bf1da08880418d069237195a2765bbca
theorem d0_23_ok : packDeeperContSlice 0 23 1 = some d0_23 := by decide +kernel
private def dg0_3 := mergeDC6 d0_18 d0_19 d0_20 d0_21 d0_22 d0_23
private theorem dg0_3_ok : packDeeperContSlice 0 18 6 = some dg0_3 :=
  packDC_merge6 d0_18_ok d0_19_ok d0_20_ok d0_21_ok d0_22_ok d0_23_ok

snap_opt_nat d0_24 := some 0x34afaa05a1b9cb017fa7bf6fd59fa024f299387ca0449d50000002343482ad24676df78744f93ce6ce36f027b16704c6600000afaa05a73aee4243b7420e5bda4d24338f42b09e2c06b
theorem d0_24_ok : packDeeperContSlice 0 24 1 = some d0_24 := by decide +kernel
snap_opt_nat d0_25 := some 0x36bdb92a35d303da308198f13b7dcdef54c815a57aabc2f00000027888606ef9f5ac2e009b0d6167d929f113eb05e01b800000bdb92a3d4762c6236dd550cf63ad5a6d92613b695ec27
theorem d0_25_ok : packDeeperContSlice 0 25 1 = some d0_25 := by decide +kernel
snap_opt_nat d0_26 := some 0x38cc58a5d850d1880a46911fd35985b4fc05fb39677bbb30000002c239597d25874d8e81a12bd040d1fb0c713fda5035900000cc58a5e24d12105a4fcf4c616bfa0fa6ab2c1f90c74a3
theorem d0_26_ok : packDeeperContSlice 0 26 1 = some d0_26 := by decide +kernel
snap_opt_nat d0_27 := some 0x3adb891fb5e5fa0e71e09191e6b29041aba80ff2660607d0000003117d9d60a7512e783fa6898b69d44a5af5eaaf3ad0f00000db891fc32348cbad23a92495a24ba46775f2ef7b6359b
theorem d0_27_ok : packDeeperContSlice 0 27 1 = some d0_27 := by decide +kernel
snap_opt_nat d0_28 := some 0x3ceb4b3fede262cdb61ffb55ee8abd0175e65079fa1346b0000003668b9ffead325b8d2512689c34ed47d532b8c495e8b00000eb4b3fff45abc2c76d6a353240248ef7997206ac45751
theorem d0_28_ok : packDeeperContSlice 0 28 1 = some d0_28 := by decide +kernel
snap_opt_nat d0_29 := some 0x3efb9faf94446f966f5e7c277e6675c77b68d1320ac54e50000003c19a1a6bc9135845c6305953b051481e2741133f88300000fb9fafaae6b2778b21dae79f0b9a4a0b3f3f10db6184d
theorem d0_29_ok : packDeeperContSlice 0 29 1 = some d0_29 := by decide +kernel
private def dg0_4 := mergeDC6 d0_24 d0_25 d0_26 d0_27 d0_28 d0_29
private theorem dg0_4_ok : packDeeperContSlice 0 24 6 = some dg0_4 :=
  packDC_merge6 d0_24_ok d0_25_ok d0_26_ok d0_27_ok d0_28_ok d0_29_ok

snap_opt_nat d0_30 := some 0x410c8718b3cf7ec606a3aeddb9f48acf7ae427c5e0925a1000000422e00bc1223e29c94db5096fc8b6b929e74956497aa000010c8718d1075e9ef83cd552ce5d2f430fa2cea43be9f5c
theorem d0_30_ok : packDeeperContSlice 0 30 1 = some d0_30 := by decide +kernel
snap_opt_nat d0_31 := some 0x431e02265027907b407c8bdfbb2596bf1af583fca07a7a200000048a94b9f3a8d6498b5e4f1c5229ad25903cf5b330512000011e0226759440f14698d1ed079f4dea384f60cf77f034a
theorem d0_31_ok : packDeeperContSlice 0 31 1 = some d0_31 := by decide +kernel
snap_opt_nat d0_32 := some 0x4530118467f2270df5a914d829a00f120c7e1d59fbadda80000004f8efb2ad52b1e75b2c5de8809bb907e282097fc25f2000013011849787dbf2c5714e18ca0e47d56d2a322d0563373
theorem d0_32_ok : packDeeperContSlice 0 32 1 = some d0_32 := by decide +kernel
snap_opt_nat d0_33 := some 0x4742b5dff6fc6f11b7dce859e7786bc2ff775fed2b41bba00000056e28cc2868f09407e19597ff6403322329fbd0fbde20000142b5e03312758fa0fc0b637433cac1110abb5e0be49b2
theorem d0_33_ok : packDeeperContSlice 0 33 1 = some d0_33 := by decide +kernel
snap_opt_nat d0_34 := some 0x4955efe6f866bd47fbd004e9cadb59b128305f3d3239f660000005ea78260cedc68e3c60522c73c159a8a63b02e93bba70000155efe743c7689ad15559d75e1f13dacacde44c8f21aa4
theorem d0_34_ok : packDeeperContSlice 0 34 1 = some d0_34 := by decide +kernel
snap_opt_nat d0_35 := some 0x4b69c04868d571038487919a1c2cd857dd5ecdaeb03ef8300000066e162a50220f7c74cde7e43177192bb5cea9b8deacd0000169c048c6d0077730772ca5639733a9413e116e9e1018d
theorem d0_35_ok : packDeeperContSlice 0 35 1 = some d0_35 := by decide +kernel
private def dg0_5 := mergeDC6 d0_30 d0_31 d0_32 d0_33 d0_34 d0_35
private theorem dg0_5_ok : packDeeperContSlice 0 30 6 = some dg0_5 :=
  packDC_merge6 d0_30_ok d0_31_ok d0_32_ok d0_33_ok d0_34_ok d0_35_ok

snap_opt_nat d0_36 := some 0x4d7e27b448a7499c36d7c235f54280b92b5f057505872c30000006f93b8e16325762b790fdb351ec71fa42d6a882f3689000017e27b4bd24216908fdd404d277d8fc712b146beb2094b
theorem d0_36_ok : packDeeperContSlice 0 36 1 = some d0_36 := by decide +kernel
snap_opt_nat d0_37 := some 0x4f9326db9e313db0306ec392a07b4c43034d5eac28b139a00000078c21529613251ad6030513889193ab7e0c19a0e520d000019326dc2dc83c465f02de6668ab2f27d4e1639f7c9c1eb
theorem d0_37_ok : packDeeperContSlice 0 37 1 = some d0_37 := by decide +kernel
snap_opt_nat d0_38 := some 0x51a8be7077ffe30cfc061e5f39b1d055f997260fa27a6cf00000082700c5ff946e843b1f9106a5083624309f607da7cc400001a8be7128119474c148b3ce6bf66dd015c561a7ccb730d
theorem d0_38_ok : packDeeperContSlice 0 38 1 = some d0_38 := by decide +kernel
snap_opt_nat d0_39 := some 0x53beef25ef1e763a056f750c3d58b18eee43586f895b8990000008ca138463b43c069428cec8a290687bdf8505e18da9d00001beef26c5eff55c9d48d0e730e6e27a52a7c3e6fe0cd35
theorem d0_39_ok : packDeeperContSlice 0 39 1 = some d0_39 := by decide +kernel
snap_opt_nat d0_40 := some 0x55d5b9b0296390bc04e070bb024577196c9f6c43d5d115900000097593789f389ee2cccbe11045782d9407eb9b0ba2bb700001d5b9b12e3d7cb3de730990ea702c55d8d808bf97eb757
theorem d0_40_ok : packDeeperContSlice 0 40 1 = some d0_40 := by decide +kernel
snap_opt_nat d0_41 := some 0x57ed1ec45bc39d47f9f7dfc83c1502782b05ed8b7dac8ed000000a29badd47993c29da557929f34e3d69968a01ed6976f00001ed1ec597145b3c121509481715cd0ba5025a79dea587e
theorem d0_41_ok : packDeeperContSlice 0 41 1 = some d0_41 := by decide +kernel
private def dg0_6 := mergeDC6 d0_36 d0_37 d0_38 d0_39 d0_40 d0_41
private theorem dg0_6_ok : packDeeperContSlice 0 36 6 = some dg0_6 :=
  packDC_merge6 d0_36_ok d0_37_ok d0_38_ok d0_39_ok d0_40_ok d0_41_ok

snap_opt_nat d0_42 := some 0x5a051f18cca9193b7d4584c3dad34d1132e580e00fb5585000000ae6c43d9a40cd0a9cf57e8fafb292b0b81e78e6f737600002051f1a482aa5cb6004ca1653bbe3bc666761e95bdaa70
theorem d0_42_ok : packDeeperContSlice 0 42 1 = some d0_42 := by decide +kernel
snap_opt_nat d0_43 := some 0x5c1dbb64d652b2cfab7b3b730715ccbb115b9c1c3404393000000bacea766e2f1481b071b47341d2b396ab510afa01fde000021dbb669d3449b3665cbe2bf838cfbb2c792111363a9f1
theorem d0_43_ok : packDeeperContSlice 0 43 1 = some d0_43 := by decide +kernel
snap_opt_nat d0_44 := some 0x5e36f460e937539bb8af9cf9c4c206b471f3d01c7819aa2000000c7c68b72803ea516540275ef910e246d64b7d9e98a430000236f463084b37d56e7a3bc2c774502ed3a57a85f0db11d
theorem d0_44_ok : packDeeperContSlice 0 44 1 = some d0_44 := by decide +kernel
snap_opt_nat d0_45 := some 0x6050cac68e70271c55193a9851ff911be6bafd806242c3b000000d557a82b07c1b8756fc17087d84af77581b3981eaa160000250cac9145dd9f085234b8d91f5d7f5c20a14cc262cb6d
theorem d0_45_ok : packDeeperContSlice 0 45 1 = some d0_45 := by decide +kernel
snap_opt_nat d0_46 := some 0x626b3f506a28ad157841504c8a4c709b93b9f006114d302000000e385bb06d6901ba45ba688c009338293c29569fd1146000026b3f5367a3e5f3c16cef82494e982998533d77b3ae1f9
theorem d0_46_ok : packDeeperContSlice 0 46 1 = some d0_46 := by decide +kernel
snap_opt_nat d0_47 := some 0x648652ba3e14e7c4e4bb5072a11e075f30422a1423b0d7a000000f25486d3d2bd3981e5d79ab76bf171e5275827ec083d000028652bdc619a35d77e2d1e2d9fd60aae8f1e67b8a6e870
theorem d0_47_ok : packDeeperContSlice 0 47 1 = some d0_47 := by decide +kernel
private def dg0_7 := mergeDC6 d0_42 d0_43 d0_44 d0_45 d0_46 d0_47
private theorem dg0_7_ok : packDeeperContSlice 0 42 6 = some dg0_7 :=
  packDC_merge6 d0_42_ok d0_43_ok d0_44_ok d0_45_ok d0_46_ok d0_47_ok

snap_opt_nat d0_48 := some 0x66a205c0ebedb5fcc5d429fa5beceea4cf7eb7d6f8a0dca00000101c7d3c74bdd353a57f8d6232f2807d92aad88fe19fd00002a205c51401b6ef3bc980341008b329ee2ae087685984d
theorem d0_48_ok : packDeeperContSlice 0 48 1 = some d0_48 := by decide +kernel
snap_opt_nat d0_49 := some 0x68be592277f3695f2b4b6e2fa3d2b27de27ebd2ca20272d00000111e36f8e04ea205354380bcaeae70c2200e31fc1659300002be5927586d893e69616c0a26e70af255b8e316153a813
theorem d0_49_ok : packDeeperContSlice 0 49 1 = some d0_49 := by decide +kernel
snap_opt_nat d0_50 := some 0x6adb4d9e0b76a914dde6c240a08615b1e8d707e54f797e200000122ab2d5c6822224ae7716fb6de70afb8acf790c72cd500002db4da3bfcc5ce9841f9f0ecba4c9ecd733d076ae89db6
theorem d0_50_ok : packDeeperContSlice 0 50 1 = some d0_50 := by decide +kernel
snap_opt_nat d0_51 := some 0x6cf8e3f3f767b17c13751a2827fd039f3488821c89fe0f10000013422e5fee5776e668fea4ab47bd73872509ab278d8e500002f8e3fa9e81297bfd366c5bf5c3c0178aacabbc1cbb4dd
theorem d0_51_ok : packDeeperContSlice 0 51 1 = some d0_51 := by decide +kernel
snap_opt_nat d0_52 := some 0x6f171ce5b6ec016dea8d6a014f17ff0b43571b4b1e74e4e000001464e77ea7c2d27be8a773abaa2e1a5deb7f641a13dd300003171ced737f504bfbe1ebd30db44eac0309dda4932037c
theorem d0_52_ok : packDeeperContSlice 0 52 1 = some d0_52 := by decide +kernel
snap_opt_nat d0_53 := some 0x7135f935f1fa85dc4ee8aff1d0e3a59eeab1172e78a5c530000015931c74d703ea05beaf9b781018d9bdd7368a71ee3550000335f93eeaee40e0841fc1b06232da6e841df3fdbd660f1
theorem d0_53_ok : packDeeperContSlice 0 53 1 = some d0_53 := by decide +kernel
private def dg0_8 := mergeDC6 d0_48 d0_49 d0_50 d0_51 d0_52 d0_53
private theorem dg0_8_ok : packDeeperContSlice 0 48 6 = some dg0_8 :=
  packDC_merge6 d0_48_ok d0_49_ok d0_50_ok d0_51_ok d0_52_ok d0_53_ok

snap_opt_nat d0_54 := some 0x735579a87ffe54acf798f77eb7f304337c9ce58330281b50000016cd0be202c30b68b47d36f4fa8a190621a225e4fadd1000035579b2e0d422b1dc365b946df491bcc4a1fde446fbca8
theorem d0_54_ok : packDeeperContSlice 0 54 1 = some d0_54 := by decide +kernel
snap_opt_nat d0_55 := some 0x75759f026a8007d99980664117d43825bc9035cfe068592000001812f4c364fef73792beeb8ddfa26126ba0f9ec4ba7aa00003759f0e63c79a5a582cf50724de4b301675131ec569800
theorem d0_55_ok : packDeeperContSlice 0 55 1 = some d0_55 := by decide +kernel
snap_opt_nat d0_56 := some 0x77966a09efd5ca012b415379f7413212f65448a8f322ceb0000019651674fed5c77f0dff85797334e581ecdadd03aaa0300003966a17b7a8c092be93e424a485f6b15eb345b2a2a98e7
theorem d0_56_ok : packDeeperContSlice 0 56 1 = some d0_56 := by decide +kernel
snap_opt_nat d0_57 := some 0x79b7db8685da25ba3562647cf94c06708acd4d3f1bd7903000001ac3b0b2af33537d1e248b4040ece7a0e43c0c10f730000003b7db965861619b4e457d65b426487a2fb91fd3d08fb3c
theorem d0_57_ok : packDeeperContSlice 0 57 1 = some d0_57 := by decide +kernel
snap_opt_nat d0_58 := some 0x7bd9f440dca9a91aa289e641d59020a44a5f73bbf92add0000001c2f03994c6fa82adc330d454806c8f2133f512f95d9b00003d9f452fcac9bf90bae1d42cbfe9e7c7dba032496ce240
theorem d0_58_ok : packDeeperContSlice 0 58 1 = some d0_58 := by decide +kernel
snap_opt_nat d0_59 := some 0x7dfcb502e1676f0e597f21e1a1bee6ae20f5aed9f840814000001da74fa7c0e856028f63d9b7404c8d54624c748f25a7000003fcb51798e5f5b66849c50d0ef94a119a623d3e156f5b5
theorem d0_59_ok : packDeeperContSlice 0 59 1 = some d0_59 := by decide +kernel
private def dg0_9 := mergeDC6 d0_54 d0_55 d0_56 d0_57 d0_58 d0_59
private theorem dg0_9_ok : packDeeperContSlice 0 54 6 = some dg0_9 :=
  packDC_merge6 d0_54_ok d0_55_ok d0_56_ok d0_57_ok d0_58_ok d0_59_ok

snap_opt_nat d0_60 := some 0x80201e97c108a03b1e0f01d89ece9f6ff2675e2e979b1fc000001f2cd5c02a9f7d9582130fa4ed1ef3f96d8cb59876a3d00004201eaf61dfff9e9304e20b8a7b2fe319117cb850c6186
theorem d0_60_ok : packDeeperContSlice 0 60 1 = some d0_60 := by decide +kernel
snap_opt_nat d0_61 := some 0x824431cbeb26fd55c805a672b9f73fbf1471034e7788b3f0000020bfd728fdebae593e666d17b0b80b4ca7adcc300688d000044431e6cfc29e33cebb9a307319af816156359f4faf95e
theorem d0_61_ok : packDeeperContSlice 0 61 1 = some d0_61 := by decide +kernel
snap_opt_nat d0_62 := some 0x8468ef6d14da84f2d12df92f75299677ee51460a8000000000002260958e2b43d594b3bf95079d968eb0cb027805a11ba0000468ef8ba0f1106b0fe8700ddad02983464cac080514c42
theorem d0_62_ok : packDeeperContSlice 0 62 1 = some d0_62 := by decide +kernel
snap_opt_nat d0_63 := some 0x868e584a3b9a47028dbb4451169380670898a1093af59aa00000240f53024832a6864fb26d7b1a9ea662b3000553cabbb000048e586cdcf7cc81de733cec064117bb6e3afe81a25223a
theorem d0_63_ok : packDeeperContSlice 0 63 1 = some d0_63 := by decide +kernel
snap_opt_nat d0_64 := some 0x88b46d33a824785016b2938053584fbe06d445c28e2ec830000025cc51ffbb7d10bf225e1aac3f17be757446a77d28da300004b46d5ad7824b8f0f497c2d463c21f38d0991640f0a4ae
theorem d0_64_ok : packDeeperContSlice 0 64 1 = some d0_64 := by decide +kernel
snap_opt_nat d0_65 := some 0x8adb2efaf16dd88104e8665b7589d200f45631eb19da05d000002797d569ec8786479ea414afb6022f8c6ba84184b9c8f00004db2f273358dcbb5dd00087b602a7ff8ae6b6c50640d7a
theorem d0_65_ok : packDeeperContSlice 0 65 1 = some d0_65 := by decide +kernel
private def dg0_10 := mergeDC6 d0_60 d0_61 d0_62 d0_63 d0_64 d0_65
private theorem dg0_10_ok : packDeeperContSlice 0 60 6 = some dg0_10 :=
  packDC_merge6 d0_60_ok d0_61_ok d0_62_ok d0_63_ok d0_64_ok d0_65_ok

snap_opt_nat d0_66 := some 0x8d029e72ff987d3b96043c061de46d1567a203890eccaca000002972208e760600735fd5d7b93d0b4b53c3be89702f26000005029ea4e566995c42361d126ab467b69a6bbc728cb1f45
theorem d0_66_ok : packDeeperContSlice 0 66 1 = some d0_66 := by decide +kernel
snap_opt_nat d0_67 := some 0x8f2abc700ef21540b4caf24d8459553bd3cb5e1d342c62c000002b5b77265c02e0559a6d9e86210a10a36d0e6d2856f5f000052abca837c793799a274d7e4e5f648a5d0a37665dfef0e
theorem d0_67_ok : packDeeperContSlice 0 67 1 = some d0_67 := by decide +kernel
snap_opt_nat d0_68 := some 0x915389c7b2f9b66fa3ca244292d3d84213cff3954601d48000002d541d574548f6928c360eeadd0e1ed0216186732ea5800005538a06ccdf5895d841670b8efb4e6ad1ed5a7b871f0f2
theorem d0_68_ok : packDeeperContSlice 0 68 1 = some d0_68 := by decide +kernel
snap_opt_nat d0_69 := some 0x937d0750d96d49d1b67c02535c5fdd8882f860a3d58173e000002f5c57b4b83d2dd67fb3ad65a1ab9f3519f66ad1b2db5000057d0797a277e2e077141e0f16c3a7736f691dd29d70977
theorem d0_69_ok : packDeeperContSlice 0 69 1 = some d0_69 := by decide +kernel
snap_opt_nat d0_70 := some 0x95a735e3cd5ea8f59a3a0775611b6154feab1d29785fa5a0000031746b415b34838bf2976e585571bdab13476877ac23700005a7363314e9134b614ffd347b6c551001f67939ae37899
theorem d0_70_ok : packDeeperContSlice 0 70 1 = some d0_70 := by decide +kernel
snap_opt_nat d0_71 := some 0x97d2165a3a50800b2ef61aeeaed4e84dbcc66e74f30345500000339c9d7038532b8361c064a1d21b6f439f168d45e297600005d216b2e248cf4de546c55b03878a6d2ad31dee83b1a65
theorem d0_71_ok : packDeeperContSlice 0 71 1 = some d0_71 := by decide +kernel
private def dg0_11 := mergeDC6 d0_66 d0_67 d0_68 d0_69 d0_70 d0_71
private theorem dg0_11_ok : packDeeperContSlice 0 66 6 = some dg0_11 :=
  packDC_merge6 d0_66_ok d0_67_ok d0_68_ok d0_69_ok d0_70_ok d0_71_ok

snap_opt_nat d0_72 := some 0x99fda98f2f5b085ad8d8f59473d720f5c30770bc6084f760000035d534260501ed236fc3fda6dd881b597f5aa7a45524300005fda9f22da3dd72a118e1718acec39e56f2fba6c5cbc67
theorem d0_72_ok : packDeeperContSlice 0 72 1 = some d0_72 := by decide +kernel
snap_opt_nat d0_73 := some 0x9c29f05f2258aedd88b917d223a93d5230041affb97c8a200000381e75ba6d06fb6ae4ec210bce3752ef0ceeb740f49650000629f0cd823f9c21a212006c6c5de666fda68de528c179d
theorem d0_73_ok : packDeeperContSlice 0 73 1 = some d0_73 := by decide +kernel
snap_opt_nat d0_74 := some 0x9e56eba7f31abae57b099be0ffde78070627d745daee784000003a78a8f9614fbc92d020121b2e654cdf499a0b6575b780000656ec22d6e4ae6cb80488fe4063999b5b325c32d1c4da6
theorem d0_74_ok : packDeeperContSlice 0 74 1 = some d0_74 := by decide +kernel
snap_opt_nat d0_75 := some 0xa0849c48eea608f2dc915bacccae932eee59afebf458b99000003ce415246a792a794dc4a667468cedf1984b6673bafa600006849cd19132baf9c02ede1c17d0fe1525c9d4e8b8abb19
theorem d0_75_ok : packDeeperContSlice 0 75 1 = some d0_75 := by decide +kernel
snap_opt_nat d0_76 := some 0xa2b30322d277edfb23223a08eba1e19daf9123f89dc5cc5000003f6101f3ff24aa30b29795d5b9f1e5e2c0eac52480c7300006b303ba88fd597d6db0c3a56c862312077dd004432a599
theorem d0_76_ok : packDeeperContSlice 0 76 1 = some d0_76 := by decide +kernel
snap_opt_nat d0_77 := some 0xa4e22117cfd35795f7da428e1533f1ff73fe82426c6817f0000041efb798de276f1ea343475b2f8680d9194032e6289bf00006e221c00bb24b90db314d89965891168b13ed2152e9910
theorem d0_77_ok : packDeeperContSlice 0 77 1 = some d0_77 := by decide +kernel
private def dg0_12 := mergeDC6 d0_72 d0_73 d0_74 d0_75 d0_76 d0_77
private theorem dg0_12_ok : packDeeperContSlice 0 72 6 = some dg0_12 :=
  packDC_merge6 d0_72_ok d0_73_ok d0_74_ok d0_75_ok d0_76_ok d0_77_ok

def dc0 : Nat := mergeDC13 dg0_0 dg0_1 dg0_2 dg0_3 dg0_4 dg0_5 dg0_6 dg0_7 dg0_8 dg0_9 dg0_10 dg0_11 dg0_12
theorem dc0_ok : packDeeperContSlice 0 0 78 = some dc0 :=
  packDC_merge13 dg0_0_ok dg0_1_ok dg0_2_ok dg0_3_ok dg0_4_ok dg0_5_ok dg0_6_ok dg0_7_ok dg0_8_ok dg0_9_ok dg0_10_ok dg0_11_ok dg0_12_ok

end A156.RowsClosed.Calendar8.Grid
