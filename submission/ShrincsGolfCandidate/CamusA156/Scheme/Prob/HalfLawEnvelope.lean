-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Scheme.Prob.C4DigestRate
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import ShrincsGolfCandidate.CamusText.MathBlocks
set_option autoImplicit false
set_option exponentiation.threshold 512
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
section
namespace A156.HalfLaw
open scoped BigOperators
abbrev NPad : Nat:=1101660160000
abbrev Y1Floor : Nat:=2826571050756
abbrev QMax : Nat:=72
abbrev BScale : Nat:=2 ^ 90
def posCount : Fin 3→ Nat
 | ⟨0,_⟩=>78517370880
 | ⟨1,_⟩=>27783069696
 | ⟨2,_⟩=>838860800
def slotVal : Fin 3→ Nat
 | ⟨0,_⟩=>25
 | ⟨1,_⟩=>30
 | ⟨2,_⟩=>36
def ownerVal : Fin 3→ Nat
 | ⟨0,_⟩=>16
 | ⟨1,_⟩=>32
 | ⟨2,_⟩=>64
def mExp : Fin 3→ Nat
 | ⟨0,_⟩=>0x9be68c5bd033add01cdc4
 | ⟨1,_⟩=>0xbb14a86e2d0ad09355d51
 | ⟨2,_⟩=>0xe07f3084360cfa4a66ffb
def rExp : Fin 3→ Nat
 | ⟨0,_⟩=>0x3d81e4a3064522f907f590e0af71525d51948
 | ⟨1,_⟩=>0x8c304a3e14f00bec5569648cc83d7117ea6e
 | ⟨2,_⟩=>0xd86318e6b2ae8569ca9a5d3da2626547d77
def taylorGo (m D1 D2 : Nat) : Nat→ Nat→ Nat
 | 0,s=>s
 | i + 1,s=>taylorGo m D1 D2 i (D1 + (s * m) / ((i + 1) * D2))
def taylorLower (m : Nat) : Nat :=
 taylorGo m (2 ^ 160) (2 ^ 80) 89 (2 ^ 160)
theorem mExp_le (k : Fin 3) : mExp k * Y1Floor ≤ (NPad - QMax) * slotVal k * 2 ^ 80:=by
 fin_cases k <;> decide +kernel
theorem rExp_taylor (k : Fin 3) : 2 ^ 320 ≤ rExp k * taylorLower (mExp k):=by
 fin_cases k <;> decide +kernel
private theorem horner_step_real {s m k : Nat} {D1 D2 : Nat} (hD1 : 0 < D1) (hD2 : 0 < D2) :
    ((D1 + (s * m) / ((k + 1) * D2) : Nat) : ℝ) / (D1 : ℝ) ≤
      1 + ((m : ℝ) / (D2 : ℝ)) / ((k + 1 : Nat) : ℝ) * ((s : ℝ) / (D1 : ℝ)):=by
  have h1 : (0 : ℝ) < (D1 : ℝ):=by exact_mod_cast hD1
  have h2 : (0 : ℝ) < (D2 : ℝ):=by exact_mod_cast hD2
  have hk : (0 : ℝ) < ((k + 1 : Nat) : ℝ):=by positivity
  rw [Nat.cast_add,add_div,div_self h1.ne']
  apply add_le_add le_rfl
  have hmul : (((s * m) / ((k + 1) * D2) : Nat) : ℝ) * (((k + 1 : Nat) : ℝ) * (D2 : ℝ)) ≤
      (s : ℝ) * (m : ℝ):=by
    exact_mod_cast Nat.div_mul_le_self (s * m) ((k + 1) * D2)
  have hle : (((s * m) / ((k + 1) * D2) : Nat) : ℝ) ≤
      (s : ℝ) * (m : ℝ) / (((k + 1 : Nat) : ℝ) * (D2 : ℝ)):=by
    rw [le_div_iff₀ (mul_pos hk h2)]; exact hmul
  rw [div_le_iff₀ h1]
  refine hle.trans (le_of_eq ?_)
  field_simp [h1.ne',h2.ne',hk.ne']
private theorem taylorGo_le (m D1 D2 : Nat) (hD1 : 0 < D1) (hD2 : 0 < D2) :
  ∀ (k s : Nat),
   (s : ℝ) / (D1 : ℝ) ≤
    ∑ j ∈ Finset.range (90 - k),
     ((m : ℝ) / (D2 : ℝ)) ^ j * (k.factorial : ℝ) / ((k + j).factorial : ℝ)→
   k ≤ 89→
   (taylorGo m D1 D2 k s : ℝ) / (D1 : ℝ) ≤
    ∑ j ∈ Finset.range 90,((m : ℝ) / (D2 : ℝ)) ^ j / (j.factorial : ℝ):=by
 intro k
 induction k with
 | zero =>
  intro s hs _
  simpa only [taylorGo,Nat.sub_zero,Nat.factorial_zero,Nat.cast_one,mul_one,Nat.zero_add] using hs
 | succ k ih =>
  intro s hs hk
  change (taylorGo m D1 D2 k (D1 + (s * m) / ((k + 1) * D2)) : ℝ) / (D1 : ℝ) ≤ _
  apply ih _ _ (by omega)
  have hstep:=(horner_step_real (s:=s) (m:=m) (k:=k) hD1 hD2).trans
   (add_le_add le_rfl (mul_le_mul_of_nonneg_left hs (by positivity)))
  refine hstep.trans (le_of_eq ?_)
  have hr : 90 - k=(90 - (k + 1)) + 1:=by omega
  rw [hr,Finset.sum_range_succ',Finset.mul_sum]
  simp only [pow_zero,one_mul,Nat.add_zero]
  have hkf : (k.factorial : ℝ) ≠ 0:=by exact_mod_cast (Nat.factorial_ne_zero k)
  rw [div_self hkf,add_comm]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  have hk1_ne : ((k + 1 : Nat) : ℝ) ≠ 0:=by positivity
  have hfac : ((k + 1).factorial : ℝ)=((k + 1 : Nat) : ℝ) * (k.factorial : ℝ):=by
   exact_mod_cast Nat.factorial_succ k
  rw [pow_succ',hfac,show k + (j + 1)=k + 1 + j by omega]
  field_simp [hk1_ne]
theorem taylorLower_le_exp (m : Nat) :
   (taylorLower m : ℝ) / (2 : ℝ) ^ 160 ≤ Real.exp ((m : ℝ) / (2 : ℝ) ^ 80):=by
 have hc160 : ((2 ^ 160 : Nat) : ℝ)=(2 : ℝ) ^ 160:=by rw [Nat.cast_pow,Nat.cast_ofNat]
 have hc80 : ((2 ^ 80 : Nat) : ℝ)=(2 : ℝ) ^ 80:=by rw [Nat.cast_pow,Nat.cast_ofNat]
 rw [← hc160,← hc80]
 refine (taylorGo_le m (2 ^ 160) (2 ^ 80) (by positivity) (by positivity) 89 (2 ^ 160) ?_ le_rfl).trans
   (Real.sum_le_exp_of_nonneg (by positivity) 90)
 have h89 : (Nat.factorial 89 : ℝ) ≠ 0:=by exact_mod_cast (Nat.factorial_ne_zero 89)
 have h160 : ((2 ^ 160 : Nat) : ℝ) ≠ 0:=by positivity
 simp only [Nat.reduceSub,Finset.sum_range_one,pow_zero,one_mul,Nat.add_zero]
 rw [div_self h160,div_self h89]
theorem exp_neg_slot_le (k : Fin 3) :
   Real.exp (-(((NPad - QMax) * slotVal k : Nat) : ℝ) / (Y1Floor : ℝ)) ≤
     (rExp k : ℝ) / (2 : ℝ) ^ 160:=by
 have hY : (0 : ℝ) < (Y1Floor : ℝ):=by unfold Y1Floor; positivity
 have hm : (mExp k : ℝ) / (2 : ℝ) ^ 80 ≤ (((NPad - QMax) * slotVal k : Nat) : ℝ) / (Y1Floor : ℝ):=by
   rw [div_le_div_iff₀ (by positivity) hY]
   have hc:=mExp_le k
   have hcR : (mExp k : ℝ) * (Y1Floor : ℝ) ≤ (((NPad - QMax) * slotVal k : Nat) : ℝ) * ((2 ^ 80 : Nat) : ℝ):=by
     exact_mod_cast hc
   rwa [Nat.cast_pow,Nat.cast_ofNat] at hcR
 have hexp_le : Real.exp (-(((NPad - QMax) * slotVal k : Nat) : ℝ) / (Y1Floor : ℝ)) ≤
     Real.exp (-((mExp k : ℝ) / (2 : ℝ) ^ 80)):=by
   apply Real.exp_le_exp.mpr
   linarith
 have htl:=taylorLower_le_exp (mExp k)
 have hrt : (2 : ℝ) ^ 320 ≤ (rExp k : ℝ) * (taylorLower (mExp k) : ℝ):=by
   have hc : ((2 ^ 320 : Nat) : ℝ) ≤ (rExp k : ℝ) * (taylorLower (mExp k) : ℝ):=by
     exact_mod_cast rExp_taylor k
   rwa [Nat.cast_pow,Nat.cast_ofNat] at hc
 refine hexp_le.trans ?_
 rw [Real.exp_neg,inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
 have h320 : (2 : ℝ) ^ 320=(2 : ℝ) ^ 160 * (2 : ℝ) ^ 160:=by rw [← pow_add]
 have h160pos : (0 : ℝ) < (2 : ℝ) ^ 160:=by positivity
 calc (1 : ℝ) = ((2 : ℝ) ^ 160 * (2 : ℝ) ^ 160) / ((2 : ℝ) ^ 160 * (2 : ℝ) ^ 160) := (div_self (mul_pos h160pos h160pos).ne').symm
   _=(2 : ℝ) ^ 320 / ((2 : ℝ) ^ 160 * (2 : ℝ) ^ 160):=by rw [h320]
   _ ≤ ((rExp k : ℝ) * (taylorLower (mExp k) : ℝ)) / ((2 : ℝ) ^ 160 * (2 : ℝ) ^ 160):=by gcongr
   _=((rExp k : ℝ) / (2 : ℝ) ^ 160) * ((taylorLower (mExp k) : ℝ) / (2 : ℝ) ^ 160):=by rw [mul_div_mul_comm]
   _ ≤ ((rExp k : ℝ) / (2 : ℝ) ^ 160) * Real.exp ((mExp k : ℝ) / (2 : ℝ) ^ 80):=by gcongr
def polyStep16Go :
  Nat→ Nat→ Nat→ Nat→ Nat→ Nat→ Nat→ Nat→
  Nat→ Nat→ Nat→ Nat→ Nat→ Nat→ Nat→ Nat→
  Nat→ List Nat→ List Nat→ List Nat × Nat
 | _,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,acc,out,[]=>(out.reverse,acc)
 | w1,w2,w3,w4,w5,w6,w7,w8,w9,w10,w11,w12,w13,w14,w15,w16,acc,out,a0 :: rest =>
  match (64*a0 + 730*w9 + 131*w10 + 66*w12 + 1*w13 + 32*w16) / 1024 with
  | v=>polyStep16Go a0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 (acc + v) (v :: out) rest
def polyStep16 (p : List Nat) : List Nat × Nat :=
 polyStep16Go 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 [] p
def polyStep32Go :
  Nat→ Nat→ Nat→ Nat→ Nat→ Nat→ Nat→ Nat→
  Nat→ Nat→ Nat→ Nat→ Nat→ Nat→ Nat→ Nat→
  Nat→ Nat→ Nat→ Nat→ Nat→ Nat→ Nat→ Nat→
  Nat→ List Nat→ List Nat→ List Nat × Nat
 | _,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,acc,out,[]=>(out.reverse,acc)
 | w1,w2,w3,w4,w5,w6,w7,w8,w9,w10,w11,w12,w13,w14,w15,w16,
  w17,w18,w19,w20,w21,w22,w23,w24,acc,out,a0 :: rest =>
  match (64*a0 + 1491*w9 + 262*w10 + 2*w11 + 130*w12 + 2*w13 + 64*w16 + 2*w17 + 31*w24) / 2048 with
  | v=>polyStep32Go a0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15
    w16 w17 w18 w19 w20 w21 w22 w23 (acc + v) (v :: out) rest
def polyStep32 (p : List Nat) : List Nat × Nat :=
 polyStep32Go 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 [] p
def polyStep64Go :
  Nat→ Nat→ Nat→ Nat→ Nat→ Nat→ Nat→ Nat→
  Nat→ Nat→ Nat→ Nat→ Nat→ Nat→ Nat→ Nat→
  Nat→ Nat→ Nat→ Nat→ Nat→ Nat→ Nat→ Nat→
  Nat→ List Nat→ List Nat→ List Nat × Nat
 | _,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,acc,out,[]=>(out.reverse,acc)
 | w1,w2,w3,w4,w5,w6,w7,w8,w9,w10,w11,w12,w13,w14,w15,w16,
  w17,w18,w19,w20,w21,w22,w23,w24,acc,out,a0 :: rest =>
  match (64*a0 + 3014*w9 + 524*w10 + 4*w11 + 260*w12 + 4*w13 + 128*w16 + 4*w17 + 94*w24) / 4096 with
  | v=>polyStep64Go a0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15
    w16 w17 w18 w19 w20 w21 w22 w23 (acc + v) (v :: out) rest
def polyStep64 (p : List Nat) : List Nat × Nat :=
 polyStep64Go 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 [] p
def runRowsGo (step : List Nat→ List Nat × Nat) : Nat→ List Nat→ List Nat→ List Nat
 | 0,_,acc=>acc.reverse
 | n + 1,p,acc =>
  match step p with
  | (p', s) => runRowsGo step n p' ((BScale - s) :: acc)
def runRows (step : List Nat→ List Nat × Nat) (steps : Nat) : List Nat :=
 runRowsGo step steps (BScale :: List.replicate 511 0) [0]
def outs16 : List Nat:=[
 0,0,0,0,
 0,0,0,0,
 0,0,22,56,
 101,167,242,326,
 422,531,653,789,
 930,1080,1237,1406,
 1586,1758,1942,2136,
 2325,2511,2709,2900,
 3098,3301,3490,3705,
 3910,4121,4378,31722,
 7910254,1546027475,209316480004,20070860084074,
 0x4eb0a2aba408d,0xf6958f3e5508bc,0x235858ae345595a4,0x3b81221677701e9c4,
 0x4988a23ab51e8aa0c6,0x4286c12ca31a9c184a9,0x2bdd35c0d9f59d934485,0x14f9c724a2ab9b2d03df3,
 0x741a34122a2779318cb99,0x1d2ef139dacb9f6fb0dad7,0x56ba5d931bbdbaefd0d658,0xc4b50f0064bbbdece69495,
 0x163969f09b859a01186a7ad,0x2183fa88d84e324c75e71e4,0x2bfe395f4a211f060cc4219,0x342afd528325a390565e34d,
 0x39a9723839145110c6915ff,0x3ce7980aa35e5d6d3b31194,0x3e9cc46fe197c854aa06b74,0x3f6cd949d2c7aac0930b919,
 0x3fc753e0bb667f92f448801,0x3feb97e5ed3b4e12089de47,0x3ff9184f29344f13b6ca7e7,0x3ffdcb5b1ec530dbce7c18f,
 0x3fff550a311cf8c3782ed21,0x3fffcec134f142f7e4380a2,0x3ffff275bc09049a19d134b,0x3ffffc6f8f9f3ed7f5413c5,
 0x3fffff196deb32a00a0d257
]
def outs32 : List Nat:=[
 0,0,0,0,
 0,0,0,0,
 0,57,138,229,
 338,468,610,775,
 948,1126,1325,1522,
 1734,1947,2155,2375,
 2601,2822,3056,3371,
 9650,300736,11457508,355248761,
 9227355668,203630387721,3856790624687,63140745536477,
 901304610079631,0x283016f34ed391,0x1bd2e1e596c3171,0x111195b0cbcde772,
 0x94ebbd9ee30174e0,0x485cd7f30107e5010,0x1f617cdd80814a4ca7,0xc26a3632bbbcdf5c08,
 0x4337f47aea80804e371,0x14bd25af8a226d138829,0x5b376eef3005da54ed44,0x164a91449b3d04f096f06,
 0x4d3fd37335011f99bd0b3,0xec5c51fa7ddb2a3256240,0x27bbaa87fe3b494f467e39,0x5d7b53d9648f480e33cbcf,
 0xbf7d6115e55ec8e57a00d2,0x1547095e39b632fe69cfcd3,0x20d89768a77d337644040a9,0x2c61d4b29a4712332c86a09,
 0x357b83f75b21a747c6ec712,0x3b327ca8540f06c054f0f67,0x3e1d3fd13e3e22b9e8f976a,0x3f5ae39bc553c4ea0ae2bce,
 0x3fce23b135f9c5de74e139c,0x3ff28974245f7e6202578be,0x3ffcb67c64a5426011ef8bb,0x3fff445ed6fccaa91866407,
 0x3fffd978049d3af4c4f6bdc,0x3ffff8a8762d39f91ba11be,0x3ffffeb18c4740e9b4b7585,0x3fffffc81bf6f517ea152cf,
 0x3ffffff72f6e14f98c71545,0x3ffffffeaea9887b07ca62f,0x3fffffffd00411ce91b92ab,0x3ffffffff97bb6385e7ca62,
 0x3fffffffff270355a948d2d
]
def outs64 : List Nat:=[
 0,0,0,0,
 0,0,0,0,
 0,63,140,241,
 355,499,645,822,
 1003,1194,1390,1585,
 1806,2016,2232,2446,
 2670,2901,4931,116011,
 5017767,181387425,5261923656,123312072396,
 2427907112495,40785539106851,590701560300597,7404177635521116,
 81211936309409198,0xae76bac7b1ef619,0x5d5d4c0e1a5ded4a,0x2c68acfdc7b3eeef3,
 0x12d34a37a57b515ac3,0x7220d63480252da621,0x26b76a007d581099d57,0xbc2f43d92e8f4a417b7,
 0x33371cb86e0d0641bd93,0xc7b27f86ca4046f9900f,0x2b84143861a25994070b1,0x876d23eafaa8237efe87d,
 0x17724d2d88d8a179729dd4,0x39a0c6a7867899fd2349c6,0x7d3f76461c299566d9c5ce,0xefc342594fc68adc3f1e7e,
 0x1934b24263b8959c4e0fadf,0x253f7d599a70bf31fbcafe7,0x30a0336df28a1ab75283b6a,0x38f4a0b32e3e22e99dc6da4,
 0x3d7927c63a5bb6a330a44fe,0x3f47a4002693dd2597edda1,0x3fd515def181b6920288cae,0x3ff79cef1c56fbcbb669035,
 0x3ffe972f0fcc3e607617daa,0x3fffcad1e7c017fe46847a5,0x3ffff903788e187bc84bd65,0x3fffff2bc4a2b0253e3848a,
 0x3fffffe9005c36c0b69b1b9,0x3ffffffdb3fa8fc4e7dbe01,0x3fffffffc973fae1a279903,0x3ffffffffb44e4f8dda2d50,
 0x3fffffffff9d3b72e630318,0x3ffffffffff8638acf50ac7,0x3fffffffffff718134b74f7,0x3ffffffffffff6129cd58d7,
 0x3fffffffffffff56c4be98c
]
theorem runRows16_eq : runRows polyStep16 QMax=outs16:=by decide +kernel
theorem runRows32_eq : runRows polyStep32 QMax=outs32:=by decide +kernel
theorem runRows64_eq : runRows polyStep64 QMax=outs64:=by decide +kernel
def outsFor : Fin 3→ List Nat
 | ⟨0,_⟩=>outs16
 | ⟨1,_⟩=>outs32
 | ⟨2,_⟩=>outs64
def pmfW16 : List Nat:=[
 0x3d81e4a3064522f907f590e0af8,0x257509db4202885c52365f6c45cf,0xb67cc5409688b49a19585292e601,0x250b4bdc6055dd862ef80a9d6fb79,
 0x5a3ccd904d232755da7fd37a57f34,0xafd9db68bd6d32077592004542d46,0x11d93654fa6243e3d19b1cabc9e529,0x18d834311100eade345942c8ee8b98,
 0x1e428eef867444aa9386059398c323,0x20c2c1a862299c2dd9e5cd64681cdf,0x1febe04ec027b831915146bdf36ff4,0x1c46a33f85dc6166062adf2d1bb247,
 0x16f5a513e4729f50403931641a9a11,0x11356c988b8c84ab20f4b1a05bb777,0xbfa1ba3cd8e37b826ca5e93502473,0x7c7b3356e54379964121f67c52ef6,
 0x4bceb305d745528e6dc5596604601,0x2b733827344ef8653c703688a3264,0x17853cbef12d5e395b82af83c994d,0xc0fe0521b34993cc36b963516b31,
 0x5e0615b69f1b182510b1631a4867,0x2ba0463886d8c0e75c8bfd8e76e0,0x13526bf35fd0513a2e78ba97a204,0x82f842d77aa8266e2f0fe669a65,
 0x352c2ce23b0b7703d52e8429846,0x14b95d738fbc4a3a8238929c66c,0x7c43e73896202d22686c4daa0d,0x2cd84f7ce8ab22b930b28a5546,
 0xf9b0f75f8e96f1ae1d0b993c5,0x53e4f9328a006a424aa85cd78,0x1b3f916296828cf48a5c7411f,0x89087c83052ced8d22ad8ee7,
 0x29b9c612896a0d0743af93a8,0xc51f79df28f4d0885c2e70c,0x387debd57bd53fdc83ad6a9,0xfba1c4b90f73d8cd972434,
 0x441b5c2ef746c01b9f96d1,0x11ef865f6f2c0fb61aa8a4,0x499567aec59f4384f1eb7,0x126259948f8d73fa5c00b,
 0x47a7112542c569c7bf84,0x11074a71fb0052302797,0x3f35551864372dfda57,0xe52af4a74936e452c3,
 0x32bfc768564538e089,0xafd176ad2e56f833d,0x253df8276004d93f4,0x7b887f26774f70b0,
 0x1913a1c8852574b2,0x4fc8fc8fb65d66c,0xf8c55840085057,0x2f87614bb90ae0,
 0x8e7ee07ced330,460864418606219,83158599304913,0xd6624e19535,
 2563373800644,438192390637,73614706366,12157389154,
 1974316678,315365896,49562224,7665456,
 1167041,174945,25828,3757,
 539,77,11,2,
 1
]
def pmfW32 : List Nat:=[
 0x8c304a3e14f00bec5569648cc9,0x6672963d4909e0922d60b2b3217,0x256efc0cf0018a78560bcf1c9b65,0x91e5d235f3ad890064144c532e38,
 0x1aa7a99fe3e0ef6a3b4ee1fd0090d,0x3e5531bb6b1747d0f00c81e681df5,0x7978b2a6dcf9ce2f8ff43394c4ae1,0xcae6c8cc68c9ccd4ea3dc1f1955eb,
 0x1288de867e18c9640e9aa8ad5d7147,0x1814661b72b5560d15eaf0f3a1e92e,0x1c27c009463715d6e9f9fb0d7f7526,0x1ded8a0ba4246d4793a36943981d92,
 0x1d293d72c52ab6c75c996d4733d592,0x1a3a6f21916a0d9fc55cf0d792fdba,0x15e7c5b6b224f47badf0bcd9813d0a,0x11134656e018479d07255eb6b113f8,
 0xc7a751ef76e470181f91c933e6f80,0x89523225d8c1d14f0a38269c68126,0x5933aa2269a4cd3d9bf480ae7ae9d,0x36e50000ab89afc0cce4758d65313,
 0x2017c401f3bd5ecf991f5045ccaf8,0x11de701d1589b20ca277bbd0e158c,0x97f38059685a1eea7867770c7748,0x4d3f6564a0ad9ca45caf4d8612f5,
 0x25a25c8f8ef74d1eaff4517cde98,0x119a01f509eb09610da996a38bd1,0x7ea6941b9929dcd825ac268aa61,0x36d8d47650a2de7cf944e4c4c6c,
 0x16e75269b21510b6f4ee60e4f3e,0x93c0a1e865f2683ca0c5e25e92,0x3996348c8cc68aeef8be6fc3cb,0x15b87295c488a9018209c03206,
 0x7efbe33617ed57302452cb17d,0x2cfe2dabca64917d6c7140c73,0xf791517a6de925f0cbd565a6,0x52b4a1423e3837ca9d27da35,
 0x1adcb82486ecf160e62fd041,0x87d24f11477e82278da4fe4,0x29cac5b45e90387acbb6a56,0xc87960da830df4e62f1317,
 0x3a99efa6e92a5e0881c390,0x10b64fdc12622e5591401f,0x4a70e50522f56a6ed2aab,0x143df18584817825ce47f,
 0x5610c3619d6335eabe2c,0x165cde197c60b5114d64,0x5af2dfc04e0be9be51a,0x16a04172e97e8d0b03d,
 0x582f667a8a82c6a4a1,0x150b046f3b6bb06d0b,0x4ebc238edaebf2610,0x120d1bc1bd41bde7a,
 0x40f163540f4e2ec5,0xe53cb3683712002,0x31a2ea41b958b66,0xa8d627933401df,
 9922639287864910,0x73b3c1e23c6fc,410338568413341,81320365028565,
 0xe69c08feb00,3037639407059,572866624599,106321712604,
 19424550678,3494190810,619029968,108030370,
 18575733,3147791,525796,86590,
 14062
]
def pmfW64 : List Nat:=[
 0xd86318e6b2ae8569ca9a5d3db,0xbdc237f5c1834ba6c33c42f9b2,0x53341c23b2d3acd9eec284231eb,0x18524fbf56cad970eeba612058d1,
 0x55506ce4018734f326b467bee769,0xef68d44f311e4549ae082b7b03c1,0x22fdc75bb0ef32f79905eeb528076,0x46234b5b03857cc75ff902226b192,
 0x7b037579db44a343d69a4706bd6e6,0xbfc75de777c75108df49150ea6927,0x10d15f7112ac9102b3a19e68516ace,0x1573b81915c9725c8674c64688b278,
 0x191537696f56b6428581d4465ea853,0x1b127e7ab592416720894d5e7e4a99,0x1b21ddaf886f7bb7f7eaa627f21933,0x19612fe98dc1df4eb443d341c96fcf,
 0x1641a5f27b9a95aad27072c3bc55ae,0x125e9694117f2a6f5fb9d8bea643fe,0xe51ae5dc743656baf5f5c360320bb,0xa9304e39b25910cad0b7131ea1035,
 0x76b1dc6182e59e9ed6cd170e8a77b,0x4f4e2bdbbea49b58e95db1a7f692a,0x32943822b58b437e93ec7d9b15188,0x1edb018e09d802caf14e4dd895c65,
 0x1209f93cb8efa9f22e2c8c9c336c2,0xa1fcd16633e28782fb2fe473cea6,0x576ae3e7b56a2c9bf8d780543cc2,0x2d6d9b4432148020bc4b04cdf16d,
 0x16c3b356b775967bad4bee6c2df4,0xb039cddf7feadeac420e4a63a83,0x526bcdfb0c28b252067dcdf18b7,0x254e144d4533fe636099b2ed66c,
 0x105b6d48d0017d0c9bfca029ebd,0x6f46ca51b448c52cd659ca0be8,0x2debdf2ba0c1386a88b2df92b2,0x1268c74f7c3cc82e7ef3071790,
 0x72ccff0b5c20d3eda8f1d8c2e,0x2b88d34b5faee912efbb3e0ca,0x1013186d0880721c55ef76566,0x5c87d7e87ebac7dca8b922b0,
 0x20752256c1a09d1e806e32ae,0xb1b8ef3019dc5137e1ccbdf,0x3b5f4845dbcbf9d316755b9,0x135f946035e204c35ad7969,
 0x62d8c555bf11a042d5d314,0x1ed20e8e79d928de1e0112,0x966a5d6af747021063b05,0x2ce76beb79ba78f5382e7,
 0xd2044951179b679f224a,0x3c234bc818c71d7a36b6,0x10e03e7821dfc5bfda3a,0x4a4946cd38af8079111,
 0x140b646ce1fb204a4e9,0x54e77f24b5b59852b3,0x160fa0a5c98d550ceb,0x5a0c437e294b67958,
 0x168fd933a5ade1ac6,0x58dc6a6573e64de3,0x157f2d0b4582ed77,0x51cbc16d3de5c55,
 86145065370612096,0x4665807b347479,0xfee65b529326e,998709188107573,
 0xc722c7fe03f8,47263533934497,0x92371a270ae,2104204422982,
 434179440431,88289773364,17697120180,3497312899,
 681541384
]
def pmfWFor : Fin 3→ List Nat
 | ⟨0,_⟩=>pmfW16
 | ⟨1,_⟩=>pmfW32
 | ⟨2,_⟩=>pmfW64
def tailWFor : Fin 3→ Nat
 | ⟨0,_⟩=>448
 | ⟨1,_⟩=>269548651
 | ⟨2,_⟩=>0x93cc43eeb4eb
def checkPmfWGo (a r : Nat) : Nat→ List Nat→ Bool
 | q,[]=>q == QMax + 1
 | q,w :: ws =>
  if r * (NPad * a) ^ q ≤ w * (q.factorial * Y1Floor ^ q * 2 ^ 40) then checkPmfWGo a r (q + 1) ws
  else false
def checkPmfW (k : Fin 3) : Bool :=
 checkPmfWGo (slotVal k) (rExp k) 0 (pmfWFor k)
theorem pmfW_valid (k : Fin 3) : checkPmfW k=true:=by
 fin_cases k <;> decide +kernel
theorem tailW_valid (k : Fin 3) :
  (NPad * slotVal k) ^ (QMax + 1) * 2 ^ 120 ≤
   tailWFor k * ((QMax + 1).factorial * Y1Floor ^ (QMax + 1)):=by
 fin_cases k <;> decide +kernel
def classScaledSumGo (u : Nat) : Nat→ Nat→ List Nat→ List Nat→ Nat
 | q,acc,w :: ws,o :: os =>
  let add:=if 22 ≤ q then w * min BScale (2 * u * o) else 0
  classScaledSumGo u (q + 1) (acc + add) ws os
 | _,acc,_,_=>acc
def classScaledSum (k : Fin 3) : Nat :=
 classScaledSumGo (ownerVal k) 0 0 (pmfWFor k) (outsFor k) + tailWFor k * BScale
def totalScaledHalf : Nat :=
 posCount 0 * classScaledSum 0 + posCount 1 * classScaledSum 1 + posCount 2 * classScaledSum 2
-- Legacy bound kept for HalfLawBinom compatibility; tight bound uses effTotalScaledHalf below.
theorem paid_after_switch_with_weak :
  (3377 : ℚ) * A156.Frozen.strike +
   (3800000000 : ℚ) * (A156.Frozen.strike / 2 ^ 24) ≤
   (3800000000 : ℚ) * (A156.Frozen.strike * A156.Frozen.foreignRoot):=by
 decide +kernel
end A156.HalfLaw
end
section
namespace A156.HalfLaw
def expandRle : List (Nat × Nat)→ List Nat
 | []=>[]
 | (c,v) :: rest=>List.replicate c v ++ expandRle rest
def dRle12 : List (Nat × Nat):=[(2053,1663)]
def dRle11 : List (Nat × Nat):=[(866,1727),(1,1726),(159,1725),(1,1726),(1026,1727)]
def dRle10 : List (Nat × Nat):=[(433,1791),(1,1790),(79,1789),(433,1791),(1,1789),(79,1787),(1,1789),(433,1791),(79,1789),(1,1790),(513,1791)]
def dRle9 : List (Nat × Nat):=[(217,1855),(39,1853),(217,1855),(1,1853),(39,1851),(217,1855),(39,1853),(1,1854),(216,1855),(1,1851),(39,1847),(1,1851),(216,1855),(1,1854),(39,1853),(217,1855),(39,1851),(1,1853),(217,1855),(39,1853),(257,1855)]
def dRle8 : List (Nat × Nat):=[(109,1919),(19,1917),(109,1919),(19,1915),(109,1919),(19,1917),(1,1918),(108,1919),(1,1915),(19,1911),(109,1919),(19,1917),(109,1919),(19,1915),(1,1917),(109,1919),(19,1917),(108,1919),(1,1911),(19,1903),(1,1911),(108,1919),(19,1917),(109,1919),(1,1917),(19,1915),(109,1919),(19,1917),(109,1919),(19,1911),(1,1915),(108,1919),(1,1918),(19,1917),(109,1919),(19,1915),(109,1919),(19,1917),(129,1919)]
def dRle7 : List (Nat × Nat):=[(55,1983),(9,1981),(55,1983),(9,1979),(55,1983),(9,1981),(55,1983),(9,1975),(55,1983),(9,1981),(55,1983),(9,1979),(1,1981),(55,1983),(9,1981),(54,1983),(1,1975),(9,1967),(55,1983),(9,1981),(55,1983),(9,1979),(55,1983),(9,1981),(55,1983),(9,1975),(1,1979),(54,1983),(1,1982),(9,1981),(55,1983),(9,1979),(55,1983),(9,1981),(54,1983),(1,1967),(9,1951),(1,1967),(54,1983),(9,1981),(55,1983),(9,1979),(55,1983),(9,1981),(1,1982),(54,1983),(1,1979),(9,1975),(55,1983),(9,1981),(55,1983),(9,1979),(55,1983),(9,1981),(55,1983),(9,1967),(1,1975),(54,1983),(9,1981),(55,1983),(1,1981),(9,1979),(55,1983),(9,1981),(55,1983),(9,1975),(55,1983),(9,1981),(55,1983),(9,1979),(55,1983),(9,1981),(65,1983)]
def dRle6 : List (Nat × Nat):=[(28,2047),(4,2045),(28,2047),(4,2043),(28,2047),(4,2045),(28,2047),(4,2039),(28,2047),(4,2045),(28,2047),(4,2043),(28,2047),(4,2045),(28,2047),(4,2031),(28,2047),(4,2045),(28,2047),(4,2043),(28,2047),(4,2045),(28,2047),(4,2039),(1,2043),(27,2047),(1,2046),(4,2045),(28,2047),(4,2043),(28,2047),(4,2045),(27,2047),(1,2031),(4,2015),(28,2047),(4,2045),(28,2047),(4,2043),(28,2047),(4,2045),(28,2047),(4,2039),(28,2047),(4,2045),(28,2047),(4,2043),(28,2047),(4,2045),(28,2047),(4,2031),(1,2039),(27,2047),(4,2045),(28,2047),(1,2045),(4,2043),(28,2047),(4,2045),(28,2047),(4,2039),(28,2047),(4,2045),(28,2047),(4,2043),(28,2047),(4,2045),(27,2047),(1,2015),(4,1983),(1,2015),(27,2047),(4,2045),(28,2047),(4,2043),(28,2047),(4,2045),(28,2047),(4,2039),(28,2047),(4,2045),(28,2047),(4,2043),(1,2045),(28,2047),(4,2045),(27,2047),(1,2039),(4,2031),(28,2047),(4,2045),(28,2047),(4,2043),(28,2047),(4,2045),(28,2047),(4,2039),(28,2047),(4,2045),(28,2047),(4,2043),(28,2047),(4,2045),(28,2047),(4,2015),(1,2031),(27,2047),(4,2045),(28,2047),(4,2043),(28,2047),(4,2045),(1,2046),(27,2047),(1,2043),(4,2039),(28,2047),(4,2045),(28,2047),(4,2043),(28,2047),(4,2045),(28,2047),(4,2031),(28,2047),(4,2045),(28,2047),(4,2043),(28,2047),(4,2045),(28,2047),(4,2039),(28,2047),(4,2045),(28,2047),(4,2043),(28,2047),(4,2045),(33,2047)]
def dRle5 : List (Nat × Nat):=[(14,2047),(2,2045),(14,2047),(2,2043),(14,2047),(2,2045),(14,2047),(2,2039),(14,2047),(2,2045),(14,2047),(2,2043),(14,2047),(2,2045),(14,2047),(2,2031),(14,2047),(2,2045),(14,2047),(2,2043),(14,2047),(2,2045),(14,2047),(2,2039),(14,2047),(1,2046),(1,2045),(15,2047),(1,2043),(15,2047),(1,2045),(14,2047),(1,2031),(1,2015),(15,2047),(1,2045),(15,2047),(1,2043),(15,2047),(1,2045),(15,2047),(1,2039),(15,2047),(1,2045),(15,2047),(1,2043),(15,2047),(1,2045),(15,2047),(1,2031),(1,2039),(14,2047),(1,2045),(15,2047),(2,2043),(14,2047),(2,2045),(14,2047),(2,2039),(14,2047),(2,2045),(14,2047),(2,2043),(14,2047),(2,2045),(14,2047),(2,1983),(14,2047),(2,2045),(14,2047),(2,2043),(14,2047),(2,2045),(14,2047),(2,2039),(14,2047),(2,2045),(14,2047),(2,2043),(15,2047),(1,2045),(14,2047),(1,2039),(1,2031),(15,2047),(1,2045),(15,2047),(1,2043),(15,2047),(1,2045),(15,2047),(1,2039),(15,2047),(1,2045),(15,2047),(1,2043),(15,2047),(1,2045),(15,2047),(1,2015),(1,2031),(14,2047),(1,2045),(15,2047),(1,2043),(15,2047),(1,2045),(1,2046),(14,2047),(2,2039),(14,2047),(2,2045),(14,2047),(2,2043),(14,2047),(2,2045),(14,2047),(2,2031),(14,2047),(2,2045),(14,2047),(2,2043),(14,2047),(2,2045),(14,2047),(2,2039),(14,2047),(2,2045),(14,2047),(2,2043),(14,2047),(2,2045),(16,2047),(1,2111),(14,2175),(1,2173),(15,2175),(1,2171),(15,2175),(1,2173),(15,2175),(1,2167),(15,2175),(1,2173),(15,2175),(1,2171),(15,2175),(1,2173),(15,2175),(1,2159),(15,2175),(1,2173),(15,2175),(1,2171),(15,2175),(1,2173),(15,2175),(1,2167),(1,2171),(14,2175),(2,2173),(14,2175),(2,2171),(14,2175),(2,2173),(14,2175),(2,2143),(14,2175),(2,2173),(14,2175),(2,2171),(14,2175),(2,2173),(14,2175),(2,2167),(14,2175),(2,2173),(14,2175),(2,2171),(14,2175),(2,2173),(14,2175),(2,2159),(14,2175),(2,2173),(14,2175),(1,2173),(1,2171),(15,2175),(1,2173),(15,2175),(1,2167),(15,2175),(1,2173),(15,2175),(1,2171),(15,2175),(1,2173),(14,2175),(1,2143),(1,2111),(1,2143),(14,2175),(1,2173),(15,2175),(1,2171),(15,2175),(1,2173),(15,2175),(1,2167),(15,2175),(1,2173),(15,2175),(1,2171),(1,2173),(14,2175),(2,2173),(14,2175),(2,2159),(14,2175),(2,2173),(14,2175),(2,2171),(14,2175),(2,2173),(14,2175),(2,2167),(14,2175),(2,2173),(14,2175),(2,2171),(14,2175),(2,2173),(14,2175),(2,2143),(14,2175),(2,2173),(14,2175),(2,2171),(14,2175),(2,2173),(14,2175),(1,2171),(1,2167),(15,2175),(1,2173),(15,2175),(1,2171),(15,2175),(1,2173),(15,2175),(1,2159),(15,2175),(1,2173),(15,2175),(1,2171),(15,2175),(1,2173),(15,2175),(1,2167),(15,2175),(1,2173),(15,2175),(1,2171),(15,2175),(1,2173),(14,2175),(1,2111),(2,2047)]
def dRle4 : List (Nat × Nat):=[(7,2047),(1,2045),(7,2047),(1,2043),(7,2047),(1,2045),(7,2047),(1,2039),(7,2047),(1,2045),(7,2047),(1,2043),(7,2047),(1,2045),(7,2047),(1,2031),(7,2047),(1,2045),(7,2047),(1,2043),(7,2047),(1,2045),(7,2047),(1,2039),(7,2047),(1,2046),(23,2047),(1,2031),(256,2047),(1,2031),(23,2047),(1,2046),(7,2047),(1,2039),(7,2047),(1,2045),(7,2047),(1,2043),(7,2047),(1,2045),(7,2047),(1,2031),(7,2047),(1,2045),(7,2047),(1,2043),(7,2047),(1,2045),(7,2047),(1,2039),(7,2047),(1,2045),(7,2047),(1,2043),(7,2047),(1,2045),(8,2047),(256,2175),(1,2143),(47,2175),(1,2173),(7,2175),(1,2173),(7,2175),(1,2159),(7,2175),(1,2173),(7,2175),(1,2171),(7,2175),(1,2173),(7,2175),(1,2167),(7,2175),(1,2173),(7,2175),(1,2171),(7,2175),(1,2173),(7,2175),(1,2143),(7,2175),(1,2173),(7,2175),(1,2171),(7,2175),(1,2173),(7,2175),(1,2171),(95,2175),(1,2111),(1,2175),(191,2303),(1,2295),(15,2303),(1,2299),(7,2303),(1,2301),(7,2303),(1,2295),(7,2303),(1,2301),(7,2303),(1,2299),(7,2303),(1,2301),(7,2303),(1,2239),(7,2303),(1,2301),(7,2303),(1,2299),(7,2303),(1,2301),(7,2303),(1,2295),(7,2303),(1,2301),(7,2303),(1,2299),(15,2303),(1,2295),(191,2303),(1,2175),(1,2111),(95,2175),(1,2171),(7,2175),(1,2173),(7,2175),(1,2171),(7,2175),(1,2173),(7,2175),(1,2143),(7,2175),(1,2173),(7,2175),(1,2171),(7,2175),(1,2173),(7,2175),(1,2167),(7,2175),(1,2173),(7,2175),(1,2171),(7,2175),(1,2173),(7,2175),(1,2159),(7,2175),(1,2173),(7,2175),(1,2173),(47,2175),(1,2143),(256,2175),(1,2047)]
def dRle3 : List (Nat × Nat):=[(256,2047),(257,2175),(256,2303),(257,2175),(1,2303),(255,2559),(1,2303),(257,2175),(256,2303),(257,2175)]
def dRle2 : List (Nat × Nat):=[(128,2047),(128,2175),(129,2303),(128,2175),(128,2559),(1,2303),(128,2175),(128,2303),(128,2175),(1,2687),(127,3071),(1,2687),(128,2175),(128,2303),(128,2175),(1,2303),(128,2559),(128,2175),(129,2303),(128,2175)]
def dRle1 : List (Nat × Nat):=[(64,2047),(64,2175),(65,2303),(63,2175),(65,2559),(64,2175),(64,2303),(64,2175),(64,3071),(1,2687),(63,2175),(65,2303),(63,2175),(1,2303),(64,2559),(64,2175),(65,2303),(63,2175),(1,3199),(63,4095),(1,3199),(63,2175),(65,2303),(64,2175),(64,2559),(1,2303),(63,2175),(65,2303),(63,2175),(1,2687),(64,3071),(64,2175),(64,2303),(64,2175),(65,2559),(63,2175),(65,2303),(64,2175)]
def dRle0 : List (Nat × Nat):=[(32,2047),(32,2175),(33,2303),(31,2175),(33,2559),(31,2175),(33,2303),(31,2175),(33,3071),(31,2175),(33,2303),(31,2175),(1,2303),(32,2559),(32,2175),(33,2303),(31,2175),(32,4095),(1,3199),(31,2175),(33,2303),(31,2175),(33,2559),(31,2175),(33,2303),(31,2175),(1,2687),(32,3071),(32,2175),(32,2303),(32,2175),(33,2559),(31,2175),(33,2303),(31,2175),(1,4223),(31,6143),(1,4223),(31,2175),(33,2303),(31,2175),(33,2559),(32,2175),(32,2303),(32,2175),(32,3071),(1,2687),(31,2175),(33,2303),(31,2175),(33,2559),(31,2175),(33,2303),(31,2175),(1,3199),(32,4095),(31,2175),(33,2303),(32,2175),(32,2559),(1,2303),(31,2175),(33,2303),(31,2175),(33,3071),(31,2175),(33,2303),(31,2175),(33,2559),(31,2175),(33,2303),(32,2175)]
def binsRle : List (Nat × Nat):=[(32,24),(96,9),(33,10),(95,9),(33,12),(96,9),(32,10),(96,9),(32,16),(1,13),(95,9),(33,10),(95,9),(1,11),(32,12),(96,9),(33,10),(95,9),(1,17),(31,24),(1,17),(95,9),(33,10),(96,9),(32,12),(1,11),(95,9),(33,10),(95,9),(1,13),(32,16),(96,9),(32,10),(96,9),(33,12),(95,9),(33,10),(96,9)]
def dRleAt : Nat→ List (Nat × Nat)
 | 0=>dRle0
 | 1=>dRle1
 | 2=>dRle2
 | 3=>dRle3
 | 4=>dRle4
 | 5=>dRle5
 | 6=>dRle6
 | 7=>dRle7
 | 8=>dRle8
 | 9=>dRle9
 | 10=>dRle10
 | 11=>dRle11
 | _=>dRle12
def splitPairsGo : Nat→ List Nat→ List (Nat × Nat)→ List (Nat × Nat)→
  List (Nat × Nat) × List (Nat × Nat) × Nat
 | prev,[],ev,od=>(ev.reverse,od.reverse,prev)
 | prev,[a],ev,od=>(ev.reverse,((prev,a) :: od).reverse,a)
 | prev,a :: b :: rest,ev,od=>splitPairsGo b rest ((a,b) :: ev) ((prev,a) :: od)
def makeWrapPairs : List Nat→ List (Nat × Nat)
 | []=>[]
 | [x0]=>[(x0,x0)]
 | x0 :: x1 :: rest =>
  match splitPairsGo x1 rest [(x0,x1)] [] with
  | (ev,od,last)=>ev ++ (last,x0) :: od
def multList (i : Nat) : List Nat :=
 let total:=32 * 2 ^ i
 let k:=total / 2053
 let t:=total % 2053
 List.replicate t (k + 1) ++ List.replicate (2053 - t) k
def stepDeltaGo (shift : Nat) :
  List Nat→ List (Nat × Nat)→ List (Nat × Nat)→ List Nat→ List Nat
 | p :: ps,(cl,cr) :: cs,(dl,dr) :: ds,acc =>
  stepDeltaGo shift ps cs ds (((cl + cr - 2 * p) * 2 ^ shift + max dl dr) :: acc)
 | _,_,_,acc=>acc.reverse
def stepDeltaList (shift : Nat) (parent child delta : List Nat) : List Nat :=
 stepDeltaGo shift parent (makeWrapPairs child) (makeWrapPairs delta) []
def checkStep (i : Nat) (dNext dCur : List (Nat × Nat)) : Bool :=
 stepDeltaList (11 - i) (multList i) (multList (i + 1)) (expandRle dNext) == expandRle dCur
theorem c11 : checkStep 11 dRle12 dRle11=true:=by decide +kernel
theorem c10 : checkStep 10 dRle11 dRle10=true:=by decide +kernel
theorem c9 : checkStep 9 dRle10 dRle9=true:=by decide +kernel
theorem c8 : checkStep 8 dRle9 dRle8=true:=by decide +kernel
theorem c7 : checkStep 7 dRle8 dRle7=true:=by decide +kernel
theorem c6 : checkStep 6 dRle7 dRle6=true:=by decide +kernel
theorem c5 : checkStep 5 dRle6 dRle5=true:=by decide +kernel
theorem c4 : checkStep 4 dRle5 dRle4=true:=by decide +kernel
theorem c3 : checkStep 3 dRle4 dRle3=true:=by decide +kernel
theorem c2 : checkStep 2 dRle3 dRle2=true:=by decide +kernel
theorem c1 : checkStep 1 dRle2 dRle1=true:=by decide +kernel
theorem c0 : checkStep 0 dRle1 dRle0=true:=by decide +kernel
def checkBins : Bool :=
 let denom:=32 * 2 ^ 12
 let cap:=List.zipWith (fun c d=>c * 2 ^ 12 + d) (multList 0) (expandRle dRle0)
 cap.map (fun x=>min 512 ((x * 512 + denom - 1) / denom)) == expandRle binsRle
theorem cbins : checkBins=true:=by decide +kernel
theorem binsRle_vals_supported :
  binsRle.all (fun cv=>cv.2 ∈ [9,10,11,12,13,16,17,24])=true:=by
 decide +kernel
theorem binsRle_total_len : (binsRle.map Prod.fst).sum=2053:=by
 decide +kernel
theorem dRle_total_len (i : Nat) : ((dRleAt i).map Prod.fst).sum=2053:=by
 match i with
 | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11=>decide +kernel
 | _ + 12=>change (dRle12.map Prod.fst).sum=2053; decide +kernel
def tailUB : Nat→ Nat→ Nat
 | 0,_=>0
 | k + 1,i =>
  let e:=2 * ((32 * 2 ^ (i + 1)) / 2053 + 1 - (32 * 2 ^ i) / 2053)
  e * 2 ^ k + tailUB k (i + 1)
theorem tailUB_12_le : tailUB 26 12 ≤ 1663 * 2 ^ 26:=by
 decide +kernel
structure Vec8 where
 c9 : Nat
 c10 : Nat
 c11 : Nat
 c12 : Nat
 c13 : Nat
 c16 : Nat
 c17 : Nat
 c24 : Nat
 deriving DecidableEq,Repr
def v8Zero : Vec8:=⟨0,0,0,0,0,0,0,0⟩
def v8Add (a b : Vec8) : Vec8 :=
 ⟨a.c9 + b.c9,a.c10 + b.c10,a.c11 + b.c11,a.c12 + b.c12,
  a.c13 + b.c13,a.c16 + b.c16,a.c17 + b.c17,a.c24 + b.c24⟩
def v8AddScaled (a : Vec8) (k v : Nat) : Vec8 :=
 if k == 0 then a else
 ⟨a.c9 + (if 9 ≤ v then k else 0),
  a.c10 + (if 10 ≤ v then k else 0),
  a.c11 + (if 11 ≤ v then k else 0),
  a.c12 + (if 12 ≤ v then k else 0),
  a.c13 + (if 13 ≤ v then k else 0),
  a.c16 + (if 16 ≤ v then k else 0),
  a.c17 + (if 17 ≤ v then k else 0),
  a.c24 + (if 24 ≤ v then k else 0)⟩
def v8Le (a b : Vec8) : Bool :=
 a.c9 ≤ b.c9 && a.c10 ≤ b.c10 && a.c11 ≤ b.c11 && a.c12 ≤ b.c12 &&
 a.c13 ≤ b.c13 && a.c16 ≤ b.c16 && a.c17 ≤ b.c17 && a.c24 ≤ b.c24
def rleRangeGo (lo hi : Nat) : Nat→ Vec8→ List (Nat × Nat)→ Vec8
 | _,acc,[]=>acc
 | pos,acc,(c,v) :: rest =>
  let e:=pos + c
  let ov:=if lo < e && pos < hi then min hi e - max lo pos else 0
  rleRangeGo lo hi e (v8AddScaled acc ov v) rest
def rleRange (lo hi : Nat) : Vec8 :=
 rleRangeGo lo hi 0 v8Zero binsRle
def totalVec8 : Vec8:=⟨2053,525,263,261,131,129,65,63⟩
theorem ctot8 : rleRange 0 2053=totalVec8:=by decide +kernel
def rangeWrapRle (a len : Nat) : Vec8 :=
 let s:=a % 2053
 let full:=len / 2053
 let rem:=len % 2053
 let base := match full with
   | 0=>v8Zero
   | 1=>totalVec8
   | _=>v8Add totalVec8 totalVec8
 let tail :=
   if s + rem ≤ 2053 then rleRange s (s + rem)
   else v8Add (rleRange s 2053) (rleRange 0 (s + rem - 2053))
 v8Add base tail
def checkEnvGo (u : Nat) (bound : Vec8) : Nat→ Bool
 | 0=>true
 | k + 1 =>
  let own:=k / 2
  let shift:=2053 - (32 * k) % 2053
  let c1:=rangeWrapRle shift (64 * own)
  let c2:=rangeWrapRle (64 * own + 64 + shift) (64 * u - 64 * own - 64)
  if v8Le (v8Add c1 c2) bound then checkEnvGo u bound k else false
def envBound : Fin 3→ Vec8
 | ⟨0,_⟩=>⟨960,230,99,99,33,32,0,0⟩
 | ⟨1,_⟩=>⟨1984,493,231,229,99,97,33,31⟩
 | ⟨2,_⟩=>⟨4032,1018,494,490,230,226,98,94⟩
theorem cenv16 : checkEnvGo 16 (envBound 0) 32=true:=by decide +kernel
theorem cenv32 : checkEnvGo 32 (envBound 1) 64=true:=by decide +kernel
theorem cenv64 : checkEnvGo 64 (envBound 2) 128=true:=by decide +kernel
theorem cenv_all (k : Fin 3) : checkEnvGo (ownerVal k) (envBound k) (2 * ownerVal k)=true:=by
 fin_cases k
 · exact cenv16
 · exact cenv32
 · exact cenv64

-- =====================================================================
-- 16-squaring 2-scalar (C_t, lambda_t) supermartingale certificate
-- =====================================================================
def SScale : Nat := 2 ^ 80
def LScale : Nat := 2 ^ 16

def sqUp (a : Nat) : Nat := (a ^ 2 + SScale - 1) / SScale
def pow2SqUp : Nat → Nat → Nat
 | 0, a => a
 | k + 1, a => sqUp (pow2SqUp k a)

def expUp (xn xd : Nat) : Nat :=
 let N := 65536 * xd
 let D := N - xn
 pow2SqUp 16 ((N * SScale + D - 1) / D)

def expNegUp (xn xd : Nat) : Nat :=
 let N := 65536 * xd
 let D := N + xn
 pow2SqUp 16 ((N * SScale + D - 1) / D)

theorem ceil_div_ge_real {a b : Nat} (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ (((a + b - 1) / b : Nat) : ℝ) := by
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  rw [div_le_iff₀ hbR]
  have h1 : a ≤ ((a + b - 1) / b) * b := by
    have hdiv := Nat.div_add_mod' (a + b - 1) b
    have hmod := Nat.mod_lt (a + b - 1) hb
    omega
  exact_mod_cast h1

theorem sqUp_ge {a : Nat} {x : ℝ} (hx0 : 0 ≤ x) (hxa : x ≤ (a : ℝ) / (SScale : ℝ)) :
    x ^ 2 ≤ (sqUp a : ℝ) / (SScale : ℝ) := by
  have hSpos : (0 : ℝ) < (SScale : ℝ) := by exact_mod_cast (Nat.two_pow_pos 80 : 0 < SScale)
  have hsq : x ^ 2 ≤ ((a : ℝ) / (SScale : ℝ)) ^ 2 := pow_le_pow_left₀ hx0 hxa 2
  have h2 : ((a : ℝ) / (SScale : ℝ)) ^ 2 = ((a ^ 2 : Nat) : ℝ) / (SScale : ℝ) / (SScale : ℝ) := by
    rw [div_pow, sq (SScale : ℝ), div_div, Nat.cast_pow]
  have hceil : ((a ^ 2 : Nat) : ℝ) / (SScale : ℝ) ≤ (sqUp a : ℝ) :=
    ceil_div_ge_real (show 0 < SScale from Nat.two_pow_pos 80)
  exact hsq.trans (h2 ▸ div_le_div_of_nonneg_right hceil hSpos.le)

theorem pow2SqUp_ge (k a : Nat) (x : ℝ) (hx0 : 0 ≤ x) (hxa : x ≤ (a : ℝ) / (SScale : ℝ)) :
      x ^ (2 ^ k) ≤ (pow2SqUp k a : ℝ) / (SScale : ℝ) := by
  induction k with
  | zero =>
    change x ^ 1 ≤ (a : ℝ) / (SScale : ℝ)
    rwa [pow_one]
  | succ k ih =>
    have hpow : x ^ (2 ^ (k + 1)) = (x ^ (2 ^ k)) ^ 2 := by
      rw [Nat.pow_succ 2 k, pow_mul]
    rw [hpow]
    exact sqUp_ge (pow_nonneg hx0 _) ih

theorem exp_le_expUp {xn xd : Nat} (hxd : 0 < xd) (hlt : xn < 65536 * xd) :
    Real.exp ((xn : ℝ) / (xd : ℝ)) ≤ (expUp xn xd : ℝ) / (SScale : ℝ) := by
  set N : Nat := 65536 * xd
  set D : Nat := N - xn
  have hDpos : 0 < D := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.mul_pos (by decide : 0 < 65536) hxd : 0 < N)
  have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hDpos
  have hSpos : (0 : ℝ) < (SScale : ℝ) := by exact_mod_cast (Nat.two_pow_pos 80 : 0 < SScale)
  have hxd_ne : (xd : ℝ) ≠ 0 := (by exact_mod_cast hxd : (0 : ℝ) < (xd : ℝ)).ne'
  have hy : (xn : ℝ) / (xd : ℝ) = (2 ^ 16 : Nat) * ((xn : ℝ) / (N : ℝ)) := by
    dsimp [N]; push_cast; field_simp [hxd_ne]
  rw [hy, Real.exp_nat_mul]
  refine pow2SqUp_ge 16 ((N * SScale + D - 1) / D) (Real.exp ((xn : ℝ) / (N : ℝ)))
    (Real.exp_pos _).le ?_
  have h1 : 1 - (xn : ℝ) / (N : ℝ) ≤ Real.exp (-((xn : ℝ) / (N : ℝ))) := by
    linarith [Real.add_one_le_exp (-((xn : ℝ) / (N : ℝ)))]
  have hDR : (D : ℝ) = (N : ℝ) - (xn : ℝ) := by
    have : xn ≤ N := Nat.le_of_lt hlt
    exact Nat.cast_sub this
  have h1eq : 1 - (xn : ℝ) / (N : ℝ) = (D : ℝ) / (N : ℝ) := by
    rw [hDR]; field_simp [hNpos.ne']
  rw [h1eq] at h1
  have hstep : Real.exp ((xn : ℝ) / (N : ℝ)) ≤ (N : ℝ) / (D : ℝ) := by
    rw [show Real.exp ((xn : ℝ) / (N : ℝ)) = (Real.exp (-((xn : ℝ) / (N : ℝ))))⁻¹ by
      rw [Real.exp_neg, inv_inv]]
    have hinv := inv_anti₀ (div_pos hDposR hNpos) h1
    simpa [inv_div] using hinv
  have hceil : ((N * SScale : Nat) : ℝ) / (D : ℝ) ≤ (((N * SScale + D - 1) / D : Nat) : ℝ) :=
    ceil_div_ge_real hDpos
  refine hstep.trans ?_
  rw [le_div_iff₀ hSpos]
  calc (N : ℝ) / (D : ℝ) * (SScale : ℝ)
      = ((N * SScale : Nat) : ℝ) / (D : ℝ) := by push_cast; ring
    _ ≤ (((N * SScale + D - 1) / D : Nat) : ℝ) := hceil

theorem exp_neg_le_expNegUp {xn xd : Nat} (hxd : 0 < xd) :
    Real.exp (-((xn : ℝ) / (xd : ℝ))) ≤ (expNegUp xn xd : ℝ) / (SScale : ℝ) := by
  set N : Nat := 65536 * xd
  set D : Nat := N + xn
  have hDpos : 0 < D := by dsimp [D, N]; omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.mul_pos (by decide : 0 < 65536) hxd : 0 < N)
  have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hDpos
  have hSpos : (0 : ℝ) < (SScale : ℝ) := by exact_mod_cast (Nat.two_pow_pos 80 : 0 < SScale)
  have hxd_ne : (xd : ℝ) ≠ 0 := (by exact_mod_cast hxd : (0 : ℝ) < (xd : ℝ)).ne'
  have hy : -((xn : ℝ) / (xd : ℝ)) = (2 ^ 16 : Nat) * (-((xn : ℝ) / (N : ℝ))) := by
    dsimp [N]; push_cast; field_simp [hxd_ne]
  rw [hy, Real.exp_nat_mul]
  refine pow2SqUp_ge 16 ((N * SScale + D - 1) / D) (Real.exp (-((xn : ℝ) / (N : ℝ))))
    (Real.exp_pos _).le ?_
  have h1 : 1 + (xn : ℝ) / (N : ℝ) ≤ Real.exp ((xn : ℝ) / (N : ℝ)) := by
    linarith [Real.add_one_le_exp ((xn : ℝ) / (N : ℝ))]
  have h1eq : 1 + (xn : ℝ) / (N : ℝ) = (D : ℝ) / (N : ℝ) := by
    dsimp [D]; push_cast; field_simp [hNpos.ne']
  rw [h1eq] at h1
  have hstep : Real.exp (-((xn : ℝ) / (N : ℝ))) ≤ (N : ℝ) / (D : ℝ) := by
    rw [Real.exp_neg]
    have hinv := inv_anti₀ (div_pos hDposR hNpos) h1
    simpa [inv_div] using hinv
  have hceil : ((N * SScale : Nat) : ℝ) / (D : ℝ) ≤ (((N * SScale + D - 1) / D : Nat) : ℝ) :=
    ceil_div_ge_real hDpos
  refine hstep.trans ?_
  rw [le_div_iff₀ hSpos]
  calc (N : ℝ) / (D : ℝ) * (SScale : ℝ)
      = ((N * SScale : Nat) : ℝ) / (D : ℝ) := by push_cast; ring
    _ ≤ (((N * SScale + D - 1) / D : Nat) : ℝ) := hceil

attribute [local irreducible] SScale LScale sqUp pow2SqUp expUp expNegUp


def superMu (lam : Nat) : Nat :=
  ((expUp (lam * 10) (LScale * 512) - SScale) * 512 + 9) / 10

def superGAt6 (g11 g12 g13 g16 g17 g24 : Nat) : Nat → Nat
  | 0 => 0
  | 1 => g11
  | 2 => g12
  | 3 => g13
  | 4 => g16
  | 5 => g17
  | _ => g24

private theorem superGAt6_step {g11 g12 g13 g16 g17 g24 : Nat}
    (h12 : g11 ≤ g12) (h13 : g12 ≤ g13) (h16 : g13 ≤ g16) (h17 : g16 ≤ g17) (h24 : g17 ≤ g24) :
    ∀ k, superGAt6 g11 g12 g13 g16 g17 g24 k ≤ superGAt6 g11 g12 g13 g16 g17 g24 (k + 1)
  | 0 => Nat.zero_le _
  | 1 => h12
  | 2 => h13
  | 3 => h16
  | 4 => h17
  | 5 => h24
  | _ + 6 => Nat.le_refl _

def superG11 (lam : Nat) : Nat := expUp (lam * 11) (LScale * 512) * 512 - 512 * SScale - superMu lam * 11
def superG12 (lam : Nat) : Nat := max (superG11 lam) (expUp (lam * 12) (LScale * 512) * 512 - 512 * SScale - superMu lam * 12)
def superG13 (lam : Nat) : Nat := max (superG12 lam) (expUp (lam * 13) (LScale * 512) * 512 - 512 * SScale - superMu lam * 13)
def superG16 (lam : Nat) : Nat := max (superG13 lam) (expUp (lam * 16) (LScale * 512) * 512 - 512 * SScale - superMu lam * 16)
def superG17 (lam : Nat) : Nat := max (superG16 lam) (expUp (lam * 17) (LScale * 512) * 512 - 512 * SScale - superMu lam * 17)
def superG24 (lam : Nat) : Nat := max (superG17 lam) (expUp (lam * 24) (LScale * 512) * 512 - 512 * SScale - superMu lam * 24)

def superGIdx (b : Nat) : Nat :=
  (if 10 < b then 1 else 0) + (if 11 < b then 1 else 0) + (if 12 < b then 1 else 0) +
  (if 13 < b then 1 else 0) + (if 16 < b then 1 else 0) + (if 17 < b then 1 else 0)

def superG (lam : Nat) (b : Nat) : Nat :=
  superGAt6 (superG11 lam) (superG12 lam) (superG13 lam) (superG16 lam) (superG17 lam) (superG24 lam) (superGIdx b)

private theorem ind_mono {a b c : Nat} (hab : a ≤ b) :
    (if c < a then 1 else 0) ≤ (if c < b then 1 else 0) := by
  by_cases h : c < a
  · rw [if_pos h, if_pos (Nat.lt_of_lt_of_le h hab)]
  · rw [if_neg h]; exact Nat.zero_le _

theorem superG_mono (lam : Nat) {a b : Nat} (hab : a ≤ b) : superG lam a ≤ superG lam b := by
  have hidx : superGIdx a ≤ superGIdx b := by
    unfold superGIdx
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
      (ind_mono hab) (ind_mono hab)) (ind_mono hab)) (ind_mono hab)) (ind_mono hab)) (ind_mono hab)
  exact monotone_nat_of_le_succ (superGAt6_step
    (Nat.le_max_left _ _) (Nat.le_max_left _ _) (Nat.le_max_left _ _) (Nat.le_max_left _ _) (Nat.le_max_left _ _)) hidx


private theorem superGAt6_0 (a b c d e f : Nat) : superGAt6 a b c d e f 0 = 0 := rfl
private theorem superGAt6_1 (a b c d e f : Nat) : superGAt6 a b c d e f 1 = a := rfl
private theorem superGAt6_2 (a b c d e f : Nat) : superGAt6 a b c d e f 2 = b := rfl
private theorem superGAt6_3 (a b c d e f : Nat) : superGAt6 a b c d e f 3 = c := rfl
private theorem superGAt6_4 (a b c d e f : Nat) : superGAt6 a b c d e f 4 = d := rfl
private theorem superGAt6_5 (a b c d e f : Nat) : superGAt6 a b c d e f 5 = e := rfl
private theorem superGAt6_6 (a b c d e f : Nat) : superGAt6 a b c d e f 6 = f := rfl

theorem superG_0 (lam : Nat) : superG lam 0 = 0 := by rw [superG, show superGIdx 0 = 0 from rfl, superGAt6_0]
theorem superG_9 (lam : Nat) : superG lam 9 = 0 := by rw [superG, show superGIdx 9 = 0 from rfl, superGAt6_0]
theorem superG_10 (lam : Nat) : superG lam 10 = 0 := by rw [superG, show superGIdx 10 = 0 from rfl, superGAt6_0]
theorem superG_11 (lam : Nat) : superG lam 11 = superG11 lam := by rw [superG, show superGIdx 11 = 1 from rfl, superGAt6_1]
theorem superG_12 (lam : Nat) : superG lam 12 = superG12 lam := by rw [superG, show superGIdx 12 = 2 from rfl, superGAt6_2]
theorem superG_13 (lam : Nat) : superG lam 13 = superG13 lam := by rw [superG, show superGIdx 13 = 3 from rfl, superGAt6_3]
theorem superG_16 (lam : Nat) : superG lam 16 = superG16 lam := by rw [superG, show superGIdx 16 = 4 from rfl, superGAt6_4]
theorem superG_17 (lam : Nat) : superG lam 17 = superG17 lam := by rw [superG, show superGIdx 17 = 5 from rfl, superGAt6_5]
theorem superG_24 (lam : Nat) : superG lam 24 = superG24 lam := by rw [superG, show superGIdx 24 = 6 from rfl, superGAt6_6]

def superBNum (eb : Vec8) (lam : Nat) : Nat :=
 let g11 := superG lam 11
 let g12 := superG lam 12
 let g13 := superG lam 13
 let g16 := superG lam 16
 let g17 := superG lam 17
 let g24 := superG lam 24
 (eb.c11 - eb.c12) * g11 + (eb.c12 - eb.c13) * g12 + (eb.c13 - eb.c16) * g13 +
 (eb.c16 - eb.c17) * g16 + (eb.c17 - eb.c24) * g17 + eb.c24 * g24

def superStep (u : Nat) (eb : Vec8) (C lam : Nat) : Nat × Nat :=
 let mu := superMu lam
 let B := (superBNum eb lam + 512 * (64 * u) - 1) / (512 * (64 * u))
 let C' := (C * (SScale + B) + SScale - 1) / SScale
 let dlam := (mu * 39 * LScale + 2048 * SScale - 1) / (2048 * SScale)
 (C', lam - dlam)

def superOut (C lam : Nat) : Nat :=
 min BScale ((C * expNegUp lam LScale * BScale + SScale * SScale - 1) / (SScale * SScale))

def superState (u : Nat) (eb : Vec8) : Nat → Nat × Nat
 | 0 => (SScale, 75 * LScale)
 | t + 1 =>
   let st := superState u eb t
   superStep u eb st.1 st.2

def superRowsGo (u : Nat) (eb : Vec8) : Nat → Nat → Nat → List Nat
 | 0, _, _ => []
 | n + 1, C, lam =>
   let st := superStep u eb C lam
   superOut st.1 st.2 :: superRowsGo u eb n st.1 st.2

def runSuper (u : Nat) (eb : Vec8) (n : Nat) : List Nat :=
 BScale :: superRowsGo u eb n SScale (75 * LScale)

def superCheckGo (u : Nat) (eb : Vec8) : Nat → Nat → Nat → Bool
 | 0, _, _ => true
 | n + 1, C, lam =>
   let ok := decide (lam * 24 < 65536 * (LScale * 512) ∧ SScale ≤ expUp (lam * 10) (LScale * 512))
   let st := superStep u eb C lam
   ok && superCheckGo u eb n st.1 st.2

section
attribute [local irreducible] superStep superOut

theorem superRowsGo_getD (u : Nat) (eb : Vec8) :
    ∀ (n C lam j : Nat), j < n →
      (superRowsGo u eb n C lam).getD j 0 =
        let st := Nat.iterate (fun p => superStep u eb p.1 p.2) (j + 1) (C, lam)
        superOut st.1 st.2
  | 0, _, _, _, hj => by omega
  | n + 1, C, lam, 0, _ => by
    simp only [superRowsGo, List.getD_cons_zero, Nat.zero_add, Function.iterate_one]
  | n + 1, C, lam, j + 1, hj => by
    simp only [superRowsGo, List.getD_cons_succ]
    rw [superRowsGo_getD u eb n _ _ j (by omega)]
    rw [Function.iterate_succ_apply (fun p => superStep u eb p.1 p.2) (j + 1) (C, lam)]

theorem superState_eq_iterate (u : Nat) (eb : Vec8) :
    ∀ t, superState u eb t = Nat.iterate (fun p => superStep u eb p.1 p.2) t (SScale, 75 * LScale)
  | 0 => rfl
  | t + 1 => by
    rw [superState, superState_eq_iterate u eb t, Function.iterate_succ_apply']

theorem runSuper_getD (u : Nat) (eb : Vec8) (n t : Nat) (ht : t ≤ n) :
    (runSuper u eb n).getD t 0 =
      if t = 0 then BScale else superOut (superState u eb t).1 (superState u eb t).2 := by
  cases t with
  | zero => simp [runSuper]
  | succ j =>
    simp only [runSuper, List.getD_cons_succ, Nat.succ_ne_zero, if_false]
    rw [superRowsGo_getD u eb n SScale (75 * LScale) j (by omega), superState_eq_iterate u eb (j + 1)]

theorem superCheckGo_spec (u : Nat) (eb : Vec8) :
    ∀ (n C lam j : Nat), superCheckGo u eb n C lam = true → j < n →
      let st := Nat.iterate (fun p => superStep u eb p.1 p.2) j (C, lam)
      st.2 * 24 < 65536 * (LScale * 512) ∧ SScale ≤ expUp (st.2 * 10) (LScale * 512)
  | 0, _, _, _, _, hj => absurd hj (Nat.not_lt_zero _)
  | n + 1, C, lam, 0, h, _ => by
    rw [superCheckGo, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1
  | n + 1, C, lam, j + 1, h, hj => by
    rw [superCheckGo, Bool.and_eq_true] at h
    have ih := superCheckGo_spec u eb n (superStep u eb C lam).1 (superStep u eb C lam).2 j h.2 (Nat.lt_of_succ_lt_succ hj)
    dsimp only at ih ⊢
    rw [Function.iterate_succ_apply]
    exact ih

end

structure SuperRow where
  C : Nat
  lam : Nat
  mu : Nat
  g11 : Nat
  g12 : Nat
  g13 : Nat
  g16 : Nat
  g17 : Nat
  g24 : Nat

def superRowOk (u : Nat) (eb : Vec8) (r r' : SuperRow) (out : Nat) : Bool :=
  decide (r.lam * 24 < 65536 * (LScale * 512) ∧ SScale ≤ expUp (r.lam * 10) (LScale * 512)) &&
  (r.mu == superMu r.lam) &&
  (r.g11 == expUp (r.lam * 11) (LScale * 512) * 512 - 512 * SScale - r.mu * 11) &&
  (r.g12 == max r.g11 (expUp (r.lam * 12) (LScale * 512) * 512 - 512 * SScale - r.mu * 12)) &&
  (r.g13 == max r.g12 (expUp (r.lam * 13) (LScale * 512) * 512 - 512 * SScale - r.mu * 13)) &&
  (r.g16 == max r.g13 (expUp (r.lam * 16) (LScale * 512) * 512 - 512 * SScale - r.mu * 16)) &&
  (r.g17 == max r.g16 (expUp (r.lam * 17) (LScale * 512) * 512 - 512 * SScale - r.mu * 17)) &&
  (r.g24 == max r.g17 (expUp (r.lam * 24) (LScale * 512) * 512 - 512 * SScale - r.mu * 24)) &&
  (r'.C == (r.C * (SScale + ((eb.c11 - eb.c12) * r.g11 + (eb.c12 - eb.c13) * r.g12 +
    (eb.c13 - eb.c16) * r.g13 + (eb.c16 - eb.c17) * r.g16 + (eb.c17 - eb.c24) * r.g17 +
    eb.c24 * r.g24 + 512 * (64 * u) - 1) / (512 * (64 * u))) + SScale - 1) / SScale) &&
  (r'.lam == r.lam - (r.mu * 39 * LScale + 2048 * SScale - 1) / (2048 * SScale)) &&
  (out == superOut r'.C r'.lam)

section
attribute [local irreducible] superOut
theorem superRowOk_sound {u : Nat} {eb : Vec8} {r r' : SuperRow} {out : Nat}
    (h : superRowOk u eb r r' out = true) :
    (r.lam * 24 < 65536 * (LScale * 512) ∧ SScale ≤ expUp (r.lam * 10) (LScale * 512)) ∧
    superStep u eb r.C r.lam = (r'.C, r'.lam) ∧
    out = superOut r'.C r'.lam := by
  unfold superRowOk at h
  rcases (Bool.and_eq_true _ _).mp h with ⟨h, hout⟩
  rcases (Bool.and_eq_true _ _).mp h with ⟨h, hlam⟩
  rcases (Bool.and_eq_true _ _).mp h with ⟨h, hC⟩
  rcases (Bool.and_eq_true _ _).mp h with ⟨h, h24⟩
  rcases (Bool.and_eq_true _ _).mp h with ⟨h, h17⟩
  rcases (Bool.and_eq_true _ _).mp h with ⟨h, h16⟩
  rcases (Bool.and_eq_true _ _).mp h with ⟨h, h13⟩
  rcases (Bool.and_eq_true _ _).mp h with ⟨h, h12⟩
  rcases (Bool.and_eq_true _ _).mp h with ⟨h, h11⟩
  rcases (Bool.and_eq_true _ _).mp h with ⟨h1, hmu⟩
  rw [decide_eq_true_eq] at h1
  rw [beq_iff_eq] at hmu h11 h12 h13 h16 h17 h24 hC hlam hout
  have hg11 : superG11 r.lam = r.g11 := by unfold superG11; rw [← hmu, ← h11]
  have hg12 : superG12 r.lam = r.g12 := by unfold superG12; rw [hg11, ← hmu, ← h12]
  have hg13 : superG13 r.lam = r.g13 := by unfold superG13; rw [hg12, ← hmu, ← h13]
  have hg16 : superG16 r.lam = r.g16 := by unfold superG16; rw [hg13, ← hmu, ← h16]
  have hg17 : superG17 r.lam = r.g17 := by unfold superG17; rw [hg16, ← hmu, ← h17]
  have hg24 : superG24 r.lam = r.g24 := by unfold superG24; rw [hg17, ← hmu, ← h24]
  have hB : superBNum eb r.lam =
      (eb.c11 - eb.c12) * r.g11 + (eb.c12 - eb.c13) * r.g12 + (eb.c13 - eb.c16) * r.g13 +
      (eb.c16 - eb.c17) * r.g16 + (eb.c17 - eb.c24) * r.g17 + eb.c24 * r.g24 := by
    unfold superBNum
    rw [superG_11, superG_12, superG_13, superG_16, superG_17, superG_24, hg11, hg12, hg13, hg16, hg17, hg24]
  refine ⟨h1, ?_, hout⟩
  unfold superStep
  dsimp only
  rw [hB, ← hmu, ← hC, ← hlam]

end
section
attribute [local irreducible] superStep superOut
def superTraceOk (u : Nat) (eb : Vec8) : Nat → List SuperRow → List Nat → Bool
 | 0, [_], [] => true
 | n + 1, r :: r' :: rs, o :: os => superRowOk u eb r r' o && superTraceOk u eb n (r' :: rs) os
 | _, _, _ => false

theorem superTraceOk_sound (u : Nat) (eb : Vec8) :
    ∀ (n : Nat) (r : SuperRow) (rs : List SuperRow) (os : List Nat),
      superTraceOk u eb n (r :: rs) os = true →
      superCheckGo u eb n r.C r.lam = true ∧ superRowsGo u eb n r.C r.lam = os
  | 0, _, [], [], _ => ⟨rfl, rfl⟩
  | 0, _, _ :: _, _, h => by simp [superTraceOk] at h
  | 0, _, _, _ :: _, h => by simp [superTraceOk] at h
  | n + 1, _, [], _, h => by simp [superTraceOk] at h
  | n + 1, _, _, [], h => by simp [superTraceOk] at h
  | n + 1, r, r' :: rs, o :: os, h => by
    simp only [superTraceOk, Bool.and_eq_true] at h
    obtain ⟨h1, hstep, hout⟩ := superRowOk_sound h.1
    obtain ⟨hchk, hrows⟩ := superTraceOk_sound u eb n r' rs os h.2
    refine ⟨?_, ?_⟩
    · simp only [superCheckGo, hstep, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨h1, hchk⟩
    · simp only [superRowsGo, hstep, ← hout, hrows]

def superTraceListOk (u : Nat) (eb : Vec8) (n C0 lam0 : Nat)
    (trace : List SuperRow) (os : List Nat) : Bool :=
  match trace with
  | [] => false
  | r :: rs => (r.C == C0) && (r.lam == lam0) && superTraceOk u eb n (r :: rs) os

theorem superTraceListOk_sound (u : Nat) (eb : Vec8) (n C0 lam0 : Nat)
    (trace : List SuperRow) (os : List Nat)
    (h : superTraceListOk u eb n C0 lam0 trace os = true) :
    superCheckGo u eb n C0 lam0 = true ∧ superRowsGo u eb n C0 lam0 = os := by
  cases trace with
  | nil => simp [superTraceListOk] at h
  | cons r rs =>
    simp only [superTraceListOk, Bool.and_eq_true, beq_iff_eq] at h
    rw [← h.1.1, ← h.1.2]
    exact superTraceOk_sound u eb n r rs os h.2



end
def superTrace32 : List SuperRow := [
 ⟨1208925819614629174706176, 4915200, 205927484879224028911309005, 216594624584764969489892145, 499847859549158529479635044, 860276192891985277430348695, 2536276257499828631005204784, 3347934312666746532964843619, 15260993946218800269762968776⟩,
 ⟨1885312008898428768764316, 4702616, 189485454812196105345646592, 188716139822086080495198720, 434333208549274035301381120, 745412176042556899141314048, 2177542942541891784427993600, 2864926630065557867399219200, 12718353662441498447118112768⟩,
 ⟨2774230494898558902054391, 4507006, 175249468249142608582608487, 165675160864050227346701203, 380362912164484811709627692, 651109608659755164431718085, 1886257419194060493946390416, 2474277706161886393145247017, 10724764511440542849393508440⟩,
 ⟨3888643769619021622353053, 4326092, 162801679592890048662389504, 146407917473281302186478336, 335367144826860230715436032, 572733403796139969498913024, 1646600044910089315071464960, 2154025894702706947597082368, 9136042083533884814686924800⟩,
 ⟨5232079662095818253611231, 4158028, 151824199826899493201989325, 130131434308999610567143217, 297461026917097617196838500, 506896382715194516326301591, 1447149077926215946908458800, 1888383599410490691587199587, 7851983524710813736353598152⟩,
 ⟨6799452512880573040470400, 4001296, 142070714311376975297617818, 116257992168924577807333986, 265234331974501679062318280, 451072998101172612642775342, 1279483081458025500714717792, 1665757017089177129089266886, 6801266892954884492863764368⟩,
 ⟨8578486623259738149093595, 3854633, 133347370662190597358049076, 104338920329250399558159044, 237613752146882008464086928, 403347211405761847510129756, 1137279197461513022743012032, 1477473837005799952111721356, 5932064396547083896953646880⟩,
 ⟨10551405466234407346359950, 3716975, 125499364361597772298982759, 94026380407459570293182099, 213769573904731066033741612, 362242282888855235124678597, 1015711582400645387929639824, 1316938062487552456112970793, 5206007478108642746757678168⟩,
 ⟨12696629920444158114943266, 3587419, 118401647848061698507351194, 85047233481547719193070946, 193052015197991407559724744, 326604961320283782031126062, 911045707416079290013096544, 1179061874859866884661932486, 4594235754455926643008966032⟩,
 ⟨14990329628855891360872813, 3465190, 111951975520587470680643636, 77184278776962524709552580, 174945685990570625298700176, 295522953572831976172703068, 820352700864016615861094592, 1059867288143431171064955020, 4074712595515827445706085664⟩,
 ⟨17407734227512543540811764, 3349619, 106065978565589795223564954, 70263018471015949193591650, 159037520183201794785504456, 268266922217196472882765870, 741309954270937346786509408, 956208810262752887184248262, 3630395620019984385696561552⟩,
 ⟨19924180984883850393359405, 3240124, 100673385122478838035832167, 64141860979162842159832723, 144993112882854823483364140, 244247824920061669897959877, 672055984947917953264769936, 865572306095513608995079209, 3247945665248534786725409368⟩,
 ⟨22515901743572578896840769, 3136196, 95715208600305183954743962, 58704921657999903187102562, 132539366439008582319895240, 222985694846718906683927598, 611084984107754660510977120, 785929241888054476911310790, 2916810636924846014346284944⟩,
 ⟨25160578471579473836378188, 3037387, 91141549886646682889247796, 53856568474633608623596484, 121451378090350168127435664, 204086117602754283835122524, 557168071233387043480352448, 715628186086506965510225036, 2628559555352907937084655904⟩,
 ⟨27837701728691957949139608, 2943299, 86909835513303277547632384, 49517222397489669171004672, 111542372714607556453115392, 187222223942046405243239168, 509293569668248076911801344, 653312783506084226995756800, 2376390954202904479613769216⟩,
 ⟨30528766588694796615473668, 2853580, 82983658763025773821069415, 45620359356472050621266835, 102656506019955740169356588, 172121801512540929870158021, 466624158274453245963015568, 597862883504886444545626409, 2154780855865482044771482200⟩,
 ⟨33217356074193121423217138, 2767914, 79331560769628254197908020, 42109871499359130187405252, 94662577957556980400998800, 158556121036742949752354140, 428460537483536501685543104, 548344977446347706263748236, 1959200064862403079019197216⟩,
 ⟨35889124865099717480450913, 2686018, 75926290830841438638739252, 38938238699161869607380676, 87449661916938562086883216, 146332143255607561819571292, 394215883171054926893563072, 503977273534074857669807500, 1785913058391177515952566560⟩,
 ⟨38531724902683061195870839, 2607637, 72744100510608813457135821, 36064971379390251234971953, 80923401119228339834292836, 135285948571457065486691735, 363394629326360621292745008, 464100832930930342233167459, 1631817230584370324273540296⟩,
 ⟨41134686937857019565565767, 2532541, 69764220179786812785274727, 33455416214745159606654099, 75003168500665385026224940, 125277699900040101016973253, 335576226133076091313049488, 428157490385272645682638889, 1494320891838729017836892248⟩,
 ⟨43689278100384440398198653, 2460521, 66968372202790275328446157, 31079744523831048866785585, 69619670679504229331547748, 116187410209959740070972311, 310401656788424161312196912, 395671598595923331709469795, 1371245128840150532097278152⟩,
 ⟨46188343594041897441342768, 2391388, 64340463715129909823216896, 28912214986199779148913408, 64713196687916965658415104, 107911840772068891736081664, 287563489016701196362830848, 366236533181377980208567552, 1260750685956137764225883136⟩,
 ⟨48626148797168339509373313, 2324967, 61866136923996983251956429, 26930411854610125438371121, 60231828872314441475786340, 100361367583638838093261207, 266796144515269463030887728, 339501629312740711812338787, 1161271689680967602732201160⟩,
 ⟨50998213040357708061847245, 2261101, 59532737433975497740406836, 25114900962108880062707652, 56130613069432629283700112, 93458490270528784537765212, 247870934239116579170466496, 315165375200280688161887372, 1071476779676359157479214368⟩,
 ⟨53301166664683438004568433, 2199644, 57328898871447260175589479, 23448631583685202880426387, 52370164317279610173426476, 87135408432950023221882053, 230588704217723690054453648, 292965615609188874354589993, 990222043863476085055720536⟩,
 ⟨55532602714078558602676965, 2140462, 55244454653315849443789415, 21916652121406276299501459, 48915990911051301998127404, 81332823953425905263363269, 214776000135258819803256720, 272674356502425905699174185, 916523444828159552722573912⟩,
 ⟨57690946390022728354091751, 2083431, 53270258407733265424740404, 20505790207284877881462212, 45737744496116290984227216, 75998630362004226493152604, 200281030648350107841600704, 254092363605791196581333132, 849530237036121785680513824⟩,
 ⟨59775334276377373374430194, 2028438, 51398125934180731053980058, 19204452712558162309882978, 42808745895113645017810632, 71087075054818430616575278, 186971009253230285155620960, 237045573603463102999015110, 788506393527646088129413520⟩,
 ⟨61785511067305863939169173, 1975378, 49620651913957090300412570, 18002361502349044575039842, 40105370544186744348480712, 66557693688143499055584302, 174728949384763497743563872, 221380839366318143170083782, 732810761023073454422810512⟩,
 ⟨63721732341127837324664727, 1924153, 47931110987021320446788660, 16890374903674943198276036, 37606630814035669644421008, 62374581776207584084354908, 163451437822880437449083072, 206962959004794571562511500, 681882782648052879271661856⟩,
 ⟨65584677944197121685885384, 1874672, 46323401413713883125485466, 15860355082268796679842914, 35293864420473769634155208, 58505849114681892683987246, 153046948897115958325300832, 193672419361356974144358086, 635231471007498833564403600⟩,
 ⟨67375377568959379579411816, 1826851, 44791994925675192273414349, 14905052148557959920165169, 33150462665976637043650148, 54923144880746337171722647, 143434385918259802727375664, 181403447661209830192519267, 592426025984073191182441672⟩,
 ⟨69095147335341527372142180, 1780611, 43331829294617467378860135, 14017965093468518183459219, 31161548694643983747678508, 51601102734442661807245509, 134541440275839891682306448, 170061845896071914867393321, 553086171883761575912250456⟩,
 ⟨70745531373166600636488355, 1735878, 41938272564380244072897332, 13193260072697758588614340, 29313786178280584936363408, 48517007046513306963529820, 126303571830225862129340608, 159563631473202300423682444, 516875710601209122448430880⟩,
 ⟨72328252432351003201189159, 1692584, 40607121495797423990230477, 12425715703053742846079537, 27595249754348891102379108, 45650564385557675081437335, 118663290357700508408729904, 149834071059391885715876195, 483497723912582531163108040⟩,
 ⟨73845172738416630208987237, 1650664, 39334480309193376004319130, 11710605905104150504145506, 25995156716288479763258568, 42983445505480834846255406, 111568842636366316062915680, 140805965803140567492816582, 452687457582539062269902736⟩,
 ⟨75298254882252827950780702, 1610058, 38116798127375093601160244, 11043682286058694425318852, 24503822615127951086385040, 40499202636310594000599900, 104973916129098734394800832, 132419238791957380769367692, 424209898318599448373159200⟩,
 ⟨76689533522241255489971401, 1570709, 36950786501083884310562663, 10421092786160406223983251, 23112474932068884543767340, 38182951413472633906241989, 98836727542763329567204752, 124619744937096275804851241, 397854853822940377664173656⟩,
 ⟨78021088023267750815254883, 1532563, 35833401492355936289125428, 9839342617827981753275844, 21813162115264697195444624, 36021213048171883329736028, 93119548937505498173365440, 117358642954724303135451788, 373434104538393100603789088⟩,
 ⟨79295019970253588822164676, 1495571, 34761885021549726370548992, 9295288237398438493259520, 20598736861092011754406400, 34001880850885628758921984, 87788570153335492860066304, 110592198032318991030447872, 350780109411346331765900800⟩,
 ⟨80513438928529826798810308, 1459685, 33733633019020324277066548, 8786045300762078658528964, 19462647799536872661442448, 32113868891268592697426012, 82812928517961663233810624, 104280530606112983250757004, 329741273253837265217458464⟩,
 ⟨81678443480577587512961220, 1424861, 32746269783164380570657280, 8309006324531172466344960, 18398976573968067025941504, 30347169587905291474954240, 78164825835055567156857856, 98387748753599167282624512, 310181946100103712004940800⟩,
 ⟨82792111535053244955654947, 1391056, 31797550540785259823370036, 7861774248732787641073348, 17402287562853238192322448, 28692600397362704194371164, 73818830148386310352023744, 92881048422513232565781900, 291979039614749367346788640⟩,
 ⟨83856487408845916608899809, 1358230, 30885408408811054182545613, 7442169562492948649221425, 16467642000207507416776292, 27141824206899508331014039, 69751903172281623300292400, 87730736206767872440181347, 275021776217048050399472840⟩,
 ⟨84873575180617173233628723, 1326346, 30007944098116276494237748, 7048209791883962936548292, 15590550634033001913465232, 25687267932230271744218972, 65943162519810798456118464, 82909917156845533900517516, 259210363507075493835766048⟩,
 ⟨85845333873711346601303284, 1295368, 29163362239229840119495629, 6678067541918405568445489, 14766878902575777693922404, 24321962828821781007093911, 62373442865738337775852848, 78393929904193804963432291, 244453889359464857841297608⟩,
 ⟨86773670698002288584371483, 1265262, 28349992117129250029507380, 6330069045476513301130436, 13992842530927126469300112, 23039535166004799033097820, 59025254337624462855505600, 74160286169837011852584332, 230669914586159659587269920⟩,
 ⟨87660437634939156761406123, 1235995, 27566254150716400303680308, 6002669655328860578448580, 13264951952011660192639376, 21834112305246477905187420, 55882521750107730925958336, 70188333969781408273932172, 217783189363417433498651424⟩,
 ⟨88507427592141224823650700, 1207537, 26810707592946038988685005, 5694464660559955476536625, 12580035415170800193855076, 20700359353437028194728855, 52930666532807740807186736, 66459354975804536712774755, 205725806441031552864402120⟩,
 ⟨89316374946836503138294166, 1179859, 26081991134015138066119271, 5404155720508948289693075, 11935163517657904575747884, 19633352736129881563199173, 50156264952110067459384208, 62956127061597391026676521, 194435638367418312508736088⟩,
 ⟨90088953598947031355113952, 1152934, 25378844636385724806980506, 5130552392035803759585378, 11327651877683826229553352, 18628583384725286956822830, 47547046020920879556730976, 59662916969554865430044870, 183856191680496217279612304⟩,
 ⟨90826777390213473432995254, 1126734, 24700026738255264437848423, 4872533756433172737915539, 10754975296189144408991020, 17681813679603601677215685, 45091510885189464223108496, 56564995802935391729735209, 173934943760164745763020376⟩,
 ⟨91531396631202640390500788, 1101235, 24044441268869000046447514, 4629091393902656129743970, 10214862600453996260195016, 16789233324300532942128942, 42779329352943853541380704, 53649135790463511884317894, 164624843296205792520809872⟩,
 ⟨92204302754960986836731901, 1076413, 23411029247901573673784884, 4399282044874330244147652, 9705191037114606153842064, 15947283832914292267393884, 40600877048475604877841600, 50903022932109734481673868, 155882342043829762962786080⟩,
 ⟨92846927326655978078840540, 1052245, 22798792007443967118181632, 4182232077902315475248896, 9223995765948319517331456, 15152673502165984107388160, 38547268218149981536405504, 48315295679164920243828480, 147667449464127868180871168⟩,
 ⟨93460642988214118635643335, 1028709, 22206788315666453678075136, 3977132117741849287912704, 8769457549869273380703232, 14402356399270531977468672, 36610295750652193047971328, 45875466808352100243108096, 139943420214968627029718016⟩,
 ⟨94046764719374162868725852, 1005784, 21634131705060651418361242, 3783232112940381568381026, 8339891464451086517596872, 13693513111204355702149422, 34782376406899032165472864, 43573852160741967249023174, 132676471308526296347703184⟩,
 ⟨94606551347458555939218244, 983450, 21079987989626247540635239, 3599836804147756762403731, 7933736535830420515823916, 13023533095899474258174661, 33056500770150223039195536, 41401505592679345040346921, 125835525879631076283051096⟩,
 ⟨95141207248099124620832605, 961688, 20543572956643673316218624, 3426301558010020322664704, 7549546224557906261760000, 12389998491339385869819648, 31426187476127048812070912, 39350159552471663676282624, 119391980847422991721005568⟩,
 ⟨95651884187846845870822779, 940480, 20024150219846358945889536, 3262028534815371246233344, 7185979680815574346231808, 11790669252429016390861568, 29885441327049581452547584, 37412170756051084072959232, 113319496051588889300169728⟩,
 ⟨96139683267181559823056618, 919808, 19521004957323199055039898, 3106455743036446545955938, 6841777293846589035556040, 11223442460085479705720622, 28428645525656345092594272, 35580383228909816318043846, 107593530270295515511401872⟩,
 ⟨96605655771377521884192982, 899656, 19033491017145010998793780, 2959069251061947587356100, 6515787508940693905219472, 10686396172040267673511772, 27050671492986777052300992, 33848265144120805530325132, 102191738188632944779522336⟩,
 ⟨97050806458358580151254147, 880007, 18560956501794459597633229, 2819378088093171604652849, 6206911118111219950298212, 10177697314674490549583767, 25746639836556405817578288, 32209607162787784037177443, 97093000431921138764497096⟩,
 ⟨97476093415799934286754205, 860846, 18102815048097530959965031, 2686933870042594985812627, 5914144508578910237481260, 9695672660265341215716293, 24512100248123176294795152, 30658747581561823285757481, 92278101615251565257684056⟩,
 ⟨97882431395141370157044233, 842158, 17658496162344724143424512, 2561313929198510606281216, 5636542202976704172068352, 9238746867144377368402432, 23342870510732260144314368, 29190369072329437739425280, 87729074744881763548105728⟩,
 ⟨98270692890313206438638896, 823928, 17227444426543436958201600, 2442119810017661881165056, 5373213413669827764089856, 8805436601839447471737600, 22235019774444499579024896, 27799476931227120609106688, 83429115592107632824930816⟩,
 ⟨98641709303436198997527160, 806143, 16809165657529649750829671, 2328988405313709788462995, 5123346522360731407208236, 8394390612500957142857413, 21184969326263692230699920, 26481524848832760729546537, 79362953547719174660594264⟩,
 ⟨98996274154992069573520860, 788790, 16403178310903398475313716, 2221576736029879045704132, 4886175337378862824077200, 8004334006483652511454556, 20189348521749261670824128, 25232233329118605148958348, 75516273394871052907867424⟩,
 ⟨99335144169316947033667758, 771856, 16009012872462748379503309, 2119560819645306056424753, 4660976506329760497916004, 7634063844890947559023511, 19244982320946140626417968, 24047573510056309559755875, 71875652476564127447378120⟩,
 ⟨99659040406609384223952769, 755329, 15626234382725596682097767, 2022640390664117825224595, 4447079849961061280827180, 7282465987185073377937605, 18348933068743862957669776, 22923819053940427011469609, 68428707702799015119773272⟩,
 ⟨99968650342937123100440460, 739197, 15254418338576689680148122, 1930531503364432604279650, 4243851951331207948401864, 6948487971150544418525230, 17498430218849691817139296, 21857457503011580272411590, 65163811569648547569302928⟩,
 ⟨100264628966662386398777999, 723449, 14893173085486160619554714, 1842971123596242237744738, 4050706215697308311456968, 6631155424522430140441902, 16690911157707884145465440, 20845241037960692159203014, 62070237443765347231401872⟩,
 ⟨100547600761312183167041946, 708074, 0, 0, 0, 0, 0, 0, 0⟩
]
def superTrace64 : List SuperRow := [
 ⟨1208925819614629174706176, 4915200, 205927484879224028911309005, 216594624584764969489892145, 499847859549158529479635044, 860276192891985277430348695, 2536276257499828631005204784, 3347934312666746532964843619, 15260993946218800269762968776⟩,
 ⟨2118176296407870911552447, 4702616, 189485454812196105345646592, 188716139822086080495198720, 434333208549274035301381120, 745412176042556899141314048, 2177542942541891784427993600, 2864926630065557867399219200, 12718353662441498447118112768⟩,
 ⟨3456916547917745475901073, 4507006, 175249468249142608582608487, 165675160864050227346701203, 380362912164484811709627692, 651109608659755164431718085, 1886257419194060493946390416, 2474277706161886393145247017, 10724764511440542849393508440⟩,
 ⟨5313513453329565763300749, 4326092, 162801679592890048662389504, 146407917473281302186478336, 335367144826860230715436032, 572733403796139969498913024, 1646600044910089315071464960, 2154025894702706947597082368, 9136042083533884814686924800⟩,
 ⟨7761926160520057752749602, 4158028, 151824199826899493201989325, 130131434308999610567143217, 297461026917097617196838500, 506896382715194516326301591, 1447149077926215946908458800, 1888383599410490691587199587, 7851983524710813736353598152⟩,
 ⟨10856417705399787656162956, 4001296, 142070714311376975297617818, 116257992168924577807333986, 265234331974501679062318280, 451072998101172612642775342, 1279483081458025500714717792, 1665757017089177129089266886, 6801266892954884492863764368⟩,
 ⟨14628890256530396089248377, 3854633, 133347370662190597358049076, 104338920329250399558159044, 237613752146882008464086928, 403347211405761847510129756, 1137279197461513022743012032, 1477473837005799952111721356, 5932064396547083896953646880⟩,
 ⟨19088619592876069677741233, 3716975, 125499364361597772298982759, 94026380407459570293182099, 213769573904731066033741612, 362242282888855235124678597, 1015711582400645387929639824, 1316938062487552456112970793, 5206007478108642746757678168⟩,
 ⟨24223854888178840048986168, 3587419, 118401647848061698507351194, 85047233481547719193070946, 193052015197991407559724744, 326604961320283782031126062, 911045707416079290013096544, 1179061874859866884661932486, 4594235754455926643008966032⟩,
 ⟨30004674918985310788062872, 3465190, 111951975520587470680643636, 77184278776962524709552580, 174945685990570625298700176, 295522953572831976172703068, 820352700864016615861094592, 1059867288143431171064955020, 4074712595515827445706085664⟩,
 ⟨36386500519978792759566989, 3349619, 106065978565589795223564954, 70263018471015949193591650, 159037520183201794785504456, 268266922217196472882765870, 741309954270937346786509408, 956208810262752887184248262, 3630395620019984385696561552⟩,
 ⟨43313804542135459976047690, 3240124, 100673385122478838035832167, 64141860979162842159832723, 144993112882854823483364140, 244247824920061669897959877, 672055984947917953264769936, 865572306095513608995079209, 3247945665248534786725409368⟩,
 ⟨50723670312312880125987409, 3136196, 95715208600305183954743962, 58704921657999903187102562, 132539366439008582319895240, 222985694846718906683927598, 611084984107754660510977120, 785929241888054476911310790, 2916810636924846014346284944⟩,
 ⟨58548988520175379814068759, 3037387, 91141549886646682889247796, 53856568474633608623596484, 121451378090350168127435664, 204086117602754283835122524, 557168071233387043480352448, 715628186086506965510225036, 2628559555352907937084655904⟩,
 ⟨66721173468017268453592986, 2943299, 86909835513303277547632384, 49517222397489669171004672, 111542372714607556453115392, 187222223942046405243239168, 509293569668248076911801344, 653312783506084226995756800, 2376390954202904479613769216⟩,
 ⟨75172348426005615211093725, 2853580, 82983658763025773821069415, 45620359356472050621266835, 102656506019955740169356588, 172121801512540929870158021, 466624158274453245963015568, 597862883504886444545626409, 2154780855865482044771482200⟩,
 ⟨83837056895465224963467734, 2767914, 79331560769628254197908020, 42109871499359130187405252, 94662577957556980400998800, 158556121036742949752354140, 428460537483536501685543104, 548344977446347706263748236, 1959200064862403079019197216⟩,
 ⟨92653487284742233205875394, 2686018, 75926290830841438638739252, 38938238699161869607380676, 87449661916938562086883216, 146332143255607561819571292, 394215883171054926893563072, 503977273534074857669807500, 1785913058391177515952566560⟩,
 ⟨101564318393854175327034297, 2607637, 72744100510608813457135821, 36064971379390251234971953, 80923401119228339834292836, 135285948571457065486691735, 363394629326360621292745008, 464100832930930342233167459, 1631817230584370324273540296⟩,
 ⟨110517229994100258366594348, 2532541, 69764220179786812785274727, 33455416214745159606654099, 75003168500665385026224940, 125277699900040101016973253, 335576226133076091313049488, 428157490385272645682638889, 1494320891838729017836892248⟩,
 ⟨119465154876826899142234804, 2460521, 66968372202790275328446157, 31079744523831048866785585, 69619670679504229331547748, 116187410209959740070972311, 310401656788424161312196912, 395671598595923331709469795, 1371245128840150532097278152⟩,
 ⟨128366316550497301190812919, 2391388, 64340463715129909823216896, 28912214986199779148913408, 64713196687916965658415104, 107911840772068891736081664, 287563489016701196362830848, 366236533181377980208567552, 1260750685956137764225883136⟩,
 ⟨137184129210971654707908081, 2324967, 61866136923996983251956429, 26930411854610125438371121, 60231828872314441475786340, 100361367583638838093261207, 266796144515269463030887728, 339501629312740711812338787, 1161271689680967602732201160⟩,
 ⟨145886948942552273381534019, 2261101, 59532737433975497740406836, 25114900962108880062707652, 56130613069432629283700112, 93458490270528784537765212, 247870934239116579170466496, 315165375200280688161887372, 1071476779676359157479214368⟩,
 ⟨154447810135762859129609878, 2199644, 57328898871447260175589479, 23448631583685202880426387, 52370164317279610173426476, 87135408432950023221882053, 230588704217723690054453648, 292965615609188874354589993, 990222043863476085055720536⟩,
 ⟨162844061826306603761339119, 2140462, 55244454653315849443789415, 21916652121406276299501459, 48915990911051301998127404, 81332823953425905263363269, 214776000135258819803256720, 272674356502425905699174185, 916523444828159552722573912⟩,
 ⟨171057003731536138986128782, 2083431, 53270258407733265424740404, 20505790207284877881462212, 45737744496116290984227216, 75998630362004226493152604, 200281030648350107841600704, 254092363605791196581333132, 849530237036121785680513824⟩,
 ⟨179071507015038976873338688, 2028438, 51398125934180731053980058, 19204452712558162309882978, 42808745895113645017810632, 71087075054818430616575278, 186971009253230285155620960, 237045573603463102999015110, 788506393527646088129413520⟩,
 ⟨186875661272817521970702542, 1975378, 49620651913957090300412570, 18002361502349044575039842, 40105370544186744348480712, 66557693688143499055584302, 174728949384763497743563872, 221380839366318143170083782, 732810761023073454422810512⟩,
 ⟨194460413748010788520742095, 1924153, 47931110987021320446788660, 16890374903674943198276036, 37606630814035669644421008, 62374581776207584084354908, 163451437822880437449083072, 206962959004794571562511500, 681882782648052879271661856⟩,
 ⟨201819225626463257494534721, 1874672, 46323401413713883125485466, 15860355082268796679842914, 35293864420473769634155208, 58505849114681892683987246, 153046948897115958325300832, 193672419361356974144358086, 635231471007498833564403600⟩,
 ⟨208947758379044858935663693, 1826851, 44791994925675192273414349, 14905052148557959920165169, 33150462665976637043650148, 54923144880746337171722647, 143434385918259802727375664, 181403447661209830192519267, 592426025984073191182441672⟩,
 ⟨215843591129288241681911145, 1780611, 43331829294617467378860135, 14017965093468518183459219, 31161548694643983747678508, 51601102734442661807245509, 134541440275839891682306448, 170061845896071914867393321, 553086171883761575912250456⟩,
 ⟨222505949157096886622393279, 1735878, 41938272564380244072897332, 13193260072697758588614340, 29313786178280584936363408, 48517007046513306963529820, 126303571830225862129340608, 159563631473202300423682444, 516875710601209122448430880⟩,
 ⟨228935462677839662068160799, 1692584, 40607121495797423990230477, 12425715703053742846079537, 27595249754348891102379108, 45650564385557675081437335, 118663290357700508408729904, 149834071059391885715876195, 483497723912582531163108040⟩,
 ⟨235133963792864257491798004, 1650664, 39334480309193376004319130, 11710605905104150504145506, 25995156716288479763258568, 42983445505480834846255406, 111568842636366316062915680, 140805965803140567492816582, 452687457582539062269902736⟩,
 ⟨241104281884375631479792878, 1610058, 38116798127375093601160244, 11043682286058694425318852, 24503822615127951086385040, 40499202636310594000599900, 104973916129098734394800832, 132419238791957380769367692, 424209898318599448373159200⟩,
 ⟨246850082834000205909838710, 1570709, 36950786501083884310562663, 10421092786160406223983251, 23112474932068884543767340, 38182951413472633906241989, 98836727542763329567204752, 124619744937096275804851241, 397854853822940377664173656⟩,
 ⟨252375712757929372392961827, 1532563, 35833401492355936289125428, 9839342617827981753275844, 21813162115264697195444624, 36021213048171883329736028, 93119548937505498173365440, 117358642954724303135451788, 373434104538393100603789088⟩,
 ⟨257686063061129747826561990, 1495571, 34761885021549726370548992, 9295288237398438493259520, 20598736861092011754406400, 34001880850885628758921984, 87788570153335492860066304, 110592198032318991030447872, 350780109411346331765900800⟩,
 ⟨262786471731321884997359013, 1459685, 33733633019020324277066548, 8786045300762078658528964, 19462647799536872661442448, 32113868891268592697426012, 82812928517961663233810624, 104280530606112983250757004, 329741273253837265217458464⟩,
 ⟨267682606945911815530993928, 1424861, 32746269783164380570657280, 8309006324531172466344960, 18398976573968067025941504, 30347169587905291474954240, 78164825835055567156857856, 98387748753599167282624512, 310181946100103712004940800⟩,
 ⟨272380391738831366274444996, 1391056, 31797550540785259823370036, 7861774248732787641073348, 17402287562853238192322448, 28692600397362704194371164, 73818830148386310352023744, 92881048422513232565781900, 291979039614749367346788640⟩,
 ⟨276885917372421328114720684, 1358230, 30885408408811054182545613, 7442169562492948649221425, 16467642000207507416776292, 27141824206899508331014039, 69751903172281623300292400, 87730736206767872440181347, 275021776217048050399472840⟩,
 ⟨281205385483802872462838721, 1326346, 30007944098116276494237748, 7048209791883962936548292, 15590550634033001913465232, 25687267932230271744218972, 65943162519810798456118464, 82909917156845533900517516, 259210363507075493835766048⟩,
 ⟨285345060401953160366929978, 1295368, 29163362239229840119495629, 6678067541918405568445489, 14766878902575777693922404, 24321962828821781007093911, 62373442865738337775852848, 78393929904193804963432291, 244453889359464857841297608⟩,
 ⟨289311215375322068011761632, 1265262, 28349992117129250029507380, 6330069045476513301130436, 13992842530927126469300112, 23039535166004799033097820, 59025254337624462855505600, 74160286169837011852584332, 230669914586159659587269920⟩,
 ⟨293110095110561511957238278, 1235995, 27566254150716400303680308, 6002669655328860578448580, 13264951952011660192639376, 21834112305246477905187420, 55882521750107730925958336, 70188333969781408273932172, 217783189363417433498651424⟩,
 ⟨296747878414788477741723687, 1207537, 26810707592946038988685005, 5694464660559955476536625, 12580035415170800193855076, 20700359353437028194728855, 52930666532807740807186736, 66459354975804536712774755, 205725806441031552864402120⟩,
 ⟨300230661587725860551482500, 1179859, 26081991134015138066119271, 5404155720508948289693075, 11935163517657904575747884, 19633352736129881563199173, 50156264952110067459384208, 62956127061597391026676521, 194435638367418312508736088⟩,
 ⟨303564432854243508639117206, 1152934, 25378844636385724806980506, 5130552392035803759585378, 11327651877683826229553352, 18628583384725286956822830, 47547046020920879556730976, 59662916969554865430044870, 183856191680496217279612304⟩,
 ⟨306755058600554987649356871, 1126734, 24700026738255264437848423, 4872533756433172737915539, 10754975296189144408991020, 17681813679603601677215685, 45091510885189464223108496, 56564995802935391729735209, 173934943760164745763020376⟩,
 ⟨309808254156708233136540207, 1101235, 24044441268869000046447514, 4629091393902656129743970, 10214862600453996260195016, 16789233324300532942128942, 42779329352943853541380704, 53649135790463511884317894, 164624843296205792520809872⟩,
 ⟨312729591196259269408777445, 1076413, 23411029247901573673784884, 4399282044874330244147652, 9705191037114606153842064, 15947283832914292267393884, 40600877048475604877841600, 50903022932109734481673868, 155882342043829762962786080⟩,
 ⟨315524481901680237623282184, 1052245, 22798792007443967118181632, 4182232077902315475248896, 9223995765948319517331456, 15152673502165984107388160, 38547268218149981536405504, 48315295679164920243828480, 147667449464127868180871168⟩,
 ⟨318198172630834336661769693, 1028709, 22206788315666453678075136, 3977132117741849287912704, 8769457549869273380703232, 14402356399270531977468672, 36610295750652193047971328, 45875466808352100243108096, 139943420214968627029718016⟩,
 ⟨320755739986244398383211877, 1005784, 21634131705060651418361242, 3783232112940381568381026, 8339891464451086517596872, 13693513111204355702149422, 34782376406899032165472864, 43573852160741967249023174, 132676471308526296347703184⟩,
 ⟨323202088904506901924707699, 983450, 21079987989626247540635239, 3599836804147756762403731, 7933736535830420515823916, 13023533095899474258174661, 33056500770150223039195536, 41401505592679345040346921, 125835525879631076283051096⟩,
 ⟨325541952430997584293940504, 961688, 20543572956643673316218624, 3426301558010020322664704, 7549546224557906261760000, 12389998491339385869819648, 31426187476127048812070912, 39350159552471663676282624, 119391980847422991721005568⟩,
 ⟨327779892887940137432511926, 940480, 20024150219846358945889536, 3262028534815371246233344, 7185979680815574346231808, 11790669252429016390861568, 29885441327049581452547584, 37412170756051084072959232, 113319496051588889300169728⟩,
 ⟨329920304182281960269850723, 919808, 19521004957323199055039898, 3106455743036446545955938, 6841777293846589035556040, 11223442460085479705720622, 28428645525656345092594272, 35580383228909816318043846, 107593530270295515511401872⟩,
 ⟨331967409926783350212578310, 899656, 19033491017145010998793780, 2959069251061947587356100, 6515787508940693905219472, 10686396172040267673511772, 27050671492986777052300992, 33848265144120805530325132, 102191738188632944779522336⟩,
 ⟨333925272860882612607189197, 880007, 18560956501794459597633229, 2819378088093171604652849, 6206911118111219950298212, 10177697314674490549583767, 25746639836556405817578288, 32209607162787784037177443, 97093000431921138764497096⟩,
 ⟨335797789659076541391391170, 860846, 18102815048097530959965031, 2686933870042594985812627, 5914144508578910237481260, 9695672660265341215716293, 24512100248123176294795152, 30658747581561823285757481, 92278101615251565257684056⟩,
 ⟨337588701531162075506321147, 842158, 17658496162344724143424512, 2561313929198510606281216, 5636542202976704172068352, 9238746867144377368402432, 23342870510732260144314368, 29190369072329437739425280, 87729074744881763548105728⟩,
 ⟨339301595291607022471203151, 823928, 17227444426543436958201600, 2442119810017661881165056, 5373213413669827764089856, 8805436601839447471737600, 22235019774444499579024896, 27799476931227120609106688, 83429115592107632824930816⟩,
 ⟨340939905171377021316665560, 806143, 16809165657529649750829671, 2328988405313709788462995, 5123346522360731407208236, 8394390612500957142857413, 21184969326263692230699920, 26481524848832760729546537, 79362953547719174660594264⟩,
 ⟨342506924024596372059419675, 788790, 16403178310903398475313716, 2221576736029879045704132, 4886175337378862824077200, 8004334006483652511454556, 20189348521749261670824128, 25232233329118605148958348, 75516273394871052907867424⟩,
 ⟨344005805441018523996816561, 771856, 16009012872462748379503309, 2119560819645306056424753, 4660976506329760497916004, 7634063844890947559023511, 19244982320946140626417968, 24047573510056309559755875, 71875652476564127447378120⟩,
 ⟨345439566325647432938935613, 755329, 15626234382725596682097767, 2022640390664117825224595, 4447079849961061280827180, 7282465987185073377937605, 18348933068743862957669776, 22923819053940427011469609, 68428707702799015119773272⟩,
 ⟨346811093929868997821402772, 739197, 15254418338576689680148122, 1930531503364432604279650, 4243851951331207948401864, 6948487971150544418525230, 17498430218849691817139296, 21857457503011580272411590, 65163811569648547569302928⟩,
 ⟨348123148739705830347274080, 723449, 14893173085486160619554714, 1842971123596242237744738, 4050706215697308311456968, 6631155424522430140441902, 16690911157707884145465440, 20845241037960692159203014, 62070237443765347231401872⟩,
 ⟨349378371502027245078790257, 708074, 0, 0, 0, 0, 0, 0, 0⟩
]
def superOuts32 : List Nat := [
 0x40000000000000000000000,
 0x63d,
 0x92e,
 0xcde,
 0x1150,
 0x1680,
 0x1c63,
 0x22ea,
 0x7e08,
 0x2b663,
 0x11c632,
 0x6b2037,
 0x24e2bb6,
 0xb9f307f,
 0x35fa9a55,
 0xe882d4e1,
 0x3a627eb55,
 0xdbeb14a15,
 0x30c365363f,
 0xa39e4347e0,
 0x2092cdbf4e6,
 0x62d4c54a735,
 0x11e841b20fb0,
 0x31bdbcb8910e,
 0x84b963510c3e,
 0x154ff53841055,
 0x34d647b59fd60,
 0x7ea67e508adb6,
 0x1260d94a029252,
 0x2966a7f8db3cba,
 0x5aa1cdce58e0ad,
 0xc11552829d4a40,
 0x190da91bdc0842f,
 0x32bfe9f24402f30,
 0x646c0568b7af357,
 0xc2536994da778d3,
 0x1701c8b4c1a40165,
 0x2ab451abb92949bd,
 0x4dbd608108c61584,
 0x8ae8a2fcbe5a81a8,
 0xf3d36f565f3bebbb,
 0x1a4bd592bfdca94a6,
 0x2ca3c01fe25e042a0,
 0x4a993bb56d44a0330,
 0x7acc27828bd54e192,
 0xc73b0f3da4cae1524,
 0x13ec49dd2bee7dca13,
 0x1f73f1a212d3b572d5,
 0x3104fe5099ab76c165,
 0x4b74653a97c253fc24,
 0x72c388acc0bb4ce7e7,
 0xac8dadb039dbbeafca,
 0x10092fd2ed21fe33904,
 0x1796f8a1cb42f71f5e6,
 0x22582ccaddd07fb12ab,
 0x3181426c7597099c99b,
 0x46ac04b38c4735daec9,
 0x63f3d119c0ecf21253d,
 0x8c18281e4ca8127b5b5,
 0xc2a68e03380396c19d5,
 0x10c2dcd3ebfa9e8ec134,
 0x16e78952d8e5f5a79722,
 0x1f0d7e0f4688406ae149,
 0x29c73329ccfae32da001,
 0x37cac7ed2e80bd0c9d08,
 0x49f92e4ba283342cac3a,
 0x6165bbcc950b01cc283c,
 0x7f5fa118fe69339a7011,
 0xa57c6bf1c6c1e893787a,
 0xd5a31f89cbd630dbfc6d,
 0x112199b2a7647179c2e14,
 0x15d91ede60e23b92a5090,
 0x1bb3aac41d5ae1229ab8c
]
def superOuts64 : List Nat := [
 0x40000000000000000000000,
 0x703,
 0xb71,
 0x1195,
 0x19af,
 0x23ec,
 0x3068,
 0x3f29,
 0xf074,
 0x56de2,
 0x252709,
 0xe8e25c,
 0x531885a,
 0x1b0b4dcf,
 0x8160502a,
 0x23c85bb7a,
 0x935b5b215,
 0x237c1093a5,
 0x808882a650,
 0x1b798804709,
 0x5911da3e266,
 0x112abb8e1431,
 0x32851bbf63f9,
 0x8e4a7e4b46fd,
 0x18096608b1278,
 0x3e7f13839a8b0,
 0x9caa3497eb607,
 0x17b6970b24f040,
 0x3796399d96ea54,
 0x7e580d72d1b46e,
 0x116e551639a6886,
 0x256cc96e760c70d,
 0x4e436146de337b4,
 0x9f9da2b69a4e6f3,
 0x13ddbc460b5f0801,
 0x26ac32080551e170,
 0x49ab080199821d1e,
 0x897534f333e9a79b,
 0xfb7736a695d3223a,
 0x1c369ddaaad8d99b8,
 0x31bd1c0e6a4bd57b3,
 0x562e1011b67d0d823,
 0x92dc84bd63853423d,
 0xf651321ec4ee4edb7,
 0x196db1a2a9eedb0cc1,
 0x2963b4cf53d549de76,
 0x426cd1fcaf4f10a3c4,
 0x692b464de49731a5fe,
 0xa45a4a3b59a8c294cb,
 0xfda2b191e495f47fd6,
 0x182b5810438d24f070f,
 0x246c693b79a91ba757d,
 0x3646e9a241c4870b8f3,
 0x50026542cdfef26ec99,
 0x74b6b5dc3b71780b935,
 0xa88ba8d774f23771792,
 0xf1089b9d56ca3935a16,
 0x155770b3d8c614517bc5,
 0x1df5b5c6df048b5b36d7,
 0x29b075a7789272c6ed28,
 0x3984da59c39e30352f26,
 0x4eb4f472793b52681579,
 0x6ad8074cc1c6cc82ee0d,
 0x8fec2825369383f12491,
 0xc06c2c3933fa4e3705d1,
 0xff68dc9c6d814943556e,
 0x150a39e0ce3326df267c1,
 0x1b8afbfb7ddd0dcef54dd,
 0x23d177d661d44ecc310e4,
 0x2e48323c85352b13f9823,
 0x3b6e84b346e39b358d5ed,
 0x4bdb8ec5a8ece6ee1d226,
 0x6041cfe6fb41a282fbbc5
]

theorem superTrace32_ok : superTraceListOk 32 (envBound 1) QMax SScale (75 * LScale) superTrace32 superOuts32.tail = true := by
  decide +kernel
theorem superTrace64_ok : superTraceListOk 64 (envBound 2) QMax SScale (75 * LScale) superTrace64 superOuts64.tail = true := by
  decide +kernel

theorem superCheck32 : superCheckGo 32 (envBound 1) QMax SScale (75 * LScale) = true :=
  (superTraceListOk_sound 32 (envBound 1) QMax SScale (75 * LScale) superTrace32 superOuts32.tail superTrace32_ok).1
theorem superCheck64 : superCheckGo 64 (envBound 2) QMax SScale (75 * LScale) = true :=
  (superTraceListOk_sound 64 (envBound 2) QMax SScale (75 * LScale) superTrace64 superOuts64.tail superTrace64_ok).1
theorem runSuper32_eq : runSuper 32 (envBound 1) QMax = superOuts32 :=
  (congrArg (BScale :: ·)
    (superTraceListOk_sound 32 (envBound 1) QMax SScale (75 * LScale) superTrace32 superOuts32.tail superTrace32_ok).2).trans
    (by decide : BScale :: superOuts32.tail = superOuts32)
theorem runSuper64_eq : runSuper 64 (envBound 2) QMax = superOuts64 :=
  (congrArg (BScale :: ·)
    (superTraceListOk_sound 64 (envBound 2) QMax SScale (75 * LScale) superTrace64 superOuts64.tail superTrace64_ok).2).trans
    (by decide : BScale :: superOuts64.tail = superOuts64)

def effOutsFor : Fin 3 → List Nat
 | ⟨0, _⟩ => outs16
 | ⟨1, _⟩ => List.zipWith min outs32 superOuts32
 | ⟨2, _⟩ => List.zipWith min outs64 superOuts64

def effClassScaledSum (k : Fin 3) : Nat :=
 classScaledSumGo (ownerVal k) 0 0 (pmfWFor k) (effOutsFor k) + tailWFor k * BScale

def effTotalScaledHalf : Nat :=
 posCount 0 * effClassScaledSum 0 + posCount 1 * effClassScaledSum 1 + posCount 2 * effClassScaledSum 2

theorem effTotalScaledHalf_le_foreignHalf_nat :
  effTotalScaledHalf * 5000 ≤ 2 ^ 120 * BScale := by
 decide +kernel

theorem effTotalScaledHalf_le_foreignHalf :
  ((effTotalScaledHalf : ℚ) / ((2 ^ 120 * BScale : Nat) : ℚ)) ≤ A156.Frozen.foreignHalf := by
 unfold A156.Frozen.foreignHalf
 rw [div_le_div_iff₀ (by positivity) (by positivity)]
 have h : ((effTotalScaledHalf * 5000 : Nat) : ℚ) ≤ ((2 ^ 120 * BScale : Nat) : ℚ) := by
   exact_mod_cast effTotalScaledHalf_le_foreignHalf_nat
 simpa [Nat.cast_mul, mul_comm, mul_left_comm, mul_assoc] using h

end A156.HalfLaw
end

