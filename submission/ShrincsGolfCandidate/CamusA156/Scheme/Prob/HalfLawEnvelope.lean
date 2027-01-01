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
theorem totalScaledHalf_le_foreignHalf :
  ((totalScaledHalf : ℚ) / ((2 ^ 120 * BScale : Nat) : ℚ)) ≤ A156.Frozen.foreignHalf:=by
 decide +kernel
theorem paid_after_switch_with_weak :
  (3374 : ℚ) * A156.Frozen.strike +
   (1903440 : ℚ) * (A156.Frozen.strike / 2 ^ 24) ≤
   (1903440 : ℚ) * (A156.Frozen.strike * A156.Frozen.foreignRoot):=by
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
end A156.HalfLaw
end

