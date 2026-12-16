-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.S54W.R9WindowTwentyOne
import ShrincsGolfCandidate.S54W.R9LowerQ22
import ShrincsGolfCandidate.S54W.Fast22
import ShrincsGolfCandidate.S54W.R9LowerQ23
import ShrincsGolfCandidate.S54W.Fast23
import ShrincsGolfCandidate.S54W.R9LowerQ24
import ShrincsGolfCandidate.S54W.Fast24
import ShrincsGolfCandidate.S54W.R9LowerQ25
import ShrincsGolfCandidate.S54W.Fast25
import ShrincsGolfCandidate.S54W.R9LowerQ26
import ShrincsGolfCandidate.S54W.Fast26
import ShrincsGolfCandidate.S54W.R9LowerQ27
import ShrincsGolfCandidate.S54W.Fast27

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 1000000
namespace Pair54.Window
open P512K Pair54 Pair54.Clip Pair54.Flow Pair54.Fold
open PDW.A91R22 in
def Middle22 : Prop :=
  PWS.ChkL 22 S12 S11 P11 ∧
  PWS.ChkL 22 S11 S10 P10 ∧
  PWS.ChkL 22 S10 S9 P9 ∧
  PWS.ChkL 22 S9 S8 P8 ∧
  PWS.ChkL 22 S8 S7 P7 ∧
  PWS.ChkL 22 S7 S6 P6 ∧
  PWS.ChkL 22 S6 S5 P5 ∧
  PWS.ChkL 22 S5 S4 P4 ∧
  PWS.ChkL 22 S4 S3 P3 ∧
  PWS.ChkL 22 S3 S2 P2 ∧
  PWS.ChkL 22 S2 S1 P1 ∧
  PWS.ChkL 22 S1 S0 P0
theorem hMiddle22 : Middle22 :=
  ⟨PDW.A91R22.chk11, PDW.A91R22.chk10, PDW.A91R22.chk9, PDW.A91R22.chk8, PDW.A91R22.chk7, PDW.A91R22.chk6, PDW.A91R22.chk5, PDW.A91R22.chk4, PDW.A91R22.chk3, PDW.A91R22.chk2, PDW.A91R22.chk1, PDW.A91R22.chk0⟩
theorem stateWide22 : StOk 22 PDW.A91R22.S0 Pair54.Wide.Lcr Pair54.Wide.Test22.c := by
  refine ⟨Pair54.Wide.Test22.hA, Pair54.Wide.Test22.hbW, Pair54.Wide.Test22.hbG, Pair54.Wide.Test22.hbX, Pair54.Wide.Test22.hbO, Pair54.Wide.Test22.hbH, Pair54.Wide.Test22.hbD, Pair54.Wide.Test22.hF1, Pair54.Wide.Test22.hF2, Pair54.Wide.Test22.hS1, Pair54.Wide.Test22.hS2, ?_, Pair54.Wide.Test22.hT, Pair54.Wide.Test22.hO, Pair54.Wide.Test22.hM, Pair54.Wide.Test22.hH, Pair54.Wide.Test22.hD, Pair54.Wide.Test22.hU⟩
  exact fun s hs => if h0 : s < 11 then ⟨0, 11, by omega, by omega, Pair54.Wide.Test22.hd0⟩ else if h11 : s < 16 then ⟨11, 5, by omega, by omega, Pair54.Wide.Test22.hd11⟩ else if h16 : s < 21 then ⟨16, 5, by omega, by omega, Pair54.Wide.Test22.hd16⟩ else ⟨21, 2, by omega, by omega, Pair54.Wide.Test22.hd21⟩
theorem stateSplit22 : StOk 22 PDW.A91R22.S0 Pair54.Split.Lcr Pair54.Split.Test22.c := by
  refine ⟨Pair54.Split.Test22.hA, Pair54.Split.Test22.hbW, Pair54.Split.Test22.hbG, Pair54.Split.Test22.hbX, Pair54.Split.Test22.hbO, Pair54.Split.Test22.hbH, Pair54.Split.Test22.hbD, Pair54.Split.Test22.hF1, Pair54.Split.Test22.hF2, Pair54.Split.Test22.hS1, Pair54.Split.Test22.hS2, ?_, Pair54.Split.Test22.hT, Pair54.Split.Test22.hO, Pair54.Split.Test22.hM, Pair54.Split.Test22.hH, Pair54.Split.Test22.hD, Pair54.Split.Test22.hU⟩
  exact fun s hs => if h0 : s < 11 then ⟨0, 11, by omega, by omega, Pair54.Split.Test22.hd0⟩ else if h11 : s < 16 then ⟨11, 5, by omega, by omega, Pair54.Split.Test22.hd11⟩ else if h16 : s < 21 then ⟨16, 5, by omega, by omega, Pair54.Split.Test22.hd16⟩ else ⟨21, 2, by omega, by omega, Pair54.Split.Test22.hd21⟩
open Pair54.Split Pair54.Split.Test22 in
def Dominates22 : Prop :=
  raises Pair54.Split.Kh0 Pair54.Split.Test22.raised0 = true ∧
  raises Pair54.Split.Kh1 Pair54.Split.Test22.raised1 = true ∧
  raises Pair54.Split.Kh2 Pair54.Split.Test22.raised2 = true ∧
  raises Pair54.Split.Kh3 Pair54.Split.Test22.raised3 = true ∧
  raises Pair54.Split.Kh4 Pair54.Split.Test22.raised4 = true
theorem hDominates22 : Dominates22 :=
  ⟨Pair54.Split.Test22.up0, Pair54.Split.Test22.up1, Pair54.Split.Test22.up2, Pair54.Split.Test22.up3, Pair54.Split.Test22.up4⟩
def Raw22 : Prop :=
  P512K.StOk 22 PDW.A91R22.S0 Pair54.Wide.Lcr Pair54.Wide.Test22.c ∧
  P512K.StOk 22 PDW.A91R22.S0 Pair54.Split.Lcr Pair54.Split.Test22.c ∧
  bd2 (2 ^ 112) PDW.A91R22.S0.E = true ∧
  ckV 22 PDW.A91R22.S0 Pair54.Wide.L0r = true ∧
  ckV 22 PDW.A91R22.S0 Pair54.Split.Test22.L0r = true ∧
  run2 22 8 PDW.A91R22.S0 Pair54.Split.Test22.L0r Pair54.Split.Test22.c.o [(1, Pair54.Groups.Lgr1, (source7 0 22).raw)] = true ∧
  run2 22 16 PDW.A91R22.S0 Pair54.Wide.L0r Pair54.Wide.Test22.c.o [(1, Pair54.Groups.Lgr1, (source7 1 22).raw)] = true ∧
  run2 22 16 PDW.A91R22.S0 Pair54.Wide.L0r Pair54.Wide.Test22.c.o [(2, Pair54.Wide.Lgr2, (source7 2 22).raw)] = true
theorem hRaw22 : Raw22 :=
  ⟨stateWide22, stateSplit22, Pair54.Wide.Test22.hE, Pair54.Wide.Test22.hV, Pair54.Split.Test22.hV, Pair54.Split.Test22.h16, Pair54.Wide.Test22.h32, Pair54.Wide.Test22.h64⟩
theorem edgeCut22 : termCut 22 PDW.A91R22.S12 = true := by decide +kernel
open Pair54.Stripe.Q22.Fine2 in
def Fine2Q22 : Prop :=
  same (cells 22 7 fun a b _ => atH base a b 0) v0 = true ∧
  same (Stripe.step 22 7 79 law v0) v1 = true ∧
  same (Stripe.step 22 7 79 law v1) v2 = true ∧
  same (Stripe.step 22 7 79 law v2) v3 = true ∧
  same (Stripe.step 22 7 79 law v3) v4 = true ∧
  same (Stripe.step 22 7 79 law v4) v5 = true ∧
  same (Stripe.step 22 7 79 law v5) v6 = true ∧
  same (Stripe.step 22 7 79 law v6) v7 = true ∧
  same (Stripe.step 22 7 79 law v7) v8 = true ∧
  same (Stripe.step 22 7 79 law v8) v9 = true ∧
  same (Stripe.step 22 7 79 law v9) v10 = true ∧
  same (Stripe.step 22 7 79 law v10) v11 = true ∧
  same (Stripe.step 22 7 79 law v11) v12 = true
theorem hFine2Q22 : Fine2Q22 :=
  ⟨Pair54.Stripe.Q22.Fine2.initOK, Pair54.Stripe.Q22.Fine2.m1, Pair54.Stripe.Q22.Fine2.m2, Pair54.Stripe.Q22.Fine2.m3, Pair54.Stripe.Q22.Fine2.m4, Pair54.Stripe.Q22.Fine2.m5, Pair54.Stripe.Q22.Fine2.m6, Pair54.Stripe.Q22.Fine2.m7, Pair54.Stripe.Q22.Fine2.m8, Pair54.Stripe.Q22.Fine2.m9, Pair54.Stripe.Q22.Fine2.m10, Pair54.Stripe.Q22.Fine2.m11, Pair54.Stripe.Q22.Fine2.m12⟩
open Pair54.Stripe.Q22.Fine1 in
def Fine1Q22 : Prop :=
  same (cells 22 7 fun a b _ => atH base a b 0) v0 = true ∧
  same (Stripe.step 22 7 79 law v0) v1 = true ∧
  same (Stripe.step 22 7 79 law v1) v2 = true ∧
  same (Stripe.step 22 7 79 law v2) v3 = true ∧
  same (Stripe.step 22 7 79 law v3) v4 = true ∧
  same (Stripe.step 22 7 79 law v4) v5 = true ∧
  same (Stripe.step 22 7 79 law v5) v6 = true ∧
  same (Stripe.step 22 7 79 law v6) v7 = true ∧
  same (Stripe.step 22 7 79 law v7) v8 = true ∧
  same (Stripe.step 22 7 79 law v8) v9 = true ∧
  same (Stripe.step 22 7 79 law v9) v10 = true ∧
  same (Stripe.step 22 7 79 law v10) v11 = true ∧
  same (Stripe.step 22 7 79 law v11) v12 = true
theorem hFine1Q22 : Fine1Q22 :=
  ⟨Pair54.Stripe.Q22.Fine1.initOK, Pair54.Stripe.Q22.Fine1.m1, Pair54.Stripe.Q22.Fine1.m2, Pair54.Stripe.Q22.Fine1.m3, Pair54.Stripe.Q22.Fine1.m4, Pair54.Stripe.Q22.Fine1.m5, Pair54.Stripe.Q22.Fine1.m6, Pair54.Stripe.Q22.Fine1.m7, Pair54.Stripe.Q22.Fine1.m8, Pair54.Stripe.Q22.Fine1.m9, Pair54.Stripe.Q22.Fine1.m10, Pair54.Stripe.Q22.Fine1.m11, Pair54.Stripe.Q22.Fine1.m12⟩
open Pair54.Stripe.Q22.Fine0 in
def Fine0Q22 : Prop :=
  same (cells 22 7 fun a b _ => atH base a b 0) v0 = true ∧
  same (Stripe.step 22 7 79 law v0) v1 = true ∧
  same (Stripe.step 22 7 79 law v1) v2 = true ∧
  same (Stripe.step 22 7 79 law v2) v3 = true ∧
  same (Stripe.step 22 7 79 law v3) v4 = true ∧
  same (Stripe.step 22 7 79 law v4) v5 = true ∧
  same (Stripe.step 22 7 79 law v5) v6 = true ∧
  same (Stripe.step 22 7 79 law v6) v7 = true ∧
  same (Stripe.step 22 7 79 law v7) v8 = true ∧
  same (Stripe.step 22 7 79 law v8) v9 = true ∧
  same (Stripe.step 22 7 79 law v9) v10 = true ∧
  same (Stripe.step 22 7 79 law v10) v11 = true ∧
  same (Stripe.step 22 7 79 law v11) v12 = true
theorem hFine0Q22 : Fine0Q22 :=
  ⟨Pair54.Stripe.Q22.Fine0.initOK, Pair54.Stripe.Q22.Fine0.m1, Pair54.Stripe.Q22.Fine0.m2, Pair54.Stripe.Q22.Fine0.m3, Pair54.Stripe.Q22.Fine0.m4, Pair54.Stripe.Q22.Fine0.m5, Pair54.Stripe.Q22.Fine0.m6, Pair54.Stripe.Q22.Fine0.m7, Pair54.Stripe.Q22.Fine0.m8, Pair54.Stripe.Q22.Fine0.m9, Pair54.Stripe.Q22.Fine0.m10, Pair54.Stripe.Q22.Fine0.m11, Pair54.Stripe.Q22.Fine0.m12⟩
open Pair54.Stripe.Q22.Fork0 in
def Fork0Q22 : Prop :=
  same (cells 22 5 fun a b _ => atH base a b 0) v0 = true ∧
  same (Stripe.step 22 5 28 law v0) v1 = true ∧
  same (Stripe.step 22 5 28 law v1) v2 = true ∧
  same (Stripe.step 22 5 28 law v2) v3 = true ∧
  same (Stripe.step 22 5 28 law v3) v4 = true ∧
  same (Stripe.step 22 5 28 law v4) v5 = true ∧
  same (Stripe.step 22 5 28 law v5) v6 = true ∧
  same (Stripe.step 22 5 28 law v6) v7 = true ∧
  same (Stripe.step 22 5 28 law v7) v8 = true ∧
  same (Stripe.step 22 5 28 law v8) v9 = true ∧
  same (Stripe.step 22 5 28 law v9) v10 = true ∧
  same (Stripe.step 22 5 28 law v10) v11 = true
theorem hFork0Q22 : Fork0Q22 :=
  ⟨Pair54.Stripe.Q22.Fork0.initOK, Pair54.Stripe.Q22.Fork0.m1, Pair54.Stripe.Q22.Fork0.m2, Pair54.Stripe.Q22.Fork0.m3, Pair54.Stripe.Q22.Fork0.m4, Pair54.Stripe.Q22.Fork0.m5, Pair54.Stripe.Q22.Fork0.m6, Pair54.Stripe.Q22.Fork0.m7, Pair54.Stripe.Q22.Fork0.m8, Pair54.Stripe.Q22.Fork0.m9, Pair54.Stripe.Q22.Fork0.m10, Pair54.Stripe.Q22.Fork0.m11⟩
open Pair54.Stripe.Q22.Fork2 in
def Fork2Q22 : Prop :=
  same (cells 22 5 fun a b _ => atH base a b 0) v0 = true ∧
  same (Stripe.step 22 5 28 law v0) v1 = true ∧
  same (Stripe.step 22 5 28 law v1) v2 = true ∧
  same (Stripe.step 22 5 28 law v2) v3 = true ∧
  same (Stripe.step 22 5 28 law v3) v4 = true ∧
  same (Stripe.step 22 5 28 law v4) v5 = true ∧
  same (Stripe.step 22 5 28 law v5) v6 = true ∧
  same (Stripe.step 22 5 28 law v6) v7 = true ∧
  same (Stripe.step 22 5 28 law v7) v8 = true ∧
  same (Stripe.step 22 5 28 law v8) v9 = true ∧
  same (Stripe.step 22 5 28 law v9) v10 = true ∧
  same (Stripe.step 22 5 28 law v10) v11 = true
theorem hFork2Q22 : Fork2Q22 :=
  ⟨Pair54.Stripe.Q22.Fork2.initOK, Pair54.Stripe.Q22.Fork2.m1, Pair54.Stripe.Q22.Fork2.m2, Pair54.Stripe.Q22.Fork2.m3, Pair54.Stripe.Q22.Fork2.m4, Pair54.Stripe.Q22.Fork2.m5, Pair54.Stripe.Q22.Fork2.m6, Pair54.Stripe.Q22.Fork2.m7, Pair54.Stripe.Q22.Fork2.m8, Pair54.Stripe.Q22.Fork2.m9, Pair54.Stripe.Q22.Fork2.m10, Pair54.Stripe.Q22.Fork2.m11⟩
open Pair54.Stripe.Q22 in
def Route2Q22 : Prop :=
  verifyFine Fine2.val2 2 (source7 2 22).bins = true ∧
  verifyFine Fine0.val2 0 (source7 2 22).bins = true ∧
  verifyFine Fine1.val2 1 (source7 2 22).bins = true ∧
  verifyFork Fork0.val2 Fork2.val2 [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27] (source7 2 22).fork = true ∧
  equalCells R2U64bill (source7 2 22).next2 = true ∧
  equalCells R3U64bill (source7 2 22).next3 = true
theorem hRoute2Q22 : Route2Q22 :=
  ⟨Pair54.Stripe.Q22.point22, Pair54.Stripe.Q22.point20, Pair54.Stripe.Q22.point21, Pair54.Stripe.Q22.fork2, Pair54.Stripe.Q22.R2U64loss, Pair54.Stripe.Q22.R3U64loss⟩
open Pair54.Stripe.Q22 in
def Route1Q22 : Prop :=
  verifyFine Fine2.val1 2 (source7 1 22).bins = true ∧
  verifyFine Fine0.val1 0 (source7 1 22).bins = true ∧
  verifyFine Fine1.val1 1 (source7 1 22).bins = true ∧
  verifyFork Fork0.val1 Fork2.val1 [0,1,2,3,4,5,6,0,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26] (source7 1 22).fork = true ∧
  equalCells R2U32bill (source7 1 22).next2 = true ∧
  equalCells R3U32bill (source7 1 22).next3 = true
theorem hRoute1Q22 : Route1Q22 :=
  ⟨Pair54.Stripe.Q22.point12, Pair54.Stripe.Q22.point10, Pair54.Stripe.Q22.point11, Pair54.Stripe.Q22.fork1, Pair54.Stripe.Q22.R2U32loss, Pair54.Stripe.Q22.R3U32loss⟩
open Pair54.Stripe.Q22 in
def Route0Q22 : Prop :=
  verifyFine Fine2.val0 2 (source7 0 22).bins = true ∧
  verifyFine Fine0.val0 0 (source7 0 22).bins = true ∧
  verifyFine Fine1.val0 1 (source7 0 22).bins = true ∧
  verifyFork Fork0.val0 Fork2.val0 [0,1,2,3,4,0,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26] (source7 0 22).fork = true ∧
  equalCells R2U16bill (source7 0 22).next2 = true ∧
  equalCells R3U16bill (source7 0 22).next3 = true
theorem hRoute0Q22 : Route0Q22 :=
  ⟨Pair54.Stripe.Q22.point02, Pair54.Stripe.Q22.point00, Pair54.Stripe.Q22.point01, Pair54.Stripe.Q22.fork0, Pair54.Stripe.Q22.R2U16loss, Pair54.Stripe.Q22.R3U16loss⟩
open PDW.A91R23 in
def Middle23 : Prop :=
  PWS.ChkL 23 S12 S11 P11 ∧
  PWS.ChkL 23 S11 S10 P10 ∧
  PWS.ChkL 23 S10 S9 P9 ∧
  PWS.ChkL 23 S9 S8 P8 ∧
  PWS.ChkL 23 S8 S7 P7 ∧
  PWS.ChkL 23 S7 S6 P6 ∧
  PWS.ChkL 23 S6 S5 P5 ∧
  PWS.ChkL 23 S5 S4 P4 ∧
  PWS.ChkL 23 S4 S3 P3 ∧
  PWS.ChkL 23 S3 S2 P2 ∧
  PWS.ChkL 23 S2 S1 P1 ∧
  PWS.ChkL 23 S1 S0 P0
theorem hMiddle23 : Middle23 :=
  ⟨PDW.A91R23.chk11, PDW.A91R23.chk10, PDW.A91R23.chk9, PDW.A91R23.chk8, PDW.A91R23.chk7, PDW.A91R23.chk6, PDW.A91R23.chk5, PDW.A91R23.chk4, PDW.A91R23.chk3, PDW.A91R23.chk2, PDW.A91R23.chk1, PDW.A91R23.chk0⟩
theorem stateWide23 : StOk 23 PDW.A91R23.S0 Pair54.Wide.Lcr Pair54.Wide.Test23.c := by
  refine ⟨Pair54.Wide.Test23.hA, Pair54.Wide.Test23.hbW, Pair54.Wide.Test23.hbG, Pair54.Wide.Test23.hbX, Pair54.Wide.Test23.hbO, Pair54.Wide.Test23.hbH, Pair54.Wide.Test23.hbD, Pair54.Wide.Test23.hF1, Pair54.Wide.Test23.hF2, Pair54.Wide.Test23.hS1, Pair54.Wide.Test23.hS2, ?_, Pair54.Wide.Test23.hT, Pair54.Wide.Test23.hO, Pair54.Wide.Test23.hM, Pair54.Wide.Test23.hH, Pair54.Wide.Test23.hD, Pair54.Wide.Test23.hU⟩
  exact fun s hs => if h0 : s < 11 then ⟨0, 11, by omega, by omega, Pair54.Wide.Test23.hd0⟩ else if h11 : s < 16 then ⟨11, 5, by omega, by omega, Pair54.Wide.Test23.hd11⟩ else if h16 : s < 21 then ⟨16, 5, by omega, by omega, Pair54.Wide.Test23.hd16⟩ else ⟨21, 3, by omega, by omega, Pair54.Wide.Test23.hd21⟩
theorem stateSplit23 : StOk 23 PDW.A91R23.S0 Pair54.Split.Lcr Pair54.Split.Test23.c := by
  refine ⟨Pair54.Split.Test23.hA, Pair54.Split.Test23.hbW, Pair54.Split.Test23.hbG, Pair54.Split.Test23.hbX, Pair54.Split.Test23.hbO, Pair54.Split.Test23.hbH, Pair54.Split.Test23.hbD, Pair54.Split.Test23.hF1, Pair54.Split.Test23.hF2, Pair54.Split.Test23.hS1, Pair54.Split.Test23.hS2, ?_, Pair54.Split.Test23.hT, Pair54.Split.Test23.hO, Pair54.Split.Test23.hM, Pair54.Split.Test23.hH, Pair54.Split.Test23.hD, Pair54.Split.Test23.hU⟩
  exact fun s hs => if h0 : s < 11 then ⟨0, 11, by omega, by omega, Pair54.Split.Test23.hd0⟩ else if h11 : s < 16 then ⟨11, 5, by omega, by omega, Pair54.Split.Test23.hd11⟩ else if h16 : s < 21 then ⟨16, 5, by omega, by omega, Pair54.Split.Test23.hd16⟩ else ⟨21, 3, by omega, by omega, Pair54.Split.Test23.hd21⟩
open Pair54.Split Pair54.Split.Test23 in
def Dominates23 : Prop :=
  raises Pair54.Split.Kh0 Pair54.Split.Test23.raised0 = true ∧
  raises Pair54.Split.Kh1 Pair54.Split.Test23.raised1 = true ∧
  raises Pair54.Split.Kh2 Pair54.Split.Test23.raised2 = true ∧
  raises Pair54.Split.Kh3 Pair54.Split.Test23.raised3 = true ∧
  raises Pair54.Split.Kh4 Pair54.Split.Test23.raised4 = true
theorem hDominates23 : Dominates23 :=
  ⟨Pair54.Split.Test23.up0, Pair54.Split.Test23.up1, Pair54.Split.Test23.up2, Pair54.Split.Test23.up3, Pair54.Split.Test23.up4⟩
def Raw23 : Prop :=
  P512K.StOk 23 PDW.A91R23.S0 Pair54.Wide.Lcr Pair54.Wide.Test23.c ∧
  P512K.StOk 23 PDW.A91R23.S0 Pair54.Split.Lcr Pair54.Split.Test23.c ∧
  bd2 (2 ^ 112) PDW.A91R23.S0.E = true ∧
  ckV 23 PDW.A91R23.S0 Pair54.Wide.L0r = true ∧
  ckV 23 PDW.A91R23.S0 Pair54.Split.Test23.L0r = true ∧
  run2 23 8 PDW.A91R23.S0 Pair54.Split.Test23.L0r Pair54.Split.Test23.c.o [(1, Pair54.Groups.Lgr1, (source7 0 23).raw)] = true ∧
  run2 23 16 PDW.A91R23.S0 Pair54.Wide.L0r Pair54.Wide.Test23.c.o [(1, Pair54.Groups.Lgr1, (source7 1 23).raw)] = true ∧
  run2 23 16 PDW.A91R23.S0 Pair54.Wide.L0r Pair54.Wide.Test23.c.o [(2, Pair54.Wide.Lgr2, (source7 2 23).raw)] = true
theorem hRaw23 : Raw23 :=
  ⟨stateWide23, stateSplit23, Pair54.Wide.Test23.hE, Pair54.Wide.Test23.hV, Pair54.Split.Test23.hV, Pair54.Split.Test23.h16, Pair54.Wide.Test23.h32, Pair54.Wide.Test23.h64⟩
theorem edgeCut23 : termCut 23 PDW.A91R23.S12 = true := by decide +kernel
open Pair54.Stripe.Q23.Fine2 in
def Fine2Q23 : Prop :=
  same (cells 23 7 fun a b _ => atH base a b 0) v0 = true ∧
  same (Stripe.step 23 7 79 law v0) v1 = true ∧
  same (Stripe.step 23 7 79 law v1) v2 = true ∧
  same (Stripe.step 23 7 79 law v2) v3 = true ∧
  same (Stripe.step 23 7 79 law v3) v4 = true ∧
  same (Stripe.step 23 7 79 law v4) v5 = true ∧
  same (Stripe.step 23 7 79 law v5) v6 = true ∧
  same (Stripe.step 23 7 79 law v6) v7 = true ∧
  same (Stripe.step 23 7 79 law v7) v8 = true ∧
  same (Stripe.step 23 7 79 law v8) v9 = true ∧
  same (Stripe.step 23 7 79 law v9) v10 = true ∧
  same (Stripe.step 23 7 79 law v10) v11 = true ∧
  same (Stripe.step 23 7 79 law v11) v12 = true
theorem hFine2Q23 : Fine2Q23 :=
  ⟨Pair54.Stripe.Q23.Fine2.initOK, Pair54.Stripe.Q23.Fine2.m1, Pair54.Stripe.Q23.Fine2.m2, Pair54.Stripe.Q23.Fine2.m3, Pair54.Stripe.Q23.Fine2.m4, Pair54.Stripe.Q23.Fine2.m5, Pair54.Stripe.Q23.Fine2.m6, Pair54.Stripe.Q23.Fine2.m7, Pair54.Stripe.Q23.Fine2.m8, Pair54.Stripe.Q23.Fine2.m9, Pair54.Stripe.Q23.Fine2.m10, Pair54.Stripe.Q23.Fine2.m11, Pair54.Stripe.Q23.Fine2.m12⟩
open Pair54.Stripe.Q23.Fine1 in
def Fine1Q23 : Prop :=
  same (cells 23 7 fun a b _ => atH base a b 0) v0 = true ∧
  same (Stripe.step 23 7 79 law v0) v1 = true ∧
  same (Stripe.step 23 7 79 law v1) v2 = true ∧
  same (Stripe.step 23 7 79 law v2) v3 = true ∧
  same (Stripe.step 23 7 79 law v3) v4 = true ∧
  same (Stripe.step 23 7 79 law v4) v5 = true ∧
  same (Stripe.step 23 7 79 law v5) v6 = true ∧
  same (Stripe.step 23 7 79 law v6) v7 = true ∧
  same (Stripe.step 23 7 79 law v7) v8 = true ∧
  same (Stripe.step 23 7 79 law v8) v9 = true ∧
  same (Stripe.step 23 7 79 law v9) v10 = true ∧
  same (Stripe.step 23 7 79 law v10) v11 = true ∧
  same (Stripe.step 23 7 79 law v11) v12 = true
theorem hFine1Q23 : Fine1Q23 :=
  ⟨Pair54.Stripe.Q23.Fine1.initOK, Pair54.Stripe.Q23.Fine1.m1, Pair54.Stripe.Q23.Fine1.m2, Pair54.Stripe.Q23.Fine1.m3, Pair54.Stripe.Q23.Fine1.m4, Pair54.Stripe.Q23.Fine1.m5, Pair54.Stripe.Q23.Fine1.m6, Pair54.Stripe.Q23.Fine1.m7, Pair54.Stripe.Q23.Fine1.m8, Pair54.Stripe.Q23.Fine1.m9, Pair54.Stripe.Q23.Fine1.m10, Pair54.Stripe.Q23.Fine1.m11, Pair54.Stripe.Q23.Fine1.m12⟩
open Pair54.Stripe.Q23.Fine0 in
def Fine0Q23 : Prop :=
  same (cells 23 7 fun a b _ => atH base a b 0) v0 = true ∧
  same (Stripe.step 23 7 79 law v0) v1 = true ∧
  same (Stripe.step 23 7 79 law v1) v2 = true ∧
  same (Stripe.step 23 7 79 law v2) v3 = true ∧
  same (Stripe.step 23 7 79 law v3) v4 = true ∧
  same (Stripe.step 23 7 79 law v4) v5 = true ∧
  same (Stripe.step 23 7 79 law v5) v6 = true ∧
  same (Stripe.step 23 7 79 law v6) v7 = true ∧
  same (Stripe.step 23 7 79 law v7) v8 = true ∧
  same (Stripe.step 23 7 79 law v8) v9 = true ∧
  same (Stripe.step 23 7 79 law v9) v10 = true ∧
  same (Stripe.step 23 7 79 law v10) v11 = true ∧
  same (Stripe.step 23 7 79 law v11) v12 = true
theorem hFine0Q23 : Fine0Q23 :=
  ⟨Pair54.Stripe.Q23.Fine0.initOK, Pair54.Stripe.Q23.Fine0.m1, Pair54.Stripe.Q23.Fine0.m2, Pair54.Stripe.Q23.Fine0.m3, Pair54.Stripe.Q23.Fine0.m4, Pair54.Stripe.Q23.Fine0.m5, Pair54.Stripe.Q23.Fine0.m6, Pair54.Stripe.Q23.Fine0.m7, Pair54.Stripe.Q23.Fine0.m8, Pair54.Stripe.Q23.Fine0.m9, Pair54.Stripe.Q23.Fine0.m10, Pair54.Stripe.Q23.Fine0.m11, Pair54.Stripe.Q23.Fine0.m12⟩
open Pair54.Stripe.Q23.Fork0 in
def Fork0Q23 : Prop :=
  same (cells 23 5 fun a b _ => atH base a b 0) v0 = true ∧
  same (Stripe.step 23 5 28 law v0) v1 = true ∧
  same (Stripe.step 23 5 28 law v1) v2 = true ∧
  same (Stripe.step 23 5 28 law v2) v3 = true ∧
  same (Stripe.step 23 5 28 law v3) v4 = true ∧
  same (Stripe.step 23 5 28 law v4) v5 = true ∧
  same (Stripe.step 23 5 28 law v5) v6 = true ∧
  same (Stripe.step 23 5 28 law v6) v7 = true ∧
  same (Stripe.step 23 5 28 law v7) v8 = true ∧
  same (Stripe.step 23 5 28 law v8) v9 = true ∧
  same (Stripe.step 23 5 28 law v9) v10 = true ∧
  same (Stripe.step 23 5 28 law v10) v11 = true
theorem hFork0Q23 : Fork0Q23 :=
  ⟨Pair54.Stripe.Q23.Fork0.initOK, Pair54.Stripe.Q23.Fork0.m1, Pair54.Stripe.Q23.Fork0.m2, Pair54.Stripe.Q23.Fork0.m3, Pair54.Stripe.Q23.Fork0.m4, Pair54.Stripe.Q23.Fork0.m5, Pair54.Stripe.Q23.Fork0.m6, Pair54.Stripe.Q23.Fork0.m7, Pair54.Stripe.Q23.Fork0.m8, Pair54.Stripe.Q23.Fork0.m9, Pair54.Stripe.Q23.Fork0.m10, Pair54.Stripe.Q23.Fork0.m11⟩
open Pair54.Stripe.Q23.Fork2 in
def Fork2Q23 : Prop :=
  same (cells 23 5 fun a b _ => atH base a b 0) v0 = true ∧
  same (Stripe.step 23 5 28 law v0) v1 = true ∧
  same (Stripe.step 23 5 28 law v1) v2 = true ∧
  same (Stripe.step 23 5 28 law v2) v3 = true ∧
  same (Stripe.step 23 5 28 law v3) v4 = true ∧
  same (Stripe.step 23 5 28 law v4) v5 = true ∧
  same (Stripe.step 23 5 28 law v5) v6 = true ∧
  same (Stripe.step 23 5 28 law v6) v7 = true ∧
  same (Stripe.step 23 5 28 law v7) v8 = true ∧
  same (Stripe.step 23 5 28 law v8) v9 = true ∧
  same (Stripe.step 23 5 28 law v9) v10 = true ∧
  same (Stripe.step 23 5 28 law v10) v11 = true
theorem hFork2Q23 : Fork2Q23 :=
  ⟨Pair54.Stripe.Q23.Fork2.initOK, Pair54.Stripe.Q23.Fork2.m1, Pair54.Stripe.Q23.Fork2.m2, Pair54.Stripe.Q23.Fork2.m3, Pair54.Stripe.Q23.Fork2.m4, Pair54.Stripe.Q23.Fork2.m5, Pair54.Stripe.Q23.Fork2.m6, Pair54.Stripe.Q23.Fork2.m7, Pair54.Stripe.Q23.Fork2.m8, Pair54.Stripe.Q23.Fork2.m9, Pair54.Stripe.Q23.Fork2.m10, Pair54.Stripe.Q23.Fork2.m11⟩
open Pair54.Stripe.Q23 in
def Route2Q23 : Prop :=
  verifyFine Fine2.val2 2 (source7 2 23).bins = true ∧
  verifyFine Fine0.val2 0 (source7 2 23).bins = true ∧
  verifyFine Fine1.val2 1 (source7 2 23).bins = true ∧
  verifyFork Fork0.val2 Fork2.val2 [0,1,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26] (source7 2 23).fork = true ∧
  equalCells R2U64bill (source7 2 23).next2 = true ∧
  equalCells R3U64bill (source7 2 23).next3 = true
theorem hRoute2Q23 : Route2Q23 :=
  ⟨Pair54.Stripe.Q23.point22, Pair54.Stripe.Q23.point20, Pair54.Stripe.Q23.point21, Pair54.Stripe.Q23.fork2, Pair54.Stripe.Q23.R2U64loss, Pair54.Stripe.Q23.R3U64loss⟩
open Pair54.Stripe.Q23 in
def Route1Q23 : Prop :=
  verifyFine Fine2.val1 2 (source7 1 23).bins = true ∧
  verifyFine Fine0.val1 0 (source7 1 23).bins = true ∧
  verifyFine Fine1.val1 1 (source7 1 23).bins = true ∧
  verifyFork Fork0.val1 Fork2.val1 [0,1,1,2,3,4,0,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25] (source7 1 23).fork = true ∧
  equalCells R2U32bill (source7 1 23).next2 = true ∧
  equalCells R3U32bill (source7 1 23).next3 = true
theorem hRoute1Q23 : Route1Q23 :=
  ⟨Pair54.Stripe.Q23.point12, Pair54.Stripe.Q23.point10, Pair54.Stripe.Q23.point11, Pair54.Stripe.Q23.fork1, Pair54.Stripe.Q23.R2U32loss, Pair54.Stripe.Q23.R3U32loss⟩
open Pair54.Stripe.Q23 in
def Route0Q23 : Prop :=
  verifyFine Fine2.val0 2 (source7 0 23).bins = true ∧
  verifyFine Fine0.val0 0 (source7 0 23).bins = true ∧
  verifyFine Fine1.val0 1 (source7 0 23).bins = true ∧
  verifyFork Fork0.val0 Fork2.val0 [0,1,2,3,0,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26] (source7 0 23).fork = true ∧
  equalCells R2U16bill (source7 0 23).next2 = true ∧
  equalCells R3U16bill (source7 0 23).next3 = true
theorem hRoute0Q23 : Route0Q23 :=
  ⟨Pair54.Stripe.Q23.point02, Pair54.Stripe.Q23.point00, Pair54.Stripe.Q23.point01, Pair54.Stripe.Q23.fork0, Pair54.Stripe.Q23.R2U16loss, Pair54.Stripe.Q23.R3U16loss⟩
open PDW.A91R24 in
def Middle24 : Prop :=
  PWS.ChkL 24 S12 S11 P11 ∧
  PWS.ChkL 24 S11 S10 P10 ∧
  PWS.ChkL 24 S10 S9 P9 ∧
  PWS.ChkL 24 S9 S8 P8 ∧
  PWS.ChkL 24 S8 S7 P7 ∧
  PWS.ChkL 24 S7 S6 P6 ∧
  PWS.ChkL 24 S6 S5 P5 ∧
  PWS.ChkL 24 S5 S4 P4 ∧
  PWS.ChkL 24 S4 S3 P3 ∧
  PWS.ChkL 24 S3 S2 P2 ∧
  PWS.ChkL 24 S2 S1 P1 ∧
  PWS.ChkL 24 S1 S0 P0
theorem hMiddle24 : Middle24 :=
  ⟨PDW.A91R24.chk11, PDW.A91R24.chk10, PDW.A91R24.chk9, PDW.A91R24.chk8, PDW.A91R24.chk7, PDW.A91R24.chk6, PDW.A91R24.chk5, PDW.A91R24.chk4, PDW.A91R24.chk3, PDW.A91R24.chk2, PDW.A91R24.chk1, PDW.A91R24.chk0⟩
theorem stateWide24 : StOk 24 PDW.A91R24.S0 Pair54.Wide.Lcr Pair54.Wide.Test24.c := by
  refine ⟨Pair54.Wide.Test24.hA, Pair54.Wide.Test24.hbW, Pair54.Wide.Test24.hbG, Pair54.Wide.Test24.hbX, Pair54.Wide.Test24.hbO, Pair54.Wide.Test24.hbH, Pair54.Wide.Test24.hbD, Pair54.Wide.Test24.hF1, Pair54.Wide.Test24.hF2, Pair54.Wide.Test24.hS1, Pair54.Wide.Test24.hS2, ?_, Pair54.Wide.Test24.hT, Pair54.Wide.Test24.hO, Pair54.Wide.Test24.hM, Pair54.Wide.Test24.hH, Pair54.Wide.Test24.hD, Pair54.Wide.Test24.hU⟩
  exact fun s hs => if h0 : s < 11 then ⟨0, 11, by omega, by omega, Pair54.Wide.Test24.hd0⟩ else if h11 : s < 16 then ⟨11, 5, by omega, by omega, Pair54.Wide.Test24.hd11⟩ else if h16 : s < 21 then ⟨16, 5, by omega, by omega, Pair54.Wide.Test24.hd16⟩ else ⟨21, 4, by omega, by omega, Pair54.Wide.Test24.hd21⟩
theorem stateSplit24 : StOk 24 PDW.A91R24.S0 Pair54.Split.Lcr Pair54.Split.Test24.c := by
  refine ⟨Pair54.Split.Test24.hA, Pair54.Split.Test24.hbW, Pair54.Split.Test24.hbG, Pair54.Split.Test24.hbX, Pair54.Split.Test24.hbO, Pair54.Split.Test24.hbH, Pair54.Split.Test24.hbD, Pair54.Split.Test24.hF1, Pair54.Split.Test24.hF2, Pair54.Split.Test24.hS1, Pair54.Split.Test24.hS2, ?_, Pair54.Split.Test24.hT, Pair54.Split.Test24.hO, Pair54.Split.Test24.hM, Pair54.Split.Test24.hH, Pair54.Split.Test24.hD, Pair54.Split.Test24.hU⟩
  exact fun s hs => if h0 : s < 11 then ⟨0, 11, by omega, by omega, Pair54.Split.Test24.hd0⟩ else if h11 : s < 16 then ⟨11, 5, by omega, by omega, Pair54.Split.Test24.hd11⟩ else if h16 : s < 21 then ⟨16, 5, by omega, by omega, Pair54.Split.Test24.hd16⟩ else ⟨21, 4, by omega, by omega, Pair54.Split.Test24.hd21⟩
open Pair54.Split Pair54.Split.Test24 in
def Dominates24 : Prop :=
  raises Pair54.Split.Kh0 Pair54.Split.Test24.raised0 = true ∧
  raises Pair54.Split.Kh1 Pair54.Split.Test24.raised1 = true ∧
  raises Pair54.Split.Kh2 Pair54.Split.Test24.raised2 = true ∧
  raises Pair54.Split.Kh3 Pair54.Split.Test24.raised3 = true ∧
  raises Pair54.Split.Kh4 Pair54.Split.Test24.raised4 = true
theorem hDominates24 : Dominates24 :=
  ⟨Pair54.Split.Test24.up0, Pair54.Split.Test24.up1, Pair54.Split.Test24.up2, Pair54.Split.Test24.up3, Pair54.Split.Test24.up4⟩
def Raw24 : Prop :=
  P512K.StOk 24 PDW.A91R24.S0 Pair54.Wide.Lcr Pair54.Wide.Test24.c ∧
  P512K.StOk 24 PDW.A91R24.S0 Pair54.Split.Lcr Pair54.Split.Test24.c ∧
  bd2 (2 ^ 112) PDW.A91R24.S0.E = true ∧
  ckV 24 PDW.A91R24.S0 Pair54.Wide.L0r = true ∧
  ckV 24 PDW.A91R24.S0 Pair54.Split.Test24.L0r = true ∧
  run2 24 8 PDW.A91R24.S0 Pair54.Split.Test24.L0r Pair54.Split.Test24.c.o [(1, Pair54.Groups.Lgr1, (source7 0 24).raw)] = true ∧
  run2 24 16 PDW.A91R24.S0 Pair54.Wide.L0r Pair54.Wide.Test24.c.o [(1, Pair54.Groups.Lgr1, (source7 1 24).raw)] = true ∧
  run2 24 16 PDW.A91R24.S0 Pair54.Wide.L0r Pair54.Wide.Test24.c.o [(2, Pair54.Wide.Lgr2, (source7 2 24).raw)] = true
theorem hRaw24 : Raw24 :=
  ⟨stateWide24, stateSplit24, Pair54.Wide.Test24.hE, Pair54.Wide.Test24.hV, Pair54.Split.Test24.hV, Pair54.Split.Test24.h16, Pair54.Wide.Test24.h32, Pair54.Wide.Test24.h64⟩
theorem edgeCut24 : termCut 24 PDW.A91R24.S12 = true := by decide +kernel
open Pair54.Stripe.Q24.Fine2 in
def Fine2Q24 : Prop :=
  same (cells 24 7 fun a b _ => atH base a b 0) v0 = true ∧
  same (Stripe.step 24 7 79 law v0) v1 = true ∧
  same (Stripe.step 24 7 79 law v1) v2 = true ∧
  same (Stripe.step 24 7 79 law v2) v3 = true ∧
  same (Stripe.step 24 7 79 law v3) v4 = true ∧
  same (Stripe.step 24 7 79 law v4) v5 = true ∧
  same (Stripe.step 24 7 79 law v5) v6 = true ∧
  same (Stripe.step 24 7 79 law v6) v7 = true ∧
  same (Stripe.step 24 7 79 law v7) v8 = true ∧
  same (Stripe.step 24 7 79 law v8) v9 = true ∧
  same (Stripe.step 24 7 79 law v9) v10 = true ∧
  same (Stripe.step 24 7 79 law v10) v11 = true ∧
  same (Stripe.step 24 7 79 law v11) v12 = true
theorem hFine2Q24 : Fine2Q24 :=
  ⟨Pair54.Stripe.Q24.Fine2.initOK, Pair54.Stripe.Q24.Fine2.m1, Pair54.Stripe.Q24.Fine2.m2, Pair54.Stripe.Q24.Fine2.m3, Pair54.Stripe.Q24.Fine2.m4, Pair54.Stripe.Q24.Fine2.m5, Pair54.Stripe.Q24.Fine2.m6, Pair54.Stripe.Q24.Fine2.m7, Pair54.Stripe.Q24.Fine2.m8, Pair54.Stripe.Q24.Fine2.m9, Pair54.Stripe.Q24.Fine2.m10, Pair54.Stripe.Q24.Fine2.m11, Pair54.Stripe.Q24.Fine2.m12⟩
open Pair54.Stripe.Q24.Fine1 in
def Fine1Q24 : Prop :=
  same (cells 24 7 fun a b _ => atH base a b 0) v0 = true ∧
  same (Stripe.step 24 7 79 law v0) v1 = true ∧
  same (Stripe.step 24 7 79 law v1) v2 = true ∧
  same (Stripe.step 24 7 79 law v2) v3 = true ∧
  same (Stripe.step 24 7 79 law v3) v4 = true ∧
  same (Stripe.step 24 7 79 law v4) v5 = true ∧
  same (Stripe.step 24 7 79 law v5) v6 = true ∧
  same (Stripe.step 24 7 79 law v6) v7 = true ∧
  same (Stripe.step 24 7 79 law v7) v8 = true ∧
  same (Stripe.step 24 7 79 law v8) v9 = true ∧
  same (Stripe.step 24 7 79 law v9) v10 = true ∧
  same (Stripe.step 24 7 79 law v10) v11 = true ∧
  same (Stripe.step 24 7 79 law v11) v12 = true
theorem hFine1Q24 : Fine1Q24 :=
  ⟨Pair54.Stripe.Q24.Fine1.initOK, Pair54.Stripe.Q24.Fine1.m1, Pair54.Stripe.Q24.Fine1.m2, Pair54.Stripe.Q24.Fine1.m3, Pair54.Stripe.Q24.Fine1.m4, Pair54.Stripe.Q24.Fine1.m5, Pair54.Stripe.Q24.Fine1.m6, Pair54.Stripe.Q24.Fine1.m7, Pair54.Stripe.Q24.Fine1.m8, Pair54.Stripe.Q24.Fine1.m9, Pair54.Stripe.Q24.Fine1.m10, Pair54.Stripe.Q24.Fine1.m11, Pair54.Stripe.Q24.Fine1.m12⟩
open Pair54.Stripe.Q24.Fine0 in
def Fine0Q24 : Prop :=
  same (cells 24 7 fun a b _ => atH base a b 0) v0 = true ∧
  same (Stripe.step 24 7 79 law v0) v1 = true ∧
  same (Stripe.step 24 7 79 law v1) v2 = true ∧
  same (Stripe.step 24 7 79 law v2) v3 = true ∧
  same (Stripe.step 24 7 79 law v3) v4 = true ∧
  same (Stripe.step 24 7 79 law v4) v5 = true ∧
  same (Stripe.step 24 7 79 law v5) v6 = true ∧
  same (Stripe.step 24 7 79 law v6) v7 = true ∧
  same (Stripe.step 24 7 79 law v7) v8 = true ∧
  same (Stripe.step 24 7 79 law v8) v9 = true ∧
  same (Stripe.step 24 7 79 law v9) v10 = true ∧
  same (Stripe.step 24 7 79 law v10) v11 = true ∧
  same (Stripe.step 24 7 79 law v11) v12 = true
theorem hFine0Q24 : Fine0Q24 :=
  ⟨Pair54.Stripe.Q24.Fine0.initOK, Pair54.Stripe.Q24.Fine0.m1, Pair54.Stripe.Q24.Fine0.m2, Pair54.Stripe.Q24.Fine0.m3, Pair54.Stripe.Q24.Fine0.m4, Pair54.Stripe.Q24.Fine0.m5, Pair54.Stripe.Q24.Fine0.m6, Pair54.Stripe.Q24.Fine0.m7, Pair54.Stripe.Q24.Fine0.m8, Pair54.Stripe.Q24.Fine0.m9, Pair54.Stripe.Q24.Fine0.m10, Pair54.Stripe.Q24.Fine0.m11, Pair54.Stripe.Q24.Fine0.m12⟩
open Pair54.Stripe.Q24.Fork0 in
def Fork0Q24 : Prop :=
  same (cells 24 5 fun a b _ => atH base a b 0) v0 = true ∧
  same (Stripe.step 24 5 28 law v0) v1 = true ∧
  same (Stripe.step 24 5 28 law v1) v2 = true ∧
  same (Stripe.step 24 5 28 law v2) v3 = true ∧
  same (Stripe.step 24 5 28 law v3) v4 = true ∧
  same (Stripe.step 24 5 28 law v4) v5 = true ∧
  same (Stripe.step 24 5 28 law v5) v6 = true ∧
  same (Stripe.step 24 5 28 law v6) v7 = true ∧
  same (Stripe.step 24 5 28 law v7) v8 = true ∧
  same (Stripe.step 24 5 28 law v8) v9 = true ∧
  same (Stripe.step 24 5 28 law v9) v10 = true ∧
  same (Stripe.step 24 5 28 law v10) v11 = true
theorem hFork0Q24 : Fork0Q24 :=
  ⟨Pair54.Stripe.Q24.Fork0.initOK, Pair54.Stripe.Q24.Fork0.m1, Pair54.Stripe.Q24.Fork0.m2, Pair54.Stripe.Q24.Fork0.m3, Pair54.Stripe.Q24.Fork0.m4, Pair54.Stripe.Q24.Fork0.m5, Pair54.Stripe.Q24.Fork0.m6, Pair54.Stripe.Q24.Fork0.m7, Pair54.Stripe.Q24.Fork0.m8, Pair54.Stripe.Q24.Fork0.m9, Pair54.Stripe.Q24.Fork0.m10, Pair54.Stripe.Q24.Fork0.m11⟩
open Pair54.Stripe.Q24.Fork2 in
def Fork2Q24 : Prop :=
  same (cells 24 5 fun a b _ => atH base a b 0) v0 = true ∧
  same (Stripe.step 24 5 28 law v0) v1 = true ∧
  same (Stripe.step 24 5 28 law v1) v2 = true ∧
  same (Stripe.step 24 5 28 law v2) v3 = true ∧
  same (Stripe.step 24 5 28 law v3) v4 = true ∧
  same (Stripe.step 24 5 28 law v4) v5 = true ∧
  same (Stripe.step 24 5 28 law v5) v6 = true ∧
  same (Stripe.step 24 5 28 law v6) v7 = true ∧
  same (Stripe.step 24 5 28 law v7) v8 = true ∧
  same (Stripe.step 24 5 28 law v8) v9 = true ∧
  same (Stripe.step 24 5 28 law v9) v10 = true ∧
  same (Stripe.step 24 5 28 law v10) v11 = true
theorem hFork2Q24 : Fork2Q24 :=
  ⟨Pair54.Stripe.Q24.Fork2.initOK, Pair54.Stripe.Q24.Fork2.m1, Pair54.Stripe.Q24.Fork2.m2, Pair54.Stripe.Q24.Fork2.m3, Pair54.Stripe.Q24.Fork2.m4, Pair54.Stripe.Q24.Fork2.m5, Pair54.Stripe.Q24.Fork2.m6, Pair54.Stripe.Q24.Fork2.m7, Pair54.Stripe.Q24.Fork2.m8, Pair54.Stripe.Q24.Fork2.m9, Pair54.Stripe.Q24.Fork2.m10, Pair54.Stripe.Q24.Fork2.m11⟩
open Pair54.Stripe.Q24 in
def Route2Q24 : Prop :=
  verifyFine Fine2.val2 2 (source7 2 24).bins = true ∧
  verifyFine Fine0.val2 0 (source7 2 24).bins = true ∧
  verifyFine Fine1.val2 1 (source7 2 24).bins = true ∧
  verifyFork Fork0.val2 Fork2.val2 [0,1,2,3,4,5,6,0,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26] (source7 2 24).fork = true ∧
  equalCells R2U64bill (source7 2 24).next2 = true ∧
  equalCells R3U64bill (source7 2 24).next3 = true
theorem hRoute2Q24 : Route2Q24 :=
  ⟨Pair54.Stripe.Q24.point22, Pair54.Stripe.Q24.point20, Pair54.Stripe.Q24.point21, Pair54.Stripe.Q24.fork2, Pair54.Stripe.Q24.R2U64loss, Pair54.Stripe.Q24.R3U64loss⟩
open Pair54.Stripe.Q24 in
def Route1Q24 : Prop :=
  verifyFine Fine2.val1 2 (source7 1 24).bins = true ∧
  verifyFine Fine0.val1 0 (source7 1 24).bins = true ∧
  verifyFine Fine1.val1 1 (source7 1 24).bins = true ∧
  verifyFork Fork0.val1 Fork2.val1 [0,1,2,3,4,0,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26] (source7 1 24).fork = true ∧
  equalCells R2U32bill (source7 1 24).next2 = true ∧
  equalCells R3U32bill (source7 1 24).next3 = true
theorem hRoute1Q24 : Route1Q24 :=
  ⟨Pair54.Stripe.Q24.point12, Pair54.Stripe.Q24.point10, Pair54.Stripe.Q24.point11, Pair54.Stripe.Q24.fork1, Pair54.Stripe.Q24.R2U32loss, Pair54.Stripe.Q24.R3U32loss⟩
open Pair54.Stripe.Q24 in
def Route0Q24 : Prop :=
  verifyFine Fine2.val0 2 (source7 0 24).bins = true ∧
  verifyFine Fine0.val0 0 (source7 0 24).bins = true ∧
  verifyFine Fine1.val0 1 (source7 0 24).bins = true ∧
  verifyFork Fork0.val0 Fork2.val0 [0,1,2,0,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26] (source7 0 24).fork = true ∧
  equalCells R2U16bill (source7 0 24).next2 = true ∧
  equalCells R3U16bill (source7 0 24).next3 = true
theorem hRoute0Q24 : Route0Q24 :=
  ⟨Pair54.Stripe.Q24.point02, Pair54.Stripe.Q24.point00, Pair54.Stripe.Q24.point01, Pair54.Stripe.Q24.fork0, Pair54.Stripe.Q24.R2U16loss, Pair54.Stripe.Q24.R3U16loss⟩
def TwentyFourEvidence : Prop :=
  termCut 22 PDW.A91R22.S12 = true ∧
  Middle22 ∧
  Dominates22 ∧
  Raw22 ∧
  Fine2Q22 ∧
  Fine1Q22 ∧
  Fine0Q22 ∧
  Fork0Q22 ∧
  Fork2Q22 ∧
  Route2Q22 ∧
  Route1Q22 ∧
  Route0Q22 ∧
  termCut 23 PDW.A91R23.S12 = true ∧
  Middle23 ∧
  Dominates23 ∧
  Raw23 ∧
  Fine2Q23 ∧
  Fine1Q23 ∧
  Fine0Q23 ∧
  Fork0Q23 ∧
  Fork2Q23 ∧
  Route2Q23 ∧
  Route1Q23 ∧
  Route0Q23 ∧
  termCut 24 PDW.A91R24.S12 = true ∧
  Middle24 ∧
  Dominates24 ∧
  Raw24 ∧
  Fine2Q24 ∧
  Fine1Q24 ∧
  Fine0Q24 ∧
  Fork0Q24 ∧
  Fork2Q24 ∧
  Route2Q24 ∧
  Route1Q24 ∧
  Route0Q24
theorem hTwentyFourEvidence : TwentyFourEvidence :=
  ⟨edgeCut22, hMiddle22, hDominates22, hRaw22, hFine2Q22, hFine1Q22, hFine0Q22, hFork0Q22, hFork2Q22, hRoute2Q22, hRoute1Q22, hRoute0Q22, edgeCut23, hMiddle23, hDominates23, hRaw23, hFine2Q23, hFine1Q23, hFine0Q23, hFork0Q23, hFork2Q23, hRoute2Q23, hRoute1Q23, hRoute0Q23, edgeCut24, hMiddle24, hDominates24, hRaw24, hFine2Q24, hFine1Q24, hFine0Q24, hFork0Q24, hFork2Q24, hRoute2Q24, hRoute1Q24, hRoute0Q24⟩
theorem windowTwentyFour : TwentyFourEvidence ∧
  TwentyOneEvidence ∧
  Prices7 ∧ AllBills7 ∧ Unchanged7 := ⟨hTwentyFourEvidence, windowTwentyOne⟩
end Pair54.Window

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 1000000
namespace Pair54.Window
open P512K Pair54 Pair54.Clip Pair54.Flow Pair54.Fold
open PDW.A91R25 in
def Middle25 : Prop :=
  PWS.ChkL 25 S12 S11 P11 ∧
  PWS.ChkL 25 S11 S10 P10 ∧
  PWS.ChkL 25 S10 S9 P9 ∧
  PWS.ChkL 25 S9 S8 P8 ∧
  PWS.ChkL 25 S8 S7 P7 ∧
  PWS.ChkL 25 S7 S6 P6 ∧
  PWS.ChkL 25 S6 S5 P5 ∧
  PWS.ChkL 25 S5 S4 P4 ∧
  PWS.ChkL 25 S4 S3 P3 ∧
  PWS.ChkL 25 S3 S2 P2 ∧
  PWS.ChkL 25 S2 S1 P1 ∧
  PWS.ChkL 25 S1 S0 P0
theorem hMiddle25 : Middle25 :=
  ⟨PDW.A91R25.chk11, PDW.A91R25.chk10, PDW.A91R25.chk9, PDW.A91R25.chk8, PDW.A91R25.chk7, PDW.A91R25.chk6, PDW.A91R25.chk5, PDW.A91R25.chk4, PDW.A91R25.chk3, PDW.A91R25.chk2, PDW.A91R25.chk1, PDW.A91R25.chk0⟩
theorem stateWide25 : StOk 25 PDW.A91R25.S0 Pair54.Wide.Lcr Pair54.Wide.Test25.c := by
  refine ⟨Pair54.Wide.Test25.hA, Pair54.Wide.Test25.hbW, Pair54.Wide.Test25.hbG, Pair54.Wide.Test25.hbX, Pair54.Wide.Test25.hbO, Pair54.Wide.Test25.hbH, Pair54.Wide.Test25.hbD, Pair54.Wide.Test25.hF1, Pair54.Wide.Test25.hF2, Pair54.Wide.Test25.hS1, Pair54.Wide.Test25.hS2, ?_, Pair54.Wide.Test25.hT, Pair54.Wide.Test25.hO, Pair54.Wide.Test25.hM, Pair54.Wide.Test25.hH, Pair54.Wide.Test25.hD, Pair54.Wide.Test25.hU⟩
  exact fun s hs => if h0 : s < 11 then ⟨0, 11, by omega, by omega, Pair54.Wide.Test25.hd0⟩ else if h11 : s < 16 then ⟨11, 5, by omega, by omega, Pair54.Wide.Test25.hd11⟩ else if h16 : s < 21 then ⟨16, 5, by omega, by omega, Pair54.Wide.Test25.hd16⟩ else ⟨21, 5, by omega, by omega, Pair54.Wide.Test25.hd21⟩
theorem stateSplit25 : StOk 25 PDW.A91R25.S0 Pair54.Split.Lcr Pair54.Split.Test25.c := by
  refine ⟨Pair54.Split.Test25.hA, Pair54.Split.Test25.hbW, Pair54.Split.Test25.hbG, Pair54.Split.Test25.hbX, Pair54.Split.Test25.hbO, Pair54.Split.Test25.hbH, Pair54.Split.Test25.hbD, Pair54.Split.Test25.hF1, Pair54.Split.Test25.hF2, Pair54.Split.Test25.hS1, Pair54.Split.Test25.hS2, ?_, Pair54.Split.Test25.hT, Pair54.Split.Test25.hO, Pair54.Split.Test25.hM, Pair54.Split.Test25.hH, Pair54.Split.Test25.hD, Pair54.Split.Test25.hU⟩
  exact fun s hs => if h0 : s < 11 then ⟨0, 11, by omega, by omega, Pair54.Split.Test25.hd0⟩ else if h11 : s < 16 then ⟨11, 5, by omega, by omega, Pair54.Split.Test25.hd11⟩ else if h16 : s < 21 then ⟨16, 5, by omega, by omega, Pair54.Split.Test25.hd16⟩ else ⟨21, 5, by omega, by omega, Pair54.Split.Test25.hd21⟩
open Pair54.Split Pair54.Split.Test25 in
def Dominates25 : Prop :=
  raises Pair54.Split.Kh0 Pair54.Split.Test25.raised0 = true ∧
  raises Pair54.Split.Kh1 Pair54.Split.Test25.raised1 = true ∧
  raises Pair54.Split.Kh2 Pair54.Split.Test25.raised2 = true ∧
  raises Pair54.Split.Kh3 Pair54.Split.Test25.raised3 = true ∧
  raises Pair54.Split.Kh4 Pair54.Split.Test25.raised4 = true
theorem hDominates25 : Dominates25 :=
  ⟨Pair54.Split.Test25.up0, Pair54.Split.Test25.up1, Pair54.Split.Test25.up2, Pair54.Split.Test25.up3, Pair54.Split.Test25.up4⟩
def Raw25 : Prop :=
  P512K.StOk 25 PDW.A91R25.S0 Pair54.Wide.Lcr Pair54.Wide.Test25.c ∧
  P512K.StOk 25 PDW.A91R25.S0 Pair54.Split.Lcr Pair54.Split.Test25.c ∧
  bd2 (2 ^ 112) PDW.A91R25.S0.E = true ∧
  ckV 25 PDW.A91R25.S0 Pair54.Wide.L0r = true ∧
  ckV 25 PDW.A91R25.S0 Pair54.Split.Test25.L0r = true ∧
  run2 25 8 PDW.A91R25.S0 Pair54.Split.Test25.L0r Pair54.Split.Test25.c.o [(1, Pair54.Groups.Lgr1, (source7 0 25).raw)] = true ∧
  run2 25 16 PDW.A91R25.S0 Pair54.Wide.L0r Pair54.Wide.Test25.c.o [(1, Pair54.Groups.Lgr1, (source7 1 25).raw)] = true ∧
  run2 25 16 PDW.A91R25.S0 Pair54.Wide.L0r Pair54.Wide.Test25.c.o [(2, Pair54.Wide.Lgr2, (source7 2 25).raw)] = true
theorem hRaw25 : Raw25 :=
  ⟨stateWide25, stateSplit25, Pair54.Wide.Test25.hE, Pair54.Wide.Test25.hV, Pair54.Split.Test25.hV, Pair54.Split.Test25.h16, Pair54.Wide.Test25.h32, Pair54.Wide.Test25.h64⟩
theorem edgeCut25 : termCut 25 PDW.A91R25.S12 = true := by decide +kernel
open Pair54.Stripe.Q25.Fine2 in
def Fine2Q25 : Prop :=
  same (cells 25 7 fun a b _ => atH base a b 0) v0 = true ∧
  same (Stripe.step 25 7 79 law v0) v1 = true ∧
  same (Stripe.step 25 7 79 law v1) v2 = true ∧
  same (Stripe.step 25 7 79 law v2) v3 = true ∧
  same (Stripe.step 25 7 79 law v3) v4 = true ∧
  same (Stripe.step 25 7 79 law v4) v5 = true ∧
  same (Stripe.step 25 7 79 law v5) v6 = true ∧
  same (Stripe.step 25 7 79 law v6) v7 = true ∧
  same (Stripe.step 25 7 79 law v7) v8 = true ∧
  same (Stripe.step 25 7 79 law v8) v9 = true ∧
  same (Stripe.step 25 7 79 law v9) v10 = true ∧
  same (Stripe.step 25 7 79 law v10) v11 = true ∧
  same (Stripe.step 25 7 79 law v11) v12 = true
theorem hFine2Q25 : Fine2Q25 :=
  ⟨Pair54.Stripe.Q25.Fine2.initOK, Pair54.Stripe.Q25.Fine2.m1, Pair54.Stripe.Q25.Fine2.m2, Pair54.Stripe.Q25.Fine2.m3, Pair54.Stripe.Q25.Fine2.m4, Pair54.Stripe.Q25.Fine2.m5, Pair54.Stripe.Q25.Fine2.m6, Pair54.Stripe.Q25.Fine2.m7, Pair54.Stripe.Q25.Fine2.m8, Pair54.Stripe.Q25.Fine2.m9, Pair54.Stripe.Q25.Fine2.m10, Pair54.Stripe.Q25.Fine2.m11, Pair54.Stripe.Q25.Fine2.m12⟩
open Pair54.Stripe.Q25.Fine1 in
def Fine1Q25 : Prop :=
  same (cells 25 7 fun a b _ => atH base a b 0) v0 = true ∧
  same (Stripe.step 25 7 79 law v0) v1 = true ∧
  same (Stripe.step 25 7 79 law v1) v2 = true ∧
  same (Stripe.step 25 7 79 law v2) v3 = true ∧
  same (Stripe.step 25 7 79 law v3) v4 = true ∧
  same (Stripe.step 25 7 79 law v4) v5 = true ∧
  same (Stripe.step 25 7 79 law v5) v6 = true ∧
  same (Stripe.step 25 7 79 law v6) v7 = true ∧
  same (Stripe.step 25 7 79 law v7) v8 = true ∧
  same (Stripe.step 25 7 79 law v8) v9 = true ∧
  same (Stripe.step 25 7 79 law v9) v10 = true ∧
  same (Stripe.step 25 7 79 law v10) v11 = true ∧
  same (Stripe.step 25 7 79 law v11) v12 = true
theorem hFine1Q25 : Fine1Q25 :=
  ⟨Pair54.Stripe.Q25.Fine1.initOK, Pair54.Stripe.Q25.Fine1.m1, Pair54.Stripe.Q25.Fine1.m2, Pair54.Stripe.Q25.Fine1.m3, Pair54.Stripe.Q25.Fine1.m4, Pair54.Stripe.Q25.Fine1.m5, Pair54.Stripe.Q25.Fine1.m6, Pair54.Stripe.Q25.Fine1.m7, Pair54.Stripe.Q25.Fine1.m8, Pair54.Stripe.Q25.Fine1.m9, Pair54.Stripe.Q25.Fine1.m10, Pair54.Stripe.Q25.Fine1.m11, Pair54.Stripe.Q25.Fine1.m12⟩
open Pair54.Stripe.Q25.Fine0 in
def Fine0Q25 : Prop :=
  same (cells 25 7 fun a b _ => atH base a b 0) v0 = true ∧
  same (Stripe.step 25 7 79 law v0) v1 = true ∧
  same (Stripe.step 25 7 79 law v1) v2 = true ∧
  same (Stripe.step 25 7 79 law v2) v3 = true ∧
  same (Stripe.step 25 7 79 law v3) v4 = true ∧
  same (Stripe.step 25 7 79 law v4) v5 = true ∧
  same (Stripe.step 25 7 79 law v5) v6 = true ∧
  same (Stripe.step 25 7 79 law v6) v7 = true ∧
  same (Stripe.step 25 7 79 law v7) v8 = true ∧
  same (Stripe.step 25 7 79 law v8) v9 = true ∧
  same (Stripe.step 25 7 79 law v9) v10 = true ∧
  same (Stripe.step 25 7 79 law v10) v11 = true ∧
  same (Stripe.step 25 7 79 law v11) v12 = true
theorem hFine0Q25 : Fine0Q25 :=
  ⟨Pair54.Stripe.Q25.Fine0.initOK, Pair54.Stripe.Q25.Fine0.m1, Pair54.Stripe.Q25.Fine0.m2, Pair54.Stripe.Q25.Fine0.m3, Pair54.Stripe.Q25.Fine0.m4, Pair54.Stripe.Q25.Fine0.m5, Pair54.Stripe.Q25.Fine0.m6, Pair54.Stripe.Q25.Fine0.m7, Pair54.Stripe.Q25.Fine0.m8, Pair54.Stripe.Q25.Fine0.m9, Pair54.Stripe.Q25.Fine0.m10, Pair54.Stripe.Q25.Fine0.m11, Pair54.Stripe.Q25.Fine0.m12⟩
open Pair54.Stripe.Q25.Fork0 in
def Fork0Q25 : Prop :=
  same (cells 25 5 fun a b _ => atH base a b 0) v0 = true ∧
  same (Stripe.step 25 5 28 law v0) v1 = true ∧
  same (Stripe.step 25 5 28 law v1) v2 = true ∧
  same (Stripe.step 25 5 28 law v2) v3 = true ∧
  same (Stripe.step 25 5 28 law v3) v4 = true ∧
  same (Stripe.step 25 5 28 law v4) v5 = true ∧
  same (Stripe.step 25 5 28 law v5) v6 = true ∧
  same (Stripe.step 25 5 28 law v6) v7 = true ∧
  same (Stripe.step 25 5 28 law v7) v8 = true ∧
  same (Stripe.step 25 5 28 law v8) v9 = true ∧
  same (Stripe.step 25 5 28 law v9) v10 = true ∧
  same (Stripe.step 25 5 28 law v10) v11 = true
theorem hFork0Q25 : Fork0Q25 :=
  ⟨Pair54.Stripe.Q25.Fork0.initOK, Pair54.Stripe.Q25.Fork0.m1, Pair54.Stripe.Q25.Fork0.m2, Pair54.Stripe.Q25.Fork0.m3, Pair54.Stripe.Q25.Fork0.m4, Pair54.Stripe.Q25.Fork0.m5, Pair54.Stripe.Q25.Fork0.m6, Pair54.Stripe.Q25.Fork0.m7, Pair54.Stripe.Q25.Fork0.m8, Pair54.Stripe.Q25.Fork0.m9, Pair54.Stripe.Q25.Fork0.m10, Pair54.Stripe.Q25.Fork0.m11⟩
open Pair54.Stripe.Q25.Fork2 in
def Fork2Q25 : Prop :=
  same (cells 25 5 fun a b _ => atH base a b 0) v0 = true ∧
  same (Stripe.step 25 5 28 law v0) v1 = true ∧
  same (Stripe.step 25 5 28 law v1) v2 = true ∧
  same (Stripe.step 25 5 28 law v2) v3 = true ∧
  same (Stripe.step 25 5 28 law v3) v4 = true ∧
  same (Stripe.step 25 5 28 law v4) v5 = true ∧
  same (Stripe.step 25 5 28 law v5) v6 = true ∧
  same (Stripe.step 25 5 28 law v6) v7 = true ∧
  same (Stripe.step 25 5 28 law v7) v8 = true ∧
  same (Stripe.step 25 5 28 law v8) v9 = true ∧
  same (Stripe.step 25 5 28 law v9) v10 = true ∧
  same (Stripe.step 25 5 28 law v10) v11 = true
theorem hFork2Q25 : Fork2Q25 :=
  ⟨Pair54.Stripe.Q25.Fork2.initOK, Pair54.Stripe.Q25.Fork2.m1, Pair54.Stripe.Q25.Fork2.m2, Pair54.Stripe.Q25.Fork2.m3, Pair54.Stripe.Q25.Fork2.m4, Pair54.Stripe.Q25.Fork2.m5, Pair54.Stripe.Q25.Fork2.m6, Pair54.Stripe.Q25.Fork2.m7, Pair54.Stripe.Q25.Fork2.m8, Pair54.Stripe.Q25.Fork2.m9, Pair54.Stripe.Q25.Fork2.m10, Pair54.Stripe.Q25.Fork2.m11⟩
open Pair54.Stripe.Q25 in
def Route2Q25 : Prop :=
  verifyFine Fine2.val2 2 (source7 2 25).bins = true ∧
  verifyFine Fine0.val2 0 (source7 2 25).bins = true ∧
  verifyFine Fine1.val2 1 (source7 2 25).bins = true ∧
  verifyFork Fork0.val2 Fork2.val2 [0,1,1,2,3,4,0,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25] (source7 2 25).fork = true ∧
  equalCells R2U64bill (source7 2 25).next2 = true ∧
  equalCells R3U64bill (source7 2 25).next3 = true
theorem hRoute2Q25 : Route2Q25 :=
  ⟨Pair54.Stripe.Q25.point22, Pair54.Stripe.Q25.point20, Pair54.Stripe.Q25.point21, Pair54.Stripe.Q25.fork2, Pair54.Stripe.Q25.R2U64loss, Pair54.Stripe.Q25.R3U64loss⟩
open Pair54.Stripe.Q25 in
def Route1Q25 : Prop :=
  verifyFine Fine2.val1 2 (source7 1 25).bins = true ∧
  verifyFine Fine0.val1 0 (source7 1 25).bins = true ∧
  verifyFine Fine1.val1 1 (source7 1 25).bins = true ∧
  verifyFork Fork0.val1 Fork2.val1 [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27] (source7 1 25).fork = true ∧
  equalCells R2U32bill (source7 1 25).next2 = true ∧
  equalCells R3U32bill (source7 1 25).next3 = true
theorem hRoute1Q25 : Route1Q25 :=
  ⟨Pair54.Stripe.Q25.point12, Pair54.Stripe.Q25.point10, Pair54.Stripe.Q25.point11, Pair54.Stripe.Q25.fork1, Pair54.Stripe.Q25.R2U32loss, Pair54.Stripe.Q25.R3U32loss⟩
open Pair54.Stripe.Q25 in
def Route0Q25 : Prop :=
  verifyFine Fine2.val0 2 (source7 0 25).bins = true ∧
  verifyFine Fine0.val0 0 (source7 0 25).bins = true ∧
  verifyFine Fine1.val0 1 (source7 0 25).bins = true ∧
  verifyFork Fork0.val0 Fork2.val0 [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27] (source7 0 25).fork = true ∧
  equalCells R2U16bill (source7 0 25).next2 = true ∧
  equalCells R3U16bill (source7 0 25).next3 = true
theorem hRoute0Q25 : Route0Q25 :=
  ⟨Pair54.Stripe.Q25.point02, Pair54.Stripe.Q25.point00, Pair54.Stripe.Q25.point01, Pair54.Stripe.Q25.fork0, Pair54.Stripe.Q25.R2U16loss, Pair54.Stripe.Q25.R3U16loss⟩
open PDW.A91R26 in
def Middle26 : Prop :=
  PWS.ChkL 26 S12 S11 P11 ∧
  PWS.ChkL 26 S11 S10 P10 ∧
  PWS.ChkL 26 S10 S9 P9 ∧
  PWS.ChkL 26 S9 S8 P8 ∧
  PWS.ChkL 26 S8 S7 P7 ∧
  PWS.ChkL 26 S7 S6 P6 ∧
  PWS.ChkL 26 S6 S5 P5 ∧
  PWS.ChkL 26 S5 S4 P4 ∧
  PWS.ChkL 26 S4 S3 P3 ∧
  PWS.ChkL 26 S3 S2 P2 ∧
  PWS.ChkL 26 S2 S1 P1 ∧
  PWS.ChkL 26 S1 S0 P0
theorem hMiddle26 : Middle26 :=
  ⟨PDW.A91R26.chk11, PDW.A91R26.chk10, PDW.A91R26.chk9, PDW.A91R26.chk8, PDW.A91R26.chk7, PDW.A91R26.chk6, PDW.A91R26.chk5, PDW.A91R26.chk4, PDW.A91R26.chk3, PDW.A91R26.chk2, PDW.A91R26.chk1, PDW.A91R26.chk0⟩
theorem stateWide26 : StOk 26 PDW.A91R26.S0 Pair54.Wide.Lcr Pair54.Wide.Test26.c := by
  refine ⟨Pair54.Wide.Test26.hA, Pair54.Wide.Test26.hbW, Pair54.Wide.Test26.hbG, Pair54.Wide.Test26.hbX, Pair54.Wide.Test26.hbO, Pair54.Wide.Test26.hbH, Pair54.Wide.Test26.hbD, Pair54.Wide.Test26.hF1, Pair54.Wide.Test26.hF2, Pair54.Wide.Test26.hS1, Pair54.Wide.Test26.hS2, ?_, Pair54.Wide.Test26.hT, Pair54.Wide.Test26.hO, Pair54.Wide.Test26.hM, Pair54.Wide.Test26.hH, Pair54.Wide.Test26.hD, Pair54.Wide.Test26.hU⟩
  exact fun s hs => if h0 : s < 11 then ⟨0, 11, by omega, by omega, Pair54.Wide.Test26.hd0⟩ else if h11 : s < 16 then ⟨11, 5, by omega, by omega, Pair54.Wide.Test26.hd11⟩ else if h16 : s < 21 then ⟨16, 5, by omega, by omega, Pair54.Wide.Test26.hd16⟩ else ⟨21, 6, by omega, by omega, Pair54.Wide.Test26.hd21⟩
theorem stateSplit26 : StOk 26 PDW.A91R26.S0 Pair54.Split.Lcr Pair54.Split.Test26.c := by
  refine ⟨Pair54.Split.Test26.hA, Pair54.Split.Test26.hbW, Pair54.Split.Test26.hbG, Pair54.Split.Test26.hbX, Pair54.Split.Test26.hbO, Pair54.Split.Test26.hbH, Pair54.Split.Test26.hbD, Pair54.Split.Test26.hF1, Pair54.Split.Test26.hF2, Pair54.Split.Test26.hS1, Pair54.Split.Test26.hS2, ?_, Pair54.Split.Test26.hT, Pair54.Split.Test26.hO, Pair54.Split.Test26.hM, Pair54.Split.Test26.hH, Pair54.Split.Test26.hD, Pair54.Split.Test26.hU⟩
  exact fun s hs => if h0 : s < 11 then ⟨0, 11, by omega, by omega, Pair54.Split.Test26.hd0⟩ else if h11 : s < 16 then ⟨11, 5, by omega, by omega, Pair54.Split.Test26.hd11⟩ else if h16 : s < 21 then ⟨16, 5, by omega, by omega, Pair54.Split.Test26.hd16⟩ else ⟨21, 6, by omega, by omega, Pair54.Split.Test26.hd21⟩
open Pair54.Split Pair54.Split.Test26 in
def Dominates26 : Prop :=
  raises Pair54.Split.Kh0 Pair54.Split.Test26.raised0 = true ∧
  raises Pair54.Split.Kh1 Pair54.Split.Test26.raised1 = true ∧
  raises Pair54.Split.Kh2 Pair54.Split.Test26.raised2 = true ∧
  raises Pair54.Split.Kh3 Pair54.Split.Test26.raised3 = true ∧
  raises Pair54.Split.Kh4 Pair54.Split.Test26.raised4 = true
theorem hDominates26 : Dominates26 :=
  ⟨Pair54.Split.Test26.up0, Pair54.Split.Test26.up1, Pair54.Split.Test26.up2, Pair54.Split.Test26.up3, Pair54.Split.Test26.up4⟩
def Raw26 : Prop :=
  P512K.StOk 26 PDW.A91R26.S0 Pair54.Wide.Lcr Pair54.Wide.Test26.c ∧
  P512K.StOk 26 PDW.A91R26.S0 Pair54.Split.Lcr Pair54.Split.Test26.c ∧
  bd2 (2 ^ 112) PDW.A91R26.S0.E = true ∧
  ckV 26 PDW.A91R26.S0 Pair54.Wide.L0r = true ∧
  ckV 26 PDW.A91R26.S0 Pair54.Split.Test26.L0r = true ∧
  run2 26 8 PDW.A91R26.S0 Pair54.Split.Test26.L0r Pair54.Split.Test26.c.o [(1, Pair54.Groups.Lgr1, (source7 0 26).raw)] = true ∧
  run2 26 16 PDW.A91R26.S0 Pair54.Wide.L0r Pair54.Wide.Test26.c.o [(1, Pair54.Groups.Lgr1, (source7 1 26).raw)] = true ∧
  run2 26 16 PDW.A91R26.S0 Pair54.Wide.L0r Pair54.Wide.Test26.c.o [(2, Pair54.Wide.Lgr2, (source7 2 26).raw)] = true
theorem hRaw26 : Raw26 :=
  ⟨stateWide26, stateSplit26, Pair54.Wide.Test26.hE, Pair54.Wide.Test26.hV, Pair54.Split.Test26.hV, Pair54.Split.Test26.h16, Pair54.Wide.Test26.h32, Pair54.Wide.Test26.h64⟩
theorem edgeCut26 : termCut 26 PDW.A91R26.S12 = true := by decide +kernel
open Pair54.Stripe.Q26.Fine2 in
def Fine2Q26 : Prop :=
  same (cells 26 7 fun a b _ => atH base a b 0) v0 = true ∧
  same (Stripe.step 26 7 79 law v0) v1 = true ∧
  same (Stripe.step 26 7 79 law v1) v2 = true ∧
  same (Stripe.step 26 7 79 law v2) v3 = true ∧
  same (Stripe.step 26 7 79 law v3) v4 = true ∧
  same (Stripe.step 26 7 79 law v4) v5 = true ∧
  same (Stripe.step 26 7 79 law v5) v6 = true ∧
  same (Stripe.step 26 7 79 law v6) v7 = true ∧
  same (Stripe.step 26 7 79 law v7) v8 = true ∧
  same (Stripe.step 26 7 79 law v8) v9 = true ∧
  same (Stripe.step 26 7 79 law v9) v10 = true ∧
  same (Stripe.step 26 7 79 law v10) v11 = true ∧
  same (Stripe.step 26 7 79 law v11) v12 = true
theorem hFine2Q26 : Fine2Q26 :=
  ⟨Pair54.Stripe.Q26.Fine2.initOK, Pair54.Stripe.Q26.Fine2.m1, Pair54.Stripe.Q26.Fine2.m2, Pair54.Stripe.Q26.Fine2.m3, Pair54.Stripe.Q26.Fine2.m4, Pair54.Stripe.Q26.Fine2.m5, Pair54.Stripe.Q26.Fine2.m6, Pair54.Stripe.Q26.Fine2.m7, Pair54.Stripe.Q26.Fine2.m8, Pair54.Stripe.Q26.Fine2.m9, Pair54.Stripe.Q26.Fine2.m10, Pair54.Stripe.Q26.Fine2.m11, Pair54.Stripe.Q26.Fine2.m12⟩
open Pair54.Stripe.Q26.Fine1 in
def Fine1Q26 : Prop :=
  same (cells 26 7 fun a b _ => atH base a b 0) v0 = true ∧
  same (Stripe.step 26 7 79 law v0) v1 = true ∧
  same (Stripe.step 26 7 79 law v1) v2 = true ∧
  same (Stripe.step 26 7 79 law v2) v3 = true ∧
  same (Stripe.step 26 7 79 law v3) v4 = true ∧
  same (Stripe.step 26 7 79 law v4) v5 = true ∧
  same (Stripe.step 26 7 79 law v5) v6 = true ∧
  same (Stripe.step 26 7 79 law v6) v7 = true ∧
  same (Stripe.step 26 7 79 law v7) v8 = true ∧
  same (Stripe.step 26 7 79 law v8) v9 = true ∧
  same (Stripe.step 26 7 79 law v9) v10 = true ∧
  same (Stripe.step 26 7 79 law v10) v11 = true ∧
  same (Stripe.step 26 7 79 law v11) v12 = true
theorem hFine1Q26 : Fine1Q26 :=
  ⟨Pair54.Stripe.Q26.Fine1.initOK, Pair54.Stripe.Q26.Fine1.m1, Pair54.Stripe.Q26.Fine1.m2, Pair54.Stripe.Q26.Fine1.m3, Pair54.Stripe.Q26.Fine1.m4, Pair54.Stripe.Q26.Fine1.m5, Pair54.Stripe.Q26.Fine1.m6, Pair54.Stripe.Q26.Fine1.m7, Pair54.Stripe.Q26.Fine1.m8, Pair54.Stripe.Q26.Fine1.m9, Pair54.Stripe.Q26.Fine1.m10, Pair54.Stripe.Q26.Fine1.m11, Pair54.Stripe.Q26.Fine1.m12⟩
open Pair54.Stripe.Q26.Fine0 in
def Fine0Q26 : Prop :=
  same (cells 26 7 fun a b _ => atH base a b 0) v0 = true ∧
  same (Stripe.step 26 7 79 law v0) v1 = true ∧
  same (Stripe.step 26 7 79 law v1) v2 = true ∧
  same (Stripe.step 26 7 79 law v2) v3 = true ∧
  same (Stripe.step 26 7 79 law v3) v4 = true ∧
  same (Stripe.step 26 7 79 law v4) v5 = true ∧
  same (Stripe.step 26 7 79 law v5) v6 = true ∧
  same (Stripe.step 26 7 79 law v6) v7 = true ∧
  same (Stripe.step 26 7 79 law v7) v8 = true ∧
  same (Stripe.step 26 7 79 law v8) v9 = true ∧
  same (Stripe.step 26 7 79 law v9) v10 = true ∧
  same (Stripe.step 26 7 79 law v10) v11 = true ∧
  same (Stripe.step 26 7 79 law v11) v12 = true
theorem hFine0Q26 : Fine0Q26 :=
  ⟨Pair54.Stripe.Q26.Fine0.initOK, Pair54.Stripe.Q26.Fine0.m1, Pair54.Stripe.Q26.Fine0.m2, Pair54.Stripe.Q26.Fine0.m3, Pair54.Stripe.Q26.Fine0.m4, Pair54.Stripe.Q26.Fine0.m5, Pair54.Stripe.Q26.Fine0.m6, Pair54.Stripe.Q26.Fine0.m7, Pair54.Stripe.Q26.Fine0.m8, Pair54.Stripe.Q26.Fine0.m9, Pair54.Stripe.Q26.Fine0.m10, Pair54.Stripe.Q26.Fine0.m11, Pair54.Stripe.Q26.Fine0.m12⟩
open Pair54.Stripe.Q26.Fork0 in
def Fork0Q26 : Prop :=
  same (cells 26 5 fun a b _ => atH base a b 0) v0 = true ∧
  same (Stripe.step 26 5 28 law v0) v1 = true ∧
  same (Stripe.step 26 5 28 law v1) v2 = true ∧
  same (Stripe.step 26 5 28 law v2) v3 = true ∧
  same (Stripe.step 26 5 28 law v3) v4 = true ∧
  same (Stripe.step 26 5 28 law v4) v5 = true ∧
  same (Stripe.step 26 5 28 law v5) v6 = true ∧
  same (Stripe.step 26 5 28 law v6) v7 = true ∧
  same (Stripe.step 26 5 28 law v7) v8 = true ∧
  same (Stripe.step 26 5 28 law v8) v9 = true ∧
  same (Stripe.step 26 5 28 law v9) v10 = true ∧
  same (Stripe.step 26 5 28 law v10) v11 = true
theorem hFork0Q26 : Fork0Q26 :=
  ⟨Pair54.Stripe.Q26.Fork0.initOK, Pair54.Stripe.Q26.Fork0.m1, Pair54.Stripe.Q26.Fork0.m2, Pair54.Stripe.Q26.Fork0.m3, Pair54.Stripe.Q26.Fork0.m4, Pair54.Stripe.Q26.Fork0.m5, Pair54.Stripe.Q26.Fork0.m6, Pair54.Stripe.Q26.Fork0.m7, Pair54.Stripe.Q26.Fork0.m8, Pair54.Stripe.Q26.Fork0.m9, Pair54.Stripe.Q26.Fork0.m10, Pair54.Stripe.Q26.Fork0.m11⟩
open Pair54.Stripe.Q26.Fork2 in
def Fork2Q26 : Prop :=
  same (cells 26 5 fun a b _ => atH base a b 0) v0 = true ∧
  same (Stripe.step 26 5 28 law v0) v1 = true ∧
  same (Stripe.step 26 5 28 law v1) v2 = true ∧
  same (Stripe.step 26 5 28 law v2) v3 = true ∧
  same (Stripe.step 26 5 28 law v3) v4 = true ∧
  same (Stripe.step 26 5 28 law v4) v5 = true ∧
  same (Stripe.step 26 5 28 law v5) v6 = true ∧
  same (Stripe.step 26 5 28 law v6) v7 = true ∧
  same (Stripe.step 26 5 28 law v7) v8 = true ∧
  same (Stripe.step 26 5 28 law v8) v9 = true ∧
  same (Stripe.step 26 5 28 law v9) v10 = true ∧
  same (Stripe.step 26 5 28 law v10) v11 = true
theorem hFork2Q26 : Fork2Q26 :=
  ⟨Pair54.Stripe.Q26.Fork2.initOK, Pair54.Stripe.Q26.Fork2.m1, Pair54.Stripe.Q26.Fork2.m2, Pair54.Stripe.Q26.Fork2.m3, Pair54.Stripe.Q26.Fork2.m4, Pair54.Stripe.Q26.Fork2.m5, Pair54.Stripe.Q26.Fork2.m6, Pair54.Stripe.Q26.Fork2.m7, Pair54.Stripe.Q26.Fork2.m8, Pair54.Stripe.Q26.Fork2.m9, Pair54.Stripe.Q26.Fork2.m10, Pair54.Stripe.Q26.Fork2.m11⟩
open Pair54.Stripe.Q26 in
def Route2Q26 : Prop :=
  verifyFine Fine2.val2 2 (source7 2 26).bins = true ∧
  verifyFine Fine0.val2 0 (source7 2 26).bins = true ∧
  verifyFine Fine1.val2 1 (source7 2 26).bins = true ∧
  verifyFork Fork0.val2 Fork2.val2 [0,1,2,3,4,0,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26] (source7 2 26).fork = true ∧
  equalCells R2U64bill (source7 2 26).next2 = true ∧
  equalCells R3U64bill (source7 2 26).next3 = true
theorem hRoute2Q26 : Route2Q26 :=
  ⟨Pair54.Stripe.Q26.point22, Pair54.Stripe.Q26.point20, Pair54.Stripe.Q26.point21, Pair54.Stripe.Q26.fork2, Pair54.Stripe.Q26.R2U64loss, Pair54.Stripe.Q26.R3U64loss⟩
open Pair54.Stripe.Q26 in
def Route1Q26 : Prop :=
  verifyFine Fine2.val1 2 (source7 1 26).bins = true ∧
  verifyFine Fine0.val1 0 (source7 1 26).bins = true ∧
  verifyFine Fine1.val1 1 (source7 1 26).bins = true ∧
  verifyFork Fork0.val1 Fork2.val1 [0,1,2,3,0,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26] (source7 1 26).fork = true ∧
  equalCells R2U32bill (source7 1 26).next2 = true ∧
  equalCells R3U32bill (source7 1 26).next3 = true
theorem hRoute1Q26 : Route1Q26 :=
  ⟨Pair54.Stripe.Q26.point12, Pair54.Stripe.Q26.point10, Pair54.Stripe.Q26.point11, Pair54.Stripe.Q26.fork1, Pair54.Stripe.Q26.R2U32loss, Pair54.Stripe.Q26.R3U32loss⟩
open Pair54.Stripe.Q26 in
def Route0Q26 : Prop :=
  verifyFine Fine2.val0 2 (source7 0 26).bins = true ∧
  verifyFine Fine0.val0 0 (source7 0 26).bins = true ∧
  verifyFine Fine1.val0 1 (source7 0 26).bins = true ∧
  verifyFork Fork0.val0 Fork2.val0 [0,1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26] (source7 0 26).fork = true ∧
  equalCells R2U16bill (source7 0 26).next2 = true ∧
  equalCells R3U16bill (source7 0 26).next3 = true
theorem hRoute0Q26 : Route0Q26 :=
  ⟨Pair54.Stripe.Q26.point02, Pair54.Stripe.Q26.point00, Pair54.Stripe.Q26.point01, Pair54.Stripe.Q26.fork0, Pair54.Stripe.Q26.R2U16loss, Pair54.Stripe.Q26.R3U16loss⟩
open PDW.A91R27 in
def Middle27 : Prop :=
  PWS.ChkL 27 S12 S11 P11 ∧
  PWS.ChkL 27 S11 S10 P10 ∧
  PWS.ChkL 27 S10 S9 P9 ∧
  PWS.ChkL 27 S9 S8 P8 ∧
  PWS.ChkL 27 S8 S7 P7 ∧
  PWS.ChkL 27 S7 S6 P6 ∧
  PWS.ChkL 27 S6 S5 P5 ∧
  PWS.ChkL 27 S5 S4 P4 ∧
  PWS.ChkL 27 S4 S3 P3 ∧
  PWS.ChkL 27 S3 S2 P2 ∧
  PWS.ChkL 27 S2 S1 P1 ∧
  PWS.ChkL 27 S1 S0 P0
theorem hMiddle27 : Middle27 :=
  ⟨PDW.A91R27.chk11, PDW.A91R27.chk10, PDW.A91R27.chk9, PDW.A91R27.chk8, PDW.A91R27.chk7, PDW.A91R27.chk6, PDW.A91R27.chk5, PDW.A91R27.chk4, PDW.A91R27.chk3, PDW.A91R27.chk2, PDW.A91R27.chk1, PDW.A91R27.chk0⟩
theorem stateWide27 : StOk 27 PDW.A91R27.S0 Pair54.Wide.Lcr Pair54.Wide.Test27.c := by
  refine ⟨Pair54.Wide.Test27.hA, Pair54.Wide.Test27.hbW, Pair54.Wide.Test27.hbG, Pair54.Wide.Test27.hbX, Pair54.Wide.Test27.hbO, Pair54.Wide.Test27.hbH, Pair54.Wide.Test27.hbD, Pair54.Wide.Test27.hF1, Pair54.Wide.Test27.hF2, Pair54.Wide.Test27.hS1, Pair54.Wide.Test27.hS2, ?_, Pair54.Wide.Test27.hT, Pair54.Wide.Test27.hO, Pair54.Wide.Test27.hM, Pair54.Wide.Test27.hH, Pair54.Wide.Test27.hD, Pair54.Wide.Test27.hU⟩
  exact fun s hs => if h0 : s < 11 then ⟨0, 11, by omega, by omega, Pair54.Wide.Test27.hd0⟩ else if h11 : s < 16 then ⟨11, 5, by omega, by omega, Pair54.Wide.Test27.hd11⟩ else if h16 : s < 21 then ⟨16, 5, by omega, by omega, Pair54.Wide.Test27.hd16⟩ else ⟨21, 7, by omega, by omega, Pair54.Wide.Test27.hd21⟩
theorem stateSplit27 : StOk 27 PDW.A91R27.S0 Pair54.Split.Lcr Pair54.Split.Test27.c := by
  refine ⟨Pair54.Split.Test27.hA, Pair54.Split.Test27.hbW, Pair54.Split.Test27.hbG, Pair54.Split.Test27.hbX, Pair54.Split.Test27.hbO, Pair54.Split.Test27.hbH, Pair54.Split.Test27.hbD, Pair54.Split.Test27.hF1, Pair54.Split.Test27.hF2, Pair54.Split.Test27.hS1, Pair54.Split.Test27.hS2, ?_, Pair54.Split.Test27.hT, Pair54.Split.Test27.hO, Pair54.Split.Test27.hM, Pair54.Split.Test27.hH, Pair54.Split.Test27.hD, Pair54.Split.Test27.hU⟩
  exact fun s hs => if h0 : s < 11 then ⟨0, 11, by omega, by omega, Pair54.Split.Test27.hd0⟩ else if h11 : s < 16 then ⟨11, 5, by omega, by omega, Pair54.Split.Test27.hd11⟩ else if h16 : s < 21 then ⟨16, 5, by omega, by omega, Pair54.Split.Test27.hd16⟩ else ⟨21, 7, by omega, by omega, Pair54.Split.Test27.hd21⟩
open Pair54.Split Pair54.Split.Test27 in
def Dominates27 : Prop :=
  raises Pair54.Split.Kh0 Pair54.Split.Test27.raised0 = true ∧
  raises Pair54.Split.Kh1 Pair54.Split.Test27.raised1 = true ∧
  raises Pair54.Split.Kh2 Pair54.Split.Test27.raised2 = true ∧
  raises Pair54.Split.Kh3 Pair54.Split.Test27.raised3 = true ∧
  raises Pair54.Split.Kh4 Pair54.Split.Test27.raised4 = true
theorem hDominates27 : Dominates27 :=
  ⟨Pair54.Split.Test27.up0, Pair54.Split.Test27.up1, Pair54.Split.Test27.up2, Pair54.Split.Test27.up3, Pair54.Split.Test27.up4⟩
def Raw27 : Prop :=
  P512K.StOk 27 PDW.A91R27.S0 Pair54.Wide.Lcr Pair54.Wide.Test27.c ∧
  P512K.StOk 27 PDW.A91R27.S0 Pair54.Split.Lcr Pair54.Split.Test27.c ∧
  bd2 (2 ^ 112) PDW.A91R27.S0.E = true ∧
  ckV 27 PDW.A91R27.S0 Pair54.Wide.L0r = true ∧
  ckV 27 PDW.A91R27.S0 Pair54.Split.Test27.L0r = true ∧
  run2 27 8 PDW.A91R27.S0 Pair54.Split.Test27.L0r Pair54.Split.Test27.c.o [(1, Pair54.Groups.Lgr1, (source7 0 27).raw)] = true ∧
  run2 27 16 PDW.A91R27.S0 Pair54.Wide.L0r Pair54.Wide.Test27.c.o [(1, Pair54.Groups.Lgr1, (source7 1 27).raw)] = true ∧
  run2 27 16 PDW.A91R27.S0 Pair54.Wide.L0r Pair54.Wide.Test27.c.o [(2, Pair54.Wide.Lgr2, (source7 2 27).raw)] = true
theorem hRaw27 : Raw27 :=
  ⟨stateWide27, stateSplit27, Pair54.Wide.Test27.hE, Pair54.Wide.Test27.hV, Pair54.Split.Test27.hV, Pair54.Split.Test27.h16, Pair54.Wide.Test27.h32, Pair54.Wide.Test27.h64⟩
theorem edgeCut27 : termCut 27 PDW.A91R27.S12 = true := by decide +kernel
open Pair54.Stripe.Q27.Fine2 in
def Fine2Q27 : Prop :=
  same (cells 27 7 fun a b _ => atH base a b 0) v0 = true ∧
  same (Stripe.step 27 7 79 law v0) v1 = true ∧
  same (Stripe.step 27 7 79 law v1) v2 = true ∧
  same (Stripe.step 27 7 79 law v2) v3 = true ∧
  same (Stripe.step 27 7 79 law v3) v4 = true ∧
  same (Stripe.step 27 7 79 law v4) v5 = true ∧
  same (Stripe.step 27 7 79 law v5) v6 = true ∧
  same (Stripe.step 27 7 79 law v6) v7 = true ∧
  same (Stripe.step 27 7 79 law v7) v8 = true ∧
  same (Stripe.step 27 7 79 law v8) v9 = true ∧
  same (Stripe.step 27 7 79 law v9) v10 = true ∧
  same (Stripe.step 27 7 79 law v10) v11 = true ∧
  same (Stripe.step 27 7 79 law v11) v12 = true
theorem hFine2Q27 : Fine2Q27 :=
  ⟨Pair54.Stripe.Q27.Fine2.initOK, Pair54.Stripe.Q27.Fine2.m1, Pair54.Stripe.Q27.Fine2.m2, Pair54.Stripe.Q27.Fine2.m3, Pair54.Stripe.Q27.Fine2.m4, Pair54.Stripe.Q27.Fine2.m5, Pair54.Stripe.Q27.Fine2.m6, Pair54.Stripe.Q27.Fine2.m7, Pair54.Stripe.Q27.Fine2.m8, Pair54.Stripe.Q27.Fine2.m9, Pair54.Stripe.Q27.Fine2.m10, Pair54.Stripe.Q27.Fine2.m11, Pair54.Stripe.Q27.Fine2.m12⟩
open Pair54.Stripe.Q27.Fine1 in
def Fine1Q27 : Prop :=
  same (cells 27 7 fun a b _ => atH base a b 0) v0 = true ∧
  same (Stripe.step 27 7 79 law v0) v1 = true ∧
  same (Stripe.step 27 7 79 law v1) v2 = true ∧
  same (Stripe.step 27 7 79 law v2) v3 = true ∧
  same (Stripe.step 27 7 79 law v3) v4 = true ∧
  same (Stripe.step 27 7 79 law v4) v5 = true ∧
  same (Stripe.step 27 7 79 law v5) v6 = true ∧
  same (Stripe.step 27 7 79 law v6) v7 = true ∧
  same (Stripe.step 27 7 79 law v7) v8 = true ∧
  same (Stripe.step 27 7 79 law v8) v9 = true ∧
  same (Stripe.step 27 7 79 law v9) v10 = true ∧
  same (Stripe.step 27 7 79 law v10) v11 = true ∧
  same (Stripe.step 27 7 79 law v11) v12 = true
theorem hFine1Q27 : Fine1Q27 :=
  ⟨Pair54.Stripe.Q27.Fine1.initOK, Pair54.Stripe.Q27.Fine1.m1, Pair54.Stripe.Q27.Fine1.m2, Pair54.Stripe.Q27.Fine1.m3, Pair54.Stripe.Q27.Fine1.m4, Pair54.Stripe.Q27.Fine1.m5, Pair54.Stripe.Q27.Fine1.m6, Pair54.Stripe.Q27.Fine1.m7, Pair54.Stripe.Q27.Fine1.m8, Pair54.Stripe.Q27.Fine1.m9, Pair54.Stripe.Q27.Fine1.m10, Pair54.Stripe.Q27.Fine1.m11, Pair54.Stripe.Q27.Fine1.m12⟩
open Pair54.Stripe.Q27.Fine0 in
def Fine0Q27 : Prop :=
  same (cells 27 7 fun a b _ => atH base a b 0) v0 = true ∧
  same (Stripe.step 27 7 79 law v0) v1 = true ∧
  same (Stripe.step 27 7 79 law v1) v2 = true ∧
  same (Stripe.step 27 7 79 law v2) v3 = true ∧
  same (Stripe.step 27 7 79 law v3) v4 = true ∧
  same (Stripe.step 27 7 79 law v4) v5 = true ∧
  same (Stripe.step 27 7 79 law v5) v6 = true ∧
  same (Stripe.step 27 7 79 law v6) v7 = true ∧
  same (Stripe.step 27 7 79 law v7) v8 = true ∧
  same (Stripe.step 27 7 79 law v8) v9 = true ∧
  same (Stripe.step 27 7 79 law v9) v10 = true ∧
  same (Stripe.step 27 7 79 law v10) v11 = true ∧
  same (Stripe.step 27 7 79 law v11) v12 = true
theorem hFine0Q27 : Fine0Q27 :=
  ⟨Pair54.Stripe.Q27.Fine0.initOK, Pair54.Stripe.Q27.Fine0.m1, Pair54.Stripe.Q27.Fine0.m2, Pair54.Stripe.Q27.Fine0.m3, Pair54.Stripe.Q27.Fine0.m4, Pair54.Stripe.Q27.Fine0.m5, Pair54.Stripe.Q27.Fine0.m6, Pair54.Stripe.Q27.Fine0.m7, Pair54.Stripe.Q27.Fine0.m8, Pair54.Stripe.Q27.Fine0.m9, Pair54.Stripe.Q27.Fine0.m10, Pair54.Stripe.Q27.Fine0.m11, Pair54.Stripe.Q27.Fine0.m12⟩
open Pair54.Stripe.Q27.Fork0 in
def Fork0Q27 : Prop :=
  same (cells 27 5 fun a b _ => atH base a b 0) v0 = true ∧
  same (Stripe.step 27 5 28 law v0) v1 = true ∧
  same (Stripe.step 27 5 28 law v1) v2 = true ∧
  same (Stripe.step 27 5 28 law v2) v3 = true ∧
  same (Stripe.step 27 5 28 law v3) v4 = true ∧
  same (Stripe.step 27 5 28 law v4) v5 = true ∧
  same (Stripe.step 27 5 28 law v5) v6 = true ∧
  same (Stripe.step 27 5 28 law v6) v7 = true ∧
  same (Stripe.step 27 5 28 law v7) v8 = true ∧
  same (Stripe.step 27 5 28 law v8) v9 = true ∧
  same (Stripe.step 27 5 28 law v9) v10 = true ∧
  same (Stripe.step 27 5 28 law v10) v11 = true
theorem hFork0Q27 : Fork0Q27 :=
  ⟨Pair54.Stripe.Q27.Fork0.initOK, Pair54.Stripe.Q27.Fork0.m1, Pair54.Stripe.Q27.Fork0.m2, Pair54.Stripe.Q27.Fork0.m3, Pair54.Stripe.Q27.Fork0.m4, Pair54.Stripe.Q27.Fork0.m5, Pair54.Stripe.Q27.Fork0.m6, Pair54.Stripe.Q27.Fork0.m7, Pair54.Stripe.Q27.Fork0.m8, Pair54.Stripe.Q27.Fork0.m9, Pair54.Stripe.Q27.Fork0.m10, Pair54.Stripe.Q27.Fork0.m11⟩
open Pair54.Stripe.Q27.Fork2 in
def Fork2Q27 : Prop :=
  same (cells 27 5 fun a b _ => atH base a b 0) v0 = true ∧
  same (Stripe.step 27 5 28 law v0) v1 = true ∧
  same (Stripe.step 27 5 28 law v1) v2 = true ∧
  same (Stripe.step 27 5 28 law v2) v3 = true ∧
  same (Stripe.step 27 5 28 law v3) v4 = true ∧
  same (Stripe.step 27 5 28 law v4) v5 = true ∧
  same (Stripe.step 27 5 28 law v5) v6 = true ∧
  same (Stripe.step 27 5 28 law v6) v7 = true ∧
  same (Stripe.step 27 5 28 law v7) v8 = true ∧
  same (Stripe.step 27 5 28 law v8) v9 = true ∧
  same (Stripe.step 27 5 28 law v9) v10 = true ∧
  same (Stripe.step 27 5 28 law v10) v11 = true
theorem hFork2Q27 : Fork2Q27 :=
  ⟨Pair54.Stripe.Q27.Fork2.initOK, Pair54.Stripe.Q27.Fork2.m1, Pair54.Stripe.Q27.Fork2.m2, Pair54.Stripe.Q27.Fork2.m3, Pair54.Stripe.Q27.Fork2.m4, Pair54.Stripe.Q27.Fork2.m5, Pair54.Stripe.Q27.Fork2.m6, Pair54.Stripe.Q27.Fork2.m7, Pair54.Stripe.Q27.Fork2.m8, Pair54.Stripe.Q27.Fork2.m9, Pair54.Stripe.Q27.Fork2.m10, Pair54.Stripe.Q27.Fork2.m11⟩
open Pair54.Stripe.Q27 in
def Route2Q27 : Prop :=
  verifyFine Fine2.val2 2 (source7 2 27).bins = true ∧
  verifyFine Fine0.val2 0 (source7 2 27).bins = true ∧
  verifyFine Fine1.val2 1 (source7 2 27).bins = true ∧
  verifyFork Fork0.val2 Fork2.val2 [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27] (source7 2 27).fork = true ∧
  equalCells R2U64bill (source7 2 27).next2 = true ∧
  equalCells R3U64bill (source7 2 27).next3 = true
theorem hRoute2Q27 : Route2Q27 :=
  ⟨Pair54.Stripe.Q27.point22, Pair54.Stripe.Q27.point20, Pair54.Stripe.Q27.point21, Pair54.Stripe.Q27.fork2, Pair54.Stripe.Q27.R2U64loss, Pair54.Stripe.Q27.R3U64loss⟩
open Pair54.Stripe.Q27 in
def Route1Q27 : Prop :=
  verifyFine Fine2.val1 2 (source7 1 27).bins = true ∧
  verifyFine Fine0.val1 0 (source7 1 27).bins = true ∧
  verifyFine Fine1.val1 1 (source7 1 27).bins = true ∧
  verifyFork Fork0.val1 Fork2.val1 [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27] (source7 1 27).fork = true ∧
  equalCells R2U32bill (source7 1 27).next2 = true ∧
  equalCells R3U32bill (source7 1 27).next3 = true
theorem hRoute1Q27 : Route1Q27 :=
  ⟨Pair54.Stripe.Q27.point12, Pair54.Stripe.Q27.point10, Pair54.Stripe.Q27.point11, Pair54.Stripe.Q27.fork1, Pair54.Stripe.Q27.R2U32loss, Pair54.Stripe.Q27.R3U32loss⟩
open Pair54.Stripe.Q27 in
def Route0Q27 : Prop :=
  verifyFine Fine2.val0 2 (source7 0 27).bins = true ∧
  verifyFine Fine0.val0 0 (source7 0 27).bins = true ∧
  verifyFine Fine1.val0 1 (source7 0 27).bins = true ∧
  verifyFork Fork0.val0 Fork2.val0 [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27] (source7 0 27).fork = true ∧
  equalCells R2U16bill (source7 0 27).next2 = true ∧
  equalCells R3U16bill (source7 0 27).next3 = true
theorem hRoute0Q27 : Route0Q27 :=
  ⟨Pair54.Stripe.Q27.point02, Pair54.Stripe.Q27.point00, Pair54.Stripe.Q27.point01, Pair54.Stripe.Q27.fork0, Pair54.Stripe.Q27.R2U16loss, Pair54.Stripe.Q27.R3U16loss⟩
def TwentySevenEvidence : Prop :=
  termCut 25 PDW.A91R25.S12 = true ∧
  Middle25 ∧
  Dominates25 ∧
  Raw25 ∧
  Fine2Q25 ∧
  Fine1Q25 ∧
  Fine0Q25 ∧
  Fork0Q25 ∧
  Fork2Q25 ∧
  Route2Q25 ∧
  Route1Q25 ∧
  Route0Q25 ∧
  termCut 26 PDW.A91R26.S12 = true ∧
  Middle26 ∧
  Dominates26 ∧
  Raw26 ∧
  Fine2Q26 ∧
  Fine1Q26 ∧
  Fine0Q26 ∧
  Fork0Q26 ∧
  Fork2Q26 ∧
  Route2Q26 ∧
  Route1Q26 ∧
  Route0Q26 ∧
  termCut 27 PDW.A91R27.S12 = true ∧
  Middle27 ∧
  Dominates27 ∧
  Raw27 ∧
  Fine2Q27 ∧
  Fine1Q27 ∧
  Fine0Q27 ∧
  Fork0Q27 ∧
  Fork2Q27 ∧
  Route2Q27 ∧
  Route1Q27 ∧
  Route0Q27
theorem hTwentySevenEvidence : TwentySevenEvidence :=
  ⟨edgeCut25, hMiddle25, hDominates25, hRaw25, hFine2Q25, hFine1Q25, hFine0Q25, hFork0Q25, hFork2Q25, hRoute2Q25, hRoute1Q25, hRoute0Q25, edgeCut26, hMiddle26, hDominates26, hRaw26, hFine2Q26, hFine1Q26, hFine0Q26, hFork0Q26, hFork2Q26, hRoute2Q26, hRoute1Q26, hRoute0Q26, edgeCut27, hMiddle27, hDominates27, hRaw27, hFine2Q27, hFine1Q27, hFine0Q27, hFork0Q27, hFork2Q27, hRoute2Q27, hRoute1Q27, hRoute0Q27⟩
theorem windowTwentySeven : TwentySevenEvidence ∧
  TwentyFourEvidence ∧
  TwentyOneEvidence ∧
  Prices7 ∧ AllBills7 ∧ Unchanged7 := ⟨hTwentySevenEvidence, windowTwentyFour⟩
end Pair54.Window
