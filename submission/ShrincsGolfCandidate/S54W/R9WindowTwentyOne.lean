-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.S54W.Bills8
import ShrincsGolfCandidate.S54W.R9LowerQ19
import ShrincsGolfCandidate.S54W.Fast19
import ShrincsGolfCandidate.S54W.R9LowerQ20
import ShrincsGolfCandidate.S54W.Fast20
import ShrincsGolfCandidate.S54W.R9LowerQ21
import ShrincsGolfCandidate.S54W.Fast21
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 1000000
namespace Pair54.Window
open P512K Pair54 Pair54.Clip Pair54.Flow Pair54.Fold
open PDW.A91R19 in
def Middle19 : Prop :=
  PWS.ChkL 19 S12 S11 P11 ∧
  PWS.ChkL 19 S11 S10 P10 ∧
  PWS.ChkL 19 S10 S9 P9 ∧
  PWS.ChkL 19 S9 S8 P8 ∧
  PWS.ChkL 19 S8 S7 P7 ∧
  PWS.ChkL 19 S7 S6 P6 ∧
  PWS.ChkL 19 S6 S5 P5 ∧
  PWS.ChkL 19 S5 S4 P4 ∧
  PWS.ChkL 19 S4 S3 P3 ∧
  PWS.ChkL 19 S3 S2 P2 ∧
  PWS.ChkL 19 S2 S1 P1 ∧
  PWS.ChkL 19 S1 S0 P0
theorem hMiddle19 : Middle19 :=
  ⟨PDW.A91R19.chk11, PDW.A91R19.chk10, PDW.A91R19.chk9, PDW.A91R19.chk8, PDW.A91R19.chk7, PDW.A91R19.chk6, PDW.A91R19.chk5, PDW.A91R19.chk4, PDW.A91R19.chk3, PDW.A91R19.chk2, PDW.A91R19.chk1, PDW.A91R19.chk0⟩
theorem stateWide19 : StOk 19 PDW.A91R19.S0 Pair54.Wide.Lcr Pair54.Wide.Test19.c := by
  refine ⟨Pair54.Wide.Test19.hA, Pair54.Wide.Test19.hbW, Pair54.Wide.Test19.hbG, Pair54.Wide.Test19.hbX, Pair54.Wide.Test19.hbO, Pair54.Wide.Test19.hbH, Pair54.Wide.Test19.hbD, Pair54.Wide.Test19.hF1, Pair54.Wide.Test19.hF2, Pair54.Wide.Test19.hS1, Pair54.Wide.Test19.hS2, ?_, Pair54.Wide.Test19.hT, Pair54.Wide.Test19.hO, Pair54.Wide.Test19.hM, Pair54.Wide.Test19.hH, Pair54.Wide.Test19.hD, Pair54.Wide.Test19.hU⟩
  exact fun s hs => if h0 : s < 11 then ⟨0, 11, by omega, by omega, Pair54.Wide.Test19.hd0⟩ else if h11 : s < 16 then ⟨11, 5, by omega, by omega, Pair54.Wide.Test19.hd11⟩ else ⟨16, 4, by omega, by omega, Pair54.Wide.Test19.hd16⟩
theorem stateSplit19 : StOk 19 PDW.A91R19.S0 Pair54.Split.Lcr Pair54.Split.Test19.c := by
  refine ⟨Pair54.Split.Test19.hA, Pair54.Split.Test19.hbW, Pair54.Split.Test19.hbG, Pair54.Split.Test19.hbX, Pair54.Split.Test19.hbO, Pair54.Split.Test19.hbH, Pair54.Split.Test19.hbD, Pair54.Split.Test19.hF1, Pair54.Split.Test19.hF2, Pair54.Split.Test19.hS1, Pair54.Split.Test19.hS2, ?_, Pair54.Split.Test19.hT, Pair54.Split.Test19.hO, Pair54.Split.Test19.hM, Pair54.Split.Test19.hH, Pair54.Split.Test19.hD, Pair54.Split.Test19.hU⟩
  exact fun s hs => if h0 : s < 11 then ⟨0, 11, by omega, by omega, Pair54.Split.Test19.hd0⟩ else if h11 : s < 16 then ⟨11, 5, by omega, by omega, Pair54.Split.Test19.hd11⟩ else ⟨16, 4, by omega, by omega, Pair54.Split.Test19.hd16⟩
open Pair54.Split Pair54.Split.Test19 in
def Dominates19 : Prop :=
  raises Pair54.Split.Kh0 Pair54.Split.Test19.raised0 = true ∧
  raises Pair54.Split.Kh1 Pair54.Split.Test19.raised1 = true ∧
  raises Pair54.Split.Kh2 Pair54.Split.Test19.raised2 = true ∧
  raises Pair54.Split.Kh3 Pair54.Split.Test19.raised3 = true ∧
  raises Pair54.Split.Kh4 Pair54.Split.Test19.raised4 = true
theorem hDominates19 : Dominates19 :=
  ⟨Pair54.Split.Test19.up0, Pair54.Split.Test19.up1, Pair54.Split.Test19.up2, Pair54.Split.Test19.up3, Pair54.Split.Test19.up4⟩
def Raw19 : Prop :=
  P512K.StOk 19 PDW.A91R19.S0 Pair54.Wide.Lcr Pair54.Wide.Test19.c ∧
  P512K.StOk 19 PDW.A91R19.S0 Pair54.Split.Lcr Pair54.Split.Test19.c ∧
  bd2 (2 ^ 112) PDW.A91R19.S0.E = true ∧
  ckV 19 PDW.A91R19.S0 Pair54.Wide.L0r = true ∧
  ckV 19 PDW.A91R19.S0 Pair54.Split.Test19.L0r = true ∧
  run2 19 8 PDW.A91R19.S0 Pair54.Split.Test19.L0r Pair54.Split.Test19.c.o [(1, Pair54.Groups.Lgr1, (source7 0 19).raw)] = true ∧
  run2 19 16 PDW.A91R19.S0 Pair54.Wide.L0r Pair54.Wide.Test19.c.o [(1, Pair54.Groups.Lgr1, (source7 1 19).raw)] = true ∧
  run2 19 16 PDW.A91R19.S0 Pair54.Wide.L0r Pair54.Wide.Test19.c.o [(2, Pair54.Wide.Lgr2, (source7 2 19).raw)] = true
theorem hRaw19 : Raw19 :=
  ⟨stateWide19, stateSplit19, Pair54.Wide.Test19.hE, Pair54.Wide.Test19.hV, Pair54.Split.Test19.hV, Pair54.Split.Test19.h16, Pair54.Wide.Test19.h32, Pair54.Wide.Test19.h64⟩
theorem edgeCut19 : termCut 19 PDW.A91R19.S12 = true := by decide +kernel
open Pair54.Stripe.Q19.Fine2 in
def Fine2Q19 : Prop :=
  same (cells 19 7 fun a b _ => atH base a b 0) v0 = true ∧
  same (Stripe.step 19 7 79 law v0) v1 = true ∧
  same (Stripe.step 19 7 79 law v1) v2 = true ∧
  same (Stripe.step 19 7 79 law v2) v3 = true ∧
  same (Stripe.step 19 7 79 law v3) v4 = true ∧
  same (Stripe.step 19 7 79 law v4) v5 = true ∧
  same (Stripe.step 19 7 79 law v5) v6 = true ∧
  same (Stripe.step 19 7 79 law v6) v7 = true ∧
  same (Stripe.step 19 7 79 law v7) v8 = true ∧
  same (Stripe.step 19 7 79 law v8) v9 = true ∧
  same (Stripe.step 19 7 79 law v9) v10 = true ∧
  same (Stripe.step 19 7 79 law v10) v11 = true ∧
  same (Stripe.step 19 7 79 law v11) v12 = true
theorem hFine2Q19 : Fine2Q19 :=
  ⟨Pair54.Stripe.Q19.Fine2.initOK, Pair54.Stripe.Q19.Fine2.m1, Pair54.Stripe.Q19.Fine2.m2, Pair54.Stripe.Q19.Fine2.m3, Pair54.Stripe.Q19.Fine2.m4, Pair54.Stripe.Q19.Fine2.m5, Pair54.Stripe.Q19.Fine2.m6, Pair54.Stripe.Q19.Fine2.m7, Pair54.Stripe.Q19.Fine2.m8, Pair54.Stripe.Q19.Fine2.m9, Pair54.Stripe.Q19.Fine2.m10, Pair54.Stripe.Q19.Fine2.m11, Pair54.Stripe.Q19.Fine2.m12⟩
open Pair54.Stripe.Q19.Fine1 in
def Fine1Q19 : Prop :=
  same (cells 19 7 fun a b _ => atH base a b 0) v0 = true ∧
  same (Stripe.step 19 7 79 law v0) v1 = true ∧
  same (Stripe.step 19 7 79 law v1) v2 = true ∧
  same (Stripe.step 19 7 79 law v2) v3 = true ∧
  same (Stripe.step 19 7 79 law v3) v4 = true ∧
  same (Stripe.step 19 7 79 law v4) v5 = true ∧
  same (Stripe.step 19 7 79 law v5) v6 = true ∧
  same (Stripe.step 19 7 79 law v6) v7 = true ∧
  same (Stripe.step 19 7 79 law v7) v8 = true ∧
  same (Stripe.step 19 7 79 law v8) v9 = true ∧
  same (Stripe.step 19 7 79 law v9) v10 = true ∧
  same (Stripe.step 19 7 79 law v10) v11 = true ∧
  same (Stripe.step 19 7 79 law v11) v12 = true
theorem hFine1Q19 : Fine1Q19 :=
  ⟨Pair54.Stripe.Q19.Fine1.initOK, Pair54.Stripe.Q19.Fine1.m1, Pair54.Stripe.Q19.Fine1.m2, Pair54.Stripe.Q19.Fine1.m3, Pair54.Stripe.Q19.Fine1.m4, Pair54.Stripe.Q19.Fine1.m5, Pair54.Stripe.Q19.Fine1.m6, Pair54.Stripe.Q19.Fine1.m7, Pair54.Stripe.Q19.Fine1.m8, Pair54.Stripe.Q19.Fine1.m9, Pair54.Stripe.Q19.Fine1.m10, Pair54.Stripe.Q19.Fine1.m11, Pair54.Stripe.Q19.Fine1.m12⟩
open Pair54.Stripe.Q19.Fine0 in
def Fine0Q19 : Prop :=
  same (cells 19 7 fun a b _ => atH base a b 0) v0 = true ∧
  same (Stripe.step 19 7 79 law v0) v1 = true ∧
  same (Stripe.step 19 7 79 law v1) v2 = true ∧
  same (Stripe.step 19 7 79 law v2) v3 = true ∧
  same (Stripe.step 19 7 79 law v3) v4 = true ∧
  same (Stripe.step 19 7 79 law v4) v5 = true ∧
  same (Stripe.step 19 7 79 law v5) v6 = true ∧
  same (Stripe.step 19 7 79 law v6) v7 = true ∧
  same (Stripe.step 19 7 79 law v7) v8 = true ∧
  same (Stripe.step 19 7 79 law v8) v9 = true ∧
  same (Stripe.step 19 7 79 law v9) v10 = true ∧
  same (Stripe.step 19 7 79 law v10) v11 = true ∧
  same (Stripe.step 19 7 79 law v11) v12 = true
theorem hFine0Q19 : Fine0Q19 :=
  ⟨Pair54.Stripe.Q19.Fine0.initOK, Pair54.Stripe.Q19.Fine0.m1, Pair54.Stripe.Q19.Fine0.m2, Pair54.Stripe.Q19.Fine0.m3, Pair54.Stripe.Q19.Fine0.m4, Pair54.Stripe.Q19.Fine0.m5, Pair54.Stripe.Q19.Fine0.m6, Pair54.Stripe.Q19.Fine0.m7, Pair54.Stripe.Q19.Fine0.m8, Pair54.Stripe.Q19.Fine0.m9, Pair54.Stripe.Q19.Fine0.m10, Pair54.Stripe.Q19.Fine0.m11, Pair54.Stripe.Q19.Fine0.m12⟩
open Pair54.Stripe.Q19.Fork0 in
def Fork0Q19 : Prop :=
  same (cells 19 5 fun a b _ => atH base a b 0) v0 = true ∧
  same (Stripe.step 19 5 28 law v0) v1 = true ∧
  same (Stripe.step 19 5 28 law v1) v2 = true ∧
  same (Stripe.step 19 5 28 law v2) v3 = true ∧
  same (Stripe.step 19 5 28 law v3) v4 = true ∧
  same (Stripe.step 19 5 28 law v4) v5 = true ∧
  same (Stripe.step 19 5 28 law v5) v6 = true ∧
  same (Stripe.step 19 5 28 law v6) v7 = true ∧
  same (Stripe.step 19 5 28 law v7) v8 = true ∧
  same (Stripe.step 19 5 28 law v8) v9 = true ∧
  same (Stripe.step 19 5 28 law v9) v10 = true ∧
  same (Stripe.step 19 5 28 law v10) v11 = true
theorem hFork0Q19 : Fork0Q19 :=
  ⟨Pair54.Stripe.Q19.Fork0.initOK, Pair54.Stripe.Q19.Fork0.m1, Pair54.Stripe.Q19.Fork0.m2, Pair54.Stripe.Q19.Fork0.m3, Pair54.Stripe.Q19.Fork0.m4, Pair54.Stripe.Q19.Fork0.m5, Pair54.Stripe.Q19.Fork0.m6, Pair54.Stripe.Q19.Fork0.m7, Pair54.Stripe.Q19.Fork0.m8, Pair54.Stripe.Q19.Fork0.m9, Pair54.Stripe.Q19.Fork0.m10, Pair54.Stripe.Q19.Fork0.m11⟩
open Pair54.Stripe.Q19.Fork2 in
def Fork2Q19 : Prop :=
  same (cells 19 5 fun a b _ => atH base a b 0) v0 = true ∧
  same (Stripe.step 19 5 28 law v0) v1 = true ∧
  same (Stripe.step 19 5 28 law v1) v2 = true ∧
  same (Stripe.step 19 5 28 law v2) v3 = true ∧
  same (Stripe.step 19 5 28 law v3) v4 = true ∧
  same (Stripe.step 19 5 28 law v4) v5 = true ∧
  same (Stripe.step 19 5 28 law v5) v6 = true ∧
  same (Stripe.step 19 5 28 law v6) v7 = true ∧
  same (Stripe.step 19 5 28 law v7) v8 = true ∧
  same (Stripe.step 19 5 28 law v8) v9 = true ∧
  same (Stripe.step 19 5 28 law v9) v10 = true ∧
  same (Stripe.step 19 5 28 law v10) v11 = true
theorem hFork2Q19 : Fork2Q19 :=
  ⟨Pair54.Stripe.Q19.Fork2.initOK, Pair54.Stripe.Q19.Fork2.m1, Pair54.Stripe.Q19.Fork2.m2, Pair54.Stripe.Q19.Fork2.m3, Pair54.Stripe.Q19.Fork2.m4, Pair54.Stripe.Q19.Fork2.m5, Pair54.Stripe.Q19.Fork2.m6, Pair54.Stripe.Q19.Fork2.m7, Pair54.Stripe.Q19.Fork2.m8, Pair54.Stripe.Q19.Fork2.m9, Pair54.Stripe.Q19.Fork2.m10, Pair54.Stripe.Q19.Fork2.m11⟩
open Pair54.Stripe.Q19 in
def Route2Q19 : Prop :=
  verifyFine Fine2.val2 2 (source7 2 19).bins = true ∧
  verifyFine Fine0.val2 0 (source7 2 19).bins = true ∧
  verifyFine Fine1.val2 1 (source7 2 19).bins = true ∧
  verifyFork Fork0.val2 Fork2.val2 [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27] (source7 2 19).fork = true ∧
  equalCells R2U64bill (source7 2 19).next2 = true ∧
  equalCells R3U64bill (source7 2 19).next3 = true
theorem hRoute2Q19 : Route2Q19 :=
  ⟨Pair54.Stripe.Q19.point22, Pair54.Stripe.Q19.point20, Pair54.Stripe.Q19.point21, Pair54.Stripe.Q19.fork2, Pair54.Stripe.Q19.R2U64loss, Pair54.Stripe.Q19.R3U64loss⟩
open Pair54.Stripe.Q19 in
def Route1Q19 : Prop :=
  verifyFine Fine2.val1 2 (source7 1 19).bins = true ∧
  verifyFine Fine0.val1 0 (source7 1 19).bins = true ∧
  verifyFine Fine1.val1 1 (source7 1 19).bins = true ∧
  verifyFork Fork0.val1 Fork2.val1 [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27] (source7 1 19).fork = true ∧
  equalCells R2U32bill (source7 1 19).next2 = true ∧
  equalCells R3U32bill (source7 1 19).next3 = true
theorem hRoute1Q19 : Route1Q19 :=
  ⟨Pair54.Stripe.Q19.point12, Pair54.Stripe.Q19.point10, Pair54.Stripe.Q19.point11, Pair54.Stripe.Q19.fork1, Pair54.Stripe.Q19.R2U32loss, Pair54.Stripe.Q19.R3U32loss⟩
open Pair54.Stripe.Q19 in
def Route0Q19 : Prop :=
  verifyFine Fine2.val0 2 (source7 0 19).bins = true ∧
  verifyFine Fine0.val0 0 (source7 0 19).bins = true ∧
  verifyFine Fine1.val0 1 (source7 0 19).bins = true ∧
  verifyFork Fork0.val0 Fork2.val0 [0,1,2,3,4,5,6,7,0,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26] (source7 0 19).fork = true ∧
  equalCells R2U16bill (source7 0 19).next2 = true ∧
  equalCells R3U16bill (source7 0 19).next3 = true
theorem hRoute0Q19 : Route0Q19 :=
  ⟨Pair54.Stripe.Q19.point02, Pair54.Stripe.Q19.point00, Pair54.Stripe.Q19.point01, Pair54.Stripe.Q19.fork0, Pair54.Stripe.Q19.R2U16loss, Pair54.Stripe.Q19.R3U16loss⟩
open PDW.A91R20 in
def Middle20 : Prop :=
  PWS.ChkL 20 S12 S11 P11 ∧
  PWS.ChkL 20 S11 S10 P10 ∧
  PWS.ChkL 20 S10 S9 P9 ∧
  PWS.ChkL 20 S9 S8 P8 ∧
  PWS.ChkL 20 S8 S7 P7 ∧
  PWS.ChkL 20 S7 S6 P6 ∧
  PWS.ChkL 20 S6 S5 P5 ∧
  PWS.ChkL 20 S5 S4 P4 ∧
  PWS.ChkL 20 S4 S3 P3 ∧
  PWS.ChkL 20 S3 S2 P2 ∧
  PWS.ChkL 20 S2 S1 P1 ∧
  PWS.ChkL 20 S1 S0 P0
theorem hMiddle20 : Middle20 :=
  ⟨PDW.A91R20.chk11, PDW.A91R20.chk10, PDW.A91R20.chk9, PDW.A91R20.chk8, PDW.A91R20.chk7, PDW.A91R20.chk6, PDW.A91R20.chk5, PDW.A91R20.chk4, PDW.A91R20.chk3, PDW.A91R20.chk2, PDW.A91R20.chk1, PDW.A91R20.chk0⟩
theorem stateWide20 : StOk 20 PDW.A91R20.S0 Pair54.Wide.Lcr Pair54.Wide.Test20.c := by
  refine ⟨Pair54.Wide.Test20.hA, Pair54.Wide.Test20.hbW, Pair54.Wide.Test20.hbG, Pair54.Wide.Test20.hbX, Pair54.Wide.Test20.hbO, Pair54.Wide.Test20.hbH, Pair54.Wide.Test20.hbD, Pair54.Wide.Test20.hF1, Pair54.Wide.Test20.hF2, Pair54.Wide.Test20.hS1, Pair54.Wide.Test20.hS2, ?_, Pair54.Wide.Test20.hT, Pair54.Wide.Test20.hO, Pair54.Wide.Test20.hM, Pair54.Wide.Test20.hH, Pair54.Wide.Test20.hD, Pair54.Wide.Test20.hU⟩
  exact fun s hs => if h0 : s < 11 then ⟨0, 11, by omega, by omega, Pair54.Wide.Test20.hd0⟩ else if h11 : s < 16 then ⟨11, 5, by omega, by omega, Pair54.Wide.Test20.hd11⟩ else ⟨16, 5, by omega, by omega, Pair54.Wide.Test20.hd16⟩
theorem stateSplit20 : StOk 20 PDW.A91R20.S0 Pair54.Split.Lcr Pair54.Split.Test20.c := by
  refine ⟨Pair54.Split.Test20.hA, Pair54.Split.Test20.hbW, Pair54.Split.Test20.hbG, Pair54.Split.Test20.hbX, Pair54.Split.Test20.hbO, Pair54.Split.Test20.hbH, Pair54.Split.Test20.hbD, Pair54.Split.Test20.hF1, Pair54.Split.Test20.hF2, Pair54.Split.Test20.hS1, Pair54.Split.Test20.hS2, ?_, Pair54.Split.Test20.hT, Pair54.Split.Test20.hO, Pair54.Split.Test20.hM, Pair54.Split.Test20.hH, Pair54.Split.Test20.hD, Pair54.Split.Test20.hU⟩
  exact fun s hs => if h0 : s < 11 then ⟨0, 11, by omega, by omega, Pair54.Split.Test20.hd0⟩ else if h11 : s < 16 then ⟨11, 5, by omega, by omega, Pair54.Split.Test20.hd11⟩ else ⟨16, 5, by omega, by omega, Pair54.Split.Test20.hd16⟩
open Pair54.Split Pair54.Split.Test20 in
def Dominates20 : Prop :=
  raises Pair54.Split.Kh0 Pair54.Split.Test20.raised0 = true ∧
  raises Pair54.Split.Kh1 Pair54.Split.Test20.raised1 = true ∧
  raises Pair54.Split.Kh2 Pair54.Split.Test20.raised2 = true ∧
  raises Pair54.Split.Kh3 Pair54.Split.Test20.raised3 = true ∧
  raises Pair54.Split.Kh4 Pair54.Split.Test20.raised4 = true
theorem hDominates20 : Dominates20 :=
  ⟨Pair54.Split.Test20.up0, Pair54.Split.Test20.up1, Pair54.Split.Test20.up2, Pair54.Split.Test20.up3, Pair54.Split.Test20.up4⟩
def Raw20 : Prop :=
  P512K.StOk 20 PDW.A91R20.S0 Pair54.Wide.Lcr Pair54.Wide.Test20.c ∧
  P512K.StOk 20 PDW.A91R20.S0 Pair54.Split.Lcr Pair54.Split.Test20.c ∧
  bd2 (2 ^ 112) PDW.A91R20.S0.E = true ∧
  ckV 20 PDW.A91R20.S0 Pair54.Wide.L0r = true ∧
  ckV 20 PDW.A91R20.S0 Pair54.Split.Test20.L0r = true ∧
  run2 20 8 PDW.A91R20.S0 Pair54.Split.Test20.L0r Pair54.Split.Test20.c.o [(1, Pair54.Groups.Lgr1, (source7 0 20).raw)] = true ∧
  run2 20 16 PDW.A91R20.S0 Pair54.Wide.L0r Pair54.Wide.Test20.c.o [(1, Pair54.Groups.Lgr1, (source7 1 20).raw)] = true ∧
  run2 20 16 PDW.A91R20.S0 Pair54.Wide.L0r Pair54.Wide.Test20.c.o [(2, Pair54.Wide.Lgr2, (source7 2 20).raw)] = true
theorem hRaw20 : Raw20 :=
  ⟨stateWide20, stateSplit20, Pair54.Wide.Test20.hE, Pair54.Wide.Test20.hV, Pair54.Split.Test20.hV, Pair54.Split.Test20.h16, Pair54.Wide.Test20.h32, Pair54.Wide.Test20.h64⟩
theorem edgeCut20 : termCut 20 PDW.A91R20.S12 = true := by decide +kernel
open Pair54.Stripe.Q20.Fine2 in
def Fine2Q20 : Prop :=
  same (cells 20 7 fun a b _ => atH base a b 0) v0 = true ∧
  same (Stripe.step 20 7 79 law v0) v1 = true ∧
  same (Stripe.step 20 7 79 law v1) v2 = true ∧
  same (Stripe.step 20 7 79 law v2) v3 = true ∧
  same (Stripe.step 20 7 79 law v3) v4 = true ∧
  same (Stripe.step 20 7 79 law v4) v5 = true ∧
  same (Stripe.step 20 7 79 law v5) v6 = true ∧
  same (Stripe.step 20 7 79 law v6) v7 = true ∧
  same (Stripe.step 20 7 79 law v7) v8 = true ∧
  same (Stripe.step 20 7 79 law v8) v9 = true ∧
  same (Stripe.step 20 7 79 law v9) v10 = true ∧
  same (Stripe.step 20 7 79 law v10) v11 = true ∧
  same (Stripe.step 20 7 79 law v11) v12 = true
theorem hFine2Q20 : Fine2Q20 :=
  ⟨Pair54.Stripe.Q20.Fine2.initOK, Pair54.Stripe.Q20.Fine2.m1, Pair54.Stripe.Q20.Fine2.m2, Pair54.Stripe.Q20.Fine2.m3, Pair54.Stripe.Q20.Fine2.m4, Pair54.Stripe.Q20.Fine2.m5, Pair54.Stripe.Q20.Fine2.m6, Pair54.Stripe.Q20.Fine2.m7, Pair54.Stripe.Q20.Fine2.m8, Pair54.Stripe.Q20.Fine2.m9, Pair54.Stripe.Q20.Fine2.m10, Pair54.Stripe.Q20.Fine2.m11, Pair54.Stripe.Q20.Fine2.m12⟩
open Pair54.Stripe.Q20.Fine1 in
def Fine1Q20 : Prop :=
  same (cells 20 7 fun a b _ => atH base a b 0) v0 = true ∧
  same (Stripe.step 20 7 79 law v0) v1 = true ∧
  same (Stripe.step 20 7 79 law v1) v2 = true ∧
  same (Stripe.step 20 7 79 law v2) v3 = true ∧
  same (Stripe.step 20 7 79 law v3) v4 = true ∧
  same (Stripe.step 20 7 79 law v4) v5 = true ∧
  same (Stripe.step 20 7 79 law v5) v6 = true ∧
  same (Stripe.step 20 7 79 law v6) v7 = true ∧
  same (Stripe.step 20 7 79 law v7) v8 = true ∧
  same (Stripe.step 20 7 79 law v8) v9 = true ∧
  same (Stripe.step 20 7 79 law v9) v10 = true ∧
  same (Stripe.step 20 7 79 law v10) v11 = true ∧
  same (Stripe.step 20 7 79 law v11) v12 = true
theorem hFine1Q20 : Fine1Q20 :=
  ⟨Pair54.Stripe.Q20.Fine1.initOK, Pair54.Stripe.Q20.Fine1.m1, Pair54.Stripe.Q20.Fine1.m2, Pair54.Stripe.Q20.Fine1.m3, Pair54.Stripe.Q20.Fine1.m4, Pair54.Stripe.Q20.Fine1.m5, Pair54.Stripe.Q20.Fine1.m6, Pair54.Stripe.Q20.Fine1.m7, Pair54.Stripe.Q20.Fine1.m8, Pair54.Stripe.Q20.Fine1.m9, Pair54.Stripe.Q20.Fine1.m10, Pair54.Stripe.Q20.Fine1.m11, Pair54.Stripe.Q20.Fine1.m12⟩
open Pair54.Stripe.Q20.Fine0 in
def Fine0Q20 : Prop :=
  same (cells 20 7 fun a b _ => atH base a b 0) v0 = true ∧
  same (Stripe.step 20 7 79 law v0) v1 = true ∧
  same (Stripe.step 20 7 79 law v1) v2 = true ∧
  same (Stripe.step 20 7 79 law v2) v3 = true ∧
  same (Stripe.step 20 7 79 law v3) v4 = true ∧
  same (Stripe.step 20 7 79 law v4) v5 = true ∧
  same (Stripe.step 20 7 79 law v5) v6 = true ∧
  same (Stripe.step 20 7 79 law v6) v7 = true ∧
  same (Stripe.step 20 7 79 law v7) v8 = true ∧
  same (Stripe.step 20 7 79 law v8) v9 = true ∧
  same (Stripe.step 20 7 79 law v9) v10 = true ∧
  same (Stripe.step 20 7 79 law v10) v11 = true ∧
  same (Stripe.step 20 7 79 law v11) v12 = true
theorem hFine0Q20 : Fine0Q20 :=
  ⟨Pair54.Stripe.Q20.Fine0.initOK, Pair54.Stripe.Q20.Fine0.m1, Pair54.Stripe.Q20.Fine0.m2, Pair54.Stripe.Q20.Fine0.m3, Pair54.Stripe.Q20.Fine0.m4, Pair54.Stripe.Q20.Fine0.m5, Pair54.Stripe.Q20.Fine0.m6, Pair54.Stripe.Q20.Fine0.m7, Pair54.Stripe.Q20.Fine0.m8, Pair54.Stripe.Q20.Fine0.m9, Pair54.Stripe.Q20.Fine0.m10, Pair54.Stripe.Q20.Fine0.m11, Pair54.Stripe.Q20.Fine0.m12⟩
open Pair54.Stripe.Q20.Fork0 in
def Fork0Q20 : Prop :=
  same (cells 20 5 fun a b _ => atH base a b 0) v0 = true ∧
  same (Stripe.step 20 5 28 law v0) v1 = true ∧
  same (Stripe.step 20 5 28 law v1) v2 = true ∧
  same (Stripe.step 20 5 28 law v2) v3 = true ∧
  same (Stripe.step 20 5 28 law v3) v4 = true ∧
  same (Stripe.step 20 5 28 law v4) v5 = true ∧
  same (Stripe.step 20 5 28 law v5) v6 = true ∧
  same (Stripe.step 20 5 28 law v6) v7 = true ∧
  same (Stripe.step 20 5 28 law v7) v8 = true ∧
  same (Stripe.step 20 5 28 law v8) v9 = true ∧
  same (Stripe.step 20 5 28 law v9) v10 = true ∧
  same (Stripe.step 20 5 28 law v10) v11 = true
theorem hFork0Q20 : Fork0Q20 :=
  ⟨Pair54.Stripe.Q20.Fork0.initOK, Pair54.Stripe.Q20.Fork0.m1, Pair54.Stripe.Q20.Fork0.m2, Pair54.Stripe.Q20.Fork0.m3, Pair54.Stripe.Q20.Fork0.m4, Pair54.Stripe.Q20.Fork0.m5, Pair54.Stripe.Q20.Fork0.m6, Pair54.Stripe.Q20.Fork0.m7, Pair54.Stripe.Q20.Fork0.m8, Pair54.Stripe.Q20.Fork0.m9, Pair54.Stripe.Q20.Fork0.m10, Pair54.Stripe.Q20.Fork0.m11⟩
open Pair54.Stripe.Q20.Fork2 in
def Fork2Q20 : Prop :=
  same (cells 20 5 fun a b _ => atH base a b 0) v0 = true ∧
  same (Stripe.step 20 5 28 law v0) v1 = true ∧
  same (Stripe.step 20 5 28 law v1) v2 = true ∧
  same (Stripe.step 20 5 28 law v2) v3 = true ∧
  same (Stripe.step 20 5 28 law v3) v4 = true ∧
  same (Stripe.step 20 5 28 law v4) v5 = true ∧
  same (Stripe.step 20 5 28 law v5) v6 = true ∧
  same (Stripe.step 20 5 28 law v6) v7 = true ∧
  same (Stripe.step 20 5 28 law v7) v8 = true ∧
  same (Stripe.step 20 5 28 law v8) v9 = true ∧
  same (Stripe.step 20 5 28 law v9) v10 = true ∧
  same (Stripe.step 20 5 28 law v10) v11 = true
theorem hFork2Q20 : Fork2Q20 :=
  ⟨Pair54.Stripe.Q20.Fork2.initOK, Pair54.Stripe.Q20.Fork2.m1, Pair54.Stripe.Q20.Fork2.m2, Pair54.Stripe.Q20.Fork2.m3, Pair54.Stripe.Q20.Fork2.m4, Pair54.Stripe.Q20.Fork2.m5, Pair54.Stripe.Q20.Fork2.m6, Pair54.Stripe.Q20.Fork2.m7, Pair54.Stripe.Q20.Fork2.m8, Pair54.Stripe.Q20.Fork2.m9, Pair54.Stripe.Q20.Fork2.m10, Pair54.Stripe.Q20.Fork2.m11⟩
open Pair54.Stripe.Q20 in
def Route2Q20 : Prop :=
  verifyFine Fine2.val2 2 (source7 2 20).bins = true ∧
  verifyFine Fine0.val2 0 (source7 2 20).bins = true ∧
  verifyFine Fine1.val2 1 (source7 2 20).bins = true ∧
  verifyFork Fork0.val2 Fork2.val2 [0,1,2,2,3,4,1,5,6,7,0,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24] (source7 2 20).fork = true ∧
  equalCells R2U64bill (source7 2 20).next2 = true ∧
  equalCells R3U64bill (source7 2 20).next3 = true
theorem hRoute2Q20 : Route2Q20 :=
  ⟨Pair54.Stripe.Q20.point22, Pair54.Stripe.Q20.point20, Pair54.Stripe.Q20.point21, Pair54.Stripe.Q20.fork2, Pair54.Stripe.Q20.R2U64loss, Pair54.Stripe.Q20.R3U64loss⟩
open Pair54.Stripe.Q20 in
def Route1Q20 : Prop :=
  verifyFine Fine2.val1 2 (source7 1 20).bins = true ∧
  verifyFine Fine0.val1 0 (source7 1 20).bins = true ∧
  verifyFine Fine1.val1 1 (source7 1 20).bins = true ∧
  verifyFork Fork0.val1 Fork2.val1 [0,1,2,3,1,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26] (source7 1 20).fork = true ∧
  equalCells R2U32bill (source7 1 20).next2 = true ∧
  equalCells R3U32bill (source7 1 20).next3 = true
theorem hRoute1Q20 : Route1Q20 :=
  ⟨Pair54.Stripe.Q20.point12, Pair54.Stripe.Q20.point10, Pair54.Stripe.Q20.point11, Pair54.Stripe.Q20.fork1, Pair54.Stripe.Q20.R2U32loss, Pair54.Stripe.Q20.R3U32loss⟩
open Pair54.Stripe.Q20 in
def Route0Q20 : Prop :=
  verifyFine Fine2.val0 2 (source7 0 20).bins = true ∧
  verifyFine Fine0.val0 0 (source7 0 20).bins = true ∧
  verifyFine Fine1.val0 1 (source7 0 20).bins = true ∧
  verifyFork Fork0.val0 Fork2.val0 [0,1,2,3,4,5,6,0,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26] (source7 0 20).fork = true ∧
  equalCells R2U16bill (source7 0 20).next2 = true ∧
  equalCells R3U16bill (source7 0 20).next3 = true
theorem hRoute0Q20 : Route0Q20 :=
  ⟨Pair54.Stripe.Q20.point02, Pair54.Stripe.Q20.point00, Pair54.Stripe.Q20.point01, Pair54.Stripe.Q20.fork0, Pair54.Stripe.Q20.R2U16loss, Pair54.Stripe.Q20.R3U16loss⟩
open PDW.A91R21 in
def Middle21 : Prop :=
  PWS.ChkL 21 S12 S11 P11 ∧
  PWS.ChkL 21 S11 S10 P10 ∧
  PWS.ChkL 21 S10 S9 P9 ∧
  PWS.ChkL 21 S9 S8 P8 ∧
  PWS.ChkL 21 S8 S7 P7 ∧
  PWS.ChkL 21 S7 S6 P6 ∧
  PWS.ChkL 21 S6 S5 P5 ∧
  PWS.ChkL 21 S5 S4 P4 ∧
  PWS.ChkL 21 S4 S3 P3 ∧
  PWS.ChkL 21 S3 S2 P2 ∧
  PWS.ChkL 21 S2 S1 P1 ∧
  PWS.ChkL 21 S1 S0 P0
theorem hMiddle21 : Middle21 :=
  ⟨PDW.A91R21.chk11, PDW.A91R21.chk10, PDW.A91R21.chk9, PDW.A91R21.chk8, PDW.A91R21.chk7, PDW.A91R21.chk6, PDW.A91R21.chk5, PDW.A91R21.chk4, PDW.A91R21.chk3, PDW.A91R21.chk2, PDW.A91R21.chk1, PDW.A91R21.chk0⟩
theorem stateWide21 : StOk 21 PDW.A91R21.S0 Pair54.Wide.Lcr Pair54.Wide.Test21.c := by
  refine ⟨Pair54.Wide.Test21.hA, Pair54.Wide.Test21.hbW, Pair54.Wide.Test21.hbG, Pair54.Wide.Test21.hbX, Pair54.Wide.Test21.hbO, Pair54.Wide.Test21.hbH, Pair54.Wide.Test21.hbD, Pair54.Wide.Test21.hF1, Pair54.Wide.Test21.hF2, Pair54.Wide.Test21.hS1, Pair54.Wide.Test21.hS2, ?_, Pair54.Wide.Test21.hT, Pair54.Wide.Test21.hO, Pair54.Wide.Test21.hM, Pair54.Wide.Test21.hH, Pair54.Wide.Test21.hD, Pair54.Wide.Test21.hU⟩
  exact fun s hs => if h0 : s < 11 then ⟨0, 11, by omega, by omega, Pair54.Wide.Test21.hd0⟩ else if h11 : s < 16 then ⟨11, 5, by omega, by omega, Pair54.Wide.Test21.hd11⟩ else if h16 : s < 21 then ⟨16, 5, by omega, by omega, Pair54.Wide.Test21.hd16⟩ else ⟨21, 1, by omega, by omega, Pair54.Wide.Test21.hd21⟩
theorem stateSplit21 : StOk 21 PDW.A91R21.S0 Pair54.Split.Lcr Pair54.Split.Test21.c := by
  refine ⟨Pair54.Split.Test21.hA, Pair54.Split.Test21.hbW, Pair54.Split.Test21.hbG, Pair54.Split.Test21.hbX, Pair54.Split.Test21.hbO, Pair54.Split.Test21.hbH, Pair54.Split.Test21.hbD, Pair54.Split.Test21.hF1, Pair54.Split.Test21.hF2, Pair54.Split.Test21.hS1, Pair54.Split.Test21.hS2, ?_, Pair54.Split.Test21.hT, Pair54.Split.Test21.hO, Pair54.Split.Test21.hM, Pair54.Split.Test21.hH, Pair54.Split.Test21.hD, Pair54.Split.Test21.hU⟩
  exact fun s hs => if h0 : s < 11 then ⟨0, 11, by omega, by omega, Pair54.Split.Test21.hd0⟩ else if h11 : s < 16 then ⟨11, 5, by omega, by omega, Pair54.Split.Test21.hd11⟩ else if h16 : s < 21 then ⟨16, 5, by omega, by omega, Pair54.Split.Test21.hd16⟩ else ⟨21, 1, by omega, by omega, Pair54.Split.Test21.hd21⟩
open Pair54.Split Pair54.Split.Test21 in
def Dominates21 : Prop :=
  raises Pair54.Split.Kh0 Pair54.Split.Test21.raised0 = true ∧
  raises Pair54.Split.Kh1 Pair54.Split.Test21.raised1 = true ∧
  raises Pair54.Split.Kh2 Pair54.Split.Test21.raised2 = true ∧
  raises Pair54.Split.Kh3 Pair54.Split.Test21.raised3 = true ∧
  raises Pair54.Split.Kh4 Pair54.Split.Test21.raised4 = true
theorem hDominates21 : Dominates21 :=
  ⟨Pair54.Split.Test21.up0, Pair54.Split.Test21.up1, Pair54.Split.Test21.up2, Pair54.Split.Test21.up3, Pair54.Split.Test21.up4⟩
def Raw21 : Prop :=
  P512K.StOk 21 PDW.A91R21.S0 Pair54.Wide.Lcr Pair54.Wide.Test21.c ∧
  P512K.StOk 21 PDW.A91R21.S0 Pair54.Split.Lcr Pair54.Split.Test21.c ∧
  bd2 (2 ^ 112) PDW.A91R21.S0.E = true ∧
  ckV 21 PDW.A91R21.S0 Pair54.Wide.L0r = true ∧
  ckV 21 PDW.A91R21.S0 Pair54.Split.Test21.L0r = true ∧
  run2 21 8 PDW.A91R21.S0 Pair54.Split.Test21.L0r Pair54.Split.Test21.c.o [(1, Pair54.Groups.Lgr1, (source7 0 21).raw)] = true ∧
  run2 21 16 PDW.A91R21.S0 Pair54.Wide.L0r Pair54.Wide.Test21.c.o [(1, Pair54.Groups.Lgr1, (source7 1 21).raw)] = true ∧
  run2 21 16 PDW.A91R21.S0 Pair54.Wide.L0r Pair54.Wide.Test21.c.o [(2, Pair54.Wide.Lgr2, (source7 2 21).raw)] = true
theorem hRaw21 : Raw21 :=
  ⟨stateWide21, stateSplit21, Pair54.Wide.Test21.hE, Pair54.Wide.Test21.hV, Pair54.Split.Test21.hV, Pair54.Split.Test21.h16, Pair54.Wide.Test21.h32, Pair54.Wide.Test21.h64⟩
theorem edgeCut21 : termCut 21 PDW.A91R21.S12 = true := by decide +kernel
open Pair54.Stripe.Q21.Fine2 in
def Fine2Q21 : Prop :=
  same (cells 21 7 fun a b _ => atH base a b 0) v0 = true ∧
  same (Stripe.step 21 7 79 law v0) v1 = true ∧
  same (Stripe.step 21 7 79 law v1) v2 = true ∧
  same (Stripe.step 21 7 79 law v2) v3 = true ∧
  same (Stripe.step 21 7 79 law v3) v4 = true ∧
  same (Stripe.step 21 7 79 law v4) v5 = true ∧
  same (Stripe.step 21 7 79 law v5) v6 = true ∧
  same (Stripe.step 21 7 79 law v6) v7 = true ∧
  same (Stripe.step 21 7 79 law v7) v8 = true ∧
  same (Stripe.step 21 7 79 law v8) v9 = true ∧
  same (Stripe.step 21 7 79 law v9) v10 = true ∧
  same (Stripe.step 21 7 79 law v10) v11 = true ∧
  same (Stripe.step 21 7 79 law v11) v12 = true
theorem hFine2Q21 : Fine2Q21 :=
  ⟨Pair54.Stripe.Q21.Fine2.initOK, Pair54.Stripe.Q21.Fine2.m1, Pair54.Stripe.Q21.Fine2.m2, Pair54.Stripe.Q21.Fine2.m3, Pair54.Stripe.Q21.Fine2.m4, Pair54.Stripe.Q21.Fine2.m5, Pair54.Stripe.Q21.Fine2.m6, Pair54.Stripe.Q21.Fine2.m7, Pair54.Stripe.Q21.Fine2.m8, Pair54.Stripe.Q21.Fine2.m9, Pair54.Stripe.Q21.Fine2.m10, Pair54.Stripe.Q21.Fine2.m11, Pair54.Stripe.Q21.Fine2.m12⟩
open Pair54.Stripe.Q21.Fine1 in
def Fine1Q21 : Prop :=
  same (cells 21 7 fun a b _ => atH base a b 0) v0 = true ∧
  same (Stripe.step 21 7 79 law v0) v1 = true ∧
  same (Stripe.step 21 7 79 law v1) v2 = true ∧
  same (Stripe.step 21 7 79 law v2) v3 = true ∧
  same (Stripe.step 21 7 79 law v3) v4 = true ∧
  same (Stripe.step 21 7 79 law v4) v5 = true ∧
  same (Stripe.step 21 7 79 law v5) v6 = true ∧
  same (Stripe.step 21 7 79 law v6) v7 = true ∧
  same (Stripe.step 21 7 79 law v7) v8 = true ∧
  same (Stripe.step 21 7 79 law v8) v9 = true ∧
  same (Stripe.step 21 7 79 law v9) v10 = true ∧
  same (Stripe.step 21 7 79 law v10) v11 = true ∧
  same (Stripe.step 21 7 79 law v11) v12 = true
theorem hFine1Q21 : Fine1Q21 :=
  ⟨Pair54.Stripe.Q21.Fine1.initOK, Pair54.Stripe.Q21.Fine1.m1, Pair54.Stripe.Q21.Fine1.m2, Pair54.Stripe.Q21.Fine1.m3, Pair54.Stripe.Q21.Fine1.m4, Pair54.Stripe.Q21.Fine1.m5, Pair54.Stripe.Q21.Fine1.m6, Pair54.Stripe.Q21.Fine1.m7, Pair54.Stripe.Q21.Fine1.m8, Pair54.Stripe.Q21.Fine1.m9, Pair54.Stripe.Q21.Fine1.m10, Pair54.Stripe.Q21.Fine1.m11, Pair54.Stripe.Q21.Fine1.m12⟩
open Pair54.Stripe.Q21.Fine0 in
def Fine0Q21 : Prop :=
  same (cells 21 7 fun a b _ => atH base a b 0) v0 = true ∧
  same (Stripe.step 21 7 79 law v0) v1 = true ∧
  same (Stripe.step 21 7 79 law v1) v2 = true ∧
  same (Stripe.step 21 7 79 law v2) v3 = true ∧
  same (Stripe.step 21 7 79 law v3) v4 = true ∧
  same (Stripe.step 21 7 79 law v4) v5 = true ∧
  same (Stripe.step 21 7 79 law v5) v6 = true ∧
  same (Stripe.step 21 7 79 law v6) v7 = true ∧
  same (Stripe.step 21 7 79 law v7) v8 = true ∧
  same (Stripe.step 21 7 79 law v8) v9 = true ∧
  same (Stripe.step 21 7 79 law v9) v10 = true ∧
  same (Stripe.step 21 7 79 law v10) v11 = true ∧
  same (Stripe.step 21 7 79 law v11) v12 = true
theorem hFine0Q21 : Fine0Q21 :=
  ⟨Pair54.Stripe.Q21.Fine0.initOK, Pair54.Stripe.Q21.Fine0.m1, Pair54.Stripe.Q21.Fine0.m2, Pair54.Stripe.Q21.Fine0.m3, Pair54.Stripe.Q21.Fine0.m4, Pair54.Stripe.Q21.Fine0.m5, Pair54.Stripe.Q21.Fine0.m6, Pair54.Stripe.Q21.Fine0.m7, Pair54.Stripe.Q21.Fine0.m8, Pair54.Stripe.Q21.Fine0.m9, Pair54.Stripe.Q21.Fine0.m10, Pair54.Stripe.Q21.Fine0.m11, Pair54.Stripe.Q21.Fine0.m12⟩
open Pair54.Stripe.Q21.Fork0 in
def Fork0Q21 : Prop :=
  same (cells 21 5 fun a b _ => atH base a b 0) v0 = true ∧
  same (Stripe.step 21 5 28 law v0) v1 = true ∧
  same (Stripe.step 21 5 28 law v1) v2 = true ∧
  same (Stripe.step 21 5 28 law v2) v3 = true ∧
  same (Stripe.step 21 5 28 law v3) v4 = true ∧
  same (Stripe.step 21 5 28 law v4) v5 = true ∧
  same (Stripe.step 21 5 28 law v5) v6 = true ∧
  same (Stripe.step 21 5 28 law v6) v7 = true ∧
  same (Stripe.step 21 5 28 law v7) v8 = true ∧
  same (Stripe.step 21 5 28 law v8) v9 = true ∧
  same (Stripe.step 21 5 28 law v9) v10 = true ∧
  same (Stripe.step 21 5 28 law v10) v11 = true
theorem hFork0Q21 : Fork0Q21 :=
  ⟨Pair54.Stripe.Q21.Fork0.initOK, Pair54.Stripe.Q21.Fork0.m1, Pair54.Stripe.Q21.Fork0.m2, Pair54.Stripe.Q21.Fork0.m3, Pair54.Stripe.Q21.Fork0.m4, Pair54.Stripe.Q21.Fork0.m5, Pair54.Stripe.Q21.Fork0.m6, Pair54.Stripe.Q21.Fork0.m7, Pair54.Stripe.Q21.Fork0.m8, Pair54.Stripe.Q21.Fork0.m9, Pair54.Stripe.Q21.Fork0.m10, Pair54.Stripe.Q21.Fork0.m11⟩
open Pair54.Stripe.Q21.Fork2 in
def Fork2Q21 : Prop :=
  same (cells 21 5 fun a b _ => atH base a b 0) v0 = true ∧
  same (Stripe.step 21 5 28 law v0) v1 = true ∧
  same (Stripe.step 21 5 28 law v1) v2 = true ∧
  same (Stripe.step 21 5 28 law v2) v3 = true ∧
  same (Stripe.step 21 5 28 law v3) v4 = true ∧
  same (Stripe.step 21 5 28 law v4) v5 = true ∧
  same (Stripe.step 21 5 28 law v5) v6 = true ∧
  same (Stripe.step 21 5 28 law v6) v7 = true ∧
  same (Stripe.step 21 5 28 law v7) v8 = true ∧
  same (Stripe.step 21 5 28 law v8) v9 = true ∧
  same (Stripe.step 21 5 28 law v9) v10 = true ∧
  same (Stripe.step 21 5 28 law v10) v11 = true
theorem hFork2Q21 : Fork2Q21 :=
  ⟨Pair54.Stripe.Q21.Fork2.initOK, Pair54.Stripe.Q21.Fork2.m1, Pair54.Stripe.Q21.Fork2.m2, Pair54.Stripe.Q21.Fork2.m3, Pair54.Stripe.Q21.Fork2.m4, Pair54.Stripe.Q21.Fork2.m5, Pair54.Stripe.Q21.Fork2.m6, Pair54.Stripe.Q21.Fork2.m7, Pair54.Stripe.Q21.Fork2.m8, Pair54.Stripe.Q21.Fork2.m9, Pair54.Stripe.Q21.Fork2.m10, Pair54.Stripe.Q21.Fork2.m11⟩
open Pair54.Stripe.Q21 in
def Route2Q21 : Prop :=
  verifyFine Fine2.val2 2 (source7 2 21).bins = true ∧
  verifyFine Fine0.val2 0 (source7 2 21).bins = true ∧
  verifyFine Fine1.val2 1 (source7 2 21).bins = true ∧
  verifyFork Fork0.val2 Fork2.val2 [0,1,2,3,4,1,5,6,7,0,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25] (source7 2 21).fork = true ∧
  equalCells R2U64bill (source7 2 21).next2 = true ∧
  equalCells R3U64bill (source7 2 21).next3 = true
theorem hRoute2Q21 : Route2Q21 :=
  ⟨Pair54.Stripe.Q21.point22, Pair54.Stripe.Q21.point20, Pair54.Stripe.Q21.point21, Pair54.Stripe.Q21.fork2, Pair54.Stripe.Q21.R2U64loss, Pair54.Stripe.Q21.R3U64loss⟩
open Pair54.Stripe.Q21 in
def Route1Q21 : Prop :=
  verifyFine Fine2.val1 2 (source7 1 21).bins = true ∧
  verifyFine Fine0.val1 0 (source7 1 21).bins = true ∧
  verifyFine Fine1.val1 1 (source7 1 21).bins = true ∧
  verifyFork Fork0.val1 Fork2.val1 [0,1,2,3,1,4,5,6,0,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25] (source7 1 21).fork = true ∧
  equalCells R2U32bill (source7 1 21).next2 = true ∧
  equalCells R3U32bill (source7 1 21).next3 = true
theorem hRoute1Q21 : Route1Q21 :=
  ⟨Pair54.Stripe.Q21.point12, Pair54.Stripe.Q21.point10, Pair54.Stripe.Q21.point11, Pair54.Stripe.Q21.fork1, Pair54.Stripe.Q21.R2U32loss, Pair54.Stripe.Q21.R3U32loss⟩
open Pair54.Stripe.Q21 in
def Route0Q21 : Prop :=
  verifyFine Fine2.val0 2 (source7 0 21).bins = true ∧
  verifyFine Fine0.val0 0 (source7 0 21).bins = true ∧
  verifyFine Fine1.val0 1 (source7 0 21).bins = true ∧
  verifyFork Fork0.val0 Fork2.val0 [0,1,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26] (source7 0 21).fork = true ∧
  equalCells R2U16bill (source7 0 21).next2 = true ∧
  equalCells R3U16bill (source7 0 21).next3 = true
theorem hRoute0Q21 : Route0Q21 :=
  ⟨Pair54.Stripe.Q21.point02, Pair54.Stripe.Q21.point00, Pair54.Stripe.Q21.point01, Pair54.Stripe.Q21.fork0, Pair54.Stripe.Q21.R2U16loss, Pair54.Stripe.Q21.R3U16loss⟩
def TwentyOneEvidence : Prop :=
  termCut 19 PDW.A91R19.S12 = true ∧
  Middle19 ∧
  Dominates19 ∧
  Raw19 ∧
  Fine2Q19 ∧
  Fine1Q19 ∧
  Fine0Q19 ∧
  Fork0Q19 ∧
  Fork2Q19 ∧
  Route2Q19 ∧
  Route1Q19 ∧
  Route0Q19 ∧
  termCut 20 PDW.A91R20.S12 = true ∧
  Middle20 ∧
  Dominates20 ∧
  Raw20 ∧
  Fine2Q20 ∧
  Fine1Q20 ∧
  Fine0Q20 ∧
  Fork0Q20 ∧
  Fork2Q20 ∧
  Route2Q20 ∧
  Route1Q20 ∧
  Route0Q20 ∧
  termCut 21 PDW.A91R21.S12 = true ∧
  Middle21 ∧
  Dominates21 ∧
  Raw21 ∧
  Fine2Q21 ∧
  Fine1Q21 ∧
  Fine0Q21 ∧
  Fork0Q21 ∧
  Fork2Q21 ∧
  Route2Q21 ∧
  Route1Q21 ∧
  Route0Q21
theorem hTwentyOneEvidence : TwentyOneEvidence :=
  ⟨edgeCut19, hMiddle19, hDominates19, hRaw19, hFine2Q19, hFine1Q19, hFine0Q19, hFork0Q19, hFork2Q19, hRoute2Q19, hRoute1Q19, hRoute0Q19, edgeCut20, hMiddle20, hDominates20, hRaw20, hFine2Q20, hFine1Q20, hFine0Q20, hFork0Q20, hFork2Q20, hRoute2Q20, hRoute1Q20, hRoute0Q20, edgeCut21, hMiddle21, hDominates21, hRaw21, hFine2Q21, hFine1Q21, hFine0Q21, hFork0Q21, hFork2Q21, hRoute2Q21, hRoute1Q21, hRoute0Q21⟩
theorem windowTwentyOne : TwentyOneEvidence ∧
  Prices7 ∧ AllBills7 ∧ Unchanged7 := ⟨hTwentyOneEvidence, priced8⟩
end Pair54.Window
