-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.S2795.PairKRb
import ShrincsGolfCandidate.S54W.Basis8
import ShrincsGolfCandidate.S54W.R9Trial7
import ShrincsGolfCandidate.S54W.R9LowerQ14
import ShrincsGolfCandidate.S54W.R9Check7
import ShrincsGolfCandidate.S54W.R9Cut16
import ShrincsGolfCandidate.S54W.R9Cut32
import ShrincsGolfCandidate.S54W.Q28e
import ShrincsGolfCandidate.S54W.R9Tight7
import ShrincsGolfCandidate.S54W.R8M28c0
import ShrincsGolfCandidate.S54W.R8M28c1
import ShrincsGolfCandidate.S54W.R8M28c2
import ShrincsGolfCandidate.S54W.R8M28c3
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 1000000
namespace Pair54.Window
open P512K
open PDW.A91R2 in
def Middle2 : Prop :=
  PWS.ChkL 2 S12 S11 P11 ∧
  PWS.ChkL 2 S11 S10 P10 ∧
  PWS.ChkL 2 S10 S9 P9 ∧
  PWS.ChkL 2 S9 S8 P8 ∧
  PWS.ChkL 2 S8 S7 P7 ∧
  PWS.ChkL 2 S7 S6 P6 ∧
  PWS.ChkL 2 S6 S5 P5 ∧
  PWS.ChkL 2 S5 S4 P4 ∧
  PWS.ChkL 2 S4 S3 P3 ∧
  PWS.ChkL 2 S3 S2 P2 ∧
  PWS.ChkL 2 S2 S1 P1 ∧
  PWS.ChkL 2 S1 S0 P0
theorem hMiddle2 : Middle2 :=
  ⟨PDW.A91R2.chk11, PDW.A91R2.chk10, PDW.A91R2.chk9, PDW.A91R2.chk8, PDW.A91R2.chk7, PDW.A91R2.chk6, PDW.A91R2.chk5, PDW.A91R2.chk4, PDW.A91R2.chk3, PDW.A91R2.chk2, PDW.A91R2.chk1, PDW.A91R2.chk0⟩
theorem stateWide2 : StOk 2 PDW.A91R2.S0 Pair54.Wide.Lcr Pair54.Wide.Test2.c := by
  refine ⟨Pair54.Wide.Test2.hA, Pair54.Wide.Test2.hbW, Pair54.Wide.Test2.hbG, Pair54.Wide.Test2.hbX, Pair54.Wide.Test2.hbO, Pair54.Wide.Test2.hbH, Pair54.Wide.Test2.hbD, Pair54.Wide.Test2.hF1, Pair54.Wide.Test2.hF2, Pair54.Wide.Test2.hS1, Pair54.Wide.Test2.hS2, ?_, Pair54.Wide.Test2.hT, Pair54.Wide.Test2.hO, Pair54.Wide.Test2.hM, Pair54.Wide.Test2.hH, Pair54.Wide.Test2.hD, Pair54.Wide.Test2.hU⟩
  exact fun s hs => ⟨0, 3, by omega, by omega, Pair54.Wide.Test2.hd0⟩
theorem stateSplit2 : StOk 2 PDW.A91R2.S0 Pair54.Split.Lcr Pair54.Split.Test2.c := by
  refine ⟨Pair54.Split.Test2.hA, Pair54.Split.Test2.hbW, Pair54.Split.Test2.hbG, Pair54.Split.Test2.hbX, Pair54.Split.Test2.hbO, Pair54.Split.Test2.hbH, Pair54.Split.Test2.hbD, Pair54.Split.Test2.hF1, Pair54.Split.Test2.hF2, Pair54.Split.Test2.hS1, Pair54.Split.Test2.hS2, ?_, Pair54.Split.Test2.hT, Pair54.Split.Test2.hO, Pair54.Split.Test2.hM, Pair54.Split.Test2.hH, Pair54.Split.Test2.hD, Pair54.Split.Test2.hU⟩
  exact fun s hs => ⟨0, 3, by omega, by omega, Pair54.Split.Test2.hd0⟩
open Pair54.Split Pair54.Split.Test2 in
def Dominates2 : Prop :=
  raises Pair54.Split.Kh0 Pair54.Split.Test2.raised0 = true ∧
  raises Pair54.Split.Kh1 Pair54.Split.Test2.raised1 = true ∧
  raises Pair54.Split.Kh2 Pair54.Split.Test2.raised2 = true ∧
  raises Pair54.Split.Kh3 Pair54.Split.Test2.raised3 = true ∧
  raises Pair54.Split.Kh4 Pair54.Split.Test2.raised4 = true
theorem hDominates2 : Dominates2 :=
  ⟨Pair54.Split.Test2.up0, Pair54.Split.Test2.up1, Pair54.Split.Test2.up2, Pair54.Split.Test2.up3, Pair54.Split.Test2.up4⟩
def Raw2 : Prop :=
  P512K.StOk 2 PDW.A91R2.S0 Pair54.Wide.Lcr Pair54.Wide.Test2.c ∧
  P512K.StOk 2 PDW.A91R2.S0 Pair54.Split.Lcr Pair54.Split.Test2.c ∧
  bd2 (2 ^ 112) PDW.A91R2.S0.E = true ∧
  ckV 2 PDW.A91R2.S0 Pair54.Wide.L0r = true ∧
  ckV 2 PDW.A91R2.S0 Pair54.Split.Test2.L0r = true ∧
  run2 2 8 PDW.A91R2.S0 Pair54.Split.Test2.L0r Pair54.Split.Test2.c.o [(1, Pair54.Groups.Lgr1, (source5 0 2).raw)] = true ∧
  run2 2 16 PDW.A91R2.S0 Pair54.Wide.L0r Pair54.Wide.Test2.c.o [(1, Pair54.Groups.Lgr1, (source5 1 2).raw)] = true ∧
  run2 2 16 PDW.A91R2.S0 Pair54.Wide.L0r Pair54.Wide.Test2.c.o [(2, Pair54.Wide.Lgr2, (source5 2 2).raw)] = true
theorem hRaw2 : Raw2 :=
  ⟨stateWide2, stateSplit2, Pair54.Wide.Test2.hE, Pair54.Wide.Test2.hV, Pair54.Split.Test2.hV, Pair54.Split.Test2.h16, Pair54.Wide.Test2.h32, Pair54.Wide.Test2.h64⟩
open PDW.A91R14 in
def Middle14 : Prop :=
  PWS.ChkL 14 S12 S11 P11 ∧
  PWS.ChkL 14 S11 S10 P10 ∧
  PWS.ChkL 14 S10 S9 P9 ∧
  PWS.ChkL 14 S9 S8 P8 ∧
  PWS.ChkL 14 S8 S7 P7 ∧
  PWS.ChkL 14 S7 S6 P6 ∧
  PWS.ChkL 14 S6 S5 P5 ∧
  PWS.ChkL 14 S5 S4 P4 ∧
  PWS.ChkL 14 S4 S3 P3 ∧
  PWS.ChkL 14 S3 S2 P2 ∧
  PWS.ChkL 14 S2 S1 P1 ∧
  PWS.ChkL 14 S1 S0 P0
theorem hMiddle14 : Middle14 :=
  ⟨PDW.A91R14.chk11, PDW.A91R14.chk10, PDW.A91R14.chk9, PDW.A91R14.chk8, PDW.A91R14.chk7, PDW.A91R14.chk6, PDW.A91R14.chk5, PDW.A91R14.chk4, PDW.A91R14.chk3, PDW.A91R14.chk2, PDW.A91R14.chk1, PDW.A91R14.chk0⟩
theorem stateWide14 : StOk 14 PDW.A91R14.S0 Pair54.Wide.Lcr Pair54.Wide.Test14.c := by
  refine ⟨Pair54.Wide.Test14.hA, Pair54.Wide.Test14.hbW, Pair54.Wide.Test14.hbG, Pair54.Wide.Test14.hbX, Pair54.Wide.Test14.hbO, Pair54.Wide.Test14.hbH, Pair54.Wide.Test14.hbD, Pair54.Wide.Test14.hF1, Pair54.Wide.Test14.hF2, Pair54.Wide.Test14.hS1, Pair54.Wide.Test14.hS2, ?_, Pair54.Wide.Test14.hT, Pair54.Wide.Test14.hO, Pair54.Wide.Test14.hM, Pair54.Wide.Test14.hH, Pair54.Wide.Test14.hD, Pair54.Wide.Test14.hU⟩
  exact fun s hs => ⟨0, 15, by omega, by omega, Pair54.Wide.Test14.hd0⟩
theorem stateSplit14 : StOk 14 PDW.A91R14.S0 Pair54.Split.Lcr Pair54.Split.Test14.c := by
  refine ⟨Pair54.Split.Test14.hA, Pair54.Split.Test14.hbW, Pair54.Split.Test14.hbG, Pair54.Split.Test14.hbX, Pair54.Split.Test14.hbO, Pair54.Split.Test14.hbH, Pair54.Split.Test14.hbD, Pair54.Split.Test14.hF1, Pair54.Split.Test14.hF2, Pair54.Split.Test14.hS1, Pair54.Split.Test14.hS2, ?_, Pair54.Split.Test14.hT, Pair54.Split.Test14.hO, Pair54.Split.Test14.hM, Pair54.Split.Test14.hH, Pair54.Split.Test14.hD, Pair54.Split.Test14.hU⟩
  exact fun s hs => ⟨0, 15, by omega, by omega, Pair54.Split.Test14.hd0⟩
open Pair54.Split Pair54.Split.Test14 in
def Dominates14 : Prop :=
  raises Pair54.Split.Kh0 Pair54.Split.Test14.raised0 = true ∧
  raises Pair54.Split.Kh1 Pair54.Split.Test14.raised1 = true ∧
  raises Pair54.Split.Kh2 Pair54.Split.Test14.raised2 = true ∧
  raises Pair54.Split.Kh3 Pair54.Split.Test14.raised3 = true ∧
  raises Pair54.Split.Kh4 Pair54.Split.Test14.raised4 = true
theorem hDominates14 : Dominates14 :=
  ⟨Pair54.Split.Test14.up0, Pair54.Split.Test14.up1, Pair54.Split.Test14.up2, Pair54.Split.Test14.up3, Pair54.Split.Test14.up4⟩
def Raw14 : Prop :=
  P512K.StOk 14 PDW.A91R14.S0 Pair54.Wide.Lcr Pair54.Wide.Test14.c ∧
  P512K.StOk 14 PDW.A91R14.S0 Pair54.Split.Lcr Pair54.Split.Test14.c ∧
  bd2 (2 ^ 112) PDW.A91R14.S0.E = true ∧
  ckV 14 PDW.A91R14.S0 Pair54.Wide.L0r = true ∧
  ckV 14 PDW.A91R14.S0 Pair54.Split.Test14.L0r = true ∧
  run2 14 8 PDW.A91R14.S0 Pair54.Split.Test14.L0r Pair54.Split.Test14.c.o [(1, Pair54.Groups.Lgr1, (source5 0 14).raw)] = true ∧
  run2 14 16 PDW.A91R14.S0 Pair54.Wide.L0r Pair54.Wide.Test14.c.o [(1, Pair54.Groups.Lgr1, (source5 1 14).raw)] = true ∧
  run2 14 16 PDW.A91R14.S0 Pair54.Wide.L0r Pair54.Wide.Test14.c.o [(2, Pair54.Wide.Lgr2, (source5 2 14).raw)] = true
theorem hRaw14 : Raw14 :=
  ⟨stateWide14, stateSplit14, Pair54.Wide.Test14.hE, Pair54.Wide.Test14.hV, Pair54.Split.Test14.hV, Pair54.Split.Test14.h16, Pair54.Wide.Test14.h32, Pair54.Wide.Test14.h64⟩
open PDW.A91R28 in
def Middle28 : Prop :=
  PWS.ChkL 28 S12 S11 P11 ∧
  PWS.ChkL 28 S11 S10 P10 ∧
  PWS.ChkL 28 S10 S9 P9 ∧
  PWS.ChkL 28 S9 S8 P8 ∧
  PWS.ChkL 28 S8 S7 P7 ∧
  PWS.ChkL 28 S7 S6 P6 ∧
  PWS.ChkL 28 S6 S5 P5 ∧
  PWS.ChkL 28 S5 S4 P4 ∧
  PWS.ChkL 28 S4 S3 P3 ∧
  PWS.ChkL 28 S3 S2 P2 ∧
  PWS.ChkL 28 S2 S1 P1 ∧
  PWS.ChkL 28 S1 S0 P0
theorem hMiddle28 : Middle28 :=
  ⟨PDW.A91R28.chk11, PDW.A91R28.chk10, PDW.A91R28.chk9, PDW.A91R28.chk8, PDW.A91R28.chk7, PDW.A91R28.chk6, PDW.A91R28.chk5, PDW.A91R28.chk4, PDW.A91R28.chk3, PDW.A91R28.chk2, PDW.A91R28.chk1, PDW.A91R28.chk0⟩
theorem stateWide28 : StOk 28 PDW.A91R28.S0 Pair54.Wide.Lcr Pair54.Wide.Test28.c := by
  refine ⟨Pair54.Wide.Test28.hA, Pair54.Wide.Test28.hbW, Pair54.Wide.Test28.hbG, Pair54.Wide.Test28.hbX, Pair54.Wide.Test28.hbO, Pair54.Wide.Test28.hbH, Pair54.Wide.Test28.hbD, Pair54.Wide.Test28.hF1, Pair54.Wide.Test28.hF2, Pair54.Wide.Test28.hS1, Pair54.Wide.Test28.hS2, ?_, Pair54.Wide.Test28.hT, Pair54.Wide.Test28.hO, Pair54.Wide.Test28.hM, Pair54.Wide.Test28.hH, Pair54.Wide.Test28.hD, Pair54.Wide.Test28.hU⟩
  exact fun s hs => if h0 : s < 11 then ⟨0, 11, by omega, by omega, Pair54.Wide.Test28.hd0⟩ else if h11 : s < 16 then ⟨11, 5, by omega, by omega, Pair54.Wide.Test28.hd11⟩ else if h16 : s < 21 then ⟨16, 5, by omega, by omega, Pair54.Wide.Test28.hd16⟩ else ⟨21, 8, by omega, by omega, Pair54.Wide.Test28.hd21⟩
theorem stateSplit28 : StOk 28 PDW.A91R28.S0 Pair54.Split.Lcr Pair54.Split.Test28.c := by
  refine ⟨Pair54.Split.Test28.hA, Pair54.Split.Test28.hbW, Pair54.Split.Test28.hbG, Pair54.Split.Test28.hbX, Pair54.Split.Test28.hbO, Pair54.Split.Test28.hbH, Pair54.Split.Test28.hbD, Pair54.Split.Test28.hF1, Pair54.Split.Test28.hF2, Pair54.Split.Test28.hS1, Pair54.Split.Test28.hS2, ?_, Pair54.Split.Test28.hT, Pair54.Split.Test28.hO, Pair54.Split.Test28.hM, Pair54.Split.Test28.hH, Pair54.Split.Test28.hD, Pair54.Split.Test28.hU⟩
  exact fun s hs => if h0 : s < 11 then ⟨0, 11, by omega, by omega, Pair54.Split.Test28.hd0⟩ else if h11 : s < 16 then ⟨11, 5, by omega, by omega, Pair54.Split.Test28.hd11⟩ else if h16 : s < 21 then ⟨16, 5, by omega, by omega, Pair54.Split.Test28.hd16⟩ else ⟨21, 8, by omega, by omega, Pair54.Split.Test28.hd21⟩
open Pair54.Split in
def Dominates28 : Prop :=
  raises Pair54.Split.Kh0 Pair54.Split.raised0 = true ∧
  raises Pair54.Split.Kh1 Pair54.Split.raised1 = true ∧
  raises Pair54.Split.Kh2 Pair54.Split.raised2 = true ∧
  raises Pair54.Split.Kh3 Pair54.Split.raised3 = true ∧
  raises Pair54.Split.Kh4 Pair54.Split.raised4 = true
theorem hDominates28 : Dominates28 :=
  ⟨Pair54.Split.up0, Pair54.Split.up1, Pair54.Split.up2, Pair54.Split.up3, Pair54.Split.up4⟩
def Raw28 : Prop :=
  P512K.StOk 28 PDW.A91R28.S0 Pair54.Wide.Lcr Pair54.Wide.Test28.c ∧
  P512K.StOk 28 PDW.A91R28.S0 Pair54.Split.Lcr Pair54.Split.Test28.c ∧
  bd2 (2 ^ 112) PDW.A91R28.S0.E = true ∧
  ckV 28 PDW.A91R28.S0 Pair54.Wide.L0r = true ∧
  ckV 28 PDW.A91R28.S0 Pair54.Split.L0r = true ∧
  run2 28 8 PDW.A91R28.S0 Pair54.Split.L0r Pair54.Split.Test28.c.o [(1, Pair54.Groups.Lgr1, (source5 0 28).raw)] = true ∧
  run2 28 16 PDW.A91R28.S0 Pair54.Wide.L0r Pair54.Wide.Test28.c.o [(1, Pair54.Groups.Lgr1, (source5 1 28).raw)] = true ∧
  run2 28 16 PDW.A91R28.S0 Pair54.Wide.L0r Pair54.Wide.Test28.c.o [(2, Pair54.Wide.Lgr2, (source5 2 28).raw)] = true
theorem hRaw28 : Raw28 :=
  ⟨stateWide28, stateSplit28, Pair54.Wide.Test28.hE, Pair54.Wide.Test28.hV, Pair54.Split.hV, Pair54.Split.Test28.h16, Pair54.Wide.Test28.h32, Pair54.Wide.Test28.h64⟩
end Pair54.Window
