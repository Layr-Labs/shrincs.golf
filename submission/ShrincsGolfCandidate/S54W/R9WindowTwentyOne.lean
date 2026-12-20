-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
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
end Pair54.Window
