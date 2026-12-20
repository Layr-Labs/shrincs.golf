-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
import ShrincsGolfCandidate.S54W.R9EdgeCut
import ShrincsGolfCandidate.S54W.R8Fast1
import ShrincsGolfCandidate.S54W.Score7
import ShrincsGolfCandidate.S54W.R8Fast14
import ShrincsGolfCandidate.S54W.R8Fast28
import ShrincsGolfCandidate.S54W.R9LowerQ3
import ShrincsGolfCandidate.S54W.R8Fast3
import ShrincsGolfCandidate.S54W.R9LowerQ4
import ShrincsGolfCandidate.S54W.R8Fast4
import ShrincsGolfCandidate.S54W.R9LowerQ5
import ShrincsGolfCandidate.S54W.R8Fast5
import ShrincsGolfCandidate.S54W.R9LowerQ6
import ShrincsGolfCandidate.S54W.R8Fast6
import ShrincsGolfCandidate.S54W.R9LowerQ7
import ShrincsGolfCandidate.S54W.R8Fast7
import ShrincsGolfCandidate.S54W.R9LowerQ8
import ShrincsGolfCandidate.S54W.R8Fast8
import ShrincsGolfCandidate.S54W.R9LowerQ9
import ShrincsGolfCandidate.S54W.R8Fast9
import ShrincsGolfCandidate.S54W.R9LowerQ10
import ShrincsGolfCandidate.S54W.R8Fast10
import ShrincsGolfCandidate.S54W.R9LowerQ11
import ShrincsGolfCandidate.S54W.R8Fast11
import ShrincsGolfCandidate.S54W.R9LowerQ12
import ShrincsGolfCandidate.S54W.R8Fast12
import ShrincsGolfCandidate.S54W.R9LowerQ13
import ShrincsGolfCandidate.S54W.R8Fast13
import ShrincsGolfCandidate.S54W.R9LowerQ15
import ShrincsGolfCandidate.S54W.R8Fast15
import ShrincsGolfCandidate.S54W.R9LowerQ16
import ShrincsGolfCandidate.S54W.R8Fast16
import ShrincsGolfCandidate.S54W.R9LowerQ17
import ShrincsGolfCandidate.S54W.R8Fast17
import ShrincsGolfCandidate.S54W.R9LowerQ18
import ShrincsGolfCandidate.S54W.R8Fast18

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 1000000
namespace Pair54.Window
open Pair54 Pair54.Clip Pair54.Flow Pair54.Fold
end Pair54.Window

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 1000000
namespace Pair54.Window
open P512K Pair54 Pair54.Clip Pair54.Flow Pair54.Fold
open PDW.A91R3 in
def Middle3 : Prop :=
  PWS.ChkL 3 S12 S11 P11 ∧
  PWS.ChkL 3 S11 S10 P10 ∧
  PWS.ChkL 3 S10 S9 P9 ∧
  PWS.ChkL 3 S9 S8 P8 ∧
  PWS.ChkL 3 S8 S7 P7 ∧
  PWS.ChkL 3 S7 S6 P6 ∧
  PWS.ChkL 3 S6 S5 P5 ∧
  PWS.ChkL 3 S5 S4 P4 ∧
  PWS.ChkL 3 S4 S3 P3 ∧
  PWS.ChkL 3 S3 S2 P2 ∧
  PWS.ChkL 3 S2 S1 P1 ∧
  PWS.ChkL 3 S1 S0 P0
theorem hMiddle3 : Middle3 :=
  ⟨PDW.A91R3.chk11, PDW.A91R3.chk10, PDW.A91R3.chk9, PDW.A91R3.chk8, PDW.A91R3.chk7, PDW.A91R3.chk6, PDW.A91R3.chk5, PDW.A91R3.chk4, PDW.A91R3.chk3, PDW.A91R3.chk2, PDW.A91R3.chk1, PDW.A91R3.chk0⟩
theorem stateWide3 : StOk 3 PDW.A91R3.S0 Pair54.Wide.Lcr Pair54.Wide.Test3.c := by
  refine ⟨Pair54.Wide.Test3.hA, Pair54.Wide.Test3.hbW, Pair54.Wide.Test3.hbG, Pair54.Wide.Test3.hbX, Pair54.Wide.Test3.hbO, Pair54.Wide.Test3.hbH, Pair54.Wide.Test3.hbD, Pair54.Wide.Test3.hF1, Pair54.Wide.Test3.hF2, Pair54.Wide.Test3.hS1, Pair54.Wide.Test3.hS2, ?_, Pair54.Wide.Test3.hT, Pair54.Wide.Test3.hO, Pair54.Wide.Test3.hM, Pair54.Wide.Test3.hH, Pair54.Wide.Test3.hD, Pair54.Wide.Test3.hU⟩
  exact fun s hs => ⟨0, 4, by omega, by omega, Pair54.Wide.Test3.hd0⟩
theorem stateSplit3 : StOk 3 PDW.A91R3.S0 Pair54.Split.Lcr Pair54.Split.Test3.c := by
  refine ⟨Pair54.Split.Test3.hA, Pair54.Split.Test3.hbW, Pair54.Split.Test3.hbG, Pair54.Split.Test3.hbX, Pair54.Split.Test3.hbO, Pair54.Split.Test3.hbH, Pair54.Split.Test3.hbD, Pair54.Split.Test3.hF1, Pair54.Split.Test3.hF2, Pair54.Split.Test3.hS1, Pair54.Split.Test3.hS2, ?_, Pair54.Split.Test3.hT, Pair54.Split.Test3.hO, Pair54.Split.Test3.hM, Pair54.Split.Test3.hH, Pair54.Split.Test3.hD, Pair54.Split.Test3.hU⟩
  exact fun s hs => ⟨0, 4, by omega, by omega, Pair54.Split.Test3.hd0⟩
def Raw3 : Prop :=
  P512K.StOk 3 PDW.A91R3.S0 Pair54.Wide.Lcr Pair54.Wide.Test3.c ∧
  P512K.StOk 3 PDW.A91R3.S0 Pair54.Split.Lcr Pair54.Split.Test3.c ∧
  bd2 (2 ^ 112) PDW.A91R3.S0.E = true ∧
  ckV 3 PDW.A91R3.S0 Pair54.Wide.L0r = true ∧
  ckV 3 PDW.A91R3.S0 Pair54.Split.Test3.L0r = true ∧
  run2 3 8 PDW.A91R3.S0 Pair54.Split.Test3.L0r Pair54.Split.Test3.c.o [(1, Pair54.Groups.Lgr1, (source5 0 3).raw)] = true ∧
  run2 3 16 PDW.A91R3.S0 Pair54.Wide.L0r Pair54.Wide.Test3.c.o [(1, Pair54.Groups.Lgr1, (source5 1 3).raw)] = true ∧
  run2 3 16 PDW.A91R3.S0 Pair54.Wide.L0r Pair54.Wide.Test3.c.o [(2, Pair54.Wide.Lgr2, (source5 2 3).raw)] = true
theorem hRaw3 : Raw3 :=
  ⟨stateWide3, stateSplit3, Pair54.Wide.Test3.hE, Pair54.Wide.Test3.hV, Pair54.Split.Test3.hV, Pair54.Split.Test3.h16, Pair54.Wide.Test3.h32, Pair54.Wide.Test3.h64⟩
open PDW.A91R4 in
def Middle4 : Prop :=
  PWS.ChkL 4 S12 S11 P11 ∧
  PWS.ChkL 4 S11 S10 P10 ∧
  PWS.ChkL 4 S10 S9 P9 ∧
  PWS.ChkL 4 S9 S8 P8 ∧
  PWS.ChkL 4 S8 S7 P7 ∧
  PWS.ChkL 4 S7 S6 P6 ∧
  PWS.ChkL 4 S6 S5 P5 ∧
  PWS.ChkL 4 S5 S4 P4 ∧
  PWS.ChkL 4 S4 S3 P3 ∧
  PWS.ChkL 4 S3 S2 P2 ∧
  PWS.ChkL 4 S2 S1 P1 ∧
  PWS.ChkL 4 S1 S0 P0
theorem hMiddle4 : Middle4 :=
  ⟨PDW.A91R4.chk11, PDW.A91R4.chk10, PDW.A91R4.chk9, PDW.A91R4.chk8, PDW.A91R4.chk7, PDW.A91R4.chk6, PDW.A91R4.chk5, PDW.A91R4.chk4, PDW.A91R4.chk3, PDW.A91R4.chk2, PDW.A91R4.chk1, PDW.A91R4.chk0⟩
theorem stateWide4 : StOk 4 PDW.A91R4.S0 Pair54.Wide.Lcr Pair54.Wide.Test4.c := by
  refine ⟨Pair54.Wide.Test4.hA, Pair54.Wide.Test4.hbW, Pair54.Wide.Test4.hbG, Pair54.Wide.Test4.hbX, Pair54.Wide.Test4.hbO, Pair54.Wide.Test4.hbH, Pair54.Wide.Test4.hbD, Pair54.Wide.Test4.hF1, Pair54.Wide.Test4.hF2, Pair54.Wide.Test4.hS1, Pair54.Wide.Test4.hS2, ?_, Pair54.Wide.Test4.hT, Pair54.Wide.Test4.hO, Pair54.Wide.Test4.hM, Pair54.Wide.Test4.hH, Pair54.Wide.Test4.hD, Pair54.Wide.Test4.hU⟩
  exact fun s hs => ⟨0, 5, by omega, by omega, Pair54.Wide.Test4.hd0⟩
theorem stateSplit4 : StOk 4 PDW.A91R4.S0 Pair54.Split.Lcr Pair54.Split.Test4.c := by
  refine ⟨Pair54.Split.Test4.hA, Pair54.Split.Test4.hbW, Pair54.Split.Test4.hbG, Pair54.Split.Test4.hbX, Pair54.Split.Test4.hbO, Pair54.Split.Test4.hbH, Pair54.Split.Test4.hbD, Pair54.Split.Test4.hF1, Pair54.Split.Test4.hF2, Pair54.Split.Test4.hS1, Pair54.Split.Test4.hS2, ?_, Pair54.Split.Test4.hT, Pair54.Split.Test4.hO, Pair54.Split.Test4.hM, Pair54.Split.Test4.hH, Pair54.Split.Test4.hD, Pair54.Split.Test4.hU⟩
  exact fun s hs => ⟨0, 5, by omega, by omega, Pair54.Split.Test4.hd0⟩
def Raw4 : Prop :=
  P512K.StOk 4 PDW.A91R4.S0 Pair54.Wide.Lcr Pair54.Wide.Test4.c ∧
  P512K.StOk 4 PDW.A91R4.S0 Pair54.Split.Lcr Pair54.Split.Test4.c ∧
  bd2 (2 ^ 112) PDW.A91R4.S0.E = true ∧
  ckV 4 PDW.A91R4.S0 Pair54.Wide.L0r = true ∧
  ckV 4 PDW.A91R4.S0 Pair54.Split.Test4.L0r = true ∧
  run2 4 8 PDW.A91R4.S0 Pair54.Split.Test4.L0r Pair54.Split.Test4.c.o [(1, Pair54.Groups.Lgr1, (source5 0 4).raw)] = true ∧
  run2 4 16 PDW.A91R4.S0 Pair54.Wide.L0r Pair54.Wide.Test4.c.o [(1, Pair54.Groups.Lgr1, (source5 1 4).raw)] = true ∧
  run2 4 16 PDW.A91R4.S0 Pair54.Wide.L0r Pair54.Wide.Test4.c.o [(2, Pair54.Wide.Lgr2, (source5 2 4).raw)] = true
theorem hRaw4 : Raw4 :=
  ⟨stateWide4, stateSplit4, Pair54.Wide.Test4.hE, Pair54.Wide.Test4.hV, Pair54.Split.Test4.hV, Pair54.Split.Test4.h16, Pair54.Wide.Test4.h32, Pair54.Wide.Test4.h64⟩
open PDW.A91R5 in
def Middle5 : Prop :=
  PWS.ChkL 5 S12 S11 P11 ∧
  PWS.ChkL 5 S11 S10 P10 ∧
  PWS.ChkL 5 S10 S9 P9 ∧
  PWS.ChkL 5 S9 S8 P8 ∧
  PWS.ChkL 5 S8 S7 P7 ∧
  PWS.ChkL 5 S7 S6 P6 ∧
  PWS.ChkL 5 S6 S5 P5 ∧
  PWS.ChkL 5 S5 S4 P4 ∧
  PWS.ChkL 5 S4 S3 P3 ∧
  PWS.ChkL 5 S3 S2 P2 ∧
  PWS.ChkL 5 S2 S1 P1 ∧
  PWS.ChkL 5 S1 S0 P0
theorem hMiddle5 : Middle5 :=
  ⟨PDW.A91R5.chk11, PDW.A91R5.chk10, PDW.A91R5.chk9, PDW.A91R5.chk8, PDW.A91R5.chk7, PDW.A91R5.chk6, PDW.A91R5.chk5, PDW.A91R5.chk4, PDW.A91R5.chk3, PDW.A91R5.chk2, PDW.A91R5.chk1, PDW.A91R5.chk0⟩
theorem stateWide5 : StOk 5 PDW.A91R5.S0 Pair54.Wide.Lcr Pair54.Wide.Test5.c := by
  refine ⟨Pair54.Wide.Test5.hA, Pair54.Wide.Test5.hbW, Pair54.Wide.Test5.hbG, Pair54.Wide.Test5.hbX, Pair54.Wide.Test5.hbO, Pair54.Wide.Test5.hbH, Pair54.Wide.Test5.hbD, Pair54.Wide.Test5.hF1, Pair54.Wide.Test5.hF2, Pair54.Wide.Test5.hS1, Pair54.Wide.Test5.hS2, ?_, Pair54.Wide.Test5.hT, Pair54.Wide.Test5.hO, Pair54.Wide.Test5.hM, Pair54.Wide.Test5.hH, Pair54.Wide.Test5.hD, Pair54.Wide.Test5.hU⟩
  exact fun s hs => ⟨0, 6, by omega, by omega, Pair54.Wide.Test5.hd0⟩
theorem stateSplit5 : StOk 5 PDW.A91R5.S0 Pair54.Split.Lcr Pair54.Split.Test5.c := by
  refine ⟨Pair54.Split.Test5.hA, Pair54.Split.Test5.hbW, Pair54.Split.Test5.hbG, Pair54.Split.Test5.hbX, Pair54.Split.Test5.hbO, Pair54.Split.Test5.hbH, Pair54.Split.Test5.hbD, Pair54.Split.Test5.hF1, Pair54.Split.Test5.hF2, Pair54.Split.Test5.hS1, Pair54.Split.Test5.hS2, ?_, Pair54.Split.Test5.hT, Pair54.Split.Test5.hO, Pair54.Split.Test5.hM, Pair54.Split.Test5.hH, Pair54.Split.Test5.hD, Pair54.Split.Test5.hU⟩
  exact fun s hs => ⟨0, 6, by omega, by omega, Pair54.Split.Test5.hd0⟩
def Raw5 : Prop :=
  P512K.StOk 5 PDW.A91R5.S0 Pair54.Wide.Lcr Pair54.Wide.Test5.c ∧
  P512K.StOk 5 PDW.A91R5.S0 Pair54.Split.Lcr Pair54.Split.Test5.c ∧
  bd2 (2 ^ 112) PDW.A91R5.S0.E = true ∧
  ckV 5 PDW.A91R5.S0 Pair54.Wide.L0r = true ∧
  ckV 5 PDW.A91R5.S0 Pair54.Split.Test5.L0r = true ∧
  run2 5 8 PDW.A91R5.S0 Pair54.Split.Test5.L0r Pair54.Split.Test5.c.o [(1, Pair54.Groups.Lgr1, (source5 0 5).raw)] = true ∧
  run2 5 16 PDW.A91R5.S0 Pair54.Wide.L0r Pair54.Wide.Test5.c.o [(1, Pair54.Groups.Lgr1, (source5 1 5).raw)] = true ∧
  run2 5 16 PDW.A91R5.S0 Pair54.Wide.L0r Pair54.Wide.Test5.c.o [(2, Pair54.Wide.Lgr2, (source5 2 5).raw)] = true
theorem hRaw5 : Raw5 :=
  ⟨stateWide5, stateSplit5, Pair54.Wide.Test5.hE, Pair54.Wide.Test5.hV, Pair54.Split.Test5.hV, Pair54.Split.Test5.h16, Pair54.Wide.Test5.h32, Pair54.Wide.Test5.h64⟩
end Pair54.Window

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 1000000
namespace Pair54.Window
open P512K Pair54 Pair54.Clip Pair54.Flow Pair54.Fold
open PDW.A91R6 in
def Middle6 : Prop :=
  PWS.ChkL 6 S12 S11 P11 ∧
  PWS.ChkL 6 S11 S10 P10 ∧
  PWS.ChkL 6 S10 S9 P9 ∧
  PWS.ChkL 6 S9 S8 P8 ∧
  PWS.ChkL 6 S8 S7 P7 ∧
  PWS.ChkL 6 S7 S6 P6 ∧
  PWS.ChkL 6 S6 S5 P5 ∧
  PWS.ChkL 6 S5 S4 P4 ∧
  PWS.ChkL 6 S4 S3 P3 ∧
  PWS.ChkL 6 S3 S2 P2 ∧
  PWS.ChkL 6 S2 S1 P1 ∧
  PWS.ChkL 6 S1 S0 P0
theorem hMiddle6 : Middle6 :=
  ⟨PDW.A91R6.chk11, PDW.A91R6.chk10, PDW.A91R6.chk9, PDW.A91R6.chk8, PDW.A91R6.chk7, PDW.A91R6.chk6, PDW.A91R6.chk5, PDW.A91R6.chk4, PDW.A91R6.chk3, PDW.A91R6.chk2, PDW.A91R6.chk1, PDW.A91R6.chk0⟩
theorem stateWide6 : StOk 6 PDW.A91R6.S0 Pair54.Wide.Lcr Pair54.Wide.Test6.c := by
  refine ⟨Pair54.Wide.Test6.hA, Pair54.Wide.Test6.hbW, Pair54.Wide.Test6.hbG, Pair54.Wide.Test6.hbX, Pair54.Wide.Test6.hbO, Pair54.Wide.Test6.hbH, Pair54.Wide.Test6.hbD, Pair54.Wide.Test6.hF1, Pair54.Wide.Test6.hF2, Pair54.Wide.Test6.hS1, Pair54.Wide.Test6.hS2, ?_, Pair54.Wide.Test6.hT, Pair54.Wide.Test6.hO, Pair54.Wide.Test6.hM, Pair54.Wide.Test6.hH, Pair54.Wide.Test6.hD, Pair54.Wide.Test6.hU⟩
  exact fun s hs => ⟨0, 7, by omega, by omega, Pair54.Wide.Test6.hd0⟩
theorem stateSplit6 : StOk 6 PDW.A91R6.S0 Pair54.Split.Lcr Pair54.Split.Test6.c := by
  refine ⟨Pair54.Split.Test6.hA, Pair54.Split.Test6.hbW, Pair54.Split.Test6.hbG, Pair54.Split.Test6.hbX, Pair54.Split.Test6.hbO, Pair54.Split.Test6.hbH, Pair54.Split.Test6.hbD, Pair54.Split.Test6.hF1, Pair54.Split.Test6.hF2, Pair54.Split.Test6.hS1, Pair54.Split.Test6.hS2, ?_, Pair54.Split.Test6.hT, Pair54.Split.Test6.hO, Pair54.Split.Test6.hM, Pair54.Split.Test6.hH, Pair54.Split.Test6.hD, Pair54.Split.Test6.hU⟩
  exact fun s hs => ⟨0, 7, by omega, by omega, Pair54.Split.Test6.hd0⟩
def Raw6 : Prop :=
  P512K.StOk 6 PDW.A91R6.S0 Pair54.Wide.Lcr Pair54.Wide.Test6.c ∧
  P512K.StOk 6 PDW.A91R6.S0 Pair54.Split.Lcr Pair54.Split.Test6.c ∧
  bd2 (2 ^ 112) PDW.A91R6.S0.E = true ∧
  ckV 6 PDW.A91R6.S0 Pair54.Wide.L0r = true ∧
  ckV 6 PDW.A91R6.S0 Pair54.Split.Test6.L0r = true ∧
  run2 6 8 PDW.A91R6.S0 Pair54.Split.Test6.L0r Pair54.Split.Test6.c.o [(1, Pair54.Groups.Lgr1, (source5 0 6).raw)] = true ∧
  run2 6 16 PDW.A91R6.S0 Pair54.Wide.L0r Pair54.Wide.Test6.c.o [(1, Pair54.Groups.Lgr1, (source5 1 6).raw)] = true ∧
  run2 6 16 PDW.A91R6.S0 Pair54.Wide.L0r Pair54.Wide.Test6.c.o [(2, Pair54.Wide.Lgr2, (source5 2 6).raw)] = true
theorem hRaw6 : Raw6 :=
  ⟨stateWide6, stateSplit6, Pair54.Wide.Test6.hE, Pair54.Wide.Test6.hV, Pair54.Split.Test6.hV, Pair54.Split.Test6.h16, Pair54.Wide.Test6.h32, Pair54.Wide.Test6.h64⟩
open PDW.A91R7 in
def Middle7 : Prop :=
  PWS.ChkL 7 S12 S11 P11 ∧
  PWS.ChkL 7 S11 S10 P10 ∧
  PWS.ChkL 7 S10 S9 P9 ∧
  PWS.ChkL 7 S9 S8 P8 ∧
  PWS.ChkL 7 S8 S7 P7 ∧
  PWS.ChkL 7 S7 S6 P6 ∧
  PWS.ChkL 7 S6 S5 P5 ∧
  PWS.ChkL 7 S5 S4 P4 ∧
  PWS.ChkL 7 S4 S3 P3 ∧
  PWS.ChkL 7 S3 S2 P2 ∧
  PWS.ChkL 7 S2 S1 P1 ∧
  PWS.ChkL 7 S1 S0 P0
theorem hMiddle7 : Middle7 :=
  ⟨PDW.A91R7.chk11, PDW.A91R7.chk10, PDW.A91R7.chk9, PDW.A91R7.chk8, PDW.A91R7.chk7, PDW.A91R7.chk6, PDW.A91R7.chk5, PDW.A91R7.chk4, PDW.A91R7.chk3, PDW.A91R7.chk2, PDW.A91R7.chk1, PDW.A91R7.chk0⟩
theorem stateWide7 : StOk 7 PDW.A91R7.S0 Pair54.Wide.Lcr Pair54.Wide.Test7.c := by
  refine ⟨Pair54.Wide.Test7.hA, Pair54.Wide.Test7.hbW, Pair54.Wide.Test7.hbG, Pair54.Wide.Test7.hbX, Pair54.Wide.Test7.hbO, Pair54.Wide.Test7.hbH, Pair54.Wide.Test7.hbD, Pair54.Wide.Test7.hF1, Pair54.Wide.Test7.hF2, Pair54.Wide.Test7.hS1, Pair54.Wide.Test7.hS2, ?_, Pair54.Wide.Test7.hT, Pair54.Wide.Test7.hO, Pair54.Wide.Test7.hM, Pair54.Wide.Test7.hH, Pair54.Wide.Test7.hD, Pair54.Wide.Test7.hU⟩
  exact fun s hs => ⟨0, 8, by omega, by omega, Pair54.Wide.Test7.hd0⟩
theorem stateSplit7 : StOk 7 PDW.A91R7.S0 Pair54.Split.Lcr Pair54.Split.Test7.c := by
  refine ⟨Pair54.Split.Test7.hA, Pair54.Split.Test7.hbW, Pair54.Split.Test7.hbG, Pair54.Split.Test7.hbX, Pair54.Split.Test7.hbO, Pair54.Split.Test7.hbH, Pair54.Split.Test7.hbD, Pair54.Split.Test7.hF1, Pair54.Split.Test7.hF2, Pair54.Split.Test7.hS1, Pair54.Split.Test7.hS2, ?_, Pair54.Split.Test7.hT, Pair54.Split.Test7.hO, Pair54.Split.Test7.hM, Pair54.Split.Test7.hH, Pair54.Split.Test7.hD, Pair54.Split.Test7.hU⟩
  exact fun s hs => ⟨0, 8, by omega, by omega, Pair54.Split.Test7.hd0⟩
def Raw7 : Prop :=
  P512K.StOk 7 PDW.A91R7.S0 Pair54.Wide.Lcr Pair54.Wide.Test7.c ∧
  P512K.StOk 7 PDW.A91R7.S0 Pair54.Split.Lcr Pair54.Split.Test7.c ∧
  bd2 (2 ^ 112) PDW.A91R7.S0.E = true ∧
  ckV 7 PDW.A91R7.S0 Pair54.Wide.L0r = true ∧
  ckV 7 PDW.A91R7.S0 Pair54.Split.Test7.L0r = true ∧
  run2 7 8 PDW.A91R7.S0 Pair54.Split.Test7.L0r Pair54.Split.Test7.c.o [(1, Pair54.Groups.Lgr1, (source5 0 7).raw)] = true ∧
  run2 7 16 PDW.A91R7.S0 Pair54.Wide.L0r Pair54.Wide.Test7.c.o [(1, Pair54.Groups.Lgr1, (source5 1 7).raw)] = true ∧
  run2 7 16 PDW.A91R7.S0 Pair54.Wide.L0r Pair54.Wide.Test7.c.o [(2, Pair54.Wide.Lgr2, (source5 2 7).raw)] = true
theorem hRaw7 : Raw7 :=
  ⟨stateWide7, stateSplit7, Pair54.Wide.Test7.hE, Pair54.Wide.Test7.hV, Pair54.Split.Test7.hV, Pair54.Split.Test7.h16, Pair54.Wide.Test7.h32, Pair54.Wide.Test7.h64⟩
open PDW.A91R8 in
def Middle8 : Prop :=
  PWS.ChkL 8 S12 S11 P11 ∧
  PWS.ChkL 8 S11 S10 P10 ∧
  PWS.ChkL 8 S10 S9 P9 ∧
  PWS.ChkL 8 S9 S8 P8 ∧
  PWS.ChkL 8 S8 S7 P7 ∧
  PWS.ChkL 8 S7 S6 P6 ∧
  PWS.ChkL 8 S6 S5 P5 ∧
  PWS.ChkL 8 S5 S4 P4 ∧
  PWS.ChkL 8 S4 S3 P3 ∧
  PWS.ChkL 8 S3 S2 P2 ∧
  PWS.ChkL 8 S2 S1 P1 ∧
  PWS.ChkL 8 S1 S0 P0
theorem hMiddle8 : Middle8 :=
  ⟨PDW.A91R8.chk11, PDW.A91R8.chk10, PDW.A91R8.chk9, PDW.A91R8.chk8, PDW.A91R8.chk7, PDW.A91R8.chk6, PDW.A91R8.chk5, PDW.A91R8.chk4, PDW.A91R8.chk3, PDW.A91R8.chk2, PDW.A91R8.chk1, PDW.A91R8.chk0⟩
theorem stateWide8 : StOk 8 PDW.A91R8.S0 Pair54.Wide.Lcr Pair54.Wide.Test8.c := by
  refine ⟨Pair54.Wide.Test8.hA, Pair54.Wide.Test8.hbW, Pair54.Wide.Test8.hbG, Pair54.Wide.Test8.hbX, Pair54.Wide.Test8.hbO, Pair54.Wide.Test8.hbH, Pair54.Wide.Test8.hbD, Pair54.Wide.Test8.hF1, Pair54.Wide.Test8.hF2, Pair54.Wide.Test8.hS1, Pair54.Wide.Test8.hS2, ?_, Pair54.Wide.Test8.hT, Pair54.Wide.Test8.hO, Pair54.Wide.Test8.hM, Pair54.Wide.Test8.hH, Pair54.Wide.Test8.hD, Pair54.Wide.Test8.hU⟩
  exact fun s hs => ⟨0, 9, by omega, by omega, Pair54.Wide.Test8.hd0⟩
theorem stateSplit8 : StOk 8 PDW.A91R8.S0 Pair54.Split.Lcr Pair54.Split.Test8.c := by
  refine ⟨Pair54.Split.Test8.hA, Pair54.Split.Test8.hbW, Pair54.Split.Test8.hbG, Pair54.Split.Test8.hbX, Pair54.Split.Test8.hbO, Pair54.Split.Test8.hbH, Pair54.Split.Test8.hbD, Pair54.Split.Test8.hF1, Pair54.Split.Test8.hF2, Pair54.Split.Test8.hS1, Pair54.Split.Test8.hS2, ?_, Pair54.Split.Test8.hT, Pair54.Split.Test8.hO, Pair54.Split.Test8.hM, Pair54.Split.Test8.hH, Pair54.Split.Test8.hD, Pair54.Split.Test8.hU⟩
  exact fun s hs => ⟨0, 9, by omega, by omega, Pair54.Split.Test8.hd0⟩
def Raw8 : Prop :=
  P512K.StOk 8 PDW.A91R8.S0 Pair54.Wide.Lcr Pair54.Wide.Test8.c ∧
  P512K.StOk 8 PDW.A91R8.S0 Pair54.Split.Lcr Pair54.Split.Test8.c ∧
  bd2 (2 ^ 112) PDW.A91R8.S0.E = true ∧
  ckV 8 PDW.A91R8.S0 Pair54.Wide.L0r = true ∧
  ckV 8 PDW.A91R8.S0 Pair54.Split.Test8.L0r = true ∧
  run2 8 8 PDW.A91R8.S0 Pair54.Split.Test8.L0r Pair54.Split.Test8.c.o [(1, Pair54.Groups.Lgr1, (source5 0 8).raw)] = true ∧
  run2 8 16 PDW.A91R8.S0 Pair54.Wide.L0r Pair54.Wide.Test8.c.o [(1, Pair54.Groups.Lgr1, (source5 1 8).raw)] = true ∧
  run2 8 16 PDW.A91R8.S0 Pair54.Wide.L0r Pair54.Wide.Test8.c.o [(2, Pair54.Wide.Lgr2, (source5 2 8).raw)] = true
theorem hRaw8 : Raw8 :=
  ⟨stateWide8, stateSplit8, Pair54.Wide.Test8.hE, Pair54.Wide.Test8.hV, Pair54.Split.Test8.hV, Pair54.Split.Test8.h16, Pair54.Wide.Test8.h32, Pair54.Wide.Test8.h64⟩
open PDW.A91R9 in
def Middle9 : Prop :=
  PWS.ChkL 9 S12 S11 P11 ∧
  PWS.ChkL 9 S11 S10 P10 ∧
  PWS.ChkL 9 S10 S9 P9 ∧
  PWS.ChkL 9 S9 S8 P8 ∧
  PWS.ChkL 9 S8 S7 P7 ∧
  PWS.ChkL 9 S7 S6 P6 ∧
  PWS.ChkL 9 S6 S5 P5 ∧
  PWS.ChkL 9 S5 S4 P4 ∧
  PWS.ChkL 9 S4 S3 P3 ∧
  PWS.ChkL 9 S3 S2 P2 ∧
  PWS.ChkL 9 S2 S1 P1 ∧
  PWS.ChkL 9 S1 S0 P0
theorem hMiddle9 : Middle9 :=
  ⟨PDW.A91R9.chk11, PDW.A91R9.chk10, PDW.A91R9.chk9, PDW.A91R9.chk8, PDW.A91R9.chk7, PDW.A91R9.chk6, PDW.A91R9.chk5, PDW.A91R9.chk4, PDW.A91R9.chk3, PDW.A91R9.chk2, PDW.A91R9.chk1, PDW.A91R9.chk0⟩
theorem stateWide9 : StOk 9 PDW.A91R9.S0 Pair54.Wide.Lcr Pair54.Wide.Test9.c := by
  refine ⟨Pair54.Wide.Test9.hA, Pair54.Wide.Test9.hbW, Pair54.Wide.Test9.hbG, Pair54.Wide.Test9.hbX, Pair54.Wide.Test9.hbO, Pair54.Wide.Test9.hbH, Pair54.Wide.Test9.hbD, Pair54.Wide.Test9.hF1, Pair54.Wide.Test9.hF2, Pair54.Wide.Test9.hS1, Pair54.Wide.Test9.hS2, ?_, Pair54.Wide.Test9.hT, Pair54.Wide.Test9.hO, Pair54.Wide.Test9.hM, Pair54.Wide.Test9.hH, Pair54.Wide.Test9.hD, Pair54.Wide.Test9.hU⟩
  exact fun s hs => ⟨0, 10, by omega, by omega, Pair54.Wide.Test9.hd0⟩
theorem stateSplit9 : StOk 9 PDW.A91R9.S0 Pair54.Split.Lcr Pair54.Split.Test9.c := by
  refine ⟨Pair54.Split.Test9.hA, Pair54.Split.Test9.hbW, Pair54.Split.Test9.hbG, Pair54.Split.Test9.hbX, Pair54.Split.Test9.hbO, Pair54.Split.Test9.hbH, Pair54.Split.Test9.hbD, Pair54.Split.Test9.hF1, Pair54.Split.Test9.hF2, Pair54.Split.Test9.hS1, Pair54.Split.Test9.hS2, ?_, Pair54.Split.Test9.hT, Pair54.Split.Test9.hO, Pair54.Split.Test9.hM, Pair54.Split.Test9.hH, Pair54.Split.Test9.hD, Pair54.Split.Test9.hU⟩
  exact fun s hs => ⟨0, 10, by omega, by omega, Pair54.Split.Test9.hd0⟩
def Raw9 : Prop :=
  P512K.StOk 9 PDW.A91R9.S0 Pair54.Wide.Lcr Pair54.Wide.Test9.c ∧
  P512K.StOk 9 PDW.A91R9.S0 Pair54.Split.Lcr Pair54.Split.Test9.c ∧
  bd2 (2 ^ 112) PDW.A91R9.S0.E = true ∧
  ckV 9 PDW.A91R9.S0 Pair54.Wide.L0r = true ∧
  ckV 9 PDW.A91R9.S0 Pair54.Split.Test9.L0r = true ∧
  run2 9 8 PDW.A91R9.S0 Pair54.Split.Test9.L0r Pair54.Split.Test9.c.o [(1, Pair54.Groups.Lgr1, (source5 0 9).raw)] = true ∧
  run2 9 16 PDW.A91R9.S0 Pair54.Wide.L0r Pair54.Wide.Test9.c.o [(1, Pair54.Groups.Lgr1, (source5 1 9).raw)] = true ∧
  run2 9 16 PDW.A91R9.S0 Pair54.Wide.L0r Pair54.Wide.Test9.c.o [(2, Pair54.Wide.Lgr2, (source5 2 9).raw)] = true
theorem hRaw9 : Raw9 :=
  ⟨stateWide9, stateSplit9, Pair54.Wide.Test9.hE, Pair54.Wide.Test9.hV, Pair54.Split.Test9.hV, Pair54.Split.Test9.h16, Pair54.Wide.Test9.h32, Pair54.Wide.Test9.h64⟩
open PDW.A91R10 in
def Middle10 : Prop :=
  PWS.ChkL 10 S12 S11 P11 ∧
  PWS.ChkL 10 S11 S10 P10 ∧
  PWS.ChkL 10 S10 S9 P9 ∧
  PWS.ChkL 10 S9 S8 P8 ∧
  PWS.ChkL 10 S8 S7 P7 ∧
  PWS.ChkL 10 S7 S6 P6 ∧
  PWS.ChkL 10 S6 S5 P5 ∧
  PWS.ChkL 10 S5 S4 P4 ∧
  PWS.ChkL 10 S4 S3 P3 ∧
  PWS.ChkL 10 S3 S2 P2 ∧
  PWS.ChkL 10 S2 S1 P1 ∧
  PWS.ChkL 10 S1 S0 P0
theorem hMiddle10 : Middle10 :=
  ⟨PDW.A91R10.chk11, PDW.A91R10.chk10, PDW.A91R10.chk9, PDW.A91R10.chk8, PDW.A91R10.chk7, PDW.A91R10.chk6, PDW.A91R10.chk5, PDW.A91R10.chk4, PDW.A91R10.chk3, PDW.A91R10.chk2, PDW.A91R10.chk1, PDW.A91R10.chk0⟩
theorem stateWide10 : StOk 10 PDW.A91R10.S0 Pair54.Wide.Lcr Pair54.Wide.Test10.c := by
  refine ⟨Pair54.Wide.Test10.hA, Pair54.Wide.Test10.hbW, Pair54.Wide.Test10.hbG, Pair54.Wide.Test10.hbX, Pair54.Wide.Test10.hbO, Pair54.Wide.Test10.hbH, Pair54.Wide.Test10.hbD, Pair54.Wide.Test10.hF1, Pair54.Wide.Test10.hF2, Pair54.Wide.Test10.hS1, Pair54.Wide.Test10.hS2, ?_, Pair54.Wide.Test10.hT, Pair54.Wide.Test10.hO, Pair54.Wide.Test10.hM, Pair54.Wide.Test10.hH, Pair54.Wide.Test10.hD, Pair54.Wide.Test10.hU⟩
  exact fun s hs => ⟨0, 11, by omega, by omega, Pair54.Wide.Test10.hd0⟩
theorem stateSplit10 : StOk 10 PDW.A91R10.S0 Pair54.Split.Lcr Pair54.Split.Test10.c := by
  refine ⟨Pair54.Split.Test10.hA, Pair54.Split.Test10.hbW, Pair54.Split.Test10.hbG, Pair54.Split.Test10.hbX, Pair54.Split.Test10.hbO, Pair54.Split.Test10.hbH, Pair54.Split.Test10.hbD, Pair54.Split.Test10.hF1, Pair54.Split.Test10.hF2, Pair54.Split.Test10.hS1, Pair54.Split.Test10.hS2, ?_, Pair54.Split.Test10.hT, Pair54.Split.Test10.hO, Pair54.Split.Test10.hM, Pair54.Split.Test10.hH, Pair54.Split.Test10.hD, Pair54.Split.Test10.hU⟩
  exact fun s hs => ⟨0, 11, by omega, by omega, Pair54.Split.Test10.hd0⟩
def Raw10 : Prop :=
  P512K.StOk 10 PDW.A91R10.S0 Pair54.Wide.Lcr Pair54.Wide.Test10.c ∧
  P512K.StOk 10 PDW.A91R10.S0 Pair54.Split.Lcr Pair54.Split.Test10.c ∧
  bd2 (2 ^ 112) PDW.A91R10.S0.E = true ∧
  ckV 10 PDW.A91R10.S0 Pair54.Wide.L0r = true ∧
  ckV 10 PDW.A91R10.S0 Pair54.Split.Test10.L0r = true ∧
  run2 10 8 PDW.A91R10.S0 Pair54.Split.Test10.L0r Pair54.Split.Test10.c.o [(1, Pair54.Groups.Lgr1, (source5 0 10).raw)] = true ∧
  run2 10 16 PDW.A91R10.S0 Pair54.Wide.L0r Pair54.Wide.Test10.c.o [(1, Pair54.Groups.Lgr1, (source5 1 10).raw)] = true ∧
  run2 10 16 PDW.A91R10.S0 Pair54.Wide.L0r Pair54.Wide.Test10.c.o [(2, Pair54.Wide.Lgr2, (source5 2 10).raw)] = true
theorem hRaw10 : Raw10 :=
  ⟨stateWide10, stateSplit10, Pair54.Wide.Test10.hE, Pair54.Wide.Test10.hV, Pair54.Split.Test10.hV, Pair54.Split.Test10.h16, Pair54.Wide.Test10.h32, Pair54.Wide.Test10.h64⟩
end Pair54.Window

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 1000000
namespace Pair54.Window
open P512K Pair54 Pair54.Clip Pair54.Flow Pair54.Fold
open PDW.A91R11 in
def Middle11 : Prop :=
  PWS.ChkL 11 S12 S11 P11 ∧
  PWS.ChkL 11 S11 S10 P10 ∧
  PWS.ChkL 11 S10 S9 P9 ∧
  PWS.ChkL 11 S9 S8 P8 ∧
  PWS.ChkL 11 S8 S7 P7 ∧
  PWS.ChkL 11 S7 S6 P6 ∧
  PWS.ChkL 11 S6 S5 P5 ∧
  PWS.ChkL 11 S5 S4 P4 ∧
  PWS.ChkL 11 S4 S3 P3 ∧
  PWS.ChkL 11 S3 S2 P2 ∧
  PWS.ChkL 11 S2 S1 P1 ∧
  PWS.ChkL 11 S1 S0 P0
theorem hMiddle11 : Middle11 :=
  ⟨PDW.A91R11.chk11, PDW.A91R11.chk10, PDW.A91R11.chk9, PDW.A91R11.chk8, PDW.A91R11.chk7, PDW.A91R11.chk6, PDW.A91R11.chk5, PDW.A91R11.chk4, PDW.A91R11.chk3, PDW.A91R11.chk2, PDW.A91R11.chk1, PDW.A91R11.chk0⟩
theorem stateWide11 : StOk 11 PDW.A91R11.S0 Pair54.Wide.Lcr Pair54.Wide.Test11.c := by
  refine ⟨Pair54.Wide.Test11.hA, Pair54.Wide.Test11.hbW, Pair54.Wide.Test11.hbG, Pair54.Wide.Test11.hbX, Pair54.Wide.Test11.hbO, Pair54.Wide.Test11.hbH, Pair54.Wide.Test11.hbD, Pair54.Wide.Test11.hF1, Pair54.Wide.Test11.hF2, Pair54.Wide.Test11.hS1, Pair54.Wide.Test11.hS2, ?_, Pair54.Wide.Test11.hT, Pair54.Wide.Test11.hO, Pair54.Wide.Test11.hM, Pair54.Wide.Test11.hH, Pair54.Wide.Test11.hD, Pair54.Wide.Test11.hU⟩
  exact fun s hs => ⟨0, 12, by omega, by omega, Pair54.Wide.Test11.hd0⟩
theorem stateSplit11 : StOk 11 PDW.A91R11.S0 Pair54.Split.Lcr Pair54.Split.Test11.c := by
  refine ⟨Pair54.Split.Test11.hA, Pair54.Split.Test11.hbW, Pair54.Split.Test11.hbG, Pair54.Split.Test11.hbX, Pair54.Split.Test11.hbO, Pair54.Split.Test11.hbH, Pair54.Split.Test11.hbD, Pair54.Split.Test11.hF1, Pair54.Split.Test11.hF2, Pair54.Split.Test11.hS1, Pair54.Split.Test11.hS2, ?_, Pair54.Split.Test11.hT, Pair54.Split.Test11.hO, Pair54.Split.Test11.hM, Pair54.Split.Test11.hH, Pair54.Split.Test11.hD, Pair54.Split.Test11.hU⟩
  exact fun s hs => ⟨0, 12, by omega, by omega, Pair54.Split.Test11.hd0⟩
def Raw11 : Prop :=
  P512K.StOk 11 PDW.A91R11.S0 Pair54.Wide.Lcr Pair54.Wide.Test11.c ∧
  P512K.StOk 11 PDW.A91R11.S0 Pair54.Split.Lcr Pair54.Split.Test11.c ∧
  bd2 (2 ^ 112) PDW.A91R11.S0.E = true ∧
  ckV 11 PDW.A91R11.S0 Pair54.Wide.L0r = true ∧
  ckV 11 PDW.A91R11.S0 Pair54.Split.Test11.L0r = true ∧
  run2 11 8 PDW.A91R11.S0 Pair54.Split.Test11.L0r Pair54.Split.Test11.c.o [(1, Pair54.Groups.Lgr1, (source5 0 11).raw)] = true ∧
  run2 11 16 PDW.A91R11.S0 Pair54.Wide.L0r Pair54.Wide.Test11.c.o [(1, Pair54.Groups.Lgr1, (source5 1 11).raw)] = true ∧
  run2 11 16 PDW.A91R11.S0 Pair54.Wide.L0r Pair54.Wide.Test11.c.o [(2, Pair54.Wide.Lgr2, (source5 2 11).raw)] = true
theorem hRaw11 : Raw11 :=
  ⟨stateWide11, stateSplit11, Pair54.Wide.Test11.hE, Pair54.Wide.Test11.hV, Pair54.Split.Test11.hV, Pair54.Split.Test11.h16, Pair54.Wide.Test11.h32, Pair54.Wide.Test11.h64⟩
open PDW.A91R12 in
def Middle12 : Prop :=
  PWS.ChkL 12 S12 S11 P11 ∧
  PWS.ChkL 12 S11 S10 P10 ∧
  PWS.ChkL 12 S10 S9 P9 ∧
  PWS.ChkL 12 S9 S8 P8 ∧
  PWS.ChkL 12 S8 S7 P7 ∧
  PWS.ChkL 12 S7 S6 P6 ∧
  PWS.ChkL 12 S6 S5 P5 ∧
  PWS.ChkL 12 S5 S4 P4 ∧
  PWS.ChkL 12 S4 S3 P3 ∧
  PWS.ChkL 12 S3 S2 P2 ∧
  PWS.ChkL 12 S2 S1 P1 ∧
  PWS.ChkL 12 S1 S0 P0
theorem hMiddle12 : Middle12 :=
  ⟨PDW.A91R12.chk11, PDW.A91R12.chk10, PDW.A91R12.chk9, PDW.A91R12.chk8, PDW.A91R12.chk7, PDW.A91R12.chk6, PDW.A91R12.chk5, PDW.A91R12.chk4, PDW.A91R12.chk3, PDW.A91R12.chk2, PDW.A91R12.chk1, PDW.A91R12.chk0⟩
theorem stateWide12 : StOk 12 PDW.A91R12.S0 Pair54.Wide.Lcr Pair54.Wide.Test12.c := by
  refine ⟨Pair54.Wide.Test12.hA, Pair54.Wide.Test12.hbW, Pair54.Wide.Test12.hbG, Pair54.Wide.Test12.hbX, Pair54.Wide.Test12.hbO, Pair54.Wide.Test12.hbH, Pair54.Wide.Test12.hbD, Pair54.Wide.Test12.hF1, Pair54.Wide.Test12.hF2, Pair54.Wide.Test12.hS1, Pair54.Wide.Test12.hS2, ?_, Pair54.Wide.Test12.hT, Pair54.Wide.Test12.hO, Pair54.Wide.Test12.hM, Pair54.Wide.Test12.hH, Pair54.Wide.Test12.hD, Pair54.Wide.Test12.hU⟩
  exact fun s hs => ⟨0, 13, by omega, by omega, Pair54.Wide.Test12.hd0⟩
theorem stateSplit12 : StOk 12 PDW.A91R12.S0 Pair54.Split.Lcr Pair54.Split.Test12.c := by
  refine ⟨Pair54.Split.Test12.hA, Pair54.Split.Test12.hbW, Pair54.Split.Test12.hbG, Pair54.Split.Test12.hbX, Pair54.Split.Test12.hbO, Pair54.Split.Test12.hbH, Pair54.Split.Test12.hbD, Pair54.Split.Test12.hF1, Pair54.Split.Test12.hF2, Pair54.Split.Test12.hS1, Pair54.Split.Test12.hS2, ?_, Pair54.Split.Test12.hT, Pair54.Split.Test12.hO, Pair54.Split.Test12.hM, Pair54.Split.Test12.hH, Pair54.Split.Test12.hD, Pair54.Split.Test12.hU⟩
  exact fun s hs => ⟨0, 13, by omega, by omega, Pair54.Split.Test12.hd0⟩
def Raw12 : Prop :=
  P512K.StOk 12 PDW.A91R12.S0 Pair54.Wide.Lcr Pair54.Wide.Test12.c ∧
  P512K.StOk 12 PDW.A91R12.S0 Pair54.Split.Lcr Pair54.Split.Test12.c ∧
  bd2 (2 ^ 112) PDW.A91R12.S0.E = true ∧
  ckV 12 PDW.A91R12.S0 Pair54.Wide.L0r = true ∧
  ckV 12 PDW.A91R12.S0 Pair54.Split.Test12.L0r = true ∧
  run2 12 8 PDW.A91R12.S0 Pair54.Split.Test12.L0r Pair54.Split.Test12.c.o [(1, Pair54.Groups.Lgr1, (source5 0 12).raw)] = true ∧
  run2 12 16 PDW.A91R12.S0 Pair54.Wide.L0r Pair54.Wide.Test12.c.o [(1, Pair54.Groups.Lgr1, (source5 1 12).raw)] = true ∧
  run2 12 16 PDW.A91R12.S0 Pair54.Wide.L0r Pair54.Wide.Test12.c.o [(2, Pair54.Wide.Lgr2, (source5 2 12).raw)] = true
theorem hRaw12 : Raw12 :=
  ⟨stateWide12, stateSplit12, Pair54.Wide.Test12.hE, Pair54.Wide.Test12.hV, Pair54.Split.Test12.hV, Pair54.Split.Test12.h16, Pair54.Wide.Test12.h32, Pair54.Wide.Test12.h64⟩
open PDW.A91R13 in
def Middle13 : Prop :=
  PWS.ChkL 13 S12 S11 P11 ∧
  PWS.ChkL 13 S11 S10 P10 ∧
  PWS.ChkL 13 S10 S9 P9 ∧
  PWS.ChkL 13 S9 S8 P8 ∧
  PWS.ChkL 13 S8 S7 P7 ∧
  PWS.ChkL 13 S7 S6 P6 ∧
  PWS.ChkL 13 S6 S5 P5 ∧
  PWS.ChkL 13 S5 S4 P4 ∧
  PWS.ChkL 13 S4 S3 P3 ∧
  PWS.ChkL 13 S3 S2 P2 ∧
  PWS.ChkL 13 S2 S1 P1 ∧
  PWS.ChkL 13 S1 S0 P0
theorem hMiddle13 : Middle13 :=
  ⟨PDW.A91R13.chk11, PDW.A91R13.chk10, PDW.A91R13.chk9, PDW.A91R13.chk8, PDW.A91R13.chk7, PDW.A91R13.chk6, PDW.A91R13.chk5, PDW.A91R13.chk4, PDW.A91R13.chk3, PDW.A91R13.chk2, PDW.A91R13.chk1, PDW.A91R13.chk0⟩
theorem stateWide13 : StOk 13 PDW.A91R13.S0 Pair54.Wide.Lcr Pair54.Wide.Test13.c := by
  refine ⟨Pair54.Wide.Test13.hA, Pair54.Wide.Test13.hbW, Pair54.Wide.Test13.hbG, Pair54.Wide.Test13.hbX, Pair54.Wide.Test13.hbO, Pair54.Wide.Test13.hbH, Pair54.Wide.Test13.hbD, Pair54.Wide.Test13.hF1, Pair54.Wide.Test13.hF2, Pair54.Wide.Test13.hS1, Pair54.Wide.Test13.hS2, ?_, Pair54.Wide.Test13.hT, Pair54.Wide.Test13.hO, Pair54.Wide.Test13.hM, Pair54.Wide.Test13.hH, Pair54.Wide.Test13.hD, Pair54.Wide.Test13.hU⟩
  exact fun s hs => ⟨0, 14, by omega, by omega, Pair54.Wide.Test13.hd0⟩
theorem stateSplit13 : StOk 13 PDW.A91R13.S0 Pair54.Split.Lcr Pair54.Split.Test13.c := by
  refine ⟨Pair54.Split.Test13.hA, Pair54.Split.Test13.hbW, Pair54.Split.Test13.hbG, Pair54.Split.Test13.hbX, Pair54.Split.Test13.hbO, Pair54.Split.Test13.hbH, Pair54.Split.Test13.hbD, Pair54.Split.Test13.hF1, Pair54.Split.Test13.hF2, Pair54.Split.Test13.hS1, Pair54.Split.Test13.hS2, ?_, Pair54.Split.Test13.hT, Pair54.Split.Test13.hO, Pair54.Split.Test13.hM, Pair54.Split.Test13.hH, Pair54.Split.Test13.hD, Pair54.Split.Test13.hU⟩
  exact fun s hs => ⟨0, 14, by omega, by omega, Pair54.Split.Test13.hd0⟩
def Raw13 : Prop :=
  P512K.StOk 13 PDW.A91R13.S0 Pair54.Wide.Lcr Pair54.Wide.Test13.c ∧
  P512K.StOk 13 PDW.A91R13.S0 Pair54.Split.Lcr Pair54.Split.Test13.c ∧
  bd2 (2 ^ 112) PDW.A91R13.S0.E = true ∧
  ckV 13 PDW.A91R13.S0 Pair54.Wide.L0r = true ∧
  ckV 13 PDW.A91R13.S0 Pair54.Split.Test13.L0r = true ∧
  run2 13 8 PDW.A91R13.S0 Pair54.Split.Test13.L0r Pair54.Split.Test13.c.o [(1, Pair54.Groups.Lgr1, (source5 0 13).raw)] = true ∧
  run2 13 16 PDW.A91R13.S0 Pair54.Wide.L0r Pair54.Wide.Test13.c.o [(1, Pair54.Groups.Lgr1, (source5 1 13).raw)] = true ∧
  run2 13 16 PDW.A91R13.S0 Pair54.Wide.L0r Pair54.Wide.Test13.c.o [(2, Pair54.Wide.Lgr2, (source5 2 13).raw)] = true
theorem hRaw13 : Raw13 :=
  ⟨stateWide13, stateSplit13, Pair54.Wide.Test13.hE, Pair54.Wide.Test13.hV, Pair54.Split.Test13.hV, Pair54.Split.Test13.h16, Pair54.Wide.Test13.h32, Pair54.Wide.Test13.h64⟩
end Pair54.Window

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 1000000
namespace Pair54.Window
open P512K Pair54 Pair54.Clip Pair54.Flow Pair54.Fold
open PDW.A91R15 in
def Middle15 : Prop :=
  PWS.ChkL 15 S12 S11 P11 ∧
  PWS.ChkL 15 S11 S10 P10 ∧
  PWS.ChkL 15 S10 S9 P9 ∧
  PWS.ChkL 15 S9 S8 P8 ∧
  PWS.ChkL 15 S8 S7 P7 ∧
  PWS.ChkL 15 S7 S6 P6 ∧
  PWS.ChkL 15 S6 S5 P5 ∧
  PWS.ChkL 15 S5 S4 P4 ∧
  PWS.ChkL 15 S4 S3 P3 ∧
  PWS.ChkL 15 S3 S2 P2 ∧
  PWS.ChkL 15 S2 S1 P1 ∧
  PWS.ChkL 15 S1 S0 P0
theorem hMiddle15 : Middle15 :=
  ⟨PDW.A91R15.chk11, PDW.A91R15.chk10, PDW.A91R15.chk9, PDW.A91R15.chk8, PDW.A91R15.chk7, PDW.A91R15.chk6, PDW.A91R15.chk5, PDW.A91R15.chk4, PDW.A91R15.chk3, PDW.A91R15.chk2, PDW.A91R15.chk1, PDW.A91R15.chk0⟩
theorem stateWide15 : StOk 15 PDW.A91R15.S0 Pair54.Wide.Lcr Pair54.Wide.Test15.c := by
  refine ⟨Pair54.Wide.Test15.hA, Pair54.Wide.Test15.hbW, Pair54.Wide.Test15.hbG, Pair54.Wide.Test15.hbX, Pair54.Wide.Test15.hbO, Pair54.Wide.Test15.hbH, Pair54.Wide.Test15.hbD, Pair54.Wide.Test15.hF1, Pair54.Wide.Test15.hF2, Pair54.Wide.Test15.hS1, Pair54.Wide.Test15.hS2, ?_, Pair54.Wide.Test15.hT, Pair54.Wide.Test15.hO, Pair54.Wide.Test15.hM, Pair54.Wide.Test15.hH, Pair54.Wide.Test15.hD, Pair54.Wide.Test15.hU⟩
  exact fun s hs => ⟨0, 16, by omega, by omega, Pair54.Wide.Test15.hd0⟩
theorem stateSplit15 : StOk 15 PDW.A91R15.S0 Pair54.Split.Lcr Pair54.Split.Test15.c := by
  refine ⟨Pair54.Split.Test15.hA, Pair54.Split.Test15.hbW, Pair54.Split.Test15.hbG, Pair54.Split.Test15.hbX, Pair54.Split.Test15.hbO, Pair54.Split.Test15.hbH, Pair54.Split.Test15.hbD, Pair54.Split.Test15.hF1, Pair54.Split.Test15.hF2, Pair54.Split.Test15.hS1, Pair54.Split.Test15.hS2, ?_, Pair54.Split.Test15.hT, Pair54.Split.Test15.hO, Pair54.Split.Test15.hM, Pair54.Split.Test15.hH, Pair54.Split.Test15.hD, Pair54.Split.Test15.hU⟩
  exact fun s hs => ⟨0, 16, by omega, by omega, Pair54.Split.Test15.hd0⟩
def Raw15 : Prop :=
  P512K.StOk 15 PDW.A91R15.S0 Pair54.Wide.Lcr Pair54.Wide.Test15.c ∧
  P512K.StOk 15 PDW.A91R15.S0 Pair54.Split.Lcr Pair54.Split.Test15.c ∧
  bd2 (2 ^ 112) PDW.A91R15.S0.E = true ∧
  ckV 15 PDW.A91R15.S0 Pair54.Wide.L0r = true ∧
  ckV 15 PDW.A91R15.S0 Pair54.Split.Test15.L0r = true ∧
  run2 15 8 PDW.A91R15.S0 Pair54.Split.Test15.L0r Pair54.Split.Test15.c.o [(1, Pair54.Groups.Lgr1, (source7 0 15).raw)] = true ∧
  run2 15 16 PDW.A91R15.S0 Pair54.Wide.L0r Pair54.Wide.Test15.c.o [(1, Pair54.Groups.Lgr1, (source7 1 15).raw)] = true ∧
  run2 15 16 PDW.A91R15.S0 Pair54.Wide.L0r Pair54.Wide.Test15.c.o [(2, Pair54.Wide.Lgr2, (source7 2 15).raw)] = true
theorem hRaw15 : Raw15 :=
  ⟨stateWide15, stateSplit15, Pair54.Wide.Test15.hE, Pair54.Wide.Test15.hV, Pair54.Split.Test15.hV, Pair54.Split.Test15.h16, Pair54.Wide.Test15.h32, Pair54.Wide.Test15.h64⟩
open PDW.A91R16 in
def Middle16 : Prop :=
  PWS.ChkL 16 S12 S11 P11 ∧
  PWS.ChkL 16 S11 S10 P10 ∧
  PWS.ChkL 16 S10 S9 P9 ∧
  PWS.ChkL 16 S9 S8 P8 ∧
  PWS.ChkL 16 S8 S7 P7 ∧
  PWS.ChkL 16 S7 S6 P6 ∧
  PWS.ChkL 16 S6 S5 P5 ∧
  PWS.ChkL 16 S5 S4 P4 ∧
  PWS.ChkL 16 S4 S3 P3 ∧
  PWS.ChkL 16 S3 S2 P2 ∧
  PWS.ChkL 16 S2 S1 P1 ∧
  PWS.ChkL 16 S1 S0 P0
theorem hMiddle16 : Middle16 :=
  ⟨PDW.A91R16.chk11, PDW.A91R16.chk10, PDW.A91R16.chk9, PDW.A91R16.chk8, PDW.A91R16.chk7, PDW.A91R16.chk6, PDW.A91R16.chk5, PDW.A91R16.chk4, PDW.A91R16.chk3, PDW.A91R16.chk2, PDW.A91R16.chk1, PDW.A91R16.chk0⟩
theorem stateWide16 : StOk 16 PDW.A91R16.S0 Pair54.Wide.Lcr Pair54.Wide.Test16.c := by
  refine ⟨Pair54.Wide.Test16.hA, Pair54.Wide.Test16.hbW, Pair54.Wide.Test16.hbG, Pair54.Wide.Test16.hbX, Pair54.Wide.Test16.hbO, Pair54.Wide.Test16.hbH, Pair54.Wide.Test16.hbD, Pair54.Wide.Test16.hF1, Pair54.Wide.Test16.hF2, Pair54.Wide.Test16.hS1, Pair54.Wide.Test16.hS2, ?_, Pair54.Wide.Test16.hT, Pair54.Wide.Test16.hO, Pair54.Wide.Test16.hM, Pair54.Wide.Test16.hH, Pair54.Wide.Test16.hD, Pair54.Wide.Test16.hU⟩
  exact fun s hs => ⟨0, 17, by omega, by omega, Pair54.Wide.Test16.hd0⟩
theorem stateSplit16 : StOk 16 PDW.A91R16.S0 Pair54.Split.Lcr Pair54.Split.Test16.c := by
  refine ⟨Pair54.Split.Test16.hA, Pair54.Split.Test16.hbW, Pair54.Split.Test16.hbG, Pair54.Split.Test16.hbX, Pair54.Split.Test16.hbO, Pair54.Split.Test16.hbH, Pair54.Split.Test16.hbD, Pair54.Split.Test16.hF1, Pair54.Split.Test16.hF2, Pair54.Split.Test16.hS1, Pair54.Split.Test16.hS2, ?_, Pair54.Split.Test16.hT, Pair54.Split.Test16.hO, Pair54.Split.Test16.hM, Pair54.Split.Test16.hH, Pair54.Split.Test16.hD, Pair54.Split.Test16.hU⟩
  exact fun s hs => ⟨0, 17, by omega, by omega, Pair54.Split.Test16.hd0⟩
def Raw16 : Prop :=
  P512K.StOk 16 PDW.A91R16.S0 Pair54.Wide.Lcr Pair54.Wide.Test16.c ∧
  P512K.StOk 16 PDW.A91R16.S0 Pair54.Split.Lcr Pair54.Split.Test16.c ∧
  bd2 (2 ^ 112) PDW.A91R16.S0.E = true ∧
  ckV 16 PDW.A91R16.S0 Pair54.Wide.L0r = true ∧
  ckV 16 PDW.A91R16.S0 Pair54.Split.Test16.L0r = true ∧
  run2 16 8 PDW.A91R16.S0 Pair54.Split.Test16.L0r Pair54.Split.Test16.c.o [(1, Pair54.Groups.Lgr1, (source7 0 16).raw)] = true ∧
  run2 16 16 PDW.A91R16.S0 Pair54.Wide.L0r Pair54.Wide.Test16.c.o [(1, Pair54.Groups.Lgr1, (source7 1 16).raw)] = true ∧
  run2 16 16 PDW.A91R16.S0 Pair54.Wide.L0r Pair54.Wide.Test16.c.o [(2, Pair54.Wide.Lgr2, (source7 2 16).raw)] = true
theorem hRaw16 : Raw16 :=
  ⟨stateWide16, stateSplit16, Pair54.Wide.Test16.hE, Pair54.Wide.Test16.hV, Pair54.Split.Test16.hV, Pair54.Split.Test16.h16, Pair54.Wide.Test16.h32, Pair54.Wide.Test16.h64⟩
open PDW.A91R17 in
def Middle17 : Prop :=
  PWS.ChkL 17 S12 S11 P11 ∧
  PWS.ChkL 17 S11 S10 P10 ∧
  PWS.ChkL 17 S10 S9 P9 ∧
  PWS.ChkL 17 S9 S8 P8 ∧
  PWS.ChkL 17 S8 S7 P7 ∧
  PWS.ChkL 17 S7 S6 P6 ∧
  PWS.ChkL 17 S6 S5 P5 ∧
  PWS.ChkL 17 S5 S4 P4 ∧
  PWS.ChkL 17 S4 S3 P3 ∧
  PWS.ChkL 17 S3 S2 P2 ∧
  PWS.ChkL 17 S2 S1 P1 ∧
  PWS.ChkL 17 S1 S0 P0
theorem hMiddle17 : Middle17 :=
  ⟨PDW.A91R17.chk11, PDW.A91R17.chk10, PDW.A91R17.chk9, PDW.A91R17.chk8, PDW.A91R17.chk7, PDW.A91R17.chk6, PDW.A91R17.chk5, PDW.A91R17.chk4, PDW.A91R17.chk3, PDW.A91R17.chk2, PDW.A91R17.chk1, PDW.A91R17.chk0⟩
theorem stateWide17 : StOk 17 PDW.A91R17.S0 Pair54.Wide.Lcr Pair54.Wide.Test17.c := by
  refine ⟨Pair54.Wide.Test17.hA, Pair54.Wide.Test17.hbW, Pair54.Wide.Test17.hbG, Pair54.Wide.Test17.hbX, Pair54.Wide.Test17.hbO, Pair54.Wide.Test17.hbH, Pair54.Wide.Test17.hbD, Pair54.Wide.Test17.hF1, Pair54.Wide.Test17.hF2, Pair54.Wide.Test17.hS1, Pair54.Wide.Test17.hS2, ?_, Pair54.Wide.Test17.hT, Pair54.Wide.Test17.hO, Pair54.Wide.Test17.hM, Pair54.Wide.Test17.hH, Pair54.Wide.Test17.hD, Pair54.Wide.Test17.hU⟩
  exact fun s hs => ⟨0, 18, by omega, by omega, Pair54.Wide.Test17.hd0⟩
theorem stateSplit17 : StOk 17 PDW.A91R17.S0 Pair54.Split.Lcr Pair54.Split.Test17.c := by
  refine ⟨Pair54.Split.Test17.hA, Pair54.Split.Test17.hbW, Pair54.Split.Test17.hbG, Pair54.Split.Test17.hbX, Pair54.Split.Test17.hbO, Pair54.Split.Test17.hbH, Pair54.Split.Test17.hbD, Pair54.Split.Test17.hF1, Pair54.Split.Test17.hF2, Pair54.Split.Test17.hS1, Pair54.Split.Test17.hS2, ?_, Pair54.Split.Test17.hT, Pair54.Split.Test17.hO, Pair54.Split.Test17.hM, Pair54.Split.Test17.hH, Pair54.Split.Test17.hD, Pair54.Split.Test17.hU⟩
  exact fun s hs => ⟨0, 18, by omega, by omega, Pair54.Split.Test17.hd0⟩
open Pair54.Split Pair54.Split.Test17 in
def Dominates17 : Prop :=
  raises Pair54.Split.Kh0 Pair54.Split.Test17.raised0 = true ∧
  raises Pair54.Split.Kh1 Pair54.Split.Test17.raised1 = true ∧
  raises Pair54.Split.Kh2 Pair54.Split.Test17.raised2 = true ∧
  raises Pair54.Split.Kh3 Pair54.Split.Test17.raised3 = true ∧
  raises Pair54.Split.Kh4 Pair54.Split.Test17.raised4 = true
def Raw17 : Prop :=
  P512K.StOk 17 PDW.A91R17.S0 Pair54.Wide.Lcr Pair54.Wide.Test17.c ∧
  P512K.StOk 17 PDW.A91R17.S0 Pair54.Split.Lcr Pair54.Split.Test17.c ∧
  bd2 (2 ^ 112) PDW.A91R17.S0.E = true ∧
  ckV 17 PDW.A91R17.S0 Pair54.Wide.L0r = true ∧
  ckV 17 PDW.A91R17.S0 Pair54.Split.Test17.L0r = true ∧
  run2 17 8 PDW.A91R17.S0 Pair54.Split.Test17.L0r Pair54.Split.Test17.c.o [(1, Pair54.Groups.Lgr1, (source7 0 17).raw)] = true ∧
  run2 17 16 PDW.A91R17.S0 Pair54.Wide.L0r Pair54.Wide.Test17.c.o [(1, Pair54.Groups.Lgr1, (source7 1 17).raw)] = true ∧
  run2 17 16 PDW.A91R17.S0 Pair54.Wide.L0r Pair54.Wide.Test17.c.o [(2, Pair54.Wide.Lgr2, (source7 2 17).raw)] = true
theorem hRaw17 : Raw17 :=
  ⟨stateWide17, stateSplit17, Pair54.Wide.Test17.hE, Pair54.Wide.Test17.hV, Pair54.Split.Test17.hV, Pair54.Split.Test17.h16, Pair54.Wide.Test17.h32, Pair54.Wide.Test17.h64⟩
open PDW.A91R18 in
def Middle18 : Prop :=
  PWS.ChkL 18 S12 S11 P11 ∧
  PWS.ChkL 18 S11 S10 P10 ∧
  PWS.ChkL 18 S10 S9 P9 ∧
  PWS.ChkL 18 S9 S8 P8 ∧
  PWS.ChkL 18 S8 S7 P7 ∧
  PWS.ChkL 18 S7 S6 P6 ∧
  PWS.ChkL 18 S6 S5 P5 ∧
  PWS.ChkL 18 S5 S4 P4 ∧
  PWS.ChkL 18 S4 S3 P3 ∧
  PWS.ChkL 18 S3 S2 P2 ∧
  PWS.ChkL 18 S2 S1 P1 ∧
  PWS.ChkL 18 S1 S0 P0
theorem hMiddle18 : Middle18 :=
  ⟨PDW.A91R18.chk11, PDW.A91R18.chk10, PDW.A91R18.chk9, PDW.A91R18.chk8, PDW.A91R18.chk7, PDW.A91R18.chk6, PDW.A91R18.chk5, PDW.A91R18.chk4, PDW.A91R18.chk3, PDW.A91R18.chk2, PDW.A91R18.chk1, PDW.A91R18.chk0⟩
theorem stateWide18 : StOk 18 PDW.A91R18.S0 Pair54.Wide.Lcr Pair54.Wide.Test18.c := by
  refine ⟨Pair54.Wide.Test18.hA, Pair54.Wide.Test18.hbW, Pair54.Wide.Test18.hbG, Pair54.Wide.Test18.hbX, Pair54.Wide.Test18.hbO, Pair54.Wide.Test18.hbH, Pair54.Wide.Test18.hbD, Pair54.Wide.Test18.hF1, Pair54.Wide.Test18.hF2, Pair54.Wide.Test18.hS1, Pair54.Wide.Test18.hS2, ?_, Pair54.Wide.Test18.hT, Pair54.Wide.Test18.hO, Pair54.Wide.Test18.hM, Pair54.Wide.Test18.hH, Pair54.Wide.Test18.hD, Pair54.Wide.Test18.hU⟩
  exact fun s hs => ⟨0, 19, by omega, by omega, Pair54.Wide.Test18.hd0⟩
theorem stateSplit18 : StOk 18 PDW.A91R18.S0 Pair54.Split.Lcr Pair54.Split.Test18.c := by
  refine ⟨Pair54.Split.Test18.hA, Pair54.Split.Test18.hbW, Pair54.Split.Test18.hbG, Pair54.Split.Test18.hbX, Pair54.Split.Test18.hbO, Pair54.Split.Test18.hbH, Pair54.Split.Test18.hbD, Pair54.Split.Test18.hF1, Pair54.Split.Test18.hF2, Pair54.Split.Test18.hS1, Pair54.Split.Test18.hS2, ?_, Pair54.Split.Test18.hT, Pair54.Split.Test18.hO, Pair54.Split.Test18.hM, Pair54.Split.Test18.hH, Pair54.Split.Test18.hD, Pair54.Split.Test18.hU⟩
  exact fun s hs => ⟨0, 19, by omega, by omega, Pair54.Split.Test18.hd0⟩
def Raw18 : Prop :=
  P512K.StOk 18 PDW.A91R18.S0 Pair54.Wide.Lcr Pair54.Wide.Test18.c ∧
  P512K.StOk 18 PDW.A91R18.S0 Pair54.Split.Lcr Pair54.Split.Test18.c ∧
  bd2 (2 ^ 112) PDW.A91R18.S0.E = true ∧
  ckV 18 PDW.A91R18.S0 Pair54.Wide.L0r = true ∧
  ckV 18 PDW.A91R18.S0 Pair54.Split.Test18.L0r = true ∧
  run2 18 8 PDW.A91R18.S0 Pair54.Split.Test18.L0r Pair54.Split.Test18.c.o [(1, Pair54.Groups.Lgr1, (source7 0 18).raw)] = true ∧
  run2 18 16 PDW.A91R18.S0 Pair54.Wide.L0r Pair54.Wide.Test18.c.o [(1, Pair54.Groups.Lgr1, (source7 1 18).raw)] = true ∧
  run2 18 16 PDW.A91R18.S0 Pair54.Wide.L0r Pair54.Wide.Test18.c.o [(2, Pair54.Wide.Lgr2, (source7 2 18).raw)] = true
theorem hRaw18 : Raw18 :=
  ⟨stateWide18, stateSplit18, Pair54.Wide.Test18.hE, Pair54.Wide.Test18.hV, Pair54.Split.Test18.hV, Pair54.Split.Test18.h16, Pair54.Wide.Test18.h32, Pair54.Wide.Test18.h64⟩
end Pair54.Window
