-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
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
end Pair54.Window
