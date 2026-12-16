-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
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
open Pair54.Stripe in
def Early5 : Prop :=
  same (unpackLaw Packed.Fine2a0) Fine2a0 = true ∧
  same (unpackLaw Packed.Fine2a1) Fine2a1 = true ∧
  same (unpackLaw Packed.Fine2a2) Fine2a2 = true ∧
  same (unpackLaw Packed.Fine2a3) Fine2a3 = true ∧
  same (unpackLaw Packed.Fine1a0) Fine1a0 = true ∧
  same (unpackLaw Packed.Fine1a1) Fine1a1 = true ∧
  same (unpackLaw Packed.Fine1a2) Fine1a2 = true ∧
  same (unpackLaw Packed.Fine1a3) Fine1a3 = true ∧
  same (unpackLaw Packed.Fine0a0) Fine0a0 = true ∧
  same (unpackLaw Packed.Fine0a1) Fine0a1 = true ∧
  same (unpackLaw Packed.Fine0a2) Fine0a2 = true ∧
  same (unpackLaw Packed.Fine0a3) Fine0a3 = true ∧
  same (unpackLaw Packed.Fork2a0) Fork2a0 = true ∧
  same (unpackLaw Packed.Fork2a1) Fork2a1 = true ∧
  same (unpackLaw Packed.Fork2a2) Fork2a2 = true ∧
  same (unpackLaw Packed.Fork2a3) Fork2a3 = true ∧
  same (unpackLaw Packed.Fork0a0) Fork0a0 = true ∧
  same (unpackLaw Packed.Fork0a1) Fork0a1 = true ∧
  same (unpackLaw Packed.Fork0a2) Fork0a2 = true ∧
  same (unpackLaw Packed.Fork0a3) Fork0a3 = true
theorem hEarly5 : Early5 :=
  ⟨Pair54.Stripe.eqFine2a0, Pair54.Stripe.eqFine2a1, Pair54.Stripe.eqFine2a2, Pair54.Stripe.eqFine2a3, Pair54.Stripe.eqFine1a0, Pair54.Stripe.eqFine1a1, Pair54.Stripe.eqFine1a2, Pair54.Stripe.eqFine1a3, Pair54.Stripe.eqFine0a0, Pair54.Stripe.eqFine0a1, Pair54.Stripe.eqFine0a2, Pair54.Stripe.eqFine0a3, Pair54.Stripe.eqFork2a0, Pair54.Stripe.eqFork2a1, Pair54.Stripe.eqFork2a2, Pair54.Stripe.eqFork2a3, Pair54.Stripe.eqFork0a0, Pair54.Stripe.eqFork0a1, Pair54.Stripe.eqFork0a2, Pair54.Stripe.eqFork0a3⟩
open Pair54.Packed in
def Shared5 : Prop :=
  same T14r Pair54.Split.T14r = true ∧
  same T8r Pair54.Split.T8r = true ∧
  same S14r Pair54.Split.S14r = true ∧
  same S8r Pair54.Split.S8r = true
theorem hShared5 : Shared5 :=
  ⟨Pair54.Packed.eqT14r, Pair54.Packed.eqT8r, Pair54.Packed.eqS14r, Pair54.Packed.eqS8r⟩
open Pair54.Stripe.Q1.Fine2 in
def Fine2Q1 : Prop :=
  same (cells 1 7 fun a b _ => atH base a b 0) v0 = true ∧
  same (Stripe.step 1 7 79 law v0) v1 = true ∧
  same (Stripe.step 1 7 79 law v1) v2 = true ∧
  same (Stripe.step 1 7 79 law v2) v3 = true ∧
  same (Stripe.step 1 7 79 law v3) v4 = true ∧
  same (Stripe.step 1 7 79 law v4) v5 = true ∧
  same (Stripe.step 1 7 79 law v5) v6 = true ∧
  same (Stripe.step 1 7 79 law v6) v7 = true ∧
  same (Stripe.step 1 7 79 law v7) v8 = true ∧
  same (Stripe.step 1 7 79 law v8) v9 = true ∧
  same (Stripe.step 1 7 79 law v9) v10 = true ∧
  same (Stripe.step 1 7 79 law v10) v11 = true ∧
  same (Stripe.step 1 7 79 law v11) v12 = true
theorem hFine2Q1 : Fine2Q1 :=
  ⟨Pair54.Stripe.Q1.Fine2.initOK, Pair54.Stripe.Q1.Fine2.m1, Pair54.Stripe.Q1.Fine2.m2, Pair54.Stripe.Q1.Fine2.m3, Pair54.Stripe.Q1.Fine2.m4, Pair54.Stripe.Q1.Fine2.m5, Pair54.Stripe.Q1.Fine2.m6, Pair54.Stripe.Q1.Fine2.m7, Pair54.Stripe.Q1.Fine2.m8, Pair54.Stripe.Q1.Fine2.m9, Pair54.Stripe.Q1.Fine2.m10, Pair54.Stripe.Q1.Fine2.m11, Pair54.Stripe.Q1.Fine2.m12⟩
open Pair54.Stripe.Q1.Fine1 in
def Fine1Q1 : Prop :=
  same (cells 1 7 fun a b _ => atH base a b 0) v0 = true ∧
  same (Stripe.step 1 7 79 law v0) v1 = true ∧
  same (Stripe.step 1 7 79 law v1) v2 = true ∧
  same (Stripe.step 1 7 79 law v2) v3 = true ∧
  same (Stripe.step 1 7 79 law v3) v4 = true ∧
  same (Stripe.step 1 7 79 law v4) v5 = true ∧
  same (Stripe.step 1 7 79 law v5) v6 = true ∧
  same (Stripe.step 1 7 79 law v6) v7 = true ∧
  same (Stripe.step 1 7 79 law v7) v8 = true ∧
  same (Stripe.step 1 7 79 law v8) v9 = true ∧
  same (Stripe.step 1 7 79 law v9) v10 = true ∧
  same (Stripe.step 1 7 79 law v10) v11 = true ∧
  same (Stripe.step 1 7 79 law v11) v12 = true
theorem hFine1Q1 : Fine1Q1 :=
  ⟨Pair54.Stripe.Q1.Fine1.initOK, Pair54.Stripe.Q1.Fine1.m1, Pair54.Stripe.Q1.Fine1.m2, Pair54.Stripe.Q1.Fine1.m3, Pair54.Stripe.Q1.Fine1.m4, Pair54.Stripe.Q1.Fine1.m5, Pair54.Stripe.Q1.Fine1.m6, Pair54.Stripe.Q1.Fine1.m7, Pair54.Stripe.Q1.Fine1.m8, Pair54.Stripe.Q1.Fine1.m9, Pair54.Stripe.Q1.Fine1.m10, Pair54.Stripe.Q1.Fine1.m11, Pair54.Stripe.Q1.Fine1.m12⟩
open Pair54.Stripe.Q1.Fine0 in
def Fine0Q1 : Prop :=
  same (cells 1 7 fun a b _ => atH base a b 0) v0 = true ∧
  same (Stripe.step 1 7 79 law v0) v1 = true ∧
  same (Stripe.step 1 7 79 law v1) v2 = true ∧
  same (Stripe.step 1 7 79 law v2) v3 = true ∧
  same (Stripe.step 1 7 79 law v3) v4 = true ∧
  same (Stripe.step 1 7 79 law v4) v5 = true ∧
  same (Stripe.step 1 7 79 law v5) v6 = true ∧
  same (Stripe.step 1 7 79 law v6) v7 = true ∧
  same (Stripe.step 1 7 79 law v7) v8 = true ∧
  same (Stripe.step 1 7 79 law v8) v9 = true ∧
  same (Stripe.step 1 7 79 law v9) v10 = true ∧
  same (Stripe.step 1 7 79 law v10) v11 = true ∧
  same (Stripe.step 1 7 79 law v11) v12 = true
theorem hFine0Q1 : Fine0Q1 :=
  ⟨Pair54.Stripe.Q1.Fine0.initOK, Pair54.Stripe.Q1.Fine0.m1, Pair54.Stripe.Q1.Fine0.m2, Pair54.Stripe.Q1.Fine0.m3, Pair54.Stripe.Q1.Fine0.m4, Pair54.Stripe.Q1.Fine0.m5, Pair54.Stripe.Q1.Fine0.m6, Pair54.Stripe.Q1.Fine0.m7, Pair54.Stripe.Q1.Fine0.m8, Pair54.Stripe.Q1.Fine0.m9, Pair54.Stripe.Q1.Fine0.m10, Pair54.Stripe.Q1.Fine0.m11, Pair54.Stripe.Q1.Fine0.m12⟩
open Pair54.Stripe.Q1 in
def Route2Q1 : Prop :=
  verifyFine Fine2.val2 2 (source5 2 1).bins = true ∧
  verifyFine Fine0.val2 0 (source5 2 1).bins = true ∧
  verifyFine Fine1.val2 1 (source5 2 1).bins = true ∧
  (source5 2 1).raw = 0
theorem hRoute2Q1 : Route2Q1 :=
  ⟨Pair54.Stripe.Q1.point22, Pair54.Stripe.Q1.point20, Pair54.Stripe.Q1.point21, rfl⟩
open Pair54.Stripe.Q1 in
def Route1Q1 : Prop :=
  verifyFine Fine2.val1 2 (source5 1 1).bins = true ∧
  verifyFine Fine0.val1 0 (source5 1 1).bins = true ∧
  verifyFine Fine1.val1 1 (source5 1 1).bins = true ∧
  (source5 1 1).raw = 0
theorem hRoute1Q1 : Route1Q1 :=
  ⟨Pair54.Stripe.Q1.point12, Pair54.Stripe.Q1.point10, Pair54.Stripe.Q1.point11, rfl⟩
open Pair54.Stripe.Q1 in
def Route0Q1 : Prop :=
  verifyFine Fine2.val0 2 (source5 0 1).bins = true ∧
  verifyFine Fine0.val0 0 (source5 0 1).bins = true ∧
  verifyFine Fine1.val0 1 (source5 0 1).bins = true ∧
  (source5 0 1).raw = 0
theorem hRoute0Q1 : Route0Q1 :=
  ⟨Pair54.Stripe.Q1.point02, Pair54.Stripe.Q1.point00, Pair54.Stripe.Q1.point01, rfl⟩
open Pair54.Stripe.Q2.Fine2 in
def Fine2Q2 : Prop :=
  same (cells 2 7 fun a b _ => atH base a b 0) v0 = true ∧
  same (Stripe.step 2 7 79 law v0) v1 = true ∧
  same (Stripe.step 2 7 79 law v1) v2 = true ∧
  same (Stripe.step 2 7 79 law v2) v3 = true ∧
  same (Stripe.step 2 7 79 law v3) v4 = true ∧
  same (Stripe.step 2 7 79 law v4) v5 = true ∧
  same (Stripe.step 2 7 79 law v5) v6 = true ∧
  same (Stripe.step 2 7 79 law v6) v7 = true ∧
  same (Stripe.step 2 7 79 law v7) v8 = true ∧
  same (Stripe.step 2 7 79 law v8) v9 = true ∧
  same (Stripe.step 2 7 79 law v9) v10 = true ∧
  same (Stripe.step 2 7 79 law v10) v11 = true ∧
  same (Stripe.step 2 7 79 law v11) v12 = true
theorem hFine2Q2 : Fine2Q2 :=
  ⟨Pair54.Stripe.Q2.Fine2.initOK, Pair54.Stripe.Q2.Fine2.m1, Pair54.Stripe.Q2.Fine2.m2, Pair54.Stripe.Q2.Fine2.m3, Pair54.Stripe.Q2.Fine2.m4, Pair54.Stripe.Q2.Fine2.m5, Pair54.Stripe.Q2.Fine2.m6, Pair54.Stripe.Q2.Fine2.m7, Pair54.Stripe.Q2.Fine2.m8, Pair54.Stripe.Q2.Fine2.m9, Pair54.Stripe.Q2.Fine2.m10, Pair54.Stripe.Q2.Fine2.m11, Pair54.Stripe.Q2.Fine2.m12⟩
open Pair54.Stripe.Q2.Fine1 in
def Fine1Q2 : Prop :=
  same (cells 2 7 fun a b _ => atH base a b 0) v0 = true ∧
  same (Stripe.step 2 7 79 law v0) v1 = true ∧
  same (Stripe.step 2 7 79 law v1) v2 = true ∧
  same (Stripe.step 2 7 79 law v2) v3 = true ∧
  same (Stripe.step 2 7 79 law v3) v4 = true ∧
  same (Stripe.step 2 7 79 law v4) v5 = true ∧
  same (Stripe.step 2 7 79 law v5) v6 = true ∧
  same (Stripe.step 2 7 79 law v6) v7 = true ∧
  same (Stripe.step 2 7 79 law v7) v8 = true ∧
  same (Stripe.step 2 7 79 law v8) v9 = true ∧
  same (Stripe.step 2 7 79 law v9) v10 = true ∧
  same (Stripe.step 2 7 79 law v10) v11 = true ∧
  same (Stripe.step 2 7 79 law v11) v12 = true
theorem hFine1Q2 : Fine1Q2 :=
  ⟨Pair54.Stripe.Q2.Fine1.initOK, Pair54.Stripe.Q2.Fine1.m1, Pair54.Stripe.Q2.Fine1.m2, Pair54.Stripe.Q2.Fine1.m3, Pair54.Stripe.Q2.Fine1.m4, Pair54.Stripe.Q2.Fine1.m5, Pair54.Stripe.Q2.Fine1.m6, Pair54.Stripe.Q2.Fine1.m7, Pair54.Stripe.Q2.Fine1.m8, Pair54.Stripe.Q2.Fine1.m9, Pair54.Stripe.Q2.Fine1.m10, Pair54.Stripe.Q2.Fine1.m11, Pair54.Stripe.Q2.Fine1.m12⟩
open Pair54.Stripe.Q2.Fine0 in
def Fine0Q2 : Prop :=
  same (cells 2 7 fun a b _ => atH base a b 0) v0 = true ∧
  same (Stripe.step 2 7 79 law v0) v1 = true ∧
  same (Stripe.step 2 7 79 law v1) v2 = true ∧
  same (Stripe.step 2 7 79 law v2) v3 = true ∧
  same (Stripe.step 2 7 79 law v3) v4 = true ∧
  same (Stripe.step 2 7 79 law v4) v5 = true ∧
  same (Stripe.step 2 7 79 law v5) v6 = true ∧
  same (Stripe.step 2 7 79 law v6) v7 = true ∧
  same (Stripe.step 2 7 79 law v7) v8 = true ∧
  same (Stripe.step 2 7 79 law v8) v9 = true ∧
  same (Stripe.step 2 7 79 law v9) v10 = true ∧
  same (Stripe.step 2 7 79 law v10) v11 = true ∧
  same (Stripe.step 2 7 79 law v11) v12 = true
theorem hFine0Q2 : Fine0Q2 :=
  ⟨Pair54.Stripe.Q2.Fine0.initOK, Pair54.Stripe.Q2.Fine0.m1, Pair54.Stripe.Q2.Fine0.m2, Pair54.Stripe.Q2.Fine0.m3, Pair54.Stripe.Q2.Fine0.m4, Pair54.Stripe.Q2.Fine0.m5, Pair54.Stripe.Q2.Fine0.m6, Pair54.Stripe.Q2.Fine0.m7, Pair54.Stripe.Q2.Fine0.m8, Pair54.Stripe.Q2.Fine0.m9, Pair54.Stripe.Q2.Fine0.m10, Pair54.Stripe.Q2.Fine0.m11, Pair54.Stripe.Q2.Fine0.m12⟩
open Pair54.Stripe.Q2.Fork0 in
def Fork0Q2 : Prop :=
  same (cells 2 5 fun a b _ => atH base a b 0) v0 = true ∧
  same (Stripe.step 2 5 28 law v0) v1 = true ∧
  same (Stripe.step 2 5 28 law v1) v2 = true ∧
  same (Stripe.step 2 5 28 law v2) v3 = true ∧
  same (Stripe.step 2 5 28 law v3) v4 = true ∧
  same (Stripe.step 2 5 28 law v4) v5 = true ∧
  same (Stripe.step 2 5 28 law v5) v6 = true ∧
  same (Stripe.step 2 5 28 law v6) v7 = true ∧
  same (Stripe.step 2 5 28 law v7) v8 = true ∧
  same (Stripe.step 2 5 28 law v8) v9 = true ∧
  same (Stripe.step 2 5 28 law v9) v10 = true ∧
  same (Stripe.step 2 5 28 law v10) v11 = true
theorem hFork0Q2 : Fork0Q2 :=
  ⟨Pair54.Stripe.Q2.Fork0.initOK, Pair54.Stripe.Q2.Fork0.m1, Pair54.Stripe.Q2.Fork0.m2, Pair54.Stripe.Q2.Fork0.m3, Pair54.Stripe.Q2.Fork0.m4, Pair54.Stripe.Q2.Fork0.m5, Pair54.Stripe.Q2.Fork0.m6, Pair54.Stripe.Q2.Fork0.m7, Pair54.Stripe.Q2.Fork0.m8, Pair54.Stripe.Q2.Fork0.m9, Pair54.Stripe.Q2.Fork0.m10, Pair54.Stripe.Q2.Fork0.m11⟩
open Pair54.Stripe.Q2.Fork2 in
def Fork2Q2 : Prop :=
  same (cells 2 5 fun a b _ => atH base a b 0) v0 = true ∧
  same (Stripe.step 2 5 28 law v0) v1 = true ∧
  same (Stripe.step 2 5 28 law v1) v2 = true ∧
  same (Stripe.step 2 5 28 law v2) v3 = true ∧
  same (Stripe.step 2 5 28 law v3) v4 = true ∧
  same (Stripe.step 2 5 28 law v4) v5 = true ∧
  same (Stripe.step 2 5 28 law v5) v6 = true ∧
  same (Stripe.step 2 5 28 law v6) v7 = true ∧
  same (Stripe.step 2 5 28 law v7) v8 = true ∧
  same (Stripe.step 2 5 28 law v8) v9 = true ∧
  same (Stripe.step 2 5 28 law v9) v10 = true ∧
  same (Stripe.step 2 5 28 law v10) v11 = true
theorem hFork2Q2 : Fork2Q2 :=
  ⟨Pair54.Stripe.Q2.Fork2.initOK, Pair54.Stripe.Q2.Fork2.m1, Pair54.Stripe.Q2.Fork2.m2, Pair54.Stripe.Q2.Fork2.m3, Pair54.Stripe.Q2.Fork2.m4, Pair54.Stripe.Q2.Fork2.m5, Pair54.Stripe.Q2.Fork2.m6, Pair54.Stripe.Q2.Fork2.m7, Pair54.Stripe.Q2.Fork2.m8, Pair54.Stripe.Q2.Fork2.m9, Pair54.Stripe.Q2.Fork2.m10, Pair54.Stripe.Q2.Fork2.m11⟩
open Pair54.Stripe.Q2 in
def Route2Q2 : Prop :=
  verifyFine Fine2.val2 2 (source5 2 2).bins = true ∧
  verifyFine Fine0.val2 0 (source5 2 2).bins = true ∧
  verifyFine Fine1.val2 1 (source5 2 2).bins = true ∧
  verifyFork Fork0.val2 Fork2.val2 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,2,3,4,5,6,7,8] (source5 2 2).fork = true ∧
  equalCells R2U64bill (source5 2 2).next2 = true ∧
  equalCells R3U64bill (source5 2 2).next3 = true
theorem hRoute2Q2 : Route2Q2 :=
  ⟨Pair54.Stripe.Q2.point22, Pair54.Stripe.Q2.point20, Pair54.Stripe.Q2.point21, Pair54.Stripe.Q2.fork2, Pair54.Stripe.Q2.R2U64loss, Pair54.Stripe.Q2.R3U64loss⟩
open Pair54.Stripe.Q2 in
def Route1Q2 : Prop :=
  verifyFine Fine2.val1 2 (source5 1 2).bins = true ∧
  verifyFine Fine0.val1 0 (source5 1 2).bins = true ∧
  verifyFine Fine1.val1 1 (source5 1 2).bins = true ∧
  verifyFork Fork0.val1 Fork2.val1 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,2,3,4,5,6,7,8] (source5 1 2).fork = true ∧
  equalCells R2U32bill (source5 1 2).next2 = true ∧
  equalCells R3U32bill (source5 1 2).next3 = true
theorem hRoute1Q2 : Route1Q2 :=
  ⟨Pair54.Stripe.Q2.point12, Pair54.Stripe.Q2.point10, Pair54.Stripe.Q2.point11, Pair54.Stripe.Q2.fork1, Pair54.Stripe.Q2.R2U32loss, Pair54.Stripe.Q2.R3U32loss⟩
open Pair54.Stripe.Q2 in
def Route0Q2 : Prop :=
  verifyFine Fine2.val0 2 (source5 0 2).bins = true ∧
  verifyFine Fine0.val0 0 (source5 0 2).bins = true ∧
  verifyFine Fine1.val0 1 (source5 0 2).bins = true ∧
  verifyFork Fork0.val0 Fork2.val0 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,2,3,4,5,6,7,8] (source5 0 2).fork = true ∧
  equalCells R2U16bill (source5 0 2).next2 = true ∧
  equalCells R3U16bill (source5 0 2).next3 = true
theorem hRoute0Q2 : Route0Q2 :=
  ⟨Pair54.Stripe.Q2.point02, Pair54.Stripe.Q2.point00, Pair54.Stripe.Q2.point01, Pair54.Stripe.Q2.fork0, Pair54.Stripe.Q2.R2U16loss, Pair54.Stripe.Q2.R3U16loss⟩
open Pair54.Stripe.Q14.Fine2 in
def Fine2Q14 : Prop :=
  same (cells 14 7 fun a b _ => atH base a b 0) v0 = true ∧
  same (Stripe.step 14 7 79 law v0) v1 = true ∧
  same (Stripe.step 14 7 79 law v1) v2 = true ∧
  same (Stripe.step 14 7 79 law v2) v3 = true ∧
  same (Stripe.step 14 7 79 law v3) v4 = true ∧
  same (Stripe.step 14 7 79 law v4) v5 = true ∧
  same (Stripe.step 14 7 79 law v5) v6 = true ∧
  same (Stripe.step 14 7 79 law v6) v7 = true ∧
  same (Stripe.step 14 7 79 law v7) v8 = true ∧
  same (Stripe.step 14 7 79 law v8) v9 = true ∧
  same (Stripe.step 14 7 79 law v9) v10 = true ∧
  same (Stripe.step 14 7 79 law v10) v11 = true ∧
  same (Stripe.step 14 7 79 law v11) v12 = true
theorem hFine2Q14 : Fine2Q14 :=
  ⟨Pair54.Stripe.Q14.Fine2.initOK, Pair54.Stripe.Q14.Fine2.m1, Pair54.Stripe.Q14.Fine2.m2, Pair54.Stripe.Q14.Fine2.m3, Pair54.Stripe.Q14.Fine2.m4, Pair54.Stripe.Q14.Fine2.m5, Pair54.Stripe.Q14.Fine2.m6, Pair54.Stripe.Q14.Fine2.m7, Pair54.Stripe.Q14.Fine2.m8, Pair54.Stripe.Q14.Fine2.m9, Pair54.Stripe.Q14.Fine2.m10, Pair54.Stripe.Q14.Fine2.m11, Pair54.Stripe.Q14.Fine2.m12⟩
open Pair54.Stripe.Q14.Fine1 in
def Fine1Q14 : Prop :=
  same (cells 14 7 fun a b _ => atH base a b 0) v0 = true ∧
  same (Stripe.step 14 7 79 law v0) v1 = true ∧
  same (Stripe.step 14 7 79 law v1) v2 = true ∧
  same (Stripe.step 14 7 79 law v2) v3 = true ∧
  same (Stripe.step 14 7 79 law v3) v4 = true ∧
  same (Stripe.step 14 7 79 law v4) v5 = true ∧
  same (Stripe.step 14 7 79 law v5) v6 = true ∧
  same (Stripe.step 14 7 79 law v6) v7 = true ∧
  same (Stripe.step 14 7 79 law v7) v8 = true ∧
  same (Stripe.step 14 7 79 law v8) v9 = true ∧
  same (Stripe.step 14 7 79 law v9) v10 = true ∧
  same (Stripe.step 14 7 79 law v10) v11 = true ∧
  same (Stripe.step 14 7 79 law v11) v12 = true
theorem hFine1Q14 : Fine1Q14 :=
  ⟨Pair54.Stripe.Q14.Fine1.initOK, Pair54.Stripe.Q14.Fine1.m1, Pair54.Stripe.Q14.Fine1.m2, Pair54.Stripe.Q14.Fine1.m3, Pair54.Stripe.Q14.Fine1.m4, Pair54.Stripe.Q14.Fine1.m5, Pair54.Stripe.Q14.Fine1.m6, Pair54.Stripe.Q14.Fine1.m7, Pair54.Stripe.Q14.Fine1.m8, Pair54.Stripe.Q14.Fine1.m9, Pair54.Stripe.Q14.Fine1.m10, Pair54.Stripe.Q14.Fine1.m11, Pair54.Stripe.Q14.Fine1.m12⟩
open Pair54.Stripe.Q14.Fine0 in
def Fine0Q14 : Prop :=
  same (cells 14 7 fun a b _ => atH base a b 0) v0 = true ∧
  same (Stripe.step 14 7 79 law v0) v1 = true ∧
  same (Stripe.step 14 7 79 law v1) v2 = true ∧
  same (Stripe.step 14 7 79 law v2) v3 = true ∧
  same (Stripe.step 14 7 79 law v3) v4 = true ∧
  same (Stripe.step 14 7 79 law v4) v5 = true ∧
  same (Stripe.step 14 7 79 law v5) v6 = true ∧
  same (Stripe.step 14 7 79 law v6) v7 = true ∧
  same (Stripe.step 14 7 79 law v7) v8 = true ∧
  same (Stripe.step 14 7 79 law v8) v9 = true ∧
  same (Stripe.step 14 7 79 law v9) v10 = true ∧
  same (Stripe.step 14 7 79 law v10) v11 = true ∧
  same (Stripe.step 14 7 79 law v11) v12 = true
theorem hFine0Q14 : Fine0Q14 :=
  ⟨Pair54.Stripe.Q14.Fine0.initOK, Pair54.Stripe.Q14.Fine0.m1, Pair54.Stripe.Q14.Fine0.m2, Pair54.Stripe.Q14.Fine0.m3, Pair54.Stripe.Q14.Fine0.m4, Pair54.Stripe.Q14.Fine0.m5, Pair54.Stripe.Q14.Fine0.m6, Pair54.Stripe.Q14.Fine0.m7, Pair54.Stripe.Q14.Fine0.m8, Pair54.Stripe.Q14.Fine0.m9, Pair54.Stripe.Q14.Fine0.m10, Pair54.Stripe.Q14.Fine0.m11, Pair54.Stripe.Q14.Fine0.m12⟩
open Pair54.Stripe.Q14.Fork0 in
def Fork0Q14 : Prop :=
  same (cells 14 5 fun a b _ => atH base a b 0) v0 = true ∧
  same (Stripe.step 14 5 28 law v0) v1 = true ∧
  same (Stripe.step 14 5 28 law v1) v2 = true ∧
  same (Stripe.step 14 5 28 law v2) v3 = true ∧
  same (Stripe.step 14 5 28 law v3) v4 = true ∧
  same (Stripe.step 14 5 28 law v4) v5 = true ∧
  same (Stripe.step 14 5 28 law v5) v6 = true ∧
  same (Stripe.step 14 5 28 law v6) v7 = true ∧
  same (Stripe.step 14 5 28 law v7) v8 = true ∧
  same (Stripe.step 14 5 28 law v8) v9 = true ∧
  same (Stripe.step 14 5 28 law v9) v10 = true ∧
  same (Stripe.step 14 5 28 law v10) v11 = true
theorem hFork0Q14 : Fork0Q14 :=
  ⟨Pair54.Stripe.Q14.Fork0.initOK, Pair54.Stripe.Q14.Fork0.m1, Pair54.Stripe.Q14.Fork0.m2, Pair54.Stripe.Q14.Fork0.m3, Pair54.Stripe.Q14.Fork0.m4, Pair54.Stripe.Q14.Fork0.m5, Pair54.Stripe.Q14.Fork0.m6, Pair54.Stripe.Q14.Fork0.m7, Pair54.Stripe.Q14.Fork0.m8, Pair54.Stripe.Q14.Fork0.m9, Pair54.Stripe.Q14.Fork0.m10, Pair54.Stripe.Q14.Fork0.m11⟩
open Pair54.Stripe.Q14.Fork2 in
def Fork2Q14 : Prop :=
  same (cells 14 5 fun a b _ => atH base a b 0) v0 = true ∧
  same (Stripe.step 14 5 28 law v0) v1 = true ∧
  same (Stripe.step 14 5 28 law v1) v2 = true ∧
  same (Stripe.step 14 5 28 law v2) v3 = true ∧
  same (Stripe.step 14 5 28 law v3) v4 = true ∧
  same (Stripe.step 14 5 28 law v4) v5 = true ∧
  same (Stripe.step 14 5 28 law v5) v6 = true ∧
  same (Stripe.step 14 5 28 law v6) v7 = true ∧
  same (Stripe.step 14 5 28 law v7) v8 = true ∧
  same (Stripe.step 14 5 28 law v8) v9 = true ∧
  same (Stripe.step 14 5 28 law v9) v10 = true ∧
  same (Stripe.step 14 5 28 law v10) v11 = true
theorem hFork2Q14 : Fork2Q14 :=
  ⟨Pair54.Stripe.Q14.Fork2.initOK, Pair54.Stripe.Q14.Fork2.m1, Pair54.Stripe.Q14.Fork2.m2, Pair54.Stripe.Q14.Fork2.m3, Pair54.Stripe.Q14.Fork2.m4, Pair54.Stripe.Q14.Fork2.m5, Pair54.Stripe.Q14.Fork2.m6, Pair54.Stripe.Q14.Fork2.m7, Pair54.Stripe.Q14.Fork2.m8, Pair54.Stripe.Q14.Fork2.m9, Pair54.Stripe.Q14.Fork2.m10, Pair54.Stripe.Q14.Fork2.m11⟩
open Pair54.Stripe.Q14 in
def Route2Q14 : Prop :=
  verifyFine Fine2.val2 2 (source5 2 14).bins = true ∧
  verifyFine Fine0.val2 0 (source5 2 14).bins = true ∧
  verifyFine Fine1.val2 1 (source5 2 14).bins = true ∧
  verifyFork Fork0.val2 Fork2.val2 [0,0,1,2,3,4,5,6,7,1,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25] (source5 2 14).fork = true ∧
  equalCells R2U64bill (source5 2 14).next2 = true ∧
  equalCells R3U64bill (source5 2 14).next3 = true
theorem hRoute2Q14 : Route2Q14 :=
  ⟨Pair54.Stripe.Q14.point22, Pair54.Stripe.Q14.point20, Pair54.Stripe.Q14.point21, Pair54.Stripe.Q14.fork2, Pair54.Stripe.Q14.R2U64loss, Pair54.Stripe.Q14.R3U64loss⟩
open Pair54.Stripe.Q14 in
def Route1Q14 : Prop :=
  verifyFine Fine2.val1 2 (source5 1 14).bins = true ∧
  verifyFine Fine0.val1 0 (source5 1 14).bins = true ∧
  verifyFine Fine1.val1 1 (source5 1 14).bins = true ∧
  verifyFork Fork0.val1 Fork2.val1 [0,0,1,2,3,2,4,1,5,6,7,0,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23] (source5 1 14).fork = true ∧
  equalCells R2U32bill (source5 1 14).next2 = true ∧
  equalCells R3U32bill (source5 1 14).next3 = true
theorem hRoute1Q14 : Route1Q14 :=
  ⟨Pair54.Stripe.Q14.point12, Pair54.Stripe.Q14.point10, Pair54.Stripe.Q14.point11, Pair54.Stripe.Q14.fork1, Pair54.Stripe.Q14.R2U32loss, Pair54.Stripe.Q14.R3U32loss⟩
open Pair54.Stripe.Q14 in
def Route0Q14 : Prop :=
  verifyFine Fine2.val0 2 (source5 0 14).bins = true ∧
  verifyFine Fine0.val0 0 (source5 0 14).bins = true ∧
  verifyFine Fine1.val0 1 (source5 0 14).bins = true ∧
  verifyFork Fork0.val0 Fork2.val0 [0,0,1,2,3,4,5,6,7,0,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25] (source5 0 14).fork = true ∧
  equalCells R2U16bill (source5 0 14).next2 = true ∧
  equalCells R3U16bill (source5 0 14).next3 = true
theorem hRoute0Q14 : Route0Q14 :=
  ⟨Pair54.Stripe.Q14.point02, Pair54.Stripe.Q14.point00, Pair54.Stripe.Q14.point01, Pair54.Stripe.Q14.fork0, Pair54.Stripe.Q14.R2U16loss, Pair54.Stripe.Q14.R3U16loss⟩
open Pair54.Stripe.Q28.Fine2 in
def Fine2Q28 : Prop :=
  same (cells 28 7 fun a b _ => atH base a b 0) v0 = true ∧
  same (Stripe.step 28 7 79 law v0) v1 = true ∧
  same (Stripe.step 28 7 79 law v1) v2 = true ∧
  same (Stripe.step 28 7 79 law v2) v3 = true ∧
  same (Stripe.step 28 7 79 law v3) v4 = true ∧
  same (Stripe.step 28 7 79 law v4) v5 = true ∧
  same (Stripe.step 28 7 79 law v5) v6 = true ∧
  same (Stripe.step 28 7 79 law v6) v7 = true ∧
  same (Stripe.step 28 7 79 law v7) v8 = true ∧
  same (Stripe.step 28 7 79 law v8) v9 = true ∧
  same (Stripe.step 28 7 79 law v9) v10 = true ∧
  same (Stripe.step 28 7 79 law v10) v11 = true ∧
  same (Stripe.step 28 7 79 law v11) v12 = true
theorem hFine2Q28 : Fine2Q28 :=
  ⟨Pair54.Stripe.Q28.Fine2.initOK, Pair54.Stripe.Q28.Fine2.m1, Pair54.Stripe.Q28.Fine2.m2, Pair54.Stripe.Q28.Fine2.m3, Pair54.Stripe.Q28.Fine2.m4, Pair54.Stripe.Q28.Fine2.m5, Pair54.Stripe.Q28.Fine2.m6, Pair54.Stripe.Q28.Fine2.m7, Pair54.Stripe.Q28.Fine2.m8, Pair54.Stripe.Q28.Fine2.m9, Pair54.Stripe.Q28.Fine2.m10, Pair54.Stripe.Q28.Fine2.m11, Pair54.Stripe.Q28.Fine2.m12⟩
open Pair54.Stripe.Q28.Fine1 in
def Fine1Q28 : Prop :=
  same (cells 28 7 fun a b _ => atH base a b 0) v0 = true ∧
  same (Stripe.step 28 7 79 law v0) v1 = true ∧
  same (Stripe.step 28 7 79 law v1) v2 = true ∧
  same (Stripe.step 28 7 79 law v2) v3 = true ∧
  same (Stripe.step 28 7 79 law v3) v4 = true ∧
  same (Stripe.step 28 7 79 law v4) v5 = true ∧
  same (Stripe.step 28 7 79 law v5) v6 = true ∧
  same (Stripe.step 28 7 79 law v6) v7 = true ∧
  same (Stripe.step 28 7 79 law v7) v8 = true ∧
  same (Stripe.step 28 7 79 law v8) v9 = true ∧
  same (Stripe.step 28 7 79 law v9) v10 = true ∧
  same (Stripe.step 28 7 79 law v10) v11 = true ∧
  same (Stripe.step 28 7 79 law v11) v12 = true
theorem hFine1Q28 : Fine1Q28 :=
  ⟨Pair54.Stripe.Q28.Fine1.initOK, Pair54.Stripe.Q28.Fine1.m1, Pair54.Stripe.Q28.Fine1.m2, Pair54.Stripe.Q28.Fine1.m3, Pair54.Stripe.Q28.Fine1.m4, Pair54.Stripe.Q28.Fine1.m5, Pair54.Stripe.Q28.Fine1.m6, Pair54.Stripe.Q28.Fine1.m7, Pair54.Stripe.Q28.Fine1.m8, Pair54.Stripe.Q28.Fine1.m9, Pair54.Stripe.Q28.Fine1.m10, Pair54.Stripe.Q28.Fine1.m11, Pair54.Stripe.Q28.Fine1.m12⟩
open Pair54.Stripe.Q28.Fine0 in
def Fine0Q28 : Prop :=
  same (cells 28 7 fun a b _ => atH base a b 0) v0 = true ∧
  same (Stripe.step 28 7 79 law v0) v1 = true ∧
  same (Stripe.step 28 7 79 law v1) v2 = true ∧
  same (Stripe.step 28 7 79 law v2) v3 = true ∧
  same (Stripe.step 28 7 79 law v3) v4 = true ∧
  same (Stripe.step 28 7 79 law v4) v5 = true ∧
  same (Stripe.step 28 7 79 law v5) v6 = true ∧
  same (Stripe.step 28 7 79 law v6) v7 = true ∧
  same (Stripe.step 28 7 79 law v7) v8 = true ∧
  same (Stripe.step 28 7 79 law v8) v9 = true ∧
  same (Stripe.step 28 7 79 law v9) v10 = true ∧
  same (Stripe.step 28 7 79 law v10) v11 = true ∧
  same (Stripe.step 28 7 79 law v11) v12 = true
theorem hFine0Q28 : Fine0Q28 :=
  ⟨Pair54.Stripe.Q28.Fine0.initOK, Pair54.Stripe.Q28.Fine0.m1, Pair54.Stripe.Q28.Fine0.m2, Pair54.Stripe.Q28.Fine0.m3, Pair54.Stripe.Q28.Fine0.m4, Pair54.Stripe.Q28.Fine0.m5, Pair54.Stripe.Q28.Fine0.m6, Pair54.Stripe.Q28.Fine0.m7, Pair54.Stripe.Q28.Fine0.m8, Pair54.Stripe.Q28.Fine0.m9, Pair54.Stripe.Q28.Fine0.m10, Pair54.Stripe.Q28.Fine0.m11, Pair54.Stripe.Q28.Fine0.m12⟩
open Pair54.Stripe.Q28.Fork0 in
def Fork0Q28 : Prop :=
  same (cells 28 5 fun a b _ => atH base a b 0) v0 = true ∧
  same (Stripe.step 28 5 28 law v0) v1 = true ∧
  same (Stripe.step 28 5 28 law v1) v2 = true ∧
  same (Stripe.step 28 5 28 law v2) v3 = true ∧
  same (Stripe.step 28 5 28 law v3) v4 = true ∧
  same (Stripe.step 28 5 28 law v4) v5 = true ∧
  same (Stripe.step 28 5 28 law v5) v6 = true ∧
  same (Stripe.step 28 5 28 law v6) v7 = true ∧
  same (Stripe.step 28 5 28 law v7) v8 = true ∧
  same (Stripe.step 28 5 28 law v8) v9 = true ∧
  same (Stripe.step 28 5 28 law v9) v10 = true ∧
  same (Stripe.step 28 5 28 law v10) v11 = true
theorem hFork0Q28 : Fork0Q28 :=
  ⟨Pair54.Stripe.Q28.Fork0.initOK, Pair54.Stripe.Q28.Fork0.m1, Pair54.Stripe.Q28.Fork0.m2, Pair54.Stripe.Q28.Fork0.m3, Pair54.Stripe.Q28.Fork0.m4, Pair54.Stripe.Q28.Fork0.m5, Pair54.Stripe.Q28.Fork0.m6, Pair54.Stripe.Q28.Fork0.m7, Pair54.Stripe.Q28.Fork0.m8, Pair54.Stripe.Q28.Fork0.m9, Pair54.Stripe.Q28.Fork0.m10, Pair54.Stripe.Q28.Fork0.m11⟩
open Pair54.Stripe.Q28.Fork2 in
def Fork2Q28 : Prop :=
  same (cells 28 5 fun a b _ => atH base a b 0) v0 = true ∧
  same (Stripe.step 28 5 28 law v0) v1 = true ∧
  same (Stripe.step 28 5 28 law v1) v2 = true ∧
  same (Stripe.step 28 5 28 law v2) v3 = true ∧
  same (Stripe.step 28 5 28 law v3) v4 = true ∧
  same (Stripe.step 28 5 28 law v4) v5 = true ∧
  same (Stripe.step 28 5 28 law v5) v6 = true ∧
  same (Stripe.step 28 5 28 law v6) v7 = true ∧
  same (Stripe.step 28 5 28 law v7) v8 = true ∧
  same (Stripe.step 28 5 28 law v8) v9 = true ∧
  same (Stripe.step 28 5 28 law v9) v10 = true ∧
  same (Stripe.step 28 5 28 law v10) v11 = true
theorem hFork2Q28 : Fork2Q28 :=
  ⟨Pair54.Stripe.Q28.Fork2.initOK, Pair54.Stripe.Q28.Fork2.m1, Pair54.Stripe.Q28.Fork2.m2, Pair54.Stripe.Q28.Fork2.m3, Pair54.Stripe.Q28.Fork2.m4, Pair54.Stripe.Q28.Fork2.m5, Pair54.Stripe.Q28.Fork2.m6, Pair54.Stripe.Q28.Fork2.m7, Pair54.Stripe.Q28.Fork2.m8, Pair54.Stripe.Q28.Fork2.m9, Pair54.Stripe.Q28.Fork2.m10, Pair54.Stripe.Q28.Fork2.m11⟩
open Pair54.Stripe.Q28 in
def Route2Q28 : Prop :=
  verifyFine Fine2.val2 2 (source5 2 28).bins = true ∧
  verifyFine Fine0.val2 0 (source5 2 28).bins = true ∧
  verifyFine Fine1.val2 1 (source5 2 28).bins = true ∧
  verifyFork Fork0.val2 Fork2.val2 [0,1,2,3,0,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26] (source5 2 28).fork = true ∧
  equalCells R2U64bill (source5 2 28).next2 = true ∧
  equalCells R3U64bill (source5 2 28).next3 = true
theorem hRoute2Q28 : Route2Q28 :=
  ⟨Pair54.Stripe.Q28.point22, Pair54.Stripe.Q28.point20, Pair54.Stripe.Q28.point21, Pair54.Stripe.Q28.fork2, Pair54.Stripe.Q28.R2U64loss, Pair54.Stripe.Q28.R3U64loss⟩
open Pair54.Stripe.Q28 in
def Route1Q28 : Prop :=
  verifyFine Fine2.val1 2 (source5 1 28).bins = true ∧
  verifyFine Fine0.val1 0 (source5 1 28).bins = true ∧
  verifyFine Fine1.val1 1 (source5 1 28).bins = true ∧
  verifyFork Fork0.val1 Fork2.val1 [0,1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26] (source5 1 28).fork = true ∧
  equalCells R2U32bill (source5 1 28).next2 = true ∧
  equalCells R3U32bill (source5 1 28).next3 = true
theorem hRoute1Q28 : Route1Q28 :=
  ⟨Pair54.Stripe.Q28.point12, Pair54.Stripe.Q28.point10, Pair54.Stripe.Q28.point11, Pair54.Stripe.Q28.fork1, Pair54.Stripe.Q28.R2U32loss, Pair54.Stripe.Q28.R3U32loss⟩
open Pair54.Stripe.Q28 in
def Route0Q28 : Prop :=
  verifyFine Fine2.val0 2 (source5 0 28).bins = true ∧
  verifyFine Fine0.val0 0 (source5 0 28).bins = true ∧
  verifyFine Fine1.val0 1 (source5 0 28).bins = true ∧
  verifyFork Fork0.val0 Fork2.val0 [0,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26] (source5 0 28).fork = true ∧
  equalCells R2U16bill (source5 0 28).next2 = true ∧
  equalCells R3U16bill (source5 0 28).next3 = true
theorem hRoute0Q28 : Route0Q28 :=
  ⟨Pair54.Stripe.Q28.point02, Pair54.Stripe.Q28.point00, Pair54.Stripe.Q28.point01, Pair54.Stripe.Q28.fork0, Pair54.Stripe.Q28.R2U16loss, Pair54.Stripe.Q28.R3U16loss⟩
def Evidence5 : Prop :=
  ValidPowers ∧
  Early5 ∧
  Shared5 ∧
  Fine2Q1 ∧
  Fine1Q1 ∧
  Fine0Q1 ∧
  Route2Q1 ∧
  Route1Q1 ∧
  Route0Q1 ∧
  termCut 2 PDW.A91R2.S12 = true ∧
  Middle2 ∧
  Dominates2 ∧
  Raw2 ∧
  Fine2Q2 ∧
  Fine1Q2 ∧
  Fine0Q2 ∧
  Fork0Q2 ∧
  Fork2Q2 ∧
  Route2Q2 ∧
  Route1Q2 ∧
  Route0Q2 ∧
  termCut 14 PDW.A91R14.S12 = true ∧
  Middle14 ∧
  Dominates14 ∧
  Raw14 ∧
  Fine2Q14 ∧
  Fine1Q14 ∧
  Fine0Q14 ∧
  Fork0Q14 ∧
  Fork2Q14 ∧
  Route2Q14 ∧
  Route1Q14 ∧
  Route0Q14 ∧
  termCut 28 PDW.A91R28.S12 = true ∧
  Middle28 ∧
  Dominates28 ∧
  Raw28 ∧
  Fine2Q28 ∧
  Fine1Q28 ∧
  Fine0Q28 ∧
  Fork0Q28 ∧
  Fork2Q28 ∧
  Route2Q28 ∧
  Route1Q28 ∧
  Route0Q28
theorem hEvidence5 : Evidence5 :=
  ⟨hValidPowers, hEarly5, hShared5, hFine2Q1, hFine1Q1, hFine0Q1, hRoute2Q1, hRoute1Q1, hRoute0Q1, edgeCut2, hMiddle2, hDominates2, hRaw2, hFine2Q2, hFine1Q2, hFine0Q2, hFork0Q2, hFork2Q2, hRoute2Q2, hRoute1Q2, hRoute0Q2, edgeCut14, hMiddle14, hDominates14, hRaw14, hFine2Q14, hFine1Q14, hFine0Q14, hFork0Q14, hFork2Q14, hRoute2Q14, hRoute1Q14, hRoute0Q14, edgeCut28, hMiddle28, hDominates28, hRaw28, hFine2Q28, hFine1Q28, hFine0Q28, hFork0Q28, hFork2Q28, hRoute2Q28, hRoute1Q28, hRoute0Q28⟩
theorem window5 : Evidence5 ∧
  linked 3110333757880712215973914390876313878528 85189402003117299541399733506074419403076171875 src2 (data.getD 2 []) ∧
  linked 3110333757880712215973914390876313878528 141982336671862165902332889176790699005126953125 src1 (data.getD 1 []) ∧
  linked 3110333757880712215973914390876313878528 236637227786436943170554815294651165008544921875 src0 (data.getD 0 []) ∧
  parts scaleG rG dG data weightsG hG lG pG = true ∧
  bill scaleG rG dG cG aG bG wG fG tG hG lG pG = true := ⟨hEvidence5, checkedG⟩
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
open Pair54.Split Pair54.Split.Test3 in
def Dominates3 : Prop :=
  raises Pair54.Split.Kh0 Pair54.Split.Test3.raised0 = true ∧
  raises Pair54.Split.Kh1 Pair54.Split.Test3.raised1 = true ∧
  raises Pair54.Split.Kh2 Pair54.Split.Test3.raised2 = true ∧
  raises Pair54.Split.Kh3 Pair54.Split.Test3.raised3 = true ∧
  raises Pair54.Split.Kh4 Pair54.Split.Test3.raised4 = true
theorem hDominates3 : Dominates3 :=
  ⟨Pair54.Split.Test3.up0, Pair54.Split.Test3.up1, Pair54.Split.Test3.up2, Pair54.Split.Test3.up3, Pair54.Split.Test3.up4⟩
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
theorem edgeCut3 : termCut 3 PDW.A91R3.S12 = true := by decide +kernel
open Pair54.Stripe.Q3.Fine2 in
def Fine2Q3 : Prop :=
  same (cells 3 7 fun a b _ => atH base a b 0) v0 = true ∧
  same (Stripe.step 3 7 79 law v0) v1 = true ∧
  same (Stripe.step 3 7 79 law v1) v2 = true ∧
  same (Stripe.step 3 7 79 law v2) v3 = true ∧
  same (Stripe.step 3 7 79 law v3) v4 = true ∧
  same (Stripe.step 3 7 79 law v4) v5 = true ∧
  same (Stripe.step 3 7 79 law v5) v6 = true ∧
  same (Stripe.step 3 7 79 law v6) v7 = true ∧
  same (Stripe.step 3 7 79 law v7) v8 = true ∧
  same (Stripe.step 3 7 79 law v8) v9 = true ∧
  same (Stripe.step 3 7 79 law v9) v10 = true ∧
  same (Stripe.step 3 7 79 law v10) v11 = true ∧
  same (Stripe.step 3 7 79 law v11) v12 = true
theorem hFine2Q3 : Fine2Q3 :=
  ⟨Pair54.Stripe.Q3.Fine2.initOK, Pair54.Stripe.Q3.Fine2.m1, Pair54.Stripe.Q3.Fine2.m2, Pair54.Stripe.Q3.Fine2.m3, Pair54.Stripe.Q3.Fine2.m4, Pair54.Stripe.Q3.Fine2.m5, Pair54.Stripe.Q3.Fine2.m6, Pair54.Stripe.Q3.Fine2.m7, Pair54.Stripe.Q3.Fine2.m8, Pair54.Stripe.Q3.Fine2.m9, Pair54.Stripe.Q3.Fine2.m10, Pair54.Stripe.Q3.Fine2.m11, Pair54.Stripe.Q3.Fine2.m12⟩
open Pair54.Stripe.Q3.Fine1 in
def Fine1Q3 : Prop :=
  same (cells 3 7 fun a b _ => atH base a b 0) v0 = true ∧
  same (Stripe.step 3 7 79 law v0) v1 = true ∧
  same (Stripe.step 3 7 79 law v1) v2 = true ∧
  same (Stripe.step 3 7 79 law v2) v3 = true ∧
  same (Stripe.step 3 7 79 law v3) v4 = true ∧
  same (Stripe.step 3 7 79 law v4) v5 = true ∧
  same (Stripe.step 3 7 79 law v5) v6 = true ∧
  same (Stripe.step 3 7 79 law v6) v7 = true ∧
  same (Stripe.step 3 7 79 law v7) v8 = true ∧
  same (Stripe.step 3 7 79 law v8) v9 = true ∧
  same (Stripe.step 3 7 79 law v9) v10 = true ∧
  same (Stripe.step 3 7 79 law v10) v11 = true ∧
  same (Stripe.step 3 7 79 law v11) v12 = true
theorem hFine1Q3 : Fine1Q3 :=
  ⟨Pair54.Stripe.Q3.Fine1.initOK, Pair54.Stripe.Q3.Fine1.m1, Pair54.Stripe.Q3.Fine1.m2, Pair54.Stripe.Q3.Fine1.m3, Pair54.Stripe.Q3.Fine1.m4, Pair54.Stripe.Q3.Fine1.m5, Pair54.Stripe.Q3.Fine1.m6, Pair54.Stripe.Q3.Fine1.m7, Pair54.Stripe.Q3.Fine1.m8, Pair54.Stripe.Q3.Fine1.m9, Pair54.Stripe.Q3.Fine1.m10, Pair54.Stripe.Q3.Fine1.m11, Pair54.Stripe.Q3.Fine1.m12⟩
open Pair54.Stripe.Q3.Fine0 in
def Fine0Q3 : Prop :=
  same (cells 3 7 fun a b _ => atH base a b 0) v0 = true ∧
  same (Stripe.step 3 7 79 law v0) v1 = true ∧
  same (Stripe.step 3 7 79 law v1) v2 = true ∧
  same (Stripe.step 3 7 79 law v2) v3 = true ∧
  same (Stripe.step 3 7 79 law v3) v4 = true ∧
  same (Stripe.step 3 7 79 law v4) v5 = true ∧
  same (Stripe.step 3 7 79 law v5) v6 = true ∧
  same (Stripe.step 3 7 79 law v6) v7 = true ∧
  same (Stripe.step 3 7 79 law v7) v8 = true ∧
  same (Stripe.step 3 7 79 law v8) v9 = true ∧
  same (Stripe.step 3 7 79 law v9) v10 = true ∧
  same (Stripe.step 3 7 79 law v10) v11 = true ∧
  same (Stripe.step 3 7 79 law v11) v12 = true
theorem hFine0Q3 : Fine0Q3 :=
  ⟨Pair54.Stripe.Q3.Fine0.initOK, Pair54.Stripe.Q3.Fine0.m1, Pair54.Stripe.Q3.Fine0.m2, Pair54.Stripe.Q3.Fine0.m3, Pair54.Stripe.Q3.Fine0.m4, Pair54.Stripe.Q3.Fine0.m5, Pair54.Stripe.Q3.Fine0.m6, Pair54.Stripe.Q3.Fine0.m7, Pair54.Stripe.Q3.Fine0.m8, Pair54.Stripe.Q3.Fine0.m9, Pair54.Stripe.Q3.Fine0.m10, Pair54.Stripe.Q3.Fine0.m11, Pair54.Stripe.Q3.Fine0.m12⟩
open Pair54.Stripe.Q3.Fork0 in
def Fork0Q3 : Prop :=
  same (cells 3 5 fun a b _ => atH base a b 0) v0 = true ∧
  same (Stripe.step 3 5 28 law v0) v1 = true ∧
  same (Stripe.step 3 5 28 law v1) v2 = true ∧
  same (Stripe.step 3 5 28 law v2) v3 = true ∧
  same (Stripe.step 3 5 28 law v3) v4 = true ∧
  same (Stripe.step 3 5 28 law v4) v5 = true ∧
  same (Stripe.step 3 5 28 law v5) v6 = true ∧
  same (Stripe.step 3 5 28 law v6) v7 = true ∧
  same (Stripe.step 3 5 28 law v7) v8 = true ∧
  same (Stripe.step 3 5 28 law v8) v9 = true ∧
  same (Stripe.step 3 5 28 law v9) v10 = true ∧
  same (Stripe.step 3 5 28 law v10) v11 = true
theorem hFork0Q3 : Fork0Q3 :=
  ⟨Pair54.Stripe.Q3.Fork0.initOK, Pair54.Stripe.Q3.Fork0.m1, Pair54.Stripe.Q3.Fork0.m2, Pair54.Stripe.Q3.Fork0.m3, Pair54.Stripe.Q3.Fork0.m4, Pair54.Stripe.Q3.Fork0.m5, Pair54.Stripe.Q3.Fork0.m6, Pair54.Stripe.Q3.Fork0.m7, Pair54.Stripe.Q3.Fork0.m8, Pair54.Stripe.Q3.Fork0.m9, Pair54.Stripe.Q3.Fork0.m10, Pair54.Stripe.Q3.Fork0.m11⟩
open Pair54.Stripe.Q3.Fork2 in
def Fork2Q3 : Prop :=
  same (cells 3 5 fun a b _ => atH base a b 0) v0 = true ∧
  same (Stripe.step 3 5 28 law v0) v1 = true ∧
  same (Stripe.step 3 5 28 law v1) v2 = true ∧
  same (Stripe.step 3 5 28 law v2) v3 = true ∧
  same (Stripe.step 3 5 28 law v3) v4 = true ∧
  same (Stripe.step 3 5 28 law v4) v5 = true ∧
  same (Stripe.step 3 5 28 law v5) v6 = true ∧
  same (Stripe.step 3 5 28 law v6) v7 = true ∧
  same (Stripe.step 3 5 28 law v7) v8 = true ∧
  same (Stripe.step 3 5 28 law v8) v9 = true ∧
  same (Stripe.step 3 5 28 law v9) v10 = true ∧
  same (Stripe.step 3 5 28 law v10) v11 = true
theorem hFork2Q3 : Fork2Q3 :=
  ⟨Pair54.Stripe.Q3.Fork2.initOK, Pair54.Stripe.Q3.Fork2.m1, Pair54.Stripe.Q3.Fork2.m2, Pair54.Stripe.Q3.Fork2.m3, Pair54.Stripe.Q3.Fork2.m4, Pair54.Stripe.Q3.Fork2.m5, Pair54.Stripe.Q3.Fork2.m6, Pair54.Stripe.Q3.Fork2.m7, Pair54.Stripe.Q3.Fork2.m8, Pair54.Stripe.Q3.Fork2.m9, Pair54.Stripe.Q3.Fork2.m10, Pair54.Stripe.Q3.Fork2.m11⟩
open Pair54.Stripe.Q3 in
def Route2Q3 : Prop :=
  verifyFine Fine2.val2 2 (source5 2 3).bins = true ∧
  verifyFine Fine0.val2 0 (source5 2 3).bins = true ∧
  verifyFine Fine1.val2 1 (source5 2 3).bins = true ∧
  verifyFork Fork0.val2 Fork2.val2 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14] (source5 2 3).fork = true ∧
  equalCells R2U64bill (source5 2 3).next2 = true ∧
  equalCells R3U64bill (source5 2 3).next3 = true
theorem hRoute2Q3 : Route2Q3 :=
  ⟨Pair54.Stripe.Q3.point22, Pair54.Stripe.Q3.point20, Pair54.Stripe.Q3.point21, Pair54.Stripe.Q3.fork2, Pair54.Stripe.Q3.R2U64loss, Pair54.Stripe.Q3.R3U64loss⟩
open Pair54.Stripe.Q3 in
def Route1Q3 : Prop :=
  verifyFine Fine2.val1 2 (source5 1 3).bins = true ∧
  verifyFine Fine0.val1 0 (source5 1 3).bins = true ∧
  verifyFine Fine1.val1 1 (source5 1 3).bins = true ∧
  verifyFork Fork0.val1 Fork2.val1 [0,0,0,0,0,0,0,0,0,0,0,0,1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] (source5 1 3).fork = true ∧
  equalCells R2U32bill (source5 1 3).next2 = true ∧
  equalCells R3U32bill (source5 1 3).next3 = true
theorem hRoute1Q3 : Route1Q3 :=
  ⟨Pair54.Stripe.Q3.point12, Pair54.Stripe.Q3.point10, Pair54.Stripe.Q3.point11, Pair54.Stripe.Q3.fork1, Pair54.Stripe.Q3.R2U32loss, Pair54.Stripe.Q3.R3U32loss⟩
open Pair54.Stripe.Q3 in
def Route0Q3 : Prop :=
  verifyFine Fine2.val0 2 (source5 0 3).bins = true ∧
  verifyFine Fine0.val0 0 (source5 0 3).bins = true ∧
  verifyFine Fine1.val0 1 (source5 0 3).bins = true ∧
  verifyFork Fork0.val0 Fork2.val0 [0,0,0,0,0,0,0,0,0,0,0,0,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15] (source5 0 3).fork = true ∧
  equalCells R2U16bill (source5 0 3).next2 = true ∧
  equalCells R3U16bill (source5 0 3).next3 = true
theorem hRoute0Q3 : Route0Q3 :=
  ⟨Pair54.Stripe.Q3.point02, Pair54.Stripe.Q3.point00, Pair54.Stripe.Q3.point01, Pair54.Stripe.Q3.fork0, Pair54.Stripe.Q3.R2U16loss, Pair54.Stripe.Q3.R3U16loss⟩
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
open Pair54.Split Pair54.Split.Test4 in
def Dominates4 : Prop :=
  raises Pair54.Split.Kh0 Pair54.Split.Test4.raised0 = true ∧
  raises Pair54.Split.Kh1 Pair54.Split.Test4.raised1 = true ∧
  raises Pair54.Split.Kh2 Pair54.Split.Test4.raised2 = true ∧
  raises Pair54.Split.Kh3 Pair54.Split.Test4.raised3 = true ∧
  raises Pair54.Split.Kh4 Pair54.Split.Test4.raised4 = true
theorem hDominates4 : Dominates4 :=
  ⟨Pair54.Split.Test4.up0, Pair54.Split.Test4.up1, Pair54.Split.Test4.up2, Pair54.Split.Test4.up3, Pair54.Split.Test4.up4⟩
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
theorem edgeCut4 : termCut 4 PDW.A91R4.S12 = true := by decide +kernel
open Pair54.Stripe.Q4.Fine2 in
def Fine2Q4 : Prop :=
  same (cells 4 7 fun a b _ => atH base a b 0) v0 = true ∧
  same (Stripe.step 4 7 79 law v0) v1 = true ∧
  same (Stripe.step 4 7 79 law v1) v2 = true ∧
  same (Stripe.step 4 7 79 law v2) v3 = true ∧
  same (Stripe.step 4 7 79 law v3) v4 = true ∧
  same (Stripe.step 4 7 79 law v4) v5 = true ∧
  same (Stripe.step 4 7 79 law v5) v6 = true ∧
  same (Stripe.step 4 7 79 law v6) v7 = true ∧
  same (Stripe.step 4 7 79 law v7) v8 = true ∧
  same (Stripe.step 4 7 79 law v8) v9 = true ∧
  same (Stripe.step 4 7 79 law v9) v10 = true ∧
  same (Stripe.step 4 7 79 law v10) v11 = true ∧
  same (Stripe.step 4 7 79 law v11) v12 = true
theorem hFine2Q4 : Fine2Q4 :=
  ⟨Pair54.Stripe.Q4.Fine2.initOK, Pair54.Stripe.Q4.Fine2.m1, Pair54.Stripe.Q4.Fine2.m2, Pair54.Stripe.Q4.Fine2.m3, Pair54.Stripe.Q4.Fine2.m4, Pair54.Stripe.Q4.Fine2.m5, Pair54.Stripe.Q4.Fine2.m6, Pair54.Stripe.Q4.Fine2.m7, Pair54.Stripe.Q4.Fine2.m8, Pair54.Stripe.Q4.Fine2.m9, Pair54.Stripe.Q4.Fine2.m10, Pair54.Stripe.Q4.Fine2.m11, Pair54.Stripe.Q4.Fine2.m12⟩
open Pair54.Stripe.Q4.Fine1 in
def Fine1Q4 : Prop :=
  same (cells 4 7 fun a b _ => atH base a b 0) v0 = true ∧
  same (Stripe.step 4 7 79 law v0) v1 = true ∧
  same (Stripe.step 4 7 79 law v1) v2 = true ∧
  same (Stripe.step 4 7 79 law v2) v3 = true ∧
  same (Stripe.step 4 7 79 law v3) v4 = true ∧
  same (Stripe.step 4 7 79 law v4) v5 = true ∧
  same (Stripe.step 4 7 79 law v5) v6 = true ∧
  same (Stripe.step 4 7 79 law v6) v7 = true ∧
  same (Stripe.step 4 7 79 law v7) v8 = true ∧
  same (Stripe.step 4 7 79 law v8) v9 = true ∧
  same (Stripe.step 4 7 79 law v9) v10 = true ∧
  same (Stripe.step 4 7 79 law v10) v11 = true ∧
  same (Stripe.step 4 7 79 law v11) v12 = true
theorem hFine1Q4 : Fine1Q4 :=
  ⟨Pair54.Stripe.Q4.Fine1.initOK, Pair54.Stripe.Q4.Fine1.m1, Pair54.Stripe.Q4.Fine1.m2, Pair54.Stripe.Q4.Fine1.m3, Pair54.Stripe.Q4.Fine1.m4, Pair54.Stripe.Q4.Fine1.m5, Pair54.Stripe.Q4.Fine1.m6, Pair54.Stripe.Q4.Fine1.m7, Pair54.Stripe.Q4.Fine1.m8, Pair54.Stripe.Q4.Fine1.m9, Pair54.Stripe.Q4.Fine1.m10, Pair54.Stripe.Q4.Fine1.m11, Pair54.Stripe.Q4.Fine1.m12⟩
open Pair54.Stripe.Q4.Fine0 in
def Fine0Q4 : Prop :=
  same (cells 4 7 fun a b _ => atH base a b 0) v0 = true ∧
  same (Stripe.step 4 7 79 law v0) v1 = true ∧
  same (Stripe.step 4 7 79 law v1) v2 = true ∧
  same (Stripe.step 4 7 79 law v2) v3 = true ∧
  same (Stripe.step 4 7 79 law v3) v4 = true ∧
  same (Stripe.step 4 7 79 law v4) v5 = true ∧
  same (Stripe.step 4 7 79 law v5) v6 = true ∧
  same (Stripe.step 4 7 79 law v6) v7 = true ∧
  same (Stripe.step 4 7 79 law v7) v8 = true ∧
  same (Stripe.step 4 7 79 law v8) v9 = true ∧
  same (Stripe.step 4 7 79 law v9) v10 = true ∧
  same (Stripe.step 4 7 79 law v10) v11 = true ∧
  same (Stripe.step 4 7 79 law v11) v12 = true
theorem hFine0Q4 : Fine0Q4 :=
  ⟨Pair54.Stripe.Q4.Fine0.initOK, Pair54.Stripe.Q4.Fine0.m1, Pair54.Stripe.Q4.Fine0.m2, Pair54.Stripe.Q4.Fine0.m3, Pair54.Stripe.Q4.Fine0.m4, Pair54.Stripe.Q4.Fine0.m5, Pair54.Stripe.Q4.Fine0.m6, Pair54.Stripe.Q4.Fine0.m7, Pair54.Stripe.Q4.Fine0.m8, Pair54.Stripe.Q4.Fine0.m9, Pair54.Stripe.Q4.Fine0.m10, Pair54.Stripe.Q4.Fine0.m11, Pair54.Stripe.Q4.Fine0.m12⟩
open Pair54.Stripe.Q4.Fork0 in
def Fork0Q4 : Prop :=
  same (cells 4 5 fun a b _ => atH base a b 0) v0 = true ∧
  same (Stripe.step 4 5 28 law v0) v1 = true ∧
  same (Stripe.step 4 5 28 law v1) v2 = true ∧
  same (Stripe.step 4 5 28 law v2) v3 = true ∧
  same (Stripe.step 4 5 28 law v3) v4 = true ∧
  same (Stripe.step 4 5 28 law v4) v5 = true ∧
  same (Stripe.step 4 5 28 law v5) v6 = true ∧
  same (Stripe.step 4 5 28 law v6) v7 = true ∧
  same (Stripe.step 4 5 28 law v7) v8 = true ∧
  same (Stripe.step 4 5 28 law v8) v9 = true ∧
  same (Stripe.step 4 5 28 law v9) v10 = true ∧
  same (Stripe.step 4 5 28 law v10) v11 = true
theorem hFork0Q4 : Fork0Q4 :=
  ⟨Pair54.Stripe.Q4.Fork0.initOK, Pair54.Stripe.Q4.Fork0.m1, Pair54.Stripe.Q4.Fork0.m2, Pair54.Stripe.Q4.Fork0.m3, Pair54.Stripe.Q4.Fork0.m4, Pair54.Stripe.Q4.Fork0.m5, Pair54.Stripe.Q4.Fork0.m6, Pair54.Stripe.Q4.Fork0.m7, Pair54.Stripe.Q4.Fork0.m8, Pair54.Stripe.Q4.Fork0.m9, Pair54.Stripe.Q4.Fork0.m10, Pair54.Stripe.Q4.Fork0.m11⟩
open Pair54.Stripe.Q4.Fork2 in
def Fork2Q4 : Prop :=
  same (cells 4 5 fun a b _ => atH base a b 0) v0 = true ∧
  same (Stripe.step 4 5 28 law v0) v1 = true ∧
  same (Stripe.step 4 5 28 law v1) v2 = true ∧
  same (Stripe.step 4 5 28 law v2) v3 = true ∧
  same (Stripe.step 4 5 28 law v3) v4 = true ∧
  same (Stripe.step 4 5 28 law v4) v5 = true ∧
  same (Stripe.step 4 5 28 law v5) v6 = true ∧
  same (Stripe.step 4 5 28 law v6) v7 = true ∧
  same (Stripe.step 4 5 28 law v7) v8 = true ∧
  same (Stripe.step 4 5 28 law v8) v9 = true ∧
  same (Stripe.step 4 5 28 law v9) v10 = true ∧
  same (Stripe.step 4 5 28 law v10) v11 = true
theorem hFork2Q4 : Fork2Q4 :=
  ⟨Pair54.Stripe.Q4.Fork2.initOK, Pair54.Stripe.Q4.Fork2.m1, Pair54.Stripe.Q4.Fork2.m2, Pair54.Stripe.Q4.Fork2.m3, Pair54.Stripe.Q4.Fork2.m4, Pair54.Stripe.Q4.Fork2.m5, Pair54.Stripe.Q4.Fork2.m6, Pair54.Stripe.Q4.Fork2.m7, Pair54.Stripe.Q4.Fork2.m8, Pair54.Stripe.Q4.Fork2.m9, Pair54.Stripe.Q4.Fork2.m10, Pair54.Stripe.Q4.Fork2.m11⟩
open Pair54.Stripe.Q4 in
def Route2Q4 : Prop :=
  verifyFine Fine2.val2 2 (source5 2 4).bins = true ∧
  verifyFine Fine0.val2 0 (source5 2 4).bins = true ∧
  verifyFine Fine1.val2 1 (source5 2 4).bins = true ∧
  verifyFork Fork0.val2 Fork2.val2 [0,0,0,0,0,0,0,0,0,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18] (source5 2 4).fork = true ∧
  equalCells R2U64bill (source5 2 4).next2 = true ∧
  equalCells R3U64bill (source5 2 4).next3 = true
theorem hRoute2Q4 : Route2Q4 :=
  ⟨Pair54.Stripe.Q4.point22, Pair54.Stripe.Q4.point20, Pair54.Stripe.Q4.point21, Pair54.Stripe.Q4.fork2, Pair54.Stripe.Q4.R2U64loss, Pair54.Stripe.Q4.R3U64loss⟩
open Pair54.Stripe.Q4 in
def Route1Q4 : Prop :=
  verifyFine Fine2.val1 2 (source5 1 4).bins = true ∧
  verifyFine Fine0.val1 0 (source5 1 4).bins = true ∧
  verifyFine Fine1.val1 1 (source5 1 4).bins = true ∧
  verifyFork Fork0.val1 Fork2.val1 [0,0,0,0,0,0,0,0,0,1,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18] (source5 1 4).fork = true ∧
  equalCells R2U32bill (source5 1 4).next2 = true ∧
  equalCells R3U32bill (source5 1 4).next3 = true
theorem hRoute1Q4 : Route1Q4 :=
  ⟨Pair54.Stripe.Q4.point12, Pair54.Stripe.Q4.point10, Pair54.Stripe.Q4.point11, Pair54.Stripe.Q4.fork1, Pair54.Stripe.Q4.R2U32loss, Pair54.Stripe.Q4.R3U32loss⟩
open Pair54.Stripe.Q4 in
def Route0Q4 : Prop :=
  verifyFine Fine2.val0 2 (source5 0 4).bins = true ∧
  verifyFine Fine0.val0 0 (source5 0 4).bins = true ∧
  verifyFine Fine1.val0 1 (source5 0 4).bins = true ∧
  verifyFork Fork0.val0 Fork2.val0 [0,0,0,0,0,0,0,0,1,2,3,4,5,0,6,7,8,9,10,11,12,13,14,15,16,17,18,19] (source5 0 4).fork = true ∧
  equalCells R2U16bill (source5 0 4).next2 = true ∧
  equalCells R3U16bill (source5 0 4).next3 = true
theorem hRoute0Q4 : Route0Q4 :=
  ⟨Pair54.Stripe.Q4.point02, Pair54.Stripe.Q4.point00, Pair54.Stripe.Q4.point01, Pair54.Stripe.Q4.fork0, Pair54.Stripe.Q4.R2U16loss, Pair54.Stripe.Q4.R3U16loss⟩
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
open Pair54.Split Pair54.Split.Test5 in
def Dominates5 : Prop :=
  raises Pair54.Split.Kh0 Pair54.Split.Test5.raised0 = true ∧
  raises Pair54.Split.Kh1 Pair54.Split.Test5.raised1 = true ∧
  raises Pair54.Split.Kh2 Pair54.Split.Test5.raised2 = true ∧
  raises Pair54.Split.Kh3 Pair54.Split.Test5.raised3 = true ∧
  raises Pair54.Split.Kh4 Pair54.Split.Test5.raised4 = true
theorem hDominates5 : Dominates5 :=
  ⟨Pair54.Split.Test5.up0, Pair54.Split.Test5.up1, Pair54.Split.Test5.up2, Pair54.Split.Test5.up3, Pair54.Split.Test5.up4⟩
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
theorem edgeCut5 : termCut 5 PDW.A91R5.S12 = true := by decide +kernel
open Pair54.Stripe.Q5.Fine2 in
def Fine2Q5 : Prop :=
  same (cells 5 7 fun a b _ => atH base a b 0) v0 = true ∧
  same (Stripe.step 5 7 79 law v0) v1 = true ∧
  same (Stripe.step 5 7 79 law v1) v2 = true ∧
  same (Stripe.step 5 7 79 law v2) v3 = true ∧
  same (Stripe.step 5 7 79 law v3) v4 = true ∧
  same (Stripe.step 5 7 79 law v4) v5 = true ∧
  same (Stripe.step 5 7 79 law v5) v6 = true ∧
  same (Stripe.step 5 7 79 law v6) v7 = true ∧
  same (Stripe.step 5 7 79 law v7) v8 = true ∧
  same (Stripe.step 5 7 79 law v8) v9 = true ∧
  same (Stripe.step 5 7 79 law v9) v10 = true ∧
  same (Stripe.step 5 7 79 law v10) v11 = true ∧
  same (Stripe.step 5 7 79 law v11) v12 = true
theorem hFine2Q5 : Fine2Q5 :=
  ⟨Pair54.Stripe.Q5.Fine2.initOK, Pair54.Stripe.Q5.Fine2.m1, Pair54.Stripe.Q5.Fine2.m2, Pair54.Stripe.Q5.Fine2.m3, Pair54.Stripe.Q5.Fine2.m4, Pair54.Stripe.Q5.Fine2.m5, Pair54.Stripe.Q5.Fine2.m6, Pair54.Stripe.Q5.Fine2.m7, Pair54.Stripe.Q5.Fine2.m8, Pair54.Stripe.Q5.Fine2.m9, Pair54.Stripe.Q5.Fine2.m10, Pair54.Stripe.Q5.Fine2.m11, Pair54.Stripe.Q5.Fine2.m12⟩
open Pair54.Stripe.Q5.Fine1 in
def Fine1Q5 : Prop :=
  same (cells 5 7 fun a b _ => atH base a b 0) v0 = true ∧
  same (Stripe.step 5 7 79 law v0) v1 = true ∧
  same (Stripe.step 5 7 79 law v1) v2 = true ∧
  same (Stripe.step 5 7 79 law v2) v3 = true ∧
  same (Stripe.step 5 7 79 law v3) v4 = true ∧
  same (Stripe.step 5 7 79 law v4) v5 = true ∧
  same (Stripe.step 5 7 79 law v5) v6 = true ∧
  same (Stripe.step 5 7 79 law v6) v7 = true ∧
  same (Stripe.step 5 7 79 law v7) v8 = true ∧
  same (Stripe.step 5 7 79 law v8) v9 = true ∧
  same (Stripe.step 5 7 79 law v9) v10 = true ∧
  same (Stripe.step 5 7 79 law v10) v11 = true ∧
  same (Stripe.step 5 7 79 law v11) v12 = true
theorem hFine1Q5 : Fine1Q5 :=
  ⟨Pair54.Stripe.Q5.Fine1.initOK, Pair54.Stripe.Q5.Fine1.m1, Pair54.Stripe.Q5.Fine1.m2, Pair54.Stripe.Q5.Fine1.m3, Pair54.Stripe.Q5.Fine1.m4, Pair54.Stripe.Q5.Fine1.m5, Pair54.Stripe.Q5.Fine1.m6, Pair54.Stripe.Q5.Fine1.m7, Pair54.Stripe.Q5.Fine1.m8, Pair54.Stripe.Q5.Fine1.m9, Pair54.Stripe.Q5.Fine1.m10, Pair54.Stripe.Q5.Fine1.m11, Pair54.Stripe.Q5.Fine1.m12⟩
open Pair54.Stripe.Q5.Fine0 in
def Fine0Q5 : Prop :=
  same (cells 5 7 fun a b _ => atH base a b 0) v0 = true ∧
  same (Stripe.step 5 7 79 law v0) v1 = true ∧
  same (Stripe.step 5 7 79 law v1) v2 = true ∧
  same (Stripe.step 5 7 79 law v2) v3 = true ∧
  same (Stripe.step 5 7 79 law v3) v4 = true ∧
  same (Stripe.step 5 7 79 law v4) v5 = true ∧
  same (Stripe.step 5 7 79 law v5) v6 = true ∧
  same (Stripe.step 5 7 79 law v6) v7 = true ∧
  same (Stripe.step 5 7 79 law v7) v8 = true ∧
  same (Stripe.step 5 7 79 law v8) v9 = true ∧
  same (Stripe.step 5 7 79 law v9) v10 = true ∧
  same (Stripe.step 5 7 79 law v10) v11 = true ∧
  same (Stripe.step 5 7 79 law v11) v12 = true
theorem hFine0Q5 : Fine0Q5 :=
  ⟨Pair54.Stripe.Q5.Fine0.initOK, Pair54.Stripe.Q5.Fine0.m1, Pair54.Stripe.Q5.Fine0.m2, Pair54.Stripe.Q5.Fine0.m3, Pair54.Stripe.Q5.Fine0.m4, Pair54.Stripe.Q5.Fine0.m5, Pair54.Stripe.Q5.Fine0.m6, Pair54.Stripe.Q5.Fine0.m7, Pair54.Stripe.Q5.Fine0.m8, Pair54.Stripe.Q5.Fine0.m9, Pair54.Stripe.Q5.Fine0.m10, Pair54.Stripe.Q5.Fine0.m11, Pair54.Stripe.Q5.Fine0.m12⟩
open Pair54.Stripe.Q5.Fork0 in
def Fork0Q5 : Prop :=
  same (cells 5 5 fun a b _ => atH base a b 0) v0 = true ∧
  same (Stripe.step 5 5 28 law v0) v1 = true ∧
  same (Stripe.step 5 5 28 law v1) v2 = true ∧
  same (Stripe.step 5 5 28 law v2) v3 = true ∧
  same (Stripe.step 5 5 28 law v3) v4 = true ∧
  same (Stripe.step 5 5 28 law v4) v5 = true ∧
  same (Stripe.step 5 5 28 law v5) v6 = true ∧
  same (Stripe.step 5 5 28 law v6) v7 = true ∧
  same (Stripe.step 5 5 28 law v7) v8 = true ∧
  same (Stripe.step 5 5 28 law v8) v9 = true ∧
  same (Stripe.step 5 5 28 law v9) v10 = true ∧
  same (Stripe.step 5 5 28 law v10) v11 = true
theorem hFork0Q5 : Fork0Q5 :=
  ⟨Pair54.Stripe.Q5.Fork0.initOK, Pair54.Stripe.Q5.Fork0.m1, Pair54.Stripe.Q5.Fork0.m2, Pair54.Stripe.Q5.Fork0.m3, Pair54.Stripe.Q5.Fork0.m4, Pair54.Stripe.Q5.Fork0.m5, Pair54.Stripe.Q5.Fork0.m6, Pair54.Stripe.Q5.Fork0.m7, Pair54.Stripe.Q5.Fork0.m8, Pair54.Stripe.Q5.Fork0.m9, Pair54.Stripe.Q5.Fork0.m10, Pair54.Stripe.Q5.Fork0.m11⟩
open Pair54.Stripe.Q5.Fork2 in
def Fork2Q5 : Prop :=
  same (cells 5 5 fun a b _ => atH base a b 0) v0 = true ∧
  same (Stripe.step 5 5 28 law v0) v1 = true ∧
  same (Stripe.step 5 5 28 law v1) v2 = true ∧
  same (Stripe.step 5 5 28 law v2) v3 = true ∧
  same (Stripe.step 5 5 28 law v3) v4 = true ∧
  same (Stripe.step 5 5 28 law v4) v5 = true ∧
  same (Stripe.step 5 5 28 law v5) v6 = true ∧
  same (Stripe.step 5 5 28 law v6) v7 = true ∧
  same (Stripe.step 5 5 28 law v7) v8 = true ∧
  same (Stripe.step 5 5 28 law v8) v9 = true ∧
  same (Stripe.step 5 5 28 law v9) v10 = true ∧
  same (Stripe.step 5 5 28 law v10) v11 = true
theorem hFork2Q5 : Fork2Q5 :=
  ⟨Pair54.Stripe.Q5.Fork2.initOK, Pair54.Stripe.Q5.Fork2.m1, Pair54.Stripe.Q5.Fork2.m2, Pair54.Stripe.Q5.Fork2.m3, Pair54.Stripe.Q5.Fork2.m4, Pair54.Stripe.Q5.Fork2.m5, Pair54.Stripe.Q5.Fork2.m6, Pair54.Stripe.Q5.Fork2.m7, Pair54.Stripe.Q5.Fork2.m8, Pair54.Stripe.Q5.Fork2.m9, Pair54.Stripe.Q5.Fork2.m10, Pair54.Stripe.Q5.Fork2.m11⟩
open Pair54.Stripe.Q5 in
def Route2Q5 : Prop :=
  verifyFine Fine2.val2 2 (source5 2 5).bins = true ∧
  verifyFine Fine0.val2 0 (source5 2 5).bins = true ∧
  verifyFine Fine1.val2 1 (source5 2 5).bins = true ∧
  verifyFork Fork0.val2 Fork2.val2 [0,0,0,0,0,0,0,0,1,2,3,1,4,0,5,6,7,8,9,10,11,12,13,14,15,16,17,18] (source5 2 5).fork = true ∧
  equalCells R2U64bill (source5 2 5).next2 = true ∧
  equalCells R3U64bill (source5 2 5).next3 = true
theorem hRoute2Q5 : Route2Q5 :=
  ⟨Pair54.Stripe.Q5.point22, Pair54.Stripe.Q5.point20, Pair54.Stripe.Q5.point21, Pair54.Stripe.Q5.fork2, Pair54.Stripe.Q5.R2U64loss, Pair54.Stripe.Q5.R3U64loss⟩
open Pair54.Stripe.Q5 in
def Route1Q5 : Prop :=
  verifyFine Fine2.val1 2 (source5 1 5).bins = true ∧
  verifyFine Fine0.val1 0 (source5 1 5).bins = true ∧
  verifyFine Fine1.val1 1 (source5 1 5).bins = true ∧
  verifyFork Fork0.val1 Fork2.val1 [0,0,0,0,0,0,0,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20] (source5 1 5).fork = true ∧
  equalCells R2U32bill (source5 1 5).next2 = true ∧
  equalCells R3U32bill (source5 1 5).next3 = true
theorem hRoute1Q5 : Route1Q5 :=
  ⟨Pair54.Stripe.Q5.point12, Pair54.Stripe.Q5.point10, Pair54.Stripe.Q5.point11, Pair54.Stripe.Q5.fork1, Pair54.Stripe.Q5.R2U32loss, Pair54.Stripe.Q5.R3U32loss⟩
open Pair54.Stripe.Q5 in
def Route0Q5 : Prop :=
  verifyFine Fine2.val0 2 (source5 0 5).bins = true ∧
  verifyFine Fine0.val0 0 (source5 0 5).bins = true ∧
  verifyFine Fine1.val0 1 (source5 0 5).bins = true ∧
  verifyFork Fork0.val0 Fork2.val0 [0,0,0,0,0,0,0,1,2,3,1,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20] (source5 0 5).fork = true ∧
  equalCells R2U16bill (source5 0 5).next2 = true ∧
  equalCells R3U16bill (source5 0 5).next3 = true
theorem hRoute0Q5 : Route0Q5 :=
  ⟨Pair54.Stripe.Q5.point02, Pair54.Stripe.Q5.point00, Pair54.Stripe.Q5.point01, Pair54.Stripe.Q5.fork0, Pair54.Stripe.Q5.R2U16loss, Pair54.Stripe.Q5.R3U16loss⟩
def LowEvidence : Prop :=
  termCut 3 PDW.A91R3.S12 = true ∧
  Middle3 ∧
  Dominates3 ∧
  Raw3 ∧
  Fine2Q3 ∧
  Fine1Q3 ∧
  Fine0Q3 ∧
  Fork0Q3 ∧
  Fork2Q3 ∧
  Route2Q3 ∧
  Route1Q3 ∧
  Route0Q3 ∧
  termCut 4 PDW.A91R4.S12 = true ∧
  Middle4 ∧
  Dominates4 ∧
  Raw4 ∧
  Fine2Q4 ∧
  Fine1Q4 ∧
  Fine0Q4 ∧
  Fork0Q4 ∧
  Fork2Q4 ∧
  Route2Q4 ∧
  Route1Q4 ∧
  Route0Q4 ∧
  termCut 5 PDW.A91R5.S12 = true ∧
  Middle5 ∧
  Dominates5 ∧
  Raw5 ∧
  Fine2Q5 ∧
  Fine1Q5 ∧
  Fine0Q5 ∧
  Fork0Q5 ∧
  Fork2Q5 ∧
  Route2Q5 ∧
  Route1Q5 ∧
  Route0Q5
theorem hLowEvidence : LowEvidence :=
  ⟨edgeCut3, hMiddle3, hDominates3, hRaw3, hFine2Q3, hFine1Q3, hFine0Q3, hFork0Q3, hFork2Q3, hRoute2Q3, hRoute1Q3, hRoute0Q3, edgeCut4, hMiddle4, hDominates4, hRaw4, hFine2Q4, hFine1Q4, hFine0Q4, hFork0Q4, hFork2Q4, hRoute2Q4, hRoute1Q4, hRoute0Q4, edgeCut5, hMiddle5, hDominates5, hRaw5, hFine2Q5, hFine1Q5, hFine0Q5, hFork0Q5, hFork2Q5, hRoute2Q5, hRoute1Q5, hRoute0Q5⟩
theorem windowLow : LowEvidence ∧
  Evidence5 ∧
  linked 3110333757880712215973914390876313878528 85189402003117299541399733506074419403076171875 src2 (data.getD 2 []) ∧
  linked 3110333757880712215973914390876313878528 141982336671862165902332889176790699005126953125 src1 (data.getD 1 []) ∧
  linked 3110333757880712215973914390876313878528 236637227786436943170554815294651165008544921875 src0 (data.getD 0 []) ∧
  parts scaleG rG dG data weightsG hG lG pG = true ∧
  bill scaleG rG dG cG aG bG wG fG tG hG lG pG = true := ⟨hLowEvidence, window5⟩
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
open Pair54.Split Pair54.Split.Test6 in
def Dominates6 : Prop :=
  raises Pair54.Split.Kh0 Pair54.Split.Test6.raised0 = true ∧
  raises Pair54.Split.Kh1 Pair54.Split.Test6.raised1 = true ∧
  raises Pair54.Split.Kh2 Pair54.Split.Test6.raised2 = true ∧
  raises Pair54.Split.Kh3 Pair54.Split.Test6.raised3 = true ∧
  raises Pair54.Split.Kh4 Pair54.Split.Test6.raised4 = true
theorem hDominates6 : Dominates6 :=
  ⟨Pair54.Split.Test6.up0, Pair54.Split.Test6.up1, Pair54.Split.Test6.up2, Pair54.Split.Test6.up3, Pair54.Split.Test6.up4⟩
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
theorem edgeCut6 : termCut 6 PDW.A91R6.S12 = true := by decide +kernel
open Pair54.Stripe.Q6.Fine2 in
def Fine2Q6 : Prop :=
  same (cells 6 7 fun a b _ => atH base a b 0) v0 = true ∧
  same (Stripe.step 6 7 79 law v0) v1 = true ∧
  same (Stripe.step 6 7 79 law v1) v2 = true ∧
  same (Stripe.step 6 7 79 law v2) v3 = true ∧
  same (Stripe.step 6 7 79 law v3) v4 = true ∧
  same (Stripe.step 6 7 79 law v4) v5 = true ∧
  same (Stripe.step 6 7 79 law v5) v6 = true ∧
  same (Stripe.step 6 7 79 law v6) v7 = true ∧
  same (Stripe.step 6 7 79 law v7) v8 = true ∧
  same (Stripe.step 6 7 79 law v8) v9 = true ∧
  same (Stripe.step 6 7 79 law v9) v10 = true ∧
  same (Stripe.step 6 7 79 law v10) v11 = true ∧
  same (Stripe.step 6 7 79 law v11) v12 = true
theorem hFine2Q6 : Fine2Q6 :=
  ⟨Pair54.Stripe.Q6.Fine2.initOK, Pair54.Stripe.Q6.Fine2.m1, Pair54.Stripe.Q6.Fine2.m2, Pair54.Stripe.Q6.Fine2.m3, Pair54.Stripe.Q6.Fine2.m4, Pair54.Stripe.Q6.Fine2.m5, Pair54.Stripe.Q6.Fine2.m6, Pair54.Stripe.Q6.Fine2.m7, Pair54.Stripe.Q6.Fine2.m8, Pair54.Stripe.Q6.Fine2.m9, Pair54.Stripe.Q6.Fine2.m10, Pair54.Stripe.Q6.Fine2.m11, Pair54.Stripe.Q6.Fine2.m12⟩
open Pair54.Stripe.Q6.Fine1 in
def Fine1Q6 : Prop :=
  same (cells 6 7 fun a b _ => atH base a b 0) v0 = true ∧
  same (Stripe.step 6 7 79 law v0) v1 = true ∧
  same (Stripe.step 6 7 79 law v1) v2 = true ∧
  same (Stripe.step 6 7 79 law v2) v3 = true ∧
  same (Stripe.step 6 7 79 law v3) v4 = true ∧
  same (Stripe.step 6 7 79 law v4) v5 = true ∧
  same (Stripe.step 6 7 79 law v5) v6 = true ∧
  same (Stripe.step 6 7 79 law v6) v7 = true ∧
  same (Stripe.step 6 7 79 law v7) v8 = true ∧
  same (Stripe.step 6 7 79 law v8) v9 = true ∧
  same (Stripe.step 6 7 79 law v9) v10 = true ∧
  same (Stripe.step 6 7 79 law v10) v11 = true ∧
  same (Stripe.step 6 7 79 law v11) v12 = true
theorem hFine1Q6 : Fine1Q6 :=
  ⟨Pair54.Stripe.Q6.Fine1.initOK, Pair54.Stripe.Q6.Fine1.m1, Pair54.Stripe.Q6.Fine1.m2, Pair54.Stripe.Q6.Fine1.m3, Pair54.Stripe.Q6.Fine1.m4, Pair54.Stripe.Q6.Fine1.m5, Pair54.Stripe.Q6.Fine1.m6, Pair54.Stripe.Q6.Fine1.m7, Pair54.Stripe.Q6.Fine1.m8, Pair54.Stripe.Q6.Fine1.m9, Pair54.Stripe.Q6.Fine1.m10, Pair54.Stripe.Q6.Fine1.m11, Pair54.Stripe.Q6.Fine1.m12⟩
open Pair54.Stripe.Q6.Fine0 in
def Fine0Q6 : Prop :=
  same (cells 6 7 fun a b _ => atH base a b 0) v0 = true ∧
  same (Stripe.step 6 7 79 law v0) v1 = true ∧
  same (Stripe.step 6 7 79 law v1) v2 = true ∧
  same (Stripe.step 6 7 79 law v2) v3 = true ∧
  same (Stripe.step 6 7 79 law v3) v4 = true ∧
  same (Stripe.step 6 7 79 law v4) v5 = true ∧
  same (Stripe.step 6 7 79 law v5) v6 = true ∧
  same (Stripe.step 6 7 79 law v6) v7 = true ∧
  same (Stripe.step 6 7 79 law v7) v8 = true ∧
  same (Stripe.step 6 7 79 law v8) v9 = true ∧
  same (Stripe.step 6 7 79 law v9) v10 = true ∧
  same (Stripe.step 6 7 79 law v10) v11 = true ∧
  same (Stripe.step 6 7 79 law v11) v12 = true
theorem hFine0Q6 : Fine0Q6 :=
  ⟨Pair54.Stripe.Q6.Fine0.initOK, Pair54.Stripe.Q6.Fine0.m1, Pair54.Stripe.Q6.Fine0.m2, Pair54.Stripe.Q6.Fine0.m3, Pair54.Stripe.Q6.Fine0.m4, Pair54.Stripe.Q6.Fine0.m5, Pair54.Stripe.Q6.Fine0.m6, Pair54.Stripe.Q6.Fine0.m7, Pair54.Stripe.Q6.Fine0.m8, Pair54.Stripe.Q6.Fine0.m9, Pair54.Stripe.Q6.Fine0.m10, Pair54.Stripe.Q6.Fine0.m11, Pair54.Stripe.Q6.Fine0.m12⟩
open Pair54.Stripe.Q6.Fork0 in
def Fork0Q6 : Prop :=
  same (cells 6 5 fun a b _ => atH base a b 0) v0 = true ∧
  same (Stripe.step 6 5 28 law v0) v1 = true ∧
  same (Stripe.step 6 5 28 law v1) v2 = true ∧
  same (Stripe.step 6 5 28 law v2) v3 = true ∧
  same (Stripe.step 6 5 28 law v3) v4 = true ∧
  same (Stripe.step 6 5 28 law v4) v5 = true ∧
  same (Stripe.step 6 5 28 law v5) v6 = true ∧
  same (Stripe.step 6 5 28 law v6) v7 = true ∧
  same (Stripe.step 6 5 28 law v7) v8 = true ∧
  same (Stripe.step 6 5 28 law v8) v9 = true ∧
  same (Stripe.step 6 5 28 law v9) v10 = true ∧
  same (Stripe.step 6 5 28 law v10) v11 = true
theorem hFork0Q6 : Fork0Q6 :=
  ⟨Pair54.Stripe.Q6.Fork0.initOK, Pair54.Stripe.Q6.Fork0.m1, Pair54.Stripe.Q6.Fork0.m2, Pair54.Stripe.Q6.Fork0.m3, Pair54.Stripe.Q6.Fork0.m4, Pair54.Stripe.Q6.Fork0.m5, Pair54.Stripe.Q6.Fork0.m6, Pair54.Stripe.Q6.Fork0.m7, Pair54.Stripe.Q6.Fork0.m8, Pair54.Stripe.Q6.Fork0.m9, Pair54.Stripe.Q6.Fork0.m10, Pair54.Stripe.Q6.Fork0.m11⟩
open Pair54.Stripe.Q6.Fork2 in
def Fork2Q6 : Prop :=
  same (cells 6 5 fun a b _ => atH base a b 0) v0 = true ∧
  same (Stripe.step 6 5 28 law v0) v1 = true ∧
  same (Stripe.step 6 5 28 law v1) v2 = true ∧
  same (Stripe.step 6 5 28 law v2) v3 = true ∧
  same (Stripe.step 6 5 28 law v3) v4 = true ∧
  same (Stripe.step 6 5 28 law v4) v5 = true ∧
  same (Stripe.step 6 5 28 law v5) v6 = true ∧
  same (Stripe.step 6 5 28 law v6) v7 = true ∧
  same (Stripe.step 6 5 28 law v7) v8 = true ∧
  same (Stripe.step 6 5 28 law v8) v9 = true ∧
  same (Stripe.step 6 5 28 law v9) v10 = true ∧
  same (Stripe.step 6 5 28 law v10) v11 = true
theorem hFork2Q6 : Fork2Q6 :=
  ⟨Pair54.Stripe.Q6.Fork2.initOK, Pair54.Stripe.Q6.Fork2.m1, Pair54.Stripe.Q6.Fork2.m2, Pair54.Stripe.Q6.Fork2.m3, Pair54.Stripe.Q6.Fork2.m4, Pair54.Stripe.Q6.Fork2.m5, Pair54.Stripe.Q6.Fork2.m6, Pair54.Stripe.Q6.Fork2.m7, Pair54.Stripe.Q6.Fork2.m8, Pair54.Stripe.Q6.Fork2.m9, Pair54.Stripe.Q6.Fork2.m10, Pair54.Stripe.Q6.Fork2.m11⟩
open Pair54.Stripe.Q6 in
def Route2Q6 : Prop :=
  verifyFine Fine2.val2 2 (source5 2 6).bins = true ∧
  verifyFine Fine0.val2 0 (source5 2 6).bins = true ∧
  verifyFine Fine1.val2 1 (source5 2 6).bins = true ∧
  verifyFork Fork0.val2 Fork2.val2 [0,0,0,0,0,0,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21] (source5 2 6).fork = true ∧
  equalCells R2U64bill (source5 2 6).next2 = true ∧
  equalCells R3U64bill (source5 2 6).next3 = true
theorem hRoute2Q6 : Route2Q6 :=
  ⟨Pair54.Stripe.Q6.point22, Pair54.Stripe.Q6.point20, Pair54.Stripe.Q6.point21, Pair54.Stripe.Q6.fork2, Pair54.Stripe.Q6.R2U64loss, Pair54.Stripe.Q6.R3U64loss⟩
open Pair54.Stripe.Q6 in
def Route1Q6 : Prop :=
  verifyFine Fine2.val1 2 (source5 1 6).bins = true ∧
  verifyFine Fine0.val1 0 (source5 1 6).bins = true ∧
  verifyFine Fine1.val1 1 (source5 1 6).bins = true ∧
  verifyFork Fork0.val1 Fork2.val1 [0,0,0,0,0,0,1,2,3,4,5,1,6,0,7,8,9,10,11,12,13,14,15,16,17,18,19,20] (source5 1 6).fork = true ∧
  equalCells R2U32bill (source5 1 6).next2 = true ∧
  equalCells R3U32bill (source5 1 6).next3 = true
theorem hRoute1Q6 : Route1Q6 :=
  ⟨Pair54.Stripe.Q6.point12, Pair54.Stripe.Q6.point10, Pair54.Stripe.Q6.point11, Pair54.Stripe.Q6.fork1, Pair54.Stripe.Q6.R2U32loss, Pair54.Stripe.Q6.R3U32loss⟩
open Pair54.Stripe.Q6 in
def Route0Q6 : Prop :=
  verifyFine Fine2.val0 2 (source5 0 6).bins = true ∧
  verifyFine Fine0.val0 0 (source5 0 6).bins = true ∧
  verifyFine Fine1.val0 1 (source5 0 6).bins = true ∧
  verifyFork Fork0.val0 Fork2.val0 [0,0,0,0,0,0,1,2,3,1,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21] (source5 0 6).fork = true ∧
  equalCells R2U16bill (source5 0 6).next2 = true ∧
  equalCells R3U16bill (source5 0 6).next3 = true
theorem hRoute0Q6 : Route0Q6 :=
  ⟨Pair54.Stripe.Q6.point02, Pair54.Stripe.Q6.point00, Pair54.Stripe.Q6.point01, Pair54.Stripe.Q6.fork0, Pair54.Stripe.Q6.R2U16loss, Pair54.Stripe.Q6.R3U16loss⟩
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
open Pair54.Split Pair54.Split.Test7 in
def Dominates7 : Prop :=
  raises Pair54.Split.Kh0 Pair54.Split.Test7.raised0 = true ∧
  raises Pair54.Split.Kh1 Pair54.Split.Test7.raised1 = true ∧
  raises Pair54.Split.Kh2 Pair54.Split.Test7.raised2 = true ∧
  raises Pair54.Split.Kh3 Pair54.Split.Test7.raised3 = true ∧
  raises Pair54.Split.Kh4 Pair54.Split.Test7.raised4 = true
theorem hDominates7 : Dominates7 :=
  ⟨Pair54.Split.Test7.up0, Pair54.Split.Test7.up1, Pair54.Split.Test7.up2, Pair54.Split.Test7.up3, Pair54.Split.Test7.up4⟩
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
theorem edgeCut7 : termCut 7 PDW.A91R7.S12 = true := by decide +kernel
open Pair54.Stripe.Q7.Fine2 in
def Fine2Q7 : Prop :=
  same (cells 7 7 fun a b _ => atH base a b 0) v0 = true ∧
  same (Stripe.step 7 7 79 law v0) v1 = true ∧
  same (Stripe.step 7 7 79 law v1) v2 = true ∧
  same (Stripe.step 7 7 79 law v2) v3 = true ∧
  same (Stripe.step 7 7 79 law v3) v4 = true ∧
  same (Stripe.step 7 7 79 law v4) v5 = true ∧
  same (Stripe.step 7 7 79 law v5) v6 = true ∧
  same (Stripe.step 7 7 79 law v6) v7 = true ∧
  same (Stripe.step 7 7 79 law v7) v8 = true ∧
  same (Stripe.step 7 7 79 law v8) v9 = true ∧
  same (Stripe.step 7 7 79 law v9) v10 = true ∧
  same (Stripe.step 7 7 79 law v10) v11 = true ∧
  same (Stripe.step 7 7 79 law v11) v12 = true
theorem hFine2Q7 : Fine2Q7 :=
  ⟨Pair54.Stripe.Q7.Fine2.initOK, Pair54.Stripe.Q7.Fine2.m1, Pair54.Stripe.Q7.Fine2.m2, Pair54.Stripe.Q7.Fine2.m3, Pair54.Stripe.Q7.Fine2.m4, Pair54.Stripe.Q7.Fine2.m5, Pair54.Stripe.Q7.Fine2.m6, Pair54.Stripe.Q7.Fine2.m7, Pair54.Stripe.Q7.Fine2.m8, Pair54.Stripe.Q7.Fine2.m9, Pair54.Stripe.Q7.Fine2.m10, Pair54.Stripe.Q7.Fine2.m11, Pair54.Stripe.Q7.Fine2.m12⟩
open Pair54.Stripe.Q7.Fine1 in
def Fine1Q7 : Prop :=
  same (cells 7 7 fun a b _ => atH base a b 0) v0 = true ∧
  same (Stripe.step 7 7 79 law v0) v1 = true ∧
  same (Stripe.step 7 7 79 law v1) v2 = true ∧
  same (Stripe.step 7 7 79 law v2) v3 = true ∧
  same (Stripe.step 7 7 79 law v3) v4 = true ∧
  same (Stripe.step 7 7 79 law v4) v5 = true ∧
  same (Stripe.step 7 7 79 law v5) v6 = true ∧
  same (Stripe.step 7 7 79 law v6) v7 = true ∧
  same (Stripe.step 7 7 79 law v7) v8 = true ∧
  same (Stripe.step 7 7 79 law v8) v9 = true ∧
  same (Stripe.step 7 7 79 law v9) v10 = true ∧
  same (Stripe.step 7 7 79 law v10) v11 = true ∧
  same (Stripe.step 7 7 79 law v11) v12 = true
theorem hFine1Q7 : Fine1Q7 :=
  ⟨Pair54.Stripe.Q7.Fine1.initOK, Pair54.Stripe.Q7.Fine1.m1, Pair54.Stripe.Q7.Fine1.m2, Pair54.Stripe.Q7.Fine1.m3, Pair54.Stripe.Q7.Fine1.m4, Pair54.Stripe.Q7.Fine1.m5, Pair54.Stripe.Q7.Fine1.m6, Pair54.Stripe.Q7.Fine1.m7, Pair54.Stripe.Q7.Fine1.m8, Pair54.Stripe.Q7.Fine1.m9, Pair54.Stripe.Q7.Fine1.m10, Pair54.Stripe.Q7.Fine1.m11, Pair54.Stripe.Q7.Fine1.m12⟩
open Pair54.Stripe.Q7.Fine0 in
def Fine0Q7 : Prop :=
  same (cells 7 7 fun a b _ => atH base a b 0) v0 = true ∧
  same (Stripe.step 7 7 79 law v0) v1 = true ∧
  same (Stripe.step 7 7 79 law v1) v2 = true ∧
  same (Stripe.step 7 7 79 law v2) v3 = true ∧
  same (Stripe.step 7 7 79 law v3) v4 = true ∧
  same (Stripe.step 7 7 79 law v4) v5 = true ∧
  same (Stripe.step 7 7 79 law v5) v6 = true ∧
  same (Stripe.step 7 7 79 law v6) v7 = true ∧
  same (Stripe.step 7 7 79 law v7) v8 = true ∧
  same (Stripe.step 7 7 79 law v8) v9 = true ∧
  same (Stripe.step 7 7 79 law v9) v10 = true ∧
  same (Stripe.step 7 7 79 law v10) v11 = true ∧
  same (Stripe.step 7 7 79 law v11) v12 = true
theorem hFine0Q7 : Fine0Q7 :=
  ⟨Pair54.Stripe.Q7.Fine0.initOK, Pair54.Stripe.Q7.Fine0.m1, Pair54.Stripe.Q7.Fine0.m2, Pair54.Stripe.Q7.Fine0.m3, Pair54.Stripe.Q7.Fine0.m4, Pair54.Stripe.Q7.Fine0.m5, Pair54.Stripe.Q7.Fine0.m6, Pair54.Stripe.Q7.Fine0.m7, Pair54.Stripe.Q7.Fine0.m8, Pair54.Stripe.Q7.Fine0.m9, Pair54.Stripe.Q7.Fine0.m10, Pair54.Stripe.Q7.Fine0.m11, Pair54.Stripe.Q7.Fine0.m12⟩
open Pair54.Stripe.Q7.Fork0 in
def Fork0Q7 : Prop :=
  same (cells 7 5 fun a b _ => atH base a b 0) v0 = true ∧
  same (Stripe.step 7 5 28 law v0) v1 = true ∧
  same (Stripe.step 7 5 28 law v1) v2 = true ∧
  same (Stripe.step 7 5 28 law v2) v3 = true ∧
  same (Stripe.step 7 5 28 law v3) v4 = true ∧
  same (Stripe.step 7 5 28 law v4) v5 = true ∧
  same (Stripe.step 7 5 28 law v5) v6 = true ∧
  same (Stripe.step 7 5 28 law v6) v7 = true ∧
  same (Stripe.step 7 5 28 law v7) v8 = true ∧
  same (Stripe.step 7 5 28 law v8) v9 = true ∧
  same (Stripe.step 7 5 28 law v9) v10 = true ∧
  same (Stripe.step 7 5 28 law v10) v11 = true
theorem hFork0Q7 : Fork0Q7 :=
  ⟨Pair54.Stripe.Q7.Fork0.initOK, Pair54.Stripe.Q7.Fork0.m1, Pair54.Stripe.Q7.Fork0.m2, Pair54.Stripe.Q7.Fork0.m3, Pair54.Stripe.Q7.Fork0.m4, Pair54.Stripe.Q7.Fork0.m5, Pair54.Stripe.Q7.Fork0.m6, Pair54.Stripe.Q7.Fork0.m7, Pair54.Stripe.Q7.Fork0.m8, Pair54.Stripe.Q7.Fork0.m9, Pair54.Stripe.Q7.Fork0.m10, Pair54.Stripe.Q7.Fork0.m11⟩
open Pair54.Stripe.Q7.Fork2 in
def Fork2Q7 : Prop :=
  same (cells 7 5 fun a b _ => atH base a b 0) v0 = true ∧
  same (Stripe.step 7 5 28 law v0) v1 = true ∧
  same (Stripe.step 7 5 28 law v1) v2 = true ∧
  same (Stripe.step 7 5 28 law v2) v3 = true ∧
  same (Stripe.step 7 5 28 law v3) v4 = true ∧
  same (Stripe.step 7 5 28 law v4) v5 = true ∧
  same (Stripe.step 7 5 28 law v5) v6 = true ∧
  same (Stripe.step 7 5 28 law v6) v7 = true ∧
  same (Stripe.step 7 5 28 law v7) v8 = true ∧
  same (Stripe.step 7 5 28 law v8) v9 = true ∧
  same (Stripe.step 7 5 28 law v9) v10 = true ∧
  same (Stripe.step 7 5 28 law v10) v11 = true
theorem hFork2Q7 : Fork2Q7 :=
  ⟨Pair54.Stripe.Q7.Fork2.initOK, Pair54.Stripe.Q7.Fork2.m1, Pair54.Stripe.Q7.Fork2.m2, Pair54.Stripe.Q7.Fork2.m3, Pair54.Stripe.Q7.Fork2.m4, Pair54.Stripe.Q7.Fork2.m5, Pair54.Stripe.Q7.Fork2.m6, Pair54.Stripe.Q7.Fork2.m7, Pair54.Stripe.Q7.Fork2.m8, Pair54.Stripe.Q7.Fork2.m9, Pair54.Stripe.Q7.Fork2.m10, Pair54.Stripe.Q7.Fork2.m11⟩
open Pair54.Stripe.Q7 in
def Route2Q7 : Prop :=
  verifyFine Fine2.val2 2 (source5 2 7).bins = true ∧
  verifyFine Fine0.val2 0 (source5 2 7).bins = true ∧
  verifyFine Fine1.val2 1 (source5 2 7).bins = true ∧
  verifyFork Fork0.val2 Fork2.val2 [0,0,0,0,0,0,1,2,2,3,4,5,6,0,7,8,9,10,11,12,13,14,15,16,17,18,19,20] (source5 2 7).fork = true ∧
  equalCells R2U64bill (source5 2 7).next2 = true ∧
  equalCells R3U64bill (source5 2 7).next3 = true
theorem hRoute2Q7 : Route2Q7 :=
  ⟨Pair54.Stripe.Q7.point22, Pair54.Stripe.Q7.point20, Pair54.Stripe.Q7.point21, Pair54.Stripe.Q7.fork2, Pair54.Stripe.Q7.R2U64loss, Pair54.Stripe.Q7.R3U64loss⟩
open Pair54.Stripe.Q7 in
def Route1Q7 : Prop :=
  verifyFine Fine2.val1 2 (source5 1 7).bins = true ∧
  verifyFine Fine0.val1 0 (source5 1 7).bins = true ∧
  verifyFine Fine1.val1 1 (source5 1 7).bins = true ∧
  verifyFork Fork0.val1 Fork2.val1 [0,0,0,0,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23] (source5 1 7).fork = true ∧
  equalCells R2U32bill (source5 1 7).next2 = true ∧
  equalCells R3U32bill (source5 1 7).next3 = true
theorem hRoute1Q7 : Route1Q7 :=
  ⟨Pair54.Stripe.Q7.point12, Pair54.Stripe.Q7.point10, Pair54.Stripe.Q7.point11, Pair54.Stripe.Q7.fork1, Pair54.Stripe.Q7.R2U32loss, Pair54.Stripe.Q7.R3U32loss⟩
open Pair54.Stripe.Q7 in
def Route0Q7 : Prop :=
  verifyFine Fine2.val0 2 (source5 0 7).bins = true ∧
  verifyFine Fine0.val0 0 (source5 0 7).bins = true ∧
  verifyFine Fine1.val0 1 (source5 0 7).bins = true ∧
  verifyFork Fork0.val0 Fork2.val0 [0,0,0,0,0,1,2,2,3,1,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21] (source5 0 7).fork = true ∧
  equalCells R2U16bill (source5 0 7).next2 = true ∧
  equalCells R3U16bill (source5 0 7).next3 = true
theorem hRoute0Q7 : Route0Q7 :=
  ⟨Pair54.Stripe.Q7.point02, Pair54.Stripe.Q7.point00, Pair54.Stripe.Q7.point01, Pair54.Stripe.Q7.fork0, Pair54.Stripe.Q7.R2U16loss, Pair54.Stripe.Q7.R3U16loss⟩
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
open Pair54.Split Pair54.Split.Test8 in
def Dominates8 : Prop :=
  raises Pair54.Split.Kh0 Pair54.Split.Test8.raised0 = true ∧
  raises Pair54.Split.Kh1 Pair54.Split.Test8.raised1 = true ∧
  raises Pair54.Split.Kh2 Pair54.Split.Test8.raised2 = true ∧
  raises Pair54.Split.Kh3 Pair54.Split.Test8.raised3 = true ∧
  raises Pair54.Split.Kh4 Pair54.Split.Test8.raised4 = true
theorem hDominates8 : Dominates8 :=
  ⟨Pair54.Split.Test8.up0, Pair54.Split.Test8.up1, Pair54.Split.Test8.up2, Pair54.Split.Test8.up3, Pair54.Split.Test8.up4⟩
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
theorem edgeCut8 : termCut 8 PDW.A91R8.S12 = true := by decide +kernel
open Pair54.Stripe.Q8.Fine2 in
def Fine2Q8 : Prop :=
  same (cells 8 7 fun a b _ => atH base a b 0) v0 = true ∧
  same (Stripe.step 8 7 79 law v0) v1 = true ∧
  same (Stripe.step 8 7 79 law v1) v2 = true ∧
  same (Stripe.step 8 7 79 law v2) v3 = true ∧
  same (Stripe.step 8 7 79 law v3) v4 = true ∧
  same (Stripe.step 8 7 79 law v4) v5 = true ∧
  same (Stripe.step 8 7 79 law v5) v6 = true ∧
  same (Stripe.step 8 7 79 law v6) v7 = true ∧
  same (Stripe.step 8 7 79 law v7) v8 = true ∧
  same (Stripe.step 8 7 79 law v8) v9 = true ∧
  same (Stripe.step 8 7 79 law v9) v10 = true ∧
  same (Stripe.step 8 7 79 law v10) v11 = true ∧
  same (Stripe.step 8 7 79 law v11) v12 = true
theorem hFine2Q8 : Fine2Q8 :=
  ⟨Pair54.Stripe.Q8.Fine2.initOK, Pair54.Stripe.Q8.Fine2.m1, Pair54.Stripe.Q8.Fine2.m2, Pair54.Stripe.Q8.Fine2.m3, Pair54.Stripe.Q8.Fine2.m4, Pair54.Stripe.Q8.Fine2.m5, Pair54.Stripe.Q8.Fine2.m6, Pair54.Stripe.Q8.Fine2.m7, Pair54.Stripe.Q8.Fine2.m8, Pair54.Stripe.Q8.Fine2.m9, Pair54.Stripe.Q8.Fine2.m10, Pair54.Stripe.Q8.Fine2.m11, Pair54.Stripe.Q8.Fine2.m12⟩
open Pair54.Stripe.Q8.Fine1 in
def Fine1Q8 : Prop :=
  same (cells 8 7 fun a b _ => atH base a b 0) v0 = true ∧
  same (Stripe.step 8 7 79 law v0) v1 = true ∧
  same (Stripe.step 8 7 79 law v1) v2 = true ∧
  same (Stripe.step 8 7 79 law v2) v3 = true ∧
  same (Stripe.step 8 7 79 law v3) v4 = true ∧
  same (Stripe.step 8 7 79 law v4) v5 = true ∧
  same (Stripe.step 8 7 79 law v5) v6 = true ∧
  same (Stripe.step 8 7 79 law v6) v7 = true ∧
  same (Stripe.step 8 7 79 law v7) v8 = true ∧
  same (Stripe.step 8 7 79 law v8) v9 = true ∧
  same (Stripe.step 8 7 79 law v9) v10 = true ∧
  same (Stripe.step 8 7 79 law v10) v11 = true ∧
  same (Stripe.step 8 7 79 law v11) v12 = true
theorem hFine1Q8 : Fine1Q8 :=
  ⟨Pair54.Stripe.Q8.Fine1.initOK, Pair54.Stripe.Q8.Fine1.m1, Pair54.Stripe.Q8.Fine1.m2, Pair54.Stripe.Q8.Fine1.m3, Pair54.Stripe.Q8.Fine1.m4, Pair54.Stripe.Q8.Fine1.m5, Pair54.Stripe.Q8.Fine1.m6, Pair54.Stripe.Q8.Fine1.m7, Pair54.Stripe.Q8.Fine1.m8, Pair54.Stripe.Q8.Fine1.m9, Pair54.Stripe.Q8.Fine1.m10, Pair54.Stripe.Q8.Fine1.m11, Pair54.Stripe.Q8.Fine1.m12⟩
open Pair54.Stripe.Q8.Fine0 in
def Fine0Q8 : Prop :=
  same (cells 8 7 fun a b _ => atH base a b 0) v0 = true ∧
  same (Stripe.step 8 7 79 law v0) v1 = true ∧
  same (Stripe.step 8 7 79 law v1) v2 = true ∧
  same (Stripe.step 8 7 79 law v2) v3 = true ∧
  same (Stripe.step 8 7 79 law v3) v4 = true ∧
  same (Stripe.step 8 7 79 law v4) v5 = true ∧
  same (Stripe.step 8 7 79 law v5) v6 = true ∧
  same (Stripe.step 8 7 79 law v6) v7 = true ∧
  same (Stripe.step 8 7 79 law v7) v8 = true ∧
  same (Stripe.step 8 7 79 law v8) v9 = true ∧
  same (Stripe.step 8 7 79 law v9) v10 = true ∧
  same (Stripe.step 8 7 79 law v10) v11 = true ∧
  same (Stripe.step 8 7 79 law v11) v12 = true
theorem hFine0Q8 : Fine0Q8 :=
  ⟨Pair54.Stripe.Q8.Fine0.initOK, Pair54.Stripe.Q8.Fine0.m1, Pair54.Stripe.Q8.Fine0.m2, Pair54.Stripe.Q8.Fine0.m3, Pair54.Stripe.Q8.Fine0.m4, Pair54.Stripe.Q8.Fine0.m5, Pair54.Stripe.Q8.Fine0.m6, Pair54.Stripe.Q8.Fine0.m7, Pair54.Stripe.Q8.Fine0.m8, Pair54.Stripe.Q8.Fine0.m9, Pair54.Stripe.Q8.Fine0.m10, Pair54.Stripe.Q8.Fine0.m11, Pair54.Stripe.Q8.Fine0.m12⟩
open Pair54.Stripe.Q8.Fork0 in
def Fork0Q8 : Prop :=
  same (cells 8 5 fun a b _ => atH base a b 0) v0 = true ∧
  same (Stripe.step 8 5 28 law v0) v1 = true ∧
  same (Stripe.step 8 5 28 law v1) v2 = true ∧
  same (Stripe.step 8 5 28 law v2) v3 = true ∧
  same (Stripe.step 8 5 28 law v3) v4 = true ∧
  same (Stripe.step 8 5 28 law v4) v5 = true ∧
  same (Stripe.step 8 5 28 law v5) v6 = true ∧
  same (Stripe.step 8 5 28 law v6) v7 = true ∧
  same (Stripe.step 8 5 28 law v7) v8 = true ∧
  same (Stripe.step 8 5 28 law v8) v9 = true ∧
  same (Stripe.step 8 5 28 law v9) v10 = true ∧
  same (Stripe.step 8 5 28 law v10) v11 = true
theorem hFork0Q8 : Fork0Q8 :=
  ⟨Pair54.Stripe.Q8.Fork0.initOK, Pair54.Stripe.Q8.Fork0.m1, Pair54.Stripe.Q8.Fork0.m2, Pair54.Stripe.Q8.Fork0.m3, Pair54.Stripe.Q8.Fork0.m4, Pair54.Stripe.Q8.Fork0.m5, Pair54.Stripe.Q8.Fork0.m6, Pair54.Stripe.Q8.Fork0.m7, Pair54.Stripe.Q8.Fork0.m8, Pair54.Stripe.Q8.Fork0.m9, Pair54.Stripe.Q8.Fork0.m10, Pair54.Stripe.Q8.Fork0.m11⟩
open Pair54.Stripe.Q8.Fork2 in
def Fork2Q8 : Prop :=
  same (cells 8 5 fun a b _ => atH base a b 0) v0 = true ∧
  same (Stripe.step 8 5 28 law v0) v1 = true ∧
  same (Stripe.step 8 5 28 law v1) v2 = true ∧
  same (Stripe.step 8 5 28 law v2) v3 = true ∧
  same (Stripe.step 8 5 28 law v3) v4 = true ∧
  same (Stripe.step 8 5 28 law v4) v5 = true ∧
  same (Stripe.step 8 5 28 law v5) v6 = true ∧
  same (Stripe.step 8 5 28 law v6) v7 = true ∧
  same (Stripe.step 8 5 28 law v7) v8 = true ∧
  same (Stripe.step 8 5 28 law v8) v9 = true ∧
  same (Stripe.step 8 5 28 law v9) v10 = true ∧
  same (Stripe.step 8 5 28 law v10) v11 = true
theorem hFork2Q8 : Fork2Q8 :=
  ⟨Pair54.Stripe.Q8.Fork2.initOK, Pair54.Stripe.Q8.Fork2.m1, Pair54.Stripe.Q8.Fork2.m2, Pair54.Stripe.Q8.Fork2.m3, Pair54.Stripe.Q8.Fork2.m4, Pair54.Stripe.Q8.Fork2.m5, Pair54.Stripe.Q8.Fork2.m6, Pair54.Stripe.Q8.Fork2.m7, Pair54.Stripe.Q8.Fork2.m8, Pair54.Stripe.Q8.Fork2.m9, Pair54.Stripe.Q8.Fork2.m10, Pair54.Stripe.Q8.Fork2.m11⟩
open Pair54.Stripe.Q8 in
def Route2Q8 : Prop :=
  verifyFine Fine2.val2 2 (source5 2 8).bins = true ∧
  verifyFine Fine0.val2 0 (source5 2 8).bins = true ∧
  verifyFine Fine1.val2 1 (source5 2 8).bins = true ∧
  verifyFork Fork0.val2 Fork2.val2 [0,0,0,0,0,1,2,3,2,4,5,6,7,0,8,9,10,11,12,13,14,15,16,17,18,19,20,21] (source5 2 8).fork = true ∧
  equalCells R2U64bill (source5 2 8).next2 = true ∧
  equalCells R3U64bill (source5 2 8).next3 = true
theorem hRoute2Q8 : Route2Q8 :=
  ⟨Pair54.Stripe.Q8.point22, Pair54.Stripe.Q8.point20, Pair54.Stripe.Q8.point21, Pair54.Stripe.Q8.fork2, Pair54.Stripe.Q8.R2U64loss, Pair54.Stripe.Q8.R3U64loss⟩
open Pair54.Stripe.Q8 in
def Route1Q8 : Prop :=
  verifyFine Fine2.val1 2 (source5 1 8).bins = true ∧
  verifyFine Fine0.val1 0 (source5 1 8).bins = true ∧
  verifyFine Fine1.val1 1 (source5 1 8).bins = true ∧
  verifyFork Fork0.val1 Fork2.val1 [0,0,0,0,0,1,2,2,3,4,5,0,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21] (source5 1 8).fork = true ∧
  equalCells R2U32bill (source5 1 8).next2 = true ∧
  equalCells R3U32bill (source5 1 8).next3 = true
theorem hRoute1Q8 : Route1Q8 :=
  ⟨Pair54.Stripe.Q8.point12, Pair54.Stripe.Q8.point10, Pair54.Stripe.Q8.point11, Pair54.Stripe.Q8.fork1, Pair54.Stripe.Q8.R2U32loss, Pair54.Stripe.Q8.R3U32loss⟩
open Pair54.Stripe.Q8 in
def Route0Q8 : Prop :=
  verifyFine Fine2.val0 2 (source5 0 8).bins = true ∧
  verifyFine Fine0.val0 0 (source5 0 8).bins = true ∧
  verifyFine Fine1.val0 1 (source5 0 8).bins = true ∧
  verifyFork Fork0.val0 Fork2.val0 [0,0,0,0,1,2,3,2,4,5,6,7,0,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22] (source5 0 8).fork = true ∧
  equalCells R2U16bill (source5 0 8).next2 = true ∧
  equalCells R3U16bill (source5 0 8).next3 = true
theorem hRoute0Q8 : Route0Q8 :=
  ⟨Pair54.Stripe.Q8.point02, Pair54.Stripe.Q8.point00, Pair54.Stripe.Q8.point01, Pair54.Stripe.Q8.fork0, Pair54.Stripe.Q8.R2U16loss, Pair54.Stripe.Q8.R3U16loss⟩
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
open Pair54.Split Pair54.Split.Test9 in
def Dominates9 : Prop :=
  raises Pair54.Split.Kh0 Pair54.Split.Test9.raised0 = true ∧
  raises Pair54.Split.Kh1 Pair54.Split.Test9.raised1 = true ∧
  raises Pair54.Split.Kh2 Pair54.Split.Test9.raised2 = true ∧
  raises Pair54.Split.Kh3 Pair54.Split.Test9.raised3 = true ∧
  raises Pair54.Split.Kh4 Pair54.Split.Test9.raised4 = true
theorem hDominates9 : Dominates9 :=
  ⟨Pair54.Split.Test9.up0, Pair54.Split.Test9.up1, Pair54.Split.Test9.up2, Pair54.Split.Test9.up3, Pair54.Split.Test9.up4⟩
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
theorem edgeCut9 : termCut 9 PDW.A91R9.S12 = true := by decide +kernel
open Pair54.Stripe.Q9.Fine2 in
def Fine2Q9 : Prop :=
  same (cells 9 7 fun a b _ => atH base a b 0) v0 = true ∧
  same (Stripe.step 9 7 79 law v0) v1 = true ∧
  same (Stripe.step 9 7 79 law v1) v2 = true ∧
  same (Stripe.step 9 7 79 law v2) v3 = true ∧
  same (Stripe.step 9 7 79 law v3) v4 = true ∧
  same (Stripe.step 9 7 79 law v4) v5 = true ∧
  same (Stripe.step 9 7 79 law v5) v6 = true ∧
  same (Stripe.step 9 7 79 law v6) v7 = true ∧
  same (Stripe.step 9 7 79 law v7) v8 = true ∧
  same (Stripe.step 9 7 79 law v8) v9 = true ∧
  same (Stripe.step 9 7 79 law v9) v10 = true ∧
  same (Stripe.step 9 7 79 law v10) v11 = true ∧
  same (Stripe.step 9 7 79 law v11) v12 = true
theorem hFine2Q9 : Fine2Q9 :=
  ⟨Pair54.Stripe.Q9.Fine2.initOK, Pair54.Stripe.Q9.Fine2.m1, Pair54.Stripe.Q9.Fine2.m2, Pair54.Stripe.Q9.Fine2.m3, Pair54.Stripe.Q9.Fine2.m4, Pair54.Stripe.Q9.Fine2.m5, Pair54.Stripe.Q9.Fine2.m6, Pair54.Stripe.Q9.Fine2.m7, Pair54.Stripe.Q9.Fine2.m8, Pair54.Stripe.Q9.Fine2.m9, Pair54.Stripe.Q9.Fine2.m10, Pair54.Stripe.Q9.Fine2.m11, Pair54.Stripe.Q9.Fine2.m12⟩
open Pair54.Stripe.Q9.Fine1 in
def Fine1Q9 : Prop :=
  same (cells 9 7 fun a b _ => atH base a b 0) v0 = true ∧
  same (Stripe.step 9 7 79 law v0) v1 = true ∧
  same (Stripe.step 9 7 79 law v1) v2 = true ∧
  same (Stripe.step 9 7 79 law v2) v3 = true ∧
  same (Stripe.step 9 7 79 law v3) v4 = true ∧
  same (Stripe.step 9 7 79 law v4) v5 = true ∧
  same (Stripe.step 9 7 79 law v5) v6 = true ∧
  same (Stripe.step 9 7 79 law v6) v7 = true ∧
  same (Stripe.step 9 7 79 law v7) v8 = true ∧
  same (Stripe.step 9 7 79 law v8) v9 = true ∧
  same (Stripe.step 9 7 79 law v9) v10 = true ∧
  same (Stripe.step 9 7 79 law v10) v11 = true ∧
  same (Stripe.step 9 7 79 law v11) v12 = true
theorem hFine1Q9 : Fine1Q9 :=
  ⟨Pair54.Stripe.Q9.Fine1.initOK, Pair54.Stripe.Q9.Fine1.m1, Pair54.Stripe.Q9.Fine1.m2, Pair54.Stripe.Q9.Fine1.m3, Pair54.Stripe.Q9.Fine1.m4, Pair54.Stripe.Q9.Fine1.m5, Pair54.Stripe.Q9.Fine1.m6, Pair54.Stripe.Q9.Fine1.m7, Pair54.Stripe.Q9.Fine1.m8, Pair54.Stripe.Q9.Fine1.m9, Pair54.Stripe.Q9.Fine1.m10, Pair54.Stripe.Q9.Fine1.m11, Pair54.Stripe.Q9.Fine1.m12⟩
open Pair54.Stripe.Q9.Fine0 in
def Fine0Q9 : Prop :=
  same (cells 9 7 fun a b _ => atH base a b 0) v0 = true ∧
  same (Stripe.step 9 7 79 law v0) v1 = true ∧
  same (Stripe.step 9 7 79 law v1) v2 = true ∧
  same (Stripe.step 9 7 79 law v2) v3 = true ∧
  same (Stripe.step 9 7 79 law v3) v4 = true ∧
  same (Stripe.step 9 7 79 law v4) v5 = true ∧
  same (Stripe.step 9 7 79 law v5) v6 = true ∧
  same (Stripe.step 9 7 79 law v6) v7 = true ∧
  same (Stripe.step 9 7 79 law v7) v8 = true ∧
  same (Stripe.step 9 7 79 law v8) v9 = true ∧
  same (Stripe.step 9 7 79 law v9) v10 = true ∧
  same (Stripe.step 9 7 79 law v10) v11 = true ∧
  same (Stripe.step 9 7 79 law v11) v12 = true
theorem hFine0Q9 : Fine0Q9 :=
  ⟨Pair54.Stripe.Q9.Fine0.initOK, Pair54.Stripe.Q9.Fine0.m1, Pair54.Stripe.Q9.Fine0.m2, Pair54.Stripe.Q9.Fine0.m3, Pair54.Stripe.Q9.Fine0.m4, Pair54.Stripe.Q9.Fine0.m5, Pair54.Stripe.Q9.Fine0.m6, Pair54.Stripe.Q9.Fine0.m7, Pair54.Stripe.Q9.Fine0.m8, Pair54.Stripe.Q9.Fine0.m9, Pair54.Stripe.Q9.Fine0.m10, Pair54.Stripe.Q9.Fine0.m11, Pair54.Stripe.Q9.Fine0.m12⟩
open Pair54.Stripe.Q9.Fork0 in
def Fork0Q9 : Prop :=
  same (cells 9 5 fun a b _ => atH base a b 0) v0 = true ∧
  same (Stripe.step 9 5 28 law v0) v1 = true ∧
  same (Stripe.step 9 5 28 law v1) v2 = true ∧
  same (Stripe.step 9 5 28 law v2) v3 = true ∧
  same (Stripe.step 9 5 28 law v3) v4 = true ∧
  same (Stripe.step 9 5 28 law v4) v5 = true ∧
  same (Stripe.step 9 5 28 law v5) v6 = true ∧
  same (Stripe.step 9 5 28 law v6) v7 = true ∧
  same (Stripe.step 9 5 28 law v7) v8 = true ∧
  same (Stripe.step 9 5 28 law v8) v9 = true ∧
  same (Stripe.step 9 5 28 law v9) v10 = true ∧
  same (Stripe.step 9 5 28 law v10) v11 = true
theorem hFork0Q9 : Fork0Q9 :=
  ⟨Pair54.Stripe.Q9.Fork0.initOK, Pair54.Stripe.Q9.Fork0.m1, Pair54.Stripe.Q9.Fork0.m2, Pair54.Stripe.Q9.Fork0.m3, Pair54.Stripe.Q9.Fork0.m4, Pair54.Stripe.Q9.Fork0.m5, Pair54.Stripe.Q9.Fork0.m6, Pair54.Stripe.Q9.Fork0.m7, Pair54.Stripe.Q9.Fork0.m8, Pair54.Stripe.Q9.Fork0.m9, Pair54.Stripe.Q9.Fork0.m10, Pair54.Stripe.Q9.Fork0.m11⟩
open Pair54.Stripe.Q9.Fork2 in
def Fork2Q9 : Prop :=
  same (cells 9 5 fun a b _ => atH base a b 0) v0 = true ∧
  same (Stripe.step 9 5 28 law v0) v1 = true ∧
  same (Stripe.step 9 5 28 law v1) v2 = true ∧
  same (Stripe.step 9 5 28 law v2) v3 = true ∧
  same (Stripe.step 9 5 28 law v3) v4 = true ∧
  same (Stripe.step 9 5 28 law v4) v5 = true ∧
  same (Stripe.step 9 5 28 law v5) v6 = true ∧
  same (Stripe.step 9 5 28 law v6) v7 = true ∧
  same (Stripe.step 9 5 28 law v7) v8 = true ∧
  same (Stripe.step 9 5 28 law v8) v9 = true ∧
  same (Stripe.step 9 5 28 law v9) v10 = true ∧
  same (Stripe.step 9 5 28 law v10) v11 = true
theorem hFork2Q9 : Fork2Q9 :=
  ⟨Pair54.Stripe.Q9.Fork2.initOK, Pair54.Stripe.Q9.Fork2.m1, Pair54.Stripe.Q9.Fork2.m2, Pair54.Stripe.Q9.Fork2.m3, Pair54.Stripe.Q9.Fork2.m4, Pair54.Stripe.Q9.Fork2.m5, Pair54.Stripe.Q9.Fork2.m6, Pair54.Stripe.Q9.Fork2.m7, Pair54.Stripe.Q9.Fork2.m8, Pair54.Stripe.Q9.Fork2.m9, Pair54.Stripe.Q9.Fork2.m10, Pair54.Stripe.Q9.Fork2.m11⟩
open Pair54.Stripe.Q9 in
def Route2Q9 : Prop :=
  verifyFine Fine2.val2 2 (source5 2 9).bins = true ∧
  verifyFine Fine0.val2 0 (source5 2 9).bins = true ∧
  verifyFine Fine1.val2 1 (source5 2 9).bins = true ∧
  verifyFork Fork0.val2 Fork2.val2 [0,0,0,0,0,1,2,2,3,1,4,0,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20] (source5 2 9).fork = true ∧
  equalCells R2U64bill (source5 2 9).next2 = true ∧
  equalCells R3U64bill (source5 2 9).next3 = true
theorem hRoute2Q9 : Route2Q9 :=
  ⟨Pair54.Stripe.Q9.point22, Pair54.Stripe.Q9.point20, Pair54.Stripe.Q9.point21, Pair54.Stripe.Q9.fork2, Pair54.Stripe.Q9.R2U64loss, Pair54.Stripe.Q9.R3U64loss⟩
open Pair54.Stripe.Q9 in
def Route1Q9 : Prop :=
  verifyFine Fine2.val1 2 (source5 1 9).bins = true ∧
  verifyFine Fine0.val1 0 (source5 1 9).bins = true ∧
  verifyFine Fine1.val1 1 (source5 1 9).bins = true ∧
  verifyFork Fork0.val1 Fork2.val1 [0,0,0,0,1,2,3,2,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23] (source5 1 9).fork = true ∧
  equalCells R2U32bill (source5 1 9).next2 = true ∧
  equalCells R3U32bill (source5 1 9).next3 = true
theorem hRoute1Q9 : Route1Q9 :=
  ⟨Pair54.Stripe.Q9.point12, Pair54.Stripe.Q9.point10, Pair54.Stripe.Q9.point11, Pair54.Stripe.Q9.fork1, Pair54.Stripe.Q9.R2U32loss, Pair54.Stripe.Q9.R3U32loss⟩
open Pair54.Stripe.Q9 in
def Route0Q9 : Prop :=
  verifyFine Fine2.val0 2 (source5 0 9).bins = true ∧
  verifyFine Fine0.val0 0 (source5 0 9).bins = true ∧
  verifyFine Fine1.val0 1 (source5 0 9).bins = true ∧
  verifyFork Fork0.val0 Fork2.val0 [0,0,0,1,2,3,3,4,5,6,1,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23] (source5 0 9).fork = true ∧
  equalCells R2U16bill (source5 0 9).next2 = true ∧
  equalCells R3U16bill (source5 0 9).next3 = true
theorem hRoute0Q9 : Route0Q9 :=
  ⟨Pair54.Stripe.Q9.point02, Pair54.Stripe.Q9.point00, Pair54.Stripe.Q9.point01, Pair54.Stripe.Q9.fork0, Pair54.Stripe.Q9.R2U16loss, Pair54.Stripe.Q9.R3U16loss⟩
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
open Pair54.Split Pair54.Split.Test10 in
def Dominates10 : Prop :=
  raises Pair54.Split.Kh0 Pair54.Split.Test10.raised0 = true ∧
  raises Pair54.Split.Kh1 Pair54.Split.Test10.raised1 = true ∧
  raises Pair54.Split.Kh2 Pair54.Split.Test10.raised2 = true ∧
  raises Pair54.Split.Kh3 Pair54.Split.Test10.raised3 = true ∧
  raises Pair54.Split.Kh4 Pair54.Split.Test10.raised4 = true
theorem hDominates10 : Dominates10 :=
  ⟨Pair54.Split.Test10.up0, Pair54.Split.Test10.up1, Pair54.Split.Test10.up2, Pair54.Split.Test10.up3, Pair54.Split.Test10.up4⟩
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
theorem edgeCut10 : termCut 10 PDW.A91R10.S12 = true := by decide +kernel
open Pair54.Stripe.Q10.Fine2 in
def Fine2Q10 : Prop :=
  same (cells 10 7 fun a b _ => atH base a b 0) v0 = true ∧
  same (Stripe.step 10 7 79 law v0) v1 = true ∧
  same (Stripe.step 10 7 79 law v1) v2 = true ∧
  same (Stripe.step 10 7 79 law v2) v3 = true ∧
  same (Stripe.step 10 7 79 law v3) v4 = true ∧
  same (Stripe.step 10 7 79 law v4) v5 = true ∧
  same (Stripe.step 10 7 79 law v5) v6 = true ∧
  same (Stripe.step 10 7 79 law v6) v7 = true ∧
  same (Stripe.step 10 7 79 law v7) v8 = true ∧
  same (Stripe.step 10 7 79 law v8) v9 = true ∧
  same (Stripe.step 10 7 79 law v9) v10 = true ∧
  same (Stripe.step 10 7 79 law v10) v11 = true ∧
  same (Stripe.step 10 7 79 law v11) v12 = true
theorem hFine2Q10 : Fine2Q10 :=
  ⟨Pair54.Stripe.Q10.Fine2.initOK, Pair54.Stripe.Q10.Fine2.m1, Pair54.Stripe.Q10.Fine2.m2, Pair54.Stripe.Q10.Fine2.m3, Pair54.Stripe.Q10.Fine2.m4, Pair54.Stripe.Q10.Fine2.m5, Pair54.Stripe.Q10.Fine2.m6, Pair54.Stripe.Q10.Fine2.m7, Pair54.Stripe.Q10.Fine2.m8, Pair54.Stripe.Q10.Fine2.m9, Pair54.Stripe.Q10.Fine2.m10, Pair54.Stripe.Q10.Fine2.m11, Pair54.Stripe.Q10.Fine2.m12⟩
open Pair54.Stripe.Q10.Fine1 in
def Fine1Q10 : Prop :=
  same (cells 10 7 fun a b _ => atH base a b 0) v0 = true ∧
  same (Stripe.step 10 7 79 law v0) v1 = true ∧
  same (Stripe.step 10 7 79 law v1) v2 = true ∧
  same (Stripe.step 10 7 79 law v2) v3 = true ∧
  same (Stripe.step 10 7 79 law v3) v4 = true ∧
  same (Stripe.step 10 7 79 law v4) v5 = true ∧
  same (Stripe.step 10 7 79 law v5) v6 = true ∧
  same (Stripe.step 10 7 79 law v6) v7 = true ∧
  same (Stripe.step 10 7 79 law v7) v8 = true ∧
  same (Stripe.step 10 7 79 law v8) v9 = true ∧
  same (Stripe.step 10 7 79 law v9) v10 = true ∧
  same (Stripe.step 10 7 79 law v10) v11 = true ∧
  same (Stripe.step 10 7 79 law v11) v12 = true
theorem hFine1Q10 : Fine1Q10 :=
  ⟨Pair54.Stripe.Q10.Fine1.initOK, Pair54.Stripe.Q10.Fine1.m1, Pair54.Stripe.Q10.Fine1.m2, Pair54.Stripe.Q10.Fine1.m3, Pair54.Stripe.Q10.Fine1.m4, Pair54.Stripe.Q10.Fine1.m5, Pair54.Stripe.Q10.Fine1.m6, Pair54.Stripe.Q10.Fine1.m7, Pair54.Stripe.Q10.Fine1.m8, Pair54.Stripe.Q10.Fine1.m9, Pair54.Stripe.Q10.Fine1.m10, Pair54.Stripe.Q10.Fine1.m11, Pair54.Stripe.Q10.Fine1.m12⟩
open Pair54.Stripe.Q10.Fine0 in
def Fine0Q10 : Prop :=
  same (cells 10 7 fun a b _ => atH base a b 0) v0 = true ∧
  same (Stripe.step 10 7 79 law v0) v1 = true ∧
  same (Stripe.step 10 7 79 law v1) v2 = true ∧
  same (Stripe.step 10 7 79 law v2) v3 = true ∧
  same (Stripe.step 10 7 79 law v3) v4 = true ∧
  same (Stripe.step 10 7 79 law v4) v5 = true ∧
  same (Stripe.step 10 7 79 law v5) v6 = true ∧
  same (Stripe.step 10 7 79 law v6) v7 = true ∧
  same (Stripe.step 10 7 79 law v7) v8 = true ∧
  same (Stripe.step 10 7 79 law v8) v9 = true ∧
  same (Stripe.step 10 7 79 law v9) v10 = true ∧
  same (Stripe.step 10 7 79 law v10) v11 = true ∧
  same (Stripe.step 10 7 79 law v11) v12 = true
theorem hFine0Q10 : Fine0Q10 :=
  ⟨Pair54.Stripe.Q10.Fine0.initOK, Pair54.Stripe.Q10.Fine0.m1, Pair54.Stripe.Q10.Fine0.m2, Pair54.Stripe.Q10.Fine0.m3, Pair54.Stripe.Q10.Fine0.m4, Pair54.Stripe.Q10.Fine0.m5, Pair54.Stripe.Q10.Fine0.m6, Pair54.Stripe.Q10.Fine0.m7, Pair54.Stripe.Q10.Fine0.m8, Pair54.Stripe.Q10.Fine0.m9, Pair54.Stripe.Q10.Fine0.m10, Pair54.Stripe.Q10.Fine0.m11, Pair54.Stripe.Q10.Fine0.m12⟩
open Pair54.Stripe.Q10.Fork0 in
def Fork0Q10 : Prop :=
  same (cells 10 5 fun a b _ => atH base a b 0) v0 = true ∧
  same (Stripe.step 10 5 28 law v0) v1 = true ∧
  same (Stripe.step 10 5 28 law v1) v2 = true ∧
  same (Stripe.step 10 5 28 law v2) v3 = true ∧
  same (Stripe.step 10 5 28 law v3) v4 = true ∧
  same (Stripe.step 10 5 28 law v4) v5 = true ∧
  same (Stripe.step 10 5 28 law v5) v6 = true ∧
  same (Stripe.step 10 5 28 law v6) v7 = true ∧
  same (Stripe.step 10 5 28 law v7) v8 = true ∧
  same (Stripe.step 10 5 28 law v8) v9 = true ∧
  same (Stripe.step 10 5 28 law v9) v10 = true ∧
  same (Stripe.step 10 5 28 law v10) v11 = true
theorem hFork0Q10 : Fork0Q10 :=
  ⟨Pair54.Stripe.Q10.Fork0.initOK, Pair54.Stripe.Q10.Fork0.m1, Pair54.Stripe.Q10.Fork0.m2, Pair54.Stripe.Q10.Fork0.m3, Pair54.Stripe.Q10.Fork0.m4, Pair54.Stripe.Q10.Fork0.m5, Pair54.Stripe.Q10.Fork0.m6, Pair54.Stripe.Q10.Fork0.m7, Pair54.Stripe.Q10.Fork0.m8, Pair54.Stripe.Q10.Fork0.m9, Pair54.Stripe.Q10.Fork0.m10, Pair54.Stripe.Q10.Fork0.m11⟩
open Pair54.Stripe.Q10.Fork2 in
def Fork2Q10 : Prop :=
  same (cells 10 5 fun a b _ => atH base a b 0) v0 = true ∧
  same (Stripe.step 10 5 28 law v0) v1 = true ∧
  same (Stripe.step 10 5 28 law v1) v2 = true ∧
  same (Stripe.step 10 5 28 law v2) v3 = true ∧
  same (Stripe.step 10 5 28 law v3) v4 = true ∧
  same (Stripe.step 10 5 28 law v4) v5 = true ∧
  same (Stripe.step 10 5 28 law v5) v6 = true ∧
  same (Stripe.step 10 5 28 law v6) v7 = true ∧
  same (Stripe.step 10 5 28 law v7) v8 = true ∧
  same (Stripe.step 10 5 28 law v8) v9 = true ∧
  same (Stripe.step 10 5 28 law v9) v10 = true ∧
  same (Stripe.step 10 5 28 law v10) v11 = true
theorem hFork2Q10 : Fork2Q10 :=
  ⟨Pair54.Stripe.Q10.Fork2.initOK, Pair54.Stripe.Q10.Fork2.m1, Pair54.Stripe.Q10.Fork2.m2, Pair54.Stripe.Q10.Fork2.m3, Pair54.Stripe.Q10.Fork2.m4, Pair54.Stripe.Q10.Fork2.m5, Pair54.Stripe.Q10.Fork2.m6, Pair54.Stripe.Q10.Fork2.m7, Pair54.Stripe.Q10.Fork2.m8, Pair54.Stripe.Q10.Fork2.m9, Pair54.Stripe.Q10.Fork2.m10, Pair54.Stripe.Q10.Fork2.m11⟩
open Pair54.Stripe.Q10 in
def Route2Q10 : Prop :=
  verifyFine Fine2.val2 2 (source5 2 10).bins = true ∧
  verifyFine Fine0.val2 0 (source5 2 10).bins = true ∧
  verifyFine Fine1.val2 1 (source5 2 10).bins = true ∧
  verifyFork Fork0.val2 Fork2.val2 [0,0,0,0,1,2,3,2,4,5,6,7,0,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22] (source5 2 10).fork = true ∧
  equalCells R2U64bill (source5 2 10).next2 = true ∧
  equalCells R3U64bill (source5 2 10).next3 = true
theorem hRoute2Q10 : Route2Q10 :=
  ⟨Pair54.Stripe.Q10.point22, Pair54.Stripe.Q10.point20, Pair54.Stripe.Q10.point21, Pair54.Stripe.Q10.fork2, Pair54.Stripe.Q10.R2U64loss, Pair54.Stripe.Q10.R3U64loss⟩
open Pair54.Stripe.Q10 in
def Route1Q10 : Prop :=
  verifyFine Fine2.val1 2 (source5 1 10).bins = true ∧
  verifyFine Fine0.val1 0 (source5 1 10).bins = true ∧
  verifyFine Fine1.val1 1 (source5 1 10).bins = true ∧
  verifyFork Fork0.val1 Fork2.val1 [0,0,0,1,2,3,3,4,5,6,1,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23] (source5 1 10).fork = true ∧
  equalCells R2U32bill (source5 1 10).next2 = true ∧
  equalCells R3U32bill (source5 1 10).next3 = true
theorem hRoute1Q10 : Route1Q10 :=
  ⟨Pair54.Stripe.Q10.point12, Pair54.Stripe.Q10.point10, Pair54.Stripe.Q10.point11, Pair54.Stripe.Q10.fork1, Pair54.Stripe.Q10.R2U32loss, Pair54.Stripe.Q10.R3U32loss⟩
open Pair54.Stripe.Q10 in
def Route0Q10 : Prop :=
  verifyFine Fine2.val0 2 (source5 0 10).bins = true ∧
  verifyFine Fine0.val0 0 (source5 0 10).bins = true ∧
  verifyFine Fine1.val0 1 (source5 0 10).bins = true ∧
  verifyFork Fork0.val0 Fork2.val0 [0,0,0,1,2,3,2,4,1,5,6,0,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22] (source5 0 10).fork = true ∧
  equalCells R2U16bill (source5 0 10).next2 = true ∧
  equalCells R3U16bill (source5 0 10).next3 = true
theorem hRoute0Q10 : Route0Q10 :=
  ⟨Pair54.Stripe.Q10.point02, Pair54.Stripe.Q10.point00, Pair54.Stripe.Q10.point01, Pair54.Stripe.Q10.fork0, Pair54.Stripe.Q10.R2U16loss, Pair54.Stripe.Q10.R3U16loss⟩
def TenEvidence : Prop :=
  termCut 6 PDW.A91R6.S12 = true ∧
  Middle6 ∧
  Dominates6 ∧
  Raw6 ∧
  Fine2Q6 ∧
  Fine1Q6 ∧
  Fine0Q6 ∧
  Fork0Q6 ∧
  Fork2Q6 ∧
  Route2Q6 ∧
  Route1Q6 ∧
  Route0Q6 ∧
  termCut 7 PDW.A91R7.S12 = true ∧
  Middle7 ∧
  Dominates7 ∧
  Raw7 ∧
  Fine2Q7 ∧
  Fine1Q7 ∧
  Fine0Q7 ∧
  Fork0Q7 ∧
  Fork2Q7 ∧
  Route2Q7 ∧
  Route1Q7 ∧
  Route0Q7 ∧
  termCut 8 PDW.A91R8.S12 = true ∧
  Middle8 ∧
  Dominates8 ∧
  Raw8 ∧
  Fine2Q8 ∧
  Fine1Q8 ∧
  Fine0Q8 ∧
  Fork0Q8 ∧
  Fork2Q8 ∧
  Route2Q8 ∧
  Route1Q8 ∧
  Route0Q8 ∧
  termCut 9 PDW.A91R9.S12 = true ∧
  Middle9 ∧
  Dominates9 ∧
  Raw9 ∧
  Fine2Q9 ∧
  Fine1Q9 ∧
  Fine0Q9 ∧
  Fork0Q9 ∧
  Fork2Q9 ∧
  Route2Q9 ∧
  Route1Q9 ∧
  Route0Q9 ∧
  termCut 10 PDW.A91R10.S12 = true ∧
  Middle10 ∧
  Dominates10 ∧
  Raw10 ∧
  Fine2Q10 ∧
  Fine1Q10 ∧
  Fine0Q10 ∧
  Fork0Q10 ∧
  Fork2Q10 ∧
  Route2Q10 ∧
  Route1Q10 ∧
  Route0Q10
theorem hTenEvidence : TenEvidence :=
  ⟨edgeCut6, hMiddle6, hDominates6, hRaw6, hFine2Q6, hFine1Q6, hFine0Q6, hFork0Q6, hFork2Q6, hRoute2Q6, hRoute1Q6, hRoute0Q6, edgeCut7, hMiddle7, hDominates7, hRaw7, hFine2Q7, hFine1Q7, hFine0Q7, hFork0Q7, hFork2Q7, hRoute2Q7, hRoute1Q7, hRoute0Q7, edgeCut8, hMiddle8, hDominates8, hRaw8, hFine2Q8, hFine1Q8, hFine0Q8, hFork0Q8, hFork2Q8, hRoute2Q8, hRoute1Q8, hRoute0Q8, edgeCut9, hMiddle9, hDominates9, hRaw9, hFine2Q9, hFine1Q9, hFine0Q9, hFork0Q9, hFork2Q9, hRoute2Q9, hRoute1Q9, hRoute0Q9, edgeCut10, hMiddle10, hDominates10, hRaw10, hFine2Q10, hFine1Q10, hFine0Q10, hFork0Q10, hFork2Q10, hRoute2Q10, hRoute1Q10, hRoute0Q10⟩
theorem windowTen : TenEvidence ∧
  LowEvidence ∧
  Evidence5 ∧
  linked 3110333757880712215973914390876313878528 85189402003117299541399733506074419403076171875 src2 (data.getD 2 []) ∧
  linked 3110333757880712215973914390876313878528 141982336671862165902332889176790699005126953125 src1 (data.getD 1 []) ∧
  linked 3110333757880712215973914390876313878528 236637227786436943170554815294651165008544921875 src0 (data.getD 0 []) ∧
  parts scaleG rG dG data weightsG hG lG pG = true ∧
  bill scaleG rG dG cG aG bG wG fG tG hG lG pG = true := ⟨hTenEvidence, windowLow⟩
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
open Pair54.Split Pair54.Split.Test11 in
def Dominates11 : Prop :=
  raises Pair54.Split.Kh0 Pair54.Split.Test11.raised0 = true ∧
  raises Pair54.Split.Kh1 Pair54.Split.Test11.raised1 = true ∧
  raises Pair54.Split.Kh2 Pair54.Split.Test11.raised2 = true ∧
  raises Pair54.Split.Kh3 Pair54.Split.Test11.raised3 = true ∧
  raises Pair54.Split.Kh4 Pair54.Split.Test11.raised4 = true
theorem hDominates11 : Dominates11 :=
  ⟨Pair54.Split.Test11.up0, Pair54.Split.Test11.up1, Pair54.Split.Test11.up2, Pair54.Split.Test11.up3, Pair54.Split.Test11.up4⟩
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
theorem edgeCut11 : termCut 11 PDW.A91R11.S12 = true := by decide +kernel
open Pair54.Stripe.Q11.Fine2 in
def Fine2Q11 : Prop :=
  same (cells 11 7 fun a b _ => atH base a b 0) v0 = true ∧
  same (Stripe.step 11 7 79 law v0) v1 = true ∧
  same (Stripe.step 11 7 79 law v1) v2 = true ∧
  same (Stripe.step 11 7 79 law v2) v3 = true ∧
  same (Stripe.step 11 7 79 law v3) v4 = true ∧
  same (Stripe.step 11 7 79 law v4) v5 = true ∧
  same (Stripe.step 11 7 79 law v5) v6 = true ∧
  same (Stripe.step 11 7 79 law v6) v7 = true ∧
  same (Stripe.step 11 7 79 law v7) v8 = true ∧
  same (Stripe.step 11 7 79 law v8) v9 = true ∧
  same (Stripe.step 11 7 79 law v9) v10 = true ∧
  same (Stripe.step 11 7 79 law v10) v11 = true ∧
  same (Stripe.step 11 7 79 law v11) v12 = true
theorem hFine2Q11 : Fine2Q11 :=
  ⟨Pair54.Stripe.Q11.Fine2.initOK, Pair54.Stripe.Q11.Fine2.m1, Pair54.Stripe.Q11.Fine2.m2, Pair54.Stripe.Q11.Fine2.m3, Pair54.Stripe.Q11.Fine2.m4, Pair54.Stripe.Q11.Fine2.m5, Pair54.Stripe.Q11.Fine2.m6, Pair54.Stripe.Q11.Fine2.m7, Pair54.Stripe.Q11.Fine2.m8, Pair54.Stripe.Q11.Fine2.m9, Pair54.Stripe.Q11.Fine2.m10, Pair54.Stripe.Q11.Fine2.m11, Pair54.Stripe.Q11.Fine2.m12⟩
open Pair54.Stripe.Q11.Fine1 in
def Fine1Q11 : Prop :=
  same (cells 11 7 fun a b _ => atH base a b 0) v0 = true ∧
  same (Stripe.step 11 7 79 law v0) v1 = true ∧
  same (Stripe.step 11 7 79 law v1) v2 = true ∧
  same (Stripe.step 11 7 79 law v2) v3 = true ∧
  same (Stripe.step 11 7 79 law v3) v4 = true ∧
  same (Stripe.step 11 7 79 law v4) v5 = true ∧
  same (Stripe.step 11 7 79 law v5) v6 = true ∧
  same (Stripe.step 11 7 79 law v6) v7 = true ∧
  same (Stripe.step 11 7 79 law v7) v8 = true ∧
  same (Stripe.step 11 7 79 law v8) v9 = true ∧
  same (Stripe.step 11 7 79 law v9) v10 = true ∧
  same (Stripe.step 11 7 79 law v10) v11 = true ∧
  same (Stripe.step 11 7 79 law v11) v12 = true
theorem hFine1Q11 : Fine1Q11 :=
  ⟨Pair54.Stripe.Q11.Fine1.initOK, Pair54.Stripe.Q11.Fine1.m1, Pair54.Stripe.Q11.Fine1.m2, Pair54.Stripe.Q11.Fine1.m3, Pair54.Stripe.Q11.Fine1.m4, Pair54.Stripe.Q11.Fine1.m5, Pair54.Stripe.Q11.Fine1.m6, Pair54.Stripe.Q11.Fine1.m7, Pair54.Stripe.Q11.Fine1.m8, Pair54.Stripe.Q11.Fine1.m9, Pair54.Stripe.Q11.Fine1.m10, Pair54.Stripe.Q11.Fine1.m11, Pair54.Stripe.Q11.Fine1.m12⟩
open Pair54.Stripe.Q11.Fine0 in
def Fine0Q11 : Prop :=
  same (cells 11 7 fun a b _ => atH base a b 0) v0 = true ∧
  same (Stripe.step 11 7 79 law v0) v1 = true ∧
  same (Stripe.step 11 7 79 law v1) v2 = true ∧
  same (Stripe.step 11 7 79 law v2) v3 = true ∧
  same (Stripe.step 11 7 79 law v3) v4 = true ∧
  same (Stripe.step 11 7 79 law v4) v5 = true ∧
  same (Stripe.step 11 7 79 law v5) v6 = true ∧
  same (Stripe.step 11 7 79 law v6) v7 = true ∧
  same (Stripe.step 11 7 79 law v7) v8 = true ∧
  same (Stripe.step 11 7 79 law v8) v9 = true ∧
  same (Stripe.step 11 7 79 law v9) v10 = true ∧
  same (Stripe.step 11 7 79 law v10) v11 = true ∧
  same (Stripe.step 11 7 79 law v11) v12 = true
theorem hFine0Q11 : Fine0Q11 :=
  ⟨Pair54.Stripe.Q11.Fine0.initOK, Pair54.Stripe.Q11.Fine0.m1, Pair54.Stripe.Q11.Fine0.m2, Pair54.Stripe.Q11.Fine0.m3, Pair54.Stripe.Q11.Fine0.m4, Pair54.Stripe.Q11.Fine0.m5, Pair54.Stripe.Q11.Fine0.m6, Pair54.Stripe.Q11.Fine0.m7, Pair54.Stripe.Q11.Fine0.m8, Pair54.Stripe.Q11.Fine0.m9, Pair54.Stripe.Q11.Fine0.m10, Pair54.Stripe.Q11.Fine0.m11, Pair54.Stripe.Q11.Fine0.m12⟩
open Pair54.Stripe.Q11.Fork0 in
def Fork0Q11 : Prop :=
  same (cells 11 5 fun a b _ => atH base a b 0) v0 = true ∧
  same (Stripe.step 11 5 28 law v0) v1 = true ∧
  same (Stripe.step 11 5 28 law v1) v2 = true ∧
  same (Stripe.step 11 5 28 law v2) v3 = true ∧
  same (Stripe.step 11 5 28 law v3) v4 = true ∧
  same (Stripe.step 11 5 28 law v4) v5 = true ∧
  same (Stripe.step 11 5 28 law v5) v6 = true ∧
  same (Stripe.step 11 5 28 law v6) v7 = true ∧
  same (Stripe.step 11 5 28 law v7) v8 = true ∧
  same (Stripe.step 11 5 28 law v8) v9 = true ∧
  same (Stripe.step 11 5 28 law v9) v10 = true ∧
  same (Stripe.step 11 5 28 law v10) v11 = true
theorem hFork0Q11 : Fork0Q11 :=
  ⟨Pair54.Stripe.Q11.Fork0.initOK, Pair54.Stripe.Q11.Fork0.m1, Pair54.Stripe.Q11.Fork0.m2, Pair54.Stripe.Q11.Fork0.m3, Pair54.Stripe.Q11.Fork0.m4, Pair54.Stripe.Q11.Fork0.m5, Pair54.Stripe.Q11.Fork0.m6, Pair54.Stripe.Q11.Fork0.m7, Pair54.Stripe.Q11.Fork0.m8, Pair54.Stripe.Q11.Fork0.m9, Pair54.Stripe.Q11.Fork0.m10, Pair54.Stripe.Q11.Fork0.m11⟩
open Pair54.Stripe.Q11.Fork2 in
def Fork2Q11 : Prop :=
  same (cells 11 5 fun a b _ => atH base a b 0) v0 = true ∧
  same (Stripe.step 11 5 28 law v0) v1 = true ∧
  same (Stripe.step 11 5 28 law v1) v2 = true ∧
  same (Stripe.step 11 5 28 law v2) v3 = true ∧
  same (Stripe.step 11 5 28 law v3) v4 = true ∧
  same (Stripe.step 11 5 28 law v4) v5 = true ∧
  same (Stripe.step 11 5 28 law v5) v6 = true ∧
  same (Stripe.step 11 5 28 law v6) v7 = true ∧
  same (Stripe.step 11 5 28 law v7) v8 = true ∧
  same (Stripe.step 11 5 28 law v8) v9 = true ∧
  same (Stripe.step 11 5 28 law v9) v10 = true ∧
  same (Stripe.step 11 5 28 law v10) v11 = true
theorem hFork2Q11 : Fork2Q11 :=
  ⟨Pair54.Stripe.Q11.Fork2.initOK, Pair54.Stripe.Q11.Fork2.m1, Pair54.Stripe.Q11.Fork2.m2, Pair54.Stripe.Q11.Fork2.m3, Pair54.Stripe.Q11.Fork2.m4, Pair54.Stripe.Q11.Fork2.m5, Pair54.Stripe.Q11.Fork2.m6, Pair54.Stripe.Q11.Fork2.m7, Pair54.Stripe.Q11.Fork2.m8, Pair54.Stripe.Q11.Fork2.m9, Pair54.Stripe.Q11.Fork2.m10, Pair54.Stripe.Q11.Fork2.m11⟩
open Pair54.Stripe.Q11 in
def Route2Q11 : Prop :=
  verifyFine Fine2.val2 2 (source5 2 11).bins = true ∧
  verifyFine Fine0.val2 0 (source5 2 11).bins = true ∧
  verifyFine Fine1.val2 1 (source5 2 11).bins = true ∧
  verifyFork Fork0.val2 Fork2.val2 [0,0,0,0,1,2,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23] (source5 2 11).fork = true ∧
  equalCells R2U64bill (source5 2 11).next2 = true ∧
  equalCells R3U64bill (source5 2 11).next3 = true
theorem hRoute2Q11 : Route2Q11 :=
  ⟨Pair54.Stripe.Q11.point22, Pair54.Stripe.Q11.point20, Pair54.Stripe.Q11.point21, Pair54.Stripe.Q11.fork2, Pair54.Stripe.Q11.R2U64loss, Pair54.Stripe.Q11.R3U64loss⟩
open Pair54.Stripe.Q11 in
def Route1Q11 : Prop :=
  verifyFine Fine2.val1 2 (source5 1 11).bins = true ∧
  verifyFine Fine0.val1 0 (source5 1 11).bins = true ∧
  verifyFine Fine1.val1 1 (source5 1 11).bins = true ∧
  verifyFork Fork0.val1 Fork2.val1 [0,0,0,1,2,3,4,5,6,1,7,8,0,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23] (source5 1 11).fork = true ∧
  equalCells R2U32bill (source5 1 11).next2 = true ∧
  equalCells R3U32bill (source5 1 11).next3 = true
theorem hRoute1Q11 : Route1Q11 :=
  ⟨Pair54.Stripe.Q11.point12, Pair54.Stripe.Q11.point10, Pair54.Stripe.Q11.point11, Pair54.Stripe.Q11.fork1, Pair54.Stripe.Q11.R2U32loss, Pair54.Stripe.Q11.R3U32loss⟩
open Pair54.Stripe.Q11 in
def Route0Q11 : Prop :=
  verifyFine Fine2.val0 2 (source5 0 11).bins = true ∧
  verifyFine Fine0.val0 0 (source5 0 11).bins = true ∧
  verifyFine Fine1.val0 1 (source5 0 11).bins = true ∧
  verifyFork Fork0.val0 Fork2.val0 [0,0,0,1,2,3,4,1,5,6,0,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23] (source5 0 11).fork = true ∧
  equalCells R2U16bill (source5 0 11).next2 = true ∧
  equalCells R3U16bill (source5 0 11).next3 = true
theorem hRoute0Q11 : Route0Q11 :=
  ⟨Pair54.Stripe.Q11.point02, Pair54.Stripe.Q11.point00, Pair54.Stripe.Q11.point01, Pair54.Stripe.Q11.fork0, Pair54.Stripe.Q11.R2U16loss, Pair54.Stripe.Q11.R3U16loss⟩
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
open Pair54.Split Pair54.Split.Test12 in
def Dominates12 : Prop :=
  raises Pair54.Split.Kh0 Pair54.Split.Test12.raised0 = true ∧
  raises Pair54.Split.Kh1 Pair54.Split.Test12.raised1 = true ∧
  raises Pair54.Split.Kh2 Pair54.Split.Test12.raised2 = true ∧
  raises Pair54.Split.Kh3 Pair54.Split.Test12.raised3 = true ∧
  raises Pair54.Split.Kh4 Pair54.Split.Test12.raised4 = true
theorem hDominates12 : Dominates12 :=
  ⟨Pair54.Split.Test12.up0, Pair54.Split.Test12.up1, Pair54.Split.Test12.up2, Pair54.Split.Test12.up3, Pair54.Split.Test12.up4⟩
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
theorem edgeCut12 : termCut 12 PDW.A91R12.S12 = true := by decide +kernel
open Pair54.Stripe.Q12.Fine2 in
def Fine2Q12 : Prop :=
  same (cells 12 7 fun a b _ => atH base a b 0) v0 = true ∧
  same (Stripe.step 12 7 79 law v0) v1 = true ∧
  same (Stripe.step 12 7 79 law v1) v2 = true ∧
  same (Stripe.step 12 7 79 law v2) v3 = true ∧
  same (Stripe.step 12 7 79 law v3) v4 = true ∧
  same (Stripe.step 12 7 79 law v4) v5 = true ∧
  same (Stripe.step 12 7 79 law v5) v6 = true ∧
  same (Stripe.step 12 7 79 law v6) v7 = true ∧
  same (Stripe.step 12 7 79 law v7) v8 = true ∧
  same (Stripe.step 12 7 79 law v8) v9 = true ∧
  same (Stripe.step 12 7 79 law v9) v10 = true ∧
  same (Stripe.step 12 7 79 law v10) v11 = true ∧
  same (Stripe.step 12 7 79 law v11) v12 = true
theorem hFine2Q12 : Fine2Q12 :=
  ⟨Pair54.Stripe.Q12.Fine2.initOK, Pair54.Stripe.Q12.Fine2.m1, Pair54.Stripe.Q12.Fine2.m2, Pair54.Stripe.Q12.Fine2.m3, Pair54.Stripe.Q12.Fine2.m4, Pair54.Stripe.Q12.Fine2.m5, Pair54.Stripe.Q12.Fine2.m6, Pair54.Stripe.Q12.Fine2.m7, Pair54.Stripe.Q12.Fine2.m8, Pair54.Stripe.Q12.Fine2.m9, Pair54.Stripe.Q12.Fine2.m10, Pair54.Stripe.Q12.Fine2.m11, Pair54.Stripe.Q12.Fine2.m12⟩
open Pair54.Stripe.Q12.Fine1 in
def Fine1Q12 : Prop :=
  same (cells 12 7 fun a b _ => atH base a b 0) v0 = true ∧
  same (Stripe.step 12 7 79 law v0) v1 = true ∧
  same (Stripe.step 12 7 79 law v1) v2 = true ∧
  same (Stripe.step 12 7 79 law v2) v3 = true ∧
  same (Stripe.step 12 7 79 law v3) v4 = true ∧
  same (Stripe.step 12 7 79 law v4) v5 = true ∧
  same (Stripe.step 12 7 79 law v5) v6 = true ∧
  same (Stripe.step 12 7 79 law v6) v7 = true ∧
  same (Stripe.step 12 7 79 law v7) v8 = true ∧
  same (Stripe.step 12 7 79 law v8) v9 = true ∧
  same (Stripe.step 12 7 79 law v9) v10 = true ∧
  same (Stripe.step 12 7 79 law v10) v11 = true ∧
  same (Stripe.step 12 7 79 law v11) v12 = true
theorem hFine1Q12 : Fine1Q12 :=
  ⟨Pair54.Stripe.Q12.Fine1.initOK, Pair54.Stripe.Q12.Fine1.m1, Pair54.Stripe.Q12.Fine1.m2, Pair54.Stripe.Q12.Fine1.m3, Pair54.Stripe.Q12.Fine1.m4, Pair54.Stripe.Q12.Fine1.m5, Pair54.Stripe.Q12.Fine1.m6, Pair54.Stripe.Q12.Fine1.m7, Pair54.Stripe.Q12.Fine1.m8, Pair54.Stripe.Q12.Fine1.m9, Pair54.Stripe.Q12.Fine1.m10, Pair54.Stripe.Q12.Fine1.m11, Pair54.Stripe.Q12.Fine1.m12⟩
open Pair54.Stripe.Q12.Fine0 in
def Fine0Q12 : Prop :=
  same (cells 12 7 fun a b _ => atH base a b 0) v0 = true ∧
  same (Stripe.step 12 7 79 law v0) v1 = true ∧
  same (Stripe.step 12 7 79 law v1) v2 = true ∧
  same (Stripe.step 12 7 79 law v2) v3 = true ∧
  same (Stripe.step 12 7 79 law v3) v4 = true ∧
  same (Stripe.step 12 7 79 law v4) v5 = true ∧
  same (Stripe.step 12 7 79 law v5) v6 = true ∧
  same (Stripe.step 12 7 79 law v6) v7 = true ∧
  same (Stripe.step 12 7 79 law v7) v8 = true ∧
  same (Stripe.step 12 7 79 law v8) v9 = true ∧
  same (Stripe.step 12 7 79 law v9) v10 = true ∧
  same (Stripe.step 12 7 79 law v10) v11 = true ∧
  same (Stripe.step 12 7 79 law v11) v12 = true
theorem hFine0Q12 : Fine0Q12 :=
  ⟨Pair54.Stripe.Q12.Fine0.initOK, Pair54.Stripe.Q12.Fine0.m1, Pair54.Stripe.Q12.Fine0.m2, Pair54.Stripe.Q12.Fine0.m3, Pair54.Stripe.Q12.Fine0.m4, Pair54.Stripe.Q12.Fine0.m5, Pair54.Stripe.Q12.Fine0.m6, Pair54.Stripe.Q12.Fine0.m7, Pair54.Stripe.Q12.Fine0.m8, Pair54.Stripe.Q12.Fine0.m9, Pair54.Stripe.Q12.Fine0.m10, Pair54.Stripe.Q12.Fine0.m11, Pair54.Stripe.Q12.Fine0.m12⟩
open Pair54.Stripe.Q12.Fork0 in
def Fork0Q12 : Prop :=
  same (cells 12 5 fun a b _ => atH base a b 0) v0 = true ∧
  same (Stripe.step 12 5 28 law v0) v1 = true ∧
  same (Stripe.step 12 5 28 law v1) v2 = true ∧
  same (Stripe.step 12 5 28 law v2) v3 = true ∧
  same (Stripe.step 12 5 28 law v3) v4 = true ∧
  same (Stripe.step 12 5 28 law v4) v5 = true ∧
  same (Stripe.step 12 5 28 law v5) v6 = true ∧
  same (Stripe.step 12 5 28 law v6) v7 = true ∧
  same (Stripe.step 12 5 28 law v7) v8 = true ∧
  same (Stripe.step 12 5 28 law v8) v9 = true ∧
  same (Stripe.step 12 5 28 law v9) v10 = true ∧
  same (Stripe.step 12 5 28 law v10) v11 = true
theorem hFork0Q12 : Fork0Q12 :=
  ⟨Pair54.Stripe.Q12.Fork0.initOK, Pair54.Stripe.Q12.Fork0.m1, Pair54.Stripe.Q12.Fork0.m2, Pair54.Stripe.Q12.Fork0.m3, Pair54.Stripe.Q12.Fork0.m4, Pair54.Stripe.Q12.Fork0.m5, Pair54.Stripe.Q12.Fork0.m6, Pair54.Stripe.Q12.Fork0.m7, Pair54.Stripe.Q12.Fork0.m8, Pair54.Stripe.Q12.Fork0.m9, Pair54.Stripe.Q12.Fork0.m10, Pair54.Stripe.Q12.Fork0.m11⟩
open Pair54.Stripe.Q12.Fork2 in
def Fork2Q12 : Prop :=
  same (cells 12 5 fun a b _ => atH base a b 0) v0 = true ∧
  same (Stripe.step 12 5 28 law v0) v1 = true ∧
  same (Stripe.step 12 5 28 law v1) v2 = true ∧
  same (Stripe.step 12 5 28 law v2) v3 = true ∧
  same (Stripe.step 12 5 28 law v3) v4 = true ∧
  same (Stripe.step 12 5 28 law v4) v5 = true ∧
  same (Stripe.step 12 5 28 law v5) v6 = true ∧
  same (Stripe.step 12 5 28 law v6) v7 = true ∧
  same (Stripe.step 12 5 28 law v7) v8 = true ∧
  same (Stripe.step 12 5 28 law v8) v9 = true ∧
  same (Stripe.step 12 5 28 law v9) v10 = true ∧
  same (Stripe.step 12 5 28 law v10) v11 = true
theorem hFork2Q12 : Fork2Q12 :=
  ⟨Pair54.Stripe.Q12.Fork2.initOK, Pair54.Stripe.Q12.Fork2.m1, Pair54.Stripe.Q12.Fork2.m2, Pair54.Stripe.Q12.Fork2.m3, Pair54.Stripe.Q12.Fork2.m4, Pair54.Stripe.Q12.Fork2.m5, Pair54.Stripe.Q12.Fork2.m6, Pair54.Stripe.Q12.Fork2.m7, Pair54.Stripe.Q12.Fork2.m8, Pair54.Stripe.Q12.Fork2.m9, Pair54.Stripe.Q12.Fork2.m10, Pair54.Stripe.Q12.Fork2.m11⟩
open Pair54.Stripe.Q12 in
def Route2Q12 : Prop :=
  verifyFine Fine2.val2 2 (source5 2 12).bins = true ∧
  verifyFine Fine0.val2 0 (source5 2 12).bins = true ∧
  verifyFine Fine1.val2 1 (source5 2 12).bins = true ∧
  verifyFork Fork0.val2 Fork2.val2 [0,0,0,1,2,3,4,5,6,1,7,8,0,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23] (source5 2 12).fork = true ∧
  equalCells R2U64bill (source5 2 12).next2 = true ∧
  equalCells R3U64bill (source5 2 12).next3 = true
theorem hRoute2Q12 : Route2Q12 :=
  ⟨Pair54.Stripe.Q12.point22, Pair54.Stripe.Q12.point20, Pair54.Stripe.Q12.point21, Pair54.Stripe.Q12.fork2, Pair54.Stripe.Q12.R2U64loss, Pair54.Stripe.Q12.R3U64loss⟩
open Pair54.Stripe.Q12 in
def Route1Q12 : Prop :=
  verifyFine Fine2.val1 2 (source5 1 12).bins = true ∧
  verifyFine Fine0.val1 0 (source5 1 12).bins = true ∧
  verifyFine Fine1.val1 1 (source5 1 12).bins = true ∧
  verifyFork Fork0.val1 Fork2.val1 [0,0,0,1,2,2,3,1,4,5,0,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22] (source5 1 12).fork = true ∧
  equalCells R2U32bill (source5 1 12).next2 = true ∧
  equalCells R3U32bill (source5 1 12).next3 = true
theorem hRoute1Q12 : Route1Q12 :=
  ⟨Pair54.Stripe.Q12.point12, Pair54.Stripe.Q12.point10, Pair54.Stripe.Q12.point11, Pair54.Stripe.Q12.fork1, Pair54.Stripe.Q12.R2U32loss, Pair54.Stripe.Q12.R3U32loss⟩
open Pair54.Stripe.Q12 in
def Route0Q12 : Prop :=
  verifyFine Fine2.val0 2 (source5 0 12).bins = true ∧
  verifyFine Fine0.val0 0 (source5 0 12).bins = true ∧
  verifyFine Fine1.val0 1 (source5 0 12).bins = true ∧
  verifyFork Fork0.val0 Fork2.val0 [0,0,1,2,3,2,4,5,1,6,7,8,0,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23] (source5 0 12).fork = true ∧
  equalCells R2U16bill (source5 0 12).next2 = true ∧
  equalCells R3U16bill (source5 0 12).next3 = true
theorem hRoute0Q12 : Route0Q12 :=
  ⟨Pair54.Stripe.Q12.point02, Pair54.Stripe.Q12.point00, Pair54.Stripe.Q12.point01, Pair54.Stripe.Q12.fork0, Pair54.Stripe.Q12.R2U16loss, Pair54.Stripe.Q12.R3U16loss⟩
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
open Pair54.Split Pair54.Split.Test13 in
def Dominates13 : Prop :=
  raises Pair54.Split.Kh0 Pair54.Split.Test13.raised0 = true ∧
  raises Pair54.Split.Kh1 Pair54.Split.Test13.raised1 = true ∧
  raises Pair54.Split.Kh2 Pair54.Split.Test13.raised2 = true ∧
  raises Pair54.Split.Kh3 Pair54.Split.Test13.raised3 = true ∧
  raises Pair54.Split.Kh4 Pair54.Split.Test13.raised4 = true
theorem hDominates13 : Dominates13 :=
  ⟨Pair54.Split.Test13.up0, Pair54.Split.Test13.up1, Pair54.Split.Test13.up2, Pair54.Split.Test13.up3, Pair54.Split.Test13.up4⟩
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
theorem edgeCut13 : termCut 13 PDW.A91R13.S12 = true := by decide +kernel
open Pair54.Stripe.Q13.Fine2 in
def Fine2Q13 : Prop :=
  same (cells 13 7 fun a b _ => atH base a b 0) v0 = true ∧
  same (Stripe.step 13 7 79 law v0) v1 = true ∧
  same (Stripe.step 13 7 79 law v1) v2 = true ∧
  same (Stripe.step 13 7 79 law v2) v3 = true ∧
  same (Stripe.step 13 7 79 law v3) v4 = true ∧
  same (Stripe.step 13 7 79 law v4) v5 = true ∧
  same (Stripe.step 13 7 79 law v5) v6 = true ∧
  same (Stripe.step 13 7 79 law v6) v7 = true ∧
  same (Stripe.step 13 7 79 law v7) v8 = true ∧
  same (Stripe.step 13 7 79 law v8) v9 = true ∧
  same (Stripe.step 13 7 79 law v9) v10 = true ∧
  same (Stripe.step 13 7 79 law v10) v11 = true ∧
  same (Stripe.step 13 7 79 law v11) v12 = true
theorem hFine2Q13 : Fine2Q13 :=
  ⟨Pair54.Stripe.Q13.Fine2.initOK, Pair54.Stripe.Q13.Fine2.m1, Pair54.Stripe.Q13.Fine2.m2, Pair54.Stripe.Q13.Fine2.m3, Pair54.Stripe.Q13.Fine2.m4, Pair54.Stripe.Q13.Fine2.m5, Pair54.Stripe.Q13.Fine2.m6, Pair54.Stripe.Q13.Fine2.m7, Pair54.Stripe.Q13.Fine2.m8, Pair54.Stripe.Q13.Fine2.m9, Pair54.Stripe.Q13.Fine2.m10, Pair54.Stripe.Q13.Fine2.m11, Pair54.Stripe.Q13.Fine2.m12⟩
open Pair54.Stripe.Q13.Fine1 in
def Fine1Q13 : Prop :=
  same (cells 13 7 fun a b _ => atH base a b 0) v0 = true ∧
  same (Stripe.step 13 7 79 law v0) v1 = true ∧
  same (Stripe.step 13 7 79 law v1) v2 = true ∧
  same (Stripe.step 13 7 79 law v2) v3 = true ∧
  same (Stripe.step 13 7 79 law v3) v4 = true ∧
  same (Stripe.step 13 7 79 law v4) v5 = true ∧
  same (Stripe.step 13 7 79 law v5) v6 = true ∧
  same (Stripe.step 13 7 79 law v6) v7 = true ∧
  same (Stripe.step 13 7 79 law v7) v8 = true ∧
  same (Stripe.step 13 7 79 law v8) v9 = true ∧
  same (Stripe.step 13 7 79 law v9) v10 = true ∧
  same (Stripe.step 13 7 79 law v10) v11 = true ∧
  same (Stripe.step 13 7 79 law v11) v12 = true
theorem hFine1Q13 : Fine1Q13 :=
  ⟨Pair54.Stripe.Q13.Fine1.initOK, Pair54.Stripe.Q13.Fine1.m1, Pair54.Stripe.Q13.Fine1.m2, Pair54.Stripe.Q13.Fine1.m3, Pair54.Stripe.Q13.Fine1.m4, Pair54.Stripe.Q13.Fine1.m5, Pair54.Stripe.Q13.Fine1.m6, Pair54.Stripe.Q13.Fine1.m7, Pair54.Stripe.Q13.Fine1.m8, Pair54.Stripe.Q13.Fine1.m9, Pair54.Stripe.Q13.Fine1.m10, Pair54.Stripe.Q13.Fine1.m11, Pair54.Stripe.Q13.Fine1.m12⟩
open Pair54.Stripe.Q13.Fine0 in
def Fine0Q13 : Prop :=
  same (cells 13 7 fun a b _ => atH base a b 0) v0 = true ∧
  same (Stripe.step 13 7 79 law v0) v1 = true ∧
  same (Stripe.step 13 7 79 law v1) v2 = true ∧
  same (Stripe.step 13 7 79 law v2) v3 = true ∧
  same (Stripe.step 13 7 79 law v3) v4 = true ∧
  same (Stripe.step 13 7 79 law v4) v5 = true ∧
  same (Stripe.step 13 7 79 law v5) v6 = true ∧
  same (Stripe.step 13 7 79 law v6) v7 = true ∧
  same (Stripe.step 13 7 79 law v7) v8 = true ∧
  same (Stripe.step 13 7 79 law v8) v9 = true ∧
  same (Stripe.step 13 7 79 law v9) v10 = true ∧
  same (Stripe.step 13 7 79 law v10) v11 = true ∧
  same (Stripe.step 13 7 79 law v11) v12 = true
theorem hFine0Q13 : Fine0Q13 :=
  ⟨Pair54.Stripe.Q13.Fine0.initOK, Pair54.Stripe.Q13.Fine0.m1, Pair54.Stripe.Q13.Fine0.m2, Pair54.Stripe.Q13.Fine0.m3, Pair54.Stripe.Q13.Fine0.m4, Pair54.Stripe.Q13.Fine0.m5, Pair54.Stripe.Q13.Fine0.m6, Pair54.Stripe.Q13.Fine0.m7, Pair54.Stripe.Q13.Fine0.m8, Pair54.Stripe.Q13.Fine0.m9, Pair54.Stripe.Q13.Fine0.m10, Pair54.Stripe.Q13.Fine0.m11, Pair54.Stripe.Q13.Fine0.m12⟩
open Pair54.Stripe.Q13.Fork0 in
def Fork0Q13 : Prop :=
  same (cells 13 5 fun a b _ => atH base a b 0) v0 = true ∧
  same (Stripe.step 13 5 28 law v0) v1 = true ∧
  same (Stripe.step 13 5 28 law v1) v2 = true ∧
  same (Stripe.step 13 5 28 law v2) v3 = true ∧
  same (Stripe.step 13 5 28 law v3) v4 = true ∧
  same (Stripe.step 13 5 28 law v4) v5 = true ∧
  same (Stripe.step 13 5 28 law v5) v6 = true ∧
  same (Stripe.step 13 5 28 law v6) v7 = true ∧
  same (Stripe.step 13 5 28 law v7) v8 = true ∧
  same (Stripe.step 13 5 28 law v8) v9 = true ∧
  same (Stripe.step 13 5 28 law v9) v10 = true ∧
  same (Stripe.step 13 5 28 law v10) v11 = true
theorem hFork0Q13 : Fork0Q13 :=
  ⟨Pair54.Stripe.Q13.Fork0.initOK, Pair54.Stripe.Q13.Fork0.m1, Pair54.Stripe.Q13.Fork0.m2, Pair54.Stripe.Q13.Fork0.m3, Pair54.Stripe.Q13.Fork0.m4, Pair54.Stripe.Q13.Fork0.m5, Pair54.Stripe.Q13.Fork0.m6, Pair54.Stripe.Q13.Fork0.m7, Pair54.Stripe.Q13.Fork0.m8, Pair54.Stripe.Q13.Fork0.m9, Pair54.Stripe.Q13.Fork0.m10, Pair54.Stripe.Q13.Fork0.m11⟩
open Pair54.Stripe.Q13.Fork2 in
def Fork2Q13 : Prop :=
  same (cells 13 5 fun a b _ => atH base a b 0) v0 = true ∧
  same (Stripe.step 13 5 28 law v0) v1 = true ∧
  same (Stripe.step 13 5 28 law v1) v2 = true ∧
  same (Stripe.step 13 5 28 law v2) v3 = true ∧
  same (Stripe.step 13 5 28 law v3) v4 = true ∧
  same (Stripe.step 13 5 28 law v4) v5 = true ∧
  same (Stripe.step 13 5 28 law v5) v6 = true ∧
  same (Stripe.step 13 5 28 law v6) v7 = true ∧
  same (Stripe.step 13 5 28 law v7) v8 = true ∧
  same (Stripe.step 13 5 28 law v8) v9 = true ∧
  same (Stripe.step 13 5 28 law v9) v10 = true ∧
  same (Stripe.step 13 5 28 law v10) v11 = true
theorem hFork2Q13 : Fork2Q13 :=
  ⟨Pair54.Stripe.Q13.Fork2.initOK, Pair54.Stripe.Q13.Fork2.m1, Pair54.Stripe.Q13.Fork2.m2, Pair54.Stripe.Q13.Fork2.m3, Pair54.Stripe.Q13.Fork2.m4, Pair54.Stripe.Q13.Fork2.m5, Pair54.Stripe.Q13.Fork2.m6, Pair54.Stripe.Q13.Fork2.m7, Pair54.Stripe.Q13.Fork2.m8, Pair54.Stripe.Q13.Fork2.m9, Pair54.Stripe.Q13.Fork2.m10, Pair54.Stripe.Q13.Fork2.m11⟩
open Pair54.Stripe.Q13 in
def Route2Q13 : Prop :=
  verifyFine Fine2.val2 2 (source5 2 13).bins = true ∧
  verifyFine Fine0.val2 0 (source5 2 13).bins = true ∧
  verifyFine Fine1.val2 1 (source5 2 13).bins = true ∧
  verifyFork Fork0.val2 Fork2.val2 [0,0,0,1,2,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24] (source5 2 13).fork = true ∧
  equalCells R2U64bill (source5 2 13).next2 = true ∧
  equalCells R3U64bill (source5 2 13).next3 = true
theorem hRoute2Q13 : Route2Q13 :=
  ⟨Pair54.Stripe.Q13.point22, Pair54.Stripe.Q13.point20, Pair54.Stripe.Q13.point21, Pair54.Stripe.Q13.fork2, Pair54.Stripe.Q13.R2U64loss, Pair54.Stripe.Q13.R3U64loss⟩
open Pair54.Stripe.Q13 in
def Route1Q13 : Prop :=
  verifyFine Fine2.val1 2 (source5 1 13).bins = true ∧
  verifyFine Fine0.val1 0 (source5 1 13).bins = true ∧
  verifyFine Fine1.val1 1 (source5 1 13).bins = true ∧
  verifyFork Fork0.val1 Fork2.val1 [0,0,1,2,3,4,2,5,6,1,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24] (source5 1 13).fork = true ∧
  equalCells R2U32bill (source5 1 13).next2 = true ∧
  equalCells R3U32bill (source5 1 13).next3 = true
theorem hRoute1Q13 : Route1Q13 :=
  ⟨Pair54.Stripe.Q13.point12, Pair54.Stripe.Q13.point10, Pair54.Stripe.Q13.point11, Pair54.Stripe.Q13.fork1, Pair54.Stripe.Q13.R2U32loss, Pair54.Stripe.Q13.R3U32loss⟩
open Pair54.Stripe.Q13 in
def Route0Q13 : Prop :=
  verifyFine Fine2.val0 2 (source5 0 13).bins = true ∧
  verifyFine Fine0.val0 0 (source5 0 13).bins = true ∧
  verifyFine Fine1.val0 1 (source5 0 13).bins = true ∧
  verifyFork Fork0.val0 Fork2.val0 [0,0,1,2,2,3,4,1,5,6,0,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23] (source5 0 13).fork = true ∧
  equalCells R2U16bill (source5 0 13).next2 = true ∧
  equalCells R3U16bill (source5 0 13).next3 = true
theorem hRoute0Q13 : Route0Q13 :=
  ⟨Pair54.Stripe.Q13.point02, Pair54.Stripe.Q13.point00, Pair54.Stripe.Q13.point01, Pair54.Stripe.Q13.fork0, Pair54.Stripe.Q13.R2U16loss, Pair54.Stripe.Q13.R3U16loss⟩
def ThirteenEvidence : Prop :=
  termCut 11 PDW.A91R11.S12 = true ∧
  Middle11 ∧
  Dominates11 ∧
  Raw11 ∧
  Fine2Q11 ∧
  Fine1Q11 ∧
  Fine0Q11 ∧
  Fork0Q11 ∧
  Fork2Q11 ∧
  Route2Q11 ∧
  Route1Q11 ∧
  Route0Q11 ∧
  termCut 12 PDW.A91R12.S12 = true ∧
  Middle12 ∧
  Dominates12 ∧
  Raw12 ∧
  Fine2Q12 ∧
  Fine1Q12 ∧
  Fine0Q12 ∧
  Fork0Q12 ∧
  Fork2Q12 ∧
  Route2Q12 ∧
  Route1Q12 ∧
  Route0Q12 ∧
  termCut 13 PDW.A91R13.S12 = true ∧
  Middle13 ∧
  Dominates13 ∧
  Raw13 ∧
  Fine2Q13 ∧
  Fine1Q13 ∧
  Fine0Q13 ∧
  Fork0Q13 ∧
  Fork2Q13 ∧
  Route2Q13 ∧
  Route1Q13 ∧
  Route0Q13
theorem hThirteenEvidence : ThirteenEvidence :=
  ⟨edgeCut11, hMiddle11, hDominates11, hRaw11, hFine2Q11, hFine1Q11, hFine0Q11, hFork0Q11, hFork2Q11, hRoute2Q11, hRoute1Q11, hRoute0Q11, edgeCut12, hMiddle12, hDominates12, hRaw12, hFine2Q12, hFine1Q12, hFine0Q12, hFork0Q12, hFork2Q12, hRoute2Q12, hRoute1Q12, hRoute0Q12, edgeCut13, hMiddle13, hDominates13, hRaw13, hFine2Q13, hFine1Q13, hFine0Q13, hFork0Q13, hFork2Q13, hRoute2Q13, hRoute1Q13, hRoute0Q13⟩
theorem windowThirteen : ThirteenEvidence ∧
  TenEvidence ∧
  LowEvidence ∧
  Evidence5 ∧
  linked 3110333757880712215973914390876313878528 85189402003117299541399733506074419403076171875 src2 (data.getD 2 []) ∧
  linked 3110333757880712215973914390876313878528 141982336671862165902332889176790699005126953125 src1 (data.getD 1 []) ∧
  linked 3110333757880712215973914390876313878528 236637227786436943170554815294651165008544921875 src0 (data.getD 0 []) ∧
  parts scaleG rG dG data weightsG hG lG pG = true ∧
  bill scaleG rG dG cG aG bG wG fG tG hG lG pG = true := ⟨hThirteenEvidence, windowTen⟩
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
open Pair54.Split Pair54.Split.Test15 in
def Dominates15 : Prop :=
  raises Pair54.Split.Kh0 Pair54.Split.Test15.raised0 = true ∧
  raises Pair54.Split.Kh1 Pair54.Split.Test15.raised1 = true ∧
  raises Pair54.Split.Kh2 Pair54.Split.Test15.raised2 = true ∧
  raises Pair54.Split.Kh3 Pair54.Split.Test15.raised3 = true ∧
  raises Pair54.Split.Kh4 Pair54.Split.Test15.raised4 = true
theorem hDominates15 : Dominates15 :=
  ⟨Pair54.Split.Test15.up0, Pair54.Split.Test15.up1, Pair54.Split.Test15.up2, Pair54.Split.Test15.up3, Pair54.Split.Test15.up4⟩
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
theorem edgeCut15 : termCut 15 PDW.A91R15.S12 = true := by decide +kernel
open Pair54.Stripe.Q15.Fine2 in
def Fine2Q15 : Prop :=
  same (cells 15 7 fun a b _ => atH base a b 0) v0 = true ∧
  same (Stripe.step 15 7 79 law v0) v1 = true ∧
  same (Stripe.step 15 7 79 law v1) v2 = true ∧
  same (Stripe.step 15 7 79 law v2) v3 = true ∧
  same (Stripe.step 15 7 79 law v3) v4 = true ∧
  same (Stripe.step 15 7 79 law v4) v5 = true ∧
  same (Stripe.step 15 7 79 law v5) v6 = true ∧
  same (Stripe.step 15 7 79 law v6) v7 = true ∧
  same (Stripe.step 15 7 79 law v7) v8 = true ∧
  same (Stripe.step 15 7 79 law v8) v9 = true ∧
  same (Stripe.step 15 7 79 law v9) v10 = true ∧
  same (Stripe.step 15 7 79 law v10) v11 = true ∧
  same (Stripe.step 15 7 79 law v11) v12 = true
theorem hFine2Q15 : Fine2Q15 :=
  ⟨Pair54.Stripe.Q15.Fine2.initOK, Pair54.Stripe.Q15.Fine2.m1, Pair54.Stripe.Q15.Fine2.m2, Pair54.Stripe.Q15.Fine2.m3, Pair54.Stripe.Q15.Fine2.m4, Pair54.Stripe.Q15.Fine2.m5, Pair54.Stripe.Q15.Fine2.m6, Pair54.Stripe.Q15.Fine2.m7, Pair54.Stripe.Q15.Fine2.m8, Pair54.Stripe.Q15.Fine2.m9, Pair54.Stripe.Q15.Fine2.m10, Pair54.Stripe.Q15.Fine2.m11, Pair54.Stripe.Q15.Fine2.m12⟩
open Pair54.Stripe.Q15.Fine1 in
def Fine1Q15 : Prop :=
  same (cells 15 7 fun a b _ => atH base a b 0) v0 = true ∧
  same (Stripe.step 15 7 79 law v0) v1 = true ∧
  same (Stripe.step 15 7 79 law v1) v2 = true ∧
  same (Stripe.step 15 7 79 law v2) v3 = true ∧
  same (Stripe.step 15 7 79 law v3) v4 = true ∧
  same (Stripe.step 15 7 79 law v4) v5 = true ∧
  same (Stripe.step 15 7 79 law v5) v6 = true ∧
  same (Stripe.step 15 7 79 law v6) v7 = true ∧
  same (Stripe.step 15 7 79 law v7) v8 = true ∧
  same (Stripe.step 15 7 79 law v8) v9 = true ∧
  same (Stripe.step 15 7 79 law v9) v10 = true ∧
  same (Stripe.step 15 7 79 law v10) v11 = true ∧
  same (Stripe.step 15 7 79 law v11) v12 = true
theorem hFine1Q15 : Fine1Q15 :=
  ⟨Pair54.Stripe.Q15.Fine1.initOK, Pair54.Stripe.Q15.Fine1.m1, Pair54.Stripe.Q15.Fine1.m2, Pair54.Stripe.Q15.Fine1.m3, Pair54.Stripe.Q15.Fine1.m4, Pair54.Stripe.Q15.Fine1.m5, Pair54.Stripe.Q15.Fine1.m6, Pair54.Stripe.Q15.Fine1.m7, Pair54.Stripe.Q15.Fine1.m8, Pair54.Stripe.Q15.Fine1.m9, Pair54.Stripe.Q15.Fine1.m10, Pair54.Stripe.Q15.Fine1.m11, Pair54.Stripe.Q15.Fine1.m12⟩
open Pair54.Stripe.Q15.Fine0 in
def Fine0Q15 : Prop :=
  same (cells 15 7 fun a b _ => atH base a b 0) v0 = true ∧
  same (Stripe.step 15 7 79 law v0) v1 = true ∧
  same (Stripe.step 15 7 79 law v1) v2 = true ∧
  same (Stripe.step 15 7 79 law v2) v3 = true ∧
  same (Stripe.step 15 7 79 law v3) v4 = true ∧
  same (Stripe.step 15 7 79 law v4) v5 = true ∧
  same (Stripe.step 15 7 79 law v5) v6 = true ∧
  same (Stripe.step 15 7 79 law v6) v7 = true ∧
  same (Stripe.step 15 7 79 law v7) v8 = true ∧
  same (Stripe.step 15 7 79 law v8) v9 = true ∧
  same (Stripe.step 15 7 79 law v9) v10 = true ∧
  same (Stripe.step 15 7 79 law v10) v11 = true ∧
  same (Stripe.step 15 7 79 law v11) v12 = true
theorem hFine0Q15 : Fine0Q15 :=
  ⟨Pair54.Stripe.Q15.Fine0.initOK, Pair54.Stripe.Q15.Fine0.m1, Pair54.Stripe.Q15.Fine0.m2, Pair54.Stripe.Q15.Fine0.m3, Pair54.Stripe.Q15.Fine0.m4, Pair54.Stripe.Q15.Fine0.m5, Pair54.Stripe.Q15.Fine0.m6, Pair54.Stripe.Q15.Fine0.m7, Pair54.Stripe.Q15.Fine0.m8, Pair54.Stripe.Q15.Fine0.m9, Pair54.Stripe.Q15.Fine0.m10, Pair54.Stripe.Q15.Fine0.m11, Pair54.Stripe.Q15.Fine0.m12⟩
open Pair54.Stripe.Q15.Fork0 in
def Fork0Q15 : Prop :=
  same (cells 15 5 fun a b _ => atH base a b 0) v0 = true ∧
  same (Stripe.step 15 5 28 law v0) v1 = true ∧
  same (Stripe.step 15 5 28 law v1) v2 = true ∧
  same (Stripe.step 15 5 28 law v2) v3 = true ∧
  same (Stripe.step 15 5 28 law v3) v4 = true ∧
  same (Stripe.step 15 5 28 law v4) v5 = true ∧
  same (Stripe.step 15 5 28 law v5) v6 = true ∧
  same (Stripe.step 15 5 28 law v6) v7 = true ∧
  same (Stripe.step 15 5 28 law v7) v8 = true ∧
  same (Stripe.step 15 5 28 law v8) v9 = true ∧
  same (Stripe.step 15 5 28 law v9) v10 = true ∧
  same (Stripe.step 15 5 28 law v10) v11 = true
theorem hFork0Q15 : Fork0Q15 :=
  ⟨Pair54.Stripe.Q15.Fork0.initOK, Pair54.Stripe.Q15.Fork0.m1, Pair54.Stripe.Q15.Fork0.m2, Pair54.Stripe.Q15.Fork0.m3, Pair54.Stripe.Q15.Fork0.m4, Pair54.Stripe.Q15.Fork0.m5, Pair54.Stripe.Q15.Fork0.m6, Pair54.Stripe.Q15.Fork0.m7, Pair54.Stripe.Q15.Fork0.m8, Pair54.Stripe.Q15.Fork0.m9, Pair54.Stripe.Q15.Fork0.m10, Pair54.Stripe.Q15.Fork0.m11⟩
open Pair54.Stripe.Q15.Fork2 in
def Fork2Q15 : Prop :=
  same (cells 15 5 fun a b _ => atH base a b 0) v0 = true ∧
  same (Stripe.step 15 5 28 law v0) v1 = true ∧
  same (Stripe.step 15 5 28 law v1) v2 = true ∧
  same (Stripe.step 15 5 28 law v2) v3 = true ∧
  same (Stripe.step 15 5 28 law v3) v4 = true ∧
  same (Stripe.step 15 5 28 law v4) v5 = true ∧
  same (Stripe.step 15 5 28 law v5) v6 = true ∧
  same (Stripe.step 15 5 28 law v6) v7 = true ∧
  same (Stripe.step 15 5 28 law v7) v8 = true ∧
  same (Stripe.step 15 5 28 law v8) v9 = true ∧
  same (Stripe.step 15 5 28 law v9) v10 = true ∧
  same (Stripe.step 15 5 28 law v10) v11 = true
theorem hFork2Q15 : Fork2Q15 :=
  ⟨Pair54.Stripe.Q15.Fork2.initOK, Pair54.Stripe.Q15.Fork2.m1, Pair54.Stripe.Q15.Fork2.m2, Pair54.Stripe.Q15.Fork2.m3, Pair54.Stripe.Q15.Fork2.m4, Pair54.Stripe.Q15.Fork2.m5, Pair54.Stripe.Q15.Fork2.m6, Pair54.Stripe.Q15.Fork2.m7, Pair54.Stripe.Q15.Fork2.m8, Pair54.Stripe.Q15.Fork2.m9, Pair54.Stripe.Q15.Fork2.m10, Pair54.Stripe.Q15.Fork2.m11⟩
open Pair54.Stripe.Q15 in
def Route2Q15 : Prop :=
  verifyFine Fine2.val2 2 (source7 2 15).bins = true ∧
  verifyFine Fine0.val2 0 (source7 2 15).bins = true ∧
  verifyFine Fine1.val2 1 (source7 2 15).bins = true ∧
  verifyFork Fork0.val2 Fork2.val2 [0,0,1,2,3,4,5,6,1,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25] (source7 2 15).fork = true ∧
  equalCells R2U64bill (source7 2 15).next2 = true ∧
  equalCells R3U64bill (source7 2 15).next3 = true
theorem hRoute2Q15 : Route2Q15 :=
  ⟨Pair54.Stripe.Q15.point22, Pair54.Stripe.Q15.point20, Pair54.Stripe.Q15.point21, Pair54.Stripe.Q15.fork2, Pair54.Stripe.Q15.R2U64loss, Pair54.Stripe.Q15.R3U64loss⟩
open Pair54.Stripe.Q15 in
def Route1Q15 : Prop :=
  verifyFine Fine2.val1 2 (source7 1 15).bins = true ∧
  verifyFine Fine0.val1 0 (source7 1 15).bins = true ∧
  verifyFine Fine1.val1 1 (source7 1 15).bins = true ∧
  verifyFork Fork0.val1 Fork2.val1 [0,0,1,2,3,4,1,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25] (source7 1 15).fork = true ∧
  equalCells R2U32bill (source7 1 15).next2 = true ∧
  equalCells R3U32bill (source7 1 15).next3 = true
theorem hRoute1Q15 : Route1Q15 :=
  ⟨Pair54.Stripe.Q15.point12, Pair54.Stripe.Q15.point10, Pair54.Stripe.Q15.point11, Pair54.Stripe.Q15.fork1, Pair54.Stripe.Q15.R2U32loss, Pair54.Stripe.Q15.R3U32loss⟩
open Pair54.Stripe.Q15 in
def Route0Q15 : Prop :=
  verifyFine Fine2.val0 2 (source7 0 15).bins = true ∧
  verifyFine Fine0.val0 0 (source7 0 15).bins = true ∧
  verifyFine Fine1.val0 1 (source7 0 15).bins = true ∧
  verifyFork Fork0.val0 Fork2.val0 [0,1,2,3,2,4,5,6,1,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25] (source7 0 15).fork = true ∧
  equalCells R2U16bill (source7 0 15).next2 = true ∧
  equalCells R3U16bill (source7 0 15).next3 = true
theorem hRoute0Q15 : Route0Q15 :=
  ⟨Pair54.Stripe.Q15.point02, Pair54.Stripe.Q15.point00, Pair54.Stripe.Q15.point01, Pair54.Stripe.Q15.fork0, Pair54.Stripe.Q15.R2U16loss, Pair54.Stripe.Q15.R3U16loss⟩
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
open Pair54.Split Pair54.Split.Test16 in
def Dominates16 : Prop :=
  raises Pair54.Split.Kh0 Pair54.Split.Test16.raised0 = true ∧
  raises Pair54.Split.Kh1 Pair54.Split.Test16.raised1 = true ∧
  raises Pair54.Split.Kh2 Pair54.Split.Test16.raised2 = true ∧
  raises Pair54.Split.Kh3 Pair54.Split.Test16.raised3 = true ∧
  raises Pair54.Split.Kh4 Pair54.Split.Test16.raised4 = true
theorem hDominates16 : Dominates16 :=
  ⟨Pair54.Split.Test16.up0, Pair54.Split.Test16.up1, Pair54.Split.Test16.up2, Pair54.Split.Test16.up3, Pair54.Split.Test16.up4⟩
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
theorem edgeCut16 : termCut 16 PDW.A91R16.S12 = true := by decide +kernel
open Pair54.Stripe.Q16.Fine2 in
def Fine2Q16 : Prop :=
  same (cells 16 7 fun a b _ => atH base a b 0) v0 = true ∧
  same (Stripe.step 16 7 79 law v0) v1 = true ∧
  same (Stripe.step 16 7 79 law v1) v2 = true ∧
  same (Stripe.step 16 7 79 law v2) v3 = true ∧
  same (Stripe.step 16 7 79 law v3) v4 = true ∧
  same (Stripe.step 16 7 79 law v4) v5 = true ∧
  same (Stripe.step 16 7 79 law v5) v6 = true ∧
  same (Stripe.step 16 7 79 law v6) v7 = true ∧
  same (Stripe.step 16 7 79 law v7) v8 = true ∧
  same (Stripe.step 16 7 79 law v8) v9 = true ∧
  same (Stripe.step 16 7 79 law v9) v10 = true ∧
  same (Stripe.step 16 7 79 law v10) v11 = true ∧
  same (Stripe.step 16 7 79 law v11) v12 = true
theorem hFine2Q16 : Fine2Q16 :=
  ⟨Pair54.Stripe.Q16.Fine2.initOK, Pair54.Stripe.Q16.Fine2.m1, Pair54.Stripe.Q16.Fine2.m2, Pair54.Stripe.Q16.Fine2.m3, Pair54.Stripe.Q16.Fine2.m4, Pair54.Stripe.Q16.Fine2.m5, Pair54.Stripe.Q16.Fine2.m6, Pair54.Stripe.Q16.Fine2.m7, Pair54.Stripe.Q16.Fine2.m8, Pair54.Stripe.Q16.Fine2.m9, Pair54.Stripe.Q16.Fine2.m10, Pair54.Stripe.Q16.Fine2.m11, Pair54.Stripe.Q16.Fine2.m12⟩
open Pair54.Stripe.Q16.Fine1 in
def Fine1Q16 : Prop :=
  same (cells 16 7 fun a b _ => atH base a b 0) v0 = true ∧
  same (Stripe.step 16 7 79 law v0) v1 = true ∧
  same (Stripe.step 16 7 79 law v1) v2 = true ∧
  same (Stripe.step 16 7 79 law v2) v3 = true ∧
  same (Stripe.step 16 7 79 law v3) v4 = true ∧
  same (Stripe.step 16 7 79 law v4) v5 = true ∧
  same (Stripe.step 16 7 79 law v5) v6 = true ∧
  same (Stripe.step 16 7 79 law v6) v7 = true ∧
  same (Stripe.step 16 7 79 law v7) v8 = true ∧
  same (Stripe.step 16 7 79 law v8) v9 = true ∧
  same (Stripe.step 16 7 79 law v9) v10 = true ∧
  same (Stripe.step 16 7 79 law v10) v11 = true ∧
  same (Stripe.step 16 7 79 law v11) v12 = true
theorem hFine1Q16 : Fine1Q16 :=
  ⟨Pair54.Stripe.Q16.Fine1.initOK, Pair54.Stripe.Q16.Fine1.m1, Pair54.Stripe.Q16.Fine1.m2, Pair54.Stripe.Q16.Fine1.m3, Pair54.Stripe.Q16.Fine1.m4, Pair54.Stripe.Q16.Fine1.m5, Pair54.Stripe.Q16.Fine1.m6, Pair54.Stripe.Q16.Fine1.m7, Pair54.Stripe.Q16.Fine1.m8, Pair54.Stripe.Q16.Fine1.m9, Pair54.Stripe.Q16.Fine1.m10, Pair54.Stripe.Q16.Fine1.m11, Pair54.Stripe.Q16.Fine1.m12⟩
open Pair54.Stripe.Q16.Fine0 in
def Fine0Q16 : Prop :=
  same (cells 16 7 fun a b _ => atH base a b 0) v0 = true ∧
  same (Stripe.step 16 7 79 law v0) v1 = true ∧
  same (Stripe.step 16 7 79 law v1) v2 = true ∧
  same (Stripe.step 16 7 79 law v2) v3 = true ∧
  same (Stripe.step 16 7 79 law v3) v4 = true ∧
  same (Stripe.step 16 7 79 law v4) v5 = true ∧
  same (Stripe.step 16 7 79 law v5) v6 = true ∧
  same (Stripe.step 16 7 79 law v6) v7 = true ∧
  same (Stripe.step 16 7 79 law v7) v8 = true ∧
  same (Stripe.step 16 7 79 law v8) v9 = true ∧
  same (Stripe.step 16 7 79 law v9) v10 = true ∧
  same (Stripe.step 16 7 79 law v10) v11 = true ∧
  same (Stripe.step 16 7 79 law v11) v12 = true
theorem hFine0Q16 : Fine0Q16 :=
  ⟨Pair54.Stripe.Q16.Fine0.initOK, Pair54.Stripe.Q16.Fine0.m1, Pair54.Stripe.Q16.Fine0.m2, Pair54.Stripe.Q16.Fine0.m3, Pair54.Stripe.Q16.Fine0.m4, Pair54.Stripe.Q16.Fine0.m5, Pair54.Stripe.Q16.Fine0.m6, Pair54.Stripe.Q16.Fine0.m7, Pair54.Stripe.Q16.Fine0.m8, Pair54.Stripe.Q16.Fine0.m9, Pair54.Stripe.Q16.Fine0.m10, Pair54.Stripe.Q16.Fine0.m11, Pair54.Stripe.Q16.Fine0.m12⟩
open Pair54.Stripe.Q16.Fork0 in
def Fork0Q16 : Prop :=
  same (cells 16 5 fun a b _ => atH base a b 0) v0 = true ∧
  same (Stripe.step 16 5 28 law v0) v1 = true ∧
  same (Stripe.step 16 5 28 law v1) v2 = true ∧
  same (Stripe.step 16 5 28 law v2) v3 = true ∧
  same (Stripe.step 16 5 28 law v3) v4 = true ∧
  same (Stripe.step 16 5 28 law v4) v5 = true ∧
  same (Stripe.step 16 5 28 law v5) v6 = true ∧
  same (Stripe.step 16 5 28 law v6) v7 = true ∧
  same (Stripe.step 16 5 28 law v7) v8 = true ∧
  same (Stripe.step 16 5 28 law v8) v9 = true ∧
  same (Stripe.step 16 5 28 law v9) v10 = true ∧
  same (Stripe.step 16 5 28 law v10) v11 = true
theorem hFork0Q16 : Fork0Q16 :=
  ⟨Pair54.Stripe.Q16.Fork0.initOK, Pair54.Stripe.Q16.Fork0.m1, Pair54.Stripe.Q16.Fork0.m2, Pair54.Stripe.Q16.Fork0.m3, Pair54.Stripe.Q16.Fork0.m4, Pair54.Stripe.Q16.Fork0.m5, Pair54.Stripe.Q16.Fork0.m6, Pair54.Stripe.Q16.Fork0.m7, Pair54.Stripe.Q16.Fork0.m8, Pair54.Stripe.Q16.Fork0.m9, Pair54.Stripe.Q16.Fork0.m10, Pair54.Stripe.Q16.Fork0.m11⟩
open Pair54.Stripe.Q16.Fork2 in
def Fork2Q16 : Prop :=
  same (cells 16 5 fun a b _ => atH base a b 0) v0 = true ∧
  same (Stripe.step 16 5 28 law v0) v1 = true ∧
  same (Stripe.step 16 5 28 law v1) v2 = true ∧
  same (Stripe.step 16 5 28 law v2) v3 = true ∧
  same (Stripe.step 16 5 28 law v3) v4 = true ∧
  same (Stripe.step 16 5 28 law v4) v5 = true ∧
  same (Stripe.step 16 5 28 law v5) v6 = true ∧
  same (Stripe.step 16 5 28 law v6) v7 = true ∧
  same (Stripe.step 16 5 28 law v7) v8 = true ∧
  same (Stripe.step 16 5 28 law v8) v9 = true ∧
  same (Stripe.step 16 5 28 law v9) v10 = true ∧
  same (Stripe.step 16 5 28 law v10) v11 = true
theorem hFork2Q16 : Fork2Q16 :=
  ⟨Pair54.Stripe.Q16.Fork2.initOK, Pair54.Stripe.Q16.Fork2.m1, Pair54.Stripe.Q16.Fork2.m2, Pair54.Stripe.Q16.Fork2.m3, Pair54.Stripe.Q16.Fork2.m4, Pair54.Stripe.Q16.Fork2.m5, Pair54.Stripe.Q16.Fork2.m6, Pair54.Stripe.Q16.Fork2.m7, Pair54.Stripe.Q16.Fork2.m8, Pair54.Stripe.Q16.Fork2.m9, Pair54.Stripe.Q16.Fork2.m10, Pair54.Stripe.Q16.Fork2.m11⟩
open Pair54.Stripe.Q16 in
def Route2Q16 : Prop :=
  verifyFine Fine2.val2 2 (source7 2 16).bins = true ∧
  verifyFine Fine0.val2 0 (source7 2 16).bins = true ∧
  verifyFine Fine1.val2 1 (source7 2 16).bins = true ∧
  verifyFork Fork0.val2 Fork2.val2 [0,0,1,2,2,3,4,5,6,7,0,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24] (source7 2 16).fork = true ∧
  equalCells R2U64bill (source7 2 16).next2 = true ∧
  equalCells R3U64bill (source7 2 16).next3 = true
theorem hRoute2Q16 : Route2Q16 :=
  ⟨Pair54.Stripe.Q16.point22, Pair54.Stripe.Q16.point20, Pair54.Stripe.Q16.point21, Pair54.Stripe.Q16.fork2, Pair54.Stripe.Q16.R2U64loss, Pair54.Stripe.Q16.R3U64loss⟩
open Pair54.Stripe.Q16 in
def Route1Q16 : Prop :=
  verifyFine Fine2.val1 2 (source7 1 16).bins = true ∧
  verifyFine Fine0.val1 0 (source7 1 16).bins = true ∧
  verifyFine Fine1.val1 1 (source7 1 16).bins = true ∧
  verifyFork Fork0.val1 Fork2.val1 [0,1,2,3,4,5,6,7,8,9,10,11,12,0,13,14,15,16,17,18,19,20,21,22,23,24,25,26] (source7 1 16).fork = true ∧
  equalCells R2U32bill (source7 1 16).next2 = true ∧
  equalCells R3U32bill (source7 1 16).next3 = true
theorem hRoute1Q16 : Route1Q16 :=
  ⟨Pair54.Stripe.Q16.point12, Pair54.Stripe.Q16.point10, Pair54.Stripe.Q16.point11, Pair54.Stripe.Q16.fork1, Pair54.Stripe.Q16.R2U32loss, Pair54.Stripe.Q16.R3U32loss⟩
open Pair54.Stripe.Q16 in
def Route0Q16 : Prop :=
  verifyFine Fine2.val0 2 (source7 0 16).bins = true ∧
  verifyFine Fine0.val0 0 (source7 0 16).bins = true ∧
  verifyFine Fine1.val0 1 (source7 0 16).bins = true ∧
  verifyFork Fork0.val0 Fork2.val0 [0,1,2,3,4,5,6,7,8,9,10,0,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26] (source7 0 16).fork = true ∧
  equalCells R2U16bill (source7 0 16).next2 = true ∧
  equalCells R3U16bill (source7 0 16).next3 = true
theorem hRoute0Q16 : Route0Q16 :=
  ⟨Pair54.Stripe.Q16.point02, Pair54.Stripe.Q16.point00, Pair54.Stripe.Q16.point01, Pair54.Stripe.Q16.fork0, Pair54.Stripe.Q16.R2U16loss, Pair54.Stripe.Q16.R3U16loss⟩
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
theorem hDominates17 : Dominates17 :=
  ⟨Pair54.Split.Test17.up0, Pair54.Split.Test17.up1, Pair54.Split.Test17.up2, Pair54.Split.Test17.up3, Pair54.Split.Test17.up4⟩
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
theorem edgeCut17 : termCut 17 PDW.A91R17.S12 = true := by decide +kernel
open Pair54.Stripe.Q17.Fine2 in
def Fine2Q17 : Prop :=
  same (cells 17 7 fun a b _ => atH base a b 0) v0 = true ∧
  same (Stripe.step 17 7 79 law v0) v1 = true ∧
  same (Stripe.step 17 7 79 law v1) v2 = true ∧
  same (Stripe.step 17 7 79 law v2) v3 = true ∧
  same (Stripe.step 17 7 79 law v3) v4 = true ∧
  same (Stripe.step 17 7 79 law v4) v5 = true ∧
  same (Stripe.step 17 7 79 law v5) v6 = true ∧
  same (Stripe.step 17 7 79 law v6) v7 = true ∧
  same (Stripe.step 17 7 79 law v7) v8 = true ∧
  same (Stripe.step 17 7 79 law v8) v9 = true ∧
  same (Stripe.step 17 7 79 law v9) v10 = true ∧
  same (Stripe.step 17 7 79 law v10) v11 = true ∧
  same (Stripe.step 17 7 79 law v11) v12 = true
theorem hFine2Q17 : Fine2Q17 :=
  ⟨Pair54.Stripe.Q17.Fine2.initOK, Pair54.Stripe.Q17.Fine2.m1, Pair54.Stripe.Q17.Fine2.m2, Pair54.Stripe.Q17.Fine2.m3, Pair54.Stripe.Q17.Fine2.m4, Pair54.Stripe.Q17.Fine2.m5, Pair54.Stripe.Q17.Fine2.m6, Pair54.Stripe.Q17.Fine2.m7, Pair54.Stripe.Q17.Fine2.m8, Pair54.Stripe.Q17.Fine2.m9, Pair54.Stripe.Q17.Fine2.m10, Pair54.Stripe.Q17.Fine2.m11, Pair54.Stripe.Q17.Fine2.m12⟩
open Pair54.Stripe.Q17.Fine1 in
def Fine1Q17 : Prop :=
  same (cells 17 7 fun a b _ => atH base a b 0) v0 = true ∧
  same (Stripe.step 17 7 79 law v0) v1 = true ∧
  same (Stripe.step 17 7 79 law v1) v2 = true ∧
  same (Stripe.step 17 7 79 law v2) v3 = true ∧
  same (Stripe.step 17 7 79 law v3) v4 = true ∧
  same (Stripe.step 17 7 79 law v4) v5 = true ∧
  same (Stripe.step 17 7 79 law v5) v6 = true ∧
  same (Stripe.step 17 7 79 law v6) v7 = true ∧
  same (Stripe.step 17 7 79 law v7) v8 = true ∧
  same (Stripe.step 17 7 79 law v8) v9 = true ∧
  same (Stripe.step 17 7 79 law v9) v10 = true ∧
  same (Stripe.step 17 7 79 law v10) v11 = true ∧
  same (Stripe.step 17 7 79 law v11) v12 = true
theorem hFine1Q17 : Fine1Q17 :=
  ⟨Pair54.Stripe.Q17.Fine1.initOK, Pair54.Stripe.Q17.Fine1.m1, Pair54.Stripe.Q17.Fine1.m2, Pair54.Stripe.Q17.Fine1.m3, Pair54.Stripe.Q17.Fine1.m4, Pair54.Stripe.Q17.Fine1.m5, Pair54.Stripe.Q17.Fine1.m6, Pair54.Stripe.Q17.Fine1.m7, Pair54.Stripe.Q17.Fine1.m8, Pair54.Stripe.Q17.Fine1.m9, Pair54.Stripe.Q17.Fine1.m10, Pair54.Stripe.Q17.Fine1.m11, Pair54.Stripe.Q17.Fine1.m12⟩
open Pair54.Stripe.Q17.Fine0 in
def Fine0Q17 : Prop :=
  same (cells 17 7 fun a b _ => atH base a b 0) v0 = true ∧
  same (Stripe.step 17 7 79 law v0) v1 = true ∧
  same (Stripe.step 17 7 79 law v1) v2 = true ∧
  same (Stripe.step 17 7 79 law v2) v3 = true ∧
  same (Stripe.step 17 7 79 law v3) v4 = true ∧
  same (Stripe.step 17 7 79 law v4) v5 = true ∧
  same (Stripe.step 17 7 79 law v5) v6 = true ∧
  same (Stripe.step 17 7 79 law v6) v7 = true ∧
  same (Stripe.step 17 7 79 law v7) v8 = true ∧
  same (Stripe.step 17 7 79 law v8) v9 = true ∧
  same (Stripe.step 17 7 79 law v9) v10 = true ∧
  same (Stripe.step 17 7 79 law v10) v11 = true ∧
  same (Stripe.step 17 7 79 law v11) v12 = true
theorem hFine0Q17 : Fine0Q17 :=
  ⟨Pair54.Stripe.Q17.Fine0.initOK, Pair54.Stripe.Q17.Fine0.m1, Pair54.Stripe.Q17.Fine0.m2, Pair54.Stripe.Q17.Fine0.m3, Pair54.Stripe.Q17.Fine0.m4, Pair54.Stripe.Q17.Fine0.m5, Pair54.Stripe.Q17.Fine0.m6, Pair54.Stripe.Q17.Fine0.m7, Pair54.Stripe.Q17.Fine0.m8, Pair54.Stripe.Q17.Fine0.m9, Pair54.Stripe.Q17.Fine0.m10, Pair54.Stripe.Q17.Fine0.m11, Pair54.Stripe.Q17.Fine0.m12⟩
open Pair54.Stripe.Q17.Fork0 in
def Fork0Q17 : Prop :=
  same (cells 17 5 fun a b _ => atH base a b 0) v0 = true ∧
  same (Stripe.step 17 5 28 law v0) v1 = true ∧
  same (Stripe.step 17 5 28 law v1) v2 = true ∧
  same (Stripe.step 17 5 28 law v2) v3 = true ∧
  same (Stripe.step 17 5 28 law v3) v4 = true ∧
  same (Stripe.step 17 5 28 law v4) v5 = true ∧
  same (Stripe.step 17 5 28 law v5) v6 = true ∧
  same (Stripe.step 17 5 28 law v6) v7 = true ∧
  same (Stripe.step 17 5 28 law v7) v8 = true ∧
  same (Stripe.step 17 5 28 law v8) v9 = true ∧
  same (Stripe.step 17 5 28 law v9) v10 = true ∧
  same (Stripe.step 17 5 28 law v10) v11 = true
theorem hFork0Q17 : Fork0Q17 :=
  ⟨Pair54.Stripe.Q17.Fork0.initOK, Pair54.Stripe.Q17.Fork0.m1, Pair54.Stripe.Q17.Fork0.m2, Pair54.Stripe.Q17.Fork0.m3, Pair54.Stripe.Q17.Fork0.m4, Pair54.Stripe.Q17.Fork0.m5, Pair54.Stripe.Q17.Fork0.m6, Pair54.Stripe.Q17.Fork0.m7, Pair54.Stripe.Q17.Fork0.m8, Pair54.Stripe.Q17.Fork0.m9, Pair54.Stripe.Q17.Fork0.m10, Pair54.Stripe.Q17.Fork0.m11⟩
open Pair54.Stripe.Q17.Fork2 in
def Fork2Q17 : Prop :=
  same (cells 17 5 fun a b _ => atH base a b 0) v0 = true ∧
  same (Stripe.step 17 5 28 law v0) v1 = true ∧
  same (Stripe.step 17 5 28 law v1) v2 = true ∧
  same (Stripe.step 17 5 28 law v2) v3 = true ∧
  same (Stripe.step 17 5 28 law v3) v4 = true ∧
  same (Stripe.step 17 5 28 law v4) v5 = true ∧
  same (Stripe.step 17 5 28 law v5) v6 = true ∧
  same (Stripe.step 17 5 28 law v6) v7 = true ∧
  same (Stripe.step 17 5 28 law v7) v8 = true ∧
  same (Stripe.step 17 5 28 law v8) v9 = true ∧
  same (Stripe.step 17 5 28 law v9) v10 = true ∧
  same (Stripe.step 17 5 28 law v10) v11 = true
theorem hFork2Q17 : Fork2Q17 :=
  ⟨Pair54.Stripe.Q17.Fork2.initOK, Pair54.Stripe.Q17.Fork2.m1, Pair54.Stripe.Q17.Fork2.m2, Pair54.Stripe.Q17.Fork2.m3, Pair54.Stripe.Q17.Fork2.m4, Pair54.Stripe.Q17.Fork2.m5, Pair54.Stripe.Q17.Fork2.m6, Pair54.Stripe.Q17.Fork2.m7, Pair54.Stripe.Q17.Fork2.m8, Pair54.Stripe.Q17.Fork2.m9, Pair54.Stripe.Q17.Fork2.m10, Pair54.Stripe.Q17.Fork2.m11⟩
open Pair54.Stripe.Q17 in
def Route2Q17 : Prop :=
  verifyFine Fine2.val2 2 (source7 2 17).bins = true ∧
  verifyFine Fine0.val2 0 (source7 2 17).bins = true ∧
  verifyFine Fine1.val2 1 (source7 2 17).bins = true ∧
  verifyFork Fork0.val2 Fork2.val2 [0,0,1,2,3,4,5,6,7,0,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25] (source7 2 17).fork = true ∧
  equalCells R2U64bill (source7 2 17).next2 = true ∧
  equalCells R3U64bill (source7 2 17).next3 = true
theorem hRoute2Q17 : Route2Q17 :=
  ⟨Pair54.Stripe.Q17.point22, Pair54.Stripe.Q17.point20, Pair54.Stripe.Q17.point21, Pair54.Stripe.Q17.fork2, Pair54.Stripe.Q17.R2U64loss, Pair54.Stripe.Q17.R3U64loss⟩
open Pair54.Stripe.Q17 in
def Route1Q17 : Prop :=
  verifyFine Fine2.val1 2 (source7 1 17).bins = true ∧
  verifyFine Fine0.val1 0 (source7 1 17).bins = true ∧
  verifyFine Fine1.val1 1 (source7 1 17).bins = true ∧
  verifyFork Fork0.val1 Fork2.val1 [0,1,2,3,2,4,5,1,6,7,8,9,0,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24] (source7 1 17).fork = true ∧
  equalCells R2U32bill (source7 1 17).next2 = true ∧
  equalCells R3U32bill (source7 1 17).next3 = true
theorem hRoute1Q17 : Route1Q17 :=
  ⟨Pair54.Stripe.Q17.point12, Pair54.Stripe.Q17.point10, Pair54.Stripe.Q17.point11, Pair54.Stripe.Q17.fork1, Pair54.Stripe.Q17.R2U32loss, Pair54.Stripe.Q17.R3U32loss⟩
open Pair54.Stripe.Q17 in
def Route0Q17 : Prop :=
  verifyFine Fine2.val0 2 (source7 0 17).bins = true ∧
  verifyFine Fine0.val0 0 (source7 0 17).bins = true ∧
  verifyFine Fine1.val0 1 (source7 0 17).bins = true ∧
  verifyFork Fork0.val0 Fork2.val0 [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27] (source7 0 17).fork = true ∧
  equalCells R2U16bill (source7 0 17).next2 = true ∧
  equalCells R3U16bill (source7 0 17).next3 = true
theorem hRoute0Q17 : Route0Q17 :=
  ⟨Pair54.Stripe.Q17.point02, Pair54.Stripe.Q17.point00, Pair54.Stripe.Q17.point01, Pair54.Stripe.Q17.fork0, Pair54.Stripe.Q17.R2U16loss, Pair54.Stripe.Q17.R3U16loss⟩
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
open Pair54.Split Pair54.Split.Test18 in
def Dominates18 : Prop :=
  raises Pair54.Split.Kh0 Pair54.Split.Test18.raised0 = true ∧
  raises Pair54.Split.Kh1 Pair54.Split.Test18.raised1 = true ∧
  raises Pair54.Split.Kh2 Pair54.Split.Test18.raised2 = true ∧
  raises Pair54.Split.Kh3 Pair54.Split.Test18.raised3 = true ∧
  raises Pair54.Split.Kh4 Pair54.Split.Test18.raised4 = true
theorem hDominates18 : Dominates18 :=
  ⟨Pair54.Split.Test18.up0, Pair54.Split.Test18.up1, Pair54.Split.Test18.up2, Pair54.Split.Test18.up3, Pair54.Split.Test18.up4⟩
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
theorem edgeCut18 : termCut 18 PDW.A91R18.S12 = true := by decide +kernel
open Pair54.Stripe.Q18.Fine2 in
def Fine2Q18 : Prop :=
  same (cells 18 7 fun a b _ => atH base a b 0) v0 = true ∧
  same (Stripe.step 18 7 79 law v0) v1 = true ∧
  same (Stripe.step 18 7 79 law v1) v2 = true ∧
  same (Stripe.step 18 7 79 law v2) v3 = true ∧
  same (Stripe.step 18 7 79 law v3) v4 = true ∧
  same (Stripe.step 18 7 79 law v4) v5 = true ∧
  same (Stripe.step 18 7 79 law v5) v6 = true ∧
  same (Stripe.step 18 7 79 law v6) v7 = true ∧
  same (Stripe.step 18 7 79 law v7) v8 = true ∧
  same (Stripe.step 18 7 79 law v8) v9 = true ∧
  same (Stripe.step 18 7 79 law v9) v10 = true ∧
  same (Stripe.step 18 7 79 law v10) v11 = true ∧
  same (Stripe.step 18 7 79 law v11) v12 = true
theorem hFine2Q18 : Fine2Q18 :=
  ⟨Pair54.Stripe.Q18.Fine2.initOK, Pair54.Stripe.Q18.Fine2.m1, Pair54.Stripe.Q18.Fine2.m2, Pair54.Stripe.Q18.Fine2.m3, Pair54.Stripe.Q18.Fine2.m4, Pair54.Stripe.Q18.Fine2.m5, Pair54.Stripe.Q18.Fine2.m6, Pair54.Stripe.Q18.Fine2.m7, Pair54.Stripe.Q18.Fine2.m8, Pair54.Stripe.Q18.Fine2.m9, Pair54.Stripe.Q18.Fine2.m10, Pair54.Stripe.Q18.Fine2.m11, Pair54.Stripe.Q18.Fine2.m12⟩
open Pair54.Stripe.Q18.Fine1 in
def Fine1Q18 : Prop :=
  same (cells 18 7 fun a b _ => atH base a b 0) v0 = true ∧
  same (Stripe.step 18 7 79 law v0) v1 = true ∧
  same (Stripe.step 18 7 79 law v1) v2 = true ∧
  same (Stripe.step 18 7 79 law v2) v3 = true ∧
  same (Stripe.step 18 7 79 law v3) v4 = true ∧
  same (Stripe.step 18 7 79 law v4) v5 = true ∧
  same (Stripe.step 18 7 79 law v5) v6 = true ∧
  same (Stripe.step 18 7 79 law v6) v7 = true ∧
  same (Stripe.step 18 7 79 law v7) v8 = true ∧
  same (Stripe.step 18 7 79 law v8) v9 = true ∧
  same (Stripe.step 18 7 79 law v9) v10 = true ∧
  same (Stripe.step 18 7 79 law v10) v11 = true ∧
  same (Stripe.step 18 7 79 law v11) v12 = true
theorem hFine1Q18 : Fine1Q18 :=
  ⟨Pair54.Stripe.Q18.Fine1.initOK, Pair54.Stripe.Q18.Fine1.m1, Pair54.Stripe.Q18.Fine1.m2, Pair54.Stripe.Q18.Fine1.m3, Pair54.Stripe.Q18.Fine1.m4, Pair54.Stripe.Q18.Fine1.m5, Pair54.Stripe.Q18.Fine1.m6, Pair54.Stripe.Q18.Fine1.m7, Pair54.Stripe.Q18.Fine1.m8, Pair54.Stripe.Q18.Fine1.m9, Pair54.Stripe.Q18.Fine1.m10, Pair54.Stripe.Q18.Fine1.m11, Pair54.Stripe.Q18.Fine1.m12⟩
open Pair54.Stripe.Q18.Fine0 in
def Fine0Q18 : Prop :=
  same (cells 18 7 fun a b _ => atH base a b 0) v0 = true ∧
  same (Stripe.step 18 7 79 law v0) v1 = true ∧
  same (Stripe.step 18 7 79 law v1) v2 = true ∧
  same (Stripe.step 18 7 79 law v2) v3 = true ∧
  same (Stripe.step 18 7 79 law v3) v4 = true ∧
  same (Stripe.step 18 7 79 law v4) v5 = true ∧
  same (Stripe.step 18 7 79 law v5) v6 = true ∧
  same (Stripe.step 18 7 79 law v6) v7 = true ∧
  same (Stripe.step 18 7 79 law v7) v8 = true ∧
  same (Stripe.step 18 7 79 law v8) v9 = true ∧
  same (Stripe.step 18 7 79 law v9) v10 = true ∧
  same (Stripe.step 18 7 79 law v10) v11 = true ∧
  same (Stripe.step 18 7 79 law v11) v12 = true
theorem hFine0Q18 : Fine0Q18 :=
  ⟨Pair54.Stripe.Q18.Fine0.initOK, Pair54.Stripe.Q18.Fine0.m1, Pair54.Stripe.Q18.Fine0.m2, Pair54.Stripe.Q18.Fine0.m3, Pair54.Stripe.Q18.Fine0.m4, Pair54.Stripe.Q18.Fine0.m5, Pair54.Stripe.Q18.Fine0.m6, Pair54.Stripe.Q18.Fine0.m7, Pair54.Stripe.Q18.Fine0.m8, Pair54.Stripe.Q18.Fine0.m9, Pair54.Stripe.Q18.Fine0.m10, Pair54.Stripe.Q18.Fine0.m11, Pair54.Stripe.Q18.Fine0.m12⟩
open Pair54.Stripe.Q18.Fork0 in
def Fork0Q18 : Prop :=
  same (cells 18 5 fun a b _ => atH base a b 0) v0 = true ∧
  same (Stripe.step 18 5 28 law v0) v1 = true ∧
  same (Stripe.step 18 5 28 law v1) v2 = true ∧
  same (Stripe.step 18 5 28 law v2) v3 = true ∧
  same (Stripe.step 18 5 28 law v3) v4 = true ∧
  same (Stripe.step 18 5 28 law v4) v5 = true ∧
  same (Stripe.step 18 5 28 law v5) v6 = true ∧
  same (Stripe.step 18 5 28 law v6) v7 = true ∧
  same (Stripe.step 18 5 28 law v7) v8 = true ∧
  same (Stripe.step 18 5 28 law v8) v9 = true ∧
  same (Stripe.step 18 5 28 law v9) v10 = true ∧
  same (Stripe.step 18 5 28 law v10) v11 = true
theorem hFork0Q18 : Fork0Q18 :=
  ⟨Pair54.Stripe.Q18.Fork0.initOK, Pair54.Stripe.Q18.Fork0.m1, Pair54.Stripe.Q18.Fork0.m2, Pair54.Stripe.Q18.Fork0.m3, Pair54.Stripe.Q18.Fork0.m4, Pair54.Stripe.Q18.Fork0.m5, Pair54.Stripe.Q18.Fork0.m6, Pair54.Stripe.Q18.Fork0.m7, Pair54.Stripe.Q18.Fork0.m8, Pair54.Stripe.Q18.Fork0.m9, Pair54.Stripe.Q18.Fork0.m10, Pair54.Stripe.Q18.Fork0.m11⟩
open Pair54.Stripe.Q18.Fork2 in
def Fork2Q18 : Prop :=
  same (cells 18 5 fun a b _ => atH base a b 0) v0 = true ∧
  same (Stripe.step 18 5 28 law v0) v1 = true ∧
  same (Stripe.step 18 5 28 law v1) v2 = true ∧
  same (Stripe.step 18 5 28 law v2) v3 = true ∧
  same (Stripe.step 18 5 28 law v3) v4 = true ∧
  same (Stripe.step 18 5 28 law v4) v5 = true ∧
  same (Stripe.step 18 5 28 law v5) v6 = true ∧
  same (Stripe.step 18 5 28 law v6) v7 = true ∧
  same (Stripe.step 18 5 28 law v7) v8 = true ∧
  same (Stripe.step 18 5 28 law v8) v9 = true ∧
  same (Stripe.step 18 5 28 law v9) v10 = true ∧
  same (Stripe.step 18 5 28 law v10) v11 = true
theorem hFork2Q18 : Fork2Q18 :=
  ⟨Pair54.Stripe.Q18.Fork2.initOK, Pair54.Stripe.Q18.Fork2.m1, Pair54.Stripe.Q18.Fork2.m2, Pair54.Stripe.Q18.Fork2.m3, Pair54.Stripe.Q18.Fork2.m4, Pair54.Stripe.Q18.Fork2.m5, Pair54.Stripe.Q18.Fork2.m6, Pair54.Stripe.Q18.Fork2.m7, Pair54.Stripe.Q18.Fork2.m8, Pair54.Stripe.Q18.Fork2.m9, Pair54.Stripe.Q18.Fork2.m10, Pair54.Stripe.Q18.Fork2.m11⟩
open Pair54.Stripe.Q18 in
def Route2Q18 : Prop :=
  verifyFine Fine2.val2 2 (source7 2 18).bins = true ∧
  verifyFine Fine0.val2 0 (source7 2 18).bins = true ∧
  verifyFine Fine1.val2 1 (source7 2 18).bins = true ∧
  verifyFork Fork0.val2 Fork2.val2 [0,1,2,3,4,2,5,6,1,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25] (source7 2 18).fork = true ∧
  equalCells R2U64bill (source7 2 18).next2 = true ∧
  equalCells R3U64bill (source7 2 18).next3 = true
theorem hRoute2Q18 : Route2Q18 :=
  ⟨Pair54.Stripe.Q18.point22, Pair54.Stripe.Q18.point20, Pair54.Stripe.Q18.point21, Pair54.Stripe.Q18.fork2, Pair54.Stripe.Q18.R2U64loss, Pair54.Stripe.Q18.R3U64loss⟩
open Pair54.Stripe.Q18 in
def Route1Q18 : Prop :=
  verifyFine Fine2.val1 2 (source7 1 18).bins = true ∧
  verifyFine Fine0.val1 0 (source7 1 18).bins = true ∧
  verifyFine Fine1.val1 1 (source7 1 18).bins = true ∧
  verifyFork Fork0.val1 Fork2.val1 [0,1,2,2,3,4,1,5,6,7,8,0,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24] (source7 1 18).fork = true ∧
  equalCells R2U32bill (source7 1 18).next2 = true ∧
  equalCells R3U32bill (source7 1 18).next3 = true
theorem hRoute1Q18 : Route1Q18 :=
  ⟨Pair54.Stripe.Q18.point12, Pair54.Stripe.Q18.point10, Pair54.Stripe.Q18.point11, Pair54.Stripe.Q18.fork1, Pair54.Stripe.Q18.R2U32loss, Pair54.Stripe.Q18.R3U32loss⟩
open Pair54.Stripe.Q18 in
def Route0Q18 : Prop :=
  verifyFine Fine2.val0 2 (source7 0 18).bins = true ∧
  verifyFine Fine0.val0 0 (source7 0 18).bins = true ∧
  verifyFine Fine1.val0 1 (source7 0 18).bins = true ∧
  verifyFork Fork0.val0 Fork2.val0 [0,1,2,3,1,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26] (source7 0 18).fork = true ∧
  equalCells R2U16bill (source7 0 18).next2 = true ∧
  equalCells R3U16bill (source7 0 18).next3 = true
theorem hRoute0Q18 : Route0Q18 :=
  ⟨Pair54.Stripe.Q18.point02, Pair54.Stripe.Q18.point00, Pair54.Stripe.Q18.point01, Pair54.Stripe.Q18.fork0, Pair54.Stripe.Q18.R2U16loss, Pair54.Stripe.Q18.R3U16loss⟩
def EighteenEvidence : Prop :=
  termCut 15 PDW.A91R15.S12 = true ∧
  Middle15 ∧
  Dominates15 ∧
  Raw15 ∧
  Fine2Q15 ∧
  Fine1Q15 ∧
  Fine0Q15 ∧
  Fork0Q15 ∧
  Fork2Q15 ∧
  Route2Q15 ∧
  Route1Q15 ∧
  Route0Q15 ∧
  termCut 16 PDW.A91R16.S12 = true ∧
  Middle16 ∧
  Dominates16 ∧
  Raw16 ∧
  Fine2Q16 ∧
  Fine1Q16 ∧
  Fine0Q16 ∧
  Fork0Q16 ∧
  Fork2Q16 ∧
  Route2Q16 ∧
  Route1Q16 ∧
  Route0Q16 ∧
  termCut 17 PDW.A91R17.S12 = true ∧
  Middle17 ∧
  Dominates17 ∧
  Raw17 ∧
  Fine2Q17 ∧
  Fine1Q17 ∧
  Fine0Q17 ∧
  Fork0Q17 ∧
  Fork2Q17 ∧
  Route2Q17 ∧
  Route1Q17 ∧
  Route0Q17 ∧
  termCut 18 PDW.A91R18.S12 = true ∧
  Middle18 ∧
  Dominates18 ∧
  Raw18 ∧
  Fine2Q18 ∧
  Fine1Q18 ∧
  Fine0Q18 ∧
  Fork0Q18 ∧
  Fork2Q18 ∧
  Route2Q18 ∧
  Route1Q18 ∧
  Route0Q18
theorem hEighteenEvidence : EighteenEvidence :=
  ⟨edgeCut15, hMiddle15, hDominates15, hRaw15, hFine2Q15, hFine1Q15, hFine0Q15, hFork0Q15, hFork2Q15, hRoute2Q15, hRoute1Q15, hRoute0Q15, edgeCut16, hMiddle16, hDominates16, hRaw16, hFine2Q16, hFine1Q16, hFine0Q16, hFork0Q16, hFork2Q16, hRoute2Q16, hRoute1Q16, hRoute0Q16, edgeCut17, hMiddle17, hDominates17, hRaw17, hFine2Q17, hFine1Q17, hFine0Q17, hFork0Q17, hFork2Q17, hRoute2Q17, hRoute1Q17, hRoute0Q17, edgeCut18, hMiddle18, hDominates18, hRaw18, hFine2Q18, hFine1Q18, hFine0Q18, hFork0Q18, hFork2Q18, hRoute2Q18, hRoute1Q18, hRoute0Q18⟩
theorem windowEighteen : EighteenEvidence ∧ ThirteenEvidence ∧ TenEvidence ∧ LowEvidence ∧ Evidence5 ∧ Unchanged7 :=
  ⟨hEighteenEvidence, hThirteenEvidence, hTenEvidence, hLowEvidence, hEvidence5, hUnchanged7⟩
end Pair54.Window
