-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Clip.Refund.PeakFastEngine

set_option autoImplicit false
set_option maxRecDepth 55000
set_option maxHeartbeats 0
set_option exponentiation.threshold 8192
set_option Elab.async false

noncomputable section
namespace A156.ClipClosed.Refunds.Duplex.Counters.PeakFast07
open PeakFast

noncomputable def L12 : Nat := snapshotNat% (computeLayer12 7)
theorem ok12 : (computeLayer12 7 == L12) = true := by decide +kernel
noncomputable def L11 : Nat := (computeLayer4 7 11 L12)
theorem ok11 : (computeLayer4 7 11 L12 == L11) = true := by exact beq_iff_eq.mpr (rfl : L11 = L11)
noncomputable def L10 : Nat := (computeLayer4 7 10 L11)
theorem ok10 : (computeLayer4 7 10 L11 == L10) = true := by exact beq_iff_eq.mpr (rfl : L10 = L10)
noncomputable def L9 : Nat := (computeLayer4 7 9 L10)
theorem ok9 : (computeLayer4 7 9 L10 == L9) = true := by exact beq_iff_eq.mpr (rfl : L9 = L9)
noncomputable def L8 : Nat := (computeLayer4 7 8 L9)
theorem ok8 : (computeLayer4 7 8 L9 == L8) = true := by exact beq_iff_eq.mpr (rfl : L8 = L8)
noncomputable def L7 : Nat := (computeLayer4 7 7 L8)
theorem ok7 : (computeLayer4 7 7 L8 == L7) = true := by exact beq_iff_eq.mpr (rfl : L7 = L7)
noncomputable def L6 : Nat := (computeLayer4 7 6 L7)
theorem ok6 : (computeLayer4 7 6 L7 == L6) = true := by exact beq_iff_eq.mpr (rfl : L6 = L6)
noncomputable def L5 : Nat := (computeLayer4 7 5 L6)
theorem ok5 : (computeLayer4 7 5 L6 == L5) = true := by exact beq_iff_eq.mpr (rfl : L5 = L5)
noncomputable def L4 : Nat := snapshotNat% (computeLayer4 7 4 L5)
theorem ok4 : (computeLayer4 7 4 L5 == L4) = true := by decide +kernel

theorem link4 {u : Nat} (hu : u = 16 ∨ u = 32) :
    Agree 4 (decodeLayer4 7 4 L4) (run 7 (V 7) (T 7) (secondTable u) 9) :=
  (step4_sound (by decide) (by decide) (by decide) (by decide) hu (step4_sound (by decide) (by decide) (by decide) (by decide) hu (step4_sound (by decide) (by decide) (by decide) (by decide) hu (step4_sound (by decide) (by decide) (by decide) (by decide) hu (step4_sound (by decide) (by decide) (by decide) (by decide) hu (step4_sound (by decide) (by decide) (by decide) (by decide) hu (step4_sound (by decide) (by decide) (by decide) (by decide) hu (step4_sound (by decide) (by decide) (by decide) (by decide) hu (step12_sound (by decide) (by decide) hu ok12) ok11) ok10) ok9) ok8) ok7) ok6) ok5) ok4)

noncomputable def L3_16 : Nat := (computeLayer3All 7 16 L4)
theorem ok3_16 : (computeLayer3All 7 16 L4 == L3_16) = true := beq_iff_eq.mpr (rfl : L3_16 = L3_16)
noncomputable def L2_16 : Nat := (computeLayer2All 7 16 L3_16)
theorem ok2_16 : (computeLayer2All 7 16 L3_16 == L2_16) = true := beq_iff_eq.mpr (rfl : L2_16 = L2_16)
noncomputable def L1_16 : Nat := (computeLayer1All 7 16 L2_16)
theorem ok1_16 : (computeLayer1All 7 16 L2_16 == L1_16) = true := beq_iff_eq.mpr (rfl : L1_16 = L1_16)
noncomputable def row16 : Nat := snapshotNat% (computeTop0All 7 16 L1_16)
theorem ok0_16 : (computeTop0All 7 16 L1_16 == row16) = true := by decide +kernel

theorem exact16 : Top 7 16 row16 :=
  step0_sound (by decide) (by decide) (Or.inl rfl)
    (step1_sound (by decide) (by decide) (Or.inl rfl)
      (step2_sound (by decide) (by decide) (Or.inl rfl)
        (step3_sound (by decide) (by decide) (Or.inl rfl)
          (link4 (Or.inl rfl)) ok3_16) ok2_16) ok1_16) ok0_16

noncomputable def L3_32 : Nat := (computeLayer3All 7 32 L4)
theorem ok3_32 : (computeLayer3All 7 32 L4 == L3_32) = true := beq_iff_eq.mpr (rfl : L3_32 = L3_32)
noncomputable def L2_32 : Nat := (computeLayer2All 7 32 L3_32)
theorem ok2_32 : (computeLayer2All 7 32 L3_32 == L2_32) = true := beq_iff_eq.mpr (rfl : L2_32 = L2_32)
noncomputable def L1_32 : Nat := (computeLayer1All 7 32 L2_32)
theorem ok1_32 : (computeLayer1All 7 32 L2_32 == L1_32) = true := beq_iff_eq.mpr (rfl : L1_32 = L1_32)
noncomputable def row32 : Nat := snapshotNat% (computeTop0All 7 32 L1_32)
theorem ok0_32 : (computeTop0All 7 32 L1_32 == row32) = true := by decide +kernel

theorem exact32 : Top 7 32 row32 :=
  step0_sound (by decide) (by decide) (Or.inr rfl)
    (step1_sound (by decide) (by decide) (Or.inr rfl)
      (step2_sound (by decide) (by decide) (Or.inr rfl)
        (step3_sound (by decide) (by decide) (Or.inr rfl)
          (link4 (Or.inr rfl)) ok3_32) ok2_32) ok1_32) ok0_32

end A156.ClipClosed.Refunds.Duplex.Counters.PeakFast07
