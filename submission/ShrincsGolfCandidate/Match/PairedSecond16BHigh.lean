import ShrincsGolfCandidate.Match.PairedProposal
set_option debug.skipKernelTC true

-- 2026-12-18, Kasimir. Check second-column table entries
-- independently of the visitor load.
namespace Pair54.Row.Live.ScoredOpening.Collect.Band.Proposal
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 96000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 100000

theorem joinScan3 (f : ℕ → Bool)
    (h0 : High.Cache.scan 2 (fun d => f (0+d)) = true)
    (h2 : High.Cache.scan 1 (fun d => f (2+d)) = true)
    : High.Cache.scan 3 f = true := by
  change ((true && f 0) && f 1) = true at h0
  change (true && f 2) = true at h2
  change (((true && f 0) && f 1) && f 2) = true
  simp only [Bool.and_eq_true, true_and] at *
  tauto

theorem joinScan4 (f : ℕ → Bool)
    (h0 : High.Cache.scan 2 (fun d => f (0+d)) = true)
    (h2 : High.Cache.scan 2 (fun d => f (2+d)) = true)
    : High.Cache.scan 4 f = true := by
  change ((true && f 0) && f 1) = true at h0
  change ((true && f 2) && f 3) = true at h2
  change ((((true && f 0) && f 1) && f 2) && f 3) = true
  simp only [Bool.and_eq_true, true_and] at *
  tauto

theorem joinScan5 (f : ℕ → Bool)
    (h0 : High.Cache.scan 2 (fun d => f (0+d)) = true)
    (h2 : High.Cache.scan 2 (fun d => f (2+d)) = true)
    (h4 : High.Cache.scan 1 (fun d => f (4+d)) = true)
    : High.Cache.scan 5 f = true := by
  change ((true && f 0) && f 1) = true at h0
  change ((true && f 2) && f 3) = true at h2
  change (true && f 4) = true at h4
  change (((((true && f 0) && f 1) && f 2) && f 3) && f 4) = true
  simp only [Bool.and_eq_true, true_and] at *
  tauto

theorem joinScan6 (f : ℕ → Bool)
    (h0 : High.Cache.scan 2 (fun d => f (0+d)) = true)
    (h2 : High.Cache.scan 2 (fun d => f (2+d)) = true)
    (h4 : High.Cache.scan 2 (fun d => f (4+d)) = true)
    : High.Cache.scan 6 f = true := by
  change ((true && f 0) && f 1) = true at h0
  change ((true && f 2) && f 3) = true at h2
  change ((true && f 4) && f 5) = true at h4
  change ((((((true && f 0) && f 1) && f 2) && f 3) && f 4) && f 5) = true
  simp only [Bool.and_eq_true, true_and] at *
  tauto

theorem joinRows6 (f : ℕ → ℕ → Bool)
    (h0 : High.Cache.scan 6 (f 0) = true)
    (h1 : High.Cache.scan 5 (f 1) = true)
    (h2 : High.Cache.scan 4 (f 2) = true)
    (h3 : High.Cache.scan 3 (f 3) = true)
    (h4 : High.Cache.scan 2 (f 4) = true)
    (h5 : High.Cache.scan 1 (f 5) = true)
    : High.Cache.scan 6 (fun p => High.Cache.scan (6-p) (f p)) = true := by
  change ((((((true && High.Cache.scan 6 (f 0)) && High.Cache.scan 5 (f 1)) && High.Cache.scan 4 (f 2)) && High.Cache.scan 3 (f 3)) && High.Cache.scan 2 (f 4)) && High.Cache.scan 1 (f 5)) = true
  rw [h0,h1,h2,h3,h4,h5]
  rfl

def b16_150Cell (p d : ℕ) :=
  Nat.beq (proposedB 16 1 5 0 (p+1) d) (quickMix 16 1 5 0 (p+1) d)

theorem b16_150At0_0 :
    High.Cache.scan 2 (fun d => b16_150Cell 0 (0+d)) = true := by decide +kernel

theorem b16_150At0_2 :
    High.Cache.scan 2 (fun d => b16_150Cell 0 (2+d)) = true := by decide +kernel

theorem b16_150At0_4 :
    High.Cache.scan 2 (fun d => b16_150Cell 0 (4+d)) = true := by decide +kernel

theorem b16_150P0 : High.Cache.scan 6 (b16_150Cell 0) = true :=
  joinScan6 (b16_150Cell 0) b16_150At0_0 b16_150At0_2 b16_150At0_4

theorem b16_150At1_0 :
    High.Cache.scan 2 (fun d => b16_150Cell 1 (0+d)) = true := by decide +kernel

theorem b16_150At1_2 :
    High.Cache.scan 2 (fun d => b16_150Cell 1 (2+d)) = true := by decide +kernel

theorem b16_150At1_4 :
    High.Cache.scan 1 (fun d => b16_150Cell 1 (4+d)) = true := by decide +kernel

theorem b16_150P1 : High.Cache.scan 5 (b16_150Cell 1) = true :=
  joinScan5 (b16_150Cell 1) b16_150At1_0 b16_150At1_2 b16_150At1_4

theorem b16_150At2_0 :
    High.Cache.scan 2 (fun d => b16_150Cell 2 (0+d)) = true := by decide +kernel

theorem b16_150At2_2 :
    High.Cache.scan 2 (fun d => b16_150Cell 2 (2+d)) = true := by decide +kernel

theorem b16_150P2 : High.Cache.scan 4 (b16_150Cell 2) = true :=
  joinScan4 (b16_150Cell 2) b16_150At2_0 b16_150At2_2

theorem b16_150At3_0 :
    High.Cache.scan 2 (fun d => b16_150Cell 3 (0+d)) = true := by decide +kernel

theorem b16_150At3_2 :
    High.Cache.scan 1 (fun d => b16_150Cell 3 (2+d)) = true := by decide +kernel

theorem b16_150P3 : High.Cache.scan 3 (b16_150Cell 3) = true :=
  joinScan3 (b16_150Cell 3) b16_150At3_0 b16_150At3_2

theorem b16_150P4 : High.Cache.scan 2 (b16_150Cell 4) = true := by decide +kernel

theorem b16_150P5 : High.Cache.scan 1 (b16_150Cell 5) = true := by decide +kernel

theorem b16_150 : checkB 16 1 5 0 = true :=
  joinRows6 b16_150Cell b16_150P0 b16_150P1 b16_150P2 b16_150P3 b16_150P4 b16_150P5

def b16_222Cell (p d : ℕ) :=
  Nat.beq (proposedB 16 2 2 2 (p+1) d) (quickMix 16 2 2 2 (p+1) d)

theorem b16_222At0_0 :
    High.Cache.scan 2 (fun d => b16_222Cell 0 (0+d)) = true := by decide +kernel

theorem b16_222At0_2 :
    High.Cache.scan 2 (fun d => b16_222Cell 0 (2+d)) = true := by decide +kernel

theorem b16_222At0_4 :
    High.Cache.scan 2 (fun d => b16_222Cell 0 (4+d)) = true := by decide +kernel

theorem b16_222P0 : High.Cache.scan 6 (b16_222Cell 0) = true :=
  joinScan6 (b16_222Cell 0) b16_222At0_0 b16_222At0_2 b16_222At0_4

theorem b16_222At1_0 :
    High.Cache.scan 2 (fun d => b16_222Cell 1 (0+d)) = true := by decide +kernel

theorem b16_222At1_2 :
    High.Cache.scan 2 (fun d => b16_222Cell 1 (2+d)) = true := by decide +kernel

theorem b16_222At1_4 :
    High.Cache.scan 1 (fun d => b16_222Cell 1 (4+d)) = true := by decide +kernel

theorem b16_222P1 : High.Cache.scan 5 (b16_222Cell 1) = true :=
  joinScan5 (b16_222Cell 1) b16_222At1_0 b16_222At1_2 b16_222At1_4

theorem b16_222At2_0 :
    High.Cache.scan 2 (fun d => b16_222Cell 2 (0+d)) = true := by decide +kernel

theorem b16_222At2_2 :
    High.Cache.scan 2 (fun d => b16_222Cell 2 (2+d)) = true := by decide +kernel

theorem b16_222P2 : High.Cache.scan 4 (b16_222Cell 2) = true :=
  joinScan4 (b16_222Cell 2) b16_222At2_0 b16_222At2_2

theorem b16_222At3_0 :
    High.Cache.scan 2 (fun d => b16_222Cell 3 (0+d)) = true := by decide +kernel

theorem b16_222At3_2 :
    High.Cache.scan 1 (fun d => b16_222Cell 3 (2+d)) = true := by decide +kernel

theorem b16_222P3 : High.Cache.scan 3 (b16_222Cell 3) = true :=
  joinScan3 (b16_222Cell 3) b16_222At3_0 b16_222At3_2

theorem b16_222P4 : High.Cache.scan 2 (b16_222Cell 4) = true := by decide +kernel

theorem b16_222P5 : High.Cache.scan 1 (b16_222Cell 5) = true := by decide +kernel

theorem b16_222 : checkB 16 2 2 2 = true :=
  joinRows6 b16_222Cell b16_222P0 b16_222P1 b16_222P2 b16_222P3 b16_222P4 b16_222P5

def b16_231Cell (p d : ℕ) :=
  Nat.beq (proposedB 16 2 3 1 (p+1) d) (quickMix 16 2 3 1 (p+1) d)

theorem b16_231At0_0 :
    High.Cache.scan 2 (fun d => b16_231Cell 0 (0+d)) = true := by decide +kernel

theorem b16_231At0_2 :
    High.Cache.scan 2 (fun d => b16_231Cell 0 (2+d)) = true := by decide +kernel

theorem b16_231At0_4 :
    High.Cache.scan 2 (fun d => b16_231Cell 0 (4+d)) = true := by decide +kernel

theorem b16_231P0 : High.Cache.scan 6 (b16_231Cell 0) = true :=
  joinScan6 (b16_231Cell 0) b16_231At0_0 b16_231At0_2 b16_231At0_4

theorem b16_231At1_0 :
    High.Cache.scan 2 (fun d => b16_231Cell 1 (0+d)) = true := by decide +kernel

theorem b16_231At1_2 :
    High.Cache.scan 2 (fun d => b16_231Cell 1 (2+d)) = true := by decide +kernel

theorem b16_231At1_4 :
    High.Cache.scan 1 (fun d => b16_231Cell 1 (4+d)) = true := by decide +kernel

theorem b16_231P1 : High.Cache.scan 5 (b16_231Cell 1) = true :=
  joinScan5 (b16_231Cell 1) b16_231At1_0 b16_231At1_2 b16_231At1_4

theorem b16_231At2_0 :
    High.Cache.scan 2 (fun d => b16_231Cell 2 (0+d)) = true := by decide +kernel

theorem b16_231At2_2 :
    High.Cache.scan 2 (fun d => b16_231Cell 2 (2+d)) = true := by decide +kernel

theorem b16_231P2 : High.Cache.scan 4 (b16_231Cell 2) = true :=
  joinScan4 (b16_231Cell 2) b16_231At2_0 b16_231At2_2

theorem b16_231At3_0 :
    High.Cache.scan 2 (fun d => b16_231Cell 3 (0+d)) = true := by decide +kernel

theorem b16_231At3_2 :
    High.Cache.scan 1 (fun d => b16_231Cell 3 (2+d)) = true := by decide +kernel

theorem b16_231P3 : High.Cache.scan 3 (b16_231Cell 3) = true :=
  joinScan3 (b16_231Cell 3) b16_231At3_0 b16_231At3_2

theorem b16_231P4 : High.Cache.scan 2 (b16_231Cell 4) = true := by decide +kernel

theorem b16_231P5 : High.Cache.scan 1 (b16_231Cell 5) = true := by decide +kernel

theorem b16_231 : checkB 16 2 3 1 = true :=
  joinRows6 b16_231Cell b16_231P0 b16_231P1 b16_231P2 b16_231P3 b16_231P4 b16_231P5

def b16_240Cell (p d : ℕ) :=
  Nat.beq (proposedB 16 2 4 0 (p+1) d) (quickMix 16 2 4 0 (p+1) d)

theorem b16_240At0_0 :
    High.Cache.scan 2 (fun d => b16_240Cell 0 (0+d)) = true := by decide +kernel

theorem b16_240At0_2 :
    High.Cache.scan 2 (fun d => b16_240Cell 0 (2+d)) = true := by decide +kernel

theorem b16_240At0_4 :
    High.Cache.scan 2 (fun d => b16_240Cell 0 (4+d)) = true := by decide +kernel

theorem b16_240P0 : High.Cache.scan 6 (b16_240Cell 0) = true :=
  joinScan6 (b16_240Cell 0) b16_240At0_0 b16_240At0_2 b16_240At0_4

theorem b16_240At1_0 :
    High.Cache.scan 2 (fun d => b16_240Cell 1 (0+d)) = true := by decide +kernel

theorem b16_240At1_2 :
    High.Cache.scan 2 (fun d => b16_240Cell 1 (2+d)) = true := by decide +kernel

theorem b16_240At1_4 :
    High.Cache.scan 1 (fun d => b16_240Cell 1 (4+d)) = true := by decide +kernel

theorem b16_240P1 : High.Cache.scan 5 (b16_240Cell 1) = true :=
  joinScan5 (b16_240Cell 1) b16_240At1_0 b16_240At1_2 b16_240At1_4

theorem b16_240At2_0 :
    High.Cache.scan 2 (fun d => b16_240Cell 2 (0+d)) = true := by decide +kernel

theorem b16_240At2_2 :
    High.Cache.scan 2 (fun d => b16_240Cell 2 (2+d)) = true := by decide +kernel

theorem b16_240P2 : High.Cache.scan 4 (b16_240Cell 2) = true :=
  joinScan4 (b16_240Cell 2) b16_240At2_0 b16_240At2_2

theorem b16_240At3_0 :
    High.Cache.scan 2 (fun d => b16_240Cell 3 (0+d)) = true := by decide +kernel

theorem b16_240At3_2 :
    High.Cache.scan 1 (fun d => b16_240Cell 3 (2+d)) = true := by decide +kernel

theorem b16_240P3 : High.Cache.scan 3 (b16_240Cell 3) = true :=
  joinScan3 (b16_240Cell 3) b16_240At3_0 b16_240At3_2

theorem b16_240P4 : High.Cache.scan 2 (b16_240Cell 4) = true := by decide +kernel

theorem b16_240P5 : High.Cache.scan 1 (b16_240Cell 5) = true := by decide +kernel

theorem b16_240 : checkB 16 2 4 0 = true :=
  joinRows6 b16_240Cell b16_240P0 b16_240P1 b16_240P2 b16_240P3 b16_240P4 b16_240P5

end
end Pair54.Row.Live.ScoredOpening.Collect.Band.Proposal
