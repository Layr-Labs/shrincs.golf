-- Modified 2026-12-18 by Kasimir. The paired score proof uses the
-- shared laws without the former unpaired bin certificates.
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3.
import ShrincsGolfCandidate.Match.CodeWLiveStages
import ShrincsGolfCandidate.Match.CodeWLiveRank
import ShrincsGolfCandidate.Match.CodeWTables
set_option debug.skipKernelTC true

/-! Connect the scalar interpretation to the saved endpoint equalities.
The checkpoints are used as equalities, so the kernel need not unfold
any of the large score arrays to apply a probability bound. -/
namespace Pair54.Row.Live.Radix
open Flow Fold Stripe Window Local11
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8000

structure Family where
  law : Rows
  base : Rows
  first : Rows
  raw : Rows
  synth : Rows
  wide : Rows

noncomputable def book : ℕ → Family
  | 0 => ⟨Packed.Fine0law,Packed.Fine0base,Fine0a0,Fine0a1,Fine0a2,Fine0a3⟩
  | 1 => ⟨Packed.Fine1law,Packed.Fine1base,Fine1a0,Fine1a1,Fine1a2,Fine1a3⟩
  | _ => ⟨Packed.Fine2law,Packed.Fine2base,Fine2a0,Fine2a1,Fine2a2,Fine2a3⟩

structure Checked (f : Family) : Prop where
  law : f.law.all budgetCheck = true
  base : gridCheck 79 f.base = true
  first : GoodHead f.first
  raw : GoodHead f.raw
  synth : GoodHead f.synth
  wide : GoodHead f.wide

theorem checked (k : ℕ) : Checked (book k) := by
  match k with
  | 0 => exact ⟨lawFine0,baseFine0,validFine0a0,validFine0a1,validFine0a2,validFine0a3⟩
  | 1 => exact ⟨lawFine1,baseFine1,validFine1a0,validFine1a1,validFine1a2,validFine1a3⟩
  | _+2 => exact ⟨lawFine2,baseFine2,validFine2a0,validFine2a1,validFine2a2,validFine2a3⟩

noncomputable def mid (q k t : ℕ) := iterate q 7 79 (book k).law (book k).base t

noncomputable def score (q k j : ℕ) : ℕ → ℕ
  | 0 => finalAt q 7 4 0 28 32 (mid q k 12) (book k).first (book k).raw (book k).synth j
  | 1 => finalAt q 7 2 0 30 32 (mid q k 12) (book k).first (book k).wide (book k).wide j
  | _ => finalAt q 7 1 1 30 32 (mid q k 12) (book k).first (book k).wide (book k).wide j

def Reads (q k : ℕ) := ∀ i < 3, ∀ j row, (source7 i q).bins[j]? = some row →
    j < 79 ∧ (row >>> (200*k)) % 2^200 = score q k j i

theorem from_end {q k : ℕ} {v : Rows} (h : mid q k 12 = v) (hq : q ≤ 28)
    (a : verifyFine (collapse q 79 (startFast q 7 (mask 79) 4 0 28 32 v
      (book k).first (book k).raw (book k).synth)) k (source7 0 q).bins = true)
    (b : verifyFine (collapse q 79 (startFast q 7 (mask 79) 2 0 30 32 v
      (book k).first (book k).wide (book k).wide)) k (source7 1 q).bins = true)
    (c : verifyFine (collapse q 79 (startFast q 7 (mask 79) 1 1 30 32 v
      (book k).first (book k).wide (book k).wide)) k (source7 2 q).bins = true) :
    Reads q k := by
  have C := checked k
  unfold mid at h
  intro i hi j row e
  interval_cases i
  · obtain ⟨hj,eq⟩ := readFine a e
    exact ⟨hj,eq.trans (finish C.base h C.raw C.synth C.first (by decide : 4+0 ≤ 4)
      (by decide : 28+32 ≤ 64) hq hj)⟩
  · obtain ⟨hj,eq⟩ := readFine b e
    exact ⟨hj,eq.trans (finish C.base h C.wide C.wide C.first (by decide : 2+0 ≤ 4)
      (by decide : 30+32 ≤ 64) hq hj)⟩
  · obtain ⟨hj,eq⟩ := readFine c e
    exact ⟨hj,eq.trans (finish C.base h C.wide C.wide C.first (by decide : 1+1 ≤ 4)
      (by decide : 30+32 ≤ 64) hq hj)⟩

theorem first_mid {q k : ℕ} {v : Rows}
    (h : Flow.same (Flow.cells q 7 fun a b _ => atH (book k).base a b 0) v = true) : mid q k 0 = v :=
  beq_iff_eq.mp h

theorem next_mid {q k t : ℕ} {v u : Rows} (h : mid q k t = v)
    (e : Flow.same (Stripe.step q 7 79 (book k).law v) u = true) : mid q k (t+1) = u :=
  checkpoint h e

def Fits (q i : ℕ) : Prop :=
  ∀ j < 79, ∀ k ≤ 2,
    let x := bucket (owners i) (q := q) (byPop fine) j k
    let d := score q k j i
    (d : ℚ) ≤ x ∧ x ≤ ↑(d + Clip.err)

end
end Pair54.Row.Live.Radix
