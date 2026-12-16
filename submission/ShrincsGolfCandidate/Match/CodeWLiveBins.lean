-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.Match.CodeWLiveStages
import ShrincsGolfCandidate.Match.CodeWLiveRank
import ShrincsGolfCandidate.Match.CodeWTables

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

/- Use only the saved transition and endpoint proofs. -/
open Lean in
local macro "readRows " q:num k:num : term => do
  let root := (`Pair54.Stripe) ++ Name.mkSimple s!"Q{q.getNat}"
  let v := root ++ Name.mkSimple s!"Fine{k.getNat}"
  let name := fun i => mkIdent (v ++ Name.mkSimple i)
  let point := fun i : Nat => mkIdent (root ++ Name.mkSimple s!"point{i}{k.getNat}")
  let mut h ← `(first_mid (k := $k) (q := $q) $(name "initOK"))
  for i in [1:13] do
    h ← `(next_mid $h $(name s!"m{i}"))
  `(from_end (v := $(name "v12")) $h (by decide) $(point 0) $(point 1) $(point 2))

def Three (q : ℕ) := Reads q 0 ∧ Reads q 1 ∧ Reads q 2
theorem atLoad2 : Three 2 := ⟨readRows 2 0,readRows 2 1,readRows 2 2⟩
theorem atLoad3 : Three 3 := ⟨readRows 3 0,readRows 3 1,readRows 3 2⟩
theorem atLoad4 : Three 4 := ⟨readRows 4 0,readRows 4 1,readRows 4 2⟩
theorem atLoad5 : Three 5 := ⟨readRows 5 0,readRows 5 1,readRows 5 2⟩
theorem atLoad6 : Three 6 := ⟨readRows 6 0,readRows 6 1,readRows 6 2⟩
theorem atLoad7 : Three 7 := ⟨readRows 7 0,readRows 7 1,readRows 7 2⟩
theorem atLoad8 : Three 8 := ⟨readRows 8 0,readRows 8 1,readRows 8 2⟩
theorem atLoad9 : Three 9 := ⟨readRows 9 0,readRows 9 1,readRows 9 2⟩
theorem atLoad10 : Three 10 := ⟨readRows 10 0,readRows 10 1,readRows 10 2⟩
theorem atLoad11 : Three 11 := ⟨readRows 11 0,readRows 11 1,readRows 11 2⟩
theorem atLoad12 : Three 12 := ⟨readRows 12 0,readRows 12 1,readRows 12 2⟩
theorem atLoad13 : Three 13 := ⟨readRows 13 0,readRows 13 1,readRows 13 2⟩
theorem atLoad14 : Three 14 := ⟨readRows 14 0,readRows 14 1,readRows 14 2⟩
theorem atLoad15 : Three 15 := ⟨readRows 15 0,readRows 15 1,readRows 15 2⟩
theorem atLoad16 : Three 16 := ⟨readRows 16 0,readRows 16 1,readRows 16 2⟩
theorem atLoad17 : Three 17 := ⟨readRows 17 0,readRows 17 1,readRows 17 2⟩
theorem atLoad18 : Three 18 := ⟨readRows 18 0,readRows 18 1,readRows 18 2⟩
theorem atLoad19 : Three 19 := ⟨readRows 19 0,readRows 19 1,readRows 19 2⟩
theorem atLoad20 : Three 20 := ⟨readRows 20 0,readRows 20 1,readRows 20 2⟩
theorem atLoad21 : Three 21 := ⟨readRows 21 0,readRows 21 1,readRows 21 2⟩
theorem atLoad22 : Three 22 := ⟨readRows 22 0,readRows 22 1,readRows 22 2⟩
theorem atLoad23 : Three 23 := ⟨readRows 23 0,readRows 23 1,readRows 23 2⟩
theorem atLoad24 : Three 24 := ⟨readRows 24 0,readRows 24 1,readRows 24 2⟩
theorem atLoad25 : Three 25 := ⟨readRows 25 0,readRows 25 1,readRows 25 2⟩
theorem atLoad26 : Three 26 := ⟨readRows 26 0,readRows 26 1,readRows 26 2⟩
theorem atLoad27 : Three 27 := ⟨readRows 27 0,readRows 27 1,readRows 27 2⟩
theorem atLoad28 : Three 28 := ⟨readRows 28 0,readRows 28 1,readRows 28 2⟩

theorem all_rows {q : ℕ} (a : 2 ≤ q) (b : q ≤ 28) : Three q := by
  interval_cases q
  exacts [atLoad2, atLoad3, atLoad4, atLoad5, atLoad6, atLoad7, atLoad8, atLoad9, atLoad10,
    atLoad11, atLoad12, atLoad13, atLoad14, atLoad15, atLoad16, atLoad17, atLoad18, atLoad19,
    atLoad20, atLoad21, atLoad22, atLoad23, atLoad24, atLoad25, atLoad26, atLoad27, atLoad28]

def Fits (q i : ℕ) : Prop :=
  ∀ j < 79, ∀ k ≤ 2,
    let x := bucket (owners i) (q := q) (byPop fine) j k
    let d := score q k j i
    (d : ℚ) ≤ x ∧ x ≤ ↑(d + Clip.err)

theorem bins_of_rows {i q : ℕ} (hi : i < 3) (r : Three q) (h : Fits q i) :
    Marginal.Bins (coverage (U := owners i) (q := q)) ((source7 i q).bins.filter active17)
      (Marginal.uniform _) := by
  apply Live.bins (PWK.owner_route hi) (byPop fine)
  intro j row e _ k hk
  have a : Reads q k := by
    interval_cases k
    exacts [r.1,r.2.1,r.2.2]
  obtain ⟨hj,eq⟩ := a i hi j row e
  dsimp only
  rw [eq]
  exact h j hj k hk

theorem active_bins {i q : ℕ} (hi : i < 3) (lo : 2 ≤ q) (up : q ≤ 28) (h : Fits q i) :
    Marginal.Bins (coverage (U := owners i) (q := q)) ((source7 i q).bins.filter active17)
      (Marginal.uniform _) :=
  bins_of_rows hi (all_rows lo up) h

/-- All indices and archived bin fields are discharged here. The remaining
score premise compares the single scalar recurrence to the exact law. -/
theorem live_of_bounds
    (mom : ∀ i < 3, ∀ q, 2 ≤ q → q ≤ 28 →
      marginal (owners i) q 1 ≤ Loss.units 200 (source7 i q).mean ∧
      marginal (owners i) q 2 ≤ Loss.units 232 (source7 i q).sec)
    (fine_ok : ∀ i < 3, ∀ q, 2 ≤ q → q ≤ 28 → Fits q i)
    (loss : ∀ i < 3, ∀ q, 2 ≤ q → q ≤ 28 →
      Counts (source7 i q).fork (forkShare : Cost (owners i) q) ∧
      Counts (source7 i q).next2 (earlyShare : Cost (owners i) q) ∧
      Counts (source7 i q).next3 (lateShare : Cost (owners i) q)) : LiveMarginals := by
  intro i hi q a b
  obtain ⟨m,v⟩ := mom i hi q a b
  exact ⟨m,v,active_bins hi a b (fine_ok i hi q a b),loss i hi q a b⟩

end
end Pair54.Row.Live.Radix
