-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Clip.Mean.SwarRoot21

set_option autoImplicit false
set_option exponentiation.threshold 1024
set_option maxHeartbeats 6400000
set_option maxRecDepth 8000

namespace A156.ClipClosed.Swar

open A156.C4 (Owner)
open A156.G2.ClipBridge.Pop
open A156.G2.ClipBridge.Pop.Ledger
open A156.G2.ClipBridge.Pop.RateTable (Rate atDay raw)
open A156.G2.ClipBridge.Pop.WordCarry (Carry)
open A156.G2.ClipBridge.Pop.WordStates (times history applicable pending)
open A156.G2.ClipBridge.Pop.RatioCost (coefficient)
open A156.G2.ClipBridge.Pop.ForwardBound (select)
open A156.G2.ClipBridge.Pop.ScalarDay (key)
open A156.ClipClosed.BestTables

noncomputable section

attribute [local irreducible]
  withPair forceNat forceLane5 forceBoard2Row forceBoard2 forceCol6 forceCols1 forceCoeffTab
  mkCoeffTab swarBoard37 swarBoard2 swarBoard1Cols swarBoard1Finish swarBoard1 swarWord0 swarRoot swarRoot21 swarRoot32

/-! ## 8. Full 38-Day Certificate Runner & All-3-Owners Row Verifier (`checkRowSwar`) -/

def swarStepWord (q t : Nat) (ct0 ct1 ct2 : CoeffTab) (wNext : Lane5) : Lane5 × Bool :=
  withPair (swarBoard2 q (3 * t + 2) ct2 wNext) fun b2 ok2 =>
  if !ok2 then (wNext, false)
  else
    withPair (swarBoard1 q (3 * t + 1) ct1 b2) fun b1 ok1 =>
    if !ok1 then (wNext, false)
    else swarWord0 q (3 * t) ct0 b1

private def zeroCols1 : Cols1 :=
  let z : Col6 := ⟨0, 0, 0, 0, 0, 0⟩
  ⟨z, z, z, z, z, z, z, z⟩

private def zeroLane5 : Lane5 := ⟨0, 0, 0, 0, 0⟩

attribute [local irreducible] zeroCols1 zeroLane5

/-- Run days 37 down to word 4, plus shared day 11 (`b2_11`) and day 10 columns (`cols10`). -/
def runLateAndPrefix (q : Nat) : Cols1 × Bool :=
  forceCoeffTab (mkCoeffTab (raw 1 1) q true) fun ctL =>
  if !ctL.ok then (zeroCols1, false)
  else
    withPair (swarBoard37 q ctL) fun b37 ok37 =>
    if !ok37 then (zeroCols1, false)
    else
      withPair (swarWord0 q 36 ctL b37) fun w12 ok12 =>
      if !ok12 then (zeroCols1, false)
      else
        withPair (swarStepWord q 11 ctL ctL ctL w12) fun w11 ok11 =>
        if !ok11 then (zeroCols1, false)
        else
          withPair (swarStepWord q 10 ctL ctL ctL w11) fun w10 ok10 =>
          if !ok10 then (zeroCols1, false)
          else
            withPair (swarStepWord q 9 ctL ctL ctL w10) fun w9 ok9 =>
            if !ok9 then (zeroCols1, false)
            else
              withPair (swarStepWord q 8 ctL ctL ctL w9) fun w8 ok8 =>
              if !ok8 then (zeroCols1, false)
              else
                withPair (swarStepWord q 7 ctL ctL ctL w8) fun w7 ok7 =>
                if !ok7 then (zeroCols1, false)
                else
                  withPair (swarStepWord q 6 ctL ctL ctL w7) fun w6 ok6 =>
                  if !ok6 then (zeroCols1, false)
                  else
                    withPair (swarStepWord q 5 ctL ctL ctL w6) fun w5 ok5 =>
                    if !ok5 then (zeroCols1, false)
                    else
                      withPair (swarStepWord q 4 ctL ctL ctL w5) fun w4 ok4 =>
                      if !ok4 then (zeroCols1, false)
                      else
                        withPair (swarBoard2 q 11 ctL w4) fun b2_11 ok11b =>
                        if !ok11b then (zeroCols1, false)
                        else
                          forceCols1 (swarBoard1Cols 10 b2_11) fun cols10 =>
                            (cols10, true)

/-- Run days 10 down to 1 from shared `cols10` for a given `EarlyCells.Price` (independent of `u`!). -/
def runEarlyB1 (q : Nat) (s : EarlyCells.Price) (cols10 : Cols1) : Lane5 × Bool :=
  forceCoeffTab (mkCoeffTab (atDayFast 2048 s 10) q true) fun ct10 =>
  if !ct10.ok then (zeroLane5, false)
  else
    forceCoeffTab (mkCoeffTab (atDayFast 2048 s 6) q false) fun ctPeak =>
    if !ctPeak.ok then (zeroLane5, false)
    else
      forceCoeffTab (mkCoeffTab (atDayFast 2048 s 1) q false) fun ctEarly =>
      if !ctEarly.ok then (zeroLane5, false)
      else
        withPair (swarBoard1Finish q ct10 cols10) fun b1_10 ok10 =>
        if !ok10 then (zeroLane5, false)
        else
          withPair (swarWord0 q 9 ctPeak b1_10) fun w3 ok9 =>
          if !ok9 then (zeroLane5, false)
          else
            withPair (swarStepWord q 2 ctPeak ctPeak ctPeak w3) fun w2 ok2 =>
            if !ok2 then (zeroLane5, false)
            else
              withPair (swarStepWord q 1 ctEarly ctEarly ct10.withoutR w2) fun w1 ok1 =>
              if !ok1 then (zeroLane5, false)
              else swarRoot21 q ctEarly w1

def evalCertSwar (q u : Nat) (s : EarlyCells.Price) (cols10 : Cols1) (mc0 : Nat) : Nat × Bool :=
  withPair (runEarlyB1 q s cols10) fun b1 ok =>
  if !ok then (0, false)
  else (swarRoot32 q (atDayFast u s 0) b1 mc0, true)

structure CostTable where
  c00 : Nat
  c10 : Nat
  c11 : Nat
  c20 : Nat
  c21 : Nat
  c22 : Nat
  c30 : Nat
  c31 : Nat
  c32 : Nat
  c33 : Nat
  c4 : Nat

def CostTable.toCosts (ct : CostTable) : Costs :=
  fun m j =>
    if m = 0 then ct.c00
    else if m = 1 then if j = 0 then ct.c10 else ct.c11
    else if m = 2 then if j = 0 then ct.c20 else if j = 1 then ct.c21 else ct.c22
    else if m = 3 then if j = 0 then ct.c30 else if j = 1 then ct.c31 else if j = 2 then ct.c32 else ct.c33
    else ct.c4

def evalOwner16_32 (g : Owner) (q : Nat) (cols10 : Cols1) (val4 : Nat) : CostTable × Bool :=
  withPair (evalCertSwar q (ownerDiv g) (ownerCode g q 0 0) cols10 0) fun v00 ok00 =>
  withPair (if 1 ≤ q then evalCertSwar q (ownerDiv g) (ownerCode g q 1 1) cols10 1 else (0, true)) fun v11 ok11 =>
  withPair (if 2 ≤ q then evalCertSwar q (ownerDiv g) (ownerCode g q 2 2) cols10 2 else (0, true)) fun v22 ok22 =>
  withPair (if 3 ≤ q then evalCertSwar q (ownerDiv g) (ownerCode g q 3 3) cols10 3 else (0, true)) fun v33 ok33 =>
  forceNat v00 fun x00 => forceNat v11 fun x11 => forceNat v22 fun x22 => forceNat v33 fun x33 =>
    (⟨x00, 0, x11, 0, 0, x22, 0, 0, 0, x33, val4⟩, ok00 && ok11 && ok22 && ok33)

def evalOwner64 (q : Nat) (cols10 : Cols1) (val4 : Nat) : CostTable × Bool :=
  withPair (evalCertSwar q 4096 (ownerCode .u64 q 0 0) cols10 0) fun v00 ok00 =>
  withPair (if 1 ≤ q then evalCertSwar q 4096 (ownerCode .u64 q 1 0) cols10 1 else (0, true)) fun v10 ok10 =>
  withPair (if 1 ≤ q then evalCertSwar q 4096 (ownerCode .u64 q 1 1) cols10 1 else (0, true)) fun v11 ok11 =>
  withPair (if 2 ≤ q then evalCertSwar q 4096 (ownerCode .u64 q 2 0) cols10 2 else (0, true)) fun v20 ok20 =>
  withPair (if 2 ≤ q then evalCertSwar q 4096 (ownerCode .u64 q 2 1) cols10 2 else (0, true)) fun v21 ok21 =>
  withPair (if 2 ≤ q then evalCertSwar q 4096 (ownerCode .u64 q 2 2) cols10 2 else (0, true)) fun v22 ok22 =>
  withPair (if 3 ≤ q then evalCertSwar q 4096 (ownerCode .u64 q 3 0) cols10 3 else (0, true)) fun v30 ok30 =>
  withPair (if 3 ≤ q then evalCertSwar q 4096 (ownerCode .u64 q 3 1) cols10 3 else (0, true)) fun v31 ok31 =>
  withPair (if 3 ≤ q then evalCertSwar q 4096 (ownerCode .u64 q 3 2) cols10 3 else (0, true)) fun v32 ok32 =>
  withPair (if 3 ≤ q then evalCertSwar q 4096 (ownerCode .u64 q 3 3) cols10 3 else (0, true)) fun v33 ok33 =>
  forceNat v00 fun x00 => forceNat v10 fun x10 => forceNat v11 fun x11 =>
  forceNat v20 fun x20 => forceNat v21 fun x21 => forceNat v22 fun x22 =>
  forceNat v30 fun x30 => forceNat v31 fun x31 => forceNat v32 fun x32 => forceNat v33 fun x33 =>
    (⟨x00, x10, x11, x20, x21, x22, x30, x31, x32, x33, val4⟩,
     ok00 && ok10 && ok11 && ok20 && ok21 && ok22 && ok30 && ok31 && ok32 && ok33)

def evalBasic4 (q : Nat) (cols10 : Cols1) : (Nat × Nat) × Bool :=
  if 4 ≤ q then
    withPair (runEarlyB1 q EarlyCells.basic cols10) fun b1_basic okB =>
    if !okB then ((0, 0), false)
    else
      ((swarRoot32 q (atDayFast 1024 EarlyCells.basic 0) b1_basic 4,
        swarRoot32 q (atDayFast 2048 EarlyCells.basic 0) b1_basic 4),
       true)
  else ((0, 0), true)

/-- Full SWAR checker for all 3 owners (`u16`, `u32`, `u64`) at load `q`. -/
def checkRowSwar (q cap16 cap32 cap64 : Nat) : Bool :=
  withPair (runLateAndPrefix q) fun cols10 okLate =>
  if !okLate then false
  else
    withPair (evalBasic4 q cols10) fun v4s ok4 =>
    if !ok4 then false
    else
      forceNat v4s.1 fun x4_16 =>
      forceNat v4s.2 fun x4_3264 =>
        withPair (evalOwner16_32 .u16 q cols10 x4_16) fun ct16 ok16 =>
        if !ok16 then false
        else if !decide (Beyond.scale * totalNum .u16 q ct16.toCosts ≤ cap16 * commonDen .u16 q) then false
        else
          withPair (evalOwner16_32 .u32 q cols10 x4_3264) fun ct32 ok32 =>
          if !ok32 then false
          else if !decide (Beyond.scale * totalNum .u32 q ct32.toCosts ≤ cap32 * commonDen .u32 q) then false
          else
            withPair (evalOwner64 q cols10 x4_3264) fun ct64 ok64 =>
            if !ok64 then false
            else decide (Beyond.scale * totalNum .u64 q ct64.toCosts ≤ cap64 * commonDen .u64 q)

/-! ## 9. End-to-End Soundness Proof (`checkRowSwar_sound`) -/

private def symBoard37 (q : Nat) (S : Nat → Rate) : Board :=
  fun h mc w => maxV q h.length mc (fun v => needed (S 37) q 37 (fun _ _ _ => Ledger.start) h v w)

private def symBoard2 (q t : Nat) (S : Nat → Rate) (wNext : Lane5) : Board :=
  let W : Board := fun h' mc' _ => lane (wNext.get mc') (rankOfH h')
  fun h mc w => maxV q h.length mc (fun v => needed (S (3 * t + 2)) q (3 * t + 2) W h v w)

private def symBoard1 (q t : Nat) (S : Nat → Rate) (wNext : Lane5) : Board :=
  let W := symBoard2 q t S wNext
  fun h mc w => maxV q h.length mc (fun v => needed (S (3 * t + 1)) q (3 * t + 1) W h v w)

private def symBoard0 (q : Nat) (S : Nat → Rate) (w1 : Lane5) : Board :=
  let W := symBoard1 q 0 S w1
  fun h mc w => maxV q h.length mc (fun v => needed (S 0) q 0 W h v w)

private def bookOfSwar (q : Nat) (S : Nat → Rate) (W : Nat → Lane5) : Book :=
  fun i =>
    if i = 38 then fun _ _ _ => Ledger.start
    else if i = 37 then symBoard37 q S
    else if i = 0 then symBoard0 q S (W 1)
    else if i % 3 = 0 then fun h mc _ => lane ((W (i / 3)).get mc) (rankOfH h)
    else if i % 3 = 2 then symBoard2 q (i / 3) S (W (i / 3 + 1))
    else symBoard1 q (i / 3) S (W (i / 3 + 1))

private theorem bookOfSwar_37_covers (q m₀ : Nat) (S : Nat → Rate) (W : Nat → Lane5) :
    covers q m₀ 37 (S 37) (bookOfSwar q S W 37) (bookOfSwar q S W 38) := by
  intro h m w hm7 happ
  exact le_maxV hm7 happ.1.2.1 (fun v => needed (S 37) q 37 (fun _ _ _ => Ledger.start) h v w)

private theorem bookOfSwar_0_covers (q m₀ : Nat) (S : Nat → Rate) (W : Nat → Lane5) :
    covers q m₀ 0 (S 0) (bookOfSwar q S W 0) (bookOfSwar q S W 1) := by
  intro h m w hm7 happ
  exact le_maxV hm7 happ.1.2.1 (fun v => needed (S 0) q 0 (symBoard1 q 0 S (W 1)) h v w)

private theorem bookOfSwar_mod2_covers (q m₀ t : Nat) (ht : t < 12) (S : Nat → Rate) (W : Nat → Lane5) :
    covers q m₀ (3 * t + 2) (S (3 * t + 2)) (bookOfSwar q S W (3 * t + 2)) (bookOfSwar q S W (3 * t + 3)) := by
  intro h m w hm7 happ
  have hL : bookOfSwar q S W (3 * t + 2) = symBoard2 q t S (W (t + 1)) := by
    unfold bookOfSwar
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_pos (by omega), show (3 * t + 2) / 3 = t by omega]
  have hR : bookOfSwar q S W (3 * t + 3) = (fun h' mc' _ => lane ((W (t + 1)).get mc') (rankOfH h')) := by
    unfold bookOfSwar
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega),
        show (3 * t + 3) / 3 = t + 1 by omega]
  rw [hL, hR]; unfold symBoard2
  exact le_maxV hm7 happ.1.2.1 (fun v => needed (S (3 * t + 2)) q (3 * t + 2)
    (fun h' mc' _ => lane ((W (t + 1)).get mc') (rankOfH h')) h v w)

private theorem bookOfSwar_mod1_covers (q m₀ t : Nat) (ht : t < 12) (S : Nat → Rate) (W : Nat → Lane5) :
    covers q m₀ (3 * t + 1) (S (3 * t + 1)) (bookOfSwar q S W (3 * t + 1)) (bookOfSwar q S W (3 * t + 2)) := by
  intro h m w hm7 happ
  have hL : bookOfSwar q S W (3 * t + 1) = symBoard1 q t S (W (t + 1)) := by
    unfold bookOfSwar
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega), show (3 * t + 1) / 3 = t by omega]
  have hR : bookOfSwar q S W (3 * t + 2) = symBoard2 q t S (W (t + 1)) := by
    unfold bookOfSwar
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_pos (by omega), show (3 * t + 2) / 3 = t by omega]
  rw [hL, hR]; unfold symBoard1
  exact le_maxV hm7 happ.1.2.1 (fun v => needed (S (3 * t + 1)) q (3 * t + 1) (symBoard2 q t S (W (t + 1))) h v w)

private theorem bookOfSwar_0_eq (q : Nat) (S : Nat → Rate) (W : Nat → Lane5) :
    bookOfSwar q S W 0 = symBoard0 q S (W 1) := rfl

private theorem bookOfSwar_37_eq (q : Nat) (S : Nat → Rate) (W : Nat → Lane5) :
    bookOfSwar q S W 37 = symBoard37 q S := rfl

private theorem bookOfSwar_3t1_eq (q t : Nat) (ht : t < 12) (S : Nat → Rate) (W : Nat → Lane5) :
    bookOfSwar q S W (3 * t + 1) = symBoard1 q t S (W (t + 1)) := by
  unfold bookOfSwar
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), show (3 * t + 1) / 3 = t by omega]

private theorem swarStepWord_spec {q t : Nat} (ht12 : t < 12) {S : Nat → Rate}
    {ct0 ct1 ct2 : CoeffTab} {wNext : Lane5}
    (hc0 : CoeffTabValid (S (3 * t)) q (3 * t) ct0)
    (hc1 : CoeffTabValid (S (3 * t + 1)) q (3 * t + 1) ct1)
    (hc2 : CoeffTabValid (S (3 * t + 2)) q (3 * t + 2) ct2)
    (hwB : ∀ mc, mc ≤ 4 → Bounded 78 64 (wNext.get mc))
    (hok : (swarStepWord q t ct0 ct1 ct2 wNext).2 = true) :
    let wCur := (swarStepWord q t ct0 ct1 ct2 wNext).1
    (∀ mc, mc ≤ 4 → Bounded 78 64 (wCur.get mc)) ∧
    ∀ h mc, times h → mc ≤ 4 →
      lane (wCur.get mc) (rankOfH h) =
        maxV q h.length mc (fun v => needed (S (3 * t)) q (3 * t) (symBoard1 q t S wNext) h v WordCarry.start) := by
  rw [swarStepWord, withPair_eq] at hok ⊢
  cases h2 : (swarBoard2 q (3 * t + 2) ct2 wNext).2 with
  | false => rw [h2] at hok; simp at hok
  | true =>
    rw [h2] at hok; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok ⊢
    obtain ⟨hb2B, hb2E, hb2_23⟩ := swarBoard2_spec ht12 hc2 hwB h2
    have hcols := swarBoard1Cols_spec (B2 := symBoard2 q t S wNext) ht12 hb2B hb2E hb2_23
    rw [withPair_eq, swarBoard1, forceCols1_eq] at hok ⊢
    cases h1 : (swarBoard1Finish q ct1 (swarBoard1Cols (3 * t + 1) (swarBoard2 q (3 * t + 2) ct2 wNext).1)).2 with
    | false => rw [h1] at hok; simp at hok
    | true =>
      rw [h1] at hok; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok ⊢
      obtain ⟨hb1B, hb1E⟩ := swarBoard1Finish_spec hc1 hcols.1 hcols.2 h1
      exact swarWord0_spec (B1 := symBoard1 q t S wNext) (by omega) hc0 hb1B hb1E hok

attribute [local irreducible] swarStepWord

private theorem atDayFast_eq_atDay_of_pos {u1 u2 : Nat} {s : EarlyCells.Price} {i : Nat} (hi : 0 < i) :
    atDayFast u1 s i = atDay u2 s i := by
  rw [atDayFast_eq]
  unfold atDay
  by_cases h11 : i < 11
  · rw [if_pos h11, if_neg (by omega), if_neg (by omega)]
  · rw [if_neg h11, if_neg (by omega), if_neg (by omega)]

private theorem atDayFast_same_peak {u : Nat} {s : EarlyCells.Price} {i : Nat} (h6 : 6 ≤ i) (h9 : i ≤ 9) :
    atDayFast 2048 s 6 = atDay u s i := by
  rw [atDayFast_eq]
  rcases (show i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 by omega) with rfl | rfl | rfl | rfl <;>
    (unfold atDay RateTable.top RateTable.middle; simp)

private theorem atDayFast_same_early {u : Nat} {s : EarlyCells.Price} {i : Nat} (h1 : 1 ≤ i) (h4 : i ≤ 4) :
    atDayFast 2048 s 1 = atDay u s i := by
  rw [atDayFast_eq]
  rcases (show i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 by omega) with rfl | rfl | rfl | rfl <;>
    (unfold atDay RateTable.top RateTable.middle; simp)

private theorem atDayFast_same_5_10 {u : Nat} {s : EarlyCells.Price} :
    atDayFast 2048 s 10 = atDay u s 5 := by
  rw [atDayFast_eq]
  unfold atDay RateTable.top RateTable.middle
  simp

private theorem bool_unwrap {β : Type} {b : Bool} {d : β} {k : β × Bool}
    (h : (if !b then (d, false) else k).2 = true) :
    b = true ∧ k.2 = true ∧ (if !b then (d, false) else k).1 = k.1 := by
  cases b
  · simp at h
  · exact ⟨rfl, h, rfl⟩

private theorem atDayFast_den_pos (u : Nat) (s : EarlyCells.Price) (i : Nat) :
    0 < (atDayFast u s i).den := by
  unfold atDayFast raw
  split
  · split <;> (dsimp only; omega)
  · split <;> (dsimp only; omega)

private theorem evalCert_certificate {q u m₀ : Nat} {s : EarlyCells.Price}
    (hq28 : q ≤ 33)
    (hLate : (runLateAndPrefix q).2 = true)
    (hB1 : (runEarlyB1 q s (runLateAndPrefix q).1).2 = true) :
    certificate q m₀ (atDay u s)
      (swarRoot32 q (atDayFast u s 0) (runEarlyB1 q s (runLateAndPrefix q).1).1 (min m₀ 4)) := by
  obtain ⟨S, hS⟩ : ∃ f, f = atDay u s := ⟨atDay u s, rfl⟩
  rw [← hS]
  -- Unpack runLateAndPrefix with atomic variables at every step (O(1) term depth!)
  have hLate' := hLate
  rw [runLateAndPrefix, forceCoeffTab_eq] at hLate'
  obtain ⟨ctL, hctL⟩ : ∃ x, x = mkCoeffTab (raw 1 1) q true := ⟨_, rfl⟩
  rw [← hctL] at hLate'
  obtain ⟨hctL_ok, hLate', hL0⟩ := bool_unwrap hLate'
  have hctL_val : ∀ i, 10 ≤ i → CoeffTabValid (raw 1 1) q i ctL := fun i hi => by
    rw [hctL]; exact mkCoeffTab_valid hq28 (by decide : 0 < (raw 1 1).den) (by simp [hi]) (hctL ▸ hctL_ok)
  have hctL_S : ∀ i, 11 ≤ i → CoeffTabValid (S i) q i ctL := fun i hi => by
    rw [hS, atDay_late u s i hi]; exact hctL_val i (by omega)
  rw [withPair_eq] at hLate'; obtain ⟨h37ok, hLate', hL1⟩ := bool_unwrap hLate'
  obtain ⟨b37, hb37⟩ : ∃ x, x = (swarBoard37 q ctL).1 := ⟨_, rfl⟩
  rw [← hb37] at hLate' hL1
  rw [withPair_eq] at hLate'; obtain ⟨h12ok, hLate', hL2⟩ := bool_unwrap hLate'
  obtain ⟨w12, hw12⟩ : ∃ x, x = (swarWord0 q 36 ctL b37).1 := ⟨_, rfl⟩
  rw [← hw12] at hLate' hL2
  rw [withPair_eq] at hLate'; obtain ⟨h11ok, hLate', hL3⟩ := bool_unwrap hLate'
  obtain ⟨w11, hw11⟩ : ∃ x, x = (swarStepWord q 11 ctL ctL ctL w12).1 := ⟨_, rfl⟩
  rw [← hw11] at hLate' hL3
  rw [withPair_eq] at hLate'; obtain ⟨h10ok, hLate', hL4⟩ := bool_unwrap hLate'
  obtain ⟨w10, hw10⟩ : ∃ x, x = (swarStepWord q 10 ctL ctL ctL w11).1 := ⟨_, rfl⟩
  rw [← hw10] at hLate' hL4
  rw [withPair_eq] at hLate'; obtain ⟨h9ok, hLate', hL5⟩ := bool_unwrap hLate'
  obtain ⟨w9, hw9⟩ : ∃ x, x = (swarStepWord q 9 ctL ctL ctL w10).1 := ⟨_, rfl⟩
  rw [← hw9] at hLate' hL5
  rw [withPair_eq] at hLate'; obtain ⟨h8ok, hLate', hL6⟩ := bool_unwrap hLate'
  obtain ⟨w8, hw8⟩ : ∃ x, x = (swarStepWord q 8 ctL ctL ctL w9).1 := ⟨_, rfl⟩
  rw [← hw8] at hLate' hL6
  rw [withPair_eq] at hLate'; obtain ⟨h7ok, hLate', hL7⟩ := bool_unwrap hLate'
  obtain ⟨w7, hw7⟩ : ∃ x, x = (swarStepWord q 7 ctL ctL ctL w8).1 := ⟨_, rfl⟩
  rw [← hw7] at hLate' hL7
  rw [withPair_eq] at hLate'; obtain ⟨h6ok, hLate', hL8⟩ := bool_unwrap hLate'
  obtain ⟨w6, hw6⟩ : ∃ x, x = (swarStepWord q 6 ctL ctL ctL w7).1 := ⟨_, rfl⟩
  rw [← hw6] at hLate' hL8
  rw [withPair_eq] at hLate'; obtain ⟨h5ok, hLate', hL9⟩ := bool_unwrap hLate'
  obtain ⟨w5, hw5⟩ : ∃ x, x = (swarStepWord q 5 ctL ctL ctL w6).1 := ⟨_, rfl⟩
  rw [← hw5] at hLate' hL9
  rw [withPair_eq] at hLate'; obtain ⟨h4ok, hLate', hL10⟩ := bool_unwrap hLate'
  obtain ⟨w4, hw4⟩ : ∃ x, x = (swarStepWord q 4 ctL ctL ctL w5).1 := ⟨_, rfl⟩
  rw [← hw4] at hLate' hL10
  rw [withPair_eq] at hLate'; obtain ⟨hb2_11ok, _, hL11⟩ := bool_unwrap hLate'
  obtain ⟨b2_11, hb2_11⟩ : ∃ x, x = (swarBoard2 q 11 ctL w4).1 := ⟨_, rfl⟩
  rw [← hb2_11] at hL11
  have hcols10_eq : (runLateAndPrefix q).1 = swarBoard1Cols 10 b2_11 := by
    rw [runLateAndPrefix, forceCoeffTab_eq, ← hctL]; refine hL0.trans ?_
    rw [withPair_eq, ← hb37]; refine hL1.trans ?_
    rw [withPair_eq, ← hw12]; refine hL2.trans ?_
    rw [withPair_eq, ← hw11]; refine hL3.trans ?_
    rw [withPair_eq, ← hw10]; refine hL4.trans ?_
    rw [withPair_eq, ← hw9]; refine hL5.trans ?_
    rw [withPair_eq, ← hw8]; refine hL6.trans ?_
    rw [withPair_eq, ← hw7]; refine hL7.trans ?_
    rw [withPair_eq, ← hw6]; refine hL8.trans ?_
    rw [withPair_eq, ← hw5]; refine hL9.trans ?_
    rw [withPair_eq, ← hw4]; refine hL10.trans ?_
    rw [withPair_eq, ← hb2_11]; refine hL11.trans ?_
    rw [forceCols1_eq]
  -- Late word specs (all atomic!)
  obtain ⟨hb37B, hb37E⟩ := swarBoard37_spec (hctL_S 37 (by decide)) h37ok
  rw [← hb37] at hb37B hb37E
  obtain ⟨hw12B, hw12E⟩ := swarWord0_spec (B1 := symBoard37 q S) (t := 12) (by decide) (hctL_S 36 (by decide)) hb37B hb37E h12ok
  rw [← hw12] at hw12B hw12E
  obtain ⟨hw11B, hw11E⟩ := swarStepWord_spec (t := 11) (by decide) (hctL_S 33 (by decide)) (hctL_S 34 (by decide)) (hctL_S 35 (by decide)) hw12B h11ok
  rw [← hw11] at hw11B hw11E
  obtain ⟨hw10B, hw10E⟩ := swarStepWord_spec (t := 10) (by decide) (hctL_S 30 (by decide)) (hctL_S 31 (by decide)) (hctL_S 32 (by decide)) hw11B h10ok
  rw [← hw10] at hw10B hw10E
  obtain ⟨hw9B, hw9E⟩ := swarStepWord_spec (t := 9) (by decide) (hctL_S 27 (by decide)) (hctL_S 28 (by decide)) (hctL_S 29 (by decide)) hw10B h9ok
  rw [← hw9] at hw9B hw9E
  obtain ⟨hw8B, hw8E⟩ := swarStepWord_spec (t := 8) (by decide) (hctL_S 24 (by decide)) (hctL_S 25 (by decide)) (hctL_S 26 (by decide)) hw9B h8ok
  rw [← hw8] at hw8B hw8E
  obtain ⟨hw7B, hw7E⟩ := swarStepWord_spec (t := 7) (by decide) (hctL_S 21 (by decide)) (hctL_S 22 (by decide)) (hctL_S 23 (by decide)) hw8B h7ok
  rw [← hw7] at hw7B hw7E
  obtain ⟨hw6B, hw6E⟩ := swarStepWord_spec (t := 6) (by decide) (hctL_S 18 (by decide)) (hctL_S 19 (by decide)) (hctL_S 20 (by decide)) hw7B h6ok
  rw [← hw6] at hw6B hw6E
  obtain ⟨hw5B, hw5E⟩ := swarStepWord_spec (t := 5) (by decide) (hctL_S 15 (by decide)) (hctL_S 16 (by decide)) (hctL_S 17 (by decide)) hw6B h5ok
  rw [← hw5] at hw5B hw5E
  obtain ⟨hw4B, hw4E⟩ := swarStepWord_spec (t := 4) (by decide) (hctL_S 12 (by decide)) (hctL_S 13 (by decide)) (hctL_S 14 (by decide)) hw5B h4ok
  rw [← hw4] at hw4B hw4E
  obtain ⟨hb2_11B, hb2_11E, hb2_11_23⟩ := swarBoard2_spec (t := 3) (by decide) (hctL_S 11 (by decide)) hw4B hb2_11ok
  rw [← hb2_11] at hb2_11B hb2_11E hb2_11_23
  obtain ⟨hc10B, hc10E⟩ := swarBoard1Cols_spec (B2 := symBoard2 q 3 S w4) (t := 3) (by decide) hb2_11B hb2_11E hb2_11_23
  obtain ⟨cols10, hcols10_def⟩ : ∃ x, x = swarBoard1Cols 10 b2_11 := ⟨_, rfl⟩
  rw [← hcols10_def] at hc10B hc10E hcols10_eq
  -- Unpack runEarlyB1 with atomic variables
  rw [hcols10_eq] at hB1 ⊢
  have hB1' := hB1
  rw [runEarlyB1, forceCoeffTab_eq] at hB1'
  obtain ⟨ct10, hct10⟩ : ∃ x, x = mkCoeffTab (atDayFast 2048 s 10) q true := ⟨_, rfl⟩
  rw [← hct10] at hB1'
  obtain ⟨hct10_ok, hB1', hE0⟩ := bool_unwrap hB1'
  rw [forceCoeffTab_eq] at hB1'
  obtain ⟨ctPeak, hctPeak⟩ : ∃ x, x = mkCoeffTab (atDayFast 2048 s 6) q false := ⟨_, rfl⟩
  rw [← hctPeak] at hB1'
  obtain ⟨hctP_ok, hB1', hE1⟩ := bool_unwrap hB1'
  rw [forceCoeffTab_eq] at hB1'
  obtain ⟨ctEarly, hctEarly⟩ : ∃ x, x = mkCoeffTab (atDayFast 2048 s 1) q false := ⟨_, rfl⟩
  rw [← hctEarly] at hB1'
  obtain ⟨hctE_ok, hB1', hE2⟩ := bool_unwrap hB1'
  have hct10_v : CoeffTabValid (S 10) q 10 ct10 := by
    rw [hS, show atDay u s 10 = atDayFast 2048 s 10 from (atDayFast_eq_atDay_of_pos (by decide)).symm, hct10]
    exact mkCoeffTab_valid hq28 (atDayFast_den_pos 2048 s 10) rfl (hct10 ▸ hct10_ok)
  have hct5_v : CoeffTabValid (S 5) q 5 ct10.withoutR := by
    rw [hS, show atDay u s 5 = atDayFast 2048 s 10 from atDayFast_same_5_10.symm, hct10]
    exact CoeffTabValid_withoutR (mkCoeffTab_valid (i := 10) hq28 (atDayFast_den_pos 2048 s 10) rfl (hct10 ▸ hct10_ok)) (by decide)
  have hctP_v : ∀ i, 6 ≤ i → i ≤ 9 → CoeffTabValid (S i) q i ctPeak := fun i h6 h9 => by
    rw [hS, show atDay u s i = atDayFast 2048 s 6 from (atDayFast_same_peak h6 h9).symm, hctPeak]
    exact mkCoeffTab_valid hq28 (atDayFast_den_pos 2048 s 6) (by simp [show ¬(10 ≤ i) by omega]) (hctPeak ▸ hctP_ok)
  have hctE_v : ∀ i, 1 ≤ i → i ≤ 4 → CoeffTabValid (S i) q i ctEarly := fun i h1 h4 => by
    rw [hS, show atDay u s i = atDayFast 2048 s 1 from (atDayFast_same_early h1 h4).symm, hctEarly]
    exact mkCoeffTab_valid hq28 (atDayFast_den_pos 2048 s 1) (by simp [show ¬(10 ≤ i) by omega]) (hctEarly ▸ hctE_ok)
  rw [withPair_eq] at hB1'; obtain ⟨hb1_10ok, hB1', hE3⟩ := bool_unwrap hB1'
  obtain ⟨b1_10, hb1_10⟩ : ∃ x, x = (swarBoard1Finish q ct10 cols10).1 := ⟨_, rfl⟩
  rw [← hb1_10] at hB1' hE3
  rw [withPair_eq] at hB1'; obtain ⟨hw3ok, hB1', hE4⟩ := bool_unwrap hB1'
  obtain ⟨w3, hw3⟩ : ∃ x, x = (swarWord0 q 9 ctPeak b1_10).1 := ⟨_, rfl⟩
  rw [← hw3] at hB1' hE4
  rw [withPair_eq] at hB1'; obtain ⟨hw2ok, hB1', hE5⟩ := bool_unwrap hB1'
  obtain ⟨w2, hw2⟩ : ∃ x, x = (swarStepWord q 2 ctPeak ctPeak ctPeak w3).1 := ⟨_, rfl⟩
  rw [← hw2] at hB1' hE5
  rw [withPair_eq] at hB1'; obtain ⟨hw1ok, hb1_0ok, hE6⟩ := bool_unwrap hB1'
  obtain ⟨w1, hw1⟩ : ∃ x, x = (swarStepWord q 1 ctEarly ctEarly ct10.withoutR w2).1 := ⟨_, rfl⟩
  rw [← hw1] at hb1_0ok hE6
  have hb1_res_eq : (runEarlyB1 q s cols10).1 = (swarRoot21 q ctEarly w1).1 := by
    rw [runEarlyB1, forceCoeffTab_eq, ← hct10]; refine hE0.trans ?_
    rw [forceCoeffTab_eq, ← hctPeak]; refine hE1.trans ?_
    rw [forceCoeffTab_eq, ← hctEarly]; refine hE2.trans ?_
    rw [withPair_eq, ← hb1_10]; refine hE3.trans ?_
    rw [withPair_eq, ← hw3]; refine hE4.trans ?_
    rw [withPair_eq, ← hw2]; refine hE5.trans ?_
    rw [withPair_eq, ← hw1]; exact hE6
  -- Early word specs (all atomic!)
  obtain ⟨hb1_10B, hb1_10E⟩ := swarBoard1Finish_spec (t := 3) hct10_v hc10B hc10E hb1_10ok
  rw [← hb1_10] at hb1_10B hb1_10E
  obtain ⟨hw3B, hw3E⟩ := swarWord0_spec (B1 := symBoard1 q 3 S w4) (t := 3) (by decide) (hctP_v 9 (by decide) (by decide)) hb1_10B hb1_10E hw3ok
  rw [← hw3] at hw3B hw3E
  obtain ⟨hw2B, hw2E⟩ := swarStepWord_spec (t := 2) (by decide) (hctP_v 6 (by decide) (by decide)) (hctP_v 7 (by decide) (by decide)) (hctP_v 8 (by decide) (by decide)) hw3B hw2ok
  rw [← hw2] at hw2B hw2E
  obtain ⟨hw1B, hw1E⟩ := swarStepWord_spec (t := 1) (by decide) (hctE_v 3 (by decide) (by decide)) (hctE_v 4 (by decide) (by decide)) hct5_v hw2B hw1ok
  rw [← hw1] at hw1B hw1E
  obtain ⟨_, hb1_0E⟩ := swarRoot21_spec (S := S) (hctE_v 1 (by decide) (by decide)) (hctE_v 2 (by decide) (by decide)) hw1B hb1_0ok
  -- Assemble the 38-day Book!
  let W : Nat → Lane5 := fun t =>
    if t = 1 then w1 else if t = 2 then w2 else if t = 3 then w3 else if t = 4 then w4
    else if t = 5 then w5 else if t = 6 then w6 else if t = 7 then w7 else if t = 8 then w8
    else if t = 9 then w9 else if t = 10 then w10 else if t = 11 then w11 else w12
  refine ⟨bookOfSwar q S W, ⟨fun _ _ _ => rfl, ?_⟩, ?_⟩
  · intro i hi38
    by_cases hi37 : i = 37
    · subst hi37; exact bookOfSwar_37_covers q m₀ S W
    by_cases hi0 : i = 0
    · subst hi0; exact bookOfSwar_0_covers q m₀ S W
    by_cases himod2 : i % 3 = 2
    · rw [show i = 3 * (i / 3) + 2 by omega]; exact bookOfSwar_mod2_covers q m₀ (i / 3) (by omega) S W
    by_cases himod1 : i % 3 = 1
    · rw [show i = 3 * (i / 3) + 1 by omega]; exact bookOfSwar_mod1_covers q m₀ (i / 3) (by omega) S W
    have himod0 : i % 3 = 0 := by omega
    obtain ⟨t, ht⟩ : ∃ t, t = i / 3 := ⟨i / 3, rfl⟩
    have hit : i = 3 * t := by omega
    rw [hit]
    intro h m w hm7 happ
    have hw_start : w = WordCarry.start := by
      have hp := happ.1.2.2; unfold pending at hp; rw [if_pos (by omega)] at hp; exact hp
    subst hw_start
    have hL : bookOfSwar q S W (3 * t) h (min m 4) WordCarry.start = lane ((W t).get (min m 4)) (rankOfH h) := by
      unfold bookOfSwar
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega),
          show (3 * t) / 3 = t by omega]
    rw [hL]
    have hmc : min m 4 ≤ 4 := by omega
    rcases (show t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [bookOfSwar_3t1_eq q 1 (by decide), show W 1 = w1 from rfl, show W 2 = w2 from rfl, hw1E h (min m 4) happ.1.1 hmc]; exact le_maxV hm7 happ.1.2.1 (fun v => needed (S (3 * 1)) q (3 * 1) (symBoard1 q 1 S w2) h v WordCarry.start)
    · rw [bookOfSwar_3t1_eq q 2 (by decide), show W 2 = w2 from rfl, show W 3 = w3 from rfl, hw2E h (min m 4) happ.1.1 hmc]; exact le_maxV hm7 happ.1.2.1 (fun v => needed (S (3 * 2)) q (3 * 2) (symBoard1 q 2 S w3) h v WordCarry.start)
    · rw [bookOfSwar_3t1_eq q 3 (by decide), show W 3 = w3 from rfl, show W 4 = w4 from rfl, hw3E h (min m 4) happ.1.1 hmc]; exact le_maxV hm7 happ.1.2.1 (fun v => needed (S (3 * 3)) q (3 * 3) (symBoard1 q 3 S w4) h v WordCarry.start)
    · rw [bookOfSwar_3t1_eq q 4 (by decide), show W 4 = w4 from rfl, show W 5 = w5 from rfl, hw4E h (min m 4) happ.1.1 hmc]; exact le_maxV hm7 happ.1.2.1 (fun v => needed (S (3 * 4)) q (3 * 4) (symBoard1 q 4 S w5) h v WordCarry.start)
    · rw [bookOfSwar_3t1_eq q 5 (by decide), show W 5 = w5 from rfl, show W 6 = w6 from rfl, hw5E h (min m 4) happ.1.1 hmc]; exact le_maxV hm7 happ.1.2.1 (fun v => needed (S (3 * 5)) q (3 * 5) (symBoard1 q 5 S w6) h v WordCarry.start)
    · rw [bookOfSwar_3t1_eq q 6 (by decide), show W 6 = w6 from rfl, show W 7 = w7 from rfl, hw6E h (min m 4) happ.1.1 hmc]; exact le_maxV hm7 happ.1.2.1 (fun v => needed (S (3 * 6)) q (3 * 6) (symBoard1 q 6 S w7) h v WordCarry.start)
    · rw [bookOfSwar_3t1_eq q 7 (by decide), show W 7 = w7 from rfl, show W 8 = w8 from rfl, hw7E h (min m 4) happ.1.1 hmc]; exact le_maxV hm7 happ.1.2.1 (fun v => needed (S (3 * 7)) q (3 * 7) (symBoard1 q 7 S w8) h v WordCarry.start)
    · rw [bookOfSwar_3t1_eq q 8 (by decide), show W 8 = w8 from rfl, show W 9 = w9 from rfl, hw8E h (min m 4) happ.1.1 hmc]; exact le_maxV hm7 happ.1.2.1 (fun v => needed (S (3 * 8)) q (3 * 8) (symBoard1 q 8 S w9) h v WordCarry.start)
    · rw [bookOfSwar_3t1_eq q 9 (by decide), show W 9 = w9 from rfl, show W 10 = w10 from rfl, hw9E h (min m 4) happ.1.1 hmc]; exact le_maxV hm7 happ.1.2.1 (fun v => needed (S (3 * 9)) q (3 * 9) (symBoard1 q 9 S w10) h v WordCarry.start)
    · rw [bookOfSwar_3t1_eq q 10 (by decide), show W 10 = w10 from rfl, show W 11 = w11 from rfl, hw10E h (min m 4) happ.1.1 hmc]; exact le_maxV hm7 happ.1.2.1 (fun v => needed (S (3 * 10)) q (3 * 10) (symBoard1 q 10 S w11) h v WordCarry.start)
    · rw [bookOfSwar_3t1_eq q 11 (by decide), show W 11 = w11 from rfl, show W 12 = w12 from rfl, hw11E h (min m 4) happ.1.1 hmc]; exact le_maxV hm7 happ.1.2.1 (fun v => needed (S (3 * 11)) q (3 * 11) (symBoard1 q 11 S w12) h v WordCarry.start)
    · rw [show 3 * 12 + 1 = 37 from rfl, bookOfSwar_37_eq, show W 12 = w12 from rfl, hw12E h (min m 4) happ.1.1 hmc]; exact le_maxV hm7 happ.1.2.1 (fun v => needed (S (3 * 12)) q (3 * 12) (symBoard37 q S) h v WordCarry.start)
  · rw [hb1_res_eq]
    have hs0 : atDayFast u s 0 = S 0 := by rw [hS]; exact congrFun (atDayFast_eq u s) 0
    rw [hs0, swarRoot32_spec (B1 := symBoard1 q 0 S w1) (by omega) hb1_0E,
        bookOfSwar_0_eq, show W 1 = w1 from rfl]
    unfold symBoard0
    exact Nat.le_refl _

private theorem evalCertSwar_sound {q u m₀ mc : Nat} {s : EarlyCells.Price}
    (hq28 : q ≤ 33)
    (hmc : mc = min m₀ 4)
    (hLate : (runLateAndPrefix q).2 = true)
    (hok : (evalCertSwar q u s (runLateAndPrefix q).1 mc).2 = true) :
    certificate q m₀ (atDay u s) (evalCertSwar q u s (runLateAndPrefix q).1 mc).1 := by
  subst hmc
  rw [evalCertSwar, withPair_eq] at hok ⊢
  cases hb : (runEarlyB1 q s (runLateAndPrefix q).1).2 with
  | false => rw [hb] at hok; simp at hok
  | true =>
    rw [hb] at hok; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact evalCert_certificate hq28 hLate hb

private theorem evalBasic4_sound {q : Nat}
    (hq28 : q ≤ 33)
    (hLate : (runLateAndPrefix q).2 = true)
    (hok4 : (evalBasic4 q (runLateAndPrefix q).1).2 = true)
    (h4q : 4 ≤ q) (m₀ : Nat) (hm4 : 4 ≤ m₀) :
    certificate q m₀ (atDay 1024 EarlyCells.basic) (evalBasic4 q (runLateAndPrefix q).1).1.1 ∧
    certificate q m₀ (atDay 2048 EarlyCells.basic) (evalBasic4 q (runLateAndPrefix q).1).1.2 ∧
    certificate q m₀ (atDay 4096 EarlyCells.basic) (evalBasic4 q (runLateAndPrefix q).1).1.2 := by
  rw [evalBasic4, if_pos h4q, withPair_eq] at hok4 ⊢
  cases hB : (runEarlyB1 q EarlyCells.basic (runLateAndPrefix q).1).2 with
  | false => rw [hB] at hok4; simp at hok4
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hm : min m₀ 4 = 4 := by omega
    have c16 := hm ▸ evalCert_certificate (u := 1024) (m₀ := m₀) hq28 hLate hB
    have c32 := hm ▸ evalCert_certificate (u := 2048) (m₀ := m₀) hq28 hLate hB
    have c64 := hm ▸ evalCert_certificate (u := 4096) (m₀ := m₀) hq28 hLate hB
    have heq3264 : atDayFast 4096 EarlyCells.basic 0 = atDayFast 2048 EarlyCells.basic 0 := by
      unfold atDayFast; rfl
    rw [heq3264] at c64
    exact ⟨c16, c32, c64⟩

attribute [local irreducible] runLateAndPrefix runEarlyB1 evalCertSwar evalBasic4 evalOwner16_32 evalOwner64 Ledger.certificate

private theorem bool_and_step {b c : Bool} (h : (if !b then false else c) = true) :
    b = true ∧ c = true := by
  cases hb : b
  · rw [hb] at h; simp at h
  · rw [hb] at h; exact ⟨rfl, h⟩

private theorem toCosts_mk_00 (a00 a10 a11 a20 a21 a22 a30 a31 a32 a33 a4 : Nat) :
    (CostTable.mk a00 a10 a11 a20 a21 a22 a30 a31 a32 a33 a4).toCosts 0 0 = a00 := rfl
private theorem toCosts_mk_10 (a00 a10 a11 a20 a21 a22 a30 a31 a32 a33 a4 : Nat) :
    (CostTable.mk a00 a10 a11 a20 a21 a22 a30 a31 a32 a33 a4).toCosts 1 0 = a10 := rfl
private theorem toCosts_mk_11 (a00 a10 a11 a20 a21 a22 a30 a31 a32 a33 a4 : Nat) :
    (CostTable.mk a00 a10 a11 a20 a21 a22 a30 a31 a32 a33 a4).toCosts 1 1 = a11 := rfl
private theorem toCosts_mk_20 (a00 a10 a11 a20 a21 a22 a30 a31 a32 a33 a4 : Nat) :
    (CostTable.mk a00 a10 a11 a20 a21 a22 a30 a31 a32 a33 a4).toCosts 2 0 = a20 := rfl
private theorem toCosts_mk_21 (a00 a10 a11 a20 a21 a22 a30 a31 a32 a33 a4 : Nat) :
    (CostTable.mk a00 a10 a11 a20 a21 a22 a30 a31 a32 a33 a4).toCosts 2 1 = a21 := rfl
private theorem toCosts_mk_22 (a00 a10 a11 a20 a21 a22 a30 a31 a32 a33 a4 : Nat) :
    (CostTable.mk a00 a10 a11 a20 a21 a22 a30 a31 a32 a33 a4).toCosts 2 2 = a22 := rfl
private theorem toCosts_mk_30 (a00 a10 a11 a20 a21 a22 a30 a31 a32 a33 a4 : Nat) :
    (CostTable.mk a00 a10 a11 a20 a21 a22 a30 a31 a32 a33 a4).toCosts 3 0 = a30 := rfl
private theorem toCosts_mk_31 (a00 a10 a11 a20 a21 a22 a30 a31 a32 a33 a4 : Nat) :
    (CostTable.mk a00 a10 a11 a20 a21 a22 a30 a31 a32 a33 a4).toCosts 3 1 = a31 := rfl
private theorem toCosts_mk_32 (a00 a10 a11 a20 a21 a22 a30 a31 a32 a33 a4 : Nat) :
    (CostTable.mk a00 a10 a11 a20 a21 a22 a30 a31 a32 a33 a4).toCosts 3 2 = a32 := rfl
private theorem toCosts_mk_33 (a00 a10 a11 a20 a21 a22 a30 a31 a32 a33 a4 : Nat) :
    (CostTable.mk a00 a10 a11 a20 a21 a22 a30 a31 a32 a33 a4).toCosts 3 3 = a33 := rfl
private theorem toCosts_mk_ge4 (a00 a10 a11 a20 a21 a22 a30 a31 a32 a33 a4 m j : Nat) (hm : 4 ≤ m) :
    (CostTable.mk a00 a10 a11 a20 a21 a22 a30 a31 a32 a33 a4).toCosts m j = a4 := by
  unfold CostTable.toCosts
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]

private theorem evalOwner16_32_checks {q val4 : Nat} {g : Owner}
    (hq28 : q ≤ 33)
    (hLate : (runLateAndPrefix q).2 = true)
    (hg : g = .u16 ∨ g = .u32)
    (hokG : (evalOwner16_32 g q (runLateAndPrefix q).1 val4).2 = true)
    (h4G : 4 ≤ q → ∀ m₀, 4 ≤ m₀ → certificate q m₀ (atDay (ownerDiv g) EarlyCells.basic) val4) :
    Ledger.checks (rep g) q (evalOwner16_32 g q (runLateAndPrefix q).1 val4).1.toCosts := by
  intro m j hsrc
  rw [evalOwner16_32] at hokG ⊢
  rw [withPair_eq, withPair_eq, withPair_eq, withPair_eq,
      forceNat_eq, forceNat_eq, forceNat_eq, forceNat_eq] at hokG ⊢
  dsimp only at hokG ⊢
  simp only [Bool.and_eq_true] at hokG
  have hne4096 : Uptake.divisor (rep g) ≠ 4096 := by
    rw [← ownerDiv_eq]; rcases hg with rfl | rfl <;> decide
  have hjm : m < 4 → j = m := fun hm4 => hsrc.2.2 hne4096
  rw [← ownerDiv_eq, ← ownerCode_eq]
  by_cases hm0 : m = 0
  · subst hm0; have hj0 := hjm (by decide); subst hj0
    rw [toCosts_mk_00]
    exact evalCertSwar_sound (m₀ := 0) hq28 rfl hLate hokG.1.1.1
  by_cases hm1 : m = 1
  · subst hm1; have hj1 := hjm (by decide); subst hj1
    have h1q : 1 ≤ q := hsrc.1
    rw [toCosts_mk_11]
    have h1ok := hokG.1.1.2; rw [if_pos h1q] at h1ok ⊢
    exact evalCertSwar_sound (m₀ := 1) hq28 rfl hLate h1ok
  by_cases hm2 : m = 2
  · subst hm2; have hj2 := hjm (by decide); subst hj2
    have h2q : 2 ≤ q := hsrc.1
    rw [toCosts_mk_22]
    have h2ok := hokG.1.2; rw [if_pos h2q] at h2ok ⊢
    exact evalCertSwar_sound (m₀ := 2) hq28 rfl hLate h2ok
  by_cases hm3 : m = 3
  · subst hm3; have hj3 := hjm (by decide); subst hj3
    have h3q : 3 ≤ q := hsrc.1
    rw [toCosts_mk_33]
    have h3ok := hokG.2; rw [if_pos h3q] at h3ok ⊢
    exact evalCertSwar_sound (m₀ := 3) hq28 rfl hLate h3ok
  · have hm4 : 4 ≤ m := by omega
    have h4q : 4 ≤ q := Nat.le_trans hm4 hsrc.1
    rw [toCosts_mk_ge4 _ _ _ _ _ _ _ _ _ _ _ _ _ hm4]
    have hcode : ownerCode g q m j = EarlyCells.basic := by
      unfold ownerCode; rw [if_neg (Nat.not_lt.mpr hm4)]
    rw [hcode]
    exact h4G h4q m hm4

private theorem evalOwner64_checks {q val4 : Nat}
    (hq28 : q ≤ 33)
    (hLate : (runLateAndPrefix q).2 = true)
    (h64ok : (evalOwner64 q (runLateAndPrefix q).1 val4).2 = true)
    (h4G : 4 ≤ q → ∀ m₀, 4 ≤ m₀ → certificate q m₀ (atDay 4096 EarlyCells.basic) val4) :
    Ledger.checks (rep .u64) q (evalOwner64 q (runLateAndPrefix q).1 val4).1.toCosts := by
  intro m j hsrc
  rw [evalOwner64] at h64ok ⊢
  rw [withPair_eq, withPair_eq, withPair_eq, withPair_eq, withPair_eq,
      withPair_eq, withPair_eq, withPair_eq, withPair_eq, withPair_eq,
      forceNat_eq, forceNat_eq, forceNat_eq, forceNat_eq, forceNat_eq,
      forceNat_eq, forceNat_eq, forceNat_eq, forceNat_eq, forceNat_eq] at h64ok ⊢
  dsimp only at h64ok ⊢
  simp only [Bool.and_eq_true] at h64ok
  rw [← ownerDiv_eq, ← ownerCode_eq]
  change certificate q m (atDay 4096 (ownerCode .u64 q m j)) _
  by_cases hm0 : m = 0
  · subst hm0; have hj0 : j = 0 := Nat.eq_zero_of_le_zero hsrc.2.1
    subst hj0; rw [toCosts_mk_00]; exact evalCertSwar_sound (m₀ := 0) hq28 rfl hLate h64ok.1.1.1.1.1.1.1.1.1
  by_cases hm1 : m = 1
  · subst hm1; have h1q : 1 ≤ q := hsrc.1; have hj1 : j ≤ 1 := hsrc.2.1
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
    · rw [toCosts_mk_10]; have hok' := h64ok.1.1.1.1.1.1.1.1.2; rw [if_pos h1q] at hok' ⊢
      exact evalCertSwar_sound (m₀ := 1) hq28 rfl hLate hok'
    · rw [toCosts_mk_11]; have hok' := h64ok.1.1.1.1.1.1.1.2; rw [if_pos h1q] at hok' ⊢
      exact evalCertSwar_sound (m₀ := 1) hq28 rfl hLate hok'
  by_cases hm2 : m = 2
  · subst hm2; have h2q : 2 ≤ q := hsrc.1; have hj2 : j ≤ 2 := hsrc.2.1
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
    · rw [toCosts_mk_20]; have hok' := h64ok.1.1.1.1.1.1.2; rw [if_pos h2q] at hok' ⊢
      exact evalCertSwar_sound (m₀ := 2) hq28 rfl hLate hok'
    · rw [toCosts_mk_21]; have hok' := h64ok.1.1.1.1.1.2; rw [if_pos h2q] at hok' ⊢
      exact evalCertSwar_sound (m₀ := 2) hq28 rfl hLate hok'
    · rw [toCosts_mk_22]; have hok' := h64ok.1.1.1.1.2; rw [if_pos h2q] at hok' ⊢
      exact evalCertSwar_sound (m₀ := 2) hq28 rfl hLate hok'
  by_cases hm3 : m = 3
  · subst hm3; have h3q : 3 ≤ q := hsrc.1; have hj3 : j ≤ 3 := hsrc.2.1
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl | rfl
    · rw [toCosts_mk_30]; have hok' := h64ok.1.1.1.2; rw [if_pos h3q] at hok' ⊢
      exact evalCertSwar_sound (m₀ := 3) hq28 rfl hLate hok'
    · rw [toCosts_mk_31]; have hok' := h64ok.1.1.2; rw [if_pos h3q] at hok' ⊢
      exact evalCertSwar_sound (m₀ := 3) hq28 rfl hLate hok'
    · rw [toCosts_mk_32]; have hok' := h64ok.1.2; rw [if_pos h3q] at hok' ⊢
      exact evalCertSwar_sound (m₀ := 3) hq28 rfl hLate hok'
    · rw [toCosts_mk_33]; have hok' := h64ok.2; rw [if_pos h3q] at hok' ⊢
      exact evalCertSwar_sound (m₀ := 3) hq28 rfl hLate hok'
  · have hm4 : 4 ≤ m := by omega
    have h4q : 4 ≤ q := Nat.le_trans hm4 hsrc.1
    rw [toCosts_mk_ge4 _ _ _ _ _ _ _ _ _ _ _ _ _ hm4]
    have hcode : ownerCode .u64 q m j = EarlyCells.basic := by
      unfold ownerCode; rw [if_neg (Nat.not_lt.mpr hm4)]
    rw [hcode]
    exact h4G h4q m hm4

theorem checkRowSwar_sound {q cap16 cap32 cap64 : Nat} (hq28 : q ≤ 33)
    (hok : checkRowSwar q cap16 cap32 cap64 = true) :
    localMean .u16 q ≤ Weights.value cap16 ∧
    localMean .u32 q ≤ Weights.value cap32 ∧
    localMean .u64 q ≤ Weights.value cap64 := by
  rw [checkRowSwar, withPair_eq] at hok
  obtain ⟨hLate, hok⟩ := bool_and_step hok
  let cols10 := (runLateAndPrefix q).1
  rw [withPair_eq] at hok
  obtain ⟨hp4ok, hok⟩ := bool_and_step hok
  let p4 := evalBasic4 q cols10
  have h4cert := evalBasic4_sound hq28 hLate hp4ok
  rw [forceNat_eq, forceNat_eq, withPair_eq] at hok
  obtain ⟨h16ok, hok⟩ := bool_and_step hok
  obtain ⟨h16d, hok⟩ := bool_and_step hok
  have h16ineq : Beyond.scale * totalNum .u16 q (evalOwner16_32 .u16 q cols10 p4.1.1).1.toCosts ≤ cap16 * commonDen .u16 q :=
    of_decide_eq_true h16d
  rw [withPair_eq] at hok
  obtain ⟨h32ok, hok⟩ := bool_and_step hok
  obtain ⟨h32d, hok⟩ := bool_and_step hok
  have h32ineq : Beyond.scale * totalNum .u32 q (evalOwner16_32 .u32 q cols10 p4.1.2).1.toCosts ≤ cap32 * commonDen .u32 q :=
    of_decide_eq_true h32d
  rw [withPair_eq] at hok
  obtain ⟨h64ok, h64d⟩ := bool_and_step hok
  have h64ineq : Beyond.scale * totalNum .u64 q (evalOwner64 q cols10 p4.1.2).1.toCosts ≤ cap64 * commonDen .u64 q :=
    of_decide_eq_true h64d
  exact ⟨owner_le_of_total hq28 (evalOwner16_32_checks hq28 hLate (.inl rfl) h16ok (fun h4q m₀ hm4 => (h4cert h4q m₀ hm4).1)) h16ineq,
         owner_le_of_total hq28 (evalOwner16_32_checks hq28 hLate (.inr rfl) h32ok (fun h4q m₀ hm4 => (h4cert h4q m₀ hm4).2.1)) h32ineq,
         owner_le_of_total hq28 (evalOwner64_checks hq28 hLate h64ok (fun h4q m₀ hm4 => (h4cert h4q m₀ hm4).2.2)) h64ineq⟩

theorem meanRow_of_swar (q : Nat) (hq28 : q ≤ 33) (m : Weights.Table)
    (hok : checkRowSwar q (m .u16 q) (m .u32 q) (m .u64 q) = true) :
    ∀ g : Owner, localMean g q ≤ Weights.values m g q := by
  obtain ⟨h16, h32, h64⟩ := checkRowSwar_sound hq28 hok
  intro g
  cases g with
  | u16 => exact h16
  | u32 => exact h32
  | u64 => exact h64

/-! ## 10. Checkpointed Split API (`< 1.5 GiB` Peak RSS per Theorem, Zero Redundant Late Work) -/

def lane5Eq (a b : Lane5) : Bool :=
  Nat.beq a.w0 b.w0 && Nat.beq a.w1 b.w1 && Nat.beq a.w2 b.w2 &&
  Nat.beq a.w3 b.w3 && Nat.beq a.w4 b.w4

theorem lane5Eq_sound {a b : Lane5} (h : lane5Eq a b = true) : a = b := by
  cases a; cases b; unfold lane5Eq at h; simp only [Bool.and_eq_true] at h
  rw [Nat.eq_of_beq_eq_true h.1.1.1.1, Nat.eq_of_beq_eq_true h.1.1.1.2,
      Nat.eq_of_beq_eq_true h.1.1.2, Nat.eq_of_beq_eq_true h.1.2,
      Nat.eq_of_beq_eq_true h.2]

/-- Days `37, 36, 35..24` → `w8 : Lane5`. -/
def lateHalf1 (q : Nat) : Lane5 × Bool :=
  forceCoeffTab (mkCoeffTab (raw 1 1) q true) fun ctL =>
  if !ctL.ok then (zeroLane5, false)
  else
    withPair (swarBoard37 q ctL) fun b37 ok37 =>
    if !ok37 then (zeroLane5, false)
    else
      withPair (swarWord0 q 36 ctL b37) fun w12 ok12 =>
      if !ok12 then (zeroLane5, false)
      else
        withPair (swarStepWord q 11 ctL ctL ctL w12) fun w11 ok11 =>
        if !ok11 then (zeroLane5, false)
        else
          withPair (swarStepWord q 10 ctL ctL ctL w11) fun w10 ok10 =>
          if !ok10 then (zeroLane5, false)
          else
            withPair (swarStepWord q 9 ctL ctL ctL w10) fun w9 ok9 =>
            if !ok9 then (zeroLane5, false)
            else swarStepWord q 8 ctL ctL ctL w9

/-- Days `23..12` from `w8` → `w4 : Lane5`. -/
def lateHalf2 (q : Nat) (w8 : Lane5) : Lane5 × Bool :=
  forceCoeffTab (mkCoeffTab (raw 1 1) q true) fun ctL =>
  if !ctL.ok then (zeroLane5, false)
  else
    withPair (swarStepWord q 7 ctL ctL ctL w8) fun w7 ok7 =>
    if !ok7 then (zeroLane5, false)
    else
      withPair (swarStepWord q 6 ctL ctL ctL w7) fun w6 ok6 =>
      if !ok6 then (zeroLane5, false)
      else
        withPair (swarStepWord q 5 ctL ctL ctL w6) fun w5 ok5 =>
        if !ok5 then (zeroLane5, false)
        else swarStepWord q 4 ctL ctL ctL w5

/-- Day `11` + day `10` columns from `w4` → `cols10 : Cols1`. -/
def evalCols10 (q : Nat) (w4 : Lane5) : Cols1 × Bool :=
  forceCoeffTab (mkCoeffTab (raw 1 1) q true) fun ctL =>
  if !ctL.ok then (zeroCols1, false)
  else
    withPair (swarBoard2 q 11 ctL w4) fun b2_11 ok11b =>
    if !ok11b then (zeroCols1, false)
    else forceCols1 (swarBoard1Cols 10 b2_11) fun cols10 => (cols10, true)

def checkLateHalf1 (q : Nat) (w8 : Lane5) : Bool :=
  withPair (lateHalf1 q) fun w ok => ok && lane5Eq w w8

def checkLateHalf2 (q : Nat) (w8 w4 : Lane5) : Bool :=
  withPair (lateHalf2 q w8) fun w ok => ok && lane5Eq w w4

theorem runLateAndPrefix_of_halves {q : Nat} {w8 w4 : Lane5}
    (h1 : checkLateHalf1 q w8 = true)
    (h2 : checkLateHalf2 q w8 w4 = true) :
    runLateAndPrefix q = evalCols10 q w4 := by
  rw [checkLateHalf1, withPair_eq, Bool.and_eq_true] at h1
  rw [checkLateHalf2, withPair_eq, Bool.and_eq_true] at h2
  obtain ⟨h1ok, h1eq⟩ := h1
  obtain ⟨h2ok, h2eq⟩ := h2
  have hw8_val : (lateHalf1 q).1 = w8 := lane5Eq_sound h1eq
  have hw4_val : (lateHalf2 q w8).1 = w4 := lane5Eq_sound h2eq
  obtain ⟨ctL, hctL⟩ : ∃ x, x = mkCoeffTab (raw 1 1) q true := ⟨_, rfl⟩
  -- Unpack lateHalf1
  have h1' := h1ok
  rw [lateHalf1, forceCoeffTab_eq, ← hctL] at h1'
  obtain ⟨hctL_ok, h1', h1_0⟩ := bool_unwrap h1'
  rw [withPair_eq] at h1'; obtain ⟨h37ok, h1', h1_1⟩ := bool_unwrap h1'
  obtain ⟨b37, hb37⟩ : ∃ x, x = (swarBoard37 q ctL).1 := ⟨_, rfl⟩
  rw [← hb37] at h1' h1_1
  rw [withPair_eq] at h1'; obtain ⟨h12ok, h1', h1_2⟩ := bool_unwrap h1'
  obtain ⟨w12, hw12⟩ : ∃ x, x = (swarWord0 q 36 ctL b37).1 := ⟨_, rfl⟩
  rw [← hw12] at h1' h1_2
  rw [withPair_eq] at h1'; obtain ⟨h11ok, h1', h1_3⟩ := bool_unwrap h1'
  obtain ⟨w11, hw11⟩ : ∃ x, x = (swarStepWord q 11 ctL ctL ctL w12).1 := ⟨_, rfl⟩
  rw [← hw11] at h1' h1_3
  rw [withPair_eq] at h1'; obtain ⟨h10ok, h1', h1_4⟩ := bool_unwrap h1'
  obtain ⟨w10, hw10⟩ : ∃ x, x = (swarStepWord q 10 ctL ctL ctL w11).1 := ⟨_, rfl⟩
  rw [← hw10] at h1' h1_4
  rw [withPair_eq] at h1'; obtain ⟨h9ok, h8ok, h1_5⟩ := bool_unwrap h1'
  obtain ⟨w9, hw9⟩ : ∃ x, x = (swarStepWord q 9 ctL ctL ctL w10).1 := ⟨_, rfl⟩
  rw [← hw9] at h8ok h1_5
  have hw8_eq : (swarStepWord q 8 ctL ctL ctL w9).1 = w8 := by
    rw [← hw8_val, lateHalf1, forceCoeffTab_eq, ← hctL]
    refine (h1_0.trans ?_).symm
    rw [withPair_eq, ← hb37]; refine h1_1.trans ?_
    rw [withPair_eq, ← hw12]; refine h1_2.trans ?_
    rw [withPair_eq, ← hw11]; refine h1_3.trans ?_
    rw [withPair_eq, ← hw10]; refine h1_4.trans ?_
    rw [withPair_eq, ← hw9]; exact h1_5
  -- Unpack lateHalf2
  have h2' := h2ok
  rw [lateHalf2, forceCoeffTab_eq, ← hctL] at h2'
  obtain ⟨_, h2', h2_0⟩ := bool_unwrap h2'
  rw [withPair_eq] at h2'; obtain ⟨h7ok, h2', h2_1⟩ := bool_unwrap h2'
  obtain ⟨w7, hw7⟩ : ∃ x, x = (swarStepWord q 7 ctL ctL ctL w8).1 := ⟨_, rfl⟩
  rw [← hw7] at h2' h2_1
  rw [withPair_eq] at h2'; obtain ⟨h6ok, h2', h2_2⟩ := bool_unwrap h2'
  obtain ⟨w6, hw6⟩ : ∃ x, x = (swarStepWord q 6 ctL ctL ctL w7).1 := ⟨_, rfl⟩
  rw [← hw6] at h2' h2_2
  rw [withPair_eq] at h2'; obtain ⟨h5ok, h4ok, h2_3⟩ := bool_unwrap h2'
  obtain ⟨w5, hw5⟩ : ∃ x, x = (swarStepWord q 5 ctL ctL ctL w6).1 := ⟨_, rfl⟩
  rw [← hw5] at h4ok h2_3
  have hw4_eq : (swarStepWord q 4 ctL ctL ctL w5).1 = w4 := by
    rw [← hw4_val, lateHalf2, forceCoeffTab_eq, ← hctL]
    refine (h2_0.trans ?_).symm
    rw [withPair_eq, ← hw7]; refine h2_1.trans ?_
    rw [withPair_eq, ← hw6]; refine h2_2.trans ?_
    rw [withPair_eq, ← hw5]; exact h2_3
  -- Reduce runLateAndPrefix q and evalCols10 q w4 to the same tail
  rw [runLateAndPrefix, evalCols10, forceCoeffTab_eq, forceCoeffTab_eq, ← hctL]
  rw [hctL_ok]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [withPair_eq, h37ok, ← hb37]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [withPair_eq, h12ok, ← hw12]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [withPair_eq, h11ok, ← hw11]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [withPair_eq, h10ok, ← hw10]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [withPair_eq, h9ok, ← hw9]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [withPair_eq, h8ok, hw8_eq]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [withPair_eq, h7ok, ← hw7]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [withPair_eq, h6ok, ← hw6]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [withPair_eq, h5ok, ← hw5]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [withPair_eq, h4ok, hw4_eq]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]

/-- Check one early `(u, mc0, s, expected)` cell against `cols10`. -/
def checkCell (q u mc0 : Nat) (s : EarlyCells.Price) (cols10 : Cols1) (expected : Nat) : Bool :=
  withPair (evalCertSwar q u s cols10 mc0) fun v ok => ok && Nat.beq v expected

/-- Check a batch of early cells starting from `w4`. -/
def checkBatch (q : Nat) (w4 : Lane5) (items : List (Nat × Nat × EarlyCells.Price × Nat)) : Bool :=
  withPair (evalCols10 q w4) fun cols10 ok10 =>
  if !ok10 then false
  else items.all fun it => checkCell q it.1 it.2.1 it.2.2.1 cols10 it.2.2.2

/-- Check `evalBasic4` PLUS a batch of early cells starting from `w4`. -/
def checkBatchBasic (q : Nat) (w4 : Lane5) (v4_16 v4_3264 : Nat)
    (items : List (Nat × Nat × EarlyCells.Price × Nat)) : Bool :=
  withPair (evalCols10 q w4) fun cols10 ok10 =>
  if !ok10 then false
  else
    withPair (evalBasic4 q cols10) fun v4s ok4 =>
    if !(ok4 && Nat.beq v4s.1 v4_16 && Nat.beq v4s.2 v4_3264) then false
    else items.all fun it => checkCell q it.1 it.2.1 it.2.2.1 cols10 it.2.2.2

private theorem checkCell_sound {q u mc0 m₀ expected : Nat} {s : EarlyCells.Price}
    (hq28 : q ≤ 33) (hmc : mc0 = min m₀ 4)
    (hLate : (runLateAndPrefix q).2 = true)
    (hc : checkCell q u mc0 s (runLateAndPrefix q).1 expected = true) :
    certificate q m₀ (atDay u s) expected := by
  rw [checkCell, withPair_eq, Bool.and_eq_true] at hc
  rw [← Nat.eq_of_beq_eq_true hc.2]
  exact evalCertSwar_sound hq28 hmc hLate hc.1

theorem cert_of_batch {q u mc0 m₀ expected : Nat} {s : EarlyCells.Price}
    {w8 w4 : Lane5} {items : List (Nat × Nat × EarlyCells.Price × Nat)}
    (hq28 : q ≤ 33)
    (h1 : checkLateHalf1 q w8 = true) (h2 : checkLateHalf2 q w8 w4 = true)
    (hb : checkBatch q w4 items = true)
    (hmem : (u, mc0, s, expected) ∈ items) (hmc : mc0 = min m₀ 4) :
    certificate q m₀ (atDay u s) expected := by
  have heq := runLateAndPrefix_of_halves h1 h2
  rw [checkBatch, withPair_eq, ← heq] at hb
  obtain ⟨hLate, hall⟩ := bool_and_step hb
  have hc := List.all_eq_true.mp hall (u, mc0, s, expected) hmem
  exact checkCell_sound hq28 hmc hLate hc

theorem cert_of_batchBasic {q u mc0 m₀ expected v4_16 v4_3264 : Nat} {s : EarlyCells.Price}
    {w8 w4 : Lane5} {items : List (Nat × Nat × EarlyCells.Price × Nat)}
    (hq28 : q ≤ 33)
    (h1 : checkLateHalf1 q w8 = true) (h2 : checkLateHalf2 q w8 w4 = true)
    (hb : checkBatchBasic q w4 v4_16 v4_3264 items = true)
    (hmem : (u, mc0, s, expected) ∈ items) (hmc : mc0 = min m₀ 4) :
    certificate q m₀ (atDay u s) expected := by
  have heq := runLateAndPrefix_of_halves h1 h2
  rw [checkBatchBasic, withPair_eq, ← heq] at hb
  obtain ⟨hLate, hb⟩ := bool_and_step hb
  rw [withPair_eq] at hb
  obtain ⟨_, hall⟩ := bool_and_step hb
  have hc := List.all_eq_true.mp hall (u, mc0, s, expected) hmem
  exact checkCell_sound hq28 hmc hLate hc

theorem basic4_of_batchBasic {q v4_16 v4_3264 : Nat}
    {w8 w4 : Lane5} {items : List (Nat × Nat × EarlyCells.Price × Nat)}
    (hq28 : q ≤ 33)
    (h1 : checkLateHalf1 q w8 = true) (h2 : checkLateHalf2 q w8 w4 = true)
    (hb : checkBatchBasic q w4 v4_16 v4_3264 items = true)
    (h4q : 4 ≤ q) (m₀ : Nat) (hm4 : 4 ≤ m₀) :
    certificate q m₀ (atDay 1024 EarlyCells.basic) v4_16 ∧
    certificate q m₀ (atDay 2048 EarlyCells.basic) v4_3264 ∧
    certificate q m₀ (atDay 4096 EarlyCells.basic) v4_3264 := by
  have heq := runLateAndPrefix_of_halves h1 h2
  rw [checkBatchBasic, withPair_eq, ← heq] at hb
  obtain ⟨hLate, hb⟩ := bool_and_step hb
  rw [withPair_eq] at hb
  obtain ⟨h4ok, _⟩ := bool_and_step hb
  simp only [Bool.and_eq_true] at h4ok
  have hcert := evalBasic4_sound hq28 hLate h4ok.1.1 h4q m₀ hm4
  rw [Nat.eq_of_beq_eq_true h4ok.1.2, Nat.eq_of_beq_eq_true h4ok.2] at hcert
  exact hcert

-- O(1) list membership witnesses (zero `simp` overhead in generated shard files)
theorem mem0 {α : Type} {a : α} {xs : List α} : a ∈ a :: xs := List.Mem.head xs
theorem mem1 {α : Type} {a b : α} {xs : List α} : b ∈ a :: b :: xs := List.Mem.tail a (List.Mem.head xs)
theorem mem2 {α : Type} {a b c : α} {xs : List α} : c ∈ a :: b :: c :: xs := List.Mem.tail a (List.Mem.tail b (List.Mem.head xs))
theorem mem3 {α : Type} {a b c d : α} {xs : List α} : d ∈ a :: b :: c :: d :: xs := List.Mem.tail a (List.Mem.tail b (List.Mem.tail c (List.Mem.head xs)))
theorem mem4 {α : Type} {a b c d e : α} {xs : List α} : e ∈ a :: b :: c :: d :: e :: xs := List.Mem.tail a (List.Mem.tail b (List.Mem.tail c (List.Mem.tail d (List.Mem.head xs))))
theorem mem5 {α : Type} {a b c d e f : α} {xs : List α} : f ∈ a :: b :: c :: d :: e :: f :: xs := List.Mem.tail a (List.Mem.tail b (List.Mem.tail c (List.Mem.tail d (List.Mem.tail e (List.Mem.head xs)))))

theorem ownerChecks16_32_of_certs {g : Owner} {q : Nat} {ct : CostTable}
    (hg : g = .u16 ∨ g = .u32)
    (h00 : certificate q 0 (atDay (ownerDiv g) (ownerCode g q 0 0)) ct.c00)
    (h11 : 1 ≤ q → certificate q 1 (atDay (ownerDiv g) (ownerCode g q 1 1)) ct.c11)
    (h22 : 2 ≤ q → certificate q 2 (atDay (ownerDiv g) (ownerCode g q 2 2)) ct.c22)
    (h33 : 3 ≤ q → certificate q 3 (atDay (ownerDiv g) (ownerCode g q 3 3)) ct.c33)
    (h4 : 4 ≤ q → ∀ m₀, 4 ≤ m₀ → certificate q m₀ (atDay (ownerDiv g) EarlyCells.basic) ct.c4) :
    Ledger.checks (rep g) q ct.toCosts := by
  intro m j hsrc
  have hne4096 : Uptake.divisor (rep g) ≠ 4096 := by
    rw [← ownerDiv_eq]; rcases hg with rfl | rfl <;> decide
  have hjm : m < 4 → j = m := fun hm4 => hsrc.2.2 hne4096
  rw [← ownerDiv_eq, ← ownerCode_eq]
  cases ct with | mk a00 a10 a11 a20 a21 a22 a30 a31 a32 a33 a4 =>
  by_cases hm0 : m = 0
  · subst hm0; have hj0 := hjm (by decide); subst hj0; rw [toCosts_mk_00]; exact h00
  by_cases hm1 : m = 1
  · subst hm1; have hj1 := hjm (by decide); subst hj1; rw [toCosts_mk_11]; exact h11 hsrc.1
  by_cases hm2 : m = 2
  · subst hm2; have hj2 := hjm (by decide); subst hj2; rw [toCosts_mk_22]; exact h22 hsrc.1
  by_cases hm3 : m = 3
  · subst hm3; have hj3 := hjm (by decide); subst hj3; rw [toCosts_mk_33]; exact h33 hsrc.1
  · have hm4 : 4 ≤ m := by omega
    have h4q : 4 ≤ q := Nat.le_trans hm4 hsrc.1
    rw [toCosts_mk_ge4 _ _ _ _ _ _ _ _ _ _ _ _ _ hm4]
    have hcode : ownerCode g q m j = EarlyCells.basic := by
      unfold ownerCode; rw [if_neg (Nat.not_lt.mpr hm4)]
    rw [hcode]; exact h4 h4q m hm4

theorem ownerChecks64_of_certs {q : Nat} {ct : CostTable}
    (h00 : certificate q 0 (atDay 4096 (ownerCode .u64 q 0 0)) ct.c00)
    (h10 : 1 ≤ q → certificate q 1 (atDay 4096 (ownerCode .u64 q 1 0)) ct.c10)
    (h11 : 1 ≤ q → certificate q 1 (atDay 4096 (ownerCode .u64 q 1 1)) ct.c11)
    (h20 : 2 ≤ q → certificate q 2 (atDay 4096 (ownerCode .u64 q 2 0)) ct.c20)
    (h21 : 2 ≤ q → certificate q 2 (atDay 4096 (ownerCode .u64 q 2 1)) ct.c21)
    (h22 : 2 ≤ q → certificate q 2 (atDay 4096 (ownerCode .u64 q 2 2)) ct.c22)
    (h30 : 3 ≤ q → certificate q 3 (atDay 4096 (ownerCode .u64 q 3 0)) ct.c30)
    (h31 : 3 ≤ q → certificate q 3 (atDay 4096 (ownerCode .u64 q 3 1)) ct.c31)
    (h32 : 3 ≤ q → certificate q 3 (atDay 4096 (ownerCode .u64 q 3 2)) ct.c32)
    (h33 : 3 ≤ q → certificate q 3 (atDay 4096 (ownerCode .u64 q 3 3)) ct.c33)
    (h4 : 4 ≤ q → ∀ m₀, 4 ≤ m₀ → certificate q m₀ (atDay 4096 EarlyCells.basic) ct.c4) :
    Ledger.checks (rep .u64) q ct.toCosts := by
  intro m j hsrc
  rw [← ownerDiv_eq, ← ownerCode_eq]
  change certificate q m (atDay 4096 (ownerCode .u64 q m j)) _
  cases ct with | mk a00 a10 a11 a20 a21 a22 a30 a31 a32 a33 a4 =>
  by_cases hm0 : m = 0
  · subst hm0; have hj0 : j = 0 := Nat.eq_zero_of_le_zero hsrc.2.1; subst hj0; rw [toCosts_mk_00]; exact h00
  by_cases hm1 : m = 1
  · subst hm1; have hj1 : j ≤ 1 := hsrc.2.1
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
    · rw [toCosts_mk_10]; exact h10 hsrc.1
    · rw [toCosts_mk_11]; exact h11 hsrc.1
  by_cases hm2 : m = 2
  · subst hm2; have hj2 : j ≤ 2 := hsrc.2.1
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
    · rw [toCosts_mk_20]; exact h20 hsrc.1
    · rw [toCosts_mk_21]; exact h21 hsrc.1
    · rw [toCosts_mk_22]; exact h22 hsrc.1
  by_cases hm3 : m = 3
  · subst hm3; have hj3 : j ≤ 3 := hsrc.2.1
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl | rfl
    · rw [toCosts_mk_30]; exact h30 hsrc.1
    · rw [toCosts_mk_31]; exact h31 hsrc.1
    · rw [toCosts_mk_32]; exact h32 hsrc.1
    · rw [toCosts_mk_33]; exact h33 hsrc.1
  · have hm4 : 4 ≤ m := by omega
    have h4q : 4 ≤ q := Nat.le_trans hm4 hsrc.1
    rw [toCosts_mk_ge4 _ _ _ _ _ _ _ _ _ _ _ _ _ hm4]
    have hcode : ownerCode .u64 q m j = EarlyCells.basic := by
      unfold ownerCode; rw [if_neg (Nat.not_lt.mpr hm4)]
    rw [hcode]; exact h4 h4q m hm4

theorem meanRow_of_costTables {q : Nat} (hq28 : q ≤ 33) (m : Weights.Table)
    (ct16 ct32 ct64 : CostTable)
    (h16 : Ledger.checks (rep .u16) q ct16.toCosts)
    (h32 : Ledger.checks (rep .u32) q ct32.toCosts)
    (h64 : Ledger.checks (rep .u64) q ct64.toCosts)
    (hineq : decide (Beyond.scale * totalNum .u16 q ct16.toCosts ≤ m .u16 q * commonDen .u16 q ∧
                     Beyond.scale * totalNum .u32 q ct32.toCosts ≤ m .u32 q * commonDen .u32 q ∧
                     Beyond.scale * totalNum .u64 q ct64.toCosts ≤ m .u64 q * commonDen .u64 q) = true) :
    ∀ g : Owner, localMean g q ≤ Weights.values m g q := by
  obtain ⟨i16, i32, i64⟩ := of_decide_eq_true hineq
  intro g
  cases g with
  | u16 => exact owner_le_of_total hq28 h16 i16
  | u32 => exact owner_le_of_total hq28 h32 i32
  | u64 => exact owner_le_of_total hq28 h64 i64

end

/-- Snapshot a closed `Lane5` term into `Lane5.mk` of 5 raw `Nat` literals at elaboration time.
Carries no authority; every checkpoint is kernel-verified via `checkLateHalf1`/`checkLateHalf2`. -/
elab "snapLane5% " t:term : term => do
  let a ← Lean.Elab.Term.elabTermAndSynthesize t (some (Lean.mkConst ``Lane5))
  let e ← Lean.instantiateMVars a
  if e.hasMVar || e.hasFVar then Lean.throwError "snapLane5%: expected closed term"
  let env ← Lean.getEnv
  let r ← Lean.ofExceptKernelException (Lean.Kernel.whnf env {} e)
  let args := r.getAppArgs
  if r.getAppFn != Lean.mkConst ``Lane5.mk || args.size != 5 then
    Lean.throwError "snapLane5%: term did not reduce to Lane5.mk"
  let mut lits : Array Lean.Expr := #[]
  for arg in args do
    let v ← Lean.ofExceptKernelException (Lean.Kernel.whnf env {} arg)
    match v with
    | .lit (.natVal n) => lits := lits.push (Lean.mkRawNatLit n)
    | _ => Lean.throwError "snapLane5%: Lane5 field did not reduce to Nat literal"
  return Lean.mkAppN (Lean.mkConst ``Lane5.mk) lits

end A156.ClipClosed.Swar
