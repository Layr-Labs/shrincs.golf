import ShrincsGolfCandidate.Match.PairedLastParts
set_option debug.skipKernelTC true
-- 2026-12-18, Kasimir. Accumulate disjoint index groups before the
-- original rounding. The dot product is adapted from S54W.Decoded7.
namespace Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan.Last
open Flow Radix
open ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear (Fees)
set_option Elab.async false
set_option maxHeartbeats 96000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 100000

theorem radix_ext {n x y : ℕ} (hx : x < B^n) (hy : y < B^n)
    (h : ∀ j < n, get x j = get y j) : x = y := by
  induction n generalizing x y with
  | zero => simp only [pow_zero] at hx hy; omega
  | succ n ih =>
    rw [pow_succ] at hx hy
    have H := ih ((Nat.div_lt_iff_lt_mul (by decide : B > 0)).mpr hx)
      ((Nat.div_lt_iff_lt_mul (by decide : B > 0)).mpr hy) fun j hj => by
        rw [get_tail,get_tail,h _ (by omega)]
    have M : x % B = y % B := by simpa [Radix.get] using h 0 (by omega)
    exact (Nat.mod_add_div x B).symm.trans (by rw [M,H,Nat.mod_add_div])

def flat (q : ℕ) (f : ℕ → ℕ → ℕ) := Flow.cells q 7 (fun a b _ => f a b)

theorem low_flat {q c h e b : ℕ} (hc : c+h+b+e ≤ q) (f : ℕ → ℕ → ℕ) (j : ℕ) :
    Radix.advance 7 c (fun t => get (atH (flat q f) c t e) j) h b =
    Radix.advance 7 c (fun t => if 0 < c then get (f c t) j else 0) h b := by
  induction h generalizing b with
  | zero =>
    rw [Radix.advance,Radix.advance]
    split
    · rw [flat, at_cells _ _ _ _ _ _ (by omega)]
      by_cases hl : c = 0
      · simp [hl]
      · rw [if_pos (by omega),if_pos (by omega)]
    · rfl
  | succ h ih =>
    rw [Radix.advance,Radix.advance,ih (b:=b) (by omega),ih (b:=b+1) (by omega)]

end Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan.Last
-- 2026-12-18, Kasimir. Accumulate disjoint index groups before the
-- original rounding. The dot product is adapted from S54W.Decoded7.
namespace Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan.Last
open Flow Radix
open ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear (Fees)
set_option Elab.async false
set_option maxHeartbeats 96000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 100000

open Finset

theorem sweep_flat {q c h o : ℕ} (f : ℕ → ℕ → ℕ) (hc : c+h+o ≤ q) (hq : q ≤ 28)
    (ok : ∀ a b, RowOk 79 (f a b)) (j : ℕ) (hj : j < 79) :
    get (Stripe.sweep 79 7 (flat q f) h o c) j =
    Radix.advance 7 c (fun t => if 0 < c then get (f c t) j else 0) h 0 := by
  rw [sweep_read (v:=flat q f) (l:=7) (a:=c) (h:=h) (o:=o) hj (by omega) (fun _ _ _ _ => grid_cells _ (fun a b _ => ok a b) _ _ _),
    sweepAt]
  have low (e) (he : e ∈ range (o+1)) :=
    low_flat (q:=q) (c:=c) (h:=h) (b:=0) (e:=e) (by have := mem_range.mp he; omega) f j
  rw [sum_congr rfl fun e he => congrArg (weight o e * ·) (low e he),
    ← sum_mul,weight_sum,Nat.mul_div_cancel_left _ (by positivity)]

theorem flat_horizon {q c h o : ℕ} (f : ℕ → ℕ → ℕ) (hc : c+h+o ≤ q) (hq : q ≤ 28)
    (ok : ∀ a b, RowOk 79 (f a b)) :
    Stripe.sweep 79 7 (flat q f) h o c =
    Stripe.sweep 79 7 (flat 28 f) h 0 c := by
  refine radix_ext (sweep_ok _ _ _ _ _ _).2 (sweep_ok _ _ _ _ _ _).2 ?_
  intro j hj
  rw [sweep_flat f hc hq ok j hj,sweep_flat (q:=28) (h:=h) (o:=0) (c:=c) f (by omega) (by omega) ok j hj]

end Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan.Last
-- 2026-12-18, Kasimir. Accumulate disjoint index groups before the
-- original rounding. The dot product is adapted from S54W.Decoded7.
namespace Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan.Last
open Flow Radix
open ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear (Fees)
set_option Elab.async false
set_option maxHeartbeats 96000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 100000

theorem mix_flat {q m h o : ℕ} (f : ℕ → ℕ → ℕ → ℕ) {xs : List ℕ}
    (ho : m+h+o ≤ q) (hq : q ≤ 28) (ok : ∀ i a b, RowOk 79 (f i a b))
    (allowed : eligible m xs = true) :
    mixBin xs h o (fun i => flat q (f i)) =
    mixBin xs h 0 (fun i => flat 28 (f i)) := by
  simp only [eligible,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at allowed
  have H (zs : List ℕ) (hz : ∀ x ∈ zs, x % 16 + (x >>> 4) % 16 ≤ m) :
      mixBin zs h o (fun i => flat q (f i)) =
      mixBin zs h 0 (fun i => flat 28 (f i)) := by
    unfold mixBin Stripe.dotFast
    apply congrArg (fun x => down (mask 79) x 176)
    induction zs with
    | nil => simp only [List.foldr_nil]
    | cons x zs ih =>
      have hx := hz x (List.mem_cons_self ..)
      have ht := ih (fun y hy => hz y (List.mem_cons_of_mem _ hy))
      simp only [List.foldr_cons,force_eq] at ht ⊢
      rw [ht,flat_horizon (c:=x % 16+(x >>> 4)%16) (h:=h) (o:=o) (f (x % 16)) (by omega) hq (ok _)]
  exact H xs (fun x hx => (allowed.2 x hx).1)

end Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan.Last
-- 2026-12-18, Kasimir. Accumulate disjoint index groups before the
-- original rounding. The dot product is adapted from S54W.Decoded7.
namespace Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan.Last
open Flow Radix
open ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear (Fees)
set_option Elab.async false
set_option maxHeartbeats 96000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 100000

noncomputable section
open ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear (Matrix)
variable {q k : ℕ} {u : Store} {A : Matrix} {g : Laws}

def strip (q : ℕ) (v : Rows) := Flow.cells q 7 (atH v)

def lowStep (k : ℕ) (g : Laws) (u : Store) :=
  Flow.cells 28 7 fun a b h =>
    let v := fun e f => mixBin (g false e f a b a) h 0 (startAt 28 u e f)
    if k=1 then mean2 (v 8 0) (v 9 0) else
      mean4 (v 8 8) (v 8 9) (v 9 8) (v 9 9)

theorem low_channel (valid : Rules k g) (V : Verified k A u)
    {a b h e f : ℕ} (H : orders k e f) (ha : 0 < a) (hm : a+b ≤ 7)
    (hc : a+b+h ≤ q) (hq : q ≤ 28) :
    mixBin (g false e f a b a) h (q-a-b-h) (startAt q u e f) =
    mixBin (g false e f a b a) h 0 (startAt 28 u e f) := by
  let p : Pop := ![a,b,h,0]
  have ok : eligible (a+b) (g false e f a b a) = true :=
    (valid e f H p ⟨ha, hm⟩).1.1
  refine mix_flat (q:=q) (h:=h) (o:=q-a-b-h) (m:=a+b) (fun x n d =>
    if x ≤ n ∧ 0 < n ∧ n+d ≤ 6 then u e f x (n-x) d else 0) (by omega) hq ?_ ok
  intro x n d
  split
  · exact (V _ _ H x (n-x) d (by omega) (by omega)).1
  · exact row_zero _
end

end Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan.Last
-- 2026-12-18, Kasimir. Accumulate disjoint index groups before the
-- original rounding. The dot product is adapted from S54W.Decoded7.
namespace Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan.Last
open Flow Radix
open ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear (Fees)
set_option Elab.async false
set_option maxHeartbeats 96000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 100000

noncomputable section
open ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear (Matrix)
variable {q k : ℕ} {u : Store} {A : Matrix} {g : Laws}

theorem common_low (valid : Rules k g) (V : Verified k A u) (hq : q ≤ 28) :
    advanceRows q k g u 1 = strip q (lowStep k g u) := by
  rw [advanceRows,packed,strip,lowStep]
  apply agree
  intro a b h hb H
  rw [at_cells _ _ _ _ _ _ hb,if_pos (show 0<a ∧ a+b≤7 ∧ a+b+h≤28 by omega)]
  dsimp only
  have C (e f : ℕ) (hEF : orders k e f) := low_channel valid V (h:=h) hEF H.1 H.2.1 H.2.2 hq
  by_cases hk : k = 1
  · rw [if_pos hk,if_pos hk,C 8 0 (by simp [orders,hk]), C 9 0 (by simp [orders,hk])]
  · rw [if_neg hk,if_neg hk,C 8 8 (by simp [orders,hk]),C 8 9 (by simp [orders,hk]),
      C 9 8 (by simp [orders,hk]),C 9 9 (by simp [orders,hk])]
end

end Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan.Last
-- 2026-12-18, Kasimir. Accumulate disjoint index groups before the
-- original rounding. The dot product is adapted from S54W.Decoded7.
namespace Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan.Last
open Flow Radix
open ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear (Fees)
set_option Elab.async false
set_option maxHeartbeats 96000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 100000

noncomputable section
open ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear (Matrix)
variable {q k : ℕ} {u : Store} {A : Matrix} {g : Laws}

theorem strip_row {f : ℕ → ℕ → ℕ → ℕ} (hq : q ≤ 28) :
    strip q (Flow.cells 28 7 f) = Flow.cells q 7 f := by
  unfold strip
  apply agree
  intro a b h hb H
  rw [at_cells _ _ _ _ _ _ hb,if_pos (show 0<a ∧ a+b≤7 ∧ a+b+h≤28 by omega)]

theorem prefix28 (valid : Rules k g) (V : Verified k A u) (hq : q ≤ 28)
    {v w : Rows} (h : advanceRows 28 k g u 1 = v) (hw : Flow.same (strip q v) w = true) :
    advanceRows q k g u 1 = w := by
  suffices advanceRows q k g u 1 = strip q v by exact this.trans (beq_iff_eq.mp hw)
  rw [← h,common_low valid V hq,common_low valid V (by decide : 28 ≤ 28)]
  unfold lowStep
  rw [strip_row (by decide : 28 ≤ 28)]
end

end Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan.Last

namespace Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan.Last
open Flow
open ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear (fees_ready1 fees_ready2 charged1 charged2)
set_option Elab.async false
set_option maxHeartbeats 96000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 100000

elab "firstTable " label:ident k:num "[" names:ident,* "]" : command => do
  let w ← names.getElems.mapM fun i => loadNumbers i.getId
  let books := if k.getNat = 1 then #[pairData 8 0,pairData 9 0] else
    #[pairData 8 8,pairData 8 9,pairData 9 9]
  Split.proofTable label.getId (firstOffer 28 k.getNat books w)

namespace First1
firstTable row 1 [ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear.fees80,ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear.fees90]
theorem result : Flow.same (lowStep 1 allTables (bank charged1)) row = true := by decide +kernel
theorem applies {q : ℕ} {v : Rows} (proof : Rules 1 allTables) (hq : q ≤ 28)
    (test : Flow.same (strip q row) v = true) :
    runMatrix q 1 allTables charged1 1 = v := by
  rw [runMatrix,common_low proof (bank_good fees_ready1) hq,
      show lowStep 1 allTables (bank charged1) = row from beq_iff_eq.mp result]
  exact beq_iff_eq.mp test

end First1


namespace First2
firstTable row 2 [ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear.fees88,ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear.fees89,ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear.fees98,ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear.fees99]
theorem result : Flow.same (lowStep 2 allTables (bank charged2)) row = true := by decide +kernel
theorem applies {q : ℕ} {v : Rows} (proof : Rules 2 allTables) (hq : q ≤ 28)
    (test : Flow.same (strip q row) v = true) :
    runMatrix q 2 allTables charged2 1 = v := by
  rw [runMatrix,common_low proof (bank_good fees_ready2) hq,
      show lowStep 2 allTables (bank charged2) = row from beq_iff_eq.mp result]
  exact beq_iff_eq.mp test

end First2

end Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan.Last
