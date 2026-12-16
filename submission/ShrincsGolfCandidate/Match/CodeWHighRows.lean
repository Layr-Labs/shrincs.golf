-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.Match.CodeWHighLocal

/-! Cache the rounded owner and visitor weights once per book and power.
The generator proposes numerals only. Each book is checked field by field
against Local.rate, including the zero-owner column. -/
namespace Pair54.Row.Live.High.Cache
open ShrincsGolfCandidate.CodeW Flow
set_option Elab.async false
set_option maxHeartbeats 30000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 100000

/-- Sum powers of the linear forms on a single face. -/
def powers (n : Nat) (xs : List (Int × Nat)) : Array Int := Id.run do
  let mut out := Array.replicate (n+1) (0 : Int)
  for (c,x) in xs do
    let mut z := c
    for i in [:n+1] do
      out := out.modify i (· + z)
      if i < n then z := z*x
  return out

/-- Inclusion-exclusion over missing leaves, grouped by the two kinds
of leaves within each sibling subtree. -/
def guests (n t X Y S : Nat) : List (Int × Nat) := Id.run do
  let mut terms := [((1:Int), X+(t-1)*Y+(n-t))]
  for d in [:n.log2] do
    if S.testBit d then
      let h := n >>> (d+1)
      let b := t >>> (d+1)
      terms := terms.flatMap fun (c,x) =>
        (List.range (b+1)).flatMap fun i =>
          (List.range (h-b+1)).filterMap fun j =>
            if i+j = 0 then none else
            some (c * (-1)^(i+j+1) * choose b i * choose (h-b) j, x-i*Y-j)
  return terms

/-- A face specifies the depths with strict cutoffs. The last axis
has length one in the three-coordinate middle law. -/
def forms (T : P512G.T4) (k n t X Y : Nat) : Array (List (Int × Nat)) := Id.run do
  let f := CDF.read T
  let A := T.length - 1
  let B := T[0]!.length - 1
  let C := (T[0]!)[0]!.length - 1
  let D := ((T[0]!)[0]!)[0]!.length - 1
  let mut out := Array.replicate (2*n) []
  let diff (g : Nat → Int) (x : Nat) := g x - g (x+1)
  for x in [:A+1] do
    for y in [:B+1] do
      for z in [:C+1] do
        for l in [:D+1] do
          let dx := diff (fun i => diff (fun j => diff (fun p =>
            diff (fun u => (↑(f i j p u ^ k) : Int)) l) z) y) x
          if dx != 0 then
            let S := (if x < A then 1 else 0) + (if y < B then 2 else 0) +
              (if z < C then 4 else 0) + (if l < D then 8 else 0)
            let mut u := (f x y z l)*X
            let w := #[f A B C D, f x B C D, f x y C D, f x y z D]
            for d in [:n.log2] do
              if !S.testBit d then
                let h := n >>> (d+1)
                let b := t >>> (d+1)
                u := u + w[d]!*(b*Y+(h-b))
            out := out.modify S ((dx,u) :: ·)
  return out

/- For a group of size m, row i contains m+1-i entries. Store the
rounded numerator in 177 bits so that 2^176 itself fits. -/
def slot (m i j : Nat) := (2*m+3-i)*i/2+j

def propose (book k : Nat) : Rows := Id.run do
  let mid := book == 4
  let T := match book with
    | 0 => Head0.ranks
    | 1 => Split.ranks0
    | 2 => Split.ranks1
    | 3 => Head1.ranks
    | _ => PWL.TT.map fun xs => xs.map fun ys => ys.map fun v => [v]
  let n := if mid then 8 else 16
  let t := if mid then 1 else if book = 0 then 4 else 2
  let N := if mid then 255 else 512
  let L := if book = 0 then 18 else 12
  let X := if mid then 2^160 else 2^256
  let Y := if mid then 0 else X^19
  let P := (forms T k n t X Y).map (powers L)
  let V := (Array.range n).map fun S => powers L (guests n t X Y S)
  let mut rows := #[]
  for m in [:L+1] do
    let mut line := #[]
    for a in [:m+1] do
      let mut z : Int := 0
      for S in [:n] do z := z + (P[S]!)[a]! * (V[S]!)[m-a]!
      let den := N^(a+k)*n^m
      let mut v := 0
      for i in [:m+1] do
        if a+i > 0 then
          for j in [:(if mid then 1 else m+1-i)] do
            let c := (z.toNat >>> (X.log2*(i+19*j))) % X
            let u := (c*2^176 + den-1)/den
            v := v + (u <<< (177*(if mid then i else slot m i j)))
      line := line.push v
    rows := rows.push line.toList
  return rows.toList

elab "localRows " id:ident b:num k:num : command =>
  Split.proofTable id.getId (propose b.getNat k.getNat)

noncomputable section
open Local
def scan (n : Nat) (f : Nat → Bool) :=
  Nat.rec (motive := fun _ => Bool) true (fun i v => v && f i) n

def entry (T : Rows) (m a : Nat) := Up.fetch (Up.fetch T m []) a 0
def cell (r : Fin 15) (m v i j : Nat) :=
  End.field 177 v (if r.val < 2 then slot m i j else i)

def matchesRow (T : Rows) (U k : Nat) (s : Bool) (r : Fin 15) :=
  scan (cutoff r+1) fun m => scan (m+1) fun a => force (m-a) fun b =>
    force (entry T m a) fun v =>
      scan (m+1) fun i => scan (if r.val < 2 then m+1-i else 1) fun j =>
        Nat.beq (rate U s r a b k i j) (cell r m v i j)

localRows start1 0 1
theorem start1_ok : matchesRow start1 64 1 false 0 = true := by decide +kernel
localRows start2 0 2
theorem start2_ok : matchesRow start2 64 2 false 0 = true := by decide +kernel

localRows raw1 1 1
theorem raw1_ok : matchesRow raw1 16 1 false 1 = true := by decide +kernel
localRows raw2 1 2
theorem raw2_ok : matchesRow raw2 16 2 false 1 = true := by decide +kernel

localRows syn1 2 1
theorem syn1_ok : matchesRow syn1 16 1 true 1 = true := by decide +kernel
localRows syn2 2 2
theorem syn2_ok : matchesRow syn2 16 2 true 1 = true := by decide +kernel

localRows broad1 3 1
theorem broad1_ok : matchesRow broad1 64 1 false 1 = true := by decide +kernel
localRows broad2 3 2
theorem broad2_ok : matchesRow broad2 64 2 false 1 = true := by decide +kernel

localRows mid1 4 1
theorem mid1_ok : matchesRow mid1 32 1 false 2 = true := by decide +kernel
localRows mid2 4 2
theorem mid2_ok : matchesRow mid2 32 2 false 2 = true := by decide +kernel

open Up (Table plus ceilQ)
open Finset
variable {T : Rows} {r : Fin 15} {k q U a b m i j : ℕ} {s : Bool}

noncomputable def chooseRow (k : ℕ) (T₁ T₂ : Rows) := if k = 1 then T₁ else T₂

noncomputable def grid (U k : ℕ) (s : Bool) :=
  if U = 16 then
    if s then chooseRow k syn1 syn2 else chooseRow k raw1 raw2
  else chooseRow k broad1 broad2

noncomputable def times (w x : Nat) := cond (Nat.beq w 0) 0 (Nat.mul w x)

/- Specialize the two background draws to the support of their traffic
rows. Keep the ceiling after every draw as in Up.draws. -/
noncomputable def outside (w d : ℕ) (v : Table) (n : ℕ) : Table :=
  Nat.rec (motive := fun _ => Table) v (fun _ f a b e =>
    Nat.div (Nat.add (Nat.add
      (Nat.mul w (force (Nat.add e 1) (f a b))) (Nat.mul (Nat.sub d w) (f a b e)))
      (Nat.sub d 1)) d) n

noncomputable def low (w d : ℕ) (v : Table) (n : ℕ) : Table :=
  Nat.rec (motive := fun _ => Table) v (fun _ f a b e =>
    Nat.div (Nat.add (Nat.add (Nat.add
      (force (Nat.add b 1) (fun u => f a u e))
      (times w (force (Nat.add e 1) (f a b)))) (Nat.mul (Nat.sub d (Nat.add w 1)) (f a b e)))
      (Nat.sub d 1)) d) n

noncomputable def roll (w : Pop) (d : ℕ) (v : Table) (n : ℕ) : Table :=
  Nat.rec (motive := fun _ => Table) v (fun _ f a b e =>
    Nat.div (Nat.add (Nat.add (Nat.add (Nat.add
      (times (w 0) (force (Nat.add a 1) (fun u => f u b e)))
      (times (w 1) (force (Nat.add b 1) (fun u => f a u e))))
      (times (w 2) (force (Nat.add e 1) (f a b)))) (Nat.mul (w 3) (f a b e)))
      (Nat.sub d 1)) d) n

/- The row at (m,a) is shared by all background populations. -/
noncomputable def mixRow (r : Fin 15) (m x : ℕ) (v : Table) :=
  Nat.shiftRight (Nat.add (2^176-1) (plus (Nat.add m 1) fun i =>
    cond (Nat.ble r.val 1)
      (plus (Nat.sub (Nat.add m 1) i) fun j => Nat.mul (cell r m x i j) (v i 0 j))
      (Nat.mul (cell r m x i 0) (v i 0 0)))) 176

noncomputable def advance (q : ℕ) (r : Fin 15) (T : Rows) (v : Table) : Table := fun a b e =>
  let d := 2^roundL r.val
  cond (Nat.beq a 0 && Nat.ble (Nat.add b 1) d) 0 <|
  force (Nat.add a b) fun m => force (Nat.sub q (Nat.add m e)) fun o =>
    let f := outside (traffic r 3 2) d (low (traffic r 2 2) d v e) o
    cond (Nat.ble m (cutoff r))
      (mixRow r m (entry T m a) f)
      (roll (hits r) d f m 0 0 0)

noncomputable def suffixTable (q k n : ℕ) : Table :=
  Nat.rec (motive := fun _ => Table) (Local.last k)
    (fun _ f => advance q 2 (chooseRow k mid1 mid2) f) n

noncomputable def top (U q k : ℕ) (s : Bool) :=
  advance q 0 (chooseRow k start1 start2) (advance q 1 (grid U k s) (suffixTable q k 12))

noncomputable def price (U q k : ℕ) (s : Bool) :=
  roll (weights U) 64 (top U q k s) q 0 0 0

noncomputable def fee (U q k : ℕ) :=
  if U = 16 then ceilQ (3*price 16 q k true+5*price 16 q k false) 8
  else price U q k false

theorem scanned {f : Nat → Bool} (h : scan m f = true) (hi : i < m) : f i = true := by
  induction m with
  | zero => omega
  | succ m ih =>
    change (scan m f && f m) = true at h
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|e
    · exact hb
    · exact ih ha e

theorem rate_eq (h : matchesRow T U k s r = true) (hm : a+b ≤ cutoff r)
    (hi : i ≤ a+b) (hj : j < (if r.val < 2 then a+b+1-i else 1)) :
    rate U s r a b k i j = cell r (a+b) (entry T (a+b) a) i j := by
  unfold matchesRow at h
  have g := scanned h (Nat.lt_succ_of_le hm)
  have t := scanned g (show a < a+b+1 by omega)
  rw [Radix.force_eq,Nat.add_sub_cancel_left,Radix.force_eq] at t
  have u := scanned t (Nat.lt_succ_of_le hi)
  have z := scanned u hj
  rw [Nat.beq_eq] at z
  exact z

theorem times_eq (x y : ℕ) : times x y = x*y := by
  simp only [times,Bool.cond_eq_ite,Nat.beq_eq,Nat.mul_eq]
  split <;> simp_all

theorem roll_eq (w : Pop) (d : ℕ) (v : Table) (n : ℕ) :
    roll w d v n = Up.draws w d v n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext a b e
    simp only [roll,Up.draws,Radix.force_eq,times_eq,Up.term_eq,Nat.add_eq,Nat.mul_eq,
      Nat.sub_eq,ceilQ] at ih ⊢
    rw [ih]
    try rfl

theorem outside_eq (hr : r.val < 14) (v : Table) (n : ℕ) :
    outside (traffic r 3 2) (2^roundL r.val) v n =
    Up.draws (traffic r 3) (2^roundL r.val) v n := by
  let d := 2^roundL r.val
  let w := traffic r 3
  have hw : w 0 = 0 ∧ w 1 = 0 ∧ d - w 2 = w 3 := by
    unfold w d traffic roundL
    rw [if_pos hr]
    split_ifs <;> first | decide | omega
  induction n with
  | zero => rfl
  | succ n ih =>
    funext a b e
    change outside (w 2) d v (n+1) a b e = Up.draws w d v (n+1) a b e
    change outside (w 2) d v n = Up.draws w d v n at ih
    simp only [outside,Up.draws,Radix.force_eq,Up.term_eq,Nat.add_eq,Nat.mul_eq,
      Nat.sub_eq,ceilQ,hw.1,hw.2.1,hw.2.2,zero_mul,zero_add] at ih ⊢
    rw [ih]
    try rfl

theorem low_eq (hr : r.val < 14) (v : Table) (n : ℕ) :
    low (traffic r 2 2) (2^roundL r.val) v n =
    Up.draws (traffic r 2) (2^roundL r.val) v n := by
  let d := 2^roundL r.val
  let w := traffic r 2
  have hw : w 0 = 0 ∧ w 1 = 1 ∧ d - (w 2 + 1) = w 3 := by
    unfold w d traffic roundL
    rw [if_pos hr]
    split_ifs <;> first | decide | omega
  induction n with
  | zero => rfl
  | succ n ih =>
    funext a b e
    change low (w 2) d v (n+1) a b e = Up.draws w d v (n+1) a b e
    change low (w 2) d v n = Up.draws w d v n at ih
    simp only [low,Up.draws,Radix.force_eq,times_eq,Up.term_eq,Nat.add_eq,Nat.mul_eq,
      Nat.sub_eq,ceilQ,hw.1,hw.2.1,hw.2.2,zero_mul,one_mul,zero_add] at ih ⊢
    rw [ih]
    try rfl

theorem mixRow_eq (h : matchesRow T U k s r = true) (hm : a+b ≤ cutoff r) (v : Table) :
    mixRow r (a+b) (entry T (a+b) a) v =
    sumRow r (a+b) (rate U s r a b k) v := by
  have sh (x : ℕ) : Nat.shiftRight x 176 = x / 2^176 := Nat.shiftRight_eq_div_pow x _
  rw [mixRow,sh,sumRow,ceilQ,Nat.add_eq,add_comm (2^176-1)]
  congr 2
  rw [Up.plus_eq,Up.plus_eq]
  refine sum_congr rfl fun i hi => ?_
  have hi := Nat.le_of_lt_succ (mem_range.mp hi)
  simp only [Bool.cond_eq_ite,Nat.ble_eq,Nat.add_eq,Nat.sub_eq,Nat.mul_eq,Up.term_eq]
  by_cases hr : r.val < 2
  · rw [if_pos (show r.val ≤ 1 by omega),if_pos hr,Up.plus_eq,Up.plus_eq]
    refine sum_congr rfl fun j hj => ?_
    rw [rate_eq h hm hi (by rw [if_pos hr]; exact mem_range.mp hj : j < _)]
  · rw [if_neg (show ¬r.val ≤ 1 by omega),if_neg hr,
        rate_eq h hm hi (by rw [if_neg hr]; decide : 0 < _)]

theorem advance_eq (hr : r.val < 14) (h : matchesRow T U k s r = true) (v : Table) :
    advance q r T v = row U q k s r v := by
  funext a b e
  simp only [advance,row,Up.back,Radix.force_eq,roll_eq,outside_eq hr,low_eq hr,Bool.cond_eq_ite,Bool.and_eq_true,
    Nat.beq_eq,Nat.ble_eq,Nat.add_eq,Nat.sub_eq,Nat.add_one_le_iff]
  split
  · rfl
  split
  next hm => exact mixRow_eq h hm _
  next => rfl

theorem suffix_eq (hk : k = 1 ∨ k = 2) (n : ℕ) :
    suffixTable q k n = Local.middle q k n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change advance q 2 (chooseRow k mid1 mid2) (suffixTable q k n) =
      row 32 q k false 2 (Local.middle q k n)
    rw [ih]
    exact advance_eq (by decide : (2 : Fin 15).val < 14) (by rcases hk with rfl|rfl; exact mid1_ok; exact mid2_ok) _

theorem top_eq (hk : k = 1 ∨ k = 2) : top U q k s = Local.first U q k s := by
  have one : matchesRow (grid U k s) (if U = 16 then 16 else 64) k
      (if U = 16 then s else false) 1 = true := by
    by_cases h : U = 16
    · simp only [grid,h,if_true]
      cases s <;> rcases hk with rfl|rfl
      exacts [raw1_ok,raw2_ok,syn1_ok,syn2_ok]
    · simp only [grid,h,if_false]
      rcases hk with rfl|rfl
      exacts [broad1_ok,broad2_ok]
  have zero : matchesRow (chooseRow k start1 start2) 64 k false 0 = true := by
    rcases hk with rfl|rfl
    exacts [start1_ok,start2_ok]
  rw [top,Local.first,suffix_eq hk,advance_eq (by decide : (0 : Fin 15).val < 14) zero,
    advance_eq (by decide : (1 : Fin 15).val < 14) one,
    row_eq (V := U) (t := s) (r := 0) (.inl rfl)]
  by_cases h : U = 16
  · simp only [h,if_true]
  · simp only [h,if_false]
    rw [row_eq (V := U) (t := s) (r := 1) (.inr ⟨by decide,h⟩)]

theorem price_eq_start (hk : k = 1 ∨ k = 2) :
    price U q k s = start U q k s := by rw [price,roll_eq,top_eq hk,start]

theorem fee_eq (hk : k = 1 ∨ k = 2) : fee U q k = amount U q k := by
  simp only [fee,price_eq_start hk,amount]
  split
  next h => rw [h]
  next h => rw [wide_eq h,wide_eq h,ceilQ]; omega

open Local11 Window
abbrev Pass (q k : ℕ) :=
  (fee 16 q k ≤ (if k = 1 then (source7 0 q).mean * 2^48 else (source7 0 q).sec * 2^16)) ∧
  (fee 32 q k ≤ (if k = 1 then (source7 1 q).mean * 2^48 else (source7 1 q).sec * 2^16)) ∧
  (fee 64 q k ≤ (if k = 1 then (source7 2 q).mean * 2^48 else (source7 2 q).sec * 2^16))

/- The three estimates for each power share the same twelve middle
rounds. The two wide routes also share both head evaluations. -/
theorem check18_1 : Pass 18 1 := by decide +kernel
theorem check18_2 : Pass 18 2 := by decide +kernel
theorem check17_1 : Pass 17 1 := by decide +kernel
theorem check17_2 : Pass 17 2 := by decide +kernel
theorem check16_1 : Pass 16 1 := by decide +kernel
theorem check16_2 : Pass 16 2 := by decide +kernel
theorem check15_1 : Pass 15 1 := by decide +kernel
theorem check15_2 : Pass 15 2 := by decide +kernel
theorem check14_1 : Pass 14 1 := by decide +kernel
theorem check14_2 : Pass 14 2 := by decide +kernel
theorem check13_1 : Pass 13 1 := by decide +kernel
theorem check13_2 : Pass 13 2 := by decide +kernel
theorem check12_1 : Pass 12 1 := by decide +kernel
theorem check12_2 : Pass 12 2 := by decide +kernel
theorem check11_1 : Pass 11 1 := by decide +kernel
theorem check11_2 : Pass 11 2 := by decide +kernel
theorem check10_1 : Pass 10 1 := by decide +kernel
theorem check10_2 : Pass 10 2 := by decide +kernel
theorem check9_1 : Pass 9 1 := by decide +kernel
theorem check9_2 : Pass 9 2 := by decide +kernel

theorem checked (lo : 9 ≤ q) (hi : q ≤ 18) (hk : k = 1 ∨ k = 2) : Pass q k := by
  rcases hk with rfl|rfl <;> interval_cases q
  exacts [check9_1,check10_1,check11_1,check12_1,check13_1,check14_1,check15_1,check16_1,check17_1,check18_1,
    check9_2,check10_2,check11_2,check12_2,check13_2,check14_2,check15_2,check16_2,check17_2,check18_2]

theorem ceilings (hi : i < 3) (lo : 9 ≤ q) (hq : q ≤ 18) :
    marginal (owners i) q 1 ≤ Loss.units 200 (source7 i q).mean ∧
    marginal (owners i) q 2 ≤ Loss.units 232 (source7 i q).sec := by
  apply Local.ceilings_of hi
  · rw [← fee_eq (.inl rfl)]
    have h := checked lo hq (.inl rfl)
    interval_cases i
    exacts [h.1,h.2.1,h.2.2]
  · rw [← fee_eq (.inr rfl)]
    have h := checked lo hq (.inr rfl)
    interval_cases i
    exacts [h.1,h.2.1,h.2.2]

theorem live_of_rest
    (mom : ∀ i < 3, ∀ q, 19 ≤ q → q ≤ 28 →
      marginal (owners i) q 1 ≤ Loss.units 200 (source7 i q).mean ∧
      marginal (owners i) q 2 ≤ Loss.units 232 (source7 i q).sec)
    (loss : ∀ i < 3, ∀ q, 2 ≤ q → q ≤ 28 →
      Counts (source7 i q).fork (forkShare : Cost (owners i) q) ∧
      Counts (source7 i q).next2 (earlyShare : Cost (owners i) q) ∧
      Counts (source7 i q).next3 (lateShare : Cost (owners i) q)) : LiveMarginals :=
  Local.live_of_rest (fun i hi q lo up => by
    by_cases h : q ≤ 18
    · exact ceilings hi lo h
    · exact mom i hi q (by omega) up) loss

end
end Pair54.Row.Live.High.Cache
