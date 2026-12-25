-- Modified 2026-12-18 by Kasimir. Retain the laws used by the paired route.
-- Modified 2026-12-18 by Kasimir for paired selection counts and routed coverage.
-- 2026-12-18, Kasimir. Added paired finite averages for this table.
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3.
import ShrincsGolfCandidate.Match.CodeWHighGrid
import ShrincsGolfCandidate.Match.CodeWJ9Cost
set_option debug.skipKernelTC true

-- 2026-12-18, Kasimir. Removed the independent high-load decisions.
-- The corresponding paired checks are in PairedGroupA through
-- PairedGroupD, PairedBands52 and PairedCarry52.

-- 2026-12-18, Kasimir. Recover the exact scalar recurrence of paired rows.
-- Adapted from CodeWHighPack by PiHiker and matejbester (#974).
namespace Pair54.Row.Live.High.Cache.Paired
open Flow Pack
open Up (Table plus ceilQ)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 30000
set_option exponentiation.threshold 100000

/-- Strengthen the rear bound to the padded columns needed for pack decoding. -/
def padded (T : Rows) :=
  scan 13 fun m => scan (m+1) fun a => scan 13 fun x =>
    Nat.ble (total 2 m (entry T m (slot m x (a-x)))) (2^176 + 190)

theorem paddedA : padded rearA = true := by decide +kernel
theorem paddedB : padded rearB = true := by decide +kernel
theorem paddedAA : padded rearAA = true := by decide +kernel
theorem paddedAB : padded rearAB = true := by decide +kernel
theorem paddedBB : padded rearBB = true := by decide +kernel

variable {q l a b e m n x : ℕ} {T : Rows} {X : V} {f : Table}

def bg (n e : ℕ) (f : Table) := outside 1 8 (low 0 8 f e) (n-e)
def freeValue (m n e : ℕ) (f : Table) := roll (hits 2) 8 (bg n e f) m 0 0 0

theorem readFree (hl : l < 14) (base : FitsAt q (lim l) X f)
    (hm : m+n ≤ q) (he : e ≤ n) :
    Enc (lim (l+1)) (freeAt 3 1 n m (Pack.back q 3 1 X n) m 0) e (freeValue m n e f) := by
  have g := free_ok (d := m) (i := 0) (j := 0) (n := n) (m := m) (r := 2)
    (s := 3) (t := 1) (by decide) rfl rfl (small_lim hl.le) base hm (by omega)
    (Nat.zero_lt_succ 0) he
  simp only [zero_add,mul_zero] at g
  exact g.up (by unfold lim; omega)

def oddValue (q : ℕ) (T : Rows) (f : Table) (x : ℕ) : Table := fun a b e =>
  cond (Nat.beq a 0 && Nat.ble (b+1) 8) 0 <|
    let m := a+b
    let n := q-m
    cond (Nat.ble m 12)
      (mixRow 2 m (entry T m (slot m x (a-x))) (bg n e f))
      (freeValue m n e f)

theorem readOdd (hl : l < 14) (base : FitsAt q (lim l) X f) (ht : padded T = true)
    (hx : x ≤ 12 ∨ x ≤ a) (he : a+b+e ≤ q) :
    Enc (lim (l+1)) (oddStep q T X x a b) e (oddValue q T f x a b e) := by
  simp only [oddStep,oddValue,Radix.force_eq,Nat.add_eq,Nat.sub_eq]
  cases h : (Nat.beq a 0 && Nat.ble (b+1) 8) <;> simp only [cond_true,cond_false]
  · cases h' : Nat.ble (a+b) 12 <;> simp only [cond_true,cond_false]
    · exact readFree hl base (by omega) (by omega)
    · rw [Nat.ble_eq] at h'
      unfold padded at ht
      have u := scanned ht (show a+b < 13 by omega)
      have v := scanned u (show a < a+b+1 by omega)
      have w := scanned v (show x < 13 by omega)
      rw [Nat.ble_eq] at w
      exact dot_ok (s := 3) (t := 1) (by unfold Pack.Draw; decide)
        (small_lim hl.le) base (by omega) (by omega) hl w
  · exact Enc.zero

theorem avgRead {L X Y u v : ℕ} (hL : L < 2^256) (hx : Enc L X e u) (hy : Enc L Y e v)
    (he : e ≤ n) : Enc L (rd 1 n (X+Y)) e (ceilQ (u+v) 2) := by
  have g := hx.add hy (by unfold B; omega)
  rw [← two_mul,show 2 = (2:ℕ)^1 from rfl] at g
  exact g.avg he (by decide) hL

def toss (a b : ℕ) (w : ℕ → V) (q : ℕ) :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun x => w x a b)
    (fun _ f x => rd 1 (Nat.sub q (Nat.add a b))
      (Nat.add (f x) (force (Nat.add x 1) f)))

def averageAt (a b e : ℕ) (w : ℕ → Table) :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun x => w x a b e)
    (fun _ f x => ceilQ (f x + f (x+1)) 2)

def fairValue (w : ℕ → Table) : Table := fun a b e => averageAt a b e w a 0

theorem readFair (hl : l < 14) (base : FitsAt q (lim l) X f) (ht : padded T = true) :
    FitsAt q (lim (l+1)) (fair q (oddStep q T X)) (fairValue (oddValue q T f)) := by
  intro a b e he
  suffices h : ∀ d x : ℕ, d+x ≤ a →
      Enc (lim (l+1)) (toss a b (oddStep q T X) q d x) e
        (averageAt a b e (oddValue q T f) d x) from h a 0 (by omega)
  intro d
  induction d with
  | zero =>
    intro x h
    exact readOdd hl base ht (Or.inr (by omega : x ≤ a)) he
  | succ d ih =>
    intro x h
    have g := avgRead (small_lim (show l+1 ≤ 14 by omega))
      (ih x (by omega)) (ih (x+1) (by omega)) (show e ≤ q-(a+b) by omega)
    simp only [toss,averageAt,Radix.force_eq,Nat.add_eq,Nat.sub_eq] at g ⊢
    exact g

end
end Pair54.Row.Live.High.Cache.Paired

-- 2026-12-18, Kasimir. Paired scalar recurrence and readout.
-- Adapted from CodeWHighPack by PiHiker and matejbester (#974).
namespace Pair54.Row.Live.High.Cache.Paired
open Flow Pack
open Up (Table plus ceilQ)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 30000
set_option exponentiation.threshold 100000

variable {q l a b e m n x : ℕ} {T U : Rows} {X : V} {f : Table}

def splitValue (n m z : ℕ) (w : ℕ → Table) (e : ℕ) :=
  ceilQ (plus (m+1) fun x =>
    plus (m+1-x) fun y => cell 0 m z x y * bg n e (w x) (x+y) 0 0) (2^176)

theorem readSplit {z : ℕ} {w : ℕ → V} {g : ℕ → Table}
    (hl : l < 14) (hw : ∀ i ≤ 12, FitsAt q (lim l) (w i) (g i))
    (hm : m+n ≤ q) (he : e ≤ n) (hu : m ≤ 12) (hx : total 0 m z ≤ 2^176+190) :
    Enc (lim (l+1)) (splitDot q n m z w) e (splitValue n m z g e) := by
  obtain ⟨lt,ok,small⟩ := enough l hl
  have bound : total 0 m z * lim l < B :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ hx) (by unfold B; omega)
  simp only [splitDot,splitValue,Radix.force_eq,Nat.add_eq,Nat.sub_eq,times_eq]
  refine Enc.round (L := (2^176+190)*lim l) ?_ he (by decide) lt ok small
  refine Enc.up ?_ (Nat.mul_le_mul_right (lim l) hx)
  simp only [total,show (0 : Fin 15).val < 2 by decide,if_true] at bound ⊢
  refine Enc.weighted bound fun i hi => ?_
  have one := lt_of_le_of_lt (Nat.mul_le_mul_right _ (plus_le hi)) bound
  refine Enc.weighted one fun j hj => ?_
  have t := back_ok (s := 3) (t := 1) (by unfold Pack.Draw; decide)
    (small_lim hl.le) (hw i (by omega)) (show (i+j)+0+n ≤ q by omega) he
  exact t.mul _ (lt_of_le_of_lt (Nat.mul_le_mul_right _ (plus_le hj)) one)

def evenValue (q : ℕ) (T : Rows) (w : ℕ → Table) : Table := fun a b e =>
  cond (Nat.beq a 0 && Nat.ble (b+1) 8) 0 <|
    let m := a+b
    let n := q-m
    cond (Nat.ble m 12)
      (splitValue n m (entry T m a) w e)
      (freeValue m n e (fairValue w))

def blockValue (q : ℕ) (f : Table) (T U : Rows) := evenValue q T (oddValue q U f)

theorem total_first (n z : ℕ) : total 1 n z = total 0 n z := by
  simp only [total,cell,if_pos (show (0:Fin 15).val < 2 by decide),
    if_pos (show (1:Fin 15).val < 2 by decide)]

theorem row_upper (ht : bounded 1 T = true) (hle : a+b ≤ 12) :
    total 0 (a+b) (entry T (a+b) a) ≤ 2^176 + 190 := by
  have ha : a < a+b+1 := by omega
  have hm : a+b < Local.cutoff 1 + 1 := Nat.lt_succ_of_le hle
  unfold bounded at ht
  have u := scanned ht hm
  have v := scanned u ha
  rw [Nat.ble_eq,total_first] at v
  exact v

theorem gateEnc {L u v x y : ℕ} (skip : Bool) (m : ℕ)
    (hu : m ≤ 12 → Enc L u e x) (hv : Enc L v e y) :
    Enc L (cond skip 0 (cond (Nat.ble m 12) u v)) e
      (cond skip 0 (cond (Nat.ble m 12) x y)) := by
  cases skip
  · cases h : Nat.ble m 12
    · exact hv
    · rw [Nat.ble_eq] at h
      exact hu h
  · exact Enc.zero

set_option maxRecDepth 96000 in
theorem readEven {w : ℕ → V} {g : ℕ → Table}
    (hl : l < 14) (ht : bounded 1 T = true)
    (hw : ∀ i ≤ 12, FitsAt q (lim l) (w i) (g i))
    (hf : FitsAt q (lim l) (fair q w) (fairValue g)) :
    FitsAt q (lim (l+1)) (evenStep q T w) (evenValue q T g) := by
  intro a b e he
  have ha : (a+b) + (q-(a+b)) ≤ q := by omega
  have hn : e ≤ q-(a+b) := by omega
  exact gateEnc (u := splitDot q (q-(a+b)) (a+b) (entry T (a+b) a) w)
    (x := splitValue (q-(a+b)) (a+b) (entry T (a+b) a) g e)
    (Nat.beq a 0 && Nat.ble (b+1) 8) (a+b)
    (fun h => readSplit hl hw ha hn h (row_upper ht h)) (readFree hl hf ha hn)

theorem readBlock (hl : l+1 < 14) (base : FitsAt q (lim l) X f)
    (ht : bounded 1 T = true) (hu : padded U = true) :
    FitsAt q (lim (l+2)) (block q X T U) (blockValue q f T U) :=
  readEven hl ht (fun i hi _ _ _ he => readOdd (by omega) base hu (Or.inl hi) he)
    (readFair (by omega) base hu)

theorem avgReadFour {L X Y Z u v w : ℕ} (hL : L < 2^256)
    (hx : Enc L X e u) (hy : Enc L Y e v) (hz : Enc L Z e w) (he : e ≤ n) :
    Enc L (rd 2 n ((X+Y)+2*Z)) e (ceilQ ((u+v)+2*w) 4) := by
  have g := (hx.add hy (by unfold B; omega)).add (hz.mul 2 (by unfold B; omega))
    (by unfold B; omega)
  rw [show (L+L)+2*L = 2^2*L by ring] at g
  exact g.avg he (by decide) hL

def pairValue (q k : ℕ) (f : Table) : Table := fun a b e =>
  let v := fun t u => blockValue q f t u a b e
  cond (Nat.beq k 1)
    (ceilQ (v frontA rearA + v frontB rearB) 2)
    (ceilQ ((v frontAA rearAA + v frontBB rearBB) + 2*v frontAB rearAB) 4)

theorem readPair (k : ℕ) (hl : l+1 < 14) (base : FitsAt q (lim l) X f) :
    FitsAt q (lim (l+2)) (pairStep q k X) (pairValue q k f) := by
  intro a b e he
  simp only [pairStep,pairValue,Nat.add_eq,Nat.sub_eq,Nat.mul_eq]
  have fit := small_lim (show l+2 ≤ 14 by omega)
  cases eq : Nat.beq k 1 <;> simp only [cond_true,cond_false]
  · exact avgReadFour fit (readBlock hl base checkedAA.boundF paddedAA a b e he)
      (readBlock hl base checkedBB.boundF paddedBB a b e he)
      (readBlock hl base checkedAB.boundF paddedAB a b e he) (by omega)
  · exact avgRead fit (readBlock hl base checkedA.boundF paddedA a b e he)
      (readBlock hl base checkedB.boundF paddedB a b e he) (by omega)

def scalar (q k : ℕ) : ℕ → Table
  | 0 => Local.last k
  | d+1 => pairValue q k (scalar q k d)

theorem readSteps {k d : ℕ} (hk : k = 1 ∨ k = 2) (hd : d ≤ 6) :
    FitsAt q (lim (2*d)) (steps q k d) (scalar q k d) := by
  induction d with
  | zero =>
    rw [steps,scalar]
    exact clip_fits (layers_ok (d := 0) hk (by decide))
  | succ d ih =>
    rw [steps,scalar,Nat.mul_succ]
    exact clip_fits (readPair k (by omega) (ih (by omega)))

end
end Pair54.Row.Live.High.Cache.Paired

-- 2026-12-18, Kasimir. Link the paired suffix to the existing two head rounds.
-- Adapted from CodeWHighLocal, CodeWHighRows and CodeWHighPack by
-- PiHiker and matejbester (#974).

namespace Pair54.Row.Live.High.Cache.Paired
open Flow Pack
open Up (Table plus ceilQ units)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 30000
set_option exponentiation.threshold 100000

variable {U q k i : ℕ} {s : Bool}

def heads (U q k : ℕ) (s : Bool) :=
  Local.row U q k s 0 (Local.row U q k s 1 (scalar q k 6))

theorem heads_eq (hk : k = 1 ∨ k = 2) :
    advance q 0 (chooseRow k start1 start2)
      (advance q 1 (grid U k s) (scalar q k 6)) = heads U q k s := by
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
  rw [heads,advance_eq (by decide : (0 : Fin 15).val < 14) zero,
    advance_eq (by decide : (1 : Fin 15).val < 14) one,
    Local.row_eq (V := U) (t := s) (r := 0) (.inl rfl)]
  by_cases h : U = 16
  · simp only [h,if_true]
  · simp only [h,if_false]
    rw [Local.row_eq (V := U) (t := s) (r := 1) (.inr ⟨by decide,h⟩)]

theorem readClosedAt {X : V} {f : Table} (hk : k = 1 ∨ k = 2)
    (base : FitsAt q (lim 12) X f) :
    FitsAt q (lim 14) (closed U q k s X)
      (advance q 0 (chooseRow k start1 start2) (advance q 1 (grid U k s) f)) := by
  have one : bounded 1 (grid U k s) = true := by
    unfold grid
    split
    · cases s <;> rcases hk with rfl|rfl
      exacts [bound_raw1,bound_raw2,bound_syn1,bound_syn2]
    · rcases hk with rfl|rfl
      exacts [bound_broad1,bound_broad2]
  have zero : bounded 0 (chooseRow k start1 start2) = true := by
    rcases hk with rfl|rfl
    exacts [bound_start1,bound_start2]
  exact step_ok (by decide : (0 : Fin 15).val ≤ 2) zero (by decide : 13 < 14)
    (step_ok (by decide : (1 : Fin 15).val ≤ 2) one (by decide : 12 < 14) base)

theorem readClosed (hk : k = 1 ∨ k = 2) :
    FitsAt q (lim 14) (closed U q k s (steps q k 6)) (heads U q k s) := by
  have base := readSteps (q := q) (k := k) (d := 6) hk (by decide)
  rw [show 2*6 = (12 : ℕ) by decide] at base
  have t := readClosedAt (U := U) (s := s) hk base
  rw [heads_eq hk] at t
  exact t

def startValue (U q k : ℕ) (s : Bool) :=
  Up.draws (weights U) 64 (heads U q k s) q 0 0 0

theorem launchValue (hk : k = 1 ∨ k = 2) :
    launch q (weights U) (closed U q k s (steps q k 6)) = startValue U q k s := by
  have hw : weights U 0+weights U 1+weights U 2+weights U 3 = 64 := by
    unfold weights; split_ifs <;> decide
  rw [startValue,← roll_eq]
  exact (start_ok (readClosed (U := U) (s := s) hk) _ hw
    (show 0+0+0+q ≤ q by omega)).read

def average (U q k : ℕ) :=
  (3 * seed U (Up.read (heads U q k true)) q 0 +
   5 * seed U (Up.read (heads U q k false)) q 0) / 8

theorem finish_eq (hk : k = 1 ∨ k = 2) :
    finish U q k (steps q k 6) =
      ceilQ (3*startValue U q k true+5*startValue U q k false) 8 := by
  rw [finish]
  split
  next h => subst U; rw [launchValue hk,launchValue hk]
  next h =>
    have same (z : Bool) : closed U q k z = closed 64 q k false := by
      funext v
      simp only [closed,grid,if_neg h,if_neg (show (64:ℕ) ≠ 16 by decide)]
    have eq (n : ℕ) : n = ceilQ (3*n+5*n) 8 := by unfold ceilQ; omega
    rw [← launchValue hk,← launchValue hk,same true,same false]
    exact eq _

theorem average_le (hk : k = 1 ∨ k = 2) :
    average U q k ≤ units (finish U q k (steps q k 6)) := by
  have est (s : Bool) : seed U (Up.read (heads U q k s)) q 0 ≤ units (startValue U q k s) :=
    Up.start_ok U (heads U q k s) q 0
  rw [average,finish_eq hk]
  refine le_trans (div_le_div_of_nonneg_right (add_le_add
    (mul_le_mul_of_nonneg_left (est true) (by norm_num))
    (mul_le_mul_of_nonneg_left (est false) (by norm_num))) (by norm_num)) ?_
  refine le_trans ?_ (Up.ceil_units _ (by decide))
  simp only [units,Nat.cast_ofNat,Nat.cast_add,Nat.cast_mul,mul_div_assoc,add_div,le_refl]

theorem ceilings (hi : i < 3) (a : Within q 1) (b : Within q 2) :
    average (owners i) q 1 ≤ Loss.units 200 (Window.source7 i q).mean ∧
    average (owners i) q 2 ≤ Loss.units 232 (Window.source7 i q).sec := by
  have shift {b n d x : ℕ} (e : b+d=248) (h : x ≤ n*2^d) :
      units x ≤ Loss.units b n := by
    rw [units,Loss.units,← e,pow_add]
    refine le_trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (by positivity)) ?_
    rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,mul_div_mul_right _ _ (by positivity)]
  have hm := (a i hi).trans (min_le_left (originalLimit i q 1) (tight i q 1))
  have hs := (b i hi).trans (min_le_left (originalLimit i q 2) (tight i q 2))
  exact ⟨(average_le (.inl rfl)).trans (shift (d := 48) rfl hm),
    (average_le (.inr rfl)).trans (shift (d := 16) rfl hs)⟩

end
end Pair54.Row.Live.High.Cache.Paired

-- 2026-12-18, Kasimir. Rational interpretation of the packed probabilities.
-- Reuses the transfer, seed, terminal and head lemmas of CodeWHighLocal
-- and CodeWHighSmall by PiHiker and matejbester (#974).

namespace Pair54.Row.Live.High.Cache.Paired
open Finset Flow Function
open Up (Table plus ceilQ units read)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 30000
set_option exponentiation.threshold 100000

/-- Absence of a new owner forces rejection only when the parent lacked
any owner. Thus a possible recovery at the following stage is retained. -/
def probability (h den a i j : ℕ) : ℚ :=
  if a+i+j = 0 then 0 else (End.field 176 h (i+13*j) : ℚ) / den

theorem probability_le (h a i j : ℕ) {den : ℕ} (hd : 0 < den) :
    probability h den a i j ≤ (rateAt h den a i j : ℚ)/2^176 := by
  unfold probability rateAt
  split
  · simp
  · rw [le_div_iff₀ (by positivity),div_mul_eq_mul_div]
    rw [← Nat.cast_ofNat (R := ℚ) (n := 2),← Nat.cast_pow,← Nat.cast_mul]
    exact Up.ceilQ_ok _ hd

def frontProb (e f a z i j : ℕ) :=
  probability (poly false e f a 0 z) (denom false f (a+z) a) a i j

def rearProb (e f a b z i : ℕ) :=
  probability (poly true (opposite e) (opposite f) a b z) (denom true f (a+b+z) (a+b)) (a+b) i 0

def freeQ (g : Pop → ℚ) (p : Pop) :=
  (Live.average (hits 2) 8)^[p 0 + p 1] (propagate 2 p g) 0

def oddQ (q e f : ℕ) (g : Pop → ℚ) (x : ℕ) (p : Pop) : ℚ :=
  let m := p 0+p 1
  if load p ≠ q ∨ x > p 0 ∨ (p 0 = 0 ∧ p 1 < 8) then 0
  else if m ≤ 12 then ∑ i ∈ range (m+1),
    rearProb e f x (p 0-x) (p 1) i * propagate 2 p g (Local.child m i 0)
  else freeQ g p

def binomial (a : ℕ → ℚ) := Nat.rec (motive := fun _ => ℕ → ℚ)
  a (fun _ f x => (f x + f (x+1))/2)

def evenQ (q e f : ℕ) (w : ℕ → Pop → ℚ) (p : Pop) : ℚ :=
  let m := p 0 + p 1
  if load p ≠ q ∨ (p 0 = 0 ∧ p 1 < 8) then 0
  else if m ≤ 12 then ∑ i ∈ range (m+1), ∑ j ∈ range (m+1-i),
    frontProb e f (p 0) (p 1) i j *
      propagate 2 p (w i) (Local.child m (i+j) 0)
  else freeQ (fun t => binomial (fun x => w x t) (t 0) 0) p

def phaseQ (q e f : ℕ) (g : Pop → ℚ) := evenQ q e f (oddQ q e f g)
def pairQ (q k : ℕ) (g : Pop → ℚ) (p : Pop) :=
  if k = 1 then (phaseQ q 8 0 g p + phaseQ q 9 0 g p)/2
  else ((phaseQ q 8 8 g p + phaseQ q 9 9 g p) + 2*phaseQ q 8 9 g p)/4

variable {q a b e f x d i j m : ℕ} {T U : Rows} {g : Pop → ℚ} {v : Table}

theorem denom_pos (r : Bool) (f m a : ℕ) : 0 < denom r f m a := by
  unfold denom; split_ifs <;> positivity

theorem frontBound (ht : frontOK e f T = true) (hm : a+b ≤ 12) (hi : i+j ≤ a+b) :
    frontProb e f a b i j ≤ (cell 0 (a+b) (entry T (a+b) a) i j : ℚ)/2^176 := by
  rw [← frontEq ht hm hi]
  exact probability_le _ _ _ _ (denom_pos _ _ _ _)

theorem rearBoundQ (ht : rearOK e f U = true) (hm : a+b ≤ 12) (hi : i ≤ a+b) (hx : x ≤ a) :
    rearProb e f x (a-x) b i ≤ (cell 2 (a+b) (entry U (a+b) (slot (a+b) x (a-x))) i 0 : ℚ)/2^176 := by
  have t := rearEq (a := x) (b := a-x) (z := b) (i := i) ht (by omega) (by omega)
  rw [Nat.add_sub_of_le hx] at t
  rw [← t]
  exact probability_le _ _ _ _ (denom_pos _ _ _ _)

theorem prop_le (hg : ∀ t, g t ≤ read v t) (p : Pop) (hp : load p = q) (t : Pop) :
    propagate 2 p g t ≤ read (bg (q-(p 0+p 1)) (p 2) v) t := by
  rw [load,Fin.sum_univ_four] at hp
  have E : bg (q-(p 0+p 1)) (p 2) v = Up.back 2 v (p 2) (p 3) := by
    rw [bg,show q - (p 0+p 1) - p 2 = p 3 by omega,Up.back,
      ← outside_eq (by decide : (2 : Fin 15).val < 14),
      ← low_eq (by decide : (2 : Fin 15).val < 14)]
    rfl
  rw [E]
  simp only [propagate,Up.avg_eq,Up.back]
  exact Up.draws_ok _ (by positivity) _ _ (Up.draws_ok _ (by positivity) _ _ hg) _

theorem freeQ_le (hg : ∀ t, g t ≤ read v t) (p : Pop) (hp : load p = q) :
    freeQ g p ≤ units (freeValue (p 0+p 1) (q-(p 0+p 1)) (p 2) v) := by
  rw [freeQ,freeValue,roll_eq]
  exact Up.draws_ok (hits 2) (by decide : 0 < 8) _ _ (prop_le hg p hp) 0

theorem field_le {u y : ℕ} {r s : ℚ} (hr : 0 ≤ r)
    (hu : r ≤ (u : ℚ)/2^176) (hy : s ≤ units y) :
    r*s ≤ units (u*y) / ((2^176 : ℕ) : ℚ) := by
  refine (mul_le_mul_of_nonneg_left hy hr).trans
    ((mul_le_mul_of_nonneg_right hu (Up.units_nn y)).trans ?_)
  simp only [units,Nat.cast_ofNat,Nat.cast_mul,Nat.cast_pow]
  exact le_of_eq (by rw [div_mul_div_comm,div_div,mul_comm (2^176 : ℚ)])

theorem oddQ_le (ht : rearOK e f U = true) (hg : ∀ t, g t ≤ read v t)
    (x : ℕ) (p : Pop) :
    oddQ q e f g x p ≤ read (oddValue q U v x) p := by
  rw [oddQ]
  split
  · exact Up.units_nn _
  next h =>
    have hp : load p = q := by tauto
    have hx : x ≤ p 0 := by omega
    have hz : ¬(p 0 = 0 ∧ p 1+1 ≤ 8) := by omega
    simp only [Up.read,oddValue,Bool.cond_eq_ite,Bool.and_eq_true,Nat.beq_eq,Nat.ble_eq,if_neg hz]
    by_cases hm : p 0+p 1 ≤ 12
    · rw [if_pos hm,if_pos hm,Pack.mix_eq]
      simp only [if_neg (by decide : ¬(2:Fin 15).val < 2),Up.plus_eq,sum_range_one]
      refine le_trans ?_ (Up.ceil_units _ (by positivity))
      simp only [units,Nat.cast_sum,sum_div]
      refine sum_le_sum fun i hi => ?_
      exact field_le (by unfold rearProb probability; split <;> positivity)
        (rearBoundQ ht hm (Nat.le_of_lt_succ (mem_range.mp hi)) hx)
        (prop_le hg p hp (Local.child (p 0+p 1) i 0))
    · rw [if_neg hm,if_neg hm]
      exact freeQ_le hg p hp

theorem avg_le {r s : ℚ} {u w : ℕ} (a : r ≤ units u) (b : s ≤ units w) :
    (r+s)/2 ≤ units (ceilQ (u+w) 2) := by
  refine (div_le_div_of_nonneg_right (add_le_add a b) (by norm_num)).trans ?_
  refine le_trans ?_ (Up.ceil_units _ (by decide))
  simp only [units,Nat.cast_ofNat,Nat.cast_add,add_div,le_refl]

theorem fairQ_le {w : ℕ → Pop → ℚ} {u : ℕ → Table}
    (hw : ∀ i t, w i t ≤ read (u i) t) (p : Pop) :
    binomial (fun i => w i p) (p 0) 0 ≤ read (fairValue u) p := by
  suffices ∀ d x, binomial (fun i => w i p) d x ≤
      units (averageAt (p 0) (p 1) (p 2) u d x) from this (p 0) 0
  intro d
  induction d with
  | zero => exact fun x => hw x p
  | succ d ih => exact fun x => avg_le (ih x) (ih (x+1))

theorem evenQ_le {w : ℕ → Pop → ℚ} {u : ℕ → Table}
    (ht : frontOK e f T = true) (hw : ∀ i t, w i t ≤ read (u i) t) (p : Pop) :
    evenQ q e f w p ≤ read (evenValue q T u) p := by
  rw [evenQ]
  split
  · exact Up.units_nn _
  next h =>
    have hp : load p = q := by tauto
    have hz : ¬(p 0 = 0 ∧ p 1+1 ≤ 8) := by omega
    simp only [Up.read,evenValue,Bool.cond_eq_ite,Bool.and_eq_true,Nat.beq_eq,Nat.ble_eq,if_neg hz]
    by_cases hm : p 0+p 1 ≤ 12
    · rw [if_pos hm,if_pos hm,splitValue]
      refine le_trans ?_ (Up.ceil_units _ (by positivity))
      simp only [Up.plus_eq,units,Nat.cast_sum,sum_div]
      refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
      rw [mem_range] at hi hj
      exact field_le (by unfold frontProb probability; split <;> positivity)
        (frontBound ht hm (show i+j ≤ p 0+p 1 by omega))
        (prop_le (hw i) p hp (Local.child (p 0+p 1) (i+j) 0))
    · rw [if_neg hm,if_neg hm]
      exact freeQ_le (fairQ_le hw) p hp

theorem phaseQ_le (ht : Checked e f T U) (hg : ∀ t, g t ≤ read v t) (p : Pop) :
    phaseQ q e f g p ≤ read (blockValue q v T U) p :=
  evenQ_le ht.first (oddQ_le ht.second hg) p

theorem pairQ_le (k : ℕ) (hg : ∀ t, g t ≤ read v t) (p : Pop) :
    pairQ q k g p ≤ read (pairValue q k v) p := by
  simp only [pairQ,Up.read,pairValue,Bool.cond_eq_ite,Nat.beq_eq]
  by_cases hk : k = 1
  · rw [if_pos hk,if_pos hk]
    exact avg_le (phaseQ_le checkedA hg p) (phaseQ_le checkedB hg p)
  · rw [if_neg hk,if_neg hk]
    refine (div_le_div_of_nonneg_right (add_le_add
      (add_le_add (phaseQ_le (q := q) checkedAA hg p) (phaseQ_le (q := q) checkedBB hg p))
      (mul_le_mul_of_nonneg_left (phaseQ_le (q := q) checkedAB hg p) (by norm_num)))
      (by norm_num)).trans ?_
    refine le_trans ?_ (Up.ceil_units _ (by decide))
    simp only [Up.read,units,Nat.cast_ofNat,Nat.cast_add,Nat.cast_mul,mul_div_assoc,add_div,le_refl]

def rational (q k : ℕ) : ℕ → Pop → ℚ
  | 0 => endpoint k
  | d+1 => pairQ q k (rational q k d)

theorem rational_le {k : ℕ} (hk : k = 1 ∨ k = 2) (d : ℕ) :
    ∀ p, rational q k d p ≤ read (scalar q k d) p := by
  induction d with
  | zero => exact Local.last_ok hk
  | succ d ih => exact pairQ_le k ih

end
end Pair54.Row.Live.High.Cache.Paired

-- 2026-12-18, Kasimir. Apply the load-wise upper bounds to the exact
-- rational recurrence. The two head rounds and endpoint are from
-- CodeWHighStep and CodeWHighLocal by PiHiker and matejbester (#974).

namespace Pair54.Row.Live.High.Cache.Paired
open Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 30000

def twoHeads (U q k : ℕ) (s : Bool) (p : Pop) :=
  High.step U s k 0 p (fun t => High.step U s k 1 t (rational q k 6))

def estimate (U q k : ℕ) :=
  (3 * seed U (twoHeads U q k true) q 0 +
   5 * seed U (twoHeads U q k false) q 0) / 8

variable {U q k i : ℕ} {s : Bool}

theorem twoHeads_le (hk : k = 1 ∨ k = 2) (p : Pop) (hp : load p = q) :
    twoHeads U q k s p ≤ Up.read (heads U q k s) p := by
  refine le_trans ?_ (Local.row_ok (by decide : (0 : Fin 15).val < 14) hk p hp _)
  refine High.mono (by decide : (0 : Fin 15).val < 14) hp fun t ht => ?_
  refine le_trans ?_ (Local.row_ok (by decide : (1 : Fin 15).val < 14) hk t ht _)
  exact High.mono (by decide : (1 : Fin 15).val < 14) ht (fun x _ => rational_le hk 6 x)

theorem seed_le {f g : Pop → ℚ} (h : ∀ t, load t = q → f t ≤ g t) (n : ℕ)
    (p : Pop) (hp : load p+n = q) :
    seed U f n p ≤ seed U g n p := by
  induction n generalizing p with
  | zero => exact h p hp
  | succ n ih =>
    rw [seed,seed]
    refine div_le_div_of_nonneg_right (sum_le_sum fun c _ => ?_) (by norm_num)
    exact mul_le_mul_of_nonneg_left (ih _ (by rw [load_add]; omega)) (by positivity)

theorem estimate_le (hk : k = 1 ∨ k = 2) :
    estimate U q k ≤ average U q k := by
  have lane (s : Bool) :
      seed U (twoHeads U q k s) q 0 ≤ seed U (Up.read (heads U q k s)) q 0 :=
    seed_le (twoHeads_le hk) q 0 (by simp [load])
  exact div_le_div_of_nonneg_right (add_le_add
    (mul_le_mul_of_nonneg_left (lane true) (by norm_num))
    (mul_le_mul_of_nonneg_left (lane false) (by norm_num))) (by norm_num)

theorem estimates (hi : i < 3) (a : Within q 1) (b : Within q 2) :
    estimate (owners i) q 1 ≤ Loss.units 200 (Window.source7 i q).mean ∧
    estimate (owners i) q 2 ≤ Loss.units 232 (Window.source7 i q).sec :=
  ⟨(estimate_le (.inl rfl)).trans (ceilings hi a b).1,
   (estimate_le (.inr rfl)).trans (ceilings hi a b).2⟩

end
end Pair54.Row.Live.High.Cache.Paired

-- 2026-12-18, Kasimir. Conditional moments with one or two independent
-- target ranks, shared target leaves and the same labelled visitors.
-- Extends PairedStage and PairedChain, based on CodeWBase by PiHiker
-- and matejbester (#974).

namespace ShrincsGolfCandidate.CodeW.Paired
open Mean

abbrev Target := Fin 2 × Fin 256 × Fin 256
abbrev Seen (I : Type) := (Fin 8 × Fin 8) × (I → Mid)
abbrev Data₂ (I : Type) := Data I × Fin 256
abbrev Orders₂ (I : Type) := Orders I × Fin 2

variable {I : Type}

def joinRank (z : Seen I) (t : Target) : Family I Mid :=
  ((t.1,(z.1.1,t.2.1),(z.1.2,t.2.2)),z.2)

def expose (I : Type) : Seen I × Target ≃ Family I Mid where
  toFun p := joinRank p.1 p.2
  invFun p := (((p.1.2.1.1,p.1.2.2.1),p.2),p.1.1,p.1.2.1.2,p.1.2.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

def seenNext (r : Nat) (k : State I) (z : Seen I) :=
  both r k (joinRank z (0,0,0))

theorem seenNext_eq (r : Nat) (k : State I) (z : Seen I) (t : Target) :
    both r k (joinRank z t) = seenNext r k z := rfl

/-- Expose the orders before either of the rank draws. The second target
has no leaf of its own. Both targets use the same labels for all visitors. -/
def expose₂ (I : Type) : Seen I × Target × Target ≃ Orders₂ I × Data₂ I × Data₂ I where
  toFun p :=
    let v := laneE I (joinRank p.1 p.2.1)
    ((v.1,p.2.2.1),(v.2.1,p.2.2.2.1),(v.2.2,p.2.2.2.2))
  invFun p :=
    let v := (expose I).symm ((laneE I).symm (p.1.1,p.2.1.1,p.2.2.1))
    (v.1,v.2,p.1.2,p.2.1.2,p.2.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

def joint (C : Test I) (b : Bool) (o : Orders₂ I) (k : State I) (d : Data₂ I) :=
  C b o.1 k d.1 ∧ C b (o.2,o.1.2) k ((d.1.1.1,d.2),d.1.2)

def advance₂ (r : Nat) (k : State I) (d : Data₂ I) := advance r k d.1

noncomputable section
attribute [local instance 10] Classical.propDecidable
variable [Fintype I] [DecidableEq I]

def chance (C : Test I) (r : Nat) (k : State I) (z : Seen I) :=
  umean Target fun t => if paired C r k (joinRank z t) then (1:ℚ) else 0

def momentStep (C : Test I) (r power : Nat) (F : State I → ℚ) (k : State I) :=
  umean (Seen I) fun z => chance C r k z ^ power * F (seenNext r k z)

theorem firstMoment (C : Test I) (r : Nat) (F : State I → ℚ) (k : State I) :
    momentStep C r 1 F k = Stp (paired C r) (both r) F k := by
  unfold momentStep Stp
  conv_rhs => rw [← umean_equiv (expose I), umean_prod]
  apply umean_congr
  intro z
  rw [pow_one,chance,← umean_mul_right]
  apply umean_congr
  intro t
  change _ = if paired C r k (joinRank z t) then F (seenNext r k z) else 0
  split <;> simp

theorem firstConditional (C : Test I) (r : Nat) (F : State I → ℚ) (k : State I) :
    momentStep C r 1 F k =
      umean (Orders I) (fun o => Stp (C false o) (advance r)
        (Stp (C true o) (advance (r+1)) F) k) := by
  rw [firstMoment,conditional_step]

theorem squareTrials (C : Test I) (r : Nat) (F : State I → ℚ) (k : State I) :
    momentStep C r 2 F k = umean (Seen I × Target × Target) (fun p =>
      if paired C r k (joinRank p.1 p.2.1) ∧ paired C r k (joinRank p.1 p.2.2)
      then F (seenNext r k p.1) else 0) := by
  rw [momentStep]
  conv_rhs => rw [umean_prod]
  apply umean_congr
  intro z
  rw [sq,chance,← umean_prod_mul,← umean_mul_right]
  apply umean_congr
  intro t
  split_ifs <;> simp_all

theorem square_split (C : Test I) (r : Nat) (k : State I)
    (o : Orders₂ I) (x y : Data₂ I) :
    let p := (expose₂ I).symm (o,x,y)
    (paired C r k (joinRank p.1 p.2.1) ∧ paired C r k (joinRank p.1 p.2.2)) ↔
      (joint C false o k x ∧ joint C true o (advance₂ r k x) y) := by
  intro p
  constructor
  · exact fun h => ⟨⟨h.1.1,h.2.1⟩,h.1.2,h.2.2⟩
  · exact fun h => ⟨⟨h.1.1,h.2.1⟩,h.1.2,h.2.2⟩

theorem squareConditional (C : Test I) (r : Nat) (F : State I → ℚ) (k : State I) :
    momentStep C r 2 F k =
      umean (Orders₂ I) (fun o => Stp (joint C false o) (advance₂ r)
        (Stp (joint C true o) (advance₂ (r+1)) F) k) := by
  rw [squareTrials,← umean_equiv (expose₂ I).symm,umean_prod]
  apply umean_congr
  intro o
  unfold Stp
  rw [umean_prod]
  apply umean_congr
  intro x
  by_cases h : joint C false o k x
  · rw [if_pos h]
    apply umean_congr
    intro y
    exact if_congr ((square_split C r k o x y).trans (and_iff_right h)) rfl rfl
  · rw [if_neg h]
    refine Eq.trans ?_ (umean_const (Data₂ I) 0)
    apply umean_congr
    intro y
    exact if_neg fun t => h ((square_split C r k o x y).mp t).1

/-- The probability for fixed leaves and visitors is a product over the
pairs. The exponent is taken before the average over the shared leaves. -/
def pathProduct (power : Nat) (F : State I → ℚ) :
    (n : Nat) → (Fin n → Test I) → (Fin n → Nat) →
      (Fin n → Seen I) → State I → ℚ
  | 0, _, _, _, k => F k
  | n+1, C, R, z, k =>
    chance (C 0) (R 0) k (z 0) ^ power *
      pathProduct power F n (fun j => C j.succ) (fun j => R j.succ)
        (fun j => z j.succ) (seenNext (R 0) k (z 0))

def moments (power : Nat) (F : State I → ℚ) :
    (n : Nat) → (Fin n → Test I) → (Fin n → Nat) → State I → ℚ
  | 0, _, _ => F
  | n+1, C, R => momentStep (C 0) (R 0) power
      (moments power F n (fun j => C j.succ) (fun j => R j.succ))

theorem moments_eq (power : Nat) (F : State I → ℚ) :
    ∀ n (C : Fin n → Test I) (R : Fin n → Nat) (k : State I),
    umean (Fin n → Seen I) (fun z => pathProduct power F n C R z k) =
      moments power F n C R k
  | 0, _, _, k => by simpa only [pathProduct,moments] using
      (umean_const (Fin 0 → Seen I) (F k))
  | n+1, C, R, k => by
    rw [← umean_equiv (Fin.consEquiv (fun _ : Fin (n+1) => Seen I)),umean_prod,
      moments,momentStep]
    apply umean_congr
    intro x
    simp only [pathProduct, Fin.consEquiv, Equiv.coe_fn_mk, Fin.cons_zero, Fin.cons_succ]
    rw [umean_mul_left,moments_eq power F n]

theorem moments_one (F : State I → ℚ) :
    ∀ n (C : Fin n → Test I) (R : Fin n → Nat),
      moments 1 F n C R = value F n C R
  | 0, _, _ => rfl
  | n+1, C, R => by
    funext k
    rw [moments,firstConditional,moments_one F n]
    rfl

theorem six_middle (F : State I → ℚ) (C : Fin 6 → Test I) (k : State I) :
    umean (Fin 6 → Seen I) (fun z => pathProduct 1 F 6 C start z k) =
      umean (Fin 6 → Family I Mid) (fun d => run F 6 C start d k) := by
  rw [moments_eq,moments_one,mean_run]

end
end ShrincsGolfCandidate.CodeW.Paired

-- 2026-12-18, Kasimir. Interpret the paired prefix counts against actual ranks.
-- Reuses Solo.sum_book and Solo.unpack_sum by PiHiker and matejbester (#974).

namespace Pair54.Row.Live.High.Cache.Paired
open ShrincsGolfCandidate.S2769.PairedVerify (books)
open Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 30000

def digitAt (e : ℕ) (u : Fin 256) (j : ℕ) :=
  ((books.table e).getD u.val []).getD j 0

def flag (P : Prop) [Decidable P] : ℕ := if P then 1 else 0

theorem prefixCount {e x y z : ℕ} (he : e = 8 ∨ e = 9)
    (hx : x < 10) (hy : y < 10) (hz : z < 8) :
    readAt e x y z = ∑ u : Fin 256,
      flag (digitAt e u 0 < x ∧ digitAt e u 1 < y ∧ digitAt e u 2 < z) := by
  let g := fun w : List ℕ => flag (w.getD 0 0 < x ∧ w.getD 1 0 < y ∧ w.getD 2 0 < z)
  have size : (books.table e).length = 256 := by
    rcases he with rfl|rfl
    · exact books.eight.1
    · exact books.nine.1
  have hw : books.table e = Solo.unpack (runs e) := by
    rcases he with rfl|rfl
    · exact runs_spec.1.symm
    · exact runs_spec.2.symm
  rw [readAt_eq he hx hy hz]
  change countBelow e x y z = ∑ u : Fin 256, g ((books.table e).getD u.val [])
  rw [Solo.sum_book size g,hw,Solo.unpack_sum,countBelow]
  apply congrArg List.sum
  apply List.map_congr_left
  intro p _
  simp only [less,Bool.cond_eq_ite,Bool.and_eq_true,Nat.ble_eq,Nat.add_one_le_iff,
    and_assoc,g,flag]
  split <;> simp

abbrev RanksAt (f : ℕ) := Fin 256 × Fin (if f = 0 then 1 else 256)

def ceilingAt (e f : ℕ) (p : RanksAt f) (j : ℕ) : ℕ :=
  max (digitAt e p.1 j) (if f = 0 then 0 else digitAt f (Fin.ofNat 256 p.2.val) j)

def threshold (e f x y z : ℕ) (p : RanksAt f) : ℕ :=
  flag (ceilingAt e f p 0 < x ∧ ceilingAt e f p 1 < y ∧ ceilingAt e f p 2 < z)

theorem targetCount {e f x y z : ℕ} (he : e = 8 ∨ e = 9)
    (hf : f = 0 ∨ f = 8 ∨ f = 9) (hx : x < 10) (hy : y < 10) (hz : z < 8) :
    target e f x y z = ∑ p : RanksAt f, threshold e f x y z p := by
  rw [target,prefixCount he hx hy hz,Fintype.sum_prod_type]
  rcases hf with rfl|hf
  · simp only [if_true,mul_one,threshold,ceilingAt,Nat.max_zero]
    simp
  · have nz : f ≠ 0 := by omega
    let eq := finCongr (show (if f = 0 then 1 else 256) = 256 by rw [if_neg nz])
    rw [if_neg nz,prefixCount hf hx hy hz,sum_mul]
    apply sum_congr rfl
    intro u _
    rw [mul_sum]
    refine Fintype.sum_equiv eq.symm _ _ ?_
    intro v
    have hv : Fin.ofNat 256 (eq.symm v).val = v := by
      apply Fin.ext
      change v.val % 256 = v.val
      exact Nat.mod_eq_of_lt v.isLt
    simp only [threshold,ceilingAt,if_neg nz,hv,max_lt_iff,flag]
    split_ifs <;> first | decide | simp_all <;> omega

/-- The signed forward differences commute with summation over targets. -/
theorem diffSum {α : Type} [Fintype α] (g : ℕ → α → ℤ) (i top : ℕ) :
    diff (fun j => ∑ p, g j p) i top = ∑ p, diff (fun j => g j p) i top := by
  by_cases h : i = top
  · simp only [diff,if_pos h]
  · simp only [diff,if_neg h,sum_sub_distrib]

def signedAt (e f x y z : ℕ) (p : RanksAt f) :=
  diff (fun i => diff (fun j => diff (fun l =>
    (threshold e f i j l p : ℤ)) z 7) y 9) x 9

theorem deltaSum {e f x y z : ℕ} (he : e = 8 ∨ e = 9)
    (hf : f = 0 ∨ f = 8 ∨ f = 9) (hx : x < 10) (hy : y < 10) (hz : z < 8) :
    delta e f x y z = ∑ p : RanksAt f, signedAt e f x y z p := by
  let g := fun i j l => ∑ p : RanksAt f, (threshold e f i j l p : ℤ)
  have read (i j l : ℕ) (hi : i < 10) (hj : j < 10) (hl : l < 8) :
      (target e f i j l : ℤ) = g i j l := by
    rw [targetCount he hf hi hj hl,Nat.cast_sum]
  have congrDiff (a b : ℕ → ℤ) (n i : ℕ) (hi : i < n+1)
      (h : ∀ j < n+1, a j = b j) : diff a i n = diff b i n := by
    unfold diff
    split
    · exact h _ hi
    · rw [h _ hi,h (i+1) (by omega)]
  refine Eq.trans (b := diff (fun i => diff (fun j => diff (g i j) z 7) y 9) x 9) ?_ ?_
  · refine congrDiff _ _ _ _ hx fun i hi => ?_
    refine congrDiff _ _ _ _ hy fun j hj => ?_
    exact congrDiff _ _ _ _ hz (fun l hl => read i j l hi hj hl)
  · simp only [g,diffSum,signedAt]

theorem signedMask (w x c : ℕ) (hw : w < c) (hx : x ≤ c) :
    diff (fun j => (flag (w < j) : ℤ)) x c =
      if x = c then 1 else if w = x then -1 else 0 := by
  rw [diff]
  split_ifs with h
  · simp only [flag,h,if_pos hw,Nat.cast_one]
  · simp only [flag]
    split_ifs <;> norm_num <;> omega
  · simp only [flag]
    split_ifs <;> norm_num <;> omega

end
end Pair54.Row.Live.High.Cache.Paired

-- 2026-12-18, Kasimir. Exact interpretation of a pair of owner counts.
-- Uses End.field_sum in CodeWLiveHalf by PiHiker and matejbester (#974).

namespace Pair54.Row.Live.High.Cache.Paired
open Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 30000
set_option exponentiation.threshold 100000

theorem denom_bound (r : Bool) (f m a : ℕ) (ha : a ≤ m) (hm : m ≤ 12) :
    denom r f m a < 2^176 := by
  refine lt_of_le_of_lt (b := 256^14 * 16^12) ?_ (by decide)
  unfold denom
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by split <;> omega))
    (le_trans (Nat.pow_le_pow_left (by split <;> decide) _)
      (Nat.pow_le_pow_right (by decide) hm))

theorem index_eq {i j a b : ℕ} (hi : i ≤ 12) (ha : a ≤ 12) :
    i+13*j = a+13*b ↔ i = a ∧ j = b := by omega

variable {α : Type} [Fintype α]
def tagged (x y v : α → ℕ) := ∑ t, left^(x t + 13*y t) * v t

theorem recover (x y v : α → ℕ) (i j m : ℕ) (hi : i ≤ m) (hm : m ≤ 12)
    (hx : ∀ t, x t ≤ m) (hv : ∑ t, v t < 2^176) :
    End.field 176 (tagged x y v) (i+13*j) =
      ∑ t, if x t = i ∧ y t = j then v t else 0 := by
  rw [tagged,left,End.field_sum univ 176 (fun t => x t+13*y t) v hv]
  exact sum_congr rfl fun t _ => if_congr (index_eq ((hx t).trans hm) (hi.trans hm)) rfl rfl

theorem recoverTrials (x y : α → ℕ) (accept : α → Prop) [DecidablePred accept]
    (i j m : ℕ) (hi : i ≤ m) (hm : m ≤ 12)
    (hx : ∀ t, x t ≤ m) (hc : Fintype.card α < 2^176) :
    End.field 176 (tagged x y (fun t => if accept t then 1 else 0)) (i+13*j) =
      ∑ t, if x t = i ∧ y t = j ∧ accept t then 1 else 0 := by
  have hv : ∑ t, (if accept t then 1 else 0 : ℕ) < 2^176 := by
    refine lt_of_le_of_lt (sum_le_sum (g := fun _ => 1) fun _ _ => ?_) ?_
    · split <;> omega
    · simpa only [sum_const,card_univ,smul_eq_mul,mul_one] using hc
  rw [recover _ _ _ i j m hi hm hx hv]
  exact sum_congr rfl fun t _ => by simp only [← ite_and,and_assoc]

theorem tagProduct (x y : α → ℕ) :
    ∏ t, (left ^ x t * right ^ y t) = left ^ ((∑ t, x t) + 13 * (∑ t, y t)) := by
  have er : right = left^13 := by rw [right,left,← pow_mul,Nat.mul_comm 176]
  simp only [er,← pow_mul,← pow_add,prod_pow_eq_pow_sum,sum_add_distrib,← mul_sum]

end
end Pair54.Row.Live.High.Cache.Paired

-- 2026-12-18, Kasimir. Interpret the sparse owner rows as finite sums.
-- Based on the sparse owner expansion in CodeWHighLocal by PiHiker
-- and matejbester (#974).
namespace Pair54.Row.Live.High.Cache.Paired
open Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 30000

def contribution (r : Bool) (e f a b x y z : ℕ) :=
  let v := formsAt r x y z
  delta e f x y z * (↑(v.1^a * v.2^b) : ℤ)

theorem terms_append (a b : ℕ) (u v : Terms) :
    sumTerms (u ++ v) a b = sumTerms u a b + sumTerms v a b := by
  induction u with
  | nil => exact (zero_add _).symm
  | cons p xs ih =>
    let t := p.1 * (↑(p.2.1^a * p.2.2^b) : ℤ)
    change sumTerms (xs ++ v) a b + t = (sumTerms xs a b + t) + _
    rw [ih,add_right_comm]

theorem terms_flat (a b : ℕ) (u : List ℕ) (g : ℕ → Terms) :
    sumTerms (u.flatMap g) a b = (u.map fun i => sumTerms (g i) a b).sum := by
  induction u with
  | nil => rfl
  | cons i xs ih => rw [List.flatMap_cons,terms_append,ih,List.map_cons,List.sum_cons]

def strict (s j n : ℕ) := if s.testBit j then range n else {n}

theorem to_strict (s j n : ℕ) (g : ℕ → ℤ) :
    ((vertices s j n).map g).sum = ∑ i ∈ strict s j n, g i := by
  unfold vertices strict
  split
  · rw [← List.toFinset_range,List.sum_toFinset _ List.nodup_range]
  · simp

theorem terms_filter (r : Bool) (e f a b x y : ℕ) (u : List ℕ) :
    sumTerms (u.filterMap fun z =>
      let d := delta e f x y z
      if d = 0 then none else some (d, formsAt r x y z)) a b =
    (u.map (contribution r e f a b x y)).sum := by
  induction u with
  | nil => rfl
  | cons z zs ih =>
    rw [List.filterMap_cons,List.map_cons,List.sum_cons,← ih]
    by_cases h : delta e f x y z = 0
    · simp only [h,if_true,contribution,zero_mul,zero_add]
    · simp only [if_neg h]
      rw [add_comm]
      rfl

theorem ownerRows (r : Bool) (e f a b s : ℕ) :
    sumTerms (rowTerms r e f s) a b =
      ∑ x ∈ strict s 0 9, ∑ y ∈ strict s 1 9, ∑ z ∈ strict s 2 7,
        contribution r e f a b x y z := by
  simp only [rowTerms,terms_flat,terms_filter,to_strict]

def signedTotal (r : Bool) (e f a b z : ℕ) :=
  ∑ s ∈ range 8,
    (∑ i ∈ strict s 0 9, ∑ j ∈ strict s 1 9, ∑ l ∈ strict s 2 7,
      contribution r e f a b i j l) * guestAt r s z

theorem poly_eq (r : Bool) (e f a b z : ℕ) :
    poly r e f a b z = (signedTotal r e f a b z).toNat := by
  unfold poly signedTotal
  simp only [ownerRows]
  rw [← List.toFinset_range,List.sum_toFinset _ List.nodup_range]

theorem strict_mem {s i j n : ℕ} (h : i ∈ strict s j n) :
    i ≤ n ∧ (i < n ↔ s.testBit j = true) := by
  simp only [strict] at h
  split at h
  next e => exact ⟨(mem_range.mp h).le,iff_of_true (mem_range.mp h) e⟩
  next e =>
    obtain rfl := mem_singleton.mp h
    exact ⟨le_rfl,iff_of_false (lt_irrefl _) e⟩

end
end Pair54.Row.Live.High.Cache.Paired

-- 2026-12-18, Kasimir. Guest inclusion-exclusion at the three middle depths.
-- Adapts the visitorZ pattern of CodeWHighLocal by PiHiker and
-- matejbester (#974) to an arbitrary price function of the free leaves.

namespace Pair54.Row.Live.High.Cache.Paired
open Finset ShrincsGolfCandidate.CodeW
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 30000

def depths (s : ℕ) := (range 3).filter (fun j => s.testBit j = true)

def sib (j : ℕ) : Finset ℕ :=
  (range 8).filter fun i => 0 / 2^(3-j) = i / 2^(3-j) ∧
    0 / 2^(3-(j+1)) ≠ i / 2^(3-(j+1))

theorem sib_eq (j : ℕ) : sib j = sibling (origin 2) j := by
  ext i
  unfold sib sibling
  rw [mem_filter,mem_filter]
  rfl

def expansion (s : ℕ) (g : ℕ → ℤ) :=
  ∑ K ∈ (depths s).powerset, (-1 : ℤ)^K.card *
    ∑ T ∈ (K.biUnion sib).powerset, (-1 : ℤ)^T.card * g (7-T.card)

def atPrice (xs : List (ℤ × ℕ)) (g : ℕ → ℤ) :=
  (xs.map fun p => p.1 * g p.2).sum

def spike (h i : ℕ) : ℤ := if h = i then 1 else 0

/-- Check only the eight coefficients. No large powers are evaluated. -/
theorem multiplicity : ∀ s h : Fin 8,
    atPrice (pieces s.val) (spike h.val) = expansion s.val (spike h.val) := by
  decide +kernel

theorem small : ∀ s : Fin 8, ∀ p ∈ pieces s.val, p.2 < 8 := by decide +kernel

theorem spikes (g : ℕ → ℤ) (i : ℕ) (hi : i < 8) :
    ∑ h ∈ range 8, spike h i * g h = g i := by
  simp [spike,ite_mul,hi]

theorem sum_price (g : ℕ → ℤ) (xs : List (ℤ × ℕ))
    (h : ∀ p ∈ xs, p.2 < 8) :
    atPrice xs g = ∑ i ∈ range 8, atPrice xs (spike i) * g i := by
  induction xs with
  | nil => simp [atPrice]
  | cons p xs ih =>
    have mem : p.2 < 8 := h p (by simp)
    have tail := ih (fun q hq => h q (by simp [hq]))
    simp only [atPrice,List.map_cons,List.sum_cons,add_mul,sum_add_distrib] at tail ⊢
    rw [tail]
    congr 1
    simp only [mul_assoc,← mul_sum,spikes g p.2 mem]

theorem sum_expand (s : ℕ) (g : ℕ → ℤ) :
    expansion s g = ∑ i ∈ range 8, expansion s (spike i) * g i := by
  simp only [expansion,sum_mul]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro K _
  simp only [mul_assoc,← mul_sum]
  congr 1
  simp only [sum_mul]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro T _
  simp only [mul_assoc,← mul_sum,spikes g (7-T.card) (by omega)]

def weightAt (r : Bool) (x : ℕ) := if r then left+x else left+right+2*x

theorem guestAt_eq (rear : Bool) (s b : ℕ) (hs : s < 8) :
    guestAt rear s b =
      ∑ K ∈ (depths s).powerset, (-1 : ℤ)^K.card *
        ∑ T ∈ (K.biUnion (sibling (origin 2))).powerset,
          (-1 : ℤ)^T.card * (↑(weightAt rear (7-T.card)^b) : ℤ) := by
  let g := fun i => (↑(weightAt rear i^b) : ℤ)
  have he : sib = sibling (origin 2) := funext sib_eq
  change atPrice (pieces s) g = _
  rw [← he]
  change atPrice (pieces s) g = expansion s g
  rw [sum_price g _ (small ⟨s,hs⟩),sum_expand]
  exact sum_congr rfl fun i hi => congrArg (· * g i)
    (multiplicity ⟨s,hs⟩ ⟨i,mem_range.mp hi⟩)

end
end Pair54.Row.Live.High.Cache.Paired

-- 2026-12-18, Kasimir. Evaluate one owner's contribution, split by
-- first differing branch, against the two actual middle books.
-- Uses CodeWBase by PiHiker and matejbester (#974).

namespace Pair54.Row.Live.High.Cache.Paired
open Finset ShrincsGolfCandidate.CodeW
open ShrincsGolfCandidate.S2769.PairedVerify (books)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 30000

def cap3 (j : ℕ) := [9,9,7].getD j 0
def bound3 (x y z j : ℕ) := [x,y,z].getD j 0

def offered3 (e : ℕ) (u : Fin 256) (l j : ℕ) :=
  if agr 3 j 0 l then
    if agr 3 (j+1) 0 l then digitAt e u j + 1
    else cap3 j
  else 0

def allowable (e x y z : ℕ) (l : ℕ) (u : Fin 256) :=
  ∀ j < 3, offered3 e u l j ≤ bound3 x y z j

instance (e x y z l : ℕ) (u : Fin 256) : Decidable (allowable e x y z l u) := by
  unfold allowable
  infer_instance

variable {e f x y z : ℕ}

theorem digit_bound (he : e = 8 ∨ e = 9) (u : Fin 256) (j : ℕ) (hj : j < 3) :
    digitAt e u j < cap3 j := by
  have book : BookOK [8,8,6] e 256 (books.table e) := by
    rcases he with rfl|rfl
    · exact books.eight
    · exact books.nine
  have he' := u.isLt.trans_eq book.1.symm
  have hm : (books.table e).getD u.val [] ∈ books.table e := by
    rw [List.getD_eq_getElem _ _ he']
    exact List.getElem_mem he'
  have t := book.2 _ hm
  have b := t.2.2 j (by rw [t.1]; exact hj)
  unfold digitAt
  interval_cases j <;> exact Nat.lt_succ_of_le b

theorem ceiling_bound (he : e = 8 ∨ e = 9) (hf : f = 0 ∨ f = 8 ∨ f = 9)
    (u : RanksAt f) (j : ℕ) (hj : j < 3) : ceilingAt e f u j < cap3 j := by
  simp only [ceilingAt,max_lt_iff]
  refine ⟨digit_bound he _ j hj,?_⟩
  split
  · interval_cases j <;> decide
  next h => exact digit_bound (hf.resolve_left h) _ j hj

def rankPiece (e x y z : ℕ) (u : Fin 256) :=
  flag (digitAt e u 0 < x ∧ digitAt e u 1 < y ∧ digitAt e u 2 < z)

def allowedPrice (e x y z token : ℕ) :=
  ∑ l ∈ range 8, ∑ u : Fin 256, if allowable e x y z l u then
    (if l = 0 then token else 1) else 0

theorem allowed_cases (he : e = 8 ∨ e = 9) (hx : x < 10) (hy : y < 10) (hz : z < 8)
    (l : ℕ) (hl : l < 8) (u : Fin 256) (token : ℕ) :
    (if allowable e x y z l u then (if l = 0 then token else 1) else 0) =
      if l = 0 then rankPiece e x y z u * token
      else if l = 1 then if z = 7 then rankPiece e x y 7 u else 0
      else if l < 4 then if y = 9 then rankPiece e x 9 7 u else 0
      else if x = 9 then 1 else 0 := by
  have b₁ : digitAt e u 1 < 9 := digit_bound he u 1 (by decide)
  have b₂ : digitAt e u 2 < 7 := digit_bound he u 2 (by decide)
  have eq : allowable e x y z l u ↔
      offered3 e u l 0 ≤ x ∧ offered3 e u l 1 ≤ y ∧ offered3 e u l 2 ≤ z := by
    refine ⟨fun h => ⟨h 0 (by decide),h 1 (by decide),h 2 (by decide)⟩,?_⟩
    rintro ⟨h0,h1,h2⟩ j hj
    interval_cases j
    exacts [h0,h1,h2]
  simp only [eq]
  interval_cases l <;>
    norm_num [offered3,agr,show cap3 0 = 9 by rfl,show cap3 1 = 9 by rfl,
      show cap3 2 = 7 by rfl,rankPiece,flag] <;> split_ifs <;> simp_all <;> omega

theorem allowedPrice_eq (he : e = 8 ∨ e = 9)
    (hx : x < 10) (hy : y < 10) (hz : z < 8) (token : ℕ) :
    allowedPrice e x y z token = readAt e x y z * token + outsideAt e x y z := by
  have rank (j k : ℕ) (hj : j < 10) (hk : k < 8) :
      ∑ u : Fin 256, rankPiece e x j k u = readAt e x j k :=
    (prefixCount he hx hj hk).symm
  have base (l : ℕ) (hl : l < 8) :
      (∑ u : Fin 256, if allowable e x y z l u then
        (if l = 0 then token else 1) else 0) =
      if l = 0 then readAt e x y z * token
      else if l = 1 then if z = 7 then readAt e x y 7 else 0
      else if l < 4 then if y = 9 then readAt e x 9 7 else 0
      else if x = 9 then 256 else 0 := by
    simp only [allowed_cases he hx hy hz l hl]
    split_ifs <;> simp only [← sum_mul,rank _ _ hy hz,rank _ _ hy (by decide : 7 < 8),
      rank _ _ (by decide : 9 < 10) (by decide : 7 < 8),sum_const_zero,sum_const,
      card_univ,Fintype.card_fin,smul_eq_mul,mul_one]
  rw [allowedPrice,sum_congr rfl (fun i hi => base i (mem_range.mp hi))]
  simp only [sum_range_succ,sum_range_zero]
  norm_num [outsideAt]
  split_ifs <;> omega

theorem forms_front (hx : x < 10) (hy : y < 10) (hz : z < 8) :
    formsAt false x y z =
      (allowedPrice 8 x y z left + allowedPrice 9 x y z right, 1) := by
  rw [allowedPrice_eq (.inl rfl) hx hy hz,allowedPrice_eq (.inr rfl) hx hy hz]
  simp only [formsAt,Bool.false_eq_true,if_false]
  congr 1
  omega

theorem forms_rear (hx : x < 10) (hy : y < 10) (hz : z < 8) :
    formsAt true x y z =
      (allowedPrice 9 x y z left,allowedPrice 8 x y z left) := by
  rw [allowedPrice_eq (.inr rfl) hx hy hz,allowedPrice_eq (.inl rfl) hx hy hz]
  rfl

end
end Pair54.Row.Live.High.Cache.Paired

-- 2026-12-18, Kasimir. Guest expansion for labelled visitors.
-- Adapted from Live.signed_all and Live.exclude_eq in CodeWLiveRank
-- by PiHiker and matejbester (#974).
namespace Pair54.Row.Live.High.Cache.Paired
open Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 30000

def alt (S : Finset ℕ) (f : Finset ℕ → ℤ) :=
  ∑ T ∈ S.powerset, (-1 : ℤ)^T.card * f T

open Classical in
theorem alt_all (S : Finset ℕ) (P : ℕ → Prop) [DecidablePred P] (b : ℤ) :
    alt S (fun T => if ∀ i ∈ T, P i then b else 0) =
      if ∀ i ∈ S, ¬P i then b else 0 := by
  let z (i : ℕ) : ℤ := if P i then 1 else 0
  have e (i) : 1 - z i = if ¬P i then 1 else 0 := by unfold z; split <;> simp_all
  have h := congrArg (· * b) (prod_sub (fun _ => (1:ℤ)) z S)
  simp only [e,prod_const_one,mul_one,z,prod_boole,sum_mul,mul_assoc,ite_mul,one_mul,zero_mul] at h
  exact h.symm

theorem alt_sum {α : Type} [Fintype α] (S : Finset ℕ) (g : Finset ℕ → α → ℤ) :
    alt S (fun T => ∑ i, g T i) = ∑ i, alt S (fun T => g T i) := by
  simp only [alt,mul_sum]
  exact sum_comm

def seen {α : Type} (l : α → ℕ) (x : ℕ) := ∃ i, l i = x
def missing {α : Type} (l : α → ℕ) (s : ℕ) :=
  ∀ j ∈ depths s, ¬∀ x ∈ sib j, seen l x

open Classical in
theorem alt_missing {n : ℕ} (l : Fin n → ℕ) (s : ℕ) (b : ℤ) :
    alt (depths s) (fun K => alt (K.biUnion sib) fun T =>
      if ∀ i, l i ∉ T then b else 0) = if missing l s then b else 0 := by
  have outside (T : Finset ℕ) : (∀ i, l i ∉ T) ↔ ∀ x ∈ T, ¬seen l x := by
    exact ⟨fun h x hx ⟨i,hi⟩ => h i (hi.symm ▸ hx),
      fun h i hi => h _ hi ⟨i,rfl⟩⟩
  have inside (K : Finset ℕ) : (∀ x ∈ K.biUnion sib, ¬¬seen l x) ↔
      ∀ j ∈ K, ∀ x ∈ sib j, seen l x := by
    simp only [not_not,mem_biUnion]
    exact ⟨fun h j hj x hx => h _ ⟨j,hj,hx⟩,fun h x ⟨j,hj,hx⟩ => h j hj x hx⟩
  simp only [outside,alt_all _ (fun x => ¬seen l x),inside]
  refine (alt_all (depths s) (fun j => ∀ x ∈ sib j, seen l x) b).trans ?_
  exact if_congr Iff.rfl rfl rfl

open Classical in
theorem labels {α : Type} [Fintype α] (l : α → ℕ) (w : α → ℕ) (b s : ℕ) :
    alt (depths s) (fun K => alt (K.biUnion sib) fun T =>
      (↑((∑ u, if l u ∉ T then w u else 0)^b) : ℤ)) =
    ∑ d : Fin b → α, if missing (fun i => l (d i)) s then
      (↑(∏ i, w (d i)) : ℤ) else 0 := by
  have price (T : Finset ℕ) :
      (↑((∑ u, if l u ∉ T then w u else 0)^b) : ℤ) =
      ∑ d : Fin b → α, if ∀ i, l (d i) ∉ T then (↑(∏ i, w (d i)) : ℤ) else 0 := by
    rw [show (∑ u, if l u ∉ T then w u else 0)^b =
      ∏ _i : Fin b, ∑ u, if l u ∉ T then w u else 0 by simp]
    rw [Fintype.prod_sum (κ := fun _ : Fin b => α)]
    simp only [prod_ite_zero,mem_univ,true_implies,Nat.cast_sum,Nat.cast_ite,Nat.cast_zero]
  simp only [price,alt_sum]
  exact sum_congr rfl fun d _ => alt_missing (n := b) (fun i => l (d i)) s (↑(∏ i, w (d i)) : ℤ)

abbrev Guest (r : Bool) := Fin 8 × Fin (if r then 1 else 2)

def token (l i : ℕ) := if l = 0 then (if i = 0 then left else right) else 1

theorem leaf_total (r : Bool) (l : ℕ) :
    ∑ i : Fin (if r then 1 else 2), token l i.val =
      if l = 0 then left + (if r then 0 else right) else (if r then 1 else 2) := by
  cases r
  · rw [show (if false then 1 else 2 : ℕ) = 2 by rfl,Fin.sum_univ_two]
    by_cases h : l = 0 <;> simp [token,h]
  · simp [token]

theorem guest_price (r : Bool) (K T : Finset ℕ) (ht : T ⊆ K.biUnion sib) :
    (∑ u : Guest r, if u.1.val ∉ T then token u.1.val u.2.val else 0) =
      weightAt r (7-T.card) := by
  have sub : T ⊆ range 8 := by
    intro x hx
    obtain ⟨_,_,h⟩ := mem_biUnion.mp (ht hx)
    exact (mem_filter.mp h).1
  have nz : 0 ∉ T := by
    intro h
    obtain ⟨_,_,t⟩ := mem_biUnion.mp (ht h)
    exact (mem_filter.mp t).2.2 rfl
  let c := if r then (1:ℕ) else 2
  let d := left + (if r then 0 else right)
  let f := fun l => if l ∉ T then (if l = 0 then d else c) else 0
  have eq : (∑ u : Guest r, if u.1.val ∉ T then token u.1.val u.2.val else 0) =
      ∑ l ∈ range 8, f l := by
    rw [Fintype.sum_prod_type,← Fin.sum_univ_eq_sum_range f]
    apply sum_congr rfl
    intro l _
    by_cases h : l.val ∈ T
    · simp [f,h]
    · simp only [h,not_false_eq_true,if_true,leaf_total,f,c,d]
  rw [eq]
  have z : 0 ∈ range 8 \ T := by simp [nz]
  have e : ∑ l ∈ range 8, f l = ∑ l ∈ range 8 \ T, if l = 0 then d else c := by
    unfold f
    rw [← sum_filter]
    congr 1
    ext x
    simp
  rw [e,← add_sum_erase _ _ z]
  have h : (∑ l ∈ (range 8 \ T).erase 0, if l = 0 then d else c) =
      ((range 8 \ T).erase 0).card * c := by
    rw [← smul_eq_mul,← sum_const]
    exact sum_congr rfl fun i hi => if_neg (mem_erase.mp hi).1
  rw [h,card_erase_of_mem z,card_sdiff_of_subset sub,card_range]
  cases r <;> simp [weightAt,c,d] <;> omega

open Classical in
theorem guest_average (r : Bool) (s b : ℕ) (hs : s < 8) :
    guestAt r s b =
    ∑ d : Fin b → Guest r,
      if missing (fun i => (d i).1.val) s then
        (↑(∏ i, token (d i).1.val (d i).2.val) : ℤ) else 0 := by
  rw [← labels (fun u : Guest r => u.1.val) (fun u => token u.1.val u.2.val)]
  rw [guestAt_eq r s b hs]
  simp only [alt]
  refine sum_congr rfl fun K _ => congrArg (_ * ·) ?_
  refine sum_congr rfl fun T ht => ?_
  rw [guest_price r K T (mem_powerset.mp ht)]

end
end Pair54.Row.Live.High.Cache.Paired

-- 2026-12-18, Kasimir. Eliminate the three target differences against
-- arbitrary owner prices. The order and leaf choices remain fixed.
namespace Pair54.Row.Live.High.Cache.Paired
open Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 30000

def signAt (w x n : ℕ) : ℤ :=
  if x = n then 1 else if w = x then -1 else 0

def selected (s j w n : ℕ) := if s.testBit j then w else n
def parity (s j : ℕ) : ℤ := if s.testBit j then -1 else 1

theorem signed_eq (e f x y z : ℕ) (u : RanksAt f)
    (hu : ∀ j < 3, ceilingAt e f u j < cap3 j)
    (hx : x ≤ 9) (hy : y ≤ 9) (hz : z ≤ 7) :
    signedAt e f x y z u =
      signAt (ceilingAt e f u 0) x 9 *
      (signAt (ceilingAt e f u 1) y 9 * signAt (ceilingAt e f u 2) z 7) := by
  let a := fun j v => (flag (ceilingAt e f u j < v) : ℤ)
  have th (i j k : ℕ) : (threshold e f i j k u : ℤ) = a 0 i * (a 1 j * a 2 k) := by
    simp only [threshold,a,flag,ite_and]
    split_ifs <;> simp
  have step (g : ℕ → ℤ) (i n : ℕ) (y : ℤ) :
      diff (fun t => y * g t) i n = y * diff g i n := by
    unfold diff
    split <;> simp [mul_sub]
  have nextStep (g : ℕ → ℤ) (i n : ℕ) (y : ℤ) :
      diff (fun t => g t * y) i n = diff g i n * y := by
    unfold diff
    split <;> simp [sub_mul]
  simp only [signedAt,th,step,nextStep]
  exact congrArg₂ (· * ·)
    (signedMask _ _ 9 (hu 0 (by decide)) hx)
    (congrArg₂ (· * ·) (signedMask _ _ 9 (hu 1 (by decide)) hy)
      (signedMask _ _ 7 (hu 2 (by decide)) hz))

theorem sign_single (s j w n : ℕ) (h : w < n) (g : ℕ → ℤ) :
    ∑ i ∈ strict s j n, signAt w i n * g i =
      parity s j * g (selected s j w n) := by
  unfold strict selected parity
  split
  · rw [sum_eq_single_of_mem w (mem_range.mpr h)]
    · simp [signAt,h.ne]
    · intro i hi hne
      simp only [signAt,if_neg (mem_range.mp hi).ne,if_neg (Ne.symm hne),zero_mul]
  · simp [signAt]

theorem parity_eq : ∀ s : Fin 8,
    parity s.val 0 * (parity s.val 1 * parity s.val 2) = (-1 : ℤ)^(depths s.val).card := by
  decide +kernel

theorem mask_image : (range 8).image depths = (range 3).powerset := by decide +kernel

theorem mask_sum (g : Finset ℕ → ℤ) :
    ∑ s ∈ range 8, g (depths s) = ∑ S ∈ (range 3).powerset, g S := by
  rw [← mask_image,sum_image]
  apply card_image_iff.mp
  rw [mask_image,card_powerset,card_range,card_range]
  decide

theorem signs (e f s : ℕ) (hs : s < 8) (u : RanksAt f)
    (hu : ∀ j < 3, ceilingAt e f u j < cap3 j)
    (g : ℕ → ℕ → ℕ → ℤ) :
    (∑ x ∈ strict s 0 9, ∑ y ∈ strict s 1 9, ∑ z ∈ strict s 2 7,
      signedAt e f x y z u * g x y z) =
    (-1 : ℤ)^(depths s).card *
      g (selected s 0 (ceilingAt e f u 0) 9)
        (selected s 1 (ceilingAt e f u 1) 9)
        (selected s 2 (ceilingAt e f u 2) 7) := by
  let p := fun j i => signAt (ceilingAt e f u j) i (cap3 j)
  have eq : (∑ x ∈ strict s 0 9, ∑ y ∈ strict s 1 9, ∑ z ∈ strict s 2 7,
      signedAt e f x y z u * g x y z) =
      ∑ x ∈ strict s 0 9, p 0 x * ∑ y ∈ strict s 1 9, p 1 y *
        ∑ z ∈ strict s 2 7, p 2 z * g x y z := by
    simp only [mul_sum]
    refine sum_congr rfl fun x hx => sum_congr rfl fun y hy => sum_congr rfl fun z hz => ?_
    rw [signed_eq _ _ _ _ _ _ hu (strict_mem hx).1 (strict_mem hy).1 (strict_mem hz).1,
      mul_assoc,mul_assoc]
    rfl
  have h0 : ceilingAt e f u 0 < 9 := hu 0 (by decide)
  have h1 : ceilingAt e f u 1 < 9 := hu 1 (by decide)
  have h2 : ceilingAt e f u 2 < 7 := hu 2 (by decide)
  rw [eq,← parity_eq ⟨s,hs⟩]
  simp only [p,show cap3 0 = 9 by rfl,show cap3 1 = 9 by rfl,show cap3 2 = 7 by rfl]
  rw [sign_single _ _ _ _ h0,sign_single _ _ _ _ h1,sign_single _ _ _ _ h2]
  simp only [mul_assoc]

end
end Pair54.Row.Live.High.Cache.Paired

-- 2026-12-18, Kasimir. Evaluate a finite signed expansion against
-- a labelled target, keeping both choices in the second moment.

namespace Pair54.Row.Live.High.Cache.Paired
open Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 30000

def chosen (e f s : ℕ) (u : RanksAt f) (j : ℕ) :=
  selected s j (ceilingAt e f u j) (cap3 j)

def priceRows (r : Bool) (a b x y z : ℕ) :=
  let v := formsAt r x y z
  (↑(v.1^a * v.2^b) : ℤ)

theorem oneFace (r : Bool) {e f s : ℕ} (a b : ℕ) (he : e = 8 ∨ e = 9)
    (hf : f = 0 ∨ f = 8 ∨ f = 9) (hs : s < 8) :
    (∑ i ∈ strict s 0 9, ∑ j ∈ strict s 1 9, ∑ l ∈ strict s 2 7,
      contribution r e f a b i j l) =
      ∑ u : RanksAt f, (-1 : ℤ)^(depths s).card *
        priceRows r a b (chosen e f s u 0) (chosen e f s u 1) (chosen e f s u 2) := by
  let val := fun i j l u => signedAt e f i j l u * priceRows r a b i j l
  have E : (∑ i ∈ strict s 0 9, ∑ j ∈ strict s 1 9, ∑ l ∈ strict s 2 7,
      contribution r e f a b i j l) =
      ∑ i ∈ strict s 0 9, ∑ j ∈ strict s 1 9, ∑ l ∈ strict s 2 7, ∑ u, val i j l u := by
    refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => sum_congr rfl fun l hl => ?_
    change delta e f i j l * priceRows r a b i j l = _
    rw [deltaSum he hf (Nat.lt_succ_of_le (strict_mem hi).1)
      (Nat.lt_succ_of_le (strict_mem hj).1) (Nat.lt_succ_of_le (strict_mem hl).1),sum_mul]
  rw [E]
  have swap (i : ℕ) :
      (∑ j ∈ strict s 1 9, ∑ l ∈ strict s 2 7, ∑ u, val i j l u) =
      ∑ u, ∑ j ∈ strict s 1 9, ∑ l ∈ strict s 2 7, val i j l u := by
    conv_rhs => rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_comm
  simp only [swap]
  rw [sum_comm]
  exact sum_congr rfl fun u _ => signs e f s hs u (ceiling_bound he hf u) (priceRows r a b)

theorem priceTotal (r : Bool) {e f : ℕ} (a b z : ℕ) (he : e = 8 ∨ e = 9)
    (hf : f = 0 ∨ f = 8 ∨ f = 9) :
    signedTotal r e f a b z =
      ∑ u : RanksAt f, ∑ s ∈ range 8, (-1 : ℤ)^(depths s).card *
        priceRows r a b (chosen e f s u 0) (chosen e f s u 1) (chosen e f s u 2) *
        guestAt r s z := by
  rw [signedTotal]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun s hs => ?_
  rw [oneFace r a b he hf (mem_range.mp hs),sum_mul]

theorem chosen_lt {e f : ℕ} (s : ℕ) (u : RanksAt f) (he : e = 8 ∨ e = 9)
    (hf : f = 0 ∨ f = 8 ∨ f = 9) :
    chosen e f s u 0 < 10 ∧ chosen e f s u 1 < 10 ∧ chosen e f s u 2 < 8 := by
  have h (j : ℕ) (hj : j < 3) : chosen e f s u j ≤ cap3 j := by
    unfold chosen selected
    split
    · exact (ceiling_bound he hf u j hj).le
    · exact le_rfl
  exact ⟨Nat.lt_succ_of_le (h 0 (by decide)),Nat.lt_succ_of_le (h 1 (by decide)),
    Nat.lt_succ_of_le (h 2 (by decide))⟩

end
end Pair54.Row.Live.High.Cache.Paired

-- 2026-12-18, Kasimir. One marked trial for each owner or visitor.

namespace Pair54.Row.Live.High.Cache.Paired
open Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 30000

abbrev Owner (r : Bool) := Guest r × Fin 256

def energyAt (r t : Bool) (i : ℕ) :=
  if r then (if t then 8 else 9) else (if i = 0 then 8 else 9)

def fit (r t : Bool) (x y z : ℕ) (u : Owner r) :=
  allowable (energyAt r t u.1.2.val) x y z u.1.1.val u.2

instance (r t : Bool) (x y z : ℕ) (u : Owner r) : Decidable (fit r t x y z u) := by
  unfold fit
  infer_instance

def mark (r : Bool) (u : Owner r) := token u.1.1.val u.1.2.val
def tag (r : Bool) (u : Guest r) := token u.1.val u.2.val

def rowCost (r t : Bool) (x y z : ℕ) :=
  ∑ u : Owner r, if fit r t x y z u then mark r u else 0

theorem row_group (r t : Bool) (x y z : ℕ) : rowCost r t x y z =
    ∑ i : Fin (if r then 1 else 2),
      allowedPrice (energyAt r t i.val) x y z (if i.val = 0 then left else right) := by
  rw [rowCost,Fintype.sum_prod_type,Fintype.sum_prod_type,sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [allowedPrice,← Fin.sum_univ_eq_sum_range]
  rfl

theorem cost_front (x y z : ℕ) :
    rowCost false false x y z =
      allowedPrice 8 x y z left + allowedPrice 9 x y z right := by
  rw [row_group]
  let g := fun i : Fin 2 => allowedPrice (energyAt false false i.val)
    x y z (if i.val = 0 then left else right)
  change (∑ i : Fin 2, g i) = _
  exact Fin.sum_univ_two g

theorem cost_rear (t : Bool) (x y z : ℕ) :
    rowCost true t x y z = allowedPrice (if t then 8 else 9) x y z left := by
  rw [row_group]
  let g := fun i : Fin 1 => allowedPrice (energyAt true t i.val)
    x y z (if i.val = 0 then left else right)
  change (∑ i : Fin 1, g i) = _
  rw [Fin.sum_univ_one]
  rfl

theorem costs {x y z : ℕ} (hx : x < 10) (hy : y < 10) (hz : z < 8)
    (r : Bool) {b : ℕ} (hb : r = false → b = 0) :
    (formsAt r x y z).1 = rowCost r false x y z ∧
    (formsAt r x y z).2 ^ b = rowCost r true x y z ^ b := by
  cases r
  · rw [forms_front hx hy hz,hb rfl,cost_front,pow_zero,pow_zero]
    exact ⟨rfl,rfl⟩
  · rw [forms_rear hx hy hz,cost_rear,cost_rear]
    exact ⟨rfl,rfl⟩

theorem labels_owner (r t : Bool) (x y z a : ℕ) :
    (↑(rowCost r t x y z ^ a) : ℤ) =
      ∑ u : Fin a → Owner r, if ∀ i, fit r t x y z (u i)
        then (↑(∏ i, mark r (u i)) : ℤ) else 0 := by
  rw [show rowCost r t x y z ^ a = ∏ _i : Fin a, rowCost r t x y z by simp]
  unfold rowCost
  rw [Fintype.prod_sum (κ := fun _ : Fin a => Owner r)]
  simp only [prod_ite_zero,mem_univ,true_implies,Nat.cast_sum,Nat.cast_ite,Nat.cast_zero]

abbrev Trial (r : Bool) (a b z : ℕ) :=
  (Fin a → Owner r) × (Fin b → Owner r) × (Fin z → Guest r)

variable {r : Bool} {a b z : ℕ}

def productTag (v : Trial r a b z) :=
  (∏ i, mark r (v.1 i)) * (∏ i, mark r (v.2.1 i)) * (∏ i, tag r (v.2.2 i))

def trialFits (s x y l : ℕ) (v : Trial r a b z) :=
  (∀ i, fit r false x y l (v.1 i)) ∧ (∀ i, fit r true x y l (v.2.1 i)) ∧
  missing (fun i => (v.2.2 i).1.val) s

theorem triple_sum {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
    (g : A → ℤ) (h : B → ℤ) (u : C → ℤ) :
    (∑ i, g i) * (∑ j, h j) * (∑ k, u k) =
      ∑ v : A × B × C, g v.1 * h v.2.1 * u v.2.2 := by
  rw [sum_mul,sum_mul,Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  conv_lhs => lhs; rw [mul_sum]
  rw [sum_mul,Fintype.sum_prod_type]
  exact sum_congr rfl fun j _ => mul_sum _ _ _

open Classical in
theorem trial_price {s x y l : ℕ} (hs : s < 8)
    (hx : x < 10) (hy : y < 10) (hl : l < 8) (hb : r = false → b = 0) :
    priceRows r a b x y l * guestAt r s z =
      ∑ v : Trial r a b z, if trialFits s x y l v then (productTag v : ℤ) else 0 := by
  obtain ⟨p,q⟩ := costs hx hy hl r hb
  simp only [priceRows,p,q,Nat.cast_mul,labels_owner,guest_average r s z hs]
  rw [triple_sum]
  refine sum_congr rfl fun v _ => ?_
  simp only [trialFits,productTag,tag,Nat.cast_mul,ite_and]
  split_ifs <;> simp

open Classical in
theorem trial_total {e f : ℕ} (he : e = 8 ∨ e = 9)
    (hf : f = 0 ∨ f = 8 ∨ f = 9) (hb : r = false → b = 0) :
    signedTotal r e f a b z =
      ∑ u : RanksAt f, ∑ v : Trial r a b z, ∑ s ∈ range 8, (-1 : ℤ)^(depths s).card *
        (if trialFits s (chosen e f s u 0) (chosen e f s u 1) (chosen e f s u 2) v
        then (productTag v : ℤ) else 0) := by
  rw [priceTotal r a b z he hf]
  refine sum_congr rfl fun u _ => ?_
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun s hs => ?_
  obtain ⟨hx,hy,hl⟩ := chosen_lt s u he hf
  rw [mul_assoc,trial_price (mem_range.mp hs) hx hy hl hb,mul_sum]

end
end Pair54.Row.Live.High.Cache.Paired

-- 2026-12-18, Kasimir. Eliminate the two alternating sums and recover
-- an ordinary sum of nonnegative contributions from covered trials.
namespace Pair54.Row.Live.High.Cache.Paired
open Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 30000

variable {e f a b z : ℕ} {r : Bool}

def offered (t : Bool) (x : Owner r) :=
  offered3 (energyAt r t x.1.2.val) x.2 x.1.1.val

theorem offered_cap (t : Bool) (x : Owner r) (j : ℕ) (hj : j < 3) :
    offered t x j ≤ cap3 j := by
  unfold offered offered3
  split
  · split
    · have h : energyAt r t x.1.2.val = 8 ∨ energyAt r t x.1.2.val = 9 := by
        cases r <;> cases t <;> by_cases hu : x.1.2.val = 0 <;> simp [energyAt, hu]
      exact digit_bound h _ _ hj
    · exact le_rfl
  · exact Nat.zero_le _

theorem chosen_fit (s : ℕ) (u : RanksAt f) (t : Bool) (x : Owner r) :
    fit r t (chosen e f s u 0) (chosen e f s u 1) (chosen e f s u 2) x ↔
      ∀ j ∈ depths s, offered t x j ≤ ceilingAt e f u j := by
  have B (j : ℕ) (hj : j < 3) :
      bound3 (chosen e f s u 0) (chosen e f s u 1) (chosen e f s u 2) j =
      chosen e f s u j := by interval_cases j <;> rfl
  constructor
  · intro h j hj
    obtain ⟨le,tst⟩ := mem_filter.mp hj
    have d := h j (mem_range.mp le)
    rw [B _ (mem_range.mp le),chosen,selected,if_pos tst] at d
    exact d
  · intro h j hj
    rw [B _ hj,chosen,selected]
    split
    next ht => exact h _ (mem_filter.mpr ⟨mem_range.mpr hj,ht⟩)
    next => exact offered_cap t x j hj

def blocked (e : ℕ) (u : RanksAt f) (v : Trial r a b z) (j : ℕ) :=
  (∀ i, offered false (v.1 i) j ≤ ceilingAt e f u j) ∧
  (∀ i, offered true (v.2.1 i) j ≤ ceilingAt e f u j) ∧
  ¬∀ x ∈ sib j, seen (fun i => (v.2.2 i).1.val) x

theorem trial_iff (s : ℕ) (u : RanksAt f) (v : Trial r a b z) :
    trialFits s (chosen e f s u 0) (chosen e f s u 1) (chosen e f s u 2) v ↔
    ∀ j ∈ depths s, blocked e u v j := by
  simp only [trialFits,chosen_fit,missing,blocked]
  exact ⟨fun h j hj => ⟨fun i => h.1 i j hj,fun i => h.2.1 i j hj,h.2.2 j hj⟩,
    fun h => ⟨fun i j hj => (h j hj).1 i,fun i j hj => (h j hj).2.1 i,
      fun j hj => (h j hj).2.2⟩⟩

def supports (e : ℕ) (u : RanksAt f) (v : Trial r a b z) :=
  ∀ j ∈ range 3, (∃ i, ceilingAt e f u j < offered false (v.1 i) j) ∨
    (∃ i, ceilingAt e f u j < offered true (v.2.1 i) j) ∨
    ∀ x ∈ sib j, seen (fun i => (v.2.2 i).1.val) x

theorem unblocked (u : RanksAt f) (v : Trial r a b z) :
    (∀ j ∈ range 3, ¬blocked e u v j) ↔ supports e u v := by
  classical
  unfold supports blocked
  apply forall_congr'
  intro j
  apply forall_congr'
  intro _
  rw [not_and_or,not_and_or,not_not]
  simp only [not_forall,not_le]

open Classical in
theorem support_price (u : RanksAt f) (v : Trial r a b z) :
    (∑ s ∈ range 8, (-1 : ℤ)^(depths s).card *
        (if trialFits s (chosen e f s u 0) (chosen e f s u 1) (chosen e f s u 2) v
        then (productTag v : ℤ) else 0)) =
    if supports e u v then (productTag v : ℤ) else 0 := by
  simp only [trial_iff]
  rw [mask_sum (fun S => (-1 : ℤ)^S.card *
    (if ∀ j ∈ S, blocked e u v j then (productTag v : ℤ) else 0))]
  refine (alt_all (range 3) (blocked e u v) (productTag v : ℤ)).trans ?_
  exact if_congr (unblocked u v) rfl rfl

open Classical in
theorem poly_supports (he : e = 8 ∨ e = 9)
    (hf : f = 0 ∨ f = 8 ∨ f = 9) (hb : r = false → b = 0) :
    poly r e f a b z =
      ∑ u : RanksAt f, ∑ v : Trial r a b z,
        if supports e u v then productTag v else 0 := by
  rw [poly_eq,trial_total he hf hb]
  simp only [support_price]
  let g := fun (u : RanksAt f) (v : Trial r a b z) =>
    if supports e u v then productTag v else 0
  have E : (↑(∑ u, ∑ v, g u v) : ℤ) =
      ∑ u : RanksAt f, ∑ v : Trial r a b z,
        if supports e u v then (productTag v : ℤ) else 0 := by
    simp only [g,Nat.cast_sum,Nat.cast_ite,Nat.cast_zero]
  rw [← E,Int.toNat_natCast]

end
end Pair54.Row.Live.High.Cache.Paired

-- 2026-12-18, Kasimir. Count labelled trials with prescribed child
-- populations and one or two independently drawn target ranks.
namespace Pair54.Row.Live.High.Cache.Paired
open Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 30000

variable {e f a b z i j : ℕ} {r : Bool}

def leftHit (r : Bool) (x : Guest r) := if x.1.val = 0 ∧ x.2.val = 0 then 1 else 0
def rightHit (r : Bool) (x : Guest r) := if x.1.val = 0 ∧ x.2.val ≠ 0 then 1 else 0

def totalHits (g : Guest r → ℕ) (v : Trial r a b z) :=
  (∑ i, g (v.1 i).1) + (∑ i, g (v.2.1 i).1) + (∑ i, g (v.2.2 i))

theorem total_le (g : Guest r → ℕ) (h : ∀ x, g x ≤ 1) (v : Trial r a b z) :
    totalHits g v ≤ a+b+z := by
  have one {n : ℕ} (u : Fin n → Guest r) : ∑ i, g (u i) ≤ n := by
    refine le_trans (sum_le_sum (g := fun _ => 1) fun _ _ => h _) ?_
    simp
  exact Nat.add_le_add (Nat.add_le_add (one fun i => (v.1 i).1)
    (one fun i => (v.2.1 i).1)) (one v.2.2)

theorem token_eq (x : Guest r) : token x.1.val x.2.val =
    left ^ leftHit r x * right ^ rightHit r x := by
  unfold token leftHit rightHit
  by_cases p : x.1.val = 0 <;> by_cases q : x.2.val = 0 <;>
    simp only [p,q,ne_eq,eq_self,not_true_eq_false,not_false_eq_true,and_true,and_false,
      true_and,false_and,if_true,if_false,pow_zero,pow_one,one_mul,mul_one]

theorem product_eq (v : Trial r a b z) :
    productTag v = left^(totalHits (leftHit r) v + 13*totalHits (rightHit r) v) := by
  have p {n : ℕ} (d : Fin n → Guest r) :
      ∏ i, token (d i).1.val (d i).2.val =
        left ^ ((∑ i, leftHit r (d i)) + 13*(∑ i, rightHit r (d i))) := by
    simp only [token_eq]
    exact tagProduct (fun i => leftHit r (d i)) (fun i => rightHit r (d i))
  unfold productTag mark tag
  rw [p (fun i => (v.1 i).1),p (fun i => (v.2.1 i).1),p v.2.2,← pow_add,← pow_add]
  congr 1
  unfold totalHits
  omega

theorem card_trial (r : Bool) (f a b z : ℕ) :
    Fintype.card (RanksAt f × Trial r a b z) = denom r f (a+b+z) (a+b) := by
  simp only [RanksAt,Trial,Owner,Guest,Fintype.card_prod,
    Fintype.card_fun,Fintype.card_fin,denom]
  cases r <;> by_cases h : f = 0 <;>
    simp only [h,if_true,if_false,Bool.false_eq_true,mul_one,show (8:ℕ)*2 = 16 by decide,pow_add,mul_pow] <;> ring

open Classical in
theorem field_count (he : e = 8 ∨ e = 9)
    (hf : f = 0 ∨ f = 8 ∨ f = 9) (hb : r = false → b = 0)
    (hm : a+b+z ≤ 12) (hi : i ≤ a+b+z) (j : ℕ) :
    End.field 176 (poly r e f a b z) (i+13*j) =
      ∑ u : RanksAt f, ∑ v : Trial r a b z,
        if totalHits (leftHit r) v = i ∧ totalHits (rightHit r) v = j ∧
          supports e u v then 1 else 0 := by
  let α := RanksAt f × Trial r a b z
  let x := fun t : α => totalHits (leftHit r) t.2
  let y := fun t : α => totalHits (rightHit r) t.2
  let ok := fun t : α => supports e t.1 t.2
  have hc : Fintype.card α < 2^176 := (card_trial r f a b z).trans_lt
    (denom_bound _ _ _ _ (by omega) hm)
  have ex : poly r e f a b z = tagged x y (fun t => if ok t then 1 else 0) := by
    rw [poly_supports he hf hb,tagged]
    conv_rhs => rw [Fintype.sum_prod_type]
    simp only [x,y,ok,product_eq,mul_ite,mul_zero,mul_one]
  rw [ex,recoverTrials x y ok i j _ hi hm (fun t =>
    total_le (leftHit r) (fun u => by unfold leftHit; split <;> omega) t.2) hc,
    Fintype.sum_prod_type]

end
end Pair54.Row.Live.High.Cache.Paired

-- 2026-12-18, Kasimir. Exact finite probabilities for the two paired tables.
-- The live condition follows CodeWLiveRank by PiHiker and matejbester (#974).
namespace Pair54.Row.Live.High.Cache.Paired
open ShrincsGolfCandidate.CodeW Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 30000

variable {e f a b z i j : ℕ} {r : Bool}

abbrev SampleAt (r : Bool) (f a b z : ℕ) := RanksAt f × Trial r a b z

def keep (e : ℕ) (t : SampleAt r f a b z) :=
  a+b+totalHits (leftHit r) t.2+totalHits (rightHit r) t.2 ≠ 0 ∧ supports e t.1 t.2

open Classical in
def atom (e i j : ℕ) (t : SampleAt r f a b z) :=
  if totalHits (leftHit r) t.2 = i ∧ totalHits (rightHit r) t.2 = j ∧ keep e t
  then (1:ℚ) else 0

theorem mass_law (he : e = 8 ∨ e = 9) (hf : f = 0 ∨ f = 8 ∨ f = 9)
    (hb : r = false → b = 0) (hm : a+b+z ≤ 12) (hi : i ≤ a+b+z) (j : ℕ) :
    probability (poly r e f a b z) (denom r f (a+b+z) (a+b)) (a+b) i j =
      umean (SampleAt r f a b z) (atom e i j) := by
  classical
  rw [probability,umean,card_trial]
  split
  next h =>
    have zero (u : SampleAt r f a b z) : atom e i j u = 0 := by
      unfold atom keep
      split
      next ok =>
        have := ok.2.2.1
        rw [ok.1,ok.2.1] at this
        exact (this h).elim
      next => rfl
    simp only [zero,sum_const_zero,zero_div]
  next h =>
    rw [field_count he hf hb hm hi j]
    conv_rhs => rw [Fintype.sum_prod_type]
    simp only [Nat.cast_sum]
    congr 1
    refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
    unfold atom keep
    by_cases lx : totalHits (leftHit r) v = i
    · by_cases ly : totalHits (rightHit r) v = j
      · simp only [lx,ly,ne_eq,h,not_false_eq_true,true_and,eq_self] <;> simp
      · simp [ly]
    · simp [lx]

theorem front_law (he : e = 8 ∨ e = 9) (hf : f = 0 ∨ f = 8 ∨ f = 9)
    (hm : a+z ≤ 12) (hi : i ≤ a+z) (j : ℕ) :
    frontProb e f a z i j = umean (SampleAt false f a 0 z) (atom e i j) :=
  mass_law he hf (fun _ => rfl) hm hi j

theorem opposite_ok (he : e = 8 ∨ e = 9) : opposite e = 8 ∨ opposite e = 9 := by
  rcases he with rfl|rfl <;> decide

theorem rear_law (he : e = 8 ∨ e = 9) (hf : f = 0 ∨ f = 8 ∨ f = 9)
    (hm : a+b+z ≤ 12) (hi : i ≤ a+b+z) :
    rearProb e f a b z i =
      umean (SampleAt true (opposite f) a b z) (atom (opposite e) i 0) := by
  have hf' : opposite f = 0 ∨ opposite f = 8 ∨ opposite f = 9 :=
    hf.elim (fun h => Or.inl (h.symm ▸ (show opposite 0 = 0 by rfl)))
      (fun h => Or.inr (opposite_ok h))
  have hd : denom true f (a+b+z) (a+b) = denom true (opposite f) (a+b+z) (a+b) := by
    rcases hf with rfl|rfl|rfl <;> rfl
  rw [rearProb,hd]
  exact mass_law (opposite_ok he) hf' (by simp) hm hi 0

theorem total_pair (v : Trial r a b z) :
    totalHits (leftHit r) v + totalHits (rightHit r) v ≤ a+b+z := by
  have h := total_le (fun u => leftHit r u + rightHit r u) (fun u => by
    unfold leftHit rightHit
    by_cases p : u.1.val = 0 <;> by_cases q : u.2.val = 0 <;>
      simp only [p,q,ne_eq,eq_self,not_true_eq_false,not_false_eq_true,and_true,and_false,
        if_true,if_false] <;> omega) v
  simp only [totalHits,sum_add_distrib] at h ⊢
  omega

theorem total_rear (v : Trial true a b z) : totalHits (rightHit true) v = 0 := by
  have h (u : Guest true) : rightHit true u = 0 := by
    simp [rightHit]
  simp [totalHits,h]

end
end Pair54.Row.Live.High.Cache.Paired

-- 2026-12-18, Kasimir. Apply the finite distributions to arbitrary
-- continuations, retaining the two owner counts until the rear step.

namespace Pair54.Row.Live.High.Cache.Paired
open ShrincsGolfCandidate.CodeW Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 30000

variable {e f a b z i j : ℕ} {r : Bool}

open Classical in
def trialMean (r : Bool) (e f a b z : ℕ) (g : ℕ → ℕ → ℚ) :=
  umean (SampleAt r f a b z) fun t =>
    if keep e t then g (totalHits (leftHit r) t.2) (totalHits (rightHit r) t.2) else 0

theorem front_mean (he : e = 8 ∨ e = 9) (hf : f = 0 ∨ f = 8 ∨ f = 9)
    (hm : a+z ≤ 12) (g : ℕ → ℕ → ℚ) :
    (∑ i ∈ range (a+z+1), ∑ j ∈ range (a+z+1-i),
      frontProb e f a z i j * g i j) = trialMean false e f a 0 z g := by
  classical
  have E : (∑ i ∈ range (a+z+1), ∑ j ∈ range (a+z+1-i),
      frontProb e f a z i j * g i j) =
      ∑ i ∈ range (a+z+1), ∑ j ∈ range (a+z+1-i),
        umean (SampleAt false f a 0 z) (atom e i j) * g i j := by
    refine sum_congr rfl fun i hi => sum_congr rfl fun j _ => ?_
    rw [front_law he hf hm (Nat.le_of_lt_succ (mem_range.mp hi))]
  rw [E,trialMean]
  simp only [← umean_mul_right,← umean_sum]
  apply umean_congr
  intro t
  let x := totalHits (leftHit false) t.2
  let y := totalHits (rightHit false) t.2
  have h : x+y ≤ a+z := total_pair t.2
  rw [sum_eq_single_of_mem x (mem_range.mpr (by omega))]
  · rw [sum_eq_single_of_mem y (mem_range.mpr (by omega))]
    · simp [atom,x,y,ite_mul]
    · intro j _ hj
      exact mul_eq_zero_of_left (if_neg fun u => hj u.2.1.symm) _
  · intro i _ hi
    exact sum_eq_zero fun j _ => mul_eq_zero_of_left (if_neg fun u => hi u.1.symm) _

theorem rear_mean (he : e = 8 ∨ e = 9) (hf : f = 0 ∨ f = 8 ∨ f = 9)
    (hm : a+b+z ≤ 12) (g : ℕ → ℚ) :
    (∑ i ∈ range (a+b+z+1), rearProb e f a b z i * g i) =
      trialMean true (opposite e) (opposite f) a b z (fun i _ => g i) := by
  classical
  have E : (∑ i ∈ range (a+b+z+1), rearProb e f a b z i * g i) =
      ∑ i ∈ range (a+b+z+1),
        umean (SampleAt true (opposite f) a b z) (atom (opposite e) i 0) * g i := by
    refine sum_congr rfl fun i hi => ?_
    rw [rear_law he hf hm (Nat.le_of_lt_succ (mem_range.mp hi))]
  rw [E,trialMean]
  simp only [← umean_mul_right,← umean_sum]
  apply umean_congr
  intro t
  let x := totalHits (leftHit true) t.2
  have h : x+totalHits (rightHit true) t.2 ≤ a+b+z := total_pair t.2
  rw [sum_eq_single_of_mem x (mem_range.mpr (by omega))]
  · simp [atom,x,total_rear,ite_mul]
  · intro i _ hi
    exact mul_eq_zero_of_left (if_neg fun u => hi u.1.symm) _

end
end Pair54.Row.Live.High.Cache.Paired

-- 2026-12-18, Kasimir. Direct middle-round predicate on paired data.
-- Adapted from Live.accepts in CodeWLiveChain by PiHiker and
-- matejbester (#974). A visitor's order is shared across the pair.
namespace ShrincsGolfCandidate.CodeW.Paired
open Finset Mean
open Pair54.Row.Live.High.Cache.Paired (digitAt)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 30000

variable {I : Type}

def opens (k : State I) (v : I → Atom) (x : ℕ) :=
  ∃ i, k i ≤ 1 ∧ (v i).1.val = x

def helps (o : I → Fin 2) (back : Bool) (k : State I)
    (v : I → Atom) (l : Fin 8) (j w : ℕ) :=
  ∃ i, k i = 0 ∧ agr 3 j l.val (v i).1.val ∧
    (¬agr 3 (j+1) l.val (v i).1.val ∨ w ≤ digitAt (energy (o i) back) (v i).2 j)

def shownAt (o : I → Fin 2) (back : Bool) (k : State I)
    (v : I → Atom) (l : Fin 8) (j w : ℕ) :=
  helps o back k v l j w ∨
    ∀ x < 8, agr 3 j l.val x → ¬agr 3 (j+1) l.val x → opens k v x

def direct (o : I → Fin 2) (back : Bool) (k : State I)
    (v : I → Atom) (l : Fin 8) (w : ℕ → ℕ) :=
  ((∃ i, k i = 0) ∨ opens k v l.val) ∧
    ∀ j ∈ range 3, shownAt o back k v l j (w j)

def middle : Test I := fun back o k a =>
  direct o.2 back k a.2 a.1.1 (digitAt (energy o.1 back) a.1.2)

theorem middle_mono (back : Bool) (o : Orders I) (k k' : State I) (a : Data I)
    (h : k ≤ k') : middle back o k' a → middle back o k a := by
  have zero {i} (hi : k' i = 0) : k i = 0 := le_antisymm ((h i).trans hi.le) (Fin.zero_le _)
  have op (x) : opens k' a.2 x → opens k a.2 x :=
    fun ⟨i,u,v⟩ => ⟨i,(h i).trans u,v⟩
  rintro ⟨live,cov⟩
  refine ⟨live.imp (fun ⟨i,hi⟩ => ⟨i,zero hi⟩) (op _),fun j hj => ?_⟩
  exact (cov j hj).imp (fun ⟨i,hi,t⟩ => ⟨i,zero hi,t⟩)
    (fun z x hx hh h' => op x (z x hx hh h'))

theorem shown_mono (o : I → Fin 2) (back : Bool) (k : State I)
    (v : I → Atom) (l : Fin 8) (j : ℕ) {w u : ℕ} (h : w ≤ u) :
    shownAt o back k v l j u → shownAt o back k v l j w := by
  rintro (⟨i,hi,a,t⟩|full)
  · exact Or.inl ⟨i,hi,a,t.imp_right (fun b => h.trans b)⟩
  · exact Or.inr full

theorem direct_max (o : I → Fin 2) (back : Bool) (k : State I)
    (v : I → Atom) (l : Fin 8) (x y : ℕ → ℕ) :
    direct o back k v l (fun j => max (x j) (y j)) ↔
      direct o back k v l x ∧ direct o back k v l y := by
  constructor
  · intro h
    exact ⟨⟨h.1,fun j hj => shown_mono _ _ _ _ _ _ (le_max_left _ _) (h.2 j hj)⟩,
      ⟨h.1,fun j hj => shown_mono _ _ _ _ _ _ (le_max_right _ _) (h.2 j hj)⟩⟩
  · rintro ⟨a,b⟩
    refine ⟨a.1,fun j hj => ?_⟩
    change shownAt o back k v l j (max (x j) (y j))
    rcases le_total (x j) (y j) with h|h
    · rw [max_eq_right h]; exact b.2 j hj
    · rw [max_eq_left h]; exact a.2 j hj

theorem advance_middle (r : Nat) (hr : 2 ≤ r) (k : State I) (a : Data I) (i : I) :
    advance r k a i =
      if (a.2 i).1.val = a.1.1.val then ![0,0,1,2] (k i) else 3 := by
  have m : ml (r+1) = 8 := by
    rw [ml,if_neg (show r+1 ≠ 0 by omega),if_neg (show r+1 ≠ 1 by omega)]
  simp only [advance,nt,m,Nat.mod_eq_of_lt (a.2 i).1.isLt,Nat.mod_eq_of_lt a.1.1.isLt]
  split <;> simp_all

theorem advance_owner (r : Nat) (hr : 2 ≤ r) (k : State I) (a : Data I) (i : I) :
    advance r k a i = 0 ↔ k i ≤ 1 ∧ (a.2 i).1.val = a.1.1.val := by
  rw [advance_middle _ hr]
  split
  next h => rw [and_iff_left h]; generalize k i = c; fin_cases c <;> decide
  next h => simp [h]

end
end ShrincsGolfCandidate.CodeW.Paired

-- 2026-12-18, Kasimir. Reduce to the zero target using the same leaf
-- permutation as CodeWLiveRank by PiHiker and matejbester (#974).

namespace ShrincsGolfCandidate.CodeW.Paired
open Finset Mean
open Pair54.Row.Live (agree_zero xorNull next_zero)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 30000

variable {I : Type}

def move (l : Fin 8) (v : Atom) : Atom :=
  (⟨v.1.val ^^^ l.val,Nat.xor_lt_two_pow (show v.1.val < 2^3 from v.1.isLt) l.isLt⟩,v.2)

theorem move_back (l : Fin 8) (v : Atom) : move l (move l v) = v := by
  exact Prod.ext (Fin.ext (by simp [move,Nat.xor_assoc])) rfl

def rename (l : Fin 8) (I : Type) : Equiv.Perm (I → Atom) where
  toFun v i := move l (v i)
  invFun v i := move l (v i)
  left_inv v := funext fun _ => move_back l _
  right_inv v := funext fun _ => move_back l _

theorem move_opens (k : State I) (v : I → Atom) (l : Fin 8) (x : ℕ) :
    opens k v x ↔ opens k (rename l I v) (x ^^^ l.val) := by
  refine exists_congr fun i => and_congr Iff.rfl ?_
  change (v i).1.val = x ↔ (v i).1.val ^^^ l.val = x ^^^ l.val
  exact ⟨fun h => congrArg (· ^^^ l.val) h,
    fun h => by simpa [Nat.xor_assoc] using congrArg (· ^^^ l.val) h⟩

theorem move_helps (o : I → Fin 2) (back : Bool) (k : State I)
    (v : I → Atom) (l : Fin 8) (j w : ℕ) :
    helps o back k v l j w ↔ helps o back k (rename l I v) 0 j w := by
  refine exists_congr fun i => and_congr Iff.rfl ?_
  exact and_congr (agree_zero _ _ _ _)
    (or_congr (not_congr (agree_zero _ _ _ _)) Iff.rfl)

theorem move_shown (o : I → Fin 2) (back : Bool) (k : State I)
    (v : I → Atom) (l : Fin 8) (j w : ℕ) :
    shownAt o back k v l j w ↔ shownAt o back k (rename l I v) 0 j w := by
  refine or_congr (move_helps o back k v l j w) ?_
  have lt (x : ℕ) (hx : x < 8) : x ^^^ l.val < 8 :=
    Nat.xor_lt_two_pow (show x < 2^3 from hx) l.isLt
  constructor
  · intro h x hx a b
    have same := agree_zero 3 j l.val (x ^^^ l.val)
    have next := agree_zero 3 (j+1) l.val (x ^^^ l.val)
    have op := move_opens k v l (x ^^^ l.val)
    simp only [Nat.xor_assoc,Nat.xor_self,Nat.xor_zero] at same next op
    exact op.mp (h _ (lt _ hx) (same.mpr a) ((not_congr next).mpr b))
  · intro h x hx a b
    exact (move_opens k v l x).mpr
      (h _ (lt _ hx) ((agree_zero _ _ _ _).mp a) ((not_congr (agree_zero _ _ _ _)).mp b))

theorem move_direct (o : I → Fin 2) (back : Bool) (k : State I)
    (v : I → Atom) (l : Fin 8) (w : ℕ → ℕ) :
    direct o back k v l w ↔ direct o back k (rename l I v) 0 w := by
  have e := move_opens k v l l.val
  rw [Nat.xor_self] at e
  exact and_congr (or_congr Iff.rfl e)
    (forall_congr' fun j => forall_congr' fun _ => move_shown _ _ _ _ _ _ _)

theorem move_advance (r : Nat) (k : State I) (l : Fin 8) (d : Fin 256) (v : I → Atom) :
    advance r k ((l,d),v) = advance r k ((0,d),rename l I v) :=
  funext fun i => next_zero r (k i) l.val (v i).1.val

end
end ShrincsGolfCandidate.CodeW.Paired

-- 2026-12-18, Kasimir. Identify direct coverage on the paired data
-- with the labelled trial event. Extra ranks on visitors are irrelevant.

namespace Pair54.Row.Live.High.Cache.Paired
open Finset ShrincsGolfCandidate.CodeW
open ShrincsGolfCandidate.CodeW.Paired (Atom energy direct opens helps shownAt)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 30000

variable {I : Type} {a b z e f : ℕ} {r : Bool}

def ownerData (y : Owner r) : Atom := (y.1.1,y.2)
def ownerEnergy (t : Bool) (y : Owner r) := energyAt r t y.1.2.val

structure Labels (o : I → Fin 2) (k : I → Fin 4) (v : I → Atom)
    (d : Trial r a b z) : Prop where
  own : ∀ (P : ℕ → Atom → Prop),
    (∃ i, k i = 0 ∧ P (energy (o i) r) (v i)) ↔
      (∃ i, P (ownerEnergy false (d.1 i)) (ownerData (d.1 i))) ∨
      (∃ i, P (ownerEnergy true (d.2.1 i)) (ownerData (d.2.1 i)))
  visit : ∀ x, (∃ i, k i = 1 ∧ (v i).1.val = x) ↔
      seen (fun i => (d.2.2 i).1.val) x

theorem offered_iff {w j : ℕ} (hw : w < cap3 j) (t : Bool) (x : Owner r) :
    w < offered t x j ↔ agr 3 j 0 (ownerData x).1.val ∧
      (¬agr 3 (j+1) 0 (ownerData x).1.val ∨
          w ≤ digitAt (ownerEnergy t x) (ownerData x).2 j) := by
  unfold ownerData ownerEnergy offered offered3
  by_cases h : agr 3 j 0 x.1.1.val <;> by_cases g : agr 3 (j+1) 0 x.1.1.val <;>
    simp [h,g,hw] <;> omega

variable {o : I → Fin 2} {k : I → Fin 4} {v : I → Atom} {d : Trial r a b z}

theorem helps_iff (h : Labels o k v d) {w j : ℕ} (hw : w < cap3 j) :
    helps o r k v 0 j w ↔
      (∃ i, w < offered false (d.1 i) j) ∨ (∃ i, w < offered true (d.2.1 i) j) := by
  simp only [offered_iff hw]
  exact h.own (fun g x => agr 3 j 0 x.1.val ∧
    (¬agr 3 (j+1) 0 x.1.val ∨ w ≤ digitAt g x.2 j))

theorem shown_iff (h : Labels o k v d) {w j : ℕ} (hw : w < cap3 j) :
    shownAt o r k v 0 j w ↔
      (∃ i, w < offered false (d.1 i) j) ∨
      (∃ i, w < offered true (d.2.1 i) j) ∨
      ∀ x ∈ sib j, seen (fun i => (d.2.2 i).1.val) x := by
  rw [← or_assoc,← helps_iff h hw]
  constructor
  · intro t
    by_cases g : helps o r k v 0 j w
    · exact Or.inl g
    right
    intro x hx
    obtain ⟨le,u,vx⟩ := mem_filter.mp hx
    obtain ⟨i,hi,xi⟩ := t.resolve_left g x (mem_range.mp le) u vx
    apply (h.visit x).mp
    have ne : k i ≠ 0 := by
      intro z
      apply g
      exact ⟨i,z,xi.symm ▸ u,Or.inl (xi.symm ▸ vx)⟩
    exact ⟨i,by omega,xi⟩
  · rintro (g|t)
    · exact Or.inl g
    right
    intro x hx u v'
    obtain ⟨i,hi,xi⟩ := (h.visit x).mpr (t x (mem_filter.mpr ⟨mem_range.mpr hx,u,v'⟩))
    exact ⟨i,hi.le,xi⟩

theorem guest_hits (g : Fin z → Guest r) :
    ((∑ i, leftHit r (g i)) + (∑ i, rightHit r (g i)) ≠ 0) ↔
      seen (fun i => (g i).1.val) 0 := by
  have E : (∑ i, leftHit r (g i)) + (∑ i, rightHit r (g i)) =
      (univ.filter fun i => (g i).1.val = 0).card := by
    rw [← sum_add_distrib,card_filter]
    refine sum_congr rfl fun i _ => ?_
    unfold leftHit rightHit
    by_cases p : (g i).1.val = 0 <;> by_cases q : (g i).2.val = 0 <;>
      simp only [p,q,ne_eq,eq_self,not_true_eq_false,not_false_eq_true,and_true,and_false,
        if_true,if_false] <;> omega
  rw [E,← Nat.pos_iff_ne_zero,card_pos]
  simp [Finset.Nonempty,seen]

theorem live_labels (h : Labels o k v d) :
    ((∃ i, k i = 0) ∨ opens k v 0) ↔
      a+b+totalHits (leftHit r) d + totalHits (rightHit r) d ≠ 0 := by
  have own : (∃ i, k i = 0) ↔ a+b ≠ 0 := by
    have H := h.own (fun _ _ => True)
    simp only [and_true] at H
    constructor
    · intro u
      rcases H.mp u with ⟨i,_⟩|⟨i,_⟩ <;> have := i.isLt <;> omega
    · intro u
      apply H.mpr
      by_cases ha : 0 < a
      · exact Or.inl ⟨⟨0,ha⟩,trivial⟩
      · exact Or.inr ⟨⟨0,by omega⟩,trivial⟩
  by_cases hab : a+b = 0
  · obtain rfl : a = 0 := by omega
    obtain rfl : b = 0 := by omega
    have no := mt own.mp (not_not.mpr hab)
    rw [or_iff_right no]
    simp only [totalHits,Finset.univ_eq_empty,Finset.sum_empty,zero_add]
    rw [guest_hits,← h.visit]
    exact exists_congr fun i => and_congr_left fun _ =>
      ⟨fun hle => by have ne : k i ≠ 0 := fun eq => no ⟨i,eq⟩; omega,fun he => he.le⟩
  · exact iff_of_true (Or.inl (own.mpr hab)) (by omega)

theorem direct_labels (h : Labels o k v d) (he : e = 8 ∨ e = 9)
    (hf : f = 0 ∨ f = 8 ∨ f = 9) (u : RanksAt f) :
    ShrincsGolfCandidate.CodeW.Paired.direct o r k v 0 (ceilingAt e f u) ↔ keep e (u,d) := by
  refine and_congr (live_labels h) ?_
  exact forall_congr' fun j => forall_congr' fun hj =>
    shown_iff h (ceiling_bound he hf u j (mem_range.mp hj))

end
end Pair54.Row.Live.High.Cache.Paired

-- 2026-12-18, Kasimir. The original paired transition at both moments.
-- Labels are taken after a common target translation. Energy and rank
-- for the second target are independent of those for the first.

namespace ShrincsGolfCandidate.CodeW.Paired
open Pair54.Row.Live.High.Cache.Paired
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 30000

variable {I : Type} {a b z : ℕ} {r : Bool}

theorem order_range (o : Fin 2) (r : Bool) : energy o r = 8 ∨ energy o r = 9 := by
  fin_cases o <;> cases r <;> decide

def singleRank (x : Fin 256) : RanksAt 0 := (x,⟨0,by decide⟩)

def doubleRank (o : Fin 2) (r : Bool) (x y : Fin 256) : RanksAt (energy o r) :=
  (x,⟨y.val,by rw [if_neg (show energy o r ≠ 0 by have := order_range o r; omega)]; exact y.isLt⟩)

theorem one_rank (e : ℕ) (x : Fin 256) :
    ceilingAt e 0 (singleRank x) = digitAt e x := by
  funext j
  simp [ceilingAt,singleRank]

theorem two_ranks (e : ℕ) (o : Fin 2) (r : Bool) (x y : Fin 256) :
    ceilingAt e (energy o r) (doubleRank o r x y) =
      fun j => max (digitAt e x j) (digitAt (energy o r) y j) := by
  have n : energy o r ≠ 0 := by have := order_range o r; omega
  have h : Fin.ofNat 256 y.val = y := Fin.ext (Nat.mod_eq_of_lt y.isLt)
  funext j
  simp only [ceilingAt,doubleRank,if_neg n,h]

theorem one_event {o : Orders I} {k : State I} {x : Data I} {v : Trial r a b z}
    (h : Labels o.2 k (rename x.1.1 I x.2) v) :
    middle r o k x ↔ keep (energy o.1 r) (singleRank x.1.2,v) := by
  rw [middle,move_direct,← one_rank]
  exact direct_labels h (order_range _ _) (.inl rfl) _

theorem two_events {o : Orders₂ I} {k : State I} {x : Data₂ I} {v : Trial r a b z}
    (h : Labels o.1.2 k (rename x.1.1.1 I x.1.2) v) :
    joint middle r o k x ↔
      keep (energy o.1.1 r) (doubleRank o.2 r x.1.1.2 x.2,v) := by
  simp only [joint,middle]
  rw [← direct_max,move_direct,← two_ranks]
  exact direct_labels h (order_range _ _) (.inr (order_range _ _)) _

theorem two_halves (p : ℕ) (k : State I) (x : Family I Mid)
    {A B C D E F : ℕ} (u : Trial false A B C) (v : Trial true D E F)
    (h : Labels (laneE I x).1.2 k
      (rename (laneE I x).2.1.1.1 I (laneE I x).2.1.2) u)
    (g : Labels (laneE I x).1.2 (advance p k (laneE I x).2.1)
      (rename (laneE I x).2.2.1.1 I (laneE I x).2.2.2) v) :
    paired middle p k x ↔
      keep (energy (laneE I x).1.1 false) (singleRank (laneE I x).2.1.1.2,u) ∧
      keep (energy (laneE I x).1.1 true) (singleRank (laneE I x).2.2.1.2,v) :=
  and_congr (one_event (o := (laneE I x).1) (x := (laneE I x).2.1) h)
    (one_event (o := (laneE I x).1) (x := (laneE I x).2.2) g)

end
end ShrincsGolfCandidate.CodeW.Paired

-- 2026-12-18, Kasimir. Partition the labelled draws by owner class
-- and, on the second step only, by the retained order.
namespace Pair54.Row.Live.High.Cache.Paired
open Finset ShrincsGolfCandidate.CodeW
open ShrincsGolfCandidate.CodeW.Paired (Atom energy)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 30000

variable {I : Type}

abbrev Exact (k : I → Fin 4) := {i // k i = 0}
abbrev Rest (k : I → Fin 4) := {i // k i ≠ 0}
abbrev Near (k : I → Fin 4) := {i : Rest k // k i.val = 1}
abbrev Far (k : I → Fin 4) := {i : Rest k // k i.val ≠ 1}
abbrev First (k : I → Fin 4) (o : I → Fin 2) (r : Bool) :=
  {i : Exact k // r = false ∨ o i.val = 0}
abbrev Other (k : I → Fin 4) (o : I → Fin 2) (r : Bool) :=
  {i : Exact k // ¬(r = false ∨ o i.val = 0)}

def splitLabels (k : I → Fin 4) (o : I → Fin 2) (r : Bool) (X : Type) :
    (I → X) ≃ ((First k o r → X) × (Other k o r → X)) ×
      ((Near k → X) × (Far k → X)) :=
  (Equiv.piEquivPiSubtypeProd (fun i => k i = 0) (fun _ => X)).trans
    ((Equiv.piEquivPiSubtypeProd (fun i : Exact k => r = false ∨ o i.val = 0)
      (fun _ => X)).prodCongr
      (Equiv.piEquivPiSubtypeProd (fun i : Rest k => k i.val = 1) (fun _ => X)))

def chooseOrder (r : Bool) (o : Fin 2) (x : Owner r) :=
  if r then o else Fin.ofNat 2 x.1.2.val

theorem first_energy (r : Bool) (o : Fin 2) (x : Owner r) (h : r = false ∨ o = 0) :
    energy (chooseOrder r o x) r = ownerEnergy false x := by
  cases r
  · have a : x.1.2.val < 2 := x.1.2.isLt
    change 8 + x.1.2.val % 2 = if x.1.2.val = 0 then 8 else 9
    split <;> omega
  · have e := h.resolve_left (by decide)
    subst o
    rfl

theorem other_energy (r : Bool) (o : Fin 2) (x : Owner r) (h : ¬(r = false ∨ o = 0)) :
    energy (chooseOrder r o x) r = ownerEnergy true x := by
  cases r
  · exact (h (Or.inl rfl)).elim
  · have e : o = 1 := by fin_cases o <;> first | rfl | exact (h (Or.inr rfl)).elim
    subst o
    rfl

variable [Fintype I]

def number {X : Type} [Fintype X] : Fin (Fintype.card X) ≃ X :=
  (Fintype.equivFin X).symm

def collect (k : I → Fin 4) (o : I → Fin 2) (r : Bool) (x : I → Owner r) :
    Trial r (Fintype.card (First k o r)) (Fintype.card (Other k o r)) (Fintype.card (Near k)) :=
  (fun i => x (number (X := First k o r) i).val.val,
   fun i => x (number (X := Other k o r) i).val.val,
   fun i => (x (number (X := Near k) i).val.val).1)

theorem collected (k : I → Fin 4) (o : I → Fin 2) (r : Bool) (x : I → Owner r) :
    Labels (fun i => chooseOrder r (o i) (x i)) k (fun i => ownerData (x i))
      (collect k o r x) := by
  constructor
  · intro P
    constructor
    · rintro ⟨i,hi,h⟩
      by_cases t : r = false ∨ o i = 0
      · obtain ⟨j,hj⟩ := (number (X := First k o r)).surjective ⟨⟨i,hi⟩,t⟩
        rw [first_energy r (o i) (x i) t] at h
        exact Or.inl ⟨j,by simpa only [collect,hj] using h⟩
      · obtain ⟨j,hj⟩ := (number (X := Other k o r)).surjective ⟨⟨i,hi⟩,t⟩
        rw [other_energy r (o i) (x i) t] at h
        exact Or.inr ⟨j,by simpa only [collect,hj] using h⟩
    · rintro (⟨j,hj⟩|⟨j,hj⟩)
      · let i := number (X := First k o r) j
        exact ⟨i.val.val,i.val.property,by rw [first_energy _ _ _ i.property]; exact hj⟩
      · let i := number (X := Other k o r) j
        exact ⟨i.val.val,i.val.property,by rw [other_energy _ _ _ i.property]; exact hj⟩
  · intro l
    constructor
    · rintro ⟨i,hi,h⟩
      obtain ⟨j,hj⟩ := (number (X := Near k)).surjective ⟨⟨i,by omega⟩,hi⟩
      exact ⟨j,by simpa only [collect,hj,ownerData] using h⟩
    · rintro ⟨j,hj⟩
      let i := number (X := Near k) j
      exact ⟨i.val.val,i.property,hj⟩

abbrev Segment (k : I → Fin 4) (o : I → Fin 2) (r : Bool) :=
  Trial r (Fintype.card (First k o r)) (Fintype.card (Other k o r)) (Fintype.card (Near k))
abbrev Unused (k : I → Fin 4) (r : Bool) :=
  (Fin (Fintype.card (Near k)) → Fin 256) × (Far k → Owner r)

def labelEquiv (k : I → Fin 4) (o : I → Fin 2) (r : Bool) :
    (I → Owner r) ≃ Segment k o r × Unused k r :=
  let T := Owner r
  let A := First k o r
  let B := Other k o r
  let Z := Near k
  let e (X : Type) [Fintype X] :=
    Equiv.arrowCongr (Fintype.equivFin X) (Equiv.refl T)
  let regroup : ((Fin (Fintype.card A) → T) × (Fin (Fintype.card B) → T)) ×
      ((Fin (Fintype.card Z) → T) × (Far k → T)) ≃ Segment k o r × Unused k r :=
    { toFun := fun p => ((p.1.1,p.1.2,fun j => (p.2.1 j).1),(fun j => (p.2.1 j).2),p.2.2)
      invFun := fun p => ((p.1.1,p.1.2.1),(fun j => (p.1.2.2 j,p.2.1 j)),p.2.2)
      left_inv _ := rfl
      right_inv _ := rfl }
  ((splitLabels k o r T).trans
    (((e A).prodCongr (e B)).prodCongr ((e Z).prodCongr (Equiv.refl (Far k → T))))).trans regroup

theorem labelEquiv_fst (k : I → Fin 4) (o : I → Fin 2) (r : Bool) (x : I → Owner r) :
    (labelEquiv k o r x).1 = collect k o r x := rfl

theorem collect_mean [DecidableEq I] (k : I → Fin 4) (o : I → Fin 2) (r : Bool)
    (g : Segment k o r → ℚ) :
    umean (I → Owner r) (fun x => g (collect k o r x)) = umean (Segment k o r) g := by
  let E := labelEquiv k o r
  have n : NeZero (if r then 1 else 2) := ⟨by split <;> decide⟩
  have u : Nonempty (Unused k r) := inferInstance
  rw [← umean_equiv E.symm,umean_prod]
  apply umean_congr
  intro t
  change umean (Unused k r) (fun p => g (E (E.symm (t,p))).1) = _
  simp only [Equiv.apply_symm_apply,umean_const]

end
end Pair54.Row.Live.High.Cache.Paired

-- 2026-12-18, Kasimir. Adapted from Live.peel_layer and
-- Live.background_eq in CodeWLiveChain by PiHiker and
-- matejbester (#974), with orders and ranks carried along.
namespace Pair54.Row.Live.High.Cache.Paired
open Finset Function ShrincsGolfCandidate.CodeW
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 30000

variable {q : ℕ} {r : Bool}

def moveChildren (κ : State q) (x : Fin q → Owner r) :=
  fun i => Mean.nt 2 (κ i) 0 (x i).1.1.val

theorem background_owner (r : Bool) (c : Fin 4) (hc : c = 2 ∨ c = 3) :
    draw (fun x : Owner r => Mean.nt 2 c 0 x.1.1.val) = transfer 2 c := by
  let _ : NeZero (if r then 1 else 2) := ⟨by split <;> decide⟩
  rw [← background_transfer (by decide : (2:Fin 15).val < 14) (origin 2) c hc]
  funext f p
  unfold background draw
  rw [umean_prod]
  simp only [umean_const]
  rw [umean_prod]
  simp only [umean_const]
  rfl

theorem peel_owner (κ : State q) (c : Fin 4) (hc : c = 2 ∨ c = 3)
    (S : Finset (Fin q)) (dis : Disjoint S (layer κ c))
    (f : (Fin q → Owner r) → Pop → ℚ)
    (hf : ∀ v, ∀ i ∈ layer κ c, ∀ a, f (update v i a) = f v) :
    umean (Fin q → Owner r) (fun v => f v (popAt (S ∪ layer κ c) (moveChildren κ v))) =
    umean (Fin q → Owner r) (fun v =>
      (transfer 2 c)^[population κ c] (f v) (popAt S (moveChildren κ v))) := by
  let g := fun x : Owner r => Mean.nt 2 c 0 x.1.1.val
  let p := fun v : Fin q → Owner r => popAt S (moveChildren κ v)
  have cut (v : Fin q → Owner r) :
      popAt (S ∪ layer κ c) (moveChildren κ v) = p v + popAt (layer κ c) (g ∘ v) := by
    funext j
    simp only [p,Pi.add_apply,popAt,card_filter,sum_union dis]
    exact congrArg (_ + ·) (sum_congr rfl fun i hi => by
      simp only [moveChildren,(mem_filter.mp hi).2,g,comp_apply])
  let _ : NeZero (if r then 1 else 2) :=
    ⟨by split <;> positivity⟩
  let L := fun v b => f v (p v + b)
  have dep (v) (i) (hi : i ∈ layer κ c) (a) : L (update v i a) = L v := by
    have e : p (update v i a) = p v := by
      funext j
      apply congrArg Finset.card
      apply filter_congr
      intro t ht
      rw [moveChildren,moveChildren,update_of_ne (show t ≠ i from fun h => disjoint_right.mp dis hi (h ▸ ht))]
    unfold L
    rw [hf v i hi a,e]
  have translate (v) (n) (b : Pop) :
      (draw g)^[n] (L v) b = (draw g)^[n] (f v) (p v + b) := by
    induction n generalizing b with
    | zero => rfl
    | succ n ih =>
      rw [iterate_succ_apply',iterate_succ_apply']
      apply umean_congr
      intro a
      rw [ih]
      apply congrArg ((draw g)^[n] (f v))
      ext j
      simp only [Pi.add_apply,addClass]
      omega
  simp only [cut]
  refine (peel g (layer κ c) L dep).trans (umean_congr fun v => ?_)
  rw [translate,add_zero]
  rw [← background_owner r c hc]
  rfl

theorem collect_stable (κ : State q) (o : Fin q → Fin 2) (v : Fin q → Owner r)
    (i : Fin q) (hi : 1 < κ i) (x : Owner r) :
    collect κ o r (update v i x) = collect κ o r v := by
  refine Prod.ext (funext fun j => ?_) (Prod.ext (funext fun j => ?_) (funext fun j => ?_))
  · let k := number (X := First κ o r) j
    have e := k.val.property
    exact update_of_ne (by intro h; rw [h] at e; omega : k.val.val ≠ i) x v
  · let k := number (X := Other κ o r) j
    have e := k.val.property
    exact update_of_ne (by intro h; rw [h] at e; omega : k.val.val ≠ i) x v
  · let k := number (X := Near κ) j
    have e := k.property
    exact congrArg Prod.fst (update_of_ne (by intro h; rw [h] at e; omega : k.val.val ≠ i) x v)

theorem background_group (κ : State q) (o : Fin q → Fin 2)
    (F : Segment κ o r → Pop → ℚ) :
    umean (Fin q → Owner r) (fun v =>
      F (collect κ o r v) (population (moveChildren κ v))) =
    umean (Fin q → Owner r) (fun v =>
      propagate 2 (population κ) (F (collect κ o r v)) (popAt (group κ) (moveChildren κ v))) := by
  have full : (group κ ∪ layer κ 3) ∪ layer κ 2 = univ := by
    ext i
    simp only [group,layer,mem_union,mem_filter,mem_univ,true_and,iff_true]
    omega
  have d2 : Disjoint (group κ ∪ layer κ 3) (layer κ 2) := by
    simp only [disjoint_left,group,layer,mem_union,mem_filter,mem_univ,true_and]
    intro i
    omega
  have d3 : Disjoint (group κ) (layer κ 3) := by
    simp only [disjoint_left,group,layer,mem_filter,mem_univ,true_and]
    intro i
    omega
  let f := fun v => F (collect κ o r v)
  have dep (c : Fin 4) (hc : 1 < c) (v) (i) (hi : i ∈ layer κ c) (a) :
      f (update v i a) = f v := by
    have e := (mem_filter.mp hi).2
    exact congrArg F (collect_stable κ o v i (by omega) a)
  have one := peel_owner κ 2 (.inl rfl) _ d2 f (dep 2 (by decide))
  rw [full] at one
  exact one.trans (peel_owner κ 3 (.inr rfl) _ d3 (fun v => (transfer 2 2)^[population κ 2] (f v))
    (fun v i hi a => by rw [dep 3 (by decide) v i hi a]))

end
end Pair54.Row.Live.High.Cache.Paired

-- 2026-12-18, Kasimir. Count and identify the two kinds of surviving
-- owners in the original four-class state.
namespace Pair54.Row.Live.High.Cache.Paired
open Finset ShrincsGolfCandidate.CodeW
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 30000

variable {I : Type} [Fintype I] {q : ℕ} {r : Bool}

theorem split_sum (p : I → Prop) [DecidablePred p] (f : I → ℕ) :
    ∑ i, f i = (∑ i : {i // p i}, f i.val) + ∑ i : {i // ¬p i}, f i.val := by
  let e := Equiv.sumCompl p
  have E := Fintype.sum_equiv e (fun x => f (e x)) f (fun _ => rfl)
  rw [← E,Fintype.sum_sum_type]
  rfl

theorem indexed (f : I → ℕ) :
    (∑ i : Fin (Fintype.card I), f (number (X := I) i)) = ∑ i, f i :=
  Fintype.sum_equiv number _ _ (fun _ => rfl)

theorem collected_hits (k : State q) (o : Fin q → Fin 2) (x : Fin q → Owner r)
    (g : Guest r → ℕ) :
    totalHits g (collect k o r x) = ∑ i ∈ group k, g (x i).1 := by
  unfold totalHits collect
  rw [indexed (I := First k o r) (fun i => g (x i.val.val).1),
    indexed (I := Other k o r) (fun i => g (x i.val.val).1),
    indexed (I := Near k) (fun i => g (x i.val.val).1),
    ← split_sum (fun i : Exact k => r = false ∨ o i.val = 0) (fun i => g (x i.val).1)]
  rw [group,sum_filter,split_sum (fun i => k i = 0)]
  congr 1
  · exact sum_congr rfl fun i _ => (if_pos (show k i.val ≤ 1 by rw [i.property]; decide)).symm
  · rw [split_sum (fun i : Rest k => k i.val = 1)]
    have yes (i : Near k) : k i.val.val ≤ 1 := i.property.le
    have no (i : Far k) : ¬k i.val.val ≤ 1 := by
      have h := i.property
      have g := i.val.property
      omega
    simp only [yes,no,if_true,if_false,sum_const_zero,add_zero]

theorem exact_card (k : State q) : Fintype.card (Exact k) = population k 0 :=
  Fintype.card_subtype (fun i => k i = 0)

theorem near_card (k : State q) : Fintype.card (Near k) = population k 1 := by
  let e : Near k ≃ {i // k i = 1} :=
    { toFun := fun i => ⟨i.val.val,i.property⟩
      invFun := fun i => ⟨⟨i.val,by rw [i.property]; decide⟩,i.property⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  exact (Fintype.card_congr e).trans (Fintype.card_subtype _)

theorem two_cards (k : State q) (o : Fin q → Fin 2) (r : Bool) :
    Fintype.card (First k o r) + Fintype.card (Other k o r) = population k 0 := by
  have E := Fintype.card_congr (Equiv.sumCompl (fun i : Exact k => r = false ∨ o i.val = 0))
  rw [Fintype.card_sum,exact_card] at E
  exact E

theorem front_cards (k : State q) (o : Fin q → Fin 2) :
    Fintype.card (First k o false) = population k 0 ∧ Fintype.card (Other k o false) = 0 := by
  have B : Fintype.card (Other k o false) = 0 :=
    Fintype.card_eq_zero_iff.mpr ⟨fun i => i.property (Or.inl rfl)⟩
  have t := two_cards k o false
  rw [B,add_zero] at t
  exact ⟨t,B⟩

theorem first_count (k : State q) (o : Fin q → Fin 2) :
    Fintype.card (First k o true) = ∑ i, if k i = 0 ∧ o i = 0 then 1 else 0 := by
  rw [split_sum (fun i => k i = 0)]
  have yes (i : Exact k) : k i.val = 0 := i.property
  have no (i : Rest k) : ¬k i.val = 0 := i.property
  simp only [First,Fintype.card_subtype,card_filter,yes,no,true_and,false_and,if_false,
    Bool.true_eq_false,false_or,sum_const_zero,add_zero]

theorem active_zero (k : State q) (x : Fin q → Owner r) (i : Fin q) :
    moveChildren k x i = 0 ↔ k i ≤ 1 ∧ (x i).1.1.val = 0 :=
  ShrincsGolfCandidate.CodeW.Paired.advance_owner 2 (by decide)
    k ((0,0),fun j => ownerData (x j)) i

theorem first_hits (k : State q) (o : Fin q → Fin 2) (x : Fin q → Owner false) :
    Fintype.card (First (moveChildren k x) (fun i => chooseOrder false (o i) (x i)) true) =
      totalHits (leftHit false) (collect k o false x) := by
  rw [first_count,collected_hits,group,sum_filter]
  refine sum_congr rfl fun i _ => ?_
  have h : (chooseOrder false (o i) (x i)).val = (x i).1.2.val :=
    Nat.mod_eq_of_lt (x i).1.2.isLt
  have hr : chooseOrder false (o i) (x i) = 0 ↔ (x i).1.2.val = 0 := by
    constructor
    · intro he
      rw [← h,he] <;> rfl
    · intro he
      exact Fin.ext (h.trans he)
  simp only [active_zero,leftHit,hr,← ite_and,and_assoc]

theorem active_class (k : State q) (x : Fin q → Owner r) (i : Fin q) (hi : i ∈ group k) :
    moveChildren k x i = if (x i).1.1.val = 0 then 0 else 3 := by
  have t := ShrincsGolfCandidate.CodeW.Paired.advance_middle 2 (by decide)
    k ((0,0),fun j => ownerData (x j)) i
  have h := (mem_filter.mp hi).2
  rcases (show k i = 0 ∨ k i = 1 by omega) with a|a <;> simp only [a] at t <;> exact t

theorem child_hits (k : State q) (o : Fin q → Fin 2) (x : Fin q → Owner r) :
    popAt (group k) (moveChildren k x) =
      Local.child (population k 0 + population k 1)
        (totalHits (leftHit r) (collect k o r x) + totalHits (rightHit r) (collect k o r x)) 0 := by
  let p := popAt (group k) (moveChildren k x)
  have he : p 0 =
      totalHits (leftHit r) (collect k o r x) + totalHits (rightHit r) (collect k o r x) := by
    rw [collected_hits,collected_hits,← sum_add_distrib]
    unfold p popAt
    rw [card_filter]
    refine sum_congr rfl fun i hi => ?_
    rw [active_class k x i hi]
    unfold leftHit rightHit
    by_cases p : (x i).1.1.val = 0 <;> by_cases q : (x i).1.2.val = 0 <;>
      simp only [p,q,ne_eq,eq_self,not_true_eq_false,not_false_eq_true,and_true,and_false,
        if_true,if_false] <;> decide
  have zero (j : Fin 4) (hj : j = 1 ∨ j = 2) : p j = 0 := by
    unfold p popAt
    rw [card_filter]
    refine sum_eq_zero fun i hi => ?_
    rw [active_class k x i hi]
    by_cases hz : (x i).1.1.val = 0 <;> simp only [hz,if_true,if_false] <;>
      exact if_neg (by omega)
  have hsum : p 0 + p 1 + p 2 + p 3 = population k 0 + population k 1 := by
    rw [← group_size,← Fin.sum_univ_four p]
    simp only [p,popAt,card_filter]
    rw [sum_comm]
    simp
  have h1 := zero 1 (.inl rfl)
  have h2 := zero 2 (.inr rfl)
  rw [← he]
  change p = _
  funext i
  fin_cases i <;> simp [Local.child,h1,h2] <;> omega

end
end Pair54.Row.Live.High.Cache.Paired

-- 2026-12-18, Kasimir. Conditional law for a paired middle step
-- with up to twelve active visitors.
namespace Pair54.Row.Live.High.Cache.Paired
open Finset ShrincsGolfCandidate.CodeW
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 30000

variable {q e f : ℕ} {r : Bool}

open Classical in
def drawsAt (k : State q) (o : Fin q → Fin 2) (r : Bool)
    (e f : ℕ) (g : ℕ → Pop → ℚ) :=
  umean (RanksAt f) fun u => umean (Fin q → Owner r) fun x =>
    let o' := fun i => chooseOrder r (o i) (x i)
    let k' := moveChildren k x
    if ShrincsGolfCandidate.CodeW.Paired.direct o' r k (fun i => ownerData (x i)) 0 (ceilingAt e f u)
    then g (totalHits (leftHit r) (collect k o r x)) (population k') else 0

def trialPay (p : Pop) (g : ℕ → Pop → ℚ) (i j : ℕ) :=
  propagate 2 p (g i) (Local.child (p 0+p 1) (i+j) 0)

open Classical in
theorem propagate_if (p u : Pop) (P : Prop) (h : Pop → ℚ) :
    propagate 2 p (fun y => if P then h y else 0) u =
      if P then propagate 2 p h u else 0 := by
  by_cases hp : P
  · simp only [if_pos hp]
  · have z := propagate_mul 2 p 0 h u
    simp only [zero_mul] at z
    simp only [if_neg hp,z]

theorem draws_law (k : State q) (o : Fin q → Fin 2) (g : ℕ → Pop → ℚ)
    (he : e = 8 ∨ e = 9) (hf : f = 0 ∨ f = 8 ∨ f = 9) :
    drawsAt k o r e f g =
      trialMean r e f (Fintype.card (First k o r)) (Fintype.card (Other k o r))
        (Fintype.card (Near k)) (trialPay (population k) g) := by
  classical
  rw [drawsAt,trialMean]
  conv_rhs => rw [umean_prod]
  apply umean_congr
  intro u
  let G := fun (d : Segment k o r) (y : Pop) =>
    if keep e (u,d) then g (totalHits (leftHit r) d) y else 0
  have E := background_group k o G
  refine Eq.trans ?_ (E.trans ?_)
  · apply umean_congr
    intro x
    simp only [G,direct_labels (collected k o r x) he hf]
  · rw [← collect_mean k o r]
    apply umean_congr
    intro x
    rw [child_hits k o x]
    simp only [G,propagate_if,trialPay]

theorem front_draws (k : State q) (o : Fin q → Fin 2) (g : ℕ → Pop → ℚ)
    (he : e = 8 ∨ e = 9) (hf : f = 0 ∨ f = 8 ∨ f = 9)
    (hm : population k 0 + population k 1 ≤ 12) :
    let m := population k 0 + population k 1
    drawsAt k o false e f g = ∑ i ∈ range (m+1), ∑ j ∈ range (m+1-i),
      frontProb e f (population k 0) (population k 1) i j *
        trialPay (population k) g i j := by
  rw [draws_law k o g he hf,(front_cards k o).1,(front_cards k o).2,near_card]
  exact (front_mean he hf hm _).symm

theorem rear_draws (k : State q) (o : Fin q → Fin 2) (g : Pop → ℚ)
    (he : e = 8 ∨ e = 9) (hf : f = 0 ∨ f = 8 ∨ f = 9)
    (hm : population k 0 + population k 1 ≤ 12) :
    let m := population k 0 + population k 1
    let x := Fintype.card (First k o true)
    drawsAt k o true (opposite e) (opposite f) (fun _ => g) =
      ∑ i ∈ range (m+1),
        rearProb e f x (population k 0-x) (population k 1) i *
          propagate 2 (population k) g (Local.child m i 0) := by
  classical
  have hf' : opposite f = 0 ∨ opposite f = 8 ∨ opposite f = 9 := by
    rcases hf with rfl|rfl|rfl <;> decide
  have h := two_cards k o true
  have h' : population k 0 - Fintype.card (First k o true) = Fintype.card (Other k o true) := by
    omega
  have H := rear_mean he hf
    (a := Fintype.card (First k o true)) (b := Fintype.card (Other k o true))
    (z := population k 1) (by omega)
    (fun i => propagate 2 (population k) g (Local.child (population k 0+population k 1) i 0))
  rw [h] at H
  dsimp only
  rw [draws_law k o _ (opposite_ok he) hf',near_card,h',H]
  unfold trialMean
  apply umean_congr
  intro t
  simp only [trialPay,total_rear,add_zero]

end
end Pair54.Row.Live.High.Cache.Paired

-- 2026-12-18, Kasimir. Discarding coverage at a large population
-- retains the full child distribution. Based on High.free_step in
-- CodeWHighSmall by PiHiker and matejbester (#974).
namespace Pair54.Row.Live.High.Cache.Paired
open Finset Function ShrincsGolfCandidate.CodeW
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 30000

variable {q e f : ℕ} {r : Bool}

def childOf (r : Bool) (x : Owner r) := Mean.nt 2 0 0 x.1.1.val

theorem fair_child (r : Bool) : draw (childOf r) = Live.average (hits 2) 8 := by
  let _ : NeZero (if r then 1 else 2) := ⟨by split <;> decide⟩
  have E : draw (childOf r) = draw (dest (origin 2)) := by
    funext g p
    unfold draw childOf
    rw [umean_prod]
    simp only [umean_const]
    rw [umean_prod]
    simp only [umean_const]
    symm
    rw [umean_prod]
    simp only [dest,umean_const]
    rfl
  rw [E,draw_free (by decide : (2:Fin 15).val < 14)]
  funext g p
  simp only [free,Live.average,Nat.cast_ofNat]
  norm_num [roundL]

theorem free_draws (k : State q) (o : Fin q → Fin 2) (r : Bool) (g : Pop → ℚ) :
    umean (Fin q → Owner r) (fun v => g (population (moveChildren k v))) =
      freeQ g (population k) := by
  let _ : NeZero (if r then 1 else 2) := ⟨by split <;> decide⟩
  let F := propagate 2 (population k) g
  have C := peel (childOf r) (group k) (fun _ => F) (fun _ _ _ _ => rfl)
  rw [umean_const,group_size,fair_child] at C
  refine (background_group k o (fun _ : Segment k o r => g)).trans (Eq.trans ?_ C)
  apply umean_congr
  intro v
  apply congrArg F
  funext j
  apply congrArg Finset.card
  apply filter_congr
  intro i hi
  rw [active_class k v i hi]
  have E := ShrincsGolfCandidate.CodeW.Paired.advance_middle 2 (by decide)
    (fun _ : Fin q => 0) ((0,0),fun j => ownerData (v j)) i
  exact iff_of_eq (congrArg (· = j) E.symm)

def flagOrder (i : Fin 2) : Fin 4 := if i = 0 then 0 else 1

theorem fair_roll (g : ℕ → ℚ) (n : ℕ) (p : Pop) :
    (draw flagOrder)^[n] (fun y => g (y 0)) p = binomial g n (p 0) := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply',draw,umean,Fin.sum_univ_two,ih,ih,Fintype.card_fin]
    change _ = (binomial g n (p 0) + binomial g n (p 0+1))/2
    have a : addClass p (flagOrder 0) 0 = p 0+1 := by simp [flagOrder,addClass,add_comm]
    have b : addClass p (flagOrder 1) 0 = p 0 := by simp [flagOrder,addClass]
    rw [a,b,add_comm,Nat.cast_ofNat]

theorem fair_count (k : State q) (g : ℕ → ℚ) :
    umean (Fin q → Fin 2) (fun o => g (Fintype.card (First k o true))) =
      binomial g (population k 0) 0 := by
  have E := peel flagOrder (layer k 0) (fun _ p => g (p 0)) (fun _ _ _ _ => rfl)
  rw [umean_const,fair_roll] at E
  refine Eq.trans ?_ E
  apply umean_congr
  intro o
  apply congrArg g
  rw [first_count,popAt,card_filter,layer,sum_filter]
  refine sum_congr rfl fun i _ => ?_
  simp only [comp_apply,flagOrder]
  split_ifs <;> simp_all

def unpairFront (q : ℕ) :
    (Fin q → Owner false) ≃ (Fin q → Owner true) × (Fin q → Fin 2) where
  toFun x := (fun i => (((x i).1.1,0),(x i).2),fun i => (x i).1.2)
  invFun x i := (((x.1 i).1.1,x.2 i),(x.1 i).2)
  left_inv _ := rfl
  right_inv x := Prod.ext (funext fun i =>
    Prod.ext (Prod.ext rfl (Subsingleton.elim (0 : Fin 1) (x.1 i).1.2)) rfl) rfl

theorem fair_draws (k : State q) (o : Fin q → Fin 2) (g : ℕ → Pop → ℚ) :
    umean (Fin q → Owner false) (fun v =>
      g (totalHits (leftHit false) (collect k o false v)) (population (moveChildren k v))) =
      freeQ (fun y => binomial (fun i => g i y) (y 0) 0) (population k) := by
  rw [← free_draws k o true,← umean_equiv (unpairFront q).symm,umean_prod]
  apply umean_congr
  intro x
  rw [← fair_count (moveChildren k x)]
  apply umean_congr
  intro v
  let t := (unpairFront q).symm (x,v)
  have h : (fun i => chooseOrder false (o i) (t i)) = v := by
    funext j
    exact Fin.ext (Nat.mod_eq_of_lt (v j).isLt)
  rw [← first_hits,h]
  rfl

theorem large_odd (k : State q) (o : Fin q → Fin 2) (g : Pop → ℚ) (hg : ∀ p, 0 ≤ g p)
    (e f : ℕ) :
    drawsAt k o true e f (fun _ => g) ≤ freeQ g (population k) := by
  let _ : NeZero (if f = 0 then 1 else 256) := ⟨by split <;> decide⟩
  rw [drawsAt,← free_draws k o true,← umean_const (RanksAt f)
    (umean (Fin q → Owner true) (fun v => g (population (moveChildren k v))))]
  refine umean_mono fun u => umean_mono fun x => ?_
  dsimp only
  split
  · exact le_rfl
  · exact hg _

theorem large_even (k : State q) (o : Fin q → Fin 2)
    (g : ℕ → Pop → ℚ) (hg : ∀ i p, 0 ≤ g i p) (e f : ℕ) :
    drawsAt k o false e f g ≤
      freeQ (fun y => binomial (fun i => g i y) (y 0) 0) (population k) := by
  let _ : NeZero (if f = 0 then 1 else 256) := ⟨by split <;> decide⟩
  rw [drawsAt,← fair_draws k o g]
  refine le_trans ?_ (umean_const (RanksAt f) _).le
  refine umean_mono fun u => umean_mono fun x => ?_
  dsimp only
  split
  · exact le_rfl
  · exact hg _ _

end
end Pair54.Row.Live.High.Cache.Paired

-- 2026-12-18, Kasimir. Apply the finite middle laws on the small
-- groups and retain the background distribution on the larger groups.
-- Uses High.opened_all by PiHiker and matejbester (#974).
namespace Pair54.Row.Live.High.Cache.Paired
open Finset Function ShrincsGolfCandidate.CodeW
open ShrincsGolfCandidate.CodeW.Paired (Atom opens)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 30000

variable {q e f : ℕ} {r : Bool}

theorem all_leaves (k : State q) (o : Fin q → Fin 2) (v : Fin q → Atom)
    (w : ℕ → ℕ) (h0 : population k 0 = 0) (h : ShrincsGolfCandidate.CodeW.Paired.direct o r k v 0 w) :
    8 ≤ population k 0 + population k 1 := by
  have none (i) (hi : k i = 0) : False := by
    have e : 0 < population k 0 := card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
    omega
  rw [← group_size]
  refine le_trans ?_ (card_image_le (s := group k) (f := fun i => (v i).1.val))
  refine le_trans (card_range 8).ge ?_
  apply card_le_card
  intro x hx
  have bx := mem_range.mp hx
  suffices opens k v x by
    obtain ⟨i,hi,e⟩ := this
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩,e⟩
  by_contra miss
  have agree : ∀ j ≤ 3, agr 3 j 0 x := by
    intro j
    induction j with
    | zero => intro _; exact (Nat.div_eq_of_lt (by decide)).trans (Nat.div_eq_of_lt bx).symm
    | succ j ih =>
      intro hj
      by_contra bad
      rcases h.2 j (mem_range.mpr hj) with ⟨i,hi,_⟩ | b
      · exact none i hi
      · exact miss (b x bx (ih (by omega)) bad)
  have ex := agree _ le_rfl
  simp only [agr,Nat.sub_self,pow_zero,Nat.div_one] at ex
  subst x
  exact miss (h.1.resolve_left fun ⟨i,hi⟩ => none i hi)

theorem no_draws (k : State q) (o : Fin q → Fin 2) (g : ℕ → Pop → ℚ) (e f : ℕ)
    (h : population k 0 = 0 ∧ population k 1 < 8) :
    drawsAt k o r e f g = 0 := by
  have ne (v : Fin q → Atom) (a : Fin q → Fin 2) (w : ℕ → ℕ) :
      ¬ShrincsGolfCandidate.CodeW.Paired.direct a r k v 0 w := by
    intro H
    have := all_leaves k a v w h.1 H
    omega
  simp [drawsAt,ne,umean]

theorem rear_bound (k : State q) (o : Fin q → Fin 2) (g : Pop → ℚ) (hg : ∀ p, 0 ≤ g p)
    (he : e = 8 ∨ e = 9) (hf : f = 0 ∨ f = 8 ∨ f = 9) :
    drawsAt k o true (opposite e) (opposite f) (fun _ => g) ≤
      oddQ q e f g (Fintype.card (First k o true)) (population k) := by
  have hp := population_load k
  have ht := two_cards k o true
  rw [oddQ]
  split
  next h => exact (no_draws k o _ _ _ (by omega)).le
  next =>
    split
    next hm => exact (rear_draws k o g he hf hm).le
    next => exact large_odd k o g hg _ _

theorem front_bound (k : State q) (o : Fin q → Fin 2)
    (g : ℕ → Pop → ℚ) (hg : ∀ i p, 0 ≤ g i p)
    (he : e = 8 ∨ e = 9) (hf : f = 0 ∨ f = 8 ∨ f = 9) :
    drawsAt k o false e f g ≤ evenQ q e f g (population k) := by
  have hp := population_load k
  rw [evenQ]
  split
  next h => exact (no_draws k o _ _ _ (by omega)).le
  next =>
    split
    next hm => exact (front_draws k o g he hf hm).le
    next => exact large_even k o g hg _ _

theorem bg_nn (p : Pop) {g : Pop → ℚ} (hg : ∀ x, 0 ≤ g x) :
    ∀ x, 0 ≤ propagate 2 p g x :=
  transfer_nn 2 3 _ (transfer_nn 2 2 _ hg)

theorem free_nn (p : Pop) {g : Pop → ℚ} (hg : ∀ x, 0 ≤ g x) : 0 ≤ freeQ g p := by
  have E : Live.average (hits 2) 8 = draw (childOf true) := (fair_child true).symm
  rw [freeQ,E]
  suffices ∀ n y, 0 ≤ (draw (childOf true))^[n] (propagate 2 p g) y from this _ _
  intro n
  induction n with
  | zero => exact bg_nn _ hg
  | succ n ih =>
    intro y
    rw [iterate_succ_apply',draw]
    exact umean_nonneg fun _ => ih _

theorem odd_nn (q e f : ℕ) {g : Pop → ℚ} (hg : ∀ t, 0 ≤ g t) (x : ℕ) (p : Pop) :
    0 ≤ oddQ q e f g x p := by
  rw [oddQ]
  split
  · exact le_rfl
  · split
    · exact sum_nonneg fun i _ =>
        mul_nonneg (by unfold rearProb probability; split <;> positivity) (bg_nn p hg _)
    · exact free_nn p hg

theorem bin_nn {g : ℕ → ℚ} (hg : ∀ i, 0 ≤ g i) (n i : ℕ) :
    0 ≤ binomial g n i := by
  induction n generalizing i with
  | zero => exact hg i
  | succ n ih => exact div_nonneg (add_nonneg (ih i) (ih (i+1))) (by norm_num)

theorem even_nn (q e f : ℕ) {g : ℕ → Pop → ℚ} (hg : ∀ i t, 0 ≤ g i t) (p : Pop) :
    0 ≤ evenQ q e f g p := by
  rw [evenQ]
  split
  · exact le_rfl
  · split
    · exact sum_nonneg fun i _ => sum_nonneg fun j _ =>
        mul_nonneg (by unfold frontProb probability; split <;> positivity) (bg_nn p (hg i) _)
    · exact free_nn p fun t => bin_nn (fun i => hg i t) _ _

theorem pair_nn (q k : ℕ) {g : Pop → ℚ} (hg : ∀ t, 0 ≤ g t) (p : Pop) :
    0 ≤ pairQ q k g p := by
  have E (e f : ℕ) : 0 ≤ phaseQ q e f g p := even_nn q e f (odd_nn q e f hg) p
  rw [pairQ]
  split
  · exact div_nonneg (add_nonneg (E _ _) (E _ _)) (by norm_num)
  · exact div_nonneg (add_nonneg (add_nonneg (E _ _) (E _ _))
      (mul_nonneg (by norm_num) (E _ _))) (by norm_num)

end
end Pair54.Row.Live.High.Cache.Paired

-- 2026-12-18, Kasimir. Both moments use the same direct coverage law,
-- with either one rank or two ranks at a common target leaf.
namespace ShrincsGolfCandidate.CodeW.Paired
open Finset Mean
open Pair54.Row.Live.High.Cache.Paired
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 30000

variable {q : ℕ}

def ranksPair (o : Fin 2) (r : Bool) : Fin 256 × Fin 256 ≃ RanksAt (energy o r) where
  toFun p := doubleRank o r p.1 p.2
  invFun u := (u.1,Fin.ofNat 256 u.2.val)
  left_inv p := Prod.ext rfl (Fin.ext (Nat.mod_eq_of_lt p.2.isLt))
  right_inv u := by
    have n : energy o r ≠ 0 := by have := order_range o r; omega
    have h : u.2.val < 256 := u.2.isLt.trans_eq (if_neg n)
    exact Prod.ext rfl (Fin.ext (Nat.mod_eq_of_lt h))

abbrev TrialData (q f : ℕ) := RanksAt f × Fin 8 × (Fin q → Atom)

def oneEquiv (q : ℕ) : Data (Fin q) ≃ TrialData q 0 where
  toFun x := (singleRank x.1.2,x.1.1,x.2)
  invFun x := ((x.2.1,x.1.1),x.2.2)
  left_inv _ := rfl
  right_inv x := Prod.ext (Prod.ext rfl (Subsingleton.elim (0 : Fin 1) x.1.2)) rfl

def twoEquiv (q : ℕ) (o : Fin 2) (r : Bool) :
    Data₂ (Fin q) ≃ TrialData q (energy o r) :=
  let base : Data₂ (Fin q) ≃ (Fin 256 × Fin 256) × Fin 8 × (Fin q → Atom) :=
    { toFun := fun x => ((x.1.1.2,x.2),x.1.1.1,x.1.2)
      invFun := fun x => (((x.2.1,x.1.1),x.2.2),x.1.2)
      left_inv _ := rfl
      right_inv _ := rfl }
  base.trans ((ranksPair o r).prodCongr (Equiv.refl _))

attribute [local instance 10] Classical.propDecidable

def stage (n : ℕ) (r : Bool) (e f : ℕ) (o : Fin q → Fin 2)
    (F : State (Fin q) → ℚ) (k : State (Fin q)) :=
  umean (TrialData q f) fun t =>
    if direct o r k t.2.2 t.2.1 (ceilingAt e f t.1)
    then F (advance n k ((t.2.1,t.1.1),t.2.2)) else 0

theorem stage_one (n : ℕ) (r : Bool) (o : Orders (Fin q))
    (F : State (Fin q) → ℚ) (k : State (Fin q)) :
    Stp (middle r o) (advance n) F k = stage n r (energy o.1 r) 0 o.2 F k := by
  rw [stage,← umean_equiv (oneEquiv q)]
  apply umean_congr
  intro t
  change _ = if direct o.2 r k t.2 t.1.1 (ceilingAt (energy o.1 r) 0 (singleRank t.1.2))
    then F (advance n k t) else 0
  rw [one_rank]
  rfl

theorem stage_two (n : ℕ) (r : Bool) (o : Orders₂ (Fin q))
    (F : State (Fin q) → ℚ) (k : State (Fin q)) :
    Stp (joint middle r o) (advance₂ n) F k =
      stage n r (energy o.1.1 r) (energy o.2 r) o.1.2 F k := by
  rw [stage,← umean_equiv (twoEquiv q o.2 r)]
  apply umean_congr
  intro t
  change _ = if direct o.1.2 r k t.1.2 t.1.1.1
      (ceilingAt (energy o.1.1 r) (energy o.2 r) (doubleRank o.2 r t.1.1.2 t.2))
    then F (advance₂ n k t) else 0
  rw [two_ranks,direct_max]
  rfl

theorem zero_stage (n : ℕ) (r : Bool) (e f : ℕ) (o : Fin q → Fin 2)
    (F : State (Fin q) → ℚ) (k : State (Fin q)) :
    stage n r e f o F k =
      umean (RanksAt f) fun u => umean (Fin q → Atom) fun v =>
        if direct o r k v 0 (ceilingAt e f u)
        then F (advance n k ((0,u.1),v)) else 0 := by
  rw [stage,umean_prod]
  apply umean_congr
  intro u
  rw [umean_prod]
  refine Eq.trans ?_ (umean_const (Fin 8) _)
  apply umean_congr
  intro l
  conv_rhs => rw [← umean_equiv (rename l (Fin q))]
  apply umean_congr
  intro v
  rw [move_direct,move_advance]

theorem next_stage (n : ℕ) (hn : 2 ≤ n) (k : State (Fin q))
    (u : Fin 256) {r : Bool} (x : Fin q → Owner r) :
    advance n k ((0,u),fun i => ownerData (x i)) = moveChildren k x := by
  funext i
  rw [advance_middle n hn]
  exact (advance_middle 2 (by decide) k ((0,u),fun j => ownerData (x j)) i).symm

def atomEquiv : Owner true ≃ Atom where
  toFun := ownerData
  invFun x := ((x.1,0),x.2)
  left_inv x := Prod.ext (Prod.ext rfl (Subsingleton.elim (0 : Fin 1) x.1.2)) rfl
  right_inv _ := rfl

theorem rear_stage (n : ℕ) (hn : 2 ≤ n) (k : State (Fin q))
    (e f : ℕ) (o : Fin q → Fin 2) (g : Pair54.Row.Live.Pop → ℚ) :
    stage n true e f o (fun t => g (Pair54.Row.Live.population t)) k =
      drawsAt k o true e f (fun _ => g) := by
  rw [zero_stage,drawsAt]
  apply umean_congr
  intro u
  rw [← umean_equiv (Equiv.arrowCongr (Equiv.refl (Fin q)) atomEquiv)]
  apply umean_congr
  intro x
  change (if direct o true k (fun i => ownerData (x i)) 0 (ceilingAt e f u)
    then g (Pair54.Row.Live.population
      (advance n k ((0,u.1),fun i => ownerData (x i)))) else 0) = _
  rw [next_stage n hn]
  rfl

end
end ShrincsGolfCandidate.CodeW.Paired

-- 2026-12-18, Kasimir. Apply the two labelled laws consecutively,
-- preserving the order of every surviving owner.
namespace ShrincsGolfCandidate.CodeW.Paired
open Finset Mean
open Pair54.Row.Live (Pop population)
open Pair54.Row.Live.High.Cache.Paired
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 30000

variable {q e f n : ℕ}

theorem swap_mean {A B : Type} [Fintype A] [Fintype B] (h : A → B → ℚ) :
    umean A (fun x => umean B (h x)) = umean B (fun y => umean A (fun x => h x y)) := by
  simp only [umean,← sum_div]
  rw [sum_comm,div_right_comm]

def frontEquiv (q : ℕ) :
    (Fin q → Owner false) ≃ (Fin q → Fin 2) × (Fin q → Atom) where
  toFun x := (fun i => (x i).1.2, fun i => ownerData (x i))
  invFun x i := (((x.2 i).1,x.1 i),(x.2 i).2)
  left_inv _ := rfl
  right_inv _ := rfl

def count8 (o : Fin q → Fin 2) (k : State (Fin q)) := Fintype.card (First k o true)

theorem front_stage (hn : 2 ≤ n) (k : State (Fin q)) (e f : ℕ)
    (g : ℕ → Pop → ℚ) :
    umean (Fin q → Fin 2) (fun o => stage n false e f o
      (fun t => g (count8 o t) (population t)) k) =
    drawsAt k (fun _ => 0) false e f g := by
  simp only [zero_stage]
  rw [swap_mean,drawsAt]
  apply umean_congr
  intro u
  conv_rhs => rw [← umean_equiv (frontEquiv q).symm,umean_prod]
  apply umean_congr
  intro o
  apply umean_congr
  intro v
  let x := (frontEquiv q).symm (o,v)
  have hc : (fun i => chooseOrder false 0 (x i)) = o :=
    funext fun i => Fin.ext (Nat.mod_eq_of_lt (o i).isLt)
  have h := first_hits k (fun _ => 0) x
  rw [hc] at h
  have E : advance n k ((0,u.1),v) = moveChildren k x := next_stage n hn k u.1 x
  rw [E,count8,h,hc]
  rfl

theorem stage_mono (n : ℕ) (r : Bool) (e f : ℕ) (o : Fin q → Fin 2)
    {F G : State (Fin q) → ℚ} (h : ∀ t, F t ≤ G t) (k : State (Fin q)) :
    stage n r e f o F k ≤ stage n r e f o G k := by
  refine umean_mono fun u => ?_
  split
  · exact h _
  · exact le_rfl

def conditional (n e f : ℕ) (F : State (Fin q) → ℚ) (k : State (Fin q)) :=
  umean (Fin q → Fin 2) fun o =>
    stage n false e f o (stage (n+1) true (opposite e) (opposite f) o F) k

theorem phase_le (hn : 2 ≤ n) (k : State (Fin q)) (he : e = 8 ∨ e = 9)
    (hf : f = 0 ∨ f = 8 ∨ f = 9) {F : State (Fin q) → ℚ}
    {g : Pop → ℚ} (hg : ∀ p, 0 ≤ g p) (h : ∀ t, F t ≤ g (population t)) :
    conditional n e f F k ≤ phaseQ q e f g (population k) := by
  have B := front_bound k (fun _ => 0) _ (odd_nn q e f hg) he hf
  rw [← front_stage hn] at B
  refine le_trans (umean_mono ?_) B
  intro o
  refine stage_mono _ _ _ _ _ (fun t => ?_) _
  refine (stage_mono _ _ _ _ _ h t).trans ?_
  rw [rear_stage _ (by omega)]
  exact rear_bound t o g hg he hf

theorem flip_energy (o : Fin 2) : energy o true = opposite (energy o false) := by
  fin_cases o <;> decide

theorem stage_one_fun (n : ℕ) (r : Bool) (o : Orders (Fin q))
    (F : State (Fin q) → ℚ) :
    Stp (middle r o) (advance n) F = stage n r (energy o.1 r) 0 o.2 F :=
  funext (stage_one n r o F)

theorem stage_two_fun (n : ℕ) (r : Bool) (o : Orders₂ (Fin q))
    (F : State (Fin q) → ℚ) :
    Stp (joint middle r o) (advance₂ n) F =
      stage n r (energy o.1.1 r) (energy o.2 r) o.1.2 F :=
  funext (stage_two n r o F)

theorem first_split (n : ℕ) (F : State (Fin q) → ℚ) (k : State (Fin q)) :
    momentStep middle n 1 F k =
      (conditional n 8 0 F k + conditional n 9 0 F k) / 2 := by
  rw [firstConditional,umean_prod]
  simp only [stage_one_fun,flip_energy]
  change umean (Fin 2) (fun x => conditional n (energy x false) 0 F k) = _
  rw [umean,Fin.sum_univ_two,Fintype.card_fin,Nat.cast_ofNat]
  rfl

def orderEquiv (q : ℕ) : Orders₂ (Fin q) ≃ (Fin 2 × Fin 2) × (Fin q → Fin 2) where
  toFun p := ((p.1.1,p.2),p.1.2)
  invFun p := ((p.1.1,p.2),p.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

theorem second_split (n : ℕ) (F : State (Fin q) → ℚ) (k : State (Fin q)) :
    momentStep middle n 2 F k =
      ((conditional n 8 8 F k + conditional n 8 9 F k) +
       (conditional n 9 8 F k + conditional n 9 9 F k)) / 4 := by
  rw [squareConditional,← umean_equiv (orderEquiv q).symm,umean_prod]
  simp only [stage_two_fun,flip_energy]
  change umean (Fin 2 × Fin 2) (fun x =>
    conditional n (energy x.1 false) (energy x.2 false) F k) = _
  rw [umean,Fintype.sum_prod_type,Fin.sum_univ_two,Fin.sum_univ_two,Fin.sum_univ_two,
    Fintype.card_prod,Fintype.card_fin]
  rw [show ((2*2 : ℕ) : ℚ) = 4 by norm_num]
  rfl

end
end ShrincsGolfCandidate.CodeW.Paired

-- 2026-12-18, Kasimir. Compose the one- and two-target bounds over
-- the six consecutive middle pairs.
namespace Pair54.Row.Live.High.Cache.Paired
open ShrincsGolfCandidate.CodeW
open ShrincsGolfCandidate.CodeW.Paired (momentStep middle first_split second_split phase_le)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 30000

theorem poly_swap {e f : ℕ} (he : e ≠ 0) (hf : f ≠ 0)
    (r : Bool) (a b z : ℕ) :
    poly r e f a b z = poly r f e a b z := by
  have H (x y z : ℕ) : target e f x y z = target f e x y z := by
    rw [target,target,if_neg he,if_neg hf,Nat.mul_comm]
  have D (x y z : ℕ) : delta e f x y z = delta f e x y z := by
    simp only [delta,H]
  simp only [poly,rowTerms,D]

theorem phase_swap (q : ℕ) (g : Pop → ℚ) :
    phaseQ q 9 8 g = phaseQ q 8 9 g := by
  have fr (a b i j : ℕ) : frontProb 9 8 a b i j = frontProb 8 9 a b i j := by
    rw [frontProb,frontProb,poly_swap (by decide : 9 ≠ 0) (by decide : 8 ≠ 0)]
    rfl
  have re (a b z i : ℕ) : rearProb 9 8 a b z i = rearProb 8 9 a b z i := by
    rw [rearProb,rearProb,show opposite 9 = 8 by rfl,show opposite 8 = 9 by rfl,
      poly_swap (by decide : 8 ≠ 0) (by decide : 9 ≠ 0)]
    rfl
  have B : oddQ q 9 8 g = oddQ q 8 9 g := by
    funext x p
    simp only [oddQ,re]
  funext p
  simp only [phaseQ,B,evenQ,fr]

variable {q k n : ℕ}

theorem moment_step_le (hn : 2 ≤ n) (hk : k = 1 ∨ k = 2)
    {F : State q → ℚ} {g : Pop → ℚ}
    (hg : ∀ p, 0 ≤ g p) (h : ∀ t, F t ≤ g (population t)) (t : State q) :
    momentStep middle n k F t ≤ pairQ q k g (population t) := by
  rcases hk with rfl|rfl
  · rw [first_split,pairQ,if_pos rfl]
    exact div_le_div_of_nonneg_right (add_le_add
      (phase_le hn t (.inl rfl) (.inl rfl) hg h)
      (phase_le hn t (.inr rfl) (.inl rfl) hg h)) (by norm_num)
  · rw [second_split,pairQ,if_neg (by decide : (2:ℕ) ≠ 1)]
    refine div_le_div_of_nonneg_right ?_ (by norm_num)
    have A := phase_le hn t (e := 8) (f := 8) (.inl rfl) (.inr (.inl rfl)) hg h
    have B := phase_le hn t (e := 8) (f := 9) (.inl rfl) (.inr (.inr rfl)) hg h
    have C := phase_le hn t (e := 9) (f := 8) (.inr rfl) (.inr (.inl rfl)) hg h
    have D := phase_le hn t (e := 9) (f := 9) (.inr rfl) (.inr (.inr rfl)) hg h
    rw [phase_swap] at C
    refine le_trans (add_le_add (add_le_add A B) (add_le_add C D)) ?_
    exact le_of_eq (by ring)

theorem endpoint_nn (hk : k = 1 ∨ k = 2) (p : Pop) : 0 ≤ endpoint k p := by
  obtain ⟨κ,e⟩ := realize p (q := load p) rfl
  rw [← e]
  have t := (chain_bounds 16 false k (byPop zeroScore) 1 (fun _ => 14)
    (representative (load p) (population κ)) (fun _ => 1) 1 (fun _ => ⟨zero_le_one,le_rfl⟩)).1
  rcases hk with rfl|rfl
  · exact t.trans (last_exact 16 false κ).1.le
  · exact t.trans (last_exact 16 false κ).2.le

theorem suffix_nn (hk : k = 1 ∨ k = 2) (q d : ℕ) :
    ∀ p, 0 ≤ rational q k d p := by
  induction d with
  | zero => exact endpoint_nn hk
  | succ d ih => exact pair_nn q k ih

open ShrincsGolfCandidate.CodeW.Paired (Seen pathProduct start moments_eq six_middle Family Mid)

def terminal (k : ℕ) (t : State q) := endpoint k (population t)

theorem moments_le (hk : k = 1 ∨ k = 2) (d : ℕ) (R : Fin d → ℕ)
    (hR : ∀ i, 2 ≤ R i) (t : State q) :
    ShrincsGolfCandidate.CodeW.Paired.moments k (terminal k) d (fun _ => middle) R t ≤ rational q k d (population t) := by
  induction d generalizing t with
  | zero => exact le_rfl
  | succ d ih =>
    rw [ShrincsGolfCandidate.CodeW.Paired.moments,rational]
    exact moment_step_le (hR 0) hk (suffix_nn hk q d)
      (ih (fun i => R i.succ) (fun i => hR i.succ)) t

def middleValue (k : ℕ) (t : State q) :=
  umean (Fin 6 → Seen (Fin q)) fun z =>
    pathProduct k (terminal k) 6 (fun _ => middle) start z t

theorem middle_le (hk : k = 1 ∨ k = 2) (t : State q) :
    middleValue k t ≤ rational q k 6 (population t) := by
  rw [middleValue,moments_eq]
  exact moments_le hk 6 start (fun i => by unfold start; omega) t

theorem first_direct (t : State q) :
    middleValue 1 t = umean (Fin 6 → Family (Fin q) Mid)
      (fun z => ShrincsGolfCandidate.CodeW.Paired.run (terminal 1) 6 (fun _ => middle) start z t) :=
  six_middle _ _ _

end
end Pair54.Row.Live.High.Cache.Paired

-- 2026-12-18, Kasimir. Both paired moments against the unchanged
-- Link7 bounds. Head and endpoint definitions are from CodeWHighStep
-- by PiHiker and matejbester (#974).

namespace Pair54.Row.Live.High.Cache.Paired
open ShrincsGolfCandidate.CodeW
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 30000

variable {U q i k : ℕ} {s : Bool} {r : Fin 15}

def headMean (U k : ℕ) (s : Bool) (r : Fin 15)
    (F : State q → ℚ) (t : State q) :=
  umean (Sample q r) fun x => portion U s r t x ^ k * F (nextState r t x)

def sideMean (U q k : ℕ) (s : Bool) :=
  startMean U (q := q) (headMean U k s 0 (headMean U k s 1 (middleValue k)))

def pairedMean (U q k : ℕ) :=
  (3 * sideMean U q k true + 5 * sideMean U q k false) / 8

theorem headMean_le (hr : r.val < 14) {F : State q → ℚ} {g : Pop → ℚ}
    (h : ∀ t, F t ≤ g (population t)) (t : State q) :
    headMean U k s r F t ≤ High.step U s k r (population t) g := by
  rw [headMean,High.step_eq hr]
  exact umean_mono fun x => mul_le_mul_of_nonneg_left (h _)
    (pow_nonneg (portion_bounds _ _ _ _).1 _)

theorem sideMean_le (hu : Lane.Route U) (hk : k = 1 ∨ k = 2) :
    sideMean U q k s ≤ seed U (twoHeads U q k s) q 0 := by
  rw [sideMean,← seed_eq hu]
  refine umean_mono fun v => ?_
  simp only [zero_add]
  exact headMean_le (by decide : (0 : Fin 15).val < 14)
    (headMean_le (by decide : (1 : Fin 15).val < 14) (middle_le hk)) _

theorem pairedMean_le (hu : Lane.Route U) (hk : k = 1 ∨ k = 2) :
    pairedMean U q k ≤ estimate U q k := by
  rw [pairedMean,estimate]
  exact div_le_div_of_nonneg_right (add_le_add
    (mul_le_mul_of_nonneg_left (sideMean_le hu hk) (by norm_num))
    (mul_le_mul_of_nonneg_left (sideMean_le hu hk) (by norm_num))) (by norm_num)

theorem paid_limit (hi : i < 3) (hk : k = 1 ∨ k = 2) (d : Within q k) :
    pairedMean (owners i) q k ≤ Up.units (limitFor i q k) := by
  refine (pairedMean_le (PWK.owner_route hi) hk).trans ((estimate_le hk).trans
    ((average_le hk).trans ?_))
  unfold Up.units
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (d i hi)) (by norm_num)

theorem guarantees (hi : i < 3) (a : Within q 1) (b : Within q 2) :
    pairedMean (owners i) q 1 ≤ Loss.units 200 (Window.source7 i q).mean ∧
    pairedMean (owners i) q 2 ≤ Loss.units 232 (Window.source7 i q).sec :=
  ⟨(pairedMean_le (PWK.owner_route hi) (.inl rfl)).trans (estimates hi a b).1,
   (pairedMean_le (PWK.owner_route hi) (.inr rfl)).trans (estimates hi a b).2⟩

end
end Pair54.Row.Live.High.Cache.Paired

-- 2026-12-18, Kasimir. Paired moments at loads 19 through 20.

namespace Pair54.Row.Live.High.Cache.Paired
set_option Elab.async false
set_option maxHeartbeats 96000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 100000

namespace Load19M
checkPaired cert 19 1
end Load19M

namespace Load19S
checkPaired cert 19 2
end Load19S

namespace Load20M
checkPaired cert 20 1
end Load20M

namespace Load20S
checkPaired cert 20 2
end Load20S

theorem range19 {q : ℕ} (lo : 19 ≤ q) (hi : q ≤ 20) : Within q 1 ∧ Within q 2 := by
  interval_cases q
  · exact ⟨Load19M.cert,Load19S.cert⟩
  · exact ⟨Load20M.cert,Load20S.cert⟩

end Pair54.Row.Live.High.Cache.Paired

-- 2026-12-18, Kasimir. Paired moments at loads 21 through 22.

namespace Pair54.Row.Live.High.Cache.Paired
set_option Elab.async false
set_option maxHeartbeats 96000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 100000

namespace Load21M
checkPaired cert 21 1
end Load21M

namespace Load21S
checkPaired cert 21 2
end Load21S

namespace Load22M
checkPaired cert 22 1
end Load22M

namespace Load22S
checkPaired cert 22 2
end Load22S

theorem range21 {q : ℕ} (lo : 21 ≤ q) (hi : q ≤ 22) : Within q 1 ∧ Within q 2 := by
  interval_cases q
  · exact ⟨Load21M.cert,Load21S.cert⟩
  · exact ⟨Load22M.cert,Load22S.cert⟩

end Pair54.Row.Live.High.Cache.Paired

-- 2026-12-18, Kasimir. Direct paired coverage with both books.
-- Adapted from CodeWLiveChain and CodeWPathFracAll in Sikloon-btc PR 1008,
-- 95b69c39d6fd, previously modified by PiHiker from matejbester PR 974.

namespace ShrincsGolfCandidate.CodeW.Paired.Line
open Mean Pair54.Row
open ShrincsGolfCandidate.S2769.PairedVerify (weight books midRank edgeRank pickMid)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
attribute [local instance 10] Classical.propDecidable

variable {q U r : ℕ} (H : Fin q → Selection) (t : Selection)

def live (U : ℕ) (t : Selection) (H : Fin q → Selection) (r : ℕ) : State (Fin q) :=
  fun i => cls U r (path t) (path (H i))

theorem same (U r : ℕ) (i : Fin q) :
    View.owner U (H i) r = View.owner U t r ↔ live U t H r i = 0 := by
  unfold live cls clsN View.owner
  split_ifs <;> simp_all

theorem member {P : Selection → Prop} :
    (∃ h ∈ Set.range H, P h) ↔ ∃ i, P (H i) := by
  constructor
  · rintro ⟨_,⟨i,rfl⟩,hp⟩
    exact ⟨i,hp⟩
  · exact fun ⟨i,hi⟩ => ⟨H i,⟨i,rfl⟩,hi⟩

theorem child_open (U : ℕ) (hr : r < 14) (x : ℕ) (hx : x < 2 ^ roundL r) :
    View.opened U (Set.range H) (r+1) (child r (View.owner U t r) x) ↔
      ∃ i, live U t H r i ≤ 1 ∧ (H i).leaf r = x := by
  unfold View.opened
  rw [member]
  refine exists_congr fun i => ?_
  rw [View.owner_succ U (H i) (by omega)]
  exact Live.child_eq hr (View.leaf_lt (H i) r) hx

def early (U : ℕ) (t : Selection) (H : Fin q → Selection) (r : ℕ) :=
  View.Route.coveredAt U (Set.range H) (View.opened U (Set.range H)) t r ∧
   (View.opened U (Set.range H) r (View.owner U t r) ∨
    View.opened U (Set.range H) (r+1) (View.owner U t (r+1)))

def localAt (L : ℕ) (k : State (Fin q)) (l : ℕ) (u : Fin q → ℕ)
    (d : ℕ → ℕ) (w : Fin q → ℕ → ℕ) : Prop :=
  ((∃ i, k i = 0) ∨ ∃ i, k i ≤ 1 ∧ u i = l) ∧
  ∀ j < L, (∃ i, k i = 0 ∧ agr L j l (u i) ∧
    (¬agr L (j+1) l (u i) ∨ d j ≤ w i j)) ∨
    ∀ x < 2 ^ L, agr L j l x → ¬agr L (j+1) l x → ∃ i, k i ≤ 1 ∧ u i = x

theorem local_iff (U : ℕ) (hr : r < 14) :
    early U t H r ↔ localAt (roundL r) (live U t H r) (t.leaf r)
      (fun i => (H i).leaf r) (t.digitAt U r) (fun i => (H i).digitAt U r) := by
  rw [early, and_comm, localAt, View.owner_succ U t (by omega),
    child_open H t U hr _ (View.leaf_lt t r)]
  refine and_congr (or_congr ?_ Iff.rfl) ?_
  · unfold View.opened
    rw [member]
    exact exists_congr (same H t U r)
  · refine forall_congr' fun j => forall_congr' fun _ => or_congr ?_ ?_
    · rw [member]
      exact exists_congr fun i => and_congr (same H t U r i) Iff.rfl
    · exact forall_congr' fun x => forall_congr' fun hx => forall_congr' fun _ =>
        forall_congr' fun _ => child_open H t U hr x hx

theorem next_live (hu : Pair54.Lane.Route U) (hr : r < 14) :
    live U t H (r+1) = fun i => nt r (live U t H r i) (t.leaf r) ((H i).leaf r) :=
  funext fun i => cls_succ hu _ _ hr

def tag (u : ℕ) := decide (u / 2 % 8 < 3)

theorem second_book (U : ℕ) :
    wordsAt U (View.owner U t 1) 1 = book U (tag (View.owner U t 0)) 1 := by
  have b : t.first.1.val < 16 := t.first.1.isLt
  have a : lane1 (View.owner U t 1) = View.owner U t 0 / 2 % 8 := by
    change ((t.u.val % U * 16 + t.first.1.val) % 512) / 32 % 8 = t.u.val % U / 2 % 8
    omega
  unfold wordsAt book tag
  rw [a]
  generalize View.owner U t 0 = base
  by_cases h : U = 16
  · by_cases s : base / 2 % 8 < 3
    · simp only [s, decide_true, if_true,h] <;> rfl
    · simp only [s, decide_false, if_true, if_false,h] <;> rfl
  · simp only [h, if_true, if_false] <;> rfl

theorem second_digit (U : ℕ) (u : Selection) (h : View.owner U u 1 = View.owner U t 1)
    (j : ℕ) :
    u.digitAt U 1 j = digit U (tag (View.owner U t 0)) 1 (0,u.second.2) j := by
  change ((wordsAt U (View.owner U u 1) 1).getD u.second.2.val []).getD j 0 = _
  rw [h, second_book] <;> rfl

abbrev StartDraw (q : ℕ) := Fin 16 × (Fin q → Start)

def draw0 (a : StartDraw q) : Live.Sample q 0 :=
  (a.1,fun i => (a.2 i).1,fun i => (0,(a.2 i).2))

def draw1 (a : StartDraw q) : Live.Sample q 1 :=
  (a.1,fun i => (a.2 i).1,fun i => (0,(a.2 i).2))

theorem accepts_eq (U : ℕ) (s : Bool) (n : Fin 15) (hn : n.val < 14)
    (k : State (Fin q)) (a : Live.Sample q n) (x : Slot n) :
    Live.accepts U s n k a x ↔ localAt (roundL n.val) k a.1.val (fun i => (a.2.1 i).val)
      (digit U s n x) (fun i => digit U s n (a.2.2 i)) := by
  simp only [Live.accepts, Live.tip, localAt, hn, if_true, true_implies, true_and,
    show n.val ≠ 14 by omega, false_and, or_false]

theorem test0 (U : ℕ) (s : Bool) : early U t H 0 ↔
    Live.accepts U s 0 (live U t H 0)
      (draw0 (t.first.1, fun i => (H i).first)) (0,t.first.2) := by
  rw [local_iff H t U (by decide : 0 < 14), accepts_eq _ _ _ (by decide)] <;> rfl

theorem test1 (U : ℕ) : early U t H 1 ↔
    Live.accepts U (tag (View.owner U t 0)) 1 (live U t H 1)
      (draw1 (t.second.1, fun i => (H i).second)) (0,t.second.2) := by
  rw [local_iff H t U (by decide : 1 < 14), accepts_eq _ _ _ (by decide)]
  refine and_congr Iff.rfl (forall_congr' fun j => forall_congr' fun _ =>
    or_congr (exists_congr fun i => and_congr_right fun hi => ?_) Iff.rfl)
  dsimp only
  rw [second_digit t U t rfl, second_digit t U (H i) ((same H t U 1 i).mpr hi)] <;> rfl

def drawLast (b : Fin q → Stop) : Live.Sample q 14 := (0, fun _ => 0,b)

theorem test14 (U : ℕ) (s : Bool) : View.coveredLast U (Set.range H) t ↔
    Live.accepts U s 14 (live U t H 14) (drawLast fun i => (H i).last) t.last := by
  simp only [View.coveredLast,Live.accepts,Live.tip,show (14 : Fin 15).val = 14 from rfl,
    Nat.lt_irrefl,if_false,false_implies,false_and,true_and,or_false]
  refine forall_congr' fun j => forall_congr' fun _ => ?_
  rw [member]
  exact exists_congr fun i => and_congr (same H t U 14 i) Iff.rfl

end
end ShrincsGolfCandidate.CodeW.Paired.Line

-- 2026-12-18, Kasimir. Both rounds of each pair use the same order.

namespace ShrincsGolfCandidate.CodeW.Paired.Line
open Mean Pair54.Row
open Live.High.Cache.Paired (digitAt terminal middleValue headMean sideMean pairedMean)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
attribute [local instance 10] Classical.propDecidable

variable {q U r : ℕ} (H : Fin q → Selection) (t : Selection)

def atRound (j : Fin 6) (b : Bool) := if b then start j + 1 else start j
def atom (m : Mid) (b : Bool) := if b then m.2.2 else m.2.1

theorem leaf_eq (j : Fin 6) (b : Bool) :
    t.leaf (atRound j b) = (atom (t.mid j) b).1.val := by
  cases b
  · exact (leaves_at t j).1
  · exact (leaves_at t j).2

theorem digit_eq (U : ℕ) (j : Fin 6) (b : Bool) :
    t.digitAt U (atRound j b) = digitAt (energy (t.mid j).1 b) (atom (t.mid j) b).2 := by
  fin_cases j <;> cases b <;> rfl

theorem mid_eq (U : ℕ) (j : Fin 6) (b : Bool) :
    early U t H (atRound j b) ↔
      middle b ((t.mid j).1,fun i => ((H i).mid j).1) (live U t H (atRound j b))
        (atom (t.mid j) b,fun i => atom ((H i).mid j) b) := by
  have hr : atRound j b < 14 := by unfold atRound start; split <;> omega
  have hl : roundL (atRound j b) = 3 := by
    have h : ¬ atRound j b < 2 := by unfold atRound start; split <;> omega
    rw [roundL, if_neg h, if_pos hr]
  rw [local_iff H t U hr, hl]
  simp only [leaf_eq, digit_eq, localAt, middle, direct, shownAt, helps, opens, Finset.mem_range]
  <;> rfl

def watch (t : Selection) (H : Fin q → Selection) (j : Fin 6) : Seen (Fin q) :=
  (((t.mid j).2.1.1,(t.mid j).2.2.1),fun i => (H i).mid j)

def bid (t : Selection) (j : Fin 6) : Target :=
  ((t.mid j).1,(t.mid j).2.1.2,(t.mid j).2.2.2)

theorem one_pair (hu : Pair54.Lane.Route U) (j : Fin 6) :
    paired middle (start j) (live U t H (start j)) (joinRank (watch t H j) (bid t j)) ↔
      early U t H (start j) ∧ early U t H (start j+1) := by
  refine and_congr (mid_eq H t U j false).symm ?_
  have eq := mid_eq H t U j true
  rw [show atRound j true = start j+1 from rfl, next_live H t hu
    (show start j < 14 by unfold start; omega)] at eq
  have hh (c : Selection) : c.leaf (start j) = (c.mid j).2.1.1.val :=
    (leaves_at c j).1
  simp only [hh] at eq
  exact eq.symm

theorem after_pair (hu : Pair54.Lane.Route U) (j : Fin 6) :
    seenNext (start j) (live U t H (start j)) (watch t H j) =
      live U t H (start j + 2) :=
  (next_pair hu t H j).symm

def cells (F : State (Fin q) → Prop) :
    (n : ℕ) → (Fin n → ℕ) → (Fin n → Seen (Fin q)) →
      (Fin n → Target) → State (Fin q) → Prop
  | 0, _, _, _, k => F k
  | n+1, R, z, a, k =>
    paired middle (R 0) k (joinRank (z 0) (a 0)) ∧
    cells F n (fun i => R i.succ) (fun i => z i.succ) (fun i => a i.succ)
      (seenNext (R 0) k (z 0))

theorem cells_iff (hu : Pair54.Lane.Route U) (F : State (Fin q) → Prop) (n : ℕ)
    (g : Fin n → Fin 6) (r : ℕ) (hg : ∀ i, start (g i) = r+2*i.val) :
    cells F n (fun i => start (g i)) (fun i => watch t H (g i)) (fun i => bid t (g i))
        (live U t H r) ↔
      (∀ i, early U t H (start (g i)) ∧ early U t H (start (g i)+1)) ∧
        F (live U t H (r+2*n)) := by
  induction n generalizing r with
  | zero => simp [cells]
  | succ n ih =>
    have h0 : start (g 0) = r := by simpa using hg 0
    have hh := ih (fun i => g i.succ) (r+2) (fun i => by
      have := hg i.succ
      simp only [Fin.val_succ] at this
      omega)
    rw [cells, ← h0, one_pair H t hu, after_pair H t hu, h0, hh,
      Fin.forall_fin_succ, h0, show r + 2 * (n+1) = r+2 + 2*n by omega]
    simp only [and_assoc]

theorem all_mid :
    (∀ i : Fin 6, early U t H (start i) ∧ early U t H (start i+1)) ↔
      ∀ r, 2 ≤ r → r < 14 → early U t H r := by
  constructor
  · intro h r a b
    let j : Fin 6 := ⟨(r-2)/2,by omega⟩
    have h' := h j
    have e : r = start j ∨ r = start j+1 := by unfold start j; dsimp; omega
    exact e.elim (fun e => e.symm ▸ h'.1) (fun e => e.symm ▸ h'.2)
  · intro h i
    exact ⟨h _ (by unfold start; omega) (by unfold start; omega),
           h _ (by unfold start; omega) (by unfold start; omega)⟩

theorem stages (U : ℕ) :
    View.Route.coveredD U (Set.range H) t ↔
      early U t H 0 ∧ early U t H 1 ∧
      (∀ i : Fin 6, early U t H (start i) ∧ early U t H (start i+1)) ∧
      View.coveredLast U (Set.range H) t := by
  rw [all_mid]
  constructor
  · intro h
    exact ⟨h.1 0 (by decide),h.1 1 (by decide),fun i _ => h.1 i,h.2⟩
  · rintro ⟨a,b,c,d⟩
    refine ⟨fun i hi => ?_,d⟩
    have e : early U t H i := by
      match i with
      | 0 => exact a
      | 1 => exact b
      | n+2 => exact c _ (by omega) hi
    exact e

end
end ShrincsGolfCandidate.CodeW.Paired.Line

-- 2026-12-18, Kasimir. Condition on the visitor signatures and the
-- target path, leaving only the target's independent rank coordinates.

namespace ShrincsGolfCandidate.CodeW.Paired.Line
open Mean Pair54.Row
open Live.High.Cache.Paired (digitAt terminal middleValue headMean sideMean pairedMean)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
attribute [local instance 10] Classical.propDecidable

variable {q U : ℕ}

abbrev Input (q : ℕ) := StartDraw q × StartDraw q × (Fin 6 → Seen (Fin q)) × (Fin q → Stop)

def record (t : Selection) (H : Fin q → Selection) : Input q :=
  ((t.first.1,fun i => (H i).first),(t.second.1,fun i => (H i).second),
    watch t H,fun i => (H i).last)

def ranks (t : Selection) : View.Ranks := (t.first.2,t.second.2,bid t,t.last)

def rankTest (U : ℕ) (s : Bool) (k : State (Fin q)) (d : Input q) (x : View.Ranks) :=
  let k1 := Live.nextState 0 k (draw0 d.1)
  let k2 := Live.nextState 1 k1 (draw1 d.2.1)
  Live.accepts U s 0 k (draw0 d.1) (0,x.1) ∧
  Live.accepts U s 1 k1 (draw1 d.2.1) (0,x.2.1) ∧
  cells (fun v => Live.accepts U s 14 v (drawLast d.2.2.2) x.2.2.2)
    6 start d.2.2.1 x.2.2.1 k2

theorem direct_test (hu : Pair54.Lane.Route U) (t : Selection) (H : Fin q → Selection) :
    View.Route.coveredD U (Set.range H) t ↔
      rankTest U (tag (View.owner U t 0)) (live U t H 0) (record t H) (ranks t) := by
  let s := tag (View.owner U t 0)
  let d := record t H
  let F := fun v => Live.accepts U s 14 v (drawLast d.2.2.2) t.last
  have e0 : Live.nextState 0 (live U t H 0) (draw0 d.1) = live U t H 1 :=
    (next_live H t hu (by decide : 0 < 14)).symm
  have e1 : Live.nextState 1 (live U t H 1) (draw1 d.2.1) = live U t H 2 :=
    (next_live H t hu (by decide : 1 < 14)).symm
  have e2 : cells F 6 start (watch t H) (bid t) (live U t H 2) ↔
      (∀ j, early U t H (start j) ∧ early U t H (start j+1)) ∧ F (live U t H 14) :=
    cells_iff H t hu F 6 id 2 (fun _ => rfl)
  rw [stages, test0 H t U s, test1 H t U, test14 H t U s]
  dsimp only [rankTest]
  unfold d at e0 e1
  rw [e0,e1]
  exact and_congr Iff.rfl (and_congr Iff.rfl e2.symm)

def mass {A : Type} [Fintype A] (P : A → Prop) : ℚ := umean A fun a => if P a then 1 else 0

theorem mass_and {A B : Type} [Fintype A] [Fintype B] (P : A → Prop) (Q : B → Prop) :
    mass (fun a : A × B => P a.1 ∧ Q a.2) = mass P * mass Q := by
  unfold mass
  rw [← umean_prod_mul]
  apply umean_congr
  intro x
  by_cases h : P x.1 <;> simp [h]

theorem mass_congr {A : Type} [Fintype A] {P Q : A → Prop} (h : ∀ a, P a ↔ Q a) :
    mass P = mass Q := umean_congr fun a => if_congr (h a) rfl rfl

theorem mass_equiv {A B : Type} [Fintype A] [Fintype B] (e : A ≃ B) (P : B → Prop) :
    mass (fun a => P (e a)) = mass P := umean_equiv e (fun x => if P x then 1 else 0)

def nextBids (n : ℕ) : Target × ((Fin n → Target) × Stop) ≃ (Fin (n+1) → Target) × Stop :=
  (Equiv.prodAssoc Target (Fin n → Target) Stop).symm.trans
    (Equiv.prodCongr (Fin.consEquiv (fun _ : Fin (n+1) => Target)) (Equiv.refl Stop))

theorem nextBids_eq (n : ℕ) (d : Target × ((Fin n → Target) × Stop)) :
    nextBids n d = (Fin.cons d.1 d.2.1,d.2.2) := rfl

theorem mass_cells (power : ℕ) (F : State (Fin q) → Stop → Prop) :
    ∀ n (R : Fin n → ℕ) (z : Fin n → Seen (Fin q)) (k : State (Fin q)),
    mass (fun a : (Fin n → Target) × Stop =>
      cells (fun v => F v a.2) n R z a.1 k) ^ power =
      pathProduct power (fun v => mass (F v) ^ power) n (fun _ => middle) R z k
  | 0, _, _, k => by
    simp only [mass,cells,pathProduct]
    rw [umean_prod]
    exact congrArg (· ^ power) (umean_const (Fin 0 → Target) (mass (F k)))
  | n+1, R, z, k => by
    rw [pathProduct]
    rw [← mass_equiv (nextBids n)]
    have h := mass_and (fun x => paired middle (R 0) k (joinRank (z 0) x))
      (fun a : (Fin n → Target) × Stop => cells (fun v => F v a.2) n
        (fun i => R i.succ) (fun i => z i.succ) a.1 (seenNext (R 0) k (z 0)))
    refine Eq.trans ?_ ((congrArg (· ^ power) h).trans ((mul_pow _ _ _).trans
      (congrArg (chance middle (R 0) k (z 0) ^ power * ·)
        (mass_cells power F n (fun i => R i.succ) (fun i => z i.succ)
          (seenNext (R 0) k (z 0))))))
    apply congrArg (· ^ power)
    apply mass_congr
    intro a
    simp only [nextBids_eq,cells,Fin.cons_zero,Fin.cons_succ]

def single (A : Type) : A ≃ Fin 1 × A where
  toFun x := (0,x)
  invFun x := x.2
  left_inv _ := rfl
  right_inv x := Prod.ext (Subsingleton.elim _ _) rfl

theorem single_mass {A : Type} [Fintype A] (P : Fin 1 × A → Prop) :
    mass (fun a => P (0,a)) = mass P :=
  umean_equiv (single A) (fun x => if P x then 1 else 0)

def charged (U : ℕ) (s : Bool) (k : State (Fin q)) (d : Input q) (power : ℕ) :=
  let k1 := Live.nextState 0 k (draw0 d.1)
  let k2 := Live.nextState 1 k1 (draw1 d.2.1)
  Live.portion U s 0 k (draw0 d.1) ^ power *
    (Live.portion U s 1 k1 (draw1 d.2.1) ^ power *
      pathProduct power (fun v => Live.portion U s 14 v (drawLast d.2.2.2) ^ power)
        6 (fun _ => middle) start d.2.2.1 k2)

theorem charge_eq (U : ℕ) (s : Bool) (k : State (Fin q)) (d : Input q) (power : ℕ) :
    mass (rankTest U s k d) ^ power = charged U s k d power := by
  let k1 := Live.nextState 0 k (draw0 d.1)
  let k2 := Live.nextState 1 k1 (draw1 d.2.1)
  let A := Live.accepts U s 0 k (draw0 d.1)
  let B := Live.accepts U s 1 k1 (draw1 d.2.1)
  let F := fun v => Live.accepts U s 14 v (drawLast d.2.2.2)
  let T := fun a : (Fin 6 → Target) × Stop =>
    cells (fun v => F v a.2) 6 start d.2.2.1 a.1 k2
  have step : mass (rankTest U s k d) =
      mass A * (mass B * mass T) := by
    refine (mass_and (fun a => A (0,a))
      (fun x : Fin 512 × (Fin 6 → Target) × Stop => B (0,x.1) ∧ T x.2)).trans ?_
    exact congrArg₂ (· * ·) (single_mass A)
      ((mass_and (fun b : Fin 512 => B (0,b)) T).trans
        (congrArg (· * mass T) (single_mass B)))
  rw [step, mul_pow, mul_pow]
  exact congrArg (mass A ^ power * ·) (congrArg (mass B ^ power * ·)
    (mass_cells power F 6 start d.2.2.1 k2))

end
end ShrincsGolfCandidate.CodeW.Paired.Line

-- 2026-12-18, Kasimir. Path and visitor coordinates for paired selections.

namespace ShrincsGolfCandidate.CodeW.Paired.Line
open Mean Pair54.Row
open Live.High.Cache.Paired (digitAt terminal middleValue headMean sideMean pairedMean)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
attribute [local instance 10] Classical.propDecidable

variable {q U m : ℕ}

abbrev Faces := Fin 16 × Fin 16 × (Fin 6 → Fin 8 × Fin 8)

def make (u : Fin 64) (p : Faces) (x : View.Ranks) : Selection :=
  ⟨u,(p.1,x.1),(p.2.1,x.2.1),
   fun j => ((x.2.2.1 j).1,((p.2.2 j).1,(x.2.2.1 j).2.1),
    ((p.2.2 j).2,(x.2.2.1 j).2.2)),x.2.2.2⟩

def takePath (U : ℕ) : Pth U ≃ Fin U × Faces where
  toFun p := (p.1,p.2 0,p.2 1,fun j =>
    (Fin.ofNat 8 (p.2 ⟨2+2*j.val,by omega⟩).val, Fin.ofNat 8 (p.2 ⟨3+2*j.val,by omega⟩).val))
  invFun x := (x.1,fun i => (path (make 0 x.2 default)).lf ⟨i.val,by omega⟩)
  left_inv p := by
    refine Prod.ext rfl (funext fun i => ?_)
    apply Fin.ext
    have h := (p.2 i).isLt
    fin_cases i <;> first | rfl | exact Nat.mod_eq_of_lt h
  right_inv x := by
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (funext fun i => ?_)))
    have eq (b : Fin 8) : Fin.ofNat 8 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
    fin_cases i <;> exact Prod.ext (eq _) (eq _)

theorem take_make (p : Pth U) (x : View.Ranks) :
    View.ofPath p x = make (Fin.ofNat 64 p.1.val) (takePath U p).2 x := rfl

def splitChoice : Fin 64 × Faces × View.Ranks ≃ Selection where
  toFun z := make z.1 z.2.1 z.2.2
  invFun t := (t.u,(t.first.1,t.second.1,fun j => ((t.mid j).2.1.1,(t.mid j).2.2.1)),ranks t)
  left_inv _ := rfl
  right_inv _ := rfl

def blocks (h : m * U = 64) : Fin m × Fin U ≃ Fin 64 :=
  finProdFinEquiv.trans (finCongr h)

def lanes (h : m * U = 64) : Fin m × (Fin U × Faces) × View.Ranks ≃ Selection :=
  ((Equiv.prodCongr (Equiv.refl _) (Equiv.prodAssoc (Fin U) Faces View.Ranks)).trans
    (Equiv.prodAssoc (Fin m) (Fin U) (Faces × View.Ranks)).symm).trans
    ((Equiv.prodCongr (blocks h) (Equiv.refl _)).trans splitChoice)

theorem owner_change (p : Faces) (x : View.Ranks) {u v : Fin 64}
    (h : u.val % U = v.val % U) :
    View.owner U (make u p x) = View.owner U (make v p x) := by
  funext r
  unfold View.owner
  induction r with
  | zero => exact h
  | succ r ih => rw [CodeW.owner, CodeW.owner, ih] <;> rfl

open S2769.PairedVerify (weight midRank edgeRank) in
theorem digit_change (p : Faces) (x : View.Ranks) {u v : Fin 64} (r : Nat)
    (w : wordsAt U (View.owner U (make u p x) r) r =
      wordsAt U (View.owner U (make v p x) r) r) :
    (make u p x).digitAt U r = (make v p x).digitAt U r := by
  have he : weight (make u p x) r = weight (make v p x) r := rfl
  have hm : midRank (make u p x) r = midRank (make v p x) r := rfl
  have ha : edgeRank (make u p x) r = edgeRank (make v p x) r := rfl
  funext j
  simp only [Selection.digitAt, Selection.digitsAt, w, he, hm, ha]

theorem cover_change (S : Set Selection) (p : Faces) (x : View.Ranks) {u v : Fin 64}
    (h : u.val % U = v.val % U) :
    View.Route.coveredD U S (make u p x) ↔ View.Route.coveredD U S (make v p x) := by
  have ow := owner_change p x h
  have l : (make u p x).leaf = (make v p x).leaf := rfl
  have g : (make u p x).digit 14 = (make v p x).digit 14 :=
    digit_change (U := 0) (u := u) (v := v) p x 14 (by
      simp only [wordsAt, if_neg (by decide : (14 : Nat) ≠ 1)])
  have d : (make u p x).digitAt U = (make v p x).digitAt U := by
    funext r
    exact digit_change (U := U) (u := u) (v := v) p x r (by rw [ow])
  simp only [View.Route.coveredD,View.Route.coveredAt,View.Route.meets,
    View.coveredLast,View.meets,View.leafSent,ow,l,d,g]

theorem residue (h : m * U = 64) (a : Fin m) (b : Fin U) :
    (blocks h (a,b)).val % U = b.val := by
  change (b.val + U * a.val) % U = b.val
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt b.isLt]

theorem small_u (h : m * U = 64) (b : Fin U) : (Fin.ofNat 64 b.val).val % U = b.val := by
  have h64 : b.val < 64 := b.isLt.trans_le (Nat.le_of_dvd (by decide)
    ⟨m, by rw [← h,mul_comm]⟩)
  change b.val % 64 % U = b.val
  rw [Nat.mod_eq_of_lt h64, Nat.mod_eq_of_lt b.isLt]

theorem covDir_eq (U m : ℕ) [NeZero U] (h : m * U = 64) (S : Set Selection) :
    View.Route.covDir U S = umean (Pth U) (View.Route.pathCov U S) := by
  let _ : Nonempty (Fin m) := ⟨⟨0, Nat.pos_of_ne_zero fun h0 => by rw [h0] at h; omega⟩⟩
  rw [View.Route.covDir, ← umean_equiv (lanes h), umean_prod]
  refine Eq.trans ?_ (umean_const (Fin m) _)
  apply umean_congr
  intro a
  rw [umean_prod, ← umean_equiv (takePath U).symm]
  apply umean_congr
  intro b
  rw [View.Route.pathCov]
  apply umean_congr
  intro x
  rw [take_make,Equiv.apply_symm_apply]
  exact if_congr (cover_change S b.2 x ((residue h a b.1).trans (small_u h b.1).symm)) rfl rfl

abbrev World (U q : ℕ) := Fin U × (Fin q → Fin 64) × Input q

def lay (U q : ℕ) : ((Fin q → Selection) × (Fin U × Faces)) ≃ World U q where
  toFun z := (z.2.1,fun i => (z.1 i).u, record (make 0 z.2.2 default) z.1)
  invFun y :=
    let d := y.2.2
    ((fun i => ⟨y.2.1 i,d.1.2 i,d.2.1.2 i,fun j => (d.2.2.1 j).2 i,d.2.2.2 i⟩),
     y.1,d.1.1,d.2.1.1,fun j => (d.2.2.1 j).1)
  left_inv _ := rfl
  right_inv _ := rfl

def beginAt (b : Fin U) (v : Fin q → Fin 64) : State (Fin q) :=
  fun i => clsN 0 ((v i).val % U) b.val

def score (power : ℕ) (y : World U q) :=
  charged U (tag y.1.val) (beginAt y.1 y.2.1) y.2.2 power

theorem hand (h : m * U = 64) (hu : Pair54.Lane.Route U)
    (b : Fin U) (l : Faces) (H : Fin q → Selection) (x : View.Ranks) :
    View.Route.coveredD U (Set.range H) (make (Fin.ofNat 64 b.val) l x) ↔
      rankTest U (tag b.val) (beginAt b fun i => (H i).u)
        (record (make 0 l default) H) x := by
  let t := make (Fin.ofNat 64 b.val) l x
  have own : View.owner U t 0 = b.val := small_u h b
  have init : live U t H 0 = beginAt b (fun i => (H i).u) := by
    funext i
    change clsN 0 ((H i).u.val % U) (View.owner U t 0) = _
    rw [own] <;> rfl
  exact (direct_test hu t H).trans (by rw [own,init] <;> rfl)

theorem score_eq (h : m * U = 64) (hu : Pair54.Lane.Route U) [NeZero U]
    (q power : ℕ) :
    umean (Fin q → Selection) (fun H => umean (Pth U) fun p =>
      View.Route.pathCov U (Set.range H) p ^ power) = umean (World U q) (score power) := by
  rw [← umean_equiv (lay U q), umean_prod]
  apply umean_congr
  intro H
  rw [← umean_equiv (takePath U).symm]
  apply umean_congr
  rintro ⟨b,l⟩
  let P := fun x => View.Route.coveredD U (Set.range H)
    (View.ofPath ((takePath U).symm (b,l)) x)
  have he (x : View.Ranks) : P x ↔ rankTest U (tag b.val) (beginAt b (fun i => (H i).u))
      (record (make 0 l default) H) x := by
    unfold P
    rw [take_make, Equiv.apply_symm_apply]
    exact hand h hu b l H x
  exact (congrArg (· ^ power) (mass_congr he)).trans (charge_eq _ _ _ _ _)

end
end ShrincsGolfCandidate.CodeW.Paired.Line

-- 2026-12-18, Kasimir. Exact direct-route moments, with the exponent
-- taken before averaging over the shared leaves and visitor data.

namespace ShrincsGolfCandidate.CodeW.Paired.Line
open Mean Pair54.Row
open Live.High.Cache.Paired (digitAt terminal middleValue headMean sideMean pairedMean)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
attribute [local instance 10] Classical.propDecidable

variable {q U m k : ℕ}

theorem terminal_eq (U : ℕ) (s : Bool) (v : State (Fin q)) (hk : k = 1 ∨ k = 2) :
    umean (Fin q → Stop) (fun b => Live.portion U s 14 v (drawLast b) ^ k) = terminal k v := by
  have he := Live.last_exact U s v
  simp only [Live.last_law,mul_one] at he
  simp only [Live.last_portion,drawLast]
  rcases hk with rfl | rfl
  · exact he.1
  · exact he.2

theorem terminal_swap (U : ℕ) (s : Bool) (hk : k = 1 ∨ k = 2) :
    ∀ n (R : Fin n → ℕ) (z : Fin n → Seen (Fin q)) (v : State (Fin q)),
    umean (Fin q → Stop) (fun b => pathProduct k
      (fun w => Live.portion U s 14 w (drawLast b) ^ k) n (fun _ => middle) R z v) =
    pathProduct k (terminal k) n (fun _ => middle) R z v
  | 0, _, _, v => terminal_eq U s v hk
  | n+1, R, z, v => by
    simp only [pathProduct]
    rw [umean_mul_left,terminal_swap U s hk n]

def samples (q : ℕ) : StartDraw q ≃ Live.Sample q 0 where
  toFun := draw0
  invFun x := (x.1,fun i => (x.2.1 i,(x.2.2 i).2))
  left_inv _ := rfl
  right_inv x := Prod.ext rfl (Prod.ext rfl
    (funext fun i => Prod.ext (Subsingleton.elim (0 : Fin 1) (x.2.2 i).1) rfl))

theorem sample0_eq (f : Live.Sample q 0 → ℚ) :
    umean (StartDraw q) (fun a => f (draw0 a)) = umean (Live.Sample q 0) f :=
  umean_equiv (samples q) f

theorem sample1_eq (f : Live.Sample q 1 → ℚ) :
    umean (StartDraw q) (fun a => f (draw1 a)) = umean (Live.Sample q 1) f :=
  umean_equiv (samples q) f

def amount (U k : ℕ) (s : Bool) (v : State (Fin q)) :=
  headMean U k s 0 (headMean U k s 1 (middleValue k)) v

theorem paid (U : ℕ) (s : Bool) (v : State (Fin q)) (hk : k = 1 ∨ k = 2) :
    umean (Input q) (fun d => charged U s v d k) = amount U k s v := by
  rw [amount,headMean,← sample0_eq,umean_prod]
  apply umean_congr
  intro a
  dsimp only [charged]
  rw [umean_mul_left]
  apply congrArg (_ * ·)
  rw [headMean,← sample1_eq,umean_prod]
  apply umean_congr
  intro b
  dsimp only
  rw [umean_mul_left]
  apply congrArg (_ * ·)
  rw [middleValue,umean_prod]
  exact umean_congr fun z => terminal_swap U s hk 6 start z _

def visitorEquiv (q : ℕ) (h : m * U = 64) :
    ((Fin q → Fin m) × (Fin q → Fin U)) ≃ (Fin q → Fin 64) where
  toFun x := fun i => blocks h (x.1 i, x.2 i)
  invFun y := (fun i => ((blocks h).symm (y i)).1, fun i => ((blocks h).symm (y i)).2)
  left_inv x := by simp only [Equiv.symm_apply_apply]
  right_inv y := funext fun i => (blocks h).apply_symm_apply (y i)

theorem visitors (h : m * U = 64) (hu : Pair54.Lane.Route U) [NeZero U]
    (q k : ℕ) (b : Fin U) (s : Bool) :
    umean (Fin q → Fin 64) (fun v => amount U k s (beginAt b v)) = sideMean U q k s := by
  let _ : Nonempty (Fin m) := ⟨⟨0, Nat.pos_of_ne_zero fun h0 => by rw [h0] at h; omega⟩⟩
  rw [← umean_equiv (visitorEquiv q h),umean_prod]
  refine Eq.trans ?_ (umean_const (Fin q → Fin m) _)
  apply umean_congr
  intro a
  refine Eq.trans ?_ (Live.start_cond hu (amount (q:=q) U k s) b)
  apply umean_congr
  intro v
  apply congrArg (amount U k s)
  funext i
  exact congrArg (fun w => clsN 0 w b.val) (residue h (a i) (v i))

theorem path_moments (hu : Pair54.Lane.Route U) [NeZero U] (q k : ℕ)
    (hk : k = 1 ∨ k = 2) :
    umean (Fin q → Selection) (fun H => umean (Pth U) fun p =>
      View.Route.pathCov U (Set.range H) p ^ k) = pairedMean U q k := by
  have h : 64 / U * U = 64 := by rcases hu with rfl | rfl | rfl <;> decide
  rw [score_eq h hu,umean_prod,pairedMean,← Live.lane_mean hu]
  apply umean_congr
  intro b
  rw [umean_prod]
  dsimp only [score]
  have he (v : Fin q → Fin 64) := paid U (tag b.val) (beginAt b v) hk
  rw [show (umean (Fin q → Fin 64) fun v =>
      umean (Input q) (fun d => charged U (tag b.val) (beginAt b v) d k)) =
      sideMean U q k (tag b.val) from
    (umean_congr he).trans (visitors h hu q k b (tag b.val))]
  unfold tag
  split_ifs with h0 <;> simp [h0]

theorem direct_first (hu : Pair54.Lane.Route U) [NeZero U] (q : ℕ) :
    View.avgSig q (View.Route.covDir U) = pairedMean U q 1 := by
  have h : 64 / U * U = 64 := by rcases hu with rfl | rfl | rfl <;> decide
  rw [← path_moments hu q 1 (.inl rfl)]
  simp only [View.avgSig,covDir_eq U _ h,pow_one]

end
end ShrincsGolfCandidate.CodeW.Paired.Line

-- 2026-12-18, Kasimir. Empty and single-visitor products for selections.
-- Adapted from forcedCov in Moments10 by PiHiker and matejbester (#974).

namespace ShrincsGolfCandidate.CodeW.Paired.Line
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
attribute [local instance 10] Classical.propDecidable

variable {U m : ℕ}

theorem empty_path (U : ℕ) [NeZero U] (s : Fin 0 → Selection) (p : Pth U) :
    View.Route.pathCov U (Set.range s) p = 0 := by
  have hn (t : Selection) : ¬View.Route.coveredD U (Set.range s) t := by
    intro ht
    obtain ⟨_,⟨i,_⟩,_⟩ := ht.2 0 (by decide)
    exact Fin.elim0 i
  simp only [View.Route.pathCov,hn,if_false,umean,sum_const_zero,zero_div]

theorem empty_pair (U : ℕ) [NeZero U] : View.Route.PairLe U 0 0 := by
  simp only [View.Route.PairLe,View.avgSig,empty_path,zero_mul,ite_self,umean,sum_const_zero,zero_div,le_refl]

theorem forced_owner (U : ℕ) (s : Fin 1 → Selection) (t : Selection)
    (ht : View.Route.coveredD U (Set.range s) t) (r : Nat) (hr : r ≤ 14) :
    View.owner U (s 0) r = View.owner U t r := by
  have one {c : Selection} (hc : c ∈ Set.range s) : c = s 0 := by
    obtain ⟨i,rfl⟩ := hc
    exact congrArg s (Subsingleton.elim _ _)
  rcases hr.eq_or_lt with rfl | hr
  · obtain ⟨c,hc,e,_⟩ := ht.2 0 (by decide)
    rwa [one hc] at e
  rcases (ht.1 r hr).2 with ⟨c,hc,e⟩ | ⟨c,hc,e⟩
  · rwa [one hc] at e
  rw [one hc,View.owner_succ U t (by omega)] at e
  rcases (ht.1 r hr).1 0 (lt_trans (by decide) (View.roundL_gt r)) with ⟨d,hd,a,_⟩ | full
  · rwa [one hd] at a
  obtain ⟨y,hy,h0,h1,diff⟩ := opposite hr (View.leaf_lt t r)
  obtain ⟨d,hd,a⟩ := full y hy h0 h1
  rw [one hd] at a
  exact (diff (child_inj hr (View.leaf_lt t r) hy (e.symm.trans a))).elim

theorem face (p : Pth U) (x : View.Ranks) (i : Fin 14) :
    (View.ofPath p x).leaf i.val = (p.2 i).val := by
  have h := (p.2 i).isLt
  fin_cases i <;> first | rfl | exact Nat.mod_eq_of_lt h

theorem positive_path [NeZero U] (s : Fin 1 → Selection) {p : Pth U}
    (hp : View.Route.pathCov U (Set.range s) p ≠ 0) :
    ∃ x, View.Route.coveredD U (Set.range s) (View.ofPath p x) := by
  by_contra! h
  apply hp
  simp [View.Route.pathCov,h,umean]

theorem forced_path [NeZero U] (h : m * U = 64) (s : Fin 1 → Selection) {p z : Pth U}
    (hp : View.Route.pathCov U (Set.range s) p ≠ 0)
    (hz : View.Route.pathCov U (Set.range s) z ≠ 0) : p = z := by
  obtain ⟨x,hx⟩ := positive_path s hp
  obtain ⟨y,hy⟩ := positive_path s hz
  have e (r : Nat) (hr : r ≤ 14) :
      View.owner U (View.ofPath p x) r = View.owner U (View.ofPath z y) r :=
    (forced_owner U s _ hx r hr).symm.trans (forced_owner U s _ hy r hr)
  refine Prod.ext (Fin.ext ?_) (funext fun i => Fin.ext ?_)
  · exact (small_u h p.1).symm.trans ((e 0 (by decide)).trans (small_u h z.1))
  have a := e (i.val+1) (by omega)
  rw [View.owner_succ U (View.ofPath p x) (show i.val < 15 by omega),
      View.owner_succ U (View.ofPath z y) (show i.val < 15 by omega), e i.val (by omega)] at a
  exact (face p x i).symm.trans ((child_inj i.isLt (View.leaf_lt _ _) (View.leaf_lt _ _) a).trans
    (face z y i))

theorem one_pair_zero [NeZero U] (h : m * U = 64) : View.Route.PairLe U 1 0 := by
  have hz (s : Fin 1 → Selection) (p z : Pth U) :
      (if z = p then 0 else View.Route.pathCov U (Set.range s) p *
        View.Route.pathCov U (Set.range s) z) = 0 := by
    split
    · rfl
    next hn =>
      by_cases hp : View.Route.pathCov U (Set.range s) p = 0
      · rw [hp,zero_mul]
      by_cases hh : View.Route.pathCov U (Set.range s) z = 0
      · rw [hh,mul_zero]
      exact (hn (forced_path h s hh hp)).elim
  unfold View.Route.PairLe View.avgSig umean
  simp only [hz,sum_const_zero,zero_div,le_refl]

end
end ShrincsGolfCandidate.CodeW.Paired.Line

-- 2026-12-18, Kasimir. Transport a shared visitor sample to complete
-- paths, independent head and terminal slots, and six paired slots.
-- Adapted from Transport10 by PiHiker and matejbester (#974).

namespace ShrincsGolfCandidate.CodeW.Paired.Line
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1500000
attribute [local instance 10] Classical.propDecidable

variable {q U m : ℕ}

abbrev TapeP (q : ℕ) := (Fin q → Fin 512) × (Fin q → Fin 512) ×
  (Fin 6 → Fin q → Target) × (Fin q → Stop)
abbrev DrawP (U q : ℕ) := Visitors U q × TapeP q

def spread (w : TapeP q) (i : Fin q) : View.Ranks :=
  (w.1 i,w.2.1 i,fun j => w.2.2.1 j i,w.2.2.2 i)

def rearrange (m U q : ℕ) :
    (Fin q → Fin m) × DrawP U q ≃ (Fin q → Fin m × Pth U × View.Ranks) where
  toFun x i := (x.1 i,x.2.1 i,spread x.2.2 i)
  invFun y := (fun i => (y i).1,fun i => (y i).2.1,
    fun i => (y i).2.2.1,fun i => (y i).2.2.2.1,
    fun j i => (y i).2.2.2.2.1 j,fun i => (y i).2.2.2.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

def pick (h : m * U = 64) : Fin m × Pth U × View.Ranks ≃ Selection :=
  (Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr (takePath U) (Equiv.refl _))).trans (lanes h)

def sampleP (h : m * U = 64) (q : ℕ) : (Fin q → Fin m) × DrawP U q ≃ (Fin q → Selection) :=
  (rearrange m U q).trans (Equiv.arrowCongr (Equiv.refl _) (pick h))

theorem face_owner (p : Pth U) (x : View.Ranks) (u : Fin 64)
    (hu : u.val % U = p.1.val) (r : Nat) (hr : r ≤ 14) :
    View.owner U (make u (takePath U p).2 x) r = own p r := by
  induction r with
  | zero => exact hu
  | succ r ih =>
    rw [View.owner_succ U _ (by omega), own, ih (by omega)]
    have he := face p x ⟨r,by omega⟩
    rw [take_make] at he
    have e : (make u (takePath U p).2 x).leaf r = lf p r := by
      rw [lf,dif_pos (show r < 14 by omega)]
      exact he
    rw [e]

def hist (h : m * U = 64) (a : Fin q → Fin m) (d : DrawP U q) := sampleP h q (a,d)

theorem hist_owner (h : m * U = 64) (a : Fin q → Fin m) (d : DrawP U q)
    (i : Fin q) (r : Nat) (hr : r ≤ 14) :
    View.owner U (hist h a d i) r = own (d.1 i) r :=
  face_owner (d.1 i) (spread d.2 i) _ (residue h (a i) (d.1 i).1) r hr

theorem target_owner (h : m * U = 64) (p : Pth U) (x : View.Ranks)
    (r : Nat) (hr : r ≤ 14) :
    View.owner U (View.ofPath p x) r = own p r :=
  face_owner p x _ (small_u h p.1) r hr

theorem live_state (h : m * U = 64) (a : Fin q → Fin m) (d : DrawP U q)
    (p : Pth U) (x : View.Ranks) (r : Nat) (hr : r ≤ 14) :
    live U (View.ofPath p x) (hist h a d) r = Live.state d.1 p r := by
  funext i
  exact congrArg₂ (clsN r) (hist_owner h a d i r hr) (target_owner h p x r hr)

theorem from_hist (h : m * U = 64) (f : (Fin q → Selection) → ℚ) (g : DrawP U q → ℚ)
    (e : ∀ a d, f (hist h a d) = g d) :
    umean (Fin q → Selection) f = umean (DrawP U q) g := by
  let _ : Nonempty (Fin m) := ⟨⟨0, Nat.pos_of_ne_zero fun h0 => by rw [h0] at h; omega⟩⟩
  rw [← umean_equiv (sampleP h q),umean_prod]
  exact (umean_congr fun a => umean_congr (e a)).trans (umean_const (Fin q → Fin m) _)

end
end ShrincsGolfCandidate.CodeW.Paired.Line

-- 2026-12-18, Kasimir. Conditional target mass at every path.
-- Uses paired slots in the middle and the original first and last slots.

namespace ShrincsGolfCandidate.CodeW.Paired.Line
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1500000
attribute [local instance 10] Classical.propDecidable

variable {q U m : ℕ}

def testA (v : Visitors U q) (p : Pth U) (x : Fin q → Fin 512) (t : Fin 512) :=
  Live.accepts U (lane p) 0 (Live.state v p 0)
    (draw0 ((takePath U p).2.1,fun i => ((takePath U (v i)).2.1,x i))) (0,t)

def testB (v : Visitors U q) (p : Pth U) (x : Fin q → Fin 512) (t : Fin 512) :=
  Live.accepts U (lane p) 1 (Live.state v p 1)
    (draw1 ((takePath U p).2.2.1,fun i => ((takePath U (v i)).2.2.1,x i))) (0,t)

def testM (v : Visitors U q) (p : Pth U) (j : Fin 6) (x : Fin q → Target) (t : Target) :=
  let l := fun a => (takePath U a).2.2.2 j
  let z : Seen (Fin q) := (l p,fun i => ((x i).1,((l (v i)).1,(x i).2.1),((l (v i)).2,(x i).2.2)))
  paired middle (start j) (Live.state v p (start j)) (joinRank z t)

def testZ (v : Visitors U q) (p : Pth U) (x : Fin q → Stop) (t : Stop) :=
  Live.accepts U (lane p) 14 (Live.state v p 14) (drawLast x) t

theorem sample_test (h : m * U = 64) (hu : Pair54.Lane.Route U)
    (a : Fin q → Fin m) (d : DrawP U q) (p : Pth U) (x : View.Ranks) :
    View.Route.coveredD U (Set.range (hist h a d)) (View.ofPath p x) ↔
      testA d.1 p d.2.1 x.1 ∧ testB d.1 p d.2.2.1 x.2.1 ∧
      (∀ j, testM d.1 p j (d.2.2.2.1 j) (x.2.2.1 j)) ∧ testZ d.1 p d.2.2.2.2 x.2.2.2 := by
  let t := View.ofPath p x
  let H := hist h a d
  rw [stages, test0 H t U (lane p), test1 H t U, test14 H t U (lane p)]
  rw [live_state h a d p x 0 (by decide), live_state h a d p x 1 (by decide),
      live_state h a d p x 14 (by decide),target_owner h p x 0 (by decide)]
  refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr (forall_congr' fun j => ?_) Iff.rfl))
  rw [← one_pair H t hu j,live_state h a d p x (start j) (by unfold start; omega)]
  rfl

theorem mass_pi (P : Fin 6 → Target → Prop) :
    mass (fun a : Fin 6 → Target => ∀ j, P j (a j)) = ∏ j, mass (P j) := by
  unfold mass
  rw [← pi_mean (A := fun _ : Fin 6 => Target) (fun j t => if P j t then (1:ℚ) else 0)]
  apply umean_congr
  intro a
  rw [prod_ite_zero,prod_const_one]
  simp

def Xp (v : Visitors U q) (p : Pth U) (w : TapeP q) : ℚ :=
  mass (testA v p w.1) * (mass (testB v p w.2.1) *
    ((∏ j, mass (testM v p j (w.2.2.1 j))) * mass (testZ v p w.2.2.2)))

theorem path_p [NeZero U] (h : m * U = 64) (hu : Pair54.Lane.Route U)
    (a : Fin q → Fin m) (d : DrawP U q) (p : Pth U) :
    View.Route.pathCov U (Set.range (hist h a d)) p = Xp d.1 p d.2 := by
  refine (mass_congr (sample_test h hu a d p)).trans ?_
  let A := testA d.1 p d.2.1
  let B := testB d.1 p d.2.2.1
  let M := fun j => testM d.1 p j (d.2.2.2.1 j)
  let Z := testZ d.1 p d.2.2.2.2
  let C := fun a : Fin 6 → Target => ∀ j, M j (a j)
  let D := fun z : (Fin 6 → Target) × Stop => C z.1 ∧ Z z.2
  refine (mass_and A (fun x : Fin 512 × (Fin 6 → Target) × Stop => B x.1 ∧ D x.2)).trans ?_
  exact congrArg (mass A * ·) ((mass_and B D).trans
    (congrArg (mass B * ·) ((mass_and C Z).trans (congrArg (· * mass Z) (mass_pi M)))))

end
end ShrincsGolfCandidate.CodeW.Paired.Line

-- 2026-12-18, Kasimir. Exact shared-visitor cross-path decomposition.
-- Adapted from Moments10 and CodeWPathFracAll by PiHiker and
-- matejbester (#974). The middle factors each span two rounds.

namespace ShrincsGolfCandidate.CodeW.Paired.Line
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1500000
attribute [local instance 10] Classical.propDecidable

variable {q U : ℕ}

def joinPrice {A : Type} [Fintype A] (f g : A → ℚ) := umean A fun a => f a * g a

theorem join_prod {A B : Type} [Fintype A] [Fintype B] (f g : A → ℚ) (u v : B → ℚ) :
    joinPrice (fun x : A × B => f x.1 * u x.2) (fun x => g x.1 * v x.2) =
    joinPrice f g * joinPrice u v := by
  unfold joinPrice
  rw [← umean_prod_mul]
  exact umean_congr fun _ => mul_mul_mul_comm _ _ _ _

theorem join_pi {A : Type} [Fintype A] (f g : Fin 6 → A → ℚ) :
    joinPrice (fun x : Fin 6 → A => ∏ j, f j (x j)) (fun x => ∏ j, g j (x j)) =
      ∏ j, joinPrice (f j) (g j) := by
  refine Eq.trans ?_ (pi_mean (A := fun _ : Fin 6 => A) (fun j b => f j b * g j b))
  exact umean_congr fun _ => by rw [prod_mul_distrib]

def ax (v : Visitors U q) (p : Pth U) (x : Fin q → Fin 512) := mass (testA v p x)
def bx (v : Visitors U q) (p : Pth U) (x : Fin q → Fin 512) := mass (testB v p x)
def mx (v : Visitors U q) (p : Pth U) (j : Fin 6) (x : Fin q → Target) := mass (testM v p j x)
def zx (v : Visitors U q) (p : Pth U) (x : Fin q → Stop) := mass (testZ v p x)

def price (v : Visitors U q) (p z : Pth U) : ℚ :=
  joinPrice (ax v p) (ax v z) * (joinPrice (bx v p) (bx v z) *
    ((∏ j, joinPrice (mx v p j) (mx v z j)) * joinPrice (zx v p) (zx v z)))

theorem price_eq (v : Visitors U q) (p z : Pth U) :
    joinPrice (Xp v p) (Xp v z) = price v p z := by
  let M := fun (t : Pth U) (y : Fin 6 → Fin q → Target) => ∏ j, mx v t j (y j)
  let C := fun (t : Pth U) (y : (Fin 6 → Fin q → Target) × (Fin q → Stop)) =>
    M t y.1 * zx v t y.2
  let D := fun (t : Pth U) (y : (Fin q → Fin 512) × (Fin 6 → Fin q → Target) × (Fin q → Stop)) =>
    bx v t y.1 * C t y.2
  refine (join_prod (ax v p) (ax v z) (D p) (D z)).trans ?_
  refine congrArg (joinPrice (ax v p) (ax v z) * ·) ?_
  refine (join_prod (bx v p) (bx v z) (C p) (C z)).trans ?_
  refine congrArg (joinPrice (bx v p) (bx v z) * ·) ?_
  refine (join_prod (M p) (M z) (zx v p) (zx v z)).trans ?_
  exact congrArg (· * joinPrice (zx v p) (zx v z)) (join_pi (mx v p) (mx v z))

def products (U q : ℕ) :=
  umean (Visitors U q) fun v => umean (Pth U) fun p =>
    ∑ z : Pth U, if z = p then 0 else price v p z

theorem from_draw (U q : ℕ) :
    umean (DrawP U q) (fun d => umean (Pth U) fun p =>
      ∑ z : Pth U, if z = p then 0 else Xp d.1 p d.2 * Xp d.1 z d.2) = products U q := by
  rw [umean_prod]
  apply umean_congr
  intro v
  rw [commute]
  apply umean_congr
  intro p
  rw [umean_sum univ (fun z w => if z = p then 0 else Xp v p w * Xp v z w)]
  apply sum_congr rfl
  intro z _
  by_cases e : z = p
  · simp [e,umean]
  · simp only [if_neg e]
    exact price_eq v p z

theorem pair_identity [NeZero U] (hu : Pair54.Lane.Route U) (q : ℕ) :
    View.avgSig q (fun S => umean (Pth U) fun p =>
      ∑ z : Pth U, if z = p then 0 else View.Route.pathCov U S p * View.Route.pathCov U S z) =
    products U q := by
  have h : 64 / U * U = 64 := by rcases hu with rfl | rfl | rfl <;> decide
  refine Eq.trans ?_ (from_draw U q)
  unfold View.avgSig
  apply from_hist h
  intro a d
  simp only [path_p h hu]

theorem pairTransport17 [NeZero U] (hu : Pair54.Lane.Route U) {B : ℚ}
    (h : products U q ≤ B) : View.Route.PairLe U q B := by
  rw [View.Route.PairLe,pair_identity hu]
  exact h

end
end ShrincsGolfCandidate.CodeW.Paired.Line
