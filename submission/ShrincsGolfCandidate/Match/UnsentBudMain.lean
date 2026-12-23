-- Modified 2026-12-18 by Kasimir. Check the stopped-list prices on the paired searches.
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3.
import ShrincsGolfCandidate.Match.UnsentHtChecks
set_option debug.skipKernelTC true

/-! Each child uses a column up to its last early demand and checked
affine lines thereafter. A modulus-one join needs neither certificate. -/
namespace Next60.Cost.Fraction.Stopped
open ShrincsGolfCandidate.Match (Shp bins)
open ShrincsGolfCandidate.Match.Pair (Column)
open ShrincsGolfCandidate.Match.Cost
open ShrincsGolfCandidate.S2769 (MERKLE_RADIX)
open ShrincsGolfCandidate.S2769.BudU (zr zr_one)
open ShrincsGolfCandidate.S2769.Signer (zS_rate)
noncomputable section
set_option maxRecDepth 100000
set_option Elab.async false
set_option maxHeartbeats 3000000

structure Input where
  shape : Shp
  table : List ℕ

def Input.gridAt (l r : Input) := grid Nat.mul rate l.shape.cap l.table r.table

def Input.join (l r : Input) (n : ℕ) (e : Envelope) : Input :=
  ⟨.join e.b n l.shape r.shape, row e.eval n⟩

def Input.all (l : Input) (n : ℕ) : Input :=
  ⟨double 1 n l.shape, zeroRow rate l.shape.cap n l.table l.table⟩

/-- Each column is independent, including the empty column at 320. -/
def Prefix (g : Pl) (e : Envelope) : Prop :=
  ∀ i, 1 ≤ i → i ≤ e.k → ∃ xs, Column (bins e.b) i 2 xs ∧
    cdfM (bins e.b) g i xs ≤ e.head i

structure Check (l r : Input) (n : ℕ) (e : Envelope) : Prop where
  early : Prefix (l.gridAt r) e
  late : e.k < n → e.tree.validM e.b (l.gridAt r) = true

structure Good (l : Input) : Prop where
  tb : Tb l.table
  len : l.shape.cap < l.table.length

structure H (l : Input) : Prop extends Good l where
  bd : HTBound zr l.shape l.table

structure F (l : Input) (k : ℕ) : Prop extends Good l where
  bd : FBound zr l.shape k l.table

variable {l r : Input} {e : Envelope} {n k : ℕ}

theorem Check.bounds (ok : Check l r n e) (a : Good l) (d : Good r)
    (hc : 0 < l.shape.cap) (he : l.shape.cap = r.shape.cap) :
    Bounds e.b l.shape.cap n zr l.table r.table (row e.eval n) := by
  have hd : l.shape.cap < r.table.length := he.trans_lt d.len
  have hm := cost_mono zr_one a.tb.1 d.tb.1 a.len hd
  have hg := grid_ok Nat.mul (zero_le_one.trans zr_one) zS_rate.1 hc a.len hd
  refine of_bound a.tb d.tb ?_
  intro T ht hn
  unfold Envelope.eval curveM
  cases h : Nat.ble T e.k
  · have hk : e.k < T := Nat.lt_of_not_ge fun le => by rw [Nat.ble_eq_true_of_le le] at h; contradiction
    exact e.tree.sound (by omega) hm hg ht (ok.late (hk.trans_le hn))
  · obtain ⟨xs,hx,hu⟩ := ok.early T ht (Nat.le_of_ble_eq_true h)
    exact (cdfM_ok (b:=e.b) (by omega) hm hg ht hx).trans
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr hu) S_pos.le)

theorem Check.of_prefix (h : Prefix (l.gridAt r) e) (hk : n ≤ e.k) : Check l r n e :=
  ⟨h,fun hn => False.elim ((not_lt.mpr hk) hn)⟩

theorem H.tip (m : ℕ) (hm : m ≤ 512) : H ⟨.tip m,t0⟩ := by
  refine ⟨⟨t0_tb, ?_⟩, ht_tip _ m hm⟩
  change m < t0.length
  rw [t0, List.length_replicate]
  exact Nat.lt_succ_of_le hm

theorem H.all (a : H l) (n : ℕ) (hc : 0 < l.shape.cap) : H (l.all n) := by
  have h := zeroRow_ok (n:=n) zr_one zS_rate.1 a.tb a.tb hc a.len a.len
  exact ⟨⟨h.1,h.2.1⟩, h.join zr_one a.tb a.tb a.len a.len rfl rfl
    (by decide) (one_dvd _) a.bd a.bd⟩

theorem H.join (a : H l) (d : H r) (ok : Check l r n e)
    (hc : 0 < l.shape.cap) (he : l.shape.cap = r.shape.cap)
    (hb : 0 < e.b) (hm : e.b ∣ MERKLE_RADIX) : H (l.join r n e) := by
  have h := ok.bounds a.toGood d.toGood hc he
  exact ⟨⟨h.1,h.2.1⟩, h.join zr_one a.tb d.tb a.len (he.trans_lt d.len)
    rfl he.symm hb hm a.bd d.bd⟩

def owner (u : ℕ) : Input :=
  ⟨ShrincsGolfCandidate.S2769.Signer.shp (ShrincsGolfCandidate.S2769.ownerShape u),ownerRow u⟩

theorem F.owner_ok (u : ℕ) : F (owner u) 3 := by
  obtain ⟨t,h,b⟩ := owner_bd zr_one zS_rate.1 u
  exact ⟨⟨t,h⟩,b⟩

theorem F.join (a : F l (k+3)) (ok : Check l l n e) (hc : 0 < l.shape.cap)
    (hb : 0 < e.b) (hm : e.b ∣ MERKLE_RADIX) : F (l.join l n e) (k+4) := by
  have h := ok.bounds a.toGood a.toGood hc rfl
  have hw : zr ^ ShrincsGolfCandidate.S2769.Scheme.ftsWeight (k+3) = zr := pow_one _
  rw [← hw] at h
  exact ⟨⟨h.1,h.2.1⟩, h.weighted (k:=k+3) zr_one a.tb a.tb a.len a.len rfl rfl hb hm a.bd a.bd⟩

/-! Node numbers follow a postorder walk, sharing identical subtrees.
The prefix fields use units of 2⁻³² above one. The remaining records
encode the 48/49 slope sweep with the clip in UnsentInteger. -/
def v0 : Input := ⟨.tip 8,t0⟩
def v1 : Input := v0.all 63
def v9 : Input := ⟨.tip 3,t0⟩
def v10 : Input := v9.all 9
def v11 : Input := v10.all 81

open ShrincsGolfCandidate.Match.Pair

def columnCost (g : Pl) (e : Envelope) (xs : ℕ → List ℕ) (i : ℕ) :=
  cdfM (bins e.b) g i (xs i)

def Batch (g : Pl) (e : Envelope) (xs : ℕ → List ℕ) (a b : ℕ) :=
  ∀ i, a ≤ i → i < b → columnCost g e xs i ≤ e.head i

variable {g : Pl} {xs : ℕ → List ℕ} {a b c : ℕ}

theorem Batch.chunk (ok : segment (columnCost g e xs) e.head (b-a) a = true) :
    Batch g e xs a b := fun i h u => segment_ok ok i h (by omega)

theorem Batch.combine (l : Batch g e xs a b) (r : Batch g e xs b c) :
    Batch g e xs a c :=
  fun i h u => if q : i < b then l i h q else r i (le_of_not_gt q) u

theorem Batch.prefix (ok : Batch g e xs 1 (e.k+1))
    (col : ∀ i, 0 < i → Column (bins e.b) i 2 (xs i)) : Prefix g e :=
  fun i h u => ⟨xs i, col i h, ok i h (Nat.lt_succ_of_le u)⟩

def col128 (i : ℕ) := Triangle.extra 290 i gf128
def col256 (i : ℕ) := Triangle.extra 173 i gf256

theorem col128_ok (i : ℕ) (h : 0 < i) : Column 128 i 2 (col128 i) :=
  gf128_ok.extra_ok gf128_len h

theorem col256_ok (i : ℕ) (h : 0 < i) : Column 256 i 2 (col256 i) :=
  gf256_ok.extra_ok gf256_len h

/-- No extra column is needed when the legacy and analytic prices suffice. -/
theorem legacy_prefix {g : Pl} {f : Envelope}
    (h : segment (fun T => cdfM (bins f.b) g T []) f.head f.k 1 = true) :
    Prefix g f := by
  intro i hi hu
  exact ⟨[], Column.nil, segment_ok h i hi (by omega)⟩

namespace Bundle

/-- A block records the smallest pair count, largest price and the sum of
loss bounds at the clip. When even this corner clears the clip the bill
needs only one multiplication. Otherwise evaluate its individual points. -/
structure Span where
  low : ℕ
  high : ℕ
  mass : ℕ
  base : ℕ
  exactCost : ℕ → ℕ → ℕ → ℕ
  rest : ℕ → ℕ → ℕ → ℕ

def highLoss (c n : ℕ) :=
  fn (loss c n (clip c)) fun a => fn (loss c n (Nat.succ (clip c))) fun b =>
    cond (Nat.ble a b) b a

def term (c n p g h m u : ℕ) :=
  fn (Nat.add h (Nat.mul m p)) fun a =>
    cond (Nat.ble g a) (Nat.mul S (bill c n u (Nat.sub a g))) (Nat.mul S S)

def Span.cost (b : Span) (c h m u : ℕ) :=
  Nat.add (cond (Nat.ble (Nat.add b.high (Nat.mul (clip c) u)) (Nat.add h (Nat.mul m b.low)))
    (Nat.add b.base (Nat.mul b.mass u)) (b.exactCost h m u)) (b.rest h m u)

def empty : Span := ⟨0, 0, 0, 0, fun _ _ _ => 0, fun _ _ _ => 0⟩

def push (c n p g : ℕ) (b : Span) : Span :=
  fn (mn p b.low) fun lo =>
  fn (cond (Nat.ble g b.high) b.high g) fun hi =>
  fn (Nat.add (highLoss c n) b.mass) fun w =>
  fn (Nat.add S b.base) fun z =>
    ⟨lo, hi, w, z, fun h m u => Nat.add (term c n p g h m u) (b.exactCost h m u), b.rest⟩

def splitAt (c n p g : ℕ) (b : Span) : Span :=
  fn (highLoss c n) fun w => ⟨p, g, w, S, term c n p g, b.cost c⟩

def blocks (c : ℕ) (l : Pl) : ℕ → Span :=
  Pl.rec (motive := fun _ => ℕ → Span) (fun _ => empty)
    (fun p g _ ih t => fn (Nat.succ t) fun s => fn (Nat.div s 2) fun n =>
      cond (Nat.beq (Nat.mod s 12) 0) (splitAt c n p g (ih s)) (push c n p g (ih s))) l

def test (c : ℕ) (b : Span) : Hull → Bool
  | .ray h m v => Nat.blt 0 m && Nat.blt v S &&
    fn h fun h => fn m fun m => fn (Nat.mul m c) fun u =>
    Nat.ble (b.cost c h m u) (Nat.mul S v)
  | .fork _ l r => test c b l && test c b r

def valid (m : ℕ) (l : Pl) (r : Hull) := fn (bins m) fun c => test c (blocks c (start l) 0) r


private theorem add_eq (x y : ℕ) : Nat.add x y = x + y := rfl
private theorem mul_eq (x y : ℕ) : Nat.mul x y = x * y := rfl
private theorem sub_eq (x y : ℕ) : Nat.sub x y = x - y := rfl
private theorem div_eq (x y : ℕ) : Nat.div x y = x / y := rfl
private theorem mod_eq (x y : ℕ) : Nat.mod x y = x % y := rfl
private theorem ble_false (x y : ℕ) : Nat.ble x y = false ↔ ¬x ≤ y := by rw [Bool.eq_false_iff, ne_eq, Nat.ble_eq]

variable {c n p g h m u t v D : ℕ} {b : Span}

private theorem far (hu : 0 < u) (hp : g + clip c * u ≤ h + m*p) :
    term c n p g h m u ≤ S + highLoss c n * u := by
  have hg : g ≤ h + m*p := by omega
  have hk : clip c ≤ (h + m*p - g) / u := (Nat.le_div_iff_mul_le hu).mpr (by omega)
  let r := (h + m*p - g) % u
  have hr : r ≤ u := (Nat.mod_lt _ hu).le
  have ha : loss c n (clip c) ≤ highLoss c n ∧ loss c n (clip c + 1) ≤ highLoss c n := by
    unfold highLoss
    simp only [fn_eq, Nat.succ_eq_add_one]
    cases e : Nat.ble (loss c n (clip c)) (loss c n (clip c + 1)) <;>
      simp only [cond_true, cond_false] <;> simp only [ble_false, Nat.ble_eq] at e <;> omega
  have dd : mn (clip c) ((h + m*p - g) / u) = clip c := by
    rw [mn, Nat.ble_eq_true_of_le hk, cond_true]
  unfold term
  rw [fn_eq, add_eq, mul_eq, Nat.ble_eq_true_of_le hg, cond_true]
  change S * bill c n u (h + m*p - g) ≤ _
  unfold bill
  simp only [fn_eq, div_eq, mod_eq, dd, add_eq, mul_eq, sub_eq]
  rw [Nat.mul_succ, Nat.add_comm _ S]
  refine Nat.add_le_add_left (le_trans (Nat.mul_div_le _ _) ?_) _
  have bound := Nat.add_le_add (Nat.mul_le_mul_left (u-r) ha.1) (Nat.mul_le_mul_left r ha.2)
  rw [← Nat.add_mul, Nat.sub_add_cancel hr, Nat.mul_comm u] at bound
  exact bound

private def Covers (c h m u D : ℕ) (b : Span) :=
  D ≤ b.exactCost h m u + b.rest h m u ∧
  (b.high + clip c * u ≤ h + m*b.low → D ≤ b.base + b.mass*u + b.rest h m u)

private theorem Covers.le (a : Covers c h m u D b) : D ≤ b.cost c h m u := by
  unfold Span.cost
  cases e : Nat.ble (b.high + clip c * u) (h + m*b.low)
  · exact a.1
  · exact a.2 (Nat.le_of_ble_eq_true e)

private theorem Covers.push (a : Covers c h m u D b) (hu : 0 < u) :
    Covers c h m u (term c n p g h m u + D) (push c n p g b) := by
  have lo : mn p b.low ≤ p ∧ mn p b.low ≤ b.low := by
    unfold mn
    cases e : Nat.ble p b.low <;> simp only [cond_true, cond_false] <;>
      simp only [ble_false, Nat.ble_eq] at e <;> omega
  have hi : g ≤ (bif Nat.ble g b.high then b.high else g) ∧
      b.high ≤ (bif Nat.ble g b.high then b.high else g) := by
    cases e : Nat.ble g b.high <;> simp only [cond_true, cond_false] <;>
      simp only [ble_false, Nat.ble_eq] at e <;> omega
  unfold Covers Bundle.push
  simp only [fn_eq, add_eq]
  constructor
  · rw [Nat.add_assoc]
    exact Nat.add_le_add_left a.1 _
  · intro hp
    have e := Nat.mul_le_mul_left m lo.1
    have f := Nat.mul_le_mul_left m lo.2
    have r := far (n:=n) (c:=c) (g:=g) (h:=h) (m:=m) (p:=p) hu (by omega)
    have s := a.2 (by omega)
    rw [Nat.add_mul]
    omega

private def total (c h m u : ℕ) : Pl → ℕ → ℕ
  | .nil, _ => 0
  | .cons p g l, t => term c ((t+1)/2) p g h m u + total c h m u l (t+1)

private theorem cover (l : Pl) (hu : 0 < u) :
    Covers c h m u (total c h m u l t) (blocks c l t) := by
  induction l generalizing t with
  | nil => exact ⟨le_rfl, fun _ => Nat.zero_le _⟩
  | cons p g l ih =>
    rw [total]
    change Covers _ _ _ _ _ (cond (Nat.beq ((t+1)%12) 0)
      (splitAt c ((t+1)/2) p g (blocks c l (t+1))) (push c ((t+1)/2) p g (blocks c l (t+1))))
    cases Nat.beq ((t+1)%12) 0
    · exact (ih (t:=t+1)).push hu
    · exact ⟨Nat.add_le_add_left (ih (t:=t+1)).le _, fun hp => Nat.add_le_add (far hu hp) (ih (t:=t+1)).le⟩

private theorem total_ok (l : Pl) (hv : v < S) (ok : total c h m u l t ≤ S*v) :
    scan c h m u l t v = true := by
  induction l generalizing t v with
  | nil => rfl
  | cons p g l ih =>
    rw [total, term, fn_eq, add_eq, mul_eq] at ok
    simp only [mul_eq, sub_eq] at ok
    have hg : g ≤ h + m*p := by
      by_contra ng
      have e : Nat.ble g (h + m*p) = false := Bool.eq_false_iff.mpr (mt Nat.le_of_ble_eq_true ng)
      rw [e, cond_false] at ok
      have := Nat.mul_lt_mul_of_pos_left hv (by decide : 0 < S)
      omega
    rw [Nat.ble_eq_true_of_le hg, cond_true] at ok
    let x := bill c ((t+1)/2) u (h + m*p - g)
    have hx : x ≤ v := Nat.le_of_mul_le_mul_left (le_trans (Nat.le_add_right _ _) ok) (by decide : 0 < S)
    have r := ih (t:=t+1) (v:=v-x) (by omega) (by rw [Nat.mul_sub]; unfold x; omega)
    change (Nat.ble g (h + m*p) && (Nat.ble x v && scan c h m u l (t+1) (v-x))) = true
    rw [Nat.ble_eq_true_of_le hg, Nat.ble_eq_true_of_le hx, r]
    rfl

theorem sound {l : Pl} {r : Hull} (ok : valid m l r = true) : r.validM m l = true := by
  unfold valid at ok
  rw [fn_eq] at ok
  induction r with
  | fork i a b x y =>
    rw [test, Bool.and_eq_true] at ok
    exact Bool.and_eq_true_iff.mpr ⟨x ok.1,y ok.2⟩
  | ray a d w =>
    rw [test] at ok
    simp only [fn_eq, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at ok
    have hu := Nat.mul_pos ok.1.1 (bins_pos m)
    have bound := (cover (c:=bins m) (t:=0) (h:=a) (m:=d) (start l) hu).le.trans ok.2
    exact Bool.and_eq_true_iff.mpr ⟨Nat.blt_eq.mpr ok.1.1, total_ok _ ok.1.2 bound⟩

end Bundle

/-! Each packed row contains 33-bit probabilities. Split the demands into
four residue classes so that each product and running bill has 132 bits.
The mask selects one class. The next bit of each field records whether
the new probability is below the current minimum. -/
namespace Quick

def B : ℕ := 2^132
def R : ℕ := 2^33
def digit (x i : ℕ) := x / B^i % B
def copies (b : ℕ) := Nat.rec (motive := fun _ => ℕ) 0 (fun _ x => Nat.add 1 (Nat.mul b x))
def rep := copies B
def mask (n : ℕ) := rep n * 8589934591
def guard (n : ℕ) := rep n * 8589934592
def delta (n q x : ℕ) :=
  fn (Nat.sub (Nat.add (guard n) q) x) fun z =>
    Nat.land z (Nat.mul 8589934591 (Nat.land (rep n) (Nat.shiftRight z 33)))

private theorem pos : 0 < B := by decide
private theorem d0 (x : ℕ) : digit x 0 = x % B := by simp [digit]
private theorem ds (x i : ℕ) : digit x (i+1) = digit (x/B) i := by
  rw [digit, digit, Nat.pow_succ', Nat.div_div_eq_div_mul]

private theorem dmul {x y : ℕ} (h : ∀ i, digit x i * y < B) (i : ℕ) :
    digit (x*y) i = digit x i * y := by
  induction i generalizing x with
  | zero =>
    have e := h 0
    rw [d0] at e
    rw [d0, d0, ← Nat.mod_mul_mod, Nat.mod_eq_of_lt e]
  | succ i ih =>
    have e := h 0
    rw [d0] at e
    have d : x*y/B = x/B*y := by
      conv => lhs; rw [← Nat.mod_add_div x B, Nat.add_mul, Nat.mul_assoc B]
      rw [Nat.add_mul_div_left _ _ pos, Nat.div_eq_of_lt e, zero_add]
    rw [ds, ds, d, ih (fun j => by simpa only [ds] using h (j+1))]

private theorem dadd {x y : ℕ} (h : ∀ i, digit x i + digit y i < B) (i : ℕ) :
    digit (x+y) i = digit x i + digit y i := by
  induction i generalizing x y with
  | zero =>
    have e := h 0
    rw [d0, d0] at e
    rw [d0, d0, d0, Nat.add_mod, Nat.mod_eq_of_lt e]
  | succ i ih =>
    have e := h 0
    rw [d0, d0] at e
    have d : (x+y)/B = x/B+y/B := by
      have f : x+y = x%B+y%B+B*(x/B+y/B) := by
        rw [Nat.mul_add]; have := Nat.mod_add_div x B; have := Nat.mod_add_div y B; omega
      rw [f, Nat.add_mul_div_left _ _ pos, Nat.div_eq_of_lt e, zero_add]
    rw [ds, ds, ds, d, ih (fun j => by simpa only [ds] using h (j+1))]

private theorem digits_le {x y : ℕ} (h : ∀ i, digit x i ≤ digit y i) : x ≤ y := by
  induction x using Nat.strong_induction_on generalizing y with
  | h x ih =>
    by_cases hz : x = 0
    · omega
    have t := ih (x/B) (Nat.div_lt_self (by omega) (by decide)) (y:=y/B)
      (fun j => by simpa only [ds] using h (j+1))
    have l := h 0
    rw [d0,d0] at l
    exact (Nat.mod_add_div x B) ▸ (Nat.mod_add_div y B) ▸ Nat.add_le_add l (Nat.mul_le_mul_left B t)

private theorem dsub {x y : ℕ} (h : ∀ i, digit y i ≤ digit x i) (i : ℕ) :
    digit (x-y) i = digit x i - digit y i := by
  induction i generalizing x y with
  | _ =>
    have e := h 0
    rw [d0,d0] at e
    have a : ∀ j, digit (y/B) j ≤ digit (x/B) j := fun j => by simpa only [ds] using h (j+1)
    have t := digits_le a
    have f : x-y = x%B-y%B+B*(x/B-y/B) := by
      rw [Nat.mul_sub]
      have := Nat.mul_le_mul_left B t
      have := Nat.mod_add_div x B
      have := Nat.mod_add_div y B
      omega
    have bound : x%B-y%B < B := lt_of_le_of_lt (Nat.sub_le _ _) (Nat.mod_lt _ pos)
    first
    | rw [d0, d0, d0, f, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt bound]
    | rename_i j ih
      rw [ds, ds, ds, f, Nat.add_mul_div_left _ _ pos, Nat.div_eq_of_lt bound, zero_add, ih a]

private theorem copies_digit {b x : ℕ} (hx : x < b) (n i : ℕ) :
    copies b n * x / b^i % b = if i < n then x else 0 := by
  induction n generalizing i with
  | zero => simp [copies]
  | succ n ih =>
    have eq : copies b (n+1)*x = x + b*(copies b n*x) := by
      change (1 + b*copies b n)*x = _
      rw [Nat.add_mul, one_mul, Nat.mul_assoc]
    rw [eq]
    cases i with
    | zero => simp [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]
    | succ i =>
      rw [Nat.pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by omega),
        Nat.div_eq_of_lt hx, zero_add, ih]
      simp only [Nat.succ_lt_succ_iff]

private theorem drep {x : ℕ} (hx : x < B) (n i : ℕ) :
    digit (rep n*x) i = if i < n then x else 0 := copies_digit hx n i

private theorem dand (x y i : ℕ) : digit (x &&& y) i = digit x i &&& digit y i := by
  unfold digit B
  simp only [← pow_mul, ← Nat.shiftRight_eq_div_pow, Nat.shiftRight_and_distrib, Nat.and_mod_two_pow]

private theorem selected (r d n i : ℕ) :
    digit (mask n &&& (r >>> d)) i = if i < n then (r >>> d) / B^i % R else 0 := by
  rw [dand, mask, drep (by decide), Nat.and_comm]
  split
  · rw [← show 2^33-1 = (8589934591 : ℕ) by decide, Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_mod_of_dvd _ (by decide : R ∣ B)
  · exact Nat.and_zero _

private theorem flag (x n i : ℕ) :
    digit (rep n &&& (x >>> 33)) i = if i < n then digit x i / R % 2 else 0 := by
  rw [dand, ← Nat.mul_one (rep n), drep (by decide), Nat.and_comm]
  split
  · rw [← show 2^1-1 = (1 : ℕ) by decide, Nat.and_two_pow_sub_one_eq_mod]
    change (x >>> 33) / B^i % B % 2 = x / B^i % B / R % 2
    rw [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ B), Nat.shiftRight_eq_div_pow,
      Nat.div_div_eq_div_mul, Nat.mul_comm (2^33), ← Nat.div_div_eq_div_mul]
    have eq : B = R * 2^99 := by decide
    conv => rhs; arg 1; lhs; rhs; rw [eq]
    rw [Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2^99)]
    rfl
  · exact Nat.and_zero _

private theorem cut (x n i : ℕ) :
    digit (x &&& ((R-1) * (rep n &&& (x >>> 33)))) i =
      (if i < n then digit x i &&& ((digit x i / R % 2) * (R-1)) else 0) := by
  rw [dand, Nat.mul_comm, dmul]
  · rw [flag]; split <;> simp
  · intro j
    rw [flag]
    have := Nat.mod_lt (digit x j / R) (by decide : 0 < 2)
    apply lt_of_le_of_lt (Nat.mul_le_mul_right _ (show (if j < n then digit x j / R % 2 else 0) ≤ 1 from by split <;> omega))
    decide

private theorem drop_digit {n q : ℕ} (hq : ∀ i, digit q i ≤ W)
    (r d i : ℕ) :
    digit (delta n q (mask n &&& (r >>> d))) i =
      if i < n then digit q i - (r >>> d) / B^i % R else 0 := by
  let x := mask n &&& (r >>> d)
  let z := guard n + q - x
  have grow (j : ℕ) : digit (guard n) j + digit q j < B := by
    rw [guard, drep (by decide)]
    apply lt_of_le_of_lt (Nat.add_le_add (show (if j < n then 8589934592 else 0) ≤ 8589934592 by split <;> decide) (hq j))
    decide
  have take (j : ℕ) : digit x j ≤ digit (guard n + q) j := by
    rw [dadd grow, guard, drep (by decide), selected]
    have := Nat.mod_lt ((r >>> d) / B^j) (by decide : 0 < R)
    split
    · exact this.le.trans (Nat.le_add_right R _)
    · exact Nat.zero_le _
  rw [delta, fn_eq]
  change digit (z &&& ((R-1) * (rep n &&& (z >>> 33)))) i = _
  rw [cut]
  split
  next hi =>
    have hz : digit z i = R + digit q i - (r >>> d) / B^i % R := by
      rw [dsub take, dadd grow, guard, drep (by decide), selected, if_pos hi, if_pos hi]
      rfl
    rw [hz]
    let y := (r >>> d) / B^i % R
    have hy := Nat.mod_lt ((r >>> d) / B^i) (by decide : 0 < R)
    change (R + digit q i - y) &&& (( (R + digit q i - y) / R % 2) * (R - 1)) = digit q i - y
    have h := hq i
    have hR : digit q i < R := h.trans_lt (by decide)
    by_cases hle : y ≤ digit q i
    · have hlt : digit q i - y < R := (Nat.sub_le _ _).trans_lt hR
      rw [Nat.add_sub_assoc hle, Nat.add_comm R]
      have hdiv : (digit q i - y + R) / R = 1 := by
        rw [Nat.add_div_right _ (by decide : 0 < R), Nat.div_eq_of_lt hlt]
      rw [hdiv, show 1%2 = (1:ℕ) by decide, one_mul]
      change _ &&& (2^33 - 1) = _
      rw [Nat.and_two_pow_sub_one_eq_mod]
      exact (Nat.add_mod_right _ R).trans (Nat.mod_eq_of_lt hlt)
    · have hlt : R + digit q i - y < R := by
        apply (Nat.sub_lt_iff_lt_add (hy.le.trans (Nat.le_add_right R _))).mpr
        exact Nat.add_lt_add_left (Nat.lt_of_not_ge hle) _
      rw [Nat.div_eq_of_lt hlt, Nat.zero_mod, zero_mul, Nat.and_zero, Nat.sub_eq_zero_of_le (Nat.lt_of_not_ge hle).le]
  · rfl

def calcBill (n d last : ℕ) (rows : List ℕ) : Pl → ℕ → ℕ :=
  List.rec (motive := fun _ => Pl → ℕ → ℕ) (fun _ q => Nat.mul q last)
    (fun r _ ih l => Pl.rec (motive := fun _ => ℕ → ℕ) (fun q => Nat.mul q last)
      (fun _ g t _ q => fn (delta n q (Nat.land (mask n) (Nat.shiftRight r d))) fun v =>
       Nat.add (Nat.mul v g) (fn (Nat.sub q v) (ih t))) l) rows

def pay (last : ℕ) : List ℕ → Pl → ℕ → ℕ
  | [], _, q => q * last
  | _::_, .nil, q => q * last
  | x::xs, .cons _ g l, q => (q-x)*g + pay last xs l (q-(q-x))

def rising (last : ℕ) (l : Pl) : ℕ → Bool :=
  Pl.rec (motive := fun _ => ℕ → Bool) (fun g => Nat.ble g last)
    (fun _ g _ ih a => Nat.ble a g && ih g) l

variable {l : Pl} {n i a q d E : ℕ}

private theorem up (hl : rising E l a = true) : a ≤ E := by
  induction l generalizing a with
  | nil => exact Nat.le_of_ble_eq_true hl
  | cons p g l ih =>
    change (Nat.ble a g && rising E l g) = true at hl
    rw [Bool.and_eq_true, Nat.ble_eq] at hl
    exact hl.1.trans (ih hl.2)

private theorem paid (rows : List ℕ) (hl : rising E l a = true)
    (he : W * E < B) (hq : ∀ j, digit q j ≤ W)
    (ho : ∀ j, n ≤ j → digit q j = 0) (d i : ℕ) :
    digit (calcBill n d E rows l q) i ≤ digit q i * E ∧
    (i < n → digit (calcBill n d E rows l q) i =
      pay E (rows.map fun r => (r >>> d) / B^i % R) l (digit q i)) := by
  have sm (j : ℕ) : digit q j * E < B := (Nat.mul_le_mul_right _ (hq j)).trans_lt he
  induction rows generalizing l a q i with
  | nil =>
    change digit (q*E) i ≤ _ ∧ (_ → digit (q*E) i = digit q i * E)
    rw [dmul sm]
    exact ⟨le_rfl,fun _ => rfl⟩
  | cons r rs ih =>
    cases l with
    | nil =>
      change digit (q*E) i ≤ _ ∧ (_ → digit (q*E) i = digit q i * E)
      rw [dmul sm]
      exact ⟨le_rfl,fun _ => rfl⟩
    | cons p g l =>
      change (Nat.ble a g && rising E l g) = true at hl
      have ht := (Bool.and_eq_true_iff.mp hl).2
      have hg := up ht
      let v := delta n q (mask n &&& (r >>> d))
      have hv (j : ℕ) : digit v j ≤ digit q j := by
        rw [drop_digit hq]; split
        · exact Nat.sub_le _ _
        · exact Nat.zero_le _
      have hq' (j : ℕ) : digit (q-v) j ≤ W := by rw [dsub hv]; exact (Nat.sub_le _ _).trans (hq j)
      have ho' (j : ℕ) (hj : n ≤ j) : digit (q-v) j = 0 := by rw [dsub hv, ho j hj, Nat.zero_sub]
      have hp := ih ht hq' ho' (sm:=fun j => (Nat.mul_le_mul_right _ (hq' j)).trans_lt he)
      have hm (j : ℕ) : digit v j * g < B := (Nat.mul_le_mul (hv j) hg).trans_lt (sm j)
      have ha (j : ℕ) :
          digit (v*g) j + digit (calcBill n d E rs l (q-v)) j ≤ digit q j * E := by
        rw [dmul hm]
        refine (Nat.add_le_add (Nat.mul_le_mul_left _ hg) (hp j).1).trans ?_
        rw [dsub hv, ← Nat.add_mul, Nat.add_sub_of_le (hv j)]
      have eq : calcBill n d E (r::rs) (.cons p g l) q =
          fn v (fun z => Nat.add (Nat.mul z g) (fn (Nat.sub q z) (calcBill n d E rs l))) := rfl
      rw [eq, fn_eq, fn_eq]
      change digit (v*g + calcBill n d E rs l (q-v)) i ≤ _ ∧
        (_ → digit (v*g + calcBill n d E rs l (q-v)) i = _)
      rw [dadd (fun j => (ha j).trans_lt (sm j))]
      refine ⟨ha i, fun hi => ?_⟩
      rw [dmul hm, (hp i).2 hi, dsub hv, drop_digit hq, if_pos hi]
      rfl

private theorem stepOne (v g q a : ℕ) (k : ℕ → ℕ → ℕ) :
    one v g q a k = k (min v q) (a + (q - min v q)*g) := by
  unfold one
  rw [fn_eq]
  cases h : Nat.blt v q
  · have le : q ≤ v := le_of_not_gt fun x => by rw [Nat.blt_eq.mpr x] at h; contradiction
    rw [cond_false, min_eq_right le, Nat.sub_self, zero_mul, add_zero]
  · have le := (Nat.blt_eq.mp h).le
    rw [cond_true, min_eq_left le, Nat.mul_comm (q-v)]
    rfl

private theorem leftover (u : ℕ → ℕ) (hl : rising E l a = true) (xs : List ℕ)
    (acc q : ℕ) : runWide u E xs l q acc ≤ acc + q*E := by
  induction l generalizing a xs acc q with
  | nil => cases xs <;> exact le_rfl
  | cons p g l ih =>
    change (Nat.ble a g && rising E l g) = true at hl
    have ht := (Bool.and_eq_true_iff.mp hl).2
    have aux (v : ℕ) (ys : List ℕ) :
        one v g q acc (runWide u E ys l) ≤ acc + q*E := by
      rw [stepOne]
      refine (ih ht ys _ _).trans ?_
      rw [Nat.add_assoc]
      apply Nat.add_le_add_left
      refine (Nat.add_le_add_right (Nat.mul_le_mul_left _ (up ht)) _).trans ?_
      rw [← Nat.add_mul, Nat.sub_add_cancel (min_le_right _ _)]
    cases xs with
    | nil => exact aux (u p) []
    | cons x xs => exact aux (mn (u p) x) xs

private theorem compared (u : ℕ → ℕ) (xs ys : List ℕ) (hl : rising E l a = true)
    (acc y : ℕ) (hy : q ≤ y) :
    runWide u E (tighter xs ys) l q acc + (y-q)*a ≤ acc + pay E xs l y := by
  induction xs generalizing l a ys acc q y with
  | nil =>
    apply le_trans (Nat.add_le_add (leftover u hl _ _ _) (Nat.mul_le_mul_left _ (up hl)))
    rw [Nat.add_assoc, ← Nat.add_mul, Nat.add_sub_of_le hy]
    exact le_rfl
  | cons x xs ih =>
    cases l with
    | nil =>
      apply le_trans (Nat.add_le_add (leftover u hl _ _ _) (Nat.mul_le_mul_left _ (up hl)))
      rw [Nat.add_assoc, ← Nat.add_mul, Nat.add_sub_of_le hy]
      exact le_rfl
    | cons p g l =>
      change (Nat.ble a g && rising E l g) = true at hl
      rw [Bool.and_eq_true, Nat.ble_eq] at hl
      have aux (v : ℕ) (zs : List ℕ) (hv : v ≤ x) :
          one v g q acc (runWide u E (tighter xs zs) l) + (y-q)*a ≤
            acc + pay E (x::xs) (.cons p g l) y := by
        rw [stepOne, pay]
        have hq : min v q ≤ q := min_le_right _ _
        have hr : min v q ≤ y-(y-x) := by have := min_le_left v q; omega
        have r := ih zs hl.2 (acc + (q-min v q)*g) _ hr
        have eq : (q-min v q)*g + (y-q)*g = (y-x)*g + (y-(y-x)-min v q)*g := by
          rw [← Nat.add_mul, ← Nat.add_mul]; congr 1; omega
        have := Nat.mul_le_mul_left (y-q) hl.1
        omega
      have hm (r s : ℕ) : mn r s ≤ s := by
        unfold mn
        cases h : Nat.ble r s
        · exact le_rfl
        · exact Nat.le_of_ble_eq_true h
      cases ys with
      | nil =>
        have e : tighter xs [] = xs := by cases xs <;> rfl
        have z := aux _ [] (hm (u p) x)
        rw [e] at z
        exact z
      | cons z zs =>
        refine aux (mn (u p) (bif Nat.ble x z then x else z)) zs ((hm _ _).trans ?_)
        cases e : Nat.ble x z
        · change z ≤ x
          exact (lt_of_not_ge (fun h => by rw [Nat.ble_eq.mpr h] at e; contradiction)).le
        · exact le_rfl


def read (r t : ℕ) := r / R^(t-1) % R

def Columns (c k : ℕ) (rows : List ℕ) :=
  ∀ t, 1 ≤ t → t ≤ k → Column c t 2 (rows.map fun r => read r t)

def check (e : Envelope) (rs : List ℕ) (g : Pl) :=
  let n := (e.k+3)/4
  let last := lastG g 0
  rising last g 0 && Nat.blt (W*last) B &&
    segment (fun i => fn (33*((i-1)%4)) fun off =>
      digit (calcBill n off last rs g (rep n * W)) ((i-1)/4))
      (fun i => W*e.head i) e.k 1

private theorem read_eq (r t : ℕ) :
    (r >>> (33*((t-1)%4))) / B^((t-1)/4) % R = read r t := by
  rw [Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, B, ← pow_mul, ← pow_add,
    show 33*((t-1)%4) + 132*((t-1)/4) = 33*(t-1) by omega, pow_mul]
  rfl

theorem certify {e : Envelope} {rows : List ℕ} (cols : Columns (bins e.b) e.k rows)
    (ok : check e rows l = true) : Prefix l e := by
  intro t ht hk
  let n := (e.k+3)/4
  let last := lastG l 0
  let xs := rows.map fun r => read r t
  refine ⟨xs, cols t ht hk, ?_⟩
  simp only [check, Bool.and_eq_true, Nat.blt_eq] at ok
  have v := segment_ok ok.2 t ht (by omega)
  rw [fn_eq] at v
  have hi : (t-1)/4 < n := by unfold n; omega
  have hu (j : ℕ) : digit (rep n*W) j ≤ W := by rw [drep (by decide)]; split <;> simp
  have hz (j : ℕ) (hj : n ≤ j) : digit (rep n*W) j = 0 := by
    rw [drep (by decide), if_neg (not_lt.mpr hj)]
  have p := (paid rows ok.1.1 ok.1.2 hu hz (33*((t-1)%4)) _).2 hi
  simp only [read_eq, drep (by decide : W < B), if_pos hi] at p
  rw [p] at v
  have cmp := compared (cheb ((t-1)*bins e.b) (bins e.b-1)) xs (legacy (bins e.b) t)
    ok.1.1 0 W le_rfl
  rw [Nat.mul_zero, add_zero, zero_add] at cmp
  have bound := cmp.trans v
  unfold cdfM
  apply Nat.le_of_lt_succ
  apply (Nat.div_lt_iff_lt_mul (by decide : 0 < W)).mpr
  rw [Nat.succ_mul, Nat.mul_comm (e.head t)]
  have hw : 0 < W := by decide
  omega

variable {c k n m x : ℕ} {rs : List ℕ}

theorem source {K : ℕ} (h : k ≤ K) (col : ∀ i, 0 < i → Column c i 2 (Triangle.extra K i rs)) :
    Columns c k rs.tail := by
  intro t ht hk
  have a := col t ht
  rw [Triangle.extra, Nat.ble_eq_true_of_le (hk.trans h), cond_true] at a
  exact a

/-- Fill the gap to a certified tail point with the trivial probability.
The current minimum continues to apply at every skipped length. -/
def extend (k n x : ℕ) (rs : List ℕ) :=
  rs ++ List.replicate (2*n - 2 - rs.length) (copies R k * W) ++ [copies R k * x]

def Tail (c k n x : ℕ) := ShrincsGolfCandidate.Match.pT (Fin c) n n k ≤ (x : ℝ) / 2^32

theorem witness {T mn zn f e : ℕ} (hk : k = T+1)
    (ok : ShrincsGolfCandidate.Match.Num.scaledCheck c n T mn zn f e = true)
    (hx : 1023 * 2^32 ≤ x * 2^(e+10)) : Tail c k n x := by
  subst k
  refine (ShrincsGolfCandidate.Match.Num.scaledCheck_sound _ _ _ _ _ _ _ ok).trans ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast hx

theorem Columns.extend (a : Columns c k rs) (h : Tail c k n x) (hc : 0 < c) (hx : x < R)
    (hlen : rs.length + 2 ≤ 2*n) : Columns c k (Quick.extend k n x rs) := by
  intro t ht hk
  have eq (y : ℕ) (hy : y < R) : read (copies R k*y) t = y := by
    rw [read, copies_digit hy, if_pos (by omega)]
  simp only [Quick.extend, List.map_append, List.map_replicate, List.map_cons, List.map_nil,
    eq W (by decide), eq x hx]
  apply Column.append
  · apply (a t ht hk).append
    intro i hi
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some,
      List.getElem_replicate]
    let _ : NeZero c := ⟨hc.ne'⟩
    exact le_trans (ShrincsGolfCandidate.Match.pr_le_one _) (by norm_num [W])
  · rw [List.length_append, List.length_map, List.length_replicate,
      show 2 + (rs.length + (2*n-2-rs.length)) = 2*n by omega]
    intro i hi
    simp only [List.length_cons, List.length_nil] at hi
    have : i = 0 := by omega
    subst i
    simp only [List.getD_cons_zero, Nat.add_zero]
    rw [show (2*n+1)/2=n by omega, show 2*n/2=n by omega]
    refine le_trans ?_ h
    exact ShrincsGolfCandidate.Match.pr_mono fun _ H => Nat.lt_of_lt_of_le H hk

end Quick
/-- Each side of a fork must pass the affine bound independently.
Large grids can therefore be checked one half at a time. -/
def first : Hull → Hull
  | .fork _ h _ => h
  | h => h

def second : Hull → Hull
  | .fork _ _ h => h
  | h => h

theorem fork_ok {h : Hull} {m : ℕ} {u : Pl}
    (l : (first h).validM m u = true) (r : (second h).validM m u = true) :
    h.validM m u = true := by
  cases h with
  | ray => exact l
  | fork => exact Bool.and_eq_true_iff.mpr ⟨l,r⟩

def col16 (i : ℕ) := Triangle.extra 228 i gf16
theorem col16_ok (i : ℕ) (h : 0 < i) : Column 16 i 2 (col16 i) :=
  gf16_ok.extra_ok gf16_len h

def col32 (i : ℕ) := Triangle.extra 360 i gf32
theorem col32_ok (i : ℕ) (h : 0 < i) : Column 32 i 2 (col32 i) :=
  gf32_ok.extra_ok gf32_len h

def col54 (i : ℕ) := Triangle.extra 334 i gf54
theorem col54_ok (i : ℕ) (h : 0 < i) : Column 54 i 2 (col54 i) :=
  gf54_ok.extra_ok gf54_len h

def col64 (i : ℕ) := Triangle.extra 336 i gf64
theorem col64_ok (i : ℕ) (h : 0 < i) : Column 64 i 2 (col64 i) :=
  gf64_ok.extra_ok gf64_len h

end
end Next60.Cost.Fraction.Stopped
