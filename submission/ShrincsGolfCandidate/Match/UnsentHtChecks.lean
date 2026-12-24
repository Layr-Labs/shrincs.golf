-- Modified 2026-12-18 by Kasimir. Check the stopped-list prices on the paired searches.
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3.
import ShrincsGolfCandidate.Match.UnsentTab60
set_option debug.skipKernelTC true

/-! Stopped signing prices for the 91-bit survival row. -/
namespace Next60.Cost.Fraction.Stopped
open ShrincsGolfCandidate.Match.Cost
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 1500000
set_option Elab.async false

/-- A table consists of a 32-bit fractional prefix and a balanced tree of
affine bounds. Each 176-bit record stores a cut, excess intercept, slope
and bill. The representation is used for evaluation only. -/
structure Envelope where
  (b k initial rays data : ℕ)

def field (x i w : ℕ) := Nat.mod (Nat.shiftRight x i) (2^w)

def unpack (x depth : ℕ) : ℕ → ℕ → Hull :=
  Nat.rec (motive := fun _ => ℕ → ℕ → Hull)
    (fun i _ => fn (Nat.shiftRight x (176*i)) fun r =>
      .ray (S + field r 14 62) (field r 76 48) (field r 124 52))
    (fun _ ih i n => cond (Nat.ble n 1) (ih i n)
      (fn (n/2) fun j => .fork (field x (176*(i+j-1)) 14)
        (ih i j) (ih (i+j) (n-j)))) depth

def Envelope.head (e : Envelope) (i : ℕ) := S + W * field e.initial (32*(i-1)) 32
def Envelope.tree (e : Envelope) := unpack e.data 8 0 e.rays
def Envelope.eval (e : Envelope) := curveM e.b e.k e.head e.tree

def Rising (e : Envelope) (i j : ℕ) := ∀ t, i ≤ t → t < j → e.eval t ≤ e.eval (t+1)

theorem part {e : Envelope} {i j : ℕ}
    (h : segment e.eval (later e.eval) (j-i) i = true) : Rising e i j :=
  fun t a b => segment_ok h t a (by omega)

theorem splice {e : Envelope} {i j k : ℕ} (a : Rising e i j) (b : Rising e j k) : Rising e i k :=
  fun t h g => if u : t < j then a t h u else b t (le_of_not_gt u) g

theorem Envelope.major {e : Envelope} {n : ℕ} (a : S ≤ e.eval 1) (h : Rising e 1 n) :
    Major n (row e.eval n) e.eval := major_row a h

variable {l E R s k q a q' a' : ℕ} {p : ℕ → ℕ}

theorem extend (rest : Paid l E p R (s+k) q' a') (hs : 2 ≤ s) (hk : s+k ≤ E+1)
    (ok : priceBlock (survU l) (dense p k s) s q a = (q', a')) : Paid l E p R s q a :=
  Paid.step hs hk ok rest

open ShrincsGolfCandidate.Match (Shp)
open ShrincsGolfCandidate.S2769.BudU (zr)
open ShrincsGolfCandidate.S2769 (MERKLE_RADIX)

/-- A half at the last join below a signing root. Demand zero is handled
by row, while all positive demands use the certified envelope. -/
def HalfHT (x : Shp) (e : Envelope) := HTBound zr x (row e.eval x.cap)
def HalfF (x : Shp) (k : ℕ) (e : Envelope) := FBound zr x k (row e.eval x.cap)

private theorem row_len (e : Envelope) (n : ℕ) : n < (row e.eval n).length := by
  rw [(row_ok _ _).2.1]
  exact Nat.lt_succ_self _

theorem ht_root {i b n C : ℕ} {x y : Shp} {e d : Envelope}
    (hi : i < 3) (eq : tr i = .join b n x y) (hb : b = (expRow (i+1)).b)
    (hp : 0 < b) (hd : b ∣ MERKLE_RADIX) (hc : 0 < C) (he : 2*C < 32767)
    (hx : x.cap = C) (hy : y.cap = C) (ha : Major C (row e.eval C) e.eval)
    (hz : Major C (row d.eval C) d.eval)
    (paid : Paid (i+1) (2*C) (point rate e.eval d.eval) (rootN i) 2 S 0)
    (left : HalfHT x e) (right : HalfHT y d) : HTList i := by
  subst C b
  unfold HalfHT at left right
  rw [hy] at right
  exact ht_paid hi eq hp hd hy.symm (row_ok _ _).1 (row_ok _ _).1
    (row_len _ _) (row_len _ _) left right
    (Paid.root (by omega) hc he (row_ok _ _).1.1 (row_ok _ _).1.1
      (row_len _ _) (row_len _ _) ha hz paid)

theorem f_root {s b n C : ℕ} {x : Shp} {e : Envelope}
    (hs : s < 3) (eq : tr (4+s) = .join b n x x) (hb : b = (expRow 0).b)
    (hp : 0 < b) (hd : b ∣ MERKLE_RADIX) (hc : 0 < C) (he : 2*C < 32767)
    (hx : x.cap = C) (ha : Major C (row e.eval C) e.eval)
    (paid : Paid 0 (2*C) (point rate e.eval e.eval) (rootN (4+s)) 2 S 0)
    (left : HalfF x (4+s+2) e) : FPrice s := by
  subst C b
  unfold HalfF at left
  exact f_paid hs eq hp hd rfl (row_ok _ _).1 (row_ok _ _).1
    (row_len _ _) (row_len _ _) left left
    (Paid.root (by decide) hc he (row_ok _ _).1.1 (row_ok _ _).1.1
      (row_len _ _) (row_len _ _) ha ha paid)

/-- A ray is increasing. At a fork only the transition between its
two children remains to be checked, even when cuts are nested. -/
def boundaries (b : ℕ) : Hull → Bool
  | .ray .. => true
  | .fork cut l r => boundaries b l && boundaries b r &&
      Nat.ble (l.atM b cut) (r.atM b (cut+1))

private theorem bleFalse {x y : ℕ} (h : x < y) : Nat.ble y x = false := by
  exact Bool.eq_false_iff.mpr fun e => (not_le_of_gt h) (Nat.le_of_ble_eq_true e)

private theorem boundaries_ok {b : ℕ} (h : Hull) (ok : boundaries b h = true)
    (t : ℕ) : h.atM b t ≤ h.atM b (t+1) := by
  induction h with
  | ray a m v =>
    simp only [Hull.atM, affineM]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _
  | fork c l r hl hr =>
    simp only [boundaries, Bool.and_eq_true, Nat.ble_eq] at ok
    rw [Hull.atM, Hull.atM]
    rcases lt_trichotomy t c with ht | rfl | ht
    · rw [Nat.ble_eq_true_of_le ht.le, Nat.ble_eq_true_of_le ht]
      exact hl ok.1.1
    · rw [Nat.ble_eq_true_of_le le_rfl, bleFalse (Nat.lt_succ_self _)]
      exact ok.2
    · rw [bleFalse ht, bleFalse (by omega : c < t+1)]
      exact hr ok.1.2

theorem Envelope.of_cuts {e : Envelope} {n : ℕ} (a : S ≤ e.eval 1)
    (head : Rising e 1 (e.k+1)) (h : boundaries e.b e.tree = true) :
    Major n (row e.eval n) e.eval := by
  apply Envelope.major a
  intro t ht _
  by_cases hk : t < e.k + 1
  · exact head t ht hk
  unfold Envelope.eval curveM
  rw [bleFalse (by omega : e.k < t),
      bleFalse (by omega : e.k < t+1)]
  exact boundaries_ok _ h t

/-- Normalize the exponent before recursion. Adjacent powers then share
their common high bits, with the original upward rounding at each bit. -/
def sharedPower (x f : ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => S)
    (fun _ ih n => fn (Nat.div n 2) fun k =>
      let r := ih k
      cond (Nat.beq (Nat.mod n 2) 1) (up (up r r) x) (up r r)) f

private theorem sharedPower_eq (x f n : ℕ) : sharedPower x f n = pwU x f n := by
  induction f generalizing n with
  | zero => rfl
  | succ f ih =>
    change (cond _ (up (up (sharedPower x f (n/2)) _) x) _) = _
    rw [ih]
    rfl

def halfPrice (e d : Envelope) (s : ℕ) :=
  up (up (sharedPower rate 15 s) (fn ((s+1)/2) e.eval)) (fn (s/2) d.eval)

private theorem halfPrice_eq (e d : Envelope) : halfPrice e d = point rate e.eval d.eval := by
  funext s
  rw [halfPrice, sharedPower_eq]
  rfl

/-- Expose the fourteen masks to the kernel so that the four
fixed-base products at a half share all the exponent tests. -/
private def masked (mul : ℕ → ℕ → ℕ) (n x a : ℕ) :=
  let a := cond (Nat.beq (Nat.land n (2^0)) (2^0)) (mul a x) a
  let x := mul x x
  let a := cond (Nat.beq (Nat.land n (2^1)) (2^1)) (mul a x) a
  let x := mul x x
  let a := cond (Nat.beq (Nat.land n (2^2)) (2^2)) (mul a x) a
  let x := mul x x
  let a := cond (Nat.beq (Nat.land n (2^3)) (2^3)) (mul a x) a
  let x := mul x x
  let a := cond (Nat.beq (Nat.land n (2^4)) (2^4)) (mul a x) a
  let x := mul x x
  let a := cond (Nat.beq (Nat.land n (2^5)) (2^5)) (mul a x) a
  let x := mul x x
  let a := cond (Nat.beq (Nat.land n (2^6)) (2^6)) (mul a x) a
  let x := mul x x
  let a := cond (Nat.beq (Nat.land n (2^7)) (2^7)) (mul a x) a
  let x := mul x x
  let a := cond (Nat.beq (Nat.land n (2^8)) (2^8)) (mul a x) a
  let x := mul x x
  let a := cond (Nat.beq (Nat.land n (2^9)) (2^9)) (mul a x) a
  let x := mul x x
  let a := cond (Nat.beq (Nat.land n (2^10)) (2^10)) (mul a x) a
  let x := mul x x
  let a := cond (Nat.beq (Nat.land n (2^11)) (2^11)) (mul a x) a
  let x := mul x x
  let a := cond (Nat.beq (Nat.land n (2^12)) (2^12)) (mul a x) a
  let x := mul x x
  let a := cond (Nat.beq (Nat.land n (2^13)) (2^13)) (mul a x) a
  a

private theorem useBit (n i : ℕ) :
    Nat.beq (Nat.land n (2^i)) (2^i) = Nat.beq (Nat.mod (n / 2^i) 2) 1 := by
  apply Bool.eq_iff_iff.mpr
  rw [Nat.beq_eq, Nat.beq_eq]
  change n &&& 2^i = 2^i ↔ n / 2^i % 2 = 1
  have e : n / 2^i % 2 = 1 ↔ n.testBit i = true := by rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_iff]
  rw [e]
  constructor
  · intro h
    simpa [Nat.testBit_and] using congrArg (fun x : ℕ => x.testBit i) h
  · intro h
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_and, Nat.testBit_two_pow]
    by_cases hj : i = j
    · subst j; simp [h]
    · simp [hj]

private theorem masked_eq (mul : ℕ → ℕ → ℕ) (n x a : ℕ) :
    masked mul n x a = roll mul 14 n x a := by
  unfold masked
  simp only [useBit]
  simp only [pow_succ, pow_zero, ← Nat.div_div_eq_div_mul, Nat.div_one]
  rfl

/-- The second-moment bound suffices through the last paid block.
Normalize the two indices so the two visits to each half share powers. -/
def secondBound (l s : ℕ) := fn ((s+1)/2) fun n => fn (s/2) fun m =>
  let t := sharpRow l
  let low := masked dn n (t.a-1) S
  let variance := ceilBy (masked up n t.b S +
    (t.c-1)*masked up n t.h S) t.c - dn low low
  masked up m (masked up n t.a S) S + (m*(m-1)/2) * variance

private theorem secondBound_le (l s : ℕ) : survU l s ≤ secondBound l s := by
  unfold secondBound
  simp only [masked_eq]
  unfold survU mn
  cases h : Nat.ble _ _
  · exact (lt_of_not_ge (fun le => Bool.noConfusion (h.symm.trans (Nat.ble_eq_true_of_le le)))).le
  · exact le_rfl

/-- Price any smaller incoming survival mass at the current point.
This lets a check use only the second moment even though the exact
recursion also takes the minimum with an exponential bound. -/
def Credit (l E : ℕ) (p : ℕ → ℕ) (R s q a : ℕ) : Prop :=
  ∀ u ≤ q, ∀ b ≤ a + p s * (q-u), Paid l E p R s u b

theorem Credit.finish (hm : p s ≤ p E) (h : a + q * p E ≤ R * S) :
    Credit l E p R s q a := by
  intro u hu b hb
  apply Paid.finish
  apply le_trans _ h
  calc b + u * p E ≤ a + p E * (q-u) + u * p E := by gcongr; exact hb.trans (by gcongr)
       _ = a + q * p E := by
         rw [Nat.add_assoc, Nat.mul_comm u, ← Nat.mul_add, Nat.sub_add_cancel hu, Nat.mul_comm]

private theorem creditStep {v : ℕ} (hs : 2 ≤ s) (he : s ≤ E) (hm : p s ≤ p (s+1))
    (hv : v ≤ q) (hl : min (survU l s) q ≤ v)
    (rest : Credit l E p R (s+1) v (a + p s * (q-v))) :
    Credit l E p R s q a := by
  intro u hu b hb
  let w := min (survU l s) u
  have hw : w ≤ v := le_trans (min_le_min_left _ hu) hl
  have wu : w ≤ u := min_le_right _ _
  have cost : b + p s * (u-w) ≤ a + p s * (q-v) + p (s+1) * (v-w) := by
    refine le_trans (Nat.add_le_add_right hb _) ?_
    rw [Nat.add_assoc, ← Nat.mul_add, show q-u+(u-w) = q-v+(v-w) by omega,
      Nat.mul_add, ← Nat.add_assoc]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hm) _
  refine Paid.step (k:=1) hs (by omega) ?_ (rest w hw _ cost)
  change cond (Nat.blt (survU l s) u) (survU l s, b + p s * (u-survU l s)) (u,b) =
    (w, b + p s * (u-w))
  unfold w
  by_cases h : survU l s < u
  · rw [min_eq_left h.le, Nat.blt_eq.mpr h]; rfl
  · rw [min_eq_right (not_lt.mp h), show Nat.blt (survU l s) u = false from
          Bool.eq_false_iff.mpr (fun z => h (Nat.blt_eq.mp z))]
    simp

/-- Split each interval at the cuts it crosses and evaluate each ray over
its contiguous span. The suffix argument avoids repeated appends. -/
private def span (f : ℕ → ℕ) (n : ℕ) : ℕ → List ℕ → List ℕ :=
  Nat.rec (motive := fun _ => ℕ → List ℕ → List ℕ) (fun _ z => z)
    (fun _ ih i z => fn (f i) fun x => x :: fn (Nat.succ i) fun j => ih j z) n

private def branch (cut : ℕ) (l r : ℕ → ℕ → List ℕ → List ℕ) (n i : ℕ) (z : List ℕ) :=
  cond (Nat.ble i cut)
    (cond (Nat.ble (n+i) (cut+1)) (l n i z)
      (fn (cut+1-i) fun j =>
        l j i (fn (cut+1) fun u => r (n-j) u z)))
    (r n i z)

private def stripe (b : ℕ) (h : Hull) :=
  Hull.rec (motive := fun _ => ℕ → ℕ → List ℕ → List ℕ)
    (fun a m v => span (affineM b a m v))
    (fun cut _ _ => branch cut) h

private def rangeValues (e : Envelope) (n i : ℕ) :=
  branch e.k (span e.head) (stripe e.b e.tree) n i []

/-- Alternately advance the two halves, starting on either parity. -/
private def stitch (k : ℕ) : ℕ → List ℕ → List ℕ → List ℕ :=
  Nat.rec (motive := fun _ => ℕ → List ℕ → List ℕ → List ℕ) (fun _ _ _ => [])
    (fun _ ih s a b =>
      fn (up (up (sharedPower rate 15 s) (a.headD 0)) (b.headD 0)) fun x =>
        x :: fn (Nat.succ s) fun t => cond (Nat.beq (Nat.mod s 2) 1)
          (ih t a b.tail) (ih t a.tail b)) k

private def table (e d : Envelope) (k s : ℕ) :=
  stitch k s (rangeValues e (k/2+2) ((s+1)/2)) (rangeValues d (k/2+2) (s/2))

private theorem span_add (g : ℕ → ℕ) (u v i : ℕ) (z : List ℕ) :
    span g (u+v) i z = span g u i (span g v (i+u) z) := by
  induction u generalizing i with
  | zero => rw [Nat.zero_add]; rfl
  | succ u ih =>
    rw [Nat.succ_add]
    change g i :: span g (u+v) (i+1) z = g i :: span g u (i+1) (span g v (i+(u+1)) z)
    rw [ih, show i+1+u = i+(u+1) by omega]

private theorem span_congr {f g : ℕ → ℕ} {n i : ℕ} (z : List ℕ)
    (h : ∀ j, i ≤ j → j < i+n → f j = g j) : span f n i z = span g n i z := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    change f i :: span f n (i+1) z = g i :: span g n (i+1) z
    rw [h i le_rfl (by omega), ih (fun j hj hk => h j (by omega) (by omega))]

private theorem branch_eq (cut : ℕ) (f g : ℕ → ℕ) :
    branch cut (span f) (span g) = span (fun j => cond (Nat.ble j cut) (f j) (g j)) := by
  funext n i z
  unfold branch
  by_cases hi : i ≤ cut
  · rw [Nat.ble_eq_true_of_le hi, cond_true]
    by_cases hn : n+i ≤ cut+1
    · rw [Nat.ble_eq_true_of_le hn, cond_true]
      exact span_congr _ fun j hj hk => by rw [Nat.ble_eq_true_of_le (by omega), cond_true]
    · rw [bleFalse (by omega : cut+1 < n+i), cond_false, fn_eq, fn_eq]
      let u := cut+1-i
      let v := n-u
      have h : n = u+v := by unfold v u; omega
      conv => rhs; rw [h, span_add]
      rw [show i+u = cut+1 by unfold u; omega]
      apply Eq.trans (span_congr (f:=f) (g:=fun j => cond (Nat.ble j cut) (f j) (g j))
        (n:=u) (i:=i) _ (fun j hj hk => by
          rw [Nat.ble_eq_true_of_le (by unfold u at hk; omega), cond_true]))
      congr 1
      exact span_congr _ fun j hj _ => by rw [bleFalse (by omega : cut < j), cond_false]
  · rw [bleFalse (by omega : cut < i), cond_false]
    exact span_congr _ fun j hj _ => by rw [bleFalse (by omega : cut < j), cond_false]

private theorem stripe_eq (b : ℕ) (h : Hull) :
    stripe b h = span (fun j => h.atM b j) := by
  induction h with
  | ray a m v => rfl
  | fork cut l r hl hr =>
    change branch cut (stripe b l) (stripe b r) = _
    rw [hl, hr, branch_eq]
    rfl

private theorem values_eq (e : Envelope) (n i : ℕ) :
    rangeValues e n i = span e.eval n i [] := by
  rw [rangeValues, stripe_eq, branch_eq]
  rfl

private theorem stitch_eq (e d : Envelope) (k s u v : ℕ)
    (hu : (s+k+1)/2 < (s+1)/2 + u) (hv : (s+k)/2 < s/2 + v) :
    stitch k s (span e.eval u ((s+1)/2) []) (span d.eval v (s/2) []) =
      dense (halfPrice e d) k s := by
  induction k generalizing s u v with
  | zero => rfl
  | succ k ih =>
    obtain _ | u := u
    · omega
    obtain _ | v := v
    · omega
    let x := span e.eval u ((s+1)/2+1) []
    let y := span d.eval v (s/2+1) []
    change halfPrice e d s :: cond (Nat.beq (Nat.mod s 2) 1)
      (stitch k (s+1) (e.eval ((s+1)/2) :: x) y)
      (stitch k (s+1) x (d.eval (s/2) :: y)) =
        halfPrice e d s :: dense (halfPrice e d) k (s+1)
    congr 1
    by_cases h : s%2 = 1
    · rw [show Nat.beq (Nat.mod s 2) 1 = true from (iff_of_eq Nat.beq_eq).mpr h, cond_true]
      have a := ih (s+1) (u+1) v (by omega) (by omega)
      rw [show (s+1+1)/2 = (s+1)/2 by omega, show (s+1)/2 = s/2+1 by omega] at a
      rw [show (s+1)/2 = s/2+1 by omega]
      unfold x y
      rw [show (s+1)/2 = s/2+1 by omega]
      exact a
    · rw [show Nat.beq (Nat.mod s 2) 1 = false from
        Bool.eq_false_iff.mpr (fun z => h ((iff_of_eq Nat.beq_eq).mp z)), cond_false]
      have a := ih (s+1) u (v+1) (by omega) (by omega)
      rw [show (s+1+1)/2 = (s+1)/2+1 by omega, show (s+1)/2 = s/2 by omega] at a
      unfold x y
      rw [show (s+1)/2 = s/2 by omega]
      exact a

private theorem table_eq (e d : Envelope) (k s : ℕ) :
    table e d k s = dense (halfPrice e d) k s := by
  rw [table, values_eq, values_eq]
  apply stitch_eq <;> omega

/-- Check consecutive prices as the bill advances, including the
transition across the final block boundary. -/
private def charge (l final : ℕ) (xs : List ℕ) : ℕ → ℕ → ℕ → ℕ → Bool × ℕ × ℕ :=
  List.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ → Bool × ℕ × ℕ)
    (fun _ q a last => (Nat.ble last final,q,a))
    (fun g _ ih s q a last => cond (Nat.ble last g)
      (fn (secondBound l s) fun v => fn (Nat.succ s) fun t =>
       cond (Nat.blt v q) (fn (Nat.add a (Nat.mul g (Nat.sub q v))) fun b => ih t v b g)
          (ih t q a g)) (false,0,0)) xs

private theorem charged {last : ℕ} (rest : Credit l E p R (s+k) q' a') (hs : 2 ≤ s)
    (hk : s+k ≤ E+1)
    (ok : charge l (p (s+k)) (dense p k s) s q a last = (true,q',a')) :
    last ≤ p s ∧ Credit l E p R s q a := by
  induction k generalizing s q a last with
  | zero =>
    change (Nat.ble last (p s),q,a) = (true,q',a') at ok
    simp only [Prod.mk.injEq, Nat.ble_eq] at ok
    obtain ⟨le,rfl,rfl⟩ := ok
    exact ⟨le,rest⟩
  | succ k ih =>
    let v := secondBound l s
    change cond (Nat.ble last (p s))
      (cond (Nat.blt v q)
        (charge l (p (s+(k+1))) (dense p k (s+1)) (s+1) v (a+p s*(q-v)) (p s))
        (charge l (p (s+(k+1))) (dense p k (s+1)) (s+1) q a (p s))) (false,0,0) = _ at ok
    cases hm : Nat.ble last (p s)
    · rw [hm, cond_false] at ok
      cases ok
    rw [hm, cond_true] at ok
    refine ⟨Nat.le_of_ble_eq_true hm, ?_⟩
    rw [show s + (k+1) = s+1+k by omega] at rest ok
    have step := fun (q a : ℕ) => ih (s:=s+1) (q:=q) (a:=a) (last:=p s)
      rest (by omega) (by omega)
    cases h : Nat.blt v q
    · rw [h, cond_false] at ok
      obtain ⟨mono,tail⟩ := step _ _ ok
      exact creditStep hs (by omega) mono le_rfl (min_le_right _ _) (by simpa using tail)
    · rw [h, cond_true] at ok
      obtain ⟨mono,tail⟩ := step _ _ ok
      exact creditStep hs (by omega) mono (Nat.blt_eq.mp h).le
        ((min_le_left _ _).trans (secondBound_le _ _)) tail

def billWindow (l : ℕ) (e d : Envelope) (k s q a : ℕ) :=
  charge l (halfPrice e d (s+k)) (table e d k s) s q a 0

theorem Credit.extend {e d : Envelope} (rest : Credit l E (halfPrice e d) R (s+k) q' a')
    (hs : 2 ≤ s) (hk : s+k ≤ E+1) (ok : billWindow l e d k s q a = (true,q',a')) :
    Credit l E (halfPrice e d) R s q a := by
  rw [billWindow, table_eq] at ok
  exact (charged rest hs hk ok).2

theorem Credit.root {e d : Envelope} (h : Credit l E (halfPrice e d) R 2 S 0) :
    Paid l E (point rate e.eval d.eval) R 2 S 0 := by
  rw [← halfPrice_eq]
  exact h S le_rfl 0 (Nat.zero_le _)

end
end Next60.Cost.Fraction.Stopped
