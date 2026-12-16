-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.Match.UnsentTab60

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

def left0 : Envelope := ⟨512, 72, 0x96fa628096d4912096ae58c09687ae90966088209638db909610a05095e7cf1095be62a0959458409569aee0953e67809512854094e60ca094b90390948b7040945d58e0942ec2f093ffb25093d0290093a026c0936fa8d0933ea9c0930d21b092db06c092a84ce09274e6e09240c640920bdbb091d617a0919f6a109167c300912f123090f5474090ba51b0907e20509040a1109001c1b08fc16eb08f7f92d08f3c17208ef6e3008eafdba08e66e3808e1bda408dce9c108d7f01608d2cde108cd800c08c8032008c2533508bc6bdc08b6480408afe1dd08a932aa08a23291089ad854089318f6088ae743088233240878e8b7086eef07086426080858639e084b6ed2083cf7bf082c890408196b570802671507e5250a07bc0c590772ee2a, 165, 0x128b36e06ea500099d1b7a73359596998f2384b66df010cd9aca38a80009d06162563558978e0b7456066160150f43954245000a04b8bf0e351c9785952aea224a501448d1b44700000a3a27430934e169e92151066637301793be89c671000a70b2bf1a34a70c41a274fe9a23701484072dc885000aa8612316346da0e4ba641d2a107013c5ed73bdfe000ae1387e7c3434e43375881119ff30127988124a41000b1b3f011f33fcef1f883082d1edf0122e3277fe47000b567afbd033c5aa4004d7c16dddd0122f0f4607d8000b92f2e10f338f21a924b66891cdc0140d33afa343000bd0ad45c033593f7d042eabbdbec0153f7c2f04ab000c0fb0e1df33240e8ae5eeeb51b0101a52dd36fb9d000c5004913f32ef78f386cf376da1f01bcfc67e296f000c91af544632bb9649e745e789946017cda56f74ae000cd4b850b332887276415733218720190a758d7a33000d1926d2623255d6b89ddae6457a90156ca71ea62d000d5f024c1a3223f7c5e23fdcbd6df0165bdf264872000da652585b31f29416074f7735628015de73d30cf1000def1eba3331c1e31a3be0b2b55690155e0dc80331000e396f5e153191b7540ef99e3d4bf01840a0fb2cef000e854c5ab6316225b77735a69940c016b1fc60f93d000ed2bdf1f03133268b02e2849d36e01d1b33650907000f21cc91a63104a711403869c92c801a60f47b41a2000f7280d4af30d6cd8b6d80ba0923301d00b5d7468c000fc4e383c830a974b256bf2b9119a0221ec046ecd0001018fd9687307c93b08a9f3f4110c01affc3463c4e00106ed83455305071e8fca7237107e01d8d64522b100010c67cb56d3024a2c5c4db8428ffc0197ac459e87200111ff4a3e02ff984007b01973cf7301a7b9dd1309900117b49bca02fcec19b641d8fa4efa01a11b4c3156b0011d885f08e2fa4918fb67577fce7c0191ec7f48e73001237b365912f7ad02fac0c42b8e0c01c3db959c082001298dc77af2f518ce91b24ddc8d93019b62a4fb1030012fc0bba2e2f28cadfc4eb404cd2a01faa5b4273cb0013614bf8ba2f00661fbb25a904cbd01d3ca7b0737a0013c8a838942ed88fac0745fa18c59025c445f114210014322bb9c22eb106de0de6c054bf4025b74de8054f00149de1f84c2e8a0fb7258ea648b94024968455a79e00150bd6ad792e638a066ab1c4bcb3802843c7d7428000157c15d1172e3d5ec9f43c0894ade0218948cff9470015eeab9ac82e17ce058d04a4c0a860239c82d3a9e3001663a483572df27f21d8cdb8e4a3301fc03c996e180016db0d46142dcdba5196fa0e009df0200e07a2da8b001754f2e2352da942561aec859899301f85d98245010017d1629c412d853c992207cea094501e667b38be9300185069ff832d6193ba18b299b88fd02065f538871b0018d216df812d3e4bbe408942148b301ec934017ffd00195677597f2d1b6a4b79c702e48710227a00c90d360019dd99d6072cf8d7abc51ee28482d02216c870bd60001a678d0a7d2cd6aeb372af00047ed0282557cc8c6f001af45ffab52cb4caece57585f87ae028761b48f105001b8421fa992c93588d96c943dc77202fb85f5935b6001c16e2afd22c7222fb18fedb50738032291fe62562001cacb2137c2c515acbd1e90ab06ff033bdd540f4aa001d45a073e42c30e7ab369d2bcc6c9036abc99c9d51001de1be764f2c10c9db2897530469302ef6220ee86f001e811d18c62bf12ce442d9e298660030bae1a5c763001f23cdb3f52bd1bc0f40db67e862e02bef5a408ca4001fc9e1fd0b2bb2bb9f7d9be1ac5fd02cd2b984e7dd0020736c07a62b93f0aa7fff8fb05d0029b26d3b88220021207e47cf2b7590b22f6eda645a1028c8b6f51ee60021d12b93f92b576d991b128bc857702879cd61c92400228587270f2b399e1a92fedeb454b0276a73ee4c4d00233da4a28a2b1c14ec2c862e5c523029df0fc5592f0023f99810982afed5726b2f15604fa0268baa7fe8e50024b975e6462ae1eed2c504b9f04d502b6b86ff12cf00257d5305bd2ac536683401f6b04af0285d79ef8dd000264544c0872aa8e076b005ddf448b02fa1491a7d5300271160d9e02a8cacf4d4ea771446802d8f9fbc6b8d0027e1bd89152a70e4219ce4055c446034ceccd4e2750028b6717bf12a5537b5be139ef04260385a0af9ec6100298f93d9312a39e124956d0e8040603dba4d6f5cae002a6d3c430d2a1ec08e90bac6183e80464d49eaefd9002b4f82d9c82a03d9701f80e9a03ca0497905cec8d6002c36803e5229e94311cd4225bc3ae052756177a09f002d224d94f429ced6de445e0dec3920490641bfbc8e002e1304880f29b4f3ebe541c24037604b7e3d31e2a7002f08bf4ae5299b1db5e6bed6e435d04484e7b34bc1003003989c752981b1a46e9dd9ec34204502dee478c2003103abca6329685cf6972ded4432b0409a1788123c00320914b3f0294f62099283602031103fc8af6b7a9e003313efcd062936891da07834f02fc03da8de73fe560034245a214c291dfbe702e208f82e403b2f8b3f153300353a71575329059e7ce1311d502cf03b47c78b5db200365653b3d028ed7aa27a2d7cf02b9038567be01b47003778201ce528d590aa863d934c2a603a838dae9b8d00389ff61d8028bdd23c9a5fcfe0291036d7ea54ab290039cdf5e8c828a65a5dcea79a4027f03a89dca914e7003b02405da2288effdad1b3d81426c0376ab55f9bb5003c3cf70a412877f1b738fd3fa425a03bb5e448e26b003d7e3c2fce2860fb9373c5de18248039d2354156d6003ec632c623284a50c1ad8a339c23703e884f54989b004014fe7f9a2833be67f521d22c22703ef31b7fa34b00416ac3ccee281d70d2837202f8217042bcc0d294b10042c7a7e133280745edc68c87542080460bd3b4f98d00442bd0b5e527f14edbf8bceaf01f904b164fcca6df004597650f0527db80a93d8314081ea04e95abb3e5f200470a8c7f5627c5e7890df80dd01dc055d90de608670048856f6ca827b06e6bc57425f41ce05c8e854e4840004a08371441279b24672c9369e81c10654e49c9eddd004b930d8f582785ff582f9963e41b406dd8a479f50c004d261dd7aa27710791dd2b1d101a8079e5d03459e1004ec193cc29275c2b2413d9103019c086f45d9353210050659c35c0274776c3242ec6e019008789a3b0ad6000521264cc3427331c6f6a6bf27818507f2bedc918a30053c81c3b20271f14e3ddade07c17a07f125c0771ee005586f22706270b131cfe69d78416f078abbdd5005100574f17328126f75b89badd4c9c1640776c2e4ddd42005920bd038f26e3b29b7a884b2c15b0720e2ca6d7d6005afc1648f826d04be33cfe55ac150070b76526e9ee005ce156bfd326bcf617ec2c399c14706cb88ea1fe96005ed0b3392826a9dc1512c544d413d069e460b478150060ca619faf2696de0c704602301350685b3c56fd380062ce98fdae268409ac5f661f8812c0651f0c48a9ca0064dd9182f726715d7eaf221340124063c2c335db530066f7848b07265ed4d8e0125b9411b060f60a76217c00691caca342264c74fd7028acbc11305fdf7ff1830f006b4d459154263a3361eaa623bc10c05c585df1e556006d898c59b126281d9443c46a6c10405c54ccc91577006fd1bf463b26161632fe69cc4c0fd05a1bf21b4d060072261ded0726043323ff6b1a840f705caccbce888f007486e9374d25f24e2d0e1f39740f1060955938183d0076f463687425e068609de8c1340ec05e88319ec97d00796ed0254c25ce999df5134e200e705e069278761e007bf6747b6925bcbcaa781875300e3067ccde825e17007e8b96e8a625aaaa9acae6d0ac0df06c0a2869aac200812e7f62d52598a4b9dca0f1400da06a747dc15f730083df775f8f2586acf84631c5ac0d60666f2fac9b4f00869ec9dc382574ba6f1f05d5700d2064118169a3fa00896cc366242562cdb6c8f0122c0cd06442f26929be008c49b222f02550fc08a6415ba00c806d3ac695cadc008f35e5d900253f31d44762aed80c206cfb524af179009231aff830252dbf3b8e6423b40bc069301a2d12d800953d63a2b2251c93363eb595200b606d6677ca367000985955b616250b9185f991c0980af07426b948bc78009b85dcd48c24fad3b4bfd3e9440a808150bf4428b4009ec3516e4f24ea37c317b3d8400a308562e244cf8000a2120dcb4624d9fc122d8de08009d09342c48a065900a5726e14d824c9d293729e12e40980964544f1627c00a8e4d05ff224ba027f2831ec540930a6eb9e376f9700ac6994b74824aa283660d7fce008e0b9ba07e6a9b700b0011d25c5249a6ffe5825cb8808a0d3cd8fca8ba900b3abcdc13a248abf608f98f9fc0860e90e6a2cca7900b76a0cb541247b431332d0ab440820f840b290f35f00bb3c424e5e246bfb87beed97d407e112f3695afba000bf22d90556245ca055660914e807b12a214a2bb52200c31e3d8ac8244d6d91422fcf2407812c58344c01b900c72eded302243ea8fcb9184d8c07412aaeeabf5b4b00cb552e221324300e4155070190071121ffc8fa198d00cf919f181f2421acb203fe8c6406e120224bc8facc00d3e4a7bdf5241348185aa419c806b118badcbd43ee00d84ec091eb240516dca0dad69c0681158b83a1a59000dcd06494f623f6eba8d2df6b9c06510f0defc4ffcd00e16a11581123e8eb234312100406310b848b57f95a00e61c4709e723daf5a720aaec880601065cb337a80500eae78884c723cd23143b41b20c05d101b8af6563c300efcc5b5ce123bf65f651757e8805b0fd9ef1431cc500f4cb47eed123b1c034d67bec940580fa0916d6600100f9e4d96e7623a432159c216ed00560f65142e2a97400ff199df6192396bb8de28d72ec0540f2e2d191927c01046a2695e523895ecdde8dc95c0510ecf65eb68f200109d70763b0237c20ed06db01c804f0eb38d80191be010f60d78b1a236eee19ad41af3804d0e58843abff16011508315e002361dd716684d34404b0e6eab8016ca9011acdb2654b2354ca256d8f20a4049⟩
theorem left0_major : Major 9951 (row left0.eval 9951) left0.eval :=
  Envelope.of_cuts (by decide +kernel) (part (by decide +kernel)) (by decide +kernel)

def point0 := point rate left0.eval left0.eval

private theorem r0_14594 : Credit 1 19902 (halfPrice left0 left0) (rootN 0) 14594 362850088297147 379083060626047393338145031982151720890 :=
  Credit.finish (by decide +kernel) (by decide +kernel)
private theorem r0_14210 : Credit 1 19902 (halfPrice left0 left0) (rootN 0) 14210 636742168888597 379077133624201889270431046849003353891 :=
  Credit.extend (k:=384) r0_14594 (by decide) (by decide) (by decide +kernel)
private theorem r0_13826 : Credit 1 19902 (halfPrice left0 left0) (rootN 0) 13826 1100983062854847 379067103976950986073116805354633900808 :=
  Credit.extend (k:=384) r0_14210 (by decide) (by decide) (by decide +kernel)
private theorem r0_13442 : Credit 1 19902 (halfPrice left0 left0) (rootN 0) 13442 1875556202876459 379050397394531810543146132551856207922 :=
  Credit.extend (k:=384) r0_13826 (by decide) (by decide) (by decide +kernel)
private theorem r0_13058 : Credit 1 19902 (halfPrice left0 left0) (rootN 0) 13058 3147658809353723 379023005232420519192454477644286188316 :=
  Credit.extend (k:=384) r0_13442 (by decide) (by decide) (by decide +kernel)
private theorem r0_12674 : Credit 1 19902 (halfPrice left0 left0) (rootN 0) 12674 5204043432169759 378978799024750607120351689261616326712 :=
  Credit.extend (k:=384) r0_13058 (by decide) (by decide) (by decide +kernel)
private theorem r0_12290 : Credit 1 19902 (halfPrice left0 left0) (rootN 0) 12290 8475853831503410 378908582815098551990924995877624691070 :=
  Credit.extend (k:=384) r0_12674 (by decide) (by decide) (by decide +kernel)
private theorem r0_11906 : Credit 1 19902 (halfPrice left0 left0) (rootN 0) 11906 13599154947100926 378798817581994261332069928987889842929 :=
  Credit.extend (k:=384) r0_12290 (by decide) (by decide) (by decide +kernel)
private theorem r0_11522 : Credit 1 19902 (halfPrice left0 left0) (rootN 0) 11522 21494360264508010 378629952766848810592297973211224106048 :=
  Credit.extend (k:=384) r0_11906 (by decide) (by decide) (by decide +kernel)
private theorem r0_11138 : Credit 1 19902 (halfPrice left0 left0) (rootN 0) 11138 33467271577929898 378374311415776417714891104631513919998 :=
  Credit.extend (k:=384) r0_11522 (by decide) (by decide) (by decide +kernel)
private theorem r0_10754 : Credit 1 19902 (halfPrice left0 left0) (rootN 0) 10754 51333250181392306 377993501418056051451929888532106667033 :=
  Credit.extend (k:=384) r0_11138 (by decide) (by decide) (by decide +kernel)
private theorem r0_10370 : Credit 1 19902 (halfPrice left0 left0) (rootN 0) 10370 77563893753408822 377435372095992982498182574145424275228 :=
  Credit.extend (k:=384) r0_10754 (by decide) (by decide) (by decide +kernel)
private theorem r0_9986 : Credit 1 19902 (halfPrice left0 left0) (rootN 0) 9986 115452322188435187 376630603892670861029723627711969996097 :=
  Credit.extend (k:=384) r0_10370 (by decide) (by decide) (by decide +kernel)
private theorem r0_9602 : Credit 1 19902 (halfPrice left0 left0) (rootN 0) 9602 169288666569198546 375489115542868969356068787281976775523 :=
  Credit.extend (k:=384) r0_9986 (by decide) (by decide) (by decide +kernel)
private theorem r0_9218 : Credit 1 19902 (halfPrice left0 left0) (rootN 0) 9218 244531711783287553 373896587678492788885471919708902790905 :=
  Credit.extend (k:=384) r0_9602 (by decide) (by decide) (by decide +kernel)
private theorem r0_8834 : Credit 1 19902 (halfPrice left0 left0) (rootN 0) 8834 347956180930280605 371711538660886579020114469866264533003 :=
  Credit.extend (k:=384) r0_9218 (by decide) (by decide) (by decide +kernel)
private theorem r0_8450 : Credit 1 19902 (halfPrice left0 left0) (rootN 0) 8450 487748531217805499 368763517312302678626042587915263586951 :=
  Credit.extend (k:=384) r0_8834 (by decide) (by decide) (by decide +kernel)
private theorem r0_8066 : Credit 1 19902 (halfPrice left0 left0) (rootN 0) 8066 673518334468848962 364853100852474169612707646681743981988 :=
  Credit.extend (k:=384) r0_8450 (by decide) (by decide) (by decide +kernel)
private theorem r0_7682 : Credit 1 19902 (halfPrice left0 left0) (rootN 0) 7682 916188648941974279 359754442485873096932629945267487554844 :=
  Credit.extend (k:=384) r0_8066 (by decide) (by decide) (by decide +kernel)
private theorem r0_7298 : Credit 1 19902 (halfPrice left0 left0) (rootN 0) 7298 1227728732085943879 353221113193076140173622065552336828078 :=
  Credit.extend (k:=384) r0_7682 (by decide) (by decide) (by decide +kernel)
private theorem r0_6914 : Credit 1 19902 (halfPrice left0 left0) (rootN 0) 6914 1620697487562273154 344995864879797215377464354881748435466 :=
  Credit.extend (k:=384) r0_7298 (by decide) (by decide) (by decide +kernel)
private theorem r0_6530 : Credit 1 19902 (halfPrice left0 left0) (rootN 0) 6530 2107577353813619696 334824687648332382582051753067304488809 :=
  Credit.extend (k:=384) r0_6914 (by decide) (by decide) (by decide +kernel)
private theorem r0_6146 : Credit 1 19902 (halfPrice left0 left0) (rootN 0) 6146 2699896478164948421 322475157981450093633950100926364628551 :=
  Credit.extend (k:=384) r0_6530 (by decide) (by decide) (by decide +kernel)
private theorem r0_5762 : Credit 1 19902 (halfPrice left0 left0) (rootN 0) 5762 3407161544623965250 307758554582212378113789240202664304558 :=
  Credit.extend (k:=384) r0_6146 (by decide) (by decide) (by decide +kernel)
private theorem r0_5378 : Credit 1 19902 (halfPrice left0 left0) (rootN 0) 5378 4235652884572700994 290554616798539864580911818645183207248 :=
  Credit.extend (k:=384) r0_5762 (by decide) (by decide) (by decide +kernel)
private theorem r0_4994 : Credit 1 19902 (halfPrice left0 left0) (rootN 0) 4994 5187164516388059161 270837182815509315136166180904514692767 :=
  Credit.extend (k:=384) r0_5378 (by decide) (by decide) (by decide +kernel)
private theorem r0_4610 : Credit 1 19902 (halfPrice left0 left0) (rootN 0) 4610 6257800389488023092 248698381854892480670035021745193009197 :=
  Credit.extend (k:=384) r0_4994 (by decide) (by decide) (by decide +kernel)
private theorem r0_4226 : Credit 1 19902 (halfPrice left0 left0) (rootN 0) 4226 7436959440213754136 224368645386330462879689891473885396676 :=
  Credit.extend (k:=384) r0_4610 (by decide) (by decide) (by decide +kernel)
private theorem r0_3842 : Credit 1 19902 (halfPrice left0 left0) (rootN 0) 3842 8706651135676847827 198229636005355042533649302119668837228 :=
  Credit.extend (k:=384) r0_4226 (by decide) (by decide) (by decide +kernel)
private theorem r0_3458 : Credit 1 19902 (halfPrice left0 left0) (rootN 0) 3458 10041275819456425595 170817404974680495819097989258365294486 :=
  Credit.extend (k:=384) r0_3842 (by decide) (by decide) (by decide +kernel)
private theorem r0_3074 : Credit 1 19902 (halfPrice left0 left0) (rootN 0) 3074 11407977958929045382 142813658472180228534093943699439318801 :=
  Credit.extend (k:=384) r0_3458 (by decide) (by decide) (by decide +kernel)
private theorem r0_2690 : Credit 1 19902 (halfPrice left0 left0) (rootN 0) 2690 12767635433671217780 115023952505274231475435957616553150572 :=
  Credit.extend (k:=384) r0_3074 (by decide) (by decide) (by decide +kernel)
private theorem r0_2306 : Credit 1 19902 (halfPrice left0 left0) (rootN 0) 2306 14076487419267238981 88342990316647650269718793778311089699 :=
  Credit.extend (k:=384) r0_2690 (by decide) (by decide) (by decide +kernel)
private theorem r0_1922 : Credit 1 19902 (halfPrice left0 left0) (rootN 0) 1922 15288333324189710572 63708499645529360973638299280397817351 :=
  Credit.extend (k:=384) r0_2306 (by decide) (by decide) (by decide +kernel)
private theorem r0_1538 : Credit 1 19902 (halfPrice left0 left0) (rootN 0) 1538 16357164165306445088 42046680814795214100780465003606110271 :=
  Credit.extend (k:=384) r0_1922 (by decide) (by decide) (by decide +kernel)
private theorem r0_1154 : Credit 1 19902 (halfPrice left0 left0) (rootN 0) 1154 17240025551016978201 24213307662653112865485659293125375979 :=
  Credit.extend (k:=384) r0_1538 (by decide) (by decide) (by decide +kernel)
private theorem r0_770 : Credit 1 19902 (halfPrice left0 left0) (rootN 0) 770 17899867700127037859 10935453785437873981091647791879611102 :=
  Credit.extend (k:=384) r0_1154 (by decide) (by decide) (by decide +kernel)
private theorem r0_386 : Credit 1 19902 (halfPrice left0 left0) (rootN 0) 386 18308120415499888877 2758530964461144472215061616968009105 :=
  Credit.extend (k:=384) r0_770 (by decide) (by decide) (by decide +kernel)
theorem root0 : Paid 1 19902 point0 (rootN 0) 2 18446744073709551616 0 :=
  Credit.root (e:=left0) (d:=left0) (Credit.extend (k:=384) r0_386 (by decide) (by decide) (by decide +kernel))

def left2 : Envelope := ⟨512, 72, 0x95930c00956d74c095477740952108e094fa1f5094d2b0a094aab460948223509458f860942f30909404cb1093d9c8d093ae2cd09381fba093553b109327f15092fa248092cbda10929d15d0926dd9d0923e25c0920df6e091dd47d091ac10e0917a48009147e1909114d03090e105a090ac72c0907707f09040b58090096b708fd119b08f97b0208f5d1e308f2152f08ee43c508ea5c8808e65e3f08e2479a08de172d08d9cb7208d562be08d0db3e08cc32f008c7679e08c276d208bd5dd008b8198a08b2a69108ad010608a7248208a10c02089ab1c108940f12088d1c2e0885cfec087e1f680875fd8c086d5a690864224b085a3c7a084f89340843dec6083704c40828ac0f0818606d08056c6707ee9b8007d19cb807a8e675076083ca, 165, 0x103471882b5300097cee1552355eac4e727737768140106f974448ea0009af88606f3520ce2af45a1a3a720013d1827d080c0009e3308d1c34e379c563825c0e5f6014b24593011c000a17ec3ab834a6d35dcd0f6de24cc01431c26b4b93000a4dc1269c346ae46a39538fc23a20177ce70a86b5000a84b52cc0342fbcb66cd4ef7a26b015e302a96581000abcce485a33f574c0d96f8e46143014f231201ec7000af612948733bbf26f851584320250130eaa5d54df000b30884cf5338368c24b1c91e9ef7012e9ff5d3a1e000b6c35ce90334b738020f1eaade02014dc502ddae0000ba9219833331472523d901d79ce10131ebce7f982000be7524b5f32de1714b911adcdbfc0194f84bea3f9000c26ceacf132a86d749772b3a5b000169fa5814c98000c679da5e1327380941465c379a2801843bfb18ed5000ca9c64401323f41d7e3a1903d94201bf929732850000ced4fbac2320b950ee31a9b118750178e564a043d000d324163fc31d8ccaa08773eed79b016add62c8ce6000d78a2c0bc31a6a1b542e22a616d10163adf93a740000dc07b7a1631751e0300d58d4160f01643d689ca3f000e09d361f7314463dd75fa426554301574abc47486000e54b27402311430abf74e2d0549c018c7d503cf71000ea120d66d30e4bb39885827193da01693b78e638f000eef26dae530b5e1536159d32933b01cc5d2e1578d000f3eccff75308794837bfb771929101ec340c6783f000f901bef733059ea5a7ffad9bd1f602035c5900eb3000fe31c8471302cd0998870abad16201f1865a7ecb2001037d7c73430004f20857433410d101cbf3d8b1d8b00108e56f0b02fd45fb3915f3b4104501a51d8709ac50010e6a36b092fa8ffed516355a8fbc019e56372bc14001140c6d29a2f7e1a5d59a8f74cf3c018e77f916d6d00119ccaf6fe2f53c3023a427638ebb018b1ab3929290011fab9dc242f29e063488d13f8e46019dc5bb11c3800125a9dbb652f007c2447752b20dcf019d812c304120012bc8104a22ed791474138cedcd6101cd61c14a0a30013206e5f662eaf169bf25cdc70cf301ed0cf1c2c4900138670ac0e2e8712941978c30cc8c022fcc83588dc0013ee9304f92e5f7b4531552140c26025c75bd4398d001458e0bfbf2e3859930449a79cbc502980851e61f90014c5656e692e11a4960983ed70b66026f50e6438e80015342ce0b62deb76e0322ff2ecb0b024a33dba259c0015a54325652dc5b7078a970f48ab20226cda7b7a29001618b48b822da062653c19fcc0a5c020ceab2803f600168e8da3c02d7b762626ff91c0a0901f5d0cb3b0d2001706db41d42d56f21a4b2abf509b901e9a9679bbe9001781aa7dde2d32d17570d7cdf896b01e6b7b57dacb0017ff08b5d32d0f14ada5f3ccc092001e400144ab6600187f038ef32cebb9902957c3588d801fcd826a0cab001901a8f7432cc8ba9d7b7cd07489102029b7856ae40019870727152ca61f6a16dfcb1084e02358b50c410b001a0f2ca2912c83d7371d6e4c9880c023e807d4b1d4001a9a283b4a2c61f5aa1cbc42247cd028ddda956271001b280911dc2c405ddbfb6bec6c79002b7d44af9288001bb8de97912c1f2a62d0eafa707540311068279446001c4cb8900f2bfe42ae46eef14471b035b36c87fa4d001ce3a713102bddb7255204b5f46e3034c5f61a1eb6001d7dba8e212bbd96b4c40a49506ad032f81d0575a7001e1b03c66d2b9dd102357c75e867902fc5f7d80f2e001ebb93da902b7e66837e54945464602d8c1ad78ad5001f5f7c44732b5f4ca62dd4ad0061502b757f2dad7f002006cedb362b408498bc84df205e5029c82f4386280020b19dd51d2b220b7e9f47a0285b7028f7b705f7bc00215ffbc98e2b03df935e33b1e858b02801b38b92ec002211fbb3172ae6050a466c853055f027908e9efb3d0022c7b0f17d2ac873c2ba769db0536027fb19a826d10023812f4bdb2aab2c238c20383c50d028354c2f561700243e8af2c52a8e2f2690f5b4184e602a2398f637900024ffd8827f2a71782b4bc900744c002a65131f25820025c52d05372a550e49e65f012c49c02cb64abb9a8800268e9df5532a38e46b7b61b1ac47802e44a4432b8d00275c413fc52a1d037aec1587804560333dd5ee547e00282e2d466f2a015abf4422212c4350349e1ae4c87900290478e29229e60571007c1c3441503bdfe1d8a7060029df3b674b29cad8be0feaa4e03f6041c3639fad25002abe8ca41d29aff61b50b9bd1c3d70460fc32ef0d7002ba284e789299556e3548c77483bb05295dceb9833002c8b3d01b2297ad871f5f7366c39e04b277d40ec01002d78ce47112960e7c1c213296838304c54f91dd9f3002e6b5293372947130c31d1b99c3680458da90376a5002f62e44b9e292da096eccaa80034e04644c72d6b5800305f9e628729144808bbee4b30336040c08eebac080031619c59ea28fb4dbb72dc9f5431c040e205b72bc0003268fa467528e26ee020c60b3030603dc4e0de3953003375d4d29828c9e2eb07975a802ee03c8b1bfdd7bb0034884941a628b17d5bf34e35442d903b6ac2d140bd0035a075730528995dc40d2ada8c2c2038d3a236e0150036be77e56b28816fd4eb999c6c2af03a77b97072930037e26fba332869b4741af5902829a0361fac529dca00390c7cb8bf28523c677e39c62428703a6c363267a6003a3cbf51ee283ae16687458a0427403593f0e2be85003b7358a3a32823d82e98f7265c26203b6ca441b742003cb06a7c62280cde45d4215aa02500367d91437a10003df4175efa27f640220f27e6e423f03e1fd0515719003f3e82864a27dfa2a460d4c71022e03b3c353f749200408fcfe91727c963909c4ef70021e041bca93dfc9e0041e8243df327b32e3e19b9b6e820e044b173c539e1004347a4ff3e279d3ca152c0aa801ff04650e9495f360044ae786f3a27877b8dea9eea701f104e0876fd935500461cc59c362771d5b041f2425c1e205260fe5e4cb9004792b464cd275c69aa9c4e73ec1d405a597e30502e0049106d7c3c27471e519322662c1c7061537acde5b2004a961a6ed3273203e02670b5301ba0684ea039ad38004c23e5a678271d158c4cc29a041ad0740a9a092850004db9fa6f462708403a3396e3981a107f325d7c884b004f5884fc4326f39632ca039dc4195086bc37239efd0050ffb26c3026df25359e4c7d4818a0829fa873800c0052afb0ce7226cb0f267be0ce2c17f08007ac64d113005468af281526b71cff528f0cf417407956dc76bcca00562add78eb26a36903e764c84c169077a0c9439d960057f66cc0c6268fc7e8952e69d015f07327b6916c1a0059cb8f04cb267c60f850b4f9341550719015a74b40005baa7754e5266911dff5de496814b06da1fb6b7241005d9359d1552655fcfd9e2951c414106ad30bf15d77005f866bb05d264303f8df62bc0c139068b8e92a8ccf006183e3440a26303842d7f2de2c12f065a1de27530100638bf80020261d8fa736b8675812706453dcc2736c00659ee28021260b0f269b9dfcf411e060de5fba99db0067bcdc8d7825f8b65ca25aec541170606ac91585cf0069e62125c025e67bd9da8fc55010f05c22ef6c856d006c1aec813425d4705b55f5073c10705e2af3d0bb3e006e5b7c193b25c26bc96b59c2fc100058af4589d64a0070a80eaf1725b0a1959e57766c0f905b130e3faaa0007300e452bd259ecee8274f7dbc0f305f781b36f8030075663e69cc258cfe0f40c3dbd80ee05d68622464ea0077d85fb6ab257b45042d0a04f40e905fb5215fb3a7007a578c5fcf256976a089367c0c0e406538c1fb371f007ce409f724255791a673d524f80e006aca5f327894007f7e1f81a02545a0a0703dd7040dc06bcb4c4312e8008226157eff2533b720eb8d24700d806684182cd8ec0084dc35f1a52521e14f288bb2840d40617bc5d71e0d0087a0cc66ae251011319126eb000cf0673d03a73bac008a7425fe2724fe2a84b07f3ffc0ca0683e8ddc0485008d5691737324ec7fbf5cb9d2ac0c40648a301bd6030090485f25db24db1949dfc1f6d80be065da3ec784f7009349e1215024c9e5413bb0a0ec0b7070be24f4d8a500965b6b275724b8d93fb44c2c580b00781aae07149e00997d52b82924a817779fe4524c0ab07b3845026be1009cafef1c002497a26367e0758c0a507e97e1a8efdb009ff3996c9624876975476c6b7409f08537e6b8f5a400a348ac9eda247757d980d9884c09a09050064d1b3700a6af858cd4246768a6f655fcac0950a15ce67ea23d00aa2882ffc424579469f890369c0900b4b6426f320200adb405ba6e2447e1d460f61cac08b0c509b7d3738200b1527083a62438601a5f6fe9e00870db53c24e414a00b50428310f2428e7f761e262c80830f12b821d31cf00b8c993b21524198e8e6ecd560c080104db9eba286a00bca31c1b21240a5aac88672fdc07c12086b5f11c2000c0912cb10823fb2237e87ec0b407912ea705c0e95300c49432f4b923ec382bedb82a6407612a0d0dc8816200c8ac9eaf2823ddb39e29c1b1a4072122e1ed59472800ccdae1fd7923cf56630a5e3e9806f12034ac773d6e00d11f715d6c23c10004df42f91c06c118d950c2f3a400d57ac3ba0923b2d97f99376da40691161c314a33c100d9ed52789423a4b74f4c9c20f406610f86ed7b197e00de779985c22396c2812d939c6406410c3471312e9900e31a1763372388d617d9b0ebb0061107071a87497900e7d54d3549237b0fe1e020c1ac05e102a393d1168300eca9bed110236d5ab03072c7bc05c0fd77b33febef00f197f2cac1235fc6c55fc8d53c0590f981165185fa00f6a07284502352431b64da54f00570f55784662e5800fbc3ca3c672344dbf8f4cd0b080540f14dfa8dea27010102891daa23378aeb72b932a40520ee38ab606a7a01065d414e49232a4f11dce914a40500eb3e71058623010bd487ffeb231d2b1e9f6506d404e0e6cea3dc875f011168f57feb231022c529eb7a8404c0e32cca957a5801171b2547eb23032ec4df328f0c04a⟩
theorem left2_major : Major 10260 (row left2.eval 10260) left2.eval :=
  Envelope.of_cuts (by decide +kernel) (part (by decide +kernel)) (by decide +kernel)

def point2 := point rate left2.eval left2.eval

private theorem r2_14978 : Credit 3 20520 (halfPrice left2 left2) (rootN 2) 14978 443742799198332 379110871695480627495179637420612880182 :=
  Credit.finish (by decide +kernel) (by decide +kernel)
private theorem r2_14594 : Credit 3 20520 (halfPrice left2 left2) (rootN 2) 14594 759796422801831 379104026158536904298465184217550439534 :=
  Credit.extend (k:=384) r2_14978 (by decide) (by decide) (by decide +kernel)
private theorem r2_14210 : Credit 3 20520 (halfPrice left2 left2) (rootN 2) 14210 1283268090861773 379092706627879165237906303164013992170 :=
  Credit.extend (k:=384) r2_14594 (by decide) (by decide) (by decide +kernel)
private theorem r2_13826 : Credit 3 20520 (halfPrice left2 left2) (rootN 2) 13826 2137623839846480 379074262479081799577787233710816804396 :=
  Credit.extend (k:=384) r2_14210 (by decide) (by decide) (by decide +kernel)
private theorem r2_13442 : Credit 3 20520 (halfPrice left2 left2) (rootN 2) 13442 3511620176526284 379044649194855527401450908616877688147 :=
  Credit.extend (k:=384) r2_13826 (by decide) (by decide) (by decide +kernel)
private theorem r2_13058 : Credit 3 20520 (halfPrice left2 left2) (rootN 2) 13058 5688917072325691 378997800703332414369173533047742460174 :=
  Credit.extend (k:=384) r2_13442 (by decide) (by decide) (by decide +kernel)
private theorem r2_12674 : Credit 3 20520 (halfPrice left2 left2) (rootN 2) 12674 9088427798794950 378924776422901656828875114087228727317 :=
  Credit.extend (k:=384) r2_13058 (by decide) (by decide) (by decide +kernel)
private theorem r2_12290 : Credit 3 20520 (halfPrice left2 left2) (rootN 2) 12290 14317932627070742 378812631444030441699648441458244625176 :=
  Credit.extend (k:=384) r2_12674 (by decide) (by decide) (by decide +kernel)
private theorem r2_11906 : Credit 3 20520 (halfPrice left2 left2) (rootN 2) 11906 22243428022867271 378642959680452169287452725210590746275 :=
  Credit.extend (k:=384) r2_12290 (by decide) (by decide) (by decide +kernel)
private theorem r2_11522 : Credit 3 20520 (halfPrice left2 left2) (rootN 2) 11522 34076233369152437 378390070610336313869025370647127074929 :=
  Credit.extend (k:=384) r2_11906 (by decide) (by decide) (by decide +kernel)
private theorem r2_11138 : Credit 3 20520 (halfPrice left2 left2) (rootN 2) 11138 51478885180236290 378018781773448950424914610374377487481 :=
  Credit.extend (k:=384) r2_11522 (by decide) (by decide) (by decide +kernel)
private theorem r2_10754 : Credit 3 20520 (halfPrice left2 left2) (rootN 2) 10754 76689152475557063 377481845326426342921064241134327051644 :=
  Credit.extend (k:=384) r2_11138 (by decide) (by decide) (by decide +kernel)
private theorem r2_10370 : Credit 3 20520 (halfPrice left2 left2) (rootN 2) 10370 112658964047923759 376717082081559584782531976968302238484 :=
  Credit.extend (k:=384) r2_10754 (by decide) (by decide) (by decide +kernel)
private theorem r2_9986 : Credit 3 20520 (halfPrice left2 left2) (rootN 2) 9986 163201610065537722 375644367167051460475225402111459095024 :=
  Credit.extend (k:=384) r2_10370 (by decide) (by decide) (by decide +kernel)
private theorem r2_9602 : Credit 3 20520 (halfPrice left2 left2) (rootN 2) 9602 233136307889175342 374162701213634771323029746249546680108 :=
  Credit.extend (k:=384) r2_9986 (by decide) (by decide) (by decide +kernel)
private theorem r2_9218 : Credit 3 20520 (halfPrice left2 left2) (rootN 2) 9218 328414355625264521 372147701416129652747541887176975432965 :=
  Credit.extend (k:=384) r2_9602 (by decide) (by decide) (by decide +kernel)
private theorem r2_8834 : Credit 3 20520 (halfPrice left2 left2) (rootN 2) 8834 456206077034591426 369449948429667776777864950597335064332 :=
  Credit.extend (k:=384) r2_9218 (by decide) (by decide) (by decide +kernel)
private theorem r2_8450 : Credit 3 20520 (halfPrice left2 left2) (rootN 2) 8450 624923272340849774 365894715351182503159872212882004434251 :=
  Credit.extend (k:=384) r2_8834 (by decide) (by decide) (by decide +kernel)
private theorem r2_8066 : Credit 3 20520 (halfPrice left2 left2) (rootN 2) 8066 844148822633637526 361283654778017412912115867641713362684 :=
  Credit.extend (k:=384) r2_8450 (by decide) (by decide) (by decide +kernel)
private theorem r2_7682 : Credit 3 20520 (halfPrice left2 left2) (rootN 2) 7682 1124444495199764197 355399042204942162080572535197732926725 :=
  Credit.extend (k:=384) r2_8066 (by decide) (by decide) (by decide +kernel)
private theorem r2_7298 : Credit 3 20520 (halfPrice left2 left2) (rootN 2) 7298 1477010917135989472 348011085485333365503116250980587092236 :=
  Credit.extend (k:=384) r2_7682 (by decide) (by decide) (by decide +kernel)
private theorem r2_6914 : Credit 3 20520 (halfPrice left2 left2) (rootN 2) 6914 1913181024973110217 338888660058142335807203603673685712641 :=
  Credit.extend (k:=384) r2_7298 (by decide) (by decide) (by decide +kernel)
private theorem r2_6530 : Credit 3 20520 (halfPrice left2 left2) (rootN 2) 6530 2443740575176208825 327813557335563577281118372387609397903 :=
  Credit.extend (k:=384) r2_6914 (by decide) (by decide) (by decide +kernel)
private theorem r2_6146 : Credit 3 20520 (halfPrice left2 left2) (rootN 2) 6146 3078086422651564692 314597991493399655026959819998745245286 :=
  Credit.extend (k:=384) r2_6530 (by decide) (by decide) (by decide +kernel)
private theorem r2_5762 : Credit 3 20520 (halfPrice left2 left2) (rootN 2) 5762 3823254361721605870 299104641508764823742920821255879904783 :=
  Credit.extend (k:=384) r2_6146 (by decide) (by decide) (by decide +kernel)
private theorem r2_5378 : Credit 3 20520 (halfPrice left2 left2) (rootN 2) 5378 4682871596758814595 281268058900238027275101155726604839322 :=
  Credit.extend (k:=384) r2_5762 (by decide) (by decide) (by decide +kernel)
private theorem r2_4994 : Credit 3 20520 (halfPrice left2 left2) (rootN 2) 4994 5656111733089770150 261115791448385050569692626143287795484 :=
  Credit.extend (k:=384) r2_5378 (by decide) (by decide) (by decide +kernel)
private theorem r2_4610 : Credit 3 20520 (halfPrice left2 left2) (rootN 2) 4610 6736749266348323179 238787216193546279510318382684222975101 :=
  Credit.extend (k:=384) r2_4994 (by decide) (by decide) (by decide +kernel)
private theorem r2_4226 : Credit 3 20520 (halfPrice left2 left2) (rootN 2) 4226 7912422340730507693 214547844084071550415723793265327109880 :=
  Credit.extend (k:=384) r2_4610 (by decide) (by decide) (by decide +kernel)
private theorem r2_3842 : Credit 3 20520 (halfPrice left2 left2) (rootN 2) 3842 9164213750932379637 188796862737218912110811531194660317905 :=
  Credit.extend (k:=384) r2_4226 (by decide) (by decide) (by decide +kernel)
private theorem r2_3458 : Credit 3 20520 (halfPrice left2 left2) (rootN 2) 3458 10466648346984608826 162065973297622210002352474927850379551 :=
  Credit.extend (k:=384) r2_3842 (by decide) (by decide) (by decide +kernel)
private theorem r2_3074 : Credit 3 20520 (halfPrice left2 left2) (rootN 2) 3074 11788179195794498446 135008120226155131193792068394536561154 :=
  Credit.extend (k:=384) r2_3458 (by decide) (by decide) (by decide +kernel)
private theorem r2_2690 : Credit 3 20520 (halfPrice left2 left2) (rootN 2) 2690 13092195985391684245 108375554866764916851674404259882880788 :=
  Credit.extend (k:=384) r2_3074 (by decide) (by decide) (by decide +kernel)
private theorem r2_2306 : Credit 3 20520 (halfPrice left2 left2) (rootN 2) 2306 14338540247998556841 82987686048981409814558290301460111767 :=
  Credit.extend (k:=384) r2_2690 (by decide) (by decide) (by decide +kernel)
private theorem r2_1922 : Credit 3 20520 (halfPrice left2 left2) (rootN 2) 1922 15485457994581369204 59690262610698703223282732770264121634 :=
  Credit.extend (k:=384) r2_2306 (by decide) (by decide) (by decide +kernel)
private theorem r2_1538 : Credit 3 20520 (halfPrice left2 left2) (rootN 2) 1538 16491867700867088402 39308451115210370910768514193755263235 :=
  Credit.extend (k:=384) r2_1922 (by decide) (by decide) (by decide +kernel)
private theorem r2_1154 : Credit 3 20520 (halfPrice left2 left2) (rootN 2) 1154 17319777274337878825 22597195635353272164283461230198305074 :=
  Credit.extend (k:=384) r2_1538 (by decide) (by decide) (by decide +kernel)
private theorem r2_770 : Credit 3 20520 (halfPrice left2 left2) (rootN 2) 770 17936654240746769302 10192795080382039368292106829597999930 :=
  Credit.extend (k:=384) r2_1154 (by decide) (by decide) (by decide +kernel)
private theorem r2_386 : Credit 3 20520 (halfPrice left2 left2) (rootN 2) 386 18317543982746250818 2569273703901927116850681878765585844 :=
  Credit.extend (k:=384) r2_770 (by decide) (by decide) (by decide +kernel)
theorem root2 : Paid 3 20520 point2 (rootN 2) 2 18446744073709551616 0 :=
  Credit.root (e:=left2) (d:=left2) (Credit.extend (k:=384) r2_386 (by decide) (by decide) (by decide +kernel))

def t0_0 : Shp := .tip 8
def t0_1 : Shp := .join 1 63 t0_0 t0_0
def t0_2 : Shp := .join 16 72 t0_1 t0_1
def t0_3 : Shp := .join 16 115 t0_2 t0_2
def t0_4 : Shp := .join 32 201 t0_3 t0_3
def t0_5 : Shp := .join 64 387 t0_4 t0_4
def t0_6 : Shp := .join 128 854 t0_5 t0_5
def t0_7 : Shp := .join 256 2362 t0_6 t0_6
def t0_8 : Shp := .join 512 9951 t0_7 t0_7

theorem shape0 : tr 0 = .join 72 1362260 t0_8 t0_8 := rfl
theorem ht0 (hl : HalfHT t0_8 left0) : HTList 0 :=
  ht_root (C:=9951) (by decide) shape0 rfl (by decide) (by decide) (by decide)
    (by decide) rfl rfl left0_major left0_major root0 hl hl

def t2_0 : Shp := .tip 8
def t2_1 : Shp := .join 1 63 t2_0 t2_0
def t2_2 : Shp := .join 16 72 t2_1 t2_1
def t2_3 : Shp := .join 16 114 t2_2 t2_2
def t2_4 : Shp := .join 32 195 t2_3 t2_3
def t2_5 : Shp := .join 60 388 t2_4 t2_4
def t2_6 : Shp := .join 128 859 t2_5 t2_5
def t2_7 : Shp := .join 256 2397 t2_6 t2_6
def t2_8 : Shp := .join 512 10260 t2_7 t2_7

theorem shape2 : tr 2 = .join 80 1303258 t2_8 t2_8 := rfl
theorem ht2 (hl : HalfHT t2_8 left2) : HTList 2 :=
  ht_root (C:=10260) (by decide) shape2 rfl (by decide) (by decide) (by decide)
    (by decide) rfl rfl left2_major left2_major root2 hl hl


end
end Next60.Cost.Fraction.Stopped
