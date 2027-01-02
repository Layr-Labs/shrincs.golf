-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Scheme.ClipBridge.Weights
import ShrincsGolfCandidate.CamusA156.Scheme.ClipBridge.LiftMean
import ShrincsGolfCandidate.CamusA156.Scheme.ClipBridge.IntervalBrush
import ShrincsGolfCandidate.CamusA156.Scheme.ClipBridge.LoomOutcomes
import ShrincsGolfCandidate.CamusA156.Scheme.ClipBridge.TimersLedger
import ShrincsGolfCandidate.CamusA156.Scheme.ClipBridge.ScalarGridStrata
import ShrincsGolfCandidate.CamusText.MathBlocks
set_option autoImplicit false
set_option exponentiation.threshold 1024
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
-- Module Candidate.Scheme.Kit.A156QRootApply
section

-- SPDX-License-Identifier: Apache-2.0
/-!
# Ordering the root contributions and taking a common maximum

The two relative leaf transitions commute and depend only on
how many paths use each charge. The larger numerator from the
two target books suffices at every entry.

The definitions and rank books are due to the Camus A156 contributors.
-/

-- A156UptakeCommute
section
/-!
# Order independence of the two relative-leaf transitions
-/
namespace A156.G2.ClipBridge.Pop.Uptake
noncomputable section
open scoped Classical
open A156.Tail A156.Sampling
open A156.G2.ClipBridge.Pop.Excursion
open A156.G2.ClipBridge.Pop.LeafPair
open A156.G2.ClipBridge.Pop.Parcel
open A156.G2.ClipBridge.Pop.Crown







theorem add_extra (p : Position) (b k : Nat) (f : Parcel.Grid) :
    tint p true (ordered p b k f) = ordered p b (k+1) f := rfl

end

end A156.G2.ClipBridge.Pop.Uptake
end

-- A156UptakeCounts
section
/-!
# Sorting a full sequence by the numbers of exact, ordinary and earlier leaves
-/
namespace A156.G2.ClipBridge.Pop.Uptake
noncomputable section
open scoped Classical
open A156.Tail A156.Sampling
open A156.G2.ClipBridge.Pop.Excursion
open A156.G2.ClipBridge.Pop.LeafPair
open A156.G2.ClipBridge.Pop.Parcel
open A156.G2.ClipBridge.Pop.Crown









end

end A156.G2.ClipBridge.Pop.Uptake
end

-- A156UptakeInitial
section
/-!
# A common integer numerator for both choices of the target book
-/
namespace A156.G2.ClipBridge.Pop.Uptake
noncomputable section
open scoped Classical
open A156.Tail A156.Sampling
open A156.G2.ClipBridge.Pop.Excursion
open A156.G2.ClipBridge.Pop.LeafPair
open A156.G2.ClipBridge.Pop.Parcel
open A156.G2.ClipBridge.Pop.Crown









end

end A156.G2.ClipBridge.Pop.Uptake
end
end
-- Module Candidate.Scheme.Kit.A156DatedFoundation
section

-- SPDX-License-Identifier: Apache-2.0
/-!
# Site mass after arbitrary past observations

Working with one responder, lower bound the matching frequency
using complete residue periods in every fresh block of bits.
For each observation and each past event the inequality is
unconditional on subsequent observations.

The definitions and rank books are due to the Camus A156 contributors.
-/

-- A156UnvisitedAtoms
section
/-!
# A lower bound from distinct atoms in the uniform law
-/
namespace A156.G2.ClipBridge.Pop.Unvisited
noncomputable section
open scoped Classical
open A156.Tail A156.Partition A156.Sampling
open A156.G2.ClipBridge.Pop.Excursion
open A156.C4 (ratSum)

variable {A : Type} {k n : Nat} {a b c d : Rat}

theorem plus (h : a ≤ b) (v : c ≤ d) : a + c ≤ b + d :=
  Rat.le_trans (Rat.add_le_add_right.mpr h) (Rat.add_le_add_left.mpr v)

theorem separate (μ : Mean A) (P Q : A → Prop) :
    μ.prob P = μ.prob (fun x => P x ∧ ¬Q x) + μ.prob (fun x => P x ∧ Q x) := by
  rw [Mean.prob,Mean.prob,Mean.prob,← Mean.add]
  apply Mean.cong
  intro x
  by_cases h : Q x <;> simp [h,ind,Rat.zero_add,Rat.add_zero]

theorem many (hn : 0 < n) (f : Nat → Nat) (inj : ∀ i j, f i = f j → i = j)
    (P : Fin n → Prop) (inside : ∀ i, i < k → f i < n)
    (good : ∀ i (v : i < k), P ⟨f i,inside i v⟩) :
    (k : Rat) * unit n ≤ (uniform n hn).prob P := by
  induction k generalizing P with
  | zero =>
    rw [show ((0 : Nat) : Rat) = 0 from rfl,Rat.zero_mul]
    exact Mean.nonneg _ _
  | succ k ih =>
    let j : Fin n := ⟨f k,inside k (by omega)⟩
    rw [separate _ P (· = j),Rat.natCast_add,Rat.add_mul,
      show ((1 : Nat) : Rat) = 1 from rfl,Rat.one_mul]
    apply plus
    · refine ih _ (fun i v => inside i (by omega)) ?_
      intro i v
      refine ⟨good i (by omega),?_⟩
      intro e
      exact (Nat.ne_of_lt v) (inj i k (congrArg Fin.val e))
    · rw [unit,← atom hn j]
      exact Mean.weak _ fun x e => ⟨e.symm ▸ good k (by omega),e⟩

def lower (k : Nat) : Rat := ((2^k / 2053 : Nat) : Rat) * unit (2^k)

theorem full_period (k a y : Nat) (v : y < 2053) :
    lower k ≤ (uniform (2^k) (Nat.two_pow_pos _)).prob
      (fun j => (j.val+a)%2053 = y) := by
  let r := (y+2053-a%2053)%2053
  have hr : r < 2053 := Nat.mod_lt _ (by decide)
  refine many _ (fun i => r+i*2053) (by intros; omega) _ ?_ ?_
  · intro i h
    have z := Nat.div_mul_le_self (2^k) 2053
    omega
  · intro i _
    change (r+i*2053+a)%2053 = y
    unfold r
    omega

end

end A156.G2.ClipBridge.Pop.Unvisited
end

-- A156UnvisitedLower
section
/-!
# Matching probabilities after a fixed prefix
-/
namespace A156.G2.ClipBridge.Pop.Unvisited
noncomputable section
open scoped Classical
open A156.Tail A156.Partition A156.Sampling
open A156.G2.ClipBridge.Pop.Excursion
open A156.C4 (ratSum)

variable {m n k N : Nat} {P Q : Nat → Prop} {r : Rat}

theorem window_lower (u : 0 < N) (v : 0 < m) (t : N = 2^(n+k)*m)
    (h : Known (n+k) P) (F : Nat → Prop)
    (b : ∀ i : Fin m, P (2^(n+k)*i.val) →
      r ≤ (uniform (2^k) (Nat.two_pow_pos _)).prob (fun j => F (j.val + 2^k*i.val))) :
    (numbers N u).prob P*r ≤ (numbers N u).prob (fun z => P z ∧ examine n F z) := by
  have e : N = 2^n * (2^k*m) := by rw [t,Nat.pow_add,Nat.mul_assoc]
  have q := (h.shorter (Nat.le_add_right n k)).both (known_check n F)
  rw [drop u (Nat.mul_pos (Nat.two_pow_pos _) v) e q,drop u v t h,← Mean.right]
  change _ ≤ (numbers (2^k*m) (Nat.mul_pos (Nat.two_pow_pos k) v)).run
    (fun x => ind (P (2^n*x) ∧ examine n F (2^n*x)))
  rw [block (Nat.two_pow_pos _) v rfl]
  apply Mean.mono
  intro i
  have s (j : Fin (2^k)) :
      ind (P (2^n*(j.val+2^k*i.val)) ∧ examine n F (2^n*(j.val+2^k*i.val))) =
        ind (P (2^(n+k)*i.val)) * ind (F (j.val+2^k*i.val)) := by
    rw [forget h,examine,Nat.mul_div_cancel_left _ (Nat.two_pow_pos _),ind_and]
  simp only [s,Mean.scale]
  by_cases w : P (2^(n+k)*i.val)
  · simp only [ind,if_pos w,Rat.one_mul]
    exact b i w
  · simp only [ind,if_neg w,Rat.zero_mul,Rat.le_refl]

variable {p : Position} {i : Nat} {S : Path p → Prop}

theorem site_lower (e : i ≤ 38) (v : 0 < m) (t : cap p 38 = 2^(38-i+k)*m)
    (h : Seen (38-i+k) S) (y : Nat) (z : y < 2053) :
    (traces p).prob S * lower k ≤ (traces p).prob (fun x => S x ∧ atSite i y x) := by
  obtain ⟨E,a,b⟩ := h
  rw [price (fun j => E j ∧ j / 2^(38-i) % 2053 = y)
    (fun x => and_congr (b x) (site_iff e y x)),price _ b]
  exact window_lower _ v t a (fun j => j % 2053 = y)
    (fun j _ => full_period _ _ _ z)

theorem raw_lower (e : i ≤ 38) (h : Seen 38 S) (y : Nat) (z : y < 2053) :
    (traces p).prob S * lower i ≤ (traces p).prob (fun x => S x ∧ atSite i y x) :=
  site_lower e (cap_pos _ 0) (by rw [Nat.sub_add_cancel e,cap_split p (Nat.zero_le _)])
    (by rwa [Nat.sub_add_cancel e]) y z

theorem whole_lower (p : Position) (e : i ≤ 38) (y : Nat) (z : y < 2053) :
    lower (Excursion.width p + 6 + i) ≤ (traces p).prob (atSite i y) := by
  have a : 38-i+(Excursion.width p+6+i) = Excursion.width p+44 := by omega
  have b := site_lower (p:=p) (k:=Excursion.width p+6+i) e (show 0 < 1 by decide)
    (by rw [a,all_bits]) (Seen.all p _) y z
  simpa only [Mean.prob,true_and,ind,if_true,Mean.const,Rat.one_mul] using b

end

end A156.G2.ClipBridge.Pop.Unvisited
end

-- A156UnvisitedTotals
section
/-!
# Summing the matches of a single path over a finite interval
-/
namespace A156.G2.ClipBridge.Pop.Unvisited
noncomputable section
open scoped Classical
open A156.Tail A156.Partition A156.Sampling
open A156.G2.ClipBridge.Pop.Excursion
open A156.C4 (ratSum)

variable {p : Position} {i j n : Nat} {P : Path p → Prop}

def dates (f : Nat → Rat) : Nat → Nat → Rat
  | 0,_ => 0
  | n+1,k => f k + dates f n (k+1)

theorem compare (f g : Nat → Rat) (h : ∀ k, i ≤ k → k < i+n → f k ≤ g k) :
    dates f n i ≤ dates g n i := by
  induction n generalizing i with
  | zero => exact Rat.le_refl
  | succ n ih =>
    exact plus (h i (by omega) (by omega)) (ih (fun k a b => h k (by omega) (by omega)))

theorem join (f g : Nat → Rat) :
    dates (fun k => f k + g k) n i = dates f n i + dates g n i := by
  induction n generalizing i with
  | zero => exact (Rat.zero_add 0).symm
  | succ n ih =>
    simp only [dates,ih]
    grind

theorem times (a : Rat) (f : Nat → Rat) :
    dates (fun k => a*f k) n i = a*dates f n i := by
  induction n generalizing i with
  | zero => exact (Rat.mul_zero _).symm
  | succ n ih => rw [dates,dates,ih,Rat.mul_add]

def here (t : Mark) (i : Nat) (x : Path p) := atSite i (t.site i) x

def mass (t : Mark) (P : Path p → Prop) (i : Nat) :=
  (traces p).prob (fun x => P x ∧ here t i x)

def total (t : Mark) (P : Path p → Prop) (n i : Nat) :=
  dates (mass t P) n i

theorem split_total (t : Mark) (Q : Path p → Prop) :
    total t P n i =
      total t (fun x => P x ∧ ¬Q x) n i + total t (fun x => P x ∧ Q x) n i := by
  have e : mass t P =
      fun k => mass t (fun x => P x ∧ ¬Q x) k + mass t (fun x => P x ∧ Q x) k := by
    funext k
    rw [mass,mass,mass,separate _ _ Q]
    simp only [and_assoc,and_comm,and_left_comm]
  rw [total,e,join,total,total]

def untouched (t : Mark) (n i : Nat) (P : Path p → Prop) (x : Path p) :=
  P x ∧ ∀ j, i ≤ j → j < i+n → ¬here t j x

theorem advance (t : Mark) :
    untouched t (n+1) i P = untouched t n (i+1) (fun x => P x ∧ ¬here t i x) := by
  funext x
  apply propext
  unfold untouched
  constructor
  · exact fun h => ⟨⟨h.1,h.2 i (by omega) (by omega)⟩,
      fun j a b => h.2 j (by omega) (by omega)⟩
  · intro h
    refine ⟨h.1.1,fun j a b => ?_⟩
    by_cases e : j = i
    · exact e.symm ▸ h.1.2
    · exact h.2 j (by omega) (by omega)

end

end A156.G2.ClipBridge.Pop.Unvisited
end

-- SPDX-License-Identifier: Apache-2.0
/-!
# A discount for labels never at the target site

The first meeting has at most 1031/512 expected meetings
including itself, by a geometric sum over the remaining dates.
This gives a lower bound on the probability of at least one
meeting, both with and without a fixed starting address.

The definitions and rank books are due to the Camus A156 contributors.
-/

-- A156UnvisitedVisits
section
/-!
# An upper bound on visits conditional on a first match
-/
namespace A156.G2.ClipBridge.Pop.Unvisited
noncomputable section
open scoped Classical
open A156.Tail A156.Partition A156.Sampling
open A156.G2.ClipBridge.Pop.Excursion
open A156.C4 (ratSum)

variable {p : Position} {i j n : Nat} {P Q : Path p → Prop}

theorem more {m : Nat} (h : n ≤ m) : dates hitFee n i ≤ dates hitFee m i := by
  induction m generalizing n i with
  | zero => rw [show n = 0 by omega]; exact Rat.le_refl
  | succ m ih =>
    cases n with
    | zero =>
      rw [dates,dates]
      have z := ih (i:=i+1) (Nat.zero_le m)
      rw [dates] at z
      exact Rat.add_nonneg (Rat.le_of_lt (hitFee_pos _)) z
    | succ n => exact plus Rat.le_refl (ih (by omega))

theorem shift (f : Nat → Rat) :
    dates (fun k => f (k-j)) n (j+i) = dates f n i := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [dates,dates,Nat.add_sub_cancel_left,Nat.add_assoc,ih]

def limit : Rat := 1031 / 512

theorem threshold : dates hitFee 39 0 ≤ limit := by decide +kernel

theorem subsequent (t : Mark) (a : i+n ≤ 39) (h : Seen (38-i) P) :
    total t P n i ≤ (traces p).prob P * limit := by
  let f := fun j => (traces p).prob P * hitFee (j-i)
  have b : total t P n i ≤ dates f n i := by
    apply compare
    intro j v z
    exact next_site (by omega) v h (t.site j)
  have e : dates (fun k => hitFee (k-i)) n i = dates hitFee n 0 :=
    shift (j:=i) (i:=0) hitFee
  refine Rat.le_trans b ?_
  dsimp only [f]
  rw [times,e]
  exact Rat.mul_le_mul_of_nonneg_left (Rat.le_trans (more (by omega)) threshold)
    (Mean.nonneg _ _)

theorem seen_not (h : Seen n P) : Seen n (fun x => ¬P x) := by
  obtain ⟨f,e,g⟩ := h
  exact ⟨fun i => ¬f i,fun i j a => not_congr (e i j a),fun x => not_congr (g x)⟩

end

end A156.G2.ClipBridge.Pop.Unvisited
end

-- A156UnvisitedAccount
section
/-!
# Partitioning visits at the first match
-/
namespace A156.G2.ClipBridge.Pop.Unvisited
noncomputable section
open scoped Classical
open A156.Tail A156.Partition A156.Sampling
open A156.G2.ClipBridge.Pop.Excursion
open A156.C4 (ratSum)

variable {p : Position} {i j n : Nat} {P : Path p → Prop}

theorem avoid (t : Mark) (a : i+n ≤ 39) (h : Seen (38-i) P) :
    total t P n i + (traces p).prob (untouched t n i P) * limit ≤
      (traces p).prob P * limit := by
  induction n generalizing i P with
  | zero =>
    rw [total,dates,Rat.zero_add]
    exact Rat.mul_le_mul_of_nonneg_right
      (Mean.weak _ fun _ e => e.1) (by decide +kernel : (0 : Rat) ≤ limit)
  | succ n ih =>
    let T := fun x : Path p => P x ∧ ¬here t i x
    let U := fun x : Path p => P x ∧ here t i x
    have s : Seen (38-i) (p:=p) (here t i) := seen_site _ (by omega) _
    have hf : Seen (38-(i+1)) T := (h.and (seen_not s)).more (by omega)
    have ta := ih (i:=i+1) (by omega) hf
    have tb := subsequent t a (h.and s)
    have empty : mass t T i = 0 :=
      Mean.empty _ _ fun _ h => h.1.2 h.2
    have e : total t T (n+1) i = total t T n (i+1) := by
      rw [total,dates,empty,Rat.zero_add,total]
    have rearrange (x y z : Rat) : x+y+z = x+z+y := by
      rw [Rat.add_assoc,Rat.add_comm y,Rat.add_assoc]
    rw [split_total t (here t i),advance,separate _ P (here t i),Rat.add_mul]
    rw [e,rearrange]
    exact plus ta tb

def blank (t : Mark) (x : Path p) := ∀ i, i ≤ 38 → ¬here t i x

theorem dry (t : Mark) (h : Seen 38 P) :
    total t P 39 0 + (traces p).prob (fun x => P x ∧ blank t x) * limit ≤
      (traces p).prob P * limit := by
  refine Rat.le_trans (plus Rat.le_refl ?_) (avoid (n:=39) (i:=0) t (by decide) h)
  exact Rat.mul_le_mul_of_nonneg_right
    (Mean.weak _ fun _ e => ⟨e.1,fun i _ v => e.2 i (by omega)⟩)
    (by decide +kernel : (0 : Rat) ≤ limit)

end

end A156.G2.ClipBridge.Pop.Unvisited
end

-- A156UnvisitedStart
section
/-!
# A lower bound at the initial site including short owner ranges
-/
namespace A156.G2.ClipBridge.Pop.Unvisited
noncomputable section
open scoped Classical
open A156.Tail A156.Partition A156.Sampling
open A156.G2.ClipBridge.Pop.Excursion
open A156.C4 (ratSum)

variable {p : Position} {t : Mark}

def startFee (b : Nat) (i : Nat) := if i = 0 then unit (2^b) else lower (b+i)

theorem first_mass (p : Position) (h : t.owner < owners p) :
    unit (owners p*64) ≤ (traces p).prob (here t 0) := by
  have a : start t < owners p * 64 := by
    unfold start
    omega
  let i : Fin (owners p*64) := ⟨_,a⟩
  have w := Nat.mul_pos (ownPos p) (by decide : 0 < 64)
  have e : cap p 38 = 2^38*(owners p*64) := prefix_cap p (d:=6) (by decide)
  change _ ≤ (traces p).prob (atSite 0 (t.site 0))
  rw [price (examine 38 (fun k => k%2053 = t.site 0)) (site_iff (Nat.zero_le 38) _),
    Excursion.drop _ w e (known_check 38 _)]
  rw [unit,← atom w i]
  apply Mean.weak
  intro j f
  subst j
  change (2^38 * i.val)/2^38 % 2053 = t.site 0
  rw [Nat.mul_div_cancel_left _ (by decide),t.start]
  rfl

theorem start_lower (p : Position) (h : t.owner < owners p) :
    dates (startFee (Excursion.width p+6)) 39 0 ≤
      total t (fun _ : Path p => True) 39 0 := by
  apply compare
  intro i _ v
  have n : i ≤ 38 := by omega
  simp only [mass,true_and,startFee]
  split
  · rename_i e
    subst i
    rw [Nat.pow_add,← (width_values p).1]
    exact first_mass p h
  · exact whole_lower p n _ (t.bounded i)

theorem lower_all (p : Position) :
    limit ≤ dates (startFee (Excursion.width p+6)) 39 0 + 99081/100000 * limit := by
  have w : Excursion.width p = 4 ∨ Excursion.width p = 5 ∨ Excursion.width p = 6 := by
    unfold Excursion.width
    split
    · decide
    split <;> decide
  rcases w with w|w|w <;> rw [w] <;> decide +kernel

theorem lower_fixed : limit ≤ dates lower 39 0 + 99371/100000 * limit := by
  decide +kernel

end

end A156.G2.ClipBridge.Pop.Unvisited
end

-- A156UnvisitedResult
section
/-!
# A discount for labels which never meet the target
-/
namespace A156.G2.ClipBridge.Pop.Unvisited
noncomputable section
open scoped Classical
open A156.Tail A156.Partition A156.Sampling
open A156.G2.ClipBridge.Pop.Excursion
open A156.C4 (ratSum)

variable {p : Position} {P : Path p → Prop} {t : Mark}

theorem unconditional (p : Position) (h : t.owner < owners p) :
    (traces p).prob (blank t) ≤ 99081/100000 := by
  have e := dry t (Seen.all p 38)
  have a := start_lower p h
  have m : (traces p).prob (fun _ => True) = 1 := by
    simp only [Mean.prob,ind,if_true,Mean.const]
  rw [m,Rat.one_mul] at e
  simp only [true_and] at e
  apply Rat.le_of_mul_le_mul_right _ (show 0 < limit by decide +kernel)
  apply (Rat.add_le_add_left (c:=dates (startFee (Excursion.width p+6)) 39 0)).mp
  exact Rat.le_trans (plus a Rat.le_refl) (Rat.le_trans e (lower_all p))

theorem conditional (h : Seen 38 P) (t : Mark) :
    (traces p).prob (fun x => P x ∧ blank t x) ≤ (traces p).prob P * (99371/100000) := by
  have a : (traces p).prob P * dates lower 39 0 ≤ total t P 39 0 := by
    rw [← times]
    exact compare _ _ fun i _ z => raw_lower (by omega) h _ (t.bounded _)
  have b := Rat.mul_le_mul_of_nonneg_left lower_fixed ((traces p).nonneg P)
  rw [Rat.mul_add,← Rat.mul_assoc] at b
  apply Rat.le_of_mul_le_mul_right _ (show 0 < limit by decide +kernel)
  apply (Rat.add_le_add_left (c:=(traces p).prob P * dates lower 39 0)).mp
  exact Rat.le_trans (plus a Rat.le_refl) (Rat.le_trans (dry t h) b)

theorem fixed (p : Position) (s : Nat) (t : Mark) :
    (traces p).prob (fun x => raw s x ∧ blank t x) ≤
      unit (owners p * 64) * (99371/100000) :=
  Rat.le_trans (conditional (raw_record p s).known t)
    (Rat.mul_le_mul_of_nonneg_right (raw_record p s).limit (by decide +kernel))

theorem result :
    (∀ (p : Position) (t : Mark), t.owner < owners p →
      (traces p).prob (blank t) ≤ 99081/100000) ∧
    (∀ (p : Position) (s : Nat) (t : Mark),
      (traces p).prob (fun x => raw s x ∧ blank t x) ≤
        unit (owners p * 64) * (99371/100000)) :=
  ⟨fun p _ h => unconditional p h,fixed⟩

end

end A156.G2.ClipBridge.Pop.Unvisited
end

-- SPDX-License-Identifier: Apache-2.0
/-!
# First contact and inactivity under the frozen path law

A responder that never visits the target earns an explicit
discount. A first contact before date five has no root effect.
Date ten can be charged twice the ordinary frequency by fixing
the address and measuring the ten free bits exactly.

The definitions and rank books are due to the Camus A156 contributors.
-/

-- A156QuietSlotsBlank
section
/-!
# A discounted root price for a never-matching label
-/
namespace A156.G2.ClipBridge.Pop.QuietSlots
noncomputable section
open scoped Classical
open A156.Tail A156.Partition A156.Sampling
open A156.G2.ClipBridge.Pop.Excursion
open A156.G2.ClipBridge.Pop.Crown
open A156.G2.ClipBridge.Pop.Crown.Volumes
open A156.C4 (ratSum)
open A156.G2.Lift (mean_comm_ratSum mean_comm_uniform)
open A156.G2.ClipBridge.Pop.LeafPair

variable {p : Position} {t : Mark} {f : Kind → Rat}

def discount : Rat := 99081 / 100000
def plain : Rat := 1003 / 1000
def quote (p : Position) (k : Rat) := k * base p * 63

theorem discount_pos : 0 < discount := by decide +kernel

theorem excludes_blank {x : Path p} (h : Unvisited.blank t x) :
    classification t x ≠ .exactLeaf := by
  intro a
  apply h 0 (Nat.zero_le 38)
  change (cursor x).site 0 = t.site 0
  rw [(cursor x).start,t.start]
  exact congrArg (· % 2053) (exact_address.mp a)

theorem saving (p : Position) :
    base p * (99371/100000) ≤ discount * (plain * base p) := by
  rw [← Rat.mul_assoc,Rat.mul_comm (base p)]
  exact Rat.mul_le_mul_of_nonneg_right (by decide +kernel) (Rat.le_of_lt (base_pos _))

theorem blank_price (p : Position) (h : t.owner < owners p) :
    LeafPair.Prices (traces p) (Unvisited.blank t)
      (classification t) discount (plain * base p) := by
  refine ⟨fun _ w => excludes_blank w,Unvisited.unconditional p h,?_⟩
  intro e
  apply group_bound
  intro u
  refine Rat.le_trans ((traces p).weak ?_)
    (Rat.le_trans (Unvisited.fixed p (address t u) t) (saving p))
  exact fun _ z => ⟨near_address z.2,z.1⟩

theorem blank (p : Position) (h : t.owner < owners p) (g : Good f) :
    (traces p).run (fun x => ind (Unvisited.blank t x) * f (classification t x)) ≤
      discount * mixed (quote p plain) f :=
  weighted (blank_price p h) g

end

end A156.G2.ClipBridge.Pop.QuietSlots
end

-- A156QuietSlotsEarly
section
/-!
# First contacts before date five have no same-owner component
-/
namespace A156.G2.ClipBridge.Pop.QuietSlots
noncomputable section
open scoped Classical
open A156.Tail A156.Partition A156.Sampling
open A156.G2.ClipBridge.Pop.Excursion
open A156.G2.ClipBridge.Pop.Crown
open A156.G2.ClipBridge.Pop.Crown.Volumes
open A156.C4 (ratSum)
open A156.G2.Lift (mean_comm_ratSum mean_comm_uniform)
open A156.G2.ClipBridge.Pop.LeafPair

variable {p : Position} {t : Mark} {i y : Nat} {b : Fin 2} {l : List Step}
variable {f : Kind → Rat}

def visit (t : Mark) (i y : Nat) (b : Fin 2) (l : List Step) (x : Path p) :=
  inactive t (Excursion.contact i y b :: l) x

theorem only_away (e : i < 5) (r : Opposite y (t.site i))
    {x : Path p} (a : visit t i y b l x) : classification t x = .away := by
  cases k : classification t x with
  | away => rfl
  | exactLeaf => exact False.elim (excludes a k)
  | nearLeaf u =>
    have z : member u (kind t (cursor x)) := by
      change member u (classification t x)
      rw [k]
      exact ⟨rfl,rfl⟩
    exact False.elim (no_first (by omega : i ≤ 4+cut u) (Nat.le_of_lt (cut_lt u)) r
      (near_event z) a.2)

theorem early (p : Position) (h : t.owner < owners p) (e : i < 5)
    (r : Opposite y (t.site i)) (b : Fin 2) (a : legal (i+1) l) (g : Good f) :
    (traces p).run (fun x => ind (visit t i y b l x) * f (classification t x)) ≤
      sideFee i l * f .away := by
  have u (x : Path p) :
      ind (visit t i y b l x) * f (classification t x) =
      ind (visit t i y b l x) * f .away := by
    by_cases w : visit t i y b l x
    · rw [only_away e r w]
    · simp only [ind,if_neg w,Rat.zero_mul]
  simp only [u,Mean.right]
  exact Rat.mul_le_mul_of_nonneg_right (LeafPair.first_mass p h (by omega) r b a) g.1

theorem increase {x z : Rat} (h : x ≤ z) (g : Good f) (p : Position) :
    mixed (quote p x) f ≤ mixed (quote p z) f := by
  rw [quote,quote,mix_eq,mix_eq]
  apply Rat.add_le_add_left.mpr
  have u : 0 ≤ sumLeaves (gain f) := by
    rw [sumLaw]
    apply Rat.mul_nonneg (by decide +kernel : (0 : Rat) ≤ 63)
    rw [← leafLaw.const 0]
    apply Mean.mono
    intro n
    have w := g.2.1 n
    unfold gain
    grind
  exact Rat.mul_le_mul_of_nonneg_right
    (Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt (base_pos _))) u

end

end A156.G2.ClipBridge.Pop.QuietSlots
end

-- A156QuietSlotsTen
section
/-!
# At date ten a fixed address costs at most twice the ordinary charge
-/
namespace A156.G2.ClipBridge.Pop.QuietSlots
noncomputable section
open scoped Classical
open A156.Tail A156.Partition A156.Sampling
open A156.G2.ClipBridge.Pop.Excursion
open A156.G2.ClipBridge.Pop.Crown
open A156.G2.ClipBridge.Pop.Crown.Volumes
open A156.C4 (ratSum)
open A156.G2.Lift (mean_comm_ratSum mean_comm_uniform)
open A156.G2.ClipBridge.Pop.LeafPair

variable {p : Position} {t : Mark} {i y : Nat} {b : Fin 2} {l : List Step}
variable {f : Kind → Rat}

local instance qsMulA : Std.Associative (α:=Rat) (· * ·) := ⟨Rat.mul_assoc⟩
local instance qsMulC : Std.Commutative (α:=Rat) (· * ·) := ⟨Rat.mul_comm⟩
local instance qsAddA : Std.Associative (α:=Rat) (· + ·) := ⟨Rat.add_assoc⟩
local instance qsAddC : Std.Commutative (α:=Rat) (· + ·) := ⟨Rat.add_comm⟩

theorem twice (y : Nat) (b : Fin 2) (l : List Step) :
    fee 0 (Excursion.contact 10 y b :: l) = 2 * sideFee 10 l := by
  change hitFee 10 * unit 2 * fee 11 l = 2 * (unit 2048 * unit 2 * fee 11 l)
  rw [show hitFee 10 = 2 * unit 2048 by decide +kernel]
  ac_rfl

theorem ten_price (p : Position) (h : t.owner < owners p)
    (r : Opposite y (t.site 10)) (b : Fin 2) (a : legal 11 l) :
    LeafPair.Prices (traces p) (visit t 10 y b l)
      (classification t) (sideFee 10 l) (2 * base p) := by
  refine ⟨fun _ z => excludes z,LeafPair.first_mass p h (by decide) r b a,?_⟩
  intro e
  apply group_bound
  intro u
  have z := raw_sequence p (address t u) (l:=Excursion.contact 10 y b :: l)
    ⟨Nat.zero_le _,show 10 < 38 by decide,a⟩
  rw [twice] at z
  refine Rat.le_trans ((traces p).weak ?_) (Rat.le_trans z ?_)
  · exact fun _ w => ⟨near_address w.2,w.1.2⟩
  · change base p * (2 * sideFee 10 l) ≤ _
    rw [show base p * (2 * sideFee 10 l) = sideFee 10 l * (2 * base p) by ac_rfl]
    exact Rat.le_refl

theorem late (p : Position) (h : t.owner < owners p) (v : i < 38)
    (r : Opposite y (t.site i)) (b : Fin 2) (a : legal (i+1) l) (z : 11 ≤ i)
    (g : Good f) :
    (traces p).run (fun x => ind (visit t i y b l x) * f (classification t x)) ≤
      sideFee i l * mixed (quote p plain) f := by
  refine Rat.le_trans (weighted (LeafPair.late p h v r b a z) g)
    (Rat.mul_le_mul_of_nonneg_left ?_ (side_nonneg _ _))
  have w := increase (show (1 : Rat) ≤ plain by decide +kernel) g p
  rwa [quote,Rat.one_mul] at w

end

end A156.G2.ClipBridge.Pop.QuietSlots
end

-- SPDX-License-Identifier: Apache-2.0
/-!
# Earlier root charges with a separate fee at date five

All thirty-two first-level differences have identical effects
on the root comparisons. Pooling them gives the factor of two
at date five. This argument keeps the two guard laws separate.

The definitions and rank books are due to the Camus A156 contributors.
-/

-- A156QuietSlotsHead
section
/-!
# All first differences at the initial level have identical effect
-/
namespace A156.G2.ClipBridge.Pop.QuietSlots
noncomputable section
open scoped Classical
open A156.Tail A156.Partition A156.Sampling
open A156.G2.ClipBridge.Pop.Excursion
open A156.G2.ClipBridge.Pop.Crown
open A156.G2.ClipBridge.Pop.Crown.Volumes
open A156.C4 (ratSum)
open A156.G2.Lift (mean_comm_ratSum mean_comm_uniform)
open A156.G2.ClipBridge.Pop.LeafPair

variable {f : Kind → Rat}

def outerLeaf : Leaf := ⟨0,by decide⟩

def coarse (f : Kind → Rat) :=
  ∀ e, cut e = 0 → f (.nearLeaf e) = f (.nearLeaf outerLeaf)

theorem coarse_next (g : Fin 2) (x : Root) (s : Parcel.Mask) (m j : Nat) :
    coarse (Parcel.addOne g x s m j) := by
  intro e h
  have u : cut outerLeaf = 0 := rfl
  have z (y : Root) : Parcel.extend g x s (.nearLeaf e) y =
      Parcel.extend g x s (.nearLeaf outerLeaf) y := by
    funext d
    by_cases a : 0 < d.val
    · simp only [Parcel.extend,lost,miss,h,u,if_pos a]
    · simp only [Parcel.extend,lost,miss,h,u,if_neg a,if_pos (show 0 = d.val by omega)]
  simp only [Parcel.addOne,z]

theorem gain_nn (g : Good f) (e : Leaf) : 0 ≤ gain f e := by
  have k := g.2.1 e
  unfold gain
  grind

theorem minimum (g : Good f) (a : coarse f) :
    32 * gain f outerLeaf ≤ sumLeaves (gain f) := by
  have z : sumLeaves (fun e => if cut e = 0 then 1 else 0) = 32 := by decide +kernel
  rw [Rat.mul_comm,← z,← sum_scale]
  apply C4.ratSum_map_le
  intro e _
  by_cases k : cut e = 0
  · simp only [if_pos k,Rat.mul_one,gain,a e k,Rat.le_refl]
  · simp only [if_neg k,Rat.mul_zero]
    exact gain_nn g _

end

end A156.G2.ClipBridge.Pop.QuietSlots
end

-- A156QuietSlotsFifth
section
/-!
# First contacts at date five can use only the first root level
-/
namespace A156.G2.ClipBridge.Pop.QuietSlots
noncomputable section
open scoped Classical
open A156.Tail A156.Partition A156.Sampling
open A156.G2.ClipBridge.Pop.Excursion
open A156.G2.ClipBridge.Pop.Crown
open A156.G2.ClipBridge.Pop.Crown.Volumes
open A156.C4 (ratSum)
open A156.G2.Lift (mean_comm_ratSum mean_comm_uniform)
open A156.G2.ClipBridge.Pop.LeafPair

variable {p : Position} {t : Mark} {y : Nat} {b : Fin 2} {l : List Step}
variable {f : Kind → Rat}

theorem first_level (r : Opposite y (t.site 5)) {x : Path p}
    (a : visit t 5 y b l x) {e : Leaf} (k : classification t x = .nearLeaf e) :
    cut e = 0 ∧ rootEvent t 0 x := by
  have z : member e (kind t (cursor x)) := by
    change member e (classification t x)
    rw [k]
    exact ⟨rfl,rfl⟩
  have w := near_event z
  have u : cut e = 0 := by
    apply Classical.byContradiction
    intro h
    exact no_first (by omega : 5 ≤ 4+cut e) (Nat.le_of_lt (cut_lt e)) r w a.2
  exact ⟨u,u ▸ w⟩

def seen (t : Mark) (y : Nat) (b : Fin 2) (l : List Step) (x : Path p) :=
  rootEvent t 0 x ∧ holds (Excursion.contact 5 y b::l) (cursor x)

theorem item (r : Opposite y (t.site 5)) (g : Good f) (a : coarse f) (x : Path p) :
    ind (visit t 5 y b l x) * f (classification t x) ≤
      ind (visit t 5 y b l x) * f .away + ind (seen t y b l x) * gain f outerLeaf := by
  have z : 0 ≤ ind (seen t y b l x) * gain f outerLeaf := by
    apply Rat.mul_nonneg _ (gain_nn g _)
    unfold ind
    split <;> decide
  by_cases v : visit t 5 y b l x
  · cases k : classification t x with
    | away => grind
    | exactLeaf => exact False.elim (excludes v k)
    | nearLeaf e =>
      obtain ⟨c,q⟩ := first_level r v k
      have m : seen t y b l x := ⟨q,v.2⟩
      simp only [ind,if_pos v,if_pos m,Rat.one_mul,gain,a e c]
      grind
  · simp only [ind,if_neg v,Rat.zero_mul,Rat.zero_add]
    exact z

end

end A156.G2.ClipBridge.Pop.QuietSlots
end

-- A156QuietSlotsPrefix
section
/-!
# A factor of two suffices at the first possible same-owner contact
-/
namespace A156.G2.ClipBridge.Pop.QuietSlots
noncomputable section
open scoped Classical
open A156.Tail A156.Partition A156.Sampling
open A156.G2.ClipBridge.Pop.Excursion
open A156.G2.ClipBridge.Pop.Crown
open A156.G2.ClipBridge.Pop.Crown.Volumes
open A156.C4 (ratSum)
open A156.G2.Lift (mean_comm_ratSum mean_comm_uniform)
open A156.G2.ClipBridge.Pop.LeafPair

variable {p : Position} {t : Mark} {y : Nat} {b : Fin 2} {l : List Step}
variable {f : Kind → Rat}

theorem owner_rate (p : Position) :
    unit (owners p * 2^0) = 2 * base p * 32 := by
  have a : owners p = 16 ∨ owners p = 32 ∨ owners p = 64 := by
    unfold owners arity
    split <;> split <;> decide
  unfold LeafPair.base
  rcases a with a|a|a <;> rw [a] <;> decide +kernel

theorem five (p : Position) (h : t.owner < owners p)
    (r : Opposite y (t.site 5)) (b : Fin 2) (a : legal 6 l) (g : Good f) (w : coarse f) :
    (traces p).run (fun x => ind (visit t 5 y b l x) * f (classification t x)) ≤
      sideFee 5 l * mixed (quote p 2) f := by
  refine Rat.le_trans ((traces p).mono (item r g w)) ?_
  rw [Mean.add,Mean.right,Mean.right,quote,mix_eq,Rat.mul_add]
  apply Unvisited.plus
  · exact Rat.mul_le_mul_of_nonneg_right (LeafPair.first_mass p h (by decide) r b a) g.1
  · have z := prefix_sequence p (d:=0) (by decide) (by decide) r b a
    rw [owner_rate,Rat.mul_comm _ (sideFee 5 l)] at z
    refine Rat.le_trans (Rat.mul_le_mul_of_nonneg_right z (gain_nn g _)) ?_
    rw [Rat.mul_assoc,Rat.mul_assoc]
    exact Rat.mul_le_mul_of_nonneg_left
      (Rat.mul_le_mul_of_nonneg_left (minimum g w)
        (Rat.mul_nonneg (by decide) (Rat.le_of_lt (base_pos _)))) (side_nonneg _ _)

end

end A156.G2.ClipBridge.Pop.QuietSlots
end

-- A156QuietSlotsResult
section
/-!
# A uniform bound on the root component for each first-contact date
-/
namespace A156.G2.ClipBridge.Pop.QuietSlots
noncomputable section
open scoped Classical
open A156.Tail A156.Partition A156.Sampling
open A156.G2.ClipBridge.Pop.Excursion
open A156.G2.ClipBridge.Pop.Crown
open A156.G2.ClipBridge.Pop.Crown.Volumes
open A156.C4 (ratSum)
open A156.G2.Lift (mean_comm_ratSum mean_comm_uniform)
open A156.G2.ClipBridge.Pop.LeafPair

variable {t : Mark} {i y : Nat} {l : List Step} {f : Kind → Rat}

def premium (i : Nat) : Rat :=
  if i < 5 then 0 else if i = 5 ∨ i = 10 then 2 else if i < 10 then 4 else plain

theorem bound (p : Position) (h : t.owner < owners p) (v : i < 38)
    (r : Opposite y (t.site i)) (b : Fin 2) (a : legal (i+1) l) (g : Good f) (w : coarse f) :
    (traces p).run (fun x => ind (visit t i y b l x) * f (classification t x)) ≤
      sideFee i l * mixed (quote p (premium i)) f := by
  rw [premium]
  split
  · rename_i e
    rw [quote,mix_eq,Rat.zero_mul,Rat.zero_mul,Rat.add_zero]
    exact early p h e r b a g
  split
  · rename_i e
    rcases e with e|e <;> subst i
    · exact five p h r b a g w
    · exact weighted (ten_price p h r b a) g
  split
  · exact weighted (early_price p h v r b a) g
  · exact late p h v r b a (by omega) g

theorem result :
    (∀ (p : Position) (t : Mark) (f : Kind → Rat), t.owner < owners p → Good f →
      (traces p).run (fun x => ind (Unvisited.blank t x) * f (classification t x)) ≤
        discount * mixed (quote p plain) f) ∧
    (∀ (p : Position) (t : Mark) (i y : Nat) (b : Fin 2) (l : List Step) (f : Kind → Rat),
      t.owner < owners p → i < 38 → Opposite y (t.site i) → legal (i+1) l →
      Good f → coarse f →
      (traces p).run (fun x => ind (visit t i y b l x) * f (classification t x)) ≤
        sideFee i l * mixed (quote p (premium i)) f) :=
  ⟨fun p _ _ h g => blank p h g,fun p _ _ _ b _ _ h v r a g w => bound p h v r b a g w⟩

end

end A156.G2.ClipBridge.Pop.QuietSlots
end
end
-- Module Candidate.Scheme.Kit.A156CapLinkIdleLaw
section

-- SPDX-License-Identifier: Apache-2.0
/-!
# Individual rates for the path and root law

A starting label, an absent label and a first visitor have
separate rules. The middle dates and two endpoints have different
conditional frequency bounds. The extra equality at the first
level is preserved whenever another responder is integrated.

The definitions and rank books are due to the Camus A156 contributors.
-/

-- A156LowerRootsRate
section
/-!
# Accounting separately for each possible first-contact rate
-/
namespace A156.G2.ClipBridge.Pop.LowerRoots
noncomputable section
open scoped Classical
open A156.Tail A156.Partition A156.Sampling
open A156.G2.ClipBridge.Pop.Excursion
open A156.G2.ClipBridge.Pop.Crown
open A156.G2.ClipBridge.Pop.Crown.Volumes
open A156.C4 (ratSum)
open A156.G2.Lift (mean_comm_ratSum mean_comm_uniform)
open A156.G2.ClipBridge.Pop.LeafPair
open A156.G2.ClipBridge.Pop.QuietSlots
open A156.G2.ClipBridge.Pop.Parcel

inductive Tilt where
  | same
  | otherOwner
  | before
  | usual
  | twice
  | peak
  deriving DecidableEq

def boost : Tilt → Rat
  | .same | .otherOwner | .before => 0
  | .usual => plain
  | .twice => 2
  | .peak => 4

def level (i : Nat) : Tilt :=
  if i < 5 then .before else if i = 5 ∨ i = 10 then .twice else if i < 10 then .peak
  else .usual

def rate (p : Position) (a : Tilt) := quote p (boost a)

theorem level_eq (i : Nat) : boost (level i) = premium i := by
  unfold level premium
  split
  · rfl
  split
  · rfl
  split <;> rfl

theorem valid (p : Position) (a : Tilt) : 0 ≤ rate p a ∧ rate p a ≤ 1 := by
  have h : owners p = 16 ∨ owners p = 32 ∨ owners p = 64 := by
    unfold owners arity
    split <;> split <;> decide
  unfold rate QuietSlots.quote LeafPair.base
  rcases h with h|h|h <;> rw [h] <;> cases a <;> decide +kernel

def next (p : Position) (a : Tilt) (t : Parcel.Grid) : Parcel.Grid :=
  fun m j => if a = .same then t (m+1) j else
    (1-rate p a)*t m j + rate p a*t m (j+1)

def quoteFor (p : Position) (a : Tilt) (f : Kind → Rat) :=
  if a = .same then f .exactLeaf else mixed (rate p a) f

theorem quote_eq (p : Position) (a : Tilt) (g : Fin 2) (x : Root) (w : Parcel.Mask) (m j : Nat) :
    quoteFor p a (addOne g x w m j) = next p a (page g x w) m j := by
  simp only [quoteFor,next,mixed,away,add_exact,add_near]

theorem first_eq (p : Position) (i : Nat) (f : Kind → Rat) :
    quoteFor p (level i) f = mixed (quote p (premium i)) f := by
  have u : level i ≠ .same := by unfold level; repeat' first | split | decide
  rw [quoteFor,if_neg u,rate,level_eq]

end

end A156.G2.ClipBridge.Pop.LowerRoots
end

-- A156LowerRootsRule
section
/-!
# The root inequality for each kind of individual path history
-/
namespace A156.G2.ClipBridge.Pop.LowerRoots
noncomputable section
open scoped Classical
open A156.Tail A156.Partition A156.Sampling
open A156.G2.ClipBridge.Pop.Excursion
open A156.G2.ClipBridge.Pop.Crown
open A156.G2.ClipBridge.Pop.Crown.Volumes
open A156.C4 (ratSum)
open A156.G2.Lift (mean_comm_ratSum mean_comm_uniform)
open A156.G2.ClipBridge.Pop.LeafPair
open A156.G2.ClipBridge.Pop.QuietSlots
open A156.G2.ClipBridge.Pop.Parcel

variable {p : Position} {t : Mark} {s i y : Nat} {l : List Step} {b : Fin 2}

structure Valid (t : Mark) (c : Ticket p) (k : Tilt) : Prop where
  nonneg : 0 ≤ c.bill
  apply : ∀ f, Good f → coarse f → 0 ≤ f .exactLeaf →
    (traces p).run (fun x => ind (c.test x) * f (classification t x)) ≤
      c.bill * quoteFor p k f

def noSite (p : Position) (t : Mark) : Ticket p :=
  ⟨Unvisited.blank t,discount,.relative false⟩

theorem none_seen (p : Position) (h : t.owner < owners p) :
    Valid t (noSite p t) .usual :=
  ⟨Rat.le_of_lt discount_pos,fun _ g _ _ => QuietSlots.blank p h g⟩

theorem at_contact (p : Position) (h : t.owner < owners p) (v : i < 38)
    (r : Opposite y (t.site i)) (b : Fin 2) (a : legal (i+1) l) :
    Valid t (sideSlot p t i y b l) (level i) := by
  refine ⟨side_nonneg i l,fun f g w _ => ?_⟩
  rw [first_eq]
  exact QuietSlots.bound p h v r b a g w

def initialTilt (t : Mark) (s : Nat) : Tilt :=
  if s = start t then .same else .otherOwner

theorem address (p : Position) (t : Mark) (a : legal 0 l)
    (z : s%2053 = start t%2053) :
    Valid t (startSlot p t s l) (initialTilt t s) := by
  have h := start_valid p t a z
  refine ⟨h.nonneg,fun f g _ w => ?_⟩
  have e : quoteFor p (initialTilt t s) f = Parcel.average p (startSlot p t s l).band f := by
    unfold initialTilt startSlot
    split
    · rfl
    · change mixed (quote p 0) f = f .away
      rw [quote,mix_eq,Rat.zero_mul,Rat.zero_mul,Rat.add_zero]
  rw [e]
  exact h.apply f g w

end

end A156.G2.ClipBridge.Pop.LowerRoots
end
end
-- Module Candidate.Scheme.Kit.A156CapLinkContactKernel
section

-- SPDX-License-Identifier: Apache-2.0
/-!
# A joint bound with date-sensitive charges

The positive linear operator for a single path moves through
all remaining independent draws. The final two-dimensional
array is the verified root frequency table for the target guard.

The definitions and rank books are due to the Camus A156 contributors.
-/

-- A156LowerRootsMonotone
section
/-!
# The contact rate acts positively and linearly on the root table
-/
namespace A156.G2.ClipBridge.Pop.LowerRoots
noncomputable section
open scoped Classical
open A156.Tail A156.Partition A156.Sampling
open A156.G2.ClipBridge.Pop.Excursion
open A156.G2.ClipBridge.Pop.Crown
open A156.G2.ClipBridge.Pop.Crown.Volumes
open A156.C4 (ratSum)
open A156.G2.Lift (mean_comm_ratSum mean_comm_uniform)
open A156.G2.ClipBridge.Pop.LeafPair
open A156.G2.ClipBridge.Pop.QuietSlots
open A156.G2.ClipBridge.Pop.Parcel

variable {p : Position} {t : Mark} {k : Tilt} {c : Ticket p} {A : Type}

theorem single (h : Valid t c k) (g : Fin 2) (x : Root)
    (w : Parcel.Mask) (m j : Nat) :
    (seatLaw p).run (fun u => ind (c.test u.1) * page g x (includeSeat g x t u w) m j) ≤
      c.bill * next p k (page g x w) m j := by
  rw [← quote_eq]
  simp only [seatLaw,joint,Mean.bind,Mean.point,includeSeat,Mean.scale]
  exact h.apply (addOne g x w m j) (effect g x w m j) (coarse_next g x w m j)
    (value_pos g x w m j _)

theorem next_le (p : Position) (k : Tilt) (v w : Parcel.Grid)
    (h : ∀ m j, v m j ≤ w m j) : ∀ m j, next p k v m j ≤ next p k w m j := by
  intro m j
  unfold next
  split
  · exact h _ _
  · have a := valid p k
    exact Unvisited.plus
      (Rat.mul_le_mul_of_nonneg_left (h m j) (by grind))
      (Rat.mul_le_mul_of_nonneg_left (h m (j+1)) a.1)

theorem next_scale (p : Position) (a : Tilt) (v : Parcel.Grid) (r : Rat) (m j : Nat) :
    next p a (fun i l => r * v i l) m j = r * next p a v m j := by
  unfold next
  split
  · rfl
  · rw [harvest _ r,harvest (rate p a) r,← Rat.mul_add]

theorem next_mean (p : Position) (a : Tilt) (μ : Mean A)
    (f : A → Parcel.Grid) (m j : Nat) :
    next p a (fun i l => μ.run (fun u => f u i l)) m j =
      μ.run (fun u => next p a (f u) m j) := by
  by_cases e : a = .same <;> simp [next,e,Mean.add,Mean.scale]

theorem next_weight (p : Position) (a : Tilt) (μ : Mean A)
    (w : A → Rat) (f : A → Parcel.Grid) (m j : Nat) :
    next p a (fun i l => μ.run (fun u => w u * f u i l)) m j =
      μ.run (fun u => w u * next p a (f u) m j) := by
  rw [next_mean p a μ (fun u m j => w u * f u m j)]
  simp only [next_scale]

end

end A156.G2.ClipBridge.Pop.LowerRoots
end

-- A156LowerRootsSum
section
/-!
# Moving a rate past the remaining independent paths and their ranks
-/
namespace A156.G2.ClipBridge.Pop.LowerRoots
noncomputable section
open scoped Classical
open A156.Tail A156.Partition A156.Sampling
open A156.G2.ClipBridge.Pop.Excursion
open A156.G2.ClipBridge.Pop.Crown
open A156.G2.ClipBridge.Pop.Crown.Volumes
open A156.C4 (ratSum)
open A156.G2.Lift (mean_comm_ratSum mean_comm_uniform)
open A156.G2.ClipBridge.Pop.LeafPair
open A156.G2.ClipBridge.Pop.QuietSlots
open A156.G2.ClipBridge.Pop.Parcel

variable {p : Position} {q : Nat} {t : Mark} {k : Tilt}

theorem split_charge (g : Fin 2) (x : Root) (C : Fin (q+1) → Ticket p)
    (h : Valid t (C 0) k) (m j : Nat) :
    roundFee g x t C m j ≤ (C 0).bill *
      next p k (roundFee g x t (rest C)) m j := by
  rw [split_round]
  unfold roundFee
  rw [next_weight p k _ _ (fun H => page g x (remaining g x t H)),← Mean.scale]
  apply Mean.mono
  intro H
  rw [harvest (C 0).bill]
  exact Rat.mul_le_mul_of_nonneg_left (single h _ _ _ _ _)
    (by unfold ind; split <;> decide)

theorem mean (C : Fin (q+1) → Ticket p) (h : Valid t (C 0) k) (m j : Nat) :
    roundAvg t C m j ≤ (C 0).bill * next p k (roundAvg t (rest C)) m j := by
  unfold roundAvg
  rw [next_mean p k _ (fun x => roundFee _ x _ (rest C)),← Mean.scale]
  exact Mean.mono _ fun x => split_charge _ x C h m j

def applyAll (p : Position) : (n : Nat) → (Fin n → Tilt) → Parcel.Grid → Parcel.Grid
  | 0,_,f => f
  | n+1,k,f => next p (k 0) (applyAll p n (rest k) f)

theorem combined (C : Fin q → Ticket p) (r : Fin q → Tilt)
    (a : ∀ i, Valid t (C i) (r i)) (f : Parcel.Grid)
    (s : ∀ m j, curve (parity t.leaf) m j ≤ f m j) :
    ∀ m j, roundAvg t C m j ≤ Parcel.amount C * applyAll p q r f m j := by
  induction q with
  | zero =>
    intro m j
    rw [empty_round,Parcel.amount,product,applyAll,Rat.one_mul]
    exact s m j
  | succ q ih =>
    intro m j
    refine Rat.le_trans (mean C (a 0) m j) ?_
    have z := next_le p (r 0) _ _ (ih (rest C) (rest r) (fun i => a i.succ)) m j
    rw [next_scale] at z
    rw [Parcel.amount,product,applyAll,Rat.mul_assoc]
    exact Rat.mul_le_mul_of_nonneg_left z (a 0).nonneg

end

end A156.G2.ClipBridge.Pop.LowerRoots
end

-- A156LowerRootsResult
section
/-!
# A joint probability bound with date-sensitive root prices
-/
namespace A156.G2.ClipBridge.Pop.LowerRoots
noncomputable section
open scoped Classical
open A156.Tail A156.Partition A156.Sampling
open A156.G2.ClipBridge.Pop.Excursion
open A156.G2.ClipBridge.Pop.Crown
open A156.G2.ClipBridge.Pop.Crown.Volumes
open A156.C4 (ratSum)
open A156.G2.Lift (mean_comm_ratSum mean_comm_uniform)
open A156.G2.ClipBridge.Pop.LeafPair
open A156.G2.ClipBridge.Pop.QuietSlots
open A156.G2.ClipBridge.Pop.Parcel

variable {p : Position} {q : Nat}

def cost (p : Position) (g : Fin 2) (C : Fin q → Ticket p) (r : Fin q → Tilt) :=
  Parcel.amount C * applyAll p q r (dyadic g) 0 0

theorem first (t : Mark) (C : Fin q → Ticket p) (r : Fin q → Tilt)
    (h : ∀ i, Valid t (C i) (r i)) :
    feeFor t C ≤ cost p (parity t.leaf) C r := by
  rw [fee_round]
  exact combined C r h _ (step_bound _) 0 0

theorem result :
    ∀ (p : Position) (q : Nat) (a : Path p) (C : Fin q → Ticket p)
      (r : Fin q → Tilt) (R : (Fin (q+1) → Color) → Prop),
      (∀ i, Valid (cursor a) (C i) (r i)) →
      jointEvent a C R ≤
        cost p (parity (cursor a).leaf) C r * (shades.iid (q+1)).prob R :=
  fun _ _ a C r R h => by
    rw [Parcel.separate]
    exact Rat.mul_le_mul_of_nonneg_right (first (cursor a) C r h) (Mean.nonneg _ _)

end

end A156.G2.ClipBridge.Pop.LowerRoots
end
end
-- Module Candidate.Scheme.Kit.A156CapLinkShiftOrder
section

-- SPDX-License-Identifier: Apache-2.0
/-!
# Two positive mixtures suffice for all dated root charges

The two root shifts with the verified dyadic table cover
every possible positive shift at a first contact. Their action on
the table commutes. The zero shift is accounted for separately.

The definitions and rank books are due to the Camus A156 contributors.
-/

-- A156FlowRanksWeights
section
/-!
# Interpolating between the two original root rates
-/
namespace A156.G2.ClipBridge.Pop.FlowRanks
noncomputable section
open scoped Classical
open A156.Tail A156.Partition A156.Sampling
open A156.G2.ClipBridge.Pop.Excursion
open A156.G2.ClipBridge.Pop.LeafPair
open A156.G2.ClipBridge.Pop.Parcel
open A156.G2.ClipBridge.Pop.Uptake (tint repeatTint ordered rawGrid)
open A156.G2.ClipBridge.Pop.LowerRoots

def part : Tilt → Rat
  | .usual => 1/1000
  | .twice => 1/3
  | .peak => 1
  | _ => 0

def shifted : Tilt → Prop
  | .usual | .twice | .peak => True
  | _ => False

theorem part_valid : ∀ k, 0 ≤ 1 - part k ∧ 0 ≤ part k := by
  intro k
  cases k <;> decide +kernel

def share (k : Tilt) (x y : Rat) := (1-part k)*x + part k*y

theorem share_nonneg {x y : Rat} (k : Tilt) (a : 0 ≤ x) (b : 0 ≤ y) :
    0 ≤ share k x y :=
  Rat.add_nonneg (Rat.mul_nonneg (part_valid k).1 a) (Rat.mul_nonneg (part_valid k).2 b)

theorem share_le {x y z w : Rat} (k : Tilt) (a : x ≤ z) (b : y ≤ w) :
    share k x y ≤ share k z w :=
  Unvisited.plus (Rat.mul_le_mul_of_nonneg_left a (part_valid k).1)
    (Rat.mul_le_mul_of_nonneg_left b (part_valid k).2)

theorem rates (p : Position) (k : Tilt) (h : shifted k) :
    rate p k = share k (blend p false) (blend p true) ∧
      1-rate p k = share k (1-blend p false) (1-blend p true) := by
  have w : owners p = 16 ∨ owners p = 32 ∨ owners p = 64 := by
    unfold owners arity
    split <;> split <;> decide
  unfold rate QuietSlots.quote share blend LeafPair.bias LeafPair.base
  cases k <;> try contradiction
  all_goals rcases w with w|w|w <;> rw [w] <;> decide +kernel

end

end A156.G2.ClipBridge.Pop.FlowRanks
end

-- A156FlowRanksRotate
section
/-!
# Commuting one dated charge with all ordinary root shifts
-/
namespace A156.G2.ClipBridge.Pop.FlowRanks
noncomputable section
open scoped Classical
open A156.Tail A156.Partition A156.Sampling
open A156.G2.ClipBridge.Pop.Excursion
open A156.G2.ClipBridge.Pop.LeafPair
open A156.G2.ClipBridge.Pop.Parcel
open A156.G2.ClipBridge.Pop.Uptake (tint repeatTint ordered rawGrid)
open A156.G2.ClipBridge.Pop.LowerRoots

local instance rkMulA : Std.Associative (α:=Rat) (· * ·) := ⟨Rat.mul_assoc⟩
local instance rkMulC : Std.Commutative (α:=Rat) (· * ·) := ⟨Rat.mul_comm⟩
local instance rkAddA : Std.Associative (α:=Rat) (· + ·) := ⟨Rat.add_assoc⟩
local instance rkAddC : Std.Commutative (α:=Rat) (· + ·) := ⟨Rat.add_comm⟩
variable {k : Tilt}

theorem share_formula (p : Position) (u : shifted k) (f : Parcel.Grid) (m j : Nat) :
    LowerRoots.next p k f m j =
      share k (tint p false f m j) (tint p true f m j) := by
  have a : k ≠ .same := by intro h; subst k; exact u
  obtain ⟨h,e⟩ := rates p k u
  rw [LowerRoots.next,if_neg a,e,h]
  simp only [share,tint,move,Rat.add_mul,Rat.mul_add]
  ac_rfl

theorem commute (p : Position) (k : Tilt) (z : Bool) (f : Parcel.Grid) :
    tint p z (LowerRoots.next p k f) = LowerRoots.next p k (tint p z f) := by
  funext i j
  by_cases e : k = .same
  · simp only [tint,move,LowerRoots.next,e,if_true]
  simp only [tint,move,LowerRoots.next,if_neg e,Rat.mul_add]
  ac_rfl

theorem repeat_next (p : Position) (k : Tilt) (z : Bool) (n : Nat) (f : Parcel.Grid) :
    repeatTint p z n (LowerRoots.next p k f) = LowerRoots.next p k (repeatTint p z n f) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [repeatTint,ih,commute,repeatTint]

theorem ordered_next (p : Position) (k : Tilt) (b h : Nat) (f : Parcel.Grid) :
    ordered p b h (LowerRoots.next p k f) = LowerRoots.next p k (ordered p b h f) := by
  rw [ordered,ordered,repeat_next,repeat_next]

theorem share_shift (p : Position) (u : shifted k) (b h : Nat)
    (f : Parcel.Grid) (m j : Nat) :
    ordered p b h (LowerRoots.next p k f) m j =
      share k (ordered p (b+1) h f m j) (ordered p b (h+1) f m j) := by
  rw [ordered_next,share_formula p u,Uptake.add_simple,Uptake.add_extra]

end

end A156.G2.ClipBridge.Pop.FlowRanks
end
end
-- Module Candidate.Scheme.Kit.A156CapLinkQuietRanks
section

-- SPDX-License-Identifier: Apache-2.0
/-!
# A scalar upper bound for all first-contact dates

The sufficient array uses three counts. They record ordinary
shifts, boosted shifts and early visits without a root effect.
The conclusion retains all independent rank draws, sites and
repeated observations of each path.

The definitions and rank books are due to the Camus A156 contributors.
-/

-- A156FlowRanksSheet
section
/-!
# A sufficient array indexed by the two mix counts and the early visits
-/
namespace A156.G2.ClipBridge.Pop.FlowRanks
noncomputable section
open scoped Classical
open A156.Tail A156.Partition A156.Sampling
open A156.G2.ClipBridge.Pop.Excursion
open A156.G2.ClipBridge.Pop.LeafPair
open A156.G2.ClipBridge.Pop.Parcel
open A156.G2.ClipBridge.Pop.Uptake (tint repeatTint ordered rawGrid)
open A156.G2.ClipBridge.Pop.LowerRoots

variable {p : Position} {f : Parcel.Grid} {m n : Nat} {a b r : Rat} {k : Tilt}

def Covers (p : Position) (f : Parcel.Grid) (m n : Nat) (a b r : Rat) :=
  ∀ i h e, i+h+e = n → ordered p i h f m 0 ≤ r * a^e * b^h

def sameSlot : Tilt → Nat
  | .same => 1
  | _ => 0

def otherSlot : Tilt → Nat
  | .same | .otherOwner => 0
  | _ => 1

def tariff (a b : Rat) : Tilt → Rat
  | .same | .otherOwner => 1
  | .before => a
  | k => share k 1 b

theorem tariff_nn (x : 0 ≤ a) (y : 0 ≤ b) (k : Tilt) : 0 ≤ tariff a b k := by
  have o : (0 : Rat) ≤ 1 := by decide
  cases k
  · exact o
  · exact o
  · exact x
  all_goals exact share_nonneg _ o y

theorem off (u : k = .otherOwner ∨ k = .before) (p : Position) (f : Parcel.Grid) :
    LowerRoots.next p k f = f := by
  funext i j
  have e : k ≠ .same := by rcases u with u|u <;> rw [u] <;> decide
  have v : rate p k = 0 := by
    have z : boost k = 0 := by rcases u with u|u <;> rw [u] <;> rfl
    rw [rate,z,QuietSlots.quote,Rat.zero_mul,Rat.zero_mul]
  rw [LowerRoots.next,if_neg e,v,show (1 : Rat)-0 = 1 by decide +kernel,Rat.one_mul,
    Rat.zero_mul,Rat.add_zero]

theorem initial (s : Covers p f (m+1) n a b r) :
    Covers p (LowerRoots.next p .same f) m n a b (r * 1) := by
  intro i h e v
  rw [Rat.mul_one,ordered_next]
  exact s i h e v

theorem before (s : Covers p f m (n+1) a b r) :
    Covers p (LowerRoots.next p .before f) m n a b (r * a) := by
  intro i h e v
  rw [off (.inr rfl)]
  have z := s i h (e+1) (by omega)
  rw [Rat.pow_succ,Rat.mul_comm (a^e),← Rat.mul_assoc] at z
  exact z

end

end A156.G2.ClipBridge.Pop.FlowRanks
end

-- A156FlowRanksPreserve
section
/-!
# Preservation of the array one respondent at a time
-/
namespace A156.G2.ClipBridge.Pop.FlowRanks
noncomputable section
open scoped Classical
open A156.Tail A156.Partition A156.Sampling
open A156.G2.ClipBridge.Pop.Excursion
open A156.G2.ClipBridge.Pop.LeafPair
open A156.G2.ClipBridge.Pop.Parcel
open A156.G2.ClipBridge.Pop.Uptake (tint repeatTint ordered rawGrid)
open A156.G2.ClipBridge.Pop.LowerRoots

local instance fsMulA : Std.Associative (α:=Rat) (· * ·) := ⟨Rat.mul_assoc⟩
local instance fsMulC : Std.Commutative (α:=Rat) (· * ·) := ⟨Rat.mul_comm⟩
local instance fsAddA : Std.Associative (α:=Rat) (· + ·) := ⟨Rat.add_assoc⟩
local instance fsAddC : Std.Commutative (α:=Rat) (· + ·) := ⟨Rat.add_comm⟩
variable {p : Position} {f : Parcel.Grid} {m n : Nat} {a b r : Rat} {k : Tilt}

theorem blended (u : shifted k) (s : Covers p f m (n+1) a b r) :
    Covers p (LowerRoots.next p k f) m n a b (r * share k 1 b) := by
  intro i h e v
  rw [share_shift p u]
  refine Rat.le_trans (share_le k (s (i+1) h e (by omega)) (s i (h+1) e (by omega))) ?_
  rw [Rat.pow_succ]
  have w :
      share k (r*a^e*b^h) (r*a^e*(b^h*b)) = r*share k 1 b*a^e*b^h := by
    simp only [share,Rat.mul_one,Rat.mul_add,Rat.add_mul]
    ac_rfl
  rw [w]
  exact Rat.le_refl

theorem step (s : Covers p f (m + sameSlot k) (n + otherSlot k) a b r) :
    Covers p (LowerRoots.next p k f) m n a b (r * tariff a b k) := by
  cases k with
  | same => exact initial s
  | otherOwner =>
    rw [off (.inl rfl),tariff,Rat.mul_one]
    exact s
  | before => exact before s
  | usual => exact blended (k:=.usual) trivial s
  | twice => exact blended (k:=.twice) trivial s
  | peak => exact blended (k:=.peak) trivial s

def count (g : Tilt → Nat) : (q : Nat) → (Fin q → Tilt) → Nat
  | 0,_ => 0
  | q+1,w => g (w 0) + count g q (rest w)

def charge (a b : Rat) {q : Nat} (w : Fin q → Tilt) :=
  product q (fun j => tariff a b (w j))

theorem run {q : Nat} (w : Fin q → Tilt)
    (s : Covers p f (m + count sameSlot q w) (n + count otherSlot q w) a b r) :
    Covers p (applyAll p q w f) m n a b (r * charge a b w) := by
  induction q generalizing m n with
  | zero => rw [charge,product,Rat.mul_one]; exact s
  | succ q ih =>
    rw [count,count,← Nat.add_assoc,← Nat.add_assoc] at s
    have h := step (k:=w 0) (ih (rest w) s)
    rw [applyAll,charge,product,Rat.mul_comm (tariff _ _ _),← Rat.mul_assoc]
    exact h

end

end A156.G2.ClipBridge.Pop.FlowRanks
end

-- A156FlowRanksResult
section
/-!
# A bound for the original law from three scalar parameters
-/
namespace A156.G2.ClipBridge.Pop.FlowRanks
noncomputable section
open scoped Classical
open A156.Tail A156.Partition A156.Sampling
open A156.G2.ClipBridge.Pop.Excursion
open A156.G2.ClipBridge.Pop.LeafPair
open A156.G2.ClipBridge.Pop.Parcel
open A156.G2.ClipBridge.Pop.Uptake (tint repeatTint ordered rawGrid)
open A156.G2.ClipBridge.Pop.LowerRoots

variable {p : Position} {q : Nat} {a b r : Rat} {w : Fin q → Tilt}

def check (p : Position) {q : Nat} (w : Fin q → Tilt) (a b r : Rat) :=
  Covers p rawGrid (count sameSlot q w) (count otherSlot q w) a b r

theorem usable (h : check p w a b r) :
    applyAll p q w rawGrid 0 0 ≤ r * charge a b w := by
  have s := run (p:=p) (m:=0) (n:=0) (f:=rawGrid) (a:=a) (b:=b) (r:=r) w
    (by simpa only [check,Nat.zero_add] using h)
  have v := s 0 0 0 rfl
  rw [Rat.pow_zero,Rat.pow_zero,Rat.mul_one,Rat.mul_one] at v
  exact v

theorem start (t : Mark) (C : Fin q → Ticket p) (v : ∀ i, Valid t (C i) (w i))
    (h : check p w a b r) :
    feeFor t C ≤ Parcel.amount C * (r * charge a b w) := by
  rw [fee_round]
  refine Rat.le_trans (combined C w v rawGrid (Uptake.dominated _) 0 0)
    (Rat.mul_le_mul_of_nonneg_left (usable h) ?_)
  exact product_nonneg q _ fun i => (v i).nonneg

theorem result :
    ∀ (p : Position) (q : Nat) (z : Path p) (C : Fin q → Ticket p)
      (w : Fin q → Tilt) (R : (Fin (q+1) → Color) → Prop) (a b r : Rat),
      (∀ i, Valid (cursor z) (C i) (w i)) → check p w a b r →
      jointEvent z C R ≤
        Parcel.amount C * (r * charge a b w) * (shades.iid (q+1)).prob R :=
  fun _ _ z C _ R _ _ _ h v => by
    rw [Parcel.separate]
    exact Rat.mul_le_mul_of_nonneg_right (start (cursor z) C h v) (Mean.nonneg _ _)

end

end A156.G2.ClipBridge.Pop.FlowRanks
end
end
-- Module Candidate.Scheme.Kit.A156CapLinkEarlyGrid
section

-- SPDX-License-Identifier: Apache-2.0
/-!
# An exact integer test for the discounted roots

The two rates are positive multiples of 1/65536. Evaluate
the array with the original packed root counts, round up each
scaled entry and use their maximum for the initial charge.
The bound applies to arbitrary data from the fixed books.

The definitions and rank books are due to the Camus A156 contributors.
-/

-- A156ScaledRootsUnits
section
/-!
# Scaled first-contact multipliers with exact denominators
-/
namespace A156.G2.ClipBridge.Pop.ScaledRoots
noncomputable section
open scoped Classical
open A156.Tail A156.Partition A156.Sampling
open A156.G2.ClipBridge.Pop.Excursion
open A156.G2.ClipBridge.Pop.Uptake (high ordered rawGrid numerator divisor denomFor)
open A156.G2.ClipBridge.Pop.LowerRoots
open A156.G2.ClipBridge.Pop.FlowRanks (Covers)

local instance scMulA : Std.Associative (α:=Rat) (· * ·) := ⟨Rat.mul_assoc⟩
local instance scMulC : Std.Commutative (α:=Rat) (· * ·) := ⟨Rat.mul_comm⟩
local instance scAddA : Std.Associative (α:=Rat) (· + ·) := ⟨Rat.add_assoc⟩
local instance scAddC : Std.Commutative (α:=Rat) (· + ·) := ⟨Rat.add_comm⟩

def scale : Nat := 65536
def read (x : Nat) : Rat := (x : Rat) * unit scale
def read64 (x : Nat) : Rat := (x : Rat) * unit (2^64)

theorem clear (x : Nat) : read x * (scale : Rat) = x := by
  rw [read,unit,Rat.mul_assoc,Rat.inv_mul_cancel _
    (Rat.ne_of_gt (Rat.natCast_pos.mpr (show 0 < scale by decide))),Rat.mul_one]

theorem clear_pow (x i : Nat) :
    read x ^ i * ((scale^i : Nat) : Rat) = ((x^i : Nat) : Rat) := by
  induction i with
  | zero => rw [Rat.pow_zero,Rat.one_mul,Nat.pow_zero,Nat.pow_zero]
  | succ i ih =>
    rw [Rat.pow_succ,Nat.pow_succ,Nat.pow_succ x,Rat.natCast_mul,Rat.natCast_mul]
    rw [← ih]
    have e := clear x
    exact Eq.trans (show read x ^ i * read x * (((scale^i : Nat) : Rat)*scale) =
      read x ^ i * ((scale^i : Nat) : Rat) * (read x * (scale : Rat)) by ac_rfl)
      (by rw [e])

theorem clear64 (r : Nat) :
    read64 r * ((2^64 : Nat) : Rat) = (r : Rat) := by
  rw [read64,unit,Rat.mul_assoc,Rat.inv_mul_cancel _
    (Rat.ne_of_gt (Rat.natCast_pos.mpr (Nat.two_pow_pos _))),Rat.mul_one]

end

end A156.G2.ClipBridge.Pop.ScaledRoots
end

-- A156ScaledRootsCell
section
/-!
# An integer comparison for each split of the other labels
-/
namespace A156.G2.ClipBridge.Pop.ScaledRoots
noncomputable section
open scoped Classical
open A156.Tail A156.Partition A156.Sampling
open A156.G2.ClipBridge.Pop.Excursion
open A156.G2.ClipBridge.Pop.Uptake (high ordered rawGrid numerator divisor denomFor)
open A156.G2.ClipBridge.Pop.LowerRoots
open A156.G2.ClipBridge.Pop.FlowRanks (Covers)

local instance cuMulA : Std.Associative (α:=Rat) (· * ·) := ⟨Rat.mul_assoc⟩
local instance cuMulC : Std.Commutative (α:=Rat) (· * ·) := ⟨Rat.mul_comm⟩
local instance cuAddA : Std.Associative (α:=Rat) (· + ·) := ⟨Rat.add_assoc⟩
local instance cuAddC : Std.Commutative (α:=Rat) (· + ·) := ⟨Rat.add_comm⟩

def weight (a b e h : Nat) := a^e * b^h

theorem convert (d r a b e h : Nat) :
    ((d*2^64 : Nat) : Rat) * (read64 r * read a ^ e * read b ^ h) *
      ((weight scale scale e h : Nat) : Rat) =
      ((r*(d*weight a b e h) : Nat) : Rat) := by
  have w :
      ((d*2^64 : Nat) : Rat) * (read64 r * read a ^ e * read b ^ h) *
        ((weight scale scale e h : Nat) : Rat) =
        (read64 r * ((2^64 : Nat) : Rat)) * ((d : Rat) *
          ((read a ^ e * ((scale^e : Nat) : Rat)) *
           (read b ^ h * ((scale^h : Nat) : Rat)))) := by
    rw [weight,Rat.natCast_mul,Rat.natCast_mul]
    ac_rfl
  rw [w,clear64,clear_pow,clear_pow]
  simp only [weight,Rat.natCast_mul]

def cell (d m i h e a b : Nat) :=
  Uptake.roundUp (numerator d m i h * weight scale scale e h)
    (d^(i+h) * weight a b e h)

theorem pay (p : Position) (m i h e a b r : Nat) (u : 0 < a) (v : 0 < b)
    (s : i+h ≤ 64) (z : cell (divisor p) m i h e a b ≤ r) :
    ordered p i h rawGrid m 0 ≤ read64 r * read a ^ e * read b ^ h := by
  have d := Uptake.denom_pos p
  have k : 0 < (divisor p)^(i+h) * weight a b e h :=
    Nat.mul_pos (Nat.pow_pos d) (Nat.mul_pos (Nat.pow_pos u) (Nat.pow_pos v))
  have j := Nat.le_trans (Uptake.lower_round _ _ k) (Nat.mul_le_mul_right _ z)
  have w : 0 < weight scale scale e h :=
    Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  apply Rat.le_of_mul_le_mul_left _ (Rat.natCast_pos.mpr (Uptake.denomFor_pos p (i+h)))
  apply Rat.le_of_mul_le_mul_right _ (Rat.natCast_pos.mpr w)
  rw [Uptake.count_eq p m i h s,← Rat.natCast_mul,denomFor,convert]
  exact Rat.natCast_le_natCast.mpr j

end

end A156.G2.ClipBridge.Pop.ScaledRoots
end

-- A156ScaledRootsResult
section
/-!
# A finite upper bound on the entire contact array
-/
namespace A156.G2.ClipBridge.Pop.ScaledRoots
noncomputable section
open scoped Classical
open A156.Tail A156.Partition A156.Sampling
open A156.G2.ClipBridge.Pop.Excursion
open A156.G2.ClipBridge.Pop.Uptake (high ordered rawGrid numerator divisor denomFor)
open A156.G2.ClipBridge.Pop.LowerRoots
open A156.G2.ClipBridge.Pop.FlowRanks (Covers)

def fee (d m n a b : Nat) :=
  high (fun e => high (fun h => cell d m (n-e-h) h e a b) (n-e)) n

theorem covers (p : Position) (m n a b r : Nat) (u : 0 < a) (v : 0 < b)
    (s : n ≤ 64) (z : fee (divisor p) m n a b ≤ r) :
    Covers p rawGrid m n (read a) (read b) (read64 r) := by
  intro i h e k
  apply pay p _ _ _ _ _ _ _ u v (by omega)
  refine Nat.le_trans ?_ z
  unfold fee
  refine Nat.le_trans ?_ (Uptake.high_le _ n e (by omega))
  refine Nat.le_trans ?_ (Uptake.high_le _ (n-e) h (by omega))
  rw [show n-e-h = i by omega]
  exact Nat.le_refl _

theorem result :
    ∀ (p : Position) (q : Nat) (z : Path p) (C : Fin q → Parcel.Ticket p)
      (w : Fin q → Tilt) (R : (Fin (q+1) → Parcel.Color) → Prop) (a b r : Nat),
      (∀ i, Valid (cursor z) (C i) (w i)) →
      0 < a → 0 < b → FlowRanks.count FlowRanks.otherSlot q w ≤ 64 →
      fee (divisor p) (FlowRanks.count FlowRanks.sameSlot q w)
        (FlowRanks.count FlowRanks.otherSlot q w) a b ≤ r →
      Parcel.jointEvent z C R ≤
        Parcel.amount C * (read64 r * FlowRanks.charge (read a) (read b) w) *
          (Parcel.shades.iid (q+1)).prob R :=
  fun p _ _ _ _ _ a b r h u v s t =>
    FlowRanks.result _ _ _ _ _ _ _ _ _ h (covers p _ _ a b r u v s t)

end

end A156.G2.ClipBridge.Pop.ScaledRoots
end
end
-- Module Candidate.Scheme.Kit.A156CapLinkArray16
section

-- SPDX-License-Identifier: Apache-2.0
/-!
# Starting rates for 16 owners

The entries charge every combination of early contacts,
normal contacts and peak contacts through 28 respondents.

The definitions and rank books are due to the Camus A156 contributors.
-/

-- A156EarlyCellsQuote
section
/-!
# Validity of the three entries in a root quotation
-/
namespace A156.G2.ClipBridge.Pop.EarlyCells
noncomputable section
open scoped Classical
open A156.Tail A156.Partition A156.Sampling
open A156.G2.ClipBridge.Pop.Excursion
open A156.G2.ClipBridge.Pop.Uptake (high ordered rawGrid numerator divisor denomFor)
open A156.G2.ClipBridge.Pop.LowerRoots
open A156.G2.ClipBridge.Pop.FlowRanks (Covers)
open A156.G2.ClipBridge.Pop.ScaledRoots (read64)

structure Price where
  early : Nat
  peak : Nat
  start : Nat

def basic : Price := ⟨65536,65536,2^64⟩

def checked (d m n : Nat) (x : Price) :=
  0 < x.early ∧ 0 < x.peak ∧
    ScaledRoots.fee d m n x.early x.peak ≤ x.start

instance (d m n : Nat) (x : Price) : Decidable (checked d m n x) := by
  unfold checked
  infer_instance

def valid (p : Position) (m n : Nat) (x : Price) :=
  Covers p rawGrid m n (ScaledRoots.read x.early) (ScaledRoots.read x.peak) (read64 x.start)

theorem covered (p : Position) (m n : Nat) (x : Price) (h : n ≤ 64)
    (a : checked (divisor p) m n x) : valid p m n x :=
  ScaledRoots.covers p m n x.early x.peak x.start a.1 a.2.1 h a.2.2

theorem basic_cell (p : Position) (m n : Nat) (h : n ≤ 64) :
    valid p m n basic := by
  apply covered p _ _ _ h
  refine ⟨by decide,by decide,?_⟩
  apply Uptake.high_max
  intro e a
  apply Uptake.high_max
  intro k z
  apply Uptake.round_le
  · exact Nat.mul_pos (Nat.pow_pos (Uptake.denom_pos _))
      (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)))
  have r : numerator (divisor p) m (n-e-k) k ≤
      2^64 * divisor p ^ (n-e-k+k) := by
    rw [numerator,Uptake.denomFor,Nat.mul_comm (2^64)]
    exact Nat.sub_le _ _
  rw [← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ r

end

end A156.G2.ClipBridge.Pop.EarlyCells
end

-- A156EarlyCellsLine160
section
/-!
# Sixteen owners and no exact starting address
-/
namespace A156.G2.ClipBridge.Pop.EarlyCells
noncomputable section
open scoped Classical
open A156.Tail A156.Partition A156.Sampling
open A156.G2.ClipBridge.Pop.Excursion
open A156.G2.ClipBridge.Pop.Uptake (high ordered rawGrid numerator divisor denomFor)
open A156.G2.ClipBridge.Pop.LowerRoots
open A156.G2.ClipBridge.Pop.FlowRanks (Covers)
open A156.G2.ClipBridge.Pop.ScaledRoots (read64)

def price16_0 : List Price := [
    ⟨65536,65536,0⟩,
    ⟨32768,262144,253017028697631⟩,
    ⟨32779,192721,688089392897068⟩,
    ⟨39539,165332,1185574472669901⟩,
    ⟨44716,146524,1828029408753062⟩,
    ⟨48188,130638,2647265795932597⟩,
    ⟨50516,120665,3572371736117431⟩,
    ⟨51944,114509,4655789077018520⟩,
    ⟨53319,109130,5880819173497906⟩,
    ⟨54272,105133,7247817494328486⟩,
    ⟨55077,101804,8757004449439602⟩,
    ⟨55831,98874,10408528692401164⟩,
    ⟨56539,96278,12202554725744941⟩,
    ⟨57108,94125,14139378286189829⟩,
    ⟨57579,92296,16219571534015697⟩,
    ⟨58021,90652,18444158586262363⟩,
    ⟨58442,89158,20814820514040797⟩,
    ⟨58791,87876,23334127636783611⟩,
    ⟨59100,86740,26005795833547908⟩,
    ⟨59374,85733,28834962677598269⟩,
    ⟨59646,84798,31828478495100355⟩,
    ⟨59828,84052,35022882042474989⟩,
    ⟨60013,83359,38374879455852378⟩,
    ⟨60173,82753,41921222576922869⟩,
    ⟨60309,82228,45659877925662365⟩,
    ⟨60424,81777,49658933030198025⟩,
    ⟨60506,81436,54037951069234947⟩,
    ⟨60570,81157,58699025492965135⟩,
    ⟨60617,80937,63684134740630055⟩]

theorem price16_0_ok : ∀ j : Fin 29,
    checked 1024 0 j.val (price16_0.getD j.val basic) := by
  decide +kernel

end

end A156.G2.ClipBridge.Pop.EarlyCells
end

-- A156EarlyCellsLine161
section
/-!
# 16 owners with 1 exact initial contacts
-/
namespace A156.G2.ClipBridge.Pop.EarlyCells
noncomputable section
open scoped Classical
open A156.Tail A156.Partition A156.Sampling
open A156.G2.ClipBridge.Pop.Excursion
open A156.G2.ClipBridge.Pop.Uptake (high ordered rawGrid numerator divisor denomFor)
open A156.G2.ClipBridge.Pop.LowerRoots
open A156.G2.ClipBridge.Pop.FlowRanks (Covers)
open A156.G2.ClipBridge.Pop.ScaledRoots (read64)

def price16_1 : List Price := [
    ⟨65536,65536,5651576002974741⟩,
    ⟨32768,244483,23243568250084343⟩,
    ⟨48284,168770,41902712990105625⟩,
    ⟨50701,138057,61575982239182638⟩,
    ⟨52781,121292,82212649734823863⟩,
    ⟨54558,110564,103764196837730628⟩,
    ⟨55905,103373,126184221893003381⟩,
    ⟨56922,98272,149428352952806354⟩,
    ⟨57770,94369,173454166675821865⟩,
    ⟨58454,91330,198221117692654822⟩,
    ⟨59027,88880,223690483160617705⟩,
    ⟨59505,86871,249825326943674547⟩,
    ⟨59930,85162,276590487093105746⟩,
    ⟨60313,83687,303952589264628421⟩,
    ⟨60630,82440,331880087534914349⟩,
    ⟨60917,81341,360343332883571329⟩,
    ⟨61178,80366,389374125528380548⟩,
    ⟨61418,79493,418939052390065896⟩,
    ⟨61608,78746,448966272377459097⟩,
    ⟨61811,78033,479443965572005552⟩,
    ⟨61969,77423,510337044070964537⟩,
    ⟨62145,76829,541640711147713675⟩,
    ⟨62279,76323,573325182961769945⟩,
    ⟨62432,75821,605416573226043285⟩,
    ⟨62545,75396,637875466204522354⟩,
    ⟨62649,75005,670724302928670069⟩,
    ⟨62745,74645,703987984343786422⟩,
    ⟨62865,74276,738012186010346619⟩]

theorem price16_1_ok : ∀ j : Fin 28,
    checked 1024 1 j.val (price16_1.getD j.val basic) := by
  decide +kernel

end

end A156.G2.ClipBridge.Pop.EarlyCells
end

-- A156EarlyCellsLine162
section
/-!
# 16 owners with 2 exact initial contacts
-/
namespace A156.G2.ClipBridge.Pop.EarlyCells
noncomputable section
open scoped Classical
open A156.Tail A156.Partition A156.Sampling
open A156.G2.ClipBridge.Pop.Excursion
open A156.G2.ClipBridge.Pop.Uptake (high ordered rawGrid numerator divisor denomFor)
open A156.G2.ClipBridge.Pop.LowerRoots
open A156.G2.ClipBridge.Pop.FlowRanks (Covers)
open A156.G2.ClipBridge.Pop.ScaledRoots (read64)

def price16_2 : List Price := [
    ⟨65536,65536,687769394312410629⟩,
    ⟨56387,92986,799362530825511962⟩,
    ⟨57561,92950,891550702494780248⟩,
    ⟨59779,87523,914064922822750870⟩,
    ⟨60259,85248,985391034800810584⟩,
    ⟨60712,83325,1055207519794339054⟩,
    ⟨61057,81782,1126345801147031976⟩,
    ⟨61364,80467,1197116561322110779⟩,
    ⟨61670,79292,1266874887947638869⟩,
    ⟨61888,78341,1337497807996344351⟩,
    ⟨62114,77467,1407081495632765115⟩,
    ⟨62322,76690,1476210443990821592⟩,
    ⟨62482,76033,1545676591860304402⟩,
    ⟨62659,75405,1613948539620646701⟩,
    ⟨62792,74874,1682602812421509615⟩,
    ⟨62945,74355,1749990243277987529⟩,
    ⟨63058,73916,1817775733420670360⟩,
    ⟨63162,73516,1885153591209171535⟩,
    ⟨63258,73148,1952118624528723930⟩,
    ⟨63378,72774,2017781226927116059⟩,
    ⟨63461,72461,2083898527264828456⟩,
    ⟨63538,72173,2149590722910491562⟩,
    ⟨63610,71905,2214862317517597472⟩,
    ⟨63677,71656,2279720107926150897⟩,
    ⟨63772,71389,2344173323336204694⟩,
    ⟨63830,71174,2408233758351104717⟩,
    ⟨63885,70973,2471915896408959450⟩]

theorem price16_2_ok : ∀ j : Fin 27,
    checked 1024 2 j.val (price16_2.getD j.val basic) := by
  decide +kernel

end

end A156.G2.ClipBridge.Pop.EarlyCells
end

-- A156EarlyCellsLine163
section
/-!
# 16 owners with 3 exact initial contacts
-/
namespace A156.G2.ClipBridge.Pop.EarlyCells
noncomputable section
open scoped Classical
open A156.Tail A156.Partition A156.Sampling
open A156.G2.ClipBridge.Pop.Excursion
open A156.G2.ClipBridge.Pop.Uptake (high ordered rawGrid numerator divisor denomFor)
open A156.G2.ClipBridge.Pop.LowerRoots
open A156.G2.ClipBridge.Pop.FlowRanks (Covers)
open A156.G2.ClipBridge.Pop.ScaledRoots (read64)

def price16_3 : List Price := [
    ⟨65536,65536,2384154030057903860⟩,
    ⟨61925,76371,2523179951778357487⟩,
    ⟨62191,76338,2647519032988076489⟩,
    ⟨62781,75167,2711998310729564745⟩,
    ⟨62920,74595,2809236347782989088⟩,
    ⟨63047,74081,2905255770755418795⟩,
    ⟨63195,73579,2995575673090497995⟩,
    ⟨63302,73156,3089075746411219282⟩,
    ⟨63401,72771,3181351520967192602⟩,
    ⟨63524,72381,3267607754293752447⟩,
    ⟨63609,72057,3357427672080010777⟩,
    ⟨63687,71758,3446276461892509015⟩,
    ⟨63761,71481,3533778970542771581⟩,
    ⟨63829,71225,3620360866881750727⟩,
    ⟨63893,70987,3705780302282270007⟩,
    ⟨63985,70730,3786039409179536337⟩,
    ⟨64042,70522,3869123445792745209⟩,
    ⟨64095,70329,3951234852878472579⟩,
    ⟨64145,70147,4032304268757370635⟩,
    ⟨64192,69977,4112380201516338219⟩,
    ⟨64236,69817,4191510844856366550⟩,
    ⟨64278,69667,4269611391899957529⟩,
    ⟨64317,69525,4346858113270234619⟩,
    ⟨64355,69391,4423024417495344368⟩,
    ⟨64390,69265,4498424847908462595⟩,
    ⟨64423,69147,4572966810897625603⟩]

theorem price16_3_ok : ∀ j : Fin 26,
    checked 1024 3 j.val (price16_3.getD j.val basic) := by
  decide +kernel

end

end A156.G2.ClipBridge.Pop.EarlyCells
end
end
-- Module Candidate.Scheme.Kit.A156CapLinkArray32
section

-- SPDX-License-Identifier: Apache-2.0
/-!
# Starting rates for 32 owners

The entries charge every combination of early contacts,
normal contacts and peak contacts through 28 respondents.

The definitions and rank books are due to the Camus A156 contributors.
-/

-- A156EarlyCellsLine320
section
/-!
# 32 owners with 0 exact initial contacts
-/
namespace A156.G2.ClipBridge.Pop.EarlyCells
noncomputable section
open scoped Classical
open A156.Tail A156.Partition A156.Sampling
open A156.G2.ClipBridge.Pop.Excursion
open A156.G2.ClipBridge.Pop.Uptake (high ordered rawGrid numerator divisor denomFor)
open A156.G2.ClipBridge.Pop.LowerRoots
open A156.G2.ClipBridge.Pop.FlowRanks (Covers)
open A156.G2.ClipBridge.Pop.ScaledRoots (read64)

def price32_0 : List Price := [
    ⟨65536,65536,0⟩,
    ⟨32768,262144,126508514348816⟩,
    ⟨39115,186127,298529254343521⟩,
    ⟨43806,154598,486674917646687⟩,
    ⟨46801,137535,717022637835669⟩,
    ⟨50243,123203,974251847098356⟩,
    ⟨51834,115725,1271473015444910⟩,
    ⟨53095,110066,1605726176912509⟩,
    ⟨54248,105374,1967296779956312⟩,
    ⟨55146,101709,2374391950339281⟩,
    ⟨55913,98669,2805839661167681⟩,
    ⟨56579,96100,3276949398154437⟩,
    ⟨57165,93895,3783796196203540⟩,
    ⟨57658,92024,4327602182768507⟩,
    ⟨58098,90384,4903384220058788⟩,
    ⟨58493,88933,5516240541729954⟩,
    ⟨58852,87638,6164536122352766⟩,
    ⟨59179,86475,6848313117391751⟩,
    ⟨59450,85466,7573655064453794⟩,
    ⟨59726,84510,8322473263236329⟩,
    ⟨59982,83637,9112943173390495⟩,
    ⟨60220,82837,9939075063551668⟩,
    ⟨60411,82141,10800934703164114⟩,
    ⟨60619,81459,11698604632871872⟩,
    ⟨60783,80868,12632189169657084⟩,
    ⟨60936,80321,13601819833691045⟩,
    ⟨61108,79774,14607661187306469⟩,
    ⟨61240,79303,15649917072148154⟩,
    ⟨61364,78864,16728837226496199⟩]

theorem price32_0_ok : ∀ j : Fin 29,
    checked 2048 0 j.val (price32_0.getD j.val basic) := by
  decide +kernel

end

end A156.G2.ClipBridge.Pop.EarlyCells
end

-- A156EarlyCellsLine321
section
/-!
# 32 owners with 1 exact initial contacts
-/
namespace A156.G2.ClipBridge.Pop.EarlyCells
noncomputable section
open scoped Classical
open A156.Tail A156.Partition A156.Sampling
open A156.G2.ClipBridge.Pop.Excursion
open A156.G2.ClipBridge.Pop.Uptake (high ordered rawGrid numerator divisor denomFor)
open A156.G2.ClipBridge.Pop.LowerRoots
open A156.G2.ClipBridge.Pop.FlowRanks (Covers)
open A156.G2.ClipBridge.Pop.ScaledRoots (read64)

def price32_1 : List Price := [
    ⟨65536,65536,5651576002974741⟩,
    ⟨32768,229733,14447572126529542⟩,
    ⟨49674,162877,23510356373312263⟩,
    ⟨51774,134206,32833300245340910⟩,
    ⟨53896,117773,42409919102218767⟩,
    ⟨55459,107758,52233869220566532⟩,
    ⟨56645,101035,62298944907507235⟩,
    ⟨57578,96208,72599075667438937⟩,
    ⟨58327,92575,83128323432710108⟩,
    ⟨58922,89771,93880879877381070⟩,
    ⟨59444,87484,104851063839402578⟩,
    ⟨59877,85619,116033318880619640⟩,
    ⟨60264,84040,127422211016328910⟩,
    ⟨60581,82724,139012426646961139⟩,
    ⟨60867,81581,150798770724075831⟩,
    ⟨61126,80579,162776165181464602⟩,
    ⟨61362,79690,174939647659958689⟩,
    ⟨61548,78936,187284370551697375⟩,
    ⟨61749,78221,199805600386289265⟩,
    ⟨61904,77612,212498717577620064⟩,
    ⟨62077,77022,225359216546143877⟩,
    ⟨62209,76519,238382706227439825⟩,
    ⟨62361,76021,251564910973707334⟩,
    ⟨62474,75599,264901671850784822⟩,
    ⟨62579,75209,278388948329268922⟩,
    ⟨62677,74848,292022820364436225⟩,
    ⟨62800,74475,305799490855968815⟩,
    ⟨62886,74163,319715288474992609⟩]

theorem price32_1_ok : ∀ j : Fin 28,
    checked 2048 1 j.val (price32_1.getD j.val basic) := by
  decide +kernel

end

end A156.G2.ClipBridge.Pop.EarlyCells
end

-- A156EarlyCellsLine322
section
/-!
# 32 owners with 2 exact initial contacts
-/
namespace A156.G2.ClipBridge.Pop.EarlyCells
noncomputable section
open scoped Classical
open A156.Tail A156.Partition A156.Sampling
open A156.G2.ClipBridge.Pop.Excursion
open A156.G2.ClipBridge.Pop.Uptake (high ordered rawGrid numerator divisor denomFor)
open A156.G2.ClipBridge.Pop.LowerRoots
open A156.G2.ClipBridge.Pop.FlowRanks (Covers)
open A156.G2.ClipBridge.Pop.ScaledRoots (read64)

def price32_2 : List Price := [
    ⟨65536,65536,687769394312410629⟩,
    ⟨60618,80291,743568824864860982⟩,
    ⟨60988,80269,794170816306371147⟩,
    ⟨61812,78548,819717581293866792⟩,
    ⟨62002,77738,858498959734489014⟩,
    ⟨62204,76984,892793326812819555⟩,
    ⟨62390,76308,926087650768367682⟩,
    ⟨62531,75736,961633838864357099⟩,
    ⟨62661,75220,997101003805030431⟩,
    ⟨62811,74716,1030078554411257766⟩,
    ⟨62920,74290,1065490391052253309⟩,
    ⟨63021,73901,1100887402550520427⟩,
    ⟨63147,73507,1133763452220382268⟩,
    ⟨63234,73177,1168962702457684353⟩,
    ⟨63316,72873,1204047955743604018⟩,
    ⟨63392,72591,1239131546797599115⟩,
    ⟨63463,72328,1274173215215613903⟩,
    ⟨63530,72083,1309123830273410770⟩,
    ⟨63625,71819,1341308188568838483⟩,
    ⟨63684,71604,1376088798392516350⟩,
    ⟨63740,71403,1410768875425774081⟩,
    ⟨63793,71214,1445367969701055420⟩,
    ⟨63843,71036,1479905472160101355⟩,
    ⟨63891,70868,1514305826619289473⟩,
    ⟨63936,70709,1548678803789524746⟩,
    ⟨63979,70558,1582944470902061121⟩,
    ⟨64020,70415,1617115547496377183⟩]

theorem price32_2_ok : ∀ j : Fin 27,
    checked 2048 2 j.val (price32_2.getD j.val basic) := by
  decide +kernel

end

end A156.G2.ClipBridge.Pop.EarlyCells
end

-- A156EarlyCellsLine323
section
/-!
# 32 owners with 3 exact initial contacts
-/
namespace A156.G2.ClipBridge.Pop.EarlyCells
noncomputable section
open scoped Classical
open A156.Tail A156.Partition A156.Sampling
open A156.G2.ClipBridge.Pop.Excursion
open A156.G2.ClipBridge.Pop.Uptake (high ordered rawGrid numerator divisor denomFor)
open A156.G2.ClipBridge.Pop.LowerRoots
open A156.G2.ClipBridge.Pop.FlowRanks (Covers)
open A156.G2.ClipBridge.Pop.ScaledRoots (read64)

def price32_3 : List Price := [
    ⟨65536,65536,2384154030057903860⟩,
    ⟨63680,71107,2453641936461601561⟩,
    ⟨63759,71091,2518901454954179542⟩,
    ⟨63938,70766,2567420235935026123⟩,
    ⟨63986,70594,2623700062833619116⟩,
    ⟨64032,70431,2677618057803148745⟩,
    ⟨64075,70278,2729494380404823981⟩,
    ⟨64116,70133,2779258116537651914⟩,
    ⟨64156,69995,2826672704203415125⟩,
    ⟨64193,69865,2873807407469613630⟩,
    ⟨64228,69741,2920787400797974693⟩,
    ⟨64262,69623,2967288402063815057⟩,
    ⟨64295,69511,3013337969348605793⟩,
    ⟨64358,69370,3048392773431292552⟩,
    ⟨64388,69268,3093882923403741719⟩,
    ⟨64416,69170,3139365652467519539⟩,
    ⟨64443,69077,3184531278328673439⟩,
    ⟨64469,68988,3229445127652830599⟩,
    ⟨64494,68902,3274094129403209281⟩,
    ⟨64519,68820,3318177384784605179⟩,
    ⟨64542,68742,3362325769110278502⟩,
    ⟨64564,68666,3406252131438442929⟩,
    ⟨64586,68594,3449653170197982068⟩,
    ⟨64606,68524,3493182874802643435⟩,
    ⟨64626,68457,3536213126822377304⟩,
    ⟨64646,68392,3578748810386761730⟩]

theorem price32_3_ok : ∀ j : Fin 26,
    checked 2048 3 j.val (price32_3.getD j.val basic) := by
  decide +kernel

end

end A156.G2.ClipBridge.Pop.EarlyCells
end
end
-- Module Candidate.Scheme.Kit.A156CapLinkArray64
section

-- SPDX-License-Identifier: Apache-2.0
/-!
# Starting rates for 64 owners

The entries charge every combination of early contacts,
normal contacts and peak contacts through 28 respondents.

The definitions and rank books are due to the Camus A156 contributors.
-/

-- A156EarlyCellsLine640
section
/-!
# 64 owners with 0 exact initial contacts
-/
namespace A156.G2.ClipBridge.Pop.EarlyCells
noncomputable section
open scoped Classical
open A156.Tail A156.Partition A156.Sampling
open A156.G2.ClipBridge.Pop.Excursion
open A156.G2.ClipBridge.Pop.Uptake (high ordered rawGrid numerator divisor denomFor)
open A156.G2.ClipBridge.Pop.LowerRoots
open A156.G2.ClipBridge.Pop.FlowRanks (Covers)
open A156.G2.ClipBridge.Pop.ScaledRoots (read64)

def price64_0 : List Price := [
    ⟨65536,65536,0⟩,
    ⟨32768,262144,63254257174408⟩,
    ⟨44036,178971,137885654453761⟩,
    ⟨47242,146861,217283381566041⟩,
    ⟨49423,130318,309474268313565⟩,
    ⟨51477,119002,406572104741206⟩,
    ⟨53266,110853,513289750439704⟩,
    ⟨54474,105348,625881393729396⟩,
    ⟨55452,101138,747423644350573⟩,
    ⟨56273,97781,877475014270375⟩,
    ⟨56938,95092,1020991767672011⟩,
    ⟨57496,92869,1169276638025877⟩,
    ⟨57991,90965,1325285373193983⟩,
    ⟨58435,89312,1488892340966471⟩,
    ⟨58836,87859,1663894516714256⟩,
    ⟨59174,86612,1846200987893379⟩,
    ⟨59481,85498,2037105801742695⟩,
    ⟨59763,84497,2237962184554731⟩,
    ⟨60022,83590,2447568472763891⟩,
    ⟨60233,82805,2665936898211183⟩,
    ⟨60457,82049,2893078929924604⟩,
    ⟨60666,81353,3129005311451407⟩,
    ⟨60831,80751,3373726101463394⟩,
    ⟨60985,80195,3627250717929880⟩,
    ⟨61160,79640,3889587986144082⟩,
    ⟨61294,79161,4160746190878031⟩,
    ⟨61420,78716,4440733132929099⟩,
    ⟨61568,78260,4729556190307880⟩,
    ⟨61680,77870,5027222384302705⟩]

theorem price64_0_ok : ∀ j : Fin 29,
    checked 4096 0 j.val (price64_0.getD j.val basic) := by
  decide +kernel

end

end A156.G2.ClipBridge.Pop.EarlyCells
end

-- A156EarlyCellsLine641
section
/-!
# 64 owners with 1 exact initial contacts
-/
namespace A156.G2.ClipBridge.Pop.EarlyCells
noncomputable section
open scoped Classical
open A156.Tail A156.Partition A156.Sampling
open A156.G2.ClipBridge.Pop.Excursion
open A156.G2.ClipBridge.Pop.Uptake (high ordered rawGrid numerator divisor denomFor)
open A156.G2.ClipBridge.Pop.LowerRoots
open A156.G2.ClipBridge.Pop.FlowRanks (Covers)
open A156.G2.ClipBridge.Pop.ScaledRoots (read64)

def price64_1 : List Price := [
    ⟨65536,65536,5651576002974741⟩,
    ⟨32768,206495,11303152005949482⟩,
    ⟨50716,154421,14514269157336522⟩,
    ⟨52805,128985,19044832718480133⟩,
    ⟨54749,114231,23640445177034306⟩,
    ⟨56166,105096,28300295861056705⟩,
    ⟨57257,98872,33023582906763157⟩,
    ⟨58108,94384,37809513168318082⟩,
    ⟨58784,91003,42657302128501989⟩,
    ⟨59374,88309,47566173810333492⟩,
    ⟨59835,86189,52535360689757127⟩,
    ⟨60241,84427,57564103609537364⟩,
    ⟨60574,82976,62651651694523906⟩,
    ⟨60901,81693,67797262268473996⟩,
    ⟨61167,80617,73000200772634283⟩,
    ⟨61409,79674,78259740686298179⟩,
    ⟨61599,78879,83575163449564793⟩,
    ⟨61801,78135,88945758388532743⟩,
    ⟨61957,77505,94370822643166674⟩,
    ⟨62130,76900,99849661098076350⟩,
    ⟨62261,76388,105381586316448003⟩,
    ⟨62412,75885,110965918477365377⟩,
    ⟨62523,75460,116601985316753829⟩,
    ⟨62626,75070,122289122072175109⟩,
    ⟨62722,74711,128026671431693195⟩,
    ⟨62842,74342,133813983487023006⟩,
    ⟨62926,74035,139650415691164083⟩,
    ⟨63004,73749,145535332820710528⟩]

theorem price64_1_ok : ∀ j : Fin 28,
    checked 4096 1 j.val (price64_1.getD j.val basic) := by
  decide +kernel

end

end A156.G2.ClipBridge.Pop.EarlyCells
end

-- A156EarlyCellsLine642
section
/-!
# 64 owners with 2 exact initial contacts
-/
namespace A156.G2.ClipBridge.Pop.EarlyCells
noncomputable section
open scoped Classical
open A156.Tail A156.Partition A156.Sampling
open A156.G2.ClipBridge.Pop.Excursion
open A156.G2.ClipBridge.Pop.Uptake (high ordered rawGrid numerator divisor denomFor)
open A156.G2.ClipBridge.Pop.LowerRoots
open A156.G2.ClipBridge.Pop.FlowRanks (Covers)
open A156.G2.ClipBridge.Pop.ScaledRoots (read64)

def price64_2 : List Price := [
    ⟨65536,65536,687769394312410629⟩,
    ⟨62982,73201,715659315767332619⟩,
    ⟨63083,73198,742297554610119858⟩,
    ⟨63346,72705,761596690878267178⟩,
    ⟨63416,72449,784453468493499289⟩,
    ⟨63481,72212,806535897101944870⟩,
    ⟨63574,71953,825363395327551188⟩,
    ⟨63631,71745,845514618578164156⟩,
    ⟨63686,71550,864829530767110374⟩,
    ⟨63737,71366,883563280319945247⟩,
    ⟨63786,71193,901547195520224240⟩,
    ⟨63832,71029,918965294057024807⟩,
    ⟨63876,70875,936146271744672416⟩,
    ⟨63918,70728,953332564463125331⟩,
    ⟨63958,70589,970544725671460460⟩,
    ⟨63995,70458,987972796930476463⟩,
    ⟨64032,70332,1005127325411140150⟩,
    ⟨64066,70213,1022537457727021350⟩,
    ⟨64099,70099,1039874460161618705⟩,
    ⟨64163,69955,1051682829038695321⟩,
    ⟨64193,69852,1069000619427607475⟩,
    ⟨64222,69752,1086286428747234920⟩,
    ⟨64250,69657,1103549293102098825⟩,
    ⟨64277,69566,1120798146522915468⟩,
    ⟨64303,69479,1138041829285585265⟩,
    ⟨64328,69395,1155289096071185227⟩,
    ⟨64352,69315,1172548623978482614⟩]

theorem price64_2_ok : ∀ j : Fin 27,
    checked 4096 2 j.val (price64_2.getD j.val basic) := by
  decide +kernel

end

end A156.G2.ClipBridge.Pop.EarlyCells
end

-- A156EarlyCellsLine643
section
/-!
# 64 owners with 3 exact initial contacts
-/
namespace A156.G2.ClipBridge.Pop.EarlyCells
noncomputable section
open scoped Classical
open A156.Tail A156.Partition A156.Sampling
open A156.G2.ClipBridge.Pop.Excursion
open A156.G2.ClipBridge.Pop.Uptake (high ordered rawGrid numerator divisor denomFor)
open A156.G2.ClipBridge.Pop.LowerRoots
open A156.G2.ClipBridge.Pop.FlowRanks (Covers)
open A156.G2.ClipBridge.Pop.ScaledRoots (read64)

def price64_3 : List Price := [
    ⟨65536,65536,2384154030057903860⟩,
    ⟨64595,68362,2418885649258840272⟩,
    ⟨64627,68345,2451693515892006850⟩,
    ⟨64674,68262,2480761051953662022⟩,
    ⟨64689,68215,2511494792041022524⟩,
    ⟨64703,68169,2541627351661348833⟩,
    ⟨64717,68124,2571009203424401035⟩,
    ⟨64730,68080,2599887614696759324⟩,
    ⟨64743,68038,2628035329002908298⟩,
    ⟨64755,67997,2655791130116701734⟩,
    ⟨64767,67958,2682846379954349842⟩,
    ⟨64779,67919,2709174084076592999⟩,
    ⟨64791,67881,2734747798158104552⟩,
    ⟨64802,67845,2760095318185891841⟩,
    ⟨64813,67809,2784733254449489160⟩,
    ⟨64824,67775,2808638733012755305⟩,
    ⟨64834,67741,2832488355416447677⟩,
    ⟨64844,67708,2855705195113163822⟩,
    ⟨64854,67676,2878691777120193287⟩,
    ⟨64864,67645,2901449688536421121⟩,
    ⟨64873,67614,2924701750212414090⟩,
    ⟨64882,67585,2947739262555261300⟩,
    ⟨64891,67556,2970563622968472233⟩,
    ⟨64900,67528,2993176222631113576⟩,
    ⟨64908,67500,3016321880724683250⟩,
    ⟨64917,67473,3038520474868249740⟩]

theorem price64_3_ok : ∀ j : Fin 26,
    checked 4096 3 j.val (price64_3.getD j.val basic) := by
  decide +kernel

end

end A156.G2.ClipBridge.Pop.EarlyCells
end
end
-- Module Candidate.Scheme.Kit.A156CapLinkVisitPlan
section

-- SPDX-License-Identifier: Apache-2.0
/-!
# The joint probability with the selected rates

The rate checks are discharged. A default unit price covers
four or more exact initial contacts. The bound needs a
valid classification for each respondent.

The definitions and rank books are due to the Camus A156 contributors.
-/

-- A156EarlyCellsLookup
section
/-!
# Complete coverage through twenty-eight respondents
-/
namespace A156.G2.ClipBridge.Pop.EarlyCells
noncomputable section
open scoped Classical
open A156.Tail A156.Partition A156.Sampling
open A156.G2.ClipBridge.Pop.Excursion
open A156.G2.ClipBridge.Pop.Uptake (high ordered rawGrid numerator divisor denomFor)
open A156.G2.ClipBridge.Pop.LowerRoots
open A156.G2.ClipBridge.Pop.FlowRanks (Covers)
open A156.G2.ClipBridge.Pop.ScaledRoots (read64)

def values (d m : Nat) : List Price :=
  if d = 1024 then
    match m with
    | 0 => price16_0
    | 1 => price16_1
    | 2 => price16_2
    | 3 => price16_3
    | _ => []
  else if d = 2048 then
    match m with
    | 0 => price32_0
    | 1 => price32_1
    | 2 => price32_2
    | 3 => price32_3
    | _ => []
  else if d = 4096 then
    match m with
    | 0 => price64_0
    | 1 => price64_1
    | 2 => price64_2
    | 3 => price64_3
    | _ => []
  else []

def lookup (d m n : Nat) : Price := (values d m).getD n basic

theorem via (d m n l : Nat) (L : List Price) (r : n < l) (a : values d m = L)
    (k : ∀ j : Fin l, checked d m j.val (L.getD j.val basic)) :
    checked d m n (lookup d m n) := by
  rw [lookup,a]
  exact k ⟨n,r⟩

theorem table (p : Position) (m n : Nat) (v : m+n ≤ 28) :
    valid p m n (lookup (divisor p) m n) := by
  by_cases h : 4 ≤ m
  · have z (d : Nat) : values d m = [] := by
      obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
      rw [Nat.add_comm]
      unfold values
      split <;> first | rfl | (split <;> first | rfl | split <;> rfl)
    simp only [lookup,z,List.getD,List.getElem?_nil,Option.getD_none]
    exact basic_cell _ _ _ (by omega)
  apply covered p _ _ _ (by omega)
  have w : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by omega
  rcases Uptake.cases_d p with a | a | a <;> rw [a]
  · rcases w with rfl | rfl | rfl | rfl
    · exact via 1024 0 n 29 price16_0 (by omega) rfl price16_0_ok
    · exact via 1024 1 n 28 price16_1 (by omega) rfl price16_1_ok
    · exact via 1024 2 n 27 price16_2 (by omega) rfl price16_2_ok
    · exact via 1024 3 n 26 price16_3 (by omega) rfl price16_3_ok
  · rcases w with rfl | rfl | rfl | rfl
    · exact via 2048 0 n 29 price32_0 (by omega) rfl price32_0_ok
    · exact via 2048 1 n 28 price32_1 (by omega) rfl price32_1_ok
    · exact via 2048 2 n 27 price32_2 (by omega) rfl price32_2_ok
    · exact via 2048 3 n 26 price32_3 (by omega) rfl price32_3_ok
  · rcases w with rfl | rfl | rfl | rfl
    · exact via 4096 0 n 29 price64_0 (by omega) rfl price64_0_ok
    · exact via 4096 1 n 28 price64_1 (by omega) rfl price64_1_ok
    · exact via 4096 2 n 27 price64_2 (by omega) rfl price64_2_ok
    · exact via 4096 3 n 26 price64_3 (by omega) rfl price64_3_ok

end

end A156.G2.ClipBridge.Pop.EarlyCells
end

-- A156EarlyCellsResult
section
/-!
# The chosen rates bound the joint event without a numerical hypothesis
-/
namespace A156.G2.ClipBridge.Pop.EarlyCells
noncomputable section
open scoped Classical
open A156.Tail A156.Partition A156.Sampling
open A156.G2.ClipBridge.Pop.Excursion
open A156.G2.ClipBridge.Pop.Uptake (high ordered rawGrid numerator divisor denomFor)
open A156.G2.ClipBridge.Pop.LowerRoots
open A156.G2.ClipBridge.Pop.FlowRanks (Covers)
open A156.G2.ClipBridge.Pop.ScaledRoots (read64)

def plan (p : Position) {q : Nat} (w : Fin q → Tilt) :=
  lookup (divisor p) (FlowRanks.count FlowRanks.sameSlot q w)
    (FlowRanks.count FlowRanks.otherSlot q w)

theorem count_le (q : Nat) (w : Fin q → Tilt) :
    FlowRanks.count FlowRanks.sameSlot q w + FlowRanks.count FlowRanks.otherSlot q w ≤ q := by
  induction q with
  | zero => exact Nat.le_refl _
  | succ q ih =>
    rw [FlowRanks.count,FlowRanks.count]
    have h := ih (Parcel.rest w)
    have k : FlowRanks.sameSlot (w 0) + FlowRanks.otherSlot (w 0) ≤ 1 := by
      cases w 0 <;> decide
    omega

def price (x : Price) {q : Nat} (w : Fin q → Tilt) :=
  read64 x.start * FlowRanks.charge (ScaledRoots.read x.early) (ScaledRoots.read x.peak) w

theorem result :
    ∀ (p : Position) (q : Nat) (z : Path p) (C : Fin q → Parcel.Ticket p)
      (w : Fin q → Tilt) (R : (Fin (q+1) → Parcel.Color) → Prop),
      (∀ i, Valid (cursor z) (C i) (w i)) → q ≤ 28 →
      Parcel.jointEvent z C R ≤ Parcel.amount C * price (plan p w) w *
        (Parcel.shades.iid (q+1)).prob R :=
  fun p q z C w R h v => FlowRanks.result p q z C w R _ _ _ h
    (table p _ _ (Nat.le_trans (count_le q w) v))

end

end A156.G2.ClipBridge.Pop.EarlyCells
end
end
-- Module Candidate.Scheme.Kit.A156CapLinkBlankTrace
section

-- SPDX-License-Identifier: Apache-2.0
/-!
# An empty history rules out every match

A label that never recorded a step and started away must
stay away through date 38. Its ticket can demand the stronger
event and use the associated root discount.

The definitions and rank books are due to the Camus A156 contributors.
-/

-- A156DatedPlanBlank
section
/-!
# A label without a single entry stayed away at every date
-/
namespace A156.G2.ClipBridge.Pop.DatedPlan
noncomputable section
open scoped Classical
open A156.Tail A156.Partition A156.Sampling
open A156.G2.ClipBridge.Pop.Excursion
open A156.G2.ClipBridge.Pop.Outcomes
open A156.G2.ClipBridge.Pop.Journal
open A156.G2.ClipBridge.Pop.Parcel
open A156.G2.ClipBridge.Pop.LeafPair
open A156.G2.ClipBridge.Pop.Landing
open A156.G2.ClipBridge.Pop.LowerRoots

variable {p : Position} {q : Nat} {t : Mark} {m : Trace q} {j : Fin q} {i n : Nat}

theorem inactive (h : ¬m.active i j) (v : entries t m j n i = []) :
    ∀ l, i ≤ l → l ≤ i+n → ¬m.active l j := by
  induction n generalizing i with
  | zero =>
    intro l a b
    rw [show l = i by omega]
    exact h
  | succ n ih =>
    intro l a b
    by_cases k : i = l
    · subst l
      exact h
    rw [entries] at v
    rcases Journal.form h t with ⟨r,z⟩|⟨s,r,_⟩
    · rw [r] at v
      exact ih z v l (by omega) (by omega)
    · rw [r] at v
      contradiction

theorem dry {a : Path p} {H : Fin q → Path p} (c : same_site a H m)
    (h : ¬m.active 0 j) (v : entries (cursor a) m j 38 0 = []) :
    Unvisited.blank (cursor a) (H j) := by
  intro i r
  have z := inactive h v i (Nat.zero_le _) r
  rw [c.current i r] at z
  exact z

end

end A156.G2.ClipBridge.Pop.DatedPlan
end

-- A156DatedPlanPapers
section
/-!
# Tickets for all unobserved and observed respondents
-/
namespace A156.G2.ClipBridge.Pop.DatedPlan
noncomputable section
open scoped Classical
open A156.Tail A156.Partition A156.Sampling
open A156.G2.ClipBridge.Pop.Excursion
open A156.G2.ClipBridge.Pop.Outcomes
open A156.G2.ClipBridge.Pop.Journal
open A156.G2.ClipBridge.Pop.Parcel
open A156.G2.ClipBridge.Pop.LeafPair
open A156.G2.ClipBridge.Pop.Landing
open A156.G2.ClipBridge.Pop.LowerRoots

variable {p : Position} {q : Nat} {t : Mark} {m : Trace q} {j : Fin q}

def entry (p : Position) (t : Mark) : List Step → Ticket p
  | [] => noSite p t
  | s::l => sideSlot p t s.time (s.site.getD 0) s.bit l

def firstLevel : List Step → Tilt
  | [] => .usual
  | s::_ => level s.time

def data (p : Position) (t : Mark) (m : Trace q) (b : Choice q) (j : Fin q) :=
  if m.active 0 j then startSlot p t (rawFor t (b j)) (entries t m j 38 0)
  else entry p t (entries t m j 38 0)

def initial (b : Bool) : Tilt := if b then .otherOwner else .same

def labels (t : Mark) (m : Trace q) (b : Choice q) (j : Fin q) :=
  if m.active 0 j then initial (b j) else firstLevel (entries t m j 38 0)

theorem cert (h : t.owner < owners p) (m : Trace q) (b : Choice q) (j : Fin q) :
    Valid t (data p t m b j) (labels t m b j) := by
  rw [data,labels]
  have a := Journal.ordered t m j (n:=38) (i:=0) (by decide) 0 (by decide)
  split
  · have z : initial (b j) = initialTilt t (rawFor t (b j)) := by
      simp only [initial,initialTilt,raw_eq]
      cases b j <;> rfl
    rw [z]
    exact LowerRoots.address p t a (residue t _)
  next w =>
    cases e : entries t m j 38 0 with
    | nil => exact none_seen p h
    | cons s l =>
      rw [e] at a
      obtain ⟨y,f,g⟩ := Journal.first w e
      rw [entry,f]
      exact at_contact p h a.2.1 g _ a.2.2

theorem add_blank {a : Path p} {H : Fin q → Path p} {b : Choice q} (c : same_site a H m)
    (v : tests (tickets p (cursor a) m b) H) : tests (data p (cursor a) m b) H := by
  intro j
  have h := v j
  rw [tickets] at h
  rw [data]
  split
  next z => rw [if_pos z] at h; exact h
  next z =>
    rw [if_neg z] at h
    cases e : entries (cursor a) m j 38 0 with
    | nil => exact dry c z e
    | cons s l => rw [e] at h; exact h

end

end A156.G2.ClipBridge.Pop.DatedPlan
end

-- A156DatedPlanNumbers
section
/-!
# Exact and nonstarting counts for calendar labels
-/
namespace A156.G2.ClipBridge.Pop.DatedPlan
noncomputable section
open scoped Classical
open A156.Tail A156.Partition A156.Sampling
open A156.G2.ClipBridge.Pop.Excursion
open A156.G2.ClipBridge.Pop.Outcomes
open A156.G2.ClipBridge.Pop.Journal
open A156.G2.ClipBridge.Pop.Parcel
open A156.G2.ClipBridge.Pop.LeafPair
open A156.G2.ClipBridge.Pop.Landing
open A156.G2.ClipBridge.Pop.LowerRoots

variable {q : Nat}

theorem slot (l : List Step) :
    FlowRanks.sameSlot (firstLevel l) = 0 ∧ FlowRanks.otherSlot (firstLevel l) = 1 := by
  cases l with
  | nil => exact ⟨rfl,rfl⟩
  | cons s r =>
    rw [firstLevel,level]
    split
    · exact ⟨rfl,rfl⟩
    split
    · exact ⟨rfl,rfl⟩
    split <;> exact ⟨rfl,rfl⟩

theorem sums (g : Tilt → Nat) (v : Fin q → Tilt) :
    FlowRanks.count g q v = Journal.sum q (fun i => g (v i)) := by
  induction q with
  | zero => rfl
  | succ q ih => rw [FlowRanks.count,Journal.sum,ih]; rfl

theorem counts (t : Mark) (m : Trace q) (b : Choice q) :
    let w := labels t m b
    FlowRanks.count FlowRanks.sameSlot q w = Outcomes.count (actual (m.active 0) b) ∧
    FlowRanks.count FlowRanks.otherSlot q w = q - Outcomes.count (m.active 0) := by
  dsimp only
  rw [sums,sums,← Landing.opposite,← groups,← groups]
  constructor
  · apply congrArg (Journal.sum q)
    funext i
    by_cases k : m.active 0 i
    · cases v : b i <;> simp [labels,k,v,Landing.actual,initial,FlowRanks.sameSlot]
    · simp [labels,k,(slot _).1,Landing.actual]
  · apply congrArg (Journal.sum q)
    funext i
    by_cases k : m.active 0 i
    · cases v : b i <;> simp [labels,k,v,initial,FlowRanks.otherSlot]
    · simp [labels,k,(slot _).2]

def book (p : Position) (x : Group q) (b : Choice q) :=
  EarlyCells.lookup (Uptake.divisor p) (Outcomes.count (actual x b)) (q-Outcomes.count x)

theorem chosen (p : Position) (t : Mark) (m : Trace q) (b : Choice q) :
    EarlyCells.plan p (labels t m b) = book p (m.active 0) b := by
  obtain ⟨h,z⟩ := counts t m b
  rw [EarlyCells.plan,h,z]
  rfl

end

end A156.G2.ClipBridge.Pop.DatedPlan
end
end
-- Module Candidate.Scheme.Kit.A156CapLinkContactClass
section

-- SPDX-License-Identifier: Apache-2.0
/-!
# Separating the initial price from the first contact

For each nonstarting label factor out the price for never
meeting. On the date of the first contact a single correction
restores the full contact charge. This identity is exact.

The definitions and rank books are due to the Camus A156 contributors.
-/

-- A156DatedPlanPayment
section
/-!
# Factoring out the charge for no contact
-/
namespace A156.G2.ClipBridge.Pop.DatedPlan
noncomputable section
open scoped Classical
open A156.Tail A156.Partition A156.Sampling
open A156.G2.ClipBridge.Pop.Excursion
open A156.G2.ClipBridge.Pop.Outcomes
open A156.G2.ClipBridge.Pop.Journal
open A156.G2.ClipBridge.Pop.Parcel
open A156.G2.ClipBridge.Pop.LeafPair
open A156.G2.ClipBridge.Pop.Landing
open A156.G2.ClipBridge.Pop.LowerRoots

variable {p : Position} {q : Nat} {t : Mark} {m : Trace q} {j : Fin q}

def quote (x : EarlyCells.Price) (z : Tilt) :=
  FlowRanks.tariff (ScaledRoots.read x.early) (ScaledRoots.read x.peak) z

def untouchedCost (x : EarlyCells.Price) := QuietSlots.discount * quote x .usual

theorem nn_read (a : Nat) : 0 ≤ ScaledRoots.read a :=
  Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt (unit_pos (by decide)))

theorem quote_nn (x : EarlyCells.Price) (r : Tilt) : 0 ≤ quote x r :=
  FlowRanks.tariff_nn (nn_read _) (nn_read _) r

theorem positive (x : EarlyCells.Price) : 0 < untouchedCost x := by
  apply Rat.mul_pos QuietSlots.discount_pos
  change (0 : Rat) < (1-1/1000)*1 + 1/1000 * ScaledRoots.read x.peak
  have v : (0 : Rat) < (1-1/1000)*1 := by decide +kernel
  have w : (0 : Rat) ≤ 1/1000 * ScaledRoots.read x.peak :=
    Rat.mul_nonneg (by decide +kernel) (nn_read _)
  grind

def correction (x : EarlyCells.Price) (i : Nat) := quote x (level i) / untouchedCost x

def adjustment (x : EarlyCells.Price) : Stamp → List Step → Rat
  | none,s::_ => correction x s.time
  | _,_ => 1

theorem restore (x : EarlyCells.Price) (i : Nat) :
    untouchedCost x * correction x i = quote x (level i) := by
  rw [correction,Rat.mul_comm,Rat.div_mul_cancel (Rat.ne_of_gt (positive _))]

theorem initial_cost (x : EarlyCells.Price) (b : Bool) : quote x (initial b) = 1 := by
  cases b <;> rfl

theorem price_off (x : EarlyCells.Price) (p : Position) (h : ¬m.active 0 j) (t : Mark) :
    let l := entries t m j 38 0
    (entry p t l).bill * quote x (firstLevel l) =
      untouchedCost x * (entryFee none l * adjustment x none l) := by
  dsimp only
  cases e : entries t m j 38 0 with
  | nil =>
    simp only [adjustment,entryFee,Rat.mul_one]
    rfl
  | cons s l =>
    have v := off_bill p h t
    rw [e] at v
    rw [firstLevel,adjustment,← v,Rat.mul_comm (off _ _ _).bill,
      ← Rat.mul_assoc,restore,Rat.mul_comm]
    rfl

end

end A156.G2.ClipBridge.Pop.DatedPlan
end

-- A156DatedPlanOpening
section
/-!
# Using the unit quotation for large initial groups, including aliases
-/
namespace A156.G2.ClipBridge.Pop.DatedPlan
noncomputable section
open scoped Classical
open A156.Tail A156.Partition A156.Sampling
open A156.G2.ClipBridge.Pop.Excursion
open A156.G2.ClipBridge.Pop.Outcomes
open A156.G2.ClipBridge.Pop.Journal
open A156.G2.ClipBridge.Pop.Parcel
open A156.G2.ClipBridge.Pop.LeafPair
open A156.G2.ClipBridge.Pop.Landing
open A156.G2.ClipBridge.Pop.LowerRoots

variable {p : Position} {q : Nat} {t : Mark} {m : Trace q} {j : Fin q}

def selected (p : Position) (x : Group q) (b : Choice q) : EarlyCells.Price :=
  if Outcomes.count x < 4 then book p x b else EarlyCells.basic

theorem covered (p : Position) (t : Mark) (m : Trace q) (b : Choice q) (h : q ≤ 28) :
    let w := labels t m b
    let v := selected p (m.active 0) b
    FlowRanks.check p w (ScaledRoots.read v.early) (ScaledRoots.read v.peak)
      (ScaledRoots.read64 v.start) := by
  dsimp only [selected]
  have u := Nat.le_trans (EarlyCells.count_le _ (labels t m b)) h
  split
  · rw [← chosen p t]
    exact EarlyCells.table _ _ _ u
  · unfold FlowRanks.check
    exact EarlyCells.basic_cell _ _ _ (by omega)

def separate (r : EarlyCells.Price) (m : Trace q) (j : Fin q) (t : Mark) :=
  Journal.price m j 38 0 (origin (m.active 0) j) *
    adjustment r (origin (m.active 0) j) (entries t m j 38 0)

theorem one (x : EarlyCells.Price) (p : Position) (t : Mark) (m : Trace q) (b : Choice q)
    (j : Fin q) :
    (data p t m b j).bill * quote x (labels t m b j) =
      ((if m.active 0 j then LeafPair.base p else 1) *
        (if ¬m.active 0 j then untouchedCost x else 1)) * separate x m j t := by
  rw [data,labels,separate,origin,exact_fee _ t]
  by_cases h : m.active 0 j
  · rw [if_pos h,if_pos h,if_pos h,if_pos h,if_neg (not_not_intro h),
      initial_cost,Rat.mul_one,Rat.mul_one]
    rw [show adjustment x (some 0) (entries t m j 38 0) = 1 from rfl,Rat.mul_one]
    rfl
  · simp only [h,if_false,not_false_eq_true,if_true,Rat.one_mul]
    exact price_off _ _ h _

end

end A156.G2.ClipBridge.Pop.DatedPlan
end

-- A156DatedPlanCost
section
/-!
# The chronological local charge for a label
-/
namespace A156.G2.ClipBridge.Pop.DatedPlan
noncomputable section
open scoped Classical
open A156.Tail A156.Partition A156.Sampling
open A156.G2.ClipBridge.Pop.Excursion
open A156.G2.ClipBridge.Pop.Outcomes
open A156.G2.ClipBridge.Pop.Journal
open A156.G2.ClipBridge.Pop.Parcel
open A156.G2.ClipBridge.Pop.LeafPair
open A156.G2.ClipBridge.Pop.Landing
open A156.G2.ClipBridge.Pop.LowerRoots

variable {p : Position} {q : Nat} {t : Mark} {m : Trace q} {j : Fin q}

def factor (x : EarlyCells.Price) (i : Nat) (k : Stamp) (a : Action) : Rat :=
  if k = none ∧ a ≠ .quiet then correction x i else 1

def unitCost (x : EarlyCells.Price) (i : Nat) (k : Stamp) (a : Action) :=
  Journal.rate i k a * factor x i k a

def steps (x : EarlyCells.Price) (m : Trace q) (j : Fin q) : Nat → Nat → Stamp → Rat
  | 0,_,_ => 1
  | n+1,i,k => unitCost x i k (action m i j) *
      steps x m j n (i+1) (Journal.next i k (action m i j))

theorem unit_nn (x : EarlyCells.Price) (i : Nat) (k : Stamp) (a : Action) :
    0 ≤ unitCost x i k a := by
  refine Rat.mul_nonneg (Rat.le_of_lt (rate_pos _ _ _)) ?_
  rw [factor]
  split
  · rw [correction,Rat.div_def]
    exact Rat.mul_nonneg (quote_nn _ _) (Rat.le_of_lt (Rat.inv_pos.mpr (positive _)))
  · decide

theorem steps_nn (x : EarlyCells.Price) (m : Trace q) (j : Fin q) (n i : Nat) (k : Stamp) :
    0 ≤ steps x m j n i k := by
  induction n generalizing i k with
  | zero => rw [steps]; decide
  | succ n ih => rw [steps]; exact Rat.mul_nonneg (unit_nn _ _ _ _) (ih _ _)

theorem exact_steps (x : EarlyCells.Price) (m : Trace q) (j : Fin q) (n i : Nat)
    (k : Stamp) (t : Mark) :
    Journal.price m j n i k * adjustment x k (entries t m j n i) = steps x m j n i k := by
  induction n generalizing i k with
  | zero => cases k <;> exact Rat.one_mul 1
  | succ n ih =>
    rw [steps,← ih,unitCost,Journal.price,Journal.arrange,entries]
    cases k <;> cases action m i j <;>
      simp [Journal.next,adjustment,factor,Journal.record,Excursion.contact,Rat.mul_one]

end

end A156.G2.ClipBridge.Pop.DatedPlan
end
end
-- Module Candidate.Scheme.Kit.A156CapLinkEventPlan
section

-- SPDX-License-Identifier: Apache-2.0
/-!
# Trace probabilities for the capped population

The joint bound applies to every fixed trace and choice
of addresses, retaining the full conditional rank test. It
requires a sum over the cover to bound the whole event.

The definitions and rank books are due to the Camus A156 contributors.
-/

-- A156DatedPlanTotals
section
/-!
# Exact aggregation of the root and path charges by date
-/
namespace A156.G2.ClipBridge.Pop.DatedPlan
noncomputable section
open scoped Classical
open A156.Tail A156.Partition A156.Sampling
open A156.G2.ClipBridge.Pop.Excursion
open A156.G2.ClipBridge.Pop.Outcomes
open A156.G2.ClipBridge.Pop.Journal
open A156.G2.ClipBridge.Pop.Parcel
open A156.G2.ClipBridge.Pop.LeafPair
open A156.G2.ClipBridge.Pop.Landing
open A156.G2.ClipBridge.Pop.LowerRoots

local instance dtMulA : Std.Associative (α:=Rat) (· * ·) := ⟨Rat.mul_assoc⟩
local instance dtMulC : Std.Commutative (α:=Rat) (· * ·) := ⟨Rat.mul_comm⟩
local instance dtAddA : Std.Associative (α:=Rat) (· + ·) := ⟨Rat.add_assoc⟩
local instance dtAddC : Std.Commutative (α:=Rat) (· + ·) := ⟨Rat.add_comm⟩
variable {p : Position} {q : Nat} {t : Mark} {m : Trace q} {j : Fin q}

def day (x : EarlyCells.Price) (i : Nat) (w : History q) (a : Fin q → Action) :=
  product q (fun j => unitCost x i (w j) (a j))

def cost (x : EarlyCells.Price) (m : Trace q) (n i : Nat) (w : History q) :=
  product q (fun j => steps x m j n i (w j))

theorem recurrence (x : EarlyCells.Price) (m : Trace q) (n i : Nat) (w : History q) :
    cost x m (n+1) i w =
      day x i w (action m i) * cost x m n (i+1) (after i w (action m i)) := by
  simp only [day,cost,steps,after]
  rw [Journal.combine (fun j => unitCost x i (w j) (action m i j))
    (fun j => steps x m j n (i+1) (Journal.next i (w j) (action m i j)))]

def begin (p : Position) (v : Group q) (x : EarlyCells.Price) :=
  LeafPair.base p ^ Outcomes.count v * untouchedCost x ^ (q-Outcomes.count v) *
    ScaledRoots.read64 x.start

def pathCost (p : Position) (m : Trace q) (x : EarlyCells.Price) :=
  begin p (m.active 0) x * cost x m 38 0 (origin (m.active 0))

theorem total (x : EarlyCells.Price) (p : Position) (t : Mark) (m : Trace q) (b : Choice q) :
    amount (data p t m b) * EarlyCells.price x (labels t m b) = pathCost p m x := by
  rw [EarlyCells.price,← Rat.mul_assoc,Rat.mul_comm (amount _),Rat.mul_assoc,
    FlowRanks.charge,amount]
  rw [← Journal.combine]
  change ScaledRoots.read64 x.start * product q (fun j =>
    (data p t m b j).bill * quote x (labels t m b j)) = _
  simp only [one,separate,exact_steps]
  rw [Journal.combine (fun j =>
    (if m.active 0 j then LeafPair.base p else 1) * (if ¬m.active 0 j then untouchedCost x else 1))
    (fun j => steps x m j 38 0 (origin (m.active 0) j))]
  have eq : product q (fun j => if ¬m.active 0 j then untouchedCost x else 1) =
      untouchedCost x ^ Outcomes.count (fun j => ¬m.active 0 j) := by
    rw [← Journal.constants]
    congr 1
    funext j
    congr 1 <;> apply Subsingleton.elim
  rw [Journal.combine (fun j => if m.active 0 j then LeafPair.base p else 1)
    (fun j => if ¬m.active 0 j then untouchedCost x else 1),
    Journal.constants _ (m.active 0),eq,
    Landing.opposite,pathCost,begin,cost]
  ac_rfl

end

end A156.G2.ClipBridge.Pop.DatedPlan
end

-- A156DatedPlanResult
section
/-!
# An unconditional cover priced with the first contact date
-/
namespace A156.G2.ClipBridge.Pop.DatedPlan
noncomputable section
open scoped Classical
open A156.Tail A156.Partition A156.Sampling
open A156.G2.ClipBridge.Pop.Excursion
open A156.G2.ClipBridge.Pop.Outcomes
open A156.G2.ClipBridge.Pop.Journal
open A156.G2.ClipBridge.Pop.Parcel
open A156.G2.ClipBridge.Pop.LeafPair
open A156.G2.ClipBridge.Pop.Landing
open A156.G2.ClipBridge.Pop.LowerRoots

variable {p : Position} {q : Nat} {t : Mark} {m : Trace q} {j : Fin q}

def event (a : Path p) (m : Trace q) (b : Choice q)
    (H : Fin q → Path p) (w : Fin (q+1) → Ink) :=
  tests (data p (cursor a) m b) H ∧ rootOK a H w ∧ rankTest m (Parcel.residues w)

def charge (p : Position) (m : Trace q) (b : Choice q) :=
  pathCost p m (selected p (m.active 0) b) * (shades.iid (q+1)).prob (rankTest m)

theorem witness {a : Path p} {H : Fin q → Path p} {w : Fin (q+1) → Ink}
    (h : meets a H w) : ∃ m : Trace q, Allowed m ∧ same_site a H m ∧
      RollCalls.Admissible (rows m) ∧
      ∃ b : Choice q, Landing.allowed p (m.active 0) b ∧ event a m b H w := by
  obtain ⟨m,k,c,u,b,v,z,y⟩ := Landing.covered h
  exact ⟨m,k,c,u,b,v,add_blank c z,y⟩

theorem priced (a : Path p) (m : Trace q) (b : Choice q) (h : q ≤ 28) :
    jointEvent a (data p (cursor a) m b) (rankTest m) ≤ charge p m b := by
  have v := FlowRanks.result p q a _ _ (rankTest m) _ _ _
    (cert (owner a) m b) (covered p (cursor a) m b h)
  rw [← EarlyCells.price, total] at v
  exact v

theorem result :
    (∀ (p : Position) (q : Nat) (a : Path p) (H : Fin q → Path p) (w : Fin (q+1) → Ink),
      meets a H w → ∃ m : Trace q, Allowed m ∧ same_site a H m ∧
        RollCalls.Admissible (rows m) ∧
        ∃ b : Choice q, Landing.allowed p (m.active 0) b ∧ event a m b H w) ∧
    (∀ (p : Position) (q : Nat) (a : Path p) (m : Trace q) (b : Choice q),
      q ≤ 28 → ((traces p).iid q).run (fun H =>
        (paints.iid (q+1)).prob (event a m b H)) ≤ charge p m b) :=
  ⟨fun _ _ _ _ _ => witness,fun _ _ => priced⟩

end

end A156.G2.ClipBridge.Pop.DatedPlan
end
end
-- Module Candidate.Scheme.Kit.A156CapLinkSpareSites
section

-- SPDX-License-Identifier: Apache-2.0
/-!
# Helpers with empty active sets

A helper may require a rank comparison even when there are no
active respondents. The size conditions on consecutive nonempty
sets and the separation of all the side roles are retained.

The definitions and rank books are due to the Camus A156 contributors.
-/

-- A156RankDaysGroup
section
/-!
# Supplier tests at any external site
-/
namespace A156.G2.ClipBridge.Pop.RankDays
noncomputable section
open scoped Classical
open A156.Tail
open A156.G2.ClipBridge.Pop.Brush
open A156.G2.ClipBridge.Pop.Loom
open A156.Partition
open A156.G2.ClipBridge.Pop.RollCalls

variable {q : Nat}

def eligible (x : RollCalls.Row q) :=
  RollCalls.size x ≤ 3 ∧ (x.loss → RollCalls.size x ≠ 0) ∧
    (x.helper.isSome → x.loss ∨ RollCalls.size x = 0)

structure Ready (last : Bool) (v : Block q) : Prop where
  ok : ∀ j, eligible (v j)
  next : nested (v 0) (v 1) ∧ nested (v 1) (v 2)
  distinct : ∀ i j k, (v j).helper = some i → (v k).helper = some i → j = k
  separate : ∀ i j k, (v j).helper = some i → ¬(v k).group i
  privatePos : last → (v 2).loss = false

variable {last : Bool} {v : Block q}

theorem on_iff (h : Ready last v) (i : Fin q) (j : Fin 3) :
    on (assign v i) j ↔ (v j).group i := by
  unfold assign
  split
  next g =>
    have a := h.separate i g.choose j g.choose_spec
    simp [on,a]
  next g => simp [on,flags_bit]

theorem side_iff (h : Ready last v) (i : Fin q) (j : Fin 3) :
    Role.side j = assign v i ↔ (v j).helper = some i := by
  unfold assign
  split
  next g =>
    rw [Role.side.injEq]
    exact ⟨fun k => k.symm ▸ g.choose_spec,fun k => h.distinct i j _ k g.choose_spec⟩
  next g =>
    have x : (v j).helper ≠ some i := fun e => g ⟨j,e⟩
    simp [x]

theorem sizes_eq (h : Ready last v) : (RollCalls.line v).sizes = shapeOf v := by
  rw [Line.sizes,widths_eq]
  have a (j : Fin 3) : tally q (fun i => on (assign v i) j) = RollCalls.size (v j) :=
    congr_tally fun i => on_iff h i j
  simp only [RollCalls.line,columnCounts,a,shapeOf]

theorem side_total (h : Ready last v) :
    Stencil.extra (records q (assign v)) (sides v) := by
  intro j
  rw [count_role,sides,flags_bit,
    congr_tally (fun i => side_iff h i j)]
  cases (v j).helper with
  | none =>
    simp only [reduceCtorEq,empty_count]
    rfl
  | some x =>
    simp only [Option.some.injEq,sole]
    rfl

end

end A156.G2.ClipBridge.Pop.RankDays
end

-- A156RankDaysSequence
section
/-!
# Role multiplicities with an empty active set
-/
namespace A156.G2.ClipBridge.Pop.RankDays
noncomputable section
open scoped Classical
open A156.Tail hiding signs index
open A156.G2.ClipBridge.Pop.Brush
open A156.G2.ClipBridge.Pop.Loom
open A156.Partition
open A156.G2.ClipBridge.Pop.RollCalls

variable {q : Nat} {last : Bool} {v : Block q}

theorem impossible_at (h : Ready last v) (j k : Fin 3)
    (g : ∀ i, (v j).group i → (v k).group i) (m : Fin 8)
    (a : on (.active m) j) (b : on (.active m) k = false) :
    Stencil.active (records q (assign v)) m = 0 := by
  apply absent
  intro i e
  have p := (on_iff h i j).mp (e ▸ a)
  have u := (on_iff h i k).mpr (g i p)
  rw [← e,b] at u
  contradiction

theorem ordered_at (h : Ready last v) : Stencil.ordered (records q (assign v)) := by
  have e : Stencil.widths (records q (assign v)) = shapeOf v := sizes_eq h
  rw [Stencil.ordered,e]
  constructor
  · rcases h.next.1 with a|a
    · exact .inl a
    · exact .inr ⟨impossible_at h 0 1 a 1 rfl rfl,impossible_at h 0 1 a 5 rfl rfl⟩
  · rcases h.next.2 with a|a
    · exact .inl a
    · exact .inr ⟨impossible_at h 1 2 a 2 rfl rfl,impossible_at h 1 2 a 3 rfl rfl⟩

theorem mapped_at (h : Ready last v) (d : Digit) (i : Fin q) :
    Brush.covers last (assign v i) d ↔ usable last d ∧ (v (index d)).group i := by
  rw [as_active,ext_bit,on_iff h]

theorem negative_at (h : Ready last v) (d : Digit) :
    (signs v).testBit d.val ↔ usable last d ∧ (v (index d)).loss := by
  rw [RollCalls.signs,flags_all,ext_bit]
  by_cases k : d.val < 3
  · simp [usable,k]
  · by_cases b : last
    · simp [usable,index,k,h.privatePos b]
    · simp [usable,k,b]

end

end A156.G2.ClipBridge.Pop.RankDays
end

-- A156RankDaysComparison
section
/-!
# Strict and weak comparisons with the full helper list
-/
namespace A156.G2.ClipBridge.Pop.RankDays
noncomputable section
open scoped Classical
open A156.Tail hiding signs index
open A156.G2.ClipBridge.Pop.Brush
open A156.G2.ClipBridge.Pop.Loom
open A156.Partition
open A156.G2.ClipBridge.Pop.RollCalls

variable {q : Nat} {last : Bool} {v : Block q}

theorem positive_at (h : Ready last v) (d : Digit) :
    d ∈ (RollCalls.line v).plus last ↔
      usable last d ∧ RollCalls.size (v (index d)) ≠ 0 ∧ ¬(v (index d)).loss := by
  rw [Line.plus,sizes_eq h,Stencil.signsA,chosen,Nat.testBit_xor,exclusive]
  change (_ ∧ ¬(signs v).testBit d.val) ∨ (_ ∧ (signs v).testBit d.val) ↔ _
  rw [enabled,negative_at h]
  have z := (h.ok (index d)).2.1
  grind

theorem missed_at (h : Ready last v) (d : Digit) :
    d ∈ (RollCalls.line v).minus ↔ usable last d ∧ (v (index d)).loss := by
  rw [Line.minus,Stencil.signsB,chosen]
  exact negative_at h d

theorem occurs_at (h : Ready last v) (d : Digit) (x : Brush.Word) (H : Fin q → Brush.Word) :
    hit last (RollCalls.line v).roles x H d ↔
      usable last d ∧ success (v (index d)) (x d) (fun i => H i d) := by
  simp only [hit,RollCalls.line,mapped_at h,RollCalls.success]
  grind

theorem accepts (h : Ready last v) (x : Brush.Word) (H : Fin q → Brush.Word)
    (a : ∀ d, usable last d → obeys (v (index d)) (x d) (fun i => H i d)) :
    checks last (RollCalls.line v).roles ((RollCalls.line v).plus last)
      (RollCalls.line v).minus x H := by
  refine ⟨?_,?_,?_⟩
  · intro i
    change additional (assign v i) x (H i)
    cases e : assign v i with
    | active _ => trivial
    | side j =>
      have b : index j.castSucc = j := by simp [index,j.isLt]
      have p := (a j.castSucc (.inl j.isLt)).1 i
      rw [b] at p
      exact p ((side_iff h _ _).mp e.symm)
  · intro d k
    obtain ⟨z,u,b⟩ := (positive_at h d).mp k
    exact (occurs_at h d x H).mpr ⟨z,((a d z).2 u).mpr b⟩
  · intro d k t
    obtain ⟨z,b⟩ := (missed_at h d).mp k
    have e := (h.ok (index d)).2.1 b
    exact ((a d z).2 e).mp ((occurs_at h d x H).mp t).2 b

end

end A156.G2.ClipBridge.Pop.RankDays
end
end
-- Module Candidate.Scheme.Kit.A156CapLinkRawRank
section

-- SPDX-License-Identifier: Apache-2.0
/-!
# Exact probabilities for the thirteen rank blocks

The equality uses the number of respondents common to both ends
of a triple when the middle set is empty. It keeps all requested
side comparisons and uses the signed inventory of roles.

The definitions and rank books are due to the Camus A156 contributors.
-/

-- A156RankDaysSeries
section
/-!
# Separating all of the word tests with side conditions
-/
namespace A156.G2.ClipBridge.Pop.RankDays
noncomputable section
open scoped Classical
open A156.Tail hiding signs index
open A156.G2.ClipBridge.Pop.Brush
open A156.G2.ClipBridge.Pop.Loom
open A156.Partition
open A156.G2.ClipBridge.Pop.RollCalls

variable {q : Nat}

structure Eligible (r : Series q) : Prop where
  ok : ∀ k, k ≤ 38 → eligible (r k)
  next : ∀ k, k < 38 → nested (r k) (r (k+1))
  distinct : ∀ i j k, j ≤ 38 → k ≤ 38 → k ≤ j+2 → j ≤ k+2 →
    (r j).helper = some i → (r k).helper = some i → j = k
  separate : ∀ i j k, j ≤ 38 → k ≤ 38 → k ≤ j+2 → j ≤ k+2 →
    (r j).helper = some i → ¬(r k).group i
  endPos : (r 38).loss = false

variable {r : Series q}

theorem triple_ready (h : Eligible r) (k : Nat) (last : Bool) (g : k ≤ 36)
    (e : last → k = 36) : Ready last (triple r k) := by
  refine ⟨fun j => h.ok (k+j.val) (by omega),⟨?_,?_⟩,?_,?_,?_⟩
  · exact h.next k (by omega)
  · exact h.next (k+1) (by omega)
  · intro i j m a b
    have y := h.distinct i (k+j.val) (k+m.val) (by omega) (by omega)
      (by omega) (by omega) a b
    exact Fin.ext (Nat.add_left_cancel y)
  · intro i j m a
    exact h.separate i (k+j.val) (k+m.val) (by omega) (by omega)
      (by omega) (by omega) a
  · intro l
    rw [e l]
    exact h.endPos

theorem at_start (h : Eligible r) (j : Fin 12) : Ready false (triple r (3*j.val)) :=
  triple_ready h _ _ (by omega) (by simp)

theorem at_end (h : Eligible r) : Ready true (triple r 36) :=
  triple_ready h _ _ (by decide) (fun _ => rfl)

variable {t : Mark} {H : Tape q}

theorem earlier_days (a : Eligible r) (h : observed r H t) (j : Fin 12) :
    lineMatches ((schedule r).triples j) false (readOrd j) H t := by
  apply accepts (at_start a j)
  intro d l
  have u : d.val < 3 := l.resolve_right (by decide)
  have y := h.1 (3*j.val + d.val) (by omega)
  simp only [triple,index,dif_pos u,readOrd,if_pos u]
  exact y

theorem last_days (a : Eligible r) (h : observed r H t) :
    lineMatches (schedule r).bottom true Three.readLast H t := by
  apply accepts (at_end a)
  intro d _
  have u := (by decide : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) d
  rcases u with rfl|rfl|rfl|rfl
  · exact h.1 36 (by decide)
  · exact h.1 37 (by decide)
  · exact h.2 0
  · exact h.2 1

theorem all_days (a : Eligible r) (h : observed r H t) :
    matchesAll (schedule r) H t := ⟨earlier_days a h,last_days a h⟩

end

end A156.G2.ClipBridge.Pop.RankDays
end

-- A156RankDaysRatio
section
/-!
# Recovering the exact probability for each block
-/
namespace A156.G2.ClipBridge.Pop.RankDays
noncomputable section
open scoped Classical
open A156.Tail hiding signs index
open A156.G2.ClipBridge.Pop.Brush
open A156.G2.ClipBridge.Pop.Loom
open A156.Partition
open A156.G2.ClipBridge.Pop.RollCalls

variable {q : Nat} {last : Bool} {v : Block q}

def ratio (last : Bool) (w : Stencil.Counts) (r e s : Nat) :=
  (Stencil.realCost last w r e s : Rat) / (Stencil.scaleFor last w r s : Rat)

theorem denominator (last : Bool) (w : Stencil.Counts) (r s : Nat) :
    0 < Stencil.scaleFor last w r s := by
  apply Nat.pow_pos
  cases last <;> decide

theorem ratio_nn (last : Bool) (w : Stencil.Counts) (r e s : Nat) :
    0 ≤ ratio last w r e s := by
  rw [ratio,Rat.div_def]
  exact Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr
    (Rat.natCast_pos.mpr (denominator _ _ _ _))))

def bothEnds (v : Block q) := Stencil.active (records q (assign v)) 5

def price (last : Bool) (v : Block q) :=
  ratio last (shapeOf v) (bothEnds v) (signs v) (sides v)

theorem computed (h : Ready last v) :
    tested last (assign v) ((RollCalls.line v).plus last) (RollCalls.line v).minus =
      price last v := by
  rw [Line.plus,sizes_eq h]
  have e : Stencil.widths (records q (assign v)) = shapeOf v := sizes_eq h
  have w := Stencil.same _ _ (ordered_at h) (side_total h)
  rw [e] at w
  have u := Stencil.multiplicity _ last _ (Stencil.signsA last (shapeOf v) (signs v))
    (Stencil.signsB (signs v)) w
  change (Stencil.scaleFor last (shapeOf v) (bothEnds v) (sides v) : Rat) *
    tested last (assign v) (Stencil.signsA last (shapeOf v) (signs v))
      (Stencil.signsB (signs v)) =
    (Stencil.realCost last (shapeOf v) (bothEnds v) (signs v) (sides v) : Rat) at u
  rw [price,ratio,Rat.div_def,← u,Rat.mul_comm _ ((Stencil.scaleFor _ _ _ _ : Rat)⁻¹),
    ← Rat.mul_assoc,Rat.inv_mul_cancel _ (Rat.ne_of_gt
      (Rat.natCast_pos.mpr (denominator _ _ _ _))),Rat.one_mul]
  rfl

end

end A156.G2.ClipBridge.Pop.RankDays
end

-- A156RankDaysResult
section
/-!
# The exact rank law for all thirteen blocks
-/
namespace A156.G2.ClipBridge.Pop.RankDays
noncomputable section
open scoped Classical
open A156.Tail hiding signs index
open A156.G2.ClipBridge.Pop.Brush
open A156.G2.ClipBridge.Pop.Loom
open A156.Partition
open A156.G2.ClipBridge.Pop.RollCalls

variable {q : Nat} {v : Block q} {r : Series q}

theorem ordinary (h : Ready false v) :
    ((uniform 52 (by decide)).iid (q+1)).prob (RollCalls.line v).ordinaryTest =
      price false v := by
  rw [Line.ordinaryTest,Loom.one]
  exact computed h

theorem terminal (h : Ready true v) :
    ((uniform 78 (by decide)).iid (q+1)).prob (RollCalls.line v).terminalTest =
      price true v := by
  rw [Line.terminalTest,Loom.one]
  exact computed h

def bill (r : Series q) :=
  Excursion.product 12 (fun j => price false (triple r (3*j.val))) *
    price true (triple r 36)

theorem exact_bill (h : Eligible r) :
    (Loom.law.iid (q+1)).prob (requires (schedule r)) = bill r := by
  unfold requires
  rw [Loom.separate (fun j => ((schedule r).triples j).ordinaryTest)
    (schedule r).bottom.terminalTest]
  simp only [schedule,ordinary (at_start h _),terminal (at_end h),bill]

theorem result :
    ∀ (q : Nat) (r : Series q), Eligible r →
      (∀ (H : Tape q) (t : Mark), observed r H t → matchesAll (schedule r) H t) ∧
      (Loom.law.iid (q+1)).prob (requires (schedule r)) = bill r :=
  fun _ _ h => ⟨fun _ _ => all_days h,exact_bill h⟩

end

end A156.G2.ClipBridge.Pop.RankDays
end
end
-- Module Candidate.Scheme.Kit.A156CapLinkEmptyRanks
section

-- SPDX-License-Identifier: Apache-2.0
/-!
# The side test also applies when the active set is empty

When the bit of the supplier disagrees, the supplier must
pass the comparison. All side roles are separated from the
active roles using the same geometric spacing lemmas.

The definitions and rank books are due to the Camus A156 contributors.
-/

-- A156SideTestsRows
section
/-!
# Adding the comparison for an outside respondent at an empty site
-/
namespace A156.G2.ClipBridge.Pop.SideTests
noncomputable section
open scoped Classical
open A156.Tail A156.Partition A156.Sampling
open A156.G2.ClipBridge.Pop.Excursion
open A156.G2.ClipBridge.Pop.RollCalls
open A156.G2.ClipBridge.Pop.Outcomes
open A156.G2.ClipBridge.Pop.Landing
open A156.G2.ClipBridge.Pop.TraceSum

variable {q : Nat} {m : Trace q} {H : Tape q} {t : Mark} {i : Nat} {j : Fin q}

def help : Key q → Option (Fin q)
  | .external j false => some j
  | _ => none

def ask (x : Group q) (k : Key q) : RollCalls.Row q :=
  { row x k with helper := help k }

def calendar (m : Trace q) : Series q :=
  fun i => if i < 38 then ask (m.active i) (m.keys i) else bottom (m.active i)

theorem same_group (m : Trace q) (i : Nat) :
    (calendar m i).group = (rows m i).group ∧ (calendar m i).loss = (rows m i).loss := by
  rw [rows,calendar]
  split <;> exact ⟨rfl,rfl⟩

theorem side_on (u : (calendar m i).helper = some j) :
    i < 38 ∧ m.keys i = .external j false := by
  rw [calendar] at u
  split at u
  next h =>
    refine ⟨h,?_⟩
    change help (m.keys i) = some j at u
    cases k : m.keys i with
    | pass | internal => simp [k,help] at u
    | external z b =>
      cases b <;> simp [k,help] at u
      rw [u]
  next =>
    rw [bottom] at u
    split at u <;> simp [blank,internal] at u

theorem positioned (a : Allowed m) (c : ComesFrom m H t) (u : (calendar m i).helper = some j) :
    Opposite ((H j).site i) (t.site i) ∧ (H j).site (i+1) ≠ t.site (i+1) := by
  obtain ⟨g,e⟩ := side_on u
  have h := c.side i g
  have z := a.1 i g
  rw [e] at h z
  rw [c.current (i+1) g] at z
  exact ⟨(Excursion.sides _ _ _).mpr (.inr h.1),z.2.2.2⟩

end

end A156.G2.ClipBridge.Pop.SideTests
end

-- A156SideTestsLayout
section
/-!
# Eligibility follows from the geometry of the required side sites
-/
namespace A156.G2.ClipBridge.Pop.SideTests
noncomputable section
open scoped Classical
open A156.Tail A156.Partition A156.Sampling
open A156.G2.ClipBridge.Pop.Excursion
open A156.G2.ClipBridge.Pop.RollCalls
open A156.G2.ClipBridge.Pop.Outcomes
open A156.G2.ClipBridge.Pop.Landing
open A156.G2.ClipBridge.Pop.TraceSum

variable {q : Nat} {m : Trace q} {H : Tape q} {t : Mark} {i : Nat} {j : Fin q}

theorem eligible_at (a : Allowed m) (c : ComesFrom m H t) (v : i ≤ 38) :
    RankDays.eligible (calendar m i) := by
  have b := (legal_series a c).ok i v
  obtain ⟨x,y⟩ := same_group m i
  have e : RollCalls.size (calendar m i) = RollCalls.size (rows m i) :=
    congrArg (tally q) x
  rw [RankDays.eligible,e,y]
  refine ⟨b.1,b.2.1,?_⟩
  intro f
  obtain ⟨j,u⟩ := Option.isSome_iff_exists.mp f
  obtain ⟨g,r⟩ := side_on u
  rw [rows,if_pos g,r,Outcomes.row,Outcomes.external]
  split
  · exact .inr Outcomes.zero
  · exact .inl rfl

theorem eligible (a : Allowed m) (c : ComesFrom m H t) :
    RankDays.Eligible (calendar m) := by
  refine ⟨fun _ => eligible_at a c,?_,?_,?_,?_⟩
  · intro k l
    simpa only [nested,RollCalls.size,(same_group m _).1] using adjacent a l
  · intro j i k _ _ b d u v
    have f := (positioned a c u).1
    have g := (positioned a c v).1
    have r : ¬i < k := fun s => no_repeat f s (by omega) g
    have z : ¬k < i := fun s => no_repeat g s (by omega) f
    omega
  · intro j i k _ y b d u v
    obtain ⟨f,z⟩ := positioned a c u
    rw [(same_group m k).1] at v
    have g := in_group c y v
    by_cases s : k ≤ i
    · exact no_return g s (by omega) f
    · exact cannot_join f z (by omega) (by omega) g
  · rw [(same_group m 38).2]
    exact (legal_series a c).endPos

theorem possible (h : feasible m) : RankDays.Eligible (calendar m) := by
  obtain ⟨_,a,_,_,c⟩ := h
  exact eligible a c

end

end A156.G2.ClipBridge.Pop.SideTests
end

-- A156SideTestsDecide
section
/-!
# Selecting an admissible trace that keeps every necessary comparison
-/
namespace A156.G2.ClipBridge.Pop.SideTests
noncomputable section
open scoped Classical
open A156.Tail A156.Partition A156.Sampling
open A156.G2.ClipBridge.Pop.Excursion
open A156.G2.ClipBridge.Pop.RollCalls
open A156.G2.ClipBridge.Pop.Outcomes
open A156.G2.ClipBridge.Pop.Landing
open A156.G2.ClipBridge.Pop.TraceSum

variable {q : Nat} {m : Trace q} {H : Tape q} {t : Mark} {i : Nat} {j : Fin q}

structure Selected (H : Tape q) (t : Mark) (i : Nat) (k : Key q) : Prop where
  original : Decision H t i k
  strong : ∀ j, help k = some j → t.rank i ≤ (H j).rank i

theorem select (h : RingD H t i) : ∃ k, Selected H t i k := by
  by_cases s : count (together H t i) ≤ 3
  · rcases ring.mp h with a|⟨a,k⟩|⟨a,k,j,b⟩
    · exact ⟨_,passed (.inl a),by simp [help]⟩
    · exact ⟨_,won a s k,by simp [help]⟩
    · refine ⟨_,provided a s k b,?_⟩
      intro l e
      by_cases v : (H j).path i = t.path i
      · simp [help,v] at e
      · simp [help,v] at e
        subst l
        exact b.2.resolve_left v
  · exact ⟨_,passed (.inr (Nat.lt_of_not_ge s)),by simp [help]⟩

theorem full (h : Direct H t) :
    ∃ m, Allowed m ∧ ComesFrom m H t ∧ observed (calendar m) H t := by
  have aux (i : Nat) : ∃ k, i < 38 → Selected H t i k := by
    by_cases v : i < 38
    · obtain ⟨k,a⟩ := select (h.2.2 i v)
      exact ⟨k,fun _ => a⟩
    · exact ⟨.pass,fun w => (v w).elim⟩
  let m : Trace q := ⟨together H t,fun i => (aux i).choose⟩
  have correct (i : Nat) (v : i < 38) : Selected H t i (m.keys i) := (aux i).choose_spec v
  obtain ⟨j,e,_⟩ := h.1 0
  refine ⟨m,⟨fun i v => (correct i v).original.permitted,(Outcomes.positive _).mpr ⟨j,e⟩⟩,
    ⟨fun _ _ => rfl,fun i v => (correct i v).original.seen⟩,?_,?_⟩
  · intro i v
    rw [calendar,if_pos v]
    exact ⟨(correct i v).strong,(correct i v).original.correct.2⟩
  · exact private_read h.1

theorem restricted (h : observed (calendar m) H t) : observed (calendar (trim m)) H t := by
  constructor
  · intro i e
    have k : calendar (trim m) i = calendar m i := by
      simp only [calendar,trim,if_pos e,if_pos (Nat.le_of_lt e)]
    rw [k]
    exact h.1 i e
  · simpa [calendar,trim] using h.2

end

end A156.G2.ClipBridge.Pop.SideTests
end
end
-- Module Candidate.Scheme.Kit.A156CapLinkAliasEvents
section

-- SPDX-License-Identifier: Apache-2.0
/-!
# Charging the capped mean with all rank tests

The bound separates the initial set, the choices of starting
addresses, and the continuation. The continuation uses all
side tests, with the precise overlap of the two end sets.

The definitions and rank books are due to the Camus A156 contributors.
-/

-- A156SideTestsTrial
section
/-!
# The priced event is a cover for the actual law
-/
namespace A156.G2.ClipBridge.Pop.SideTests
noncomputable section
open scoped Classical
open A156.Tail A156.Partition A156.Sampling
open A156.G2.ClipBridge.Pop.Excursion
open A156.G2.ClipBridge.Pop.RollCalls
open A156.G2.ClipBridge.Pop.Outcomes
open A156.G2.ClipBridge.Pop.Landing
open A156.G2.ClipBridge.Pop.TraceSum

variable {q : Nat} {m : Trace q} {H : Tape q} {t : Mark} {i : Nat} {j : Fin q}
variable {p : Position}

def tests (m : Trace q) := Loom.requires (schedule (calendar m))

def covered (a : Path p) (m : Trace q) (b : Choice q) (z : Trial p q) :=
  Parcel.tests (DatedPlan.data p (cursor a) m b) z.1 ∧ Parcel.rootOK a z.1 z.2 ∧
    tests m (Parcel.residues z.2)

def charge (p : Position) (m : Trace q) (b : Choice q) :=
  DatedPlan.pathCost p m (DatedPlan.selected p (m.active 0) b) *
    RankDays.bill (calendar m)

theorem chosen (a : Path p) (z : Trial p q) (h : directAt a z) :
    ∃ m : Trace q, feasible m ∧
      ∃ b : Choice q, Landing.allowed p (m.active 0) b ∧ covered a m b z := by
  obtain ⟨m,r,c,u⟩ := full h
  have e : same_site a z.1 (trim m) := untouched (from_trim c)
  have f : feasible (trim m) := ⟨trimmed _,trim_ok r,_,_,from_trim c⟩
  obtain ⟨b,l,s⟩ := assignments e
  refine ⟨trim m,f,b,l,DatedPlan.add_blank e s,h.2.1,?_⟩
  exact (Loom.agree _ _ _ z.2).mp (RankDays.all_days (possible f) (restricted u))

theorem priced (a : Path p) (m : Trace q) (b : Choice q) (g : feasible m) (h : q ≤ 28) :
    (trials p q).prob (covered a m b) ≤ charge p m b := by
  change Parcel.jointEvent a (DatedPlan.data p (cursor a) m b) (tests m) ≤ _
  have v := FlowRanks.result p q a _ _ (tests m) _ _ _
    (DatedPlan.cert (Landing.owner a) m b) (DatedPlan.covered p (cursor a) m b h)
  rw [← EarlyCells.price,DatedPlan.total] at v
  rw [charge,← RankDays.exact_bill (possible g)]
  exact v

end

end A156.G2.ClipBridge.Pop.SideTests
end

-- A156SideTestsResult
section
/-!
# An exact rank charge in a sufficient inequality for the population mean
-/
namespace A156.G2.ClipBridge.Pop.SideTests
noncomputable section
open scoped Classical
open A156.Tail A156.Partition A156.Sampling
open A156.G2.ClipBridge.Pop.Excursion
open A156.G2.ClipBridge.Pop.RollCalls
open A156.G2.ClipBridge.Pop.Outcomes
open A156.G2.ClipBridge.Pop.Landing
open A156.G2.ClipBridge.Pop.TraceSum

open A156.C4 (Owner)
variable {q : Nat} {p : Position} {x : Group q}

def starts (x : Group q) (m : Trace q) := feasible m ∧ m.active 0 = x

def paid (p : Position) (x : Group q) (b : Choice q) (V : Rat) :=
  TraceSum.covers (starts x) (fun m => charge p m b) V

def enough (p : Position) (q : Nat) (r : Rat) :=
  ∃ V : Group q → Choice q → Rat, ∃ B : Group q → Rat,
    TraceSum.covers (fun _ => True) B r ∧
    (∀ x, TraceSum.covers (Landing.allowed p x) (V x) (B x)) ∧
    (∀ x b, Landing.allowed p x b → paid p x b (V x b))

def unionAt (a : Path p) (x : Group q) (b : Choice q) (z : Trial p q) :=
  ∃ m, starts x m ∧ covered a m b z

theorem on_path (a : Path p) (h : q ≤ 28) {r : Rat} (v : enough p q r) :
    (trials p q).prob (directAt a) ≤ r := by
  obtain ⟨V,B,u,k,l⟩ := v
  let P := fun (x : Group q) z => ∃ b, Landing.allowed p x b ∧ unionAt a x b z
  apply apply_cover u P
  · intro z s
    obtain ⟨m,e,b,g,t⟩ := chosen a z s
    exact ⟨m.active 0,trivial,b,g,m,⟨e,rfl⟩,t⟩
  · intro x _
    apply k x _ _ (unionAt a x)
    intro b d
    exact l x b d _ _ (fun m => covered a m b) (fun m g => priced a m b g.1 h)

theorem result :
    ∀ (g : Owner) (q : Nat) (r : Rat), q ≤ 28 →
      enough (rep g) q r → localMean g q ≤ r :=
  fun g q r h v => by
    rw [TraceSum.average,← (traces (rep g)).const r]
    exact (traces (rep g)).mono fun a => on_path a h v

end

end A156.G2.ClipBridge.Pop.SideTests
end
end
-- Module Candidate.Scheme.Kit.A156CapLinkEarlyReturn
section

-- SPDX-License-Identifier: Apache-2.0
/-!
# A rank test at the first possible return

A helper with a matching bit cannot have an outside contact
ten dates later. Any return at exactly ten dates therefore
requires the rank comparison. With sixteen owners the first
date admits no outside contact at all.

The definitions and rank books are due to the Camus A156 contributors.
-/

-- A156RestDayGap
section
/-!
# At least ten dates apart when the path bits agree
-/
namespace A156.G2.ClipBridge.Pop.RestDay
noncomputable section
open scoped Classical
open A156.Tail A156.Partition A156.Sampling
open A156.G2.ClipBridge.Pop.Excursion
open A156.G2.ClipBridge.Pop.RollCalls
open A156.G2.ClipBridge.Pop.Outcomes
open A156.G2.ClipBridge.Pop.Landing
open A156.G2.ClipBridge.Pop.TraceSum
open A156.Geometry A156.Chronology
open A156.G2.ClipBridge.Pop.SideTests (calendar)

variable {q : Nat} {m : Trace q} {H : Tape q} {t h : Mark} {i k : Nat} {j : Fin q}

theorem one_step (p : Opposite (h.site i) (t.site i)) (v : h.path i = t.path i) :
    Near (h.site (i+1)) (t.site (i+1)) 2 := by
  rw [h.follow,t.follow]
  rcases p with p|p
  · simp only [normalized,p,v,twice_mod]
    refine ⟨_,2 * t.site i + (t.path i).val + 2053,rfl,?_,by omega,by omega⟩
    rw [Nat.add_mod_right]
  · simp only [normalized,p,v,twice_mod]
    refine ⟨_,2 * t.site i + (t.path i).val + 2053,rfl,?_,by omega,by omega⟩
    rw [Nat.add_mod_right]

theorem ten (p : Opposite (h.site i) (t.site i)) (v : h.path i = t.path i) :
    ¬Opposite (h.site (i+10)) (t.site (i+10)) :=
  ((one_step p v).steps 9).exclude (by decide)

def visit (m : Trace q) (i : Nat) (j : Fin q) :=
  ¬m.active i j ∧ (m.active (i+1) j ∨ ∃ b, m.keys i = .external j b)

theorem far (c : ComesFrom m H t) (s : i < 38) (a : visit m i j) :
    Opposite ((H j).site i) (t.site i) := by
  apply (Excursion.sides _ _ _).mpr
  obtain ⟨h,b|⟨d,b⟩⟩ := a
  · rw [c.current i (by omega)] at h
    rw [c.current (i+1) s] at b
    exact .inl (joins j h b).1
  · have f := c.side _ s
    rw [b] at f
    exact .inr f.1

end

end A156.G2.ClipBridge.Pop.RestDay
end

-- A156RestDayReturn
section
/-!
# A forced side comparison at the first possible return
-/
namespace A156.G2.ClipBridge.Pop.RestDay
noncomputable section
open scoped Classical
open A156.Tail A156.Partition A156.Sampling
open A156.G2.ClipBridge.Pop.Excursion
open A156.G2.ClipBridge.Pop.RollCalls
open A156.G2.ClipBridge.Pop.Outcomes
open A156.G2.ClipBridge.Pop.Landing
open A156.G2.ClipBridge.Pop.TraceSum
open A156.Geometry A156.Chronology
open A156.G2.ClipBridge.Pop.SideTests (calendar)

variable {q : Nat} {m : Trace q} {H : Tape q} {t h : Mark} {i k : Nat} {j : Fin q}

theorem forced (g : feasible m) (a : i+10 < 38)
    (b : m.keys i = .external j true) (s : visit m (i+10) j) : False := by
  obtain ⟨_,_,H,t,c⟩ := g
  have u := c.side i (by omega)
  rw [b] at u
  have v := of_decide_eq_true u.2.symm
  exact ten ((Excursion.sides _ _ _).mpr (.inr u.1)) v (far c a s)

def early (m : Trace q) (i : Nat) : Prop :=
  i+10 < 38 ∧ ∃ j b, m.keys i = .external j b ∧ visit m (i+10) j

theorem must_test (g : feasible m) (h : early m i) :
    ∃ j, (calendar m i).helper = some j := by
  obtain ⟨a,j,b,z,s⟩ := h
  cases b
  · refine ⟨j,?_⟩
    rw [calendar,if_pos (show i < 38 by omega),z]
    rfl
  · exact (forced g a z s).elim

theorem inactive_first {p : Position} {x : Path p} {A : Fin q → Path p}
    (v : Uptake.divisor p = 1024) (c : same_site x A m) : ¬visit m 0 j := by
  intro h
  have y := far c (by decide) h
  have b := Landing.address (A j)
  have u := Landing.address x
  rw [v] at b u
  change Opposite ((cursor (A j)).site 0) ((cursor x).site 0) at y
  rw [same_start,same_start] at y
  rcases y with f|f <;> omega

end

end A156.G2.ClipBridge.Pop.RestDay
end

-- A156RestDayResult
section
/-!
# The chronological cover with a restriction at the first date
-/
namespace A156.G2.ClipBridge.Pop.RestDay
noncomputable section
open scoped Classical
open A156.Tail A156.Partition A156.Sampling
open A156.G2.ClipBridge.Pop.Excursion
open A156.G2.ClipBridge.Pop.RollCalls
open A156.G2.ClipBridge.Pop.Outcomes
open A156.G2.ClipBridge.Pop.Landing
open A156.G2.ClipBridge.Pop.TraceSum
open A156.Geometry A156.Chronology
open A156.G2.ClipBridge.Pop.SideTests (calendar)

variable {q : Nat} {m : Trace q} {H : Tape q} {t h : Mark} {i k : Nat} {j : Fin q}

def active_start (p : Position) (m : Trace q) :=
  Uptake.divisor p = 1024 → ∀ j, ¬visit m 0 j

def legal (p : Position) (m : Trace q) := feasible m ∧ active_start p m

def prices (p : Position) (x : Group q) (b : Choice q) (v : Rat) :=
  TraceSum.covers (fun m => legal p m ∧ m.active 0 = x) (fun m => SideTests.charge p m b) v

def enough (p : Position) (q : Nat) (r : Rat) :=
  ∃ V : Group q → Choice q → Rat, ∃ B : Group q → Rat,
    TraceSum.covers (fun _ => True) B r ∧
    (∀ x, TraceSum.covers (Landing.allowed p x) (V x) (B x)) ∧
    (∀ x b, Landing.allowed p x b → prices p x b (V x b))

variable {p : Position}

theorem represents (a : Path p) (z : Trial p q) (h : directAt a z) :
    ∃ m : Trace q, legal p m ∧
      ∃ b : Choice q, Landing.allowed p (m.active 0) b ∧ SideTests.covered a m b z := by
  obtain ⟨m,r,c,u⟩ := SideTests.full h
  have e : same_site a z.1 (trim m) := untouched (from_trim c)
  have f : feasible (trim m) := ⟨trimmed _,trim_ok r,_,_,from_trim c⟩
  obtain ⟨b,l,s⟩ := assignments e
  refine ⟨trim m,⟨f,fun v _ => inactive_first v e⟩,b,l,DatedPlan.add_blank e s,h.2.1,?_⟩
  exact (Loom.agree _ _ _ z.2).mp (RankDays.all_days (SideTests.possible f)
    (SideTests.restricted u))

def unionAt (a : Path p) (x : Group q) (b : Choice q) (z : Trial p q) :=
  ∃ m, (legal p m ∧ m.active 0 = x) ∧ SideTests.covered a m b z

theorem on_path (a : Path p) (h : q ≤ 28) {r : Rat} (v : enough p q r) :
    (trials p q).prob (directAt a) ≤ r := by
  obtain ⟨V,B,u,k,l⟩ := v
  let P := fun (x : Group q) z => ∃ b, Landing.allowed p x b ∧ unionAt a x b z
  apply apply_cover u P
  · intro z s
    obtain ⟨m,e,b,g,t⟩ := represents a z s
    exact ⟨m.active 0,trivial,b,g,m,⟨e,rfl⟩,t⟩
  · intro x _
    apply k x _ _ (unionAt a x)
    intro b d
    exact l x b d _ _ (fun m => SideTests.covered a m b)
      (fun m g => SideTests.priced a m b g.1.1 h)

open A156.C4 (Owner)

theorem result :
    (∀ (q : Nat) (m : Trace q) (i : Nat), feasible m → early m i →
      ∃ j, (calendar m i).helper = some j) ∧
    (∀ (g : Owner) (q : Nat) (r : Rat), q ≤ 28 →
      enough (rep g) q r → localMean g q ≤ r) :=
  ⟨fun _ _ _ => must_test,fun g q r h v => by
    rw [TraceSum.average,← (traces (rep g)).const r]
    exact (traces (rep g)).mono fun a => on_path a h v⟩

end

end A156.G2.ClipBridge.Pop.RestDay
end
end
-- Module Candidate.Scheme.Kit.A156CapLinkFixedPrices
section

-- SPDX-License-Identifier: Apache-2.0
/-!
# All ordinary upper rates

Each of the eight rates occupies 65 bits. A set of extra
comparisons is a three-bit mask. Every rate is rounded up
at denominator 2^64.

The definitions and rank books are due to the Camus A156 contributors.
-/

-- A156BlockPricesNormal
section
/-!
# Dyadic upper probabilities for ordinary rank words
-/
namespace A156.G2.ClipBridge.Pop.BlockPrices
noncomputable section
open scoped Classical
open A156.G2.ClipBridge.Pop.Stencil (Counts mask overlap fits unpack code unpack_code)
open A156.G2.ClipBridge.Pop.Brush (size)
open A156.G2.ClipBridge.Pop.ScaledRoots (read64)
open A156.G2.ClipBridge.Pop.RankDays (ratio denominator)

def bank0 : Nat → Nat
  | 0 => (0xc28c0633dc8a928118659b8ebd7733dc8c32cdc75ebb99ee90792ef5657dba522 <<< 256) +
      0x30cb371d7aee67ba41e4bbd595f6e94920f25deacafb74a50000000000000000
  | 32 => (0x61460319ee4549400000000000000000461966e3af5dccf70 <<< 256) +
      0x000000000000000118659b8ebd7733dc000000000000000090792ef5657dba52
  | 36 => (0x56b9ca6ae55ec038b71f9874cf31eaa02d8e6f730691f0a44a5fc811b61fed5c0 <<< 256) +
      0xb639bdcc1a47c291297f2046d87fb5704eacafb74a398fe86f86d10a9a8245af
  | 64 => (0x8ca2e84f60f4a95800000000000000005ce09e9d32a6c5490 <<< 256) +
      0x000000000000000173827a74ca9b15240000000000000000b7cf86d10a9a8246
  | 68 => (0x356218991bda74808bc2b33f5c828a881870639afad3aa0a3398905832d6f50a0 <<< 256) +
      0x61c18e6beb4ea828ce624160cb5bd4282713df1f6a9078544830792ef5657dbb
  | 96 => (0xa753f49beee1e39400000000000000006918d06ab0109a4d0 <<< 256) +
      0x0000000000000001a46341aac04269340000000000000000cb597660bfe2be70
  | 100 => (0x24ac74ba55f4e8007111a6f2ce9550480f58511a9ac94f4827605e8ab56d20050 <<< 256) +
      0x3d61446a6b253d209d817a2ad5b480141731ee51fea00b4834a6899f401d4191
  | 128 => (0x30a3018cf722a4a0461966e3af5dccf70 <<< 256) +
      0x000000000000000000000000000000008c32cdc75ebb99ee90792ef5657dba52
  | 136 => (0x56b9ca6ae55ec0385b1cdee60d23e1485b8fcc3a6798f5504a5fc811b61fed5c0 <<< 256) +
      0xb639bdcc1a47c2909d595f6e94731fd094bf90236c3fdab86f86d10a9a8245af
  | 160 => (0x11f3a60b6b51375a0 <<< 256) +
      0x0000000000000000000000000000000000000000000000003cc7f3e1b442a6a1
  | 164 => (0x1b408ffc6a2936903425c0d8440c959e0 <<< 256) +
      0x000000000000000000000000000000003682bcffe22b945653b13b13b13b13b2
  | 168 => (0x36811ff8d4526d2000000000000000003425c0d8440c959e0 <<< 256) +
      0x00000000000000006d0579ffc45728ac000000000000000053b13b13b13b13b2
  | 172 => (0x171fb4b28e8037b8249bbeed38d17428124ddf769c68ba14163a0739721357be0 <<< 256) +
      0x22414e7005e141883053e56ed01bf7281829f2b7680dfb941bd595f6e94731fd
  | 256 => (0x46517427b07a54ac5ce09e9d32a6c5490 <<< 256) +
      0x00000000000000000000000000000000b9c13d3a654d8a92b7cf86d10a9a8246
  | 264 => (0x356218991bda748030e0c735f5a7541445e1599fae4145443398905832d6f50a0 <<< 256) +
      0x61c18e6beb4ea8284e27be3ed520f0a8673120b065adea144830792ef5657dbb
  | 288 => (0x1f93ee09a065d2a10 <<< 256) +
      0x00000000000000000000000000000000000000000000000058095261a55870cc
  | 292 => (0x21087d290dc9447c3d4cb0939240f2a80 <<< 256) +
      0x000000000000000000000000000000003f13109be3a3e4b85fc6346f6542117b
  | 296 => (0x1fd28fa0471c471c0000000000000000268578da0ef7fa560 <<< 256) +
      0x0000000000000000386f250264a8548c0000000000000000386fdc93c0254987
  | 300 => (0xce893eaff09d390110e3795ae8b0cfc0c85f249f8c8ac280d13177e23defab40 <<< 256) +
      0x11cdeb337985455015b8993c70789c1c0f999f1b6695ab320fc09c9b35403434
  | 320 => (0x2eac38659b8ebd780 <<< 256) +
      0x00000000000000000000000000000000000000000000000075d0b11d3f459060
  | 324 => (0x14467e917b6f9bce2e346637971807d10 <<< 256) +
      0x000000000000000000000000000000002224e92712268f5c41fed5b3cb54f1e7
  | 328 => (0x288cfd22f6df379c00000000000000002e346637971807d10 <<< 256) +
      0x00000000000000004449d24e244d1eb8000000000000000041fed5b3cb54f1e7
  | 332 => (0x5170be9a0f4c4480853ca12fec81c7c0429e5097f640e3e05642a209bbeed390 <<< 256) +
      0x066bf2b8772b8e8809ddebf0b0d3d1f004eef5f85869e8f80631a37b2a108bd4
  | 384 => (0x53a9fa4df770f1ca6918d06ab0109a4d0 <<< 256) +
      0x00000000000000000000000000000000d231a0d56021349acb597660bfe2be70
  | 392 => (0x24ac74ba55f4e8001eb0a23535929e903888d379674aa82427605e8ab56d20050 <<< 256) +
      0x3d61446a6b253d202e63dca3fd4016904ec0bd156ada400a34a6899f401d4191
  | 416 => (0x278891f1b22ce4680 <<< 256) +
      0x00000000000000000000000000000000000000000000000066251ba23e8285ee
  | 420 => (0x2442a223cd8bb96041903e78fde3b5e60 <<< 256) +
      0x0000000000000000000000000000000043868b68c205360c65345abe81603882
  | 424 => (0x15239140632e248000000000000000001e90d4f1fd30e8900 <<< 256) +
      0x000000000000000022934ed3ed1c668800000000000000002a54135326fb3464
  | 428 => (0x82ccbcaa8a1bf58098d10f4d2647a10094bcd4f3906374608cf8998b83c37760 <<< 256) +
      0x0aba750a0a350b580bd08dd01023b0080b26244e883459de0a52764c19220d2e
  | 448 => (0x38cf77ae59468b5e0 <<< 256) +
      0x00000000000000000000000000000000000000000000000086e325b0c858d80d
  | 452 => (0x158c418be3acccde304958bc56ca0ef00 <<< 256) +
      0x0000000000000000000000000000000023bfe5d52ff172fe447650aff789e663
  | 456 => (0x1a6602f9584129f80000000000000000241126eed96039eb0 <<< 256) +
      0x00000000000000002967c87051c733ac000000000000000030ec61204241aa39
  | 460 => (0x3096de47ffb0370044a9f3bdd51749802e4220f1726dd2c034f379bdc0ce61b0 <<< 256) +
      0x03b1e0595af013b004fc1433ab78e2e40353f94a3a9f055803ba287efddb9759
  | 480 => (0x4335629f74e3d8ac0 <<< 256) +
      0x0000000000000000000000000000000000000000000000009854d8a902ee555a
  | 484 => (0xe3e4645745c6ca425e36dcb3b2cc1a20 <<< 256) +
      0x0000000000000000000000000000000015f6675e5b94c91633049db7bcf46916
  | 488 => (0x1c7c8c8ae8b8d948000000000000000025e36dcb3b2cc1a20 <<< 256) +
      0x00000000000000002beccebcb729922c000000000000000033049db7bcf46916
  | 492 => (0x15540aaf2e5f520023415aa4cd9c548011a0ad5266ce2a4017cf0bf7a405e640 <<< 256) +
      0x018c23f8a40a56d002770de746168464013b86f3a30b423201a1ebe78328d87c
  | 512 => 0xc28c0633dc8a928118659b8ebd7733dc8c32cdc75ebb99ee90792ef5657dba52
  | 528 => (0x56b9ca6ae55ec0385b1cdee60d23e1482d8e6f730691f0a4275657dba51cc7f41 <<< 256) +
      0x6e3f30e99e63d541297f2046d87fb57094bf90236c3fdab86f86d10a9a8245af
  | 544 => 0x61460319ee4549400000000000000000461966e3af5dccf7
  | 545 => 0x47ce982dad44dd6800000000000000003cc7f3e1b442a6a1
  | 548 => 0x56b9ca6ae55ec038b71f9874cf31eaa02d8e6f730691f0a44a5fc811b61fed5c
  | 549 => 0x6d023ff1a8a4da40d0970361103256783682bcffe22b945653b13b13b13b13b2
  | 560 => (0x2b5ce53572af601c000000000000000016c737b98348f8520 <<< 256) +
      0x0000000000000000b71f9874cf31eaa000000000000000004a5fc811b61fed5c
  | 561 => (0x36811ff8d4526d2000000000000000001b415e7ff115ca2b0 <<< 256) +
      0x0000000000000000d097036110325678000000000000000053b13b13b13b13b2
  | 564 => (0x1f7bd252e4d863482fbff9b09a7481300c84237c7cf58380108f202221d3cfa30 <<< 256) +
      0x5f7ff36134e90260725f87d2094dcad0211e404443a79f46252708f8e4625853
  | 565 => (0x171fb4b28e8037b8249bbeed38d174280890539c017850620c14f95bb406fdca0 <<< 256) +
      0x49377dda71a2e85058e81ce5c84d5ef81829f2b7680dfb941bd595f6e94731fd
  | 576 => 0x8ca2e84f60f4a95800000000000000005ce09e9d32a6c549
  | 577 => 0x7e4fb82681974a84000000000000000058095261a55870cc
  | 580 => 0x356218991bda74808bc2b33f5c828a881870639afad3aa0a3398905832d6f50a
  | 581 => 0x3fa51f408e388e389a15e3683bdfe9581c37928132542a46386fdc93c0254987
  | 592 => (0x3b1ace5ee51b91bc00000000000000001d094977c1c3ba120 <<< 256) +
      0x0000000000000000e6df922569a66bcc00000000000000005aeee833d7f3bcfe
  | 593 => (0x4210fa521b9288f800000000000000001f89884df1d1f25c0 <<< 256) +
      0x0000000000000000f532c24e4903caa000000000000000005fc6346f6542117b
  | 596 => (0x11347dd25f1da2d82002108728084f8c0639107cbe102aac0a4d0e63e3590de30 <<< 256) +
      0x2c5f75d2cf7433b0429f8e216ed949a40ea37b846fbcce4a1497e8d6c28e88b1
  | 597 => (0xce893eaff09d390190be493f191585004737accde61515407cccf8db34ad5990 <<< 256) +
      0x221c6f2b5d1619f8344c5df88f7bead00adc4c9e383c4e0e0fc09c9b35403434
  | 608 => 0xa753f49beee1e39400000000000000006918d06ab0109a4d
  | 609 => 0x9e2247c6c8b391a0000000000000000066251ba23e8285ee
  | 612 => 0x24ac74ba55f4e8007111a6f2ce9550480f58511a9ac94f4827605e8ab56d2005
  | 613 => 0x2a472280c65c49007a4353c7f4c3a2401149a769f68e33442a54135326fb3464
  | 624 => (0x43b50d4814aa632800000000000000002025d1b620cbcf670 <<< 256) +
      0x0000000000000000fd0f4d0ed16085a000000000000000006240a5f60fd22423
  | 625 => (0x488544479b1772c0000000000000000021c345b461029b060 <<< 256) +
      0x00000000000000010640f9e3f78ed798000000000000000065345abe81603882
  | 628 => (0xab9c987680f9c881767d19df8797e2403a4f166ed84f1b0073086258450f88e0 <<< 256) +
      0x18b4cfb0153055202c6fd338071f2fd007d99d3763d6bc000d462b148ab0218d
  | 629 => (0x82ccbcaa8a1bf5812979a9e720c6e8c02ae9d42828d42d605931227441a2cef0 <<< 256) +
      0x131a21e9a4c8f420233e2662e0f0ddd805e846e80811d8040a52764c19220d2e
  | 640 => 0x23e74c16d6a26eb43cc7f3e1b442a6a1
  | 648 => 0x6d023ff1a8a4da406d0579ffc45728ac684b81b088192b3c53b13b13b13b13b2
  | 656 => (0x1b408ffc6a2936901b415e7ff115ca2b0 <<< 256) +
      0x00000000000000000000000000000000684b81b088192b3c53b13b13b13b13b2
  | 664 => (0x171fb4b28e8037b81120a73802f0a0c4124ddf769c68ba140c14f95bb406fdca0 <<< 256) +
      0x49377dda71a2e8503053e56ed01bf7282c740e72e426af7c1bd595f6e94731fd
  | 672 => 0x4ec4ec4ec4ec4ed
  | 676 => 0x1e58ca487a1d98c437dba51cc7f3e1b5
  | 680 => 0x3cb19490f43b3188000000000000000037dba51cc7f3e1b5
  | 684 => 0x22414e7005e141883053e56ed01bf7281829f2b7680dfb941bd595f6e94731fd
  | 688 => 0xf2c65243d0ecc62000000000000000000000000000000000000000000000000037dba51cc7f3e1b5
  | 692 => (0x890539c017850620c14f95bb406fdca0 <<< 256) +
      0x000000000000000000000000000000001829f2b7680dfb941bd595f6e94731fd
  | 696 => (0x1120a73802f0a0c400000000000000000c14f95bb406fdca0 <<< 256) +
      0x00000000000000003053e56ed01bf72800000000000000001bd595f6e94731fd
  | 1024 => 0x11945d09ec1e952b173827a74ca9b1524b9c13d3a654d8a92b7cf86d10a9a8246
  | 1040 => (0x356218991bda748030e0c735f5a754141870639afad3aa0a1389ef8fb5483c2a1 <<< 256) +
      0x1785667eb9051510ce624160cb5bd428673120b065adea144830792ef5657dbb
  | 1056 => 0x8ca2e84f60f4a95800000000000000005ce09e9d32a6c549
  | 1057 => 0x7e4fb82681974a84000000000000000058095261a55870cc
  | 1060 => 0x76359cbdca372378e6df922569a66bcc3a1292ef838774245aeee833d7f3bcfe
  | 1061 => 0x8421f4a4372511f0f532c24e4903caa03f13109be3a3e4b85fc6346f6542117b
  | 1072 => (0x1ab10c4c8ded3a4000000000000000000c3831cd7d69d5050 <<< 256) +
      0x00000000000000008bc2b33f5c828a8800000000000000003398905832d6f50a
  | 1073 => (0x1fd28fa0471c471c00000000000000000e1bc940992a15230 <<< 256) +
      0x00000000000000009a15e3683bdfe9580000000000000000386fdc93c0254987
  | 1076 => (0x11347dd25f1da2d8162fbae967ba19d80639107cbe102aac0751bdc237de67250 <<< 256) +
      0x4004210e50109f18429f8e216ed949a4149a1cc7c6b21bc61497e8d6c28e88b1
  | 1077 => (0xce893eaff09d390110e3795ae8b0cfc04737accde615154056e264f1c1e27070 <<< 256) +
      0x3217c927e322b0a0344c5df88f7bead00f999f1b6695ab320fc09c9b35403434
  | 1088 => 0xc7bdb6ae46103b14000000000000000079e9e814f46a7f5a
  | 1089 => 0xc060b2789d29d37c00000000000000007792daaf972a6327
  | 1090 => 0xbab0e1966e3af5e0000000000000000075d0b11d3f459060
  | 1092 => 0x4696966b7af81758abc4c3c6848ada101ea97417b8e3d4b63de59ebc163002ed
  | 1093 => 0x4c8db32b8d4261c0b321c7fc2d7141a820ab0d4e10b57b9a403cac2173701f1f
  | 1094 => 0x5119fa45edbe6f38b8d198de5c601f442224e92712268f5c41fed5b3cb54f1e7
  | 1104 => (0x234b4b35bd7c0bac00000000000000000f54ba0bdc71ea5b0 <<< 256) +
      0x0000000000000000abc4c3c6848ada1000000000000000003de59ebc163002ed
  | 1105 => (0x2646d995c6a130e00000000000000000105586a7085abdcd0 <<< 256) +
      0x0000000000000000b321c7fc2d7141a80000000000000000403cac2173701f1f
  | 1106 => (0x288cfd22f6df379c000000000000000011127493891347ae0 <<< 256) +
      0x0000000000000000b8d198de5c601f44000000000000000041fed5b3cb54f1e7
  | 1108 => (0x8b7b019c47e20580d957c00382b486c02ec15ce2735155e04353583d8d651d00 <<< 256) +
      0x1b2af800705690d8229d7d9a46d0fa18086a6b07b1aca3a00a4ada72df357ace
  | 1109 => (0x6a272a5d0d623100a99eda02f06233402268b7cbe74f74e033468e8aced7e5d0 <<< 256) +
      0x1533db405e0c46681b4079649dea92800668d1d159dafcba07f3cd0d81f55e9c
  | 1110 => (0x5170be9a0f4c4480853ca12fec81c7c019afcae1dcae3a202777afc2c34f47c0 <<< 256) +
      0x10a79425fd9038f81590a8826efbb4e404eef5f85869e8f80631a37b2a108bd4
  | 1120 => 0xeb0901e4038c46bc0000000000000000893ea220d0dc69b4
  | 1121 => 0xe6a78c0e63cb045c000000000000000087e861569f8520f4
  | 1122 => 0xe33ddeb9651a2d78000000000000000086e325b0c858d80d
  | 1124 => 0x2f663e41be04848088797890c70ece6812fd4281884e40f82e90e4b039be1893
  | 1125 => 0x3273ee4b6efe08588cdaee6666d010c813f844ac791b76182fe7257a6b156153
  | 1126 => 0x34cc05f2b08253f090449bbb6580e7ac14b3e43828e399d630ec61204241aa39
  | 1136 => (0x27a723429fbb1bd4000000000000000010cac4f2f00c75090 <<< 256) +
      0x0000000000000000b95a3fc6bcb6227c0000000000000000421ad43fef0654bc
  | 1137 => (0x299812e8af0c426800000000000000001168cc65679539740 <<< 256) +
      0x0000000000000000bdbbb59c5c7764dc00000000000000004371150a205d9d7c
  | 1138 => (0x2b188317c75999bc000000000000000011dff2ea97f8b97f0 <<< 256) +
      0x0000000000000000c12562f15b283bc00000000000000000447650aff789e663
  | 1140 => (0x5186ecca327acd00939a3f355ec3844019fb414e520e84202bf2a9cc53bc7210 <<< 256) +
      0x0dfb0628ad20b8a01508019a0ea5b1b00434abd07651ca500615a4ef065f28ff
  | 1141 => (0x3ebe11d1e02c8c80748b44d469b11ac0137f5c6be19bd680221232a4db302b60 <<< 256) +
      0x0aed561efc2734c810a68bc46ee46f500339a9a58584953004bf6424d507e03f
  | 1142 => (0x3096de47ffb037005c8441e2e4dba5800ec781656bc04ec01a9fca51d4f82ac0 <<< 256) +
      0x08953e77baa2e9300d3cde6f7033986c027e0a19d5bc717203ba287efddb9759
  | 1152 => 0x3f27dc1340cba54258095261a55870cc
  | 1160 => 0x8421f4a4372511f07e262137c747c9707a9961272481e5505fc6346f6542117b
  | 1168 => (0xfe947d0238e238e0e1bc940992a15230 <<< 256) +
      0x000000000000000000000000000000004d0af1b41deff4ac386fdc93c0254987
  | 1176 => (0xce893eaff09d39008e6f599bcc2a2a808871bcad745867e056e264f1c1e27070 <<< 256) +
      0x3217c927e322b0a01f333e36cd2b56641a262efc47bdf5680fc09c9b35403434
  | 1184 => 0x1418b3e9295d914e
  | 1188 => 0x26e91de47b95e92643f09e787bfadf7e
  | 1192 => 0x4dd23bc8f72bd24c000000000000000043f09e787bfadf7e
  | 1196 => 0x22414e7005e141883053e56ed01bf7281829f2b7680dfb941bd595f6e94731fd
  | 1200 => 0x8ada2f17d0bee1c000000000000000000000000000000000000000000000000028af3ff88ae51553
  | 1204 => (0x4737accde615154056e264f1c1e27070 <<< 256) +
      0x000000000000000000000000000000000f999f1b6695ab320fc09c9b35403434
  | 1208 => (0x8e6f599bcc2a2a80000000000000000056e264f1c1e27070 <<< 256) +
      0x00000000000000001f333e36cd2b566400000000000000000fc09c9b35403434
  | 1280 => 0x5d5870cb371d7af075d0b11d3f459060
  | 1288 => 0x5119fa45edbe6f384449d24e244d1eb85c68cc6f2e300fa241fed5b3cb54f1e7
  | 1296 => (0x14467e917b6f9bce11127493891347ae0 <<< 256) +
      0x000000000000000000000000000000005c68cc6f2e300fa241fed5b3cb54f1e7
  | 1304 => (0x5170be9a0f4c4480335f95c3b95c7440429e5097f640e3e02777afc2c34f47c0 <<< 256) +
      0x10a79425fd9038f809ddebf0b0d3d1f00ac85441377dda720631a37b2a108bd4
  | 1312 => 0x25cb19490f43b319
  | 1316 => 0x2f7971807d0e3988500597d43001dd47
  | 1320 => 0x2e913911b3d482a00000000000000000323e39189614bdb3
  | 1324 => 0x11cdeb337985455015b8993c70789c1c0f999f1b6695ab320fc09c9b35403434
  | 1328 => 0xba44e446cf520a80000000000000000000000000000000000000000000000000323e39189614bdb3
  | 1332 => (0x4737accde615154056e264f1c1e27070 <<< 256) +
      0x000000000000000000000000000000000f999f1b6695ab320fc09c9b35403434
  | 1336 => (0x335f95c3b95c744000000000000000002777afc2c34f47c0 <<< 256) +
      0x000000000000000009ddebf0b0d3d1f000000000000000000631a37b2a108bd4
  | 1344 => 0x3a037ee49e012a4d
  | 1348 => 0x1d35f32eb9bca6663bcd3238a1446613
  | 1352 => 0x3a6be65d73794ccc00000000000000003bcd3238a1446613
  | 1356 => 0x66bf2b8772b8e8809ddebf0b0d3d1f004eef5f85869e8f80631a37b2a108bd4
  | 1360 => 0xe9af9975cde533300000000000000000000000000000000000000000000000003bcd3238a1446613
  | 1364 => (0x19afcae1dcae3a202777afc2c34f47c0 <<< 256) +
      0x0000000000000000000000000000000004eef5f85869e8f80631a37b2a108bd4
  | 1368 => (0x335f95c3b95c744000000000000000002777afc2c34f47c0 <<< 256) +
      0x000000000000000009ddebf0b0d3d1f000000000000000000631a37b2a108bd4
  | 1536 => 0x14ea7e937ddc3c729a46341aac0426934d231a0d56021349acb597660bfe2be70
  | 1552 => (0x24ac74ba55f4e8001eb0a23535929e900f58511a9ac94f480b98f728ff5005a40 <<< 256) +
      0xe2234de59d2aa0909d817a2ad5b480144ec0bd156ada400a34a6899f401d4191
  | 1568 => 0xa753f49beee1e39400000000000000006918d06ab0109a4d
  | 1569 => 0x9e2247c6c8b391a0000000000000000066251ba23e8285ee
  | 1572 => 0x876a1a902954c650fd0f4d0ed16085a0404ba36c41979ece6240a5f60fd22423
  | 1573 => 0x910a888f362ee5810640f9e3f78ed79843868b68c205360c65345abe81603882
  | 1584 => (0x12563a5d2afa7400000000000000000007ac288d4d64a7a40 <<< 256) +
      0x00000000000000007111a6f2ce955048000000000000000027605e8ab56d2005
  | 1585 => (0x15239140632e2480000000000000000008a4d3b4fb4719a20 <<< 256) +
      0x00000000000000007a4353c7f4c3a24000000000000000002a54135326fb3464
  | 1588 => (0xab9c987680f9c880c5a67d80a982a9003a4f166ed84f1b003ecce9bb1eb5e000 <<< 256) +
      0x2ecfa33bf0f2fc482c6fd338071f2fd00e610c4b08a1f11c0d462b148ab0218d
  | 1589 => (0x82ccbcaa8a1bf58098d10f4d2647a1002ae9d42828d42d602f423740408ec020 <<< 256) +
      0x252f353ce418dd18233e2662e0f0ddd80b26244e883459de0a52764c19220d2e
  | 1600 => 0xeb0901e4038c46bc0000000000000000893ea220d0dc69b4
  | 1601 => 0xe6a78c0e63cb045c000000000000000087e861569f8520f4
  | 1602 => 0xe33ddeb9651a2d78000000000000000086e325b0c858d80d
  | 1604 => 0x4f4e46853f7637a8b95a3fc6bcb6227c219589e5e018ea12421ad43fef0654bc
  | 1605 => 0x533025d15e1884d0bdbbb59c5c7764dc22d198cacf2a72e84371150a205d9d7c
  | 1606 => 0x5631062f8eb33378c12562f15b283bc023bfe5d52ff172fe447650aff789e663
  | 1616 => (0x17b31f20df0242400000000000000000097ea140c427207c0 <<< 256) +
      0x000000000000000088797890c70ece6800000000000000002e90e4b039be1893
  | 1617 => (0x1939f725b77f042c000000000000000009fc22563c8dbb0c0 <<< 256) +
      0x00000000000000008cdaee6666d010c800000000000000002fe7257a6b156153
  | 1618 => (0x1a6602f9584129f800000000000000000a59f21c1471cceb0 <<< 256) +
      0x000000000000000090449bbb6580e7ac000000000000000030ec61204241aa39
  | 1620 => (0x5186ecca327acd006fd831456905c50019fb414e520e842021a55e83b28e5280 <<< 256) +
      0x127347e6abd870881508019a0ea5b1b0057e55398a778e420615a4ef065f28ff
  | 1621 => (0x3ebe11d1e02c8c80576ab0f7e139a640137f5c6be19bd68019cd4d2c2c24a980 <<< 256) +
      0x0e91689a8d36235810a68bc46ee46f50044246549b66056c04bf6424d507e03f
  | 1622 => (0x3096de47ffb0370044a9f3bdd51749800ec781656bc04ec013f050ceade38b90 <<< 256) +
      0x0b90883c5c9b74b00d3cde6f7033986c0353f94a3a9f055803ba287efddb9759
  | 1632 => 0x112b02526a347629000000000000000009a096713c0e8debc
  | 1633 => 0x1103f9ef712d746c4000000000000000099512dbc071a5a67
  | 1634 => 0x10e5661d12c73c734000000000000000098c3189b6051918c
  | 1635 => 0x10cd58a7dd38f62b000000000000000009854d8a902ee555a
  | 1636 => 0x347ead0e612c315091b31c841cfb06a8149cf6966d6f293831500f4cfef9dfb4
  | 1637 => 0x365fcf688d00d1189423a2b3ad6b227415303a733735337e320848a4b8c86409
  | 1638 => 0x37d573d7307d5760960cdfd993cea20415a05c4e7f9f9ec032965dc55f912ce4
  | 1639 => 0x38f91915d171b290978db72cecb3068815f6675e5b94c91633049db7bcf46916
  | 1648 => (0x1a3f5687309618a800000000000000000a4e7b4b36b7949c0 <<< 256) +
      0x000000000000000091b31c841cfb06a8000000000000000031500f4cfef9dfb4
  | 1649 => (0x1b2fe7b44680688c00000000000000000a981d399b9a99bf0 <<< 256) +
      0x00000000000000009423a2b3ad6b22740000000000000000320848a4b8c86409
  | 1650 => (0x1beab9eb983eabb000000000000000000ad02e273fcfcf600 <<< 256) +
      0x0000000000000000960cdfd993cea204000000000000000032965dc55f912ce4
  | 1651 => (0x1c7c8c8ae8b8d94800000000000000000afb33af2dca648b0 <<< 256) +
      0x0000000000000000978db72cecb30688000000000000000033049db7bcf46916
  | 1652 => (0x2d0a7eaa88595b004714bae04fc85ec00dc05587c509356014a7bddc89871080 <<< 256) +
      0x08e2975c09f90bd80bce5da6b8b9796c0294f7bb9130e21003567a52412361de
  | 1653 => (0x22f12ac1aa876e00380ba80ef12360400a772453fdc27300100d9ef63b56be50 <<< 256) +
      0x07017501de246c08095dd77728495da40201b3dec76ad7ca029e40fa8754dd89
  | 1654 => (0x1b3d62915e1425002c5e8499d53f2e000805ec55f31b93400c8c901bf8036440 <<< 256) +
      0x058bd0933aa7e5c007749a5141e5de14019192037f006c8802102bd9e08c14ae
  | 1655 => (0x15540aaf2e5f520023415aa4cd9c548006308fe290295b4009dc379d185a1190 <<< 256) +
      0x04682b5499b38a9005f3c2fde9017990013b86f3a30b423201a1ebe78328d87c
  | 1664 => 0x4f1123e36459c8d066251ba23e8285ee
  | 1672 => 0x910a888f362ee580870d16d1840a6c1883207cf1fbc76bcc65345abe81603882
  | 1680 => (0xa91c8a03197124008a4d3b4fb4719a20 <<< 256) +
      0x000000000000000000000000000000003d21a9e3fa61d1202a54135326fb3464
  | 1688 => (0x82ccbcaa8a1bf58055d3a85051a85ac04c6887a69323d0802f423740408ec020 <<< 256) +
      0x252f353ce418dd18164c489d1068b3bc119f133170786eec0a52764c19220d2e
  | 1696 => 0x1cc656daa6697f6a
  | 1700 => 0x2b5c98b159f73a7a495ec4c798190685
  | 1704 => 0x56b93162b3ee74f40000000000000000495ec4c798190685
  | 1708 => 0x22414e7005e141883053e56ed01bf7281829f2b7680dfb941bd595f6e94731fd
  | 1712 => 0x5b0b040f73e2da0000000000000000000000000000000000000000000000000020019d070dd92737
  | 1716 => (0x2ae9d42828d42d602f423740408ec020 <<< 256) +
      0x000000000000000000000000000000000b26244e883459de0a52764c19220d2e
  | 1720 => (0x55d3a85051a85ac000000000000000002f423740408ec020 <<< 256) +
      0x0000000000000000164c489d1068b3bc00000000000000000a52764c19220d2e
  | 1792 => 0x719eef5cb28d16bc86e325b0c858d80d
  | 1800 => 0x5631062f8eb33378477fcbaa5fe2e5fc6092b178ad941de0447650aff789e663
  | 1808 => (0xd33017cac2094fc0a59f21c1471cceb0 <<< 256) +
      0x0000000000000000000000000000000048224dddb2c073d630ec61204241aa39
  | 1816 => (0x3096de47ffb037001d8f02cad7809d802254f9deea8ba4c013f050ceade38b90 <<< 256) +
      0x0b90883c5c9b74b006a7f294753e0ab0069e6f37b819cc3603ba287efddb9759
  | 1824 => 0x316f678d7c38d3c0
  | 1828 => 0x33ecec4d5b6f8adc5573be234c20044e
  | 1832 => 0x31c7326def6a49e0000000000000000034b5b414c249b22f
  | 1836 => 0x11cdeb337985455015b8993c70789c1c0f999f1b6695ab320fc09c9b35403434
  | 1840 => 0x765cea81068e0e900000000000000000000000000000000000000000000000002699ead4291f9d0c
  | 1844 => (0x2ae9d42828d42d602f423740408ec020 <<< 256) +
      0x000000000000000000000000000000000b26244e883459de0a52764c19220d2e
  | 1848 => (0x1d8f02cad7809d80000000000000000013f050ceade38b90 <<< 256) +
      0x000000000000000006a7f294753e0ab0000000000000000003ba287efddb9759
  | 1856 => 0x489e787bfadf7d7f
  | 1860 => 0x1ed0efdcd7878a063e44ad34cd795a8f
  | 1864 => 0x3da1dfb9af0f140c00000000000000003e44ad34cd795a8f
  | 1868 => 0x66bf2b8772b8e8809ddebf0b0d3d1f004eef5f85869e8f80631a37b2a108bd4
  | 1872 => 0x91aed0f2993943200000000000000000000000000000000000000000000000002d3238a1446612e1
  | 1876 => (0xec781656bc04ec013f050ceade38b90 <<< 256) +
      0x000000000000000000000000000000000353f94a3a9f055803ba287efddb9759
  | 1880 => (0x1d8f02cad7809d80000000000000000013f050ceade38b90 <<< 256) +
      0x000000000000000006a7f294753e0ab0000000000000000003ba287efddb9759
  | 1920 => 0x866ac53ee9c7b1589854d8a902ee555a
  | 1928 => 0x38f91915d171b2902beccebcb729922c4bc6db967659834433049db7bcf46916
  | 1936 => (0xe3e4645745c6ca40afb33af2dca648b0 <<< 256) +
      0x000000000000000000000000000000004bc6db967659834433049db7bcf46916
  | 1944 => (0x15540aaf2e5f52000c611fc52052b68011a0ad5266ce2a4009dc379d185a1190 <<< 256) +
      0x04682b5499b38a9002770de74616846402f9e17ef480bcc801a1ebe78328d87c
  | 1952 => 0x3d72f4369ab02a06
  | 1956 => 0x3860671a39d0dc305ae1e472683e2b55
  | 1960 => 0x201c40eca705e224000000000000000028b2276ba3d25be9
  | 1964 => 0xaba750a0a350b580bd08dd01023b0080b26244e883459de0a52764c19220d2e
  | 1968 => 0x807103b29c17889000000000000000000000000000000000000000000000000028b2276ba3d25be9
  | 1972 => (0x2ae9d42828d42d602f423740408ec020 <<< 256) +
      0x000000000000000000000000000000000b26244e883459de0a52764c19220d2e
  | 1976 => (0xc611fc52052b680000000000000000009dc379d185a1190 <<< 256) +
      0x000000000000000002770de746168464000000000000000001a1ebe78328d87c
  | 1984 => 0x5798b07809400650
  | 1988 => 0x206bec8af5526da640bc2830f9ae4f0a
  | 1992 => 0x26f0ba890bb0af4c00000000000000002f4a7538bf18d1be
  | 1996 => 0x3b1e0595af013b004fc1433ab78e2e40353f94a3a9f055803ba287efddb9759
  | 2000 => 0x9bc2ea242ec2bd300000000000000000000000000000000000000000000000002f4a7538bf18d1be
  | 2004 => (0xec781656bc04ec013f050ceade38b90 <<< 256) +
      0x000000000000000000000000000000000353f94a3a9f055803ba287efddb9759
  | 2008 => (0xc611fc52052b680000000000000000009dc379d185a1190 <<< 256) +
      0x000000000000000002770de746168464000000000000000001a1ebe78328d87c
  | 2016 => 0x66f226d8c922c4bf
  | 2020 => 0x14bae06ab88986e63162b1d039cb909b
  | 2024 => 0x2975c0d571130dcc00000000000000003162b1d039cb909b
  | 2028 => 0x18c23f8a40a56d002770de746168464013b86f3a30b423201a1ebe78328d87c
  | 2032 => 0xa5d70355c44c37300000000000000000000000000000000000000000000000003162b1d039cb909b
  | 2036 => (0x6308fe290295b4009dc379d185a1190 <<< 256) +
      0x00000000000000000000000000000000013b86f3a30b423201a1ebe78328d87c
  | 2040 => (0xc611fc52052b680000000000000000009dc379d185a1190 <<< 256) +
      0x000000000000000002770de746168464000000000000000001a1ebe78328d87c
  | _ => 0

end

end A156.G2.ClipBridge.Pop.BlockPrices
end
end
-- Module Candidate.Scheme.Kit.A156CapLinkDatedSigns
section

-- SPDX-License-Identifier: Apache-2.0
/-!
# Private digits and the integer comparison

Each test compares the exact word count with the upper
rate by cross multiplication. It checks that removing a side
condition cannot decrease that upper rate.

The definitions and rank books are due to the Camus A156 contributors.
-/

-- A156BlockPricesTerminal
section
/-!
# Dyadic upper probabilities with the final two private digits
-/
namespace A156.G2.ClipBridge.Pop.BlockPrices
noncomputable section
open scoped Classical
open A156.G2.ClipBridge.Pop.Stencil (Counts mask overlap fits unpack code unpack_code)
open A156.G2.ClipBridge.Pop.Brush (size)
open A156.G2.ClipBridge.Pop.ScaledRoots (read64)
open A156.G2.ClipBridge.Pop.RankDays (ratio denominator)

def bank1 : Nat → Nat
  | 0 => (0x2 <<< 256) +
      0x6ac95335c4c7d9623939bafe2609c3151c9cdd7f1304e18b0000000000000000
  | 32 => 0x13564a99ae263ecb000000000000000008e4e6ebf898270c5
  | 36 => 0xb7d599b42eef315103d5116343a5d664537bec82b1f3946071b19140767d8f3c
  | 64 => 0x1914f7674f9db85540000000000000000b80c6500e27c3af4
  | 68 => 0x5cc88b32de5e49f0a7ea44892c2e3dc0298e782ca919ef0247f39aff1d83c50d
  | 96 => 0x1bfb3bc0e690aaa4c0000000000000000ccd3a11737093275
  | 100 => 0x37ce5d5043eae0107985feefbcff18cc18a16cef96690ba6332c5ee8c8f6cd8c
  | 128 => 0x9ab254cd7131f6588e4e6ebf898270c5
  | 136 => 0xb7d599b42eef3150a6f7d90563e728c081ea88b1a1d2eb3271b19140767d8f3c
  | 160 => 0x4bbd595f6e947320
  | 164 => 0x2f3b8d3892e79a88429115601aedfda5
  | 168 => 0x5e771a7125cf35100000000000000000429115601aedfda5
  | 172 => 0x34504a7ea7aed2184880be943e17f3b024405f4a1f0bf9d82f207be05b8f9197
  | 256 => 0xc8a7bb3a7cedc2aab80c6500e27c3af4
  | 264 => 0x5cc88b32de5e49f0531cf0595233de0453f5224496171ee047f39aff1d83c50d
  | 288 => 0x635b1ffbb8084064
  | 292 => 0x3c4f9fd83cd34f0e54b145052a73fa90
  | 296 => 0x2fa2126e50d4743400000000000000002af34ec3d17a3061
  | 300 => 0x1a38cd759d48a9a0237addeb015f69d4172c4caa752045521d004c3b4c0994ac
  | 320 => 0x80f429843c5e0785
  | 324 => 0x1ebd6daf28f09de237183b7ca61e3370
  | 328 => 0x3d7adb5e51e13bc4000000000000000037183b7ca61e3370
  | 332 => 0xc945e54cc321ac015a214fb0052a2440ad10a7d8029512210db5f827765919e
  | 384 => 0xdfd9de0734855526ccd3a11737093275
  | 392 => 0x37ce5d5043eae0103142d9df2cd2174c3cc2ff77de7f8c66332c5ee8c8f6cd8c
  | 416 => 0x6f43a4974c3d5d71
  | 420 => 0x42ddd335a42579765d8ffc7feacbd505
  | 424 => 0x1c9ed5d70e1a4b4000000000000000001f0aca283d451355
  | 428 => 0xfa7c8f89891f0e014a404081eb7cc10109e194d0dce1aea142194c08bb1ba37
  | 448 => 0x9052e05bd0d65675
  | 452 => 0x21e285445bfd24903c80c0bb6632dc00
  | 456 => 0x24de73536851ce20000000000000000027b984a511a5e47f
  | 460 => 0x772308a74f13b100c64668bc480492c07abf2e84d1cca740b72da43b750e90d
  | 480 => 0xa1070f8c46e05148
  | 484 => 0x146f612acbd65d9a2bcc918af028e12e
  | 488 => 0x28dec25597acbb3400000000000000002bcc918af028e12e
  | 492 => 0x436d11e6bb0c5f00864178995255c1c04320bc4ca92ae0e075fcd5dd8cdec5e
  | 512 => 0xc87304f4928ee118f9751d2056501fd87cba8e902b280fec8a2eca4f1b191408
  | 544 => 0x6439827a4947708c00000000000000003e5d4748159407f6
  | 545 => 0x3f9f9b0c5f7abb9800000000000000002f2b417903df02dd
  | 548 => 0x560ce3e6c5b785b8953b9aa60d08af4c3082cb386b1334984bd1830705850c13
  | 549 => 0x7a6a35f5fcadfaa8b9d58213f6d56440406a0fb7b449479e5b0388d6173a112b
  | 576 => 0x8f3ff46dac2333680000000000000000569eace44b1da241
  | 577 => 0x7cd4b6075dd1b8ec00000000000000004f604954de03a6ab
  | 580 => 0x3222bd27906f30e06a3528b2aa2cec741ad58f6a328db1ba33901d6acffb71c8
  | 581 => 0x411b4ebfe55881f87ca06718f87e66f0210f0f59492a75ae3ace80fa3d156d5d
  | 608 => 0xa8515301745acbd400000000000000006409749964647b1d
  | 609 => 0x9d625d67507df9e400000000000000005fe7d1018298e182
  | 612 => 0x20f43e20950f6ff05123ca1ee1f5540410f42bb874e85732262555b5b6b498ec
  | 613 => 0x2874fd09b9c1e0705c12bfb905d225f413f3689fd5a58a6e2a46f94d98803287
  | 640 => 0x1fcfcd862fbd5dcc2f2b417903df02dd
  | 648 => 0x7a6a35f5fcadfaa880d41f6f68928f3c5ceac109fb6ab2205b0388d6173a112b
  | 672 => 0x348348348348349
  | 676 => 0x1c29b06d953d4dc62be30cf5bbaa7f95
  | 680 => 0x385360db2a7a9b8c00000000000000002be30cf5bbaa7f95
  | 684 => 0x34504a7ea7aed2184880be943e17f3b024405f4a1f0bf9d82f207be05b8f9197
  | 1024 => (0x1 <<< 256) +
      0x29d16c8f943ea8715994df97f415d410acca6fcbfa0aea08b443c17525f6faf5
  | 1056 => 0x94e8b647ca1f54380000000000000000566537e5fd057504
  | 1057 => 0x80f2ea6d045e432000000000000000004f3a95be90ed9a37
  | 1060 => 0x7800e79779a1d040c4ac295029f67fd83eca06040933c8ae5dde898f28f185f2
  | 1061 => 0x8dde7000af56e9a0d8a1f52aefb790f046f92ec6420fa31665092bb6950960bf
  | 1088 => 0xd0e92a1386f03c58000000000000000075ca3ae8019f595a
  | 1089 => 0xc7e2226d5c09b7ec000000000000000072b72d21b1f56bc1
  | 1090 => 0xc208e6e753419c28000000000000000070ea906d71e2bb35
  | 1092 => 0x43a83cf104718cd888abb5846d2597b821ae3709c5cf1dc03e79868d2457a19b
  | 1093 => 0x4bda9cf025e7e5b891b2bd2a980c1c2424983e2f2ce08f6e418c945374018f35
  | 1094 => 0x50e663721f1f7bb8978bf8b0a0d437ec262e0a3e214cdad243593107b4143fc1
  | 1120 => 0xf2bd488c092902c0000000000000000086a1566ce486e839
  | 1121 => 0xedcf70e56efdaac8000000000000000085034c394865b377
  | 1122 => 0xea7c18a062d15a0400000000000000008401958c8289289d
  | 1124 => 0x2b77da17a33365b066d7970beaecd15014dc14c68701ce3c2da26b08417012bc
  | 1125 => 0x2f43f559f72e63306bc56eb28518294c16287047448c7dd02f40753bdd91477e
  | 1126 => 0x31ae8012438a8f886f18c6f791447a1016e758350c0f637c30422be8a36dd259
  | 1152 => 0x40797536822f21904f3a95be90ed9a37
  | 1160 => 0x8dde7000af56e9a08df25d8c841f462c6c50fa9577dbc87865092bb6950960bf
  | 1184 => 0x1951e5e85773cb0f
  | 1188 => 0x22b8cf7c2303a94035e8afd63979cf28
  | 1192 => 0x45719ef846075280000000000000000035e8afd63979cf28
  | 1196 => 0x34504a7ea7aed2184880be943e17f3b024405f4a1f0bf9d82f207be05b8f9197
  | 1280 => 0x61047373a9a0ce1470ea906d71e2bb35
  | 1288 => 0x50e663721f1f7bb84c5c147c4299b5a44bc5fc58506a1bf643593107b4143fc1
  | 1312 => 0x28e1b0f228e2ef22
  | 1316 => 0x2fcce21bccef5dc44808df7b48ffcc13
  | 1320 => 0x28e13691413a4bd000000000000000002658e4cc680aab15
  | 1324 => 0x1a38cd759d48a9a0237addeb015f69d4172c4caa752045521d004c3b4c0994ac
  | 1344 => 0x3e6cbee835340d12
  | 1348 => 0x1b5cffc0a12389b0327dd1853caeae23
  | 1352 => 0x36b9ff81424713600000000000000000327dd1853caeae23
  | 1356 => 0xc945e54cc321ac015a214fb0052a2440ad10a7d8029512210db5f827765919e
  | 1536 => (0x1 <<< 256) +
      0x656c09a10238a4b98d3efba3183c01ccc69f7dd18c1e00e6c89d1f54dd641b0f
  | 1568 => 0xb2b604d0811c525c0000000000000000634fbee8c60f0073
  | 1569 => 0xa60a5c92d949d27800000000000000005f1c86daa50d6616
  | 1572 => 0x8a0b1da0c20e1bd8da88f6d2971faf7045684cec4c5db444654d606c17551a9c
  | 1573 => 0x98e0e7a9accd7480e7349f103ef22f544a7c4bc3495498a86980987a3856b4fa
  | 1600 => 0xf7bb93a0e223604800000000000000008603e55eec3dda95
  | 1601 => 0xf27ad067afb08cb80000000000000000845aacbc49b7b26a
  | 1602 => 0xeef8b10dfb57269400000000000000008350be1a5138bc7e
  | 1604 => 0x4c2fb70bd54b3208958368023618a184249ac4c9e190ab90429939f5f126407b
  | 1605 => 0x515be808111aa2489ac42b3b688b7518264b9a94be30fb504442729893ac68a6
  | 1606 => 0x54b1807791033e789e464a951ce4db38274d8b75a5561b86454c613a8c2b5e91
  | 1632 => 0x11dd36f26ccc8f94c0000000000000000985147c3dd06305d
  | 1633 => 0x11b28c46bb83dddd8000000000000000097807a06a8d03011
  | 1634 => 0x119517149c3d8c5d0000000000000000096f783d523e3ca41
  | 1635 => 0x1180042b42fe358640000000000000000969825beb11bf1ae
  | 1636 => 0x303d3d1e28960a486f6b8c7c4b730884166c6d10452fe73e304bd791005deab3
  | 1637 => 0x327c9aa144dd7ff0721637375ffe23f4172208b356db4df4311ca54e3493eafe
  | 1638 => 0x33f97e8ca0efb19073ed8a5954633c001792de99e55bbec431a59b7fb98050cf
  | 1639 => 0x35002463b92cec68753eb8eee858a96817de333a396062283204f9962c482962
  | 1664 => 0x53052e496ca4e93c5f1c86daa50d6616
  | 1672 => 0x98e0e7a9accd748094f8978692a93150739a4f881f7917aa6980987a3856b4fa
  | 1696 => 0x24bc6a40c84642b3
  | 1700 => 0x263bec792a489ed23a601c99dcc72363
  | 1704 => 0x4c77d8f254913da400000000000000003a601c99dcc72363
  | 1708 => 0x34504a7ea7aed2184880be943e17f3b024405f4a1f0bf9d82f207be05b8f9197
  | 1792 => 0x777c5886fdab934a8350be1a5138bc7e
  | 1800 => 0x54b1807791033e784e9b16eb4aac370c4f23254a8e726d9c454c613a8c2b5e91
  | 1824 => 0x36d071db64eb9c30
  | 1828 => 0x334fff18d43453584c804c3eec4d204e
  | 1832 => 0x2b203900494ccd3c0000000000000000284c14ff4021c9e6
  | 1836 => 0x1a38cd759d48a9a0237addeb015f69d4172c4caa752045521d004c3b4c0994ac
  | 1856 => 0x4edfbc623c72ef8b
  | 1860 => 0x1c7c80f8252cca64347101b814c5ccf4
  | 1864 => 0x38f901f04a5994c80000000000000000347101b814c5ccf4
  | 1868 => 0xc945e54cc321ac015a214fb0052a2440ad10a7d8029512210db5f827765919e
  | 1920 => 0x8c00215a17f1ac32969825beb11bf1ae
  | 1928 => 0x35002463b92cec682fbc667472c0c4503a9f5c77742c54b43204f9962c482962
  | 1952 => 0x413922050476f6ec
  | 1956 => 0x39de32763b867dc0555f03b9aca4fac3
  | 1960 => 0x1b18626c5408f84000000000000000001de364d5a0966f2b
  | 1964 => 0xfa7c8f89891f0e014a404081eb7cc10109e194d0dce1aea142194c08bb1ba37
  | 1984 => 0x5cbe9ec7dc417c29
  | 1988 => 0x1fa1988d5839511439d986f6d4da7585
  | 1992 => 0x2357ffe8ae407b24000000000000000026921f5274f74055
  | 1996 => 0x772308a74f13b100c64668bc480492c07abf2e84d1cca740b72da43b750e90d
  | 2016 => 0x6bf2f9865da1b4aa
  | 2020 => 0x13ac27756ecdb41a2aa52c38537a3d04
  | 2024 => 0x27584eeadd9b683400000000000000002aa52c38537a3d04
  | 2028 => 0x436d11e6bb0c5f00864178995255c1c04320bc4ca92ae0e075fcd5dd8cdec5e
  | _ => 0

end

end A156.G2.ClipBridge.Pop.BlockPrices
end

-- A156BlockPricesTests
section
/-!
# Checking each upper rate against the book and its supersets
-/
namespace A156.G2.ClipBridge.Pop.BlockPrices
noncomputable section
open scoped Classical
open A156.G2.ClipBridge.Pop.Stencil (Counts mask overlap fits unpack code unpack_code)
open A156.G2.ClipBridge.Pop.Brush (size)
open A156.G2.ClipBridge.Pop.ScaledRoots (read64)
open A156.G2.ClipBridge.Pop.RankDays (ratio denominator)

def possible (last : Bool) (w : Counts) (e : Nat) :=
  e + (if w.a = 0 then 1 else 0) + (if w.b = 0 then 2 else 0) +
    (if w.c = 0 ∧ last = false then 4 else 0)

def legal (last : Bool) (w : Counts) (r e s : Nat) : Prop :=
  w.valid ∧ r ≤ overlap w ∧ e < (if last then 4 else 8) ∧
    e &&& mask w last = e ∧ s &&& possible last w e = s

def upper (last : Bool) (w : Counts) (r e s : Nat) :=
  (((if last then bank1 else bank0) (4*(8*code w+e)+r)) >>> (65*s)) % 2^65

def okay (last : Bool) (w : Counts) (r e s : Nat) :=
  let z := upper last w r e s
  decide (Stencil.entry last (Stencil.roles w r s) (Stencil.signsA last w e) (Stencil.signsB e)
    * 2^64 ≤ z * Stencil.scaleFor last w r s) &&
    (List.range (s+1)).all fun u => decide (u &&& s = u → z ≤ upper last w r e u)

def test (last : Bool) (i : Nat) :=
  let w := unpack (i/8)
  let e := i%8
  if Stencil.fits w && decide (e < (if last then 4 else 8)) && (e &&& mask w last == e) then
    let x := possible last w e
    (List.range (overlap w+1)).all fun r =>
      (List.range (x+1)).all fun s =>
        if s &&& x = s then okay last w r e s else true
  else true

def interval (last : Bool) (start count : Nat) :=
  (List.range' start count).all (test last)

theorem linked (last : Bool) (start a b : Nat)
    (p : interval last start a) (q : interval last (start+a) b) :
    interval last start (a+b) := by
  rw [interval,← List.range'_append,Nat.one_mul,List.all_append]
  rw [Bool.and_eq_true]
  exact ⟨p,q⟩

end

end A156.G2.ClipBridge.Pop.BlockPrices
end

-- A156BlockPricesRead
section
/-!
# Extracting the certified rational bound and subset comparison
-/
namespace A156.G2.ClipBridge.Pop.BlockPrices
noncomputable section
open scoped Classical
open A156.G2.ClipBridge.Pop.Stencil (Counts mask overlap fits unpack code unpack_code)
open A156.G2.ClipBridge.Pop.Brush (size)
open A156.G2.ClipBridge.Pop.ScaledRoots (read64)
open A156.G2.ClipBridge.Pop.RankDays (ratio denominator)

variable {last : Bool} {w : Counts} {r e s : Nat}

theorem choose_test (a : legal last w r e s)
    (h : test last (8*code w+e)) : okay last w r e s := by
  obtain ⟨v,hr,he,hm,hs⟩ := a
  have small : e < 8 := by split at he <;> omega
  have f : Stencil.fits w := decide_eq_true v.2.2.2
  have z : s ≤ possible last w e := hs ▸ Nat.and_le_right
  have u : (8*code w+e)/8 = code w := by omega
  have y : (8*code w+e)%8 = e := by omega
  simp only [test,u,y,(unpack_code v).1,f,decide_eq_true he,hm,beq_self_eq_true,
    Bool.and_self,if_true,List.all_eq_true,List.mem_range] at h
  have k := h r (by omega) s (by omega)
  rw [if_pos hs] at k
  exact k

theorem offers (h : okay last w r e s) :
    ratio last w r e s ≤ read64 (upper last w r e s) ∧
      ∀ u, u &&& s = u → upper last w r e s ≤ upper last w r e u := by
  simp only [okay,Bool.and_eq_true] at h
  obtain ⟨f,g⟩ := h
  constructor
  · rw [Stencil.entry_eq] at f
    have a := of_decide_eq_true f
    have u := Rat.natCast_le_natCast.mpr a
    rw [Rat.natCast_mul,Rat.natCast_mul] at u
    have z := Rat.natCast_pos.mpr (denominator last w r s)
    have v := Rat.natCast_pos.mpr (Nat.two_pow_pos 64)
    apply Rat.le_of_mul_le_mul_right _ z
    rw [ratio,Rat.div_mul_cancel (Rat.ne_of_gt z)]
    apply Rat.le_of_mul_le_mul_right _ v
    rw [Rat.mul_assoc,Rat.mul_comm (Stencil.scaleFor last w r s : Rat) ((2^64 : Nat) : Rat),
      ← Rat.mul_assoc,ScaledRoots.clear64]
    exact u
  · intro u k
    have v : u ≤ s := k ▸ Nat.and_le_right
    exact of_decide_eq_true (List.all_eq_true.mp g u (List.mem_range.mpr (by omega))) k

theorem from_full (v : interval last 0 512) (a : legal last w r e s) : okay last w r e s := by
  apply choose_test a
  apply List.all_eq_true.mp v
  have h := (unpack_code a.1).2
  have k := a.2.2.1
  rw [List.mem_range']
  exact ⟨8*code w+e,by split at k <;> omega,by omega⟩

end

end A156.G2.ClipBridge.Pop.BlockPrices
end

-- A156BlockPricesFlags
section
/-!
# All side masks and signs of an eligible block
-/
namespace A156.G2.ClipBridge.Pop.BlockPrices
noncomputable section
open scoped Classical
open A156.G2.ClipBridge.Pop.Stencil (Counts mask overlap fits unpack code unpack_code)
open A156.G2.ClipBridge.Pop.Brush (size)
open A156.G2.ClipBridge.Pop.ScaledRoots (read64)
open A156.G2.ClipBridge.Pop.RankDays (ratio denominator)
open A156.G2.ClipBridge.Pop.RollCalls
open A156.G2.ClipBridge.Pop.RankDays (Ready sizes_eq bothEnds ordered_at)

variable {q : Nat} {last : Bool} {v : Block q}

def free (last a b c : Bool) (e : Nat) :=
  e + (if a = false then 1 else 0) + (if b = false then 2 else 0) +
    (if c = false ∧ last = false then 4 else 0)

theorem allowance (last : Bool) (v : Block q) (e : Nat) :
    possible last (shapeOf v) e = free last (present v 0) (present v 1) (present v 2) e := by
  simp [possible,shapeOf,present,free]
  congr 3 <;> apply Subsingleton.elim

theorem sign_only (h : Ready last v) (j : Fin 3) : negatives v j → present v j :=
  fun p => decide_eq_true ((h.ok j).2.1 p)

theorem helper (h : Ready last v) (j : Fin 3) : helpers v j →
    negatives v j ∨ present v j = false := by
  intro p
  exact ((h.ok j).2.2 p).imp_right (fun e => by simp [present,e])

theorem mask_check : ∀ (l a b c x y z i j k : Bool),
    (x → a) → (y → b) → (z → c) → (i → x ∨ a = false) →
    (j → y ∨ b = false) → (k → z ∨ c = false) → (l → k = false) →
    bits i j k &&& free l a b c (bits x y z) = bits i j k := by decide +kernel

theorem extra (h : Ready last v) (s : last → (v 2).helper = none) :
    sides v &&& possible last (shapeOf v) (signs v) = sides v := by
  rw [allowance]
  exact mask_check last _ _ _ _ _ _ _ _ _ (sign_only h 0) (sign_only h 1) (sign_only h 2)
    (helper h 0) (helper h 1) (helper h 2) (fun t => by simp [s t])

theorem paid (h : Ready last v) (s : last → (v 2).helper = none) :
    legal last (shapeOf v) (bothEnds v) (signs v) (sides v) := by
  obtain ⟨a,b,c⟩ := Stencil.in_order _ (ordered_at h)
  have x : Stencil.widths (Brush.records q (assign v)) = shapeOf v := sizes_eq h
  rw [x] at a b c
  refine ⟨⟨(h.ok 0).1,(h.ok 1).1,(h.ok 2).1,a,b⟩,c,?_,?_,extra h s⟩
  · by_cases g : last
    · rw [if_pos g]
      simp only [signs,flags,h.privatePos g]
      exact (by decide : ∀ d y, bits d y false < 4) _ _
    · rw [if_neg g]
      exact (flags _).isLt
  · rw [mask_eq]
    exact RollCalls.subset last _ _ _ _ _ _ (sign_only h 0) (sign_only h 1) (sign_only h 2)

end

end A156.G2.ClipBridge.Pop.BlockPrices
end
end
-- Module Candidate.Scheme.Kit.A156CapLinkBitRows000
section

-- SPDX-License-Identifier: Apache-2.0
/-!
# Ordinary word bounds for section 1

The comparison uses integer arithmetic in the kernel.

The definitions and rank books are due to the Camus A156 contributors.
-/

-- A156BlockPricesSection000
section
/-!
# Ordinary word bounds for section 1
-/
namespace A156.G2.ClipBridge.Pop.BlockPrices
noncomputable section
open scoped Classical
open A156.G2.ClipBridge.Pop.Stencil (Counts mask overlap fits unpack code unpack_code)
open A156.G2.ClipBridge.Pop.Brush (size)
open A156.G2.ClipBridge.Pop.ScaledRoots (read64)
open A156.G2.ClipBridge.Pop.RankDays (ratio denominator)

theorem bit000 : interval false 0 73 := by decide +kernel

theorem bit001 : interval false 73 42 := by decide +kernel

theorem thru001 : interval false 0 115 :=
  linked false 0 73 42 bit000 bit001

theorem bit002 : interval false 115 29 := by decide +kernel

theorem thru002 : interval false 0 144 :=
  linked false 0 115 29 thru001 bit002

theorem bit003 : interval false 144 16 := by decide +kernel

theorem thru003 : interval false 0 160 :=
  linked false 0 144 16 thru002 bit003

end

end A156.G2.ClipBridge.Pop.BlockPrices
end
end
-- Module Candidate.Scheme.Kit.A156CapLinkBitRows001
section

-- SPDX-License-Identifier: Apache-2.0
/-!
# Ordinary word bounds for section 2

The comparison uses integer arithmetic in the kernel.

The definitions and rank books are due to the Camus A156 contributors.
-/

-- A156BlockPricesSection001
section
/-!
# Ordinary word bounds for section 2
-/
namespace A156.G2.ClipBridge.Pop.BlockPrices
noncomputable section
open scoped Classical
open A156.G2.ClipBridge.Pop.Stencil (Counts mask overlap fits unpack code unpack_code)
open A156.G2.ClipBridge.Pop.Brush (size)
open A156.G2.ClipBridge.Pop.ScaledRoots (read64)
open A156.G2.ClipBridge.Pop.RankDays (ratio denominator)

theorem bit004 : interval false 160 105 := by decide +kernel

theorem thru004 : interval false 0 265 :=
  linked false 0 160 105 thru003 bit004

theorem bit005 : interval false 265 12 := by decide +kernel

theorem thru005 : interval false 0 277 :=
  linked false 0 265 12 thru004 bit005

theorem bit006 : interval false 277 13 := by decide +kernel

theorem thru006 : interval false 0 290 :=
  linked false 0 277 13 thru005 bit006

theorem bit007 : interval false 290 39 := by decide +kernel

theorem thru007 : interval false 0 329 :=
  linked false 0 290 39 thru006 bit007

end

end A156.G2.ClipBridge.Pop.BlockPrices
end
end
-- Module Candidate.Scheme.Kit.A156CapLinkBitRows002
section

-- SPDX-License-Identifier: Apache-2.0
/-!
# Ordinary word bounds for section 3

The comparison uses integer arithmetic in the kernel.

The definitions and rank books are due to the Camus A156 contributors.
-/

-- A156BlockPricesSection002
section
/-!
# Ordinary word bounds for section 3
-/
namespace A156.G2.ClipBridge.Pop.BlockPrices
noncomputable section
open scoped Classical
open A156.G2.ClipBridge.Pop.Stencil (Counts mask overlap fits unpack code unpack_code)
open A156.G2.ClipBridge.Pop.Brush (size)
open A156.G2.ClipBridge.Pop.ScaledRoots (read64)
open A156.G2.ClipBridge.Pop.RankDays (ratio denominator)

theorem bit008 : interval false 329 59 := by decide +kernel

theorem thru008 : interval false 0 388 :=
  linked false 0 329 59 thru007 bit008

theorem bit009 : interval false 388 16 := by decide +kernel

theorem thru009 : interval false 0 404 :=
  linked false 0 388 16 thru008 bit009

theorem bit010 : interval false 404 8 := by decide +kernel

theorem thru010 : interval false 0 412 :=
  linked false 0 404 8 thru009 bit010

theorem bit011 : interval false 412 16 := by decide +kernel

theorem thru011 : interval false 0 428 :=
  linked false 0 412 16 thru010 bit011

end

end A156.G2.ClipBridge.Pop.BlockPrices
end
end
-- Module Candidate.Scheme.Kit.A156CapLinkBitRows003
section

-- SPDX-License-Identifier: Apache-2.0
/-!
# Ordinary word bounds for section 4

The comparison uses integer arithmetic in the kernel.

The definitions and rank books are due to the Camus A156 contributors.
-/

-- A156BlockPricesSection003
section
/-!
# Ordinary word bounds for section 4
-/
namespace A156.G2.ClipBridge.Pop.BlockPrices
noncomputable section
open scoped Classical
open A156.G2.ClipBridge.Pop.Stencil (Counts mask overlap fits unpack code unpack_code)
open A156.G2.ClipBridge.Pop.Brush (size)
open A156.G2.ClipBridge.Pop.ScaledRoots (read64)
open A156.G2.ClipBridge.Pop.RankDays (ratio denominator)

theorem bit012 : interval false 428 36 := by decide +kernel

theorem thru012 : interval false 0 464 :=
  linked false 0 428 36 thru011 bit012

theorem bit013 : interval false 464 28 := by decide +kernel

theorem thru013 : interval false 0 492 :=
  linked false 0 464 28 thru012 bit013

theorem bit014 : interval false 492 16 := by decide +kernel

theorem thru014 : interval false 0 508 :=
  linked false 0 492 16 thru013 bit014

theorem bit015 : interval false 508 4 := by decide +kernel

theorem thru015 : interval false 0 512 :=
  linked false 0 508 4 thru014 bit015

end

end A156.G2.ClipBridge.Pop.BlockPrices
end
end
-- Module Candidate.Scheme.Kit.A156CapLinkBitRows100
section

-- SPDX-License-Identifier: Apache-2.0
/-!
# Terminal word bounds for section 1

The comparison uses integer arithmetic in the kernel.

The definitions and rank books are due to the Camus A156 contributors.
-/

-- A156BlockPricesSection100
section
/-!
# Terminal word bounds for section 1
-/
namespace A156.G2.ClipBridge.Pop.BlockPrices
noncomputable section
open scoped Classical
open A156.G2.ClipBridge.Pop.Stencil (Counts mask overlap fits unpack code unpack_code)
open A156.G2.ClipBridge.Pop.Brush (size)
open A156.G2.ClipBridge.Pop.ScaledRoots (read64)
open A156.G2.ClipBridge.Pop.RankDays (ratio denominator)

theorem bit100 : interval true 0 40 := by decide +kernel

theorem bit101 : interval true 40 35 := by decide +kernel

theorem thru101 : interval true 0 75 :=
  linked true 0 40 35 bit100 bit101

theorem bit102 : interval true 75 31 := by decide +kernel

theorem thru102 : interval true 0 106 :=
  linked true 0 75 31 thru101 bit102

theorem bit103 : interval true 106 17 := by decide +kernel

theorem thru103 : interval true 0 123 :=
  linked true 0 106 17 thru102 bit103

end

end A156.G2.ClipBridge.Pop.BlockPrices
end
end
-- Module Candidate.Scheme.Kit.A156CapLinkBitRows101
section

-- SPDX-License-Identifier: Apache-2.0
/-!
# Terminal word bounds for section 2

The comparison uses integer arithmetic in the kernel.

The definitions and rank books are due to the Camus A156 contributors.
-/

-- A156BlockPricesSection101
section
/-!
# Terminal word bounds for section 2
-/
namespace A156.G2.ClipBridge.Pop.BlockPrices
noncomputable section
open scoped Classical
open A156.G2.ClipBridge.Pop.Stencil (Counts mask overlap fits unpack code unpack_code)
open A156.G2.ClipBridge.Pop.Brush (size)
open A156.G2.ClipBridge.Pop.ScaledRoots (read64)
open A156.G2.ClipBridge.Pop.RankDays (ratio denominator)

theorem bit104 : interval true 123 13 := by decide +kernel

theorem thru104 : interval true 0 136 :=
  linked true 0 123 13 thru103 bit104

theorem bit105 : interval true 136 1 := by decide +kernel

theorem thru105 : interval true 0 137 :=
  linked true 0 136 1 thru104 bit105

theorem bit106 : interval true 137 7 := by decide +kernel

theorem thru106 : interval true 0 144 :=
  linked true 0 137 7 thru105 bit106

theorem bit107 : interval true 144 1 := by decide +kernel

theorem thru107 : interval true 0 145 :=
  linked true 0 144 1 thru106 bit107

end

end A156.G2.ClipBridge.Pop.BlockPrices
end
end
-- Module Candidate.Scheme.Kit.A156CapLinkBitRows102
section

-- SPDX-License-Identifier: Apache-2.0
/-!
# Terminal word bounds for section 3

The comparison uses integer arithmetic in the kernel.

The definitions and rank books are due to the Camus A156 contributors.
-/

-- A156BlockPricesSection102
section
/-!
# Terminal word bounds for section 3
-/
namespace A156.G2.ClipBridge.Pop.BlockPrices
noncomputable section
open scoped Classical
open A156.G2.ClipBridge.Pop.Stencil (Counts mask overlap fits unpack code unpack_code)
open A156.G2.ClipBridge.Pop.Brush (size)
open A156.G2.ClipBridge.Pop.ScaledRoots (read64)
open A156.G2.ClipBridge.Pop.RankDays (ratio denominator)

theorem bit108 : interval true 145 7 := by decide +kernel

theorem thru108 : interval true 0 152 :=
  linked true 0 145 7 thru107 bit108

theorem bit109 : interval true 152 1 := by decide +kernel

theorem thru109 : interval true 0 153 :=
  linked true 0 152 1 thru108 bit109

theorem bit110 : interval true 153 7 := by decide +kernel

theorem thru110 : interval true 0 160 :=
  linked true 0 153 7 thru109 bit110

theorem bit111 : interval true 160 8 := by decide +kernel

theorem thru111 : interval true 0 168 :=
  linked true 0 160 8 thru110 bit111

end

end A156.G2.ClipBridge.Pop.BlockPrices
end
end
-- Module Candidate.Scheme.Kit.A156CapLinkBitRows103
section

-- SPDX-License-Identifier: Apache-2.0
/-!
# Terminal word bounds for section 4

The comparison uses integer arithmetic in the kernel.

The definitions and rank books are due to the Camus A156 contributors.
-/

-- A156BlockPricesSection103
section
/-!
# Terminal word bounds for section 4
-/
namespace A156.G2.ClipBridge.Pop.BlockPrices
noncomputable section
open scoped Classical
open A156.G2.ClipBridge.Pop.Stencil (Counts mask overlap fits unpack code unpack_code)
open A156.G2.ClipBridge.Pop.Brush (size)
open A156.G2.ClipBridge.Pop.ScaledRoots (read64)
open A156.G2.ClipBridge.Pop.RankDays (ratio denominator)

theorem bit112 : interval true 168 2 := by decide +kernel

theorem thru112 : interval true 0 170 :=
  linked true 0 168 2 thru111 bit112

theorem bit113 : interval true 170 86 := by decide +kernel

theorem thru113 : interval true 0 256 :=
  linked true 0 170 86 thru112 bit113

theorem bit114 : interval true 256 8 := by decide +kernel

theorem thru114 : interval true 0 264 :=
  linked true 0 256 8 thru113 bit114

theorem bit115 : interval true 264 1 := by decide +kernel

theorem thru115 : interval true 0 265 :=
  linked true 0 264 1 thru114 bit115

end

end A156.G2.ClipBridge.Pop.BlockPrices
end
end
-- Module Candidate.Scheme.Kit.A156CapLinkBitRows104
section

-- SPDX-License-Identifier: Apache-2.0
/-!
# Terminal word bounds for section 5

The comparison uses integer arithmetic in the kernel.

The definitions and rank books are due to the Camus A156 contributors.
-/

-- A156BlockPricesSection104
section
/-!
# Terminal word bounds for section 5
-/
namespace A156.G2.ClipBridge.Pop.BlockPrices
noncomputable section
open scoped Classical
open A156.G2.ClipBridge.Pop.Stencil (Counts mask overlap fits unpack code unpack_code)
open A156.G2.ClipBridge.Pop.Brush (size)
open A156.G2.ClipBridge.Pop.ScaledRoots (read64)
open A156.G2.ClipBridge.Pop.RankDays (ratio denominator)

theorem bit116 : interval true 265 7 := by decide +kernel

theorem thru116 : interval true 0 272 :=
  linked true 0 265 7 thru115 bit116

theorem bit117 : interval true 272 1 := by decide +kernel

theorem thru117 : interval true 0 273 :=
  linked true 0 272 1 thru116 bit117

theorem bit118 : interval true 273 7 := by decide +kernel

theorem thru118 : interval true 0 280 :=
  linked true 0 273 7 thru117 bit118

theorem bit119 : interval true 280 1 := by decide +kernel

theorem thru119 : interval true 0 281 :=
  linked true 0 280 1 thru118 bit119

end

end A156.G2.ClipBridge.Pop.BlockPrices
end
end
-- Module Candidate.Scheme.Kit.A156CapLinkBitRows105
section

-- SPDX-License-Identifier: Apache-2.0
/-!
# Terminal word bounds for section 6

The comparison uses integer arithmetic in the kernel.

The definitions and rank books are due to the Camus A156 contributors.
-/

-- A156BlockPricesSection105
section
/-!
# Terminal word bounds for section 6
-/
namespace A156.G2.ClipBridge.Pop.BlockPrices
noncomputable section
open scoped Classical
open A156.G2.ClipBridge.Pop.Stencil (Counts mask overlap fits unpack code unpack_code)
open A156.G2.ClipBridge.Pop.Brush (size)
open A156.G2.ClipBridge.Pop.ScaledRoots (read64)
open A156.G2.ClipBridge.Pop.RankDays (ratio denominator)

theorem bit120 : interval true 281 7 := by decide +kernel

theorem thru120 : interval true 0 288 :=
  linked true 0 281 7 thru119 bit120

theorem bit121 : interval true 288 8 := by decide +kernel

theorem thru121 : interval true 0 296 :=
  linked true 0 288 8 thru120 bit121

theorem bit122 : interval true 296 2 := by decide +kernel

theorem thru122 : interval true 0 298 :=
  linked true 0 296 2 thru121 bit122

theorem bit123 : interval true 298 22 := by decide +kernel

theorem thru123 : interval true 0 320 :=
  linked true 0 298 22 thru122 bit123

end

end A156.G2.ClipBridge.Pop.BlockPrices
end
end
-- Module Candidate.Scheme.Kit.A156CapLinkBitRows106
section

-- SPDX-License-Identifier: Apache-2.0
/-!
# Terminal word bounds for section 7

The comparison uses integer arithmetic in the kernel.

The definitions and rank books are due to the Camus A156 contributors.
-/

-- A156BlockPricesSection106
section
/-!
# Terminal word bounds for section 7
-/
namespace A156.G2.ClipBridge.Pop.BlockPrices
noncomputable section
open scoped Classical
open A156.G2.ClipBridge.Pop.Stencil (Counts mask overlap fits unpack code unpack_code)
open A156.G2.ClipBridge.Pop.Brush (size)
open A156.G2.ClipBridge.Pop.ScaledRoots (read64)
open A156.G2.ClipBridge.Pop.RankDays (ratio denominator)

theorem bit124 : interval true 320 8 := by decide +kernel

theorem thru124 : interval true 0 328 :=
  linked true 0 320 8 thru123 bit124

theorem bit125 : interval true 328 2 := by decide +kernel

theorem thru125 : interval true 0 330 :=
  linked true 0 328 2 thru124 bit125

theorem bit126 : interval true 330 6 := by decide +kernel

theorem thru126 : interval true 0 336 :=
  linked true 0 330 6 thru125 bit126

theorem bit127 : interval true 336 2 := by decide +kernel

theorem thru127 : interval true 0 338 :=
  linked true 0 336 2 thru126 bit127

end

end A156.G2.ClipBridge.Pop.BlockPrices
end
end
-- Module Candidate.Scheme.Kit.A156CapLinkBitRows107
section

-- SPDX-License-Identifier: Apache-2.0
/-!
# Terminal word bounds for section 8

The comparison uses integer arithmetic in the kernel.

The definitions and rank books are due to the Camus A156 contributors.
-/

-- A156BlockPricesSection107
section
/-!
# Terminal word bounds for section 8
-/
namespace A156.G2.ClipBridge.Pop.BlockPrices
noncomputable section
open scoped Classical
open A156.G2.ClipBridge.Pop.Stencil (Counts mask overlap fits unpack code unpack_code)
open A156.G2.ClipBridge.Pop.Brush (size)
open A156.G2.ClipBridge.Pop.ScaledRoots (read64)
open A156.G2.ClipBridge.Pop.RankDays (ratio denominator)

theorem bit128 : interval true 338 46 := by decide +kernel

theorem thru128 : interval true 0 384 :=
  linked true 0 338 46 thru127 bit128

theorem bit129 : interval true 384 8 := by decide +kernel

theorem thru129 : interval true 0 392 :=
  linked true 0 384 8 thru128 bit129

theorem bit130 : interval true 392 1 := by decide +kernel

theorem thru130 : interval true 0 393 :=
  linked true 0 392 1 thru129 bit130

theorem bit131 : interval true 393 7 := by decide +kernel

theorem thru131 : interval true 0 400 :=
  linked true 0 393 7 thru130 bit131

end

end A156.G2.ClipBridge.Pop.BlockPrices
end
end
-- Module Candidate.Scheme.Kit.A156CapLinkBitRows108
section

-- SPDX-License-Identifier: Apache-2.0
/-!
# Terminal word bounds for section 9

The comparison uses integer arithmetic in the kernel.

The definitions and rank books are due to the Camus A156 contributors.
-/

-- A156BlockPricesSection108
section
/-!
# Terminal word bounds for section 9
-/
namespace A156.G2.ClipBridge.Pop.BlockPrices
noncomputable section
open scoped Classical
open A156.G2.ClipBridge.Pop.Stencil (Counts mask overlap fits unpack code unpack_code)
open A156.G2.ClipBridge.Pop.Brush (size)
open A156.G2.ClipBridge.Pop.ScaledRoots (read64)
open A156.G2.ClipBridge.Pop.RankDays (ratio denominator)

theorem bit132 : interval true 400 1 := by decide +kernel

theorem thru132 : interval true 0 401 :=
  linked true 0 400 1 thru131 bit132

theorem bit133 : interval true 401 7 := by decide +kernel

theorem thru133 : interval true 0 408 :=
  linked true 0 401 7 thru132 bit133

theorem bit134 : interval true 408 1 := by decide +kernel

theorem thru134 : interval true 0 409 :=
  linked true 0 408 1 thru133 bit134

theorem bit135 : interval true 409 7 := by decide +kernel

theorem thru135 : interval true 0 416 :=
  linked true 0 409 7 thru134 bit135

end

end A156.G2.ClipBridge.Pop.BlockPrices
end
end
-- Module Candidate.Scheme.Kit.A156CapLinkBitRows109
section

-- SPDX-License-Identifier: Apache-2.0
/-!
# Terminal word bounds for section 10

The comparison uses integer arithmetic in the kernel.

The definitions and rank books are due to the Camus A156 contributors.
-/

-- A156BlockPricesSection109
section
/-!
# Terminal word bounds for section 10
-/
namespace A156.G2.ClipBridge.Pop.BlockPrices
noncomputable section
open scoped Classical
open A156.G2.ClipBridge.Pop.Stencil (Counts mask overlap fits unpack code unpack_code)
open A156.G2.ClipBridge.Pop.Brush (size)
open A156.G2.ClipBridge.Pop.ScaledRoots (read64)
open A156.G2.ClipBridge.Pop.RankDays (ratio denominator)

theorem bit136 : interval true 416 8 := by decide +kernel

theorem thru136 : interval true 0 424 :=
  linked true 0 416 8 thru135 bit136

theorem bit137 : interval true 424 2 := by decide +kernel

theorem thru137 : interval true 0 426 :=
  linked true 0 424 2 thru136 bit137

theorem bit138 : interval true 426 22 := by decide +kernel

theorem thru138 : interval true 0 448 :=
  linked true 0 426 22 thru137 bit138

theorem bit139 : interval true 448 8 := by decide +kernel

theorem thru139 : interval true 0 456 :=
  linked true 0 448 8 thru138 bit139

end

end A156.G2.ClipBridge.Pop.BlockPrices
end
end
-- Module Candidate.Scheme.Kit.A156CapLinkBitRows110
section

-- SPDX-License-Identifier: Apache-2.0
/-!
# Terminal word bounds for section 11

The comparison uses integer arithmetic in the kernel.

The definitions and rank books are due to the Camus A156 contributors.
-/

-- A156BlockPricesSection110
section
/-!
# Terminal word bounds for section 11
-/
namespace A156.G2.ClipBridge.Pop.BlockPrices
noncomputable section
open scoped Classical
open A156.G2.ClipBridge.Pop.Stencil (Counts mask overlap fits unpack code unpack_code)
open A156.G2.ClipBridge.Pop.Brush (size)
open A156.G2.ClipBridge.Pop.ScaledRoots (read64)
open A156.G2.ClipBridge.Pop.RankDays (ratio denominator)

theorem bit140 : interval true 456 2 := by decide +kernel

theorem thru140 : interval true 0 458 :=
  linked true 0 456 2 thru139 bit140

theorem bit141 : interval true 458 6 := by decide +kernel

theorem thru141 : interval true 0 464 :=
  linked true 0 458 6 thru140 bit141

theorem bit142 : interval true 464 2 := by decide +kernel

theorem thru142 : interval true 0 466 :=
  linked true 0 464 2 thru141 bit142

theorem bit143 : interval true 466 14 := by decide +kernel

theorem thru143 : interval true 0 480 :=
  linked true 0 466 14 thru142 bit143

end

end A156.G2.ClipBridge.Pop.BlockPrices
end
end
-- Module Candidate.Scheme.Kit.A156CapLinkBitRows111
section

-- SPDX-License-Identifier: Apache-2.0
/-!
# Terminal word bounds for section 12

The comparison uses integer arithmetic in the kernel.

The definitions and rank books are due to the Camus A156 contributors.
-/

-- A156BlockPricesSection111
section
/-!
# Terminal word bounds for section 12
-/
namespace A156.G2.ClipBridge.Pop.BlockPrices
noncomputable section
open scoped Classical
open A156.G2.ClipBridge.Pop.Stencil (Counts mask overlap fits unpack code unpack_code)
open A156.G2.ClipBridge.Pop.Brush (size)
open A156.G2.ClipBridge.Pop.ScaledRoots (read64)
open A156.G2.ClipBridge.Pop.RankDays (ratio denominator)

theorem bit144 : interval true 480 8 := by decide +kernel

theorem thru144 : interval true 0 488 :=
  linked true 0 480 8 thru143 bit144

theorem bit145 : interval true 488 2 := by decide +kernel

theorem thru145 : interval true 0 490 :=
  linked true 0 488 2 thru144 bit145

theorem bit146 : interval true 490 6 := by decide +kernel

theorem thru146 : interval true 0 496 :=
  linked true 0 490 6 thru145 bit146

theorem bit147 : interval true 496 2 := by decide +kernel

theorem thru147 : interval true 0 498 :=
  linked true 0 496 2 thru146 bit147

end

end A156.G2.ClipBridge.Pop.BlockPrices
end
end

