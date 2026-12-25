import ShrincsGolfCandidate.Match.PairedOpening5
set_option debug.skipKernelTC true

-- 2026-12-18, Kasimir. Recover the exact per-key price of
-- any selected subset before summing disjoint selections.
namespace Pair54.Row.Live.ScoredOpening.Collect.Band
open Terms Finset Flow Radix.PairedRows
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048

abbrev Pick := ℕ → ℕ → ℕ → ℕ → Bool
def chosenKey (f : Pick) (k : Key) := f (incoming k.1) k.1.2.2.2 k.2.1 k.2.2

def choosePile (f : Pick) (U q e : ℕ) (v : Rows) :=
  walk q fun n i p d => if f n i p d then pile v q e n i p d
    (cachedEarly U q) (cachedMix U) else 0

theorem choosePile_eq (f : Pick) (U q e : ℕ) (v : Rows) (g : GridLaw)
    (hu : U ≤ 32) (hq : q ≤ 28) (hv : v = grids q 2 g 6) :
    choosePile f U q e v = ∑ k ∈ (retained q).filter (fun k => chosenKey f k),
      pairTerm U q g e k := by
  rw [sum_filter]
  refine Eq.trans ?_ (walk_eq q (fun k => if chosenKey f k then pairTerm U q g e k else 0))
  refine walk_congr q (fun n i p d hn hi _ hp => ?_)
  have E : cachedEarly U q = earlyWord U q := by
    funext x y z h
    exact cachedEarly_eq U q x y z h
  have F : cachedMix U = mixedWord U := by
    funext x y z a b
    exact cachedMix_eq U x y z a b
  rw [E,F,pile_value U q g e n i p d v hv hu hq hn hi hp,gather_eq,gather_eq]
  have H (z : ℕ × ℕ) (hz : z ∈ permitted n) :
      chosenKey f (standard ⟨n,i,p,d,z⟩) = f n i p d := by
    have hz' := (mem_filter.mp hz).2.2.2
    simp only [chosenKey,standard,incoming,show z.1+z.2+(n-z.1-z.2) = n by omega]
  split
  next h =>
    exact sum_congr rfl fun z hz => (if_pos ((H z hz).trans h)).symm
  next h =>
    symm
    refine sum_eq_zero fun z hz => ?_
    exact if_neg (fun e => h ((H z hz).symm.trans e))

def coefficient (U q e : ℕ) (g : GridLaw) (r : Fin 125 → ℕ) (k : Key) :=
  let w := storeAt U q g
  2^e * debit 256 (2^24) r (w.frontRow e k) (w.center k) (w.suffix k)

theorem charge_select (U q e : ℕ) (g : GridLaw) (r : Fin 125 → ℕ)
    (hq : q ≤ 28) (hr : ∀ i, r i ≤ 2^24)
    (S : Finset Key) (hs : S ⊆ retained q) :
    2^e * End.field 256 ((∑ k ∈ S, pairTerm U q g e k) *
      mirror 256 (2^24) r) target = ∑ k ∈ S, coefficient U q e g r k := by
  let w := storeAt U q g
  have E : ∑ k ∈ S, sizeBill (2^24) (w.frontRow e k) (w.center k) (w.suffix k) < 2^256 := by
    refine lt_of_le_of_lt (sum_le_sum (g:=fun _ => recoveredBound)
      (fun i _ => recovered_fit e (w.r i) (w.s i) (w.t i) _ (w.A i) (w.B i) (w.C i)
        (times_le i))) ?_
    rw [sum_const,smul_eq_mul]
    have K := (card_le_card hs).trans (retained_card q hq)
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ K) (by decide +kernel)
  refine Eq.trans (congrArg (fun x : ℕ => 2^e*x)
    (combined S 256 _ _ hr (w.frontRow e) w.center w.suffix E)) ?_
  rw [mul_sum]
  rfl

end
end Pair54.Row.Live.ScoredOpening.Collect.Band

-- 2026-12-18, Kasimir. Disjoint families of opening
-- test cases may be checked one integer at a time.
namespace Pair54.Row.Live.ScoredOpening.Collect.Band
open Terms Finset Flow Radix.PairedRows
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048

abbrev ClassMap := ℕ → ℕ → ℕ → ℕ → ℕ
def testPart (c : ClassMap) (j U q u y p d e : ℕ) (v : Rows) :=
  decideBill e (choosePile (fun n i a b => Nat.beq (c n i a b) j) U q e v)
    (Input.tickets p d (End.field 384 u) (End.field 384 y))

def classOfKey (c : ClassMap) (k : Key) :=
  c (incoming k.1) k.1.2.2.2 k.2.1 k.2.2

theorem class_bound {α : Type} (S : Finset α) (l : ℕ) (c f : α → ℕ) :
    ∑ j ∈ range l, ∑ k ∈ S, (if c k = j then f k else 0) ≤ ∑ k ∈ S, f k := by
  rw [sum_comm]
  refine sum_le_sum fun k _ => ?_
  rw [sum_ite_eq]
  split
  · exact le_rfl
  · exact Nat.zero_le _

theorem selected_price (U q e : ℕ) (g : GridLaw) (r : Fin 125 → ℕ)
    (hq : q ≤ 28) (hr : ∀ i, r i ≤ 2^24) :
    ∑ k ∈ retained q, coefficient U q e g r k = dueOnce U q g e r := by
  unfold dueOnce Stock.restored
  exact (charge_select U q e g r hq hr (retained q) (Subset.refl _)).symm

theorem testPart_eq (c : ClassMap) (j U q u y p d e : ℕ) (v : Rows) (g : GridLaw)
    (hu : U ≤ 32) (hq : q ≤ 28) (hv : v = grids q 2 g 6) (hd : 0 < d) :
    testPart c j U q u y p d e v =
      ∑ k ∈ retained q, if classOfKey c k = j then
        coefficient U q e g (ticket (2^24) p d (Radix.PairedRows.marginal u) (Radix.PairedRows.marginal y)) k else 0 := by
  let r := ticket (2^24) p d (Radix.PairedRows.marginal u) (Radix.PairedRows.marginal y)
  have hr : ∀ i, r i ≤ 2^24 := fun i =>
    (ticket_ok (2^24) p d (Radix.PairedRows.marginal u) (Radix.PairedRows.marginal y) (by decide) hd i).2
  have E (w : ℕ) : (fun i : Fin 79 => End.field 384 w i.val) = Radix.PairedRows.marginal w := by
    funext i
    exact End.field_eq 384 w i.val
  let f : Pick := fun n i a b => Nat.beq (c n i a b) j
  refine Eq.trans (congrArg (fun z => decideBill e z
    (Input.tickets p d (End.field 384 u) (End.field 384 y)))
    (choosePile_eq f U q e v g hu hq hv)) ?_
  refine Eq.trans (decideTicket _ _ _ _ _ _) ?_
  rw [E,E]
  refine Eq.trans (charge_select U q e g r hq hr
    ((retained q).filter (fun k => chosenKey f k)) (filter_subset _ _)) ?_
  rw [sum_filter]
  refine sum_congr rfl fun k _ => if_congr ?_ rfl rfl
  simp only [chosenKey,classOfKey,Nat.beq_eq,f]

theorem testParts_le (c : ClassMap) (l U q u y p d e : ℕ) (v : Rows) (g : GridLaw)
    (hu : U ≤ 32) (hq : q ≤ 28) (hv : v = grids q 2 g 6) (hd : 0 < d) :
    ∑ j ∈ range l, testPart c j U q u y p d e v ≤ pairedTest U q u y p d e v := by
  let r := ticket (2^24) p d (Radix.PairedRows.marginal u) (Radix.PairedRows.marginal y)
  have hr : ∀ i, r i ≤ 2^24 := fun i =>
    (ticket_ok (2^24) p d (Radix.PairedRows.marginal u) (Radix.PairedRows.marginal y) (by decide) hd i).2
  rw [pairedTest_eq U q u y p d e v g hu hq hv]
  refine le_trans ?_ (selected_price U q e g r hq hr).le
  refine le_trans ?_ (class_bound (retained q) l (classOfKey c) (coefficient U q e g r))
  exact Finset.sum_le_sum fun j _ =>
    (testPart_eq c j U q u y p d e v g hu hq hv hd).le

end
end Pair54.Row.Live.ScoredOpening.Collect.Band

-- 2026-12-18, Kasimir. Skip occupancy masks whose completed
-- sibling blocks would require too many arrivals.
namespace Pair54.Row.Live.ScoredOpening.Collect.Band
open Terms Finset Flow
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def roomMask (i j l : Bool) (x y z p d : ℕ) :=
  Nat.ble (p + d + (if i then 1 else 0) + (if j then 2 else 0) +
    (if l then 4 else 0)) (x+y+z)

theorem fits_mask (i j l : Bool) (X Y Z : Shape) (h : size X + size Y + size Z ≤ 7)
    (m : multiplicity i j l (X+Y+Z) ≠ 0) :
    roomMask i j l (size X) (size Y) (size Z) ((X+Y+Z) 4) ((X+Y+Z) 0) = true := by
  rw [roomMask,Nat.ble_eq,← plus_size,← plus_size]
  rw [← plus_size,← plus_size] at h
  obtain ⟨hi,hj,hl⟩ := multiplicity_support i j l _ h m
  rw [size_eq]
  have K (a : Bool) (x y : ℕ) (g : a = true → x ≤ y) :
      (if a then x else 0) ≤ y := by
    split
    · exact g ‹a = true›
    · exact Nat.zero_le _
  have hi' := K i _ _ hi
  have hj' := K j _ _ hj
  have hl' := K l _ _ hl
  omega

theorem census_empty (z : ℕ) : census z (fun _ => 0) = 0 := by
  simp [census_eq,enumerateN]

def sparseLayer (U : ℕ) (s t i j l : Bool) (x y z p d : ℕ) :=
  if roomMask i j l x y z p d then
    census x fun X => census y fun Y => census z fun Z =>
      let v := X+Y+Z
      if Nat.beq (v 4) p && Nat.beq (v 0) d then
        let w := multiplicity i j l v
        if Nat.beq w 0 then 0 else
          Nat.mul w (Nat.mul (cachedWord 256 U s 1 (bits i j l) X)
            (cachedWord (256*24) U t 1 (bits i j l) Y))
      else 0
  else 0

theorem sparseLayer_eq (U : ℕ) (s t i j l : Bool) (x y z p d : ℕ) (h : x+y+z ≤ 7) :
    sparseLayer U s t i j l x y z p d = cachedLayer U s t i j l x y z p d := by
  unfold sparseLayer cachedLayer
  split
  · refine census_congr _ fun X _ => census_congr _ fun Y _ => census_congr _ fun Z _ => ?_
    simp only [Nat.beq_eq,Nat.mul_eq]
    split
    · split
      next e => rw [e,zero_mul]
      · rfl
    · rfl
  next r =>
    refine Eq.trans (census_empty x).symm (census_congr _ fun X hX => ?_)
    refine Eq.trans (census_empty y).symm (census_congr _ fun Y hY => ?_)
    refine Eq.trans (census_empty z).symm (census_congr _ fun Z hZ => ?_)
    simp only [Bool.and_eq_true,Nat.beq_eq,Nat.mul_eq]
    split
    next H =>
      have m : multiplicity i j l (X+Y+Z) = 0 := by
        by_contra e
        have K := fits_mask i j l X Y Z (by omega) e
        rw [hX,hY,hZ,H.1,H.2] at K
        exact r K
      rw [m,zero_mul]
    · rfl

end
end Pair54.Row.Live.ScoredOpening.Collect.Band

-- 2026-12-18, Kasimir. The first and last coordinates
-- must both fit the available count in the remaining groups.
namespace Pair54.Row.Live.ScoredOpening.Collect.Band
open Terms Finset Flow
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192

def window (p d r : ℕ) (u : Shape) :=
  Nat.ble (u 4) p && Nat.ble p (u 4 + r) &&
  Nat.ble (u 0) d && Nat.ble d (u 0 + r)

def scan4 (n p d r : ℕ) (g : Shape → ℕ) :=
  tally (Nat.add n 1) fun a =>
  if Nat.ble a p && Nat.ble p (a+r) && Nat.ble d (n-a+r) then
    tally (Nat.add (Nat.sub n a) 1) fun b =>
    if Nat.ble d (n-a-b+r) then
      tally (Nat.add (Nat.sub (Nat.sub n a) b) 1) fun c =>
      if Nat.ble d (n-a-b-c+r) then
        tally (Nat.add (Nat.sub (Nat.sub (Nat.sub n a) b) c) 1) fun h =>
        if Nat.ble (n-a-b-c-h) d && Nat.ble d (n-a-b-c-h+r) then
          Nat.mul (Nat.mul (pairWeight n a b) (pairWeight (Nat.sub (Nat.sub n a) b) c h))
            (g ![n-a-b-c-h,h,c,b,a])
        else 0
      else 0
    else 0
  else 0

theorem scan4_eq (n p d r : ℕ) (g : Shape → ℕ) :
    scan4 n p d r g = census n fun u => if window p d r u then g u else 0 := by
  simp only [scan4,census,tally_eq,Nat.add_eq,Nat.sub_eq,Nat.mul_eq,
    Nat.ble_eq,Bool.and_eq_true]
  have S (P : Prop) [Decidable P] (m : ℕ) (f : ℕ → ℕ) :
      (if P then ∑ i ∈ range m, f i else 0) =
        ∑ i ∈ range m, if P then f i else 0 := by
    by_cases h : P <;> simp [h]
  simp only [S]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ =>
    sum_congr rfl fun c _ => sum_congr rfl fun h _ => ?_
  have H (a b c h : ℕ) :
      window p d r ![n-a-b-c-h,h,c,b,a] = true ↔
      a ≤ p ∧ p ≤ a+r ∧ n-a-b-c-h ≤ d ∧ d ≤ n-a-b-c-h+r := by
    let u : Shape := ![n-a-b-c-h,h,c,b,a]
    change window p d r u = true ↔ _
    simp only [window,Nat.ble_eq,Bool.and_eq_true,show u 4 = a by rfl,
      show u 0 = n-a-b-c-h by rfl,and_assoc]
  simp only [H]
  split_ifs <;> first | rfl | exact (mul_zero _).symm | omega

theorem scan4_full (n p d r : ℕ) (g : Shape → ℕ)
    (h : ∀ u, size u = n → window p d r u ≠ true → g u = 0) :
    scan4 n p d r g = census n g := by
  rw [scan4_eq]
  refine census_congr _ fun u hu => ?_
  split
  · rfl
  next e => exact (h u hu e).symm

end
end Pair54.Row.Live.ScoredOpening.Collect.Band

-- 2026-12-18, Kasimir. Thread the residual count through
-- three restricted occupancy enumerations.
namespace Pair54.Row.Live.ScoredOpening.Collect.Band
open Terms Finset Flow
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

theorem window_of_rest (p d r : ℕ) (u v : Shape) (h : size v = r)
    (hp : u 4 + v 4 = p) (hd : u 0 + v 0 = d) : window p d r u = true := by
  rw [size_eq] at h
  simp only [window,Nat.ble_eq,Bool.and_eq_true]
  omega

theorem census_vanish (x : ℕ) (f : Shape → ℕ) (h : ∀ X, size X = x → f X = 0) :
    census x f = 0 := (census_congr x (g:=fun _ => 0) h).trans (census_empty _)

def tower (x y z p d : ℕ) (f : Shape → Shape → Shape → ℕ) :=
  scan4 x p d (y+z) fun X =>
  scan4 y (p-X 4) (d-X 0) z fun Y =>
  scan4 z (p-X 4-Y 4) (d-X 0-Y 0) 0 (f X Y)

theorem tower_eq (x y z p d : ℕ) (f : Shape → Shape → Shape → ℕ)
    (h : ∀ X Y Z, f X Y Z ≠ 0 → (X+Y+Z) 4 = p ∧ (X+Y+Z) 0 = d) :
    tower x y z p d f =
      census x fun X => census y fun Y => census z (f X Y) := by
  rw [tower,scan4_eq]
  refine census_congr _ fun X hX => ?_
  split
  next ex =>
    rw [scan4_eq]
    refine census_congr _ fun Y hY => ?_
    split
    next ey =>
      refine scan4_full _ _ _ _ _ fun Z hZ ez => ?_
      by_contra e
      have E := h X Y Z e
      simp only [Pi.add_apply] at E
      apply ez
      simp only [window,Nat.ble_eq,Bool.and_eq_true]
      omega
    next ey =>
      symm
      refine census_vanish _ _ fun Z hZ => ?_
      by_contra e
      have E := h X Y Z e
      simp only [Pi.add_apply] at E
      exact ey (window_of_rest _ _ z Y Z hZ (by omega) (by omega))
  next ex =>
    symm
    refine census_vanish _ _ fun Y hY => census_vanish _ _ fun Z hZ => ?_
    by_contra e
    have E := h X Y Z e
    simp only [Pi.add_apply] at E
    apply ex
    exact window_of_rest _ _ _ X (Y+Z) (by rw [plus_size,hY,hZ])
      (by simp only [Pi.add_apply]; omega) (by simp only [Pi.add_apply]; omega)

end
end Pair54.Row.Live.ScoredOpening.Collect.Band

-- 2026-12-18, Kasimir. Memoize the arithmetic inputs
-- shared across several keys and discard impossible masks.
namespace Pair54.Row.Live.ScoredOpening.Collect.Band
open Terms Finset Flow Radix.PairedRows
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

def sparseMix (U x y z p d : ℕ) :=
  if Nat.ble (x+y+z) 6 then blend U fun s t =>
    both fun i => both fun j => both fun l => sparseLayer U s t i j l x y z p d
  else mixedWord U x y z p d

theorem sparseMix_eq (U x y z p d : ℕ) :
    sparseMix U x y z p d = cachedMix U x y z p d := by
  simp only [sparseMix,cachedMix,Nat.ble_eq]
  split
  next h =>
    refine congrArg (blend U) (funext fun s => funext fun t => ?_)
    exact congrArg both (funext fun i => congrArg both (funext fun j =>
      congrArg both (funext fun l => sparseLayer_eq U s t i j l x y z p d (by omega))))
  · rfl

def sparsePart (c : ClassMap) (j U q u y p d e : ℕ) (v : Rows) :=
  let A (x y z i : ℕ) := force z fun w => cachedEarly U q x y w i
  let B (x y z a b : ℕ) := force z fun w => sparseMix U x y w a b
  let w := walk q fun n i a b =>
    if Nat.beq (c n i a b) j then pile v q e n i a b A B else 0
  decideBill e w (Input.tickets p d (End.field 384 u) (End.field 384 y))

theorem sparsePart_eq (c : ClassMap) (j U q u y p d e : ℕ) (v : Rows) :
    sparsePart c j U q u y p d e v = testPart c j U q u y p d e v := by
  have E : sparseMix U = cachedMix U := by
    funext x y z a b
    exact sparseMix_eq U x y z a b
  simp only [sparsePart,Radix.force_eq,E]
  rfl

end
end Pair54.Row.Live.ScoredOpening.Collect.Band

-- 2026-12-18, Kasimir. Evaluate only the supported
-- arrivals for each of the disjoint integer comparisons.
namespace Pair54.Row.Live.ScoredOpening.Collect.Band
open Terms Finset Flow Radix.PairedRows
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

def quickLayer (U : ℕ) (s t i j l : Bool) (x y z p d : ℕ) :=
  if roomMask i j l x y z p d then
    tower x y z p d fun X Y Z =>
      let v := X+Y+Z
      if Nat.beq (v 4) p && Nat.beq (v 0) d then
        let w := multiplicity i j l v
        if Nat.beq w 0 then 0 else
          Nat.mul w (Nat.mul (cachedWord 256 U s 1 (bits i j l) X)
            (cachedWord (256*24) U t 1 (bits i j l) Y))
      else 0
  else 0

theorem quickLayer_eq (U : ℕ) (s t i j l : Bool) (x y z p d : ℕ) :
    quickLayer U s t i j l x y z p d = sparseLayer U s t i j l x y z p d := by
  unfold quickLayer sparseLayer
  split
  · refine tower_eq _ _ _ _ _ _ fun X Y Z h => ?_
    by_contra e
    simp only [Bool.and_eq_true,Nat.beq_eq,e,if_false,ne_eq,not_true_eq_false] at h
  · rfl

def quickMix (U x y z p d : ℕ) :=
  if Nat.ble (x+y+z) 6 then blend U fun s t =>
    both fun i => both fun j => both fun l => quickLayer U s t i j l x y z p d
  else mixedWord U x y z p d

theorem quickMix_eq (U : ℕ) : quickMix U = sparseMix U := by
  funext x y z p d
  simp only [quickMix,sparseMix,quickLayer_eq]

def quickPart (c : ClassMap) (j U q u y p d e : ℕ) (v : Rows) :=
  let A (x y z i : ℕ) := force z fun w => cachedEarly U q x y w i
  let B (x y z a b : ℕ) := force z fun w => quickMix U x y w a b
  let w := walk q fun n i a b =>
    if Nat.beq (c n i a b) j then pile v q e n i a b A B else 0
  decideBill e w (Input.tickets p d (End.field 384 u) (End.field 384 y))

theorem quickPart_eq (c : ClassMap) (j U q u y p d e : ℕ) (v : Rows) :
    quickPart c j U q u y p d e v = testPart c j U q u y p d e v := by
  rw [← sparsePart_eq,quickPart,quickMix_eq]
  rfl

end
end Pair54.Row.Live.ScoredOpening.Collect.Band

-- 2026-12-18, Kasimir. Fix one outer hit count and
-- one inner residue before evaluating any first-column rank.
namespace Pair54.Row.Live.ScoredOpening.Collect.Band
open Terms Finset Flow
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

def hitSum (n X D : ℕ) (g : Shape → ℕ) :=
  if Nat.ble X n then
    tally (n-X+1) fun b =>
      if Nat.ble D (n-X-b) then
        let c := n-X-b-D
        tally (D+1) fun d =>
          Nat.mul (Nat.mul (pairWeight n X b) (pairWeight (n-X-b) c d))
            (g ![D-d,d,c,b,X])
      else 0
  else 0

theorem hit_inner (n D : ℕ) (f : ℕ → ℕ → ℕ) :
    (if D ≤ n then ∑ d ∈ range (D+1), f (n-D) d else 0) =
      ∑ c ∈ range (n+1), ∑ d ∈ range (n-c+1),
        if n-c-d+d = D then f c d else 0 := by
  by_cases e : D ≤ n
  · rw [if_pos e]
    symm
    rw [sum_eq_single (n-D)]
    · rw [Nat.sub_sub_self e]
      refine sum_congr rfl fun d hd => ?_
      have := mem_range.mp hd
      exact if_pos (by omega)
    · intro c hc hne
      refine sum_eq_zero fun d hd => ?_
      have := mem_range.mp hc
      have := mem_range.mp hd
      exact if_neg (by omega)
    · intro h
      rw [mem_range] at h
      omega
  · rw [if_neg e]
    symm
    refine sum_eq_zero fun c _ => sum_eq_zero fun d hd => ?_
    have := mem_range.mp hd
    exact if_neg (by omega)

theorem hitSum_eq (n X D : ℕ) (g : Shape → ℕ) :
    hitSum n X D g = census n fun u =>
      if Nat.beq (u 4) X && Nat.beq (Terms.near u) D then g u else 0 := by
  simp only [hitSum,census,tally_eq,Nat.add_eq,Nat.sub_eq,Nat.mul_eq,
    Nat.ble_eq,Bool.and_eq_true,Nat.beq_eq]
  have E (a b c d : ℕ) : Terms.near ![n-a-b-c-d,d,c,b,a] = n-a-b-c-d+d := rfl
  have H (a b c d : ℕ) : (![n-a-b-c-d,d,c,b,a] : Shape) 4 = a := rfl
  simp only [E,H,mul_ite,mul_zero]
  symm
  by_cases e : X ≤ n
  · rw [if_pos e,sum_eq_single X]
    · refine sum_congr rfl fun b _ => ?_
      simp only [eq_self_iff_true,true_and]
      refine Eq.trans (hit_inner (n-X-b) D (fun c d =>
        pairWeight n X b * pairWeight (n-X-b) c d * g ![n-X-b-c-d,d,c,b,X])).symm ?_
      split
      next h =>
        rw [Nat.sub_sub_self h]
      · rfl
    · intro a _ hne
      simp only [hne,false_and,if_false,sum_const_zero]
    · intro h
      rw [mem_range] at h
      omega
  · rw [if_neg e]
    refine sum_eq_zero fun a ha => ?_
    have hne : a ≠ X := by have := mem_range.mp ha; omega
    simp only [hne,false_and,if_false,sum_const_zero]

end
end Pair54.Row.Live.ScoredOpening.Collect.Band

-- 2026-12-18, Kasimir. Discard out-of-range direct
-- populations before reading either protected rank list.
namespace Pair54.Row.Live.ScoredOpening.Collect.Band
open Terms Finset Flow Radix.PairedRows
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def focus (b x X D : ℕ) :=
  hitSum x X D fun v =>
    Nat.mul (Nat.mul (Terms.factor v) (Nat.pow 2 (Terms.outer v)))
      (cachedWord b 16 false 0 ∅ v)

theorem focus_eq (b x X D : ℕ) : focus b x X D = cachedInitial b x X D := by
  unfold focus cachedInitial
  rw [hitSum_eq]

def fineSlice (U q x y A B Z i : ℕ) :=
  if validShape x y A B Z && Nat.ble Z (q-x-y) && Nat.ble B y && Nat.ble A x then
    tally (y-B+1) fun H => tally (x-A+1) fun D =>
      if Nat.ble (D+H) i && Nat.ble (i-(D+H)) (q-x-y-Z) then
        Nat.mul (splitAt U (q-x-y) Z)
          (Nat.mul (Nat.mul (extra U (q-x-y-Z) (i-(D+H))) (Nat.pow 512 (21-(x+y+A+B))))
            (Nat.mul (focus 832 x A D) (focus (832*24) y B H)))
      else 0
  else 0

theorem fineSlice_eq (U q x y A B Z i : ℕ) :
    fineSlice U q x y A B Z i = cachedSlice U q x y A B Z i := by
  simp only [fineSlice,cachedSlice,cachedSnap,cachedAmount,cachedRankPair,focus_eq,
    tally_eq,Nat.mul_eq,mul_ite,mul_zero,Bool.and_eq_true]
  by_cases a : validShape x y A B Z = true <;>
    by_cases b : Nat.ble Z (q-x-y) = true <;>
    by_cases c : Nat.ble B y = true <;>
    by_cases d : Nat.ble A x = true <;>
    simp only [a,b,c,d,Bool.false_eq_true,if_true,if_false,and_true,true_and,false_and,and_false,sum_const_zero]

def fineEarly (U q A B Z i : ℕ) :=
  tally (q+1) fun x => tally (q-x+1) fun y =>
    if validShape x y A B Z then Nat.mul (pairWeight q x y) (fineSlice U q x y A B Z i)
    else 0

theorem fineEarly_eq (U q : ℕ) : fineEarly U q = cachedEarly U q := by
  funext A B Z i
  simp only [fineEarly,cachedEarly,← fineSlice_eq,tally_eq,Nat.mul_eq]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  split
  · rfl
  next h => simp [fineSlice,h]

def livePart (c : ClassMap) (j U q u y p d e : ℕ) (v : Rows) :=
  let A (x y z i : ℕ) := force z fun w => fineEarly U q x y w i
  let B (x y z a b : ℕ) := force z fun w => quickMix U x y w a b
  let w := walk q fun n i a b =>
    if Nat.beq (c n i a b) j then pile v q e n i a b A B else 0
  decideBill e w (Input.tickets p d (End.field 384 u) (End.field 384 y))

theorem livePart_eq (c : ClassMap) (j U q u y p d e : ℕ) (v : Rows) :
    livePart c j U q u y p d e v = testPart c j U q u y p d e v := by
  rw [← quickPart_eq,livePart,fineEarly_eq]
  rfl

end
end Pair54.Row.Live.ScoredOpening.Collect.Band

-- 2026-12-18, Kasimir. Both opening routes reuse the same
-- verified second-moment law as the diagonal tables.
namespace ShrincsGolfCandidate.J9.Stride91.Price.Batch
open Pair54 Pair54.Row Pair54.Row.Live Pair54.Row.Live.Radix.PairedRows
open Pair54.Row.Live.High.Cache.Paired.Face
open Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan
open Pair54.Row.Live.ScoredOpening.Collect.Band (ClassMap testPart testParts_le)
open Pair54.Row.Live.ScoredOpening.Collect.Terms
open ShrincsGolfCandidate.CodeW.Paired.Line
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

theorem recoverSecond (a b aa ab bb : Single) (valid : Valid (coefficients a b aa ab bb)) :
    Valid (secondLaw aa ab bb) := by
  intro e f hef
  have H := valid e f hef
  have z : f = 8 ∨ f = 9 := by simpa [orders] using hef.2
  rcases z with rfl|rfl <;> exact H

theorem rules2 (valid : Valid allTables) :
    Valid (secondLaw (bookRow Book88.fore Book88.aft)
      (bookRow Book89.fore Book89.aft) (bookRow Book99.fore Book99.aft)) :=
  recoverSecond (bookRow Book80.fore Book80.aft) (bookRow Book90.fore Book90.aft)
    (bookRow Book88.fore Book88.aft) (bookRow Book89.fore Book89.aft)
    (bookRow Book99.fore Book99.aft) valid

end
end ShrincsGolfCandidate.J9.Stride91.Price.Batch
