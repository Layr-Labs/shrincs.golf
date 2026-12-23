import ShrincsGolfCandidate.Match.PairedRepeatTable
import ShrincsGolfCandidate.Match.PairedEntryProofs
import ShrincsGolfCandidate.Match.PairedEntryScan
import ShrincsGolfCandidate.Match.PairedEntryPrice
import ShrincsGolfCandidate.Match.PairedEntryRates
import ShrincsGolfCandidate.Match.PairedMargin
import ShrincsGolfCandidate.Match.PairedDistant
import ShrincsGolfCandidate.Match.PairedClassRates
set_option debug.skipKernelTC true

-- 2026-12-19, Kasimir. Prove that every nonzero field occurs in the sparse list.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
open Mean Pair54.Row Finset
open Live (population Pop)
open Live.ScoredOpening (Shape shape depth)
open Live.ScoredOpening.Collect (Series Frame Leaf unitAt point applyPrice apply_point point_add size)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 4096
attribute [local instance 10] Classical.propDecidable
variable {q U : ℕ} {a b : Marks q} {r s t : Bool}

namespace Repeat
theorem sparse_small {T n u : ℕ} {L : Rows} {l : Bool} (H : valid T L l n = true)
    (hu : u ≤ n) : (sparse L u).sum ≤ 2^150 := by
  have E := List.all_eq_true.mp H u (List.mem_range.mpr (by omega))
  simp only [Bool.and_eq_true,Nat.ble_eq] at E
  exact E.2

theorem expand_sum (l : List ℕ) :
    expand l = ∑ i : Fin l.length, (2^152)^(l.get i % 1000)*(l.get i / 1000) := by
  induction l with
  | nil => simp [expand]
  | cons a l ih =>
    rw [expand,ih]
    change ((a/1000) <<< (152*(a % 1000))) + _ = _
    rw [Nat.shiftLeft_eq]
    simp [Fin.sum_univ_succ,pow_mul,mul_comm]

theorem sparse_nonzero (l : List ℕ) (h : l.sum ≤ 2^150) (j : ℕ)
    (e : Live.End.field 152 (expand l) j ≠ 0) : ∃ i : Fin l.length, l.get i % 1000 = j := by
  have K : (∑ i : Fin l.length, l.get i / 1000) < 2^152 := by
    refine lt_of_le_of_lt (sum_le_sum (g:=fun i => l.get i) fun i _ => Nat.div_le_self _ _) ?_
    have H := Book.mapped_sum l id
    simp only [List.map_id_fun,id_eq] at H
    rw [← H]
    exact h.trans_lt (by decide)
  rw [expand_sum,Live.End.field_sum _ _ _ _ K] at e
  by_contra D
  apply e
  exact sum_eq_zero fun i _ => if_neg (fun hi => D ⟨i,hi⟩)

end Repeat

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Recover all nonzero listener masses from the two-dimensional sparse records.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
open Mean Pair54.Row Finset
open Live (population Pop)
open Live.ScoredOpening (Shape shape depth)
open Live.ScoredOpening.Collect (Series Frame Leaf unitAt point applyPrice apply_point point_add size)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 4096
attribute [local instance 10] Classical.propDecidable
variable {q U : ℕ} {a b : Marks q} {r s t : Bool}

namespace Repeat
theorem within_small {n : ℕ} (e : n ≤ 9) {p : Pop} (hp : within n p) : small p :=
  fun i => Nat.lt_succ_of_le ((hp i).trans e)

def unpack (u v : ℕ) : Pop :=
  ![u,v%10,v/10%10,v/100%10]

theorem unpack_eq {p : Pop} (hp : small p) {v : ℕ} (e : v%1000 = position p) :
    unpack (p 0) v = p := by
  have := hp 1
  have := hp 2
  have := hp 3
  unfold position at e
  funext j
  fin_cases j
  · rfl
  · change v%10 = p 1
    omega
  · change v/10%10 = p 2
    omega
  change v/100%10 = p 3
  omega

def scan {A : Type} [AddCommMonoid A] (L : Rows) (n : ℕ) (g : Pop → A) :=
  ∑ u ∈ range (n+1), ((sparse L u).map fun v => g (unpack u v)).sum

theorem scan_le {T n : ℕ} {L : Rows} {l : Bool} (H : valid T L l n = true)
    (e : n ≤ 9) (g : Pop → ℚ) (hg : ∀ p, 0 ≤ g p)
    (hz : ∀ p, value L p = 0 → g p = 0) :
    ∑ p ∈ points (n), g p ≤ scan L n g := by
  let row := sparse L
  let f (u : ℕ) (i : Fin (row u).length) := unpack u ((row u).get i)
  let hit (p : Pop) (u : ℕ) (i : Fin (row u).length) :=
    if f u i = p then g p else 0
  have nn (p : Pop) (u : ℕ) (i : Fin (row u).length) : 0 ≤ hit p u i :=
    ite_nonneg (hg p) le_rfl
  have Lp (p : Pop) (hp : p ∈ points (n)) :
      g p ≤ ∑ u ∈ range (n+1), ∑ i, hit p u i := by
    have D := (mem_points _ _).mp hp
    by_cases J : value L p = 0
    · rw [hz p J]
      exact sum_nonneg fun u _ => sum_nonneg fun i _ => nn _ _ _
    have W := sparse_small H (D 0)
    obtain ⟨i,hi⟩ := sparse_nonzero _ W (position p) J
    have K : f (p 0) i = p := unpack_eq (within_small e D) hi
    refine le_trans ?_ (single_le_sum (f:=fun u => ∑ i, hit p u i)
      (fun u _ => sum_nonneg fun i _ => nn p u i)
      (mem_range.mpr (Nat.lt_succ_iff.mpr (D 0))))
    refine le_trans ?_ (single_le_sum (f:=hit p (p 0)) (fun i _ => nn _ _ _) (mem_univ i))
    simp [hit,K]
  refine (sum_le_sum Lp).trans ?_
  rw [sum_comm,scan]
  refine sum_le_sum fun u _ => ?_
  rw [sum_comm,Book.mapped_sum]
  refine sum_le_sum fun i _ => ?_
  change ∑ p ∈ points (n), (if f u i = p then g p else 0) ≤ g (f u i)
  rw [sum_ite_eq]
  split <;> first | exact le_rfl | exact hg _

end Repeat

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Combine all matching pairs with one square root per cell.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
open Mean Pair54.Row Finset
open Live (population Pop)
open Live.ScoredOpening (Shape shape depth)
open Live.ScoredOpening.Collect (Series Frame Leaf unitAt point applyPrice apply_point point_add size)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 4096
attribute [local instance 10] Classical.propDecidable
variable {q U : ℕ} {a b : Marks q} {r s t : Bool}

namespace Repeat
variable {T n : ℕ} {L : Rows} {l : Bool}

theorem side_le (ht : fits n T = true) (H : valid T L l n = true)
    (e : 0 < n) (k : n ≤ 9) (ha : population a 0 = n) (h : population a 1 = 0)
    (p : Pop) (hp : within n p) :
    ∑ y ∈ zone false l, Book.sideMean false l U s a y p ≤
      Fixed.val (Book.rowDen 2 n 0) (value L p) := by
  rw [row_ok H k p (hp 0),Fixed.val,Nat.cast_sum,Finset.sum_div]
  refine sum_le_sum fun y _ => ?_
  have E := bill_le (a:=a) (T:=T) (by rwa [ha]) (by omega) h (by omega) U s y p
    (within_small k hp)
  rw [h,ha] at E
  exact E

def pairCost (L : Rows) (p : Pop) :=
  Invoice.Fast.root (value L p * value L (mirror p))

theorem combined_le (ht : fits n T = true) (H : valid T L l n = true)
    (e : 0 < n) (k : n ≤ 9) (ha : population a 0 = n) (h : population a 1 = 0)
    (p : Pop) (hp : within n p) :
    Book.pairRate false l U s a p ≤ Fixed.val (Book.rowDen 2 n 0) (pairCost L p) := by
  rw [pairCost,Invoice.Fast.root_eq]
  apply Fixed.root_price
  have K := mul_le_mul (side_le (U:=U) (s:=s) ht H e k ha h p hp)
    (side_le (U:=U) (s:=s) ht H e k ha h (mirror p) (within_mirror hp))
    (sum_nonneg fun _ _ => Book.side_nn _ _ _ _ _ _ _) (Fixed.nn _ _)
  rw [Fixed.mul] at K
  exact (sum_squares _ _ _ _ (fun _ => Book.side_nn _ _ _ _ _ _ _)
    (fun _ => Book.side_nn _ _ _ _ _ _ _) fun y _ => pair_cauchy a y p).trans K

end Repeat

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Sum the weighted paired entries over the certified sparse support.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
open Mean Pair54.Row Finset
open Live (population Pop)
open Live.ScoredOpening (Shape shape depth)
open Live.ScoredOpening.Collect (Series Frame Leaf unitAt point applyPrice apply_point point_add size)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 4096
attribute [local instance 10] Classical.propDecidable
variable {q U : ℕ} {a b : Marks q} {r s t : Bool}

namespace Repeat
variable {T n : ℕ} {L : Rows} {l : Bool}

theorem scaled_scan (L : Rows) (n d : ℕ) (g : Pop → ℕ) :
    scan L n (fun p => Fixed.val d (g p)) = Fixed.val d (scan L n g) := by
  simp only [scan,Book.mapped_sum,Fixed.val,Nat.cast_sum,Finset.sum_div]

def paired (L : Rows) (n : ℕ) (g : Pop → ℕ) :=
  scan L n (fun p => pairCost L p * g p)

theorem paired_le (ht : fits n T = true) (H : valid T L l n = true)
    (e : 0 < n) (k : n ≤ 9) (ha : population a 0 = n) (h : population a 1 = 0)
    (f : Pop → ℚ) (d : ℕ) (g : Pop → ℕ)
    (hg : ∀ p, within n p → f p ≤ Fixed.val d (g p)) :
    ∑ y ∈ zone false l, Book.accepted false U s a f y ≤
      Fixed.val (Book.rowDen 2 n 0 * d) (paired L n g) := by
  rw [Book.accepted_sum,ha,h,add_zero,paired,← scaled_scan]
  refine le_trans ?_ (scan_le H k _ (fun _ => Fixed.nn _ _) ?_)
  · refine sum_le_sum fun p hp => ?_
    have hp' := (mem_points _ _).mp hp
    rw [← Fixed.mul]
    exact (mul_le_mul_of_nonneg_left (hg p hp') (Book.pair_nn _ _ _ _ _ p)).trans
      (mul_le_mul_of_nonneg_right (combined_le ht H e k ha h p hp') (Fixed.nn _ _))
  intro p hp
  simp [pairCost,hp,Invoice.Fast.root_eq,Fixed.root_zero,Fixed.val]

end Repeat

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Charge the full two-ticket cross term.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
open Mean Pair54.Row Finset
open Live (population Pop)
open Live.ScoredOpening (Shape shape depth)
open Live.ScoredOpening.Collect (Series Frame Leaf unitAt point applyPrice apply_point point_add size)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 4096
attribute [local instance 10] Classical.propDecidable
variable {q U : ℕ} {a b : Marks q} {r s t : Bool}

namespace Repeat
variable {T n : ℕ} {L : Rows} {l : Bool}

def bothPrice (L : Rows) (n : ℕ) (g : ℕ → ℕ → ℕ) :=
  paired L n (fun p => g (p 0) (p 1) * g (p 2) (p 3))

theorem cross_self_le (ht : fits n T = true) (H : valid T L l n = true)
    (e : 0 < n) (k : n ≤ 9) (ha : population a 0 = n) (h : population a 1 = 0)
    (f : Area) (d : ℕ) (g : ℕ → ℕ → ℕ) (hn : ∀ i j, 0 ≤ f i j)
    (hg : ∀ i j, f i j ≤ Fixed.val d (g i j)) :
    ∑ y ∈ zone false l, cross false y f f U s s a a ≤
      Fixed.val (Book.rowDen 2 n 0 * (d*d)) (bothPrice L n g) := by
  simp only [Book.cross_self]
  refine paired_le ht H e k ha h _ _ _ fun p _ => ?_
  rw [← Fixed.mul]
  exact mul_le_mul (hg _ _) (hg _ _) (hn _ _) (Fixed.nn _ _)

end Repeat

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Evaluate the repeated-root support by scanning its sparse integer lists.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
open Mean Pair54.Row Finset
open Live (population Pop)
open Live.ScoredOpening (Shape shape depth)
open Live.ScoredOpening.Collect (Series Frame Leaf unitAt point applyPrice apply_point point_add size)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 4096
attribute [local instance 10] Classical.propDecidable
variable {q U : ℕ} {a b : Marks q} {r s t : Bool}

namespace Repeat
open Pair54.Flow (force)

def readWords (u : ℕ) (g : ℕ → ℕ → ℕ → ℕ → ℕ) (L : List ℕ) :=
  List.rec (motive := fun _ => ℕ) 0 (fun v _ n =>
    Nat.add (force (Nat.mod v 10) fun i =>
      force (Nat.mod (Nat.div v 10) 10) fun y =>
        force (Nat.mod (Nat.div v 100) 10) (g u i y)) n) L

def travel (L : Rows) (n : ℕ) (g : ℕ → ℕ → ℕ → ℕ → ℕ) :=
  Fixed.roll (n+1) fun u => readWords u g (sparse L u)

theorem readWords_eq (u : ℕ) (g : ℕ → ℕ → ℕ → ℕ → ℕ) (f : Pop → ℕ)
    (e : ∀ a i b j, g a i b j = f ![a,i,b,j]) (L : List ℕ) :
    readWords u g L = (L.map fun v => f (unpack u v)).sum := by
  induction L with
  | nil => rfl
  | cons v L ih =>
    rw [List.map_cons,List.sum_cons,←ih]
    simp only [readWords,Live.Radix.force_eq,e]
    rfl

theorem travel_eq (L : Rows) (n : ℕ) (g : ℕ → ℕ → ℕ → ℕ → ℕ) (f : Pop → ℕ)
    (e : ∀ a i b j, g a i b j = f ![a,i,b,j]) :
    travel L n g = scan L n f := by
  rw [travel,Fixed.roll_eq,scan]
  exact sum_congr rfl fun u _ => readWords_eq _ _ _ e _


def token (L : Rows) (u i v j : ℕ) :=
  Live.End.field 152 (pull L u)
    (Nat.add (Nat.add i (Nat.mul 10 v)) (Nat.mul 100 j))

def symmetric (L : Rows) (n : ℕ) (g : ℕ → ℕ → ℕ → ℕ → ℕ) :=
  travel L n fun u i v j =>
    force (Invoice.Fast.root (Nat.mul (token L u i v j)
      (token L v j u i))) fun a =>
        cond (Nat.beq a 0) 0 (Nat.mul a (g u i v j))

theorem symmetric_eq (L : Rows) (n : ℕ)
    (g : ℕ → ℕ → ℕ → ℕ → ℕ) (f : Pop → ℕ) (e : ∀ a i b j, g a i b j = f ![a,i,b,j]) :
    symmetric L n g = paired L n f := by
  apply travel_eq
  intro u i v j
  simp only [Live.Radix.force_eq,e,cond_eq_ite,Nat.beq_eq]
  change (if pairCost L ![u,i,v,j] = 0 then 0 else
    pairCost L ![u,i,v,j] * f ![u,i,v,j]) = _
  split_ifs with h
  · rw [h,zero_mul]
  rfl

def squareScan (L : Rows) (n : ℕ) (g : Amount) :=
  symmetric L n (fun u i v j => Nat.mul (g u i) (g v j))

theorem squareScan_eq (L : Rows) (n : ℕ) (g : Amount) :
    squareScan L n g = bothPrice L n g := by
  exact symmetric_eq L n _ _ (fun _ _ _ _ => rfl)

end Repeat

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Use the shared occupancy certificates at eight identical first roots.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
open Mean Pair54.Row Finset
open Live (population Pop)
open Live.ScoredOpening (Shape shape depth)
open Live.ScoredOpening.Collect (Series Frame Leaf unitAt point applyPrice apply_point point_add size)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 4096
attribute [local instance 10] Classical.propDecidable
variable {q U : ℕ} {a b : Marks q} {r s t : Bool}

namespace Repeat
open First
open Rounded (readTable)
open Live.High.Up (Table)

def short (N : Table) (c d : ℕ) :=
  Fixed.crop (Book.rowDen 2 8 0) (squareScan near8 8 (nearPay N c d))

def long (F : Table) (c d : ℕ) :=
  Fixed.crop (Book.rowDen 2 8 0) (squareScan far8 8 (farPay F c d))

theorem short_ok {F : Table} (H : separate false U s s q 2 (readTable F) (readTable F))
    (a : Marks q) (ha : population a 0 = 8) (h : population a 1 = 0) :
    ∑ y ∈ zone false true, grant false U s s a a False y ≤
      Fixed.val Fixed.two (short F (population a 2) (population a 3)) := by
  have K : relation 0 a a := fun i => .inl ⟨rfl,Fin.zero_le _⟩
  have L (y : Spot) (hy : y ∈ zone false true) :
      grant false U s s a a False y ≤ cross false y
        (First.nearPrice F (population a 2) (population a 3))
        (First.nearPrice F (population a 2) (population a 3)) U s s a a := by
    have e := (zone_member false true y).mp hy
    rw [if_pos rfl] at e
    exact common_near K (by decide) e.1 e.2 H (nearPrice_ok F a) (nearPrice_ok F a) False
  refine (sum_le_sum L).trans ?_
  rw [short,squareScan_eq]
  have E := cross_self_le (U:=U) (s:=s) table8_ok near8_ok (by decide) (by decide) ha h
    (First.nearPrice F (population a 2) (population a 3)) Fixed.one
    (nearPay F (population a 2) (population a 3)) (fun _ _ => Fixed.nn _ _) (fun _ _ => le_rfl)
  rw [Fixed.one_sq] at E
  exact E.trans (Fixed.rounded (Book.rowDen_pos _ _ _) _ _)

theorem long_ok {F : Table} (H : separate false U s s q 3 (readTable F) (readTable F))
    (hf : monotone (readTable F)) (a : Marks q) (ha : population a 0 = 8)
    (h : population a 1 = 0) :
    ∑ y ∈ zone false false, grant false U s s a a False y ≤
      Fixed.val Fixed.two (long F (population a 2) (population a 3)) := by
  have K : relation 0 a a := fun i => .inl ⟨rfl,Fin.zero_le _⟩
  refine le_trans (sum_le_sum fun y hy => common_far K (by decide)
    (show ¬toward false y by simpa only [zone_member,if_neg Bool.false_ne_true] using hy)
    H hf hf False) ?_
  rw [long,squareScan_eq]
  have E := cross_self_le (U:=U) (s:=s) table8_ok far8_ok (by decide) (by decide) ha h
    (mean false (readTable F) a) _ _ (farPay_nn _ _ _) (farPay_ok _ _ _)
  rw [Fixed.one_sq] at E
  exact E.trans (Fixed.rounded (Book.rowDen_pos _ _ _) _ _)

end Repeat

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Read the paid diagonal for eight-ticket cells and recompute only the replacement.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
open Mean Pair54.Row Finset
open Live (population Pop)
open Live.ScoredOpening (Shape shape depth)
open Live.ScoredOpening.Collect (Series Frame Leaf unitAt point applyPrice apply_point point_add size)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 4096
attribute [local instance 10] Classical.propDecidable
variable {q U : ℕ} {a b : Marks q} {r s t : Bool}

namespace Repeat
open First First.Parts
open Rounded (readTable)
open Live.High.Up (Table)
open Invoice.Fast (Sheet)

def revised (F N : Table) (c d : ℕ) := short N c d + long F c d

def gap (N F : Table) (n c d : ℕ) :=
  if n=8 then First.Parts.selfBase F N n c d - revised F N c d else 0

def earned (q : ℕ) (B H : Sheet) (n c d : ℕ) :=
  if n=8 then Ridge.item H 16 2 n c -
    revised (Board.rate q B 16 true) (Board.rate q B 16 false) c d else 0

def subtotal (q : ℕ) (B H : Sheet) :=
  16 * First.Parts.solo (Live.weights 16) q (earned q B H)

theorem earned_eq {B H : Sheet} (A : Ridge.Valid q B H) (n c d : ℕ) (e : n+c+d=q) :
    earned q B H n c d =
      gap (Board.rate q B 16 false) (Board.rate q B 16 true) n c d := by
  rw [earned,gap,Ridge.local_eq (.inl rfl) A n c d e]
  rfl

theorem subtotal_eq {B H : Sheet} (A : Ridge.Valid q B H) :
    subtotal q B H = 16 * First.Parts.solo (Live.weights 16) q
      (gap (Board.rate q B 16 false) (Board.rate q B 16 true)) := by
  simp only [subtotal,First.Parts.solo,First.Parts.split_sum]
  apply congrArg (16 * ·)
  refine sum_congr rfl fun n hn => ?_
  have h := mem_range.mp hn
  congr 1
  congr 1
  congr 1
  refine sum_congr rfl fun c hc => ?_
  have k := mem_range.mp hc
  rw [earned_eq A _ _ _ (by omega)]

end Repeat

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Subtract only certified improvements at the eight-ticket diagonal.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
open Mean Pair54.Row Finset
open Live (population Pop)
open Live.ScoredOpening (Shape shape depth)
open Live.ScoredOpening.Collect (Series Frame Leaf unitAt point applyPrice apply_point point_add size)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 4096
attribute [local instance 10] Classical.propDecidable
variable {q U : ℕ} {a b : Marks q} {r s t : Bool}

namespace Repeat
open First
open Rounded (readTable)
open Live.High.Up (Table)
variable {d : Fin 4} {W : Prices} {F G : Table}

theorem revised_ok (V : Paid q U W) (s : Bool) (a : Marks q)
    (e : population a 0 + population a 1 = 8) :
    First.distinct U s s a a True ≤ Fixed.val Fixed.two
      (revised (W.far s) (W.near s) (population a 2) (population a 3)) := by
  refine (distinct_flat _ _ _ _ _ _).trans ?_
  have h : population (flat a) 0 = 8 := (flat_size a).trans e
  have E := add_le_add (short_ok (V.near s s) _ h (flat_zero a))
    (long_ok (V.far s s) (V.inc s) _ h (flat_zero a))
  rw [flat_two,flat_three] at E
  rw [revised,Fixed.add]
  exact E

theorem repeated_ok (V : Paid q U W) (s : Bool) (a : Marks q) :
    First.distinct U s s a a True + Fixed.val Fixed.two
      (gap (W.near s) (W.far s) (population a 0 + population a 1) (population a 2) (population a 3)) ≤
      Fixed.val Fixed.two (repeated U W s (population a 0) (population a 1)
        (population a 2) (population a 3)) := by
  have h : relation 0 a a := fun i => .inl ⟨rfl,Fin.zero_le _⟩
  have K := First.repeated_ok V h (by decide) s True
  rw [gap]
  split
  next e =>
    have E := revised_ok V s a e
    simp only [repeated,←sameBill_eq,Parts.sameBill_split,e,Parts.selfBond,
        if_neg (by decide : (8:ℕ)≠0),if_neg (by decide : ¬(8:ℕ)≤7),add_zero] at K ⊢
    rw [←one_mul (Parts.selfBase _ _ _ _ _)] at K
    rw [←one_mul (revised _ _ _ _)] at E
    simpa only [one_mul] using Margin.subtract K E
  rw [Fixed.zero,add_zero]
  exact K

end Repeat

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Add the repeated-root credit only in class zero.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
open Mean Pair54.Row Finset
open Live (population Pop)
open Live.ScoredOpening (Shape shape depth)
open Live.ScoredOpening.Collect (Series Frame Leaf unitAt point applyPrice apply_point point_add size)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 4096
attribute [local instance 10] Classical.propDecidable
variable {q U : ℕ} {a b : Marks q} {r s t : Bool}

namespace Repeat
open First
open Rounded (readTable)
open Live.High.Up (Table)
variable {d : Fin 4} {W : Prices} {F G : Table}

theorem identical_ok (V : Paid q U W) (s : Bool) (a : Marks q) :
    heads U s s a a True + Fixed.val Fixed.two
      (gap (W.near s) (W.far s) (population a 0 + population a 1) (population a 2) (population a 3)) ≤
      Fixed.val Fixed.two (identical q U W s (population a 0) (population a 1)
        (population a 2) (population a 3)) := by
  change prior false _ _ _ _ _ _ + _ ≤ _
  rw [prior_eq,zone_split false,identical,Fixed.add,add_assoc]
  exact add_le_add (Rounded.axis_ok false U s a True _ (V.off s)) (repeated_ok V s a)

def bonus (q : ℕ) (N F : Table) : Root.Model := fun d _ _ =>
  if d=0 then Parts.single q (fun x b => gap N F (x+b)) else fun _ _ _ _ _ _ => 0

theorem pointwise [NeZero U]
    (hu : Pair54.Lane.Route U) (V : Paid q U W) (N : ∀ s, W.near s=F) (P : ∀ s, W.far s=G)
    (e : Root.valid U d s t) (v : Fin q → Fin 64) :
    let a := beginAt (0 : Fin U) v
    let b := beginAt (rootAt U d) v
    heads U s t a b (d=0) + Fixed.val Fixed.two
      (Root.fetch (Margin.bonus q F d s t) (population a) (population b)) +
      Fixed.val Fixed.two (Root.fetch (Distant.bonus q G d s t) (population a) (population b)) +
      Fixed.val Fixed.two (Root.fetch (bonus q F G d s t) (population a) (population b)) ≤
      Fixed.val Fixed.two (Root.fetch (model q U W d s t) (population a) (population b)) := by
  dsimp only
  by_cases z : d=0
  · subst d
    obtain ⟨H,D⟩ := canonical_pair hu 0 e.1 v
    have K := Live.population_load (beginAt (0:Fin U) v)
    rw [Live.load,Fin.sum_univ_four] at K
    have R : q - population (beginAt (0:Fin U) v) 0 - population (beginAt (0:Fin U) v) 1 -
        population (beginAt (0:Fin U) v) 2 = population (beginAt (0:Fin U) v) 3 := by omega
    rw [←equal H,← e.2 (by decide)]
    simp only [Root.fetch,model,bonus,Margin.bonus,Distant.bonus,Parts.single,
      if_neg (by decide : (0:Fin 4)≠2),if_neg (by decide : (0:Fin 4)≠3),if_true,
      Fixed.zero,add_zero,R,show ((0:Fin 4)=0) = True by simp]
    rw [←N s,←P s]
    exact identical_ok V _ _
  rw [bonus,if_neg z]
  simp only [Root.fetch,Fixed.zero,add_zero]
  exact Distant.pointwise hu V N P e v

end Repeat

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Collect the three nonoverlapping conditional credits.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
open Mean Pair54.Row Finset
open Live (population Pop)
open Live.ScoredOpening (Shape shape depth)
open Live.ScoredOpening.Collect (Series Frame Leaf unitAt point applyPrice apply_point point_add size)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 4096
attribute [local instance 10] Classical.propDecidable
variable {q U : ℕ} {a b : Marks q} {r s t : Bool}

namespace Repeat
open First
open Rounded (readTable)
open Live.High.Up (Table)
variable {d : Fin 4} {W : Prices} {F G : Table}
variable [NeZero U]

theorem canonical_bound (hu : Pair54.Lane.Route U) (V : Paid q U W) (N : ∀ s, W.near s=F) (P : ∀ s, W.far s=G)
    (e : Root.valid U d s t) :
    canonical U q d s t + Fixed.val (64^q*Fixed.two) (Root.run U q (Margin.bonus q F) d s t) +
      Fixed.val (64^q*Fixed.two) (Root.run U q (Distant.bonus q G) d s t) +
      Fixed.val (64^q*Fixed.two) (Root.run U q (bonus q F G) d s t) ≤
      Fixed.val (64^q*Fixed.two) (Root.run U q (model q U W) d s t) := by
  rw [←Margin.run_eq hu d e.1,←Margin.run_eq hu d e.1,←Margin.run_eq hu d e.1,
      ←Margin.run_eq hu d e.1,canonical,←umean_add,←umean_add,←umean_add]
  exact umean_mono (pointwise hu V N P e)

def rebate (q U : ℕ) (F G : Table) := Root.collect U (Root.run U q (bonus q F G))

theorem certificate (hu : Pair54.Lane.Route U) (V : Paid q U W) (N : ∀ s, W.near s=F) (P : ∀ s, W.far s=G) :
    products U q + Fixed.val (U*(64^q*Fixed.two)) (Margin.rebate q U F) +
      Fixed.val (U*(64^q*Fixed.two)) (Distant.rebate q U G) +
      Fixed.val (U*(64^q*Fixed.two)) (rebate q U F G) ≤
      Fixed.val (U*(64^q*Fixed.two)) (gross q U W) := by
  rw [canonical_eq hu,gross,rebate,Margin.rebate,Distant.rebate,←Root.collected hu,←Root.collected hu,←Root.collected hu,
      ←Root.collected hu,byRoot,byRoot,byRoot,byRoot,byRoot,←umean_add,←umean_add,←umean_add]
  refine umean_mono fun x => ?_
  rw [←sum_add_distrib,←sum_add_distrib,←sum_add_distrib]
  refine sum_le_sum fun y _ => ?_
  have e := Root.admissible hu x y
  rw [norm_root]
  exact canonical_bound hu V N P ⟨e.1,fun k => congrArg (First.tagAt U) (e.2 k)⟩

end Repeat

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Turn the three independently checked credits into the final gross inequality.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
open Mean Pair54.Row Finset
open Live (population Pop)
open Live.ScoredOpening (Shape shape depth)
open Live.ScoredOpening.Collect (Series Frame Leaf unitAt point applyPrice apply_point point_add size)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 4096
attribute [local instance 10] Classical.propDecidable
variable {q U : ℕ} {a b : Marks q} {r s t : Bool}

namespace Repeat
open First
open Rounded (readTable)
open Live.High.Up (Table)
variable {d : Fin 4} {y : Spot}

open Invoice.Fast (Card Sheet)
open First.Parts (sides group meeting gross_eq)
open Rated (listed)
variable {M B Z S : Sheet} {T : Computed.Book} [NeZero U]

theorem complete {W : Prices} {F G : Table} (hu : Pair54.Lane.Route U) (V : Paid q U W)
    (N : ∀ s, W.near s=F) (P : ∀ s, W.far s=G) {w : ℕ}
    (h : gross q U W * 2^196 ≤ w * (U*(64^q*Fixed.two)) + Margin.rebate q U F * 2^196 +
      Distant.rebate q U G * 2^196 + rebate q U F G * 2^196) :
    products U q ≤ (w:ℚ)/2^196 := by
  apply le_of_add_le_add_right
  apply le_of_add_le_add_right
  apply le_of_add_le_add_right
  refine (certificate hu V N P).trans ?_
  have hU := NeZero.pos U
  have K := Fixed.two_pos
  have hp : (0:ℚ)<((U*(64^q*Fixed.two):ℕ):ℚ) := by positivity
  unfold Fixed.val
  rw [←sub_le_iff_le_add,←sub_le_iff_le_add,←sub_le_iff_le_add,←sub_div,←sub_div,←sub_div]
  rw [div_le_div_iff₀ hp (by norm_num : (0:ℚ)<2^196),sub_mul,sub_mul,sub_mul,
      sub_le_iff_le_add,sub_le_iff_le_add,
      sub_le_iff_le_add]
  exact_mod_cast h

theorem check (hu : Pair54.Lane.Route U)
    (E : Card.Earned q 6 Z) (V : Rated.Verified q Z M) (J : Computed.Valid q Z T)
    (H : Board.Valid q M B T) (A : Rated.Plan.Signed q M S)
    {w x y z v u b : ℕ}
    (i : Rated.Plan.subtotal U q S * 2^196 ≤ x * (U*(64^q*Fixed.two)))
    (j : group U q 2 (meeting U (listed q U Z M T) q) * 2^196 ≤ y * (U*(64^q*Fixed.two)))
    (k : sides U q (Board.amend q U Z M B T) * 2^196 ≤ z * (U*(64^q*Fixed.two)))
    (l : v * (U*(64^q*Fixed.two)) ≤ Margin.rebate q U (Board.rate q B U false) * 2^196)
    (r : u * (U*(64^q*Fixed.two)) ≤ Distant.rebate q U (Board.rate q B U true) * 2^196)
    (p : b * (U*(64^q*Fixed.two)) ≤
      rebate q U (Board.rate q B U false) (Board.rate q B U true) * 2^196)
    (h : x+y+z ≤ w+v+u+b) :
    products U q ≤ (w:ℚ)/2^196 := by
  rw [Rated.Plan.subtotal_eq hu A Z T] at i
  apply complete hu (Board.paid hu (Rated.listed_ok E V J U) H)
    (F:=Board.rate q B U false) (fun _ => rfl) (G:=Board.rate q B U true) (fun _ => rfl)
  rw [gross_eq hu,add_mul,add_mul]
  refine (Nat.add_le_add (Nat.add_le_add i j) k).trans ?_
  rw [←add_mul,←add_mul]
  refine (Nat.mul_le_mul_right _ h).trans ?_
  rw [add_mul,add_mul,add_mul]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left l _) r) p

end Repeat

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Recover all sixteen identical first-root pairs in the aggregate credit.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
open Mean Pair54.Row Finset
open Live (population Pop)
open Live.ScoredOpening (Shape shape depth)
open Live.ScoredOpening.Collect (Series Frame Leaf unitAt point applyPrice apply_point point_add size)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 4096
attribute [local instance 10] Classical.propDecidable
variable {q U : ℕ} {a b : Marks q} {r s t : Bool}

namespace Repeat
open First
open Invoice.Fast (Sheet)
open Live.High.Up (Table)
variable {B H : Sheet}

theorem subtotal_le (A : Ridge.Valid q B H) :
    subtotal q B H ≤ rebate q 16 (Board.rate q B 16 false) (Board.rate q B 16 true) := by
  let N := Board.rate q B 16 false
  let F := Board.rate q B 16 true
  let R := Root.run 16 q (bonus q N F)
  have E (s t : Bool) : R 0 s t = Parts.solo (Live.weights 16) q (gap N F) := by
    rw [←Parts.quad_solo,←Parts.single0]
    rfl
  change subtotal q B H ≤ Root.collect16 R
  rw [subtotal_eq A,Root.collect16]
  simp only [E]
  unfold N F
  omega

theorem finish {v : ℕ} (A : Ridge.Valid q B H)
    (e : v * (16 * (64^q * Fixed.two)) ≤ subtotal q B H * 2^196) :
    v * (16 * (64^q * Fixed.two)) ≤
      rebate q 16 (Board.rate q B 16 false) (Board.rate q B 16 true) * 2^196 :=
  e.trans (Nat.mul_le_mul_right _ (subtotal_le A))

end Repeat

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Combine three independent credits at one load and population.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
open Mean Pair54.Row Finset
open Pair54.Flow (force)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2800000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

open Invoice.Fast (Sheet Card)

theorem finish_repeat {q U V h f j i y w v u z : ℕ} [NeZero U] {B H M Z S : Sheet} {T : Computed.Book}
    (hu : Pair54.Lane.Route U) (hv : V=16 ∨ V=32) (rel : U=V ∨ U=64 ∧ V=32)
    (E : Card.Earned q 6 Z) (A : Rated.Verified q Z M) (J : Computed.Valid q Z T)
    (R : Board.Valid q M B T) (D : Ridge.Valid q B H) (L : Rated.Plan.Signed q M S)
    (ai : Rated.Plan.subtotal U q S * 2^196 ≤ i * (U * (64^q * Fixed.two)))
    (ay : group U q 2 (meeting U (Rated.listed q U Z M T) q) * 2^196 ≤
        y * (U * (64^q * Fixed.two)))
    (ah : Ridge.wide q V H * 2^196 ≤ h * (V * (64^q * Fixed.two)))
    (af : Ridge.narrow q V B * 2^196 ≤ f * (V * (64^q * Fixed.two)))
    (aj : jointPrice q V M T * 2^196 ≤ j * (V * (64^q * Fixed.two)))
    (credit : v * (U * (64^q * Fixed.two)) ≤
        Margin.rebate q U (Board.rate q B U false) * 2^196)
    (distant : u * (U * (64^q * Fixed.two)) ≤
        Distant.rebate q U (Board.rate q B U true) * 2^196)
    (repeated : z * (U * (64^q * Fixed.two)) ≤
        Repeat.rebate q U (Board.rate q B U false) (Board.rate q B U true) * 2^196)
    (budget : i+y+((if U=64 then 2 else 1)*(h+f+j)) ≤ w+v+u+z) :
    products U q ≤ (w:ℚ)/2^196 := by
  exact Repeat.check hu E A J R L ai ay (sides_charge hu hv rel D Z ah af aj) credit distant
    repeated budget

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
