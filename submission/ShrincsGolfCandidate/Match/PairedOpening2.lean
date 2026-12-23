import ShrincsGolfCandidate.Match.PairedOpening1
set_option debug.skipKernelTC true

-- 2026-12-18, Kasimir. Both routes use the same finite
-- sum over depth populations, with route-specific weights.
namespace Pair54.Row.Live.ScoredOpening.Collect.Terms
open Finset AddMonoidAlgebra
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2600000

def slices (n q : ℕ) (s t : Bool) (a : Fin 80 → ℚ) (x y : ℕ) :=
  ∑ i : Bool, ∑ j : Bool, ∑ l : Bool,
    enumerate x fun u => enumerate y fun v =>
      ∑ z ∈ range (q-x-y+1), (scalar n u v (q-x-y) z : ℚ) *
        collector n (fixed n q s t a (bits i j l)) i j l u v (q-x-y) z

theorem slices_eq (n : ℕ) (hn : n = 16 ∨ n = 32) (q : ℕ) (s t : Bool) (a : Fin 80 → ℚ)
    (x y : ℕ) : invoice n q s t a x y = slices n q s t a x y := by
  have K : 4 ≤ n := by omega
  unfold invoice slices
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun l _ => ?_
  rw [slice_eq K]
  refine enum_congr _ fun u _ => enum_congr _ fun v _ => ?_
  exact sum_congr rfl fun z _ => congrArg (_ * ·) (outer_sum n hn _ i j l u v (q-x-y) z)

theorem normalized_eq (n : ℕ) (hn : n = 16 ∨ n = 32) (q : ℕ) (s t : Bool) (a : Fin 80 → ℚ) :
    normalized n q s t a =
      (∑ x ∈ range (q+1), ∑ y ∈ range (q-x+1),
        (weight q x y : ℚ) * slices n q s t a x y) / (n*256:ℚ)^q := by
  simp only [normalized_invoice,slices_eq n hn]

end
end Pair54.Row.Live.ScoredOpening.Collect.Terms

-- 2026-12-18, Kasimir. Share the same directed second-moment grid
-- between the opening charge and the full single-path calculation.

namespace ShrincsGolfCandidate.CodeW.Paired.Line
open Mean Pair54.Row
open Live.High.Cache.Paired.Face
open Live.Radix.PairedRows
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
variable {q U : ℕ}

theorem square_test (s : Bool) (v : State (Fin q)) (i : Fin 79) :
    exactBin U q 2 i.val s 6 0 (Live.population v) =
    2^196 * squareRow U q s (Live.population v) i := by
  rw [exactBin,squareRow,← full_charge U (.inr rfl),← full_charge U (.inr rfl),
    ← umean_mul_left]
  refine umean_congr fun z => ?_
  rw [← umean_mul_left]
  refine umean_congr fun x => ?_
  cases guardLabel U s x (suffix q v z) <;> simp only [useAt,Live.test] <;> ring

theorem square_lookup {g : Laws} (s : Bool) (lq : 2 ≤ q) (hq : q ≤ 28)
    (valid : Rules 2 g) (p : Live.Pop) (hp : Live.load p = q) (i : Fin 79) :
    Live.bracket (2^196 * squareRow U q s p i)
      (Live.Radix.lookup 7 i.val (grids q 2 g 6) p) (slack q 6) := by
  obtain ⟨v,rfl⟩ := Live.realize p hp
  rw [← square_test]
  exact stack_result U s le_rfl lq hq i.isLt _ (ended hq valid).1 _ hp

end ShrincsGolfCandidate.CodeW.Paired.Line

-- 2026-12-18, Kasimir. Exact signed CDF numerators for
-- a specified score bin. Adapted from CodeWLiveOpen by
-- PiHiker and matejbester (#974) with variable owner count.
namespace Pair54.Row.Live.ScoredOpening.Collect
open ShrincsGolfCandidate.CodeW Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2600000
variable {r : Fin 15}

def mark (k : Fin 24) (x : ℕ) : ℤ := if Poly.score x = k.val then x else 0

theorem mark_eq (U : ℕ) (s : Bool) (k : Fin 24) (hr : r.val < 2) (u : Grid) :
    scored k (share U s r u) = (mark k (ranksBelow U s r u) : ℚ) / 512 := by
  rw [share,(Poly.sizes hr).1,Nat.cast_ofNat]
  have code (m : ℕ) : min 23 (logScore ((m:ℚ)/512)) = Poly.score m := by
    simpa only [Nat.cast_ofNat] using! congrArg (min 23) (logScore_ratio m 512)
  simp only [scored,code,mark]
  split <;> simp

def block (C : Grid) (m : Finset ℕ) (n : Shape) (g : Grid → Fin 5 → ℕ) (w : Grid) : ℤ :=
  if Disjoint (restricted C w 4) m then ∏ d, (g w d : ℤ)^n d else 0

def rawPrice (U : ℕ) (s : Bool) (k : Fin 24) (hr : r.val < 2) (m : Finset ℕ) (n : Shape) : ℤ :=
  let C := edge U s r
  Poly.box C 4 fun w =>
    Poly.delta C 4 (fun v => mark k (ranksBelow U s r v)) w *
      block C m n (fun u d => ownerWeight U s (origin r) (exemplar hr d) u) w

theorem price_div (U : ℕ) (s : Bool) (k : Fin 24) (hr : r.val < 2) (m : Finset ℕ) (n : Shape) :
    price U s (scored k) hr m n = (rawPrice U s k hr m n : ℚ) / 512^(1 + size n) := by
  unfold rawPrice price
  dsimp only
  rw [← Poly.invert_box,← Poly.invert_div]
  apply congrArg (invert (edge U s r) 4)
  funext v w
  rw [block]
  split
  next h =>
    rw [mark_eq U s k hr]
    simp only [Int.cast_prod,Int.cast_pow,Int.cast_natCast,div_pow,prod_div_distrib,
      Finset.prod_pow_eq_pow_sum,div_mul_div_comm,size,pow_add,pow_one]
  next h =>
    simp only [Int.cast_zero,mul_zero,zero_div]

theorem box_eq (C E : Grid) (n : ℕ) (hc : ∀ i < n, C i = E i)
    (f g : Grid → ℤ) (he : ∀ u, (∀ i < n, u i ≤ E i) → f u = g u) :
    Poly.box C n f = Poly.box E n g := by
  induction n generalizing f g with
  | zero => exact he _ (by simp)
  | succ n ih =>
    rw [Poly.box,Poly.box,hc n (by omega)]
    apply sum_congr rfl
    intro x hx
    apply ih (fun i hi => hc i (by omega))
    intro u hu
    apply he
    intro i hi
    by_cases h : i = n
    · rw [h,Function.update_self]
      exact Nat.le_of_lt_succ (mem_range.mp hx)
    · rw [Function.update_of_ne h]
      exact hu _ (by omega)

def priceZ (U : ℕ) (s : Bool) (k : Fin 24) (r : Fin 15) (m : Finset ℕ) (n : Shape) : ℤ :=
  let C := Head.cap U s r
  Poly.box C 4 fun w =>
    Poly.delta C 4 (fun v => mark k (Head.readAt U s r v)) w *
      block C m n (fun u d => Head.pay U s r (restricted C u 4) u d.val) w

theorem priceZ_eq (U : ℕ) (s : Bool) (k : Fin 24) (hr : r.val < 2) (m : Finset ℕ) (n : Shape) :
    price U s (scored k) hr m n = (priceZ U s k r m n : ℚ) / 512^(1 + size n) := by
  rw [price_div]
  suffices rawPrice U s k hr m n = priceZ U s k r m n by rw [this]
  unfold rawPrice priceZ
  dsimp only
  refine box_eq _ _ _ (Head.edge_eq U s hr) _ _ ?_
  intro w hw
  have res : restricted (edge U s r) w 4 = restricted (Head.cap U s r) w 4 := by
    exact filter_congr fun j hj => by rw [Head.edge_eq _ _ hr j (mem_range.mp hj)]
  apply congrArg₂ (· * ·)
  · refine Head.delta_ext _ _ _ _ (Head.edge_eq U s hr) hw _ _ ?_
    intro v hv
    rw [Head.read_rank U s hr v (fun i => (hv _ i.isLt).trans_lt (Head.cap_size U s r i))]
    rfl
  · rw [block,block,res]
    refine if_congr Iff.rfl (prod_congr rfl fun d _ => ?_) rfl
    have e : Head.depth (exemplar hr d).val = d.val := by
      change Head.depth (face d) = d.val
      fin_cases d <;> rfl
    rw [Head.owner_eq U s hr _ hw,res,e]


end
end Pair54.Row.Live.ScoredOpening.Collect

-- 2026-12-18, Kasimir. One packed grid evaluation
-- represents all 24 signed score numerators.
namespace Pair54.Row.Live.ScoredOpening.Collect
open ShrincsGolfCandidate.CodeW Finset Function
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2600000

abbrev Scores := Fin 24 → ℤ

def packed (f : Scores) : ℤ := ∑ b, (2:ℤ)^(164*b.val) * f b

theorem packed_wgt (x : ℕ) :
    packed (fun b => mark b x) = Head.wgt 1 x := by
  have E : Poly.score x < 24 := Nat.lt_succ_of_le (min_le_left _ _)
  let c : Fin 24 := ⟨Poly.score x,E⟩
  have H (b : Fin 24) : Poly.score x = b.val ↔ c = b := by rw [Fin.ext_iff]
  simp only [packed,mark,H,mul_ite,mul_zero,sum_ite_eq,mem_univ,if_true]
  simp only [Head.wgt,Radix.force_eq,Head.shl,Nat.pow_eq,pow_one,Nat.mul_eq,Nat.cast_mul,
    Nat.cast_pow,Nat.cast_ofNat,c]
  by_cases h : x = 0 <;> simp [h,mul_comm]

theorem packed_sub (f g : Scores) :
    packed (fun b => f b - g b) = packed f - packed g := by
  simp only [packed,mul_sub,sum_sub_distrib]

theorem delta_packed (C : Grid) (n : ℕ) (f : Fin 24 → Grid → ℤ) (w : Grid) :
    Poly.delta C n (fun v => packed (fun b => f b v)) w =
      packed (fun b => Poly.delta C n (f b) w) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    simp only [Poly.delta]
    by_cases h : w n = C n
    · simp only [h,if_true]
      exact ih (fun b v => f b (update v n (C n)))
    simp only [if_neg h,← packed_sub]
    exact ih (fun b v => f b (update v n (w n)) - f b (update v n (w n+1)))

theorem box_packed (C : Grid) (n : ℕ) (f : Fin 24 → Grid → ℤ) :
    Poly.box C n (fun v => packed (fun b => f b v)) =
      packed (fun b => Poly.box C n (f b)) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [Poly.box]
    have E (i : ℕ) := ih (fun b v => f b (update v n i))
    simp only [E]
    simp only [packed,Poly.box,mul_sum]
    rw [sum_comm]

def packedPrice (U : ℕ) (s : Bool) (r : Fin 15) (m : Finset ℕ) (n : Shape) :=
  let C := Head.cap U s r
  Poly.box C 4 fun w =>
    Poly.delta C 4 (fun v => Head.wgt 1 (Head.readAt U s r v)) w *
      block C m n (fun u d => Head.pay U s r (restricted C u 4) u d.val) w

theorem packed_price (U : ℕ) (s : Bool) (r : Fin 15) (m : Finset ℕ) (n : Shape) :
    packedPrice U s r m n = packed fun b => priceZ U s b r m n := by
  unfold packedPrice priceZ
  dsimp only
  rw [← box_packed]
  apply congrArg (Poly.box _ _)
  funext w
  rw [show (fun v => Head.wgt 1 (Head.readAt U s r v)) =
      (fun v => packed fun b => mark b (Head.readAt U s r v)) by
        funext; exact (packed_wgt _).symm,
    delta_packed _ _ (fun b v => mark b (Head.readAt U s r v))]
  simp only [packed,sum_mul,mul_assoc]

end
end Pair54.Row.Live.ScoredOpening.Collect

-- 2026-12-18, Kasimir. Bound the signed score coefficients
-- before decoding the packed word. The difference and box
-- bounds adapt WinClose by PiHiker via matejbester (#974).
namespace Pair54.Row.Live.ScoredOpening.Collect
open ShrincsGolfCandidate.CodeW Finset Function
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2600000
variable {r : Fin 15}

theorem delta_bound (C : Grid) (k : Fin 24) (U : ℕ) (s : Bool)
    (hr : r.val < 2) (w : Grid) :
    |Poly.delta C 4 (fun v => mark k (ranksBelow U s r v)) w| ≤ 8192 := by
  have E (n : ℕ) (f : Grid → ℤ) (m : ℤ) (h : ∀ u, |f u| ≤ m) :
      |Poly.delta C n f w| ≤ 2^n*m := by
    induction n generalizing f m with
    | zero => simpa [Poly.delta] using h 0
    | succ n ih =>
      rw [Poly.delta,pow_succ,mul_assoc]
      apply ih
      intro u
      split
      · exact (h _).trans (by have := (abs_nonneg _).trans (h u); omega)
      · rw [two_mul]
        exact (abs_sub _ _).trans (add_le_add (h _) (h _))
  apply E 4 _ 512
  intro u
  have h : ranksBelow U s r u ≤ 512 := (card_le_univ _).trans (Poly.sizes hr).1.le
  unfold mark
  split <;> norm_num
  exact h

theorem box_bound (C : Grid) (hc : ∀ i < 4, C i + 1 ≤ 10) (n : ℕ) (hn : n ≤ 4)
    (f : Grid → ℤ) (m : ℤ) (hm : 0 ≤ m) (h : ∀ w, |f w| ≤ m) :
    |Poly.box C n f| ≤ 10^n * m := by
  induction n generalizing f with
  | zero => simpa [Poly.box] using h 0
  | succ n ih =>
    rw [Poly.box,pow_succ',mul_assoc]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine (sum_le_sum (fun i _ => ih (by omega) _ (fun u => h _))).trans ?_
    rw [sum_const,card_range,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc n hn) (by positivity)

theorem block_bound (C : Grid) (m : Finset ℕ) (n : Shape)
    (g : Grid → Fin 5 → ℕ) (h : ∀ w d, g w d ≤ 512) (w : Grid) :
    |block C m n g w| ≤ (512:ℤ)^size n := by
  rw [block]
  split
  · rw [abs_of_nonneg (by positivity),size,← prod_pow_eq_pow_sum]
    exact prod_le_prod (fun _ _ => by positivity) fun d _ =>
      pow_le_pow_left₀ (by positivity) (by exact_mod_cast h w d) _
  · rw [abs_zero]
    positivity

theorem small_edge (U : ℕ) (s : Bool) (hr : r.val < 2) (i : ℕ) (hi : i < 4) :
    edge U s r i + 1 ≤ 10 := by
  rw [Head.edge_eq U s hr i hi,Head.cap,Pair54.Row.CDF.size]
  generalize Fin.ofNat 4 i = j
  split_ifs <;> fin_cases j <;> decide

theorem price_bound (U : ℕ) (s : Bool) (k : Fin 24) (hr : r.val < 2)
    (m : Finset ℕ) (n : Shape) (hn : size n ≤ 7) :
    |priceZ U s k r m n| ≤ 2^90 := by
  have E := priceZ_eq U s k hr m n
  rw [price_div] at E
  have e : rawPrice U s k hr m n = priceZ U s k r m n :=
    Int.cast_injective ((div_left_inj' (by positivity : (512:ℚ)^(1+size n) ≠ 0)).mp E)
  rw [← e,rawPrice]
  refine le_trans (box_bound _ (small_edge U s hr) 4 le_rfl _ (8192*512^7)
    (by positivity) ?_) (by norm_num)
  intro w
  rw [abs_mul]
  refine mul_le_mul (delta_bound _ k U s hr w) ?_ (abs_nonneg _) (by norm_num)
  refine (block_bound _ _ _ _ ?_ w).trans (pow_le_pow_right₀ (by norm_num) hn)
  intro v d
  unfold ownerWeight
  split
  · exact Nat.zero_le _
  exact (card_le_univ _).trans (Poly.sizes hr).1.le

end
end Pair54.Row.Live.ScoredOpening.Collect

-- 2026-12-18, Kasimir. Recover a signed CDF coefficient
-- without a positivity assumption by adding a constant bias.
-- The radix lemma follows CodeWLiveTerms by PiHiker and
-- matejbester (#974).
namespace Pair54.Row.Live.ScoredOpening.Collect
open ShrincsGolfCandidate.CodeW Finset Function
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2600000

def word (K : ℤ) (n : ℕ) (g : ℕ → ℤ) := ∑ i ∈ range n, K^i * g i
def read (K w : ℤ) (i : ℕ) := w / K^i % K

theorem word_succ (K : ℤ) (n : ℕ) (g : ℕ → ℤ) :
    word K (n+1) g = g 0 + K * word K n (fun i => g (i+1)) := by
  rw [word,word,sum_range_succ',add_comm,pow_zero,one_mul,mul_sum]
  simp only [pow_succ',mul_assoc]

theorem read_word {K : ℤ} (hk : 0 < K) {n : ℕ} (g : ℕ → ℤ)
    (ok : ∀ i < n, 0 ≤ g i ∧ g i < K) {i : ℕ} (hi : i < n) :
    read K (word K n g) i = g i := by
  induction n generalizing g i with
  | zero => omega
  | succ n ih =>
    have h := ok 0 (by omega)
    rw [word_succ]
    cases i with
    | zero =>
      rw [read,pow_zero,Int.ediv_one,Int.add_mul_emod_self_left,Int.emod_eq_of_lt h.1 h.2]
    | succ i =>
      rw [read,pow_succ',← Int.ediv_ediv_of_nonneg hk.le,Int.add_mul_ediv_left _ _ hk.ne',
        Int.ediv_eq_zero_of_lt h.1 h.2,zero_add]
      exact ih (fun i => g (i+1)) (fun i h => ok _ (by omega)) (by omega : i < n)


def bias := (2:ℤ)^90
def radix := (2:ℤ)^164
def expand (f : Scores) (j : ℕ) := f (Fin.ofNat 24 j)

theorem padded (f : Scores) :
    packed f + packed (fun _ => bias) = word radix 24 (fun j => expand f j + bias) := by
  rw [packed,packed,← sum_add_distrib,word,← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun b _ => ?_
  have e : Fin.ofNat 24 b.val = b := by
    exact Fin.ext (by rw [Fin.val_ofNat,Nat.mod_eq_of_lt b.isLt])
  rw [expand,e,radix,← pow_mul,mul_add]

def unpacked (x : ℤ) (b : Fin 24) :=
  read radix (x + packed (fun _ => bias)) b.val - bias

theorem packed_read (f : Scores) (h : ∀ b, |f b| ≤ 2^90) (b : Fin 24) :
    unpacked (packed f) b = f b := by
  rw [unpacked,padded,read_word (by unfold radix; positivity) _ _ b.isLt]
  · have e : Fin.ofNat 24 b.val = b := Fin.ext (by rw [Fin.val_ofNat,Nat.mod_eq_of_lt b.isLt])
    rw [expand,e,add_sub_cancel_right]
  · intro j _
    have H := abs_le.mp (h (Fin.ofNat 24 j))
    unfold expand bias radix
    norm_num at H ⊢
    omega

theorem price_read (U : ℕ) (s : Bool) {r : Fin 15} (hr : r.val < 2)
    (m : Finset ℕ) (n : Shape) (hn : size n ≤ 7) (b : Fin 24) :
    price U s (scored b) hr m n = (unpacked (packedPrice U s r m n) b : ℚ) / 512^(1 + size n) := by
  rw [priceZ_eq,packed_price,packed_read _ (fun j => price_bound U s j hr m n hn)]

end
end Pair54.Row.Live.ScoredOpening.Collect

-- 2026-12-18, Kasimir. Adapted from CodeWLiveHead and
-- CodeWLiveTransform by PiHiker and matejbester (#974).
namespace Pair54.Row.Live.ScoredOpening.Collect
open ShrincsGolfCandidate.CodeW Finset Function
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2600000

def prefixPower (U : ℕ) (s : Bool) (r : Fin 15) (J : Finset ℕ) (n : Shape) (x y z l : ℕ) :=
  let g := Head.pay U s r J (Head.quad x y z l)
  Nat.mul (Nat.pow (g 0) (n 0)) (Nat.mul (Nat.pow (g 1) (n 1))
    (Nat.mul (Nat.pow (g 2) (n 2)) (Nat.mul (Nat.pow (g 3) (n 3)) (Nat.pow (g 4) (n 4)))))

theorem prefix_eq (U : ℕ) (s : Bool) (r : Fin 15) (J : Finset ℕ) (n : Shape) (w : Grid) :
    (↑(prefixPower U s r J n (w 0) (w 1) (w 2) (w 3)) : ℤ) =
      ∏ d, (Head.pay U s r J w d.val:ℤ)^n d := by
  rw [Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_succ,
    Fin.prod_univ_succ,Fin.prod_univ_one]
  simp only [prefixPower,Nat.mul_eq,Nat.pow_eq,Nat.cast_mul,Nat.cast_pow]
  rfl

def feeTerm (U : ℕ) (s : Bool) (r : Fin 15) (J : Finset ℕ) (n : Shape) (x y z l : ℕ) :=
  let f := Head.di U s r 1 x y z l
  if Nat.beq (f true) (f false) then (0 : ℤ)
  else Head.signed f * ↑(prefixPower U s r J n x y z l)

theorem feeTerm_eq (U : ℕ) (s : Bool) (r : Fin 15) (J : Finset ℕ) (n : Shape) (w : Grid) :
    feeTerm U s r J n (w 0) (w 1) (w 2) (w 3) =
      Poly.delta (Head.cap U s r) 4 (fun v => Head.wgt 1 (Head.readAt U s r v)) w *
        ∏ d, (Head.pay U s r J w d.val:ℤ)^n d := by
  simp only [Head.wgt_eq,Head.diff_eq,← Head.diffN_eq,← prefix_eq,
    feeTerm,Head.signed,Nat.beq_eq]
  split
  next h => rw [h,sub_self,zero_mul]
  · rfl

def faceAmount (U : ℕ) (s : Bool) (r : Fin 15) (J : Finset ℕ) (n : Shape) :=
  let c := Head.cap U s r
  Head.axis J c 3 fun l => Head.axis J c 2 fun z =>
    Head.axis J c 1 fun y => Head.axis J c 0 fun x => feeTerm U s r J n x y z l

theorem faceAmount_eq (U : ℕ) (s : Bool) (r : Fin 15) (J : Finset ℕ) (n : Shape) :
    faceAmount U s r J n =
      Poly.face (Head.cap U s r) J 4 fun w =>
        Poly.delta (Head.cap U s r) 4 (fun v => Head.wgt 1 (Head.readAt U s r v)) w *
        ∏ d, (Head.pay U s r J w d.val:ℤ)^n d := by
  simp only [faceAmount,Head.axis_eq,← feeTerm_eq,Poly.face]
  rfl

theorem packed_faces (U : ℕ) (s : Bool) (r : Fin 15) (m : Finset ℕ) (n : Shape) :
    packedPrice U s r m n = ∑ J ∈ (range 4).powerset,
      faceAmount U s r J n * (if Disjoint J m then 1 else 0) := by
  unfold packedPrice
  dsimp only
  simp only [faceAmount_eq,Poly.face_eq]
  rw [Poly.box_sum_mul]
  apply congrArg (Poly.box _ _)
  funext w
  let C := Head.cap U s r
  have sub : restricted C w 4 ∈ (range 4).powerset := mem_powerset.mpr (filter_subset _ _)
  rw [sum_eq_single_of_mem _ sub]
  · have h : ∀ j < 4, (j ∈ restricted C w 4 ↔ w j < C j) :=
      fun j hj => by simp [restricted,hj]
    rw [if_pos h,block]
    split <;> simp [C]
  · intro J hJ ne
    have h : ¬ ∀ j < 4, (j ∈ J ↔ w j < C j) := by
      intro yes
      apply ne
      ext j
      by_cases hj : j < 4
      · simp [restricted,hj,yes j hj]
      · have : j ∉ J := fun m => hj (mem_range.mp (mem_powerset.mp hJ m))
        simp [restricted,hj,this]
    rw [if_neg h,zero_mul]

end
end Pair54.Row.Live.ScoredOpening.Collect

-- 2026-12-18, Kasimir. Skip faces on which an occupied
-- coordinate makes every summand vanish.
namespace Pair54.Row.Live.ScoredOpening.Collect
open ShrincsGolfCandidate.CodeW Finset Function
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2600000

def feasible (J : Finset ℕ) (n : Shape) :=
  (List.finRange 5).all fun d => if d.val ∈ J then Nat.beq (n d) 0 else true

theorem face_zero (U : ℕ) (s : Bool) (r : Fin 15) (J : Finset ℕ) (n : Shape)
    (h : feasible J n ≠ true) :
    faceAmount U s r J n = 0 := by
  have exists_bad : ∃ d : Fin 5, d.val ∈ J ∧ n d ≠ 0 := by
    by_contra e
    apply h
    rw [feasible,List.all_eq_true]
    intro d _
    split
    next hd =>
      rw [Nat.beq_eq]
      exact Classical.byContradiction fun hn => e ⟨d,hd,hn⟩
    · rfl
  obtain ⟨d,hd,hn⟩ := exists_bad
  have he (w : Grid) : ∏ i : Fin 5, (Head.pay U s r J w i.val : ℤ)^n i = 0 :=
    prod_eq_zero (mem_univ d) (by simp [Head.pay,hd,zero_pow hn])
  rw [faceAmount_eq,Poly.face_eq]
  simp only [he,mul_zero,ite_self]
  simp only [Poly.box,sum_const_zero]

def fastPrice (U : ℕ) (s : Bool) (r : Fin 15) (m : Finset ℕ) (n : Shape) :=
  Head.subs (fun J => if Disjoint J m then
    if feasible J n then faceAmount U s r J n else 0 else 0) (List.range 4) ∅

theorem fast_eq (U : ℕ) (s : Bool) (r : Fin 15) (m : Finset ℕ) (n : Shape) :
    fastPrice U s r m n = packedPrice U s r m n := by
  rw [fastPrice,Head.subs_eq _ _ List.nodup_range,List.toFinset_range,packed_faces]
  refine sum_congr rfl fun J _ => ?_
  rw [union_empty]
  split
  · rw [mul_one]
    split
    · rfl
    next h => exact (face_zero U s r J n h).symm
  · rw [mul_zero]

theorem fast_read (U : ℕ) (s : Bool) {r : Fin 15} (hr : r.val < 2)
    (m : Finset ℕ) (n : Shape) (hn : size n ≤ 7) (b : Fin 24) :
    price U s (scored b) hr m n = (unpacked (fastPrice U s r m n) b : ℚ) / 512^(1 + size n) := by
  rw [fast_eq,price_read U s hr m n hn]

end
end Pair54.Row.Live.ScoredOpening.Collect

-- 2026-12-18, Kasimir. Evaluate a joint opening credit from the
-- full and discounted one-coordinate sums at each suffix score.
namespace Pair54.Row.Live.ScoredOpening.Collect
open ShrincsGolfCandidate.CodeW Finset
open ShrincsGolfCandidate.CodeW.Paired.Line
  (PrefixFees convolution joinMark pricedMark recovered lowerCredit squareRow)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2600000

def pairing (a : Fin 80 → ℚ) (u v : PrefixFees) :=
  ∑ i : Fin 24, ∑ j : Fin 24, a (joinMark i.val j.val) * (u i * v j)

theorem pairing_eq (a : Fin 80 → ℚ) (u v : PrefixFees) :
    ∑ i, a i * convolution u v i = pairing a u v := by
  simp only [convolution,mul_sum]
  rw [sum_comm]
  unfold pairing
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  simp only [mul_ite,mul_zero,sum_ite_eq,mem_univ,if_true]

def shifted (a : Fin 80 → ℚ) (k : Fin 79) (i : Fin 80) := a (pricedMark (some k.val) i)

def balance (a : Fin 80 → ℚ) (u v w z : PrefixFees) (k : Fin 79) :=
  pairing 1 u v * pairing 1 w z - pairing (shifted a k) u v * pairing (shifted a k) w z

theorem balance_eq (a : Fin 80 → ℚ) (u v w z : PrefixFees) (k : Fin 79) :
    recovered a (some k.val) (convolution u v) (convolution w z) = balance a u v w z k := by
  rw [balance,← pairing_eq,← pairing_eq,← pairing_eq,← pairing_eq,sum_mul_sum,sum_mul_sum,
    ← sum_sub_distrib,recovered]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  simp only [Pi.one_apply,shifted]
  ring

def combined (a : Fin 80 → ℚ) (u v w z : PrefixFees) (b : Fin 79 → ℚ) :=
  ∑ k, balance a u v w z k * b k

theorem combined_eq (a : Fin 80 → ℚ) (u v w z : PrefixFees) (b : Fin 79 → ℚ) :
    lowerCredit a (convolution u v) (convolution w z) b = combined a u v w z b := by
  simp only [lowerCredit,balance_eq,combined]

theorem pairing_scale (a : Fin 80 → ℚ) (u v : PrefixFees) (x y : ℚ) :
    pairing a (fun i => u i / x) (fun i => v i / y) = pairing a u v / (x*y) := by
  simp only [pairing,div_mul_div_comm]
  simp only [← mul_div_assoc,← sum_div]

theorem balance_scale (a : Fin 80 → ℚ) (u v w z : PrefixFees) (k : Fin 79) (b c d e : ℚ) :
    balance a (fun i => u i / b) (fun i => v i / c) (fun i => w i / d) (fun i => z i / e) k =
      balance a u v w z k / (b*c*(d*e)) := by
  simp only [balance,pairing_scale,div_mul_div_comm,← sub_div]

end
end Pair54.Row.Live.ScoredOpening.Collect

-- 2026-12-18, Kasimir. Reduce retained terms to four signed
-- opening words and a single common suffix histogram.
namespace Pair54.Row.Live.ScoredOpening.Collect.Terms
open ShrincsGolfCandidate.CodeW Finset
open ShrincsGolfCandidate.CodeW.Paired.Line (PrefixFees convolution lowerCredit squareRow)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2600000
attribute [local instance 10] Classical.propDecidable

def fees (n : ℕ) (s : Bool) (r : Fin 15) (m : Finset ℕ) (v : Shape) : PrefixFees :=
  fun i => ↑(unpacked (fastPrice n s r m v) i)

def quotient (n : ℕ) (s t : Bool) (m : Finset ℕ) (u v X Y : Shape)
    (a : Fin 80 → ℚ) (b : Fin 79 → ℚ) :=
  combined a (fees n s 0 ∅ u) (fees n s 1 m X) (fees n t 0 ∅ v) (fees n t 1 m Y) b /
    512^(4 + size u + size v + size X + size Y)

theorem quotient_eq (n : ℕ) (s t : Bool) (m : Finset ℕ) (u v X Y : Shape)
    (a : Fin 80 → ℚ) (b : Fin 79 → ℚ) (hu : size u ≤ 7) (hv : size v ≤ 7)
    (hX : size X ≤ 7) (hY : size Y ≤ 7) :
    lowerCredit a (armpay n s u X m) (armpay n t v Y m) b =
      quotient n s t m u v X Y a b := by
  unfold armpay quotient
  rw [combined_eq]
  have F (s : Bool) (r : Fin 15) (hr : r.val < 2) (m : Finset ℕ) (u : Shape) (h : size u ≤ 7) :
      (fun i => price n s (scored i) hr m u) =
      fun i => fees n s r m u i / 512^(1 + size u) :=
    funext fun i => fast_read _ _ hr _ _ h i
  rw [F _ _ _ _ _ hu,F _ _ _ _ _ hX,F _ _ _ _ _ hv,F _ _ _ _ _ hY]
  have E : (512:ℚ)^(1 + size u) * 512^(1 + size X) *
      (512^(1 + size v) * 512^(1 + size Y)) = 512^(4 + size u + size v + size X + size Y) := by
    simp only [← pow_add]
    congr 1
    omega
  simp only [combined,balance_scale,E,div_mul_eq_mul_div,← sum_div]

def active (u v X Y : Shape) (h : ℕ) :=
  (0 < size u ∧ size u ≤ 7) ∧ (0 < size v ∧ size v ≤ 7) ∧
  0 < size X ∧ 0 < size Y ∧ h ≤ 7

theorem retained_eq (u v X Y : Shape) (h : ℕ) (p : Pop) :
    retained (stamp u v X Y h + (0,0,0,p)) ↔ active u v X Y h := by
  simp [retained,stamp,active,unitAt,Pi.smul_apply,smul_eq_mul]

theorem act_quotient (n q : ℕ) (s t : Bool) (a : Fin 80 → ℚ) (m : Finset ℕ)
    (u v X Y Z : Shape) (r b d e : ℕ) :
    act (fixed n q s t a m) (stamp u v X Y (size (X+Y+Z))) (basisTerm r b d e) =
      if active u v X Y (size (X+Y+Z)) then
        quotient n s t m u v X Y a (squareRow n q s (coordinate r b d e)) else 0 := by
  rw [act_term,fixed]
  split
  next h =>
    have H := (retained_eq _ _ _ _ _ _).mp h
    rw [if_pos H]
    simp only [stamp,Prod.mk_add_mk,zero_add,add_zero]
    have K := H.2.2.2.2
    rw [plus_size,plus_size] at K
    exact quotient_eq _ _ _ _ _ _ _ _ _ _ H.1.2 H.2.1.2 (by omega) (by omega)
  next h => rw [if_neg (mt (retained_eq _ _ _ _ _ _).mpr h)]

end
end Pair54.Row.Live.ScoredOpening.Collect.Terms

-- 2026-12-18, Kasimir. The 1-, 2- and 4-leaf occupancy
-- filters have nonnegative integer multiplicities.
namespace Pair54.Row.Live.ScoredOpening.Collect.Terms
open Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2600000

def complete (n h : ℕ) :=
  if n = 1 then min 1 h else
  if n = 2 then [0,0,2,6,14,30,62,126].getD h 0
  else [0,0,0,0,24,240,1560,8400].getD h 0

def hits (n h : ℕ) (b : Bool) :=
  if b then complete n h else n^h - complete n h

theorem hits_checked : ∀ i : Fin 3, ∀ h : Fin 8, ∀ b : Bool,
    openings (2^i.val) h.val b = (hits (2^i.val) h.val b : ℚ) ∧
    (hits (2^i.val) h.val b ≠ 0 → b = true → 2^i.val ≤ h.val) := by
  decide +kernel

theorem hits_eq (n h : ℕ) (hn : n = 1 ∨ n = 2 ∨ n = 4) (hh : h ≤ 7) (b : Bool) :
    openings n h b = (hits n h b : ℚ) ∧ (hits n h b ≠ 0 → b = true → n ≤ h) := by
  have E (i : Fin 3) := hits_checked i ⟨h,by omega⟩ b
  rcases hn with rfl|rfl|rfl
  · exact E 0
  · exact E 1
  · exact E 2

def multiplicity (i j l : Bool) (v : Shape) :=
  hits 1 (v 3) i * hits 2 (v 2) j * hits 4 (v 1) l

theorem multiplicity_eq (i j l : Bool) (v : Shape) (h : size v ≤ 7) :
    sharedWeight i j l v = multiplicity i j l v := by
  rw [size_eq] at h
  rw [sharedWeight,(hits_eq 1 (v 3) (by decide) (by omega) i).1,
    (hits_eq 2 (v 2) (by decide) (by omega) j).1,
    (hits_eq 4 (v 1) (by decide) (by omega) l).1,multiplicity,Nat.cast_mul,Nat.cast_mul]

theorem multiplicity_support (i j l : Bool) (v : Shape) (h : size v ≤ 7)
    (m : multiplicity i j l v ≠ 0) :
    (i = true → 1 ≤ v 3) ∧ (j = true → 2 ≤ v 2) ∧ (l = true → 4 ≤ v 1) := by
  rw [size_eq] at h
  simp only [multiplicity,ne_eq,mul_eq_zero,not_or] at m
  exact ⟨(hits_eq 1 _ (by decide) (by omega) i).2 m.1.1,
    (hits_eq 2 _ (by decide) (by omega) j).2 m.1.2,
    (hits_eq 4 _ (by decide) (by omega) l).2 m.2⟩

end
end Pair54.Row.Live.ScoredOpening.Collect.Terms

-- 2026-12-18, Kasimir. The suffix histogram is shared with
-- the two-moment proof. Select an endpoint of each interval
-- after combining all opening terms carrying the same charge.
namespace Pair54.Row.Live.ScoredOpening.Collect.Terms
open Finset
open ShrincsGolfCandidate.CodeW.Paired.Line (squareRow square_lookup)
open High.Cache.Paired.Face Radix.PairedRows
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2600000

variable {U q : ℕ} {g : High.Cache.Paired.Face.Laws}

def endpoint (c : ℚ) (x e : ℕ) :=
  if 0 ≤ c then (x:ℚ) else (x:ℚ)+e

theorem endpoint_lower {x : ℚ} {n e : ℕ} (h : bracket (2^196 * x) n e) (c : ℚ) :
    c * endpoint c n e / 2^196 ≤ c*x := by
  rw [div_le_iff₀ (by norm_num : (0:ℚ) < 2^196),mul_assoc,mul_comm x]
  unfold endpoint
  split
  next hc => exact mul_le_mul_of_nonneg_left h.1 hc
  next hc => exact mul_le_mul_of_nonpos_left h.2 (le_of_not_ge hc)

def payGrid (q : ℕ) (g : High.Cache.Paired.Face.Laws) (p : Pop) (f : Fin 79 → ℚ) :=
  ∑ i, f i * endpoint (f i) (Radix.lookup 7 i.val (grids q 2 g 6) p) (slack q 6) / 2^196

theorem payGrid_le (U : ℕ) (s : Bool) (lq : 2 ≤ q) (hq : q ≤ 28)
    (valid : High.Cache.Paired.Face.Rules 2 g) (p : Pop) (hp : load p = q) (f : Fin 79 → ℚ) :
    payGrid q g p f ≤ ∑ i, f i * squareRow U q s p i :=
  sum_le_sum fun i _ => endpoint_lower (square_lookup s lq hq valid p hp i) _

theorem load_coordinate (a b h o : ℕ) :
    load (coordinate a b h o) = a+b+h+o := by
  simp [load,coordinate,unitAt,Pi.smul_apply,smul_eq_mul,sum_add_distrib]

def creditFloor (U q : ℕ) (g : High.Cache.Paired.Face.Laws) (s t : Bool) (m : Finset ℕ) (u v X Y : Shape)
    (a : Fin 80 → ℚ) (p : Pop) :=
  payGrid q g p
    (balance a (fees U s 0 ∅ u) (fees U s 1 m X) (fees U t 0 ∅ v) (fees U t 1 m Y)) /
    512^(4 + size u + size v + size X + size Y)

theorem creditFloor_le (U : ℕ) (s t : Bool) (lq : 2 ≤ q) (hq : q ≤ 28)
    (valid : High.Cache.Paired.Face.Rules 2 g) (p : Pop) (hp : load p = q) (m : Finset ℕ) (u v X Y : Shape)
    (a : Fin 80 → ℚ) :
    creditFloor U q g s t m u v X Y a p ≤
      quotient U s t m u v X Y a (squareRow U q s p) :=
  by
    unfold creditFloor quotient combined
    exact div_le_div_of_nonneg_right (payGrid_le U s lq hq valid p hp _) (by positivity)

end
end Pair54.Row.Live.ScoredOpening.Collect.Terms

-- 2026-12-18, Kasimir. Pull a floor through the
-- remaining binomial averages at fixed total load.
namespace Pair54.Row.Live.ScoredOpening.Collect.Terms
open Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2600000

abbrev Ledger := ℕ → ℕ → ℕ → ℕ → ℚ

def distributeFee (f : Ledger) (p d n m o : ℕ) :=
  ∑ r ∈ range (n+1), ((n.choose r : ℚ)*8^(n-r)) *
    ∑ s ∈ range (m+1), ((m.choose s : ℚ)*7^(m-s)) *
      f p d (r+s) (n-r+(m-s)+o)

def localFee (f : Ledger) (p n m o : ℕ) :=
  ∑ d ∈ range (n+1), ((n.choose d:ℚ)*7^(n-d)) * distributeFee f p d (n-d) m o

def groupFee (f : Ledger) (n : ℕ) (u v : Shape) (m z : ℕ) (w : Shape) :=
  let j := outer u + outer v
  let k := near u + near v
  let c := m-z
  (2:ℚ)^j * ∑ r ∈ range (c+1), ((c.choose r : ℚ)*(popLow n:ℚ)^r*
    ((6*popScale n:ℕ):ℚ)^(c-r)) *
    localFee f (w 4) (k+r) (j+w 0+(c-r)) (w 1+w 2+w 3)

def Covers (q : ℕ) (f : Ledger) (A : Series →+ ℚ) :=
  ∀ p d h o, p+d+h+o = q → f p d h o ≤ A (basisTerm p d h o)

theorem localFee_le (p n m o : ℕ) {q : ℕ} {f : Ledger} {A : Series →+ ℚ}
    (h : Covers q f A) (e : p+n+m+o = q) :
    localFee f p n m o ≤ levels A p n m o := by
  unfold localFee levels
  refine sum_le_sum fun d hd => mul_le_mul_of_nonneg_left ?_ (by positivity)
  unfold distributeFee mixed
  refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine sum_le_sum fun j hj => mul_le_mul_of_nonneg_left ?_ (by positivity)
  simp only [mem_range] at hd hi hj
  exact h _ _ _ _ (by omega)

theorem groupFee_le (n : ℕ) (u v w : Shape) (m z : ℕ) {q : ℕ} {f : Ledger} {A : Series →+ ℚ}
    (h : Covers q f A) (e : size u + size v + m = q)
    (hw : size w = u 4 + v 4 + z) (hz : z ≤ m) :
    groupFee f n u v m z w ≤ sparse n u v m z w A := by
  unfold groupFee sparse
  dsimp only
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun i hi => ?_) (by positivity)
  refine mul_le_mul_of_nonneg_left (localFee_le _ _ _ _ h ?_) (by positivity)
  simp only [size_eq] at e hw
  rw [mem_range] at hi
  unfold near outer
  omega

end
end Pair54.Row.Live.ScoredOpening.Collect.Terms

-- 2026-12-18, Kasimir. Pricing the retained second
-- population through the shared lower histogram.
namespace Pair54.Row.Live.ScoredOpening.Collect.Terms
open Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2600000
attribute [local instance 10] Classical.propDecidable

abbrev GridLaw := High.Cache.Paired.Face.Laws
abbrev Valid (g : GridLaw) := High.Cache.Paired.Face.Rules 2 g

variable {q : ℕ} {g : GridLaw}

def floorAt (U q : ℕ) (g : GridLaw) (s t : Bool) (a : Fin 80 → ℚ) (m : Finset ℕ)
    (u v X Y : Shape) : Ledger :=
  fun p d h o => creditFloor U q g s t m u v X Y a (coordinate p d h o)

def statement (U q : ℕ) (s t : Bool) (a : Fin 80 → ℚ) (m : Finset ℕ)
    (u v X Y Z : Shape) :=
  act (fixed U q s t a m) (stamp u v X Y (size (X+Y+Z)))

theorem covered (U : ℕ) (s t : Bool) (a : Fin 80 → ℚ) (m : Finset ℕ)
    (u v X Y Z : Shape) (lq : 2 ≤ q) (hq : q ≤ 28) (valid : Valid g)
    (h : active u v X Y (size (X+Y+Z))) :
    Covers q (floorAt U q g s t a m u v X Y) (statement U q s t a m u v X Y Z) := by
  intro p d j o e
  rw [statement,act_quotient,if_pos h]
  exact creditFloor_le U s t lq hq valid _ ((load_coordinate _ _ _ _).trans e) _ _ _ _ _ _

theorem inactive (U q : ℕ) (s t : Bool) (a : Fin 80 → ℚ) (m : Finset ℕ)
    (u v X Y Z : Shape) (k z : ℕ) (h : ¬ active u v X Y (size (X+Y+Z))) :
    sparse U u v k z (X+Y+Z) (statement U q s t a m u v X Y Z) = 0 := by
  simp only [sparse,levels,mixed,statement,act_quotient,if_neg h,mul_zero,sum_const_zero]

def portion (U q : ℕ) (g : GridLaw) (s t : Bool) (a : Fin 80 → ℚ) (i j l : Bool)
    (u v X Y Z : Shape) (k z : ℕ) :=
  if active u v X Y (size (X+Y+Z)) then
    (multiplicity i j l (X+Y+Z) : ℚ) *
      groupFee (floorAt U q g s t a (bits i j l) u v X Y) U u v k z (X+Y+Z)
  else 0

theorem portion_le (U : ℕ) (s t : Bool) (a : Fin 80 → ℚ) (i j l : Bool)
    (u v X Y Z : Shape) (k z : ℕ) (lq : 2 ≤ q) (hq : q ≤ 28) (valid : Valid g)
    (e : size u + size v + k = q) (hz : z ≤ k)
    (hX : size X = u 4) (hY : size Y = v 4) (hZ : size Z = z) :
    portion U q g s t a i j l u v X Y Z k z ≤
      sharedWeight i j l (X+Y+Z) * sparse U u v k z (X+Y+Z)
        (statement U q s t a (bits i j l) u v X Y Z) := by
  unfold portion
  split
  next h =>
    rw [multiplicity_eq i j l _ h.2.2.2.2]
    exact mul_le_mul_of_nonneg_left (groupFee_le _ _ _ _ _ _
      (covered _ _ _ _ _ _ _ _ _ _ lq hq valid h) e
      (by rw [plus_size,plus_size,hX,hY,hZ]) hz) (by positivity)
  next h => rw [inactive _ _ _ _ _ _ _ _ _ _ _ _ _ h,mul_zero]

end
end Pair54.Row.Live.ScoredOpening.Collect.Terms

-- 2026-12-18, Kasimir. One lower sum per opening book pair,
-- common to the two owner counts with matched opening charges.
namespace Pair54.Row.Live.ScoredOpening.Collect.Terms
open Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2600000

variable {q : ℕ} {g : GridLaw}

theorem enum_le (n : ℕ) {f g : Shape → ℚ} (h : ∀ v, size v = n → f v ≤ g v) :
    enumerate n f ≤ enumerate n g := by
  refine sum_le_sum fun a ha => sum_le_sum fun b hb => sum_le_sum fun c hc =>
    sum_le_sum fun d hd => mul_le_mul_of_nonneg_left (h _ ?_) (by positivity)
  rw [size_eq]
  change a + b + c + d + (n-a-b-c-d) = n
  simp only [mem_range] at *
  omega

def sectionFee (U q : ℕ) (g : GridLaw) (s t : Bool) (a : Fin 80 → ℚ) (x y : ℕ) :=
  ∑ i : Bool, ∑ j : Bool, ∑ l : Bool,
    enumerate x fun u => enumerate y fun v =>
      ∑ z ∈ range (q-x-y+1), (scalar U u v (q-x-y) z : ℚ) *
        enumerate (u 4) fun X => enumerate (v 4) fun Y => enumerate z fun Z =>
          portion U q g s t a i j l u v X Y Z (q-x-y) z

theorem sectionFee_le (U : ℕ) (s t : Bool) (a : Fin 80 → ℚ) (x y : ℕ)
    (lq : 2 ≤ q) (hq : q ≤ 28) (valid : Valid g) (e : x+y ≤ q) :
    sectionFee U q g s t a x y ≤ slices U q s t a x y := by
  unfold sectionFee slices
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => sum_le_sum fun l _ =>
    enum_le x fun u hu => enum_le y fun v hv => sum_le_sum fun z hz => ?_
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  unfold collector
  rw [mem_range] at hz
  refine enum_le _ fun X hX => enum_le _ fun Y hY => enum_le _ fun Z hZ => ?_
  exact portion_le U s t a i j l u v X Y Z (q-x-y) z lq hq valid (by omega) (by omega) hX hY hZ

def total (U q : ℕ) (g : GridLaw) (s t : Bool) (a : Fin 80 → ℚ) :=
  (∑ x ∈ range (q+1), ∑ y ∈ range (q-x+1),
     (weight q x y : ℚ) * sectionFee U q g s t a x y) / (U*256:ℚ)^q

theorem total_le (U : ℕ) (hU : U = 16 ∨ U = 32) (s t : Bool) (a : Fin 80 → ℚ)
    (lq : 2 ≤ q) (hq : q ≤ 28) (valid : Valid g) :
    total U q g s t a ≤ normalized U q s t a := by
  rw [normalized_eq _ hU,total]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  refine sum_le_sum fun x hx => sum_le_sum fun y hy =>
    mul_le_mul_of_nonneg_left (sectionFee_le U s t a x y lq hq valid ?_) (by positivity)
  simp only [mem_range] at hx hy
  omega

end
end Pair54.Row.Live.ScoredOpening.Collect.Terms

-- 2026-12-18, Kasimir. One common book for the 32-owner
-- calculation, and four ordered book pairs for 16 owners.
namespace Pair54.Row.Live.ScoredOpening.Collect.Terms
open Finset
open ShrincsGolfCandidate.CodeW.Paired.Line (keptBill)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2600000

variable {q : ℕ} {g : GridLaw}

theorem fees_medium (s : Bool) (r : Fin 15) (m : Finset ℕ) (u : Shape) :
    fees 32 s r m u = fees 32 false r m u := by
  have HC : Head.cap 32 s r = Head.cap 32 false r := by
    funext j
    simp only [Head.cap,CDF.size,if_neg (by decide : (32:ℕ) ≠ 16)]
  have E : packedPrice 32 s r m u = packedPrice 32 false r m u := by
    simp only [packedPrice,Head.pay,HC,Head.readAt,CDF.grid,
      if_neg (by decide : (32:ℕ) ≠ 16)]
  funext k
  simp only [fees,fast_eq,E]

theorem total_medium (q : ℕ) (g : GridLaw) (s t : Bool) (a : Fin 80 → ℚ) :
    total 32 q g s t a = total 32 q g false false a := by
  have H (m : Finset ℕ) (u v X Y : Shape) : floorAt 32 q g s t a m u v X Y =
      floorAt 32 q g false false a m u v X Y := by
    funext p d h o
    simp only [floorAt,creditFloor,fees_medium s,fees_medium t]
  have E (i j l : Bool) (u v X Y Z : Shape) (k z : ℕ) :
      portion 32 q g s t a i j l u v X Y Z k z =
      portion 32 q g false false a i j l u v X Y Z k z := by
    simp only [portion,H]
  simp only [total,sectionFee,E]

theorem opening_medium (a : Fin 80 → ℚ) (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1)
    (lq : 2 ≤ q) (hq : q ≤ 28) (valid : Valid g) :
    15 * total 32 q g false false a ≤ keptBill (U:=32) (q:=q) a := by
  apply price_medium q a ha
  intro s t
  rw [← total_medium q g s t a]
  exact total_le 32 (.inr rfl) _ _ _ lq hq valid

theorem opening_small (a : Fin 80 → ℚ) (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1)
    (lq : 2 ≤ q) (hq : q ≤ 28) (valid : Valid g) :
    (20 * total 16 q g false false a +
      30 * min (total 16 q g false true a) (total 16 q g true false a) +
      6 * total 16 q g true true a)/8 ≤ keptBill (U:=16) (q:=q) a := by
  have H (s t : Bool) := total_le 16 (.inl rfl) s t a lq hq valid
  exact price_small q a ha _ _ _ (H _ _) ((min_le_left _ _).trans (H _ _))
    ((min_le_right _ _).trans (H _ _)) (H _ _)

end
end Pair54.Row.Live.ScoredOpening.Collect.Terms

-- 2026-12-18, Kasimir. Realize any owner-depth multiplicities
-- and sibling mask as a rank CDF, independently of reachability.
-- Product averaging follows CodeWLiveOpen by PiHiker via #974.
namespace Pair54.Row.Live.ScoredOpening.Collect
open ShrincsGolfCandidate.CodeW Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2600000
attribute [local instance 10] Classical.propDecidable

theorem mean_product {I A : Type} [Fintype I] [DecidableEq I] [Fintype A]
    (p : I → A → Prop) :
    umean (I → A) (fun v => if ∀ i, p i (v i) then 1 else 0) =
      ∏ i, umean A (fun x => if p i x then 1 else 0) := by
  let f (i : I) (x : A) : ℚ := if p i x then 1 else 0
  have E : umean (I → A) (fun v => ∏ i, f i (v i)) = ∏ i, umean A (f i) := by
    unfold umean
    rw [prod_div_distrib,prod_univ_sum,Fintype.piFinset_univ,Fintype.card_fun,
      prod_const,card_univ]
    push_cast
    rfl
  have F (v : I → A) : (∏ i, f i (v i)) = if ∀ i, p i (v i) then 1 else 0 := by
    simp [f,prod_boole]
  simpa only [F] using E

abbrev Tokens (n : Shape) := Σ i : Fin 5, Fin (n i)
abbrev Samples (n : Shape) (r : Fin 15) := Tokens n → Slot r

variable {r : Fin 15} {n : Shape}

def sampleMax (U : ℕ) (s : Bool) (hr : r.val < 2) (m : Finset ℕ) (v : Samples n r) : Grid :=
  fun j => if j ∈ m then edge U s r j else
    univ.sup fun i : Tokens n => offered U s (origin r) (exemplar hr i.1,v i) j

theorem sampleMax_le (U : ℕ) (s : Bool) (hr : r.val < 2) (m : Finset ℕ) (v : Samples n r)
    (j : ℕ) : sampleMax U s hr m v j ≤ edge U s r j := by
  rw [sampleMax]
  split
  · exact le_rfl
  · exact Finset.sup_le fun i _ => offered_le _ _ _ _ _

theorem sampleMax_iff (U : ℕ) (s : Bool) (hr : r.val < 2) (m : Finset ℕ)
    (v : Samples n r) (w : Grid) :
    (∀ j < 4, sampleMax U s hr m v j ≤ w j) ↔
      Disjoint (restricted (edge U s r) w 4) m ∧
        ∀ i : Tokens n, fitsOwner U s (origin r) w (exemplar hr i.1,v i) := by
  simp only [disjoint_left,restricted,mem_filter,mem_range,fitsOwner,length_four hr]
  constructor
  · intro h
    constructor
    · intro j hj hm
      exact not_le.mpr hj.2 (by simpa only [sampleMax,hm,if_true] using h j hj.1)
    · intro i j hj
      refine le_trans ?_ (h j hj)
      rw [sampleMax]
      split
      · exact offered_le _ _ _ _ _
      · exact le_sup (f := fun i : Tokens n => offered U s (origin r) (exemplar hr i.1,v i) j)
          (mem_univ i)
  · rintro ⟨H,G⟩ j hj
    rw [sampleMax]
    split
    next hjm => exact le_of_not_gt fun h => H ⟨hj,h⟩ hjm
    · exact Finset.sup_le fun i _ => G i j hj

end
end Pair54.Row.Live.ScoredOpening.Collect

-- 2026-12-18, Kasimir. Nonnegativity of the unpacked
-- score coordinates follows from the rank interpretation.
namespace Pair54.Row.Live.ScoredOpening.Collect
open ShrincsGolfCandidate.CodeW Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2600000
attribute [local instance 10] Classical.propDecidable
variable {r : Fin 15}

theorem sample_mean (U : ℕ) (s : Bool) (hr : r.val < 2) (m : Finset ℕ) (n : Shape)
    (w : Grid) (a : ℚ) :
    umean (Samples n r) (fun v =>
      if ∀ j < 4, sampleMax U s hr m v j ≤ w j then a else 0) =
      if Disjoint (restricted (edge U s r) w 4) m then
        a * ∏ d, ((ownerWeight U s (origin r) (exemplar hr d) w : ℚ) / 512)^n d
      else 0 := by
  let _ : NeZero (if r.val < 14 then 1 else 4) := ⟨by split <;> decide⟩
  let _ : NeZero (if r.val < 2 then 512 else 255) := ⟨by split <;> decide⟩
  simp only [sampleMax_iff]
  split
  next h =>
    simp only [h,true_and]
    have t : r.val < 14 := by omega
    have H := mean_product (fun (i : Tokens n) (x : Slot r) =>
      fitsOwner U s (origin r) w (exemplar hr i.1,x))
    have hcard : Fintype.card (Slot r) = 512 := by
      unfold Slot
      rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,if_pos hr,if_pos t]
    simp only [fit_count U s t,hcard,Nat.cast_ofNat,Fintype.prod_sigma,
      prod_const,card_univ,Fintype.card_fin] at H
    rw [← H,← umean_mul_left]
    exact umean_congr fun v => by simp only [mul_ite,mul_one,mul_zero]
  next h => simp only [h,false_and,if_false,umean_const]

theorem price_as_mean (U : ℕ) (s : Bool) (hr : r.val < 2) (m : Finset ℕ) (n : Shape)
    (f : ℚ → ℚ) :
    price U s f hr m n = umean (Samples n r) fun v =>
      f (share U s r (Live.restrictTo 4 (sampleMax U s hr m v))) := by
  let H := fun (v : Samples n r) (y w : Grid) =>
    if ∀ j < 4, sampleMax U s hr m v j ≤ w j then f (share U s r y) else 0
  have E (v : Samples n r) :
      f (share U s r (Live.restrictTo 4 (sampleMax U s hr m v))) =
        invert (edge U s r) 4 (H v) :=
    by
      refine Eq.trans (invert_at (edge U s r) (sampleMax U s hr m v) 4
        (fun j _ => sampleMax_le U s hr m v j) (fun y => f (share U s r y))).symm ?_
      apply congrArg (invert _ _)
      funext y w
      dsimp only [H]
      split_ifs <;> rfl
  rw [funext E,invert_mean]
  unfold price
  exact congrArg _ (funext fun y => funext fun w => (sample_mean U s hr m n w _).symm)

theorem fees_nn (U : ℕ) (s : Bool) (hr : r.val < 2) (m : Finset ℕ) (n : Shape)
    (hn : size n ≤ 7) (i : Fin 24) : 0 ≤ Terms.fees U s r m n i := by
  have H : 0 ≤ price U s (scored i) hr m n := by
    rw [price_as_mean]
    refine umean_nonneg fun v => ?_
    unfold scored share
    split <;> positivity
  rw [fast_read _ _ hr _ _ hn] at H
  rw [le_div_iff₀ (by positivity),zero_mul] at H
  exact H

end
end Pair54.Row.Live.ScoredOpening.Collect

-- 2026-12-18, Kasimir. The combined coefficient always
-- selects the lower endpoint on the retained support.
namespace Pair54.Row.Live.ScoredOpening.Collect.Terms
open ShrincsGolfCandidate.CodeW Finset
open ShrincsGolfCandidate.CodeW.Paired.Line (PrefixFees convolution recovered credit_nonneg)
open Radix.PairedRows
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2600000

theorem conv_nn (u v : PrefixFees) (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i) (j : Fin 80) :
    0 ≤ convolution u v j := by
  refine sum_nonneg fun i _ => sum_nonneg fun k _ => ?_
  split
  · exact mul_nonneg (hu _) (hv _)
  · exact le_rfl

theorem balance_nn (a : Fin 80 → ℚ) (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1) (u v w z : PrefixFees)
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i) (hw : ∀ i, 0 ≤ w i) (hz : ∀ i, 0 ≤ z i)
    (k : Fin 79) : 0 ≤ balance a u v w z k := by
  rw [← balance_eq]
  exact sum_nonneg fun i _ => sum_nonneg fun j _ => mul_nonneg
    (credit_nonneg _ ha _ _ _) (mul_nonneg (conv_nn _ _ hu hv _) (conv_nn _ _ hw hz _))

def rows (q : ℕ) (g : GridLaw) (p : Pop) (i : Fin 79) :=
  (Radix.lookup 7 i.val (grids q 2 g 6) p : ℚ) / 2^196

theorem payGrid_eq (q : ℕ) (g : GridLaw) (p : Pop) (f : Fin 79 → ℚ) (hf : ∀ i, 0 ≤ f i) :
    payGrid q g p f = ∑ i, f i * rows q g p i := by
  simp only [payGrid,endpoint,hf,if_true,rows,mul_div_assoc]

theorem creditFloor_eq (U q : ℕ) (g : GridLaw) (s t : Bool) (m : Finset ℕ) (u v X Y : Shape)
    (a : Fin 80 → ℚ) (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1) (p : Pop)
    (hu : size u ≤ 7) (hv : size v ≤ 7) (hX : size X ≤ 7) (hY : size Y ≤ 7) :
    creditFloor U q g s t m u v X Y a p =
      quotient U s t m u v X Y a (rows q g p) := by
  unfold creditFloor quotient combined
  rw [payGrid_eq]
  exact balance_nn a ha _ _ _ _
    (fees_nn _ _ (by decide : (0:Fin 15).val < 2) _ _ hu)
    (fees_nn _ _ (by decide : (1:Fin 15).val < 2) _ _ hX)
    (fees_nn _ _ (by decide : (0:Fin 15).val < 2) _ _ hv)
    (fees_nn _ _ (by decide : (1:Fin 15).val < 2) _ _ hY)

end
end Pair54.Row.Live.ScoredOpening.Collect.Terms

-- 2026-12-18, Kasimir. Separate the two first-column
-- scores from the two second-column scores. The balance
-- is bilinear in the resulting two joint tables.
namespace Pair54.Row.Live.ScoredOpening.Collect
open ShrincsGolfCandidate.CodeW Finset
open ShrincsGolfCandidate.CodeW.Paired.Line (PrefixFees joinMark)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2600000

abbrev PairFees := Fin 24 × Fin 24 → ℚ
def jointFees (u w : PrefixFees) : PairFees := fun p => u p.1 * w p.2

def tariff (a : Fin 80 → ℚ) (k : Fin 79) (i j : Fin 24 × Fin 24) :=
  1 - shifted a k (joinMark i.1.val j.1.val) * shifted a k (joinMark i.2.val j.2.val)

def couple (a : Fin 80 → ℚ) (k : Fin 79) (A B : PairFees) :=
  ∑ i, ∑ j, tariff a k i j * (A i * B j)

theorem couple_eq (a : Fin 80 → ℚ) (k : Fin 79) (u v w z : PrefixFees) :
    balance a u v w z k = couple a k (jointFees u w) (jointFees v z) := by
  simp only [balance,pairing,Pi.one_apply,couple,jointFees,tariff,Fintype.sum_prod_type,
    sum_mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  refine sum_congr rfl fun j _ => sum_congr rfl fun h _ => sum_congr rfl fun l _ => ?_
  ring

def hedge (a : Fin 80 → ℚ) (A B : PairFees) (f : Fin 79 → ℚ) :=
  ∑ k, couple a k A B * f k

theorem combined_hedge (a : Fin 80 → ℚ) (u v w z : PrefixFees) (b : Fin 79 → ℚ) :
    combined a u v w z b = hedge a (jointFees u w) (jointFees v z) b := by
  simp only [combined,hedge,couple_eq]

def hedgeLeft (a : Fin 80 → ℚ) (B : PairFees) (f : Fin 79 → ℚ) :
    PairFees →ₗ[ℚ] ℚ where
  toFun A := hedge a A B f
  map_add' x y := by
    simp only [hedge,couple,Pi.add_apply,add_mul,mul_add,sum_add_distrib]
  map_smul' c x := by
    simp only [hedge,couple,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_sum,sum_mul]
    refine sum_congr rfl fun k _ => sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    ring

def hedgeRight (a : Fin 80 → ℚ) (A : PairFees) (f : Fin 79 → ℚ) :
    PairFees →ₗ[ℚ] ℚ where
  toFun B := hedge a A B f
  map_add' x y := by
    simp only [hedge,couple,Pi.add_apply,mul_add,add_mul,sum_add_distrib]
  map_smul' c x := by
    simp only [hedge,couple,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_sum,sum_mul]
    refine sum_congr rfl fun k _ => sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    ring

end
end Pair54.Row.Live.ScoredOpening.Collect

-- 2026-12-18, Kasimir. Reuse an opening table across all
-- three owner counts and all loads. The second table depends
-- on the selected books but is independent of the total load.
namespace Pair54.Row.Live.ScoredOpening.Collect.Terms
open Finset
open ShrincsGolfCandidate.CodeW.Paired.Line (PrefixFees)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2600000

def firstFees (u : Shape) := fees 16 false 0 ∅ u

theorem fees_first (U : ℕ) (s : Bool) (u : Shape) :
    fees U s 0 ∅ u = firstFees u := by
  have HC : Head.cap U s 0 = Head.cap 16 false 0 := by
    funext j
    simp only [Head.cap,CDF.size,Fin.val_zero,if_true]
  have E : packedPrice U s 0 ∅ u = packedPrice 16 false 0 ∅ u := by
    simp only [packedPrice,Head.pay,HC,Head.readAt,CDF.grid,Fin.val_zero,if_true]
  funext k
  simp only [firstFees,fees,fast_eq,E]

def openPair (u v : Shape) := jointFees (firstFees u) (firstFees v)
def nextPair (U : ℕ) (s t : Bool) (m : Finset ℕ) (X Y : Shape) :=
  jointFees (fees U s 1 m X) (fees U t 1 m Y)

def broadcast (q : ℕ) (g : GridLaw) (a : Fin 80 → ℚ) (A B : PairFees) (d : ℕ) : Ledger :=
  fun i j l r => hedge a A B (rows q g (coordinate i j l r)) / 512^(4 + d)

theorem floorAt_batch (U q : ℕ) (g : GridLaw) (s t : Bool) (a : Fin 80 → ℚ)
    (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1) (m : Finset ℕ) (u v X Y : Shape)
    (hu : size u ≤ 7) (hv : size v ≤ 7) (hX : size X ≤ 7) (hY : size Y ≤ 7) :
    floorAt U q g s t a m u v X Y =
      broadcast q g a (openPair u v) (nextPair U s t m X Y)
        (size u + size v + size X + size Y) := by
  funext i j l r
  rw [floorAt,creditFloor_eq _ _ _ _ _ _ _ _ _ _ _ ha _ hu hv hX hY,
    quotient,combined_hedge,fees_first,fees_first]
  simp only [broadcast,openPair,nextPair,add_assoc]

end
end Pair54.Row.Live.ScoredOpening.Collect.Terms

-- 2026-12-18, Kasimir. Adapted from CodeWLiveTerms by PiHiker
-- via matejbester #974. Group any two scores of a finite array
-- before application of a linear continuation.
namespace Pair54.Row.Live.ScoredOpening.Collect.Terms
open Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2600000

variable {ι : Type}

theorem enum_sum {α : Type} (S : Finset α) (n : ℕ) (g : α → Shape → ℚ) :
    (∑ i ∈ S, enumerate n (g i)) = enumerate n fun v => ∑ i ∈ S, g i v := by
  unfold enumerate
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun c _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun d _ => ?_
  rw [mul_sum]

theorem enum_map (g : (ι → ℚ) →ₗ[ℚ] ℚ) (n : ℕ) (f : Shape → ι → ℚ) :
    g (enumerate n f) = enumerate n fun u => g (f u) := by
  simp only [enumerate,← nsmul_eq_mul,map_sum,map_nsmul]

def bin (n p d : ℕ) (I J : Shape → ℕ) (f : Shape → ι → ℚ) :=
  enumerate n fun u => if I u = p ∧ J u = d then f u else 0

def range2 (n : ℕ) (f : ℕ → ℕ → ℚ) :=
  ∑ p ∈ range (n+1), ∑ d ∈ range (n-p+1), f p d

theorem bin_once {n p d : ℕ} (h : p+d ≤ n) (x : ι → ℚ)
    (g : ℕ → ℕ → (ι → ℚ) →ₗ[ℚ] ℚ) :
    range2 n (fun i j => g i j (if p = i ∧ d = j then x else 0)) = g p d x := by
  rw [range2,sum_eq_single_of_mem p (mem_range.mpr (by omega))]
  · rw [sum_eq_single_of_mem d (mem_range.mpr (by omega))]
    · simp
    · intro j _ hj
      simp [Ne.symm hj]
  · intro j _ hj
    simp [Ne.symm hj]

theorem enum_group (n : ℕ) (I J : Shape → ℕ) (f : Shape → ι → ℚ)
    (h : ∀ u, size u = n → I u + J u ≤ n) (g : ℕ → ℕ → (ι → ℚ) →ₗ[ℚ] ℚ) :
    (enumerate n fun u => g (I u) (J u) (f u)) =
      range2 n fun p d => g p d (bin n p d I J f) := by
  simp only [range2,bin,enum_map,enum_sum]
  exact enum_congr n fun u hu => (bin_once (h u hu) _ g).symm

end
end Pair54.Row.Live.ScoredOpening.Collect.Terms

-- 2026-12-18, Kasimir. The first score table uses only
-- depth count, direct arrivals and nearby arrivals.
namespace Pair54.Row.Live.ScoredOpening.Collect.Terms
open Finset
open ShrincsGolfCandidate.CodeW.Paired.Line (PrefixFees)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2600000

def firstWeight (u : Shape) := (factor u : ℚ) * 2^outer u
def leadFees (u : Shape) := firstWeight u • firstFees u
def firstBin (n p d : ℕ) := bin n p d (fun u => u 4) near leadFees

def jointLeft (v : PrefixFees) : PrefixFees →ₗ[ℚ] PairFees where
  toFun u := jointFees u v
  map_add' u w := by ext; simp [jointFees,add_mul]
  map_smul' c u := by ext; simp [jointFees,mul_assoc]

def jointRight (u : PrefixFees) : PrefixFees →ₗ[ℚ] PairFees where
  toFun v := jointFees u v
  map_add' v w := by ext; simp [jointFees,mul_add]
  map_smul' c v := by ext; simp [jointFees,mul_left_comm]

theorem lead_joint (u v : Shape) :
    jointFees (leadFees u) (leadFees v) =
      (firstWeight u * firstWeight v) • openPair u v := by
  ext
  simp only [openPair,jointFees,leadFees,Pi.smul_apply,smul_eq_mul]
  ring

theorem lead_group (n : ℕ) (g : ℕ → ℕ → PrefixFees →ₗ[ℚ] ℚ) :
    (enumerate n fun u => g (u 4) (near u) (leadFees u)) =
      range2 n fun p d => g p d (firstBin n p d) := by
  exact enum_group n (fun u => u 4) near leadFees (fun u hu => by
    rw [size_eq] at hu
    unfold near
    omega) g

theorem front_groups (n m : ℕ) (g : ℕ → ℕ → ℕ → ℕ → PairFees →ₗ[ℚ] ℚ) :
    (enumerate n fun u => enumerate m fun v =>
      (firstWeight u * firstWeight v) *
        g (u 4) (near u) (v 4) (near v) (openPair u v)) =
    range2 m fun r h => range2 n fun p d =>
      g p d r h (jointFees (firstBin n p d) (firstBin m r h)) := by
  have E (u : Shape) :
      (enumerate m fun v =>
        (firstWeight u * firstWeight v) * g (u 4) (near u) (v 4) (near v) (openPair u v)) =
      range2 m fun r h => g (u 4) (near u) r h (jointFees (leadFees u) (firstBin m r h)) := by
    refine Eq.trans ?_ (lead_group m (fun r h =>
      (g (u 4) (near u) r h).comp (jointRight (leadFees u))))
    refine enum_congr _ fun v _ => ?_
    change _ = g _ _ _ _ (jointFees (leadFees u) (leadFees v))
    rw [lead_joint,map_smul,smul_eq_mul]
  simp only [E,range2,← enum_sum]
  refine sum_congr rfl fun r _ => sum_congr rfl fun h _ => ?_
  exact lead_group n fun p d => (g p d r h).comp (jointLeft (firstBin m r h))

end
end Pair54.Row.Live.ScoredOpening.Collect.Terms

-- 2026-12-18, Kasimir. Group the second pair of fees by
-- direct and nearby arrivals with the same occupancy mask.
namespace Pair54.Row.Live.ScoredOpening.Collect.Terms
open Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2600000

def rearFees (U : ℕ) (s t i j l : Bool) (x y z : Shape) :=
  (multiplicity i j l (x+y+z) : ℚ) • nextPair U s t (bits i j l) x y

def rearBin (U : ℕ) (s t : Bool) (X Y Z p d : ℕ) : PairFees :=
  ∑ i : Bool, ∑ j : Bool, ∑ l : Bool,
    enumerate X fun x => enumerate Y fun y => enumerate Z fun z =>
      if (x+y+z) 4 = p ∧ (x+y+z) 0 = d then rearFees U s t i j l x y z else 0

theorem range2_bool (n : ℕ) (f : ℕ → ℕ → Bool → ℚ) :
    (range2 n fun p d => ∑ i, f p d i) = ∑ i, range2 n fun p d => f p d i := by
  unfold range2
  rw [sum_comm (s := (univ : Finset Bool))]
  exact sum_congr rfl fun p _ => sum_comm

theorem rear_groups (U : ℕ) (s t : Bool) (X Y Z : ℕ) (g : ℕ → ℕ → PairFees →ₗ[ℚ] ℚ) :
    (∑ i : Bool, ∑ j : Bool, ∑ l : Bool,
      enumerate X fun x => enumerate Y fun y => enumerate Z fun z =>
        (multiplicity i j l (x+y+z) : ℚ) *
          g ((x+y+z) 4) ((x+y+z) 0) (nextPair U s t (bits i j l) x y)) =
    range2 (X+Y+Z) fun p d => g p d (rearBin U s t X Y Z p d) := by
  let W (p d : ℕ) (i j l : Bool) :=
    enumerate X fun x => enumerate Y fun y => enumerate Z fun z =>
      if (x+y+z) 4 = p ∧ (x+y+z) 0 = d then rearFees U s t i j l x y z else 0
  have E (p d : ℕ) : g p d (rearBin U s t X Y Z p d) =
      ∑ i : Bool, ∑ j : Bool, ∑ l : Bool, g p d (W p d i j l) := by
    simp only [rearBin,W,map_sum]
  simp only [E,range2_bool]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun l _ => ?_
  simp only [range2,W,enum_map,enum_sum]
  refine enum_congr _ fun x hx => enum_congr _ fun y hy => enum_congr _ fun z hz => ?_
  have h : (x+y+z) 4 + (x+y+z) 0 ≤ X+Y+Z := by
    have H : size (x+y+z) = X+Y+Z := by rw [plus_size,plus_size,hx,hy,hz]
    rw [size_eq] at H
    omega
  rw [← smul_eq_mul,← map_smul]
  exact (bin_once h (rearFees U s t i j l x y z) g).symm

end
end Pair54.Row.Live.ScoredOpening.Collect.Terms

-- 2026-12-18, Kasimir. For given first and second counts the
-- remaining cost functional is linear in either paired fee table.
namespace Pair54.Row.Live.ScoredOpening.Collect.Terms
open Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2600000

def area (U k j c p d o : ℕ) (f : Ledger) :=
  ∑ r ∈ range (c+1), ((c.choose r : ℚ)*(popLow U:ℚ)^r*
    ((6*popScale U:ℕ):ℚ)^(c-r)) *
    localFee f p (k+r) (j+d+(c-r)) o

theorem area_add (U k j c p d o : ℕ) (b f : Ledger) :
    area U k j c p d o (b+f) = area U k j c p d o b + area U k j c p d o f := by
  simp only [area,localFee,distributeFee,Pi.add_apply,mul_add,sum_add_distrib]

theorem area_scale (U k j c p d o : ℕ) (b : Ledger) (v : ℚ) :
    area U k j c p d o (v • b) = v * area U k j c p d o b := by
  simp only [area,localFee,distributeFee,Pi.smul_apply,smul_eq_mul,mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun l _ =>
    sum_congr rfl fun r _ => sum_congr rfl fun s _ => ?_
  ring

def areaMap (U k j c p d o : ℕ) : Ledger →ₗ[ℚ] ℚ where
  toFun := area U k j c p d o
  map_add' := area_add U k j c p d o
  map_smul' v b := area_scale U k j c p d o b v

def broadcastLeft (q : ℕ) (g : GridLaw) (a : Fin 80 → ℚ) (d : ℕ) (B : PairFees) :
    PairFees →ₗ[ℚ] Ledger where
  toFun A := broadcast q g a A B d
  map_add' x y := by
    funext p h l r
    simp only [broadcast,Pi.add_apply,← add_div]
    exact congrArg (· / 512^(4 + d))
      (map_add (hedgeLeft a B (rows q g (coordinate p h l r))) x y)
  map_smul' v x := by
    funext p h l r
    simp only [broadcast,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,← mul_div_assoc]
    exact congrArg (· / 512^(4 + d))
      (map_smul (hedgeLeft a B (rows q g (coordinate p h l r))) v x)

def broadcastRight (q : ℕ) (g : GridLaw) (a : Fin 80 → ℚ) (d : ℕ) (A : PairFees) :
    PairFees →ₗ[ℚ] Ledger where
  toFun B := broadcast q g a A B d
  map_add' x y := by
    funext p h l r
    simp only [broadcast,Pi.add_apply,← add_div]
    exact congrArg (· / 512^(4 + d))
      (map_add (hedgeRight a A (rows q g (coordinate p h l r))) x y)
  map_smul' v x := by
    funext p h l r
    simp only [broadcast,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,← mul_div_assoc]
    exact congrArg (· / 512^(4 + d))
      (map_smul (hedgeRight a A (rows q g (coordinate p h l r))) v x)

end
end Pair54.Row.Live.ScoredOpening.Collect.Terms

-- 2026-12-18, Kasimir. A retained shape contributes through
-- four first-column counts and two second-column counts.
namespace Pair54.Row.Live.ScoredOpening.Collect.Terms
open Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2600000
attribute [local instance 10] Classical.propDecidable

def counts (x y X Y z : ℕ) :=
  (0 < x ∧ x ≤ 7) ∧ (0 < y ∧ y ≤ 7) ∧ 0 < X ∧ 0 < Y ∧ X+Y+z ≤ 7

def pointMap (U x y m z X D Y H p d : ℕ) :=
  areaMap U (D+H) (x-X-D+(y-Y-H)) (m-z) p d (X+Y+z-p-d)

def perPair (U q : ℕ) (g : GridLaw) (a : Fin 80 → ℚ) (x y m z X D Y H : ℕ)
    (A : PairFees) (p d : ℕ) : PairFees →ₗ[ℚ] ℚ :=
  (pointMap U x y m z X D Y H p d).comp (broadcastRight q g a (x+y+X+Y) A)

theorem outer_eq (u : Shape) : size u - u 4 - near u = outer u := by
  rw [size_eq,near,outer]
  omega

theorem post_eq (U q : ℕ) (g : GridLaw) (s t : Bool) (a : Fin 80 → ℚ)
    (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1) (i j l : Bool) (u v X Y Z : Shape) (k z : ℕ)
    (hX : size X = u 4) (hY : size Y = v 4) (hZ : size Z = z) :
    portion U q g s t a i j l u v X Y Z k z =
      if counts (size u) (size v) (u 4) (v 4) z then
        (2:ℚ)^(outer u + outer v) * ((multiplicity i j l (X+Y+Z) : ℚ) *
          perPair U q g a (size u) (size v) k z (u 4) (near u) (v 4) (near v)
            (openPair u v) ((X+Y+Z) 4) ((X+Y+Z) 0) (nextPair U s t (bits i j l) X Y))
      else 0 := by
  have E : size (X+Y+Z) = u 4 + v 4 + z := by rw [plus_size,plus_size,hX,hY,hZ]
  have F : u 4 + v 4 + z - (X+Y+Z) 4 - (X+Y+Z) 0 =
      (X+Y+Z) 1 + (X+Y+Z) 2 + (X+Y+Z) 3 := by
    rw [size_eq] at E
    omega
  rw [portion,active,E,hX,hY,← counts]
  split
  next h =>
    have H := h.2.2.2.2
    rw [floorAt_batch U q g s t a ha (bits i j l) u v X Y h.1.2 h.2.1.2 (by omega) (by omega),
      hX,hY,mul_left_comm]
    unfold perPair pointMap
    rw [outer_eq,outer_eq,F]
    rfl
  · rfl

end
end Pair54.Row.Live.ScoredOpening.Collect.Terms

-- 2026-12-18, Kasimir. Contract the three mask bits and
-- the second occupancy enumeration into the shared table.
namespace Pair54.Row.Live.ScoredOpening.Collect.Terms
open Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2600000
attribute [local instance 10] Classical.propDecidable

theorem enum_scale (n : ℕ) (g : Shape → ℚ) (x : ℚ) :
    x * enumerate n g = enumerate n (fun v => x * g v) := by
  simp only [enumerate,mul_sum]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ =>
    sum_congr rfl fun c _ => sum_congr rfl fun d _ => ?_
  ring

def inside (U q : ℕ) (g : GridLaw) (s t : Bool) (a : Fin 80 → ℚ) (u v : Shape) (k z : ℕ) :=
  ∑ i : Bool, ∑ j : Bool, ∑ l : Bool,
    enumerate (u 4) fun X => enumerate (v 4) fun Y => enumerate z fun Z =>
      portion U q g s t a i j l u v X Y Z k z

def compressed (U q : ℕ) (g : GridLaw) (s t : Bool) (a : Fin 80 → ℚ)
    (x y k z X D Y H : ℕ) (A : PairFees) :=
  if counts x y X Y z then
    range2 (X+Y+z) fun p d =>
      perPair U q g a x y k z X D Y H A p d (rearBin U s t X Y z p d)
  else 0

theorem compressed_eq (U q : ℕ) (g : GridLaw) (s t : Bool) (a : Fin 80 → ℚ)
    (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1) (u v : Shape) (k z : ℕ) :
    inside U q g s t a u v k z =
      (2:ℚ)^(outer u + outer v) *
        compressed U q g s t a (size u) (size v) k z (u 4) (near u) (v 4) (near v)
          (openPair u v) := by
  unfold inside compressed
  split
  next h =>
    rw [← rear_groups]
    simp only [mul_sum,enum_scale]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun l _ =>
      enum_congr _ fun X hX => enum_congr _ fun Y hY => enum_congr _ fun Z hZ => ?_
    rw [post_eq _ _ _ _ _ _ ha _ _ _ _ _ _ _ _ _ _ hX hY hZ,if_pos h]
  next h =>
    have E (i j l : Bool) :
        (enumerate (u 4) fun X => enumerate (v 4) fun Y => enumerate z fun Z =>
          portion U q g s t a i j l u v X Y Z k z) =
        (enumerate (u 4) fun _ => enumerate (v 4) fun _ => enumerate z fun _ => (0:ℚ)) := by
      refine enum_congr _ fun X hX => enum_congr _ fun Y hY => enum_congr _ fun Z hZ => ?_
      rw [post_eq _ _ _ _ _ _ ha _ _ _ _ _ _ _ _ _ _ hX hY hZ,if_neg h]
    simp only [E]
    simp only [enumerate,mul_zero,sum_const_zero]

end
end Pair54.Row.Live.ScoredOpening.Collect.Terms

-- 2026-12-18, Kasimir. Apply the first pair of histograms
-- linearly to the cached second pair.
namespace Pair54.Row.Live.ScoredOpening.Collect.Terms
open Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2600000
attribute [local instance 10] Classical.propDecidable

def compression (U q : ℕ) (g : GridLaw) (s t : Bool) (a : Fin 80 → ℚ)
    (x y k z X D Y H : ℕ) : PairFees →ₗ[ℚ] ℚ :=
  if counts x y X Y z then
    ∑ p ∈ range (X+Y+z+1), ∑ d ∈ range (X+Y+z-p+1),
      (pointMap U x y k z X D Y H p d).comp
        (broadcastLeft q g a (x+y+X+Y) (rearBin U s t X Y z p d))
  else 0

theorem compression_eq (U q : ℕ) (g : GridLaw) (s t : Bool) (a : Fin 80 → ℚ)
    (x y k z X D Y H : ℕ) (A : PairFees) :
    compression U q g s t a x y k z X D Y H A = compressed U q g s t a x y k z X D Y H A := by
  unfold compression compressed
  split
  · simp only [LinearMap.sum_apply,range2,LinearMap.comp_apply,perPair]
    rfl
  · rfl

def splitWeight (U k z : ℕ) := (k.choose z : ℚ)*(popScale U : ℚ)^z

def compressionSum (U q : ℕ) (g : GridLaw) (s t : Bool) (a : Fin 80 → ℚ)
    (x y k X D Y H : ℕ) :=
  ∑ z ∈ range (k+1), splitWeight U k z • compression U q g s t a x y k z X D Y H

theorem compression_sum (U q : ℕ) (g : GridLaw) (s t : Bool) (a : Fin 80 → ℚ)
    (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1) (u v : Shape) (k : ℕ) :
    (∑ z ∈ range (k+1), (scalar U u v k z : ℚ) * inside U q g s t a u v k z) =
    (firstWeight u * firstWeight v) *
      compressionSum U q g s t a (size u) (size v) k (u 4) (near u) (v 4) (near v) (openPair u v) := by
  simp only [compressionSum,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,mul_sum]
  refine sum_congr rfl fun z _ => ?_
  rw [compression_eq,compressed_eq _ _ _ _ _ _ ha]
  simp only [firstWeight,scalar,splitWeight,Nat.cast_mul,Nat.cast_pow,pow_add]
  ring

end
end Pair54.Row.Live.ScoredOpening.Collect.Terms

-- 2026-12-18, Kasimir. Only the two cached pair
-- tables and the common suffix remain in a grouped bill.
namespace Pair54.Row.Live.ScoredOpening.Collect.Terms
open Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2600000

theorem section_inside (U q : ℕ) (g : GridLaw) (s t : Bool) (a : Fin 80 → ℚ) (x y : ℕ) :
    sectionFee U q g s t a x y = enumerate x fun u => enumerate y fun v =>
      ∑ z ∈ range (q-x-y+1), (scalar U u v (q-x-y) z : ℚ) * inside U q g s t a u v (q-x-y) z := by
  simp only [sectionFee,enum_sum]
  refine enum_congr _ fun u _ => enum_congr _ fun v _ => ?_
  simp only [sum_comm (s := (univ : Finset Bool)) (t := range (q-x-y+1)),inside,mul_sum]

def grouped (U q : ℕ) (g : GridLaw) (s t : Bool) (a : Fin 80 → ℚ) (x y : ℕ) :=
  range2 y fun Y H => range2 x fun X D =>
    compressionSum U q g s t a x y (q-x-y) X D Y H
      (jointFees (firstBin x X D) (firstBin y Y H))

theorem section_eq (U q : ℕ) (g : GridLaw) (s t : Bool) (a : Fin 80 → ℚ)
    (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1) (x y : ℕ) :
    sectionFee U q g s t a x y = grouped U q g s t a x y := by
  rw [section_inside,grouped,← front_groups]
  refine enum_congr _ fun u hu => enum_congr _ fun v hv => ?_
  rw [compression_sum _ _ _ _ _ _ ha,hu,hv]

def groupedTotal (U q : ℕ) (g : GridLaw) (s t : Bool) (a : Fin 80 → ℚ) :=
  range2 q (fun x y => (weight q x y : ℚ) * grouped U q g s t a x y) / (U*256:ℚ)^q

theorem grouped_eq (U q : ℕ) (g : GridLaw) (s t : Bool) (a : Fin 80 → ℚ)
    (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1) :
    total U q g s t a = groupedTotal U q g s t a := by
  simp only [total,section_eq U q g s t a ha,groupedTotal,range2]

end
end Pair54.Row.Live.ScoredOpening.Collect.Terms
