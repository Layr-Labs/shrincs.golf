import ShrincsGolfCandidate.Match.PairedOpening5
import ShrincsGolfCandidate.Match.PairedGrossInvoice
set_option debug.skipKernelTC true

-- 2026-12-19, Kasimir. Integer rank moments with the four opening coordinates.

namespace Pair54.Row.Live.ScoredOpening.GrossMoment
open ShrincsGolfCandidate.CodeW Finset Collect
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 4096
variable {r : Fin 15}

def raw (U : ℕ) (s : Bool) (k : ℕ) (hr : r.val < 2) (m : Finset ℕ) (n : Shape) : ℤ :=
  Poly.box (edge U s r) 4 fun w =>
    Poly.delta (edge U s r) 4 (fun v => (ranksBelow U s r v : ℤ)^k) w *
      block (edge U s r) m n (fun u d => ownerWeight U s (origin r) (exemplar hr d) u) w

theorem raw_div (U : ℕ) (s : Bool) (k : ℕ) (hr : r.val < 2) (m : Finset ℕ) (n : Shape) :
    price U s (·^k) hr m n = (raw U s k hr m n : ℚ) / 512^(k + size n) := by
  unfold raw price
  rw [← Poly.invert_box,← Poly.invert_div]
  apply congrArg (invert (edge U s r) 4)
  funext v w
  rw [block]
  split
  · simp only [share,(Poly.sizes hr).1,Nat.cast_ofNat,Int.cast_prod,Int.cast_pow,
      Int.cast_natCast,div_pow,prod_div_distrib,Finset.prod_pow_eq_pow_sum,div_mul_div_comm,
      size,pow_add]
  simp only [Int.cast_zero,mul_zero,zero_div]

def num (U : ℕ) (s : Bool) (k : ℕ) (r : Fin 15) (m : Finset ℕ) (n : Shape) : ℤ :=
  let c := Head.cap U s r
  Poly.box c 4 fun w =>
    Poly.delta c 4 (fun v => (Head.readAt U s r v : ℤ)^k) w *
      block c m n (fun u d => Head.pay U s r (restricted c u 4) u d.val) w

theorem num_div (U : ℕ) (s : Bool) (k : ℕ) (hr : r.val < 2) (m : Finset ℕ) (n : Shape) :
    price U s (·^k) hr m n = (num U s k r m n : ℚ) / 512^(k + size n) := by
  rw [raw_div]
  suffices raw U s k hr m n = num U s k r m n by rw [this]
  unfold raw num
  dsimp only
  refine Collect.box_eq _ _ _ (Head.edge_eq U s hr) _ _ ?_
  intro w hw
  have E : restricted (edge U s r) w 4 = restricted (Head.cap U s r) w 4 :=
    filter_congr fun j hj => by rw [Head.edge_eq _ _ hr j (mem_range.mp hj)]
  apply congrArg₂ (· * ·)
  · refine Head.delta_ext _ _ _ _ (Head.edge_eq U s hr) hw _ _ ?_
    intro v hv
    rw [Head.read_rank U s hr v (fun i => (hv _ i.isLt).trans_lt (Head.cap_size U s r i))]
    rfl
  rw [block,block,E]
  refine if_congr Iff.rfl (prod_congr rfl fun d _ => ?_) rfl
  have e : Head.depth (exemplar hr d).val = d.val := by
    change Head.depth (face d) = d.val
    fin_cases d <;> rfl
  rw [Head.owner_eq U s hr _ hw,E,e]

end
end Pair54.Row.Live.ScoredOpening.GrossMoment

-- 2026-12-19, Kasimir. Separate the four signed differences from the powers of rank counts.

namespace Pair54.Row.Live.ScoredOpening.GrossMoment
open ShrincsGolfCandidate.CodeW Finset Collect
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 4096
variable {r : Fin 15}

def diff (U : ℕ) (s : Bool) (k : ℕ) (r : Fin 15) (x y z l : ℕ) :=
  let c := Head.cap U s r
  Head.dn (c 0) x fun i => Head.dn (c 1) y fun j =>
    Head.dn (c 2) z fun t => Head.dn (c 3) l fun u b =>
      if b then Nat.pow (CDF.read (CDF.grid U s r) i j t u) k else 0

theorem diff_delta (U : ℕ) (s : Bool) (k : ℕ) (r : Fin 15) (w : Grid) :
    Head.signed (diff U s k r (w 0) (w 1) (w 2) (w 3)) =
      Poly.delta (Head.cap U s r) 4 (fun v => (Head.readAt U s r v : ℤ)^k) w := by
  simp only [diff,Head.dn_eq]
  simp only [Head.signed,Bool.false_eq_true,if_false,if_true,Nat.cast_zero,sub_zero,
    Nat.pow_eq,Nat.cast_pow]
  rfl

def fee (U : ℕ) (s : Bool) (k : ℕ) (r : Fin 15) (J : Finset ℕ) (n : Shape) (x y z l : ℕ) :=
  let f := diff U s k r x y z l
  if Nat.beq (f true) (f false) then (0 : ℤ)
  else Head.signed f * ↑(prefixPower U s r J n x y z l)

theorem fee_eq (U : ℕ) (s : Bool) (k : ℕ) (r : Fin 15) (J : Finset ℕ) (n : Shape) (w : Grid) :
    fee U s k r J n (w 0) (w 1) (w 2) (w 3) =
      Poly.delta (Head.cap U s r) 4 (fun v => (Head.readAt U s r v : ℤ)^k) w *
        ∏ d, (Head.pay U s r J w d.val:ℤ)^n d := by
  simp only [← diff_delta,← prefix_eq,fee,Head.signed,Nat.beq_eq]
  split
  next h => rw [h,sub_self,zero_mul]
  · rfl

def part (U : ℕ) (s : Bool) (k : ℕ) (r : Fin 15) (J : Finset ℕ) (n : Shape) :=
  let c := Head.cap U s r
  Head.axis J c 3 fun l => Head.axis J c 2 fun z =>
    Head.axis J c 1 fun y => Head.axis J c 0 fun x => fee U s k r J n x y z l

theorem part_eq (U : ℕ) (s : Bool) (k : ℕ) (r : Fin 15) (J : Finset ℕ) (n : Shape) :
    part U s k r J n =
      Poly.face (Head.cap U s r) J 4 fun w =>
        Poly.delta (Head.cap U s r) 4 (fun v => (Head.readAt U s r v : ℤ)^k) w *
        ∏ d, (Head.pay U s r J w d.val:ℤ)^n d := by
  simp only [part,Head.axis_eq,← fee_eq,Poly.face]
  rfl

end
end Pair54.Row.Live.ScoredOpening.GrossMoment

-- 2026-12-19, Kasimir. Exclude faces forced to zero by occupied coordinates.

namespace Pair54.Row.Live.ScoredOpening.GrossMoment
open ShrincsGolfCandidate.CodeW Finset Collect
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 4096
variable {r : Fin 15}

theorem num_parts (U : ℕ) (s : Bool) (k : ℕ) (r : Fin 15) (m : Finset ℕ) (n : Shape) :
    num U s k r m n = ∑ J ∈ (range 4).powerset,
      part U s k r J n * (if Disjoint J m then 1 else 0) := by
  unfold num
  dsimp only
  simp only [part_eq,Poly.face_eq]
  rw [Poly.box_sum_mul]
  apply congrArg (Poly.box _ _)
  funext w
  let c := Head.cap U s r
  have P : restricted c w 4 ∈ (range 4).powerset := mem_powerset.mpr (filter_subset _ _)
  rw [sum_eq_single_of_mem _ P]
  · have e : ∀ j < 4, (j ∈ restricted c w 4 ↔ w j < c j) :=
      fun j hj => by simp [restricted,hj]
    rw [if_pos e,block]
    split <;> simp [c]
  intro J hJ e
  have h : ¬ ∀ j < 4, (j ∈ J ↔ w j < c j) := by
    intro H
    apply e
    ext j
    by_cases hj : j < 4
    · simp [restricted,hj,H j hj]
    have : j ∉ J := fun m => hj (mem_range.mp (mem_powerset.mp hJ m))
    simp [restricted,hj,this]
  rw [if_neg h,zero_mul]

theorem part_empty (U : ℕ) (s : Bool) (k : ℕ) (r : Fin 15) (J : Finset ℕ) (n : Shape)
    (h : feasible J n ≠ true) :
    part U s k r J n = 0 := by
  have H : ∃ d : Fin 5, d.val ∈ J ∧ n d ≠ 0 := by
    by_contra e
    apply h
    rw [feasible,List.all_eq_true]
    intro d _
    split
    next hd => rw [Nat.beq_eq]; exact Classical.byContradiction fun hn => e ⟨d,hd,hn⟩
    · rfl
  obtain ⟨d,hd,hn⟩ := H
  have he (w : Grid) : ∏ i : Fin 5, (Head.pay U s r J w i.val : ℤ)^n i = 0 :=
    prod_eq_zero (mem_univ d) (by simp [Head.pay,hd,zero_pow hn])
  rw [part_eq,Poly.face_eq]
  simp only [he,mul_zero,ite_self]
  simp only [Poly.box,sum_const_zero]

def amount (U : ℕ) (s : Bool) (k : ℕ) (r : Fin 15) (m : Finset ℕ) (n : Shape) :=
  Head.subs (fun J => if Disjoint J m then
    if feasible J n then part U s k r J n else 0 else 0) (List.range 4) ∅

theorem amount_eq (U : ℕ) (s : Bool) (k : ℕ) (r : Fin 15) (m : Finset ℕ) (n : Shape) :
    amount U s k r m n = num U s k r m n := by
  rw [amount,Head.subs_eq _ _ List.nodup_range,List.toFinset_range,num_parts]
  refine sum_congr rfl fun J _ => ?_
  rw [union_empty]
  split
  · rw [mul_one]
    split
    · rfl
    next h => exact (part_empty U s k r J n h).symm
  · rw [mul_zero]

end
end Pair54.Row.Live.ScoredOpening.GrossMoment

-- 2026-12-19, Kasimir. Compute one 64-position coefficient block per face and rank power.

namespace Pair54.Row.Live.ScoredOpening.GrossMoment
open ShrincsGolfCandidate.CodeW Finset Collect
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 4096
variable {r : Fin 15}

def changeAt (U : ℕ) (s : Bool) (k : ℕ) (r : Fin 15) (w : Grid) :=
  Poly.delta (Head.cap U s r) 4 (fun v => (Head.readAt U s r v : ℤ)^k) w

def coeff (U : ℕ) (s : Bool) (k : ℕ) (r : Fin 15) (J : Finset ℕ) (i j : ℕ) :=
  Poly.face (Head.cap U s r) J 4 fun w =>
    changeAt U s k r w * ((pairX U s r J w:ℤ)^i * (Head.pay U s r J w 4:ℤ)^j)

theorem part_formula (U : ℕ) (s : Bool) (k : ℕ) (hr : r.val < 2)
    (J : Finset ℕ) (n : Shape) (hj : 4 ∉ J) (hf : feasible J n = true) :
    part U s k r J n =
      512 ^ n 0 * coeff U s k r J (n 1 + n 2) (n 3 + n 4) := by
  rw [part_eq,coeff,face_factor]
  refine face_ext _ _ _ _ _ fun w hw => ?_
  rw [pair_formula hw hf hj hr,mul_left_comm _ ((512:ℤ)^n 0)]
  rfl

theorem coeff_tensor (U : ℕ) (s : Bool) (k : ℕ) (r : Fin 15) (J : Finset ℕ) (K : ℕ) :
    tensor K (coeff U s k r J) =
      Poly.face (Head.cap U s r) J 4 (fun w => changeAt U s k r w *
        (tower K (pairX U s r J w) (Head.pay U s r J w 4):ℤ)) := by
  simp only [tower_eq,tensor,coeff,face_word]

def entry (U : ℕ) (s : Bool) (k : ℕ) (r : Fin 15) (J : Finset ℕ) (x y z l : ℕ) :=
  let f := diff U s k r x y z l
  let w := Head.quad x y z l
  if Nat.beq (f true) (f false) then (0 : ℤ)
  else Head.signed f * ↑(tower (Nat.pow 2 192) (pairX U s r J w) (Head.pay U s r J w 4))

def store (U : ℕ) (s : Bool) (k : ℕ) (r : Fin 15) (J : Finset ℕ) :=
  let c := Head.cap U s r
  Head.axis J c 3 fun l => Head.axis J c 2 fun z =>
    Head.axis J c 1 fun y => Head.axis J c 0 fun x => entry U s k r J x y z l

theorem entry_eq (U : ℕ) (s : Bool) (k : ℕ) (r : Fin 15) (J : Finset ℕ) (w : Grid) :
    entry U s k r J (w 0) (w 1) (w 2) (w 3) =
      changeAt U s k r w * (tower (2^192) (pairX U s r J w) (Head.pay U s r J w 4):ℤ) := by
  simp only [changeAt,← diff_delta,entry,Head.signed,Nat.beq_eq]
  split
  next h => rw [h,sub_self,zero_mul]
  · rfl

theorem store_eq (U : ℕ) (s : Bool) (k : ℕ) (r : Fin 15) (J : Finset ℕ) :
    store U s k r J = tensor (2^192) (coeff U s k r J) := by
  have E := coeff_tensor U s k r J (2^192)
  rw [Nat.cast_pow,Nat.cast_ofNat] at E
  rw [E]
  simp only [store,Head.axis_eq,← entry_eq,Poly.face]
  rfl

end
end Pair54.Row.Live.ScoredOpening.GrossMoment

-- 2026-12-19, Kasimir. Bound every signed moment before decoding coefficients.

namespace Pair54.Row.Live.ScoredOpening.GrossMoment
open ShrincsGolfCandidate.CodeW Finset Collect
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 4096
variable {r : Fin 15}

variable {U k : ℕ} {s : Bool} {J : Finset ℕ} {w : Grid}

theorem change_cap (hk : k ≤ 2) (hr : r.val < 2)
    (hw : OnFace (Head.cap U s r) J 4 w) :
    |changeAt U s k r w| ≤ 2^22 := by
  let c := Head.cap U s r
  let f (u : Grid) := (ranksBelow U s r u : ℤ)^k
  have E : changeAt U s k r w = Poly.delta c 4 f w := by
    refine Head.delta_ext c c w 4 (fun _ _ => rfl) (fun i hi => (hw i hi).1) _ _ ?_
    intro u hu
    rw [bounded_read hr hu]
  rw [E]
  have F (n : ℕ) (g : Grid → ℤ) (m : ℤ) (H : ∀ u, |g u| ≤ m) :
      |Poly.delta c n g w| ≤ 2^n*m := by
    induction n generalizing g m with
    | zero => simpa [Poly.delta] using H 0
    | succ n ih =>
      rw [Poly.delta,pow_succ,mul_assoc]
      apply ih
      intro u
      split
      · exact (H _).trans (by have := (abs_nonneg _).trans (H u); omega)
      rw [two_mul]
      exact (abs_sub _ _).trans (add_le_add (H _) (H _))
  refine (F 4 f (512^2) ?_).trans (by decide)
  intro u
  have h : ranksBelow U s r u ≤ 512 := (card_le_univ _).trans (Poly.sizes hr).1.le
  unfold f
  rw [abs_of_nonneg (by positivity)]
  exact (pow_le_pow_left₀ (by positivity) (show (ranksBelow U s r u:ℤ) ≤ 512 by
    exact_mod_cast h) k).trans (pow_le_pow_right₀ (by decide) hk)

theorem coeff_limit (U : ℕ) (s : Bool) (hk : k ≤ 2) (hr : r.val < 2)
    (J : Finset ℕ) (i : ℕ) (hi : i < 8) (j : ℕ) (hj : j < 8) :
    |coeff U s k r J i j| ≤ 2^162 := by
  unfold coeff
  refine le_trans (face_cap hr _ (by positivity : 0 ≤ (2:ℤ)^22*(512^7*512^7))
    (J:=J) (U:=U) (s:=s) ?_) (by decide +kernel)
  intro w hw
  have B : pairX U s r J w ≤ 512 := by
    unfold pairX
    split <;> exact bounded_pay hr hw _
  rw [abs_mul,abs_of_nonneg (by positivity : (0:ℤ) ≤
    (pairX U s r J w:ℤ)^i * (Head.pay U s r J w 4:ℤ)^j)]
  have H (a n : ℕ) (ha : a ≤ 512) (hn : n < 8) : (a:ℤ)^n ≤ 512^7 :=
    le_trans (pow_le_pow_left₀ (by positivity) (show (a:ℤ) ≤ 512 by exact_mod_cast ha) n)
      (pow_le_pow_right₀ (by decide) (by omega))
  exact mul_le_mul (change_cap hk hr hw)
    (mul_le_mul (H _ _ B hi) (H _ _ (bounded_pay hr hw 4) hj) (by positivity) (by positivity))
    (by positivity) (by positivity)

end
end Pair54.Row.Live.ScoredOpening.GrossMoment

-- 2026-12-19, Kasimir. Recover exact rank moments from the short coefficient blocks.

namespace Pair54.Row.Live.ScoredOpening.GrossMoment
open ShrincsGolfCandidate.CodeW Finset Collect
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 4096
variable {r : Fin 15}

variable {k : ℕ}

def get (a : ℤ) (x y : ℕ) := unpack2 (2^192) (2^162) a x y

theorem get_eq (U : ℕ) (s : Bool) (hk : k ≤ 2) (hr : r.val < 2)
    (J : Finset ℕ) {i j : ℕ} (hi : i < 8) (hj : j < 8) :
    get (store U s k r J) i j = coeff U s k r J i j := by
  rw [get,store_eq]
  exact unpack2_eq (by positivity) (by decide +kernel) _ (coeff_limit U s hk hr J) hi hj

def lookup (V : Finset ℕ → ℤ) (m : Finset ℕ) (n : Shape) :=
  Head.subs (fun J => if Disjoint J m then if feasible J n then
    (512:ℤ)^n 0 * get (V J) (Nat.add (n 1) (n 2)) (Nat.add (n 3) (n 4))
    else 0 else 0) (List.range 4) ∅

theorem lookup_eq (U : ℕ) (s : Bool) (hk : k ≤ 2) (hr : r.val < 2)
    (m : Finset ℕ) (n : Shape) (hn : size n ≤ 7) :
    lookup (store U s k r) m n = amount U s k r m n := by
  rw [lookup,amount,Head.subs_eq _ _ List.nodup_range,
    Head.subs_eq _ _ List.nodup_range,List.toFinset_range]
  rw [Terms.size_eq] at hn
  refine sum_congr rfl fun J hJ => ?_
  have hj : 4 ∉ J := fun h => (Nat.lt_irrefl 4) (mem_range.mp (mem_powerset.mp hJ h))
  simp only [union_empty,Nat.add_eq]
  split
  · split
    next hf =>
      rw [part_formula U s k hr J n hj hf,get_eq U s hk hr J (by omega) (by omega)]
    · rfl
  · rfl

theorem lookup_div (U : ℕ) (s : Bool) (hk : k ≤ 2) (hr : r.val < 2)
    (m : Finset ℕ) (n : Shape) (hn : size n ≤ 7) :
    price U s (·^k) hr m n = (lookup (store U s k r) m n : ℚ) / 512^(k + size n) := by
  rw [num_div,lookup_eq U s hk hr _ _ hn,amount_eq]

end
end Pair54.Row.Live.ScoredOpening.GrossMoment

-- 2026-12-19, Kasimir. Allow arbitrary positive values at a hit while retaining disjoint negative dependence.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 500000
attribute [local instance 10] Classical.propDecidable

namespace Opening
variable {A : Type} [Fintype A] [Nonempty A] {q : ℕ}

theorem disjoint_mean (P Q : A → Prop) (h : ∀ s, P s → ¬Q s)
    (f g : A → ℚ) (hf : ∀ s t, (P s → s = t) → f s ≤ f t)
    (hg : ∀ s t, (Q s → s = t) → g s ≤ g t) :
    umean A (fun v => f v * g v) ≤ umean A f * umean A g := by
  refine opposite_mean f g fun s t => ?_
  by_cases hs : P s
  · have H : g s ≤ g t := hg s t fun qs => (h s hs qs).elim
    by_cases ht : P t
    · have E : g t ≤ g s := hg t s fun qt => (h t ht qt).elim
      simp only [le_antisymm H E,sub_self,mul_zero,le_refl]
    exact mul_nonpos_of_nonneg_of_nonpos
      (sub_nonneg.mpr (hf t s (fun ht' => (ht ht').elim))) (sub_nonpos.mpr H)
  by_cases ht : P t
  · have H : g t ≤ g s := hg t s fun qt => (h t ht qt).elim
    exact mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (hf s t (fun hs' => (hs hs').elim))) (sub_nonneg.mpr H)
  have he : f s = f t := le_antisymm (hf s t (fun p => (hs p).elim))
    (hf t s (fun p => (ht p).elim))
  simp [he]

def grows (P : A → Prop) (f : (Fin q → A) → ℚ) :=
  ∀ s t, (∀ i, P (s i) → s i = t i) → f s ≤ f t

omit [Fintype A] [Nonempty A] in
theorem grows_tail {P : A → Prop} {f : (Fin (q+1) → A) → ℚ} (hf : grows P f) (x : A) :
    grows P (fun z => f (push x z)) := by
  intro s t h
  refine hf _ _ fun i => ?_
  cases i using Fin.cases

  · exact fun _ => rfl
  · rename_i i
    simpa only [push,Fin.cons_succ] using h i

omit [Nonempty A] in
theorem grows_head {P : A → Prop} {f : (Fin (q+1) → A) → ℚ} (hf : grows P f)
    (x y : A) (h : P x → x = y) :
    umean (Fin q → A) (fun z => f (push x z)) ≤ umean (Fin q → A) (fun z => f (push y z)) := by
  refine umean_mono fun z => hf _ _ fun i => ?_
  cases i using Fin.cases
  · exact h
  · simp [push]

theorem negative (P Q : A → Prop) (h : ∀ s, P s → ¬Q s) :
    ∀ q (f g : (Fin q → A) → ℚ), grows P f → grows Q g →
      umean (Fin q → A) (fun v => f v * g v) ≤
        umean (Fin q → A) f * umean (Fin q → A) g
  | 0, f, g, _, _ => by
    have H (F : (Fin 0 → A) → ℚ) : umean (Fin 0 → A) F = F Fin.elim0 := by
      refine Eq.trans ?_ (umean_const (Fin 0 → A) _)
      exact umean_congr fun v => congrArg F (funext fun i => Fin.elim0 i)
    simp only [H, le_refl]
  | n+1, f, g, hf, hg => by
    let e := Fin.consEquiv (fun _ : Fin (n+1) => A)
    rw [← umean_equiv e, ← umean_equiv e f, ← umean_equiv e g,
      umean_prod, umean_prod, umean_prod]
    refine le_trans (umean_mono fun x => ?_) (disjoint_mean P Q h _ _
      (grows_head hf) (grows_head hg))
    exact negative P Q h n _ _ (grows_tail hf x) (grows_tail hg x)

end Opening

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Write both wide openings using a common choice of leaves and visitor ranks.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 490000
attribute [local instance 10] Classical.propDecidable

namespace Opening
variable {q U : ℕ}

abbrev Spot := Branches 4
abbrev Plan (q : ℕ) := Fin q → Spot
abbrev Pool (q : ℕ) := Fin q → Fin 512
abbrev Row (q : ℕ) := Fin q → Paired.Start

def stage (r : Bool) : ℕ := cond r 1 0
def width (r : Bool) : ℕ := cond r 8 4

def useAt (r : Bool) (U : ℕ) (s : Bool) : Field q 4 (Fin 512) :=
  cond r (leaf U s) (face U s)

def charge (r : Bool) (U : ℕ) (s t : Bool) : Charge q :=
  cond r (walk U s t 6 Paired.start) (leaves U s t)

def prior (r : Bool) (U : ℕ) (s t : Bool) : Charge q :=
  cond r (leaves U s t) (heads U s t)

def grant (r : Bool) (U : ℕ) (s t : Bool) (a b : Marks q) (same : Prop) (y : Spot) :=
  atTwo (stage r) (useAt r U s) (useAt r U t) (charge r U s t) a b same 0 y

theorem prior_eq (r : Bool) (U : ℕ) (s t : Bool) (a b : Marks q) (same : Prop) :
    prior r U s t a b same = ∑ y, grant r U s t a b same y := by
  cases r
  · rw [prior,cond_false,heads_turn,face,face,turn_zero]
    rfl
  rw [prior,cond_true,leaves_turn,leaf,leaf,turn_zero]
  rfl

def whereOn (v : Row q) : Plan q := fun i => (v i).1
def tokens (v : Row q) : Pool q := fun i => (v i).2

def ticket (r : Bool) (U : ℕ) (s : Bool) (a : Marks q) (x : Spot) (v : Row q) :=
  useAt r U s a x (whereOn v) (tokens v)

def next (r : Bool) (a : Marks q) (x : Spot) (v : Row q) :=
  hop (stage r) a x (whereOn v)

def combine (q : ℕ) : Plan q × Pool q ≃ Row q :=
  (Equiv.arrowProdEquivProdArrow (Fin q) (fun _ => Spot) (fun _ => Fin 512)).symm

theorem grant_eq (r : Bool) (U : ℕ) (s t : Bool) (a b : Marks q) (same : Prop) (y : Spot) :
    grant r U s t a b same y =
    umean (Row q) fun v =>
      ticket r U s a 0 v * ticket r U t b y v *
        charge r U s t (next r a 0 v) (next r b y v) (same ∧ y = 0) := by
  rw [grant,atTwo]
  conv_rhs => rw [← umean_equiv (combine q),umean_prod]
  refine umean_congr fun w => ?_
  rw [joint,← umean_mul_right]
  rfl

theorem ticket_nn (r : Bool) (U : ℕ) (s : Bool) (a : Marks q) (x : Spot) (v : Row q) :
    0 ≤ ticket r U s a x v := by
  cases r
  · rw [ticket,useAt,cond_false,← face_eq]
    exact (Live.portion_bounds _ _ _ _).1
  rw [ticket,useAt,cond_true,← leaf_eq]
  exact (Live.portion_bounds _ _ _ _).1

end Opening

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Restrict each wide opening rank to its own active visitor set.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 580000
attribute [local instance 10] Classical.propDecidable

namespace Opening
variable {q U : ℕ}

theorem uses_pay {A : Type} [Fintype A] (T : A → WordFn)
    (V : Fin q → Fin 512 → WordFn) (a : Marks q) (x : Spot) :
    uses (active a) (fun v => pay 4 T V a x (whereOn v) (tokens v)) := by
  intro v w h
  refine mass_congr fun p => ?_
  have E (i : Fin q) (hi : a i ≤ 1) : whereOn v i = whereOn w i :=
    congrArg Prod.fst (h i hi)
  have D (i : Fin q) (hi : a i = 0) : tokens v i = tokens w i :=
    congrArg Prod.snd (h i (by unfold active; omega))
  have A (n : ℕ) :
      (∃ i, a i ≤ 1 ∧ (whereOn v i).val = n) ↔
      (∃ i, a i ≤ 1 ∧ (whereOn w i).val = n) :=
    exists_congr fun i => and_congr_right fun hi => by rw [E i hi]
  refine and_congr (or_congr Iff.rfl (A _)) (forall_congr' fun j =>
    forall_congr' fun _ => or_congr (exists_congr fun i => and_congr_right fun hi => ?_)
      (forall_congr' fun n => forall_congr' fun _ => forall_congr' fun _ =>
        forall_congr' fun _ => A n))
  simp only [E i (by omega),D i hi]

theorem ticket_uses (r : Bool) (U : ℕ) (s : Bool) (a : Marks q) (x : Spot) :
    uses (active a) (ticket r U s a x) := by
  unfold ticket useAt
  cases r
  · rw [cond_false,face]
    exact uses_pay _ _ _ _
  rw [cond_true,leaf]
  exact uses_pay _ _ _ _

def translate (y : Spot) (q : ℕ) : Equiv.Perm (Row q) :=
  Equiv.arrowCongr (Equiv.refl _) (Equiv.prodCongr (slide y) (Equiv.refl _))

theorem ticket_move (r : Bool) (U : ℕ) (s : Bool) (a : Marks q) (y : Spot) (v : Row q) :
    ticket r U s a y (translate y q v) = ticket r U s a 0 v := by
  have E : whereOn (translate y q v) = crowd (slide y) (whereOn v) := rfl
  have H : tokens (translate y q v) = tokens v := rfl
  rw [ticket,ticket,E,H]
  have Hpay {A : Type} [Fintype A] (T : A → WordFn) (V : Fin q → Fin 512 → WordFn) :
      pay 4 T V a y (crowd (slide y) (whereOn v)) (tokens v) =
      pay 4 T V a 0 (whereOn v) (tokens v) := by
    simpa only [slide_origin] using pay_same (slide_iso 0 y)
      a 0 (whereOn v) (tokens v) T V
  cases r <;> simp only [useAt,cond_true,cond_false,face,leaf] <;> exact Hpay _ _

end Opening

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Separate current active hits, residual matches and lower residue labels.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 620000
attribute [local instance 10] Classical.propDecidable

namespace Opening
variable {q : ℕ}

def hits (P : Fin q → Prop) (x : Spot) (v : Row q) :=
  total fun i => P i ∧ (v i).1 = x

def near (r : Bool) (x z : Spot) := z.val % width r = x.val % width r

def lowHits (r : Bool) (P : Fin q → Prop) (x : Spot) (v : Row q) :=
  total fun i => P i ∧ near r x (v i).1

def side (r : Bool) (P : Fin q → Prop) (x : Spot) (v : Row q) :=
  total fun i => P i ∧ near r x (v i).1 ∧ (v i).1 ≠ x

def outside (a : Marks q) (i : Fin q) := a i = 3

theorem side_plus (r : Bool) (P : Fin q → Prop) (x : Spot) (v : Row q) :
    hits P x v + side r P x v = lowHits r P x v := by
  unfold hits side
  rw [← total_split _ _ (by exact fun _ h g => g.2.2 h.2)]
  refine total_congr fun i => ?_
  by_cases h : (v i).1 = x <;> simp [h,near]

theorem width_ok (r : Bool) : ml (stage r + 1) = width r := by
  cases r <;> rfl

theorem hit0 (r : Bool) (x : Spot) (v : Row q) (a : Marks q) :
    Live.population (next r a x v) 0 = hits (active a) x v := by
  rw [population_of]
  exact total_congr fun i => Weighted.first_hit (stage r) (a i) x (v i).1

theorem hit1 (r : Bool) (x : Spot) (v : Row q) (a : Marks q) :
    Live.population (next r a x v) 1 = hits (low a) x v := by
  rw [population_of]
  refine total_congr fun i => ?_
  change nt (stage r) (a i) x.val (v i).1.val = 1 ↔ _
  by_cases e : (v i).1 = x
  · rw [e]
    simp only [nt,if_true,and_true,low]
    exact (by decide : ∀ i : Fin 4, (![0,0,1,2] : Fin 4 → Fin 4) i = 1 ↔ i = 2) _
  rw [nt,if_neg (mt Fin.ext e)]
  simp only [e,and_false]
  split <;> decide

theorem hit2 (r : Bool) (x : Spot) (v : Row q) (a : Marks q) :
    Live.population (next r a x v) 2 = side r (active a) x v +
      (side r (low a) x v + lowHits r (outside a) x v) := by
  rw [population_of]
  unfold side lowHits
  rw [← total_split (fun i => low a i ∧ near r x (v i).1 ∧ (v i).1 ≠ x)
      (fun i => outside a i ∧ near r x (v i).1)
      (fun i h g => by have A := h.1; have B := g.1; unfold low at A; unfold outside at B; omega)]
  rw [← total_split _ _ (by intro i h g; unfold active at h; unfold low outside at g; omega)]
  refine total_congr fun i => ?_
  change nt (stage r) (a i) x.val (v i).1.val = 2 ↔ _
  rw [nt,width_ok]
  by_cases e : (v i).1 = x
  · rw [e]
    simp only [if_true,ne_eq,not_true_eq_false,and_false,false_or,near,and_true,outside]
    exact (by decide : ∀ i : Fin 4, (![0,0,1,2] : Fin 4 → Fin 4) i = 2 ↔ i = 3) _
  rw [if_neg (mt Fin.ext e)]
  simp only [near,ne_eq,e,not_false_eq_true,and_true,active,low,outside]
  split <;> omega

end Opening

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Reuse the two-dimensional active occupancy law at either wide opening.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 660000
attribute [local instance 10] Classical.propDecidable

namespace Opening
open Live (population Batch portion bundle children origin rankLaw_eq child_shape)
open Live.High.Local (prob)
variable {q U k : ℕ} {s : Bool} {j : Fin 15}

theorem ranked (hj : j.val < 14) (a : Marks q) (f : ℕ → ℕ → ℚ) :
    let n := population a 0 + population a 1
    (umean (Batch j q) fun v =>
      (portion U s j a (bundle (origin j) v))^k *
        f (children a (origin j) v 0) (children a (origin j) v 2)) =
      ∑ i ∈ range (n+1), ∑ t ∈ range (n+1-i),
        prob U s j (population a 0) (population a 1) k i t * f i t := by
  dsimp only
  simp only [prob,← rankLaw_eq U s hj a,← umean_mul_right,← umean_sum]
  refine umean_congr fun v => ?_
  let p := children a (origin j) v
  have E := (child_shape a (origin j) v 0).1
  simp only [Live.cells,mem_product,mem_sigma,Live.key] at E
  rw [sum_eq_single_of_mem (p 0) E.1.1]
  · rw [sum_eq_single_of_mem (p 2) E.1.2]
    · simp [Live.High.Local.mass,p]
    intro t _ ht
    exact mul_eq_zero_of_left (if_neg fun z => ht z.2.symm) _
  intro i _ hi
  exact sum_eq_zero fun t _ => mul_eq_zero_of_left (if_neg fun z => hi z.1.symm) _

def turnNo (r : Bool) : Fin 15 := cond r 1 0
def inner (a : Marks q) (v : Row q) := hits (active a) 0 v
def extra (r : Bool) (a : Marks q) (v : Row q) := side r (active a) 0 v

def sumRank (U : ℕ) (s r : Bool) (k a b : ℕ) (g : ℕ → ℕ → ℚ) :=
  ∑ i ∈ range (a+b+1), ∑ t ∈ range (a+b+1-i),
    prob U s (turnNo r) a b k i t * g i t

def activeTotal (r : Bool) (a : Marks q) (v : Row q) (k : Fin 4) :=
  total fun i => active a i ∧ next r a 0 v i = k

theorem inner_eq (r : Bool) (a : Marks q) (v : Row q) :
    activeTotal r a v 0 = inner a v := by
  refine total_congr fun i => ?_
  refine and_congr_right fun h => ?_
  exact (Weighted.first_hit (stage r) (a i) 0 (v i).1).trans (and_iff_right h)

theorem extra_eq (r : Bool) (a : Marks q) (v : Row q) :
    activeTotal r a v 2 = extra r a v := by
  refine total_congr fun i => ?_
  refine and_congr_right fun h => ?_
  change nt (stage r) (a i) 0 (v i).1.val = 2 ↔ near r 0 (v i).1 ∧ (v i).1 ≠ 0
  rw [nt,width_ok]
  by_cases e : (v i).1 = 0
  · rw [e]
    simp only [Fin.val_zero,if_true,ne_eq,not_true_eq_false,and_false,iff_false]
    exact (by decide : ∀ i : Fin 4, i ≤ 1 → (![0,0,1,2] : Fin 4 → Fin 4) i ≠ 2) _ h
  rw [if_neg (show (v i).1.val ≠ 0 from fun eq => e (Fin.ext eq))]
  simp only [near,ne_eq,e,not_false_eq_true,and_true,Fin.val_zero]
  split <;> simp_all

end Opening

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Evaluate a passive opening choice by the existing two-layer transfer.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 670000
attribute [local instance 10] Classical.propDecidable

namespace Opening
open Live (population popAt background layer Branch transfer branchStep)
variable {q : ℕ} {j : Fin 15}

def buffer (r : Bool) (C D : Fin q → Prop) (x : Spot) (f : ℕ → ℕ → ℚ) (v : Row q) :=
  f (hits C x v) (side r C x v + lowHits r D x v)

def route (j : Fin 15) (c d : ℕ) (f : ℕ → ℕ → ℚ) :=
  (transfer j 3)^[d] ((transfer j 2)^[c] (fun p => f (p 1) (p 2))) 0

def gathered (r : Bool) (c d : ℕ) (f : ℕ → ℕ → ℚ) := route (turnNo r) c d f

theorem peel (hj : j.val < 14) (x : Branch j) (a : Marks q) (f : ℕ → ℕ → ℚ) :
    (umean (Fin q → Branch j) fun v =>
      let p := popAt (layer a 3 ∪ layer a 2) (branchStep x a v)
      f (p 1) (p 2)) =
    route j (population a 2) (population a 3) f := by
  let g : Live.Pop → ℚ := fun p => f (p 1) (p 2)
  have D : Disjoint (layer a 3) (layer a 2) := by
    refine disjoint_left.mpr fun i hi hu => ?_
    have A := (mem_filter.mp hi).2
    have B := (mem_filter.mp hu).2
    omega
  have E := Live.peel_layer x a 2 (layer a 3) D (fun _ => g) (fun _ _ _ _ => rfl)
  have H := Live.peel_layer x a 3 ∅ (by simp)
    (fun _ => (Live.background x 2)^[population a 2] g) (fun _ _ _ _ => rfl)
  rw [empty_union] at H
  have Z (v : Fin q → Branch j) : popAt ∅ (branchStep x a v) = 0 := by
    funext w
    simp [popAt]

  let _ : NeZero (if j.val < 14 then 2 ^ roundL j.val else 1) :=
    ⟨by split <;> positivity⟩
  refine E.trans (H.trans ?_)
  simp only [Z,Live.background_transfer hj x 2 (.inl rfl),
    Live.background_transfer hj x 3 (.inr rfl)]
  exact umean_const _ _

def classes (C D : Fin q → Prop) : Marks q := fun i =>
  if C i then 2 else if D i then 3 else 0

theorem classes_low {C D : Fin q → Prop} :
    low (classes C D) = C := by
  funext i
  simp only [low,classes]
  split_ifs <;> simp_all

theorem classes_out {C D : Fin q → Prop} (d : ∀ i, C i → ¬D i) :
    outside (classes C D) = D := by
  funext i
  simp only [outside,classes]
  by_cases e : C i
  · simp [e,d i e]
  split_ifs <;> simp_all

end Opening

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Read the two residual hit coordinates from a filtered population.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 580000
attribute [local instance 10] Classical.propDecidable

namespace Opening
open Live (population popAt background layer Branch transfer branchStep)
variable {q : ℕ}

def loose (r : Bool) (x : Spot) (v : Row q) (a : Marks q) (k : Fin 4) :=
  total fun i => (a i = 3 ∨ a i = 2) ∧ next r a x v i = k

theorem loose1 (r : Bool) (x : Spot) (v : Row q) (a : Marks q) :
    loose r x v a 1 = hits (low a) x v := by
  refine total_congr fun i => ?_
  change (a i = 3 ∨ a i = 2) ∧ nt (stage r) (a i) x.val (v i).1.val = 1 ↔ _
  by_cases e : (v i).1 = x
  · rw [e]
    simp only [nt,if_true,and_true,low]
    exact (by decide : ∀ i : Fin 4,
      (i = 3 ∨ i = 2) ∧ (![0,0,1,2] : Fin 4 → Fin 4) i = 1 ↔ i = 2) _
  rw [nt,if_neg (mt Fin.ext e)]
  simp only [e,and_false]
  split <;> simp

theorem loose2 (r : Bool) (x : Spot) (v : Row q) (a : Marks q) :
    loose r x v a 2 = side r (low a) x v + lowHits r (outside a) x v := by
  unfold side lowHits
  rw [← total_split _ _ (by intro i h g; unfold low at h; unfold outside at g; omega)]
  refine total_congr fun i => ?_
  change (a i = 3 ∨ a i = 2) ∧ nt (stage r) (a i) x.val (v i).1.val = 2 ↔ _
  rw [nt,width_ok]
  by_cases e : (v i).1 = x
  · rw [e]
    simp only [if_true,ne_eq,not_true_eq_false,and_false,false_or,near,and_true,outside]
    exact (by decide : ∀ i : Fin 4,
      (i = 3 ∨ i = 2) ∧ (![0,0,1,2] : Fin 4 → Fin 4) i = 2 ↔ i = 3) _
  rw [if_neg (mt Fin.ext e)]
  simp only [near,ne_eq,e,not_false_eq_true,and_true,low,outside]
  split <;> omega

def strip (a : Marks q) := layer a 3 ∪ layer a 2

theorem loose_card (r : Bool) (x : Spot) (v : Row q) (a : Marks q) (k : Fin 4) :
    loose r x v a k = popAt (strip a) (next r a x v) k := by
  unfold loose total popAt
  apply congrArg Finset.card
  ext i
  simp [strip,layer]

theorem buffer_as (r : Bool) (a : Marks q) (x : Spot) (f : ℕ → ℕ → ℚ) (v : Row q) :
    buffer r (low a) (outside a) x f v =
      let p := popAt (strip a) (next r a x v)
      f (p 1) (p 2) := by
  simp only [buffer,← loose_card,loose1,loose2]

end Opening

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Collapse residual labels to one shared two-coordinate average.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 590000
attribute [local instance 10] Classical.propDecidable

namespace Opening
open Live (population popAt background layer Branch transfer branchStep)
variable {q : ℕ}

theorem peeled (r : Bool) (x : Spot) (a : Marks q) (f : ℕ → ℕ → ℚ) :
    umean (Row q) (buffer r (low a) (outside a) x f) =
      gathered r (population a 2) (population a 3) f := by
  rw [← umean_equiv (combine q),umean_prod]
  simp only [buffer_as]
  let g (v : Plan q) :=
    let p := popAt (strip a) (hop (stage r) a x v)
    f (p 1) (p 2)
  change (umean (Plan q) fun v => umean (Pool q) fun _ => g v) = _
  rw [show (fun v => umean (Pool q) fun _ => g v) = g from funext fun _ => umean_const _ _]
  cases r
  · rw [gathered,turnNo,cond_false]
    exact peel (j := 0) (by decide) x a f
  rw [gathered,turnNo,cond_true]
  exact peel (j := 1) (by decide) x a f

theorem buffer_mean {C D : Fin q → Prop} (d : ∀ i, C i → ¬D i)
    (r : Bool) (x : Spot) (f : ℕ → ℕ → ℚ) :
    umean (Row q) (buffer r C D x f) = gathered r (total C) (total D) f := by
  have E := peeled r x (classes C D) f
  have A : population (classes C D) 2 = total C := by
    rw [population_of]
    exact congrArg total (classes_low (C := C) (D := D))
  have B : population (classes C D) 3 = total D := by
    rw [population_of]
    exact congrArg total (classes_out d)
  simpa only [A,B,classes_low,classes_out d] using E

end Opening

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Read single-rank conditional moments at the two opening stages.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
attribute [local instance 10] Classical.propDecidable

namespace Opening
open Live (population Batch portion children origin bundle)
variable {q k U : ℕ} {s : Bool}

def slots (q : ℕ) : Row q ≃ Batch 0 q where
  toFun v i := ((v i).1,0,(v i).2)
  invFun v i := ((v i).1,(v i).2.2)
  left_inv _ := rfl
  right_inv v := funext fun i => Prod.ext rfl (Prod.ext (Subsingleton.elim (0 : Fin 1) (v i).2.1) rfl)

theorem active_rank (r : Bool) (a : Marks q) (f : ℕ → ℕ → ℚ) :
    (umean (Row q) fun v =>
      (ticket r U s a 0 v)^k * f (inner a v) (extra r a v)) =
    sumRank U s r k (population a 0) (population a 1) f := by
  have E (v : Row q) : inner a v = activeTotal r a v 0 := (inner_eq r a v).symm
  have H (v : Row q) : extra r a v = activeTotal r a v 2 := (extra_eq r a v).symm
  simp only [E,H,sumRank]
  cases r
  · rw [turnNo,cond_false,← ranked (j := (0 : Fin 15)) (by decide)]
    conv_rhs => rw [← umean_equiv (show Row q ≃ Batch 0 q from slots q)]
    refine umean_congr fun (v : Row q) => ?_
    have A (i) : activeTotal false a v i = children a (origin 0) (slots q v) i := by
      simp only [activeTotal,total,children,Live.popAt,Live.group,filter_filter]
      apply congrArg Finset.card
      ext l
      simp only [mem_filter]
      rfl
    rw [A,A,ticket,useAt,cond_false,← face_eq]
    rfl
  rw [turnNo,cond_true,← ranked (j := (1 : Fin 15)) (by decide)]
  conv_rhs => rw [← umean_equiv (show Row q ≃ Batch 1 q from slots q)]
  refine umean_congr fun (v : Row q) => ?_
  have A (i) : activeTotal true a v i = children a (origin 1) (slots q v) i := by
    simp only [activeTotal,total,children,Live.popAt,Live.group,filter_filter]
    apply congrArg Finset.card
    ext l
    simp only [mem_filter]
    rfl
  rw [A,A,ticket,useAt,cond_true,← leaf_eq]
  rfl

end Opening

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Factor the residual mean at disjoint residues, and bound a shared residue by the two second moments.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 635000
attribute [local instance 10] Classical.propDecidable

namespace Opening
open Live (population)
variable {q : ℕ}

abbrev Rate := ℕ → ℕ → ℕ → ℚ
abbrev Area := ℕ → ℕ → ℚ

def read (g : Rate) (a : Marks q) :=
  g (population a 0) (population a 1) (population a 2)

def positive (g : Rate) := ∀ i j k, 0 ≤ g i j k

def increasing (f : Area) := ∀ x y i j, x ≤ i → y ≤ j → f x y ≤ f i j
def monotone (g : Rate) := ∀ i, increasing (g i)

def shift (g : Rate) (a b : ℕ) : Area := fun i j => g a i (b+j)

def sweep (r : Bool) (g : Rate) (c d : ℕ) : Area :=
  fun i j => gathered r c d (shift g i j)

theorem buffer_grows (r : Bool) (C D : Fin q → Prop) (x : Spot)
    {f : Area} (hf : increasing f) :
    grows (fun u : Paired.Start => near r x u.1) (buffer r C D x f) := by
  intro v w h
  refine hf _ _ _ _ (total_mono ?_) (Nat.add_le_add (total_mono ?_) (total_mono ?_))
  · intro i e
    have H := h i (by simp only [e.2,near])
    rw [← H]
    exact e
  · intro i e
    rw [← h i e.2.1]
    exact e
  intro i e
  rw [← h i e.2]
  exact e

theorem near_absent {r : Bool} {x y : Spot} (e : ¬near r x y) (z : Spot) :
    near r x z → ¬near r y z :=
  fun h k => e (k.symm.trans h)

theorem apart {r : Bool} {x y : Spot} (e : ¬near r x y)
    {A B C D : Fin q → Prop} (d : ∀ i, A i → ¬B i) (h : ∀ i, C i → ¬D i)
    {f g : Area} (hf : increasing f) (hg : increasing g) :
    (umean (Row q) fun v => buffer r A B x f v * buffer r C D y g v) ≤
      gathered r (total A) (total B) f * gathered r (total C) (total D) g := by
  rw [← buffer_mean d r x,← buffer_mean h r y]
  exact negative _ _ (fun z => near_absent e z.1) _ _ _
    (buffer_grows r A B x hf) (buffer_grows r C D y hg)

theorem beside {r : Bool} {x y : Spot}
    {A B C D : Fin q → Prop} (d : ∀ i, A i → ¬B i) (h : ∀ i, C i → ¬D i)
    {f g : Area} {a b : ℚ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hf : gathered r (total A) (total B) (fun i j => f i j ^ 2) ≤ a^2)
    (hg : gathered r (total C) (total D) (fun i j => g i j ^ 2) ≤ b^2) :
    (umean (Row q) fun v => buffer r A B x f v * buffer r C D y g v) ≤ a*b := by
  rw [← buffer_mean d r x] at hf
  rw [← buffer_mean h r y] at hg
  rw [show (fun i j => f i j ^ 2) = (fun i j => f i j * f i j) from
    funext fun _ => funext fun _ => sq _] at hf
  rw [show (fun i j => g i j ^ 2) = (fun i j => g i j * g i j) from
    funext fun _ => funext fun _ => sq _] at hg
  apply le_of_sq_le_sq _ (mul_nonneg ha hb)
  rw [mul_pow]
  exact (mean_cs _ _).trans (mul_le_mul hf hg (umean_nonneg fun _ => mul_self_nonneg _) (sq_nonneg _))

end Opening

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Expose each opening price as an active pair of counts against the remaining population.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 570000
attribute [local instance 10] Classical.propDecidable

namespace Opening
open Live (population)
variable {q : ℕ} {a b : Marks q}

def chord (r : Bool) (x : Spot) (g : Rate) (a : Marks q) (v w : Row q) :=
  buffer r (low a) (outside a) x
    (shift g (hits (active a) x v) (side r (active a) x v)) w

theorem disjoint (a : Marks q) : ∀ i, low a i → ¬outside a i := by
  intro i
  unfold low outside
  omega

theorem common {d : Fin 4} (h : relation d a b) (p : d ≤ 1) :
    active a = active b ∧ low a = low b ∧ outside a = outside b := by
  refine ⟨?_,?_,?_⟩ <;> (funext i; apply propext; specialize h i; unfold aligned at h)
  · unfold active; omega
  · unfold low; omega
  unfold outside; omega

theorem pick_hits (P Q : Fin q → Prop) (x : Spot) (v w : Row q)
    (h : ∀ i, P i → Q i) :
    hits P x (chooseAt Q v w) = hits P x v :=
  total_congr fun i => and_congr_right fun hi => by rw [chooseAt,if_pos (h i hi)]

theorem pick_side (r : Bool) (P Q : Fin q → Prop) (x : Spot) (v w : Row q)
    (h : ∀ i, P i → Q i) :
    side r P x (chooseAt Q v w) = side r P x v :=
  total_congr fun i => and_congr_right fun hi => by rw [chooseAt,if_pos (h i hi)]

theorem read_chord (r : Bool) (x : Spot) (g : Rate) (a : Marks q) (v w : Row q) :
    read g (next r a x (chooseAt (active a) v w)) = chord r x g a v w := by
  let Q := chooseAt (active a) v w
  have E (i) (h : low a i) : Q i = w i := if_neg (by unfold low at h; unfold active; omega)
  have F (i) (h : outside a i) : Q i = w i :=
    if_neg (by unfold outside at h; unfold active; omega)

  have A : hits (low a) x Q = hits (low a) x w :=
    total_congr fun i => and_congr_right fun hi => by rw [E i hi]
  have B : side r (low a) x Q = side r (low a) x w :=
    total_congr fun i => and_congr_right fun hi => by rw [E i hi]
  have C : lowHits r (outside a) x Q = lowHits r (outside a) x w :=
    total_congr fun i => and_congr_right fun hi => by rw [F i hi]
  rw [read,hit0,hit1,hit2,pick_hits _ _ _ _ _ (fun _ => id),
    pick_side _ _ _ _ _ _ (fun _ => id),A,B,C]
  rfl

theorem pick_ticket (r : Bool) (x : Spot) (U : ℕ) (s : Bool) (a : Marks q) (v w : Row q) :
    ticket r U s a x (chooseAt (active a) v w) = ticket r U s a x v :=
  ticket_uses _ _ _ _ _ _ _ fun _ hi => if_pos hi

theorem minor_hit (r : Bool) (x : Spot) (a : Marks q) (v : Row q) :
    hits (active a) x v + side r (active a) x v ≤ population a 0 + population a 1 := by
  rw [side_plus,← active_size]
  exact total_mono fun _ h => h.1

end Opening

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Control a common active group after conditioning on its leaves.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 860000
attribute [local instance 10] Classical.propDecidable

namespace Opening
open Live (population)
variable {q U : ℕ} {a b : Marks q} {r s t : Bool}

def weighted (r : Bool) (x : Spot) (f : Area) (U : ℕ) (s : Bool)
    (a : Marks q) (v : Row q) :=
  ticket r U s a x v * f (hits (active a) x v) (side r (active a) x v)

def cross (r : Bool) (x : Spot) (f g : Area) (U : ℕ) (s t : Bool)
    (a b : Marks q) :=
  umean (Row q) fun v => weighted r 0 f U s a v * weighted r x g U t b v

def toward (r : Bool) (x : Spot) := ((x.val % width r) = 0)

def meets (r : Bool) (x : Spot) : Fin 4 := if toward r x then 2 else 3

theorem after {d : Fin 4} (h : relation d a b) {y : Spot} (p : y ≠ 0)
    (r : Bool) (v : Row q) :
    relation (meets r y) (next r a 0 v) (next r b y v) := by
  have E : nt (stage r) d 0 y.val = meets r y := by
    rw [nt,if_neg (show y.val ≠ 0 from fun e => p (Fin.ext e)),width_ok,Nat.zero_mod]
    by_cases H : y.val % width r = 0 <;> simp [H,meets,toward]
  rw [← E]
  exact later h _ _ _ _

def separate (r : Bool) (U : ℕ) (s t : Bool) (q : ℕ) (d : Fin 4) (f g : Rate) :=
  ∀ a b : Marks q, relation d a b → charge r U s t a b False ≤ read f a * read g b

theorem common_mean {d : Fin 4} (h : relation d a b) (p : d ≤ 1) {y : Spot} (e : y ≠ 0)
    {f g : Rate} (H : separate r U s t q (meets r y) f g)
    {F G : Area}
    (cap : ∀ v, (umean (Row q) fun w => chord r 0 f a v w * chord r y g b v w) ≤
      F (hits (active a) 0 v) (side r (active a) 0 v) *
      G (hits (active b) y v) (side r (active b) y v)) (same : Prop) :
    grant r U s t a b same y ≤ cross r y F G U s t a b := by

  rw [grant_eq,mix (active a),cross]
  refine umean_mono fun v => ?_
  have N := mul_nonneg (ticket_nn r U s a 0 v) (ticket_nn r U t b y v)
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left (cap v) N).trans_eq ?_)
  · rw [← umean_mul_left]
    refine umean_mono fun w => ?_
    have hb := (common h p).1
    have B : ticket r U t b y (chooseAt (active a) v w) = ticket r U t b y v := by
      rw [hb,pick_ticket]
    rw [pick_ticket,B,show (same ∧ y = 0) = False from by simp [e]]
    refine mul_le_mul_of_nonneg_left ((H _ _ (after h e r _)).trans_eq ?_) N
    rw [read_chord,hb,read_chord]
  exact mul_mul_mul_comm _ _ _ _

def mean (r : Bool) (g : Rate) (a : Marks q) :=
  sweep r g (population a 2) (population a 3)

theorem shift_mono {f : Rate} (h : monotone f) (i j : ℕ) :
    increasing (shift f i j) :=
  fun _ _ _ _ p e => h _ _ _ _ _ p (Nat.add_le_add_left e _)

theorem common_far {d : Fin 4} (h : relation d a b) (p : d ≤ 1) {y : Spot} (e : ¬toward r y)
    {f g : Rate} (H : separate r U s t q 3 f g) (hf : monotone f) (hg : monotone g)
    (same : Prop) :
    grant r U s t a b same y ≤ cross r y (mean r f a) (mean r g b) U s t a b := by
  have E : y ≠ 0 := by intro H; apply e; simp [toward,H]
  refine common_mean (r := r) (s := s) (t := t) (f := f) (g := g)
    h p E (by rw [meets,if_neg e]; exact H) ?_ same
  intro v

  have L : ¬near r 0 y := by simpa only [near,toward,Fin.val_zero,Nat.zero_mod] using e
  simp only [mean,sweep,population_of]
  exact apart L (disjoint a) (disjoint b) (shift_mono hf _ _) (shift_mono hg _ _)

def controls (r : Bool) (g : Rate) (a : Marks q) (f : Area) :=
  ∀ i j, i+j ≤ population a 0 + population a 1 →
    0 ≤ f i j ∧ gathered r (population a 2) (population a 3)
      (fun x y => shift g i j x y ^ 2) ≤ (f i j)^2

theorem common_near {d : Fin 4} (h : relation d a b) (p : d ≤ 1) {y : Spot}
    (e : y ≠ 0) (l : toward r y)
    {f g : Rate} (H : separate r U s t q 2 f g)
    {F G : Area} (hf : controls r f a F) (hg : controls r g b G) (same : Prop) :
    grant r U s t a b same y ≤ cross r y F G U s t a b := by
  refine common_mean (r := r) (s := s) (t := t) (f := f) (g := g)
    h p e (by rw [meets,if_pos l]; exact H) ?_ same
  intro v
  obtain ⟨A,B⟩ := hf _ _ (minor_hit r 0 a v)
  obtain ⟨C,D⟩ := hg _ _ (minor_hit r y b v)
  rw [population_of,population_of] at B D
  exact beside (disjoint a) (disjoint b) A C B D

end Opening

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Sum local quadratic bounds with reciprocal hit weights.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 560000
attribute [local instance 10] Classical.propDecidable

namespace Opening

theorem pair_contrib {a b u v x y : ℚ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hx : x^2 ≤ a*b) (hy : y^2 ≤ u*v) :
    (x+y)^2 ≤ (a+u)*(b+v) := by
  have E : 2*(x*y) ≤ a*v+u*b := by
    refine le_of_sq_le_sq ?_ (add_nonneg (mul_nonneg ha hv) (mul_nonneg hu hb))
    have L := mul_le_mul hx hy (sq_nonneg _) (mul_nonneg ha hb)
    linarith only [L,sq_nonneg (a*v-u*b)]
  linarith only [hx,hy,E]

variable {I : Type}

theorem sum_squares (S : Finset I) (f g h : I → ℚ)
    (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i) (e : ∀ i ∈ S, h i ^ 2 ≤ f i * g i) :
    (∑ i ∈ S, h i)^2 ≤ (∑ i ∈ S, f i)*(∑ i ∈ S, g i) := by
  let _ : DecidableEq I := Classical.typeDecidableEq I
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [sum_insert hi,sum_insert hi,sum_insert hi]
    exact pair_contrib (hf i) (hg i) (sum_nonneg fun j _ => hf j)
      (sum_nonneg fun j _ => hg j) (e i (mem_insert_self _ _))
      (ih fun j hj => e j (mem_insert_of_mem hj))

theorem mean_squares [Fintype I] (f g h : I → ℚ)
    (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i) (e : ∀ i, h i ^ 2 ≤ f i * g i) :
    (umean I h)^2 ≤ umean I f * umean I g := by
  rw [umean,umean,umean,div_pow,div_mul_div_comm,← sq (Fintype.card I : ℚ)]
  exact div_le_div_of_nonneg_right (sum_squares _ _ _ _ hf hg fun i _ => e i)
    (sq_nonneg _)

def weight (i : ℕ) := (1024*(i:ℚ)+1)

theorem weight_pos (i) : 0 < weight i := by unfold weight; positivity

theorem weighted_product (x y : ℚ) (i j : ℕ) :
    (x*y)^2 ≤ (x^2*weight j/weight i) * (y^2*weight i/weight j) := by
  have H := (weight_pos i).ne'
  have K := (weight_pos j).ne'
  exact le_of_eq (by field_simp)

theorem ratio_nonneg (x : ℚ) (i j : ℕ) : 0 ≤ x^2*weight j/weight i :=
  div_nonneg (mul_nonneg (sq_nonneg _) (weight_pos _).le) (weight_pos _).le

end Opening

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Exchange the target leaves while preserving the lower-residue geometry.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 590000
attribute [local instance 10] Classical.propDecidable

namespace Opening
variable {q : ℕ}

theorem near_decided (r : Bool) (x y z : Spot) :
    near r (slide y x) (slide y z) ↔ near r x z := by
  revert r x y z
  unfold near
  decide +kernel

theorem swap_hits (P : Fin q → Prop) (x y : Spot) (v : Row q) :
    hits P (slide y x) (translate y q v) = hits P x v := by
  refine total_congr fun i => and_congr Iff.rfl ?_
  exact (slide y).apply_eq_iff_eq

theorem swap_side (r : Bool) (P : Fin q → Prop) (x y : Spot) (v : Row q) :
    side r P (slide y x) (translate y q v) = side r P x v := by
  refine total_congr fun i => and_congr Iff.rfl ?_
  exact and_congr (near_decided r x y (v i).1) (not_congr (slide y).apply_eq_iff_eq)

theorem swap_zero (y : Spot) : slide y y = 0 := by
  apply Fin.ext
  exact Nat.xor_self _

theorem hits_self (P : Fin q → Prop) (y : Spot) (v : Row q) :
    hits P y (translate y q v) = hits P 0 v := by
  simpa only [slide_origin] using swap_hits P 0 y v

theorem hits_opposite (P : Fin q → Prop) (y : Spot) (v : Row q) :
    hits P 0 (translate y q v) = hits P y v := by
  simpa only [swap_zero] using swap_hits P y y v

theorem side_self (r : Bool) (P : Fin q → Prop) (y : Spot) (v : Row q) :
    side r P y (translate y q v) = side r P 0 v := by
  simpa only [slide_origin] using swap_side r P 0 y v

theorem weighted_swap (r : Bool) (y : Spot) (f : Area) (U : ℕ) (s : Bool)
    (a : Marks q) (v : Row q) :
    weighted r y f U s a (translate y q v) = weighted r 0 f U s a v := by
  rw [weighted,ticket_move,hits_self,side_self]
  rfl

end Opening

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Count all exact hits in each of the two lower-residue classes.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 570000
attribute [local instance 10] Classical.propDecidable

namespace Opening
variable {q : ℕ}

def zone (r l : Bool) : Finset Spot :=
  univ.filter fun y => if l then y ≠ 0 ∧ toward r y else ¬toward r y

theorem zone_member (r l : Bool) (x : Spot) :
    x ∈ zone r l ↔ if l then x ≠ 0 ∧ toward r x else ¬toward r x := by
  simp [zone]

theorem zone_low (r : Bool) (x : Spot) :
    x ∈ zone r true ↔ near r 0 x ∧ x ≠ 0 := by
  simp [zone_member,near,toward,and_comm]

theorem zone_high (r : Bool) (x : Spot) :
    x ∈ zone r false ↔ ¬near r 0 x := by
  simp [zone_member,near,toward]

theorem hits_total (S : Finset Spot) (P : Fin q → Prop) (v : Row q) :
    (∑ y ∈ S, hits P y v) = total fun i => P i ∧ (v i).1 ∈ S := by
  simp only [hits,total,card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  by_cases H : P i <;> simp [H]

theorem hits_zone (r l : Bool) (P : Fin q → Prop) (v : Row q) :
    (∑ y ∈ zone r l, hits P y v) =
      if l then side r P 0 v else total P - hits P 0 v - side r P 0 v := by
  rw [hits_total]
  cases l
  · rw [if_neg Bool.false_ne_true,Nat.sub_sub,side_plus]
    have E : total P =
        (total fun i => P i ∧ (v i).1 ∈ zone r false) + lowHits r P 0 v := by
      unfold lowHits
      rw [← total_split _ _ (by intro i h g; exact (zone_high _ _).mp h.2 g.2)]
      refine total_congr fun i => ?_
      rw [zone_high]
      tauto
    rw [E,Nat.add_sub_cancel]
  rw [if_pos rfl]
  exact total_congr fun _ => and_congr Iff.rfl (zone_low _ _)

def joined (r l : Bool) (n i j : ℕ) :=
  1024*((if l then j else n-i-j : ℕ) : ℚ) + (zone r l).card

theorem hits_weight (r l : Bool) (P : Fin q → Prop) (v : Row q) :
    (∑ y ∈ zone r l, weight (hits P y v)) =
      joined r l (total P) (hits P 0 v) (side r P 0 v) := by
  simp only [weight,sum_add_distrib,← mul_sum,← Nat.cast_sum,sum_const,nsmul_eq_mul,mul_one,
    hits_zone,joined]

end Opening

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Count-weighted quadratic bounds for arbitrary active populations.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 610000
attribute [local instance 10] Classical.propDecidable

namespace Opening
open Live (population)
variable {q U : ℕ} {a b : Marks q} {r s t : Bool}

def chargeAt (r : Bool) (x y : Spot) (f : Area) (U : ℕ) (s : Bool)
    (a : Marks q) (v : Row q) :=
  weighted r x f U s a v ^ 2 * weight (hits (active a) y v) / weight (hits (active a) x v)

def square (r : Bool) (y : Spot) (f : Area) (U : ℕ) (s : Bool) (a : Marks q) :=
  umean (Row q) (chargeAt r 0 y f U s a)

theorem square_nn (r : Bool) (y : Spot) (f : Area) (U : ℕ) (s : Bool) (a : Marks q) :
    0 ≤ square r y f U s a := umean_nonneg fun _ => ratio_nonneg _ _ _

theorem cross_sq (H : active a = active b) (y : Spot) (f g : Area) :
    cross r y f g U s t a b ^ 2 ≤ square r y f U s a * square r y g U t b := by
  have E : square r y g U t b = umean (Row q) (chargeAt r y 0 g U t b) := by
    conv_rhs => rw [← umean_equiv (translate y q)]
    simp only [square,chargeAt,weighted_swap,hits_opposite,hits_self]
    rfl
  rw [E]
  refine mean_squares _ _ _ (fun _ => ratio_nonneg _ _ _) (fun _ => ratio_nonneg _ _ _) ?_
  intro v
  simp only [chargeAt,H]
  exact weighted_product _ _ _ _

def height (r l : Bool) (U : ℕ) (s : Bool) (a b : ℕ) (f : Area) :=
  sumRank U s r 2 a b fun i j => f i j^2 * joined r l (a+b) i j / weight i

theorem height_eq (r l : Bool) (U : ℕ) (s : Bool) (a : Marks q) (f : Area) :
    (∑ y ∈ zone r l, square r y f U s a) =
      height r l U s (population a 0) (population a 1) f := by
  rw [height,← active_rank]
  simp only [square,← umean_sum]
  refine umean_congr fun v => ?_
  simp only [chargeAt,weighted,← sum_div,← mul_sum,hits_weight,active_size,inner,extra]
  ring

theorem cross_height (H : active a = active b) (l : Bool) (f g : Area) :
    (∑ y ∈ zone r l, cross r y f g U s t a b)^2 ≤
      height r l U s (population a 0) (population a 1) f *
      height r l U t (population b 0) (population b 1) g := by
  rw [← height_eq,← height_eq]
  exact sum_squares _ _ _ _ (fun _ => square_nn _ _ _ _ _ _)
    (fun _ => square_nn _ _ _ _ _ _) (fun y _ => cross_sq H y f g)

end Opening

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. The second wide stage has only one different leaf with the same lower residue.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 560000
attribute [local instance 10] Classical.propDecidable

namespace Opening
open Live (population)
variable {q : ℕ}

theorem only_low : zone true true = {8} := by
  ext x
  rw [zone_member,if_pos rfl,mem_singleton]
  revert x
  change ∀ x : Fin 16, x ≠ 0 ∧ x.val % 8 = 0 ↔ x = 8
  decide +kernel

theorem side_zero (P : Fin q → Prop) (v : Row q) :
    side true P 0 v = hits P 8 v := by
  refine total_congr fun i => and_congr_right fun _ => ?_
  simp only [near,width,cond_true,Fin.val_zero]
  omega

theorem side_eight (P : Fin q → Prop) (v : Row q) :
    side true P 8 v = hits P 0 v := by
  refine total_congr fun i => and_congr_right fun _ => ?_
  change (v i).1.val % 8 = 8%8 ∧ (v i).1 ≠ 8 ↔ _
  omega

def here (a : Marks q) (i j : ℕ) (v : Row q) :=
  inner a v = i ∧ extra true a v = j

theorem here_swap (a : Marks q) (i j : ℕ) (v : Row q) :
    here a i j (translate 8 q v) ↔ here a j i v := by
  simp only [here,inner,extra,side_zero,hits_self,hits_opposite,and_comm]

def unitCost (U : ℕ) (s : Bool) (a : Marks q) (i j : ℕ) (v : Row q) :=
  if here a i j v then ticket true U s a 0 v ^ 2 else 0

def single (U : ℕ) (s : Bool) (a b i j : ℕ) := Live.High.Local.prob U s 1 a b 2 i j

theorem unit_mean (U : ℕ) (s : Bool) (a : Marks q) (i j : ℕ)
    (h : i+j ≤ population a 0 + population a 1) :
    umean (Row q) (unitCost U s a i j) =
      single U s (population a 0) (population a 1) i j := by

  let f : Area := fun x y => if x = i ∧ y = j then 1 else 0
  refine Eq.trans ?_ ((active_rank (k := 2) (U := U) (s := s) true a f).trans ?_)
  · refine umean_congr fun v => ?_
    by_cases e : inner a v = i ∧ extra true a v = j <;> simp [unitCost,here,f,e]
  rw [sumRank,sum_eq_single_of_mem i (mem_range.mpr (by omega))]
  · rw [sum_eq_single_of_mem j (mem_range.mpr (by omega))]
    · simp [f,single,turnNo]
    intro t _ ht
    simp [f,ht]
  intro t _ ht
  simp [f,ht]

end Opening

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Condition the shared-residue price on the two exact hit counts.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 730000
attribute [local instance 10] Classical.propDecidable

namespace Opening
open Live (population)
variable {q U : ℕ} {a b : Marks q} {s t : Bool}

def jointly (U : ℕ) (s t : Bool) (a b : Marks q) (i j : ℕ) :=
  umean (Row q) fun v =>
    if here a i j v then ticket true U s a 0 v * ticket true U t b 8 v else 0

theorem unit_nn (U : ℕ) (s : Bool) (a : Marks q) (i j : ℕ) (v : Row q) :
    0 ≤ unitCost U s a i j v := by
  unfold unitCost
  split
  · exact sq_nonneg _
  exact le_rfl

theorem jointly_sq (p : active a = active b) (i j : ℕ)
    (h : i+j ≤ population a 0 + population a 1) :
    jointly U s t a b i j ^ 2 ≤
      single U s (population a 0) (population a 1) i j *
      single U t (population b 0) (population b 1) j i := by
  have B : j+i ≤ population b 0 + population b 1 := by
    rw [add_comm,← active_size,← p,active_size]
    exact h
  let g (v : Row q) := if here a i j v then ticket true U t b 8 v ^ 2 else 0
  have E : umean (Row q) g = umean (Row q) (unitCost U t b j i) := by
    rw [← umean_equiv (translate 8 q)]
    refine umean_congr fun v => ?_
    have J : here a i j (translate 8 q v) ↔ here b j i v :=
      (here_swap _ _ _ _).trans (by simp only [here,inner,extra,p])
    unfold g unitCost
    rw [ticket_move]
    exact if_congr J rfl rfl
  rw [← unit_mean _ _ _ _ _ h,← unit_mean _ _ _ _ _ B,← E]
  refine mean_squares _ _ _ (unit_nn _ _ _ _ _) ?_ ?_
  · intro v
    unfold g
    split <;> first | exact sq_nonneg _ | exact le_rfl
  intro v
  by_cases H : here a i j v <;> simp [H,unitCost,g,mul_pow]

def triangle (n : ℕ) (f : Area) :=
  ∑ i ∈ range (n+1), ∑ j ∈ range (n+1-i), f i j

theorem at_eight (p : active a = active b) (f g : Area) :
    cross true 8 f g U s t a b =
      triangle (population a 0 + population a 1) fun i j =>
        jointly U s t a b i j * (f i j * g j i) := by
  simp only [cross,triangle,jointly,← umean_mul_right,← umean_sum]
  refine umean_congr fun v => ?_
  have h : inner a v + extra true a v ≤ population a 0 + population a 1 :=
    minor_hit true 0 a v
  rw [sum_eq_single_of_mem (inner a v) (mem_range.mpr (by omega))]
  · rw [sum_eq_single_of_mem (extra true a v) (mem_range.mpr (by omega))]
    · rw [if_pos (show here a (inner a v) (extra true a v) v from ⟨rfl,rfl⟩)]
      simp only [inner,extra,weighted,p,side_zero,side_eight]
      ring
    intro j _ hj
    rw [if_neg (fun e => hj e.2.symm),zero_mul]
  intro i _ hi
  refine sum_eq_zero fun j _ => ?_
  rw [if_neg (fun e => hi e.1.symm),zero_mul]

end Opening

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Aggregate the same-group terms and isolate the equal-leaf continuation.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 650000
attribute [local instance 10] Classical.propDecidable

namespace Opening
open Live (population)
variable {q U : ℕ} {a b : Marks q} {r s t : Bool}

def covered (U : ℕ) (s t : Bool) (a b : Marks q) (f g : Area) (h : Area) :=
  ∀ i j, i+j ≤ population a 0 + population a 1 →
    0 ≤ h i j ∧
    (single U s (population a 0) (population a 1) i j *
      single U t (population b 0) (population b 1) j i) *
        (f i j * g j i)^2 ≤ h i j ^ 2

theorem cover_eight (p : active a = active b) {f g h : Area}
    (H : covered U s t a b f g h) :
    cross true 8 f g U s t a b ≤ triangle (population a 0 + population a 1) h := by
  rw [at_eight p]
  exact sum_le_sum fun i hi => sum_le_sum fun j hj => by
    have e : i+j ≤ population a 0 + population a 1 := by
      have := mem_range.mp hi
      have := mem_range.mp hj
      omega
    obtain ⟨A,B⟩ := H i j e
    apply le_of_sq_le_sq _ A
    rw [mul_pow]
    exact (mul_le_mul_of_nonneg_right (jointly_sq p i j e) (sq_nonneg _)).trans B

theorem zone_split (r : Bool) (f : Spot → ℚ) :
    ∑ y, f y = f 0 + ((∑ y ∈ zone r true, f y) + ∑ y ∈ zone r false, f y) := by
  have E : zone r true ∪ zone r false = univ.erase 0 := by
    ext x
    simp only [mem_union,mem_erase,mem_univ,and_true,zone_low,zone_high]
    by_cases h : x = 0
    · simp [h,near]
    tauto
  have D : Disjoint (zone r true) (zone r false) :=
    disjoint_left.mpr fun x h g => (zone_high _ _).mp g ((zone_low _ _).mp h).1
  rw [← sum_union D,E,add_sum_erase _ _ (mem_univ (0 : Spot))]

theorem common_total {d : Fin 4} (h : relation d a b) (p : d ≤ 1) (same : Prop)
    {f g v w : Rate} {F G : Area}
    (H : separate r U s t q 3 f g) (hf : monotone f) (hg : monotone g)
    (K : separate r U s t q 2 v w) (hv : controls r v a F) (hw : controls r w b G) :
    prior r U s t a b same ≤ grant r U s t a b same 0 +
      ((∑ y ∈ zone r true, cross r y F G U s t a b) +
        ∑ y ∈ zone r false, cross r y (mean r f a) (mean r g b) U s t a b) := by
  rw [prior_eq,zone_split r]
  refine add_le_add le_rfl ?_
  apply add_le_add
  · refine sum_le_sum fun y hy => ?_
    have e := (zone_member r true y).mp hy
    rw [if_pos rfl] at e
    exact common_near h p e.1 e.2 K hv hw same
  refine sum_le_sum fun y hy => ?_
  have e : ¬toward r y := by simpa only [zone_member,if_neg Bool.false_ne_true] using hy
  exact common_far h p e H hf hg same

end Opening

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Count both target neighborhoods and the direct and active depth profiles.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
open Mean Pair54.Row Finset
open Live (population Pop)
open Live.ScoredOpening (Shape shape depth)
open Live.ScoredOpening.Collect (Series Frame Leaf unitAt point applyPrice apply_point point_add size)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 850000
set_option exponentiation.threshold 4096
attribute [local instance 10] Classical.propDecidable
variable {q U : ℕ} {a b : Marks q} {r s t : Bool}

def quad (r : Bool) (y x : Spot) : Pop :=
  ![if x = 0 then 1 else 0,
    if x.val % width r = 0 ∧ x ≠ 0 then 1 else 0,
    if x = y then 1 else 0,
    if x.val % width r = y.val % width r ∧ x ≠ y then 1 else 0]

theorem quad_small (r : Bool) (y x : Spot) (j : Fin 4) : quad r y x j ≤ 1 := by
  fin_cases j <;> simp [quad] <;> split <;> decide

def levels (P : Fin q → Prop) (z : Plan q) : Shape :=
  fun d => ((univ.filter P).filter fun i => depth (z i).val = d).card

theorem levels_size (P : Fin q → Prop) (z : Plan q) :
    size (levels P z) = total P := by
  simp only [levels,size,card_filter,total]
  rw [sum_comm]
  simp

def direct (a : Marks q) (i : Fin q) := a i = 0

def listener (r : Bool) (y : Spot) (a : Marks q) (z : Plan q) : Pop :=
  ∑ i, if a i ≤ 1 then quad r y (z i) else 0

theorem listener_eq (r : Bool) (y : Spot) (a : Marks q) (v : Row q) :
    listener r y a (whereOn v) =
      ![hits (active a) 0 v, side r (active a) 0 v,
        hits (active a) y v, side r (active a) y v] := by
  funext j
  have J {p : Prop} {d e : Decidable p} : @ite ℕ p d 1 0 = @ite ℕ p e 1 0 := by
    rw [Subsingleton.elim d e]
  have H (P : Fin q → Prop) : total P = ∑ i, if P i then 1 else 0 := by
    rw [total,Finset.card_filter]
  fin_cases j <;>
    simp only [listener,Finset.sum_apply,ite_apply,hits,side,H,Pi.zero_apply] <;>
    refine sum_congr rfl fun i _ => ?_ <;>
    by_cases h : a i ≤ 1 <;> simp [h,active,quad,near,whereOn] <;> exact J

theorem direct_eq (a : Marks q) (z : Plan q) :
    levels (direct a) z = shape (r:=1) a z := by
  funext d
  unfold levels direct shape Live.layer
  congr 2
  ext i
  simp

def event (r : Bool) (y : Spot) (c : Fin 4) (x : Spot) : Frame :=
  ((if c=0 then unitAt (depth x.val) else 0,if c≤1 then unitAt (depth x.val) else 0),
    0,0,if c≤1 then quad r y x else 0)

def record (r : Bool) (y : Spot) (a : Marks q) (z : Plan q) : Frame :=
  ((levels (direct a) z,levels (active a) z),0,0,listener r y a z)

theorem events (r : Bool) (y : Spot) (a : Marks q) (z : Plan q) :
    ∑ i, event r y (a i) (z i) = record r y a z := by
  simp only [event,record,Prod.fst_sum,Prod.snd_sum,Prod.ext_iff,sum_const_zero,listener,and_true]
  have H (P : Fin q → Prop) (j : Fin 5) : levels P z j =
      ∑ i, if P i ∧ depth (z i).val = j then 1 else 0 := by
    rw [levels,filter_filter,Finset.card_filter]
  constructor <;> funext j <;> rw [Finset.sum_apply,H] <;>
    refine sum_congr rfl fun i _ => ?_ <;>
    by_cases h : a i = 0 <;> by_cases k : a i ≤ 1 <;>
    simp [direct,active,h,k,unitAt]

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Remove inactive labels and retain the two active multiplicities.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
open Mean Pair54.Row Finset
open Live (population Pop)
open Live.ScoredOpening (Shape shape depth)
open Live.ScoredOpening.Collect (Series Frame Leaf unitAt point applyPrice apply_point point_add size)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 850000
set_option exponentiation.threshold 4096
attribute [local instance 10] Classical.propDecidable
variable {q U : ℕ} {a b : Marks q} {r s t : Bool}

open Live.ScoredOpening.Collect (blank)

def draw (r : Bool) (y : Spot) (c : Fin 4) :=
  ∑ x : Spot, point (event r y c x)

theorem sample_record (r : Bool) (y : Spot) (a : Marks q) (f : Frame → ℚ) :
    umean (Plan q) (fun z => f (record r y a z)) =
      applyPrice f (∏ i, draw r y (a i)) / (16:ℚ)^q := by
  unfold draw point
  rw [Fintype.prod_sum (κ:=fun _ : Fin q => Spot)]
  simp only [AddMonoidAlgebra.prod_single,prod_const_one,events,map_sum]
  change _ = (∑ z : Plan q, applyPrice f (point (record r y a z))) / (16:ℚ)^q
  simp only [apply_point,umean]
  simp [Plan,Spot,Branches]

theorem draw_late (r : Bool) (y : Spot) (c : Fin 4) (h : 2 ≤ c) :
    draw r y c = 16 := by
  have E (x : Spot) : event r y c x = 0 := by
    simp only [event,if_neg (show c ≠ 0 by omega),if_neg (show ¬c ≤ 1 by omega)]
    rfl
  simp only [draw,E,blank,sum_const,nsmul_eq_mul,mul_one]
  simp [Spot,Branches]

theorem draw_product (r : Bool) (y : Spot) (a : Marks q) :
    (∏ i, draw r y (a i)) =
      16^(q-(population a 0+population a 1)) *
        (draw r y 0 ^ population a 0 * draw r y 1 ^ population a 1) := by
  have E (c : Fin 4) : draw r y c =
      (if ¬c ≤ 1 then 16 else 1) *
        ((if c=0 then draw r y 0 else 1) * (if c=1 then draw r y 1 else 1)) := by
    fin_cases c <;> simp [draw_late r y 2 (by decide),draw_late r y 3 (by decide)]
  have C : #{i | ¬a i ≤ 1} = q-(population a 0+population a 1) := by
    rw [← active_size]
    have K := card_filter_add_card_filter_not (s:=(univ : Finset (Fin q))) (fun i => a i ≤ 1)
    rw [card_univ,Fintype.card_fin] at K
    have J : total (active a) = #{i | a i ≤ 1} := by
      unfold total active
      congr 1
      ext i
      simp
    rw [J]
    omega
  calc
    _ = ∏ i, (if ¬a i ≤ 1 then 16 else 1) *
        ((if a i=0 then draw r y 0 else 1) * (if a i=1 then draw r y 1 else 1)) :=
      prod_congr rfl fun _ _ => E _
    _ = _ := by
      simp only [prod_mul_distrib,← prod_filter,prod_const,C]
      rfl

theorem measure (r : Bool) (y : Spot) (a : Marks q) (f : Frame → ℚ) :
    umean (Plan q) (fun z => f (record r y a z)) =
      applyPrice f (draw r y 0 ^ population a 0 * draw r y 1 ^ population a 1) /
        (16:ℚ)^(population a 0+population a 1) := by
  have h : population a 0+population a 1 ≤ q := by
    rw [← active_size, total]
    exact (card_le_univ _).trans (Fintype.card_fin _).le
  rw [sample_record,draw_product]
  have E (v : Series) (n : ℕ) :
      applyPrice f (16^n*v) = (16:ℚ)^n*applyPrice f v := by
    rw [← Nat.cast_ofNat (R:=Series) (n:=16),← Nat.cast_pow,← nsmul_eq_mul,
      map_nsmul,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
  rw [E,div_eq_div_iff (by positivity) (by positivity)]
  conv_rhs => rhs; rw [← Nat.sub_add_cancel h,pow_add]
  ring

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Expand the label polynomial by the five depths.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
open Mean Pair54.Row Finset
open Live (population Pop)
open Live.ScoredOpening (Shape shape depth)
open Live.ScoredOpening.Collect (Series Frame Leaf unitAt point applyPrice apply_point point_add size)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 850000
set_option exponentiation.threshold 4096
attribute [local instance 10] Classical.propDecidable
variable {q U : ℕ} {a b : Marks q} {r s t : Bool}

open Live.ScoredOpening.Collect (monomial five_pow start enumerate Terms.lift_mark)

def arm (d : Bool) (X : Shape) : Frame := ((if d then X else 0,X),0,0,0)

def slot (d : Fin 5) := univ.filter fun x : Spot => depth x.val = d

def tailPay (r : Bool) (y x : Spot) := point (0,0,0,quad r y x)

def basis (r : Bool) (y : Spot) (j : Fin 5) :=
  ∑ x ∈ slot j, tailPay r y x

def level (r : Bool) (y : Spot) (d : Bool) (j : Fin 5) :=
  point (arm d (unitAt j)) * basis r y j

theorem draw_sum (r : Bool) (y : Spot) (d : Bool) :
    draw r y (cond d 0 1) = ∑ j, level r y d j := by
  rw [draw,← sum_fiberwise univ (fun x : Spot => depth x.val)]
  refine sum_congr rfl fun j _ => ?_
  rw [level,basis,mul_sum]
  refine sum_congr rfl fun x hx => ?_
  have e := (mem_filter.mp hx).2
  rw [tailPay,← point_add]
  cases d <;> simp [event,arm,e]

theorem arm_marks (d : Bool) (X : Shape) :
    monomial (fun j => point (arm d (unitAt j))) X = point (arm d X) := by
  apply Terms.lift_mark
  · intro u v
    cases d <;> simp [arm]
  cases d <;> simp [arm]

theorem level_marks (r : Bool) (y : Spot) (d : Bool) (X : Shape) :
    monomial (level r y d) X = point (arm d X) * monomial (basis r y) X := by
  rw [← arm_marks]
  simp only [monomial,level,mul_pow]
  ring

theorem draws (r : Bool) (y : Spot) (d : Bool) (n : ℕ) :
    draw r y (cond d 0 1) ^ n =
      enumerate n fun X => point (arm d X) * monomial (basis r y) X := by
  rw [draw_sum]
  have E (A : Fin 5 → Series) : ∑ i, A i = A 4+A 3+A 2+A 1+A 0 := by
    rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,
      Fin.sum_univ_succ,Fin.sum_univ_one]
    change A 0+(A 1+(A 2+(A 3+A 4))) = _
    ring
  rw [E,five_pow]
  exact congrArg (enumerate n) (funext fun X => level_marks r y d X)

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Average a common label record through the direct and hidden depth histograms.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
open Mean Pair54.Row Finset
open Live (population Pop)
open Live.ScoredOpening (Shape shape depth)
open Live.ScoredOpening.Collect (Series Frame Leaf unitAt point applyPrice apply_point point_add size)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 850000
set_option exponentiation.threshold 4096
attribute [local instance 10] Classical.propDecidable
variable {q U : ℕ} {a b : Marks q} {r s t : Bool}

open Live.ScoredOpening.Collect (monomial enumerate enumerate_right enumerate_left)

def block (r : Bool) (y : Spot) (X Y : Shape) :=
  Live.ScoredOpening.Collect.start X (X+Y) * monomial (basis r y) (X+Y)

theorem block_eq (r : Bool) (y : Spot) (X Y : Shape) :
    point (arm true X) * monomial (basis r y) X *
      (point (arm false Y) * monomial (basis r y) Y) = block r y X Y := by
  rw [mul_mul_mul_comm,← point_add,block]
  have E : point (arm true X + arm false Y) = Live.ScoredOpening.Collect.start X (X+Y) := by
    simp [Live.ScoredOpening.Collect.start,arm]
  rw [E]
  simp only [monomial,Pi.add_apply,pow_add]
  ring

theorem block_price (f : Frame → ℚ) (n : ℕ) (g : Shape → Series) :
    applyPrice f (enumerate n g) = enumerate n fun v => applyPrice f (g v) := by
  simp only [enumerate,map_sum,← nsmul_eq_mul,map_nsmul]

def axes (r : Bool) (y : Spot) (x h : ℕ) (f : Frame → ℚ) :=
  enumerate x fun X => enumerate h fun Y => applyPrice f (block r y X Y)

theorem axes_eq (r : Bool) (y : Spot) (a : Marks q) (f : Frame → ℚ) :
    umean (Plan q) (fun z => f (record r y a z)) =
      axes r y (population a 0) (population a 1) f / (16:ℚ)^(population a 0+population a 1) := by
  rw [measure]
  have e := draws r y true (population a 0)
  have g := draws r y false (population a 1)
  simp only [cond_true,cond_false] at e g
  rw [e,g,enumerate_right]
  simp only [enumerate_left,block_eq,axes,block_price]

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Conditional leaf choices in a fixed depth histogram.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
open Mean Pair54.Row Finset
open Live (population Pop)
open Live.ScoredOpening (Shape shape depth)
open Live.ScoredOpening.Collect (Series Frame Leaf unitAt point applyPrice apply_point point_add size)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 850000
set_option exponentiation.threshold 4096
attribute [local instance 10] Classical.propDecidable
variable {q U : ℕ} {a b : Marks q} {r s t : Bool}

open Live.ScoredOpening.Collect (monomial)

abbrev Keys (R : Shape) := Σ j : Fin 5, Fin (R j)
abbrev Picks (R : Shape) := ∀ i : Keys R, ↥(slot i.1)

def tally (r : Bool) (y : Spot) {R : Shape} (v : Picks R) : Pop :=
  ∑ i, quad r y (v i).val

theorem keys_size (R : Shape) : Fintype.card (Keys R) = size R := by
  simp [Keys,size,Fintype.card_sigma]

theorem picks_size (R : Shape) : Fintype.card (Picks R) ≤ 16^(size R) := by
  let f (v : Picks R) : Keys R → Spot := fun i => (v i).val
  have E : Function.Injective f := by
    intro v w h
    funext i
    exact Subtype.ext (congrFun h i)
  apply (Fintype.card_le_of_injective f E).trans_eq
  rw [Fintype.card_fun,keys_size]
  rfl

theorem tally_le (r : Bool) (y : Spot) {R : Shape} (v : Picks R) (j : Fin 4) :
    tally r y v j ≤ size R := by
  rw [tally,Finset.sum_apply]
  refine (sum_le_sum (g:=fun _ => 1) fun _ _ => quad_small _ _ _ _).trans_eq ?_
  simp [size]

theorem key_product {A : Type} [CommMonoid A] (R : Shape) (g : Fin 5 → A) :
    (∏ i : Keys R, g i.1) = g 4^R 4*g 3^R 3*g 2^R 2*g 1^R 1*g 0^R 0 := by
  rw [Fintype.prod_sigma]
  simp only [prod_const,card_univ,Fintype.card_fin]
  rw [Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_one]
  change g 0 ^ R 0 * (g 1 ^ R 1 * (g 2 ^ R 2 * (g 3 ^ R 3 * g 4 ^ R 4))) = _
  ac_rfl

theorem key_choices {A : Type} [CommSemiring A] (R : Shape) (g : Spot → A) :
    (∏ i : Keys R, ∑ x ∈ slot i.1, g x) = ∑ v : Picks R, ∏ i, g (v i).val := by
  have E (i : Keys R) : ∑ x ∈ slot i.1, g x =
      ∑ x : ↥(slot i.1), g x.val := (Finset.sum_attach _ _).symm
  simp only [E]
  rw [Fintype.prod_sum (κ:=fun i : Keys R => ↥(slot i.1))]

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Project the conditional leaf choices onto three additional hit counts.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
open Mean Pair54.Row Finset
open Live (population Pop)
open Live.ScoredOpening (Shape shape depth)
open Live.ScoredOpening.Collect (Series Frame Leaf unitAt point applyPrice apply_point point_add size)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 850000
set_option exponentiation.threshold 4096
attribute [local instance 10] Classical.propDecidable
variable {q U : ℕ} {a b : Marks q} {r s t : Bool}

open Live.ScoredOpening.Collect (monomial)

theorem tally_first (r : Bool) (y : Spot) {R : Shape} (v : Picks R) :
    tally r y v 0 = R 4 := by
  have E (i : Keys R) : quad r y (v i).val 0 = if i.1 = 4 then 1 else 0 := by
    have H (x : Spot) : x = 0 ↔ depth x.val = 4 := by
      revert x
      change ∀ x : Fin 16, x = 0 ↔ depth x.val = 4
      decide +kernel
    change (if (v i).val = 0 then 1 else 0) = _
    refine if_congr ?_ rfl rfl
    rw [H,(mem_filter.mp (v i).property).2]
  rw [tally,Finset.sum_apply]
  simp only [E]
  rw [Fintype.sum_sigma,sum_eq_single 4]
  · simp
  · intro j _ hj
    simp [hj]
  simp

theorem tail_product (r : Bool) (y : Spot) {R : Shape} (v : Picks R) :
    ∏ i, tailPay r y (v i).val = point (0,0,0,tally r y v) := by
  unfold tailPay point
  rw [AddMonoidAlgebra.prod_single,prod_const_one]
  congr 1
  simp only [Prod.ext_iff,Prod.fst_sum,Prod.snd_sum,sum_const_zero,tally,and_self]

def keyed (X R : Shape) (p : Pop) : Frame := ((X,R),0,0,p)

theorem block_sum (r : Bool) (y : Spot) (X Y : Shape) (f : Frame → ℚ) :
    applyPrice f (block r y X Y) =
      ∑ v : Picks (X+Y), f (keyed X (X+Y) (tally r y v)) := by
  rw [block,monomial,← key_product]
  unfold basis
  rw [key_choices,mul_sum,map_sum]
  refine sum_congr rfl fun v _ => ?_
  rw [tail_product,Live.ScoredOpening.Collect.start,← point_add,apply_point]
  simp [keyed]

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Pack conditional masses in three base-eight coordinates per fixed exact count.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
open Mean Pair54.Row Finset
open Live (population Pop)
open Live.ScoredOpening (Shape shape depth)
open Live.ScoredOpening.Collect (Series Frame Leaf unitAt point applyPrice apply_point point_add size)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 850000
set_option exponentiation.threshold 4096
attribute [local instance 10] Classical.propDecidable
variable {q U : ℕ} {a b : Marks q} {r s t : Bool}

def position (p : Pop) := p 1 + 8*p 2 + 64*p 3

theorem position_sum {I : Type} [Fintype I] (v : I → Pop) :
    position (∑ i, v i) = ∑ i, position (v i) := by
  simp only [position,Finset.sum_apply,sum_add_distrib,← mul_sum]

theorem position_inj {p q : Pop} (hp : ∀ i, p i < 8) (hq : ∀ i, q i < 8)
    (e : p 0 = q 0) : position p = position q ↔ p = q := by
  constructor
  · intro h
    have := hp 1
    have := hq 1
    have := hp 2
    have := hq 2
    unfold position at h
    funext j
    fin_cases j <;> first | exact e | (simp only [Fin.reduceFinMk]; omega)
  exact fun H => by rw [H]

def digit (r : Bool) (y : Spot) (j : Fin 5) : ℕ :=
  ∑ x ∈ slot j, (2^128)^position (quad r y x)

def word (r : Bool) (y : Spot) (R : Shape) :=
  let d := digit r y
  d 4 ^ R 4 * d 3 ^ R 3 * d 2 ^ R 2 * d 1 ^ R 1 * d 0 ^ R 0

theorem word_eq (r : Bool) (y : Spot) (R : Shape) :
    word r y R = ∑ v : Picks R, (2^128)^position (tally r y v) := by
  unfold word
  dsimp only
  rw [← key_product]
  unfold digit
  rw [key_choices]
  refine sum_congr rfl fun v _ => ?_
  rw [tally,position_sum,prod_pow_eq_pow_sum]

def weightedWord (r : Bool) (y : Spot) (w : Shape → Shape → ℕ) (u : ℕ)
    (X Y : Shape) :=
  if (X+Y) 4 = u then word r y (X+Y) * w X (X+Y) else 0

def encoded (w : Shape → Shape → ℕ) (u : ℕ) (p : Frame) :=
  if p.2.2.2 0 = u then (2^128)^position p.2.2.2 * w p.1.1 p.1.2 else 0

theorem weighted_eq (r : Bool) (y : Spot) (w : Shape → Shape → ℕ) (u : ℕ)
    (X Y : Shape) :
    (weightedWord r y w u X Y : ℚ) = applyPrice (fun p => (encoded w u p : ℚ)) (block r y X Y) := by
  rw [block_sum]
  simp only [weightedWord,word_eq,encoded,keyed,tally_first]
  split <;> simp [sum_mul]

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Compute a weighted census with the inactive coordinates removed.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
open Mean Pair54.Row Finset
open Live (population Pop)
open Live.ScoredOpening (Shape shape depth)
open Live.ScoredOpening.Collect (Series Frame Leaf unitAt point applyPrice apply_point point_add size)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 850000
set_option exponentiation.threshold 4096
attribute [local instance 10] Classical.propDecidable
variable {q U : ℕ} {a b : Marks q} {r s t : Bool}

open Live.ScoredOpening.Collect.Band (census census_eq)
open Live.ScoredOpening.Collect.Terms (enumerate_cast)

def packed (r : Bool) (y : Spot) (x h : ℕ) (w : Shape → Shape → ℕ) (u : ℕ) :=
  census x fun X => census h fun Y => weightedWord r y w u X Y

theorem packed_eq (r : Bool) (y : Spot) (x h : ℕ) (w : Shape → Shape → ℕ) (u : ℕ) :
    (packed r y x h w u : ℚ) = axes r y x h fun p => (encoded w u p : ℚ) := by
  simp only [packed,census_eq,enumerate_cast,axes,weighted_eq]

def weightAt (w : Shape → Shape → ℕ) (u : ℕ) (p : Frame) :=
  if p.2.2.2 0 = u then w p.1.1 p.1.2 else 0

def indexAt (p : Frame) := position p.2.2.2

theorem axis_sum (r : Bool) (y : Spot) (x h : ℕ) (f : Frame → ℚ)
    (a : Marks (x+h)) (E : population a = Live.Axis.point x h) :
    axes r y x h f = ∑ z : Plan (x+h), f (record r y a z) := by
  have K := axes_eq r y a f
  rw [E,umean] at K
  change _ / (Fintype.card (Plan (x+h)) : ℚ) = axes r y x h f / (16:ℚ)^(x+h) at K
  have F : (Fintype.card (Plan (x+h)) : ℚ) = (16:ℚ)^(x+h) := by
    simp [Plan,Spot,Branches]
  rw [F] at K
  field_simp at K
  exact K.symm

theorem packed_sum (r : Bool) (y : Spot) (x h : ℕ) (w : Shape → Shape → ℕ) (u : ℕ)
    (a : Marks (x+h)) (E : population a = Live.Axis.point x h) :
    packed r y x h w u = ∑ z : Plan (x+h),
      (2^128)^indexAt (record r y a z) * weightAt w u (record r y a z) := by
  apply Nat.cast_injective (R:=ℚ)
  rw [packed_eq,axis_sum r y x h _ a E,Nat.cast_sum]
  refine sum_congr rfl fun z _ => ?_
  simp only [indexAt,weightAt,encoded]
  split <;> simp

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Read individual fields of a joint conditional label law.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
open Mean Pair54.Row Finset
open Live (population Pop)
open Live.ScoredOpening (Shape shape depth)
open Live.ScoredOpening.Collect (Series Frame Leaf unitAt point applyPrice apply_point point_add size)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 850000
set_option exponentiation.threshold 4096
attribute [local instance 10] Classical.propDecidable
variable {q U : ℕ} {a b : Marks q} {r s t : Bool}

def limited (w : Shape → Shape → ℕ) := ∀ X R, w X R ≤ 2^81

theorem packed_limit {w : Shape → Shape → ℕ} (H : limited w)
    (r : Bool) (y : Spot) (u : ℕ) {n : ℕ} (a : Marks n) (e : n ≤ 7) :
    (∑ z : Plan n, weightAt w u (record r y a z)) < 2^128 := by
  refine lt_of_le_of_lt (sum_le_sum (g:=fun _ => 2^81) fun z _ => ?_) ?_
  · unfold weightAt
    split
    · exact H _ _
    exact Nat.zero_le _
  rw [sum_const,card_univ,smul_eq_mul,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
  exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (pow_le_pow_right₀ (by decide) e))
    (by decide +kernel)

def cell (w : Shape → Shape → ℕ) (u j : ℕ) (p : Frame) :=
  if indexAt p = j then weightAt w u p else 0

def field (r : Bool) (y : Spot) (x h : ℕ) (w : Shape → Shape → ℕ) (p : Pop) :=
  Live.End.field 128 (packed r y x h w (p 0)) (position p)

theorem read_axes (r : Bool) (y : Spot) (x h : ℕ) (e : x+h ≤ 7)
    {w : Shape → Shape → ℕ} (H : limited w) (p : Pop) :
    (field r y x h w p : ℚ) = axes r y x h fun t => (cell w (p 0) (position p) t : ℚ) := by
  obtain ⟨a,E⟩ := Live.Axis.state_exists x h
  rw [field,packed_sum r y x h w (p 0) a E,
    Live.End.field_sum _ _ _ _ (packed_limit H r y (p 0) a e),
    axis_sum r y x h _ a E,Nat.cast_sum]
  rfl

theorem listener_le (r : Bool) (y : Spot) (a : Marks q) (z : Plan q) (j : Fin 4) :
    listener r y a z j ≤ population a 0 + population a 1 := by
  rw [← active_size,total,Finset.card_filter,listener,Finset.sum_apply]
  refine sum_le_sum fun i _ => ?_
  by_cases E : a i ≤ 1
  · rw [if_pos E,if_pos (show active a i from E)]
    exact quad_small _ _ _ _
  rw [if_neg E,if_neg (show ¬active a i from E)]
  exact le_rfl

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Evaluate each weighted joint occupancy exactly as a rational mean.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
open Mean Pair54.Row Finset
open Live (population Pop)
open Live.ScoredOpening (Shape shape depth)
open Live.ScoredOpening.Collect (Series Frame Leaf unitAt point applyPrice apply_point point_add size)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 850000
set_option exponentiation.threshold 4096
attribute [local instance 10] Classical.propDecidable
variable {q U : ℕ} {a b : Marks q} {r s t : Bool}

def entry (w : Shape → Shape → ℕ) (p : Pop) (z : Frame) :=
  if z.2.2.2 = p then (w z.1.1 z.1.2 : ℚ) else 0

def small (p : Pop) := ∀ j, p j < 8

theorem cell_eq (r : Bool) (y : Spot) (a : Marks q)
    (e : population a 0 + population a 1 ≤ 7) (w : Shape → Shape → ℕ)
    {p : Pop} (hp : small p) (z : Plan q) :
    (cell w (p 0) (position p) (record r y a z) : ℚ) = entry w p (record r y a z) := by
  let v := listener r y a z
  have E : small v := fun j => Nat.lt_succ_of_le ((listener_le _ _ _ _ j).trans e)
  have D : position v = position p ∧ v 0 = p 0 ↔ v = p := by
    constructor
    · exact fun h => (position_inj E hp h.2).mp h.1
    exact fun h => by rw [h]; simp
  by_cases h : v = p
  · have K : listener r y a z = p := h
    simp [cell,indexAt,weightAt,entry,record,K]
  have E : ¬(position (listener r y a z) = position p ∧ listener r y a z 0 = p 0) :=
    mt D.mp h
  rw [entry,if_neg (show (record r y a z).2.2.2 ≠ p from h),cell]
  by_cases K : indexAt (record r y a z) = position p
  · have F : (record r y a z).2.2.2 0 ≠ p 0 := fun l => E ⟨K,l⟩
    rw [if_pos K,weightAt,if_neg F,Nat.cast_zero]
  rw [if_neg K,Nat.cast_zero]

theorem field_mean (r : Bool) (y : Spot) (a : Marks q)
    (e : population a 0 + population a 1 ≤ 7) {w : Shape → Shape → ℕ}
    (H : limited w) {p : Pop} (hp : small p) :
    (umean (Plan q) fun z => entry w p (record r y a z)) =
      (field r y (population a 0) (population a 1) w p : ℚ) /
        (16:ℚ)^(population a 0+population a 1) := by
  rw [read_axes r y _ _ e H p,← axes_eq]
  exact umean_congr fun z => (cell_eq r y a e w hp z).symm

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Upper occupancy masks from the total counts in each depth.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
open Mean Pair54.Row Finset
open Live (population Pop)
open Live.ScoredOpening (Shape shape depth)
open Live.ScoredOpening.Collect (Series Frame Leaf unitAt point applyPrice apply_point point_add size)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 850000
set_option exponentiation.threshold 4096
attribute [local instance 10] Classical.propDecidable
variable {q U : ℕ} {a b : Marks q} {r s t : Bool}

open Live (origin sibling)
open Live.ScoredOpening (full)

def possible (R : Shape) :=
  (range 4).filter fun j => 2^(3-j) ≤ R (Fin.ofNat 5 j)

theorem depth_head (x : ℕ) (h : x < 16) : Live.Head.depth x = (depth x).val := by
  have E : ∀ i : Fin 16, Live.Head.depth i.val = (depth i.val).val := by decide +kernel
  exact E ⟨x,h⟩

def cohort (j : ℕ) :=
  (range 16).filter fun x => depth x = Fin.ofNat 5 j

theorem cohort_size (j : ℕ) (hj : j < 4) : (cohort j).card = 2^(3-j) := by
  interval_cases j <;> decide +kernel

theorem cohort_mem {j x : ℕ} (hj : j < 4) (hx : x ∈ cohort j) :
    x ∈ sibling (origin 1) j := by
  obtain ⟨h,e⟩ := mem_filter.mp hx
  have hl := mem_range.mp h
  refine mem_filter.mpr ⟨h,(Live.Head.depth_ok hl hj).2.mpr ?_⟩
  rw [depth_head x hl,e,Fin.val_ofNat,Nat.mod_eq_of_lt (by omega : j < 5)]

theorem full_possible (a : Marks q) (z : Plan q) :
    full (r:=1) a (origin 1) z ⊆ possible (levels (active a) z) := by
  intro j hj
  obtain ⟨h,H⟩ := mem_filter.mp hj
  have p : j < 4 := mem_range.mp h
  refine mem_filter.mpr ⟨h,?_⟩
  rw [← cohort_size j p,levels]
  let S := (univ.filter (active a)).filter fun i => depth (z i).val = Fin.ofNat 5 j
  have e : cohort j ⊆ S.image (fun i => (z i).val) := by
    intro x hx
    obtain ⟨i,hi,he⟩ := H x (cohort_mem p hx)
    refine mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hi⟩,?_⟩,he⟩
    rw [he]
    exact (mem_filter.mp hx).2
  exact (card_le_card e).trans card_image_le

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. A larger occupancy mask can only increase each nonnegative rank moment.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
open Mean Pair54.Row Finset
open Live (population Pop)
open Live.ScoredOpening (Shape shape depth)
open Live.ScoredOpening.Collect (Series Frame Leaf unitAt point applyPrice apply_point point_add size)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 850000
set_option exponentiation.threshold 4096
attribute [local instance 10] Classical.propDecidable
variable {q U : ℕ} {a b : Marks q} {r s t : Bool}

open Live (origin ranksBelow share)
open Live.ScoredOpening (price)
open Live.ScoredOpening.Collect (Samples sampleMax sampleMax_le price_as_mean)
variable {j : Fin 15}

theorem rank_mono (U : ℕ) (s : Bool) (j : Fin 15)
    {v w : Live.Grid} (h : ∀ i, v i ≤ w i) :
    share U s j v ≤ share U s j w := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro i hi
  obtain ⟨e,H⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨e,fun l hl => (H l hl).trans (h l)⟩

theorem sample_mono (U : ℕ) (s : Bool) (hj : j.val < 2)
    {m n : Finset ℕ} (h : m ⊆ n) {X : Shape} (v : Samples X j) (i : ℕ) :
    sampleMax U s hj m v i ≤ sampleMax U s hj n v i := by
  by_cases H : i ∈ n
  · have K := sampleMax_le U s hj m v i
    simpa only [sampleMax,if_pos H] using K
  simp only [sampleMax,if_neg H,if_neg (mt (@h i) H)]
  exact le_rfl

theorem price_mono (U : ℕ) (s : Bool) (k : ℕ) (hj : j.val < 2)
    {m n : Finset ℕ} (h : m ⊆ n) (X : Shape) :
    Live.ScoredOpening.price U s (·^k) hj m X ≤ Live.ScoredOpening.price U s (·^k) hj n X := by
  rw [price_as_mean,price_as_mean]
  refine umean_mono fun v => pow_le_pow_left₀ ?_ (rank_mono U s j ?_) k
  · unfold share
    positivity
  intro i
  simp only [Live.restrictTo]
  split
  · exact sample_mono U s hj h v i
  exact le_rfl

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Discard sibling masks already forced by direct depth classes.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
open Mean Pair54.Row Finset
open Live (population Pop)
open Live.ScoredOpening (Shape shape depth)
open Live.ScoredOpening.Collect (Series Frame Leaf unitAt point applyPrice apply_point point_add size)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 850000
set_option exponentiation.threshold 4096
attribute [local instance 10] Classical.propDecidable
variable {q U : ℕ} {a b : Marks q} {r s t : Bool}

open Live.ScoredOpening (price)
open Live.ScoredOpening.Collect (feasible feasible_at)
open Live.ScoredOpening.GrossMoment (amount amount_eq num_div)

theorem meet_possible {J : Finset ℕ} (hj : J ⊆ range 4)
    {X : Shape} (h : feasible J X = true) (R : Shape) :
    Disjoint J (possible R) ↔ Disjoint J (possible (R-X)) := by
  have E (i : ℕ) (e : i ∈ J) : i ∈ possible R ↔ i ∈ possible (R-X) := by
    have H : X (Fin.ofNat 5 i) = 0 := by
      apply feasible_at h
      rw [Fin.val_ofNat,Nat.mod_eq_of_lt (by have := mem_range.mp (hj e); omega : i < 5)]
      exact e
    simp only [possible,mem_filter,Pi.sub_apply,H,Nat.sub_zero]
  simp only [disjoint_left]
  exact ⟨fun p i e f => p e ((E i e).mpr f),fun p i e f => p e ((E i e).mp f)⟩

theorem drop_possible (U : ℕ) (s : Bool) (k : ℕ) {j : Fin 15} (hj : j.val < 2)
    (X R : Shape) :
    Live.ScoredOpening.price U s (·^k) hj (possible R) X = Live.ScoredOpening.price U s (·^k) hj (possible (R-X)) X := by
  simp only [num_div,← Live.ScoredOpening.GrossMoment.amount_eq,Live.ScoredOpening.GrossMoment.amount,
    Live.Head.subs_eq _ _ List.nodup_range,List.toFinset_range]
  congr 2
  refine sum_congr rfl fun J hJ => ?_
  rw [union_empty]
  by_cases H : feasible J X = true
  · simp only [meet_possible (mem_powerset.mp hJ) H R]
  simp [H]

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Encode all relevant hidden-label masks in the five small cases.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
open Mean Pair54.Row Finset
open Live (population Pop)
open Live.ScoredOpening (Shape shape depth)
open Live.ScoredOpening.Collect (Series Frame Leaf unitAt point applyPrice apply_point point_add size)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 850000
set_option exponentiation.threshold 4096
attribute [local instance 10] Classical.propDecidable
variable {q U : ℕ} {a b : Marks q} {r s t : Bool}

def tags (Y : Shape) : ℕ :=
  if 4 ≤ Y 1 then 4 else if 2 ≤ Y 2 then (if 1 ≤ Y 3 then 3 else 2)
  else if 1 ≤ Y 3 then 1 else 0

def tagSet (i : ℕ) : Finset ℕ :=
  if i = 4 then {1} else if i = 3 then {2,3} else if i = 2 then {2}
  else if i = 1 then {3} else ∅

theorem tags_size (Y : Shape) : tags Y ≤ size Y := by
  rw [Live.ScoredOpening.Collect.Terms.size_eq,tags]
  split_ifs <;> omega

theorem tags_eq (Y : Shape) (h : size Y ≤ 4) :
    possible Y = tagSet (tags Y) := by
  rw [Live.ScoredOpening.Collect.Terms.size_eq] at h
  ext j
  by_cases e : j < 4
  · rw [possible,mem_filter,mem_range,and_iff_right e]
    interval_cases j <;> norm_num [Fin.ofNat] <;> unfold tags <;> split_ifs <;>
      simp [tagSet] <;> omega
  have E : j ∉ possible Y := fun hj => e (mem_range.mp (mem_filter.mp hj).1)
  simp only [E,false_iff,tagSet]
  split_ifs <;> simp <;> omega

theorem level_count (a : Marks q) (z : Plan q) : size (levels (direct a) z) = population a 0 := by
  rw [levels_size,population_of]
  exact total_congr fun _ => Iff.rfl

theorem hidden_count (a : Marks q) (z : Plan q) :
    size (levels (active a) z - levels (direct a) z) = population a 1 := by
  have E (d : Fin 5) : levels (direct a) z d ≤ levels (active a) z d := by
    apply card_le_card
    intro i hi
    obtain ⟨H,j⟩ := mem_filter.mp hi
    obtain ⟨u,n⟩ := mem_filter.mp H
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨u,by unfold direct at n; unfold active; omega⟩,j⟩
  have D : levels (active a) z - levels (direct a) z + levels (direct a) z =
      levels (active a) z := by
    funext j
    exact Nat.sub_add_cancel (E j)
  have X := congrArg size D
  rw [Live.ScoredOpening.Collect.Terms.plus_size,level_count,levels_size,active_size] at X
  omega

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Check short packed rank rows against the signed moment formulas.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
open Mean Pair54.Row Finset
open Live (population Pop)
open Live.ScoredOpening (Shape shape depth)
open Live.ScoredOpening.Collect (Series Frame Leaf unitAt point applyPrice apply_point point_add size)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 850000
set_option exponentiation.threshold 4096
attribute [local instance 10] Classical.propDecidable
variable {q U : ℕ} {a b : Marks q} {r s t : Bool}

namespace Book
open Live.ScoredOpening.GrossMoment (store lookup)

abbrev Data := List (List ℕ)

def choose2 (n : ℕ) := Nat.div (Nat.mul n (Nat.add n 1)) 2
def choose3 (n : ℕ) := Nat.div (Nat.mul (Nat.mul n (Nat.add n 1)) (Nat.add n 2)) 6
def choose4 (n : ℕ) := Nat.div
  (Nat.mul (Nat.mul n (Nat.add n 1)) (Nat.mul (Nat.add n 2) (Nat.add n 3))) 24

def order (X : Shape) :=
  let b := Nat.add (X 0) (X 1)
  let c := Nat.add b (X 2)
  Nat.add (Nat.add (X 0) (choose2 b)) (Nat.add (choose3 c) (choose4 (Nat.add c (X 3))))

def read (T : Data) (i n : ℕ) (X : Shape) :=
  Live.End.field 82 ((T.getD i []).getD n 0) (order X)

def expected (U : ℕ) (s r : Bool) (k i : ℕ) (X : Shape) :=
  (lookup (store U s k (turnNo r)) (tagSet i) X).toNat

def all (n : ℕ) (g : Shape → Bool) :=
  (List.range (n+1)).all fun a =>
  (List.range (n-a+1)).all fun b =>
  (List.range (n-a-b+1)).all fun c =>
  (List.range (n-a-b-c+1)).all fun d =>
    g ![n-a-b-c-d,d,c,b,a]

def check (T : Data) (U : ℕ) (s r : Bool) (k i n : ℕ) :=
  all n fun X => Nat.beq (read T i n X) (expected U s r k i X)

theorem all_ok {g : Shape → Bool} (n : ℕ) (H : all n g = true)
    (X : Shape) (h : size X = n) : g X = true := by
  rw [Live.ScoredOpening.Collect.Terms.size_eq] at h
  simp only [all,List.all_eq_true,List.mem_range] at H
  have E := H (X 4) (by omega) (X 3) (by omega) (X 2) (by omega) (X 1) (by omega)
  rw [show n-X 4-X 3-X 2-X 1=X 0 by omega] at E
  have D : ![X 0,X 1,X 2,X 3,X 4] = X := by funext j; fin_cases j <;> rfl
  rw [D] at E
  exact E

def valid (T : Data) (U : ℕ) (s r : Bool) (k : ℕ) :=
  ∀ i n, 0 < n → (if r then n+i ≤ 5 else i=0 ∧ n ≤ 7) →
    check T U s r k i n = true

theorem valid_eq {T : Data} {k : ℕ} (H : valid T U s r k)
    {i n : ℕ} (hn : 0 < n) (p : if r then n+i ≤ 5 else i=0 ∧ n ≤ 7)
    {X : Shape} (h : size X = n) :
    read T i n X = expected U s r k i X :=
  Nat.beq_eq.mp (all_ok n (H i n hn p) X h)

end Book

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Control the two conditional slot averages by their depth moments.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
open Mean Pair54.Row Finset
open Live (population Pop)
open Live.ScoredOpening (Shape shape depth)
open Live.ScoredOpening.Collect (Series Frame Leaf unitAt point applyPrice apply_point point_add size)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 850000
set_option exponentiation.threshold 4096
attribute [local instance 10] Classical.propDecidable
variable {q U : ℕ} {a b : Marks q} {r s t : Bool}

open Live (origin portion)
open Live.ScoredOpening (rankSum price first_mask rank_sum shape_price)

def slotAvg (r : Bool) (U : ℕ) (s : Bool) (k : ℕ) (a : Marks q) (z : Plan q) :=
  umean (Pool q) fun b => useAt r U s a 0 z b ^ k

theorem has_direct (e : 0 < population a 0) : ∃ i, a i = 0 := by
  obtain ⟨i,hi⟩ := card_pos.mp e
  exact ⟨i,(mem_filter.mp hi).2⟩

theorem no_hidden (e : population a 1 = 0) : ∀ i, a i ≤ 1 → a i = 0 := by
  intro i hi
  by_contra h
  have E : 0 < population a 1 :=
    card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,by omega⟩⟩
  omega

theorem slot_first (U : ℕ) (s : Bool) (k : ℕ) (a : Marks q) (z : Plan q)
    (e : 0 < population a 0) (h : population a 1 = 0) :
    slotAvg false U s k a z = Live.ScoredOpening.price U s (·^k) (r:=0) (by decide) ∅ (levels (direct a) z) := by
  let f (w : Live.ScoredOpening.Marks q 0) :=
    (portion U s 0 a (origin 0,z,w))^k
  rw [direct_eq]
  refine Eq.trans ?_ ((umean_equiv Line.Opening.makeSlots f).trans
    ((rank_sum U s (r:=0) (by decide) a (has_direct e) (origin 0) z (·^k)).trans
      (first_mask U s (·^k) a z (no_hidden h))))
  refine umean_congr fun w => ?_
  rw [useAt,cond_false,← face_eq]
  rfl

theorem slot_second (U : ℕ) (s : Bool) (k : ℕ) (a : Marks q) (z : Plan q)
    (e : 0 < population a 0) :
    slotAvg true U s k a z ≤ Live.ScoredOpening.price U s (·^k) (r:=1) (by decide)
      (possible (levels (active a) z - levels (direct a) z)) (levels (direct a) z) := by
  let f (w : Live.ScoredOpening.Marks q 1) :=
    (portion U s 1 a (origin 1,z,w))^k
  rw [← drop_possible,direct_eq]
  refine le_trans (le_of_eq ?_) (price_mono U s k (j:=1) (by decide)
    (full_possible a z) (shape (r:=1) a z))
  refine Eq.trans ?_ ((umean_equiv Line.Opening.makeSlots f).trans
    ((rank_sum U s (r:=1) (by decide) a (has_direct e) (origin 1) z (·^k)).trans
      (shape_price U s (·^k) (r:=1) (by decide) a z)))
  refine umean_congr fun w => ?_
  rw [useAt,cond_true,← leaf_eq]
  rfl

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Share the first table and the large-owner second table across target books.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
open Mean Pair54.Row Finset
open Live (population Pop)
open Live.ScoredOpening (Shape shape depth)
open Live.ScoredOpening.Collect (Series Frame Leaf unitAt point applyPrice apply_point point_add size)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 850000
set_option exponentiation.threshold 4096
attribute [local instance 10] Classical.propDecidable
variable {q U : ℕ} {a b : Marks q} {r s t : Bool}

namespace Book
open Live.Head (cap)
open Live.ScoredOpening.GrossMoment (num lookup_eq amount_eq)
variable {k : ℕ}

theorem standard (U : ℕ) (s : Bool) (hk : k ≤ 2) (i : ℕ) (X : Shape) (h : size X ≤ 7) :
    expected U s false k i X = expected 16 false false k i X := by
  have E : Live.Head.cap U s 0 = Live.Head.cap 16 false 0 := by
    funext j
    simp only [Live.Head.cap,CDF.size,Fin.val_zero,if_true]
  simp only [expected,turnNo,cond_false,lookup_eq _ _ hk (r:=0) (by decide) _ _ h,amount_eq]
  simp only [num,Live.Head.pay,E,Live.Head.readAt,CDF.grid,Fin.val_zero,if_true]

theorem wide (U : ℕ) (s : Bool) (hU : U ≠ 16) (hk : k ≤ 2) (i : ℕ)
    (X : Shape) (h : size X ≤ 7) :
    expected U s true k i X = expected 32 false true k i X := by
  have E : Live.Head.cap U s 1 = Live.Head.cap 32 false 1 := by
    funext j
    simp only [Live.Head.cap,CDF.size,if_neg hU,if_neg (by decide : (32:ℕ) ≠ 16)]
  simp only [expected,turnNo,cond_true,lookup_eq _ _ hk (r:=1) (by decide) _ _ h,amount_eq]
  simp only [num,Live.Head.pay,E,Live.Head.readAt,CDF.grid,if_neg hU,
    if_neg (by decide : (32:ℕ) ≠ 16)]

def fits (T : Data) (U : ℕ) (s r : Bool) (k : ℕ) :=
  ∀ i n, 0 < n → (if r then n+i ≤ 5 else i=0 ∧ n ≤ 7) →
    ∀ X, size X = n → read T i n X = expected U s r k i X

theorem valid_fits {T : Data} (h : valid T U s r k) : fits T U s r k :=
  fun _ _ h₁ h₂ _ h₃ => valid_eq h h₁ h₂ h₃

theorem first_fits (U : ℕ) (s : Bool) (hk : k ≤ 2) {T : Data}
    (h : valid T 16 false false k) : fits T U s false k := by
  intro i n hn hi X hX
  rw [standard U s hk i X (by simp at hi; omega)]
  exact valid_eq h hn hi hX

theorem wide_fits (U : ℕ) (s : Bool) (hU : U ≠ 16) (hk : k ≤ 2) {T : Data}
    (h : valid T 32 false true k) : fits T U s true k := by
  intro i n hn hi X hX
  rw [wide U s hU hk i X (by simp at hi; omega)]
  exact valid_eq h hn hi hX

end Book

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Rational scales and the 81-bit saturation bound for each moment.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
open Mean Pair54.Row Finset
open Live (population Pop)
open Live.ScoredOpening (Shape shape depth)
open Live.ScoredOpening.Collect (Series Frame Leaf unitAt point applyPrice apply_point point_add size)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 850000
set_option exponentiation.threshold 4096
attribute [local instance 10] Classical.propDecidable
variable {q U : ℕ} {a b : Marks q} {r s t : Bool}

namespace Book
open Live.ScoredOpening.GrossMoment (lookup lookup_div store)
variable {k x b : ℕ}

def scope (r : Bool) (x b : ℕ) : Prop :=
  if r then x+b ≤ 5 else b=0 ∧ x ≤ 7

theorem scope_le (h : scope r x b) : x+b ≤ 7 := by
  unfold scope at h
  split at h <;> omega

theorem scope_fits (h : scope r x b) {i : ℕ} (e : i ≤ b) : scope r x i := by
  cases r <;> simp [scope] at h ⊢ <;> omega

def charge (T : Data) (x : ℕ) (X R : Shape) :=
  min (2^81) (read T (tags (R-X)) x X)

theorem charge_limit (T : Data) (x : ℕ) : limited (charge T x) :=
  fun _ _ => min_le_left _ _

def rowDen (k x b : ℕ) := 16^(x+b)*512^(k+x)

theorem rowDen_pos (k x b : ℕ) : 0 < rowDen k x b := by unfold rowDen; positivity

theorem cap_limit (hk : k ≤ 2) (hx : x ≤ 7) :
    (1:ℚ) ≤ Fixed.val (512^(k+x)) (2^81) := by
  rw [Fixed.val,le_div_iff₀ (by positivity),one_mul]
  exact_mod_cast (pow_le_pow_right₀ (by decide : (1:ℕ) ≤ 512)
    (show k+x ≤ 9 by omega)).trans (by decide +kernel : (512:ℕ)^9 ≤ 2^81)

theorem price_limit (U : ℕ) (s : Bool) (hk : k ≤ 2) {j : Fin 15} (hj : j.val < 2)
    (i : ℕ) (X : Shape) (h : size X ≤ 7) :
    Live.ScoredOpening.price U s (·^k) hj (tagSet i) X ≤
      Fixed.val (512^(k+size X)) (lookup (store U s k j) (tagSet i) X).toNat := by
  rw [lookup_div U s hk hj _ _ h,Fixed.val,Nat.cast_pow,Nat.cast_ofNat]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast Int.self_le_toNat _

end Book

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Compare the average rank cost to its checked lookup value.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
open Mean Pair54.Row Finset
open Live (population Pop)
open Live.ScoredOpening (Shape shape depth)
open Live.ScoredOpening.Collect (Series Frame Leaf unitAt point applyPrice apply_point point_add size)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 850000
set_option exponentiation.threshold 4096
attribute [local instance 10] Classical.propDecidable
variable {q U : ℕ} {a b : Marks q} {r s t : Bool}

namespace Book
variable {k x b : ℕ}

theorem slot_le_one (r : Bool) (U : ℕ) (s : Bool) (k : ℕ) (a : Marks q) (z : Plan q) :
    slotAvg r U s k a z ≤ 1 := by
  refine le_trans ?_ (umean_const (Pool q) 1).le
  refine umean_mono fun b => ?_
  have h : 0 ≤ useAt r U s a 0 z b ∧ useAt r U s a 0 z b ≤ 1 := by
    cases r
    · rw [useAt,cond_false,← face_eq]; exact Live.portion_bounds _ _ _ _
    rw [useAt,cond_true,← leaf_eq]; exact Live.portion_bounds _ _ _ _
  exact pow_le_one₀ h.1 h.2

theorem slot_cap (r : Bool) (U : ℕ) (s : Bool) (hk : k ≤ 2) (a : Marks q) (z : Plan q)
    (e : 0 < population a 0) (h : scope r (population a 0) (population a 1)) :
    slotAvg r U s k a z ≤
      Fixed.val (512^(k+population a 0)) (expected U s r k
        (tags (levels (active a) z - levels (direct a) z)) (levels (direct a) z)) := by
  have B := scope_le h
  have C : size (levels (active a) z - levels (direct a) z) ≤ 4 := by
    rw [hidden_count]
    unfold scope at h
    split at h <;> omega
  have S : size (levels (direct a) z) ≤ 7 := by rw [level_count]; omega
  have L := price_limit U s hk (j:=turnNo r) (by cases r <;> decide)
    (tags (levels (active a) z - levels (direct a) z)) (levels (direct a) z) S
  rw [level_count,← tags_eq _ C] at L
  rw [expected,← tags_eq _ C]
  refine le_trans ?_ L
  cases r
  · have H : population a 1 = 0 := (show population a 1=0 ∧ population a 0≤7 from h).1
    have I := tags_size (levels (active a) z - levels (direct a) z)
    rw [hidden_count,H] at I
    rw [tags_eq _ C,show tags (levels (active a) z - levels (direct a) z) = 0 by omega,
      slot_first U s k a z e H]
    exact le_rfl
  exact slot_second U s k a z e

theorem slot_bound {T : Data} (ht : fits T U s r k) (hk : k ≤ 2) (a : Marks q) (z : Plan q)
    (e : 0 < population a 0) (h : scope r (population a 0) (population a 1)) :
    slotAvg r U s k a z ≤ Fixed.val (512^(k+population a 0))
      (charge T (population a 0) (levels (direct a) z) (levels (active a) z)) := by
  have I := tags_size (levels (active a) z - levels (direct a) z)
  rw [hidden_count] at I
  rw [charge,ht _ _ e (scope_fits h I) _ (level_count a z),min_def]
  split
  · have := scope_le h
    exact (slot_le_one _ _ _ _ _ _).trans (cap_limit hk (by omega))
  exact slot_cap _ _ _ hk _ _ e h

end Book

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. An opposite-half second target must have a direct visitor in its own half.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
open Mean Pair54.Row Finset
open Live (population Pop)
open Live.ScoredOpening (Shape shape depth)
open Live.ScoredOpening.Collect (Series Frame Leaf unitAt point applyPrice apply_point point_add size)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 850000
set_option exponentiation.threshold 4096
attribute [local instance 10] Classical.propDecidable
variable {q U : ℕ} {a b : Marks q} {r s t : Bool}

theorem reaches (x : ℕ) (h : x ∈ Icc 10 15) :
    ∃ j : Fin 4, 1 ≤ j.val ∧ agr 4 j.val 8 x ∧ ¬agr 4 (j.val+1) 8 x := by
  obtain ⟨hl,hu⟩ := mem_Icc.mp h
  interval_cases x <;> unfold agr <;> decide +kernel

theorem upper_depth {x j : ℕ} (hj : 1 ≤ j) (hj' : j < 4)
    (hx : x < 16) (e : agr 4 j 8 x) : depth x = 0 := by
  interval_cases j <;> norm_num [agr] at e <;> rw [depth,if_pos (by omega)]

theorem cannot_accept (a : Marks q) (z : Plan q)
    (e : population a 0 + population a 1 ≤ 5) (d : levels (direct a) z 0 = 0)
    (w : Live.ScoredOpening.Marks q 1) (u : Slot 1) :
    ¬ Live.accepts U s 1 a (8,z,w) u := by
  intro H
  have K : Icc 10 15 ⊆ (univ.filter (active a)).image (fun i => (z i).val) := by
    intro x h
    obtain ⟨j,hj,H1,H2⟩ := reaches x h
    rcases H.2 j.val j.isLt with ⟨i,hi,hu⟩ | ⟨_,p⟩
    · obtain ⟨k,_⟩ := hu.resolve_right (by simp)
      have v : depth (z i).val = 0 := upper_depth hj j.isLt (z i).isLt k
      have m : 0 < levels (direct a) z 0 :=
        card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hi⟩,v⟩⟩
      omega
    obtain ⟨i,hi,k⟩ := p x (Nat.lt_succ_of_le (mem_Icc.mp h).2) H1 H2
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩,k⟩
  have h : (Icc 10 15 : Finset ℕ).card ≤ total (active a) :=
    (card_le_card K).trans card_image_le
  rw [active_size,Nat.card_Icc] at h
  omega

theorem no_eight (a : Marks q) (v : Row q)
    (e : population a 0 + population a 1 ≤ 5) (d : levels (direct a) (whereOn v) 0 = 0) :
    ticket true U s a 8 v = 0 := by
  rw [ticket,useAt,cond_true,← leaf_eq]
  simp only [Live.portion,umean]
  rw [sum_eq_zero,zero_div]
  intro u _
  exact if_neg (cannot_accept _ _ e d _ _)

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Bound each conditional rank moment by a single table field.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
open Mean Pair54.Row Finset
open Live (population Pop)
open Live.ScoredOpening (Shape shape depth)
open Live.ScoredOpening.Collect (Series Frame Leaf unitAt point applyPrice apply_point point_add size)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 850000
set_option exponentiation.threshold 4096
attribute [local instance 10] Classical.propDecidable
variable {q U : ℕ} {a b : Marks q} {r s t : Bool}

namespace Book
variable {k : ℕ}

def gated (f : Bool) (X : Shape) := cond f (Nat.beq (X 0) 0) false

def quoted (T : Data) (x : ℕ) (f : Bool) (X R : Shape) :=
  if gated f X then 0 else charge T x X R

theorem quote_limit (T : Data) (x : ℕ) (f : Bool) : limited (quoted T x f) := by
  intro X R
  rw [quoted]
  split
  · exact Nat.zero_le _
  exact charge_limit _ _ _ _

def levy (T : Data) (r f : Bool) (x h : ℕ) (y : Spot) (p : Pop) :=
  field r y x h (quoted T x f) p

def bill (r : Bool) (U : ℕ) (s : Bool) (k : ℕ) (a : Marks q)
    (f : Bool) (y : Spot) (p : Pop) (v : Row q) :=
  if listener r y a (whereOn v) = p then
    if gated f (levels (direct a) (whereOn v)) then 0 else ticket r U s a 0 v ^ k
  else 0

theorem bill_nn (r : Bool) (U : ℕ) (s : Bool) (k : ℕ) (a : Marks q)
    (f : Bool) (y : Spot) (p : Pop) (v : Row q) :
    0 ≤ bill r U s k a f y p v := by
  unfold bill
  split_ifs <;> first | exact le_rfl | exact pow_nonneg (ticket_nn _ _ _ _ _ _) _

theorem bill_le {T : Data} (ht : fits T U s r k) (hk : k ≤ 2) (a : Marks q)
    (e : 0 < population a 0) (h : scope r (population a 0) (population a 1))
    (f : Bool) (y : Spot) (p : Pop) (hp : small p) :
    umean (Row q) (bill r U s k a f y p) ≤
      Fixed.val (rowDen k (population a 0) (population a 1))
        (levy T r f (population a 0) (population a 1) y p) := by
  have E (m n v : ℚ) : m / (n*v) = m / n * v⁻¹ := by simp [div_eq_mul_inv,mul_assoc,mul_comm]
  rw [← umean_equiv (combine q),umean_prod,Fixed.val,rowDen,Nat.cast_mul,E,
    Nat.cast_pow,Nat.cast_ofNat,levy,← field_mean r y a (scope_le h) (quote_limit _ _ _) hp,
    ← umean_mul_right]
  refine umean_mono fun z => ?_
  rw [← div_eq_mul_inv]
  change (umean (Pool q) fun b => if listener r y a z = p then
    if gated f (levels (direct a) z) then 0 else useAt r U s a 0 z b ^ k else 0) ≤ _
  rw [entry,record]
  dsimp only
  by_cases L : listener r y a z = p
  · by_cases G : gated f (levels (direct a) z) = true
    · simp [L,G,quoted,umean_const]
    simp only [if_pos L,if_neg G,quoted]
    exact slot_bound ht hk _ _ e h
  simp [L,umean_const]

end Book

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Pool several target labels in one packed conditional law.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
open Mean Pair54.Row Finset
open Live (population Pop)
open Live.ScoredOpening (Shape shape depth)
open Live.ScoredOpening.Collect (Series Frame Leaf unitAt point applyPrice apply_point point_add size)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 850000
set_option exponentiation.threshold 4096
attribute [local instance 10] Classical.propDecidable
variable {q U : ℕ} {a b : Marks q} {r s t : Bool}

namespace Book

def bundle (T : Data) (r f : Bool) (x h : ℕ) (S : Finset Spot) (u : ℕ) :=
  ∑ y ∈ S, packed r y x h (quoted T x f) u

theorem pooled_limit (T : Data) (r f : Bool) (x h : ℕ) (e : x+h ≤ 7)
    (S : Finset Spot) (u : ℕ) (a : Marks (x+h)) :
    (∑ y ∈ S, ∑ z : Plan (x+h),
      weightAt (quoted T x f) u (record r y a z)) < 2^128 := by
  refine lt_of_le_of_lt (sum_le_sum (g:=fun _ => 16^(x+h)*2^81) fun y _ => ?_) ?_
  · refine (sum_le_sum (g:=fun _ => 2^81) fun z _ => ?_).trans_eq ?_
    · unfold weightAt
      split
      · exact quote_limit _ _ _ _ _
      exact Nat.zero_le _
    rw [sum_const,card_univ,smul_eq_mul,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
    rfl
  rw [sum_const,smul_eq_mul]
  have K : S.card ≤ 16 := card_le_univ _
  exact lt_of_le_of_lt (Nat.mul_le_mul K (Nat.mul_le_mul_right _ (pow_le_pow_right₀ (by decide) e)))
    (by decide +kernel)

theorem bundle_fields (T : Data) (r f : Bool) (x h : ℕ) (e : x+h ≤ 7)
    (S : Finset Spot) (p : Pop) :
    Live.End.field 128 (bundle T r f x h S (p 0)) (position p) =
      ∑ y ∈ S, levy T r f x h y p := by
  obtain ⟨a,E⟩ := Live.Axis.state_exists x h
  let v (y : Spot) (z : Plan (x+h)) := weightAt (quoted T x f) (p 0) (record r y a z)
  let g (y : Spot) (z : Plan (x+h)) := indexAt (record r y a z)
  have B : (∑ yz ∈ S ×ˢ univ, v yz.1 yz.2) < 2^128 := by
    rw [sum_product]
    exact pooled_limit _ _ _ _ _ e S _ _
  have K := Live.End.field_sum _ _ (fun yz => g yz.1 yz.2) _ B (position p)
  rw [sum_product,sum_product] at K
  simp only [bundle,levy,field,packed_sum r _ x h _ _ a E]
  rw [K]
  refine sum_congr rfl fun y _ => ?_
  exact (Live.End.field_sum _ _ _ _ (packed_limit (quote_limit _ _ _) r y (p 0) a e) _).symm

end Book

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Share label histograms with identical projected coordinates.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
open Mean Pair54.Row Finset
open Live (population Pop)
open Live.ScoredOpening (Shape shape depth)
open Live.ScoredOpening.Collect (Series Frame Leaf unitAt point applyPrice apply_point point_add size)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4100000
set_option exponentiation.threshold 4096
attribute [local instance 10] Classical.propDecidable
variable {q U : ℕ} {a b : Marks q} {r s t : Bool}

namespace Book

def representative (r : Bool) (x : Spot) : Spot :=
  if r then ![0,1,2,2,4,4,4,4,8,9,10,10,12,12,12,12] x
  else ![0,1,2,2,4,5,6,6,8,9,10,10,8,9,10,10] x

theorem digits : ∀ (r : Bool) (x : Spot) (j : Fin 5),
    digit r x j = digit r (representative r x) j := by
  decide +kernel

theorem packed_at (r : Bool) (y : Spot) (x h : ℕ) (w : Shape → Shape → ℕ) (u : ℕ) :
    packed r y x h w u = packed r (representative r y) x h w u := by
  have E : digit r y = digit r (representative r y) := funext (digits r y)
  simp only [packed,weightedWord,word,E]

def locations (r : Bool) (k : ℕ) : Finset Spot :=
  if k < 16 then {Fin.ofNat 16 k}
  else if k = 16 then univ.filter fun y : Spot => y.val % width r ≠ 0
  else univ.filter fun y : Spot => y ≠ 0 ∧ y.val % width r = 0

theorem locations_single (r : Bool) (y : Spot) : locations r y.val = {y} := by
  rw [locations,if_pos (show y.val < 16 from y.isLt)]
  congr 1
  apply Fin.ext
  exact Nat.mod_eq_of_lt y.isLt

def label (l : Bool) := cond l (17:ℕ) 16

theorem locations_zone (r l : Bool) : locations r (label l) = zone r l := by
  ext y
  cases l <;> simp [locations,label,zone_member,toward]

def atTarget (T : Data) (r f : Bool) (x h k u : ℕ) :=
  ∑ y ∈ locations r k, packed r (representative r y) x h (quoted T x f) u

theorem atTarget_eq (T : Data) (r f : Bool) (x h k u : ℕ) :
    atTarget T r f x h k u = bundle T r f x h (locations r k) u :=
  sum_congr rfl fun y _ => (packed_at _ y _ _ _ _).symm

end Book

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Gather all target labels at each total histogram before reading its rank.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
open Mean Pair54.Row Finset
open Live (population Pop)
open Live.ScoredOpening (Shape shape depth)
open Live.ScoredOpening.Collect (Series Frame Leaf unitAt point applyPrice apply_point point_add size)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 850000
set_option exponentiation.threshold 4096
attribute [local instance 10] Classical.propDecidable
variable {q U : ℕ} {a b : Marks q} {r s t : Bool}

namespace Book
open Live.ScoredOpening.Collect.Band (census census_eq)

theorem census_sum (n : ℕ) {I : Type} (S : Finset I) (f : I → Shape → ℕ) :
    (∑ i ∈ S, census n (f i)) = census n fun X => ∑ i ∈ S, f i X := by
  simp only [census_eq,Live.ScoredOpening.Collect.Terms.enumerateN,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun c _ => ?_
  rw [sum_comm]

def words (r : Bool) (k : ℕ) (R : Shape) :=
  ∑ y ∈ locations r k, word r (representative r y) R

def collect (r : Bool) (k : ℕ) (R : Shape) :=
  Pair54.Flow.force (R 0) fun a =>
  Pair54.Flow.force (R 1) fun b =>
  Pair54.Flow.force (R 2) fun c =>
  Pair54.Flow.force (R 3) fun d =>
  Pair54.Flow.force (R 4) fun e =>
    words r k ![a,b,c,d,e]

theorem collect_eq (r : Bool) (k : ℕ) (R : Shape) :
    collect r k R = words r k R := by
  simp only [collect,Live.Radix.force_eq]
  exact congrArg (words r k) (funext fun j => by fin_cases j <;> rfl)

def aggregated (T : Data) (r f : Bool) (x h k u : ℕ) :=
  census x fun X => census h fun Y =>
    let R := X+Y
    if Nat.beq (R 4) u then Nat.mul (collect r k R) (quoted T x f X R) else 0

theorem aggregated_eq (T : Data) (r f : Bool) (x h k u : ℕ) :
    aggregated T r f x h k u = atTarget T r f x h k u := by
  unfold atTarget packed
  rw [census_sum]
  simp only [census_sum,aggregated,collect_eq,words,Nat.mul_eq,Nat.beq_eq,weightedWord,
    sum_mul]
  refine congrArg (census x) (funext fun X => congrArg (census h) (funext fun Y => ?_))
  by_cases H : (X + Y) 4 = u <;> simp [H]

end Book

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Read a pooled entry from the sparse verified rows.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
open Mean Pair54.Row Finset
open Live (population Pop)
open Live.ScoredOpening (Shape shape depth)
open Live.ScoredOpening.Collect (Series Frame Leaf unitAt point applyPrice apply_point point_add size)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 850000
set_option exponentiation.threshold 4096
attribute [local instance 10] Classical.propDecidable
variable {q U : ℕ} {a b : Marks q} {r s t : Bool}

namespace Book

abbrev BatchRows := List (List (List (List ℕ)))

def expand : List ℕ → ℕ
  | [] => 0
  | v::l => Nat.add (Nat.shiftLeft (Nat.div v 512) (Nat.mul 128 (Nat.mod v 512))) (expand l)

def index (r : Bool) (x h : ℕ) :=
  if r then Nat.add (choose2 (Nat.sub (Nat.add x h) 1)) h else Nat.sub x 1

def sparse (L : BatchRows) (r : Bool) (x h k u : ℕ) :=
  ((L.getD k []).getD (index r x h) []).getD u []

def pull (L : BatchRows) (r : Bool) (x h k u : ℕ) :=
  expand (sparse L r x h k u)

def value (L : BatchRows) (r : Bool) (x h k : ℕ) (p : Pop) :=
  Live.End.field 128 (pull L r x h k (p 0)) (position p)

def gate (r : Bool) (k : ℕ) := r && Nat.beq k 17

def sameRow (T : Data) (L : BatchRows) (r : Bool) (x h k : ℕ) :=
  (List.range (x+h+1)).all fun u => Nat.beq (pull L r x h k u)
    (aggregated T r (gate r k) x h k u) && Nat.ble (sparse L r x h k u).sum (2^126)

def validRows (T : Data) (L : BatchRows) (r : Bool) (k : ℕ) :=
  ∀ x h, 0 < x → scope r x h → sameRow T L r x h k = true

theorem row_ok {T : Data} {L : BatchRows} {x h k : ℕ} (H : validRows T L r k)
    (e : 0 < x) (h₁ : scope r x h) (p : Pop) (p₀ : p 0 ≤ x+h) :
    value L r x h k p =
      ∑ y ∈ locations r k, levy T r (gate r k) x h y p := by
  have E := List.all_eq_true.mp (H x h e h₁) (p 0) (List.mem_range.mpr (by omega))
  simp only [Bool.and_eq_true,Nat.beq_eq] at E
  have J : pull L r x h k (p 0) = aggregated T r (gate r k) x h k (p 0) :=
    E.1
  rw [value,J,aggregated_eq,atTarget_eq,bundle_fields _ _ _ _ _ (scope_le h₁)]

end Book

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Reduce joint occupancy checks to individual active sizes.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
open Mean Pair54.Row Finset
open Live (population Pop)
open Live.ScoredOpening (Shape shape depth)
open Live.ScoredOpening.Collect (Series Frame Leaf unitAt point applyPrice apply_point point_add size)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 850000
set_option exponentiation.threshold 4096
attribute [local instance 10] Classical.propDecidable
variable {q U : ℕ} {a b : Marks q} {r s t : Bool}

namespace Book

def lineCheck (T : Data) (L : BatchRows) (r : Bool) (k d : ℕ) :=
  (List.range (cond r (d+1) 1)).all fun h =>
    sameRow T L r (d+1-h) h k

theorem line_ok {T : Data} {L : BatchRows} {k : ℕ}
    (H : ∀ d, d < cond r 5 7 → lineCheck T L r k d = true) :
    validRows T L r k := by
  intro x h hx hs
  have K : x+h-1 < cond r 5 7 := by
    cases r <;> simp [scope] at hs ⊢ <;> omega
  have E : h < cond r (x+h-1+1) 1 := by
    cases r <;> simp [scope] at hs ⊢ <;> omega
  have J := List.all_eq_true.mp (H (x+h-1) K) h (List.mem_range.mpr E)
  rw [show x+h-1+1-h = x by omega] at J
  exact J

theorem zone_ok {T : Data} {L : BatchRows} (H : validRows T L r 16)
    (J : validRows T L r 17) (l : Bool) : validRows T L r (label l) := by
  cases l
  · exact H
  exact J

end Book

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
