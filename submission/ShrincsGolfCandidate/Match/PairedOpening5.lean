import ShrincsGolfCandidate.Match.PairedOpening4
set_option debug.skipKernelTC true

-- 2026-12-18, Kasimir. Only the coordinates selected by
-- the CDF face vary. Other coordinates take their upper value.
namespace Pair54.Row.Live.ScoredOpening.Collect
open ShrincsGolfCandidate.CodeW Finset Function
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1400000

def OnFace (C : Grid) (J : Finset ℕ) (n : ℕ) (w : Grid) :=
  ∀ i < n, w i ≤ C i ∧ (i ∉ J → w i = C i)

theorem face_ext (C : Grid) (J : Finset ℕ) (n : ℕ) (f g : Grid → ℤ)
    (h : ∀ w, OnFace C J n w → f w = g w) :
    Poly.face C J n f = Poly.face C J n g := by
  induction n generalizing f g with
  | zero => exact h 0 (fun _ hi => False.elim (Nat.not_lt_zero _ hi))
  | succ n ih =>
    have H (x : ℕ) (hx : x ≤ C n) (hy : n ∉ J → x = C n) :
        Poly.face C J n (fun u => f (update u n x)) =
          Poly.face C J n (fun u => g (update u n x)) := by
      refine ih _ _ fun w hw => h _ ?_
      intro i hi
      by_cases e : i = n
      · rw [e,update_self]
        exact ⟨hx,hy⟩
      rw [update_of_ne e]
      exact hw i (by omega)
    rw [Poly.face,Poly.face]
    split
    next hn =>
      exact sum_congr rfl fun x hx => H x (mem_range.mp hx).le (fun e => False.elim (e hn))
    · exact H _ le_rfl (fun _ => rfl)

variable {r : Fin 15} {U : ℕ} {s : Bool} {J : Finset ℕ} {w : Grid}

theorem feasible_at {n : Shape} (h : feasible J n = true) (d : Fin 5) (hd : d.val ∈ J) :
    n d = 0 := by
  rw [feasible,List.all_eq_true] at h
  have E := h d (by simp)
  rwa [if_pos hd,Nat.beq_eq] at E

theorem shared_pay (hw : OnFace (Head.cap U s r) J 4 w)
    (j : ℕ) (hj : j < 4) (ha : j ∉ J) (hb : j+1 ∉ J) :
    Head.pay U s r J w j = Head.pay U s r J w (j+1) := by
  rw [Head.pay,Head.pay,if_neg ha,if_neg hb]
  apply congrArg (Head.readAt U s r)
  funext i
  by_cases h : i = j
  · subst i
    simp [(hw j hj).2 ha]
  · have H : i < j + 1 ↔ i < j := by omega
    simp only [H]

theorem fixed_pay (U : ℕ) (s : Bool) (hr : r.val < 2)
    (J : Finset ℕ) (w : Grid) (ha : 0 ∉ J) : Head.pay U s r J w 0 = 512 := by
  rw [Head.pay,if_neg ha]
  simpa only [Nat.not_lt_zero,if_false] using (Head.tight U s hr).1

end
end Pair54.Row.Live.ScoredOpening.Collect

-- 2026-12-18, Kasimir. Recover the five factors from
-- one fixed value and the two pairs of adjacent coordinates.
namespace Pair54.Row.Live.ScoredOpening.Collect
open ShrincsGolfCandidate.CodeW Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1400000

def pairX (U : ℕ) (s : Bool) (r : Fin 15) (J : Finset ℕ) (w : Grid) :=
  if 1 ∈ J then Head.pay U s r J w 2 else Head.pay U s r J w 1

variable {U : ℕ} {s : Bool} {r : Fin 15} {w : Grid} {J : Finset ℕ} {n : Shape}

theorem left_pair (hw : OnFace (Head.cap U s r) J 4 w) (hf : feasible J n = true) :
    (Head.pay U s r J w 1:ℤ)^n 1 * (Head.pay U s r J w 2:ℤ)^n 2 =
      (pairX U s r J w:ℤ)^(n 1+n 2) := by
  rw [pairX,pow_add]
  by_cases h : 1 ∈ J
  · rw [if_pos h,feasible_at hf 1 h,pow_zero,pow_zero]
  rw [if_neg h]
  by_cases h' : 2 ∈ J
  · rw [feasible_at hf 2 h',pow_zero,pow_zero]
  rw [shared_pay hw 1 (by decide) h h']

theorem right_pair (hw : OnFace (Head.cap U s r) J 4 w) (hf : feasible J n = true)
    (hj : 4 ∉ J) :
    (Head.pay U s r J w 3:ℤ)^n 3 * (Head.pay U s r J w 4:ℤ)^n 4 =
      (Head.pay U s r J w 4:ℤ)^(n 3+n 4) := by
  rw [pow_add]
  by_cases h : 3 ∈ J
  · rw [feasible_at hf 3 h,pow_zero,pow_zero]
  rw [shared_pay hw 3 (by decide) h hj]

theorem pair_formula (hw : OnFace (Head.cap U s r) J 4 w) (hf : feasible J n = true)
    (hj : 4 ∉ J) (hr : r.val < 2) :
    ∏ d, (Head.pay U s r J w d.val:ℤ)^n d =
      512^n 0 * ((pairX U s r J w:ℤ)^(n 1+n 2) * (Head.pay U s r J w 4:ℤ)^(n 3+n 4)) := by
  have E : (Head.pay U s r J w 0:ℤ)^n 0 = 512^n 0 := by
    by_cases h : 0 ∈ J
    · rw [feasible_at hf 0 h,pow_zero,pow_zero]
    rw [fixed_pay U s hr J w h,Nat.cast_ofNat]
  let g d := (Head.pay U s r J w d:ℤ)
  rw [Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_one]
  change g 0 ^ n 0 * (g 1 ^ n 1 * (g 2 ^ n 2 * (g 3 ^ n 3 * g 4 ^ n 4))) = _
  rw [← mul_assoc (g 1 ^ n 1),← left_pair hw hf,← right_pair hw hf hj,← E]

end
end Pair54.Row.Live.ScoredOpening.Collect

-- 2026-12-18, Kasimir. Bound the 64 signed moments
-- independently, including the otherwise unused high degrees.
namespace Pair54.Row.Live.ScoredOpening.Collect
open ShrincsGolfCandidate.CodeW Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 5000

variable {U : ℕ} {s : Bool} {r : Fin 15} {w : Grid} {J : Finset ℕ}

theorem bounded_read (hr : r.val < 2)
    (hw : ∀ i < 4, w i ≤ Head.cap U s r i) :
    Head.readAt U s r w = ranksBelow U s r w :=
  (Head.read_rank U s hr w fun i => lt_of_le_of_lt (hw i.val i.isLt)
    (Head.cap_size U s r i)).symm

theorem bounded_pay (hr : r.val < 2) (hw : OnFace (Head.cap U s r) J 4 w) (j : ℕ) :
    Head.pay U s r J w j ≤ 512 := by
  unfold Head.pay
  split
  · exact Nat.zero_le _
  rw [bounded_read hr]
  · exact (card_le_univ _).trans (Poly.sizes hr).1.le
  · intro i hi
    split
    · exact (hw i hi).1
    · exact le_rfl

def delta1 (U : ℕ) (s : Bool) (r : Fin 15) (w : Grid) :=
  Poly.delta (Head.cap U s r) 4 (fun v => Head.wgt 1 (Head.readAt U s r v)) w

theorem delta1_bound (hr : r.val < 2) (hw : OnFace (Head.cap U s r) J 4 w) :
    |delta1 U s r w| ≤ 2^3790 := by
  let C := Head.cap U s r
  let f (b : Fin 24) (u : Grid) := mark b (ranksBelow U s r u)
  have E : delta1 U s r w = packed (fun b => Poly.delta C 4 (f b) w) := by
    rw [← delta_packed C 4 f]
    refine Head.delta_ext C C w 4 (fun _ _ => rfl) (fun i hi => (hw i hi).1) _ _ ?_
    intro u hu
    rw [bounded_read hr hu]
    exact (packed_wgt _).symm
  rw [E,packed]
  refine le_trans (abs_sum_le_sum_abs _ _) ?_
  refine le_trans (sum_le_sum (g:=fun _ => (2:ℤ)^(164*23)*8192) fun i _ => ?_) ?_
  · rw [abs_mul,abs_pow,abs_of_pos (by decide : (0:ℤ) < 2)]
    exact mul_le_mul (pow_le_pow_right₀ (by decide) (Nat.mul_le_mul_left 164 (show i.val ≤ 23 by omega)))
      (delta_bound C i U s hr w) (abs_nonneg _) (by positivity)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  decide +kernel

theorem face_cap (hr : r.val < 2) (f : Grid → ℤ) {m : ℤ} (hm : 0 ≤ m)
    (h : ∀ w, OnFace (Head.cap U s r) J 4 w → |f w| ≤ m) :
    |Poly.face (Head.cap U s r) J 4 f| ≤ 10^4 * m := by
  classical
  let C := Head.cap U s r
  let g (w : Grid) := if OnFace C J 4 w then f w else 0
  have hc : ∀ i < 4, C i + 1 ≤ 10 := by
    intro i hi
    have := small_edge U s hr i hi
    rwa [Head.edge_eq U s hr i hi] at this
  rw [face_ext C J 4 f g (fun w hw => (if_pos hw).symm),Poly.face_eq]
  refine box_bound C hc 4 le_rfl _ _ hm ?_
  intro w
  dsimp only [g]
  split_ifs with h₁ h₂
  · exact h w h₂
  all_goals simpa only [abs_zero] using hm

end
end Pair54.Row.Live.ScoredOpening.Collect

-- 2026-12-18, Kasimir. Pack all 64 mixed coefficients
-- into one signed word, with eight exponents on each axis.
namespace Pair54.Row.Live.ScoredOpening.Collect
open ShrincsGolfCandidate.CodeW Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1600000

def tensor (K : ℤ) (f : ℕ → ℕ → ℤ) :=
  word (K^8) 8 fun j => word K 8 fun i => f i j

theorem word_nonneg (K : ℤ) (hK : 0 < K) (m : ℕ) (f : ℕ → ℤ)
    (h : ∀ i < m, 0 ≤ f i ∧ f i < K) :
    0 ≤ word K m f ∧ word K m f < K^m := by
  induction m generalizing f with
  | zero => simp [word]
  | succ m ih =>
    rw [word_succ,pow_succ']
    have A := h 0 (by omega)
    have B := ih (fun i => f (i+1)) (fun i hi => h (i+1) (by omega))
    have L := mul_nonneg hK.le B.1
    have H := mul_le_mul_of_nonneg_left (show word K m (fun i => f (i+1)) + 1 ≤ K^m by omega) hK.le
    rw [mul_add,mul_one] at H
    omega

theorem tensor_add (K : ℤ) (f g : ℕ → ℕ → ℤ) :
    tensor K f + tensor K g = tensor K (fun i j => f i j + g i j) := by
  simp only [tensor,word,mul_add,sum_add_distrib]

def unpack2 (K A x : ℤ) (i j : ℕ) :=
  read K (read (K^8) (x + tensor K (fun _ _ => A)) j) i - A

theorem unpack2_eq {K A : ℤ} (hK : 0 < K) (hA : 2*A < K) (f : ℕ → ℕ → ℤ)
    (h : ∀ i < 8, ∀ j < 8, |f i j| ≤ A) {i j : ℕ} (hi : i < 8) (hj : j < 8) :
    unpack2 K A (tensor K f) i j = f i j := by
  have E (j : ℕ) (hj : j < 8) (i : ℕ) (hi : i < 8) :
      0 ≤ f i j + A ∧ f i j + A < K := by
    have := abs_le.mp (h i hi j hj)
    omega
  rw [unpack2,tensor_add,tensor]
  rw [read_word (pow_pos hK 8) _ (fun j hj => word_nonneg K hK 8 _ (E j hj)) hj,
    read_word hK _ (E j hj) hi,add_sub_cancel_right]

def raiseEight (x : ℕ) :=
  let p := Nat.mul x x
  let q := Nat.mul p p
  Nat.mul (Nat.add 1 x) (Nat.mul (Nat.add 1 p) (Nat.add 1 q))

theorem raiseEight_eq (x : ℕ) :
    (raiseEight x : ℤ) = ∑ i ∈ range 8, (x:ℤ)^i := by
  simp only [raiseEight,Nat.mul_eq,Nat.add_eq,Nat.cast_mul,Nat.cast_add,Nat.cast_one,
    sum_range_succ,sum_range_zero]
  ring

def tower (K x y : ℕ) :=
  Nat.mul (raiseEight (Nat.mul (Nat.pow K 8) y)) (raiseEight (Nat.mul K x))

theorem tower_eq (K x y : ℕ) (u : ℤ) :
    u * (tower K x y:ℤ) = tensor K (fun i j => u*((x:ℤ)^i * (y:ℤ)^j)) := by
  simp only [tower,Nat.mul_eq,Nat.pow_eq,Nat.cast_mul,raiseEight_eq,Nat.cast_pow,
    tensor,word,mul_pow,sum_mul_sum]
  simp only [mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

end
end Pair54.Row.Live.ScoredOpening.Collect

-- 2026-12-18, Kasimir. Transpose the linear face operation
-- past each radix sum, then evaluate one tower at each grid point.
namespace Pair54.Row.Live.ScoredOpening.Collect
open ShrincsGolfCandidate.CodeW Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1400000

theorem face_word (C : Grid) (J : Finset ℕ) (n : ℕ) (K : ℤ)
    (F : ℕ → Grid → ℤ) :
    word K 8 (fun i => Poly.face C J n (F i)) =
      Poly.face C J n fun w => word K 8 (fun i => F i w) := by
  induction n generalizing F with
  | zero => rfl
  | succ n ih =>
    simp only [Poly.face]
    by_cases h : n ∈ J
    · simp only [h,if_true]
      have E (i : ℕ) := ih (fun j u => F j (Function.update u n i))
      simp only [word,mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun i _ => E i
    · simp only [if_neg h]
      exact ih (fun j u => F j (Function.update u n (C n)))

theorem face_factor (C : Grid) (J : Finset ℕ) (n : ℕ) (k : ℤ)
    (F : Grid → ℤ) :
    k * Poly.face C J n F = Poly.face C J n (fun w => k*F w) := by
  induction n generalizing F with
  | zero => rfl
  | succ n ih =>
    simp only [Poly.face]
    split
    · rw [mul_sum]
      exact sum_congr rfl fun i _ => ih (fun u => F (Function.update u n i))
    · exact ih (fun u => F (Function.update u n (C n)))

def faceCoeff (U : ℕ) (s : Bool) (r : Fin 15) (J : Finset ℕ) (i j : ℕ) :=
  Poly.face (Head.cap U s r) J 4 fun w =>
    delta1 U s r w * ((pairX U s r J w:ℤ)^i * (Head.pay U s r J w 4:ℤ)^j)

theorem face_tensor (U : ℕ) (s : Bool) (r : Fin 15) (J : Finset ℕ) (K : ℕ) :
    tensor K (faceCoeff U s r J) =
      Poly.face (Head.cap U s r) J 4 (fun w => delta1 U s r w *
        (tower K (pairX U s r J w) (Head.pay U s r J w 4):ℤ)) := by
  simp only [tower_eq,tensor,faceCoeff,face_word]

theorem face_formula (U : ℕ) (s : Bool) {r : Fin 15} (hr : r.val < 2)
    (J : Finset ℕ) (n : Shape) (hj : 4 ∉ J) (hf : feasible J n = true) :
    faceAmount U s r J n =
      512 ^ n 0 * faceCoeff U s r J (n 1 + n 2) (n 3 + n 4) := by
  rw [faceAmount_eq,faceCoeff,face_factor]
  refine face_ext _ _ _ _ _ fun w hw => ?_
  rw [pair_formula hw hf hj hr, mul_left_comm _ ((512:ℤ)^n 0)]
  rfl

end
end Pair54.Row.Live.ScoredOpening.Collect

-- 2026-12-18, Kasimir. One sweep over a face produces
-- all moments for every compatible occupancy shape.
namespace Pair54.Row.Live.ScoredOpening.Collect
open ShrincsGolfCandidate.CodeW Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 5000

def tick (U : ℕ) (s : Bool) (r : Fin 15) (J : Finset ℕ) (x y z l : ℕ) :=
  let f := Head.di U s r 1 x y z l
  let w := Head.quad x y z l
  if Nat.beq (f true) (f false) then (0 : ℤ)
  else Head.signed f * ↑(tower (Nat.pow 2 4096) (pairX U s r J w) (Head.pay U s r J w 4))

def vault (U : ℕ) (s : Bool) (r : Fin 15) (J : Finset ℕ) :=
  let c := Head.cap U s r
  Head.axis J c 3 fun l => Head.axis J c 2 fun z =>
    Head.axis J c 1 fun y => Head.axis J c 0 fun x => tick U s r J x y z l

theorem tick_eq (U : ℕ) (s : Bool) (r : Fin 15) (J : Finset ℕ) (w : Grid) :
    tick U s r J (w 0) (w 1) (w 2) (w 3) =
      delta1 U s r w * (tower (2^4096) (pairX U s r J w) (Head.pay U s r J w 4):ℤ) := by
  simp only [delta1,Head.wgt_eq,Head.diff_eq,← Head.diffN_eq,
    tick,Head.signed,Nat.beq_eq]
  split
  next h => rw [h,sub_self,zero_mul]
  · rfl

theorem vault_eq (U : ℕ) (s : Bool) (r : Fin 15) (J : Finset ℕ) :
    vault U s r J = tensor (2^4096) (faceCoeff U s r J) := by
  have E := face_tensor U s r J (2^4096)
  rw [Nat.cast_pow,Nat.cast_ofNat] at E
  rw [E]
  simp only [vault,Head.axis_eq,← tick_eq,Poly.face]
  rfl

theorem coeff_cap (U : ℕ) (s : Bool) {r : Fin 15} (hr : r.val < 2)
    (J : Finset ℕ) (i : ℕ) (hi : i < 8) (j : ℕ) (hj : j < 8) :
    |faceCoeff U s r J i j| ≤ 2^3940 := by
  unfold faceCoeff
  refine le_trans (face_cap hr _ (by positivity : 0 ≤ (2:ℤ)^3790*(512^7*512^7))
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
  exact mul_le_mul (delta1_bound hr hw)
    (mul_le_mul (H _ _ B hi) (H _ _ (bounded_pay hr hw 4) hj) (by positivity) (by positivity))
    (by positivity) (by positivity)

def faceTag (a : ℤ) (x y : ℕ) :=
  unpack2 (2^4096) (2^3940) a x y

theorem faceTag_eq (U : ℕ) (s : Bool) {r : Fin 15} (hr : r.val < 2)
    (J : Finset ℕ) {i j : ℕ} (hi : i < 8) (hj : j < 8) :
    faceTag (vault U s r J) i j = faceCoeff U s r J i j := by
  rw [faceTag,vault_eq]
  exact unpack2_eq (by positivity) (by decide +kernel) _ (coeff_cap U s hr J) hi hj

end
end Pair54.Row.Live.ScoredOpening.Collect

-- 2026-12-18, Kasimir. Any mask and any legal occupancy
-- shape reads the same sixteen per-book signed tables.
namespace Pair54.Row.Live.ScoredOpening.Collect
open ShrincsGolfCandidate.CodeW Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1600000

def fromVault (V : Finset ℕ → ℤ) (m : Finset ℕ) (n : Shape) :=
  Head.subs (fun J => if Disjoint J m then if feasible J n then
    (512:ℤ)^n 0 * faceTag (V J) (Nat.add (n 1) (n 2)) (Nat.add (n 3) (n 4))
    else 0 else 0) (List.range 4) ∅

theorem fromVault_eq (U : ℕ) (s : Bool) {r : Fin 15} (hr : r.val < 2)
    (m : Finset ℕ) (n : Shape) (hn : size n ≤ 7) :
    fromVault (vault U s r) m n = fastPrice U s r m n := by
  rw [fromVault,fastPrice,Head.subs_eq _ _ List.nodup_range,
    Head.subs_eq _ _ List.nodup_range,List.toFinset_range]
  rw [Terms.size_eq] at hn
  refine sum_congr rfl fun J hJ => ?_
  have hj : 4 ∉ J := fun h => (Nat.lt_irrefl 4) (mem_range.mp (mem_powerset.mp hJ h))
  simp only [union_empty,Nat.add_eq]
  split
  · split
    next hf =>
      rw [face_formula U s hr J n hj hf,faceTag_eq U s hr J (by omega) (by omega)]
    · rfl
  · rfl

end
end Pair54.Row.Live.ScoredOpening.Collect

-- 2026-12-18, Kasimir. Exchange the two coordinate pairs,
-- so that the first factor can be shared by the inner two axes.
namespace Pair54.Row.Live.ScoredOpening.Collect
open ShrincsGolfCandidate.CodeW Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1300000

def twoAxes (J : Finset ℕ) (C : Grid) (o : ℕ) (f : ℕ → ℕ → ℤ) :=
  Head.axis J C (o+1) fun y => Head.axis J C o fun x => f x y

theorem swapAxis (J : Finset ℕ) (C : Grid) (i j : ℕ) (f : ℕ → ℕ → ℤ) :
    Head.axis J C i (fun x => Head.axis J C j (f x)) =
    Head.axis J C j (fun y => Head.axis J C i (fun x => f x y)) := by
  by_cases a : i ∈ J <;> by_cases b : j ∈ J <;> simp only [Head.axis_eq,a,b,ite_true,ite_false]
  exact sum_comm

theorem axis_congr (J : Finset ℕ) (C : Grid) (i : ℕ)
    {f g : ℕ → ℤ} (h : ∀ x, f x = g x) :
    Head.axis J C i f = Head.axis J C i g := congrArg _ (funext h)

theorem swapTwo (J : Finset ℕ) (C : Grid) (i j : ℕ) (f : ℕ → ℕ → ℕ → ℤ) :
    Head.axis J C i (fun x => twoAxes J C j (f x)) =
    twoAxes J C j (fun u v => Head.axis J C i (fun x => f x u v)) := by
  refine Eq.trans (swapAxis J C i (j+1) (fun x v =>
    Head.axis J C j fun u => f x u v)) ?_
  exact axis_congr _ _ _ fun v => swapAxis J C i j (fun x u => f x u v)

theorem swapBlocks (J : Finset ℕ) (C : Grid) (f : ℕ → ℕ → ℕ → ℕ → ℤ) :
    twoAxes J C 2 (fun z l => twoAxes J C 0 (fun x y => f x y z l)) =
    twoAxes J C 0 (fun x y => twoAxes J C 2 (f x y)) := by
  refine Eq.trans (axis_congr J C 3 fun l =>
    swapTwo J C 2 0 (fun z x y => f x y z l)) ?_
  exact swapTwo J C 3 0 (fun l x y => Head.axis J C 2 fun z => f x y z l)

theorem base_mul (J : Finset ℕ) (C : Grid) (i : ℕ) (a : ℤ) (f : ℕ → ℤ) :
    Head.axis J C i (fun x => a*f x) = a*Head.axis J C i f := by
  rw [Head.axis_eq,Head.axis_eq]
  split
  · rw [mul_sum]
  · rfl

theorem block_mul (J : Finset ℕ) (C : Grid) (i : ℕ) (a : ℤ) (f : ℕ → ℕ → ℤ) :
    twoAxes J C i (fun x y => a*f x y) = a*twoAxes J C i f := by
  simp only [twoAxes,base_mul]

end
end Pair54.Row.Live.ScoredOpening.Collect

-- 2026-12-18, Kasimir. Reverse the table axes and
-- postpone the longer radix multiplication to the outer sweep.
namespace Pair54.Row.Live.ScoredOpening.Collect
open ShrincsGolfCandidate.CodeW Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 5000

def upperX (U : ℕ) (s : Bool) (r : Fin 15) (J : Finset ℕ) (x y : ℕ) :=
  raiseEight (Nat.shiftLeft (pairX U s r J (Head.quad x y 0 0)) 32768)

def lowerY (U : ℕ) (s : Bool) (r : Fin 15) (J : Finset ℕ) (x y z l : ℕ) :=
  let f := Head.di U s r 1 x y z l
  if Nat.beq (f true) (f false) then (0 : ℤ)
  else Head.signed f *
    ↑(raiseEight (Nat.shiftLeft (Head.pay U s r J (Head.quad x y z l) 4) 4096))

def turned (U : ℕ) (s : Bool) (r : Fin 15) (J : Finset ℕ) :=
  let C := Head.cap U s r
  twoAxes J C 0 fun x y => (upperX U s r J x y:ℤ) * twoAxes J C 2 (lowerY U s r J x y)

theorem tower_flip (x y : ℕ) :
    tower (2^4096) y x =
      raiseEight (Nat.shiftLeft x 32768) * raiseEight (Nat.shiftLeft y 4096) := by
  simp only [tower,Nat.mul_eq,Nat.pow_eq,Head.shl,← pow_mul]
  rw [show 4096 * 8 = 32768 by decide,mul_comm x,mul_comm y]

theorem flipped_entry (U : ℕ) (s : Bool) (r : Fin 15) (J : Finset ℕ) (w : Grid) :
    delta1 U s r w * (tower (2^4096) (Head.pay U s r J w 4) (pairX U s r J w):ℤ) =
      (upperX U s r J (w 0) (w 1):ℤ) * lowerY U s r J (w 0) (w 1) (w 2) (w 3) := by
  simp only [tower_flip,Nat.cast_mul,delta1,Head.wgt_eq,Head.diff_eq,← Head.diffN_eq,
    upperX,lowerY,Head.signed,Nat.beq_eq]
  split
  next h => rw [h,sub_self,zero_mul,mul_zero]
  · rw [mul_left_comm]
    rfl

theorem flip_tensor (U : ℕ) (s : Bool) (r : Fin 15) (J : Finset ℕ) (K : ℕ) :
    tensor K (fun i j => faceCoeff U s r J j i) =
      Poly.face (Head.cap U s r) J 4 (fun w => delta1 U s r w *
        (tower K (Head.pay U s r J w 4) (pairX U s r J w):ℤ)) := by
  simp only [tower_eq,tensor,faceCoeff,face_word]
  refine congrArg (Poly.face _ _ _) ?_
  funext w
  refine congrArg (word _ _) ?_
  funext i
  refine congrArg (word _ _) ?_
  funext j
  rw [mul_comm (_^i) (_^j)]

theorem turned_eq (U : ℕ) (s : Bool) (r : Fin 15) (J : Finset ℕ) :
    turned U s r J = tensor (2^4096) (fun i j => faceCoeff U s r J j i) := by
  have E := flip_tensor U s r J (2^4096)
  rw [Nat.cast_pow,Nat.cast_ofNat] at E
  let C := Head.cap U s r
  let f (x y z l : ℕ) := (upperX U s r J x y:ℤ)*lowerY U s r J x y z l
  refine Eq.trans ?_ E.symm
  refine Eq.trans ?_ (Eq.trans (swapBlocks J C f).symm ?_)
  · simp only [f,turned,block_mul,C]
  · simp only [twoAxes,Head.axis_eq,flipped_entry,Poly.face]
    rfl

theorem turned_entry (U : ℕ) (s : Bool) {r : Fin 15} (hr : r.val < 2)
    (J : Finset ℕ) {i j : ℕ} (hi : i < 8) (hj : j < 8) :
    faceTag (turned U s r J) j i = faceCoeff U s r J i j := by
  rw [faceTag,turned_eq]
  exact unpack2_eq (by positivity) (by decide +kernel) _
    (fun a ha b hb => coeff_cap U s hr J b hb a ha) hj hi

end
end Pair54.Row.Live.ScoredOpening.Collect

-- 2026-12-18, Kasimir. Use the transposed sweep to recover
-- the signed scores for a single occupancy shape and mask.
namespace Pair54.Row.Live.ScoredOpening.Collect
open ShrincsGolfCandidate.CodeW Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1600000

def fromTurn (V : Finset ℕ → ℤ) (m : Finset ℕ) (n : Shape) :=
  Head.subs (fun J => if Disjoint J m then if feasible J n then
    (512:ℤ)^n 0 * faceTag (V J) (Nat.add (n 3) (n 4)) (Nat.add (n 1) (n 2))
    else 0 else 0) (List.range 4) ∅

theorem fromTurn_eq (U : ℕ) (s : Bool) {r : Fin 15} (hr : r.val < 2)
    (m : Finset ℕ) (n : Shape) (hn : size n ≤ 7) :
    fromTurn (turned U s r) m n = fastPrice U s r m n := by
  rw [fromTurn,fastPrice,Head.subs_eq _ _ List.nodup_range,
    Head.subs_eq _ _ List.nodup_range,List.toFinset_range]
  rw [Terms.size_eq] at hn
  refine sum_congr rfl fun J hJ => ?_
  have hj : 4 ∉ J := fun h => (Nat.lt_irrefl 4) (mem_range.mp (mem_powerset.mp hJ h))
  simp only [union_empty,Nat.add_eq]
  split
  · split
    next hf =>
      rw [face_formula U s hr J n hj hf,turned_entry U s hr J (by omega) (by omega)]
    · rfl
  · rfl

end
end Pair54.Row.Live.ScoredOpening.Collect

-- 2026-12-18, Kasimir. Three large faces restrict
-- both intermediate coordinates. A compatible occurrence
-- therefore requires only a single moment index.
namespace Pair54.Row.Live.ScoredOpening.Collect
open ShrincsGolfCandidate.CodeW Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1400000
set_option exponentiation.threshold 4096

def readMoment (c j : ℕ) :=
  let v := End.field 32 c j
  let k := Nat.mod v 32
  let a := Nat.mod (Nat.shiftRight v 5) 32
  let b := Nat.mod (Nat.shiftRight v 10) 128
  let x := Nat.shiftRight c (Nat.shiftRight v 17)
  let raw := Band.bundle 164 5 k (End.field b x)
  let bias := Band.bundle 164 5 k fun _ => Nat.pow 2 (Nat.sub b 1)
  ((raw:ℤ)-↑bias) * ↑(Nat.shiftLeft 1 (Nat.mul 164 a))

def momentsOK (w : ℤ) (c : ℕ) :=
  (List.range 8).all fun j => decide (readMoment c j = faceTag w j 0)

def j7 : Finset ℕ := {0,1,2}
def j14 : Finset ℕ := {1,2,3}
def j15 : Finset ℕ := {0,1,2,3}

structure Triple where
  low : ℕ
  high : ℕ
  both : ℕ

def Triple.OK (v : Triple) (U : ℕ) (s : Bool) (r : Fin 15) :=
  momentsOK (turned U s r j7) v.low &&
  momentsOK (turned U s r j14) v.high &&
  momentsOK (turned U s r j15) v.both

theorem moments_ok {w : ℤ} {c : ℕ} (h : momentsOK w c = true) (j : ℕ) (hj : j < 8) :
    readMoment c j = faceTag w j 0 := by
  rw [momentsOK,List.all_eq_true] at h
  exact of_decide_eq_true (h j (List.mem_range.mpr hj))

def Triple.get (v : Triple) (J : Finset ℕ) (j : ℕ) :=
  if J = j15 then readMoment v.both j
  else if J = j14 then readMoment v.high j
  else readMoment v.low j

def usual (J : Finset ℕ) := J = j15 ∨ J = j14 ∨ J = j7

theorem two_missing {J : Finset ℕ} (h : usual J) {n : Shape} (hf : feasible J n = true) :
    n 1 + n 2 = 0 := by
  have E : 1 ∈ J ∧ 2 ∈ J := by
    rcases h with rfl|rfl|rfl <;> decide
  rw [feasible_at hf 1 E.1,feasible_at hf 2 E.2]

theorem Triple.get_eq (v : Triple) {U : ℕ} {s : Bool} {r : Fin 15} (ok : v.OK U s r = true)
    (J : Finset ℕ) (h : usual J) (j : ℕ) (hj : j < 8) :
    v.get J j = faceTag (turned U s r J) j 0 := by
  simp only [OK,Bool.and_eq_true] at ok
  rw [get]
  split
  next e => subst J; exact moments_ok ok.2 j hj
  next e =>
    split
    next f => subst J; exact moments_ok ok.1.2 j hj
    next f =>
      have g : J = j7 := (h.resolve_left e).resolve_left f
      subst J
      exact moments_ok ok.1.1 j hj

end
end Pair54.Row.Live.ScoredOpening.Collect

-- 2026-12-18, Kasimir. Generated by scored_cache.py.
namespace Pair54.Row.Live.ScoredOpening.Collect
set_option Elab.async false
set_option maxHeartbeats 96000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

def cacheF : Triple :=
  ⟨0x40000000334200000100000020d966ab980c00000655b107fca31000017c8d28bb16f740003ee8fc0df5bfcb000d89ef2b2494a94c01ce6dac50672bb2702b233c4660cf99c3c501cdf1813939170acc96756c8d341b3ad255f4e1f612e626b4d86b0652a4c42253fec00000088b00000400000ef189a2f0c00008033eb13994000569160f3c5a4002c65430bf432c01c2a2870c2fbcc0add50bec70e82c2b41cb7bdfc2f6ce69ebc76d50c61887a73e66e543a62c536b63f81e90e7946338db827191c000005b20000400006a9936a0c00027128c13c40012a2147ce74007701f2372ec03703d8c5438c0f012efdaf79c23f7e32425f7c88a5fb32431e8cd7aa333e4b957d2c6369a8bf4f59bbfb1b506c00003cc00040002e03670c000b3107994003a24c64a4012435b266c060bf6f380c11d8c9685ac11c6caaef2c322bd1d4859736d01a99268c871131f23a266ead8e9c0002880040012c950c002d985840092f2774025c23e2c08b702ecc0f6ab6ddbf489f1dfbf6419ebaa52c2772969a33d2bb30bc2ac8ac001b004006e18c008adf400ab7e40303a6c078ec8c034d68bd85f70bedf2c1b3d2d5460cd5b22dc4b9bc0240807a300019fbf53f78d7f192fc115e510c53a17c09191478e1eda00187f180c12def00c0dfed00c09deb00c067e900c03de700c02164c0c02002c01,
   0x40000000000000000500000000000000000400000000000000001000000000000000804000000000000200950000000000001fefe4000000000000bebb9000000000000cb6df4000000000175f875f0000000004cfdf454c000000007a140d5df000000027365282fd4000000321a0e10e4b000000880f7575fb640000137453971c247000063090813e2a314000c427bc7313c3790018d46c381a0d950402188ef2b31eb843f0573ff3231d64addfc452bdd98ec00f29a2b892e34bce79f7520a4a51c31c1adc322579d77440f9c1cde589c00000000000000a00000000000000100000000000000080000000000004040000000000155ba00000000001fdf9000000000013128800000000021a3540000000057734e600000001b4dae0300000003ee908798000001f032300d4000003cb7fc820600000f5e01e1dd90000388df0ba78980018da9e3de8f84004629d5e08735200d1acf9785056d01ab31ab298eddb85dac1867c45eadc4e5e9b1f0781254e7d0d685ddea63ae319d1f575ad905c3c3d4c7661c944c0000000000014000000000000400000000000040000000000204000000000e3d4000000001fbe4000000001e8240000000058474000000147867c0000009aa25cc00000201393bc00001834a9c14000047f18532c0001afe4ef9e4000a07f8e509c005f66197c354017a61c4a01a40666e0e00500413439e52c103c572a40af57c3c1e2402a6df3c8396557e85e3ce03f9870189d5d31c27bce26ddc0000000001400000000004000000000040000000010400000004bf400000007de4000000061840000000e3d40000026114c00000d8830c00001fee28c000124c909400028a5358c000b30e81e400362f8754c01503a529c403912c371640ac6e4dccb41707f9bf89c3b1103f5b1bacad00e506930fe6c9aaaf14dc600d92bab71a57110c000000014000000004000000004000000084000001954000001ee4000001364000002374000044bbc00012360c0001e14fc000ccc39400149a36c00418a5e401073bb5c03dd9025406bd9f0e40c9ec3944113ee357c0679fb5fb6971dc74a5b13c2dcf08e9d249b022fcccdc00000140000004000000400000440000874000076400003c400005140006fec00151ac0018b4c0073cf4007b7ac0116ee403db1ac06dfca4052ece3ff43793fbd569bd13a6db7d3c08b7d580ce563a58ad0ab9ec0002800010000200024005a80069000520009400d9801ef0068e01d44010f8036102c55f8f23da0c772c4fd88dea39bddd78f2c7a2764db3ca002f17181823a6f41819e6d01811a6b0180ae6901805a6701802164c1802002c01,
   0x4000000000000000250000000000000000040000000000000000100000000000000c00400000000000050161000000000000e6bd2400000000000d3fa4100000000000992f494000000000733c4279000000001371d8ecdc0000000366f16d3f7000000070fd9650f5c000000e14ec874521000002de2fbade357400005b8c657854b1700011cfcef2c953e7c0017acfddf813e8b1002fd05add50cb6d840494f3650701b41d90428ce42f87ace3c03e6da9d14c38098158e8e59918572e98ce1eaefe0f6a41e0528ec6c1f3e12cd32c7c9d400000000000004a000000000000001000000000000000800000000000600400000000003562a0000000000e62d9000000000151eb8800000000196af7400000001a9e419200000006d111f430000001c454dd038000005696be047c0000113451e808a0000512cb9eb87d0000f09aa5b52a380042e513eb4535c007c4a5f1b3bd6201638bd54464ea502e0c12e3a5ca68822bd7fc6f4119c3982124cdb2c18da011977d3c7d7497c9849ccda6f644623e9ccbed399c1e40000000000094000000000000400000000000040000000003004000000002394400000000e54240000000219a840000000431914000000622a26400000261d161c00000e766951c00004080d28dc000147117a58400089afeea9b400253aaeaac5c00e6ebc0083fc023dea96ed38408adffc0ec60415b595db2d463eecca7f179f0306c8e9ec7a2654e0290254ec9ed5b3d0816eeb0c4fc3306a0e14000000000940000000000400000000004000000018040000000bd9400000038e640000006a7c4000000ae9f400000b2ae240000347024c0000e450fdc0002d19577c000b6dd6c94003580980b400a2b637e9c02a047fee5c03e9728180408ad5449d9405a807c1a43b510d8fa8433a52caf6d36216a125605c54e14977232848a4e2e024000000094000000004000000004000000c04000003f0400000e024000014dc400001b51400013672400044559c000ccf81c001ad501c005845704010e381740206cbc5c04f3c3ebc023d14603fbb86a9c3e3e46ebe3a25ce7303c79125ca63baee57dac3f94e133ac01614d400001280000010000002000060400029a8000d790001f920003c3400381080120fb004333e008ecdc03570280a6b8d007b6edfe67c3be9751c782552cea439c1f37c684b0612adf41c3e12339fa63e25a4001280001000020030400d8802f90052a003f4001a7fe9aff465fd42bfc5c7ddb4f812df66cbfcfe808ad0b9025c4444ffe8e50241f1accd96002ee718182376f41819b6d0181176b0180ab6901805a66c1802164c1802002c01⟩

theorem cacheF_ok : cacheF.OK 16 false 0 = true := by
  decide +kernel

end Pair54.Row.Live.ScoredOpening.Collect

-- 2026-12-18, Kasimir. Generated by scored_cache.py.
namespace Pair54.Row.Live.ScoredOpening.Collect
set_option Elab.async false
set_option maxHeartbeats 96000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

def cacheR : Triple :=
  ⟨0x10000000000000010040000000000001338d000000000000380004000000000000000010000000000019845f40000000001368bc350000000003afb2b864000000008fe51ec01000000014597c7e42c000000303bccb52fd0000006844344e83140000168297cef114f00002c414e534c096400067e39aead96eaf000bda30518ba541840263ef476267e606102fac53599294374b43cf8251b56ba8432316b236b6e0000036a8dff62bc722bde46e39e70c7f03b398083a400000000000040200000000000668500000000001c000800000000000000400000000021dbaa0000000023de05900000000a6358dc800000025f910f1400000080ea0c126000001d5e5635f90000062aa87d7ec80001e602ddc457c0005828bc4f6bfa0013403cd29524f0033257361452ac80ec95a39beaaf84190ac8e26cd39ba2b2c68aecff3a1af8f51a68b8b9f4d23ea18e0ec79a39e8518de82e6047fa0000000000202000000000445a000000001c0020000000000002000000005953a000000084e0ea0000003a4a3f20000013e2664200000649d1eb6000022fed625a0000b5d910bca0004f1206b29e0014fab48a112006ad9844989e0197b47fb0e220a849dd9f2c8215bfe27220b1a2d5def98266257d2183b115cb51ff4fd96333e71329ad7e078d20000000020400000005b280000003801000000000020000001d0d4000003d38c800002846b90000146128a000097db00c0004f8e90480027b51cf90017f376efe00923a658b40411fc0c27815bc7daec90ccf86df682158e6ffa3f4146edf35a53504ff0eb6b35c4bf0b06e7eb597e2774000000208000003cd000001c020000000040000091e80000db5500006a4d2000277144000d3f5580050fccd001ecbbaa00c69173c0344c23480e87579f0327075621623de443da4c6b9674d8d9d2293ea5d8175a8b5304b346f71448000021000028a0000e0400000080002950002c12000ee84003fc6800f1f3003c1e201135c4042ca780a02e5006f06dff10cc40ab11c704923cec56755bd2f42ee25bb74aeb70d00044006d003840001000f40145004b401d5010ac0129006e3fb7efab53b6d2f0c141bd4c84f48f9b3b0efc08e026420028cf18151eccf4151644d0150f36ac1509788c15050a6c150216481502002c01,
   0x20000000000000040080000000000002671a0000000000001fc0080000000000000000200000000000663ebe800000000031134a2a000000000890088b4800000000d75a526f600000002082f4fbb88000000867f54a79ee000000a89fa30ea27800001fd560df1536a0000633c760b8247d800086bbf126ecf40200173cc40083f9349802673e140ab253b060418b3777d41b1b9a86d4c6e5e5264e321df4aae58a1e6c13f270e4ebc0cd0d4174adbb1fac7cfa4426671c800000000000100400000000000cd0a00000000000fc01000000000000000800000000087df540000000059f152a000000017961db9000000036e9274b8000000d4d8ef4e4000004f6306ed9e0000096a1c3167f00002cb68ad2a7e8000c33c63cb5f0c00182b5296f3a32006695bf2c749ff00fb411d06cbd718216b89dc8fe3b944f89aed3dbd3105bf9053bf65dd9622db5045abb2d18aec9e51cd5d0f7224000000000080400000000088b4000000000f8040000000000004000000016767400000014a3014000000808d9a4000001b627c6c00000aa94674400005b6f18d1c000104d50dc3c000790faf80d4002d8416e1dac007ff9d8dacc40351a1771c50c0bb6ea7170f4c1a37b0b1de2545b8b2b594103ac01fb9c8259b9d2375f2151e76e826c3521f2e4000000008080000000b6500000001e0200000000004000000755a80000096a45000005561b200001a1f05c000105f86c8000c87681f00034fd5cbe002624797f401328999d98047c62b469030b9d1001e0ec1280accc0ad1b5d932866ad7a51826e05a48d4c629146ee27158a11dd8ce480000008100000079a000000e04000000008000024fd00002160a0000d50640002d2dd80016dfc1000c4feae00257967c014a414a8066d306b00ca1d90208977df8c196eb8497800dd864f66e2ccfd3f70f6c3e5f00174e6aadbbb590000082000051400006080000010000a6a00069f4001b888003c170018ec2008fdfc012423807786d00fcb35fe2a6e409f78b809f7eadbf9c99f0b4fab93a2e9d61b55c94d0f320008400368002100002001b400bc800fd000f6009b4014b8001affdb9f8b9bdeac7e4770596dc28c456cd8e2ef73920fe2c20028f918151ef6f415166ed0150f60ac1509a28c1505346c1502164c1502002c01,
   0x8000000000000066010000000000001c6e9e0000000000005fe00400000000000118735800000000001fe94750000000002029655de0000000016bff6f29400000000c84be9c6680000002139931e7fb0000001dccb918ca020000010cec940190cc00003488794b51301800020f24bd0a42c270001ca3ffeec970812002e5146d321af232c01f4f7844134ba64880cd700a61f6044aa4fd0517e86aa24ed0f5c985016b39e1b0084e07a675e3d58cd3d244d0eb4b03357a3db49000000000000cc0400000000004bd1b000000000017f00400000000006e91b00000000015285f400000001d6096a70000000200651d04000000199232c1500000067d3e195fc0000092b7f0405900000762b262f30c0002378d3822e170001d637f35dfe6c0029edbe991bd01005d056a2aaeb6ac04cf85716d96129025d4df34bd1ec73d7c766c8873f49edb47518116de11eeaeb8ead97df7f647f1d7bb36c2cbe940000000003302000000001945f000000000bf00800000000562ec00000001bcfaa000000358831f00000059baf6280000065b89bf400002782d42d6000057c25e9710000610c63d518002d5dbf6e8cc002ed553b380e006f75eec1139014761b8f0e6d810a2b0435d5040582d73785ea9ce9284eb9b36addaf44bbdfec9e802a9301cc56197f0132f4f4120000000198200000010d960000000be02000000083560000004753a00000c0696e00001ee328200002f9178a0001c36c41e00062684512000893590e60067824444e00741df75f601e2ffaea2206d0f777475ff86ea281b1f58fb394fd9a64fe3ed95e01958215837a45b5cf0f28b5082fba9ca000001984000016778000017810000017d60000152d40005207780014137500025ffda0021f32ac00ba9a88800fada8301655d0c600dcac25c0938145481d96b3baed6558281e5464e11347bd6235aa7ff19f37a42fa550ed17010a40003310003bec0005c100007ac00093d003805c014aa90021a9402a7e7017c2c3fdf4cb0342e5bec17b2fc7ad83d5d4e2c4072449a908d123be1e73e02a8446a13bd23550066404ff005840032ffcd3fbb6fe6a3f81cfc3dbf14cf987be96afbc2c2ea116a3ba3556d0b4107eece286901972860029231c151ef6f8151644d4150f0cb015094e8c15050a68150216481502002c01⟩

theorem cacheR_ok : cacheR.OK 16 false 1 = true := by
  decide +kernel

end Pair54.Row.Live.ScoredOpening.Collect

-- 2026-12-18, Kasimir. Generated by scored_cache.py.
namespace Pair54.Row.Live.ScoredOpening.Collect
set_option Elab.async false
set_option maxHeartbeats 96000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

def cacheS : Triple :=
  ⟨0x2000000000000001008000000000000200960000000000009000080000000000000000200000000000196dbe80000000001b30a77a00000000077d923f88000000010727d32a20000000371b4fc00e800000021432d23c3a00000105da6064712800001c59916d0c53e000055cc6820dadf18000af2a88d30bedf60011924bf20b82a6e8023ffeafba6c38b120539ce40365c8033a88e3ccbe0e362e5cf1bea76ef366d3af3421184abbc45a108f11bd1d83445cb8e46f00800000000000040400000000000aade000000000048001000000000000000800000000021a354000000003265bfa000000015a6ca710000000464a39b6800000152805145400000157ac69cca00000f5e1d62779000025dcc917ca58000ae38b60fd69c00201f9c6ffc07e004d727143ec6f100ef5d6c39ff6b682c5010347c026d4677e6c447b2e9697f653428ffe7c90395f139199b3e1cf33285fc65812004000000000020400000000071ec0000000048004000000000000400000000584740000000bb0e740000007ce35c400000253e18c400000ff03c9b400001b20fa7340001c282abfd400060dea8117c002a8ab102c8c00b00a620c4ac027bdf76852b40b6f2143523a4272be6488f39477ba82d5b47a23f0b9666acb9208cb1927e58b70a75422c32e0400000000208000000097f00000009002000000000040000001c7a800000561dd00000590fa2000026a0434000170c40280004173c1500061ebfcd2001c7b2feac01335e61e3806919df1cf02397015bc20edb5387a3428ddeca2d2885779ff7445a15446e1a236ee9ead26592c4c2d600800000021000000656000004804000000008000008dd00001323a0000f4d040004b9d88001e5a2d000473b5a004b6cc5400de3e1780744994301615595605dc308741a3a00dc7c344b8e4f0bb08651504adf1163f77f40e6953ee7e10000022000043c0002408000001000028a0003bb40024fc8007a2d001f3ba003a974028c20803c543019c64dff8e21c0519e08017804e542099d7e33f3eafd20cee9a7091c730200024002d8012100002000940056802b5001e200aa400bc7fed0fec55fbccbd9c380864fddd9d8184254e981a567d20face20028f918151ef6f415166ed0150f60ac1509a28c1505346c1502164c1502002c01,
   0x4000000000000004010000000000000a696c000000000000000010000000000005f3614000000000000000010000000000b99cab2c0000000014bc158150000000013f010432400000003b01ade723000000105216aae3c40000013be919f4a0300000547fbdbf011ac00009a01d4651c7bb000183a55039b6251c00241b83e6bb74c53006b8ba6582d267f240b7629eaf19885fc50d0567252770b8ae4bdb64f987ba4d6292a2cc0b57a2fcbbd18d7303360b4d6c54e423000000000000100800000000003787c00000000000000200000000004bfb500000000000000080000000152b085c0000000377c5bfa000000056380029000000177ebd637800000a09af276e4000011b64fca6fe0000739034d578f00013afcb7da83b80045d36c2e90fcc009d961cf0795ee02bcaa1a2298aa10642542b7c7fd04884fbf0c1cfc5c8b8624840d8e26e8c67b17202421f905d22c640a9453c5d80000000000808000000002505800000000000080000000078d2800000000000080000004d12cd800000127f92a8000002db283480000126210c980000c2785e9880001e972b2a9800131b8f6f258004d38ebcf65801759029e1bb804fe0024e6e982114f2d1e6e485dcfd532aa2285f618bf672915f5819e80109d347ecef05dc92ddd7464399039800000001020000000c578000000000200000017ca80000000002000008ac838000061b27a00002e80048000370bc3e000717b8ac80030e3655e005e709d478045ea43c4e0355e2b75182348c5f12e2b722355408f10f9ba491b8d53ba03917723aa016db5f4e3b1baef80dc5fd96000000208000010760000000080000124a0000000080003c2f60001f32a8000aca5200093471800f24b02004133518064605360356639581373adce0b98b9918a7dec871f7ca503251b4d548531020e85f203fafc98864f8618000021000057e00000040000d280000010005b7e0011774001f3c8008b0f0064d62005cbfc04716b80cbbaefea70a6033bc7c0d4f54754a808d4766f6174ca9e424cc64ec9dbb0004400eb00004003d0000401ff0071400b0ffd4c07e4fdc8c000efdb7b976f05dfbeeacde413f89767f4f2d600652a00287b18151e78f41515f0d0150f0ca81509788815050a6c150216481502002c01,
   0x1000000000000010004000000000000e6a91000000000000780004000000000000b40e70000000000032fcbe4000000000bc13853b0000000018ca15fce40000000169bba55d90000000573c9a9b8fc0000011c0d48ab7290000008a3ac3ad6334000068a07903c929b000037c4854433971c00103e7a6ec3010430017cb5b7b583f4c6401f8cce88619992930089b4239804fea393f456b623ade600ff8d8edfe098e49829dff92a291bc3e93ab418442f9ae2da71a9196400000000000200100000000001338c4000000000078001000000000008a59c00000000021c3a9000000005580c92c00000008b725cbd00000005c46ce054000001118fd66af000002b0327663b400000fb5f59b78d00008a4358e7523c00030092fdbb203000c1d9590e3ef9c00bd3db0f7354690096a9ae6711216bfe7ce3018498398f9a7a90a08dcc223a109dc7e30edb1f9556dae02710aef2213190cce134c51000000000080080000000066844000000003c0020000000006717000000002c49c80000009b0346c00000187f7972000001702bad900000684de49780001968762c240000d4d2c131a000ad184fef1b00045d6bf19b380212da5e280cc0288be50fcb3201b944c631032fc396586bb87a77d75c357e28e3b79d5fa9cfe9f6794143f82e18709b1cda4a114800000004008000000445880000003c008000000090b80000007134800002298f580000883f4e80000ae112a80004a6007f8001c48f2f6800132c4e4680182bff477800781ecd218098bd4654b80c6e10e4b47f42fe940cd78caa865eb4721fa1d04a485c17cf2527db1bcee94ae3372c7c6cb0800000802000016c8800003c02000001638000042f20003a5b58002d2bb20008f39c800b115be00d6e8148010a545a051af5957fac0600e0e76d0c980bb3a271bd868e29607d37749c277fc0cc7f2a771fb40499bc04ec2e2f20002010007988001e0400008e0003a9004d5180608340117ca019e7f0389167f7227416c00de25d330412077759e225b1295f3b3f9883994e4e2a58c39b99fc6ff100404051100783fff6ffee3fb5efe503f788fd23befb8fb773e8bef7afc56df0d783c32b4add49e88c4f28cca99e1260028cf18151ea2f81515f0d4150eb8b01509248815050a64150216481502002c01⟩

theorem cacheS_ok : cacheS.OK 16 true 1 = true := by
  decide +kernel

end Pair54.Row.Live.ScoredOpening.Collect

-- 2026-12-18, Kasimir. Generated by scored_cache.py.
namespace Pair54.Row.Live.ScoredOpening.Collect
set_option Elab.async false
set_option maxHeartbeats 96000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

def cacheW : Triple :=
  ⟨0x20000000000000030080000000000002cd9e0000000000010000080000000000017d786000000000003336008000000000122db32e000000000df6c4b24800000002025a0058e000000017ea2e465e800000041c66635ce200000187272189b378000016d67284699de000090ffe52e1412f8000c2854d5fdd8b660029b9644949abc12804cff48d85757847a055d55f503540041d859814c06ff8c73fe60487353184f1f8899231cdabea42516d1d751e65df11f1333b218000000000000c0400000000000ef3600000000008000100000000001312d80000000004428040000000021e1a9e0000000265629c900000008ab002dd8000000938ae17e40000029c6de20920000174f3000e9b00001e15fa8e1f1800129745d6d472c00227ee62c4cf2e00b9cc257817e8d01dbe46803b4c6482c6448074061e4c3306cc02e767b75cb8275a9f5ee1de5e3de2e973ca5abd3b75f50f17ca00c00000000006040000000009f7c0000000080004000000001e84c00000000b4c0400000007dad5c000000d2406a4000004ac3bfdc000006ede0bf40000343873bc40002bc91011fc0004bcb26a23c0049aa201fcfc00b663d61be0c061c123ccbdd414aba1829afb425797d398f26c0cde9f3bf77cace250fcc5790ac0445c8b9046e236efb8af300c000000006080000000d4b00000010002000000061ac0000003b40800000393cf000008ef2d200004ff71ac00009d5a5c80007da98490009e72bfd60015b93328c021eb712e58067e7eefe705c80e8197a1714744d364220b60f9d96ceb665a0ba741b4ec84dec329f39261cd4d8d0bfd18000000610000008de000008004000002718000012c100000c52e000178824000a55ab8000c208d00089cbe200820bc7c009dc14f80d2e9caf0135c47861188d535419b981a67bacfe8caba335a6c55c9652bcf2c22329d614d47353000006200005ec00040080000fb000054200022bc0036c480129a30009542007412404f1a9801801b030ca45fda337c1edc4a7b3d300e93e93577ebe8bf65877e66fb9e8e5f9d600064003f8020100066000c400078039900b85ff8640174807dafd565f928bcd3b83308ebca1f381bb20f9ae1b83facfb41a0028f918151ef6f415166ed0150f60ac1509a28c1505346c1502164c1502002c01,
   0x4000000000001004b0000000000008000400000000000000010000000000196dbe4000000001952b75b00000000242b7ae1400000005b194e7550000000d9327b76240000029062152f290000052323b790f34000095678704626d0002695d921ab996c004a48ca51b84cc100a54f5a62b2f06640a30c47f87010bd114ba1ae39bb17db2cfa99bbc3a333044e8c4a7bd59bf8bfcfa0e0ca6b42bbab0f5998b1057e6ae3956c0000000000556f000000000020004000000000000010000000004346a400000002ca682b000000031ad35340000005f8917e9000000a30cdb754000018966b742d000024c30d79da400031eadb08a5900097fc2a3c061c00d802b781bcc90161799ef10f0040ebedcfcc89c8d1830c6d49b3330c8e6dd705f89f1a642eb106ba8caedd96e65095a8b48e4576946b552bec000000000e3d8000000002001000000000000200000000b08e40000002715fd80000011045c5000000c4b04ca000007685d364000073b2378c80003fdd12fad0001f8484bfda0023e6b32b52c0127b572f9e080afcea16dfe90231950cad5e2190d636dd4aebff8d5a297f9f575b7c3b661ff889a36f1c530970a855d4d2f6c00000004bf80000000801000000000020000001c7a400000434f580000171a4d00000c383f200005086994000417aede8001a33a5c90008d8b6c32007db5e2fdc02d0ea2de4813236ea3f1015b4d531da148406d034bad6cc046755efb772cbfbb2055be02f12b43983de6c000001958000002010000000020000046e400006ef580001e6e50000b4e8a0002e53640022028c800989acd001d54e9a0179088ec054287988191716a8fd46bcf2208fb8f7ab67d7cc57702929cffbb5e75de9062265cac000087800008100000020000a240009f180023fd0008d82000df3400e20280294e900052920302edc03238880df428f409959fe2d30b5e333587f354ba49cb70f7172cc002d80021000020012400678017500421ff13402ba80324fd34a0068bec8a80bd4ed1221448bc28b99ddf695f8f6cba00267f08141d6ee8141576cc140ebeac1409468c14050e6c1402164c1402002c01,
   0x200000000000000c020000000000019a102000000000006c00020000000000047868e000000000012d0bc2000000000d64a911600000000e3f658f4200000002d8e4183220000001e1d8ffcd96000000fc2b026abea00000b6bac1009d7a0000618e1cc46d126000270ff5b30978de001218188425b6ece007b25ef1d351d88603ce5f77a645204ee05c73e0726a9af52df1282d4d5afb6fb493f43163874f6ed2afba9a8d7d0c05c09490ad4745f7ec80a3aa000000000000602000000000088b020000000001b00020000000000e4e1e000000000311342000000017eba8e60000001364d5d3a000000308dec9d200000172ab6381e00000966efebaea000054a4e7672a20001e991c3a6e1600099f435bf2c8e0030a3d4cf3dfbe00ef7260143f1a6054e99deb2f863e00980b3a47024a5dbea5fb614a64599090238c018731f3507bd0a26d9d21576b1bcccb84ca2000000000060400000000b6408000000036001000000002dc6e00000000f9d84000000a994b5800000d271bd100000330d5342000022829f02c00015b2eb99280012dcb0d7cd0008ebd0d89a60045d33d1d8bc01c86698ea0380c35ed08e083060880ca0904ded70b59dd965b4114996bc76a724ff0ddb5f27b1df35a300f6934a6e2a4e4e94000000018200000079810000006c00800000124fc0000012cc2000024c0d300008cb4f6800067ed264000bf5051e001725da45003dc986608047b20c82c068cce7e8e060e42575f060edec4798804b3eb53a9373488ca4c586c172ddb21571239feb97064bd014df218ad420000003080000510200001b00800001d4e000009c08000772d6000b28b8800306102001b9e558013e6fea014446c68062e7ba60291d607802cac7adfa1fa8617e469a42d817f59937ddbf8b4b4461e3e34a056b42a20c61b2280000620006c08001b0200017780002a2002559802d12a007d58802101e00c362809465200431d7dcf90df463db77d7165fd39bf6c87a36cb1176b75fb6c02bcfcb546492000640240803610012dffe23fef57f8dcfe199fec0bf8667db0100ec5f807c1c6d7fe431a79df97ecc796714ba7cb12b9ee60027fd10151e24f01515c6cc150f0ca415097888150534681502164c1502002c01⟩

theorem cacheW_ok : cacheW.OK 32 false 1 = true := by
  decide +kernel

end Pair54.Row.Live.ScoredOpening.Collect

-- 2026-12-18, Kasimir. An unsigned difference with a
-- known offset recovers the full signed point contribution.
namespace Pair54.Row.Live.ScoredOpening.Collect
open ShrincsGolfCandidate.CodeW Finset Flow
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1300000
set_option exponentiation.threshold 4096

def shiftedOffset (a b u : ℕ) (g : ℤ) := (u : ℤ) = ↑a + g ∧ |g| ≤ (b:ℤ)

def deltaN (b a n i : ℕ) (f : ℕ → ℕ) :=
  Nat.sub (Nat.add (f i) b)
    (if Nat.beq i n then a else force (Nat.add i 1) f)

theorem restoreD (a b n i : ℕ) (f : ℕ → ℕ) (g : ℕ → ℤ)
    (h : ∀ j ≤ n, shiftedOffset a b (f j) (g j)) (hi : i ≤ n) :
    shiftedOffset (2*b) (2*b) (deltaN (2*b) a n i f) (Head.D n i g) := by
  obtain ⟨hl,hm⟩ := h i hi
  have E := abs_le.mp hm
  simp only [shiftedOffset,deltaN,Head.D,Radix.force_eq,Nat.beq_eq,Nat.add_eq,Nat.sub_eq,
    Nat.cast_mul,Nat.cast_ofNat]
  split
  next e =>
    rw [Nat.cast_sub (show a ≤ f i + 2*b by omega),Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    exact ⟨by omega,by omega⟩
  next e =>
    obtain ⟨hl',hm'⟩ := h (i+1) (by omega)
    have E' := abs_le.mp hm'
    rw [Nat.cast_sub (show f (i+1) ≤ f i + 2*b by omega),
      Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    exact ⟨by omega,abs_le.mpr ⟨by omega,by omega⟩⟩

theorem value_cap (n : ℕ) (h : n ≤ 512) :
    Head.weightN 1 n ≤ 2^3799 := by
  rw [Head.weightN,Radix.force_eq]
  split
  · exact Nat.zero_le _
  rw [Head.shl,Nat.pow_eq,pow_one,Nat.mul_eq]
  have E : Poly.score n ≤ 23 := min_le_left _ _
  refine le_trans (Nat.mul_le_mul h (Nat.pow_le_pow_right (by decide : 0 < 2)
    (Nat.mul_le_mul_left 164 E))) ?_
  decide +kernel

theorem value_cast (U : ℕ) (s : Bool) {r : Fin 15} (hr : r.val < 2)
    (x y z l : ℕ) (hx : x ≤ Head.cap U s r 0) (hy : y ≤ Head.cap U s r 1)
    (hz : z ≤ Head.cap U s r 2) (hl : l ≤ Head.cap U s r 3) :
    shiftedOffset 0 (2^3799) (Head.valueN U s r 1 x y z l) (Head.gridW U s r 1 x y z l) := by
  have hw : ∀ i < 4, Head.quad x y z l i ≤ Head.cap U s r i := by
    intro i hi
    interval_cases i
    · exact hx
    · exact hy
    · exact hz
    · exact hl
  have B : Head.readAt U s r (Head.quad x y z l) ≤ 512 := by
    rw [bounded_read hr hw]
    exact (card_le_univ _).trans (Poly.sizes hr).1.le
  have E : Head.valueN U s r 1 x y z l ≤ 2^3799 := value_cap _ B
  rw [shiftedOffset,← Head.valueN_eq,Nat.cast_zero,zero_add,abs_of_nonneg (by positivity)]
  exact ⟨rfl,by exact_mod_cast E⟩

end
end Pair54.Row.Live.ScoredOpening.Collect

-- 2026-12-18, Kasimir. Four biased differences eliminate
-- the second sign sweep while preserving all CDF moments.
namespace Pair54.Row.Live.ScoredOpening.Collect
open ShrincsGolfCandidate.CodeW Finset Flow
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1300000
set_option exponentiation.threshold 4096

def signedN (U : ℕ) (s : Bool) (r : Fin 15) (x y z l : ℕ) :=
  let c := Head.cap U s r
  deltaN (2^3803) (2^3802) (c 0) x fun i =>
    deltaN (2^3802) (2^3801) (c 1) y fun j =>
    deltaN (2^3801) (2^3800) (c 2) z fun k =>
    deltaN (2^3800) 0 (c 3) l fun t =>
      Head.weightN 1 (CDF.read (CDF.grid U s r) i j k t)

def dampedY (U : ℕ) (s : Bool) (r : Fin 15) (x y z l : ℕ) :=
  let d := signedN U s r x y z l
  if Nat.beq d (2^3803) then (0 : ℤ)
  else ((d:ℤ) - 2^3803) *
    ↑(raiseEight (Nat.shiftLeft (CDF.read (CDF.grid U s r) x y z l) 4096))

def dull (U : ℕ) (s : Bool) (r : Fin 15) (J : Finset ℕ) :=
  let c := Head.cap U s r
  twoAxes J c 0 fun x y => (upperX U s r J x y:ℤ) * twoAxes J c 2 (dampedY U s r x y)

theorem signedN_eq (U : ℕ) (s : Bool) {r : Fin 15} (hr : r.val < 2)
    (x y z l : ℕ) (hx : x ≤ Head.cap U s r 0) (hy : y ≤ Head.cap U s r 1)
    (hz : z ≤ Head.cap U s r 2) (hl : l ≤ Head.cap U s r 3) :
    (signedN U s r x y z l:ℤ) - 2^3803 = Head.diff U s r 1 x y z l := by
  have E : shiftedOffset (2^3803) (2^3803) (signedN U s r x y z l) (Head.diff U s r 1 x y z l) := by
    unfold signedN Head.diff
    refine restoreD (2^3802) (2^3802) _ _ _ _ (fun i hi => ?_) hx
    refine restoreD (2^3801) (2^3801) _ _ _ _ (fun j hj => ?_) hy
    refine restoreD (2^3800) (2^3800) _ _ _ _ (fun k hk => ?_) hz
    refine restoreD 0 (2^3799) _ _ _ _ (fun t ht => ?_) hl
    exact value_cast U s hr i j k t hi hj hk ht
  rw [E.1,Nat.cast_pow,Nat.cast_ofNat,add_comm,add_sub_cancel_right]

theorem damped_eq (U : ℕ) (s : Bool) {r : Fin 15} (hr : r.val < 2)
    (J : Finset ℕ) (hJ : 4 ∉ J) (w : Grid) (hw : OnFace (Head.cap U s r) J 4 w) :
    dampedY U s r (w 0) (w 1) (w 2) (w 3) =
      lowerY U s r J (w 0) (w 1) (w 2) (w 3) := by
  let f := Head.di U s r 1 (w 0) (w 1) (w 2) (w 3)
  have E : (signedN U s r (w 0) (w 1) (w 2) (w 3):ℤ) - 2^3803 = Head.signed f := by
    rw [signedN_eq U s hr _ _ _ _ (hw 0 (by decide)).1 (hw 1 (by decide)).1
      (hw 2 (by decide)).1 (hw 3 (by decide)).1,← Head.diffN_eq]
  have H : signedN U s r (w 0) (w 1) (w 2) (w 3) = 2^3803 ↔ f true = f false := by
    unfold Head.signed at E
    omega
  simp only [dampedY,lowerY,Nat.beq_eq,H,E,Head.pay,if_neg hJ]
  rfl

end
end Pair54.Row.Live.ScoredOpening.Collect

-- 2026-12-18, Kasimir. Substitute prechecked moment
-- tables only on the three faces that have one free variable.
namespace Pair54.Row.Live.ScoredOpening.Collect
open ShrincsGolfCandidate.CodeW Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1300000

def feeAt (v : Triple) (V : Finset ℕ → ℤ) (J : Finset ℕ) (n : Shape) :=
  if J = j15 ∨ J = j14 ∨ J = j7 then v.get J (Nat.add (n 3) (n 4))
  else faceTag (V J) (Nat.add (n 3) (n 4)) (Nat.add (n 1) (n 2))

def cached (v : Triple) (U : ℕ) (s : Bool) (r : Fin 15)
    (m : Finset ℕ) (n : Shape) :=
  Head.subs (fun J => if Disjoint J m then if feasible J n then
    (512:ℤ)^n 0 * feeAt v (turned U s r) J n
    else 0 else 0) (List.range 4) ∅

theorem feeAt_eq (v : Triple) {U : ℕ} {s : Bool} {r : Fin 15} (ok : v.OK U s r = true)
    (J : Finset ℕ) (n : Shape) (hn : size n ≤ 7) (hf : feasible J n = true) :
    feeAt v (turned U s r) J n =
      faceTag (turned U s r J) (Nat.add (n 3) (n 4)) (Nat.add (n 1) (n 2)) := by
  rw [feeAt]
  split
  next h =>
    simp only [Nat.add_eq,two_missing h hf]
    rw [Terms.size_eq] at hn
    exact v.get_eq ok J h _ (by omega)
  · rfl

theorem cached_eq (v : Triple) {U : ℕ} {s : Bool} {r : Fin 15} (hr : r.val < 2)
    (ok : v.OK U s r = true) (m : Finset ℕ) (n : Shape) (hn : size n ≤ 7) :
    cached v U s r m n = fastPrice U s r m n := by
  refine Eq.trans ?_ (fromTurn_eq U s hr m n hn)
  unfold cached fromTurn
  refine congrArg (fun F => Head.subs F (List.range 4) ∅) ?_
  funext J
  split
  · split
    next hf => rw [feeAt_eq v ok J n hn hf]
    · rfl
  · rfl

end
end Pair54.Row.Live.ScoredOpening.Collect

-- 2026-12-18, Kasimir. Use the single unsigned sweep on
-- noncached faces and the previously checked small readouts elsewhere.
namespace Pair54.Row.Live.ScoredOpening.Collect
open ShrincsGolfCandidate.CodeW Finset Flow
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1300000

theorem axis_face (J : Finset ℕ) (C : Grid) (a : ℕ → ℕ → ℤ)
    (f : ℕ → ℕ → ℕ → ℕ → ℤ) :
    twoAxes J C 0 (fun x y => a x y * twoAxes J C 2 (f x y)) =
      Poly.face C J 4 fun w => a (w 0) (w 1) * f (w 0) (w 1) (w 2) (w 3) := by
  refine Eq.trans ?_ (Eq.trans (swapBlocks J C (fun x y z l => a x y*f x y z l)).symm ?_)
  · simp only [block_mul]
  · simp only [twoAxes,Head.axis_eq,Poly.face]
    rfl

theorem dull_eq (U : ℕ) (s : Bool) {r : Fin 15} (hr : r.val < 2)
    (J : Finset ℕ) (hJ : 4 ∉ J) : dull U s r J = turned U s r J := by
  let a (x y : ℕ) := (upperX U s r J x y:ℤ)
  refine Eq.trans (axis_face J (Head.cap U s r) a (dampedY U s r)) ?_
  refine Eq.trans ?_ (axis_face J (Head.cap U s r) a (lowerY U s r J)).symm
  exact face_ext _ _ _ _ _ fun w hw => congrArg (a (w 0) (w 1) * ·) (damped_eq U s hr J hJ w hw)

def compactPrice (v : Triple) (U : ℕ) (s : Bool) (r : Fin 15)
    (m : Finset ℕ) (n : Shape) :=
  Head.subs (fun J => if Disjoint J m then if feasible J n then
    (512:ℤ)^n 0 * feeAt v (dull U s r) J n
    else 0 else 0) (List.range 4) ∅

theorem compact_eq (v : Triple) {U : ℕ} {s : Bool} {r : Fin 15} (hr : r.val < 2)
    (ok : v.OK U s r = true) (m : Finset ℕ) (n : Shape) (hn : size n ≤ 7) :
    compactPrice v U s r m n = fastPrice U s r m n := by
  refine Eq.trans ?_ (cached_eq v hr ok m n hn)
  rw [compactPrice,cached,Head.subs_eq _ _ List.nodup_range,
    Head.subs_eq _ _ List.nodup_range,List.toFinset_range]
  refine sum_congr rfl fun J hJ => ?_
  have hj : 4 ∉ J := fun h => (Nat.lt_irrefl 4) (mem_range.mp (mem_powerset.mp hJ h))
  simp only [union_empty,feeAt,dull_eq U s hr J hj]

end
end Pair54.Row.Live.ScoredOpening.Collect

-- 2026-12-18, Kasimir. Dispatch only the four verified
-- opening books to the cached evaluator.
namespace Pair54.Row.Live.ScoredOpening.Collect.Band
open Terms Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 920000

def pickPrice (U : ℕ) (s : Bool) (r : Fin 15) (m : Finset ℕ) (n : Shape) :=
  if U = 16 ∧ s = false ∧ r = 0 then compactPrice cacheF 16 false 0 m n
  else if U = 16 ∧ s = false ∧ r = 1 then compactPrice cacheR 16 false 1 m n
  else if U = 16 ∧ s = true ∧ r = 1 then compactPrice cacheS 16 true 1 m n
  else if U = 32 ∧ s = false ∧ r = 1 then compactPrice cacheW 32 false 1 m n
  else fastPrice U s r m n

theorem pickPrice_eq (U : ℕ) (s : Bool) (r : Fin 15) (m : Finset ℕ)
    (n : Shape) (hn : size n ≤ 7) :
    pickPrice U s r m n = fastPrice U s r m n := by
  unfold pickPrice
  split
  next h =>
    obtain ⟨rfl,rfl,rfl⟩ := h
    exact compact_eq _ (by decide) cacheF_ok m n hn
  split
  next h =>
    obtain ⟨rfl,rfl,rfl⟩ := h
    exact compact_eq _ (by decide) cacheR_ok m n hn
  split
  next h =>
    obtain ⟨rfl,rfl,rfl⟩ := h
    exact compact_eq _ (by decide) cacheS_ok m n hn
  split
  next h =>
    obtain ⟨rfl,rfl,rfl⟩ := h
    exact compact_eq _ (by decide) cacheW_ok m n hn
  rfl

def cachedWord (b U : ℕ) (s : Bool) (r : Fin 15) (m : Finset ℕ) (n : Shape) :=
  bundle b 5 24 (End.field 164 (pickPrice U s r m n).toNat)

theorem cachedWord_eq (b U : ℕ) (s : Bool) (r : Fin 15) (m : Finset ℕ) (n : Shape)
    (hn : size n ≤ 7) :
    cachedWord b U s r m n = scoredWord b U s r m n :=
  congrArg (fun z : ℤ => bundle b 5 24 (End.field 164 z.toNat)) (pickPrice_eq U s r m n hn)

end
end Pair54.Row.Live.ScoredOpening.Collect.Band

-- 2026-12-18, Kasimir. Evaluate the opening-plane front
-- through the prechecked one-dimensional face caches.
namespace Pair54.Row.Live.ScoredOpening.Collect.Band
open Terms Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 920000

def cachedInitial (b x X D : ℕ) :=
  census x fun v =>
    if Nat.beq (v 4) X && Nat.beq (Terms.near v) D then
      Nat.mul (Nat.mul (Terms.factor v) (Nat.pow 2 (Terms.outer v)))
        (cachedWord b 16 false 0 ∅ v)
    else 0

theorem cachedInitial_eq (b x X D : ℕ) (hx : x ≤ 7) :
    cachedInitial b x X D = initial b x X D := by
  refine census_congr _ fun v hv => ?_
  simp only [cachedWord_eq _ _ _ _ _ v (hv.le.trans hx)]

def cachedRankPair (x X D y Y H : ℕ) :=
  Nat.mul (cachedInitial 832 x X D) (cachedInitial (832*24) y Y H)

theorem cachedRankPair_eq (x X D y Y H : ℕ) (hx : x ≤ 7) (hy : y ≤ 7) :
    cachedRankPair x X D y Y H = rankPair x X D y Y H := by
  unfold cachedRankPair rankPair
  rw [cachedInitial_eq _ _ _ _ hx,cachedInitial_eq _ _ _ _ hy]

def cachedAmount (U q x y X D Y H z i : ℕ) :=
  if validShape x y X Y z then
    if Nat.ble (D+H) i && Nat.ble (i-(D+H)) (q-x-y-z) then
      Nat.mul (Nat.mul (extra U (q-x-y-z) (i-(D+H))) (Nat.pow 512 (21-(x+y+X+Y))))
        (cachedRankPair x X D y Y H)
    else 0
  else 0

theorem cachedAmount_eq (U q x y X D Y H z i : ℕ) :
    cachedAmount U q x y X D Y H z i = amountWord U q x y X D Y H z i := by
  unfold cachedAmount amountWord
  split
  next h =>
    have E := (validShape_iff _ _ _ _ _).mp h
    rw [cachedRankPair_eq _ _ _ _ _ _ E.1.2 E.2.1.2]
  · rfl

def cachedSnap (U q x y X D Y H Z i : ℕ) :=
  if Nat.ble Z (q-x-y) then
    Nat.mul (splitAt U (q-x-y) Z) (cachedAmount U q x y X D Y H Z i)
  else 0

def cachedSlice (U q x y A B Z i : ℕ) :=
  if Nat.ble B y then
    tally (y-B+1) fun H =>
      if Nat.ble A x then tally (x-A+1) fun D => cachedSnap U q x y A D B H Z i
      else 0
  else 0

def cachedEarly (U q A B Z i : ℕ) :=
  tally (q+1) fun x => tally (q-x+1) fun y =>
    Nat.mul (pairWeight q x y) (cachedSlice U q x y A B Z i)

theorem cachedEarly_eq (U q x y z i : ℕ) :
    cachedEarly U q x y z i = earlyWord U q x y z i := by
  simp only [cachedEarly,cachedSlice,cachedSnap,cachedAmount_eq,earlyWord,sliceWord,snapWord]

end
end Pair54.Row.Live.ScoredOpening.Collect.Band

-- 2026-12-18, Kasimir. Both opening books on each second
-- endpoint use the same validated occupancy mask.
namespace Pair54.Row.Live.ScoredOpening.Collect.Band
open Terms Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 920000

def cachedLayer (U : ℕ) (s t i j l : Bool) (x y z p d : ℕ) :=
  census x fun X => census y fun Y => census z fun Z =>
    let v := X+Y+Z
    if Nat.beq (v 4) p && Nat.beq (v 0) d then
      Nat.mul (multiplicity i j l v)
        (Nat.mul (cachedWord 256 U s 1 (bits i j l) X)
          (cachedWord (256*24) U t 1 (bits i j l) Y))
    else 0

theorem cachedLayer_eq (U : ℕ) (s t i j l : Bool) (x y z p d : ℕ) (h : x+y+z ≤ 7) :
    cachedLayer U s t i j l x y z p d = rankLayer U s t i j l x y z p d := by
  unfold cachedLayer rankLayer
  refine census_congr _ fun X hX => census_congr _ fun Y hY =>
    census_congr _ fun Z hZ => ?_
  simp only [cachedWord_eq 256 U s _ _ X (by omega),
    cachedWord_eq (256*24) U t _ _ Y (by omega)]

def cachedSecond (U : ℕ) (s t : Bool) (x y z p d : ℕ) :=
  both fun i => both fun j => both fun l => cachedLayer U s t i j l x y z p d

def cachedMix (U x y z p d : ℕ) :=
  if Nat.ble (x+y+z) 6 then blend U fun s t => cachedSecond U s t x y z p d
  else mixedWord U x y z p d

theorem cachedMix_eq (U x y z p d : ℕ) :
    cachedMix U x y z p d = mixedWord U x y z p d := by
  simp only [cachedMix,Nat.ble_eq]
  split
  next h =>
    have H : x+y+z ≤ 7 := by omega
    unfold mixedWord
    refine congrArg (blend U) (funext fun s => funext fun t => ?_)
    unfold cachedSecond secondWord
    exact congrArg both (funext fun i => congrArg both (funext fun j =>
      congrArg both (funext fun l => cachedLayer_eq U s t i j l x y z p d H)))
  · rfl

end
end Pair54.Row.Live.ScoredOpening.Collect.Band

-- 2026-12-18, Kasimir. Both opening score planes can
-- use the shared signed score moments in the grouped test.
namespace Pair54.Row.Live.ScoredOpening.Collect.Band
open Terms Flow Radix.PairedRows
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 880000

def cachedSubtotal (U q e : ℕ) (v : Rows) :=
  walk q fun n i p d => pile v q e n i p d (cachedEarly U q) (cachedMix U)

theorem cachedSubtotal_eq (U q e : ℕ) (v : Rows) :
    cachedSubtotal U q e v = batches U q e v := by
  have E : cachedEarly U q = earlyWord U q := by
    funext x y z i
    exact cachedEarly_eq U q x y z i
  have F : cachedMix U = mixedWord U := by
    funext x y z p d
    exact cachedMix_eq U x y z p d
  exact congrArg₂ (fun A B => walk q fun n i p d => pile v q e n i p d A B) E F

def cachedTest (U q u y p d e : ℕ) (v : Rows) :=
  decideBill e (cachedSubtotal U q e v) (Input.tickets p d (End.field 384 u) (End.field 384 y))

theorem cachedTest_eq (U q u y p d e : ℕ) (v : Rows) :
    cachedTest U q u y p d e v = pairedTest U q u y p d e v :=
  congrArg (fun z => decideBill e z (Input.tickets p d (End.field 384 u) (End.field 384 y)))
    (cachedSubtotal_eq U q e v)

end
end Pair54.Row.Live.ScoredOpening.Collect.Band
