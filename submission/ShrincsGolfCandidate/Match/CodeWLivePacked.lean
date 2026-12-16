-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.Match.CodeWLivePrefix
import ShrincsGolfCandidate.Match.CodeWLiveBooks

/-! Transport the two fork histograms through eleven middle rounds
and two different head laws. Charge the floors at the actual points
where the packed implementation rounds. -/
namespace Pair54.Row.Live.Pairs.Fork.Run
open ShrincsGolfCandidate.CodeW Finset Flow Radix Function
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 260000
set_option maxRecDepth 8000
set_option exponentiation.threshold 100000
variable {q k n j a b m : ℕ}

def stack (a b k n : ℕ) := Radix.join 1 (fun i => ⌊beginAt a b k i⌋₊) n

def hist (q k : ℕ) : ℕ → Rows
  | 0 => Flow.cells q 7 fun a b _ => stack a b k 79
  | n+1 => Stripe.step q 7 79 (Radix.book k).law (hist q k n)

def result (q k : ℕ) := Fold.collapse q 79 (Stripe.startFast q 7 (mask 79)
  4 0 28 32 (hist q k 11) (Radix.book k).first (Radix.book k).raw (Radix.book k).synth)

theorem digit (a b k i : ℕ) : ⌊beginAt a b k i⌋₊ < 2^197 := by
  apply Nat.floor_lt (bounds _ _ _ _).1 |>.mpr
  exact lt_of_le_of_lt (bounds _ _ _ _).2 (by norm_num)

theorem stack_ok (a b k : ℕ) : RowOk 79 (stack a b k 79) ∧
    ∀ j < 79, get (stack a b k 79) j = ⌊beginAt a b k j⌋₊ := by
  have one (i) : RowOk 1 ⌊beginAt a b k i⌋₊ := by
    have e := digit a b k i
    refine ⟨fun j => ?_,by rw [pow_one]; exact e.trans (by decide)⟩
    exact lt_of_le_of_lt ((Nat.mod_le _ _).trans (Nat.div_le_self _ _)) e
  have h := join_spec 79 (fun i _ => one i)
  rw [one_mul] at h
  refine ⟨h.1,fun j hj => ?_⟩
  have e := h.2 j 0 (by decide)
  rw [one_mul,add_zero,if_pos hj,Radix.get,Radix.get,pow_zero,Nat.div_one,
    Nat.mod_eq_of_lt ((digit _ _ _ _).trans (by decide : 2^197 < B))] at e
  exact e

theorem grid (q k n : ℕ) : GridOk 79 (hist q k n) ∧ NoOwn (hist q k n) := by
  cases n <;> rw [hist]
  · exact ⟨grid_cells _ (fun a b _ => (stack_ok a b k).1), no_cells _ _⟩
  · refine ⟨step_ok _ _ _ _ _,?_⟩; rw [Stripe.step]; exact no_cells _ _

theorem rep_eq {p : Pop} (hp : load p = q) : population (representative q p) = p := by
  rw [representative,dif_pos (realize p hp)]
  exact (realize p hp).choose_spec

theorem packed_mid (s : Bool) (hk : k ≤ 2) (hq : q ≤ 28) (hn : n ≤ 11)
    (hj : j < 79) (p : Pop) (hp : load p = q) :
    bracket (exactBin q s k n j p) (Radix.lookup 7 j (hist q k n) p) (error q n) := by
  induction n generalizing p j with
  | zero =>
    rw [exactBin,show error q 0 = 1 by simp [error],Radix.lookup]
    suffices (if p 1 < 7+1-p 0 then get (atH (hist q k 0) (p 0) (p 1) (p 2)) j else 0)
        = ⌊beginAt (p 0) (p 1) k j⌋₊ by
      rw [this]; exact floor_bracket _ (bounds _ _ _ _).1
    rw [load,Fin.sum_univ_four] at hp
    split
    · rw [hist]
      rw [at_cells _ _ _ _ _ _ (by omega)]
      split
      · exact (stack_ok _ _ _).2 _ hj
      · simp [beginAt,show ¬(0 < p 0 ∧ p 0+p 1 ≤ 6) by omega]
    · simp [beginAt,show ¬(0 < p 0 ∧ p 0+p 1 ≤ 6) by omega]
  | succ n ih =>
    let κ := representative q p
    have eq : population κ = p := rep_eq hp
    have lo : 2 ≤ (col n).val := by change 2 ≤ (15-(n+3)+0)%15; omega
    obtain ⟨ok,nv⟩ := grid q k n
    have h := middle_error lo (col_lt (by omega)) (Axis.law 16 s hk) nv hj hq κ ok
      (cont (exactBin q s k n) j) (E := error q n)
      (fun d u => by unfold cont; split; exact exact_bounds q s (by omega) _ _ _; norm_num)
      (fun d hd u => if_neg (by omega))
      (fun d hd u hu => by rw [cont,if_pos hd]; exact ih (by omega) (by omega) u hu)
    dsimp only at h
    rw [eq] at h
    rw [hist,exactBin,show error q (n+1) = error q n+q+1+78*24*2^20+1 by unfold error; ring]
    exact h

theorem over_cap (bad : 7 < a+b) (hb : b < 8) (q k j h e : ℕ) :
    lowAt 7 (hist q k 11) a j h b e = 0 := by
  cases h with
  | zero =>
    rw [lowAt,hist,Stripe.step,at_cells _ _ _ _ _ _ hb,if_neg (by omega),get_zero]
  | succ h => rw [lowAt,if_neg (not_le.mpr bad)]

theorem head_low (q k j : ℕ) (ha : 0 < a) (h b e t : ℕ) (hb : b < 8) :
    (roundedBackground 1 2)^[h] (Radix.lookup 7 j (hist q k 11)) (state4 a b e t) =
      lowAt 7 (hist q k 11) a j h b e := by
  induction h generalizing b e t with
  | zero =>
    change (if b < 7+1-a then get (atH (hist q k 11) a b e) j else 0) = _
    split
    · rfl
    · exact (over_cap (by omega) hb q k j 0 e).symm
  | succ h ih =>
    have step (g : Pop → ℕ) (p : Pop) : roundedBackground 1 2 g p =
        (14*g (addClass p 3)+(g (addClass p 1)+g (addClass p 2)))/16 := by
      rw [roundedBackground,rounded,Fin.sum_univ_four]
      change (0 * _ + 1 * _ + 1 * _ + 14 * _) / 16 = _
      rw [zero_mul,zero_add,one_mul,one_mul,add_comm]
    rw [iterate_succ_apply',step,add1,add2,add3,ih _ _ _ hb,ih _ _ _ hb]
    have eq (b e t : ℕ) (bad : 7 < a+b) :
        (roundedBackground 1 2)^[h] (Radix.lookup 7 j (hist q k 11)) (state4 a b e t) = 0 := by
      clear ih
      induction h generalizing b e t with
      | zero => exact if_neg (show ¬ b < 7+1-a by omega)
      | succ h ih =>
        rw [iterate_succ_apply',step,add1,add2,add3,ih _ _ _ bad,ih _ _ _ (by omega),ih _ _ _ bad]
    rw [lowAt]
    split
    · rw [ih _ _ _ (by omega)]
    · rw [eq _ _ _ (by omega),over_cap (by omega) hb,over_cap (by omega) hb]

theorem head_rest (q k j : ℕ) (ha : 0 < a) (h o e t : ℕ) :
    (roundedBackground 1 3)^[o] ((roundedBackground 1 2)^[h] (Radix.lookup 7 j (hist q k 11)))
      (state4 a 0 e t) = restAt 7 (hist q k 11) a j h o e := by
  induction o generalizing e t with
  | zero => exact head_low q k j ha _ _ _ _ (by decide)
  | succ o ih =>
    have step (g : Pop → ℕ) (p : Pop) : roundedBackground 1 3 g p =
        (14*g (addClass p 3)+2*g (addClass p 2))/16 := by
      rw [roundedBackground,rounded,Fin.sum_univ_four]
      change (0 * _ + 0 * _ + 2 * _ + 14 * _) / 16 = _
      rw [zero_mul,zero_mul,zero_add,zero_add,add_comm]
    rw [iterate_succ_apply',step,add2,add3,ih,ih,restAt]

theorem head_suffix (s : Bool) (hk : k ≤ 2)
    (hq : q ≤ 28) (p : Pop)
    (ha : 0 < a) (e t : ℕ) (hp : a+e+t+p 3+p 2 = q) (hj : j < 79) :
    bracket (propagate 1 p (exactBin q s k 11 j) (state4 a 0 e t))
      (restAt 7 (hist q k 11) a j (p 2) (p 3) e) (error q 11+p 2+p 3) := by
  rw [← head_rest q k j ha _ _ _ t]
  apply propagate_error (by decide)
  intro u hu
  simp [load,state4,Fin.sum_univ_four] at hu
  exact packed_mid s hk hq le_rfl hj u (by rw [load,Fin.sum_univ_four]; omega)

theorem head_zero (s : Bool) (hk : k ≤ 2)
    (hq : q ≤ 28) (p : Pop)
    (e t : ℕ) (hp : e+t+p 3+p 2 = q) (hj : j < 79) :
    bracket (propagate 1 p (exactBin q s k 11 j) (state4 0 0 e t))
      0 (error q 11+p 2+p 3) := by
  let v := Radix.lookup 7 j (hist q k 11)
  have keep (c : Fin 4) (m : ℕ) (f : Pop → ℕ) (z : ∀ x : Pop, x 0 = 0 → f x = 0) :
      ∀ x : Pop, x 0 = 0 → (roundedBackground 1 c)^[m] f x = 0 := by
    induction m with
    | zero => exact z
    | succ m ih =>
      intro x hx
      have empty (d : Fin 4) (hd : d ≠ 0) : addClass x d 0 = 0 := by simp [addClass,hx,hd]
      have zero : traffic 1 c 0 = 0 := by unfold traffic; split_ifs <;> rfl
      unfold roundedBackground at ih
      rw [iterate_succ_apply',roundedBackground,rounded,Fin.sum_univ_four,zero,
        ih _ (empty 1 (by decide)),ih _ (empty 2 (by decide)),ih _ (empty 3 (by decide))]
      simp
  have z : ∀ x : Pop, x 0 = 0 → v x = 0 := by
    intro x hx
    rw [show v x = _ from Radix.lookup.eq_def _ _ _ _,hx]
    split
    next h => rw [(grid q k 11).2 _ (by omega),get_zero]
    next => rfl
  have zero := keep 3 (p 3) _ (keep 2 (p 2) v z) (state4 0 0 e t) rfl
  have err := propagate_error (r := 1) (by decide) p (exactBin q s k 11 j) v
    (error q 11) (state4 0 0 e t) (fun u hu => packed_mid s hk hq le_rfl hj u
      (by rw [hu]; simpa [load,state4,Fin.sum_univ_four] using hp))
  rw [propagateNat,zero] at err
  exact err

def afterOne (q k j h o : ℕ) (i : Cell) :=
  if j < i.2 ∨ i.1.1 = 0 then 0 else
    restAt 7 (hist q k 11) i.1.1 (j-i.2) h o i.1.2

/-- Only the round-one coefficients still occur in this expression.
The continuation uses the verified packed middle and terminal rows. -/
theorem head_one (s : Bool) (hk : k ≤ 2)
    (hq : q ≤ 28) (κ : State q)
    (hm : population κ 0 + population κ 1 ≤ 7) (hj : j < 79) :
    let p := population κ
    bracket (localStep 16 s 1 κ fun x t =>
      x^k * cont (exactBin q s k 11) j (fine 1 p x) t)
      (roundedDot (Live.cells (p 0+p 1)) (Live.coeff 16 s 1 (p 0) (p 1) k)
        (afterOne q k j (p 2) (p 3)))
      (error q 11+p 2+p 3+78*24*2^20+1) := by
  let p := population κ

  let F := cont (exactBin q s k 11) j
  have drop (d) (hd : j < d) (u) : F d u = 0 := if_neg (by omega)
  apply fine_step 16 s (r := 1) (by decide) κ k (error q 11+p 2+p 3) F _
    (by omega) hm (drop _ hj)
  intro i hi
  refine ⟨transfer_le (by decide) _ _ _ _ (transfer_le (by decide) _ _ _ _ ?_) _,?_⟩
  · intro u
    unfold F cont
    split
    · exact (exact_bounds q s (by decide : 11 ≤ 13) k _ _).2
    · norm_num
  by_cases big : j < i.2
  · have eq : F i.2 = (fun _ => (0:ℚ)*0) := funext fun _ => by rw [drop _ big,zero_mul]
    rw [eq,propagate_mul,zero_mul,afterOne,if_pos (Or.inl big)]
    simp [bracket]
    positivity
  have sz := rebuild_load _ hi
  have pop := population_load κ
  simp [load,Fin.sum_univ_four,rebuild] at sz pop
  have stay : F i.2 = exactBin q s k 11 (j-i.2) := funext fun _ => if_pos (le_of_not_gt big)
  simp only [stay,afterOne,or_iff_right big]
  unfold rebuild
  split
  next hz =>
    rw [hz]
    exact head_zero s hk hq _ _ _ (by omega) (by omega)
  next hz => exact head_suffix s hk hq _ (by omega) _ _ (by omega) (by omega)

/-- Round one uses both books with a common continuation. -/
def suffix1 (q k j : ℕ) (s : Bool) := exactBin q s k 12 j

def before1 (q k j : ℕ) (p : Pop) :=
  (3*suffix1 q k j true p + 5*suffix1 q k j false p)/8

theorem suffix1_bounds (q k j : ℕ) (s : Bool) (p : Pop) :
    0 ≤ suffix1 q k j s p ∧ suffix1 q k j s p ≤ 2^196 :=
  exact_bounds q s (by decide : 12 ≤ 13) k j p

theorem suffix1_none {p : Pop} (hp : load p = q) (hj : j < 79)
    (bad : 7 < p 0+p 1 ∨ p 0 = 0) (k : ℕ) (s : Bool) : suffix1 q k j s p = 0 := by

  let κ := representative q p
  have e : population κ = p := rep_eq hp
  rw [← e] at bad
  have score79 (d : Sample q 1) : fine 1 (population κ) (portion 16 s 1 κ d) = 79 := by
    by_cases big : 7 < population κ 0 + population κ 1
    · simp [fine,big]
    have no (a : Slot 1) : ¬ accepts 16 s 1 κ d a := by
      intro hit
      have := High.opened_all (by decide : (1 : Fin 15).val < 14) (bad.resolve_left big) hit
      change 16 ≤ _ at this
      omega
    have z : portion 16 s 1 κ d = 0 := by simp [portion,no,umean]
    simp [fine,z]

  rw [suffix1,exactBin,show col 11 = 1 from rfl,← localStep_eq 16 s (by decide)]
  change umean (Sample q 1) (fun d => portion 16 s 1 κ d ^ k *
    cont _ j (fine 1 p (portion 16 s 1 κ d)) _) = _
  simp only [e] at score79
  simp only [score79,cont,if_neg (show ¬79 ≤ j by omega),mul_zero,umean_const]

def oneRow (q k j : ℕ) (s : Bool) (p : Pop) :=
  localAt ((second 16 k s).getD (12*p 0+p 1) [])
    (fun i e r => restAt 7 (hist q k 11) i r (p 2) (p 3) e) j

theorem suffix1_ok (s : Bool) (hk : k ≤ 2) (hq : q ≤ 28)
    (h : HeadDigits 16 k s 1 7 (second 16 k s)) (p : Pop) (hp : load p = q)
    (ha : 0 < p 0) (hm : p 0+p 1 ≤ 7) (hj : j < 79) :
    bracket (suffix1 q k j s p) (oneRow q k j s p)
      (error q 11+q+78*24*2^20+1) := by
  let κ := representative q p
  have e : population κ = p := rep_eq hp
  have step := head_one s hk hq κ (by rw [e]; exact hm) hj
  dsimp only at step
  rw [e] at step
  have key := sparse _ j _ _ (afterOne q k j (p 2) (p 3))
    (valid_at (second_valid 16 k s) (by omega) (hm.trans (by decide)))
    (h _ _ ha (by omega) hm) (by intro i h; simp [afterOne,h])
  have zero (i : Cell) (hn : ¬Retained (i.1.1,i.1.2)) :
      afterOne q k j (p 2) (p 3) i = 0 := by
    simp only [Retained] at hn
    rw [afterOne]
    split
    · rfl
    next t =>
      have hi : 7 < i.1.1 := by omega
      have z (o e : ℕ) : restAt 7 (hist q k 11) i.1.1 (j-i.2) (p 2) o e = 0 := by
        induction o generalizing e with
        | zero => exact over_cap (by omega) (by decide) _ _ _ _ _
        | succ o ih => simp [restAt,ih]
      exact z _ _
  rw [key zero] at step
  rw [suffix1,exactBin,show col 11 = 1 from rfl]
  rw [load,Fin.sum_univ_four] at hp
  have one : localAt ((second 16 k s).getD (12*p 0+p 1) [])
      (fun i t d => afterOne q k j (p 2) (p 3) (⟨i,t⟩,j-d)) j = oneRow q k j s p := by
    unfold oneRow localAt dots
    apply congrArg (fun x : ℕ => x / 2^176)
    refine sum_congr rfl fun n hn => sum_congr rfl fun d he => ?_
    have hx := valid_at (second_valid 16 k s) (by omega) (hm.trans (by decide))
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hx
    rw [mem_range,List.length_map] at hn
    have pos := (hx.2 _ (List.getElem_mem hn)).1
    simp only [List.getD_eq_getElem _ 0 hn]
    have := mem_range.mp he
    simp only [afterOne,childKey] at pos ⊢
    rw [if_neg (by omega),show j-(j-d)=d by omega]
  rw [one] at step
  exact ⟨step.1,step.2.trans (add_le_add le_rfl (Nat.cast_le.mpr (by omega)))⟩

theorem mix_ok (hk : k ≤ 2) (hq : q ≤ 28)
    (h : ∀ s, HeadDigits 16 k s 1 7 (second 16 k s)) (p : Pop) (hp : load p = q)
    (ha : 0 < p 0) (hm : p 0+p 1 ≤ 7) (hj : j < 79) :
    bracket (before1 q k j p) (mixAt q 7 (hist q k 11) (second 16 k false)
      (second 16 k true) (p 0) (p 1) (p 2) j) suffixErr := by
  have lane (s) := suffix1_ok s hk hq (h s) p hp ha hm hj
  have b := mix_error (lane true) (lane false)
  rw [add_comm (3 * oneRow _ _ _ _ _)] at b
  rw [load,Fin.sum_univ_four] at hp
  rw [mixAt,show q - p 0 - p 1 - p 2 = p 3 by omega]
  exact ⟨b.1,b.2.trans (add_le_add le_rfl (Nat.cast_le.mpr (by unfold suffixErr error; omega)))⟩

/-- Delay the background draws until the first rank is known. -/
def nextBin (q k j a b h t : ℕ) :=
  if a = 0 then 0 else expandAt q 7 (weights 16 2) (weights 16 3) (hist q k 11)
    (second 16 k false) (second 16 k true) a j t b h

theorem next_zero (q k j a b h t : ℕ) (bad : 7 < a+b ∨ a = 0) :
    nextBin q k j a b h t = 0 := by
  by_cases z : a = 0
  · simp [nextBin,z]
  cases t <;> simp only [nextBin,z,if_false,expandAt,not_le.mpr (bad.resolve_right z)]

theorem next_up (q k j a b h t : ℕ) :
    nextBin q k j a b h (t+1) =
      let y := weights 16 2
      let z := weights 16 3
      (y * nextBin q k j a (b+1) h t + ((3*y+4*z)*nextBin q k j a b (h+1) t +
        12*(y+z)*nextBin q k j a b h t))/1024 := by
  by_cases bad : 7 < a+b ∨ a = 0
  · simp only [next_zero _ _ _ a b _ _ bad,next_zero _ _ _ a (b+1) _ _ (by omega),
      mul_zero,add_zero,Nat.zero_div]
  · simp only [nextBin,show a ≠ 0 by omega,if_false,expandAt,if_pos (show a+b ≤ 7 by omega)]

theorem spread_ok (hk : k ≤ 2) (hq : q ≤ 28)
    (h : ∀ s, HeadDigits 16 k s 1 7 (second 16 k s)) (hj : j < 79)
    (a b e o t : ℕ) (sz : a+b+e+o+t = q) :
    let x := (spread 16 ^ t) (before1 q k j) (state4 a b e o)
    let v := nextBin q k j a b e t
    (v:ℚ) ≤ x ∧ x ≤ v+decay 16 t := by
  dsimp only
  induction t generalizing b e o with
  | zero =>
    rw [pow_zero,Module.End.one_apply,decay,pow_zero,one_mul,Nat.cast_zero,add_zero]
    have hp : load (state4 a b e o) = q := by simpa [load,Fin.sum_univ_four,state4] using sz
    by_cases bad : 7 < a+b ∨ a = 0
    · have z := suffix1_none hp hj (show 7 < state4 a b e o 0 + state4 a b e o 1 ∨
          state4 a b e o 0 = 0 from bad) k
      simp [before1,z,next_zero _ _ _ _ _ _ _ bad]
    · rw [nextBin,if_neg (by omega),expandAt,if_pos (by omega)]
      have base := mix_ok hk hq h (state4 a b e o) hp (show 0 < a by omega) (show a+b ≤ 7 by omega) hj
      rw [show state4 a b e o 0 = a from rfl,show state4 a b e o 1 = b from rfl,show state4 a b e o 2 = e from rfl] at base
      exact base
  | succ t ih =>
    rw [pow_succ',Module.End.mul_apply,spread_apply,next_up]
    have est := rounding _ _ _ _ _ _ _ (ih (b+1) e o (by omega))
      (ih b (e+1) o (by omega)) (ih b e (o+1) (by omega)) (y := weights 16 2) (z := weights 16 3)
    refine ⟨est.1,est.2.trans (add_le_add le_rfl ?_)⟩
    change rate 16 * decay 16 t + 1 ≤ decay 16 (t+1)
    rw [decay,decay,pow_succ']
    push_cast
    linarith only [mul_le_of_le_one_left (Nat.cast_nonneg (α := ℚ) t) (rate_bounds 16).2]

def shiftTest (q k j : ℕ) (s : Bool) (d : ℕ) :=
  if j < d then (fun _ : Pop => (0:ℚ)) else suffix1 q k (j-d) s

theorem first_dot (s : Bool) (hj : j < 79) (p : Pop) (hp : load p = q)
    (ha : p 0 < 8) (hm : p 0+p 1 ≤ 11) (k : ℕ) :
    exactBin q s k 13 j p = ∑ i ∈ Live.cells (p 0+p 1),
      Live.coeff 16 s 0 (p 0) (p 1) k i *
        propagate 0 p (shiftTest q k j s i.2) (rebuild (p 0+p 1) i) := by
  let κ := representative q p
  have e : population κ = p := rep_eq hp
  rw [← e] at ha hm
  let F := shiftTest q k j s
  have eq (x : ℚ) (p : Pop) :
      propagate 0 (population κ) (fun t => x^k * F (fine 0 (population κ) x) t) p =
      if x = 0 then 0 else x^k * propagate 0 (population κ) (F (min 23 (logScore x))) p := by
    rw [propagate_mul]
    by_cases h : x = 0
    · have z : F 79 = (fun _ => (0:ℚ) * 0) := by simp [F,shiftTest,hj]
      rw [if_pos h,show fine 0 (population κ) x = 79 by simp [fine,h],z,propagate_mul,zero_mul,mul_zero]
    · simp [fine,h,not_le.mpr ha,not_lt.mpr hm]

  rw [exactBin,show col 12 = 0 from rfl,local_rank 16 s (by decide) κ,rankStep_zero 16 s (by decide)]
  rw [← e]
  have E : cont (exactBin q s k 12) j = F := by
    funext d u
    simp only [cont,F,shiftTest,suffix1]
    split <;> split <;> first | rfl | omega
  rw [E]
  change rankLaw _ _ _ _ _ (fun x p => propagate 0 (population κ)
    (fun t => x^k * F (fine 0 (population κ) x) t) p) = _
  simp only [eq]
  exact local_dot 16 s (by decide : (0 : Fin 15).val < 14) κ k
    (fun d => propagate 0 (population κ) (F d))

theorem pushed (s : Bool) (hj : j < 79) (a b t : ℕ) (sz : a+b+t=q)
    (ha : a < 8) (hm : a+b ≤ 11) (k : ℕ) :
    (outsideOp 16 ^ t) (exactBin q s k 13 j) (state4 a b 0 0) =
      ∑ i ∈ Live.cells (a+b), Live.coeff 16 s 0 a b k i *
        (spread 16 ^ t) (shiftTest q k j s i.2) (rebuild (a+b) i) := by
  rw [out_group]
  simp only [spread_sum 16 t a b,mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun h hh => ?_
  have hp : load (state4 a b h (t-h)) = q := by
    have := mem_range.mp hh
    simp [load,state4,Fin.sum_univ_four]; omega
  rw [first_dot s hj _ hp ha hm k,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

def both (q k j : ℕ) : Pop → ℚ :=
  (3/8:ℚ) • exactBin q true k 13 j + (5/8:ℚ) • exactBin q false k 13 j

def tailBin (q k j : ℕ) (i : Cell) :=
  if j < i.2 then (fun _ : Pop => (0:ℚ)) else before1 q k (j-i.2)

theorem tail_mix (q k j : ℕ) (i : Cell) :
    tailBin q k j i =
      (3/8:ℚ) • shiftTest q k j true i.2 + (5/8:ℚ) • shiftTest q k j false i.2 := by
  funext p
  simp only [tailBin,shiftTest,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  split
  · ring
  · rw [before1]; ring

theorem pushed_mix (hj : j < 79) (a b t : ℕ) (sz : a+b+t=q)
    (ha : a < 8) (hm : a+b ≤ 11) (k : ℕ) :
    (outsideOp 16 ^ t) (both q k j) (state4 a b 0 0) =
      ∑ i ∈ Live.cells (a+b), Live.coeff 16 false 0 a b k i *
        (spread 16 ^ t) (tailBin q k j i) (rebuild (a+b) i) := by
  have e : Live.coeff 16 true 0 a b k = Live.coeff 16 false 0 a b k := rfl
  simp only [both,tail_mix,map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    pushed _ hj a b t sz ha hm,e,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem initial_skip (s : Bool) (hj : j < 79) (p : Pop) (hp : load p = q)
    (bad : p 0 = 0 ∨ 8 ≤ p 0 ∨ 11 < p 0+p 1) (k : ℕ) :
    exactBin q s k 13 j p = 0 := by
  obtain ⟨κ,rfl⟩ := realize p hp
  rw [exactBin,show col 12 = 0 from rfl,← localStep_eq 16 s (by decide)]
  have he := rep κ
  generalize he' : representative q (population κ) = η at he ⊢
  have eq (d : Sample q 0) : fine 0 (population κ) (portion 16 s 0 η d) = 79 := by
    rw [← he]
    rw [← he] at bad
    by_cases large : 8 ≤ population η 0 ∨ 11 < population η 0 + population η 1
    · exact if_pos (Or.inr large)
    have no (a : Slot 0) : ¬ accepts 16 s 0 η d a := by
      intro hit
      have := High.opened_all (by decide : (0 : Fin 15).val < 14) (bad.resolve_right large) hit
      change 16 ≤ _ at this
      omega
    have z : portion 16 s 0 η d = 0 := by simp [portion,no,umean]
    simp [fine,z]

  simp only [eq,cont,if_neg (show ¬79 ≤ j by omega),mul_zero,umean_const]

theorem outer_skip (hj : j < 79) (a b t : ℕ) (sz : a+b+t=q)
    (bad : a = 0 ∨ 8 ≤ a ∨ 11 < a+b) (k : ℕ) :
    (outsideOp 16 ^ t) (both q k j) (state4 a b 0 0) = 0 := by
  rw [out_group]
  refine sum_eq_zero fun h hh => ?_
  have hp : load (state4 a b h (t-h)) = q := by
    have := mem_range.mp hh
    simp [load,state4,Fin.sum_univ_four]; omega
  have z (s) := initial_skip s hj _ hp bad k
  simp [both,z]

def afterZero (q k j t : ℕ) (i : Cell) :=
  if j < i.2 then 0 else nextBin q k (j-i.2) i.1.1 0 i.1.2 t

def startRow (q k j a b t : ℕ) :=
  localAt ((Radix.book k).first.getD (12*a+b) [])
    (fun i e r => expandAt q 7 (weights 16 2) (weights 16 3) (hist q k 11)
      (second 16 k false) (second 16 k true) i r t 0 e) j

theorem first_read (ha : 0 < a) (ha' : a < 8) (hm : a+b ≤ 11)
    (d : HeadDigits 16 k false 0 11 (Radix.book k).first) (q j t : ℕ) :
    roundedDot (Live.cells (a+b)) (Live.coeff 16 false 0 a b k) (afterZero q k j t) =
    startRow q k j a b t := by
  have hx := valid_at (first_valid k) ha' hm
  have skip (i : Cell) (hn : ¬Retained (i.1.1,i.1.2)) : afterZero q k j t i = 0 := by
    simp only [Retained] at hn
    simp [afterZero,next_zero _ _ _ i.1.1 0 _ _ (by omega)]
  rw [sparse _ j _ _ _ hx (d _ _ ha ha' hm) (by intro i h; simp [afterZero,h]) skip]
  unfold startRow localAt dots
  apply congrArg (fun x : ℕ => x / 2^176)
  refine sum_congr rfl fun n hn => sum_congr rfl fun d he => ?_
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hx
  rw [mem_range,List.length_map] at hn
  have pos := (hx.2 _ (List.getElem_mem hn)).1
  have := mem_range.mp he
  simp only [afterZero,childKey,List.getD_eq_getElem _ 0 hn] at pos ⊢
  rw [if_neg (by omega),show j-(j-d)=d by omega,nextBin,if_neg (by omega)]

theorem start_row_ok (hk : k ≤ 2) (hq : q ≤ 28) (hj : j < 79)
    (d : HeadDigits 16 k false 0 11 (Radix.book k).first)
    (h : ∀ s, HeadDigits 16 k s 1 7 (second 16 k s))
    (a b t : ℕ) (sz : a+b+t=q) (ha : a < 8) (hm : a+b ≤ 11) :
    bracket ((outsideOp 16 ^ t) (both q k j) (state4 a b 0 0))
      (startRow q k j a b t) (rowError 16 t) := by
  by_cases z : a = 0
  · subst a
    rw [outer_skip hj _ _ _ sz (Or.inl rfl)]
    rw [startRow,mul_zero,zero_add,no_first b k (by omega)]
    simp [localAt,dots,bracket]
  rw [pushed_mix hj _ _ _ sz ha hm,← first_read (by omega) ha hm d]
  obtain ⟨κ,e⟩ := Axis.state_exists a b
  have hb := coeff_bounds 16 false (by decide : (0 : Fin 15).val < 14) κ k
  rw [e] at hb
  let val (i : Cell) := (spread 16 ^ t) (tailBin q k j i) (rebuild (a+b) i)
  have bound (i : Cell) (_ : i ∈ Live.cells (a+b)) : val i ≤ 2^196 := by
    apply spread_le
    intro p
    rw [tailBin]
    split
    · norm_num
    · rw [before1]
      linarith only [(suffix1_bounds q k (j-i.2) true p).2,
        (suffix1_bounds q k (j-i.2) false p).2]
  have est (i : Cell) (hi : i ∈ Live.cells (a+b)) :
      bracket (val i) (afterZero q k j t i) ⌈decay 16 t⌉₊ := by
    unfold val
    rw [afterZero,tailBin]
    split
    · change bracket ((spread 16 ^ t) 0 _) 0 _
      rw [map_zero]
      simp [bracket]
    next le =>
      have sz' := rebuild_load _ hi
      simp only [load,Fin.sum_univ_four] at sz'
      have r := spread_ok hk hq h (show j-i.2 < 79 by omega) i.1.1 0 i.1.2
        (a+b-i.1.1-i.1.2) t (by
          change i.1.1 + 0 + i.1.2 + (a+b-i.1.1-i.1.2) = a+b at sz'
          omega)
      exact ⟨r.1,r.2.trans (add_le_add le_rfl (Nat.le_ceil _))⟩
  have r := dot_error (Live.cells (a+b)) (Live.coeff 16 false 0 a b k) val _ _ hb.1 hb.2 bound est
  have := cells_bound hm
  exact ⟨r.1,r.2.trans (add_le_add le_rfl (Nat.cast_le.mpr (by unfold rowError; omega)))⟩

def exactGroup (q k j m : ℕ) :=
  (q.choose m : ℚ) * ∑ a ∈ range (m+1), drawWeight m (weights 16 0) (weights 16 1) a *
    (outsideOp 16 ^ (q-m)) (both q k j) (state4 a (m-a) 0 0)

def groupBin (q k j m : ℕ) := startAt q 7 (weights 16 0) (weights 16 1) (weights 16 2)
  (weights 16 3) (hist q k 11) (Radix.book k).first (second 16 k false) (second 16 k true) m j

def normBin (q k j m : ℕ) := groupBin q k j m / 2^(6*m)

theorem group_eq (q k j m : ℕ) :
    (↑(groupBin q k j m):ℚ) / (↑(2^(6*m):ℕ):ℚ) =
      (q.choose m:ℚ) * ∑ a ∈ range (min m 7 + 1),
        drawWeight m (weights 16 0) (weights 16 1) a * startRow q k j a (m-a) (q-m) := by
  rw [groupBin,startAt,Nat.cast_sum,sum_div,mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [show (2:ℕ)^(6*m) = 64^m by rw [pow_mul]; rfl]
  unfold drawWeight startRow
  push_cast
  ring

theorem group_skip (k : ℕ) (hj : j < 79) (hm : m ≤ q) (bad : m = 0 ∨ 11 < m) :
    exactGroup q k j m = 0 := by
  unfold exactGroup
  refine mul_eq_zero_of_right _ (sum_eq_zero fun a ha => ?_)
  have := mem_range.mp ha
  rw [outer_skip hj _ _ _ (by omega) (by omega),mul_zero]

theorem group_short (k : ℕ) (hj : j < 79) (hm : m ≤ q) :
    exactGroup q k j m =
    (q.choose m : ℚ) * ∑ a ∈ range (min m 7+1), drawWeight m (weights 16 0) (weights 16 1) a *
      (outsideOp 16 ^ (q-m)) (both q k j) (state4 a (m-a) 0 0) := by
  unfold exactGroup
  congr 1
  symm
  apply sum_subset (range_mono (by omega))
  intro a ha hn
  simp only [mem_range] at ha hn
  rw [outer_skip hj _ _ _ (by omega) (by omega),mul_zero]

theorem group_ok (h : Heads 16 k) (hk : k ≤ 2) (hq : q ≤ 28)
    (hj : j < 79) (hm : m ≤ q) (sm : m ≤ 11) :
    let v := normBin q k j m
    let x := exactGroup q k j m
    (v:ℚ) ≤ x ∧ x ≤ v + (Radix.charge 16 q m + 1) := by
  let W := drawWeight m (weights 16 0) (weights 16 1)
  let f (a : ℕ) := (outsideOp 16 ^ (q-m)) (both q k j) (state4 a (m-a) 0 0)
  let g (a : ℕ) := startRow q k j a (m-a) (q-m)
  let S := range (min m 7+1)
  have wp (a) : 0 ≤ W a := by unfold W drawWeight; positivity
  have est (a) (ha : a ∈ S) : bracket (f a) (g a) (rowError 16 (q-m)) := by
    have := mem_range.mp ha
    exact start_row_ok hk hq hj h.first h.later _ _ _ (by omega) (by omega) (by omega)
  have Z := floor_bracket (↑(groupBin q k j m) / (↑(2^(6*m):ℕ):ℚ)) (by positivity)
  rw [Nat.floor_div_eq_div,group_eq] at Z
  dsimp only
  rw [group_short k hj hm]
  constructor
  · exact Z.1.trans (mul_le_mul_of_nonneg_left (sum_le_sum fun a ha =>
      mul_le_mul_of_nonneg_left (est a ha).1 (wp a)) (by positivity))
  · have total : ∑ a ∈ S, W a ≤ shareIn 16 ^ m := by
      refine le_trans (sum_le_sum_of_subset_of_nonneg
        (show S ⊆ range (m+1) from range_mono (by omega)) (fun a _ _ => wp a)) ?_
      exact (draw_total _ _ _).le
    have b : ∑ a ∈ S, W a * f a ≤
        (∑ a ∈ S, W a * (g a : ℚ)) + shareIn 16 ^ m * rowError 16 (q-m) := by
      refine (sum_le_sum fun a ha => mul_le_mul_of_nonneg_left (est a ha).2 (wp a)).trans ?_
      simp only [mul_add,sum_add_distrib,← sum_mul]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right total (by positivity))
    refine le_trans (mul_le_mul_of_nonneg_left b (Nat.cast_nonneg (α := ℚ) (q.choose m))) ?_
    rw [mul_add,← mul_assoc,add_comm (Radix.charge 16 q m) 1,← add_assoc,Radix.charge]
    have z := Z.2
    rw [Nat.cast_one] at z
    exact add_le_add z le_rfl

theorem bucket_group (q k j : ℕ) (hj : j < 79) :
    mixed q k j =
    ∑ i ∈ range (min q 11), exactGroup q k j (i+1) := by
  rw [mixed,endpoint,endpoint]
  have e : (3 * seed 16 (exactBin q true k 13 j) q 0 +
      5 * seed 16 (exactBin q false k 13 j) q 0)/8 = seed 16 (both q k j) q 0 := by
    simp only [all_draws,both,map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  rw [e,grouped]
  change ∑ m ∈ range (q+1), exactGroup q k j m = _
  rw [sum_range_succ',group_skip _ hj (Nat.zero_le q) (.inl rfl),add_zero]
  symm
  apply sum_subset (range_mono (min_le_left _ _))
  intro i hi hn
  simp only [mem_range] at hi hn
  exact group_skip _ hj (by omega) (by omega)

theorem mixed_le (q k j : ℕ) : mixed q k j ≤ 2^196 := by
  have lane (s : Bool) : endpoint q k j s ≤ 2^196 := by
    rw [endpoint,← seed_eq (.inl rfl)]
    exact le_trans (umean_mono fun _ => (exact_bounds q s le_rfl _ _ _).2) (umean_const _ _).le
  unfold mixed
  linarith only [lane true,lane false]

theorem limits (h : Heads 16 k) (hk : k ≤ 2) (hq : q ≤ 28)
    (hj : j < 79) :
    bracket (mixed q k j)
      (∑ i ∈ range (min q 11), normBin q k j (i+1) % 2^197) Clip.err := by
  let S := range (min q 11)
  have est (i) (hi : i ∈ S) :=
    group_ok h hk hq hj (show i+1 ≤ q by have := mem_range.mp hi; omega)
      (show i+1 ≤ 11 by have := mem_range.mp hi; omega)
  have lo : (↑(∑ i ∈ S, normBin q k j (i+1)):ℚ) ≤ mixed q k j := by
    rw [bucket_group _ _ _ hj,Nat.cast_sum]
    exact sum_le_sum fun i hi => (est i hi).1
  have each (i) (hi : i ∈ S) : normBin q k j (i+1) < 2^197 := by
    have le : normBin q k j (i+1) ≤ ∑ t ∈ S, normBin q k j (t+1) :=
      single_le_sum (f := fun t => normBin q k j (t+1)) (fun _ _ => Nat.zero_le _) hi
    have b : (∑ i ∈ S, normBin q k j (i+1)) ≤ 2^196 := by
      exact_mod_cast lo.trans (mixed_le _ _ _)
    exact lt_of_le_of_lt (le.trans b) (by decide)
  rw [sum_congr rfl (fun i hi => Nat.mod_eq_of_lt (each i hi))]
  refine ⟨lo,?_⟩
  rw [bucket_group _ _ _ hj]
  refine (sum_le_sum fun i hi => (est i hi).2).trans ?_
  rw [sum_add_distrib,← Nat.cast_sum]
  apply add_le_add le_rfl
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,mul_one]
  refine le_trans (add_le_add ?_ le_rfl) (total_charge 16 q hq)
  rw [sum_range_succ']
  exact le_trans (sum_le_sum_of_subset_of_nonneg (range_mono (min_le_left _ _))
    (fun _ _ _ => charge_nn _ _ _)) (le_add_of_nonneg_right (charge_nn _ _ _))

/-- Low 197 bits per 384-bit slot after grouping the initial draw. -/
def valueAt (q k j : ℕ) := Fold.takeBin (result q k) j 384

theorem packed_error (hq : q ≤ 28) (hk : k ≤ 2) (hj : j < 79) :
    bracket (mixed q k j) (valueAt q k j) Clip.err := by
  have C := checked k
  rw [valueAt,result,final_read (grid _ _ _).1 hj C.raw C.synth C.first (by decide)
    (by decide) hq]
  exact limits ((Head.Strip.verified k hk).route (.inl rfl)) hk hq hj

theorem certify (hq : q ≤ 28) (hb : 0 < b) (f : ℕ)
    (test : f * 2^17 * b^2 ≤ credit a b (valueAt q 2) (valueAt q 0)) :
    Loss.units 176 f ≤ forks 16 q ((a : ℚ)/b) := by
  refine (test_le hb _ _ _ _ f (fun _ _ => le_rfl) (fun _ _ => le_rfl) test).trans ?_
  let t := (a:ℚ)/b
  let d := fun j => (valueAt q 2 j : ℚ) - t^2 * (valueAt q 0 j + (Clip.err:ℚ))
  rw [div_le_iff₀ (by positivity),mul_comm]
  refine le_trans ?_ (selected_bound q t ((range 79).filter fun j => 0 < d j))
  rw [sum_filter]
  apply sum_le_sum
  intro j hj
  have hj := mem_range.mp hj
  change max 0 (d j) ≤ _
  split
  next h =>
    rw [max_eq_right h.le]
    exact sub_le_sub (packed_error hq le_rfl hj).1 (mul_le_mul_of_nonneg_left
      (packed_error hq (by decide : 0 ≤ 2) hj).2 (sq_nonneg _))
  next h => exact max_le le_rfl (le_of_not_gt h)

end
end Pair54.Row.Live.Pairs.Fork.Run
