-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.Match.CodeWLiveRadix
namespace Pair54.Row.Live.Radix
open Flow Fold Stripe Finset
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000
set_option exponentiation.threshold 10000

/-! Check each common law once. The middle transitions use these same
rows for every load. The two heads have different floor positions. -/
theorem baseFine0 : gridCheck 79 Packed.Fine0base = true := by decide +kernel
theorem lawFine0 : Packed.Fine0law.all budgetCheck = true := by decide +kernel
theorem baseFine1 : gridCheck 79 Packed.Fine1base = true := by decide +kernel
theorem lawFine1 : Packed.Fine1law.all budgetCheck = true := by decide +kernel
theorem baseFine2 : gridCheck 79 Packed.Fine2base = true := by decide +kernel
theorem lawFine2 : Packed.Fine2law.all budgetCheck = true := by decide +kernel
theorem baseFork0 : gridCheck 28 Packed.Fork0base = true := by decide +kernel
theorem lawFork0 : Packed.Fork0law.all budgetCheck = true := by decide +kernel
theorem baseFork2 : gridCheck 28 Packed.Fork2base = true := by decide +kernel
theorem lawFork2 : Packed.Fork2law.all budgetCheck = true := by decide +kernel

theorem initial_ok {n : ℕ} {v : Rows} (h : gridCheck n v = true) (q l : ℕ) :
    GridOk n (cells q l fun a b _ => atH v a b 0) :=
  grid_cells _ fun _ _ _ => grid_sound h _ _ _

theorem avg3 {n j s a b c x y z : ℕ} (hj : j < n)
    (hs : s ≤ 187) (w : a+b+c ≤ 2^s) (hx : Small x) (hy : Small y) (hz : Small z) :
    get (down (mask n) (a*x+(b*y+c*z)) s) j =
      (a*get x j+(b*get y j+c*get z j))/2^s := by
  have h := get_avg hj hs (univ : Finset (Fin 3)) ![a,b,c] ![x,y,z]
    (by rw [Fin.sum_univ_three]; exact w)
    (by intro i _; rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl
        exacts [hx,hy,hz])
  rw [Fin.sum_univ_three,Fin.sum_univ_three,add_assoc,add_assoc] at h
  exact h

theorem avg2 {n j s a b x y : ℕ} (hj : j < n)
    (hs : s ≤ 187) (w : a+b ≤ 2^s) (hx : Small x) (hy : Small y) :
    get (down (mask n) (a*x+b*y) s) j = (a*get x j+b*get y j)/2^s := by
  simpa only [zero_mul,add_zero] using
    (avg3 (a := a) (b := b) (c := 0) hj hs (by omega) hx hy small_zero)

def lowAt (l : ℕ) (v : Rows) (i j : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0,b,e => get (atH v i b e) j
  | h+1,b,e => if i+b ≤ l then
      (14*lowAt l v i j h b e + (lowAt l v i j h (b+1) e + lowAt l v i j h b (e+1)))/16
    else 0

def restAt (l : ℕ) (v : Rows) (i j h : ℕ) : ℕ → ℕ → ℕ
  | 0,e => lowAt l v i j h 0 e
  | o+1,e => (14*restAt l v i j h o e + 2*restAt l v i j h o (e+1))/16

variable {n l q j : ℕ} {v : Rows}

theorem adv_ok (hv : GridOk n v) (i h b e : ℕ) :
    Small (adv (mask n) l v i h b e) := by
  cases h with
  | zero => exact (hv _ _ _).1
  | succ h =>
    simp only [adv]
    cases Nat.ble (Nat.add i b) l
    · exact small_zero
    · exact small_down _ _ _

theorem adv_read (hv : GridOk n v) (hj : j < n) (i h b e : ℕ) :
    get (adv (mask n) l v i h b e) j = lowAt l v i j h b e := by
  induction h generalizing b e with
  | zero => rfl
  | succ h ih =>
    let f := adv (mask n) l v i h
    change get (cond (Nat.ble (i+b) l)
      (down (mask n) (14*f b e+(force (b+1) (fun u => f u e)+force (e+1) (f b))) 4) 0) j = _
    rw [force_eq,force_eq,lowAt]
    by_cases hle : i+b ≤ l
    · rw [if_pos hle,Nat.ble_eq.mpr hle,cond_true]
      have eq := avg3 (a := 14) (b := 1) (c := 1) hj (by decide : 4 ≤ 187) (by decide)
        (adv_ok (l := l) hv i h b e) (adv_ok (l := l) hv i h (b+1) e) (adv_ok (l := l) hv i h b (e+1))
      simp only [one_mul,ih] at eq
      exact eq
    · rw [if_neg hle,Bool.eq_false_iff.mpr (mt Nat.ble_eq.mp hle),cond_false,get_zero]

theorem rest_ok (hv : GridOk n v) (i h o e : ℕ) :
    Small (rest (mask n) l v i h o e) := by
  cases o with
  | zero => exact adv_ok hv i h 0 e
  | succ o => exact small_down _ _ _

theorem rest_read (hv : GridOk n v) (hj : j < n) (i h o e : ℕ) :
    get (rest (mask n) l v i h o e) j = restAt l v i j h o e := by
  induction o generalizing e with
  | zero => exact adv_read hv hj i h 0 e
  | succ o ih =>
    let f := rest (mask n) l v i h o
    change get (down (mask n) (14*f e+2*force (e+1) f) 4) j = _
    rw [force_eq,restAt]
    have eq := avg2 (a := 14) (b := 2) hj (by decide : 4 ≤ 187) (by decide)
      (rest_ok (l := l) hv i h o e) (rest_ok (l := l) hv i h o (e+1))
    simp only [ih] at eq
    exact eq

def GoodHead (law : Rows) := ∀ i, Budget ((law.getD i []).map (· >>> 8))

def localAt (xs : List ℕ) (f : ℕ → ℕ → ℕ → ℕ) (j : ℕ) :=
  dots (xs.map (· >>> 8)) (fun k => f (xs.getD k 0 % 16) ((xs.getD k 0 >>> 4)%16)) j / 2^176

def mixAt (q l : ℕ) (v left right : Rows) (a b h j : ℕ) :=
  let one := fun law : Rows => localAt (law.getD (12*a+b) [])
    (fun i e r => restAt l v i r h (q-a-b-h) e) j
  (5*one left+3*one right)/8

theorem local_read {xs : List ℕ} (hj : j < n) (money : Budget (xs.map (· >>> 8)))
    (f : ℕ → ℕ → ℕ) (ok : ∀ i e, Small (f i e))
    (g : ℕ → ℕ → ℕ → ℕ) (eq : ∀ i e r, r < n → get (f i e) r = g i e r) :
    get (dotFast (mask n) xs f) j = localAt xs g j := by
  rw [head_read hj xs f money ok,localAt]
  apply congrArg (· / 2^176)
  unfold dots
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
    congrArg (_ * ·) (eq _ _ _ (by omega))

variable {left right : Rows} {y z : ℕ}

theorem mix_read (hv : GridOk n v) (hj : j < n) (hl : GoodHead left) (hr : GoodHead right)
    (a b h : ℕ) :
    get (mixFast q l (mask n) v left right a b h) j = mixAt q l v left right a b h j := by
  let f := fun i e => rest (mask n) l v i h (q-a-b-h) e
  let g := fun i e r => restAt l v i r h (q-a-b-h) e
  let value := fun law : Rows => dotFast (mask n) (law.getD (12*a+b) []) f
  have ok (law) : Small (value law) := small_down _ _ _
  have law (w) (hw : GoodHead w) : get (value w) j = localAt (w.getD (12*a+b) []) g j :=
    local_read hj (hw _) f (fun i e => rest_ok hv i h _ e) g
      (fun i e _ t => rest_read hv t i h _ e)
  change get (down (mask n) (5*value left+3*value right) 3) j = _
  rw [avg2 hj (by decide) (by decide) (ok left) (ok right),law _ hl,law _ hr]
  rfl

def expandAt (q l y z : ℕ) (v left right : Rows) (a j : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0,b,h => if a+b ≤ l then mixAt q l v left right a b h j else 0
  | t+1,b,h => if a+b ≤ l then
      (y * expandAt q l y z v left right a j t (b+1) h +
      ((3*y+4*z) * expandAt q l y z v left right a j t b (h+1) +
      (12*(y+z)) * expandAt q l y z v left right a j t b h))/1024
    else 0

theorem expand_ok (n q l y z : ℕ) (v left right : Rows) (a t b h : ℕ) :
    Small (extendFast q l (mask n) y z v left right a t b h) := by
  cases t with
  | zero =>
    change Small (cond (Nat.ble (a+b) l) (mixFast q l (mask n) v left right a b h) 0)
    cases Nat.ble (a+b) l
    · exact small_zero
    · exact small_down _ _ _
  | succ t =>
    simp only [extendFast]
    cases Nat.ble (Nat.add a b) l
    · exact small_zero
    · exact small_down _ _ _

theorem expand_read (hv : GridOk n v) (hj : j < n) (hl : GoodHead left) (hr : GoodHead right)
    (w : y+z ≤ 64) (a t b h : ℕ) :
    get (extendFast q l (mask n) y z v left right a t b h) j =
      expandAt q l y z v left right a j t b h := by
  induction t generalizing b h with
  | zero =>
    change get (cond (Nat.ble (a+b) l) (mixFast q l (mask n) v left right a b h) 0) j = _
    rw [expandAt]
    by_cases g : a+b ≤ l
    · rw [Nat.ble_eq.mpr g,cond_true,if_pos g,mix_read hv hj hl hr]
    · rw [Bool.eq_false_iff.mpr (mt Nat.ble_eq.mp g),cond_false,get_zero,if_neg g]
  | succ t ih =>
    let f := extendFast q l (mask n) y z v left right a t
    change get (cond (Nat.ble (a+b) l)
      (down (mask n) (y*f (b+1) h+((3*y+4*z)*f b (h+1)+(12*(y+z))*f b h)) 10) 0) j = _
    rw [expandAt]
    by_cases g : a+b ≤ l
    · rw [Nat.ble_eq.mpr g,cond_true,if_pos g]
      have ok := expand_ok n q l y z v left right a t
      have eq := avg3 (a := y) (b := 3*y+4*z) (c := 12*(y+z)) hj
        (by decide : 10 ≤ 187) (by omega) (ok (b+1) h) (ok b (h+1)) (ok b h)
      simp only [ih] at eq
      exact eq
    · rw [Bool.eq_false_iff.mpr (mt Nat.ble_eq.mp g),cond_false,get_zero,if_neg g]

def ownWeight (s w x i : ℕ) := s.choose i * w^i * x^(s-i)

def startAt (q l w x y z : ℕ) (v zero left right : Rows) (s j : ℕ) :=
  ∑ i ∈ range (min s 7 + 1), q.choose s * ownWeight s w x i *
    localAt (zero.getD (12*i+(s-i)) [])
      (fun a h r => expandAt q l y z v left right a r (q-s) 0 h) j

theorem start_sum (q l n w x y z : ℕ) (v zero left right : Rows) (s : ℕ) :
    startFast q l (mask n) w x y z v zero left right s =
    ∑ i ∈ range (min s 7 + 1), q.choose s * ownWeight s w x i *
      dotFast (mask n) (zero.getD (12*i+(s-i)) [])
        (fun a h => extendFast q l (mask n) y z v left right a (q-s) 0 h) := by
  simp only [startFast,force_eq,choose_eq]
  rw [← List.sum_toFinset _ List.nodup_range,List.toFinset_range,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  unfold ownWeight
  by_cases e : s.choose i * w^i * x^(s-i) = 0
  · simp [e]
  · rw [Bool.eq_false_iff.mpr (mt Nat.eq_of_beq_eq_true e),cond_false,mul_assoc (q.choose s)]
    rfl

theorem start_limit (q s w x : ℕ) (hq : q ≤ 28) (hs : s ≤ 11) (hw : w+x ≤ 4) :
    (∑ i ∈ range (min s 7 + 1), q.choose s * ownWeight s w x i) ≤ 2^50 := by
  have cap : q.choose s ≤ 2^28 := by
    by_cases h : s ≤ q
    · refine le_trans ?_ (Nat.pow_le_pow_right (by decide : 0 < 2) hq)
      rw [← Nat.sum_range_choose]
      exact single_le_sum (f := q.choose) (fun _ _ => Nat.zero_le _) (mem_range.mpr (by omega))
    · rw [Nat.choose_eq_zero_of_lt (by omega)]; exact Nat.zero_le _
  have bin : ∑ i ∈ range (s+1), ownWeight s w x i = (w+x)^s := by
    rw [add_pow]
    refine sum_congr rfl fun i _ => ?_
    rw [Nat.cast_id,ownWeight]
    ring
  rw [← mul_sum]
  refine le_trans (Nat.mul_le_mul cap (sum_le_sum_of_subset
    (range_mono (Nat.succ_le_succ (min_le_left s 7))))) ?_
  rw [bin]
  exact (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left hw _).trans
    (Nat.pow_le_pow_right (by decide) hs))).trans (by decide)

variable {zero : Rows} {w x : ℕ}

theorem start_read (hv : GridOk n v) (hj : j < n) (hl : GoodHead left) (hr : GoodHead right)
    (hz : GoodHead zero) (hw : w+x ≤ 4) (hy : y+z ≤ 64) (hq : q ≤ 28) (s : ℕ) (hs : s ≤ 11) :
    get (startFast q l (mask n) w x y z v zero left right s) j =
      startAt q l w x y z v zero left right s j := by
  let f := fun a h => extendFast q l (mask n) y z v left right a (q-s) 0 h
  let X := fun i => dotFast (mask n) (zero.getD (12*i+(s-i)) []) f
  let a := fun i => q.choose s * ownWeight s w x i
  have lim (u) : (∑ i ∈ range (min s 7+1), a i * get (X i) u) < B := by
    have e (i) : Small (X i) := small_down _ _ _
    refine lt_of_le_of_lt (sum_le_sum fun i _ => Nat.mul_le_mul_left (a i) (e i u).le) ?_
    rw [← sum_mul]
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (start_limit q s w x hq hs hw)) (by decide)
  rw [start_sum,get_sum _ _ _ lim,startAt]
  refine sum_congr rfl fun i _ => congrArg (a i * ·) ?_
  exact local_read hj (hz _) f (fun a h => expand_ok _ _ _ _ _ _ _ _ a _ _ h) _
    (fun _ _ _ t => expand_read hv t hl hr hy _ _ _ _)

theorem collapse_sum (q n : ℕ) (f : ℕ → ℕ) :
    collapse q n f = ∑ i ∈ range (min q 11), 1 * down (mask n) (f (i+1)) (6*(i+1)) := by
  simp only [collapse,one_mul]
  rw [← List.toFinset_range, List.sum_toFinset _ List.nodup_range,List.sum_eq_foldr,List.foldr_map]
  rfl

theorem collapse_read (f : ℕ → ℕ) (hj : j < n) :
    get (collapse q n f) j = ∑ i ∈ range (min q 11), get (f (i+1)) j / 2^(6*(i+1)) % 2^197 := by
  let X := fun i => down (mask n) (f (i+1)) (6*(i+1))
  have bound (u : ℕ) : ∑ i ∈ range (min q 11), 1*get (X i) u < B := by
    refine lt_of_le_of_lt (sum_le_sum (g := fun _ => 2^197) fun i _ => ?_) ?_
    · rw [one_mul]; exact (small_down _ _ _ u).le
    · rw [sum_const,card_range,smul_eq_mul]
      exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (min_le_right q 11)) (by decide)
  rw [collapse_sum,get_sum _ _ _ bound]
  refine sum_congr rfl fun i hi => ?_
  have := mem_range.mp hi
  rw [one_mul,down_get _ _ _ _ (by omega),if_pos hj]

def finalAt (q l w x y z : ℕ) (v zero left right : Rows) (j : ℕ) :=
  ∑ i ∈ range (min q 11), startAt q l w x y z v zero left right (i+1) j / 2^(6*(i+1)) % 2^197

/-- Scalar expansion of the archived packed answer, retaining the final
197-bit mask until the probability estimate excludes truncation. -/
theorem final_read (hv : GridOk n v) (hj : j < n) (hl : GoodHead left) (hr : GoodHead right)
    (hz : GoodHead zero) (hw : w+x ≤ 4) (hy : y+z ≤ 64) (hq : q ≤ 28) :
    takeBin (collapse q n (startFast q l (mask n) w x y z v zero left right)) j 384 =
      finalAt q l w x y z v zero left right j := by
  rw [read,collapse_read _ hj,finalAt]
  refine sum_congr rfl fun i hi => ?_
  have := mem_range.mp hi
  rw [start_read hv hj hl hr hz hw hy hq _ (by omega)]

/-- Reduction modulo B-1 adds the digits. Use the width check first,
so that the true digit sum is known to be less than the modulus. -/
theorem mass_mod {x k : ℕ} (h : RowOk k x) (hk : k ≤ 24) : mass x k = x % (B-1) := by
  induction k generalizing x with
  | zero =>
    have : x = 0 := by have := h.2; simp at this; exact this
    simp [this,mass]
  | succ k ih =>
    have H : RowOk k (x/B) := by
      refine ⟨fun i => by rw [get_tail]; exact h.1 _, (Nat.div_lt_iff_lt_mul (by decide : B > 0)).mpr ?_⟩
      rw [← pow_succ]
      exact h.2
    have e : mass x (k+1) = mass (x/B) k + get x 0 := by
      rw [mass_eq,mass_eq,sum_range_succ']
      simp only [get_tail]
    have b : mass x (k+1) < B-1 := by
      rw [mass_eq]
      refine lt_of_le_of_lt (sum_le_sum (g := fun _ => 2^197) fun i _ => (h.1 i).le) ?_
      rw [sum_const,card_range,smul_eq_mul]
      exact lt_of_le_of_lt (Nat.mul_le_mul_right _ hk) (by decide)
    have z : x = x/B+get x 0+(B-1)*(x/B) := by
      have sub : B-1+1 = B := by decide
      calc
        x = get x 0 + B*(x/B) := split_num x
        _ = get x 0 + (B-1+1)*(x/B) := by rw [sub]
        _ = _ := by ring
    conv_rhs => rw [z,Nat.add_mul_mod_self_left,Nat.add_mod,← ih H (by omega)]
    rw [Nat.mod_eq_of_lt (show get x 0 < B-1 from (h.1 0).trans (by decide)),
      ← e,Nat.mod_eq_of_lt b]

def light (xs : List ℕ) :=
  xs.all (rowCheck 24) && decide ((xs.map (fun x => x%(B-1))).sum ≤ 2^176)

theorem light_sound {xs : List ℕ} (h : light xs = true) : Budget xs := by
  apply budget_sound
  obtain ⟨he,hb⟩ := Bool.and_eq_true_iff.mp h
  have ok (x) (hx : x ∈ xs) := row_sound (List.all_eq_true.mp he x hx)
  refine Bool.and_eq_true_iff.mpr ⟨List.all_eq_true.mpr (fun x hx => decide_eq_true ?_),?_⟩
  · rw [pow_mul]
    exact (ok x hx).2
  · rw [List.map_congr_left (show ∀ x ∈ xs, mass x 24 = x%(B-1) from
        fun x hx => mass_mod (ok x hx) le_rfl)]
    exact hb

def checkHead (law : Rows) := law.all fun r => light (r.map (· >>> 8))

theorem head_sound {law : Rows} (h : checkHead law = true) : GoodHead law := by
  intro i
  apply light_sound
  rw [List.getD_eq_getElem?_getD]
  by_cases e : i < law.length
  · rw [List.getElem?_eq_getElem e,Option.getD_some]
    exact List.all_eq_true.mp h _ (List.getElem_mem e)
  · rw [List.getElem?_eq_none (by omega)]
    rfl

theorem validFine0a0 : GoodHead Fine0a0 := head_sound (by decide +kernel)
theorem validFine0a1 : GoodHead Fine0a1 := head_sound (by decide +kernel)
theorem validFine0a2 : GoodHead Fine0a2 := head_sound (by decide +kernel)
theorem validFine0a3 : GoodHead Fine0a3 := head_sound (by decide +kernel)
theorem validFine1a0 : GoodHead Fine1a0 := head_sound (by decide +kernel)
theorem validFine1a1 : GoodHead Fine1a1 := head_sound (by decide +kernel)
theorem validFine1a2 : GoodHead Fine1a2 := head_sound (by decide +kernel)
theorem validFine1a3 : GoodHead Fine1a3 := head_sound (by decide +kernel)
theorem validFine2a0 : GoodHead Fine2a0 := head_sound (by decide +kernel)
theorem validFine2a1 : GoodHead Fine2a1 := head_sound (by decide +kernel)
theorem validFine2a2 : GoodHead Fine2a2 := head_sound (by decide +kernel)
theorem validFine2a3 : GoodHead Fine2a3 := head_sound (by decide +kernel)
theorem validFork0a0 : GoodHead Fork0a0 := head_sound (by decide +kernel)
theorem validFork0a1 : GoodHead Fork0a1 := head_sound (by decide +kernel)
theorem validFork0a2 : GoodHead Fork0a2 := head_sound (by decide +kernel)
theorem validFork0a3 : GoodHead Fork0a3 := head_sound (by decide +kernel)
theorem validFork2a0 : GoodHead Fork2a0 := head_sound (by decide +kernel)
theorem validFork2a1 : GoodHead Fork2a1 := head_sound (by decide +kernel)
theorem validFork2a2 : GoodHead Fork2a2 := head_sound (by decide +kernel)
theorem validFork2a3 : GoodHead Fork2a3 := head_sound (by decide +kernel)

/-- The measured checkpoints are compared with the iteration without
reducing the intermediate arrays again. -/
def iterate (q l n : ℕ) (law base : Rows) : ℕ → Rows
  | 0 => cells q l fun a b _ => atH base a b 0
  | t+1 => Stripe.step q l n law (iterate q l n law base t)

theorem iterate_ok {law base : Rows} (h : gridCheck n base = true) (t : ℕ) :
    GridOk n (iterate q l n law base t) := by
  cases t with
  | zero => exact initial_ok h q l
  | succ t => exact step_ok _ _ _ _ _

theorem iterate_read {a b h : ℕ} {law base : Rows} (t : ℕ)
    (hq : q ≤ 28) (hb : b < 8) (hj : j < n)
    (init : gridCheck n base = true) (check : law.all budgetCheck = true) :
    get (atH (iterate q l n law base (t+1)) a b h) j =
      if 0 < a ∧ a+b ≤ l ∧ a+b+h ≤ q then
        update l a b h (q-a-b-h) j law (iterate q l n law base t) else 0 :=
  step_read hq hb hj (iterate_ok init t) (law_sound check _)

theorem checkpoint {law base v u : Rows} {t : ℕ}
    (h : iterate q l n law base t = v) (next : same (Stripe.step q l n law v) u = true) :
    iterate q l n law base (t+1) = u := by
  rw [iterate,h]
  exact beq_iff_eq.mp next

theorem finish {law base : Rows} {t : ℕ}
    (init : gridCheck n base = true) (h : iterate q l n law base t = v)
    (hl : GoodHead left) (hr : GoodHead right) (hz : GoodHead zero)
    (hw : w+x ≤ 4) (hy : y+z ≤ 64) (hq : q ≤ 28) (hj : j < n) :
    takeBin (collapse q n (startFast q l (mask n) w x y z v zero left right)) j 384 =
      finalAt q l w x y z (iterate q l n law base t) zero left right j := by
  subst v
  exact final_read (iterate_ok init t) hj hl hr hz hw hy hq

end Pair54.Row.Live.Radix
