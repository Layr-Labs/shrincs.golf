-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.Match.CodeWLiveAxis

/-! Read a sparse head law by the two low nibbles. A slot lacking a
record has coefficient zero. A continuation can also vanish because
the new owner count falls outside the retained range. -/
namespace Pair54.Row.Live.Radix
open Flow Finset ShrincsGolfCandidate.CodeW
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8000
variable {U q a b k j m i : ℕ}

def childKey (x : ℕ) := (x % 16, (x >>> 4) % 16)
def pick (p : ℕ × ℕ) : List ℕ → ℕ
  | [] => 0
  | x :: xs => if childKey x = p then x >>> 8 else pick p xs

def indexKey (x : ℕ) := 16 * (childKey x).1 + (childKey x).2

def ordered : ℕ → List ℕ → Bool
  | _, [] => true
  | n, x::xs => decide (n ≤ indexKey x) && ordered (indexKey x + 1) xs

theorem ordered_keys {xs : List ℕ} {n : ℕ} (h : ordered n xs = true) :
    (xs.map childKey).Nodup ∧ ∀ x ∈ xs, n ≤ indexKey x := by
  induction xs generalizing n with
  | nil => simp
  | cons x xs ih =>
    simp only [ordered,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨nd,lt⟩ := ih h.2
    rw [List.map_cons,List.nodup_cons]
    refine ⟨⟨?_,nd⟩,?_⟩
    · intro he
      obtain ⟨y,hy,eq⟩ := List.mem_map.mp he
      have := lt y hy
      simp only [indexKey,eq] at this
      omega
    · intro y hy
      rcases List.mem_cons.mp hy with rfl|e
      · exact h.1
      · exact h.1.trans ((Nat.le_succ _).trans (lt y e))

def valid (m : ℕ) (xs : List ℕ) :=
  ordered 0 xs && xs.all fun x =>
    let p := childKey x
    (decide (0 < p.1) && (decide (p.1 ≤ 7) && (decide (p.1+p.2 ≤ m) && decide (x >>> 8 < B^24))))

def scan (m : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | n, x::xs => force (Nat.mod x 16) fun i =>
    force (Nat.mod (Nat.shiftRight x 4) 16) fun t =>
    force (Nat.add (Nat.mul 16 i) t) fun key =>
    Nat.ble n key && Nat.ble 1 i && Nat.ble i 7 && Nat.ble (Nat.add i t) m &&
    Nat.ble (Nat.shiftRight x (384*24+8)) 0 && scan m (Nat.add key 1) xs

def validRows (law : Rows) := law.zipIdx.all fun p => scan (p.2/12+p.2%12) 0 p.1

set_option exponentiation.threshold 10000 in
theorem scan_ok {xs : List ℕ} {n : ℕ} (h : scan m n xs = true) :
    ordered n xs = true ∧ ∀ x ∈ xs, 0 < (childKey x).1 ∧ (childKey x).1 ≤ 7 ∧
      (childKey x).1 + (childKey x).2 ≤ m ∧ x >>> 8 < B^24 := by
  induction xs generalizing n with
  | nil => simp [ordered]
  | cons x xs ih =>
    rw [scan,force_eq,force_eq,force_eq] at h
    simp only [Bool.and_eq_true,Nat.ble_eq] at h
    obtain ⟨⟨⟨⟨⟨hn,hi⟩,hi'⟩,hm⟩,ht⟩,hs⟩ := h
    obtain ⟨ord,all⟩ := ih hs
    rw [ordered,Bool.and_eq_true,decide_eq_true_eq]
    refine ⟨⟨hn,ord⟩,?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl|e
    · refine ⟨hi,hi',hm,?_⟩
      change y >>> (384*24+8) ≤ 0 at ht
      rw [Nat.shiftRight_eq_div_pow] at ht
      rw [Nat.shiftRight_eq_div_pow,B,← pow_mul,Nat.div_lt_iff_lt_mul (by positivity),← pow_add]
      have small (z n : ℕ) (h : z / 2^n ≤ 0) : z < 2^n := by
        have hl : z / 2^n < 1 := Nat.lt_succ_of_le h
        rwa [Nat.div_lt_iff_lt_mul (by positivity),one_mul] at hl
      exact small _ _ ht
    · exact all y e

def second (U k : ℕ) (s : Bool) :=
  if U = 16 then (if s then (book k).synth else (book k).raw) else (book k).wide

theorem first_valid (k : ℕ) : validRows (book k).first = true := by
  match k with
  | 0 | 1 | _+2 => simp only [book]; decide +kernel

theorem second_valid (U k : ℕ) (s : Bool) : validRows (second U k s) = true := by
  unfold second
  split_ifs <;> match k with
  | 0 | 1 | _+2 => simp only [book]; decide +kernel

theorem valid_at {law : Rows} (h : validRows law = true) (_ha : a < 8)
    (hm : a+b ≤ 11) : valid (a+b) (law.getD (12*a+b) []) = true := by
  by_cases he : 12*a+b < law.length
  · rw [List.getD_eq_getElem _ _ he]
    have z := List.forall_mem_zipIdx'.mp (List.all_eq_true.mp h) _ he
    change scan ((12*a+b)/12+(12*a+b)%12) 0 law[12*a+b] = true at z
    rw [show (12*a+b)/12+(12*a+b)%12 = a+b by omega] at z
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
    exact scan_ok z
  · rw [List.getD_eq_getElem?_getD,List.getElem?_eq_none (by omega)]
    rfl

theorem absent (p : ℕ × ℕ) (xs : List ℕ) (h : p ∉ xs.map childKey) : pick p xs = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons,List.mem_cons,not_or] at h
    rw [pick,if_neg (Ne.symm h.1),ih h.2]

theorem pick_sum (p : ℕ × ℕ) (xs : List ℕ) (nd : (xs.map childKey).Nodup) (d : ℕ) :
    get (pick p xs) d = ∑ n ∈ range xs.length,
      if childKey (xs.getD n 0) = p then get (xs.getD n 0 >>> 8) d else 0 := by
  induction xs with
  | nil => simp [pick]
  | cons x xs ih =>
    rw [List.map_cons,List.nodup_cons] at nd
    rw [List.length_cons,sum_range_succ']
    simp only [List.getD_eq_getElem?_getD,List.getElem?_cons_succ,List.getElem?_cons_zero,
      Option.getD_some] at ih ⊢
    rw [← ih nd.2,pick]
    split
    next h => rw [← h,absent _ _ nd.1,get_zero,zero_add]
    next => rw [add_zero]

def Retained (p : ℕ × ℕ) := 0 < p.1 ∧ p.1 ≤ 7

def HeadDigits (U k : ℕ) (s : Bool) (r : Fin 15) (l : ℕ) (law : Rows) :=
  ∀ a b, 0 < a → a < 8 → a+b ≤ l →
  ∀ i t, 0 < i → i ≤ 7 → i+t ≤ a+b → ∀ d < 24,
    truncateCoeff (Live.coeff U s r a b k (⟨i,t⟩,d)) =
      get (pick (i,t) (law.getD (12*a+b) [])) d

theorem convolution (j x : ℕ) (h : x < B^24) (f : ℕ → ℕ) (z : ∀ d > j, f d = 0) :
    ∑ d ∈ range 24, get x d * f d =
      ∑ d ∈ range (j+1), get x d * f d := by
  rcases le_total 24 (j+1) with le|le
  · apply sum_subset (range_mono le)
    intro d _ hd
    have e : 24 ≤ d := by simp only [mem_range] at hd; omega
    have t : x < B^d := h.trans_le (Nat.pow_le_pow_right (by unfold B; positivity) e)
    simp [get,Nat.div_eq_of_lt t]
  · symm
    apply sum_subset (range_mono le)
    intro d _ hd
    rw [z d (by simp only [mem_range] at hd; omega),mul_zero]

theorem sparse (m j : ℕ) (xs : List ℕ) (c : Cell → ℚ) (v : Cell → ℕ)
    (h : valid m xs = true)
    (hd : ∀ i t, 0 < i → i ≤ 7 → i+t ≤ m → ∀ d < 24,
      truncateCoeff (c (⟨i,t⟩,d)) = get (pick (i,t) xs) d)
    (skip : ∀ i, j < i.2 → v i = 0)
    (none : ∀ i, ¬Retained (i.1.1,i.1.2) → v i = 0) :
    roundedDot (Live.cells m) c v =
      localAt xs (fun i t d => v (⟨i,t⟩,j-d)) j := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  let S := (range (m+1)).sigma fun _i => range (m+1-_i)
  have changeC (p : Σ _ : ℕ, ℕ) (hp : p ∈ S) (d : ℕ) (hd' : d ∈ range 24) :
      truncateCoeff (c (p,d)) * v (p,d) = get (pick (p.1,p.2) xs) d * v (p,d) := by
    by_cases keep : Retained (p.1,p.2)
    · simp only [S,mem_sigma,mem_range] at hp
      rw [hd _ _ keep.1 keep.2 (by omega) _ (mem_range.mp hd')]
    · rw [none _ keep,mul_zero,mul_zero]
  unfold roundedDot Live.cells localAt dots
  apply congrArg (fun x : ℕ => x / 2^176)
  rw [sum_product,sum_congr rfl (fun p hp => sum_congr rfl (changeC p hp))]
  simp only [pick_sum _ xs (ordered_keys h.1).1,sum_mul,List.length_map]
  conv_lhs =>
    arg 2; ext p
    rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun n hn => ?_
  let x := xs.getD n 0
  have hx : x ∈ xs := by rw [show x = _ from List.getD_eq_getElem xs 0 (mem_range.mp hn)]; exact List.getElem_mem _
  obtain ⟨_,_,sz,small⟩ := h.2 x hx
  let p : Σ _ : ℕ, ℕ := ⟨(childKey x).1,(childKey x).2⟩
  have hp : p ∈ S := by simp only [S,p,mem_sigma,mem_range]; omega
  rw [sum_eq_single_of_mem p hp]
  · simp only [show xs.getD n 0 = x from rfl,show (p.1,p.2) = childKey x from rfl,if_true]
    rw [convolution j _ small _ (fun d hd => skip _ hd)]
    have en : (xs.map (· >>> 8)).getD n 0 = x >>> 8 := by
      rw [List.getD_eq_getElem _ _ (by simpa using hn),List.getElem_map]
      exact congrArg (· >>> 8) (List.getD_eq_getElem _ _ (mem_range.mp hn)).symm
    rw [en]
    exact sum_congr rfl fun d he => by rw [show j-(j-d)=d by have := mem_range.mp he; omega]; rfl
  · intro y _ ne
    have neq : childKey x ≠ (y.1,y.2) := by
      intro e
      apply ne
      simp [p,e]
    exact sum_eq_zero fun d _ => by rw [if_neg neq,zero_mul]


def suffix1 (U q k j : ℕ) (s : Bool) :=
  suffix U q s k fine (fun i : Fin 14 => i.succ) (test j)

def before1 (U q k j : ℕ) (p : Pop) :=
  (3*suffix1 U q k j true p + 5*suffix1 U q k j false p)/8

theorem suffix1_bounds (U q k j : ℕ) (s : Bool) (p : Pop) :
    0 ≤ suffix1 U q k j s p ∧ suffix1 U q k j s p ≤ 2^196 :=
  chain_bounds U s k (byPop fine) _ (fun i : Fin 14 => i.succ) (representative q p)
    (test j) (2^196) (fun d => by unfold test; split <;> norm_num)

theorem suffix1_none {p : Pop} (hp : load p = q) (hj : j < 79)
    (bad : 7 < p 0+p 1 ∨ p 0 = 0) (U k : ℕ) (s : Bool) : suffix1 U q k j s p = 0 := by
  obtain ⟨κ,rfl⟩ := realize p hp
  have score79 (d : Sample q 1) : fine 1 (population κ) (portion U s 1 κ d) = 79 := by
    by_cases big : 7 < population κ 0 + population κ 1
    · simp [fine,big]
    have no (a : Slot 1) : ¬ accepts U s 1 κ d a := by
      intro hit
      have := High.opened_all (by decide : (1 : Fin 15).val < 14) (bad.resolve_left big) hit
      change 16 ≤ _ at this
      omega
    have z : portion U s 1 κ d = 0 := by simp [portion,no,umean]
    simp [fine,z]
  rw [suffix1,suffix_eq,chain]
  apply Eq.trans _ (umean_const (Sample q 1) (0:ℚ))
  apply umean_congr
  intro d
  change portion U s 1 κ d ^ k * chain U s k (byPop fine) 13 _ _
    (fun u => test j (fine 1 (population κ) (portion U s 1 κ d) + u)) = 0
  rw [score79]
  have z := chain_bounds U s k (byPop fine) 13 (fun i : Fin 13 => i.succ.succ)
    (nextState 1 κ d) (fun i => test j (79+i)) 0 (fun i => by simp [test,show 79+i ≠ j by omega])
  exact mul_eq_zero_of_right _ (le_antisymm z.2 z.1)

def oneRow (U q k j : ℕ) (s : Bool) (p : Pop) :=
  localAt ((second U k s).getD (12*p 0+p 1) [])
    (fun i e r => restAt 7 (mid q k 12) i r (p 2) (p 3) e) j

theorem suffix1_ok (s : Bool) (hk : k ≤ 2) (lq : 2 ≤ q) (hq : q ≤ 28)
    (h : HeadDigits U k s 1 7 (second U k s)) (p : Pop) (hp : load p = q)
    (ha : 0 < p 0) (hm : p 0+p 1 ≤ 7) (hj : j < 79) :
    bracket (suffix1 U q k j s p) (oneRow U q k j s p)
      (error q 12+q+78*24*2^20+1) := by
  obtain ⟨κ,e⟩ := realize p hp
  have step := head_one U s hk lq hq (fun i : Fin 13 => i.succ.succ)
    (by intro i; simp; omega) κ (by rw [e]; exact hm) hj
  dsimp only at step
  rw [e] at step
  have key := sparse _ j _ _ (afterOne q k j (p 2) (p 3))
    (valid_at (second_valid U k s) (by omega) (hm.trans (by decide)))
    (h _ _ ha (by omega) hm) (by intro i h; simp [afterOne,h])
  have zero (i : Cell) (hn : ¬Retained (i.1.1,i.1.2)) :
      afterOne q k j (p 2) (p 3) i = 0 := by
    simp only [Retained] at hn
    rw [afterOne]
    split
    · rfl
    next t =>
      have hi : 7 < i.1.1 := by omega
      have z (o e : ℕ) : restAt 7 (mid q k 12) i.1.1 (j-i.2) (p 2) o e = 0 := by
        induction o generalizing e with
        | zero => exact over_cap (by omega) (by decide) _ _ _ _ _
        | succ o ih => simp [restAt,ih]
      exact z _ _
  rw [key zero] at step
  have eq : suffix1 U q k j s p =
      localStep U s 1 κ (fun x t => x^k * suffix U q s k fine (fun i : Fin 13 => i.succ.succ)
        (fun u => test j (fine 1 p x + u)) t) := by
    rw [suffix1,← e,suffix_step U s k fine _ (by decide)]
    rfl
  rw [eq]
  rw [load,Fin.sum_univ_four] at hp
  have one : localAt ((second U k s).getD (12*p 0+p 1) [])
      (fun i t d => afterOne q k j (p 2) (p 3) (⟨i,t⟩,j-d)) j = oneRow U q k j s p := by
    unfold oneRow localAt dots
    apply congrArg (fun x : ℕ => x / 2^176)
    refine sum_congr rfl fun n hn => sum_congr rfl fun d he => ?_
    have hx := valid_at (second_valid U k s) (by omega) (hm.trans (by decide))
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hx
    rw [mem_range,List.length_map] at hn
    have pos := (hx.2 _ (List.getElem_mem hn)).1
    simp only [List.getD_eq_getElem _ 0 hn]
    have := mem_range.mp he
    simp only [afterOne,childKey] at pos ⊢
    rw [if_neg (by omega),show j-(j-d)=d by omega]
  rw [one] at step
  exact ⟨step.1,step.2.trans (add_le_add le_rfl (Nat.cast_le.mpr (by omega)))⟩


def suffixErr := 13*(78*24*2^20 + 30) + 5

theorem mix_ok (hk : k ≤ 2) (lq : 2 ≤ q) (hq : q ≤ 28)
    (h : ∀ s, HeadDigits U k s 1 7 (second U k s)) (p : Pop) (hp : load p = q)
    (ha : 0 < p 0) (hm : p 0+p 1 ≤ 7) (hj : j < 79) :
    bracket (before1 U q k j p) (mixAt q 7 (mid q k 12) (second U k false)
      (second U k true) (p 0) (p 1) (p 2) j) suffixErr := by
  have lane (s) := suffix1_ok s hk lq hq (h s) p hp ha hm hj
  have b := mix_error (lane true) (lane false)
  rw [add_comm (3 * oneRow _ _ _ _ _ _)] at b
  rw [load,Fin.sum_univ_four] at hp
  rw [mixAt,show q - p 0 - p 1 - p 2 = p 3 by omega]
  exact ⟨b.1,b.2.trans (add_le_add le_rfl (Nat.cast_le.mpr (by unfold suffixErr error; omega)))⟩

end
end Pair54.Row.Live.Radix

/-! Separate the starting draw into group size, owners in that group
and the two kinds of background visitors. Delay the latter draws until
after applying the first local law. Their combined mass is less than one. -/
namespace Pair54.Row.Live.Radix
open Flow Finset ShrincsGolfCandidate.CodeW Function
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1500000
variable {U q a b k j m i : ℕ}

abbrev Op := Module.End ℚ (Pop → ℚ)

def shift (i : Fin 4) : Op where
  toFun f p := f (addClass p i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem shifting (i j : Fin 4) : Commute (shift i) (shift j) := by
  show shift i * shift j = shift j * shift i
  apply LinearMap.ext
  intro f
  funext p
  change f (addClass (addClass p i) j) = f (addClass (addClass p j) i)
  exact congrArg f (funext fun d => add_left_comm _ _ _)

def splitOp (w x : ℕ) (A B : Op) := ((w:ℚ)/64) • A + ((x:ℚ)/64) • B
def drawWeight (s w x i : ℕ) : ℚ := ownWeight s w x i / (64:ℚ)^s

theorem binomial (w x : ℕ) {A B : Op} (h : Commute A B) (s : ℕ) (f : Pop → ℚ) (p : Pop) :
    (splitOp w x A B ^ s) f p = ∑ i ∈ range (s+1), drawWeight s w x i *
      (A^i) ((B^(s-i)) f) p := by
  rw [splitOp,((h.smul_left _).smul_right _).add_pow,LinearMap.sum_apply,Finset.sum_apply]
  refine sum_congr rfl fun i hi => ?_
  simp only [smul_pow,Module.End.mul_apply,Module.End.natCast_apply,LinearMap.smul_apply,
    ← Nat.cast_smul_eq_nsmul ℚ,map_smul,Pi.smul_apply,smul_eq_mul,drawWeight,ownWeight,div_pow]
  push_cast
  have eq : (64:ℚ)^s = 64^i * 64^(s-i) := by
    rw [← pow_add,Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hi))]
  rw [eq]
  ring

def inside (U : ℕ) := splitOp (weights U 0) (weights U 1) (shift 0) (shift 1)
def outsideOp (U : ℕ) := splitOp (weights U 2) (weights U 3) (shift 2) (shift 3)

theorem all_draws (U : ℕ) (g : Pop → ℚ) (n : ℕ) :
    seed U g n = ((inside U + outsideOp U)^n) g := by
  induction n with
  | zero => rw [pow_zero]; rfl
  | succ n ih =>
    funext p
    rw [seed,pow_succ',Module.End.mul_apply,← ih,Fin.sum_univ_four]
    simp only [inside,outsideOp,splitOp,LinearMap.add_apply,LinearMap.smul_apply,
      Pi.add_apply,Pi.smul_apply,smul_eq_mul,shift,LinearMap.coe_mk,AddHom.coe_mk]
    ring

theorem add0 (a b e t : ℕ) :
    addClass (state4 a b e t) 0 = state4 (a+1) b e t := by
  funext i; fin_cases i <;> simp [addClass,state4,add_comm]

theorem shifts (n : ℕ) (g : Pop → ℚ) (a b e t : ℕ) :
    (shift 0 ^ n) g (state4 a b e t) = g (state4 (a+n) b e t) ∧
    (shift 1 ^ n) g (state4 a b e t) = g (state4 a (b+n) e t) ∧
    (shift 2 ^ n) g (state4 a b e t) = g (state4 a b (e+n) t) ∧
    (shift 3 ^ n) g (state4 a b e t) = g (state4 a b e (t+n)) := by
  induction n generalizing g with
  | zero => simp
  | succ n ih =>
    simp only [pow_succ,Module.End.mul_apply,(ih _).1,(ih _).2.1,(ih _).2.2.1,(ih _).2.2.2]
    simp only [shift,LinearMap.coe_mk,AddHom.coe_mk,add0,add1,add2,add3,Nat.add_succ,
      and_self]

theorem grouped (U : ℕ) (g : Pop → ℚ) (q : ℕ) :
    seed U g q 0 = ∑ m ∈ range (q+1), (q.choose m : ℚ) *
      ∑ a ∈ range (m+1), drawWeight m (weights U 0) (weights U 1) a *
        (outsideOp U ^ (q-m)) g (state4 a (m-a) 0 0) := by
  have hc : Commute (inside U) (outsideOp U) :=
    Commute.add_left ((Commute.add_right ((shifting 0 2).smul_right _)
      ((shifting 0 3).smul_right _)).smul_left _)
      ((Commute.add_right ((shifting 1 2).smul_right _) ((shifting 1 3).smul_right _)).smul_left _)
  have z : (0 : Pop) = state4 0 0 0 0 := by funext i; fin_cases i <;> rfl
  rw [all_draws,hc.add_pow,LinearMap.sum_apply,Finset.sum_apply]
  refine sum_congr rfl fun m _ => ?_
  simp only [Module.End.mul_apply,Module.End.natCast_apply,← Nat.cast_smul_eq_nsmul ℚ,
    map_smul,Pi.smul_apply,smul_eq_mul]
  rw [inside,binomial _ _ (shifting 0 1),z]
  simp only [(shifts _ _ _ _ _ _).1,(shifts _ _ _ _ _ _).2.1,zero_add]

theorem out_group (U a b t : ℕ) (g : Pop → ℚ) :
    (outsideOp U ^ t) g (state4 a b 0 0) = ∑ h ∈ range (t+1),
      drawWeight t (weights U 2) (weights U 3) h * g (state4 a b h (t-h)) := by
  rw [outsideOp,binomial _ _ (shifting 2 3)]
  simp only [(shifts _ _ _ _ _ _).2.2.1,(shifts _ _ _ _ _ _).2.2.2,zero_add]


def flowOp (c : Fin 4) : Op :=
  ∑ i, ((traffic 0 c i:ℚ)/16) • shift i

theorem flow_apply (c : Fin 4) : ⇑(flowOp c) = transfer 0 c := by
  funext f p
  rw [flowOp,LinearMap.sum_apply,Finset.sum_apply,transfer,sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [LinearMap.smul_apply,Pi.smul_apply,smul_eq_mul]
  change _ / (16:ℚ) * f (addClass p i) = _ / 2^4
  ring

theorem flows : Commute (flowOp 2) (flowOp 3) := by
  show flowOp 2 * flowOp 3 = flowOp 3 * flowOp 2
  rw [flowOp,flowOp,sum_mul,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [mul_sum,sum_mul]
  exact sum_congr rfl fun j _ => (((shifting i j).smul_left _).smul_right _).eq

def spread (U : ℕ) := splitOp (weights U 2) (weights U 3) (flowOp 2) (flowOp 3)

theorem spread_sum (U t a b : ℕ) (g : Pop → ℚ) (p : Pop) :
    (spread U ^ t) g p = ∑ h ∈ range (t+1),
      drawWeight t (weights U 2) (weights U 3) h *
        propagate 0 (state4 a b h (t-h)) g p := by
  rw [spread,binomial _ _ flows]
  refine sum_congr rfl fun h _ => ?_
  rw [← Module.End.mul_apply,((flows.pow_left h).pow_right (t-h)).eq,Module.End.mul_apply,
    Module.End.pow_apply,Module.End.pow_apply,flow_apply,flow_apply]
  rfl

theorem spread_apply (U : ℕ) (g : Pop → ℚ) (a b e t : ℕ) :
    spread U g (state4 a b e t) =
      let y : ℚ := weights U 2
      let z : ℚ := weights U 3
      (y * g (state4 a (b+1) e t) + ((3*y+4*z)*g (state4 a b (e+1) t) +
        12*(y+z)*g (state4 a b e (t+1))))/1024 := by
  simp only [spread,splitOp,LinearMap.add_apply,LinearMap.smul_apply,Pi.add_apply,Pi.smul_apply,
    smul_eq_mul,flow_apply,transfer,Fin.sum_univ_four,add1,add2,add3]
  change (weights U 2:ℚ)/64 * ((↑(0:ℕ)*_+↑(1:ℕ)*_+↑(3:ℕ)*_+↑(12:ℕ)*_)/2^4) +
    (weights U 3:ℚ)/64 * ((↑(0:ℕ)*_+↑(0:ℕ)*_+↑(4:ℕ)*_+↑(12:ℕ)*_)/2^4) = _
  push_cast
  ring

def rate (U : ℕ) : ℚ := (↑(weights U 2)+↑(weights U 3))/64

theorem rate_bounds (U : ℕ) : 0 ≤ rate U ∧ rate U ≤ 1 := by
  unfold rate weights
  split_ifs <;> decide +kernel

theorem draw_total (n w x : ℕ) :
    ∑ i ∈ range (n+1), drawWeight n w x i = (((w:ℚ)+x)/64)^n := by
  simp only [drawWeight,ownWeight,← sum_div,div_pow,add_pow (w:ℚ)]
  apply congrArg (· / (64:ℚ)^n)
  exact sum_congr rfl fun _ _ => by push_cast; ring

theorem spread_le (U t : ℕ) (f : Pop → ℚ) (hf : ∀ p, f p ≤ 2^196) (p : Pop) :
    (spread U ^ t) f p ≤ 2^196 := by
  rw [spread_sum U t 0 0]
  have z : (rate U)^t ≤ 1 := pow_le_one₀ (rate_bounds U).1 (rate_bounds U).2
  calc
    _ ≤ ∑ h ∈ range (t+1), drawWeight t (weights U 2) (weights U 3) h * 2^196 :=
      sum_le_sum fun h _ => mul_le_mul_of_nonneg_left
        (transfer_le (by decide : (0 : Fin 15).val < 14) _ _ _ _
          (transfer_le (by decide) _ _ _ _ hf) p) (by unfold drawWeight; positivity)
    _ ≤ _ := by rw [← sum_mul,draw_total]; exact mul_le_of_le_one_left (by positivity) z



def nextBin (U q k j a b h t : ℕ) :=
  if a = 0 then 0 else expandAt q 7 (weights U 2) (weights U 3) (mid q k 12)
    (second U k false) (second U k true) a j t b h

theorem next_zero (U q k j a b h t : ℕ) (bad : 7 < a+b ∨ a = 0) :
    nextBin U q k j a b h t = 0 := by
  by_cases z : a = 0
  · simp [nextBin,z]
  cases t <;> simp only [nextBin,z,if_false,expandAt,not_le.mpr (bad.resolve_right z)]

theorem next_up (U q k j a b h t : ℕ) :
    nextBin U q k j a b h (t+1) =
      let y := weights U 2
      let z := weights U 3
      (y * nextBin U q k j a (b+1) h t + ((3*y+4*z)*nextBin U q k j a b (h+1) t +
        12*(y+z)*nextBin U q k j a b h t))/1024 := by
  by_cases bad : 7 < a+b ∨ a = 0
  · simp only [next_zero _ _ _ _ a b _ _ bad,next_zero _ _ _ _ a (b+1) _ _ (by omega),
      mul_zero,add_zero,Nat.zero_div]
  · simp only [nextBin,show a ≠ 0 by omega,if_false,expandAt,if_pos (show a+b ≤ 7 by omega)]

def decay (U t : ℕ) : ℚ := rate U ^ t * suffixErr + t

theorem decay_nn (U t : ℕ) : 0 ≤ decay U t := by
  have := (rate_bounds U).1
  unfold decay
  positivity

theorem rounding (y z u v w : ℕ) (x₁ x₂ x₃ E : ℚ)
    (h₁ : ↑u ≤ x₁ ∧ x₁ ≤ u+E)
    (h₂ : ↑v ≤ x₂ ∧ x₂ ≤ v+E)
    (h₃ : ↑w ≤ x₃ ∧ x₃ ≤ w+E) :
    let a := (y*u+((3*y+4*z)*v+12*(y+z)*w))/1024
    let x := (y*x₁+((3*y+4*z)*x₂+12*(y+z)*x₃))/1024
    (a:ℚ) ≤ x ∧ x ≤ a+(((y:ℚ)+z)/64*E+1) := by
  have e := floor_bracket (↑(y*u+((3*y+4*z)*v+12*(y+z)*w) : ℕ) / (1024:ℕ)) (by positivity)
  rw [Nat.floor_div_eq_div] at e
  unfold bracket at e
  dsimp only
  push_cast at e ⊢
  have b1 := mul_le_mul_of_nonneg_left h₁.1 (Nat.cast_nonneg (α := ℚ) y)
  have b2 := mul_le_mul_of_nonneg_left h₂.1 (show (0:ℚ) ≤ 3*y+4*z by positivity)
  have b3 := mul_le_mul_of_nonneg_left h₃.1 (show (0:ℚ) ≤ 12*(y+z) by positivity)
  have c1 := mul_le_mul_of_nonneg_left h₁.2 (Nat.cast_nonneg (α := ℚ) y)
  have c2 := mul_le_mul_of_nonneg_left h₂.2 (show (0:ℚ) ≤ 3*y+4*z by positivity)
  have c3 := mul_le_mul_of_nonneg_left h₃.2 (show (0:ℚ) ≤ 12*(y+z) by positivity)
  constructor
  · linarith only [e.1,b1,b2,b3]
  · linarith only [e.2,c1,c2,c3]

theorem spread_ok (hk : k ≤ 2) (lq : 2 ≤ q) (hq : q ≤ 28)
    (h : ∀ s, HeadDigits U k s 1 7 (second U k s)) (hj : j < 79)
    (a b e o t : ℕ) (sz : a+b+e+o+t = q) :
    let x := (spread U ^ t) (before1 U q k j) (state4 a b e o)
    let v := nextBin U q k j a b e t
    (v:ℚ) ≤ x ∧ x ≤ v+decay U t := by
  dsimp only
  induction t generalizing b e o with
  | zero =>
    rw [pow_zero,Module.End.one_apply,decay,pow_zero,one_mul,Nat.cast_zero,add_zero]
    have hp : load (state4 a b e o) = q := by simpa [load,Fin.sum_univ_four,state4] using sz
    by_cases bad : 7 < a+b ∨ a = 0
    · have z := suffix1_none hp hj (show 7 < state4 a b e o 0 + state4 a b e o 1 ∨
          state4 a b e o 0 = 0 from bad) U k
      simp [before1,z,next_zero _ _ _ _ _ _ _ _ bad]
    · rw [nextBin,if_neg (by omega),expandAt,if_pos (by omega)]
      have base := mix_ok hk lq hq h (state4 a b e o) hp (show 0 < a by omega) (show a+b ≤ 7 by omega) hj
      rw [show state4 a b e o 0 = a from rfl,show state4 a b e o 1 = b from rfl,show state4 a b e o 2 = e from rfl] at base
      exact base
  | succ t ih =>
    rw [pow_succ',Module.End.mul_apply,spread_apply,next_up]
    have est := rounding _ _ _ _ _ _ _ (ih (b+1) e o (by omega))
      (ih b (e+1) o (by omega)) (ih b e (o+1) (by omega)) (y := weights U 2) (z := weights U 3)
    refine ⟨est.1,est.2.trans (add_le_add le_rfl ?_)⟩
    change rate U * decay U t + 1 ≤ decay U (t+1)
    rw [decay,decay,pow_succ']
    push_cast
    linarith only [mul_le_of_le_one_left (Nat.cast_nonneg (α := ℚ) t) (rate_bounds U).2]


def shiftTest (U q k j : ℕ) (s : Bool) (d : ℕ) :=
  if j < d then (fun _ : Pop => (0:ℚ)) else suffix1 U q k (j-d) s

theorem shift_eq (U q k j : ℕ) (s : Bool) (d : ℕ) (p : Pop) :
    suffix U q s k fine (fun i : Fin 14 => i.succ) (fun u => test j (d+u)) p =
      shiftTest U q k j s d p := by
  rw [shiftTest]
  split
  next big =>
    have t := chain_bounds U s k (byPop fine) 14 (fun i : Fin 14 => i.succ) (representative q p)
      (fun u => test j (d+u)) 0 (fun u => by simp [test,show d+u ≠ j by omega])
    exact le_antisymm t.2 t.1
  next le =>
    have e : (fun u => test j (d+u)) = test (j-d) :=
      funext fun u => by simp only [test,show d+u = j ↔ u = j-d by omega]
    rw [e]; rfl

theorem first_dot (s : Bool) (hj : j < 79) (p : Pop) (hp : load p = q)
    (ha : p 0 < 8) (hm : p 0+p 1 ≤ 11) (U k : ℕ) :
    eval U q s k fine (test j) p = ∑ i ∈ Live.cells (p 0+p 1),
      Live.coeff U s 0 (p 0) (p 1) k i *
        propagate 0 p (shiftTest U q k j s i.2) (rebuild (p 0+p 1) i) := by
  obtain ⟨κ,rfl⟩ := realize p hp
  let F := shiftTest U q k j s
  have eq (x : ℚ) (p : Pop) :
      propagate 0 (population κ) (fun t => x^k * F (fine 0 (population κ) x) t) p =
      if x = 0 then 0 else x^k * propagate 0 (population κ) (F (min 23 (logScore x))) p := by
    rw [propagate_mul]
    by_cases h : x = 0
    · have z : F 79 = (fun _ => (0:ℚ) * 0) := by simp [F,shiftTest,hj]
      rw [if_pos h,show fine 0 (population κ) x = 79 by simp [fine,h],z,propagate_mul,zero_mul,mul_zero]
    · simp [fine,h,not_le.mpr ha,not_lt.mpr hm]
  rw [eval,suffix_rank U s k fine id (by decide),rankStep_zero U s (by decide)]
  simp only [id_eq,shift_eq]
  change rankLaw _ _ _ _ _ (fun x p => propagate 0 (population κ)
    (fun t => x^k * F (fine 0 (population κ) x) t) p) = _
  simp only [eq]
  exact local_dot U s (by decide : (0 : Fin 15).val < 14) κ k
    (fun d => propagate 0 (population κ) (F d))

theorem pushed (s : Bool) (hj : j < 79) (a b t : ℕ) (sz : a+b+t=q)
    (ha : a < 8) (hm : a+b ≤ 11) (U k : ℕ) :
    (outsideOp U ^ t) (eval U q s k fine (test j)) (state4 a b 0 0) =
      ∑ i ∈ Live.cells (a+b), Live.coeff U s 0 a b k i *
        (spread U ^ t) (shiftTest U q k j s i.2) (rebuild (a+b) i) := by
  rw [out_group]
  simp only [spread_sum U t a b,mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun h hh => ?_
  have hp : load (state4 a b h (t-h)) = q := by
    have := mem_range.mp hh
    simp [load,state4,Fin.sum_univ_four]; omega
  rw [first_dot s hj _ hp ha hm U k,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

def both (U q k j : ℕ) : Pop → ℚ :=
  (3/8:ℚ) • eval U q true k fine (test j) + (5/8:ℚ) • eval U q false k fine (test j)

def tailBin (U q k j : ℕ) (i : Cell) :=
  if j < i.2 then (fun _ : Pop => (0:ℚ)) else before1 U q k (j-i.2)

theorem tail_mix (U q k j : ℕ) (i : Cell) :
    tailBin U q k j i =
      (3/8:ℚ) • shiftTest U q k j true i.2 + (5/8:ℚ) • shiftTest U q k j false i.2 := by
  funext p
  simp only [tailBin,shiftTest,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  split
  · ring
  · rw [before1]; ring

theorem pushed_mix (hj : j < 79) (a b t : ℕ) (sz : a+b+t=q)
    (ha : a < 8) (hm : a+b ≤ 11) (U k : ℕ) :
    (outsideOp U ^ t) (both U q k j) (state4 a b 0 0) =
      ∑ i ∈ Live.cells (a+b), Live.coeff U false 0 a b k i *
        (spread U ^ t) (tailBin U q k j i) (rebuild (a+b) i) := by
  have e : Live.coeff U true 0 a b k = Live.coeff U false 0 a b k := rfl
  simp only [both,tail_mix,map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    pushed _ hj a b t sz ha hm,e,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring



theorem initial_skip (s : Bool) (hj : j < 79) (p : Pop) (hp : load p = q)
    (bad : p 0 = 0 ∨ 8 ≤ p 0 ∨ 11 < p 0+p 1) (U k : ℕ) :
    eval U q s k fine (test j) p = 0 := by
  obtain ⟨κ,rfl⟩ := realize p hp
  have score79 (d : Sample q 0) : fine 0 (population κ) (portion U s 0 κ d) = 79 := by
    by_cases large : 8 ≤ population κ 0 ∨ 11 < population κ 0 + population κ 1
    · exact if_pos (Or.inr large)
    have no (a : Slot 0) : ¬ accepts U s 0 κ d a := by
      intro hit
      have := High.opened_all (by decide : (0 : Fin 15).val < 14) (bad.resolve_right large) hit
      change 16 ≤ _ at this
      omega
    have z : portion U s 0 κ d = 0 := by simp [portion,no,umean]
    simp [fine,z]
  rw [eval,suffix_eq,chain]
  apply Eq.trans _ (umean_const (Sample q 0) (0:ℚ))
  apply umean_congr
  intro d
  change portion U s 0 κ d ^ k * chain U s k (byPop fine) 14 _ _
    (fun u => test j (fine 0 (population κ) (portion U s 0 κ d) + u)) = 0
  rw [score79]
  have z := chain_bounds U s k (byPop fine) 14 (fun i : Fin 14 => i.succ)
    (nextState 0 κ d) (fun i => test j (79+i)) 0 (fun i => by simp [test,show 79+i ≠ j by omega])
  exact mul_eq_zero_of_right _ (le_antisymm z.2 z.1)

theorem outer_skip (hj : j < 79) (a b t : ℕ) (sz : a+b+t=q)
    (bad : a = 0 ∨ 8 ≤ a ∨ 11 < a+b) (U k : ℕ) :
    (outsideOp U ^ t) (both U q k j) (state4 a b 0 0) = 0 := by
  rw [out_group]
  refine sum_eq_zero fun h hh => ?_
  have hp : load (state4 a b h (t-h)) = q := by
    have := mem_range.mp hh
    simp [load,state4,Fin.sum_univ_four]; omega
  have z (s) := initial_skip s hj _ hp bad U k
  simp [both,z]

def afterZero (U q k j t : ℕ) (i : Cell) :=
  if j < i.2 then 0 else nextBin U q k (j-i.2) i.1.1 0 i.1.2 t

def startRow (U q k j a b t : ℕ) :=
  localAt ((book k).first.getD (12*a+b) [])
    (fun i e r => expandAt q 7 (weights U 2) (weights U 3) (mid q k 12)
      (second U k false) (second U k true) i r t 0 e) j

theorem first_read (ha : 0 < a) (ha' : a < 8) (hm : a+b ≤ 11)
    (d : HeadDigits U k false 0 11 (book k).first) (q j t : ℕ) :
    roundedDot (Live.cells (a+b)) (Live.coeff U false 0 a b k) (afterZero U q k j t) =
    startRow U q k j a b t := by
  have hx := valid_at (first_valid k) ha' hm
  have skip (i : Cell) (hn : ¬Retained (i.1.1,i.1.2)) : afterZero U q k j t i = 0 := by
    simp only [Retained] at hn
    simp [afterZero,next_zero _ _ _ _ i.1.1 0 _ _ (by omega)]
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

theorem no_first (b k : ℕ) (hb : b ≤ 11) : (book k).first.getD b [] = [] := by
  have e : (List.range 12).all (fun n => ((book k).first.getD n []).isEmpty) = true := by
    match k with
    | 0 | 1 | _+2 => simp only [book]; decide +kernel
  exact List.isEmpty_iff.mp (List.all_eq_true.mp e b (List.mem_range.mpr (by omega)))

def rowError (U t : ℕ) := ⌈decay U t⌉₊ + 78*24*2^20 + 1

theorem start_row_ok (hk : k ≤ 2) (lq : 2 ≤ q) (hq : q ≤ 28) (hj : j < 79)
    (d : HeadDigits U k false 0 11 (book k).first)
    (h : ∀ s, HeadDigits U k s 1 7 (second U k s))
    (a b t : ℕ) (sz : a+b+t=q) (ha : a < 8) (hm : a+b ≤ 11) :
    bracket ((outsideOp U ^ t) (both U q k j) (state4 a b 0 0))
      (startRow U q k j a b t) (rowError U t) := by
  by_cases z : a = 0
  · subst a
    rw [outer_skip hj _ _ _ sz (Or.inl rfl)]
    rw [startRow,mul_zero,zero_add,no_first b k (by omega)]
    simp [localAt,dots,bracket]
  rw [pushed_mix hj _ _ _ sz ha hm,← first_read (by omega) ha hm d]
  obtain ⟨κ,e⟩ := Axis.state_exists a b
  have hb := coeff_bounds U false (by decide : (0 : Fin 15).val < 14) κ k
  rw [e] at hb
  let val (i : Cell) := (spread U ^ t) (tailBin U q k j i) (rebuild (a+b) i)
  have bound (i : Cell) (_ : i ∈ Live.cells (a+b)) : val i ≤ 2^196 := by
    apply spread_le
    intro p
    rw [tailBin]
    split
    · norm_num
    · rw [before1]
      linarith only [(suffix1_bounds U q k (j-i.2) true p).2,
        (suffix1_bounds U q k (j-i.2) false p).2]
  have est (i : Cell) (hi : i ∈ Live.cells (a+b)) :
      bracket (val i) (afterZero U q k j t i) ⌈decay U t⌉₊ := by
    unfold val
    rw [afterZero,tailBin]
    split
    · change bracket ((spread U ^ t) 0 _) 0 _
      rw [map_zero]
      simp [bracket]
    next le =>
      have sz' := rebuild_load _ hi
      simp only [load,Fin.sum_univ_four] at sz'
      have r := spread_ok hk lq hq h (show j-i.2 < 79 by omega) i.1.1 0 i.1.2
        (a+b-i.1.1-i.1.2) t (by
          change i.1.1 + 0 + i.1.2 + (a+b-i.1.1-i.1.2) = a+b at sz'
          omega)
      exact ⟨r.1,r.2.trans (add_le_add le_rfl (Nat.le_ceil _))⟩
  have r := dot_error (Live.cells (a+b)) (Live.coeff U false 0 a b k) val _ _ hb.1 hb.2 bound est
  have := cells_bound hm
  exact ⟨r.1,r.2.trans (add_le_add le_rfl (Nat.cast_le.mpr (by unfold rowError; omega)))⟩


end
end Pair54.Row.Live.Radix

/-! Compare the grouped start sum to the exact scaled bucket. Prove
that each normalization fits in one 197-bit field before discarding
the mask. The suffix error is charged with total weight at most one. -/
namespace Pair54.Row.Live.Radix
open Flow Finset ShrincsGolfCandidate.CodeW
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1500000
variable {U q a b k j m i : ℕ}

def shareIn (U : ℕ) : ℚ := ((weights U 0 : ℚ)+weights U 1)/64

theorem share_bounds (U : ℕ) :
    0 ≤ shareIn U ∧ shareIn U ≤ 1/16 ∧ shareIn U + rate U = 1 := by
  unfold shareIn rate weights
  split_ifs <;> decide +kernel

def charge (U q m : ℕ) : ℚ := q.choose m * shareIn U ^ m * rowError U (q-m)

theorem charge_nn (U q m : ℕ) : 0 ≤ charge U q m := by
  have := (share_bounds U).1
  unfold charge
  positivity

theorem total_charge (U q : ℕ) (hq : q ≤ 28) :
    ∑ m ∈ range (q+1), charge U q m + (min q 11 : ℕ) ≤ (Clip.err:ℚ) := by
  obtain ⟨pos,lim,comb⟩ := share_bounds U
  let c : ℚ := 78*24*2^20 + 30
  have bound (m : ℕ) (_hm : m ∈ range (q+1)) :
      charge U q m ≤
      shareIn U ^ m * rate U ^ (q-m) * q.choose m * suffixErr +
        shareIn U ^ m * (1:ℚ) ^ (q-m) * q.choose m * c := by
    have r : (rowError U (q-m) : ℚ) ≤ rate U ^ (q-m) * suffixErr + c := by
      have hh := Nat.ceil_lt_add_one (decay_nn U (q-m))
      have h : ((q-m : ℕ):ℚ) ≤ 28 := by exact_mod_cast (show q-m ≤ 28 by omega)
      unfold rowError
      push_cast
      unfold decay at hh ⊢
      unfold c
      linarith only [hh,h]
    unfold charge
    refine le_trans (mul_le_mul_of_nonneg_left r (by positivity)) ?_
    rw [one_pow]
    exact le_of_eq (by ring)
  have factor : (shareIn U + 1)^q ≤ 6 := by
    refine le_trans (pow_le_pow_left₀ (by positivity)
      (add_le_add lim (le_refl 1)) q) ?_
    exact le_trans (pow_le_pow_right₀ (by norm_num) hq) (by norm_num)
  refine le_trans (add_le_add (sum_le_sum bound) le_rfl) ?_
  rw [sum_add_distrib,← sum_mul,← sum_mul,← add_pow,← add_pow,comb,one_pow]
  have low : (↑(min q 11):ℚ) ≤ 11 := by exact_mod_cast min_le_right q 11
  refine le_trans (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right factor
    (by unfold c; positivity))) low) ?_
  norm_num [c,suffixErr,Clip.err]

def exactGroup (U q k j m : ℕ) :=
  (q.choose m : ℚ) * ∑ a ∈ range (m+1), drawWeight m (weights U 0) (weights U 1) a *
    (outsideOp U ^ (q-m)) (both U q k j) (state4 a (m-a) 0 0)

def groupBin (U q k j m : ℕ) := startAt q 7 (weights U 0) (weights U 1) (weights U 2)
  (weights U 3) (mid q k 12) (book k).first (second U k false) (second U k true) m j

def normBin (U q k j m : ℕ) := groupBin U q k j m / 2^(6*m)

theorem group_eq (U q k j m : ℕ) :
    (↑(groupBin U q k j m):ℚ) / (↑(2^(6*m):ℕ):ℚ) =
      (q.choose m:ℚ) * ∑ a ∈ range (min m 7 + 1),
        drawWeight m (weights U 0) (weights U 1) a * startRow U q k j a (m-a) (q-m) := by
  rw [groupBin,startAt,Nat.cast_sum,sum_div,mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [show (2:ℕ)^(6*m) = 64^m by rw [pow_mul]; rfl]
  unfold drawWeight startRow
  push_cast
  ring

theorem group_skip (U k : ℕ) (hj : j < 79) (hm : m ≤ q) (bad : m = 0 ∨ 11 < m) :
    exactGroup U q k j m = 0 := by
  unfold exactGroup
  refine mul_eq_zero_of_right _ (sum_eq_zero fun a ha => ?_)
  have := mem_range.mp ha
  rw [outer_skip hj _ _ _ (by omega) (by omega),mul_zero]

theorem group_short (U k : ℕ) (hj : j < 79) (hm : m ≤ q) :
    exactGroup U q k j m =
    (q.choose m : ℚ) * ∑ a ∈ range (min m 7+1), drawWeight m (weights U 0) (weights U 1) a *
      (outsideOp U ^ (q-m)) (both U q k j) (state4 a (m-a) 0 0) := by
  unfold exactGroup
  congr 1
  symm
  apply sum_subset (range_mono (by omega))
  intro a ha hn
  simp only [mem_range] at ha hn
  rw [outer_skip hj _ _ _ (by omega) (by omega),mul_zero]

structure Heads (U k : ℕ) : Prop where
  first : HeadDigits U k false 0 11 (book k).first
  later : ∀ s, HeadDigits U k s 1 7 (second U k s)

theorem group_ok (h : Heads U k) (hk : k ≤ 2) (lq : 2 ≤ q) (hq : q ≤ 28)
    (hj : j < 79) (hm : m ≤ q) (sm : m ≤ 11) :
    let v := normBin U q k j m
    let x := exactGroup U q k j m
    (v:ℚ) ≤ x ∧ x ≤ v + (charge U q m + 1) := by
  let W := drawWeight m (weights U 0) (weights U 1)
  let f (a : ℕ) := (outsideOp U ^ (q-m)) (both U q k j) (state4 a (m-a) 0 0)
  let g (a : ℕ) := startRow U q k j a (m-a) (q-m)
  let S := range (min m 7+1)
  have wp (a) : 0 ≤ W a := by unfold W drawWeight; positivity
  have est (a) (ha : a ∈ S) : bracket (f a) (g a) (rowError U (q-m)) := by
    have := mem_range.mp ha
    exact start_row_ok hk lq hq hj h.first h.later _ _ _ (by omega) (by omega) (by omega)
  have Z := floor_bracket (↑(groupBin U q k j m) / (↑(2^(6*m):ℕ):ℚ)) (by positivity)
  rw [Nat.floor_div_eq_div,group_eq] at Z
  dsimp only
  rw [group_short U k hj hm]
  constructor
  · exact Z.1.trans (mul_le_mul_of_nonneg_left (sum_le_sum fun a ha =>
      mul_le_mul_of_nonneg_left (est a ha).1 (wp a)) (by positivity))
  · have total : ∑ a ∈ S, W a ≤ shareIn U ^ m := by
      refine le_trans (sum_le_sum_of_subset_of_nonneg
        (show S ⊆ range (m+1) from range_mono (by omega)) (fun a _ _ => wp a)) ?_
      exact (draw_total _ _ _).le
    have b : ∑ a ∈ S, W a * f a ≤
        (∑ a ∈ S, W a * (g a : ℚ)) + shareIn U ^ m * rowError U (q-m) := by
      refine (sum_le_sum fun a ha => mul_le_mul_of_nonneg_left (est a ha).2 (wp a)).trans ?_
      simp only [mul_add,sum_add_distrib,← sum_mul]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right total (by positivity))
    refine le_trans (mul_le_mul_of_nonneg_left b (Nat.cast_nonneg (α := ℚ) (q.choose m))) ?_
    rw [mul_add,← mul_assoc,add_comm (charge U q m) 1,← add_assoc,charge]
    have z := Z.2
    rw [Nat.cast_one] at z
    exact add_le_add z le_rfl



theorem bucket_group (hu : Lane.Route U) (q k j : ℕ) (hj : j < 79) :
    bucket U (q := q) (byPop fine) j k =
    ∑ i ∈ range (min q 11), exactGroup U q k j (i+1) := by
  have eq : bucket U (q := q) (byPop fine) j k =
      value U (q := q) k (byPop fine) (test j) := by
    rw [bucket,← score_eq hu,← score_eq hu,← umean_mul_left]
    exact umean_congr fun z => mul_left_comm _ _ _
  rw [eq,value_seed hu]
  have e : (3 * seed U (eval U q true k fine (test j)) q 0 +
      5 * seed U (eval U q false k fine (test j)) q 0)/8 = seed U (both U q k j) q 0 := by
    simp only [all_draws,both,map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  rw [e,grouped]
  change ∑ m ∈ range (q+1), exactGroup U q k j m = _
  rw [sum_range_succ',group_skip _ _ hj (Nat.zero_le q) (.inl rfl),add_zero]
  symm
  apply sum_subset (range_mono (min_le_left _ _))
  intro i hi hn
  simp only [mem_range] at hi hn
  exact group_skip _ _ hj (by omega) (by omega)

open Classical in
theorem bucket_le (hu : Lane.Route U) (q k j : ℕ) :
    bucket U (q := q) (byPop fine) j k ≤ 2^196 := by
  rw [bucket,← score_eq hu]
  have h (z : World U q) : X z.1 z.2 ^ k *
      (if totalScore (byPop fine) z = j then (1:ℚ) else 0) ≤ 1 := by
    split
    · rw [mul_one]
      exact pow_le_one₀ (nn _ _) (umean_le_one_of_ind _)
    · simp
  let _ : NeZero U := ⟨by rcases hu with rfl|rfl|rfl <;> decide⟩
  exact mul_le_of_le_one_right (by positivity) ((umean_mono h).trans (umean_const _ _).le)

theorem score_eq_final (hi : i < 3) (q k j : ℕ) :
    score q k j i =
      ∑ n ∈ range (min q 11), normBin (owners i) q k j (n+1) % 2^197 := by
  interval_cases i <;> rfl

theorem limits (hu : Lane.Route U) (h : Heads U k) (hk : k ≤ 2) (lq : 2 ≤ q) (hq : q ≤ 28)
    (hj : j < 79) :
    bracket (bucket U (q := q) (byPop fine) j k)
      (∑ i ∈ range (min q 11), normBin U q k j (i+1) % 2^197) Clip.err := by
  let S := range (min q 11)
  have est (i) (hi : i ∈ S) :=
    group_ok h hk lq hq hj (show i+1 ≤ q by have := mem_range.mp hi; omega)
      (show i+1 ≤ 11 by have := mem_range.mp hi; omega)
  have lo : (↑(∑ i ∈ S, normBin U q k j (i+1)):ℚ) ≤ bucket U (q := q) (byPop fine) j k := by
    rw [bucket_group hu _ _ _ hj,Nat.cast_sum]
    exact sum_le_sum fun i hi => (est i hi).1
  have each (i) (hi : i ∈ S) : normBin U q k j (i+1) < 2^197 := by
    have le : normBin U q k j (i+1) ≤ ∑ t ∈ S, normBin U q k j (t+1) :=
      single_le_sum (f := fun t => normBin U q k j (t+1)) (fun _ _ => Nat.zero_le _) hi
    have b : (∑ i ∈ S, normBin U q k j (i+1)) ≤ 2^196 := by
      exact_mod_cast lo.trans (bucket_le hu _ _ _)
    exact lt_of_le_of_lt (le.trans b) (by decide)
  rw [sum_congr rfl (fun i hi => Nat.mod_eq_of_lt (each i hi))]
  refine ⟨lo,?_⟩
  rw [bucket_group hu _ _ _ hj]
  refine (sum_le_sum fun i hi => (est i hi).2).trans ?_
  rw [sum_add_distrib,← Nat.cast_sum]
  apply add_le_add le_rfl
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,mul_one]
  refine le_trans (add_le_add ?_ le_rfl) (total_charge U q hq)
  rw [sum_range_succ']
  exact le_trans (sum_le_sum_of_subset_of_nonneg (range_mono (min_le_left _ _))
    (fun _ _ _ => charge_nn _ _ _)) (le_add_of_nonneg_right (charge_nn _ _ _))

theorem fits_of_heads (hi : i < 3) (lq : 2 ≤ q) (hq : q ≤ 28)
    (h : ∀ k ≤ 2, Heads (owners i) k) : Fits q i := by
  intro j hj k hk
  dsimp only
  rw [score_eq_final hi,Nat.cast_add]
  exact limits (PWK.owner_route hi) (h k hk) hk lq hq hj



/-- Four rank books suffice for the three paths and both lane labels.
These checks do not depend on the load. -/
structure FourBooks (k : ℕ) : Prop where
  first : HeadDigits 16 k false 0 11 (book k).first
  raw : HeadDigits 16 k false 1 7 (book k).raw
  synth : HeadDigits 16 k true 1 7 (book k).synth
  wide : HeadDigits 32 k false 1 7 (book k).wide

theorem FourBooks.route (h : FourBooks k) (hu : Lane.Route U) : Heads U k := by
  rcases hu with rfl|rfl|rfl
  · exact ⟨h.first,fun s => by cases s; exact h.raw; exact h.synth⟩
  · exact ⟨h.first,fun _ => h.wide⟩
  · exact ⟨h.first,fun _ => h.wide⟩

theorem all_fits (h : ∀ k ≤ 2, FourBooks k) (hi : i < 3) (lq : 2 ≤ q) (hq : q ≤ 28) :
    Fits q i := fits_of_heads hi lq hq (fun k hk => (h k hk).route (PWK.owner_route hi))

theorem all_bins (h : ∀ k ≤ 2, FourBooks k) (hi : i < 3) (lq : 2 ≤ q) (hq : q ≤ 28) :
    Marginal.Bins (coverage (U := owners i) (q := q)) ((Window.source7 i q).bins.filter Local11.active17)
      (Marginal.uniform _) :=
  active_bins hi lq hq (all_fits h hi lq hq)


end
end Pair54.Row.Live.Radix
