import ShrincsGolfCandidate.S2795.PairEA
/-! # Kernel tools and one target (`PairEB.lean`) -/
/-!
# Kernel programs: tools
Lists are read with `get`. `fN`, `fL` go on with evaluated numbers.
-/
namespace P512G
set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000
open Finset Polynomial
def fNi {β : Type} (n : ℕ) (k : ℕ → β) : β := k n
def geti {α : Type} (d : α) (l : List α) (i : ℕ) : α := l.getD i d
def fN {β : Type} (n : ℕ) (k : ℕ → β) : β := Nat.rec (motive := fun _ => β) (k 0) (fun m _ => k m) (Nat.add n 1)
@[csimp] theorem fN_i : @fN = @fNi := rfl
theorem fN_eq {β : Type} (n : ℕ) (k : ℕ → β) : fN n k = k n := rfl
def fL {β : Type} (l : List ℕ) : (List ℕ → β) → β :=
  List.rec (motive := fun _ => (List ℕ → β) → β) (fun k => k []) (fun a _ ih k => fN a fun a => ih fun l => k (a :: l)) l
theorem fL_eq {β : Type} (l : List ℕ) (k : List ℕ → β) : fL l k = k l := by
  induction l generalizing k with
  | nil => rfl
  | cons a l ih => exact ih _
def get {α : Type} (d : α) (l : List α) : ℕ → α :=
  List.rec (motive := fun _ => ℕ → α) (fun _ => d) (fun a _ ih n => Nat.rec (motive := fun _ => α) a (fun m _ => ih m) n) l
theorem get_eq {α : Type} (d : α) (l : List α) (i : ℕ) : get d l i = l.getD i d := by
  induction l generalizing i with
  | nil => simp [get]
  | cons a l ih => cases i with
    | zero => rfl
    | succ i => exact (ih i).trans (by simp)
@[csimp] theorem get_i : @get = @geti := by funext α d l i; exact get_eq d l i
def mp {α β : Type} (f : α → β) (l : List α) : List β := List.rec (motive := fun _ => List β) [] (fun a _ ih => f a :: ih) l
theorem mp_eq {α β : Type} (f : α → β) (l : List α) : mp f l = l.map f := by
  induction l with
  | nil => rfl
  | cons a l ih => exact congrArg (f a :: ·) ih
def tab {α : Type} (n : ℕ) (f : ℕ → α) : List α := mp f (List.range n)
theorem get_tab {α : Type} (d : α) {n i : ℕ} (f : ℕ → α) (hi : i < n) : get d (tab n f) i = f i := by
  rw [tab, mp_eq, get_eq]; simp [hi]
/-- `s + ∑ f a`, with evaluated partial sums. -/
def an {α : Type} (f : α → ℕ) (l : List α) : ℕ → ℕ :=
  List.rec (motive := fun _ => ℕ → ℕ) (fun s => s) (fun a _ ih s => fN (Nat.add s (f a)) ih) l
theorem an_eq {α : Type} (f : α → ℕ) (l : List α) (s : ℕ) : an f l s = s + (l.map f).sum := by
  induction l generalizing s with
  | nil => rfl
  | cons a l ih =>
    refine (fN_eq _ _).trans ((ih _).trans ?_)
    rw [List.map_cons, List.sum_cons, Nat.add_eq, add_assoc]
theorem sumR {M : Type*} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) : ((List.range n).map f).sum = ∑ i ∈ range n, f i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, sum_range_succ]; simp
def app {α : Type} (l m : List α) : List α := List.rec (motive := fun _ => List α) m (fun a _ ih => a :: ih) l
theorem app_eq {α : Type} (l m : List α) : app l m = l ++ m := by
  induction l with
  | nil => rfl
  | cons a l ih => exact congrArg (a :: ·) ih
def fm {α β : Type} (f : α → List β) (l : List α) : List β := List.rec (motive := fun _ => List β) [] (fun a _ ih => app (f a) ih) l
theorem fm_eq {α β : Type} (f : α → List β) (l : List α) : fm f l = l.flatMap f := by
  induction l with
  | nil => rfl
  | cons a l ih => exact (app_eq _ _).trans (by rw [List.flatMap_cons]; exact congrArg (f a ++ ·) ih)
def memb (l : List ℕ) (k : ℕ) : Bool := List.rec (motive := fun _ => Bool) false (fun a _ ih => cond (Nat.beq a k) true ih) l
theorem cond_beq {α : Type} (a b : ℕ) (x y : α) : cond (Nat.beq a b) x y = if a = b then x else y := by
  by_cases h : a = b
  · subst h; rw [Nat.beq_refl, if_pos rfl]; rfl
  · rw [if_neg h, Bool.eq_false_iff.mpr fun h' => h (Nat.eq_of_beq_eq_true h')]; rfl
theorem cond_ble {α : Type} (a b : ℕ) (x y : α) : cond (Nat.ble a b) x y = if a ≤ b then x else y := by
  by_cases h : a ≤ b
  · rw [if_pos h, Nat.ble_eq_true_of_le h]; rfl
  · rw [if_neg h, Bool.eq_false_iff.mpr fun h' => h (Nat.le_of_ble_eq_true h')]; rfl
theorem memb_iff (l : List ℕ) (k : ℕ) : memb l k = true ↔ k ∈ l := by
  induction l with
  | nil => simp [memb]
  | cons a l ih =>
    have : memb (a :: l) k = if a = k then true else memb l k := cond_beq _ _ _ _
    rw [this]; split_ifs with h
    · simp [h]
    · rw [ih]; simp [Ne.symm h]
/-- All sublists. -/
def sbs (l : List ℕ) : List (List ℕ) := List.rec (motive := fun _ => List (List ℕ)) [[]] (fun a _ ih => app ih (mp (fun s => a :: s) ih)) l
theorem sbs_sum {M : Type*} [AddCommMonoid M] (l : List ℕ) (hl : l.Nodup) (f : Finset ℕ → M) : ((sbs l).map fun s => f s.toFinset).sum = ∑ A ∈ l.toFinset.powerset, f A := by
  induction l generalizing f with
  | nil => simp [sbs]
  | cons a l ih =>
    have e : sbs (a :: l) = sbs l ++ (sbs l).map fun s => a :: s := (app_eq _ _).trans (by rw [mp_eq]; rfl)
    have hl := List.nodup_cons.mp hl
    rw [e, List.map_append, List.sum_append, List.map_map, ih hl.2, List.toFinset_cons, sum_powerset_insert (by simpa using hl.1), ← ih hl.2 fun A => f (insert a A)]
    congr 3
    funext s; simp
theorem sbs_sub (l : List ℕ) : ∀ s ∈ sbs l, (∀ k ∈ s, k ∈ l) ∧ (l.Nodup → s.Nodup) := by
  induction l with
  | nil => intro s hs; simp [sbs] at hs; subst hs; simp
  | cons a l ih =>
    have e : sbs (a :: l) = sbs l ++ (sbs l).map fun s => a :: s := (app_eq _ _).trans (by rw [mp_eq]; rfl)
    intro s hs
    rw [e, List.mem_append, List.mem_map] at hs
    rcases hs with h | ⟨s', h, rfl⟩
    · exact ⟨fun k hk => List.mem_cons_of_mem _ ((ih s h).1 k hk), fun hn => (ih s h).2 (List.nodup_cons.mp hn).2⟩
    · refine ⟨fun k hk => ?_, fun hn => ?_⟩
      · rcases List.mem_cons.mp hk with rfl | hk
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ ((ih s' h).1 k hk)
      · exact List.nodup_cons.mpr ⟨fun h' => (List.nodup_cons.mp hn).1 ((ih s' h).1 a h'), (ih s' h).2 (List.nodup_cons.mp hn).2⟩

/-- **Slots of a packed sum.** -/
theorem dig {R : Type*} [Fintype R] (f k : R → ℕ) {B : ℕ} (hB : ∑ r, f r < B) (n : ℕ) : (∑ r, f r * B ^ k r) / B ^ n % B = ∑ r, if k r = n then f r else 0 := by
  have B0 : 0 < B := by omega
  have e : ∑ r, f r * B ^ k r = (∑ r, if k r < n then f r * B ^ k r else 0) + B ^ n * ((∑ r, if k r = n then f r else 0) + B * ∑ r, if n < k r then f r * B ^ (k r - n - 1) else 0) := by
    simp only [mul_add, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun r _ => ?_
    rcases lt_trichotomy (k r) n with h | h | h
    · simp [h, h.ne, not_lt.mpr h.le]
    · simp [h]; ring
    · simp only [h.not_gt, h.ne', h, if_false, if_true, mul_zero, zero_add]
      rw [show k r = n + (1 + (k r - n - 1)) by omega, pow_add, pow_add, pow_one]
      rw [show n + (1 + (k r - n - 1)) - n - 1 = k r - n - 1 by omega]; ring
  have l : ∑ r, (if k r < n then f r * B ^ k r else 0) < B ^ n := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · calc ∑ r, (if k r < n then f r * B ^ k r else 0) ≤ ∑ r, f r * B ^ (n - 1) := sum_le_sum fun r _ => by
            split_ifs with h
            · exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right B0 (by omega))
            · exact Nat.zero_le _
        _ = (∑ r, f r) * B ^ (n - 1) := (sum_mul _ _ _).symm
        _ < B * B ^ (n - 1) := Nat.mul_lt_mul_of_pos_right hB (by positivity)
        _ = B ^ n := by rw [← pow_succ', Nat.sub_add_cancel hn]
  have u : ∑ r, (if k r = n then f r else 0) < B := lt_of_le_of_lt (sum_le_sum fun r _ => by split_ifs; exacts [le_rfl, Nat.zero_le _]) hB
  rw [e, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt l, zero_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt u]

/-! ### Binomial convolution -/
open Nat (factorial)
open scoped Nat
def BT : List (List ℕ) := [[1],[1,1],[1,2,1],[1,3,3,1],[1,4,6,4,1],[1,5,10,10,5,1],[1,6,15,20,15,6,1],[1,7,21,35,35,21,7,1],[1,8,28,56,70,56,28,8,1],[1,9,36,84,126,126,84,36,9,1],[1,10,45,120,210,252,210,120,45,10,1],[1,11,55,165,330,462,462,330,165,55,11,1],[1,12,66,220,495,792,924,792,495,220,66,12,1],[1,13,78,286,715,1287,1716,1716,1287,715,286,78,13,1],[1,14,91,364,1001,2002,3003,3432,3003,2002,1001,364,91,14,1],[1,15,105,455,1365,3003,5005,6435,6435,5005,3003,1365,455,105,15,1],[1,16,120,560,1820,4368,8008,11440,12870,11440,8008,4368,1820,560,120,16,1],[1,17,136,680,2380,6188,12376,19448,24310,24310,19448,12376,6188,2380,680,136,17,1],[1,18,153,816,3060,8568,18564,31824,43758,48620,43758,31824,18564,8568,3060,816,153,18,1],[1,19,171,969,3876,11628,27132,50388,75582,92378,92378,75582,50388,27132,11628,3876,969,171,19,1],[1,20,190,1140,4845,15504,38760,77520,125970,167960,184756,167960,125970,77520,38760,15504,4845,1140,190,20,1],[1,21,210,1330,5985,20349,54264,116280,203490,293930,352716,352716,293930,203490,116280,54264,20349,5985,1330,210,21,1],[1,22,231,1540,7315,26334,74613,170544,319770,497420,646646,705432,646646,497420,319770,170544,74613,26334,7315,1540,231,22,1],[1,23,253,1771,8855,33649,100947,245157,490314,817190,1144066,1352078,1352078,1144066,817190,490314,245157,100947,33649,8855,1771,253,23,1],[1,24,276,2024,10626,42504,134596,346104,735471,1307504,1961256,2496144,2704156,2496144,1961256,1307504,735471,346104,134596,42504,10626,2024,276,24,1],[1,25,300,2300,12650,53130,177100,480700,1081575,2042975,3268760,4457400,5200300,5200300,4457400,3268760,2042975,1081575,480700,177100,53130,12650,2300,300,25,1],[1,26,325,2600,14950,65780,230230,657800,1562275,3124550,5311735,7726160,9657700,10400600,9657700,7726160,5311735,3124550,1562275,657800,230230,65780,14950,2600,325,26,1],[1,27,351,2925,17550,80730,296010,888030,2220075,4686825,8436285,13037895,17383860,20058300,20058300,17383860,13037895,8436285,4686825,2220075,888030,296010,80730,17550,2925,351,27,1],[1,28,378,3276,20475,98280,376740,1184040,3108105,6906900,13123110,21474180,30421755,37442160,40116600,37442160,30421755,21474180,13123110,6906900,3108105,1184040,376740,98280,20475,3276,378,28,1],[1,29,406,3654,23751,118755,475020,1560780,4292145,10015005,20030010,34597290,51895935,67863915,77558760,77558760,67863915,51895935,34597290,20030010,10015005,4292145,1560780,475020,118755,23751,3654,406,29,1]]
def ch (n k : ℕ) : ℕ := get 0 (get [] BT n) k
theorem ch_eq : ∀ n < 30, ∀ k < n + 1, ch n k = n.choose k := by
  have : ∀ n < 30, ∀ k < n + 1, (BT.getD n []).getD k 0 = n.choose k := by decide +kernel
  intro n hn k hk; unfold ch; rw [get_eq, get_eq, this n hn k hk]
def bcO (n : ℕ) (g h : List ℕ) : List ℕ := tab n fun m => an (fun k => Nat.mul (ch m k) (Nat.mul (get 0 g k) (get 0 h (Nat.sub m k)))) (List.range (Nat.succ m)) 0
/-- The list `l` holds the first `n` values of `g`. -/
def Hd (n : ℕ) (l : List ℕ) (g : ℕ → ℤ) : Prop := ∀ m < n, ((get 0 l m : ℕ) : ℤ) = g m
def bcZ (g h : ℕ → ℤ) (m : ℕ) : ℤ := ∑ k ∈ range (m + 1), (m.choose k : ℤ) * (g k * h (m - k))
theorem Hd_tab {n : ℕ} {f : ℕ → ℕ} {g : ℕ → ℤ} (h : ∀ m < n, (f m : ℤ) = g m) : Hd n (tab n f) g := fun m hm => by rw [get_tab 0 f hm, h m hm]
theorem Hd_bcO {n : ℕ} (hn : n ≤ 30) {l l' : List ℕ} {g g' : ℕ → ℤ} (h : Hd n l g) (h' : Hd n l' g') : Hd n (bcO n l l') (bcZ g g') := Hd_tab fun m hm => by
  rw [an_eq, sumR, zero_add]
  push_cast
  refine sum_congr rfl fun k hk => ?_
  have hk := mem_range.mp hk
  rw [← h k (by omega), ← h' (m - k) (by omega)]
  simp only [Nat.mul_eq, Nat.sub_eq]
  rw [ch_eq m (by omega) k hk]; push_cast; ring
/-! The same by one multiplication of packed numbers (scaled by `29! / i!`), if the slots are wide enough. -/
def FQ : List ℕ := [8841761993739701954543616000000,8841761993739701954543616000000,4420880996869850977271808000000,1473626998956616992423936000000,368406749739154248105984000000,73681349947830849621196800000,12280224991305141603532800000,1754317855900734514790400000,219289731987591814348800000,24365525776399090483200000,2436552577639909048320000,221504779785446277120000,18458731648787189760000,1419902434522091520000,101421602465863680000,6761440164390912000,422590010274432000,24858235898496000,1381013105472000,72684900288000,3634245014400,173059286400,7866331200,342014400,14250600,570024,21924,812,29,1]
def FA : List ℕ := [1,1,2,6,24,120,720,5040,40320,362880,3628800,39916800,479001600,6227020800,87178291200,1307674368000,20922789888000,355687428096000,6402373705728000,121645100408832000,2432902008176640000,51090942171709440000,1124000727777607680000,25852016738884976640000,620448401733239439360000,15511210043330985984000000,403291461126605635584000000,10888869450418352160768000000,304888344611713860501504000000,8841761993739701954543616000000]
def TS : ℕ := 13582985290493858492773514283592667786034938469317445497485196697278130927542418487205392083207560592298578262953847383475038725543234929971155548342800628721885763499406390331782864144164680730766837160526223176512798435772129956553355286032203080380775759732320198985094884004069116123084147875437183658467465148948790552744165377
def F2 : ℕ := 78176755153939869305210274200729021751146846355456000000000000
def scL (n : ℕ) (g : List ℕ) : List ℕ := tab n fun i => Nat.mul (get 0 g i) (get 0 FQ i)
def hrn (T : ℕ) (l : List ℕ) : ℕ := List.rec (motive := fun _ => ℕ) 0 (fun a _ ih => Nat.add a (Nat.mul T ih)) l
def upk (T n : ℕ) (N : ℕ) : List ℕ := tab n fun m => Nat.div (Nat.mul (Nat.mod (Nat.div N (Nat.pow T m)) T) (get 0 FA m)) F2
def bcP (n : ℕ) (g h : List ℕ) : List ℕ := fL (scL n g) fun x => fL (scL n h) fun y =>
  cond (Nat.ble (Nat.succ (Nat.mul (hrn 1 x) (hrn 1 y))) TS) (fN (Nat.mul (hrn TS x) (hrn TS y)) fun N => upk TS n N) (bcO n g h)
theorem FQ_eq : ∀ i < 30, FQ.getD i 0 * i ! = 29 ! := by decide +kernel
theorem FA_eq : ∀ i < 30, FA.getD i 0 = i ! := by decide +kernel
theorem F2_eq : F2 = 29 ! * 29 ! := by decide +kernel
theorem hrn_tab (T n : ℕ) (f : ℕ → ℕ) : hrn T (tab n f) = ∑ i : Fin n, f i * T ^ i.val := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    have e : tab (n + 1) f = f 0 :: tab n fun i => f (i + 1) := by unfold tab; rw [mp_eq, mp_eq, List.range_succ_eq_map, List.map_cons, List.map_map]; rfl
    rw [e, Fin.sum_univ_succ]
    change f 0 + T * hrn T _ = _
    rw [ih, mul_sum]
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ]
    congr 1
    exact sum_congr rfl fun i _ => by ring
theorem upk_ok {n : ℕ} (hn : n ≤ 30) (g h : List ℕ) (c : hrn 1 (scL n g) * hrn 1 (scL n h) < TS) {m : ℕ} (hm : m < n) :
    get 0 (upk TS n (hrn TS (scL n g) * hrn TS (scL n h))) m = ∑ k ∈ range (m + 1), m.choose k * (get 0 g k * get 0 h (m - k)) := by
  unfold upk
  rw [get_tab 0 _ hm]
  simp only [show ∀ a b : ℕ, Nat.div a b = a / b from fun _ _ => rfl, Nat.mul_eq, Nat.pow_eq]
  unfold scL at c ⊢
  simp only [hrn_tab, Nat.mul_eq, one_pow, mul_one] at c ⊢
  have e : (∑ i : Fin n, get 0 g i * get 0 FQ i * TS ^ i.val) * (∑ i : Fin n, get 0 h i * get 0 FQ i * TS ^ i.val) =
      ∑ p : Fin n × Fin n, (get 0 g p.1 * get 0 FQ p.1 * (get 0 h p.2 * get 0 FQ p.2)) * TS ^ (p.1.val + p.2.val) := by
    rw [sum_mul_sum, Fintype.sum_prod_type]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [pow_add]; ring
  rw [e, show ∀ a b : ℕ, Nat.mod a b = a % b from fun _ _ => rfl, dig _ _ (by rw [Fintype.sum_prod_type]; simp only; rw [← sum_mul_sum]; exact c)]
  refine Nat.div_eq_of_eq_mul_left (by rw [F2_eq]; positivity) ?_
  rw [get_eq 0 FA, FA_eq m (by omega), Fintype.sum_prod_type, Fin.sum_univ_eq_sum_range (fun i => ∑ j : Fin n, if i + j.val = m then get 0 g i * get 0 FQ i * (get 0 h j * get 0 FQ j) else 0) n, sum_mul, sum_mul,
    ← sum_subset (range_subset_range.mpr (by omega : m + 1 ≤ n))]
  · refine sum_congr rfl fun k hk => ?_
    have hk := mem_range.mp hk
    rw [Fin.sum_univ_eq_sum_range (fun j => if k + j = m then get 0 g k * get 0 FQ k * (get 0 h j * get 0 FQ j) else 0) n, sum_eq_single (m - k) (fun j _ hj => if_neg (by omega)) fun h => absurd (mem_range.mpr (by omega)) h,
      if_pos (by omega), get_eq 0 FQ, get_eq 0 FQ, F2_eq]
    have a := FQ_eq k (by omega)
    have b := FQ_eq (m - k) (by omega)
    rw [← Nat.choose_mul_factorial_mul_factorial (by omega : k ≤ m)]
    calc _ = m.choose k * (get 0 g k * get 0 h (m - k)) * ((FQ.getD k 0 * k !) * (FQ.getD (m - k) 0 * (m - k) !)) := by ring
      _ = _ := by rw [a, b]
  · intro k _ hk
    have hk := mt mem_range.mpr hk
    rw [sum_eq_zero fun j _ => if_neg (by omega), zero_mul]
theorem Hd_bc {n : ℕ} (hn : n ≤ 30) {l l' : List ℕ} {g g' : ℕ → ℤ} (h : Hd n l g) (h' : Hd n l' g') : Hd n (bcP n l l') (bcZ g g') := by
  unfold bcP
  rw [fL_eq, fL_eq, cond_ble, fN_eq]
  split_ifs with c
  · intro m hm
    rw [Nat.mul_eq, upk_ok hn l l' c hm]
    push_cast
    refine sum_congr rfl fun k hk => ?_
    have hk := mem_range.mp hk
    rw [← h k (by omega), ← h' (m - k) (by omega)]
  · exact Hd_bcO hn h h'
theorem bcZ_ev (P Q : ℤ[X]) : bcZ (fun b => ev b P) (fun b => ev b Q) = fun b => ev b (P * Q) := funext fun b => (ev_mul b P Q).symm
theorem bcZ_pow (a b : ℤ) : bcZ (fun k => a ^ k) (fun k => b ^ k) = fun k => (a + b) ^ k := funext fun m => by
  unfold bcZ; rw [add_pow]; exact sum_congr rfl fun k _ => by ring
theorem bcZ_sum {α : Type} (S : Finset α) (f : α → ℕ → ℤ) (g : ℕ → ℤ) : bcZ (fun k => ∑ i ∈ S, f i k) g = fun k => ∑ i ∈ S, bcZ (f i) g k := funext fun m => by
  unfold bcZ; rw [sum_comm]; exact sum_congr rfl fun k _ => by rw [sum_mul, mul_sum]
theorem bcZ_sum' {α : Type} (S : Finset α) (f : α → ℕ → ℤ) (g : ℕ → ℤ) : bcZ g (fun k => ∑ i ∈ S, f i k) = fun k => ∑ i ∈ S, bcZ g (f i) k := funext fun m => by
  unfold bcZ; rw [sum_comm]; exact sum_congr rfl fun k _ => by rw [mul_sum, mul_sum]
theorem bcZ_mul (c : ℤ) (f g : ℕ → ℤ) : bcZ (fun k => c * f k) g = fun k => c * bcZ f g k := funext fun m => by
  unfold bcZ; rw [mul_sum]; exact sum_congr rfl fun k _ => by ring
theorem bcZ_mul' (c : ℤ) (f g : ℕ → ℤ) : bcZ g (fun k => c * f k) = fun k => c * bcZ g f k := funext fun m => by
  unfold bcZ; rw [mul_sum]; exact sum_congr rfl fun k _ => by ring
end P512G
/-! # Kernel programs: other signatures. `W` is the list of the 16 leaf weights. -/
namespace P512G
set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option linter.unusedSectionVars false
open Finset Polynomial
/-- Leaves with `k` common levels with `l`. -/
def dkL (l k : ℕ) : List ℕ := cond (Nat.ble 4 k) [l] (fN (Nat.pow 2 (Nat.sub 3 k)) fun p =>
  fN (Nat.mul (Nat.xor (Nat.div l p) 1) p) fun s => tab p fun i => Nat.add s i)
/-- The same list, for `decide`. -/
def dkD (l k : ℕ) : List ℕ := if 4 ≤ k then [l] else (List.range (2 ^ (3 - k))).map fun i => Nat.xor (l / 2 ^ (3 - k)) 1 * 2 ^ (3 - k) + i
theorem dkL_eq (l k : ℕ) : dkL l k = dkD l k := by
  unfold dkL dkD; rw [cond_ble, fN_eq, fN_eq, tab, mp_eq]; rfl
theorem dkD_ok : ∀ l : Lf, ∀ k < 5, ((dkD l.val k).map (Fin.ofNat 16)).Nodup ∧ ((dkD l.val k).map (Fin.ofNat 16)).toFinset = Dk l k ∧ ∀ x ∈ dkD l.val k, x < 16 := by decide +kernel
/-- Weight function of a list. -/
def wf (W : List ℕ) (x : Lf) : ℕ := get 0 W x.val
theorem dk_fold {M : Type*} [CommMonoid M] (W : List ℕ) (l : Lf) {k : ℕ} (hk : k < 5) (f : ℕ → M) : ((dkL l.val k).map fun x => f (get 0 W x)).prod = ∏ x ∈ Dk l k, f (wf W x) := by
  obtain ⟨h1, h2, h3⟩ := dkD_ok l k hk
  rw [← h2, List.prod_toFinset _ h1, List.map_map, dkL_eq]
  congr 1
  refine List.map_congr_left fun x hx => ?_
  simp only [Function.comp, wf, Fin.ofNat, Nat.mod_eq_of_lt (h3 x hx)]
theorem dk_sum (W : List ℕ) (l : Lf) {k : ℕ} (hk : k < 5) (f : ℕ → ℕ) : ((dkL l.val k).map fun x => f (get 0 W x)).sum = ∑ x ∈ Dk l k, f (wf W x) := by
  have := dk_fold (M := Multiplicative ℕ) W l hk fun x => Multiplicative.ofAdd (f x)
  exact this

def sumW (W : List ℕ) (l k : ℕ) : ℕ := an (fun x => get 0 W x) (dkL l k) 0
theorem sumW_eq (W : List ℕ) (l : Lf) {k : ℕ} (hk : k < 5) : sumW W l.val k = ∑ x ∈ Dk l k, wf W x := by
  unfold sumW; rw [an_eq, zero_add]; exact dk_sum W l hk fun x => x
/-- One leaf, drawn at least once. -/
def u1 (n w : ℕ) : List ℕ := tab n fun k => cond (Nat.beq k 0) 0 (Nat.pow w k)
def onL (n : ℕ) : List ℕ := tab n fun k => cond (Nat.beq k 0) 1 0
/-- Product of polynomials given by value lists. -/
def prL (n : ℕ) (fs : List (List ℕ)) : List ℕ := List.rec (motive := fun _ => List ℕ) (onL n) (fun f _ ih => fL f fun f => fL ih fun h => bcP n f h) fs
/-- All leaves of a level allowed; all drawn; not all drawn. -/
def aL (n : ℕ) (W : List ℕ) (l k : ℕ) : List ℕ := fN (sumW W l k) fun s => tab n fun m => Nat.pow s m
def uL (n : ℕ) (W : List ℕ) (l k : ℕ) : List ℕ := prL n (mp (fun x => u1 n (get 0 W x)) (dkL l k))
def sbL (n : ℕ) (g h : List ℕ) : List ℕ := fL g fun g => fL h fun h => tab n fun m => Nat.sub (get 0 g m) (get 0 h m)
def cL (n : ℕ) (W : List ℕ) (A : List ℕ) (l k : ℕ) : List ℕ := cond (memb A k) (sbL n (aL n W l k) (uL n W l k)) (aL n W l k)
def shL (n : ℕ) (W : List ℕ) (d : ℕ) (A : List ℕ) : List ℕ := prL n (tab d fun k => cL n W A 0 k)
/-- Levels between `d` and 4. -/
def lvs (d : ℕ) : List ℕ := tab (Nat.sub 3 d) fun i => Nat.add (Nat.succ d) i
def sdL (n : ℕ) (W : List ℕ) (d l : ℕ) (A : List ℕ) : List ℕ := prL n (aL n W l 4 :: mp (fun k => cL n W A l k) (lvs d))
def sxL (n : ℕ) (W : List ℕ) (d l : ℕ) : List ℕ := prL n (mp (fun k => uL n W l k) (lvs d))

def HP (n : ℕ) (l : List ℕ) (P : ℤ[X]) : Prop := Hd n l fun b => ev b P
theorem HP_on (n : ℕ) : HP n (onL n) 1 := Hd_tab fun m _ => by rw [cond_beq, ev_one]; split_ifs with h <;> simp [h]
theorem HP_pr {n : ℕ} (hn : n ≤ 30) {α : Type} (L : List α) (f : α → List ℕ) (P : α → ℤ[X]) (h : ∀ x ∈ L, HP n (f x) (P x)) : HP n (prL n (L.map f)) (L.map P).prod := by
  induction L with
  | nil => exact HP_on n
  | cons x L ih =>
    have e : prL n ((x :: L).map f) = bcP n (f x) (prL n (L.map f)) := (fL_eq _ _).trans (fL_eq _ _)
    rw [e, List.map_cons, List.prod_cons]
    have := Hd_bc hn (h x List.mem_cons_self) (ih fun y hy => h y (List.mem_cons_of_mem _ hy))
    rw [bcZ_ev] at this; exact this
theorem lvs_eq (d : ℕ) : (lvs d).Nodup ∧ (lvs d).toFinset = Ioo d 4 ∧ ∀ k ∈ lvs d, k < 5 := by
  have e : lvs d = (List.range (3 - d)).map fun i => d + 1 + i := by unfold lvs; rw [tab, mp_eq]; rfl
  rw [e]
  refine ⟨List.Nodup.map (fun a b h => by simpa using h) List.nodup_range, ?_, fun k hk => ?_⟩
  · ext k; simp only [List.mem_toFinset, List.mem_map, List.mem_range, mem_Ioo]
    exact ⟨fun ⟨i, hi, h⟩ => by omega, fun h => ⟨k - d - 1, by omega, by omega⟩⟩
  · simp only [List.mem_map, List.mem_range] at hk; obtain ⟨i, hi, h⟩ := hk; omega

section
attribute [local instance 10] Classical.propDecidable
variable {n : ℕ} (hn : n ≤ 30) (W : List ℕ)
include hn
theorem HP_a (l : Lf) {k : ℕ} (hk : k < 5) : HP n (aL n W l.val k) (aP (wf W) (Dk l k)) := by
  unfold aL; rw [fN_eq, sumW_eq W l hk]
  exact Hd_tab fun m _ => by rw [aP_X, ev_X, Nat.pow_eq]; push_cast; rfl
theorem HP_u (l : Lf) {k : ℕ} (hk : k < 5) : HP n (uL n W l.val k) (uP (wf W) (Dk l k)) := by
  unfold uL uP
  rw [← dk_fold W l hk fun x => (X ^ x - 1 : ℤ[X]), mp_eq]
  refine HP_pr hn _ _ _ fun x _ => Hd_tab fun m _ => ?_
  rw [cond_beq, map_sub, ev_X, ev_one]
  split_ifs with h <;> simp [h]
omit hn in
theorem ev_u_le (w : Lf → ℕ) (S : Finset Lf) (b : ℕ) : 0 ≤ ev b (uP w S) ∧ ev b (uP w S) ≤ ev b (aP w S) := by
  induction S using Finset.induction_on generalizing b with
  | empty => simp [uP, aP, ev_one]
  | insert x S hx ih =>
    unfold uP aP at ih ⊢
    rw [prod_insert hx, prod_insert hx, ev_mul, ev_mul]
    have h1 : ∀ k, 0 ≤ ev k (X ^ w x - 1) ∧ ev k (X ^ w x - 1) ≤ ev k (X ^ w x) := fun k => by
      rw [map_sub, ev_X, ev_one]
      rcases Nat.eq_zero_or_pos k with rfl | h
      · simp
      · rw [zero_pow (by omega), sub_zero]; exact ⟨by positivity, le_rfl⟩
    exact ⟨sum_nonneg fun k _ => mul_nonneg (by positivity) (mul_nonneg (h1 k).1 (ih _).1),
      sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (mul_le_mul (h1 k).2 (ih _).2 (ih _).1 ((h1 k).1.trans (h1 k).2)) (by positivity)⟩
theorem HP_c (A : List ℕ) (l : Lf) {k : ℕ} (hk : k < 5) :
    HP n (cL n W A l.val k) (if k ∈ A.toFinset then aP (wf W) (Dk l k) - uP (wf W) (Dk l k) else aP (wf W) (Dk l k)) := by
  unfold cL
  by_cases h : k ∈ A
  · rw [(memb_iff A k).mpr h, if_pos (List.mem_toFinset.mpr h)]
    change HP n (sbL n _ _) _
    unfold sbL; rw [fL_eq, fL_eq]
    refine Hd_tab fun m hm => ?_
    have h1 := HP_a hn W l hk m hm
    have h2 := HP_u hn W l hk m hm
    have h3 := ev_u_le (wf W) (Dk l k) m
    beta_reduce at h1 h2 ⊢
    rw [Nat.sub_eq, map_sub]; omega
  · rw [Bool.eq_false_iff.mpr fun h' => h ((memb_iff A k).mp h'), if_neg fun h' => h (List.mem_toFinset.mp h')]
    exact HP_a hn W l hk
theorem HP_sh {d : ℕ} (hd : d < 5) (A : List ℕ) : HP n (shL n W d A) (shP (wf W) d A.toFinset) := by
  unfold shL shP
  rw [tab, mp_eq, ← List.toFinset_range, List.prod_toFinset _ List.nodup_range]
  exact HP_pr hn _ _ _ fun k hk => HP_c hn W A 0 (by have := List.mem_range.mp hk; omega)
theorem HP_sd (d : ℕ) (l : Lf) (A : List ℕ) : HP n (sdL n W d l.val A) (sdP (wf W) d l A.toFinset) := by
  obtain ⟨h1, h2, h3⟩ := lvs_eq d
  unfold sdL sdP
  rw [← h2, List.prod_toFinset _ h1, mul_comm, mp_eq]
  have := HP_pr hn (lvs d) _ _ fun k hk => HP_c hn W A l (h3 k hk)
  have e : prL n (aL n W l.val 4 :: (lvs d).map fun k => cL n W A l.val k) = bcP n (aL n W l.val 4) (prL n ((lvs d).map fun k => cL n W A l.val k)) := (fL_eq _ _).trans (fL_eq _ _)
  rw [e]
  have := Hd_bc hn (HP_a hn W l (k := 4) (by norm_num)) this
  rw [bcZ_ev] at this; exact this
theorem HP_sx (d : ℕ) (l : Lf) : HP n (sxL n W d l.val) (sxP (wf W) d l) := by
  obtain ⟨h1, h2, h3⟩ := lvs_eq d
  unfold sxL sxP
  rw [← h2, List.prod_toFinset _ h1, mp_eq]
  exact HP_pr hn _ _ _ fun k hk => HP_u hn W l (h3 k hk)
end
end P512G
/-!
# Kernel programs: own signatures
`cp`: caps of the code, `NT[i][j][k][l]`: number of words with digits below `i, j, k, l`. Vectors of thresholds are lists of length 4.
-/
namespace P512G
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxRecDepth 100000
open Finset Polynomial
abbrev T4 := List (List (List (List ℕ)))
def g4 (NT : T4) (i j k l : ℕ) : ℕ := get 0 (get [] (get [] (get [] NT i) j) k) l
def nlk (NT : T4) (t : List ℕ) : ℕ := g4 NT (get 0 t 0) (get 0 t 1) (get 0 t 2) (get 0 t 3)
def st (t : List ℕ) (k z : ℕ) : List ℕ := tab 4 fun j => cond (Nat.beq j k) z (get 0 t j)
def topL (cp : List ℕ) : List ℕ := tab 4 fun k => Nat.succ (get 0 cp k)
def cutL (cp t : List ℕ) (p : ℕ) : List ℕ := tab 4 fun k => cond (Nat.ble (Nat.succ k) p) (get 0 t k) (Nat.succ (get 0 cp k))
def nvP (NT : T4) (cp t : List ℕ) (p : ℕ) : ℕ := cond (Nat.ble p 3) (cond (Nat.ble (get 0 t p) (get 0 cp p)) 0 (fL (cutL cp t p) (nlk NT))) (nlk NT t)
def phP (NT : T4) (cp : List ℕ) (d : ℕ) (S t : List ℕ) : ℕ := an (fun p => Nat.mul (nvP NT cp t p) (get 0 S p)) (4 :: lvs d) 0
def ccP (NT : T4) (cp : List ℕ) (d : ℕ) (S t : List ℕ) : ℕ := an (fun p => Nat.mul (nvP NT cp t p) (get 0 S p)) (List.range d) 0
/-- Number of words with `lo ≤ digits < hi`. -/
def dif (lo hi : ℕ) (f : ℕ → ℕ) : ℕ := cond (Nat.beq lo 0) (f hi) (Nat.sub (f hi) (f lo))
def cntP (NT : T4) (lo hi : List ℕ) : ℕ := dif (get 0 lo 0) (get 0 hi 0) fun i => dif (get 0 lo 1) (get 0 hi 1) fun j => dif (get 0 lo 2) (get 0 hi 2) fun k =>
  dif (get 0 lo 3) (get 0 hi 3) fun l => g4 NT i j k l
/-- All digits at the levels `K`: thresholds, lower and upper bounds of the digits. -/
def bxs (cp : List ℕ) (b : List (List ℕ)) (K : List ℕ) : List (List (List ℕ)) := List.rec (motive := fun _ => List (List (List ℕ))) [b]
  (fun k _ ih => fm (fun r => tab (Nat.succ (get 0 cp k)) fun z => [st (get [] r 0) k z, st (get [] r 1) k z, st (get [] r 2) k (Nat.succ z)]) ih) K
/-- Accumulate `N r * Φ r ^ a`, `a < A`. -/
def xG {α : Type} (A : ℕ) (N Φ : α → ℕ) (l : List α) : List ℕ → List ℕ := List.rec (motive := fun _ => List ℕ → List ℕ) (fun acc => acc)
  (fun r _ ih acc => fN (N r) fun n => cond (Nat.beq n 0) (ih acc) (fN (Φ r) fun p => fL (tab A fun a => Nat.add (get 0 acc a) (Nat.mul n (Nat.pow p a))) ih)) l
def z12 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def xL (A : ℕ) (NT : T4) (cp : List ℕ) (Φ : List ℕ → ℕ) (K t u : List ℕ) : List ℕ := xG A (fun r => fL (get [] r 1) fun lo => fL (get [] r 2) fun hi => cntP NT lo hi) (fun r => fL (get [] r 0) Φ) (bxs cp [t, [0, 0, 0, 0], u] K) z12
/-- Thresholds of the levels `As`; corners of one threshold vector (sign `s`). -/
def grd (cp As : List ℕ) : List (List ℕ) := List.rec (motive := fun _ => List (List ℕ)) [topL cp] (fun k _ ih => fm (fun t => tab (Nat.succ (get 0 cp k)) fun z => st t k z) ih) As
def crn (cp t As : List ℕ) : ℕ → List (List ℕ) := List.rec (motive := fun _ => ℕ → List (List ℕ)) (fun s => cond (Nat.beq s 0) [topL cp] [])
  (fun k _ ih s => app (mp (fun u => st u k (Nat.succ (get 0 t k))) (ih s)) (mp (fun u => st u k (get 0 t k)) (ih (Nat.sub 1 s)))) As
def hiD (d : ℕ) (u hi : List ℕ) : List ℕ := tab 4 fun k => cond (Nat.ble (Nat.succ k) d) (get 0 u k) (get 0 hi k)
/-- Pairs of words with maximum `t` at the levels `As`, first word in the box `r`. -/
def prs (NT : T4) (cp : List ℕ) (d : ℕ) (As : List ℕ) (r : List (List ℕ)) (s : ℕ) : ℕ := fL (get [] r 1) fun lo => fL (get [] r 2) fun h2 => fL (get [] r 3) fun t =>
  an (fun u => fL u fun u => Nat.mul (nlk NT u) (fL (hiD d u h2) fun hi => cntP NT lo hi)) (crn cp t As s) 0
def oB (A : ℕ) (NT : T4) (cp : List ℕ) (d : ℕ) (As K : List ℕ) (Φ : List ℕ → ℕ) : List ℕ := xG A (fun r => Nat.sub (prs NT cp d As r 0) (prs NT cp d As r 1)) (fun r => fL (get [] r 0) Φ)
  (fm (fun t => mp (fun r => [get [] r 0, get [] r 1, get [] r 2, t]) (bxs cp [t, [0, 0, 0, 0], topL cp] K)) (grd cp As)) z12
/-- Cells of the shared levels `As`: thresholds of the larger digit, bounds of both words; sign `s`. -/
def cls (cp : List ℕ) (As : List ℕ) : ℕ → List (List (List ℕ)) := List.rec (motive := fun _ => ℕ → List (List (List ℕ)))
  (fun s => cond (Nat.beq s 0) [[topL cp, topL cp]] [])
  (fun k _ ih s => app (fm (fun r => tab (Nat.succ (get 0 cp k)) fun z => [st (get [] r 0) k z, st (get [] r 1) k (Nat.succ z)]) (ih s))
    (fm (fun r => tab (Nat.succ (get 0 cp k)) fun z => [st (get [] r 0) k z, st (get [] r 1) k z]) (ih (Nat.sub 1 s)))) As

section
attribute [local instance 10] Classical.propDecidable
variable {V : Type} [Fintype V]
/-- The numbers of the code. -/
structure CdOk (dg : V → ℕ → ℕ) (cp : List ℕ) (NT : T4) : Prop where
  le : ∀ v, ∀ k < 4, dg v k ≤ get 0 cp k
  N : ∀ t : ℕ → ℕ, (∀ k < 4, t k ≤ get 0 cp k + 1) → ((g4 NT (t 0) (t 1) (t 2) (t 3) : ℕ) : ℤ) = NN dg t
variable {dg : V → ℕ → ℕ} {cp : List ℕ} {NT : T4} (h : CdOk dg cp NT)
local notation "vf" => get (0 : ℕ)
def Bd (cp t : List ℕ) : Prop := ∀ k < 4, vf t k ≤ vf cp k + 1
theorem st_eq (t : List ℕ) (k z : ℕ) {j : ℕ} (hj : j < 4) : vf (st t k z) j = if j = k then z else vf t j := by
  unfold st; rw [get_tab 0 _ hj, cond_beq]
theorem top_eq {j : ℕ} (hj : j < 4) : vf (topL cp) j = vf cp j + 1 := get_tab 0 _ hj
theorem Bd_st {t : List ℕ} (ht : Bd cp t) {k z : ℕ} (hz : z ≤ vf cp k + 1) : Bd cp (st t k z) := fun j hj => by
  rw [st_eq t k z hj]; split_ifs with e
  · rw [e]; exact hz
  · exact ht j hj
theorem Bd_top : Bd cp (topL cp) := fun j hj => (top_eq hj).le
include h
theorem nlk_eq {t : List ℕ} (ht : Bd cp t) : (nlk NT t : ℤ) = NN dg (vf t) := h.N (vf t) ht
theorem nvP_eq {t : List ℕ} (ht : Bd cp t) {p : ℕ} (hp : p < 5) : (nvP NT cp t p : ℤ) = nv dg (vf cp) (vf t) p := by
  unfold nvP nv
  rw [cond_ble, cond_ble, fL_eq]
  by_cases h3 : p ≤ 3
  · rw [if_pos h3]
    by_cases h4 : vf t p ≤ vf cp p
    · rw [if_pos h4, if_pos ⟨by omega, h4⟩]; rfl
    · rw [if_neg h4, if_neg fun h' => h4 h'.2]
      have e : ∀ k < 4, vf (cutL cp t p) k = cut (vf cp) (vf t) p k := fun k hk => by
        unfold cutL cut; rw [get_tab 0 _ hk, cond_ble]; rfl
      rw [nlk_eq h fun k hk => by rw [e k hk]; unfold cut; split_ifs; exacts [ht k hk, le_rfl]]
      exact NN_congr e
  · rw [if_neg h3, if_neg fun h' => absurd h'.1 (by omega), nlk_eq h ht]
    exact NN_congr fun k hk => by unfold cut; rw [if_pos (by omega)]
theorem phP_eq {d : ℕ} (hd : d < 4) {t : List ℕ} (ht : Bd cp t) (S : List ℕ) : (phP NT cp d S t : ℤ) = PH dg (vf cp) d (fun k => (vf S k : ℤ)) (vf t) := by
  obtain ⟨h1, h2, h3⟩ := lvs_eq d
  unfold phP PH
  rw [an_eq, zero_add, Ioc_ins hd, sum_insert (by simp), ← h2, List.sum_toFinset _ h1, List.map_cons, List.sum_cons]
  push_cast
  rw [Nat.mul_eq, Nat.cast_mul, nvP_eq h ht (by norm_num), List.map_map]
  congr 2
  exact List.map_congr_left fun k hk => by simp only [Function.comp, Nat.mul_eq]; rw [Nat.cast_mul, nvP_eq h ht (h3 k hk)]
theorem ccP_eq {d : ℕ} (hd : d < 5) {t : List ℕ} (ht : Bd cp t) (S : List ℕ) : (ccP NT cp d S t : ℤ) = CC dg (vf cp) d (fun k => (vf S k : ℤ)) (vf t) := by
  unfold ccP CC
  rw [an_eq, zero_add, sumR]
  push_cast
  exact sum_congr rfl fun k hk => by rw [Nat.mul_eq, Nat.cast_mul, nvP_eq h ht (by have := mem_range.mp hk; omega)]

/-- One level of the difference. -/
theorem dif_eq {lo hi : ℕ} (hl : lo ≤ hi) (f : ℕ → ℕ) (P : V → Prop) (g : V → ℕ) (hf : ∀ i ≤ hi, (f i : ℤ) = ∑ v, ind (P v ∧ g v < i)) :
    (dif lo hi f : ℤ) = ∑ v, ind (P v ∧ lo ≤ g v ∧ g v < hi) := by
  unfold dif
  rw [cond_beq]
  split_ifs with h0
  · subst h0; rw [hf hi le_rfl]; exact sum_congr rfl fun v _ => ind_iff (by simp)
  · have e : ∑ v, ind (P v ∧ g v < hi) = ∑ v, ind (P v ∧ g v < lo) + ∑ v, ind (P v ∧ lo ≤ g v ∧ g v < hi) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun v _ => ?_
      by_cases hP : P v
      · by_cases h1 : g v < lo
        · rw [ind_t ⟨hP, by omega⟩, ind_t ⟨hP, h1⟩, ind_f fun h' => absurd h'.2.1 (by omega)]; rfl
        · by_cases h2 : g v < hi
          · rw [ind_t ⟨hP, h2⟩, ind_f fun h' => h1 h'.2, ind_t ⟨hP, by omega, h2⟩]; rfl
          · rw [ind_f fun h' => h2 h'.2, ind_f fun h' => h1 h'.2, ind_f fun h' => h2 h'.2.2]; rfl
      · rw [ind_f fun h' => hP h'.1, ind_f fun h' => hP h'.1, ind_f fun h' => hP h'.1]; rfl
    have a := hf hi le_rfl
    have b := hf lo hl
    have p : 0 ≤ ∑ v, ind (P v ∧ lo ≤ g v ∧ g v < hi) := sum_nonneg fun v _ => ind_nonneg _
    rw [Nat.sub_eq]; omega
theorem cntP_eq {lo hi : List ℕ} (hb : Bd cp hi) (hl : ∀ k < 4, vf lo k ≤ vf hi k) : (cntP NT lo hi : ℤ) = ∑ v, ind (∀ k < 4, vf lo k ≤ dg v k ∧ dg v k < vf hi k) := by
  unfold cntP
  have q : ∀ v i, (lo.length = lo.length ∧ (vf lo 0 ≤ dg v 0 ∧ dg v 0 < i)) ↔ (vf lo 0 ≤ dg v 0 ∧ dg v 0 < i) := fun v i => by simp
  rw [dif_eq h (hl 0 (by norm_num)) _ (fun v => (vf lo 1 ≤ dg v 1 ∧ dg v 1 < vf hi 1) ∧ (vf lo 2 ≤ dg v 2 ∧ dg v 2 < vf hi 2) ∧ (vf lo 3 ≤ dg v 3 ∧ dg v 3 < vf hi 3)) (fun v => dg v 0) ?_]
  · refine sum_congr rfl fun v _ => ind_iff ⟨fun H k hk => ?_, fun H => ⟨⟨H 1 (by norm_num), H 2 (by norm_num), H 3 (by norm_num)⟩, H 0 (by norm_num)⟩⟩
    have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl
    exacts [H.2, H.1.1, H.1.2.1, H.1.2.2]
  intro i hi'
  rw [dif_eq h (hl 1 (by norm_num)) _ (fun v => dg v 0 < i ∧ (vf lo 2 ≤ dg v 2 ∧ dg v 2 < vf hi 2) ∧ (vf lo 3 ≤ dg v 3 ∧ dg v 3 < vf hi 3)) (fun v => dg v 1) ?_]
  · exact sum_congr rfl fun v _ => ind_iff (by tauto)
  intro j hj
  rw [dif_eq h (hl 2 (by norm_num)) _ (fun v => dg v 0 < i ∧ dg v 1 < j ∧ (vf lo 3 ≤ dg v 3 ∧ dg v 3 < vf hi 3)) (fun v => dg v 2) ?_]
  · exact sum_congr rfl fun v _ => ind_iff (by tauto)
  intro k hk
  rw [dif_eq h (hl 3 (by norm_num)) _ (fun v => dg v 0 < i ∧ dg v 1 < j ∧ dg v 2 < k) (fun v => dg v 3) ?_]
  · exact sum_congr rfl fun v _ => ind_iff (by tauto)
  intro l hl'
  have b0 := hb 0 (by norm_num); have b1 := hb 1 (by norm_num); have b2 := hb 2 (by norm_num); have b3 := hb 3 (by norm_num)
  have e := h.N (fun m => if m = 0 then i else if m = 1 then j else if m = 2 then k else l) fun m hm => by
    have : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> simp <;> omega
  refine Eq.trans (by unfold NN at e; simpa using e) (sum_congr rfl fun v _ => ind_iff ⟨fun H => ?_, fun H m hm => ?_⟩)
  · have h0 := H 0 (by norm_num); have h1 := H 1 (by norm_num); have h2 := H 2 (by norm_num); have h3 := H 3 (by norm_num)
    simp at h0 h1 h2 h3; exact ⟨⟨h0, h1, h2⟩, h3⟩
  · have : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl
    exacts [H.1.1, H.1.2.1, H.1.2.2, H.2]
omit h

/-- Thresholds `t`, replaced by the digits `z` at the levels `K`. -/
def ovr (t : ℕ → ℕ) (K : List ℕ) (z : ℕ → ℕ) (k : ℕ) : ℕ := if k ∈ K then z k else t k
/-- `f` only reads the first four thresholds. -/
def Rd {β : Type} (f : (ℕ → ℕ) → β) : Prop := ∀ t t', (∀ k < 4, t k = t' k) → f t = f t'

theorem zr4 : ∀ k < 4, vf [0, 0, 0, 0] k = 0 := fun k hk => by
  have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl <;> rfl
theorem flat_sum {α β M : Type} [AddCommMonoid M] (l : List α) (g : α → List β) (f : β → M) : ((l.flatMap g).map f).sum = (l.map fun r => ((g r).map f).sum).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_cons, List.sum_cons]
theorem bxs_cons (b : List (List ℕ)) (k : ℕ) (K : List ℕ) : bxs cp b (k :: K) = (bxs cp b K).flatMap fun r =>
    (List.range (get 0 cp k + 1)).map fun z => [st (get [] r 0) k z, st (get [] r 1) k z, st (get [] r 2) k (Nat.succ z)] :=
  (fm_eq _ _).trans (congrArg (fun f => (bxs cp b K).flatMap f) (funext fun r => mp_eq _ _))
theorem bxs_inv {t u : List ℕ} (ht : Bd cp t) (hu : Bd cp u) (K : List ℕ) (hK : ∀ k ∈ K, k < 4) (hd : K.Nodup) (hf : ∀ k ∈ K, vf u k = vf cp k + 1) : ∀ r ∈ bxs cp [t, [0, 0, 0, 0], u] K,
    Bd cp (get [] r 0) ∧ Bd cp (get [] r 2) ∧ (∀ k < 4, vf (get [] r 1) k ≤ vf (get [] r 2) k) ∧ ∀ k < 4, k ∉ K → vf (get [] r 1) k = 0 ∧ vf (get [] r 2) k = vf u k := by
  induction K with
  | nil =>
    intro r hr
    rw [show r = [t, [0, 0, 0, 0], u] from List.mem_singleton.mp hr]
    have z := zr4
    exact ⟨ht, hu, fun k hk => by change vf [0, 0, 0, 0] k ≤ _; rw [z k hk]; exact Nat.zero_le _, fun k hk _ => ⟨z k hk, rfl⟩⟩
  | cons k K ih =>
    intro r hr
    rw [bxs_cons, List.mem_flatMap] at hr
    obtain ⟨r', hr', h1⟩ := hr
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp h1
    have hz := List.mem_range.mp hz
    obtain ⟨i1, i2, i3, i4⟩ := ih (fun k hk => hK k (List.mem_cons_of_mem _ hk)) (List.nodup_cons.mp hd).2 (fun k hk => hf k (List.mem_cons_of_mem _ hk)) r' hr'
    refine ⟨Bd_st i1 (by omega), Bd_st i2 (by omega), fun j hj => ?_, fun j hj hn => ?_⟩
    · change vf (st _ _ _) j ≤ vf (st _ _ _) j
      rw [st_eq _ _ _ hj, st_eq _ _ _ hj]; split_ifs
      · exact Nat.le_succ z
      · exact i3 j hj
    · have hn : j ≠ k ∧ j ∉ K := by simpa using hn
      change vf (st _ _ _) j = 0 ∧ vf (st _ _ _) j = _
      rw [st_eq _ _ _ hj, st_eq _ _ _ hj, if_neg hn.1, if_neg hn.1]
      exact i4 j hj hn.2

include h
/-- **Sum over all digits at the levels `K`.** -/
theorem bxs_sum {t u : List ℕ} (ht : Bd cp t) (hu : Bd cp u) (K : List ℕ) (hK : ∀ k ∈ K, k < 4) (hd : K.Nodup) (hf : ∀ k ∈ K, vf u k = vf cp k + 1) (f : (ℕ → ℕ) → V → ℤ) (rf : ∀ v, Rd fun t => f t v) :
    ((bxs cp [t, [0, 0, 0, 0], u] K).map fun r => ∑ v, ind (∀ k < 4, vf (get [] r 1) k ≤ dg v k ∧ dg v k < vf (get [] r 2) k) * f (vf (get [] r 0)) v).sum =
      ∑ v, ind (∀ k < 4, dg v k < vf u k) * f (ovr (vf t) K (dg v)) v := by
  induction K generalizing f with
  | nil =>
    change List.sum [_] = _
    rw [List.sum_singleton]
    refine sum_congr rfl fun v _ => ?_
    congr 1
    · refine ind_iff (forall₂_congr fun k hk => ?_)
      change vf [0, 0, 0, 0] k ≤ _ ∧ _ < vf u k ↔ _
      rw [zr4 k hk]; simp
  | cons k K ih =>
    have hK' : ∀ k ∈ K, k < 4 := fun k hk => hK k (List.mem_cons_of_mem _ hk)
    have hf' : ∀ k ∈ K, vf u k = vf cp k + 1 := fun k hk => hf k (List.mem_cons_of_mem _ hk)
    have hd' := List.nodup_cons.mp hd
    have k4 := hK k List.mem_cons_self
    have := ih hK' hd'.2 hf' (fun t v => f (fun j => if j = k then dg v k else t j) v) fun v t t' e => rf v _ _ fun j hj => by beta_reduce; rw [e j hj]
    refine Eq.trans ?_ (this.trans ?_)
    · rw [bxs_cons, flat_sum]
      refine congrArg List.sum (List.map_congr_left fun r hr => ?_)
      obtain ⟨i1, i2, i3, i4⟩ := bxs_inv ht hu K hK' hd'.2 hf' r hr
      obtain ⟨j1, j2⟩ := i4 k k4 hd'.1
      rw [List.map_map, sumR]
      simp only [Function.comp]
      rw [sum_comm]
      refine sum_congr rfl fun v _ => ?_
      have hv := h.le v k k4
      rw [sum_eq_single (dg v k)]
      · congr 1
        · refine ind_iff (forall₂_congr fun j hj => ?_)
          change vf (st _ _ _) j ≤ _ ∧ _ < vf (st _ _ _) j ↔ _
          rw [st_eq _ _ _ hj, st_eq _ _ _ hj]
          by_cases e : j = k
          · subst e; rw [if_pos rfl, if_pos rfl, j1, j2, hf j List.mem_cons_self]; omega
          · rw [if_neg e, if_neg e]
        · exact rf v _ _ fun j hj => st_eq _ _ _ hj
      · intro z hz hne
        rw [ind_f, zero_mul]
        intro H
        have := H k k4
        change vf (st _ _ _) k ≤ _ ∧ _ < vf (st _ _ _) k at this
        rw [st_eq _ _ _ k4, st_eq _ _ _ k4, if_pos rfl, if_pos rfl] at this
        omega
      · intro hn; exact absurd (mem_range.mpr (by omega)) hn
    · refine sum_congr rfl fun v _ => ?_
      congr 1
      refine rf v _ _ fun j hj => ?_
      unfold ovr
      by_cases e : j = k
      · subst e; simp
      · simp [e]
end
end P512G
/-! # Kernel programs: own signatures, values -/
namespace P512G
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxRecDepth 100000
open Finset Polynomial
/-- Accumulate lists over the cells with at least one word. -/
def cS (A : ℕ) (NT : T4) (f : List ℕ → List ℕ → List ℕ) (l : List (List (List ℕ))) : List ℕ → List ℕ := List.rec (motive := fun _ => List ℕ → List ℕ) (fun acc => acc)
  (fun r _ ih acc => fL (get [] r 1) fun u => cond (Nat.beq (nlk NT u) 0) (ih acc)
    (fL (get [] r 0) fun t => fL (f t u) fun v => fL (tab A fun a => Nat.add (get 0 acc a) (get 0 v a)) ih)) l
def cD (A : ℕ) (NT : T4) (cp As : List ℕ) (f : List ℕ → List ℕ → List ℕ) : List ℕ := sbL A (cS A NT f (cls cp As 0) z12) (cS A NT f (cls cp As 1) z12)
/-- Both sides open. -/
def oA (A : ℕ) (NT : T4) (cp As K L : List ℕ) (Φ Ψ : List ℕ → ℕ) : List ℕ := cD A NT cp As fun t u => fL (xL A NT cp Φ K t u) fun x => fL (xL A NT cp Ψ L t u) fun y => bcP A x y

section
attribute [local instance 10] Classical.propDecidable
variable {V : Type} [Fintype V] {dg : V → ℕ → ℕ} {cp : List ℕ} {NT : T4} (h : CdOk dg cp NT)
local notation "vf" => get (0 : ℕ)
theorem map_sub_sum {α : Type} (l : List α) (f g : α → ℤ) : (l.map f).sum - (l.map g).sum = (l.map fun a => f a - g a).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, List.sum_cons]; rw [← ih]; ring
theorem z12_eq (a : ℕ) : vf z12 a = 0 := by
  rw [get_eq]; unfold z12
  rcases Nat.lt_or_ge a 12 with h | h
  · interval_cases a <;> rfl
  · exact List.getD_eq_default _ _ (by simpa using h)

theorem xG_eq {α : Type} {A : ℕ} (N Φ : α → ℕ) (l : List α) (acc : List ℕ) (a : ℕ) (ha : a < A) : vf (xG A N Φ l acc) a = vf acc a + (l.map fun r => N r * Φ r ^ a).sum := by
  induction l generalizing acc with
  | nil => simp [xG]
  | cons r l ih =>
    have e : xG A N Φ (r :: l) acc = if N r = 0 then xG A N Φ l acc else xG A N Φ l (tab A fun a => Nat.add (get 0 acc a) (Nat.mul (N r) (Nat.pow (Φ r) a))) :=
      (fN_eq _ _).trans ((cond_beq _ _ _ _).trans (if_congr Iff.rfl rfl ((fN_eq _ _).trans (fL_eq _ _))))
    rw [e, List.map_cons, List.sum_cons]
    split_ifs with h0
    · rw [ih, h0]; simp
    · rw [ih, get_tab 0 _ ha]; simp only [Nat.add_eq, Nat.mul_eq, Nat.pow_eq]; ring
theorem PH_rd (c : ℕ → ℕ) (d : ℕ) (S : ℕ → ℤ) : Rd (PH dg c d S) := fun t t' e => sum_congr rfl fun k _ => by rw [nv_congr e]
theorem CC_rd (c : ℕ → ℕ) (d : ℕ) (S : ℕ → ℤ) : Rd (CC dg c d S) := fun t t' e => sum_congr rfl fun k _ => by rw [nv_congr e]
/-- `Φ` computes `F`. -/
def Cm (cp : List ℕ) (Φ : List ℕ → ℕ) (F : (ℕ → ℕ) → ℤ) : Prop := Rd F ∧ ∀ t, Bd cp t → (Φ t : ℤ) = F (vf t)
include h
theorem xL_eq {A : ℕ} {Φ : List ℕ → ℕ} {F : (ℕ → ℕ) → ℤ} (hF : Cm cp Φ F) {K : List ℕ} (hK : ∀ k ∈ K, k < 4) (nK : K.Nodup) {t u : List ℕ} (ht : Bd cp t) (hu : Bd cp u)
    (uf : ∀ k ∈ K, vf u k = vf cp k + 1) : Hd A (xL A NT cp Φ K t u) fun a => ∑ v, ind (∀ k < 4, dg v k < vf u k) * F (ovr (vf t) K (dg v)) ^ a := fun a ha => by
  have iv := bxs_inv (cp := cp) ht hu K hK nK uf
  unfold xL
  rw [xG_eq _ _ _ _ a ha, z12_eq, zero_add, Nat.cast_list_sum, List.map_map]
  refine Eq.trans (congrArg List.sum (List.map_congr_left fun r hr => ?_)) (bxs_sum h ht hu K hK nK uf (fun t _ => F t ^ a) fun v t t' e => by beta_reduce; rw [hF.1 t t' e])
  simp only [Function.comp, fL_eq]
  push_cast
  rw [cntP_eq h (iv r hr).2.1 (iv r hr).2.2.1, hF.2 _ (iv r hr).1, sum_mul]
omit h

theorem cls_cons (k : ℕ) (As : List ℕ) (s : ℕ) : cls cp (k :: As) s =
    ((cls cp As s).flatMap fun r => (List.range (get 0 cp k + 1)).map fun z => [st (get [] r 0) k z, st (get [] r 1) k (Nat.succ z)]) ++
    (cls cp As (1 - s)).flatMap fun r => (List.range (get 0 cp k + 1)).map fun z => [st (get [] r 0) k z, st (get [] r 1) k z] :=
  (app_eq _ _).trans (congrArg₂ (· ++ ·) ((fm_eq _ _).trans (congrArg (fun f => (cls cp As s).flatMap f) (funext fun r => mp_eq _ _)))
    ((fm_eq _ _).trans (congrArg (fun f => (cls cp As (1 - s)).flatMap f) (funext fun r => mp_eq _ _))))
theorem cls_inv (As : List ℕ) (s : ℕ) : ∀ r ∈ cls cp As s, Bd cp (get [] r 0) ∧ Bd cp (get [] r 1) ∧ ∀ k < 4, k ∉ As → vf (get [] r 0) k = vf cp k + 1 ∧ vf (get [] r 1) k = vf cp k + 1 := by
  induction As generalizing s with
  | nil =>
    intro r hr
    have e : cls cp [] s = if s = 0 then [[topL cp, topL cp]] else [] := cond_beq _ _ _ _
    rw [e] at hr
    split_ifs at hr
    · rw [List.mem_singleton.mp hr]; exact ⟨Bd_top, Bd_top, fun k hk _ => ⟨top_eq hk, top_eq hk⟩⟩
    · simp at hr
  | cons j As ih =>
    intro r hr
    rw [cls_cons, List.mem_append] at hr
    have key : ∀ s' δ, δ ≤ 1 → (r ∈ (cls cp As s').flatMap fun r => (List.range (get 0 cp j + 1)).map fun z => [st (get [] r 0) j z, st (get [] r 1) j (z + δ)]) →
        Bd cp (get [] r 0) ∧ Bd cp (get [] r 1) ∧ ∀ k < 4, k ∉ j :: As → vf (get [] r 0) k = vf cp k + 1 ∧ vf (get [] r 1) k = vf cp k + 1 := fun s' δ hδ hr => by
      obtain ⟨r', hr', h1⟩ := List.mem_flatMap.mp hr
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp h1
      have hz := List.mem_range.mp hz
      obtain ⟨i1, i2, i3⟩ := ih s' r' hr'
      refine ⟨Bd_st i1 (by omega), Bd_st i2 (by omega), fun k hk hn => ?_⟩
      have hn : k ≠ j ∧ k ∉ As := by simpa using hn
      change vf (st _ _ _) k = _ ∧ vf (st _ _ _) k = _
      rw [st_eq _ _ _ hk, st_eq _ _ _ hk, if_neg hn.1, if_neg hn.1]
      exact i3 k hk hn.2
    rcases hr with hr | hr
    · exact key s 1 le_rfl hr
    · exact key (1 - s) 0 (by norm_num) hr

/-- **Cells of the shared levels.** -/
theorem cls_sum (As : List ℕ) (hA : ∀ k ∈ As, k < 4) (nA : As.Nodup) (z : ℕ → ℕ) (hz : ∀ k < 4, z k ≤ vf cp k) (G : (ℕ → ℕ) → ℤ) (rG : Rd G) :
    ((cls cp As 0).map fun r => ind (∀ k < 4, z k < vf (get [] r 1) k) * G (vf (get [] r 0))).sum -
      ((cls cp As 1).map fun r => ind (∀ k < 4, z k < vf (get [] r 1) k) * G (vf (get [] r 0))).sum = G (thr (vf cp) As.toFinset z) := by
  induction As generalizing G with
  | nil =>
    have e0 : cls cp [] 0 = [[topL cp, topL cp]] := rfl
    have e1 : cls cp [] 1 = [] := rfl
    rw [e0, e1, List.map_nil, List.sum_nil, sub_zero, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [ind_t fun k hk => ?_, one_mul]
    · exact rG _ _ fun k hk => by rw [thr, if_neg (by simp)]; exact top_eq hk
    · change _ < vf (topL cp) k; rw [top_eq hk]; have := hz k hk; omega
  | cons j As ih =>
    have nA := List.nodup_cons.mp nA
    have j4 := hA j List.mem_cons_self
    have := ih (fun k hk => hA k (List.mem_cons_of_mem _ hk)) nA.2 (fun t => G fun k => if k = j then z j else t k) fun t t' e => rG _ _ fun k hk => by beta_reduce; rw [e k hk]
    refine Eq.trans ?_ (this.trans ?_)
    · rw [cls_cons, cls_cons, List.map_append, List.map_append, List.sum_append, List.sum_append, flat_sum, flat_sum, flat_sum, flat_sum]
      have one : ∀ s, ((cls cp As s).map fun r => (((List.range (get 0 cp j + 1)).map fun x => [st (get [] r 0) j x, st (get [] r 1) j (Nat.succ x)]).map fun r =>
          ind (∀ k < 4, z k < vf (get [] r 1) k) * G (vf (get [] r 0))).sum).sum - ((cls cp As s).map fun r => (((List.range (get 0 cp j + 1)).map fun x =>
          [st (get [] r 0) j x, st (get [] r 1) j x]).map fun r => ind (∀ k < 4, z k < vf (get [] r 1) k) * G (vf (get [] r 0))).sum).sum =
          ((cls cp As s).map fun r => ind (∀ k < 4, z k < vf (get [] r 1) k) * G fun k => if k = j then z j else vf (get [] r 0) k).sum := fun s => by
        rw [map_sub_sum]
        refine congrArg List.sum (List.map_congr_left fun r hr => ?_)
        obtain ⟨i1, i2, i3⟩ := cls_inv As s r hr
        have i4 := (i3 j j4 nA.1).2
        rw [List.map_map, List.map_map, sumR, sumR, ← sum_sub_distrib]
        have hzj := hz j j4
        have q : ∀ x y, (∀ k < 4, z k < vf (get [] [st (get [] r 0) j x, st (get [] r 1) j y] 1) k) ↔ (∀ k < 4, k ≠ j → z k < vf (get [] r 1) k) ∧ z j < y := fun x y => by
          change (∀ k < 4, z k < vf (st (get [] r 1) j y) k) ↔ _
          refine ⟨fun H => ⟨fun k hk hn => ?_, ?_⟩, fun H k hk => ?_⟩
          · have := H k hk; rwa [st_eq _ _ _ hk, if_neg hn] at this
          · have := H j j4; rwa [st_eq _ _ _ j4, if_pos rfl] at this
          · rw [st_eq _ _ _ hk]; split_ifs with hn
            · rw [hn]; exact H.2
            · exact H.1 k hk hn
        have q0 : (∀ k < 4, z k < vf (get [] r 1) k) ↔ (∀ k < 4, k ≠ j → z k < vf (get [] r 1) k) :=
          ⟨fun H k hk _ => H k hk, fun H k hk => by by_cases hn : k = j; · rw [hn, i4]; omega
                                                    · exact H k hk hn⟩
        simp only [Function.comp, ind_iff (q _ _), ind_iff q0, ind_and]
        rw [sum_eq_single (z j)]
        · rw [ind_t (Nat.lt_succ_self (z j)), ind_f (lt_irrefl (z j)), mul_one, mul_zero, zero_mul, sub_zero]
          congr 1
          exact rG _ _ fun k hk => st_eq _ _ _ hk
        · intro x _ hx
          rw [ind_iff (show z j < Nat.succ x ↔ z j < x by omega)]
          exact sub_self _
        · intro hn; exact absurd (mem_range.mpr (by omega)) hn
      have a0 := one 0
      have a1 := one 1
      rw [← a0, ← a1]
      ring
    · refine rG _ _ fun k hk => ?_
      unfold thr
      by_cases e : k = j
      · subst e; simp
      · simp [e]

/-! ### Both words together -/
theorem grd_cons (k : ℕ) (As : List ℕ) : grd cp (k :: As) = (grd cp As).flatMap fun t => (List.range (get 0 cp k + 1)).map fun z => st t k z :=
  (fm_eq _ _).trans (congrArg (fun f => (grd cp As).flatMap f) (funext fun r => mp_eq _ _))
theorem grd_inv (As : List ℕ) : ∀ t ∈ grd cp As, Bd cp t ∧ ∀ k < 4, k ∉ As → vf t k = vf cp k + 1 := by
  induction As with
  | nil => intro t ht; rw [List.mem_singleton.mp ht]; exact ⟨Bd_top, fun k hk _ => top_eq hk⟩
  | cons j As ih =>
    intro t ht
    rw [grd_cons] at ht
    obtain ⟨t', ht', h1⟩ := List.mem_flatMap.mp ht
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp h1
    have hz := List.mem_range.mp hz
    obtain ⟨i1, i2⟩ := ih t' ht'
    refine ⟨Bd_st i1 (by omega), fun k hk hn => ?_⟩
    have hn : k ≠ j ∧ k ∉ As := by simpa using hn
    rw [st_eq _ _ _ hk, if_neg hn.1]; exact i2 k hk hn.2
theorem grd_sum (As : List ℕ) (hA : ∀ k ∈ As, k < 4) (nA : As.Nodup) (z : ℕ → ℕ) (hz : ∀ k < 4, z k ≤ vf cp k) (G : (ℕ → ℕ) → ℤ) (rG : Rd G) :
    ((grd cp As).map fun t => ind (∀ k ∈ As, z k = vf t k) * G (vf t)).sum = G (thr (vf cp) As.toFinset z) := by
  induction As generalizing G with
  | nil =>
    change List.sum [_] = _
    rw [List.sum_singleton]
    beta_reduce
    rw [ind_t (by simp), one_mul]
    exact rG _ _ fun k hk => by rw [thr, if_neg (by simp)]; exact top_eq hk
  | cons j As ih =>
    have nA := List.nodup_cons.mp nA
    have j4 := hA j List.mem_cons_self
    have hA' : ∀ k ∈ As, k < 4 := fun k hk => hA k (List.mem_cons_of_mem _ hk)
    have := ih hA' nA.2 (fun t => G fun k => if k = j then z j else t k) fun t t' e => rG _ _ fun k hk => by rw [e k hk]
    refine Eq.trans ?_ (this.trans ?_)
    · rw [grd_cons, flat_sum]
      refine congrArg List.sum (List.map_congr_left fun t _ => ?_)
      have hzj := hz j j4
      have q : ∀ x, (∀ k ∈ j :: As, z k = vf (st t j x) k) ↔ (∀ k ∈ As, z k = vf t k) ∧ z j = x := fun x => by
        refine ⟨fun H => ⟨fun k hk => ?_, ?_⟩, fun H k hk => ?_⟩
        · have := H k (List.mem_cons_of_mem _ hk); rwa [st_eq _ _ _ (hA' k hk), if_neg fun e : k = j => nA.1 (e ▸ hk)] at this
        · have := H j List.mem_cons_self; rwa [st_eq _ _ _ j4, if_pos rfl] at this
        · rw [st_eq _ _ _ (hA k hk)]
          split_ifs with e
          · rw [e]; exact H.2
          · exact H.1 k ((List.mem_cons.mp hk).resolve_left e)
      rw [List.map_map, sumR]
      simp only [Function.comp, ind_iff (q _), ind_and]
      rw [sum_eq_single (z j)]
      · rw [ind_t rfl, mul_one]
        congr 1
        exact rG _ _ fun k hk => st_eq _ _ _ hk
      · intro x _ hx; rw [ind_f (p := z j = x) fun e => hx e.symm, mul_zero, zero_mul]
      · intro hn; exact absurd (mem_range.mpr (by omega)) hn
    · refine rG _ _ fun k hk => ?_
      unfold thr
      by_cases e : k = j
      · subst e; simp
      · simp [e]
theorem crn_cons (t : List ℕ) (k : ℕ) (As : List ℕ) (s : ℕ) : crn cp t (k :: As) s = (crn cp t As s).map (fun u => st u k (get 0 t k + 1)) ++ (crn cp t As (1 - s)).map fun u => st u k (get 0 t k) :=
  (app_eq _ _).trans (congrArg₂ (· ++ ·) (mp_eq _ _) (mp_eq _ _))
theorem crn_inv {t : List ℕ} (As : List ℕ) (hA : ∀ k ∈ As, k < 4 ∧ vf t k ≤ vf cp k) (s : ℕ) : ∀ u ∈ crn cp t As s, Bd cp u ∧ ∀ k < 4, k ∉ As → vf u k = vf cp k + 1 := by
  induction As generalizing s with
  | nil =>
    intro u hu
    rw [show crn cp t [] s = if s = 0 then [topL cp] else [] from cond_beq _ _ _ _] at hu
    split_ifs at hu
    · rw [List.mem_singleton.mp hu]; exact ⟨Bd_top, fun k hk _ => top_eq hk⟩
    · simp at hu
  | cons j As ih =>
    have ih := ih fun k hk => hA k (List.mem_cons_of_mem _ hk)
    have hj := (hA j List.mem_cons_self).2
    intro u hu
    have key : ∀ s x, x ≤ vf cp j + 1 → ∀ u' ∈ crn cp t As s, Bd cp (st u' j x) ∧ ∀ k < 4, k ∉ j :: As → vf (st u' j x) k = vf cp k + 1 := fun s x hx u' hu' => by
      obtain ⟨i1, i2⟩ := ih s u' hu'
      refine ⟨Bd_st i1 hx, fun k hk hn => ?_⟩
      have hn : k ≠ j ∧ k ∉ As := by simpa using hn
      rw [st_eq _ _ _ hk, if_neg hn.1]; exact i2 k hk hn.2
    rw [crn_cons, List.mem_append] at hu
    rcases hu with hu | hu
    · obtain ⟨u', hu', rfl⟩ := List.mem_map.mp hu; exact key _ _ (by omega) u' hu'
    · obtain ⟨u', hu', rfl⟩ := List.mem_map.mp hu; exact key _ _ (by omega) u' hu'
theorem crn_sum {t : List ℕ} (As : List ℕ) (hA : ∀ k ∈ As, k < 4 ∧ vf t k ≤ vf cp k) (nA : As.Nodup) (z : ℕ → ℕ) (hz : ∀ k < 4, z k ≤ vf cp k) :
    ((crn cp t As 0).map fun u => ind (∀ k < 4, z k < vf u k)).sum - ((crn cp t As 1).map fun u => ind (∀ k < 4, z k < vf u k)).sum = ind (∀ k ∈ As, z k = vf t k) := by
  induction As with
  | nil =>
    rw [show crn cp t [] 0 = [topL cp] from rfl, show crn cp t [] 1 = [] from rfl]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, sub_zero]
    rw [ind_t, ind_t (by simp)]
    intro k hk; rw [top_eq hk]; have := hz k hk; omega
  | cons j As ih =>
    have nA := List.nodup_cons.mp nA
    obtain ⟨j4, hj⟩ := hA j List.mem_cons_self
    have hA' := fun k hk => hA k (List.mem_cons_of_mem j hk)
    have ih := ih hA' nA.2
    have q : ∀ s x, ((crn cp t As s).map ((fun u => ind (∀ k < 4, z k < vf u k)) ∘ fun u => st u j x)).sum = ind (z j < x) * ((crn cp t As s).map fun u => ind (∀ k < 4, z k < vf u k)).sum := fun s x => by
      rw [← List.sum_map_mul_left]
      refine congrArg List.sum (List.map_congr_left fun u hu => ?_)
      have i := (crn_inv As hA' s u hu).2 j j4 nA.1
      have hzj := hz j j4
      simp only [Function.comp]
      rw [← ind_and]
      refine ind_iff ⟨fun H => ⟨?_, fun k hk => ?_⟩, fun H k hk => ?_⟩
      · have := H j j4; rwa [st_eq _ _ _ j4, if_pos rfl] at this
      · by_cases e : k = j
        · rw [e, i]; omega
        · have := H k hk; rwa [st_eq _ _ _ hk, if_neg e] at this
      · rw [st_eq _ _ _ hk]; split_ifs with e
        · rw [e]; exact H.1
        · exact H.2 k hk
    rw [crn_cons, crn_cons, List.map_append, List.map_append, List.sum_append, List.sum_append, List.map_map, List.map_map, List.map_map, List.map_map, q, q, q, q]
    have a : ind (∀ k ∈ j :: As, z k = vf t k) = ind (z j = vf t j) * ind (∀ k ∈ As, z k = vf t k) := by rw [← ind_and]; exact ind_iff (by simp)
    have b : ind (z j < get 0 t j + 1) = ind (z j < get 0 t j) + ind (z j = get 0 t j) := by
      rcases lt_trichotomy (z j) (get 0 t j) with h | h | h
      · rw [ind_t (by omega), ind_t h, ind_f (by omega)]; rfl
      · rw [ind_t (by omega), ind_f (by omega), ind_t h]; rfl
      · rw [ind_f (by omega), ind_f (by omega), ind_f (by omega)]; rfl
    rw [a, ← ih, b, show 1 - 0 = 1 from rfl, show 1 - 1 = 0 from rfl]
    ring
end
end P512G
/-! # Kernel programs: two target leaves, the whole sum -/
namespace P512G
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxRecDepth 100000
open Finset Polynomial
def lnL (l : List ℕ) : ℕ := List.rec (motive := fun _ => ℕ) 0 (fun _ _ ih => Nat.succ ih) l
def swL (W : List ℕ) (l : ℕ) : List ℕ := tab 5 fun k => sumW W l k
/-- One term: sign, own signatures, other signatures. -/
def kyE (s : ℕ) (o F : List ℕ) : List (List ℕ) := [[Nat.mod s 2], o, F]
/-- Weight of one own signature (`S`, `R`: leaf weights by common levels with 0 and with `e`): shared levels and side `R`; both sides, one of them open. -/
def f1 (NT : T4) (cp : List ℕ) (d : ℕ) (S R t : List ℕ) : ℕ := Nat.add (ccP NT cp d S t) (phP NT cp d R t)
def f2 (NT : T4) (cp : List ℕ) (d : ℕ) (S R Q t : List ℕ) : ℕ := Nat.add (ccP NT cp d S t) (Nat.add (phP NT cp d R t) (fL (cutL cp t d) fun u => phP NT cp d Q u))
def emp (l : List ℕ) : Bool := List.rec (motive := fun _ => Bool) true (fun _ _ _ => false) l
def o0 (A : ℕ) (NT : T4) (cp : List ℕ) (d : ℕ) (S R As K L : List ℕ) : List ℕ := cond (emp L) (oB A NT cp d As K (f2 NT cp d S S R))
  (cond (emp K) (oB A NT cp d As L (f2 NT cp d S R S)) (oA A NT cp As K L (f1 NT cp d S S) (phP NT cp d R)))
def kyA (A n : ℕ) (NT : T4) (cp W : List ℕ) (e d : ℕ) (S R As : List ℕ) : List (List (List ℕ)) :=
  app (fm (fun K => mp (fun L => kyE (Nat.add (lnL As) (Nat.add (lnL K) (lnL L))) (o0 A NT cp d S R As K L) (bcP n (bcP n (shL n W d As) (sdL n W d 0 K)) (sdL n W d e L))) (sbs (lvs d))) (sbs (lvs d)))
  (kyE (lnL As) (oB A NT cp d As [] (ccP NT cp d S)) (bcP n (bcP n (shL n W d As) (sxL n W d 0)) (sxL n W d e)) ::
  app (mp (fun K => kyE (Nat.succ (Nat.add (lnL As) (lnL K))) (oB A NT cp d As (d :: K) (f1 NT cp d S S)) (bcP n (bcP n (shL n W d As) (sdL n W d 0 K)) (sxL n W d e))) (sbs (lvs d)))
    (mp (fun K => kyE (Nat.succ (Nat.add (lnL As) (lnL K))) (oB A NT cp d As (d :: K) (f1 NT cp d S R)) (bcP n (bcP n (shL n W d As) (sxL n W d 0)) (sdL n W d e K))) (sbs (lvs d))))
/-- All terms for the leaves 0 and `e`, which part at level `d`. -/
def kyT (A n : ℕ) (NT : T4) (cp W : List ℕ) (e d : ℕ) : List (List (List ℕ)) := fL (swL W 0) fun S => fL (swL W e) fun R => fm (kyA A n NT cp W e d S R) (sbs (List.range d))
def tsg (K : List (List (List ℕ))) (a b s : ℕ) : ℕ := an (fun r => cond (Nat.beq (get 0 (get [] r 0) 0) s) (Nat.mul (get 0 (get [] r 1) a) (get 0 (get [] r 2) b)) 0) K 0
def tot (K : List (List (List ℕ))) (a b : ℕ) : ℕ := Nat.sub (tsg K a b 0) (tsg K a b 1)

theorem lnL_eq (l : List ℕ) : lnL l = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => exact congrArg Nat.succ ih
/-- Signed value of one term. -/
noncomputable def kv (a b : ℕ) (r : List (List ℕ)) : ℤ := (-1) ^ get 0 (get [] r 0) 0 * (get 0 (get [] r 1) a * get 0 (get [] r 2) b)
theorem tot_eq (K : List (List (List ℕ))) (hK : ∀ r ∈ K, get 0 (get [] r 0) 0 < 2) (a b : ℕ) (h0 : 0 ≤ (K.map (kv a b)).sum) : (tot K a b : ℤ) = (K.map (kv a b)).sum := by
  have e : ((tsg K a b 0 : ℕ) : ℤ) - (tsg K a b 1 : ℕ) = (K.map (kv a b)).sum := by
    unfold tsg
    rw [an_eq, an_eq, zero_add, zero_add, Nat.cast_list_sum, Nat.cast_list_sum, List.map_map, List.map_map, map_sub_sum]
    refine congrArg List.sum (List.map_congr_left fun r hr => ?_)
    have := hK r hr
    simp only [Function.comp, cond_beq, kv]
    have : get 0 (get [] r 0) 0 = 0 ∨ get 0 (get [] r 0) 0 = 1 := by omega
    rcases this with h | h <;> rw [h] <;> simp
  unfold tot; rw [Nat.sub_eq]; omega
theorem kv_E (a b s : ℕ) (o F : List ℕ) : kv a b (kyE s o F) = (-1) ^ s * (get 0 o a * get 0 F b) := by
  change (-1 : ℤ) ^ (s % 2) * _ = _
  rw [← neg_one_pow_eq_pow_mod_two]; rfl

section
attribute [local instance 10] Classical.propDecidable
variable {V : Type} [Fintype V] {dg : V → ℕ → ℕ} {cp : List ℕ} {NT : T4} (h : CdOk dg cp NT)
local notation "vf" => get (0 : ℕ)
/-- Both words below `u`. -/
noncomputable def bl (dg : V → ℕ → ℕ) (u : ℕ → ℕ) (v : V) : ℤ := ind (∀ k < 4, dg v k < u k)
include h
theorem cS_eq {A : ℕ} (f : List ℕ → List ℕ → List ℕ) (g : (ℕ → ℕ) → (ℕ → ℕ) → ℕ → ℤ) (l : List (List (List ℕ)))
    (hl : ∀ r ∈ l, Bd cp (get [] r 1) ∧ (NN dg (vf (get [] r 1)) = 0 → ∀ a, g (vf (get [] r 0)) (vf (get [] r 1)) a = 0) ∧
      Hd A (f (get [] r 0) (get [] r 1)) (g (vf (get [] r 0)) (vf (get [] r 1)))) (acc : List ℕ) (a : ℕ) (ha : a < A) :
    (vf (cS A NT f l acc) a : ℤ) = vf acc a + (l.map fun r => g (vf (get [] r 0)) (vf (get [] r 1)) a).sum := by
  induction l generalizing acc with
  | nil => simp [cS]
  | cons r l ih =>
    obtain ⟨i1, i2, i3⟩ := hl r List.mem_cons_self
    have ih := ih fun r hr => hl r (List.mem_cons_of_mem _ hr)
    have e : cS A NT f (r :: l) acc = if nlk NT (get [] r 1) = 0 then cS A NT f l acc else
        cS A NT f l (tab A fun a => Nat.add (get 0 acc a) (get 0 (f (get [] r 0) (get [] r 1)) a)) := by
      refine (fL_eq _ _).trans ((cond_beq _ _ _ _).trans (if_congr Iff.rfl rfl ?_))
      exact (fL_eq _ _).trans ((fL_eq _ _).trans (fL_eq _ _))
    rw [e, List.map_cons, List.sum_cons]
    split_ifs with h0
    · rw [ih, i2 (by rw [← nlk_eq h i1, h0]; rfl), zero_add]
    · rw [ih, get_tab 0 _ ha, ← i3 a ha, Nat.add_eq]; push_cast; ring

theorem cD_eq {A : ℕ} {As : List ℕ} (hA : ∀ k ∈ As, k < 4) (nA : As.Nodup) (f : List ℕ → List ℕ → List ℕ) (G : V → V → ℕ → (ℕ → ℕ) → ℤ) (rG : ∀ w y a, Rd (G w y a))
    (G0 : ∀ w y a t, 0 ≤ G w y a t) (hf : ∀ t u, Bd cp t → Bd cp u → (∀ k < 4, k ∉ As → vf t k = vf cp k + 1 ∧ vf u k = vf cp k + 1) →
      Hd A (f t u) fun a => ∑ w, ∑ y, bl dg (vf u) w * bl dg (vf u) y * G w y a (vf t)) :
    Hd A (cD A NT cp As f) fun a => ∑ w, ∑ y, G w y a (thr (vf cp) As.toFinset (mxd dg w y)) := fun a ha => by
  let g : (ℕ → ℕ) → (ℕ → ℕ) → ℕ → ℤ := fun t u a => ∑ w, ∑ y, bl dg u w * bl dg u y * G w y a t
  have hl : ∀ s, ∀ r ∈ cls cp As s, Bd cp (get [] r 1) ∧ (NN dg (vf (get [] r 1)) = 0 → ∀ a, g (vf (get [] r 0)) (vf (get [] r 1)) a = 0) ∧
      Hd A (f (get [] r 0) (get [] r 1)) (g (vf (get [] r 0)) (vf (get [] r 1))) := fun s r hr => by
    obtain ⟨i1, i2, i3⟩ := cls_inv As s r hr
    refine ⟨i2, fun h0 a => ?_, hf _ _ i1 i2 i3⟩
    have := (sum_eq_zero_iff_of_nonneg fun v _ => ind_nonneg _).mp h0
    exact sum_eq_zero fun w _ => sum_eq_zero fun y _ => by rw [bl, this w (mem_univ w)]; ring
  have e : ∀ s, (vf (cS A NT f (cls cp As s) z12) a : ℤ) = ((cls cp As s).map fun r => g (vf (get [] r 0)) (vf (get [] r 1)) a).sum := fun s => by
    rw [cS_eq h f g _ (hl s) _ a ha, z12_eq]; push_cast; ring
  have sw : ∀ s, ((cls cp As s).map fun r => g (vf (get [] r 0)) (vf (get [] r 1)) a).sum =
      ∑ w, ∑ y, ((cls cp As s).map fun r => ind (∀ k < 4, mxd dg w y k < vf (get [] r 1) k) * G w y a (vf (get [] r 0))).sum := fun s => by
    have lx : ∀ (l : List (List (List ℕ))) (F : List (List ℕ) → V → ℤ), (l.map fun r => ∑ w, F r w).sum = ∑ w, (l.map fun r => F r w).sum := fun l F => by
      induction l with
      | nil => simp
      | cons a l ih => simp only [List.map_cons, List.sum_cons]; rw [ih, sum_add_distrib]
    simp only [g]
    rw [lx]
    refine sum_congr rfl fun w _ => ?_
    rw [lx]
    refine sum_congr rfl fun y _ => congrArg List.sum (List.map_congr_left fun r _ => ?_)
    unfold bl mxd
    rw [← ind_and]
    congr 1
    exact ind_iff ⟨fun H k hk => max_lt (H.1 k hk) (H.2 k hk), fun H => ⟨fun k hk => (max_lt_iff.mp (H k hk)).1, fun k hk => (max_lt_iff.mp (H k hk)).2⟩⟩
  have m : ((vf (cS A NT f (cls cp As 0) z12) a : ℕ) : ℤ) - (vf (cS A NT f (cls cp As 1) z12) a : ℕ) = ∑ w, ∑ y, G w y a (thr (vf cp) As.toFinset (mxd dg w y)) := by
    rw [e, e, sw, sw, ← sum_sub_distrib]
    refine sum_congr rfl fun w _ => ?_
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun y _ => cls_sum As hA nA (mxd dg w y) (fun k hk => max_le (h.le w k hk) (h.le y k hk)) (G w y a) (rG w y a)
  have n0 : 0 ≤ ∑ w, ∑ y, G w y a (thr (vf cp) As.toFinset (mxd dg w y)) := sum_nonneg fun w _ => sum_nonneg fun y _ => G0 _ _ _ _
  unfold cD sbL
  rw [fL_eq, fL_eq, get_tab 0 _ ha, Nat.sub_eq]
  beta_reduce
  omega

omit h in
theorem PH_nonneg (c : ℕ → ℕ) (d : ℕ) {S : ℕ → ℤ} (hS : ∀ k, 0 ≤ S k) (t : ℕ → ℕ) : 0 ≤ PH dg c d S t := sum_nonneg fun k _ => mul_nonneg (nv_nonneg t k) (hS k)
omit h in
theorem CC_nonneg (c : ℕ → ℕ) (d : ℕ) {S : ℕ → ℤ} (hS : ∀ k, 0 ≤ S k) (t : ℕ → ℕ) : 0 ≤ CC dg c d S t := sum_nonneg fun k _ => mul_nonneg (nv_nonneg t k) (hS k)
omit h in
theorem tt_rd (c : ℕ → ℕ) (d : ℕ) (K : Finset ℕ) (z : ℕ → ℕ) {t t' : ℕ → ℕ} (e : ∀ k < 4, t k = t' k) : ∀ k < 4, tt c d t K z k = tt c d t' K z k := fun k hk => by unfold tt; rw [e k hk]


theorem sum_map_comm {α ι : Type} (S : Finset ι) (l : List α) (F : α → ι → ℤ) : (l.map fun r => ∑ w ∈ S, F r w).sum = ∑ w ∈ S, (l.map fun r => F r w).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons]; rw [ih, sum_add_distrib]
omit h in
theorem ovr_rd {t t' : ℕ → ℕ} (K : List ℕ) (z : ℕ → ℕ) (e : ∀ k < 4, t k = t' k) : ∀ k < 4, ovr t K z k = ovr t' K z k := fun k hk => by unfold ovr; rw [e k hk]

variable {A d : ℕ} {As K L : List ℕ}
/-- **Both words together.** -/
theorem oB_eq {Φ : List ℕ → ℕ} {F : (ℕ → ℕ) → ℤ} (hF : Cm cp Φ F) (As1 : ∀ k ∈ As, k < d) (hd : d ≤ 4) (As2 : As.Nodup) (hK : ∀ k ∈ K, d ≤ k ∧ k < 4) (nK : K.Nodup) :
    Hd A (oB A NT cp d As K Φ) fun a => ∑ w, ∑ y, F (ovr (thr (vf cp) As.toFinset (mxd dg w y)) K (dg w)) ^ a := fun a ha => by
  have hK' := fun k hk => (hK k hk).2
  have As4 : ∀ k ∈ As, k < 4 := fun k hk => by have := As1 k hk; omega
  have uf : ∀ k ∈ K, vf (topL cp) k = vf cp k + 1 := fun k hk => top_eq (hK' k hk)
  have tl : ∀ t ∈ grd cp As, (∀ k ∈ As, vf t k ≤ vf cp k) := by
    clear hF As1 hK nK uf hK'
    induction As with
    | nil => simp
    | cons j As ih =>
      intro t ht
      rw [grd_cons] at ht
      obtain ⟨t', ht', h1⟩ := List.mem_flatMap.mp ht
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp h1
      have hz := List.mem_range.mp hz
      intro k hk
      rw [st_eq _ _ _ (As4 k hk)]
      split_ifs with e
      · rw [e]; omega
      · exact ih (List.nodup_cons.mp As2).2 (fun k hk => As4 k (List.mem_cons_of_mem _ hk)) t' ht' k ((List.mem_cons.mp hk).resolve_left e)
  -- one box: the pairs with maximum `t`
  have box : ∀ t ∈ grd cp As, ∀ r ∈ bxs cp [t, [0, 0, 0, 0], topL cp] K, ((Nat.sub (prs NT cp d As [get [] r 0, get [] r 1, get [] r 2, t] 0) (prs NT cp d As [get [] r 0, get [] r 1, get [] r 2, t] 1) : ℕ) : ℤ) =
      ∑ y, ∑ w, ind (∀ k < 4, vf (get [] r 1) k ≤ dg w k ∧ dg w k < vf (get [] r 2) k) * ind (∀ k ∈ As, mxd dg w y k = vf t k) := fun t ht r hr => by
    obtain ⟨t1, t2⟩ := grd_inv As t ht
    obtain ⟨i1, i2, i3, i4⟩ := bxs_inv (cp := cp) t1 Bd_top K hK' nK uf r hr
    have cA : ∀ k ∈ As, k < 4 ∧ vf t k ≤ vf cp k := fun k hk => ⟨As4 k hk, tl t ht k hk⟩
    have one : ∀ s, (prs NT cp d As [get [] r 0, get [] r 1, get [] r 2, t] s : ℤ) = ∑ y, ∑ w, ind (∀ k < 4, vf (get [] r 1) k ≤ dg w k ∧ dg w k < vf (get [] r 2) k) *
        ((crn cp t As s).map fun u => ind (∀ k < 4, mxd dg w y k < vf u k)).sum := fun s => by
      unfold prs
      rw [fL_eq, fL_eq, fL_eq, an_eq, zero_add, Nat.cast_list_sum, List.map_map]
      change ((crn cp t As s).map _).sum = _
      simp_rw [← List.sum_map_mul_left]
      simp_rw [← sum_map_comm h]
      refine congrArg List.sum (List.map_congr_left fun u hu => ?_)
      obtain ⟨u1, u2⟩ := crn_inv As cA s u hu
      have hi : ∀ k < 4, vf (hiD d u (get [] r 2)) k = if k < d then vf u k else vf (get [] r 2) k := fun k hk => by unfold hiD; rw [get_tab 0 _ hk, cond_ble]; rfl
      have lo : ∀ k < d, vf (get [] r 1) k = 0 ∧ vf (get [] r 2) k = vf cp k + 1 := fun k hk => by
        obtain ⟨a, b⟩ := i4 k (by omega) fun h' => by have := (hK k h').1; omega
        exact ⟨a, b.trans (top_eq (by omega))⟩
      simp only [Function.comp]
      rw [fL_eq, fL_eq]
      change ((Nat.mul (nlk NT u) (cntP NT (get [] r 1) (hiD d u (get [] r 2))) : ℕ) : ℤ) = _
      rw [Nat.mul_eq, Nat.cast_mul, nlk_eq h u1, cntP_eq h (lo := get [] r 1) (fun k hk => by rw [hi k hk]; split_ifs; exacts [u1 k hk, i2 k hk]) (fun k hk => by
        rw [hi k hk]; split_ifs with e
        · rw [(lo k e).1]; exact Nat.zero_le _
        · exact i3 k hk), NN, sum_mul_sum]
      refine sum_congr rfl fun y _ => sum_congr rfl fun w _ => ?_
      rw [← ind_and, ← ind_and]
      refine ind_iff ⟨fun H => ⟨fun k hk => ?_, fun k hk => ?_⟩, fun H => ⟨fun k hk => lt_of_le_of_lt (le_max_right _ _) (H.2 k hk), fun k hk => ⟨(H.1 k hk).1, ?_⟩⟩⟩
      · have := H.2 k hk
        rw [hi k hk] at this
        refine ⟨this.1, ?_⟩
        split_ifs at this with e
        · rw [(lo k e).2]; have := h.le w k hk; omega
        · exact this.2
      · refine max_lt ?_ (H.1 k hk)
        have := (H.2 k hk).2
        rw [hi k hk] at this
        split_ifs at this with e
        · exact this
        · rw [u2 k hk fun h' => e (As1 k h')]; have := h.le w k hk; omega
      · rw [hi k hk]; split_ifs
        · exact lt_of_le_of_lt (le_max_left _ _) (H.2 k hk)
        · exact (H.1 k hk).2
    have m : ((prs NT cp d As [get [] r 0, get [] r 1, get [] r 2, t] 0 : ℕ) : ℤ) - (prs NT cp d As [get [] r 0, get [] r 1, get [] r 2, t] 1 : ℕ) =
        ∑ y, ∑ w, ind (∀ k < 4, vf (get [] r 1) k ≤ dg w k ∧ dg w k < vf (get [] r 2) k) * ind (∀ k ∈ As, mxd dg w y k = vf t k) := by
      rw [one, one, ← sum_sub_distrib]
      refine sum_congr rfl fun y _ => ?_
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun w _ => ?_
      rw [← mul_sub, crn_sum As cA As2 (mxd dg w y) fun k hk => max_le (h.le w k hk) (h.le y k hk)]
    have n0 : 0 ≤ ∑ y, ∑ w, ind (∀ k < 4, vf (get [] r 1) k ≤ dg w k ∧ dg w k < vf (get [] r 2) k) * ind (∀ k ∈ As, mxd dg w y k = vf t k) :=
      sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_nonneg (ind_nonneg _) (ind_nonneg _)
    rw [Nat.sub_eq]; omega
  unfold oB
  rw [xG_eq _ _ _ _ a ha, z12_eq, zero_add, fm_eq, flat_sum, Nat.cast_list_sum, List.map_map]
  beta_reduce
  rw [sum_comm]
  have e : ∀ y w, F (ovr (thr (vf cp) As.toFinset (mxd dg w y)) K (dg w)) ^ a = ((grd cp As).map fun t => ind (∀ k ∈ As, mxd dg w y k = vf t k) * F (ovr (vf t) K (dg w)) ^ a).sum := fun y w =>
    (grd_sum As As4 As2 (mxd dg w y) (fun k hk => max_le (h.le w k hk) (h.le y k hk)) (fun t => F (ovr t K (dg w)) ^ a) fun t t' e => by beta_reduce; rw [hF.1 _ _ (ovr_rd K (dg w) e)]).symm
  simp_rw [e, ← sum_map_comm h]
  refine congrArg List.sum (List.map_congr_left fun t ht => ?_)
  obtain ⟨t1, t2⟩ := grd_inv As t ht
  simp only [Function.comp]
  rw [mp_eq, List.map_map, Nat.cast_list_sum, List.map_map]
  have b := fun y => bxs_sum h t1 Bd_top K hK' nK uf (fun t' w => ind (∀ k ∈ As, mxd dg w y k = vf t k) * F t' ^ a) fun v t t' e => by beta_reduce; rw [hF.1 t t' e]
  refine Eq.trans ?_ (sum_congr rfl fun y _ => (b y).trans (sum_congr rfl fun w _ => ?_))
  · rw [← sum_map_comm h]
    refine congrArg List.sum (List.map_congr_left fun r hr => ?_)
    simp only [Function.comp, fL_eq]
    rw [Nat.cast_mul, box t ht r hr, Nat.cast_pow, show ((Φ (get [] [get [] r 0, get [] r 1, get [] r 2, t] 0) : ℕ) : ℤ) = F (vf (get [] r 0)) from hF.2 _ (bxs_inv (cp := cp) t1 Bd_top K hK' nK uf r hr).1, sum_mul]
    refine sum_congr rfl fun y _ => ?_
    rw [sum_mul]
    exact sum_congr rfl fun w _ => by ring
  · rw [ind_t fun k hk => by rw [top_eq hk]; have := h.le w k hk; omega, one_mul]

/-- Both sides open. -/
theorem oA_eq (hA : A ≤ 30) {Φ Ψ : List ℕ → ℕ} {F G : (ℕ → ℕ) → ℤ} (hF : Cm cp Φ F) (hG : Cm cp Ψ G) (F0 : ∀ t, 0 ≤ F t) (G0 : ∀ t, 0 ≤ G t) (As1 : ∀ k ∈ As, k < d) (hd : d ≤ 4) (As2 : As.Nodup)
    (hK : ∀ k ∈ K, d ≤ k ∧ k < 4) (nK : K.Nodup) (hL : ∀ k ∈ L, d ≤ k ∧ k < 4) (nL : L.Nodup) :
    Hd A (oA A NT cp As K L Φ Ψ) fun a => ∑ w, ∑ y, (F (ovr (thr (vf cp) As.toFinset (mxd dg w y)) K (dg w)) + G (ovr (thr (vf cp) As.toFinset (mxd dg w y)) L (dg y))) ^ a := by
  refine cD_eq h (fun k hk => by have := As1 k hk; omega) As2 _ (fun w y a t => (F (ovr t K (dg w)) + G (ovr t L (dg y))) ^ a) (fun w y a t t' e => ?_) (fun w y a t => ?_) fun t u ht hu hf => ?_
  · beta_reduce; rw [hF.1 _ _ (ovr_rd K (dg w) e), hG.1 _ _ (ovr_rd L (dg y) e)]
  · exact pow_nonneg (add_nonneg (F0 _) (G0 _)) a
  · have tp : ∀ k, d ≤ k → k ∉ As := fun k hk h' => by have := As1 k h'; omega
    have x := xL_eq (A := A) h hF (fun k hk => (hK k hk).2) nK ht hu fun k hk => (hf k (hK k hk).2 (tp k (hK k hk).1)).2
    have y := xL_eq (A := A) h hG (fun k hk => (hL k hk).2) nL ht hu fun k hk => (hf k (hL k hk).2 (tp k (hL k hk).1)).2
    rw [fL_eq, fL_eq]
    refine fun a ha => (Hd_bc hA x y a ha).trans ?_
    simp only [bcZ_sum, bcZ_sum', bcZ_mul, bcZ_mul', bcZ_pow]
    refine Eq.trans ?_ sum_comm
    refine sum_congr rfl fun y _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun w _ => by unfold bl; ring
end
end P512G
/-! # Two target leaves: the program is right -/
namespace P512G
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxRecDepth 100000
open Finset Polynomial
section
attribute [local instance 10] Classical.propDecidable
variable {V : Type} [Fintype V] {dg : V → ℕ → ℕ} {cp : List ℕ} {NT : T4} (h : CdOk dg cp NT)
local notation "vf" => get (0 : ℕ)

theorem sbs_use (l : List ℕ) (hl : l.Nodup) (g : List ℕ → ℤ) (f : Finset ℕ → ℤ) (hg : ∀ s, (∀ k ∈ s, k ∈ l) → s.Nodup → g s = f s.toFinset) :
    ((sbs l).map g).sum = ∑ A ∈ l.toFinset.powerset, f A := by
  rw [← sbs_sum l hl f]
  exact congrArg List.sum (List.map_congr_left fun s hs => hg s (sbs_sub l s hs).1 ((sbs_sub l s hs).2 hl))
theorem len_card {s : List ℕ} (hs : s.Nodup) : lnL s = s.toFinset.card := by rw [lnL_eq, List.toFinset_card_of_nodup hs]
theorem HP3 {n : ℕ} (hn : n ≤ 30) {x y z : List ℕ} {P Q R : ℤ[X]} (h1 : HP n x P) (h2 : HP n y Q) (h3 : HP n z R) : HP n (bcP n (bcP n x y) z) (P * Q * R) := by
  have a := Hd_bc hn h1 h2
  rw [bcZ_ev] at a
  have b := Hd_bc hn a h3
  rw [bcZ_ev] at b; exact b
theorem swL_eq (W : List ℕ) (l : Lf) : (fun k => (vf (swL W l.val) k : ℤ)) = SW (fun x => (wf W x : ℤ)) l := funext fun k => by
  unfold swL SW
  rcases Nat.lt_or_ge k 5 with hk | hk
  · rw [get_tab 0 _ hk, sumW_eq W l hk]; push_cast; rfl
  · rw [get_eq, List.getD_eq_default _ _ (by simp [tab, mp_eq]; exact hk)]
    rw [sum_eq_zero fun x hx => absurd (mem_Dk.mp hx) (by have := lv_le l x; omega)]; rfl

theorem ovr_tt {c : ℕ → ℕ} {d : ℕ} {As K : List ℕ} (As1 : ∀ k ∈ As, k < d) (hK : ∀ k ∈ K, d ≤ k ∧ k < 4) (z w : ℕ → ℕ) (k : ℕ) : ovr (thr c As.toFinset z) K w k = tt c d (thr c As.toFinset z) K.toFinset w k := by
  unfold ovr tt thr
  simp only [List.mem_toFinset]
  by_cases h1 : k < d
  · rw [if_pos h1, if_neg fun h' => absurd (hK k h').1 (by omega)]
  · rw [if_neg h1, if_neg fun h' => h1 (As1 k h')]
theorem cut_tt {c : ℕ → ℕ} {d : ℕ} {As K : List ℕ} (As1 : ∀ k ∈ As, k < d) (hK : ∀ k ∈ K, d ≤ k ∧ k < 4) (z w y : ℕ → ℕ) (k : ℕ) : cut c (ovr (thr c As.toFinset z) K w) d k = tt c d (thr c As.toFinset z) ∅ y k := by
  rw [cut, tt]
  by_cases h1 : k < d
  · rw [if_pos h1, if_pos h1, ovr, if_neg fun h' => absurd (hK k h').1 (by omega)]
  · rw [if_neg h1, if_neg h1, thr, if_neg (notMem_empty k)]
theorem CC_ovr {c : ℕ → ℕ} {d : ℕ} {K : List ℕ} (hK : ∀ k ∈ K, d ≤ k ∧ k < 4) (S : ℕ → ℤ) (t w : ℕ → ℕ) : CC dg c d S (ovr t K w) = CC dg c d S t := by
  have e : ∀ k < d, ovr t K w k = t k := fun k hk => if_neg fun h' => absurd (hK k h').1 (by omega)
  refine sum_congr rfl fun p hp => ?_
  have hp := mem_range.mp hp
  unfold nv
  rw [e p hp, NN_congr fun k _ => show cut c (ovr t K w) p k = cut c t p k by
    unfold cut; split_ifs with h1
    · exact e k (by omega)
    · rfl]
include h
theorem Cm_c {d : ℕ} (hd : d < 5) (S : List ℕ) : Cm cp (ccP NT cp d S) (CC dg (vf cp) d fun k => (vf S k : ℤ)) := ⟨CC_rd _ _ _, fun t ht => ccP_eq h hd ht S⟩
theorem Cm_p {d : ℕ} (hd : d < 4) (S : List ℕ) : Cm cp (phP NT cp d S) (PH dg (vf cp) d fun k => (vf S k : ℤ)) := ⟨PH_rd _ _ _, fun t ht => phP_eq h hd ht S⟩
theorem Cm_1 {d : ℕ} (hd : d < 4) (S R : List ℕ) : Cm cp (f1 NT cp d S R) fun t => CC dg (vf cp) d (fun k => (vf S k : ℤ)) t + PH dg (vf cp) d (fun k => (vf R k : ℤ)) t :=
  ⟨fun t t' e => by beta_reduce; rw [CC_rd _ _ _ t t' e, PH_rd _ _ _ t t' e], fun t ht => by unfold f1; rw [Nat.add_eq, Nat.cast_add, ccP_eq h (by omega) ht, phP_eq h hd ht]⟩
theorem Cm_2 {d : ℕ} (hd : d < 4) (S R Q : List ℕ) : Cm cp (f2 NT cp d S R Q) fun t => CC dg (vf cp) d (fun k => (vf S k : ℤ)) t + (PH dg (vf cp) d (fun k => (vf R k : ℤ)) t +
    PH dg (vf cp) d (fun k => (vf Q k : ℤ)) (cut (vf cp) t d)) :=
  ⟨fun t t' e => by beta_reduce; rw [CC_rd _ _ _ t t' e, PH_rd _ _ _ t t' e, PH_rd _ _ _ (cut (vf cp) t d) (cut (vf cp) t' d) fun k hk => by unfold cut; rw [e k hk]], fun t ht => by
    have e : ∀ k < 4, vf (cutL cp t d) k = cut (vf cp) (vf t) d k := fun k hk => by unfold cutL cut; rw [get_tab 0 _ hk, cond_ble]; rfl
    have b : Bd cp (cutL cp t d) := fun k hk => by rw [e k hk]; unfold cut; split_ifs; exacts [ht k hk, le_rfl]
    unfold f2; rw [fL_eq, Nat.add_eq, Nat.add_eq, Nat.cast_add, Nat.cast_add, ccP_eq h (by omega) ht, phP_eq h hd ht, phP_eq h hd b, PH_rd _ _ _ _ _ e]⟩
omit h in
theorem emp_eq (L : List ℕ) : emp L = true ↔ L = [] := by cases L <;> simp [emp]
theorem o0_eq {A d : ℕ} (hA : A ≤ 30) (hd : d < 4) (S R : List ℕ) {As K L : List ℕ} (As1 : ∀ k ∈ As, k < d) (As2 : As.Nodup) (hK : ∀ k ∈ K, d ≤ k ∧ k < 4) (nK : K.Nodup) (hL : ∀ k ∈ L, d ≤ k ∧ k < 4) (nL : L.Nodup) :
    Hd A (o0 A NT cp d S R As K L) fun a => ∑ w, ∑ y, (CC dg (vf cp) d (fun k => (vf S k : ℤ)) (thr (vf cp) As.toFinset (mxd dg w y)) +
    (PH dg (vf cp) d (fun k => (vf S k : ℤ)) (tt (vf cp) d (thr (vf cp) As.toFinset (mxd dg w y)) K.toFinset (dg w)) +
      PH dg (vf cp) d (fun k => (vf R k : ℤ)) (tt (vf cp) d (thr (vf cp) As.toFinset (mxd dg w y)) L.toFinset (dg y)))) ^ a := by
  unfold o0
  by_cases h1 : L = []
  · subst h1
    change Hd A (oB A NT cp d As K (f2 NT cp d S S R)) _
    refine fun a ha => (oB_eq h (Cm_2 h hd S S R) As1 hd.le As2 hK nK a ha).trans ?_
    refine sum_congr rfl fun w _ => sum_congr rfl fun y _ => ?_
    beta_reduce
    rw [CC_ovr hK, PH_rd _ _ _ _ _ fun k _ => ovr_tt As1 hK _ _ k, PH_rd _ _ _ _ _ fun k _ => cut_tt As1 hK _ _ (dg y) k]; rfl
  rw [Bool.eq_false_iff.mpr fun h' => h1 ((emp_eq L).mp h')]
  change Hd A (cond (emp K) _ _) _
  by_cases h2 : K = []
  · subst h2
    change Hd A (oB A NT cp d As L (f2 NT cp d S R S)) _
    refine fun a ha => (oB_eq h (Cm_2 h hd S R S) As1 hd.le As2 hL nL a ha).trans (Eq.trans ?_ sum_comm)
    have : ∀ w y, mxd dg w y = mxd dg y w := fun w y => funext fun k => max_comm _ _
    refine sum_congr rfl fun w _ => sum_congr rfl fun y _ => ?_
    beta_reduce
    rw [CC_ovr hL, PH_rd _ _ _ _ _ fun k _ => ovr_tt As1 hL _ _ k, PH_rd _ _ _ _ _ fun k _ => cut_tt As1 hL _ _ (dg y) k, this w y, add_comm (PH dg (vf cp) d (fun k => (vf R k : ℤ)) _)]; rfl
  rw [Bool.eq_false_iff.mpr fun h' => h2 ((emp_eq K).mp h')]
  change Hd A (oA A NT cp As K L (f1 NT cp d S S) (phP NT cp d R)) _
  have p : ∀ S : List ℕ, ∀ k, (0 : ℤ) ≤ vf S k := fun S k => by positivity
  refine fun a ha => (oA_eq h hA (Cm_1 h hd S S) (Cm_p h hd R) (fun t => add_nonneg (CC_nonneg _ _ (p S) _) (PH_nonneg _ _ (p S) _)) (fun t => PH_nonneg _ _ (p R) _) As1 hd.le As2 hK nK hL nL a ha).trans ?_
  refine sum_congr rfl fun w _ => sum_congr rfl fun y _ => ?_
  beta_reduce
  rw [CC_ovr hK, PH_rd _ _ _ _ _ fun k _ => ovr_tt As1 hK _ _ k, PH_rd _ _ _ _ _ fun k _ => ovr_tt As1 hL _ _ k, add_assoc]
theorem o1_eq {A d : ℕ} (hd : d < 4) (S R : List ℕ) {As K : List ℕ} (As1 : ∀ k ∈ As, k < d) (As2 : As.Nodup) (hK : ∀ k ∈ K, d ≤ k ∧ k < 4) (nK : K.Nodup) :
    Hd A (oB A NT cp d As K (f1 NT cp d S R)) fun a => ∑ w, ∑ y, (CC dg (vf cp) d (fun k => (vf S k : ℤ)) (thr (vf cp) As.toFinset (mxd dg w y)) +
    PH dg (vf cp) d (fun k => (vf R k : ℤ)) (tt (vf cp) d (thr (vf cp) As.toFinset (mxd dg w y)) K.toFinset (dg w))) ^ a := by
  refine fun a ha => (oB_eq h (Cm_1 h hd S R) As1 hd.le As2 hK nK a ha).trans ?_
  refine sum_congr rfl fun w _ => sum_congr rfl fun y _ => ?_
  beta_reduce
  rw [CC_ovr hK, PH_rd _ _ _ _ _ fun k _ => ovr_tt As1 hK _ _ k]
theorem o2_eq {A d : ℕ} (hd : d < 4) (S : List ℕ) {As : List ℕ} (As1 : ∀ k ∈ As, k < d) (As2 : As.Nodup) :
    Hd A (oB A NT cp d As [] (ccP NT cp d S)) fun a => ∑ w, ∑ y, CC dg (vf cp) d (fun k => (vf S k : ℤ)) (thr (vf cp) As.toFinset (mxd dg w y)) ^ a := by
  refine fun a ha => (oB_eq (K := []) h (Cm_c h (by omega) S) As1 hd.le As2 (by simp) List.nodup_nil a ha).trans ?_
  refine sum_congr rfl fun w _ => sum_congr rfl fun y _ => ?_
  rw [CC_ovr (by simp)]
/-- One set of shared levels. -/
theorem kyA_sum {A n : ℕ} (hA : A ≤ 30) (hn : n ≤ 30) (W : List ℕ) {e : Lf} (he : e ≠ 0) {As : List ℕ} (As1 : ∀ k ∈ As, k < lv 0 e) (As2 : As.Nodup) {a b : ℕ} (ha : a < A) (hb : b < n) :
    ((kyA A n NT cp W e.val (lv 0 e) (swL W 0) (swL W e.val) As).map (kv a b)).sum = (-1) ^ As.toFinset.card *
      ((∑ A ∈ (Ioo (lv 0 e) 4).powerset, ∑ B ∈ (Ioo (lv 0 e) 4).powerset, (-1) ^ (A.card + B.card) * (O0 dg (vf cp) e (fun x => (wf W x : ℤ)) As.toFinset A B a *
          ev b (shP (wf W) (lv 0 e) As.toFinset * sdP (wf W) (lv 0 e) 0 A * sdP (wf W) (lv 0 e) e B))) +
        O2 dg (vf cp) e (fun x => (wf W x : ℤ)) As.toFinset a * ev b (shP (wf W) (lv 0 e) As.toFinset * sxP (wf W) (lv 0 e) 0 * sxP (wf W) (lv 0 e) e) -
        (∑ A ∈ (Ioo (lv 0 e) 4).powerset, (-1) ^ A.card * (O1 dg (vf cp) e 0 (fun x => (wf W x : ℤ)) As.toFinset A a *
          ev b (shP (wf W) (lv 0 e) As.toFinset * sdP (wf W) (lv 0 e) 0 A * sxP (wf W) (lv 0 e) e))) -
        ∑ B ∈ (Ioo (lv 0 e) 4).powerset, (-1) ^ B.card * (O1 dg (vf cp) e e (fun x => (wf W x : ℤ)) As.toFinset B a *
          ev b (shP (wf W) (lv 0 e) As.toFinset * sxP (wf W) (lv 0 e) 0 * sdP (wf W) (lv 0 e) e B))) := by
  have hd := d_lt e he
  obtain ⟨l1, l2, l3⟩ := lvs_eq (lv 0 e)
  have lm : ∀ {K : List ℕ}, (∀ k ∈ K, k ∈ lvs (lv 0 e)) → ∀ k ∈ K, lv 0 e < k ∧ k < 4 := fun {K} hK k hk => by
    have := hK k hk; rw [← List.mem_toFinset, l2] at this; exact mem_Ioo.mp this
  have S0 := swL_eq W 0
  have Se := swL_eq W e
  have hsh := HP_sh hn W (by omega : lv 0 e < 5) As
  have i1 : ∀ (R : List ℕ) (l : Lf), (fun k => (vf R k : ℤ)) = SW (fun x => (wf W x : ℤ)) l → ∀ K : List ℕ, (∀ k ∈ K, k ∈ lvs (lv 0 e)) → K.Nodup →
      (vf (oB A NT cp (lv 0 e) As (lv 0 e :: K) (f1 NT cp (lv 0 e) (swL W 0) R)) a : ℤ) = O1 dg (vf cp) e l (fun x => (wf W x : ℤ)) As.toFinset K.toFinset a := fun R l hR K hK nK => by
    have m := lm hK
    have := o1_eq (A := A) (K := lv 0 e :: K) h hd (swL W 0) R As1 As2 (fun k hk => by rcases List.mem_cons.mp hk with rfl | hk; exacts [⟨le_rfl, hd⟩, ⟨(m k hk).1.le, (m k hk).2⟩])
      (List.nodup_cons.mpr ⟨fun hk => absurd (m _ hk).1 (lt_irrefl _), nK⟩) a ha
    refine this.trans ?_
    beta_reduce
    rw [hR, show (fun k => (vf (swL W 0) k : ℤ)) = SW (fun x => (wf W x : ℤ)) 0 from S0, List.toFinset_cons]; rfl
  unfold kyA
  rw [app_eq, fm_eq, app_eq, mp_eq, mp_eq, List.map_append, List.sum_append, flat_sum, List.map_cons, List.sum_cons, List.map_append, List.sum_append, List.map_map, List.map_map]
  have t0 := sbs_use (lvs (lv 0 e)) l1 (fun K => ((mp (fun L => kyE (Nat.add (lnL As) (Nat.add (lnL K) (lnL L))) (o0 A NT cp (lv 0 e) (swL W 0) (swL W e.val) As K L)
      (bcP n (bcP n (shL n W (lv 0 e) As) (sdL n W (lv 0 e) 0 K)) (sdL n W (lv 0 e) e.val L))) (sbs (lvs (lv 0 e)))).map (kv a b)).sum)
    (fun A => ∑ B ∈ (Ioo (lv 0 e) 4).powerset, (-1) ^ As.toFinset.card * ((-1) ^ (A.card + B.card) * (O0 dg (vf cp) e (fun x => (wf W x : ℤ)) As.toFinset A B a *
          ev b (shP (wf W) (lv 0 e) As.toFinset * sdP (wf W) (lv 0 e) 0 A * sdP (wf W) (lv 0 e) e B)))) fun K hK nK => by
    rw [mp_eq, List.map_map, ← l2]
    refine sbs_use _ l1 _ _ fun L hL nL => ?_
    have m := lm hK
    have m' := lm hL
    have o := o0_eq h hA hd (swL W 0) (swL W e.val) As1 As2 (fun k hk => ⟨(m k hk).1.le, (m k hk).2⟩) nK (fun k hk => ⟨(m' k hk).1.le, (m' k hk).2⟩) nL a ha
    have f := HP3 hn hsh (HP_sd hn W (lv 0 e) 0 K) (HP_sd hn W (lv 0 e) e L) b hb
    simp only [Function.comp]
    rw [kv_E, o]
    refine Eq.trans (congrArg₂ (· * ·) rfl (congrArg₂ (· * ·) rfl f)) ?_
    beta_reduce
    rw [Se, show (fun k => (vf (swL W 0) k : ℤ)) = SW (fun x => (wf W x : ℤ)) 0 from S0, Nat.add_eq, Nat.add_eq, len_card As2, len_card nK, len_card nL, pow_add]
    unfold O0; ring
  have t1 := sbs_use (lvs (lv 0 e)) l1 (kv a b ∘ fun K => kyE (Nat.succ (Nat.add (lnL As) (lnL K))) (oB A NT cp (lv 0 e) As (lv 0 e :: K) (f1 NT cp (lv 0 e) (swL W 0) (swL W 0))) (bcP n (bcP n (shL n W (lv 0 e) As) (sdL n W (lv 0 e) 0 K)) (sxL n W (lv 0 e) e.val)))
    (fun A => -(-1) ^ As.toFinset.card * ((-1) ^ A.card * (O1 dg (vf cp) e 0 (fun x => (wf W x : ℤ)) As.toFinset A a *
          ev b (shP (wf W) (lv 0 e) As.toFinset * sdP (wf W) (lv 0 e) 0 A * sxP (wf W) (lv 0 e) e)))) fun K hK nK => by
    have f := HP3 hn hsh (HP_sd hn W (lv 0 e) 0 K) (HP_sx hn W (lv 0 e) e) b hb
    simp only [Function.comp]
    rw [kv_E, i1 (swL W 0) 0 S0 K hK nK]
    refine Eq.trans (congrArg₂ (· * ·) rfl (congrArg₂ (· * ·) rfl f)) ?_
    rw [Nat.add_eq, len_card As2, len_card nK, pow_succ, pow_add]; ring
  have t2 := sbs_use (lvs (lv 0 e)) l1 (kv a b ∘ fun K => kyE (Nat.succ (Nat.add (lnL As) (lnL K))) (oB A NT cp (lv 0 e) As (lv 0 e :: K) (f1 NT cp (lv 0 e) (swL W 0) (swL W e.val))) (bcP n (bcP n (shL n W (lv 0 e) As) (sxL n W (lv 0 e) 0)) (sdL n W (lv 0 e) e.val K)))
    (fun A => -(-1) ^ As.toFinset.card * ((-1) ^ A.card * (O1 dg (vf cp) e e (fun x => (wf W x : ℤ)) As.toFinset A a *
          ev b (shP (wf W) (lv 0 e) As.toFinset * sxP (wf W) (lv 0 e) 0 * sdP (wf W) (lv 0 e) e A)))) fun K hK nK => by
    have f := HP3 hn hsh (HP_sx hn W (lv 0 e) 0) (HP_sd hn W (lv 0 e) e K) b hb
    simp only [Function.comp]
    rw [kv_E, i1 _ e Se K hK nK]
    refine Eq.trans (congrArg₂ (· * ·) rfl (congrArg₂ (· * ·) rfl f)) ?_
    rw [Nat.add_eq, len_card As2, len_card nK, pow_succ, pow_add]; ring
  have t3 : kv a b (kyE (lnL As) (oB A NT cp (lv 0 e) As [] (ccP NT cp (lv 0 e) (swL W 0))) (bcP n (bcP n (shL n W (lv 0 e) As) (sxL n W (lv 0 e) 0)) (sxL n W (lv 0 e) e.val))) =
      (-1) ^ As.toFinset.card * (O2 dg (vf cp) e (fun x => (wf W x : ℤ)) As.toFinset a * ev b (shP (wf W) (lv 0 e) As.toFinset * sxP (wf W) (lv 0 e) 0 * sxP (wf W) (lv 0 e) e)) := by
    have f := HP3 hn hsh (HP_sx hn W (lv 0 e) 0) (HP_sx hn W (lv 0 e) e) b hb
    rw [kv_E, o2_eq (A := A) h hd (swL W 0) As1 As2 a ha]
    refine Eq.trans (congrArg₂ (· * ·) rfl (congrArg₂ (· * ·) rfl f)) ?_
    beta_reduce
    rw [show (fun k => (vf (swL W 0) k : ℤ)) = SW (fun x => (wf W x : ℤ)) 0 from S0, len_card As2]; rfl
  rw [l2] at t0 t1 t2
  refine Eq.trans (congrArg₂ (· + ·) t0 (congrArg₂ (· + ·) t3 (congrArg₂ (· + ·) t1 t2))) ?_
  simp_rw [← mul_sum]
  ring

/-- **The program computes the sum over all outcomes.** -/
theorem kyT_sum {A n : ℕ} (hA : A ≤ 30) (hn : n ≤ 30) (W : List ℕ) {e : Lf} (he : e ≠ 0) {Z : Type} [Fintype Z] [DecidableEq Z] (M : Finset Z) (ha : M.card < A) (hb : Fintype.card Z - M.card < n) :
    ((kyT A n NT cp W e.val (lv 0 e)).map (kv M.card (Fintype.card Z - M.card))).sum = ∑ r : Z → Lf, cn2 dg M 0 e r * ∏ i, (wf W (r i) : ℤ) := by
  rw [two_sem (c := vf cp) h.le M he (wf W)]
  unfold kyT
  rw [fL_eq, fL_eq, fm_eq, flat_sum]
  have r : (List.range (lv 0 e)).toFinset = range (lv 0 e) := List.toFinset_range _
  rw [← r]
  exact sbs_use _ List.nodup_range _ _ fun As hAs nAs => kyA_sum h hA hn W he (fun k hk => List.mem_range.mp (hAs k hk)) nAs ha hb
omit h in
theorem cn2_nonneg {Z : Type} [DecidableEq Z] (M : Finset Z) (l m : Lf) (r : Z → Lf) : 0 ≤ cn2 dg M l m r :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_nonneg (ind_nonneg _) (ind_nonneg _)
omit h in
theorem kyT_sg (A n : ℕ) (W : List ℕ) (e d : ℕ) : ∀ r ∈ kyT A n NT cp W e d, get 0 (get [] r 0) 0 < 2 := by
  have k : ∀ s o F, get 0 (get [] (kyE s o F) 0) 0 < 2 := fun s o F => Nat.mod_lt s (by norm_num)
  unfold kyT
  rw [fL_eq, fL_eq, fm_eq]
  intro r hr
  obtain ⟨As, _, hr⟩ := List.mem_flatMap.mp hr
  simp only [kyA, app_eq, fm_eq, mp_eq, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_cons] at hr
  rcases hr with ⟨_, _, _, _, rfl⟩ | rfl | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> exact k _ _ _
theorem tot_ok {A n : ℕ} (hA : A ≤ 30) (hn : n ≤ 30) (W : List ℕ) {e : Lf} (he : e ≠ 0) {Z : Type} [Fintype Z] [DecidableEq Z] (M : Finset Z) (ha : M.card < A) (hb : Fintype.card Z - M.card < n) :
    (tot (kyT A n NT cp W e.val (lv 0 e)) M.card (Fintype.card Z - M.card) : ℤ) = ∑ r : Z → Lf, cn2 dg M 0 e r * ∏ i, (wf W (r i) : ℤ) := by
  rw [tot_eq _ (kyT_sg A n W e.val (lv 0 e)), kyT_sum h hA hn W he M ha hb]
  rw [kyT_sum h hA hn W he M ha hb]
  exact sum_nonneg fun r _ => mul_nonneg (cn2_nonneg M 0 e r) (prod_nonneg fun i _ => by positivity)
end
end P512G
/-! # One target leaf: one word, or two words (by the larger digit) -/
namespace P512G
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option maxRecDepth 100000
open Finset Polynomial
/-- Words (`m = 1`) or pairs (`m = 2`) with largest digits in a box. -/
def cnD (NT : T4) (m : ℕ) (lo hi : List ℕ) : ℕ := dif (get 0 lo 0) (get 0 hi 0) fun i => dif (get 0 lo 1) (get 0 hi 1) fun j => dif (get 0 lo 2) (get 0 hi 2) fun k =>
  dif (get 0 lo 3) (get 0 hi 3) fun l => Nat.pow (g4 NT i j k l) m
/-- The box of the digits `t` at the levels `K`. -/
def cnG (NT : T4) (cp : List ℕ) (m : ℕ) (K t : List ℕ) : ℕ := fL (tab 4 fun k => cond (memb K k) (get 0 t k) 0) fun lo => fL (tab 4 fun k => cond (memb K k) (Nat.succ (get 0 t k)) (Nat.succ (get 0 cp k))) fun hi => cnD NT m lo hi
/-- Grid of one set of open levels: number, words of an own signature by common levels. -/
def grG (NT : T4) (cp : List ℕ) (m : ℕ) (K : List ℕ) : List (List ℕ) := fm (fun t => fL t fun t => fN (cnG NT cp m K t) fun n => cond (Nat.beq n 0) [] [n :: tab 5 fun p => nvP NT cp t p]) (grd cp K)
def grT (NT : T4) (cp : List ℕ) (m : ℕ) : List (List (List ℕ)) := mp (grG NT cp m) (sbs (List.range 4))
def dot (S g : List ℕ) : ℕ := an (fun p => Nat.mul (get 0 g (Nat.succ p)) (get 0 S p)) (List.range 5) 0
def owG (A : ℕ) (S : List ℕ) (g : List (List ℕ)) : List ℕ := xG A (fun g => get 0 g 0) (dot S) g z12
/-- All terms. -/
def kyO (A n : ℕ) (G : List (List (List ℕ))) (W : List ℕ) : List (List (List ℕ)) := fL (swL W 0) fun S =>
  tab 16 fun i => kyE (lnL (get [] (sbs (List.range 4)) i)) (owG A S (get [] G i)) (bcP n (shL n W 4 (get [] (sbs (List.range 4)) i)) (aL n W 0 4))

section
attribute [local instance 10] Classical.propDecidable
variable {V : Type} [Fintype V] {dg : V → ℕ → ℕ}
theorem sum_lv (f : Lf → ℤ) : ∑ x, f x = ∑ k ∈ range 5, ∑ x ∈ Dk 0 k, f x := by
  rw [← sum_fiberwise_of_maps_to (t := range 5) (g := lv 0) fun x _ => mem_range.mpr (by have := lv_le 0 x; omega)]; rfl
/-- **One target.** -/
theorem one_fix {c : ℕ → ℕ} (hdg : ∀ v, ∀ k < 4, dg v k ≤ c k) {Z : Type} [Fintype Z] [DecidableEq Z] (M : Finset Z) {z : ℕ → ℕ} (hz : ∀ k < 4, z k ≤ c k) (wt : Lf → ℕ) :
    ∑ r : Z → Lf, (∑ v : M → V, ind (cov dg M z 0 r v)) * ∏ i, (wt (r i) : ℤ) = ∑ K ∈ (range 4).powerset, (-1) ^ K.card *
      (CC dg c 5 (SW (fun x => (wt x : ℤ)) 0) (thr c K z) ^ M.card * ev (Fintype.card Z - M.card) (shP wt 4 K * aP wt (Dk 0 4))) := by
  refine (cntO M (range 4) (fun k x v => hv dg z k (lv 0 x) v) (Dk 0) (fun j x hx v => ⟨(mem_Dk.mp hx).ge, Or.inl (mem_Dk.mp hx)⟩) fun x => (wt x : ℤ)).trans (sum_congr rfl fun K hK => ?_)
  have hK := mem_powerset.mp hK
  congr 2
  · congr 1
    rw [sum_lv]
    unfold CC SW
    refine sum_congr rfl fun k _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun x hx => ?_
    have := nn1 hdg K hK hz (lv 0 x)
    rw [mem_Dk.mp hx] at this
    unfold nn; beta_reduce; rw [mem_Dk.mp hx, this]
  · rw [FG_part (I := range 5) (fun i _ j _ hij => disjoint_left.mpr fun x hx hx' => hij ((mem_Dk.mp hx).symm.trans (mem_Dk.mp hx')))
      (eq_univ_of_forall fun x => mem_biUnion.mpr ⟨lv 0 x, mem_range.mpr (by have := lv_le 0 x; omega), mem_Dk.mpr rfl⟩) (hK.trans (by intro k hk; simp at hk ⊢; omega))]
    refine congrArg (ev _) ?_
    rw [prod_range_succ, if_neg fun h => by have := mem_range.mp (hK h); omega]
    unfold shP; rfl

variable {cp : List ℕ} {NT : T4} (h : CdOk dg cp NT)
local notation "vf" => get (0 : ℕ)
/-- Targets `τ` with digits `z τ`, counted by `N ^ m`. -/
structure Tg {T : Type} [Fintype T] (cp : List ℕ) (NT : T4) (m : ℕ) (z : T → ℕ → ℕ) : Prop where
  le : ∀ τ, ∀ k < 4, z τ k ≤ get 0 cp k
  N : ∀ u, Bd cp u → ((nlk NT u ^ m : ℕ) : ℤ) = ∑ τ, ind (∀ k < 4, z τ k < get 0 u k)
include h
theorem tg1 : Tg cp NT 1 dg := ⟨h.le, fun u hu => by rw [pow_one, nlk_eq h hu]; rfl⟩
theorem tg2 : Tg cp NT 2 fun p : V × V => mxd dg p.1 p.2 := ⟨fun p k hk => max_le (h.le _ k hk) (h.le _ k hk), fun u hu => by
  rw [Nat.cast_pow, nlk_eq h hu, pow_two, NN, sum_mul_sum, Fintype.sum_prod_type]
  refine sum_congr rfl fun w _ => sum_congr rfl fun y _ => ?_
  rw [← ind_and]
  exact ind_iff ⟨fun H k hk => max_lt (H.1 k hk) (H.2 k hk), fun H => ⟨fun k hk => lt_of_le_of_lt (le_max_left _ _) (H k hk), fun k hk => lt_of_le_of_lt (le_max_right _ _) (H k hk)⟩⟩⟩
theorem ccP_eq5 {t : List ℕ} (ht : Bd cp t) (S : List ℕ) : ((∑ p ∈ range 5, nvP NT cp t p * vf S p : ℕ) : ℤ) = CC dg (vf cp) 5 (fun k => (vf S k : ℤ)) (vf t) := by
  unfold CC; push_cast
  exact sum_congr rfl fun k hk => by rw [nvP_eq h ht (mem_range.mp hk)]
variable {T : Type} [Fintype T] {m : ℕ} {z : T → ℕ → ℕ} (hT : Tg cp NT m z)
include hT
omit h hT in
theorem dfT {lo hi : ℕ} (hl : lo ≤ hi) (f : ℕ → ℕ) (P : T → Prop) (g : T → ℕ) (hf : ∀ i ≤ hi, (f i : ℤ) = ∑ v, ind (P v ∧ g v < i)) :
    (dif lo hi f : ℤ) = ∑ v, ind (P v ∧ lo ≤ g v ∧ g v < hi) := by
  unfold dif
  rw [cond_beq]
  split_ifs with h0
  · subst h0; rw [hf hi le_rfl]; exact sum_congr rfl fun v _ => ind_iff (by simp)
  · have e : ∑ v, ind (P v ∧ g v < hi) = ∑ v, ind (P v ∧ g v < lo) + ∑ v, ind (P v ∧ lo ≤ g v ∧ g v < hi) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun v _ => ?_
      by_cases hP : P v
      · by_cases h1 : g v < lo
        · rw [ind_t ⟨hP, by omega⟩, ind_t ⟨hP, h1⟩, ind_f fun h' => absurd h'.2.1 (by omega)]; rfl
        · by_cases h2 : g v < hi
          · rw [ind_t ⟨hP, h2⟩, ind_f fun h' => h1 h'.2, ind_t ⟨hP, by omega, h2⟩]; rfl
          · rw [ind_f fun h' => h2 h'.2, ind_f fun h' => h1 h'.2, ind_f fun h' => h2 h'.2.2]; rfl
      · rw [ind_f fun h' => hP h'.1, ind_f fun h' => hP h'.1, ind_f fun h' => hP h'.1]; rfl
    have a := hf hi le_rfl
    have b := hf lo hl
    have p : 0 ≤ ∑ v, ind (P v ∧ lo ≤ g v ∧ g v < hi) := sum_nonneg fun v _ => ind_nonneg _
    rw [Nat.sub_eq]; omega
omit h in
theorem cnD_eq {lo hi : List ℕ} (hb : Bd cp hi) (hl : ∀ k < 4, vf lo k ≤ vf hi k) : (cnD NT m lo hi : ℤ) = ∑ v : T, ind (∀ k < 4, vf lo k ≤ z v k ∧ z v k < vf hi k) := by
  unfold cnD
  have q : ∀ v i, (lo.length = lo.length ∧ (vf lo 0 ≤ z v 0 ∧ z v 0 < i)) ↔ (vf lo 0 ≤ z v 0 ∧ z v 0 < i) := fun v i => by simp
  rw [dfT (hl 0 (by norm_num)) _ (fun v => (vf lo 1 ≤ z v 1 ∧ z v 1 < vf hi 1) ∧ (vf lo 2 ≤ z v 2 ∧ z v 2 < vf hi 2) ∧ (vf lo 3 ≤ z v 3 ∧ z v 3 < vf hi 3)) (fun v => z v 0) ?_]
  · refine sum_congr rfl fun v _ => ind_iff ⟨fun H k hk => ?_, fun H => ⟨⟨H 1 (by norm_num), H 2 (by norm_num), H 3 (by norm_num)⟩, H 0 (by norm_num)⟩⟩
    have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl
    exacts [H.2, H.1.1, H.1.2.1, H.1.2.2]
  intro i hi'
  rw [dfT (hl 1 (by norm_num)) _ (fun v => z v 0 < i ∧ (vf lo 2 ≤ z v 2 ∧ z v 2 < vf hi 2) ∧ (vf lo 3 ≤ z v 3 ∧ z v 3 < vf hi 3)) (fun v => z v 1) ?_]
  · exact sum_congr rfl fun v _ => ind_iff (by tauto)
  intro j hj
  rw [dfT (hl 2 (by norm_num)) _ (fun v => z v 0 < i ∧ z v 1 < j ∧ (vf lo 3 ≤ z v 3 ∧ z v 3 < vf hi 3)) (fun v => z v 2) ?_]
  · exact sum_congr rfl fun v _ => ind_iff (by tauto)
  intro k hk
  rw [dfT (hl 3 (by norm_num)) _ (fun v => z v 0 < i ∧ z v 1 < j ∧ z v 2 < k) (fun v => z v 3) ?_]
  · exact sum_congr rfl fun v _ => ind_iff (by tauto)
  intro l hl'
  have b0 := hb 0 (by norm_num); have b1 := hb 1 (by norm_num); have b2 := hb 2 (by norm_num); have b3 := hb 3 (by norm_num)
  have e := hT.N [i, j, k, l] fun m hm => by
    have : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> [change i ≤ _; change j ≤ _; change k ≤ _; change l ≤ _] <;> omega
  refine Eq.trans e (sum_congr rfl fun v _ => ind_iff ⟨fun H => ?_, fun H m hm => ?_⟩)
  · exact ⟨⟨H 0 (by norm_num), H 1 (by norm_num), H 2 (by norm_num)⟩, H 3 (by norm_num)⟩
  · have : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl
    exacts [H.1.1, H.1.2.1, H.1.2.2, H.2]
omit h in
theorem cnG_eq {K : List ℕ} (hK : ∀ k ∈ K, k < 4) {t : List ℕ} (tl : ∀ k ∈ K, vf t k ≤ vf cp k) : (cnG NT cp m K t : ℤ) = ∑ τ, ind (∀ k ∈ K, z τ k = vf t k) := by
  unfold cnG
  rw [fL_eq, fL_eq]
  have c : ∀ k (a b : ℕ), cond (memb K k) a b = if k ∈ K then a else b := fun k a b => by
    by_cases hk : k ∈ K
    · rw [(memb_iff K k).mpr hk, if_pos hk]; rfl
    · rw [Bool.eq_false_iff.mpr fun h => hk ((memb_iff K k).mp h), if_neg hk]; rfl
  simp only [c]
  rw [cnD_eq hT]
  · refine sum_congr rfl fun τ _ => ind_iff ⟨fun H k hk => ?_, fun H k hk => ?_⟩
    · have := H k (hK k hk)
      rw [get_tab 0 _ (hK k hk), get_tab 0 _ (hK k hk), if_pos hk, if_pos hk] at this
      have := this.2; simp only [Nat.succ_eq_add_one] at this; omega
    · rw [get_tab 0 _ hk, get_tab 0 _ hk]
      have := hT.le τ k hk
      split_ifs with h1
      · rw [H k h1]; simp
      · simp only [Nat.succ_eq_add_one]; omega
  · intro k hk
    rw [get_tab 0 _ hk]
    split_ifs with h1
    · exact Nat.succ_le_succ (tl k h1)
    · exact le_rfl
  · intro k hk
    rw [get_tab 0 _ hk, get_tab 0 _ hk]
    split_ifs <;> simp
omit h hT in
theorem grd_le {K : List ℕ} (hK : ∀ k ∈ K, k < 4) (nK : K.Nodup) : ∀ t ∈ grd cp K, ∀ k ∈ K, vf t k ≤ vf cp k := by
  induction K with
  | nil => simp
  | cons j As ih =>
    intro t ht
    rw [grd_cons] at ht
    obtain ⟨t', ht', h1⟩ := List.mem_flatMap.mp ht
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp h1
    have hz := List.mem_range.mp hz
    intro k hk
    rw [st_eq _ _ _ (hK k hk)]
    split_ifs with e
    · rw [e]; omega
    · exact ih (fun k hk => hK k (List.mem_cons_of_mem _ hk)) (List.nodup_cons.mp nK).2 t' ht' k ((List.mem_cons.mp hk).resolve_left e)
/-- A sum over the grid is a sum over the targets. -/
theorem grG_sum {K : List ℕ} (hK : ∀ k ∈ K, k < 4) (nK : K.Nodup) (f : List ℕ → ℤ) (F : (ℕ → ℕ) → ℤ) (rF : Rd F) (hf : ∀ n t, Bd cp t → f (n :: tab 5 fun p => nvP NT cp t p) = n * F (vf t)) :
    ((grG NT cp m K).map f).sum = ∑ τ, F (thr (vf cp) K.toFinset (z τ)) := by
  unfold grG
  rw [fm_eq, flat_sum]
  have e : ∀ τ, F (thr (vf cp) K.toFinset (z τ)) = ((grd cp K).map fun t => ind (∀ k ∈ K, z τ k = vf t k) * F (vf t)).sum := fun τ => (grd_sum K hK nK (z τ) (hT.le τ) F rF).symm
  simp_rw [e, ← sum_map_comm h]
  refine congrArg List.sum (List.map_congr_left fun t ht => ?_)
  rw [← sum_mul, ← cnG_eq hT hK (grd_le hK nK t ht), fL_eq, fN_eq, cond_beq]
  split_ifs with h0
  · rw [h0]; simp
  · rw [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hf _ t (grd_inv K t ht).1]
theorem owG_eq {A : ℕ} {K : List ℕ} (hK : ∀ k ∈ K, k < 4) (nK : K.Nodup) (S : List ℕ) : Hd A (owG A S (grG NT cp m K)) fun a => ∑ τ, CC dg (vf cp) 5 (fun k => (vf S k : ℤ)) (thr (vf cp) K.toFinset (z τ)) ^ a := fun a ha => by
  unfold owG
  rw [xG_eq _ _ _ _ a ha, z12_eq, zero_add, Nat.cast_list_sum, List.map_map]
  refine grG_sum h hT hK nK _ (fun t => CC dg (vf cp) 5 (fun k => (vf S k : ℤ)) t ^ a) (fun t t' e => by beta_reduce; rw [CC_rd _ _ _ t t' e]) fun n t ht => ?_
  rw [← ccP_eq5 h ht]
  simp only [Function.comp]
  rw [Nat.cast_mul, Nat.cast_pow]
  congr 3
  unfold dot
  rw [an_eq, zero_add, sumR]
  exact sum_congr rfl fun p hp => congrArg (fun x => x * vf S p) (get_tab 0 (fun p => nvP NT cp t p) (mem_range.mp hp))
theorem kyO_sum {A n : ℕ} (hn : n ≤ 30) (W : List ℕ) {Z : Type} [Fintype Z] [DecidableEq Z] (M : Finset Z) (ha : M.card < A) (hb : Fintype.card Z - M.card < n) :
    ((kyO A n (grT NT cp m) W).map (kv M.card (Fintype.card Z - M.card))).sum = ∑ r : Z → Lf, (∑ τ, ∑ v : M → V, ind (cov dg M (z τ) 0 r v)) * ∏ i, (wf W (r i) : ℤ) := by
  simp_rw [sum_mul]
  rw [sum_comm]
  simp_rw [← sum_mul, one_fix (c := vf cp) h.le M (hT.le _) (wf W)]
  rw [sum_comm]
  unfold kyO
  rw [fL_eq]
  have nr : (List.range 4).Nodup := List.nodup_range
  have e : (tab 16 fun i => kyE (lnL (get [] (sbs (List.range 4)) i)) (owG A (swL W 0) (get [] (grT NT cp m) i)) (bcP n (shL n W 4 (get [] (sbs (List.range 4)) i)) (aL n W 0 4))) =
      (sbs (List.range 4)).map fun K => kyE (lnL K) (owG A (swL W 0) (grG NT cp m K)) (bcP n (shL n W 4 K) (aL n W 0 4)) := rfl
  rw [e, List.map_map, show range 4 = (List.range 4).toFinset from (List.toFinset_range 4).symm]
  refine sbs_use _ nr _ _ fun K hK nK => ?_
  have hK' : ∀ k ∈ K, k < 4 := fun k hk => List.mem_range.mp (hK k hk)
  have f := Hd_bc hn (HP_sh hn W (d := 4) (by norm_num) K) (HP_a hn W 0 (k := 4) (by norm_num))
  rw [bcZ_ev] at f
  simp only [Function.comp]
  rw [kv_E, owG_eq h hT hK' nK (swL W 0) _ ha]
  refine Eq.trans (congrArg₂ (· * ·) rfl (congrArg₂ (· * ·) rfl (f _ hb))) ?_
  beta_reduce
  rw [show (fun k => (vf (swL W 0) k : ℤ)) = SW (fun x => (wf W x : ℤ)) 0 from swL_eq W 0, len_card nK, ← mul_sum, ← sum_mul]
omit h hT in
theorem kyO_sg (A n : ℕ) (G : List (List (List ℕ))) (W : List ℕ) : ∀ r ∈ kyO A n G W, get 0 (get [] r 0) 0 < 2 := by
  unfold kyO
  rw [fL_eq, tab, mp_eq]
  intro r hr
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hr
  exact Nat.mod_lt _ (by norm_num)
theorem tot1_ok {A n : ℕ} (hn : n ≤ 30) (W : List ℕ) {Z : Type} [Fintype Z] [DecidableEq Z] (M : Finset Z) (ha : M.card < A) (hb : Fintype.card Z - M.card < n) :
    (tot (kyO A n (grT NT cp m) W) M.card (Fintype.card Z - M.card) : ℤ) = ∑ r : Z → Lf, (∑ τ, ∑ v : M → V, ind (cov dg M (z τ) 0 r v)) * ∏ i, (wf W (r i) : ℤ) := by
  rw [tot_eq _ (kyO_sg A n _ W), kyO_sum h hT hn W M ha hb]
  rw [kyO_sum h hT hn W M ha hb]
  exact sum_nonneg fun r _ => mul_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => ind_nonneg _) (prod_nonneg fun i _ => by positivity)
end
end P512G
/-! # Two target leaves: the weight-free part as tables -/
namespace P512G
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option maxRecDepth 100000
open Finset Polynomial
/-- Number, words by common levels, words by common levels with one side open. -/
def enc (NT : T4) (cp : List ℕ) (d n : ℕ) (t : List ℕ) : List ℕ := fL (cutL cp t d) fun u => n :: tab 10 fun i => cond (Nat.ble i 4) (nvP NT cp t i) (nvP NT cp u (Nat.sub i 5))
def itB (cp : List ℕ) (As K : List ℕ) : List (List (List ℕ)) := fm (fun t => mp (fun r => [get [] r 0, get [] r 1, get [] r 2, t]) (bxs cp [t, [0, 0, 0, 0], topL cp] K)) (grd cp As)
def flt {α : Type} (N : α → ℕ) (f : α → ℕ → List ℕ) (l : List α) : List (List ℕ) := List.rec (motive := fun _ => List (List ℕ)) [] (fun r _ ih => fN (N r) fun n => cond (Nat.beq n 0) ih (f r n :: ih)) l
def gB (NT : T4) (cp : List ℕ) (d : ℕ) (As K : List ℕ) : List (List ℕ) := flt (fun r => Nat.sub (prs NT cp d As r 0) (prs NT cp d As r 1)) (fun r n => fL (get [] r 0) fun t => enc NT cp d n t) (itB cp As K)
def gX (NT : T4) (cp : List ℕ) (d : ℕ) (K t u : List ℕ) : List (List ℕ) := flt (fun r => fL (get [] r 1) fun lo => fL (get [] r 2) fun hi => cntP NT lo hi) (fun r n => fL (get [] r 0) fun t => enc NT cp d n t) (bxs cp [t, [0, 0, 0, 0], u] K)
/-- Weights from a table row. -/
def gc (d : ℕ) (S g : List ℕ) : ℕ := an (fun p => Nat.mul (get 0 g (Nat.succ p)) (get 0 S p)) (List.range d) 0
def gp (d i : ℕ) (S g : List ℕ) : ℕ := an (fun p => Nat.mul (get 0 g (Nat.add i p)) (get 0 S p)) (4 :: lvs d) 0
def g1 (d : ℕ) (S R g : List ℕ) : ℕ := Nat.add (gc d S g) (gp d 1 R g)
def g2 (d : ℕ) (S R Q g : List ℕ) : ℕ := Nat.add (gc d S g) (Nat.add (gp d 1 R g) (gp d 6 Q g))
def xT (A : ℕ) (Φ : List ℕ → ℕ) (G : List (List ℕ)) : List ℕ := xG A (fun g => get 0 g 0) Φ G z12
theorem get_succ {α : Type} (z a : α) (l : List α) (n : ℕ) : get z (a :: l) (Nat.succ n) = get z l n := rfl
theorem get_mp {α β : Type} (z : α) (y : β) (f : α → β) (l : List α) {i : ℕ} (hi : i < l.length) : get y (mp f l) i = f (get z l i) := by
  rw [mp_eq, get_eq, get_eq, List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, List.getD_eq_getElem _ _ hi]
theorem flt_sum {α : Type} (N Φ : α → ℕ) (f : α → ℕ → List ℕ) (Ψ : List ℕ → ℕ) (l : List α) (h0 : ∀ r ∈ l, ∀ n, get 0 (f r n) 0 = n) (h1 : ∀ r ∈ l, Ψ (f r (N r)) = Φ r) (a : ℕ) :
    ((flt N f l).map fun g => get 0 g 0 * Ψ g ^ a).sum = (l.map fun r => N r * Φ r ^ a).sum := by
  induction l with
  | nil => rfl
  | cons r l ih =>
    have e : flt N f (r :: l) = if N r = 0 then flt N f l else f r (N r) :: flt N f l := (fN_eq _ _).trans (cond_beq _ _ _ _)
    have ih := ih (fun r hr => h0 r (List.mem_cons_of_mem _ hr)) fun r hr => h1 r (List.mem_cons_of_mem _ hr)
    rw [e, List.map_cons, List.sum_cons, ← ih]
    split_ifs with c
    · rw [c]; simp
    · rw [List.map_cons, List.sum_cons, h0 r List.mem_cons_self, h1 r List.mem_cons_self]
theorem xT_eq {α : Type} {A : ℕ} (N Φ : α → ℕ) (f : α → ℕ → List ℕ) (Ψ : List ℕ → ℕ) (l : List α) (h0 : ∀ r ∈ l, ∀ n, get 0 (f r n) 0 = n) (h1 : ∀ r ∈ l, Ψ (f r (N r)) = Φ r) (a : ℕ) (ha : a < A) :
    get 0 (xT A Ψ (flt N f l)) a = get 0 (xG A N Φ l z12) a := by
  unfold xT; rw [xG_eq _ _ _ _ a ha, xG_eq _ _ _ _ a ha, flt_sum N Φ f Ψ l h0 h1 a]
section
variable (NT : T4) (cp : List ℕ) (d n : ℕ)
theorem enc_eq (t : List ℕ) : enc NT cp d n t = n :: tab 10 fun i => cond (Nat.ble i 4) (nvP NT cp t i) (nvP NT cp (cutL cp t d) (Nat.sub i 5)) := fL_eq _ _
theorem enc0 (t : List ℕ) : get 0 (enc NT cp d n t) 0 = n := by rw [enc_eq]; rfl
theorem enc1 (t : List ℕ) {p : ℕ} (hp : p < 5) : get 0 (enc NT cp d n t) (Nat.succ p) = nvP NT cp t p := by
  rw [enc_eq]; rw [get_succ, get_tab 0 _ (by omega : p < 10), cond_ble, if_pos (by omega)]
theorem enc2 (t : List ℕ) {p : ℕ} (hp : p < 5) : get 0 (enc NT cp d n t) (Nat.add 6 p) = nvP NT cp (cutL cp t d) p := by
  rw [enc_eq, show Nat.add 6 p = Nat.succ (5 + p) by simp only [Nat.add_eq]; omega]; rw [get_succ, get_tab 0 _ (by omega : 5 + p < 10), cond_ble, if_neg (by omega), show Nat.sub (5 + p) 5 = p by simp only [Nat.sub_eq]; omega]
theorem an_congr {f g : ℕ → ℕ} {l : List ℕ} (h : ∀ p ∈ l, f p = g p) (s : ℕ) : an f l s = an g l s := by rw [an_eq, an_eq, List.map_congr_left h]
theorem gc_eq (hd : d < 5) (S t : List ℕ) : gc d S (enc NT cp d n t) = ccP NT cp d S t := an_congr (fun p hp => by rw [enc1 _ _ _ _ _ (by have := List.mem_range.mp hp; omega)]) 0
theorem lvs4 {p : ℕ} (hp : p ∈ 4 :: lvs d) : p < 5 := by
  rcases List.mem_cons.mp hp with rfl | hp
  · norm_num
  · exact (lvs_eq d).2.2 p hp
theorem gp1 (S t : List ℕ) : gp d 1 S (enc NT cp d n t) = phP NT cp d S t := an_congr (fun p hp => by rw [show Nat.add 1 p = Nat.succ p from Nat.add_comm 1 p, enc1 _ _ _ _ _ (lvs4 d hp)]) 0
theorem gp6 (S t : List ℕ) : gp d 6 S (enc NT cp d n t) = phP NT cp d S (cutL cp t d) := an_congr (fun p hp => by rw [enc2 _ _ _ _ _ (lvs4 d hp)]) 0
end
/-- `Ψ` reads from a row what `Φ` computes. -/
def Rw (NT : T4) (cp : List ℕ) (d : ℕ) (Φ Ψ : List ℕ → ℕ) : Prop := ∀ n t, Ψ (enc NT cp d n t) = Φ t
theorem Rw_c (NT : T4) (cp : List ℕ) {d : ℕ} (hd : d < 5) (S : List ℕ) : Rw NT cp d (ccP NT cp d S) (gc d S) := fun n t => gc_eq NT cp d n hd S t
theorem Rw_p (NT : T4) (cp : List ℕ) (d : ℕ) (S : List ℕ) : Rw NT cp d (phP NT cp d S) (gp d 1 S) := fun n t => gp1 NT cp d n S t
theorem Rw_1 (NT : T4) (cp : List ℕ) {d : ℕ} (hd : d < 5) (S R : List ℕ) : Rw NT cp d (f1 NT cp d S R) (g1 d S R) := fun n t => by unfold g1 f1; rw [gc_eq NT cp d n hd, gp1]
theorem Rw_2 (NT : T4) (cp : List ℕ) {d : ℕ} (hd : d < 5) (S R Q : List ℕ) : Rw NT cp d (f2 NT cp d S R Q) (g2 d S R Q) := fun n t => by unfold g2 f2; rw [gc_eq NT cp d n hd, gp1, gp6, fL_eq]
theorem gB_eq {A : ℕ} (NT : T4) (cp : List ℕ) (d : ℕ) (As K : List ℕ) {Φ Ψ : List ℕ → ℕ} (h : Rw NT cp d Φ Ψ) (a : ℕ) (ha : a < A) : get 0 (xT A Ψ (gB NT cp d As K)) a = get 0 (oB A NT cp d As K Φ) a :=
  xT_eq _ (fun r => fL (get [] r 0) Φ) _ _ _ (fun r _ n => by rw [fL_eq, enc0]) (fun r _ => by simp only [fL_eq]; exact h _ _) a ha
theorem gX_eq {A : ℕ} (NT : T4) (cp : List ℕ) (d : ℕ) (K t u : List ℕ) {Φ Ψ : List ℕ → ℕ} (h : Rw NT cp d Φ Ψ) (a : ℕ) (ha : a < A) : get 0 (xT A Ψ (gX NT cp d K t u)) a = get 0 (xL A NT cp Φ K t u) a :=
  xT_eq _ (fun r => fL (get [] r 0) Φ) _ _ _ (fun r _ n => by rw [fL_eq, enc0]) (fun r _ => by simp only [fL_eq]; exact h _ _) a ha

/-! ### Cells with both sides open -/
/-- Tables of all cells of sign `s`: one for each set of open levels. -/
def gCl (NT : T4) (cp : List ℕ) (d : ℕ) (l : List (List (List ℕ))) : T4 := List.rec (motive := fun _ => T4) []
  (fun r _ ih => fL (get [] r 1) fun u => cond (Nat.beq (nlk NT u) 0) ih ((fL (get [] r 0) fun t => mp (fun K => cond (emp K) [] (gX NT cp d K t u)) (sbs (lvs d))) :: ih)) l
def gC (NT : T4) (cp : List ℕ) (d : ℕ) (As : List ℕ) (s : ℕ) : T4 := gCl NT cp d (cls cp As s)
theorem gCl_cons (NT : T4) (cp : List ℕ) (d : ℕ) (r : List (List ℕ)) (l : List (List (List ℕ))) : gCl NT cp d (r :: l) = if nlk NT (get [] r 1) = 0 then gCl NT cp d l else
    mp (fun K => cond (emp K) [] (gX NT cp d K (get [] r 0) (get [] r 1))) (sbs (lvs d)) :: gCl NT cp d l :=
  (fL_eq _ _).trans ((cond_beq _ _ _ _).trans (if_congr Iff.rfl rfl (congrArg (fun x => x :: gCl NT cp d l) (fL_eq _ _))))
/-- Accumulate over the cells; `i`, `j`: numbers of the two sets of open levels. -/
def cT (A i j : ℕ) (Φ Ψ : List ℕ → ℕ) (l : T4) : List ℕ → List ℕ := List.rec (motive := fun _ => List ℕ → List ℕ) (fun acc => acc)
  (fun r _ ih acc => fL (xT A Φ (get [] r i)) fun x => fL (xT A Ψ (get [] r j)) fun y => fL (bcP A x y) fun v => fL (tab A fun a => Nat.add (get 0 acc a) (get 0 v a)) ih) l
def oT (A i j : ℕ) (Φ Ψ : List ℕ → ℕ) (C : List T4) : List ℕ := sbL A (cT A i j Φ Ψ (get [] C 0) z12) (cT A i j Φ Ψ (get [] C 1) z12)
theorem scL_congr {A : ℕ} {x x' : List ℕ} (hx : ∀ a < A, get 0 x a = get 0 x' a) : scL A x = scL A x' := by
  unfold scL tab; rw [mp_eq, mp_eq]; exact List.map_congr_left fun m hm => by rw [hx m (List.mem_range.mp hm)]
theorem bcP_congr {A : ℕ} {x x' y y' : List ℕ} (hx : ∀ a < A, get 0 x a = get 0 x' a) (hy : ∀ a < A, get 0 y a = get 0 y' a) : bcP A x y = bcP A x' y' := by
  have e : bcO A x y = bcO A x' y' := by
    unfold bcO tab
    rw [mp_eq, mp_eq]
    refine List.map_congr_left fun m hm => an_congr (fun k hk => ?_) 0
    have := List.mem_range.mp hm; have := List.mem_range.mp hk
    rw [hx k (by omega), hy (Nat.sub m k) (by simp only [Nat.sub_eq]; omega)]
  unfold bcP
  rw [e, scL_congr hx, scL_congr hy]
theorem cT_eq {A : ℕ} (NT : T4) (cp : List ℕ) (d : ℕ) (As : List ℕ) {Φ Ψ Φ' Ψ' : List ℕ → ℕ} (h : Rw NT cp d Φ Φ') (h' : Rw NT cp d Ψ Ψ') {i j : ℕ} (hi : emp (get [] (sbs (lvs d)) i) = false) (hj : emp (get [] (sbs (lvs d)) j) = false)
    (i1 : i < (sbs (lvs d)).length) (j1 : j < (sbs (lvs d)).length) (l : List (List (List ℕ))) (acc : List ℕ) :
    cT A i j Φ' Ψ' (gCl NT cp d l) acc =
    cS A NT (fun t u => fL (xL A NT cp Φ (get [] (sbs (lvs d)) i) t u) fun x => fL (xL A NT cp Ψ (get [] (sbs (lvs d)) j) t u) fun y => bcP A x y) l acc := by
  induction l generalizing acc with
  | nil => rfl
  | cons r l ih =>
    have e : ∀ f, cS A NT f (r :: l) acc = if nlk NT (get [] r 1) = 0 then cS A NT f l acc else cS A NT f l (tab A fun a => Nat.add (get 0 acc a) (get 0 (f (get [] r 0) (get [] r 1)) a)) := fun f =>
      (fL_eq _ _).trans ((cond_beq _ _ _ _).trans (if_congr Iff.rfl rfl ((fL_eq _ _).trans ((fL_eq _ _).trans (fL_eq _ _)))))
    rw [e, gCl_cons]
    split_ifs with c
    · exact ih acc
    · have g : ∀ {i : ℕ}, emp (get [] (sbs (lvs d)) i) = false → i < (sbs (lvs d)).length → get [] (mp (fun K => cond (emp K) [] (gX NT cp d K (get [] r 0) (get [] r 1))) (sbs (lvs d))) i =
          gX NT cp d (get [] (sbs (lvs d)) i) (get [] r 0) (get [] r 1) := fun {i} hi i1 => by
        rw [get_mp [] [] _ _ i1, hi]; rfl
      have s : ∀ (L : T4) (x : List (List (List ℕ))), cT A i j Φ' Ψ' (x :: L) acc = cT A i j Φ' Ψ' L (tab A fun a => Nat.add (get 0 acc a) (get 0 (bcP A (xT A Φ' (get [] x i)) (xT A Ψ' (get [] x j))) a)) := fun L x =>
        (fL_eq _ _).trans ((fL_eq _ _).trans ((fL_eq _ _).trans (fL_eq _ _)))
      rw [s, g hi i1, g hj j1, bcP_congr (fun a ha => gX_eq NT cp d _ _ _ h a ha) fun a ha => gX_eq NT cp d _ _ _ h' a ha]
      simp only [fL_eq]
      have := ih (tab A fun a => Nat.add (get 0 acc a) (get 0 (bcP A (xL A NT cp Φ (get [] (sbs (lvs d)) i) (get [] r 0) (get [] r 1)) (xL A NT cp Ψ (get [] (sbs (lvs d)) j) (get [] r 0) (get [] r 1))) a))
      simpa only [fL_eq] using this
theorem oT_eq {A : ℕ} (NT : T4) (cp : List ℕ) (d : ℕ) (As : List ℕ) {Φ Ψ Φ' Ψ' : List ℕ → ℕ} (h : Rw NT cp d Φ Φ') (h' : Rw NT cp d Ψ Ψ') {i j : ℕ} (hi : emp (get [] (sbs (lvs d)) i) = false) (hj : emp (get [] (sbs (lvs d)) j) = false)
    (i1 : i < (sbs (lvs d)).length) (j1 : j < (sbs (lvs d)).length) : oT A i j Φ' Ψ' [gC NT cp d As 0, gC NT cp d As 1] = oA A NT cp As (get [] (sbs (lvs d)) i) (get [] (sbs (lvs d)) j) Φ Ψ := by
  unfold oT oA cD
  rw [← cT_eq NT cp d As h h' hi hj i1 j1, ← cT_eq NT cp d As h h' hi hj i1 j1]; rfl

/-! ### The whole program with tables -/
/-- Tables for one set of shared levels: `K`, `d :: K`, cells. -/
def gAs (NT : T4) (cp : List ℕ) (d : ℕ) (As : List ℕ) : T4 := [mp (gB NT cp d As) (sbs (lvs d)), mp (fun K => gB NT cp d As (d :: K)) (sbs (lvs d))]
def gCs (NT : T4) (cp : List ℕ) (d : ℕ) (As : List ℕ) : List T4 := [gC NT cp d As 0, gC NT cp d As 1]
def nsb (d : ℕ) : List ℕ := List.range (Nat.pow 2 (Nat.sub 3 d))
def p0 (A d i j : ℕ) (S R : List ℕ) (G : T4) (C : List T4) : List ℕ := cond (Nat.beq j 0) (xT A (g2 d S S R) (get [] (get [] G 0) i))
  (cond (Nat.beq i 0) (xT A (g2 d S R S) (get [] (get [] G 0) j)) (oT A i j (g1 d S S) (gp d 1 R) C))
def kyB (A n : ℕ) (W : List ℕ) (e d : ℕ) (S R As : List ℕ) (G : T4) (C : List T4) : List (List (List ℕ)) :=
  app (fm (fun i => mp (fun j => fL (get [] (sbs (lvs d)) i) fun K => fL (get [] (sbs (lvs d)) j) fun L => kyE (Nat.add (lnL As) (Nat.add (lnL K) (lnL L))) (p0 A d i j S R G C) (bcP n (bcP n (shL n W d As) (sdL n W d 0 K)) (sdL n W d e L))) (nsb d)) (nsb d))
  (kyE (lnL As) (xT A (gc d S) (get [] (get [] G 0) 0)) (bcP n (bcP n (shL n W d As) (sxL n W d 0)) (sxL n W d e)) ::
  app (mp (fun i => fL (get [] (sbs (lvs d)) i) fun K => kyE (Nat.succ (Nat.add (lnL As) (lnL K))) (xT A (g1 d S S) (get [] (get [] G 1) i)) (bcP n (bcP n (shL n W d As) (sdL n W d 0 K)) (sxL n W d e))) (nsb d))
    (mp (fun i => fL (get [] (sbs (lvs d)) i) fun K => kyE (Nat.succ (Nat.add (lnL As) (lnL K))) (xT A (g1 d S R) (get [] (get [] G 1) i)) (bcP n (bcP n (shL n W d As) (sxL n W d 0)) (sdL n W d e K))) (nsb d)))
def kyG (A n : ℕ) (W : List ℕ) (e d : ℕ) (G : List T4) (C : List (List T4)) : List (List (List ℕ)) := fL (swL W 0) fun S => fL (swL W e) fun R =>
  fm (fun i => fL (get [] (sbs (List.range d)) i) fun As => kyB A n W e d S R As (get [] G i) (get [] C i)) (List.range (Nat.pow 2 d))
def gTB (NT : T4) (cp : List ℕ) (d : ℕ) : List T4 := mp (gAs NT cp d) (sbs (List.range d))
def gTC (NT : T4) (cp : List ℕ) (d : ℕ) : List (List T4) := mp (gCs NT cp d) (sbs (List.range d))

theorem kv_congr {a b s : ℕ} {o o' F : List ℕ} (h : get 0 o a = get 0 o' a) : kv a b (kyE s o F) = kv a b (kyE s o' F) := by rw [kv_E, kv_E, h]
theorem sbs_ne : ∀ d < 4, ∀ i < 2 ^ (3 - d), (emp (get [] (sbs (lvs d)) i) = true ↔ i = 0) := by decide +kernel
theorem sbs_l1 : ∀ d < 4, (sbs (lvs d)).length = 2 ^ (3 - d) ∧ (sbs (List.range d)).length = 2 ^ d := by decide +kernel
theorem lst_ix {α : Type} (z : α) (l : List α) : l = (List.range l.length).map (get z l) := by
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  rw [List.getElem_map, List.getElem_range, get_eq, List.getD_eq_getElem _ _ h1]
theorem map_ix {α β : Type} [Inhabited β] (z : α) (l : List α) {n : ℕ} (hn : l.length = n) (f : α → β) : l.map f = (List.range n).map fun i => f (get z l i) := by
  conv_lhs => rw [lst_ix z l, List.map_map, hn]
  rfl
theorem kyB_eq {A n : ℕ} (NT : T4) (cp W : List ℕ) (e : ℕ) {d : ℕ} (hd : d < 4) (S R As : List ℕ) {a b : ℕ} (ha : a < A) :
    ((kyB A n W e d S R As (gAs NT cp d As) (gCs NT cp d As)).map (kv a b)).sum = ((kyA A n NT cp W e d S R As).map (kv a b)).sum := by
  obtain ⟨l1, -⟩ := sbs_l1 d hd
  have nz := sbs_ne d hd
  have nb : nsb d = List.range (2 ^ (3 - d)) := rfl
  have g0 : ∀ i < 2 ^ (3 - d), get [] (get [] (gAs NT cp d As) 0) i = gB NT cp d As (get [] (sbs (lvs d)) i) := fun i hi => get_mp [] [] _ _ (by rw [l1]; exact hi)
  have g1' : ∀ i < 2 ^ (3 - d), get [] (get [] (gAs NT cp d As) 1) i = gB NT cp d As (d :: get [] (sbs (lvs d)) i) := fun i hi => get_mp (β := List (List ℕ)) [] [] (fun K => gB NT cp d As (d :: K)) _ (by rw [l1]; exact hi)
  have em : ∀ i < 2 ^ (3 - d), emp (get [] (sbs (lvs d)) i) = if i = 0 then true else false := fun i hi => by
    split_ifs with c
    · exact (nz i hi).mpr c
    · exact Bool.eq_false_iff.mpr fun h => c ((nz i hi).mp h)
  unfold kyB kyA
  simp only [app_eq, fm_eq, mp_eq, List.map_append, List.sum_append, flat_sum, List.map_cons, List.sum_cons, List.map_map]
  congr 1
  · rw [nb, map_ix [] (sbs (lvs d)) l1]
    refine congrArg List.sum (List.map_congr_left fun i hi => ?_)
    have hi := List.mem_range.mp hi
    rw [map_ix [] (sbs (lvs d)) l1]
    refine congrArg List.sum (List.map_congr_left fun j hj => ?_)
    have hj := List.mem_range.mp hj
    simp only [Function.comp, fL_eq]
    refine kv_congr ?_
    unfold p0 o0
    rw [em j hj, cond_beq, cond_beq]
    by_cases c : j = 0
    · rw [if_pos c, if_pos c, g0 i hi]; exact gB_eq NT cp d As _ (Rw_2 NT cp (by omega) S S R) a ha
    rw [if_neg c, if_neg c, em i hi]
    by_cases c' : i = 0
    · rw [if_pos c', if_pos c', g0 j hj]; exact gB_eq NT cp d As _ (Rw_2 NT cp (by omega) S R S) a ha
    rw [if_neg c', if_neg c']
    exact congrArg (fun l => get 0 l a) (oT_eq NT cp d As (Rw_1 NT cp (by omega) S S) (Rw_p NT cp d R) (by rw [em i hi, if_neg c']) (by rw [em j hj, if_neg c]) (by rw [l1]; exact hi) (by rw [l1]; exact hj))
  congr 1
  · refine kv_congr ?_
    rw [g0 0 (by positivity), (emp_eq _).mp ((nz 0 (by positivity)).mpr rfl)]
    exact gB_eq NT cp d As _ (Rw_c NT cp (by omega) S) a ha
  congr 1
  · rw [nb, map_ix [] (sbs (lvs d)) l1]
    refine congrArg List.sum (List.map_congr_left fun i hi => ?_)
    simp only [Function.comp, fL_eq]
    refine kv_congr ?_
    rw [g1' i (List.mem_range.mp hi)]; exact gB_eq NT cp d As _ (Rw_1 NT cp (by omega) S S) a ha
  · rw [nb, map_ix [] (sbs (lvs d)) l1]
    refine congrArg List.sum (List.map_congr_left fun i hi => ?_)
    simp only [Function.comp, fL_eq]
    refine kv_congr ?_
    rw [g1' i (List.mem_range.mp hi)]; exact gB_eq NT cp d As _ (Rw_1 NT cp (by omega) S R) a ha
theorem kyG_eq {A n : ℕ} (NT : T4) (cp W : List ℕ) (e : ℕ) {d : ℕ} (hd : d < 4) {a b : ℕ} (ha : a < A) :
    ((kyG A n W e d (gTB NT cp d) (gTC NT cp d)).map (kv a b)).sum = ((kyT A n NT cp W e d).map (kv a b)).sum := by
  obtain ⟨-, l1⟩ := sbs_l1 d hd
  unfold kyG kyT
  simp only [fL_eq, fm_eq, flat_sum]
  rw [map_ix [] (sbs (List.range d)) l1]
  refine congrArg List.sum (List.map_congr_left fun i hi => ?_)
  have hi := List.mem_range.mp hi
  rw [gTB, gTC, get_mp [] [] _ _ (by rw [l1]; exact hi), get_mp (β := List T4) [] [] _ _ (by rw [l1]; exact hi)]
  exact kyB_eq NT cp W e hd _ _ _ ha
theorem kyG_sg (A n : ℕ) (W : List ℕ) (e d : ℕ) (G : List T4) (C : List (List T4)) : ∀ r ∈ kyG A n W e d G C, get 0 (get [] r 0) 0 < 2 := by
  have k : ∀ s o F, get 0 (get [] (kyE s o F) 0) 0 < 2 := fun s o F => Nat.mod_lt s (by norm_num)
  unfold kyG
  simp only [fL_eq, fm_eq]
  intro r hr
  obtain ⟨As, _, hr⟩ := List.mem_flatMap.mp hr
  simp only [kyB, app_eq, fm_eq, mp_eq, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_cons, fL_eq] at hr
  rcases hr with ⟨_, _, _, _, rfl⟩ | rfl | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> exact k _ _ _
section
attribute [local instance 10] Classical.propDecidable
variable {V : Type} [Fintype V] {dg : V → ℕ → ℕ} {cp : List ℕ} {NT : T4} (h : CdOk dg cp NT)
include h
/-- **Two target leaves, with tables.** -/
theorem totG_ok {A n : ℕ} (hA : A ≤ 30) (hn : n ≤ 30) (W : List ℕ) {e : Lf} (he : e ≠ 0) {Z : Type} [Fintype Z] [DecidableEq Z] (M : Finset Z) (ha : M.card < A) (hb : Fintype.card Z - M.card < n) :
    (tot (kyG A n W e.val (lv 0 e) (gTB NT cp (lv 0 e)) (gTC NT cp (lv 0 e))) M.card (Fintype.card Z - M.card) : ℤ) = ∑ r : Z → Lf, cn2 dg M 0 e r * ∏ i, (wf W (r i) : ℤ) := by
  rw [tot_eq _ (kyG_sg A n W e.val (lv 0 e) _ _), kyG_eq NT cp W e.val (d_lt e he) ha, kyT_sum h hA hn W he M ha hb]
  rw [kyG_eq NT cp W e.val (d_lt e he) ha, kyT_sum h hA hn W he M ha hb]
  exact sum_nonneg fun r _ => mul_nonneg (cn2_nonneg M 0 e r) (prod_nonneg fun i _ => by positivity)
end
end P512G
