-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.Match.CodeWLiveFits

/-! A generating function for both heads. Mark the two child counts
and the score separately. A full labelled sample uses at most eleven
13-bit draws and two 9-bit target ranks. A 164-bit digit therefore
suffices even without removing the unused rank draws. -/
namespace Pair54.Row.Live.Poly
open ShrincsGolfCandidate.CodeW Finset Function
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1500000
variable {U q a b k j m i d t : ℕ} {r : Fin 15} {s : Bool}

def base := 2^164
def index (i t d : ℕ) := 24*(i+12*t)+d
def score (n : ℕ) := min 23 (Nat.log2 (2*512^5/n^5)/2)
def rankN (U : ℕ) (s : Bool) (κ : State q) (v : Batch r q) :=
  ranksBelow U s r (threshold U s κ (origin r) v)
def slotN (κ : State q) (v : Batch r q) (n : ℕ) :=
  let p := children κ (origin r) v
  index (p 0) (p 2) (score n)
def raw (U : ℕ) (s : Bool) (r : Fin 15) (κ : State q) (k : ℕ) :=
  ∑ v : Batch r q, base ^ slotN κ v (rankN U s κ v) * Axis.weight k (rankN U s κ v)

theorem sizes (hr : r.val < 2) :
    Fintype.card (Slot r) = 512 ∧ Fintype.card (Joint r) = 8192 := by
  simp only [Slot,Joint,Branch,Fintype.card_prod,Fintype.card_fin,
    if_pos (show r.val < 14 by omega),if_pos hr,roundL]
  simp

theorem batch_card (hr : r.val < 2) (q : ℕ) : Fintype.card (Batch r q) = 8192^q := by
  rw [Fintype.card_fun,(sizes hr).2,Fintype.card_fin]

theorem limit (hr : r.val < 2) (κ : State q) (hq : q ≤ 11) (hk : k ≤ 2) (U : ℕ) (s : Bool) :
    (∑ v : Batch r q, Axis.weight k (rankN U s κ v)) < 2^164 := by
  refine lt_of_le_of_lt (sum_le_sum (g := fun _ => 512^2) ?_) ?_
  · intro v _
    rw [Axis.weight]
    split
    · exact Nat.zero_le _
    · have h : rankN U s κ v ≤ 512 := (card_le_univ _).trans (sizes hr).1.le
      exact (Nat.pow_le_pow_left h k).trans (Nat.pow_le_pow_right (by decide) hk)
  rw [sum_const,card_univ,batch_card hr,smul_eq_mul]
  exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hq)) (by decide)

theorem code_eq (κ : State q) (v : Batch r q) (n : ℕ)
    (hq : q ≤ 11) (hi : i ≤ 7) (hd : d < 24) :
    key ((n:ℚ)/512) (children κ (origin r) v) = (⟨i,t⟩,d) ↔
      slotN κ v n = index i t d := by
  have bound := (child_shape κ (origin r) v 0).1
  have sz := (card_le_univ (group κ))
  rw [group_size,Fintype.card_fin] at sz
  simp only [cells,key,mem_product,mem_sigma,mem_range] at bound
  have tag : min 23 (logScore ((n:ℚ)/512)) = score n := by
    simpa only [Nat.cast_ofNat] using! congrArg (min 23) (logScore_ratio n 512)
  have := show score n ≤ 23 from min_le_left _ _
  simp only [key,tag,Prod.mk.injEq,Sigma.mk.injEq,heq_eq_eq,slotN,index]
  omega

theorem label_mass (hr : r.val < 2) (κ : State q) (v : Batch r q) (hq : q ≤ 11)
    (ha : 0 < population κ 0) (hi : i ≤ 7) (hd : d < 24) :
    let n := rankN U s κ v
    massAt k (⟨i,t⟩,d) (portion U s r κ (bundle (origin r) v)) (children κ (origin r) v) =
    (↑(if slotN κ v n = index i t d then Axis.weight k n else 0 : ℕ) : ℚ) / 512^k := by
  rw [massAt,portion_rank U s (by omega),if_pos (show live _ _ from Or.inl ha),share,(sizes hr).1]
  let n := rankN U s κ v
  change (if (n:ℚ)/↑(512:ℕ) ≠ 0 ∧ key ((n:ℚ)/↑(512:ℕ)) _ = _ then _ else _) = _
  simp only [Nat.cast_ofNat,code_eq κ v n hq hi hd]
  by_cases z : n = 0
  · simp [n] at z
    simp [n,z,Axis.weight]
  have nz : (n : ℚ)/512 ≠ 0 := div_ne_zero (by exact_mod_cast z) (by norm_num)
  simp only [and_iff_right nz]
  change (if slotN κ v n = _ then ((n:ℚ)/512)^k else 0) =
    (↑(if slotN κ v n = _ then Axis.weight k n else 0 : ℕ) : ℚ) / _
  rw [Axis.weight,if_neg z]
  split <;> simp [div_pow]

def den (q k : ℕ) := 512^k * 8192^q

theorem digit (hr : r.val < 2) (κ : State q) (hq : q ≤ 11)
    (ha : 0 < population κ 0) (hi : i ≤ 7) (hd : d < 24) (hk : k ≤ 2) :
    truncateCoeff (Live.coeff U s r (population κ 0) (population κ 1) k (⟨i,t⟩,d)) =
      End.field 164 (raw U s r κ k) (index i t d) * 2^176 / den q k := by
  have main : Live.coeff U s r (population κ 0) (population κ 1) k (⟨i,t⟩,d) =
      (End.field 164 (raw U s r κ k) (index i t d) : ℚ) / den q k := by
    rw [Live.coeff,← rankLaw_eq U s (by omega) κ,raw,base,
      End.field_sum _ _ _ _ (limit hr κ hq hk U s),umean,batch_card hr]
    simp only [label_mass hr κ _ hq ha hi hd,← sum_div,← Nat.cast_sum,den]
    rw [div_div]
    push_cast
    rfl
  rw [truncateCoeff,main,div_mul_eq_mul_div,← Nat.cast_ofNat (R := ℚ) (n := 2),
    ← Nat.cast_pow,← Nat.cast_mul,Nat.floor_div_eq_div]


/- Evaluate the same integer through the cumulative threshold law.
The polynomial factors over visitors after the exclusion set is fixed. -/
def mark (p : Pop) := (base ^ (24*p 0+288*p 2) : ℕ)
def weight (k n : ℕ) := base ^ score n * Axis.weight k n
def linear (c : Pop) := c 0 * base^24 + c 2 * base^288 + c 3
def atom (k : ℕ) (x : ℚ) (p : Pop) : ℚ := ↑(weight k ⌊x * 512⌋₊) * (mark p:ℚ)

theorem mark_add (p : Pop) (j : Fin 4) :
    mark (addClass p j) = mark p * (if j = 0 then base^24 else if j = 2 then base^288 else 1) := by
  unfold mark addClass
  split_ifs <;> first | rw [← pow_add]; congr 1; omega | rw [mul_one]; congr 1; omega

theorem factors_one (hr : r.val < 2) (c : Pop) (hc : c 1 = 0) (z : ℚ) (p : Pop) :
    applyCounts r c (fun u => z * (mark u:ℚ)) p =
      (↑(linear c)/8192*z) * (mark p:ℚ) := by
  rw [applyCounts,Fin.sum_univ_four,(sizes hr).2,hc,linear]
  simp only [mark_add]
  norm_num only [Fin.reduceEq,↓reduceIte]
  push_cast
  ring

theorem factors_many (hr : r.val < 2) (c : Pop) (hc : c 1 = 0) (z : ℚ) (n : ℕ) :
    (applyCounts r c)^[n] (fun u => z * (mark u:ℚ)) =
      fun p => ((↑(linear c)/8192)^n*z) * (mark p:ℚ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply',ih]
    funext p
    rw [factors_one hr c hc,pow_succ']; simp only [mul_assoc]

def atGrid (U : ℕ) (s : Bool) (r : Fin 15) (a b k : ℕ) (u w : Grid) (T : Finset ℕ) :=
  weight k (ranksBelow U s r u) *
    linear (counts U s (origin r) w T 0)^a * linear (counts U s (origin r) w T 1)^b

theorem grid_eq (U : ℕ) (s : Bool) (hr : r.val < 2) (ha : 0 < a) (b k : ℕ)
    (u w : Grid) (T : Finset ℕ) :
    factors U s (origin r) w T a b (fun p => atom k (gated U s r a u p) p) =
      (atGrid U s r a b k u w T : ℚ)/8192^(a+b) := by
  have gate (p : Pop) :
      ⌊gated U s r a u p * 512⌋₊ = ranksBelow U s r u := by
    rw [gated,if_pos (show live a p from Or.inl ha),share,(sizes hr).1,Nat.cast_ofNat,
      div_mul_cancel₀ _ (by norm_num),Nat.floor_natCast]
  simp only [atom,gate,factors]
  rw [factors_many hr _ (counts_one _ _ _ _ _ 1),factors_many hr _ (counts_one _ _ _ _ _ 0)]
  have z : mark 0 = 1 := by simp [mark]
  dsimp only
  rw [z,atGrid,pow_add,div_pow,div_pow]
  push_cast
  ring



theorem atom_eq (hr : r.val < 2) (κ : State q) (ha : 0 < population κ 0)
    (v : Batch r q) (U k : ℕ) (s : Bool) :
    atom k (portion U s r κ (bundle (origin r) v)) (children κ (origin r) v) =
      ↑(base ^ slotN κ v (rankN U s κ v) * Axis.weight k (rankN U s κ v)) := by
  rw [atom,portion_rank U s (by omega),if_pos (show live _ _ from Or.inl ha),share,(sizes hr).1,
    Nat.cast_ofNat,div_mul_cancel₀ _ (by norm_num),Nat.floor_natCast,← Nat.cast_mul]
  let p := children κ (origin r) v
  let n := rankN U s κ v
  change (↑(weight k n * mark p):ℚ) = ↑(base ^ index (p 0) (p 2) (score n) * Axis.weight k n)
  rw [weight,mark,mul_right_comm,← pow_add,index,
    show score n + (24*p 0+288*p 2) = 24*(p 0+12*p 2)+score n by omega]

theorem invert_div (C : Grid) (n : ℕ) (H : Grid → Grid → ℚ) (d : ℚ) :
    invert C n (fun u w => H u w / d) = invert C n H / d := by
  induction n generalizing H with
  | zero => rfl
  | succ n ih =>
    simp only [invert,← sub_div,← sum_div,← add_div]
    exact ih _

def transform (U : ℕ) (s : Bool) (r : Fin 15) (a b k : ℕ) :=
  invert (edge U s r) (roundL r.val) fun u w =>
    exclude (edge U s r) (origin r) w fun T => (atGrid U s r a b k u w T:ℚ)

theorem raw_eq (hr : r.val < 2) (κ : State (a+b)) (e : population κ = Axis.point a b)
    (ha : 0 < a) (U k : ℕ) (s : Bool) :
    (raw U s r κ k : ℚ) = transform U s r a b k := by
  have ha' : 0 < population κ 0 := by rw [e]; exact ha
  have eq := rankLaw_eq U s (show r.val < 14 by omega) κ (origin r) (atom k)
  rw [show population κ 0 = a by rw [e]; rfl,show population κ 1 = b by rw [e]; rfl,
    umean,batch_card hr,rankLaw] at eq
  simp only [atom_eq hr κ ha',← Nat.cast_sum,grid_eq U s hr ha] at eq
  have ex (u w : Grid) : exclude (edge U s r) (origin r) w
      (fun T => ↑(atGrid U s r a b k u w T) / 8192^(a+b)) =
      exclude (edge U s r) (origin r) w (fun T => (atGrid U s r a b k u w T:ℚ)) / 8192^(a+b) := by
    simp only [exclude,signedSum,← mul_div_assoc,← sum_div]
  simp only [ex,Nat.cast_pow,Nat.cast_ofNat] at eq
  rw [invert_div] at eq
  exact (div_left_inj' (by positivity : (8192:ℚ)^(a+b) ≠ 0)).mp eq



def own (U : ℕ) (s : Bool) (r : Fin 15) (w : Grid) : Pop :=
  fun i => ∑ x : Branch r, if Mean.nt r.val 0 (origin r).val x.val = i then
    ownerWeight U s (origin r) x w else 0
def away (r : Fin 15) (T : Finset ℕ) : Pop :=
  fun i => (univ.filter fun x : Branch r => x.val ∉ T ∧
    Mean.nt r.val 0 (origin r).val x.val = i).card
def visitors (r : Fin 15) (J : Finset ℕ) (b : ℕ) :=
  signedSum J fun K =>
    signedSum (K.biUnion (sibling (origin r))) fun T => (linear (away r T):ℚ)^b

theorem excluded (U : ℕ) (s : Bool) (hr : r.val < 2) (a b k : ℕ) (u w : Grid) :
    exclude (edge U s r) (origin r) w (fun T => (atGrid U s r a b k u w T:ℚ)) =
      (weight k (ranksBelow U s r u):ℚ) * linear (own U s r w)^a * 512^b *
        visitors r (restricted (edge U s r) w (roundL r.val)) b := by
  simp only [exclude,visitors,signedSum,mul_sum]
  refine sum_congr rfl fun K hK => ?_
  refine sum_congr rfl fun T hT => ?_
  have sub : T ⊆ forbidden U s (origin r) w := by
    intro x hx
    obtain ⟨j,hj,hx⟩ := mem_biUnion.mp (mem_powerset.mp hT hx)
    exact mem_biUnion.mpr ⟨j,mem_powerset.mp hK hj,hx⟩
  have ec : counts U s (origin r) w T 0 = own U s r w :=
    funext (owner_count U s (by omega) _ w T sub)
  have fc : linear (counts U s (origin r) w T 1) = 512 * linear (away r T) := by
    simp only [linear,foreign_count,(sizes hr).1,away]
    ring
  rw [atGrid,ec,fc,mul_pow]
  push_cast
  ring

def reduced (U : ℕ) (s : Bool) (r : Fin 15) (a b k : ℕ) :=
  invert (edge U s r) (roundL r.val) fun u w =>
    (weight k (ranksBelow U s r u) : ℚ) * linear (own U s r w)^a *
      visitors r (restricted (edge U s r) w (roundL r.val)) b

theorem transform_eq (U : ℕ) (s : Bool) (hr : r.val < 2) (a b k : ℕ) :
    transform U s r a b k = reduced U s r a b k * 512^b := by
  have mul (C : Grid) (n : ℕ) (H : Grid → Grid → ℚ) (d : ℚ) :
      invert C n (fun u w => H u w * d) = invert C n H * d := by
    induction n generalizing H with
    | zero => rfl
    | succ n ih =>
      simp only [invert,← sub_mul,← sum_mul,← add_mul]
      exact ih _
  rw [transform,reduced,← mul]
  apply congrArg (invert _ _)
  funext u w
  rw [excluded _ _ hr,mul_right_comm]

/-- Fixed data needed for a single book and one of the three moments. -/
def RowsOk (U : ℕ) (s : Bool) (r : Fin 15) (k l : ℕ) (law : Flow.Rows) :=
  ∀ a b, 0 < a → a < 8 → a+b ≤ l →
  ∃ x : ℕ, (x:ℚ) = reduced U s r a b k * 512^b ∧
    ∀ i t, 0 < i → i ≤ 7 → i+t ≤ a+b → ∀ d < 24,
      End.field 164 x (index i t d) * 2^176 / den (a+b) k =
        Radix.get (Radix.pick (i,t) (law.getD (12*a+b) [])) d

theorem digits {l : ℕ} {law : Flow.Rows} (hr : r.val < 2) (hk : k ≤ 2) (hl : l ≤ 11)
    (h : RowsOk U s r k l law) : Radix.HeadDigits U k s r l law := by
  intro a b ha ha' hm i t hi hi' ht d hd
  obtain ⟨x,xe,rd⟩ := h a b ha ha' hm
  obtain ⟨κ,e⟩ := Axis.state_exists a b
  have z : raw U s r κ k = x := by
    have := (raw_eq hr κ e ha U k s).trans (transform_eq U s hr a b k)
    exact Nat.cast_injective (R := ℚ) (this.trans xe.symm)
  have dg := digit (U := U) (s := s) (t := t) hr κ (hm.trans hl)
    (by rw [e]; exact ha) hi' hd hk
  rw [e,z] at dg
  exact dg.trans (rd i t hi hi' ht d hd)

theorem books (hk : k ≤ 2)
    (a : RowsOk 16 false 0 k 11 (Radix.book k).first)
    (b : RowsOk 16 false 1 k 7 (Radix.book k).raw)
    (c : RowsOk 16 true 1 k 7 (Radix.book k).synth)
    (d : RowsOk 32 false 1 k 7 (Radix.book k).wide) : Radix.FourBooks k :=
  ⟨digits (by decide) hk le_rfl a,digits (by decide) hk (by decide) b,
    digits (by decide) hk (by decide) c,digits (by decide) hk (by decide) d⟩


/- A forward difference of the score at each threshold replaces the
alternating sum over pairs of threshold vectors. The operation uses
signed integers, including on the faces of the bounding box. -/
def box (C : Grid) : ℕ → (Grid → ℤ) → ℤ
  | 0, f => f 0
  | n+1, f => ∑ i ∈ range (C n + 1), box C n (fun u => f (update u n i))

def delta (C : Grid) : ℕ → (Grid → ℤ) → Grid → ℤ
  | 0, f, _ => f 0
  | n+1, f, w => delta C n (fun u =>
      if w n = C n then f (update u n (w n))
      else f (update u n (w n)) - f (update u n (w n+1))) w

theorem delta_congr (C : Grid) (n : ℕ) (f : Grid → ℤ) (w v : Grid)
    (h : ∀ i < n, w i = v i) : delta C n f w = delta C n f v := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [delta,delta,h n (by omega)]
    exact ih _ (fun i hi => h i (by omega))

theorem invert_sum (C : Grid) (n m : ℕ) (H : ℕ → Grid → Grid → ℚ) :
    invert C n (fun v w => ∑ i ∈ range m, H i v w) =
      ∑ i ∈ range m, invert C n (H i) := by
  induction n generalizing H with
  | zero => rfl
  | succ n ih =>
    simp only [invert,← sum_sub_distrib]
    conv_lhs =>
      arg 3; ext u w
      arg 2; rw [sum_comm]
    simp only [← sum_add_distrib]
    exact ih _

theorem invert_box (C : Grid) (n : ℕ) (f g : Grid → ℤ) :
    invert C n (fun v w => (f v:ℚ) * g w) =
      ↑(box C n (fun w => delta C n f w * g w)) := by
  induction n generalizing f g with
  | zero => simp [invert,box,delta]
  | succ n ih =>
    let F (i : ℕ) (u : Grid) := if i = C n then f (update u n i)
      else f (update u n i) - f (update u n (i+1))
    let G (i : ℕ) (w : Grid) := g (update w n i)
    have step (u w : Grid) :
        (f (update u n (C n)):ℚ) * g (update w n (C n)) +
          ∑ i ∈ range (C n), ((f (update u n i):ℚ) * g (update w n i) -
            (f (update u n (i+1)):ℚ) * g (update w n i)) =
        ∑ i ∈ range (C n + 1), (F i u:ℚ) * G i w := by
      rw [sum_range_succ,add_comm]
      apply congrArg₂ (· + ·)
      · exact sum_congr rfl fun i hi => by
          simp only [F,G,if_neg (mem_range.mp hi).ne,Int.cast_sub,sub_mul]
      · simp [F,G]
    rw [invert,box]
    simp only [step,Int.cast_sum]
    rw [invert_sum]
    apply sum_congr rfl
    intro i _
    rw [ih (F i) (G i)]
    apply congrArg (Int.cast (R := ℚ))
    apply congrArg (box C n)
    funext w
    rw [delta,update_self,delta_congr C n _ (update w n i) w (fun x hx =>
      update_of_ne (show x ≠ n by omega) _ _)]

def visitorZ (r : Fin 15) (J : Finset ℕ) (b : ℕ) : ℤ :=
  ∑ K ∈ J.powerset, (-1:ℤ)^K.card *
    ∑ T ∈ (K.biUnion (sibling (origin r))).powerset,
      (-1:ℤ)^T.card * (linear (away r T):ℤ)^b

theorem visitors_eq (r : Fin 15) (J : Finset ℕ) (b : ℕ) :
    (visitorZ r J b : ℚ) = visitors r J b := by
  unfold visitorZ visitors signedSum
  push_cast
  rfl

def packed (U : ℕ) (s : Bool) (r : Fin 15) (a b k : ℕ) : ℤ :=
  let C := edge U s r
  let n := roundL r.val
  box C n fun w => delta C n (fun u => weight k (ranksBelow U s r u)) w *
    ((linear (own U s r w):ℤ)^a * visitorZ r (restricted C w n) b)

theorem packed_eq (U : ℕ) (s : Bool) (r : Fin 15) (a b k : ℕ) :
    (packed U s r a b k:ℚ) = reduced U s r a b k := by
  unfold packed reduced
  dsimp only
  rw [← invert_box]
  simp only [Int.cast_natCast,Int.cast_mul,Int.cast_pow,visitors_eq,mul_assoc]

theorem packed_nat (U : ℕ) (s : Bool) (hr : r.val < 2) (ha : 0 < a) (b k : ℕ) :
    ((packed U s r a b k).toNat : ℚ) = reduced U s r a b k := by
  obtain ⟨κ,e⟩ := Axis.state_exists a b
  have t := (raw_eq hr κ e ha U k s).trans (transform_eq U s hr a b k)
  have nn : (0:ℚ) ≤ reduced U s r a b k :=
    nonneg_of_mul_nonneg_left ((Nat.cast_nonneg _).trans t.le) (by positivity)
  rw [← packed_eq] at nn ⊢
  have hz : 0 ≤ packed U s r a b k := by exact_mod_cast nn
  rw [← Int.cast_natCast,Int.toNat_of_nonneg hz]

theorem rows_of_packed {l : ℕ} {law : Flow.Rows} (hr : r.val < 2)
    (h : ∀ a b, 0 < a → a < 8 → a+b ≤ l →
      ∀ i t, 0 < i → i ≤ 7 → i+t ≤ a+b → ∀ d < 24,
        End.field 164 ((packed U s r a b k).toNat * 512^b) (index i t d) * 2^176 / den (a+b) k =
          Radix.get (Radix.pick (i,t) (law.getD (12*a+b) [])) d) : RowsOk U s r k l law := by
  intro a b ha ha' hm
  refine ⟨(packed U s r a b k).toNat * 512^b,?_,h a b ha ha' hm⟩
  rw [Nat.cast_mul,Nat.cast_pow,packed_nat U s hr ha]
  norm_num

/- Group thresholds by the coordinates below their caps. One restricted
set gives one visitor polynomial for every threshold on that face.
The owner sum on the face is shared across all visitor loads. -/
def face (C : Grid) (J : Finset ℕ) : ℕ → (Grid → ℤ) → ℤ
  | 0, f => f 0
  | n+1, f => if n ∈ J then
      ∑ i ∈ range (C n), face C J n (fun u => f (update u n i))
    else face C J n (fun u => f (update u n (C n)))

theorem box_zero (C : Grid) (n : ℕ) : box C n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [box,ih]

theorem face_eq (C : Grid) (J : Finset ℕ) (n : ℕ) (f : Grid → ℤ) :
    face C J n f = box C n (fun w => if ∀ j < n, (j ∈ J ↔ w j < C j) then f w else 0) := by
  induction n generalizing f with
  | zero => simp [face,box]
  | succ n ih =>
    have e (i : ℕ) (u : Grid) :
        (∀ j < n+1, (j ∈ J ↔ update u n i j < C j)) ↔
          ((n ∈ J ↔ i < C n) ∧ ∀ j < n, (j ∈ J ↔ u j < C j)) := by
      constructor
      · intro h
        exact ⟨by simpa using h n (by omega),fun j hj => by
          simpa only [update_of_ne hj.ne] using h j (by omega)⟩
      · rintro ⟨h,t⟩ j hj
        rcases (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj)) with lt|rfl
        · rw [update_of_ne lt.ne]
          exact t _ lt
        · simpa using h
    rw [face,box,sum_range_succ]
    simp only [e]
    by_cases hn : n ∈ J
    · simp only [hn,if_true,true_iff,lt_self_iff_false,false_and,if_false,box_zero,add_zero]
      refine sum_congr rfl ?_
      intro i hi
      simpa only [mem_range.mp hi,true_and] using ih (fun u => f (update u n i))
    · have z (i : ℕ) (hi : i ∈ range (C n)) :
          box C n (fun u => if ((n ∈ J ↔ i < C n) ∧ ∀ j < n, (j ∈ J ↔ u j < C j))
            then f (update u n i) else 0) = 0 := by simp [hn,mem_range.mp hi,box_zero]
      rw [sum_eq_zero z,zero_add,if_neg hn]
      simpa only [hn,lt_self_iff_false,iff_self,true_and] using ih (fun u => f (update u n (C n)))

theorem box_sum_mul {α : Type} (C : Grid) (n : ℕ) (S : Finset α)
    (F : α → Grid → ℤ) (g : α → ℤ) :
    (∑ j ∈ S, box C n (F j) * g j) = box C n (fun w => ∑ j ∈ S, F j w * g j) := by
  induction n generalizing F with
  | zero => rfl
  | succ n ih =>
    simp only [box,sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => ih fun j w => F j (update w n i)

def ownersZ (U : ℕ) (s : Bool) (r : Fin 15) (a k : ℕ) (J : Finset ℕ) : ℤ :=
  let C := edge U s r
  let n := roundL r.val
  face C J n fun w => delta C n (fun u => weight k (ranksBelow U s r u)) w *
    (linear (own U s r w):ℤ)^a

theorem packed_faces (U : ℕ) (s : Bool) (r : Fin 15) (a b k : ℕ) :
    packed U s r a b k = ∑ J ∈ (range (roundL r.val)).powerset,
      ownersZ U s r a k J * visitorZ r J b := by
  unfold packed ownersZ
  dsimp only
  simp only [face_eq]
  rw [box_sum_mul]
  apply congrArg (box _ _)
  funext w
  let C := edge U s r
  let n := roundL r.val
  have sub : restricted C w n ∈ (range n).powerset := mem_powerset.mpr (filter_subset _ _)
  rw [sum_eq_single_of_mem _ sub]
  · have h : ∀ j < n, (j ∈ restricted C w n ↔ w j < C j) :=
      fun j hj => by simp [restricted,hj]
    rw [if_pos h,mul_assoc]
  · intro J hJ ne
    have h : ¬ ∀ j < n, (j ∈ J ↔ w j < C j) := by
      intro yes
      apply ne
      ext j
      by_cases hj : j < n
      · simp [restricted,hj,yes j hj]
      · have : j ∉ J := fun m => hj (mem_range.mp (mem_powerset.mp hJ m))
        simp [restricted,hj,this]
    rw [if_neg h,zero_mul]

end
end Pair54.Row.Live.Poly
