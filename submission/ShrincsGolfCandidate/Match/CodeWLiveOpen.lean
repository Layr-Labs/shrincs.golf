-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.Match.CodeWLiveColumn

/-! Average the four rank tests conditional on the same visitor leaves.
Only the exact owners use ranks. Both paths still see the entire set of
opened siblings. Use the same positive-product event for either moment. -/
namespace Pair54.Row.Live.Pairs.Early
open ShrincsGolfCandidate.CodeW Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 800000
variable {q k : ℕ} {r : Fin 15}

abbrev Marks (q : ℕ) (r : Fin 15) := Fin q → Slot r
abbrev Leaves (q : ℕ) (r : Fin 15) := Fin q → Branch r

def testAt (k : ℕ) (x : ℚ) : ℚ := if k = 0 then (if x = 0 then 0 else 1) else x

theorem test_mul (k : ℕ) (x y : ℚ) : testAt k (x*y) = testAt k x * testAt k y := by
  by_cases h : k = 0 <;> by_cases a : x = 0 <;> by_cases b : y = 0 <;> simp [testAt,h,a,b]

def atLeaf (s : Bool) (k : ℕ) (κ : State q) (l : Branch r) (z : Leaves q r)
    (b : Marks q r) := testAt k (portion 16 s r κ (l,z,b))

theorem depends (s : Bool) (k : ℕ) (κ : State q) (l : Branch r) (z : Leaves q r)
    {b c : Marks q r} (h : ∀ i, κ i = 0 → b i = c i) :
    atLeaf s k κ l z b = atLeaf s k κ l z c := by
  classical
  unfold atLeaf portion
  congr 1
  apply umean_congr
  intro a
  refine if_congr ?_ rfl rfl
  unfold accepts
  dsimp only
  refine and_congr Iff.rfl (forall_congr' fun j => forall_congr' fun _ =>
    or_congr (exists_congr fun i => and_congr_right fun hi => ?_) Iff.rfl)
  rw [h i hi]

theorem independent {A : Type} [Fintype A] (κ η : State q)
    (hd : ∀ i, κ i = 0 → η i ≠ 0) (f g : (Fin q → A) → ℚ)
    (hf : ∀ x y, (∀ i, κ i = 0 → x i = y i) → f x = f y)
    (hg : ∀ x y, (∀ i, η i = 0 → x i = y i) → g x = g y) :
    umean _ (fun x => f x * g x) = umean _ f * umean _ g := by
  let swap := fun x : (Fin q → A) × (Fin q → A) =>
    ((fun i => if κ i = 0 then x.1 i else x.2 i),
     (fun i => if κ i = 0 then x.2 i else x.1 i))
  have inv : Function.Involutive swap := by
    intro x
    ext i <;> by_cases h : κ i = 0 <;> simp [swap,h]
  let e := inv.toPerm
  have E := umean_equiv e (fun x => f x.1 * g x.1)
  have he (x) : f (e x).1 * g (e x).1 = f x.1 * g x.2 := by
    apply congrArg₂ (· * ·)
    · apply hf
      intro i hi
      exact if_pos hi
    · apply hg
      intro i hi
      exact if_neg (fun h => hd i h hi)
  simp_rw [he] at E
  rw [umean_prod_mul,umean_prod] at E
  by_cases ha : Nonempty (Fin q → A)
  · simpa only [umean_const] using E.symm
  · have : IsEmpty (Fin q → A) := not_nonempty_iff.mp ha
    simp [umean]

def average (s : Bool) (k : ℕ) (κ : State q) (l : Branch r) (z : Leaves q r) :=
  umean _ (atLeaf s k κ l z)

theorem pair_average (s t : Bool) (k : ℕ) (κ η : State q)
    (hd : ∀ i, κ i = 0 → η i ≠ 0) (l : Branch r) (z : Leaves q r) :
    umean (Marks q r) (fun b => atLeaf s k κ l z b * atLeaf t k η l z b) =
    average s k κ l z * average t k η l z :=
  independent κ η hd _ _ (fun _ _ => depends _ _ _ _ _) (fun _ _ => depends _ _ _ _ _)

theorem mean_all {A : Type} [Fintype A] [Nonempty A] (I : Finset (Fin q))
    (p : Fin q → A → Prop) [∀ i, DecidablePred (p i)] :
    umean (Fin q → A) (fun v => if ∀ i ∈ I, p i (v i) then (1:ℚ) else 0) =
    ∏ i ∈ I, umean A (fun x => if p i x then 1 else 0) := by
  classical
  let f (i : Fin q) (x : A) := if i ∈ I then (if p i x then (1:ℚ) else 0) else 1
  have E : umean (Fin q → A) (fun v => ∏ i, f i (v i)) = ∏ i, umean A (f i) := by
    unfold umean
    rw [prod_div_distrib, prod_univ_sum, Fintype.piFinset_univ, Fintype.card_fun,
      prod_const, card_univ]
    push_cast
    rfl
  have a (v : Fin q → A) : (∏ i, f i (v i)) = if ∀ i ∈ I, p i (v i) then 1 else 0 := by
    simp only [f,← prod_filter,filter_mem_eq_inter,univ_inter,prod_boole]
    split <;> rfl
  have b (i : Fin q) : umean A (f i) =
      if i ∈ I then umean A (fun x => if p i x then 1 else 0) else 1 := by
    by_cases h : i ∈ I <;> simp only [f,h,if_true,if_false,umean_const]
  simpa only [a,b,← prod_filter,filter_mem_eq_inter,univ_inter] using E

def full (κ : State q) (l : Branch r) (z : Leaves q r) : Finset ℕ := by
  classical
  exact (range (roundL r.val)).filter fun j =>
    ∀ x ∈ sibling l j, ∃ i, κ i ≤ 1 ∧ (z i).val = x

theorem mask_eq (κ : State q) (l : Branch r) (z : Leaves q r) (b : Marks q r) (C w : Grid) :
    (∀ j ∈ restricted C w (roundL r.val),
      ¬∀ x ∈ sibling l j, covers κ (fun i => (z i,b i)) x) ↔
    Disjoint (restricted C w (roundL r.val)) (full κ l z) := by
  classical
  rw [disjoint_left]
  exact ⟨fun h j hj h' => h j hj (mem_filter.mp h').2,
    fun h j hj h' => h hj (mem_filter.mpr ⟨(mem_filter.mp hj).1,h'⟩)⟩

open Classical in
theorem fit_count (s : Bool) (hr : r.val < 14) (l x : Branch r) (w : Grid) :
    umean (Slot r) (fun a => if fitsOwner 16 s l w (x,a) then 1 else 0) =
      (ownerWeight 16 s l x w : ℚ) / Fintype.card (Slot r) := by
  by_cases h : x.val ∈ forbidden 16 s l w <;>
    simp [umean,fits_prefix 16 s hr,ownerWeight,h,ranksBelow,sum_boole]

open Classical in
theorem fixed_cdf (s : Bool) (hr : r.val < 14) (κ : State q) (l : Branch r) (z : Leaves q r)
    (w : Grid) (a : ℚ) :
    umean (Marks q r) (fun b =>
      if ∀ j < roundL r.val, threshold 16 s κ l (fun i => (z i,b i)) j ≤ w j then a else 0) =
    if Disjoint (restricted (edge 16 s r) w (roundL r.val)) (full κ l z) then
      a * ∏ i ∈ layer κ 0, ((ownerWeight 16 s l (z i) w : ℚ) / Fintype.card (Slot r))
    else 0 := by
  let _ : NeZero (if r.val < 14 then 1 else 4) := ⟨by split <;> decide⟩
  let _ : NeZero (if r.val < 2 then 512 else 255) := ⟨by split <;> decide⟩
  simp only [threshold_cdf,mask_eq]
  split
  next h =>
    simp only [h,true_and]
    have e := mean_all (layer κ 0) (fun i a => fitsOwner 16 s l w (z i,a))
    simp only [fit_count s hr] at e
    rw [← e,← umean_mul_left]
    apply umean_congr
    intro b
    simp only [layer,mem_filter,mem_univ,true_and,mul_ite,mul_one,mul_zero]
  next h => simp only [h,false_and,if_false,umean_const]

def conditionalRank (s : Bool) (k : ℕ) (κ : State q) (l : Branch r) (z : Leaves q r) :=
  invert (edge 16 s r) (roundL r.val) fun v w =>
    if Disjoint (restricted (edge 16 s r) w (roundL r.val)) (full κ l z) then
      testAt k (share 16 s r v) *
        ∏ i ∈ layer κ 0, ((ownerWeight 16 s l (z i) w : ℚ) / Fintype.card (Slot r))
    else 0

theorem average_eq (s : Bool) (k : ℕ) (hr : r.val < 14) (κ : State q)
    (hit : ∃ i, κ i = 0) (l : Branch r) (z : Leaves q r) :
    average s k κ l z = conditionalRank s k κ l z := by
  classical
  let V := fun (b : Marks q r) i => (z i,b i)
  let H := fun (b : Marks q r) (v w : Grid) =>
    if ∀ j < roundL r.val, threshold 16 s κ l (V b) j ≤ w j then testAt k (share 16 s r v) else 0
  have E (b : Marks q r) :
      atLeaf s k κ l z b = invert (edge 16 s r) (roundL r.val) (H b) := by
    have e := invert_at (edge 16 s r) (threshold 16 s κ l (V b)) (roundL r.val)
      (fun j _ => threshold_le _ _ _ _ _ j) (fun v => testAt k (share 16 s r v))
    rw [share_restrict] at e
    change testAt k (portion 16 s r κ (bundle l (V b))) = _
    rw [portion_rank 16 s hr,if_pos ((live_iff κ l (V b)).mpr (.inl hit))]
    exact e.symm
  unfold average conditionalRank
  rw [funext E]
  rw [invert_mean]
  exact congrArg _ (funext fun v => funext fun w => fixed_cdf s hr κ l z w _)

/- With target leaf zero, only the first differing bit can affect the
rank cut. The five classes have sizes 8, 4, 2, 1, 1 in that order. -/
def depth (x : ℕ) : Fin 5 :=
  if 8 ≤ x then 0 else if 4 ≤ x then 1 else if 2 ≤ x then 2 else if 1 ≤ x then 3 else 4

def face (d : Fin 5) : ℕ := ![8,4,2,1,0] d

theorem length_four (hr : r.val < 2) : roundL r.val = 4 := by
  have : r.val = 0 ∨ r.val = 1 := by omega
  rcases this with h|h <;> rw [h] <;> rfl

def exemplar (hr : r.val < 2) (d : Fin 5) : Branch r :=
  ⟨face d,by
    rw [if_pos (by omega : r.val < 14),length_four hr]
    fin_cases d <;> decide⟩

theorem path_class {x : ℕ} (h : x < 16) (j : ℕ) :
    agr 4 j 0 x ↔ agr 4 j 0 (face (depth x)) := by
  have step : ∀ a : Fin 16, ∀ b : Fin 5,
      (0 / 2^b.val = a.val / 2^b.val ↔ 0 / 2^b.val = face (depth a.val) / 2^b.val) := by
    decide +kernel
  exact step ⟨x,h⟩ ⟨4-j,by omega⟩

theorem weight_class (s : Bool) (hr : r.val < 2) (x : Branch r) (w : Grid) :
    ownerWeight 16 s (origin r) x w =
    ownerWeight 16 s (origin r) (exemplar hr (depth x.val)) w := by
  have hx := branch_lt (by omega : r.val < 14) x
  conv at hx => rhs; rw [length_four hr]
  have hm : x.val ∈ forbidden 16 s (origin r) w ↔
      (exemplar hr (depth x.val)).val ∈ forbidden 16 s (origin r) w := by
    have hu := branch_lt (by omega : r.val < 14) (exemplar hr (depth x.val))
    conv at hu => rhs; rw [length_four hr]
    simp only [forbidden,mem_biUnion,sibling,mem_filter,mem_range,length_four hr,hx,hu,
      true_and,origin]
    exact exists_congr fun j => and_congr_right fun _ =>
      and_congr (path_class hx j) (not_congr (path_class hx (j+1)))
  have hp : prefixGrid 16 s (origin r) x w =
      prefixGrid 16 s (origin r) (exemplar hr (depth x.val)) w := by
    funext j
    simp only [prefixGrid,origin,length_four hr]
    exact if_congr (and_congr (path_class hx j) (path_class hx (j+1))) rfl rfl
  unfold ownerWeight
  exact if_congr hm rfl (congrArg _ hp)

abbrev Shape := Fin 5 → ℕ
def shape (κ : State q) (z : Leaves q r) : Shape :=
  fun d => ((layer κ 0).filter fun i => depth (z i).val = d).card

def price (s : Bool) (k : ℕ) (hr : r.val < 2) (m : Finset ℕ) (n : Shape) :=
  invert (edge 16 s r) 4 fun v w =>
    if Disjoint (restricted (edge 16 s r) w 4) m then
      testAt k (share 16 s r v) *
        ∏ d, ((ownerWeight 16 s (origin r) (exemplar hr d) w : ℚ) / 512) ^ n d
    else 0

theorem shape_price (s : Bool) (k : ℕ) (hr : r.val < 2) (κ : State q)
    (hit : ∃ i, κ i = 0) (z : Leaves q r) :
    average s k κ (origin r) z =
    price s k hr (full κ (origin r) z) (shape κ z) := by
  rw [average_eq s k (by omega) κ hit,conditionalRank,price,length_four hr]
  congr 1
  funext v w
  refine if_congr Iff.rfl (congrArg (testAt k (share 16 s r v) * ·) ?_) rfl
  have hcard : Fintype.card (Slot r) = 512 := by
    unfold Slot
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,if_pos hr,
      if_pos (by omega : r.val < 14)]
  rw [hcard,Nat.cast_ofNat,← prod_fiberwise (layer κ 0) (fun i => depth (z i).val)]
  apply prod_congr rfl
  intro d _
  unfold shape
  rw [← prod_const]
  apply prod_congr rfl
  intro i hi
  rw [weight_class s hr,(mem_filter.mp hi).2]

def axis (hr : r.val < 14) (l : Branch r) : Equiv.Perm (Leaves q r) :=
  let f := fun (z : Leaves q r) i =>
    (⟨(z i).val ^^^ l.val,by
      simp only [if_pos hr]
      exact Nat.xor_lt_two_pow (branch_lt hr (z i)) (branch_lt hr l)⟩ : Branch r)
  have e : Function.Involutive f := by
    intro z
    funext i
    exact Fin.ext (by simp [f,Nat.xor_assoc])
  e.toPerm

def flat (hr : r.val < 14) (d : Sample q r) : Sample q r :=
  (origin r, axis hr d.1 d.2.1,d.2.2)

theorem flat_portion (s : Bool) (hr : r.val < 14) (κ : State q) (d : Sample q r) :
    portion 16 s r κ (flat hr d) = portion 16 s r κ d := by
  let v := fun i => (d.2.1 i,d.2.2 i)
  change portion 16 s r κ (bundle (origin r) (translateBatch hr d.1 q v)) =
    portion 16 s r κ (bundle d.1 v)
  rw [portion_rank 16 s hr,portion_rank 16 s hr,translate_children,translate_threshold]

theorem flat_next (hr : r.val < 14) (κ : State q) (d : Sample q r) :
    nextState r κ (flat hr d) = nextState r κ d := by
  simp only [nextState,if_pos hr]
  funext i
  exact (next_zero r.val (κ i) d.1.val (d.2.1 i).val).symm

theorem flat_mean (hr : r.val < 14) (f : Sample q r → ℚ) :
    umean (Sample q r) (fun d => f (flat hr d)) =
      umean (Leaves q r) fun z => umean (Marks q r) fun b => f (origin r,z,b) := by
  let _ : Nonempty (Branch r) := ⟨origin r⟩
  rw [umean_prod]
  refine Eq.trans ?_ (umean_const (Branch r) _)
  apply umean_congr
  intro l
  rw [umean_prod]
  exact umean_equiv (axis hr l) (fun z => umean (Marks q r) fun b => f (origin r,z,b))

theorem exchange {A B : Type} [Fintype A] [Fintype B] (f : A → B → ℚ) :
    (umean A fun a => umean B (f a)) = umean B fun b => umean A fun a => f a b := by
  unfold umean
  simp only [← sum_div,div_div]
  rw [sum_comm,mul_comm]

abbrev Start (q : ℕ) := Fin q → Fin 16
abbrev FilterAt (q : ℕ) := Start q → Leaves q 0 → Leaves q 1 → Bool

def keep (f : FilterAt q) (s t : Bool) (x : Draw q) :=
  f x.1 (flat (by decide) x.2.1).2.1 (flat (by decide) x.2.2).2.1 &&
    decide (product s t x ≠ 0)

def reward {q : ℕ} (k a j : ℕ) (p : Pop) :=
  if p 0 = a then
    if k = 0 then (row q 0 j p : ℚ) + Clip.err else (row q 2 j p : ℚ)
  else 0

def trial (f : FilterAt q) (s t : Bool) (k a j : ℕ) (x : Draw q) :=
  if f x.1 x.2.1.2.1 x.2.2.2.1 then
    testAt k (product s t x) * reward (q := q) k a j (state x)
  else 0

theorem flat_trial (f : FilterAt q) (s t : Bool) (k a j : ℕ) (x : Draw q) :
    moment (keep f s t) s t k a j x =
    trial f s t k a j (x.1,flat (by decide) x.2.1,flat (by decide) x.2.2) := by
  let y : Draw q := (x.1,flat (by decide) x.2.1,flat (by decide) x.2.2)
  have he : product s t y = product s t x := by
    simp only [product,y,head,flat_portion,flat_next]
  have hs : state y = state x := by
    simp only [state,y,middle,flat_next]
  change _ = trial f s t k a j y
  rw [trial,he,hs]
  simp only [moment,keep,Bool.and_eq_true,decide_eq_true_eq,reward,testAt,y]
  split_ifs <;> simp_all

theorem flat_pooled (f : FilterAt q) (s t : Bool) (k a j : ℕ) :
    pooled (keep f s t) s t k a j =
      umean (Start q) fun v =>
      umean (Leaves q 0) fun z =>
      umean (Leaves q 1) fun y =>
      umean (Marks q 0) fun b =>
      umean (Marks q 1) fun c =>
        trial f s t k a j (v,(origin 0,z,b),(origin 1,y,c)) := by
  rw [pooled,umean_prod]
  apply umean_congr
  intro v
  rw [umean_prod]
  simp only [flat_trial]
  rw [flat_mean (by decide : (0 : Fin 15).val < 14)
    (fun d => umean (Sample q 1) fun e => trial f s t k a j (v,d,flat (by decide) e))]
  apply umean_congr
  intro z
  conv => rhs; rw [exchange]
  apply umean_congr
  intro b
  exact flat_mean _ (fun e => trial f s t k a j (v,(origin 0,z,b),e))

def child (κ : State q) (z : Leaves q r) : State q :=
  fun i => Mean.nt r.val (κ i) 0 (z i).val

def left (v : Start q) := initial (0,v)
def right (v : Start q) := initial (2,v)

theorem origin_distinct (v : Start q) (i : Fin q) : left v i = 0 → right v i ≠ 0 := by
  have E : ∀ a : Fin 16, Mean.clsN 0 a.val 0 = 0 → Mean.clsN 0 a.val 2 ≠ 0 := by decide
  exact E (v i)

theorem child_hits (v : Start q) (z : Leaves q 0) (i : Fin q) :
    (child (left v) z i = 0 ↔ left v i = 0 ∧ (z i).val = 0) ∧
    (child (right v) z i = 0 ↔ right v i = 0 ∧ (z i).val = 0) ∧
    (child (left v) z i ≤ 1 ↔ child (right v) z i ≤ 1) := by
  have E : ∀ a b : Fin 16,
      let u := Mean.clsN 0 a.val 0
      let w := Mean.clsN 0 a.val 2
      (Mean.nt 0 u 0 b.val = 0 ↔ u = 0 ∧ b.val = 0) ∧
      (Mean.nt 0 w 0 b.val = 0 ↔ w = 0 ∧ b.val = 0) ∧
      (Mean.nt 0 u 0 b.val ≤ 1 ↔ Mean.nt 0 w 0 b.val ≤ 1) := by decide +kernel
  exact E (v i) (z i)

theorem child_distinct (v : Start q) (z : Leaves q 0) (i : Fin q) :
    child (left v) z i = 0 → child (right v) z i ≠ 0 :=
  fun a b => origin_distinct v i ((child_hits v z i).1.mp a).1 ((child_hits v z i).2.1.mp b).1

def shared (v : Start q) (z : Leaves q 0) (y : Leaves q 1) :=
  full (child (left v) z) (origin 1) y

theorem shared_eq (v : Start q) (z : Leaves q 0) (y : Leaves q 1) :
    full (child (right v) z) (origin 1) y = shared v z y := by
  classical
  unfold shared full
  apply filter_congr
  intro j _
  exact forall_congr' fun x => forall_congr' fun _ =>
    exists_congr fun i => and_congr (child_hits v z i).2.2.symm Iff.rfl

def weight (s t : Bool) (k : ℕ) (κ η : State q) (z : Leaves q r) :=
  average s k κ (origin r) z * average t k η (origin r) z

def finalPop (v : Start q) (z : Leaves q 0) (y : Leaves q 1) :=
  population (child (child (left v) z) y)

theorem reduce_trial (f : FilterAt q) (s t : Bool) (k a j : ℕ) (v : Start q)
    (z : Leaves q 0) (y : Leaves q 1) :
    (umean (Marks q 0) fun b => umean (Marks q 1) fun c =>
      trial f s t k a j (v,(origin 0,z,b),(origin 1,y,c))) =
    if f v z y then
      weight s t k (left v) (right v) z *
      weight s t k (child (left v) z) (child (right v) z) y *
      reward (q := q) k a j (finalPop v z y)
    else 0 := by
  by_cases h : f v z y = true
  · simp only [trial,h,if_true]
    let F (b : Marks q 0) := atLeaf s k (left v) (origin 0) z b *
      atLeaf t k (right v) (origin 0) z b
    let G (c : Marks q 1) := atLeaf s k (child (left v) z) (origin 1) y c *
      atLeaf t k (child (right v) z) (origin 1) y c
    have e (b : Marks q 0) (c : Marks q 1) :
        testAt k (product s t (v,(origin 0,z,b),(origin 1,y,c))) = F b * G c := by
      simp only [product,head,test_mul]
      exact mul_mul_mul_comm _ _ _ _
    simp only [e]
    change (umean _ fun b => umean _ fun c =>
      F b * G c * reward (q := q) k a j (finalPop v z y)) = _
    simp only [umean_mul_right,umean_mul_left]
    rw [show umean _ F = _ from pair_average s t k _ _ (origin_distinct v) (origin 0) z,
      show umean _ G = _ from pair_average s t k _ _ (child_distinct v z) (origin 1) y]
    rfl
  · simp [trial,h,umean_const]

/- Only exact owners can be in a round-zero group for this width.
A complete restricted sibling therefore already forces a zero factor. -/
theorem first_group (v : Start q) (u : Fin 16) (i : Fin q) :
    initial (u,v) i ≤ 1 → initial (u,v) i = 0 := by
  have E : ∀ a b : Fin 16, Mean.clsN 0 a.val b.val ≤ 1 → Mean.clsN 0 a.val b.val = 0 := by
    decide +kernel
  exact E (v i) u

theorem blocked (s : Bool) (hr : r.val < 2) (u : Branch r) (w : Grid) {j : ℕ}
    (hj : j ∈ restricted (edge 16 s r) w 4) (hx : u.val ∈ sibling (origin r) j) :
    ownerWeight 16 s (origin r) (exemplar hr (depth u.val)) w = 0 := by
  have bad : u.val ∈ forbidden 16 s (origin r) w := by
    unfold forbidden
    apply mem_biUnion.mpr
    exact ⟨j,by simpa only [length_four hr] using hj,hx⟩
  rw [← weight_class,ownerWeight,if_pos bad]

theorem first_mask (s : Bool) (k : ℕ) (v : Start q) (u : Fin 16) (z : Leaves q 0)
    (hit : ∃ i, initial (u,v) i = 0) :
    average s k (initial (u,v)) (origin 0) z =
    price s k (r := 0) (by decide) ∅ (shape (initial (u,v)) z) := by
  classical
  let κ := initial (u,v)
  have he : price s k (r := 0) (by decide) (full κ (origin 0) z) (shape κ z) =
      price s k (r := 0) (by decide) ∅ (shape κ z) := by
    unfold price
    apply congrArg (invert (edge 16 s 0) 4)
    funext a w
    rw [if_pos (disjoint_empty_right _)]
    split
    · rfl
    next h =>
      obtain ⟨j,hj,hfull⟩ := not_disjoint_iff.mp h
      have j4 := mem_range.mp (mem_filter.mp hj).1
      have ne : ∀ i : Fin 4, (sibling (origin 0) i.val).Nonempty := by
        unfold sibling
        simp only [Finset.Nonempty,mem_filter,mem_range]
        intro i
        refine ⟨face i.castSucc,?_⟩
        fin_cases i <;> decide
      obtain ⟨x,hx⟩ := ne ⟨j,j4⟩
      obtain ⟨i,hi,ex⟩ := (mem_filter.mp hfull).2 x hx
      have zero := blocked s (r := 0) (by decide) (z i) w hj (by rw [ex]; exact hx)
      have pos : shape κ z (depth (z i).val) ≠ 0 :=
        card_ne_zero.mpr ⟨i,mem_filter.mpr
          ⟨mem_filter.mpr ⟨mem_univ _,first_group v u i hi⟩,rfl⟩⟩
      symm
      apply mul_eq_zero_of_right
      exact prod_eq_zero (mem_univ (depth (z i).val)) (by simp only [zero,Nat.cast_zero,zero_div,zero_pow pos])
  exact (shape_price s k (by decide) _ hit z).trans he

def active (v : Start q) (z : Leaves q 0) :=
  (∃ i, child (left v) z i = 0) ∧ (∃ i, child (right v) z i = 0)

open Classical in
def cut (m n : ℕ) : FilterAt q := fun v z y =>
  decide (active v z ∧ (layer (left v) 0).card ≤ m ∧ (layer (right v) 0).card ≤ m ∧
    (group (child (left v) z)).card ≤ n ∧
    finalPop v z y 0 + finalPop v z y 1 ≤ n)

def leading (s : Bool) (k : ℕ) (κ : State q) (z : Leaves q 0) :=
  price s k (r := 0) (by decide) ∅ (shape κ z)

def second (s : Bool) (k : ℕ) (κ : State q) (z : Leaves q 0) (y : Leaves q 1) (m : Finset ℕ) :=
  price s k (r := 1) (by decide) m (shape (child κ z) y)

def heads (s t : Bool) (k : ℕ) (v : Start q) (z : Leaves q 0) (y : Leaves q 1) :=
  let m := shared v z y
  leading s k (left v) z * leading t k (right v) z *
    (second s k (left v) z y m * second t k (right v) z y m)

theorem heads_eq (s t : Bool) (k : ℕ) (v : Start q) (z : Leaves q 0) (y : Leaves q 1)
    (h : active v z) :
    weight s t k (left v) (right v) z *
      weight s t k (child (left v) z) (child (right v) z) y = heads s t k v z y := by
  obtain ⟨hl,hr⟩ := h
  have l : ∃ i, left v i = 0 := hl.imp fun i e => ((child_hits v z i).1.mp e).1
  have u : ∃ i, right v i = 0 := hr.imp fun i e => ((child_hits v z i).2.1.mp e).1
  unfold weight
  rw [shape_price (r := 1) s k (by decide) _ hl,shape_price (r := 1) t k (by decide) _ hr,shared_eq]
  unfold left right
  rw [first_mask s k v 0 z l,first_mask t k v 2 z u]
  rfl

/- A visitor has 16 starting positions and two normalized four-bit
leaves. Use one function on the visitor index set for all three fields. -/
abbrev Visit := Fin 16 × Branch 0 × Branch 1
def columns (q : ℕ) : (Fin q → Visit) ≃ Start q × Leaves q 0 × Leaves q 1 :=
  (Equiv.arrowProdEquivProdArrow (Fin q) (fun _ => Fin 16)
    (fun _ => Branch 0 × Branch 1)).trans
    (Equiv.prodCongr (Equiv.refl _) (Equiv.arrowProdEquivProdArrow
      (Fin q) (fun _ => Branch 0) (fun _ => Branch 1)))

def value (m n : ℕ) (s t : Bool) (k : ℕ) (x : Fin q → Visit) :=
  let v := columns q x
  if cut m n v.1 v.2.1 v.2.2 then heads s t k v.1 v.2.1 v.2.2 else 0

def pop (x : Fin q → Visit) :=
  let v := columns q x
  finalPop v.1 v.2.1 v.2.2

open Classical in
theorem pooled_eq (m n : ℕ) (s t : Bool) (k a j : ℕ) :
    pooled (keep (cut m n : FilterAt q) s t) s t k a j =
      umean (Fin q → Visit) fun x =>
        value m n s t k x * reward (q := q) k a j (pop x) := by
  rw [flat_pooled]
  let g := fun v : Start q × Leaves q 0 × Leaves q 1 =>
    (if cut m n v.1 v.2.1 v.2.2 then heads s t k v.1 v.2.1 v.2.2 else 0) *
    reward (q := q) k a j (finalPop v.1 v.2.1 v.2.2)
  refine Eq.trans ?_ (umean_equiv (columns q) g).symm
  rw [umean_prod]
  apply umean_congr
  intro v
  rw [umean_prod]
  refine umean_congr fun z => umean_congr fun y => ?_
  rw [reduce_trial]
  dsimp only [g]
  split
  next h =>
    have h' := h
    rw [cut,decide_eq_true_eq] at h'
    rw [heads_eq _ _ _ _ _ _ h'.1]
  · rw [zero_mul]

def stateWeight (m n : ℕ) (s t : Bool) (k a b h : ℕ) (x : Fin q → Visit) :=
  if pop x 0 = a ∧ pop x 1 = b ∧ pop x 2 = h then value m n s t k x else 0

def count (q m n : ℕ) (s t : Bool) (k a b h : ℕ) :=
  ∑ x : Fin q → Visit, stateWeight m n s t k a b h x

def coeff (q k a b h j : ℕ) :=
  let p := Radix.state4 a b h (q-a-b-h)
  if k = 0 then row q 0 j p + Clip.err else row q 2 j p

open Classical in
theorem expand (m n : ℕ) (s t : Bool) (k a j : ℕ) (x : Fin q → Visit) :
    value m n s t k x * reward (q := q) k a j (pop x) =
    ∑ b ∈ range (n+1-a), ∑ h ∈ range (q+1-a-b),
      stateWeight m n s t k a b h x * (coeff q k a b h j : ℚ) := by
  by_cases ha : pop x 0 = a
  case neg => simp [reward,stateWeight,ha]
  by_cases he : value m n s t k x = 0
  · simp [he,stateWeight]
  have hw : pop x 0 + pop x 1 ≤ n := by
    unfold value at he
    dsimp only at he
    split at he
    next ht =>
      rw [cut,decide_eq_true_eq] at ht
      exact ht.2.2.2.2
    exact False.elim (he rfl)
  have hl : load (pop x) = q := population_load _
  rw [load,Fin.sum_univ_four] at hl
  have hp : Radix.state4 a (pop x 1) (pop x 2) (q-a-pop x 1-pop x 2) = pop x := by
    funext i
    fin_cases i
    · exact ha.symm
    · rfl
    · rfl
    · change q-a-pop x 1-pop x 2 = pop x 3
      omega
  rw [sum_eq_single_of_mem (pop x 1) (mem_range.mpr (by omega))]
  · rw [sum_eq_single_of_mem (pop x 2) (mem_range.mpr (by omega))]
    · simp [stateWeight,ha,coeff,hp,reward]
    · intro h _ hne
      simp [stateWeight,hne.symm]
  · intro b _ hne
    simp [stateWeight,hne.symm]

def weightedSum (q m n : ℕ) (s t : Bool) (k a j : ℕ) :=
  ∑ b ∈ range (n+1-a), ∑ h ∈ range (q+1-a-b),
    count q m n s t k a b h * (coeff q k a b h j : ℚ)

theorem weighted_eq (m n : ℕ) (s t : Bool) (k a j : ℕ) :
    pooled (keep (cut m n : FilterAt q) s t) s t k a j =
      weightedSum q m n s t k a j / 4096^q := by
  rw [pooled_eq,umean,Fintype.card_fun,Fintype.card_fin,
    show Fintype.card Visit = 4096 by
      unfold Visit Branch
      rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_fin,
        Fintype.card_fin,Fintype.card_fin]
      rfl,Nat.cast_pow,Nat.cast_ofNat]
  simp only [expand,weightedSum,count,sum_mul]
  congr 1
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

def collectedCount (q k a b h : ℕ) :=
  ∑ v : Bool × Bool, (multiplicity v : ℚ) * count q 7 6 v.1 v.2 k a b h

def selected (q : ℕ) : Select q := keep (cut 7 6)

def measure (q k a b h : ℕ) := collectedCount q k a b h / 4096^q

theorem total_eq (q k a j : ℕ) :
    total (selected q) k a j = ∑ b ∈ range (7-a), ∑ h ∈ range (q+1-a-b),
      measure q k a b h * (coeff q k a b h j : ℚ) := by
  simp only [total,selected,weighted_eq,weightedSum,measure,collectedCount,
    mul_sum,sum_div,sum_mul,mul_div_assoc,div_mul_eq_mul_div,mul_assoc]
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  rw [sum_comm]

abbrev Table := ℕ → ℕ → ℕ → ℕ

def dot (q k a j : ℕ) (w : Table) :=
  ∑ b ∈ range (7-a), ∑ h ∈ range (q+1-a-b), w a b h * coeff q k a b h j

def Fits (q d : ℕ) (lo hi : Table) : Prop :=
  ∀ a < 8, ∀ b < 7-a, ∀ h < q+1-a-b,
    (lo a b h : ℚ) ≤ d * measure q 2 a b h ∧ d * measure q 0 a b h ≤ hi a b h

theorem dot_bounds {d a : ℕ} {lo hi : Table} (ok : Fits q d lo hi) (ha : a < 8) (j : ℕ) :
    (dot q 2 a j lo : ℚ) ≤ d * total (selected q) 2 a j ∧
    d * total (selected q) 0 a j ≤ dot q 0 a j hi := by
  simp only [total_eq,dot,Nat.cast_sum,Nat.cast_mul,mul_sum,← mul_assoc]
  constructor
  · exact sum_le_sum fun b hb => sum_le_sum fun h hh =>
      mul_le_mul_of_nonneg_right (ok a ha b (mem_range.mp hb) h (mem_range.mp hh)).1
        (Nat.cast_nonneg _)
  · exact sum_le_sum fun b hb => sum_le_sum fun h hh =>
      mul_le_mul_of_nonneg_right (ok a ha b (mem_range.mp hb) h (mem_range.mp hh)).2
        (Nat.cast_nonneg _)

def receipt (q num den : ℕ) (lo hi : Table) :=
  ∑ a ∈ range 8, ∑ j ∈ range 79,
    (dot q 2 a j lo * den^2 - dot q 0 a j hi * num^2)

theorem one_credit {d den x y : ℕ} (num : ℕ) (hd : 0 < den) {X Y : ℚ}
    (hx : (x : ℚ) ≤ d * X) (hy : d * Y ≤ (y : ℚ)) :
    ((x * den^2 - y * num^2 : ℕ) : ℚ) ≤
      d * (den : ℚ)^2 * max 0 (X - ((num : ℚ)/den)^2 * Y) := by
  by_cases h : y * num^2 ≤ x * den^2
  · rw [Nat.cast_sub h,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow]
    refine le_trans (sub_le_sub
      (mul_le_mul_of_nonneg_right hx (sq_nonneg _))
      (mul_le_mul_of_nonneg_right hy (sq_nonneg _))) ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity))
    have hden : (den : ℚ) ≠ 0 := by positivity
    apply le_of_eq
    field_simp
  · rw [Nat.sub_eq_zero_of_le (le_of_not_ge h),Nat.cast_zero]
    exact mul_nonneg (by positivity) (le_max_left _ _)

theorem certified {d den num target : ℕ} {lo hi : Table} (l : 2 ≤ q) (u : q ≤ 28)
    (hd : 0 < d) (hb : 0 < den) (ok : Fits q d lo hi)
    (pay : d * den^2 * (target * 2^24) ≤ receipt q num den lo hi) :
    Loss.units 176 target ≤ front q ((num:ℚ)/den) := by
  have K : 0 < (d:ℚ) * (den:ℚ)^2 := by positivity
  have er : (receipt q num den lo hi : ℚ) ≤
      (d:ℚ) * (den:ℚ)^2 * (16 * (2^196 * front q ((num:ℚ)/den))) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (combined l u (selected q) ((num:ℚ)/den)) K.le)
    simp only [receipt,Nat.cast_sum,mul_sum]
    refine sum_le_sum fun a ha => sum_le_sum fun j _ => ?_
    obtain ⟨x,y⟩ := dot_bounds ok (mem_range.mp ha) j
    exact one_credit num hb x y
  have bound := (Nat.cast_le.mpr pay).trans er
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at bound
  have step := (mul_le_mul_iff_right₀ K).mp bound
  apply (mul_le_mul_iff_right₀ (by positivity : (0:ℚ) < 16 * 2^196)).mp
  rw [mul_assoc,mul_assoc,Loss.units]
  refine le_trans ?_ step
  exact le_of_eq (by ring)

/- Integer form. Give the support test one factor of 512 just as
for the first moment, so both measures use the same denominator. -/
def mark (k x : ℕ) : ℤ := if k = 0 then (if x = 0 then 0 else 512) else x

theorem mark_eq (s : Bool) (k : ℕ) (hr : r.val < 2) (u : Grid) :
    testAt k (share 16 s r u) = (mark k (ranksBelow 16 s r u) : ℚ) / 512 := by
  rw [share,(Poly.sizes hr).1,Nat.cast_ofNat]
  by_cases hk : k = 0 <;> by_cases he : ranksBelow 16 s r u = 0 <;>
    simp [testAt,mark,hk,he]

def size (n : Shape) := ∑ d, n d

def block (C : Grid) (m : Finset ℕ) (n : Shape) (g : Grid → Fin 5 → ℕ) (w : Grid) : ℤ :=
  if Disjoint (restricted C w 4) m then ∏ d, (g w d : ℤ)^n d else 0

def rawPrice (s : Bool) (k : ℕ) (hr : r.val < 2) (m : Finset ℕ) (n : Shape) : ℤ :=
  let C := edge 16 s r
  Poly.box C 4 fun w =>
    Poly.delta C 4 (fun v => mark k (ranksBelow 16 s r v)) w *
      block C m n (fun u d => ownerWeight 16 s (origin r) (exemplar hr d) u) w

theorem price_div (s : Bool) (k : ℕ) (hr : r.val < 2) (m : Finset ℕ) (n : Shape) :
    price s k hr m n = (rawPrice s k hr m n : ℚ) / 512^(1 + size n) := by
  unfold rawPrice price
  dsimp only
  rw [← Poly.invert_box,← Poly.invert_div]
  apply congrArg (invert (edge 16 s r) 4)
  funext v w
  rw [block]
  split
  next h =>
    rw [mark_eq s k hr]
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

def priceZ (s : Bool) (k : ℕ) (r : Fin 15) (m : Finset ℕ) (n : Shape) : ℤ :=
  let C := Head.cap 16 s r
  Poly.box C 4 fun w =>
    Poly.delta C 4 (fun v => mark k (Head.readAt 16 s r v)) w *
      block C m n (fun u d => Head.pay 16 s r (restricted C u 4) u d.val) w

theorem priceZ_eq (s : Bool) (k : ℕ) (hr : r.val < 2) (m : Finset ℕ) (n : Shape) :
    price s k hr m n = (priceZ s k r m n : ℚ) / 512^(1 + size n) := by
  rw [price_div]
  suffices rawPrice s k hr m n = priceZ s k r m n by rw [this]
  unfold rawPrice priceZ
  dsimp only
  refine box_eq _ _ _ (Head.edge_eq 16 s hr) _ _ ?_
  intro w hw
  have res : restricted (edge 16 s r) w 4 = restricted (Head.cap 16 s r) w 4 := by
    exact filter_congr fun j hj => by rw [Head.edge_eq _ _ hr j (mem_range.mp hj)]
  apply congrArg₂ (· * ·)
  · refine Head.delta_ext _ _ _ _ (Head.edge_eq 16 s hr) hw _ _ ?_
    intro v hv
    rw [Head.read_rank 16 s hr v (fun i => (hv _ i.isLt).trans_lt (Head.cap_size 16 s r i))]
    rfl
  · rw [block,block,res]
    refine if_congr Iff.rfl (prod_congr rfl fun d _ => ?_) rfl
    have e : Head.depth (exemplar hr d).val = d.val := by
      change Head.depth (face d) = d.val
      fin_cases d <;> rfl
    rw [Head.owner_eq 16 s hr _ hw,res,e]

theorem size_shape (κ : State q) (z : Leaves q r) :
    size (shape κ z) = (layer κ 0).card := by
  simp only [size,shape,card_filter]
  rw [sum_comm]
  simp

def slots (v : Start q) (z : Leaves q 0) :=
  (layer (left v) 0).card + (layer (right v) 0).card +
  ((layer (child (left v) z) 0).card + (layer (child (right v) z) 0).card)

theorem slots_le (v : Start q) (z : Leaves q 0) (y : Leaves q 1) (h : cut 7 6 v z y) :
    slots v z ≤ 20 := by
  classical
  rw [cut,decide_eq_true_eq] at h
  let L := layer (child (left v) z) 0
  let R := layer (child (right v) z) 0
  have hd : Disjoint L R := disjoint_left.mpr fun i a b =>
    child_distinct v z i (mem_filter.mp a).2 (mem_filter.mp b).2
  have sub : L ∪ R ⊆ group (child (left v) z) := by
    intro i hi
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    rcases mem_union.mp hi with a|b
    · rw [(mem_filter.mp a).2]
      decide
    · apply (child_hits v z i).2.2.mpr
      rw [(mem_filter.mp b).2]
      decide
  have e := (card_le_card sub).trans h.2.2.2.1
  rw [card_union_of_disjoint hd] at e
  exact Nat.add_le_add (Nat.add_le_add h.2.1 h.2.2.1) e

def headZ (s t : Bool) (k : ℕ) (v : Start q) (z : Leaves q 0) (y : Leaves q 1) :=
  let m := shared v z y
  priceZ s k 0 ∅ (shape (left v) z) * priceZ t k 0 ∅ (shape (right v) z) *
    (priceZ s k 1 m (shape (child (left v) z) y) *
     priceZ t k 1 m (shape (child (right v) z) y))

theorem headZ_eq (s t : Bool) (k : ℕ) (v : Start q) (z : Leaves q 0) (y : Leaves q 1) :
    heads s t k v z y = (headZ s t k v z y : ℚ) / 512^(4 + slots v z) := by
  simp only [heads,leading,second,priceZ_eq,size_shape,headZ,Int.cast_mul,
    div_mul_div_comm,← pow_add]
  unfold slots
  congr 2
  omega

def padded (s t : Bool) (k : ℕ) (x : Fin q → Visit) : ℤ :=
  let v := columns q x
  if cut 7 6 v.1 v.2.1 v.2.2 then
    headZ s t k v.1 v.2.1 v.2.2 * 512^(20 - slots v.1 v.2.1)
  else 0

theorem padded_eq (s t : Bool) (k : ℕ) (x : Fin q → Visit) :
    (padded s t k x : ℚ) = 512^24 * value 7 6 s t k x := by
  simp only [padded,value]
  split
  next h =>
    have e := slots_le _ _ _ h
    rw [Int.cast_mul,Int.cast_pow,Int.cast_ofNat,headZ_eq,← mul_div_assoc]
    rw [eq_div_iff (by positivity)]
    rw [mul_assoc,← pow_add,show 20 - slots ((columns q x).1) ((columns q x).2.1) +
        (4 + slots ((columns q x).1) ((columns q x).2.1)) = 24 by omega,mul_comm]
  · simp

def numerator (q k a b h : ℕ) : ℤ :=
  ∑ v : Bool × Bool, (multiplicity v : ℤ) * ∑ x : Fin q → Visit,
    if pop x 0 = a ∧ pop x 1 = b ∧ pop x 2 = h then padded v.1 v.2 k x else 0

def denominator (q : ℕ) : ℕ := 4096^q * 512^24

theorem numerator_eq (q k a b h : ℕ) :
    (numerator q k a b h : ℚ) = denominator q * measure q k a b h := by
  rw [denominator,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_ofNat,
    measure, mul_assoc, mul_left_comm, mul_div_cancel₀ _ (by positivity)]
  simp only [numerator,collectedCount,count,Int.cast_sum,Int.cast_mul,Int.cast_natCast,
    apply_ite (Int.cast : ℤ → ℚ),padded_eq,Int.cast_zero,stateWeight,mul_sum]
  refine sum_congr rfl fun v _ => sum_congr rfl fun x _ => ?_
  split
  · exact mul_left_comm _ _ _
  · simp

def Checks (q : ℕ) (lo hi : Table) :=
  ∀ a < 8, ∀ b < 7-a, ∀ h < q+1-a-b,
    (lo a b h : ℤ) ≤ numerator q 2 a b h ∧ numerator q 0 a b h ≤ hi a b h

theorem fits_of_checks {lo hi : Table} (ok : Checks q lo hi) :
    Fits q (denominator q) lo hi := by
  intro a ha b hb h hh
  rw [← numerator_eq,← numerator_eq]
  exact_mod_cast ok a ha b hb h hh

def ask (q : ℕ) :=
  ([6455309952, 17142925280, 42993931632, 102797264548,
    236531053362, 523458696635, 1121299212470, 2335084058642,
    4723144384382, 9314529170627, 17993901139210, 34008583903223] : List ℕ).getD (q-14) 0

def Bill (q : ℕ) :=
  ∃ lo hi, Checks q lo hi ∧ denominator q * Fork.Run.den^2 * (ask q * 2^24) ≤
    receipt q Fork.Run.num Fork.Run.den lo hi

theorem paid_of_checks (ok : ∀ q, 14 ≤ q → q ≤ 25 → Bill q) :
    ∀ q, 14 ≤ q → q ≤ 25 →
      Loss.units 176 (ask q) ≤ front q ((Fork.Run.num:ℚ)/Fork.Run.den) := by
  intro q l u
  obtain ⟨_,_,ck,pay⟩ := ok q l u
  exact certified (by omega) (by omega) (by unfold denominator; positivity)
    (by decide) (fits_of_checks ck) pay

end
end Pair54.Row.Live.Pairs.Early
