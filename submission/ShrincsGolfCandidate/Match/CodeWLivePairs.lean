-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.Match.CodeWLiveChain

/-! Lower bounds on the sum of clipping losses. Index the other path by
its offset. At each step both arms use the very same visitor sample. -/
set_option Elab.async false
set_option maxHeartbeats 1000000
namespace Pair54.Row.Live.Pairs
open ShrincsGolfCandidate.CodeW Finset Local11
noncomputable section
variable {U q n : ℕ}

def shift (z : Pth U) (r : Fin 15) (d : Sample q r) : Sample q r :=
  (⟨(d.1.val + (branch z r).val) % (if r.val < 14 then 2 ^ roundL r.val else 1),
    Nat.mod_lt _ (by split <;> positivity)⟩, d.2)

theorem shifted (z : Pth U) (H : Draw U q) (p : Pth U) (r : Fin 15) :
    columns (H,p+z) r = shift z r (columns (H,p) r) := by
  refine Prod.ext (Fin.ext ?_) rfl
  change lf (p+z) r.val = (lf p r.val + lf z r.val) % _
  unfold lf
  split
  next h => rfl
  next h => simp

theorem same {z : Pth U} {r : Fin 15} (e : lf z r.val = 0) (d : Sample q r) :
    shift z r d = d := by
  refine Prod.ext (Fin.ext ?_) rfl
  change (d.1.val + lf z r.val) % _ = d.1.val
  rw [e,add_zero,Nat.mod_eq_of_lt d.1.isLt]

/-- Joint continuation. The argument c is the product already earned. -/
def jointCost (z : Pth U) (s t : Bool) (F : ℚ → ℚ) :
    (n : ℕ) → (Fin n → Fin 15) → State q → State q → ℚ → ℚ
  | 0, _, _, _, c => F c
  | n+1, rs, κ, η, c => umean (Sample q (rs 0)) fun d =>
    let e := shift z (rs 0) d
    jointCost z s t F n (fun i => rs i.succ)
      (nextState (rs 0) κ d) (nextState (rs 0) η e)
      (c * (portion U s (rs 0) κ d * portion U t (rs 0) η e))

theorem unfoldCost (z : Pth U) (s t : Bool) (F : ℚ → ℚ) :
    ∀ (n : ℕ) (rs : Fin n → Fin 15) (κ η : State q) (c : ℚ)
      (A B : TapeOf q rs → Fin (n+1) → State q),
      (∀ w, A w 0 = κ) → (∀ w, B w 0 = η) →
      (∀ w i, A w i.succ = nextState (rs i) (A w i.castSucc) (w i)) →
      (∀ w i, B w i.succ = nextState (rs i) (B w i.castSucc) (shift z (rs i) (w i))) →
      jointCost z s t F n rs κ η c = umean (TapeOf q rs) fun w =>
        F (c * ∏ i, portion U s (rs i) (A w i.castSucc) (w i) *
          portion U t (rs i) (B w i.castSucc) (shift z (rs i) (w i)))
  | 0, rs, _, _, c, _, _, _, _, _, _ => by
    simp only [jointCost,univ_eq_empty,prod_empty,mul_one]
    exact (umean_const _ _).symm
  | n+1, rs, κ, η, c, A, B, a, b, ha, hb => by
    rw [jointCost, ← umean_equiv (Fin.consEquiv (fun i => Sample q (rs i)))]
    conv => rhs; rw [umean_prod]
    apply umean_congr
    intro d
    let j := fun w => Fin.consEquiv (fun i => Sample q (rs i)) (d,w)
    let L := fun w (i : Fin (n+1)) => A (j w) i.succ
    let R := fun w (i : Fin (n+1)) => B (j w) i.succ
    dsimp only
    rw [unfoldCost z s t F n _ _ _ _ L R
      (fun w => by unfold L; rw [ha,Fin.castSucc_zero,a]; rfl)
      (fun w => by unfold R; rw [hb,Fin.castSucc_zero,b]; rfl)
      (fun w i => ha (j w) i.succ) (fun w i => hb (j w) i.succ)]
    apply umean_congr
    intro w
    rw [Fin.prod_univ_succ,Fin.castSucc_zero,a,b]
    conv => rhs; rw [← mul_assoc]
    rfl

def st (v : Visitors U q) (p : Pth U) (i : Fin 16) := state v p (min i.val 14)

theorem step (hu : Lane.Route U) (H : Draw U q) (p : Pth U) (i : Fin 15) :
    st H.1 p i.succ = nextState i (st H.1 p i.castSucc) (columns (H,p) i) := by
  simp only [st,Fin.val_castSucc,Fin.val_succ,min_eq_left (show i.val ≤ 14 by omega),nextState]
  by_cases h : i.val < 14
  · rw [if_pos h,min_eq_left h,advance hu h]; rfl
  · rw [if_neg h,min_eq_right (by omega),show i.val = 14 by omega]

theorem local_eq (H : Draw U q) (p : Pth U) (s : Bool) (i : Fin 15) :
    portion U s i (st H.1 p i.castSucc) (columns (H,p) i) = frac s H.1 p i (H.2 i) := by
  rw [st,Fin.val_castSucc,min_eq_left (by omega)]
  exact portion_eq (H,p) i s

def tag (u : Fin U) := decide (u.val / 2 % 8 < 3)

variable [NeZero U]

def start (q : ℕ) (z : Pth U) (F : ℚ → ℚ) :=
  umean (Starts U q) fun u =>
    jointCost z (tag u.1) (tag (u.1+z.1)) F 15 id (initial u) (initial (u.1+z.1,u.2)) 1

omit [NeZero U] in
theorem start_eq (hu : Lane.Route U) (q : ℕ) (z : Pth U) (F : ℚ → ℚ) :
    start q z F = umean (World U q) fun w => F (X w.1 w.2 * X w.1 (w.2+z)) := by
  rw [← umean_equiv (rearrange U q).symm,umean_prod]
  apply umean_congr
  intro u
  let W := fun w => (rearrange U q).symm (u,w)
  have col (w) : columns (W w) = w :=
    congrArg Prod.snd ((rearrange U q).apply_symm_apply (u,w))
  let A := fun w => st (W w).1.1 (W w).2
  let B := fun w => st (W w).1.1 ((W w).2+z)
  have ha (w) (i : Fin 15) : A w i.succ = nextState i (A w i.castSucc) (w i) := by
    unfold A
    rw [step hu (W w).1, col]
  have hb (w) (i : Fin 15) : B w i.succ = nextState i (B w i.castSucc) (shift z i (w i)) := by
    unfold B
    rw [step hu (W w).1,shifted, col]
  rw [unfoldCost z _ _ F 15 id _ _ _ A B (fun _ => rfl) (fun _ => rfl) ha hb]
  apply umean_congr
  intro w
  have ea (i : Fin 15) : portion U (tag u.1) i (A w i.castSucc) (w i) =
      frac (lane (W w).2) (W w).1.1 (W w).2 i ((W w).1.2 i) := by
    have e := local_eq (W w).1 (W w).2 (tag u.1) i
    rw [col] at e
    exact e
  have eb (i : Fin 15) : portion U (tag (u.1+z.1)) i (B w i.castSucc) (shift z i (w i)) =
      frac (lane ((W w).2+z)) (W w).1.1 ((W w).2+z) i ((W w).1.2 i) := by
    have e := local_eq (W w).1 ((W w).2+z) (tag (u.1+z.1)) i
    rw [shifted,col] at e
    exact e
  simp only [one_mul,id_eq,ea,eb,prod_mul_distrib,X,factor]
  rfl

def excess (t c : ℚ) := max 0 (c - t^2)

theorem lower (hu : Lane.Route U) (q : ℕ) {t : ℚ} (ht : 0 ≤ t)
    (S : Finset (Pth U)) (hz : 0 ∉ S) :
    ∑ z ∈ S, start q z (excess t) ≤
      off (U := U) (q := q) (fun H p r => Loss.gap t (X H p) (X H r)) := by
  simp only [start_eq hu]
  rw [← umean_sum S (fun z (w : World U q) => excess t (X w.1 w.2 * X w.1 (w.2+z))),umean_prod]
  refine umean_mono fun H => umean_mono fun p => ?_
  let f := fun r => if r = p then (0 : ℚ) else Loss.gap t (X H p) (X H r)
  have g (r) : excess t (X H p * X H r) ≤ Loss.gap t (X H p) (X H r) := by
    refine le_trans ?_ (Loss.restricted ht (nn H p) (nn H r) le_rfl)
    exact max_le_max le_rfl (sub_le_sub_left (by split <;> first | exact le_rfl | positivity) _)
  have pos (r) : 0 ≤ f r := by
    unfold f
    split
    · exact le_rfl
    · exact (le_max_left _ _).trans (g r)
  have bound : ∑ r ∈ S.image (p+·), f r ≤ ∑ r, f r :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun r _ _ => pos r
  rw [sum_image (add_right_injective p).injOn] at bound
  refine le_trans (sum_le_sum fun z h => ?_) bound
  have ne : p+z ≠ p := fun e => hz ((add_eq_left.mp e) ▸ h)
  simpa only [f,if_neg ne] using g (p+z)

/-- The first coordinate changes the start. Only the high two bits of
leaf zero change, so the two owners coincide by round three. -/
def merge (a : Fin U × Fin 4) : Pth U :=
  (a.1,fun i => if h : i.val = 0 then ⟨4*a.2.val,by rw [h]; change _ < 16; omega⟩ else 0)

def splitAt (U : ℕ) [NeZero U] (x : Fin 8) : Pth U :=
  (0,fun i => if h : i.val = 13 then ⟨x.val,by rw [h]; exact x.isLt⟩ else 0)

omit [NeZero U] in
theorem merge_inj : Function.Injective (merge (U := U)) := by
  intro a b e
  have eq := congrArg (fun p : Pth U => (p.2 0).val) e
  change 4*a.2.val = 4*b.2.val at eq
  exact Prod.ext (congrArg (fun p : Pth U => p.1) e) (Fin.ext (by omega))

theorem split_inj : Function.Injective (splitAt U) :=
  fun _ _ e => Fin.ext (congrArg (fun p : Pth U => (p.2 13).val) e)

def both (U q : ℕ) [NeZero U] (t : ℚ) :=
  (∑ x ∈ univ.erase (0 : Fin 8), start q (splitAt U x) (excess t)) +
  (∑ a ∈ univ.erase (0 : Fin U × Fin 4), start q (merge a) (excess t))

theorem both_le (hu : Lane.Route U) (q : ℕ) {t : ℚ} (ht : 0 ≤ t) :
    both U q t ≤ off (U := U) (q := q) (fun H p r => Loss.gap t (X H p) (X H r)) := by
  let S := (univ.erase (0 : Fin 8)).image (splitAt U)
  let T := (univ.erase (0 : Fin U × Fin 4)).image merge
  have dis (p) (hp : p ∈ S) (e : (p.2 13).val = 0) : False := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
    exact (mem_erase.mp hx).1 (Fin.ext e)
  have h : Disjoint S T := by
    refine disjoint_left.mpr fun p hp ht => dis p hp ?_
    obtain ⟨a,_,rfl⟩ := mem_image.mp ht
    rfl
  have zero : merge (0 : Fin U × Fin 4) = 0 := by
    refine Prod.ext rfl (funext fun i => Fin.ext ?_)
    unfold merge
    dsimp only
    split <;> rfl
  have hn : 0 ∉ S ∪ T := by
    intro e
    rcases mem_union.mp e with l|r
    · exact dis 0 l rfl
    obtain ⟨a,ha,ea⟩ := mem_image.mp r
    exact (mem_erase.mp ha).1 (merge_inj (ea.trans zero.symm))
  have b := lower hu q ht _ hn
  rw [sum_union h] at b
  unfold S T at b
  rwa [sum_image split_inj.injOn,sum_image merge_inj.injOn] at b

omit [NeZero U] in
theorem book_eq {r : Fin 15} (hr : 2 ≤ r.val) (s t : Bool) (κ : State q) (d : Sample q r) :
    portion U s r κ d = portion U t r κ d := by
  unfold portion
  apply umean_congr
  intro a
  apply indEq
  simp only [accepts,digit,book,show r.val ≠ 0 by omega,show r.val ≠ 1 by omega,if_false]

omit [NeZero U] in
theorem together (z : Pth U) (s t : Bool) (rs : Fin n → Fin 15)
    (hz : ∀ i, lf z (rs i).val = 0)
    (hb : ∀ i, s = t ∨ 2 ≤ (rs i).val) (κ : State q) (c b : ℚ)
    (rule : Rule) (test : ℕ → ℚ) (ok : ∀ j, 0 ≤ test j ∧ test j ≤ 1) :
    c * chain U s 2 (byPop rule) n rs κ test -
      b^2 * chain U s 0 (byPop rule) n rs κ test ≤
      jointCost z s t (excess b) n rs κ κ c := by
  induction n generalizing κ c test with
  | zero =>
    simp only [chain,jointCost,excess,← sub_mul]
    rcases le_total c (b^2) with h|h
    · exact le_max_of_le_left (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (ok 0).1)
    exact le_max_of_le_right (mul_le_of_le_one_right (sub_nonneg.mpr h) (ok 0).2)
  | succ n ih =>
    rw [chain,chain,jointCost,sub_eq_add_neg,← neg_mul,← umean_mul_left,← umean_mul_left,← umean_add]
    apply umean_mono
    intro d
    have e : portion U t (rs 0) κ d = portion U s (rs 0) κ d := by
      rcases hb 0 with rfl|a
      · rfl
      exact book_eq a _ _ _ _
    dsimp only
    rw [same (hz 0),e,pow_zero,one_mul,pow_two,← mul_assoc,neg_mul,← sub_eq_add_neg]
    exact ih (fun i => rs i.succ) (fun i => hz i.succ) (fun i => hb i.succ) _ _ _ (fun j => ok _)

omit [NeZero U] in
theorem pooled_suffix (z : Pth U) (s t : Bool) (rs : Fin n → Fin 15)
    (hz : ∀ i, lf z (rs i).val = 0)
    (hb : ∀ i, 2 ≤ (rs i).val) (κ : State q) (c b : ℚ)
    (test : ℕ → ℚ) (ok : ∀ j, 0 ≤ test j ∧ test j ≤ 1) :
    c * suffix U q s 2 fine rs test (population κ) -
      b^2 * suffix U q s 0 fine rs test (population κ) ≤
      jointCost z s t (excess b) n rs κ κ c := by
  rw [suffix_eq,suffix_eq]
  exact together z s t rs hz (fun i => .inr (hb i)) κ c b fine test ok

/-! Fork terminal. Given the round-13 draw, the sets of visitor indices
at the two chosen children are disjoint. Only here can we multiply the
two conditional means. -/

theorem split_leaf {x : Fin 8} (hx : x ≠ 0) (d : Sample q 13) :
    (shift (splitAt U x) 13 d).1 ≠ d.1 := by
  let a : Fin 8 := d.1
  change a + x ≠ a
  exact fun e => hx (add_eq_left.mp e)

omit [NeZero U] in
theorem child_hit (κ : State q) (d : Sample q 13) (i : Fin q)
    (h : i ∈ layer (nextState 13 κ d) 0) : (d.2.1 i).val = d.1.val := by
  have e := (mem_filter.mp h).2
  simp only [nextState,show (13 : Fin 15).val < 14 by decide,if_true,Mean.nt] at e
  split at e
  · assumption
  split at e <;> contradiction

theorem separate (κ : State q) (d : Sample q 13) {x : Fin 8} (hx : x ≠ 0) :
    Disjoint (layer (nextState 13 κ d) 0)
      (layer (nextState 13 κ (shift (splitAt U x) 13 d)) 0) := by
  refine disjoint_left.mpr fun i a b => split_leaf (U := U) hx d (Fin.ext ?_)
  exact (child_hit κ _ i b).symm.trans (child_hit κ d i a)

omit [NeZero U] in
theorem terminal (z : Pth U) (s t : Bool) (κ η : State q)
    (h : Disjoint (layer κ 0) (layer η 0)) (c b : ℚ) :
    excess b (c * (End15.r1 (population κ 0) * End15.r1 (population η 0))) ≤
      jointCost z s t (excess b) 1 (fun _ => 14) κ η c := by
  let I := layer κ 0
  let J := layer η 0
  have p : umean (Fin q → EndSlot) (fun d => finalShare I d * finalShare J d) =
      End15.r1 (population κ 0) * End15.r1 (population η 0) := by
    exact (P512S.indep (finalDep I) (finalDep J) h).trans
      (congrArg₂ (· * ·) (End15.first I).symm (End15.first J).symm)
  rw [jointCost]
  simp only [jointCost,last_portion,shift,umean_prod,umean_const]
  refine max_le (umean_nonneg fun _ => le_max_left _ _) ?_
  rw [← p,← umean_mul_left,sub_eq_add_neg,← umean_const (Fin q → EndSlot) (-(b^2)),← umean_add]
  exact umean_mono fun d => by rw [← sub_eq_add_neg]; exact le_max_right _ _

def tipMean (U : ℕ) (s : Bool) (κ : State q) (d : Sample q 13) :=
  portion U s 13 κ d * End15.r1 (population (nextState 13 κ d) 0)

def lastTwo (U : ℕ) [NeZero U] (s : Bool) (x : Fin 8) (κ : State q) (c b : ℚ) :=
  umean (Sample q 13) fun d =>
    excess b (c * (tipMean U s κ d * tipMean U s κ (shift (splitAt U x) 13 d)))

def rounds (n : ℕ) : Fin n → Fin 15 := fun i => Fin.ofNat 15 (15-n+i.val)

theorem fork_end (s : Bool) {x : Fin 8} (hx : x ≠ 0) (κ : State q) (c b : ℚ) :
    lastTwo U s x κ c b ≤
      jointCost (splitAt U x) s s (excess b) 2 (rounds 2) κ κ c := by
  rw [jointCost]
  apply umean_mono
  intro d
  let e := shift (splitAt U x) 13 d
  refine le_trans ?_ (terminal (splitAt U x) s s _ _ (separate κ d hx)
    (c * (portion U s 13 κ d * portion U s 13 κ e)) b)
  unfold tipMean
  change excess b (c * (portion U s 13 κ d * _ * (portion U s 13 κ e * _))) ≤ _
  exact le_of_eq (congrArg (excess b) (by ring))

theorem last_pop (s : Bool) (x : Fin 8) {κ η : State q} (h : population κ = population η)
    (c b : ℚ) : lastTwo U s x κ c b = lastTwo U s x η c b := by
  obtain ⟨e,he⟩ := reindex h
  have E (d : Sample q 13) : tipMean U s η (permute 13 e d) = tipMean U s κ d := by
    rw [tipMean,tipMean,portion_perm _ _ _ e he,← next_perm _ e he]
  unfold lastTwo
  conv => rhs; rw [← umean_equiv (permute 13 e)]
  apply umean_congr
  intro d
  rw [E,show shift (splitAt U x) 13 (permute 13 e d) =
      permute 13 e (shift (splitAt U x) 13 d) by rfl,E]

theorem tail (n : ℕ) (h : n < 15) : (fun i : Fin n => rounds (n+1) i.succ) = rounds n := by
  funext i
  simp only [rounds,Fin.val_succ,show 15-(n+1)+i.val.succ = 15-n+i.val by omega]

theorem before {x : Fin 8} {r : Fin 15} (hr : r.val < 13) :
    lf (splitAt U x) r.val = 0 := by
  simp [lf,splitAt,show r.val < 14 by omega,show r.val ≠ 13 by omega]

def walk (U q : ℕ) [NeZero U] (s : Bool) (x : Fin 8) (b : ℚ) : ℕ → Pop → ℚ → ℚ
  | 0, p, c => lastTwo U s x (representative q p) c b
  | n+1, p, c =>
    let r := rounds (n+3) 0
    localStep U s r (representative q p) (fun y p' => walk U q s x b n p' (c * y^2))

theorem rep (η : State q) : population (representative q (population η)) = population η := by
  have e : ∃ ξ : State q, population ξ = population η := ⟨η,rfl⟩
  rw [representative,dif_pos e]
  exact e.choose_spec

theorem walk_le (s : Bool) {x : Fin 8} (hx : x ≠ 0) (b : ℚ) (hn : n ≤ 13)
    (κ : State q) (c : ℚ) :
    walk U q s x b n (population κ) c ≤
      jointCost (splitAt U x) s s (excess b) (n+2) (rounds (n+2)) κ κ c := by
  induction n generalizing κ c with
  | zero =>
    rw [walk,last_pop s x (rep κ)]
    exact fork_end s hx κ c b
  | succ n ih =>
    let r := rounds (n+3) 0
    have hr : r.val < 13 := by
      change (15-(n+3)+0)%15 < 13
      omega
    obtain ⟨e,he⟩ := reindex (rep κ).symm
    rw [walk,jointCost]
    dsimp only
    rw [← localStep_eq U s (show r.val < 14 by omega),← umean_equiv (permute r e)]
    apply umean_mono
    intro d
    rw [portion_perm U s r e he,← next_perm r e he, same (before hr),tail (n+2) (by omega),pow_two]
    exact ih (by omega) _ _

def launch (U q : ℕ) [NeZero U] (x : Fin 8) (b : ℚ) (s : Bool) :=
  seed U (fun p => walk U q s x b 13 p 1) q 0

def forks (U q : ℕ) [NeZero U] (b : ℚ) :=
  ∑ x ∈ univ.erase (0 : Fin 8), (3*launch U q x b true + 5*launch U q x b false)/8

theorem launch_le (hu : Lane.Route U) (q : ℕ) {x : Fin 8} (hx : x ≠ 0) (b : ℚ) :
    (3*launch U q x b true + 5*launch U q x b false)/8 ≤ start q (splitAt U x) (excess b) := by
  let f := fun (s : Bool) (κ : State q) => walk U q s x b 13 (population κ) 1
  have E (s) : launch U q x b s = startMean U (f s) := by
    rw [launch,← seed_eq hu]
    simp only [zero_add,f]
  rw [E,E,← lane_mean hu,start,umean_prod]
  apply umean_mono
  intro u
  rw [show (if u.val / 2 % 8 < 3 then startMean U (f true) else startMean U (f false)) =
      startMean U (f (tag u)) by unfold tag; split <;> simp [*],← start_cond hu _ u]
  apply umean_mono
  intro v
  change _ ≤ jointCost (splitAt U x) (tag u) (tag (u+0)) (excess b) 15 id
    (initial (u,v)) (initial (u+0,v)) 1
  rw [add_zero]
  have e : rounds 15 = id := by
    funext j
    apply Fin.ext
    change (15-15+j.val)%15 = j.val
    omega
  rw [← e]
  exact walk_le _ hx _ le_rfl _ _


/-! Bounds for the seven forks can be propagated together. The score
parameter chooses a supporting line. A new line may be chosen at each
child, with no restriction on the score used for that choice. -/
def branches (U q : ℕ) [NeZero U] (s : Bool) (b : ℚ) (n : ℕ) (p : Pop) (c : ℚ) :=
  ∑ x ∈ univ.erase (0 : Fin 8), walk U q s x b n p c

theorem branches_step (s : Bool) (b c : ℚ) (hn : n < 13) (p : Pop) :
    let r := rounds (n+3) 0
    let κ := representative q p
    branches U q s b (n+1) p c = umean (Sample q r) fun d =>
      branches U q s b n (population (nextState r κ d)) (c * portion U s r κ d ^ 2) := by
  intro r κ
  have hr : r.val < 14 := by change (15-(n+3)+0)%15 < 14; omega
  unfold branches
  rw [umean_sum _ (fun x (d : Sample q r) =>
    walk U q s x b n (population (nextState r κ d)) (c * portion U s r κ d ^ 2))]
  refine sum_congr rfl fun x _ => ?_
  rw [walk,localStep_eq U s hr κ (fun y p' => walk U q s x b n p' (c * y^2))]

abbrev Lines := ℕ → Pop → ℕ → ℚ × ℚ
def line (V : Lines) (b : ℚ) (n : ℕ) (p : Pop) (j : ℕ) (c : ℚ) :=
  c * (V n p j).1 - b^2 * (V n p j).2

structure Supports (U q : ℕ) [NeZero U] (s : Bool) (b : ℚ) (V : Lines) : Prop where
  base : ∀ (κ : State q) j c, 0 ≤ c →
    line V b 0 (population κ) j c ≤
      ∑ x ∈ univ.erase (0 : Fin 8), lastTwo U s x κ c b
  next : ∀ n < 13, ∀ (κ : State q) j c, 0 ≤ c →
    let r := rounds (n+3) 0
    line V b (n+1) (population κ) j c ≤ localStep U s r κ (fun y p =>
      line V b n p (j + fine r (population κ) y) (c * y^2))

theorem Supports.propagate {s : Bool} {b : ℚ} {V : Lines} (ok : Supports U q s b V)
    (hn : n ≤ 13) (κ : State q) (j : ℕ) (c : ℚ) (hc : 0 ≤ c) :
    line V b n (population κ) j c ≤ branches U q s b n (population κ) c := by
  induction n generalizing κ j c with
  | zero =>
    let η := representative q (population κ)
    have h := ok.base η j c hc
    rw [show population η = population κ from rep κ] at h
    simpa only [branches,walk] using h
  | succ n ih =>
    let η := representative q (population κ)
    let r := rounds (n+3) 0
    have hr : r.val < 14 := by change (15-(n+3)+0)%15 < 14; omega
    have h := ok.next n hn η j c hc
    dsimp only at h
    rw [show population η = population κ from rep κ,← localStep_eq U s hr] at h
    rw [branches_step s b c hn]
    exact h.trans (umean_mono fun d => ih (by omega) _ _ _ (mul_nonneg hc (sq_nonneg _)))

def supported (U q : ℕ) (V : Bool → Lines) (b : ℚ) :=
  let v := fun s => seed U (fun p => line (V s) b 13 p 0 1) q 0
  (3*v true + 5*v false)/8

theorem supports_le (hu : Lane.Route U) {b : ℚ} {V : Bool → Lines}
    (ok : ∀ s, Supports U q s b (V s)) : supported U q V b ≤ forks U q b := by
  have h (s : Bool) : seed U (fun p => line (V s) b 13 p 0 1) q 0 ≤
      ∑ x ∈ univ.erase (0 : Fin 8), launch U q x b s := by
    simp only [launch,← seed_eq hu,startMean,zero_add]
    rw [← umean_sum _ (fun x (v : Fin q → Fin U) =>
      walk U q s x b 13 (population fun i => startClass (v i)) 1)]
    exact umean_mono fun v => (ok s).propagate le_rfl _ 0 1 zero_le_one
  unfold forks supported
  dsimp only
  rw [← sum_div,sum_add_distrib,← mul_sum,← mul_sum]
  exact div_le_div_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_left (h true) (by norm_num))
    (mul_le_mul_of_nonneg_left (h false) (by norm_num))) (by norm_num)

/-! Equality of the anonymous states after a merger. -/
open Mean

omit [NeZero U] in
theorem merge_rest (a : Fin U × Fin 4) {r : Fin 15} (hr : 0 < r.val) :
    lf (merge a) r.val = 0 := by
  simp [lf,merge,ne_of_gt hr]

omit [NeZero U] in
theorem low_equal (a : Fin U × Fin 4) (d : Sample q 0) :
    (shift (merge a) 0 d).1.val % 4 = d.1.val % 4 := by
  change ((d.1.val+4*a.2.val)%16)%4 = _
  omega

def middle (κ : State q) (d : Sample q 0) (e : Sample q 1) :=
  nextState 1 (nextState 0 κ d) e

theorem collapse {k l : Fin 4} (eq : k = 3 ↔ l = 3) (r x y u v : ℕ) :
    nt (r+1) (nt r k x y) u v = nt (r+1) (nt r l x y) u v := by
  by_cases a : y = x
  · by_cases b : v = u
    · simp only [nt,a,b,if_true]
      fin_cases k <;> fin_cases l <;> first | rfl | simp at eq
    · simp [nt,b]
  · simp [nt,a]

theorem close_two (hu : Lane.Route U) (u : Starts U q) (a : Fin U × Fin 4)
    (ha : a.1.val % 2 = 0 ∧ a.2 = 0) (d : Sample q 0) (e : Sample q 1) :
    middle (initial u) d e =
      middle (initial (u.1+a.1,u.2)) (shift (merge a) 0 d) e := by
  have hs : shift (merge a) 0 d = d := by
    apply same
    change 4*a.2.val = 0
    rw [ha.2]; rfl
  rw [hs]
  have parity : (u.1+a.1).val % 2 = u.1.val % 2 := by
    rw [Fin.val_add]
    rcases hu with rfl|rfl|rfl <;> omega
  funext i
  have ca (p v : ℕ) : clsN 0 v p = 3 ↔ v%2 ≠ p%2 := by
    unfold clsN
    change (if v = p then (0 : Fin 4) else if v%32 = p%32 then 1 else if v%2 = p%2 then 2 else 3) = 3 ↔ _
    split_ifs <;> omega
  have eq : initial u i = 3 ↔ initial (u.1+a.1,u.2) i = 3 := by
    simp only [initial,ca,parity]
  exact collapse eq 0 d.1.val (d.2.1 i).val e.1.val (e.2.1 i).val

omit [NeZero U] in
theorem close_three (κ η : State q) (a : Fin U × Fin 4)
    (d : Sample q 0) (e : Sample q 1) (f : Sample q 2) :
    nextState 2 (middle κ d e) f =
      nextState 2 (middle η (shift (merge a) 0 d) e) f := by
  have E (k : Fin 4) (x l : ℕ) : nt 0 k l x = 3 ↔ x%4 ≠ l%4 := by
    unfold nt
    change (if x = l then _ else if x%4 = l%4 then _ else _) = (3 : Fin 4) ↔ _
    split_ifs <;> fin_cases k <;> simp_all
  funext i
  let K := nextState 0 κ d i
  let L := nextState 0 η (shift (merge a) 0 d) i
  have eq : K = 3 ↔ L = 3 := by
    simp only [K,L,nextState,Fin.val_zero,show (0 : ℕ) < 14 by decide,if_true,E,low_equal]
    rfl
  exact collapse eq 1 e.1.val (e.2.1 i).val f.1.val (f.2.1 i).val

/-- Each suffix bucket uses one test for both the product and mass.
We may keep precisely the buckets with a positive contribution. -/
def bin (U q n k : ℕ) (s : Bool) (p : Pop) (j : ℕ) :=
  suffix U q s k fine (rounds n) (fun i => if i = j then 1 else 0) p

theorem linear (U k : ℕ) (s : Bool) (κ : State q) (rs : Fin n → Fin 15)
    (J : Finset ℕ) (F : ℕ → ℕ → ℚ) :
    chain U s k (byPop fine) n rs κ (fun i => ∑ j ∈ J, F j i) =
      ∑ j ∈ J, chain U s k (byPop fine) n rs κ (F j) := by
  induction n generalizing κ F with
  | zero => simp only [chain]
  | succ n ih =>
    simp only [chain]
    rw [← umean_sum J (fun j (d : Sample q (rs 0)) =>
      portion U s (rs 0) κ d ^ k * chain U s k (byPop fine) n (fun i => rs i.succ)
        (nextState (rs 0) κ d) (fun i => F j (byPop fine (rs 0) κ (portion U s (rs 0) κ d) + i)))]
    apply umean_congr
    intro d
    rw [← mul_sum]
    exact congrArg (_ * ·) (ih _ _ (fun j i => F j
      (byPop fine (rs 0) κ (portion U s (rs 0) κ d) + i)))

def credit (U q n : ℕ) (s : Bool) (p : Pop) (c b : ℚ) :=
  ∑ j ∈ range 79, max 0 (c * bin U q n 2 s p j - b^2 * bin U q n 0 s p j)

omit [NeZero U] in
theorem credit_le (a : Fin U × Fin 4) (s t : Bool) (hn : n ≤ 13)
    (κ : State q) (c b : ℚ) :
    credit U q n s (population κ) c b ≤
      jointCost (merge a) s t (excess b) n (rounds n) κ κ c := by
  let f := fun j => c * bin U q n 2 s (population κ) j - b^2 * bin U q n 0 s (population κ) j
  let J := (range 79).filter fun j => 0 < f j
  let test := fun i => ∑ j ∈ J, if i = j then (1 : ℚ) else 0
  have E (k) : suffix U q s k fine (rounds n) test (population κ) =
      ∑ j ∈ J, bin U q n k s (population κ) j := by
    unfold bin
    simp only [suffix_eq]
    exact linear U k s κ (rounds n) J (fun j i => if i = j then 1 else 0)
  have tail2 (i : Fin n) : 2 ≤ (rounds n i).val := by
    change 2 ≤ (15-n+i.val)%15
    omega
  have h := pooled_suffix (merge a) s t (rounds n) (fun i => merge_rest a (by have := tail2 i; omega))
    tail2 κ c b test (fun i => by simp only [test,sum_ite_eq]; split <;> norm_num)
  rw [E,E,mul_sum,mul_sum,← sum_sub_distrib] at h
  refine le_trans (le_of_eq ?_) h
  change _ = ∑ j ∈ J, f j
  unfold J
  rw [sum_filter]
  refine sum_congr rfl fun j _ => ?_
  change max 0 (f j) = _
  split
  next v => exact max_eq_right v.le
  next v => exact max_eq_left (le_of_not_gt v)

/-- Exact first two columns, and the third only when needed. -/
def head (U : ℕ) (s : Bool) (κ : State q) (d : Sample q 0) (e : Sample q 1) :=
  portion U s 0 κ d * portion U s 1 (nextState 0 κ d) e

def charge (a : Fin U × Fin 4) (u : Starts U q) (d : Sample q 0) (e : Sample q 1) (b : ℚ) :=
  let v := (u.1+a.1,u.2)
  let d' := shift (merge a) 0 d
  let s := tag u.1
  let t := tag v.1
  let c := head U s (initial u) d e * head U t (initial v) d' e
  let κ := middle (initial u) d e
  let η := middle (initial v) d' e
  if a.1.val%2 = 0 ∧ a.2 = 0 then credit U q 13 s (population κ) c b
  else umean (Sample q 2) fun f =>
    credit U q 12 s (population (nextState 2 κ f))
      (c * (portion U s 2 κ f * portion U t 2 η f)) b

def merges (U q : ℕ) [NeZero U] (b : ℚ) :=
  ∑ a ∈ univ.erase (0 : Fin U × Fin 4), umean (Starts U q) fun u =>
    umean (Sample q 0) fun d => umean (Sample q 1) fun e => charge a u d e b

theorem charge_le (hu : Lane.Route U) (a : Fin U × Fin 4) (u : Starts U q)
    (d : Sample q 0) (e : Sample q 1) (b : ℚ) :
    let v := (u.1+a.1,u.2)
    let d' := shift (merge a) 0 d
    charge a u d e b ≤
      jointCost (merge a) (tag u.1) (tag v.1) (excess b) 13 (rounds 13)
        (middle (initial u) d e) (middle (initial v) d' e)
        (head U (tag u.1) (initial u) d e * head U (tag v.1) (initial v) d' e) := by
  dsimp only [charge]
  split
  next h =>
    rw [← close_two hu u a h]
    exact credit_le a _ _ le_rfl _ _ _
  rw [jointCost,tail 12 (by decide),show rounds 13 0 = 2 by rfl]
  apply umean_mono
  intro f
  have h := close_three (initial u) (initial (u.1+a.1,u.2)) a d e f
  dsimp only
  rw [same (merge_rest a (r := 2) (by decide)),← h]
  exact credit_le a _ _ (by decide) _ _ _

theorem merges_le (hu : Lane.Route U) (q : ℕ) (b : ℚ) :
    merges U q b ≤ ∑ a ∈ univ.erase (0 : Fin U × Fin 4), start q (merge a) (excess b) := by
  refine sum_le_sum fun a _ => umean_mono fun u => ?_
  have h : rounds 15 = id := by
    funext j
    apply Fin.ext
    change (15-15+j.val)%15 = j.val
    omega
  rw [← h,jointCost,tail 14 (by decide),show rounds 15 0 = 0 by rfl]
  apply umean_mono
  intro d
  dsimp only
  rw [jointCost,tail 13 (by decide),show rounds 14 0 = 1 by rfl]
  apply umean_mono
  intro e
  dsimp only
  rw [same (merge_rest a (r := 1) (by decide)),one_mul]
  refine le_trans (charge_le hu a u d e b) (le_of_eq ?_)
  dsimp only [head]
  rw [mul_mul_mul_comm]
  rfl

theorem pooled (hu : Lane.Route U) (q : ℕ) {b : ℚ} (hb : 0 ≤ b) :
    forks U q b + merges U q b ≤
      off (U := U) (q := q) (fun H p r => Loss.gap b (X H p) (X H r)) :=
  (add_le_add (sum_le_sum fun _ h => launch_le hu q (mem_erase.mp h).1 b)
    (merges_le hu q b)).trans (both_le hu q hb)


/-! At U16 only the early merges are needed for the shorter price table.
Relabel both owners at once so the two initial states use owners 0 and 2. -/
def evenOffsets := ((univ : Finset (Fin 16 × Fin 4)).erase 0).filter
  (fun a => a.1.val%2 = 0 ∧ a.2 = 0)

def books (x : (Fin 16 × Fin 4) × Fin 16) := (tag x.2,tag (x.2+x.1.1))
def multiplicity (v : Bool × Bool) : ℕ :=
  if v.1 then (if v.2 then 12 else 30) else (if v.2 then 30 else 40)

theorem multiplicity_eq (v : Bool × Bool) :
    ((evenOffsets ×ˢ univ).filter fun x => books x = v).card = multiplicity v := by
  rcases v with ⟨s,t⟩
  cases s <;> cases t <;> decide +kernel

theorem mix (f : Bool × Bool → ℚ) :
    ∑ a ∈ evenOffsets, umean (Fin 16) (fun u => f (books (a,u))) =
      (∑ v, (multiplicity v : ℚ) * f v) / 16 := by
  simp only [umean,Fintype.card_fin,Nat.cast_ofNat,← sum_div]
  rw [← sum_product' (f := fun a u => f (books (a,u))),← sum_fiberwise _ books]
  congr 1
  refine sum_congr rfl fun v _ => ?_
  rw [← multiplicity_eq,← nsmul_eq_mul,← sum_const]
  exact sum_congr rfl fun x hx => congrArg f (mem_filter.mp hx).2

def early (q : ℕ) (b : ℚ) (s t : Bool) :=
  umean (Fin q → Fin 16) fun v =>
  umean (Sample q 0) fun d => umean (Sample q 1) fun e =>
    let κ := initial (0,v)
    let η := initial (2,v)
    credit 16 q 13 s (population (middle κ d e)) (head 16 s κ d e * head 16 t η d e) b

def front (q : ℕ) (b : ℚ) :=
  (∑ v : Bool × Bool, (multiplicity v : ℚ) * early q b v.1 v.2) / 16

theorem relabel (a : Fin 16) (ha : a.val%2 = 0) (hn : a ≠ 0) (x : Fin 16) :
    startClass (Equiv.swap 2 a x) = startClass x ∧
    clsN 0 (Equiv.swap 2 a x).val a.val = clsN 0 x.val 2 := by
  revert x hn ha a
  decide +kernel

theorem translate (a x u : Fin 16) :
    clsN 0 (x+u).val (u+a).val = clsN 0 x.val a.val := by
  rw [add_comm u,← sub_add_cancel x a,add_assoc]
  rw [shift_start (.inl rfl),shift_start (.inl rfl)]

theorem early_eq (a : Fin 16 × Fin 4) (ha : a ∈ evenOffsets) (u : Fin 16) (b : ℚ) :
    early q b (tag u) (tag (u+a.1)) =
      umean (Fin q → Fin 16) (fun v =>
        umean (Sample q 0) fun d => umean (Sample q 1) fun e => charge a (u,v) d e b) := by
  obtain ⟨ha,h⟩ := mem_filter.mp ha
  have ne : a.1 ≠ 0 := fun k => (mem_erase.mp ha).1 (Prod.ext k h.2)
  let π := (Equiv.swap 2 a.1).trans (Equiv.addRight u)
  rw [← umean_equiv (Equiv.arrowCongr (Equiv.refl (Fin q)) π)]
  apply umean_congr
  intro v
  let w := fun i => π (v i)
  have E : initial (u,w) = initial (0,v) := by
    funext i
    exact (shift_start (.inl rfl) _ u).trans (relabel _ h.1 ne (v i)).1
  have K : initial (u+a.1,w) = initial (2,v) := by
    funext i
    let x := Equiv.swap 2 a.1 (v i)
    change clsN 0 (x+u).val (u+a.1).val = clsN 0 (v i).val 2
    refine Eq.trans ?_ (relabel _ h.1 ne (v i)).2
    change clsN 0 (x+u).val (u+a.1).val = clsN 0 x.val a.1.val
    exact translate _ _ _
  apply umean_congr
  intro d
  apply umean_congr
  intro e
  have hs : shift (merge a) 0 d = d := by
    apply same
    change 4*a.2.val = 0
    rw [h.2]; rfl
  change _ = charge a (u,w) d e b
  simp only [charge,if_pos h,hs,E,K]

theorem front_le (q : ℕ) (b : ℚ) : front q b ≤ merges 16 q b := by
  unfold front merges
  rw [← mix (fun v => early q b v.1 v.2)]
  refine le_trans (le_of_eq (sum_congr rfl fun a ha => ?_))
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun a _ _ => ?_)
  · rw [umean_prod]
    exact umean_congr fun u => early_eq a ha u b
  · refine umean_nonneg fun u => umean_nonneg fun d => umean_nonneg fun e => ?_
    unfold charge
    dsimp only
    split
    · exact sum_nonneg fun _ _ => le_max_left _ _
    · exact umean_nonneg fun _ => sum_nonneg fun _ _ => le_max_left _ _

theorem front_bound (q : ℕ) {b : ℚ} (hb : 0 ≤ b) :
    forks 16 q b + front q b ≤
      off (U := 16) (q := q) (fun H p r => Loss.gap b (X H p) (X H r)) :=
  (add_le_add le_rfl (front_le q b)).trans (pooled (.inl rfl) q hb)

end
end Pair54.Row.Live.Pairs
