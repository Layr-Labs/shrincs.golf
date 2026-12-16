-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.S54W.Visitors12
import ShrincsGolfCandidate.S54W.Mixed11
set_option Elab.async false
set_option maxHeartbeats 4500000
set_option maxRecDepth 30000
namespace Pair54.Local11
open P512S hiding cv2 Pth
open ShrincsGolfCandidate.CodeW Finset
open Row hiding single paired
noncomputable section
variable {U q go g : ℕ}

-- Neither a target nor a visitor carries the high owner bits past the first step.
structure Layout (go g : ℕ) : Prop where
  groups : go = 8 ∨ go = 16
  pos : 1 ≤ g
  small : go = 8 → g = 1

variable {n : ℕ}
def stamp (h : g * (go * 2) = U) (x : Own1 (go * 2)) (a : Fin g) : Start U :=
  (encode h (x.1,a),x.2)

theorem residue (d : Layout go g) (h : g * (go * 2) = U)
    (u : Fin (go * 2)) (a : Fin g) : (encode h (u,a)).val % 32 = u.val := by
  change (u.val + go * 2 * a.val) % 32 = _
  rcases d.groups with rfl|rfl
  · have := d.small rfl; omega
  · omega

theorem sameNext (d : Layout go g) (h : g * (go * 2) = U)
    (x : Own1 (go * 2)) (a b : Fin g) : owner1 (stamp h x a) = owner1 (stamp h x b) := by
  have ha := residue d h x.1 a
  have hb := residue d h x.1 b
  change ((encode h (x.1,a)).val * 16 + x.2.val) % 512 =
    ((encode h (x.1,b)).val * 16 + x.2.val) % 512
  omega

def marks (h : g * (go * 2) = U) (P : Fin q → Own1 (go * 2)) (e : Fin q → Fin g) :=
  fun i => (stamp h (P i) (e i)).1.val

theorem inOwner (d : Layout go g) (h : g * (go * 2) = U) (P : Fin q → Own1 (go * 2))
    (e : Fin q → Fin g) (t : Own0 (go * 2) g) :
    peers (marks h P e) (encode h t).val = (univ.filter fun i => (P i).1 = t.1) := by
  obtain ⟨u,a⟩ := t
  ext i
  simp only [peers, marks, stamp, mem_filter, mem_univ, true_and, residue d h, Fin.val_inj]

theorem innerOwner (h : g * (go * 2) = U) (P : Fin q → Own1 (go * 2))
    (e : Fin q → Fin g) (t : Own0 (go * 2) g) (S : Finset (Fin q))
    (he : S = (univ.filter fun i => (P i).1 = t.1)) :
    (univ.filter fun i : S => marks h P e i.val = (encode h t).val) =
       ow t.2 (fun i : S => e i.val) := by
  ext i
  have hi := (mem_filter.mp (he ▸ i.property : i.val ∈ univ.filter fun j => (P j).1 = t.1)).2
  obtain ⟨u,a⟩ := t
  simp only [marks, stamp, ow, mem_filter, mem_univ, true_and, Fin.val_inj, Equiv.apply_eq_iff_eq,
    Prod.mk.injEq, hi]

theorem indexed (d : Layout go g) (h : g * (go * 2) = U) (P : Fin q → Own1 (go * 2))
    (e : Fin q → Fin g) (t : Own0 (go * 2) g) (l m : L16) :
    let S := univ.filter fun i => (P i).1 = t.1
    let M := ow t.2 (fun i : S => e i.val)
    firstMoment Row.first (marks h P e) (encode h t).val l (fun i => (P i).2) =
      single M l (P512S.lf S P) ∧
    pairMoment Row.first (marks h P e) (encode h t).val l m (fun i => (P i).2) =
      paired M l m (P512S.lf S P) := by
  unfold firstMoment pairMoment withinOwner
  dsimp only
  erw [inOwner d h P e t,innerOwner h P e t _ rfl]
  exact ⟨rfl,rfl⟩

theorem front_mean (d : Layout go g) (h : g * (go * 2) = U) (P : Fin q → Own1 (go * 2))
    (t s : Own0 (go * 2) g) (l m : L16) :
    umean (Fin q → Fin g) (fun e =>
      front (fun i => stamp h (P i) (e i)) (encode h t,l) (encode h s,m)) = cv2 P t s l m := by
  refine umean_congr fun e => ?_
  unfold front
  simp only [Fin.val_inj, Equiv.apply_eq_iff_eq]
  split
  · exact (indexed d h P e t l m).2
  · exact congrArg₂ (· * ·) (indexed d h P e t l m).1 (indexed d h P e s m l).1

structure Same (x y : Pth U) : Prop where
  start : own x 1 = own y 1
  leaves : ∀ i, 1 ≤ i → Row.lf x i = Row.lf y i

theorem Same.owner {x y : Pth U} (h : Same x y) (i : ℕ) (hi : 1 ≤ i) :
    own x i = own y i := by
  induction i, hi using Nat.le_induction with
  | base => exact h.start
  | succ i hi ih => rw [own, own, ih, h.leaves _ hi]

theorem formed {x y : Start U} (ho : owner1 x = owner1 y) (l : L16) (t : Back) :
    Same (make x l t) (make y l t) where
  start := ho
  leaves i hi := by
    cases i with
    | zero => omega
    | succ i => unfold Row.lf; split <;> rfl

theorem after_frac {x y : Pth U} (h : Same x y) {v w : Visitors U q}
    (hv : ∀ i, Same (v i) (w i)) (r : Fin 15) (hr : 1 ≤ r.val) (b : Fin q → Slot r) :
    frac (lane x) v x r b = frac (lane y) w y r b := by
  rw [same_lane y x h.start]
  refine umean_congr fun a => ?_
  have eq : direct (lane y) v x r b a ↔ direct (lane y) w y r b a := by
    simp only [direct, help, hit, leaf, h.owner _ hr, fun i => (hv i).owner _ hr,
      fun i => (hv i).owner (r.val+1) (by omega), h.leaves _ hr, fun i => (hv i).leaves _ hr]
  classical
  exact if_congr eq rfl rfl

-- Keep the diagonal flag separate even when the two starts collapse to the same owner.
def later (drop : Bool) (w : Fin q → Start U) (x y : Start U) :=
  cost (fun z l m => mid w x y z l m * cost (fun (b : Fin q → Back) t u =>
    if drop = true ∧ m = l ∧ u = t then 0 else
      ∏ j : Fin 13, exactLaw (fun i => make (w i) (z i) (b i)) (make x l t) (make y m u) j.succ.succ))

theorem later_eq {v w : Fin q → Start U} {x y x' y' : Start U}
    (h : ∀ i, owner1 (v i) = owner1 (w i)) (hx : owner1 x = owner1 x')
    (hy : owner1 y = owner1 y') :
    remaining v x y = later (decide (y = x)) w x' y' := by
  refine cost_congr fun z l m => congrArg₂ (· * ·) ?_ ?_
  · have a : label x = label x' := same_lane (make x' l (fun _ => ⟨0,by positivity⟩))
      (make x l (fun _ => ⟨0,by positivity⟩)) hx
    have b : label y = label y' := same_lane (make y' m (fun _ => ⟨0,by positivity⟩))
      (make y m (fun _ => ⟨0,by positivity⟩)) hy
    simp only [mid, h, hx, hy, a, b]
  · refine cost_congr fun b t u => ?_
    simp only [decide_eq_true_eq]
    split
    · rfl
    refine prod_congr rfl fun j _ => umean_congr fun a => ?_
    exact congrArg₂ (· * ·)
      (after_frac (formed hx l t) (fun i => formed (h i) (z i) (b i)) j.succ.succ (by simp) a)
      (after_frac (formed hy m u) (fun i => formed (h i) (z i) (b i)) j.succ.succ (by simp) a)

def future (d : Layout go g) (h : g * (go * 2) = U) (drop : Bool)
    (P : Fin q → Own1 (go * 2)) (x y : Own1 (go * 2)) :=
  let mark := fun u => stamp h u ⟨0,d.pos⟩
  later drop (fun i => mark (P i)) (mark x) (mark y)

def SuffixLaw (q : ℕ) (d : Layout go g) (h : g * (go * 2) = U) (X : R1T) :=
  Val1 (I := Fin q) q X (future d h false) (fun P x => future d h true P x x)

def visitorEquiv (h : g * (go * 2) = U) :
    (Fin q → Own1 (go * 2)) × (Fin q → Fin g) ≃ (Fin q → Start U) :=
  (Equiv.arrowProdEquivProdArrow (Fin q) (fun _ => Own1 (go * 2)) (fun _ => Fin g)).symm.trans
    (Equiv.arrowCongr (Equiv.refl _) ((Equiv.prodAssoc _ _ _).trans
      ((Equiv.prodCongr (Equiv.refl _) (Equiv.prodComm _ _)).trans
        ((Equiv.prodAssoc _ _ _).symm.trans (Equiv.prodCongr (encode h) (Equiv.refl _))))))

theorem condition (d : Layout go g) (h : g * (go * 2) = U)
    (t s : Own0 (go * 2) g) (l m : L16) :
    visit q (encode h t,l) (encode h s,m) =
    umean (Fin q → Own1 (go * 2)) (fun P => cv2 P t s l m *
      if s = t ∧ m = l then future d h true P (nx0 t l) (nx0 t l)
      else future d h false P (nx0 t l) (nx0 s m)) := by
  unfold visit
  rw [← umean_equiv (visitorEquiv (q := q) h),umean_prod]
  refine umean_congr fun P => ?_
  rw [← front_mean d h, ← umean_mul_right]
  refine umean_congr fun e => congrArg₂ (· * ·) rfl ?_
  change remaining (fun i => stamp h (P i) (e i)) (encode h t,l) (encode h s,m) = _
  rw [later_eq (x := (encode h t,l)) (y := (encode h s,m)) (fun i => sameNext d h (P i) (e i) ⟨0,d.pos⟩)
    (sameNext d h (nx0 t l) t.2 ⟨0,d.pos⟩) (sameNext d h (nx0 s m) s.2 ⟨0,d.pos⟩)]
  simp only [Prod.mk.injEq, Equiv.apply_eq_iff_eq]
  by_cases a : s = t
  · subst s; by_cases b : m = l
    · subst m; simp only [decide_true, and_self, if_true]; rfl
    · simp only [b, decide_false, and_false, if_false]; rfl
  · simp only [a, decide_false, false_and, if_false]; rfl

theorem shrink {X : R1T} {L : R0T} (hi : q ≤ 28) (v : Valid 28 X L) : Valid q X L where
  k2 Z _ _ M l x h := v.k2 Z M l x (h.trans hi)
  j Z _ _ M N l x hd h := v.j Z M N l x hd (h.trans hi)
  ku Z _ _ M l x h := v.ku Z M l x (h.trans hi)
  fs e ne f hf Z _ _ l x z h := v.fs e ne f hf Z l x z (h.trans hi)
  fp e ne f hf Z _ _ M l x h := v.fp e ne f hf Z M l x (h.trans hi)
  fq e f hf Z _ _ M l x h := v.fq e f hf Z M l x (h.trans hi)
  ps e ne Z _ _ l x z h := v.ps e ne Z l x z (h.trans hi)
  pp e ne Z _ _ M l x h := v.pp e ne Z M l x (h.trans hi)
  pq e Z _ _ M l x h := v.pq e Z M l x (h.trans hi)

theorem six {c : Cut} (hi : q ≤ 28) (d : Layout c.groups c.mult)
    (h : c.mult * (c.groups * 2) = U)
    (closed : (hand q c).X.Ok q) (law : SuffixLaw q d h (hand q c).X) : Cases U q c := by
  intro _ t s l m
  rw [condition d h]
  exact oneCell (by rcases d.groups with a|a <;> omega) (Fintype.card_fin q)
    closed (shrink hi (occupancy _)) law t s l m

theorem layout {q i : ℕ} (lo : 2 ≤ q) (hi : q ≤ 28) (route : i < 3) :
    Layout (selected q i).groups (selected q i).mult := by
  have hc := cuts lo hi route
  refine ⟨hc.2.2.2.1,hc.2.2.2.2.1,?_⟩
  interval_cases i <;> interval_cases q <;> first | exact fun _ => rfl | exact fun h => (show (16:ℕ) ≠ 8 by decide) h |>.elim

def suffixOK (q i : ℕ) (lo : 2 ≤ q) (hi : q ≤ 28) (route : i < 3) :=
  SuffixLaw q (layout lo hi route) (shape lo hi route) (hand q (selected q i)).X
theorem from_suffix {q i : ℕ} (lo : 2 ≤ q) (hi : q ≤ 28) (route : i < 3)
    (closed : (hand q (selected q i)).X.Ok q) (law : suffixOK q i lo hi route) :
    PairLe (owners i) q (Loss.units 320 (Window.source7 i q).raw) :=
  from_cases lo hi route (six hi (layout lo hi route) (shape lo hi route) closed law)
end
end Pair54.Local11
namespace Pair54.Local11
open P512S Finset Row
open ShrincsGolfCandidate.CodeW (umean umean_mono)
noncomputable section
variable {q go g U : ℕ}

def code1 (t : Own1 (go * 2)) := 16 * t.1.val + t.2.val

theorem stamp1 (d : Layout go g) (h : g * (go * 2) = U) (t : Own1 (go * 2)) (a : Fin g) :
    owner1 (stamp h t a) = code1 t := by
  have ha := residue d h t.1 a
  change ((encode h (t.1,a)).val * 16 + t.2.val) % 512 = 16*t.1.val + t.2.val
  rcases d.groups with rfl|rfl <;> omega

theorem code_inj {x y : Own1 (go * 2)} : code1 x = code1 y ↔ x = y := by
  constructor
  · intro a; unfold code1 at a
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  · exact congrArg _

theorem atGroup (p : Fin q → Own1 (go * 2)) (t : Own1 (go * 2)) :
    peers (fun i => code1 (p i)) (code1 t) = c1G p t := by
  ext i
  rw [m1G]
  erw [peers, mem_filter, and_iff_right (mem_univ i), ← Fin.val_inj]
  unfold code1
  omega

def first1 (s : Bool) (p : Fin q → Own1 (go * 2)) (t : Own1 (go * 2)) (l : L16) (r : Fin q → L16) :=
  Mix11.mass s (own1 p t) l (fun i => r i.val)

theorem one_rank (p : Fin q → Own1 (go * 2)) (t : Own1 (go * 2)) (l : L16)
    (r : Fin q → L16) (s : Bool) :
    firstMoment (book 16 s 1) (fun i => code1 (p i)) (code1 t) l r = first1 s p t l r := by
  unfold firstMoment withinOwner
  dsimp only
  erw [atGroup p t]
  have eq : (univ.filter fun i : c1G p t => code1 (p i.val) = code1 t) = own1 p t := by
    ext; simp only [own1,mem_filter,code_inj]
  erw [eq]
  rfl

def mark16 (t : Own1 16) := stamp (go := 8) (g := 1) (U := 16) rfl t 0
def middle16 (p : Fin q → Own1 16) (t u : Own1 16) (r : Fin q → L16) (l m : L16) :=
  mid (fun i => mark16 (p i)) (mark16 t) (mark16 u) r l m

theorem different16 (p : Fin q → Own1 16) {t u : Own1 16} (ne : t ≠ u) (r : Fin q → L16) (l m : L16) :
    middle16 p t u r l m =
      first1 (go := 8) (label (mark16 t)) p t l r * first1 (go := 8) (label (mark16 u)) p u m r := by
  have d : Layout 8 1 := ⟨Or.inl rfl,le_rfl,fun _ => rfl⟩
  have sc (x : Own1 16) : owner1 (mark16 x) = code1 (go := 8) x := stamp1 d rfl x 0
  unfold middle16 mid
  simp only [sc,code_inj, if_neg ne]
  exact congrArg₂ (· * ·) (one_rank (go := 8) p t l r _) (one_rank (go := 8) p u m r _)

-- Transport the two rank sums to one shared visitor group before applying mixed.
theorem mixed_group (p : Fin q → Own1 16) {t u : Own1 16} (ne : t ≠ u)
    (eG : c1G p u = c1G p t) (l : L16) {x : ℕ}
    (hi : q ≤ 28) (hx : x ≤ (c1G p t).card) :
    umean (Fin q → L16) (fun r => if hs (c1G p t) {l} r = x then
      middle16 p t u r l l * (1382/1024)^hs (c1G p t) {l+8} r else 0) ≤
      P512G.jT 8 29 Split.uJ Split.uJb (s1A p t) (s1A p u) ((c1G p t).card - s1A p t - s1A p u) x := by
  have gen : ∀ S : Finset (Fin q), S = c1G p u → ∃ M : Finset S,
      M.card = s1A p u ∧ (∀ i, i ∈ M ↔ p i.val = u) ∧ ∀ r : Fin q → L16,
      first1 (go := 8) (label (mark16 u)) p u l r =
        Mix11.mass (label (mark16 u)) M l (fun i : S => r i.val) := by
    rintro S rfl
    exact ⟨own1 p u,card_own1 p u,fun i => by simp [own1],fun _ => rfl⟩
  obtain ⟨M,cm,mm,em⟩ := gen _ eG.symm
  have dm : Disjoint (own1 p t) M := by
    refine disjoint_left.mpr fun i a b => ne ((mem_filter.mp a).2.symm.trans ((mm i).mp b))
  have cq := card_le_univ (c1G p t)
  rw [Fintype.card_fin] at cq
  have v := Mix11.mixed (label (mark16 t)) (label (mark16 u)) dm
    (by rw [cG]; omega) (x := x) (by rw [cG]; omega) l
  rw [← toG,card_own1,cG,cm] at v
  simp only [different16 p ne,em]
  simp only [hs_in] at v
  exact v

theorem diag16 (p : Fin q → Own1 16) {t u : Own1 16} (ne : t ≠ u)
    (hg : t.1.val % 2 = u.1.val % 2 ∧ t.2 = u.2) (l : L16) (hi : q ≤ 28)
    {V : Tab} (hV : HClo q (1382/1024) V) :
    let G := c1G p t
    let H := c1L p t \ G
    let O := (c1L p t)ᶜ
    umean (Fin q → L16) (fun r => middle16 p t u r l l *
      V (hs G {l} r) (hs H {l} r) (hs O {l} r + hs univ {l+8} r)) ≤
      ∑ x ∈ range (G.card + 1), P512G.jT 8 29 Split.uJ Split.uJb (s1A p t) (s1A p u)
        (G.card - s1A p t - s1A p u) x * b16 (14 / 16) V x H.card O.card := by
  have eG : c1G p u = c1G p t := by ext i; rw [m1G,m1G,hg.1,hg.2]
  have dep : Dep (c1G p t) (fun r => middle16 p t u r l l) := by
    intro r r' e
    have hu : ∀ i ∈ c1G p u, r i = r' i := eG.symm ▸ e
    simp only [different16 p ne,first1,funext (fun i : c1G p t => e i.val i.property),
      funext (fun i : c1G p u => hu i.val i.property)]
  have nn (r : Fin q → L16) : 0 ≤ middle16 p t u r l l := by
    rw [different16 p ne]
    exact mul_nonneg (Mix11.nonneg _ _ _ _) (Mix11.nonneg _ _ _ _)
  have part := part1 (Fintype.card_fin q) p t
  have pc := part.card
  refine (diagZ part hV l nn dep).trans (sum_le_sum fun x hx => ?_)
  have := mem_range.mp hx
  exact mul_le_mul_of_nonneg_right (mixed_group p ne eG l hi (by omega))
    (b16_nn (by norm_num) hV.nn (by omega))
end
end Pair54.Local11
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000
namespace Pair54.Local11
open P512V P512K P512P P512S Row
open P512G (al al_ok get get_eq eqL cnd fN_eq fLL_eq fL3_eq)
noncomputable section

-- Positive-owner rows have support through the total group size.
def support (K : P512K.T3) : Bool :=
  al (fun c => al (fun b => al (fun z => Nat.beq z 0)
      ((get [] (get [] K (c+1)) b).drop (c+2+b)))
    (List.range (28-c))) (List.range 8)
def slope (k : ℕ) (K : P512K.T3) : Bool :=
  al (fun b => eqL (fun x y => Nat.ble (x * 1024) (k * y))
      (get [] (get [] K 0) (b+1)) (get [] (get [] K 0) b)) (List.range 28)

theorem each {f : ℕ → ℕ → Bool} (h0 : f 0 0 = true)
    (a b : List ℕ) (h : eqL f a b = true) (j : ℕ) : f (get 0 a j) (get 0 b j) = true := by
  induction a generalizing b j with
  | nil => cases b with
    | nil => simpa [get_eq] using h0
    | cons => exact absurd h Bool.false_ne_true
  | cons x a ih => cases b with
    | nil => exact absurd h Bool.false_ne_true
    | cons y b =>
      change cond (f x y) (eqL f a b) false = true at h
      cases j with
      | zero => exact (cnd h).1
      | succ j => exact ih b (cnd h).2 j

theorem regular {k : ℕ} {K : P512K.T3} (z : support K = true) (c : slope k K = true) :
    RH k [] K where
  ge a b y _ _ := by simp [P512G.rd,get_eq]
  z a b y ha hab hy := by
    obtain ⟨i,hi⟩ : ∃ i, min a 8 = i + 1 := ⟨min a 8 - 1,by omega⟩
    rw [rd3_eq,rw3,hi]
    have s := al_ok (al_ok z i (List.mem_range.mpr (by omega))) (a+b-(i+1))
      (List.mem_range.mpr (by omega))
    have p := get_bd (m := 0) (fun v hv => (Nat.eq_of_beq_eq_true (al_ok s v hv)).le) (y-(a+b+1))
    rw [get_eq,List.getD_eq_getElem?_getD,List.getElem?_drop,
        show i+2+(a+b-(i+1))+(y-(a+b+1)) = y by omega] at p
    rw [get_eq,List.getD_eq_getElem?_getD]
    exact Nat.eq_zero_of_le_zero p
  c b y hb := by
    simp only [rd3_eq, rw3, Nat.zero_min, Nat.zero_add, Nat.sub_zero]
    exact Nat.le_of_ble_eq_true (each (by simp) _ _ (al_ok c b (List.mem_range.mpr (by omega))) y)

def Good (A : Ls0) : Prop :=
  ∀ i < 5, RH (if i = 0 then 3431 else 4096) [] (get [] A.K i)

theorem product_ok {q e : ℕ} {b P : P512K.T3} {A : List (ℕ × T2)} (h : stP q A b P = true) :
    YClo q 4 (tabQ P e) ∧ HClo q (1229 / 1024) (tabQ P e) := by
  unfold stP at h
  rw [fLL_eq, fL3_eq] at h
  obtain ⟨_,h⟩ := cnd h
  obtain ⟨p2,h⟩ := cnd h
  obtain ⟨p3,h⟩ := cnd h
  exact ⟨ckB_ok p2 p3 (by norm_num) (by norm_num) _,ckH_ok (cnd h).1 (by norm_num) (by norm_num) _⟩

theorem ok_of {q n : ℕ} {c : Cut} (hq : q ≤ 28) (hc : Checked q n c) (good : Good c.A) :
    (hand q c).X.Ok q := by
  have H := hc.1
  have h := hc.2.2.1
  have pH := product_ok (e := c.S.eY) H.H
  have pD := product_ok (e := c.S.eY) H.D
  have mO : ckH q 1382 c.C.o.MO = true := by
    have := H.O; unfold P512K.stM at this; rw [fN_eq, fLL_eq, fL3_eq] at this; exact (cnd this).2
  have mT : ckH q 1434 c.C.o.MT = true := by
    have := H.M; unfold P512K.stM at this; rw [fN_eq, fLL_eq, fL3_eq] at this; exact (cnd this).2
  obtain ⟨s0, h⟩ := a2 h; obtain ⟨s1, h⟩ := a2 h; obtain ⟨s2, h⟩ := a2 h; obtain ⟨-, h⟩ := a2 h; obtain ⟨-, h⟩ := a2 h
  obtain ⟨l0, h⟩ := a2 h; obtain ⟨l1, h⟩ := a2 h; obtain ⟨l2, h⟩ := a2 h; obtain ⟨l3, l4⟩ := a2 h
  have e0 : (hand q c).V0 = forms q c 0 := rfl
  have e1 : (hand q c).V1 = forms q c 1 := rfl
  have e2 : (hand q c).V2 = forms q c 2 := rfl
  have e3 : (hand q c).V3 = forms q c 3 := rfl
  have e4 : (hand q c).V4 = forms q c 4 := rfl
  have f0 : Fm0.Ok q ⟨(hand q c).V0, 3431 / 1024, 1233 / 1024, 1058 / 1024⟩ := by
    rw [e0]; exact fm_ok (e := 1048577 / 2 ^ (c.S.eE + 20)) hq (by norm_num) (by positivity) (by norm_num) (by norm_num) (good 0 (by decide)) s0 l0 (fun x y => mul_div_assoc _ _ _) rfl
  have f1 : Fm0.Ok q ⟨(hand q c).V1, 4, 1256 / 1024, 1102 / 1024⟩ := by
    rw [e1]; exact fm_ok (e := 1 / 2 ^ (2 * c.S.h1)) hq (by norm_num) (by positivity) (by norm_num) (by norm_num) (good 1 (by decide)) s1 l1 (fun x y => div_eq_mul_one_div _ _) rfl
  have f2 : Fm0.Ok q ⟨(hand q c).V2, 4, 1353 / 1024, 1073 / 1024⟩ := by
    rw [e2]; exact fm_ok (e := 1 / 2 ^ (2 * c.S.h2)) hq (by norm_num) (by positivity) (by norm_num) (by norm_num) (good 2 (by decide)) s2 l2 (fun x y => div_eq_mul_one_div _ _) rfl
  have f3 : Fm0.Ok q ⟨(hand q c).V3, 4, 1179 / 1024, 1102 / 1024⟩ := by
    rw [e3]; exact fm_ok (e := 2 / 2 ^ (2 * c.S.h1)) hq (by norm_num) (by positivity) (by norm_num) (by norm_num) (good 3 (by decide)) s1 l3 (fun x y => mul_div_left_comm _ _ _) rfl
  have f4 : Fm0.Ok q ⟨(hand q c).V4, 4, 1213 / 1024, 1073 / 1024⟩ := by
    rw [e4]; exact fm_ok (e := 2 / 2 ^ (2 * c.S.h2)) hq (by norm_num) (by positivity) (by norm_num) (by norm_num) (good 4 (by decide)) s2 l4 (fun x y => mul_div_left_comm _ _ _) rfl

  refine ⟨ckH_ok mO (by norm_num [Dt1.X]) (by norm_num) _,
    ckH_ok mT (by norm_num [Dt1.X]) (by norm_num) _,?_,?_,by norm_num [Dt1.X],
    fun e f hf => ?_,fun e => ?_,fun e => ?_⟩
  · intro a a' d r _
    change 0 ≤ P512Z.uQ c.C.o.U (c.S.eV + 40) a a' d r
    unfold P512Z.uQ; positivity
  · intro a a' d r hs
    obtain ⟨u,hu,h1,-⟩ := stU_ok H.U (show a + a' + d + r ≤ q by omega)
    change P512Z.uQ c.C.o.U (c.S.eV + 40) a a' d (r + 1) ≤ 1229 / 1024 * P512Z.uQ c.C.o.U (c.S.eV + 40) a a' d r
    rw [hu, hu]; exact k_up (by norm_num) _ h1
  · unfold R1T.fs at hf
    split_ifs at hf
    · simp only [Dt1.X,List.mem_cons,List.not_mem_nil,or_false] at hf
      rcases hf with rfl|rfl|rfl <;> assumption
    · simp only [Dt1.X,List.mem_cons,List.not_mem_nil,or_false] at hf
      rcases hf with rfl|rfl <;> assumption
  · unfold R1T.P; split_ifs; exacts [pH.1,pD.1]
  · unfold R1T.P; split_ifs; exacts [pH.2,pD.2]

theorem good0 : Good Wide.L0r := by
  intro i hi
  interval_cases i <;> apply regular <;> decide +kernel

theorem good2 : Good Split.Test2.L0r := by
  intro i hi
  interval_cases i <;> apply regular <;> decide +kernel

theorem good3 : Good Split.Test3.L0r := by
  intro i hi
  interval_cases i <;> apply regular <;> decide +kernel

theorem good4 : Good Split.Test4.L0r := by
  intro i hi
  interval_cases i <;> apply regular <;> decide +kernel

theorem good5 : Good Split.Test5.L0r := by
  intro i hi
  interval_cases i <;> apply regular <;> decide +kernel

theorem good6 : Good Split.Test6.L0r := by
  intro i hi
  interval_cases i <;> apply regular <;> decide +kernel

theorem good7 : Good Split.Test7.L0r := by
  intro i hi
  interval_cases i <;> apply regular <;> decide +kernel

theorem good8 : Good Split.Test8.L0r := by
  intro i hi
  interval_cases i <;> apply regular <;> decide +kernel

theorem good9 : Good Split.Test9.L0r := by
  intro i hi
  interval_cases i <;> apply regular <;> decide +kernel

theorem good10 : Good Split.Test10.L0r := by
  intro i hi
  interval_cases i <;> apply regular <;> decide +kernel

theorem good11 : Good Split.Test11.L0r := by
  intro i hi
  interval_cases i <;> apply regular <;> decide +kernel

theorem good12 : Good Split.Test12.L0r := by
  intro i hi
  interval_cases i <;> apply regular <;> decide +kernel

theorem good13 : Good Split.Test13.L0r := by
  intro i hi
  interval_cases i <;> apply regular <;> decide +kernel

theorem good14 : Good Split.Test14.L0r := by
  intro i hi
  interval_cases i <;> apply regular <;> decide +kernel

theorem good15 : Good Split.Test15.L0r := by
  intro i hi
  interval_cases i <;> apply regular <;> decide +kernel

theorem good16 : Good Split.Test16.L0r := by
  intro i hi
  interval_cases i <;> apply regular <;> decide +kernel

theorem good17 : Good Split.Test17.L0r := by
  intro i hi
  interval_cases i <;> apply regular <;> decide +kernel

theorem good18 : Good Split.Test18.L0r := by
  intro i hi
  interval_cases i <;> apply regular <;> decide +kernel

theorem good19 : Good Split.Test19.L0r := by
  intro i hi
  interval_cases i <;> apply regular <;> decide +kernel

theorem good20 : Good Split.Test20.L0r := by
  intro i hi
  interval_cases i <;> apply regular <;> decide +kernel

theorem good21 : Good Split.Test21.L0r := by
  intro i hi
  interval_cases i <;> apply regular <;> decide +kernel

theorem good22 : Good Split.Test22.L0r := by
  intro i hi
  interval_cases i <;> apply regular <;> decide +kernel

theorem good23 : Good Split.Test23.L0r := by
  intro i hi
  interval_cases i <;> apply regular <;> decide +kernel

theorem good24 : Good Split.Test24.L0r := by
  intro i hi
  interval_cases i <;> apply regular <;> decide +kernel

theorem good25 : Good Split.Test25.L0r := by
  intro i hi
  interval_cases i <;> apply regular <;> decide +kernel

theorem good26 : Good Split.Test26.L0r := by
  intro i hi
  interval_cases i <;> apply regular <;> decide +kernel

theorem good27 : Good Split.Test27.L0r := by
  intro i hi
  interval_cases i <;> apply regular <;> decide +kernel

theorem good28 : Good Split.L0r := by
  intro i hi
  interval_cases i <;> apply regular <;> decide +kernel

theorem closed {q i : ℕ} (lo : 2 ≤ q) (hi : q ≤ 28) (route : i < 3) :
    (hand q (selected q i)).X.Ok q := by
  refine ok_of hi (cuts lo hi route) ?_
  by_cases a : i = 0
  · subst i; interval_cases q
    · exact good2
    · exact good3
    · exact good4
    · exact good5
    · exact good6
    · exact good7
    · exact good8
    · exact good9
    · exact good10
    · exact good11
    · exact good12
    · exact good13
    · exact good14
    · exact good15
    · exact good16
    · exact good17
    · exact good18
    · exact good19
    · exact good20
    · exact good21
    · exact good22
    · exact good23
    · exact good24
    · exact good25
    · exact good26
    · exact good27
    · exact good28
  · interval_cases i
    · contradiction
    all_goals interval_cases q <;> exact good0
end
end Pair54.Local11
namespace Pair54.Local11
open P512S Finset Row Window
open Loss (units)
open ShrincsGolfCandidate.CodeW (umean umean_mono umean_congr umean_const umean_sum)
noncomputable section
variable {q : ℕ}

def back16 (p : Fin q → Own1 16) (t u : Own1 16) (r : Fin q → L16) (l m : L16) :=
  cost (fun (b : Fin q → Back) x y =>
    ∏ j : Fin 13, exactLaw (fun i => make (mark16 (p i)) (r i) (b i))
      (make (mark16 t) l x) (make (mark16 u) m y) j.succ.succ)

def other16 (p : Fin q → Own1 16) (t u : Own1 16) (l : L16) :=
  ∑ m ∈ univ.erase l, umean (Fin q → L16) (fun r => middle16 p t u r l m * back16 p t u r l m)

def paid16 (p : Fin q → Own1 16) (t u : Own1 16) (V : Tab) :=
  let G := c1G p t
  let H := c1L p t \ G
  let O := (c1L p t)ᶜ
  ∑ x ∈ range (G.card + 1), P512G.jT 8 29 Split.uJ Split.uJb (s1A p t) (s1A p u)
    (G.card - s1A p t - s1A p u) x * b16 (14 / 16) V x H.card O.card

-- The two original starts differ. The suffix keeps its diagonal after a merger.
theorem merger16 (d : Layout 8 1) (p : Fin q → Own1 16) {t u : Own1 16} (ne : t ≠ u)
    (hg : t.1.val % 2 = u.1.val % 2 ∧ t.2 = u.2) (hi : q ≤ 28)
    {V : Tab} (hV : HClo q (1382/1024) V)
    (laterBound : ∀ l r, back16 p t u r l l ≤
      V (hs (c1G p t) {l} r) (hs (c1L p t \ c1G p t) {l} r)
        (hs (c1L p t)ᶜ {l} r + hs univ {l+8} r))
    {B : ℚ} (rest : ∀ l, paid16 p t u V + other16 p t u l ≤ B) :
    future (U := 16) d rfl false p t u ≤ B := by
  have eq : future (U := 16) d rfl false p t u =
      cost (fun r l m => middle16 p t u r l m * back16 p t u r l m) := by
    refine cost_congr fun r l m => congrArg₂ (· * ·) rfl ?_
    refine cost_congr fun b x y => ?_
    simp only [Bool.false_eq_true,false_and,if_false]
    rfl
  rw [eq,cost,switch]
  refine (umean_mono fun l => ?_).trans_eq (umean_const L16 B)
  rw [umean_sum,← add_sum_erase _ _ (mem_univ l)]
  refine (add_le_add_left ?_ _).trans (rest l)
  refine (umean_mono fun r => ?_).trans (diag16 p ne hg l hi hV)
  apply mul_le_mul_of_nonneg_left (laterBound l r)
  rw [different16 p ne]
  exact mul_nonneg (Mix11.nonneg _ _ _ _) (Mix11.nonneg _ _ _ _)

theorem visitor_cases {i : ℕ} (lo : 2 ≤ q) (hi : q ≤ 28) (route : i < 3)
    (law : suffixOK q i lo hi route) : Cases (owners i) q (selected q i) :=
  six hi (layout lo hi route) (shape lo hi route) (closed lo hi route) law

theorem pair12 {i : ℕ} (lo : 2 ≤ q) (hi : q ≤ 28) (route : i < 3)
    (law : suffixOK q i lo hi route) :
    PairLe (owners i) q (units 320 (source7 i q).raw) :=
  from_cases lo hi route (visitor_cases lo hi route law)

def Outstanding : Prop :=
  ∀ i, ∀ hi : i < 3, ∀ j, ∀ hj : j < 28,
    let U := owners i
    let s := source7 i (j+1)
    marginal U (j+1) 1 ≤ units 200 s.mean ∧ marginal U (j+1) 2 ≤ units 232 s.sec ∧
    Marginal.Bins (coverage (U := U) (q := j+1)) s.bins (Marginal.uniform _) ∧
    (∀ lo : 2 ≤ j+1, suffixOK (j+1) i lo hj hi) ∧
    Counts s.fork (forkShare : Cost U (j+1)) ∧
    Counts s.next2 (earlyShare : Cost U (j+1)) ∧
    Counts s.next3 (lateShare : Cost U (j+1))

theorem gates12 (h : Outstanding) : Gates := by
  apply gates
  intro i hi j hj
  obtain ⟨m,v,b,s,f,e,t⟩ := h i hi j hj
  exact ⟨m,v,b,fun lo => visitor_cases lo hj hi (s lo),f,e,t⟩
end
end Pair54.Local11
