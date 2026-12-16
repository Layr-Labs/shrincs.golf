-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.Match.CodeWLivePairs
import ShrincsGolfCandidate.Match.CodeWLiveRank
import ShrincsGolfCandidate.Match.CodeWTF

/-! The two leaves at the fork share the same visitor samples. Group
by both hit counts, use the packed two-leaf rank polynomial for the
product and retain all assignments in the probability charge. -/
namespace Pair54.Row.Live.Pairs.Fork
open ShrincsGolfCandidate.CodeW Finset Local11
open P512S (Leaf hi dvl full slot slot2)
open PWS (Wd tw)
open ShrincsGolfCandidate.M167_2832.OccDPBridge (umean_restrict_finset)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1500000
variable {q a b i j : ℕ}

abbrev visitors (κ : State q) := ↥(group κ)
def ownSet (κ : State q) : Finset (visitors κ) := univ.filter fun i => κ i = 0

theorem subset_count (κ : State q) (P : Fin q → Prop) [DecidablePred P]
    (h : ∀ i, P i → κ i ≤ 1) :
    (univ.filter P).card = (univ.filter fun i : visitors κ => P i).card := by
  symm
  apply card_bij (fun i _ => i.val)
  · exact fun _ hi => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩
  · exact fun _ _ _ _ e => Subtype.ext e
  · intro j hj
    have e := (mem_filter.mp hj).2
    exact ⟨⟨j,mem_filter.mpr ⟨mem_univ _,h j e⟩⟩,mem_filter.mpr ⟨mem_univ _,e⟩,rfl⟩

theorem owner_count (κ : State q) : (ownSet κ).card = population κ 0 :=
  (subset_count κ (fun i => κ i = 0) fun _ h => by rw [h]; decide).symm

def rank := rank15 13 (by decide) (by decide)

def deal (l : Leaf) (x : Fin q → Leaf) (v : Fin q → Wd) : Sample q 13 :=
  (l,x,fun i => rank (v i))

theorem count_next (κ : State q) (l : Leaf) (x : Fin q → Leaf) (v : Fin q → Wd) :
    population (nextState 13 κ (deal l x v)) 0 = hi (fun i : visitors κ => x i) l := by
  have E (i : Fin q) : nextState 13 κ (deal l x v) i = 0 ↔ κ i ≤ 1 ∧ x i = l := by
    change Mean.nt 13 (κ i) l.val (x i).val = 0 ↔ _
    have H (a : Fin 4) : ![0,0,1,2] a = (0 : Fin 4) ↔ a ≤ 1 := by fin_cases a <;> decide
    simp only [Mean.nt,Fin.val_inj]
    split <;> simp [*]
    split <;> decide
  unfold population
  rw [subset_count κ _ fun i h => ((E i).mp h).1]
  apply congrArg Finset.card
  apply filter_congr
  intro i _
  exact (E i).trans (and_iff_right (mem_filter.mp i.property).2)

theorem amount (U : ℕ) (s : Bool) (κ : State q) (ha : 0 < population κ 0)
    (l : Leaf) (x : Fin q → Leaf) (v : Fin q → Wd) :
    portion U s 13 κ (deal l x v) =
      (tw (ownSet κ) l (fun i => x i) (fun i => v i.val) : ℚ)/255 := by
  classical
  have nc : (ownSet κ).Nonempty := card_pos.mp ((owner_count κ).symm ▸ ha)
  have nz : ∃ i, κ i = 0 := by
    obtain ⟨i,hi⟩ := nc
    exact ⟨i,(mem_filter.mp hi).2⟩
  rw [← PWS.frZ_tw _ _ _ _ (Or.inl nc),PWS.frZ,portion,← umean_equiv rank]
  apply umean_congr
  intro w
  apply if_congr _ rfl rfl
  simp only [accepts,PWS.covZ,nc,nz,true_implies,true_or,and_true,true_and,deal,tip,
    show (13 : Fin 15).val < 14 by decide,if_true,
    show (13 : Fin 15).val ≠ 14 by decide,false_and,or_false,
    show roundL (13 : Fin 15).val = 3 by decide]
  refine ⟨fun f j => ?_,fun f j hj => ?_⟩
  · rcases f j j.isLt with ⟨i,hi,hx,hb⟩ | he
    · let k : visitors κ := ⟨i,mem_filter.mpr ⟨mem_univ _,by rw [hi]; decide⟩⟩
      refine Or.inl ⟨⟨k,mem_filter.mpr ⟨mem_univ _,hi⟩⟩,hx,?_⟩
      rw [digit15 (U := U) s 13 (by decide) (by decide) w,
        digit15 (U := U) s 13 (by decide) (by decide) (v i)]
      exact hb
    · refine Or.inr fun y hy hz => ?_
      obtain ⟨i,ig,hi⟩ := he y.val y.isLt hy hz
      exact ⟨⟨i,mem_filter.mpr ⟨mem_univ _,ig⟩⟩, Fin.ext hi⟩
  · rcases f ⟨j,hj⟩ with ⟨i,hx,hb⟩ | he
    · refine Or.inl ⟨i.val.val,(mem_filter.mp i.property).2,hx,?_⟩
      rw [digit15 (U := U) s 13 (by decide) (by decide) w,
        digit15 (U := U) s 13 (by decide) (by decide) (v i.val)] at hb
      exact hb
    · refine Or.inr fun y hy ha hb => ?_
      obtain ⟨i,hi⟩ := he ⟨y,hy⟩ ha hb
      exact ⟨i.val,(mem_filter.mp i.property).2,congrArg Fin.val hi⟩

variable {Z : Type} [Fintype Z] [DecidableEq Z]
abbrev Draws (M : Finset Z) := (Z → Leaf) × (M → Wd)

def arm (M : Finset Z) (l : Leaf) (p : Draws M) :=
  (tw M l p.1 p.2 : ℚ)/255 * End15.r1 (hi p.1 l)

def pay (M : Finset Z) (l m : Leaf) (c t : ℚ) (p : Draws M) :=
  excess t (c * (arm M l p * arm M m p))

def total (M : Finset Z) (l : Leaf) (c t : ℚ) :=
  ∑ x ∈ univ.erase (0 : Leaf), umean (Draws M) (pay M l (l+x) c t)


theorem reduce (U : ℕ) [NeZero U] (s : Bool) (κ : State q) (ha : 0 < population κ 0)
    (c t : ℚ) :
    (∑ x ∈ univ.erase (0 : Fin 8), lastTwo U s x κ c t) =
      umean Leaf fun l => total (ownSet κ) l c t := by
  let M := ownSet κ
  unfold total
  rw [umean_sum _ (fun x l => umean (Draws M) (pay M l (l+x) c t))]
  apply sum_congr rfl
  intro z _
  rw [lastTwo,umean_prod]
  apply umean_congr
  intro (l : Leaf)
  let f (x : Fin q → Leaf) (v : Fin q → Wd) :=
    pay M l (l+z) c t (fun i => x i,fun i => v i.val)
  have strip (x : Fin q → Leaf) : umean (Fin q → Wd) (f x) =
      umean (M → Wd) fun v => pay M l (l+z) c t (fun i => x i,v) := by
    refine Eq.trans (umean_restrict_finset (group κ)
      (fun v => pay M l (l+z) c t (fun i => x i,fun i => v i.val))) ?_
    exact umean_restrict_finset M (fun v => pay M l (l+z) c t (fun i => x i,v))
  rw [umean_prod,umean_prod (pay M l (l+z) c t)]
  refine Eq.trans ?_ (umean_restrict_finset (group κ) (fun x =>
    umean (M → Wd) fun v => pay M l (l+z) c t (x,v)))
  apply umean_congr
  intro (x : Fin q → Leaf)
  refine Eq.trans ?_ (strip x)
  rw [← umean_equiv (Equiv.arrowCongr (Equiv.refl (Fin q)) rank)]
  apply umean_congr
  intro v
  change excess t (c * (tipMean U s κ (deal l x v) * tipMean U s κ (deal (l+z) x v))) = _
  rw [tipMean,tipMean,amount U s κ ha,amount U s κ ha,count_next,count_next]
  rfl

/- Count every leaf assignment in the probability term. This includes
zero products, which can only reduce the lower bound. -/
def choices := univ.erase (0 : Leaf)

theorem widths : 7 * (8 ^ 6 * 255 ^ 9) < 2 ^ 96 := by decide

theorem seven (l : Leaf) (f : ℕ → ℕ) :
    ∑ x ∈ choices, f (dvl l (l+x)) = 4*f 0 + 2*f 1 + f 2 := by
  have E : ∀ l x : Leaf, x ≠ 0 → dvl l (l+x) ≤ 2 := by decide +kernel
  have counts : ∀ l : Leaf,
      ((choices.filter fun x => dvl l (l+x) = 0).card = 4 ∧
       (choices.filter fun x => dvl l (l+x) = 1).card = 2 ∧
       (choices.filter fun x => dvl l (l+x) = 2).card = 1) := by decide +kernel
  have sub : ∀ x ∈ choices, dvl l (l+x) ∈ range 3 :=
    fun x hx => mem_range.mpr (Nat.lt_succ_iff.mpr (E l x (mem_erase.mp hx).1))
  rw [← sum_fiberwise_of_maps_to sub]
  have atD (d : ℕ) : ∑ x ∈ choices with dvl l (l+x) = d, f (dvl l (l+x)) =
      (choices.filter fun x => dvl l (l+x) = d).card * f d := by
    rw [← smul_eq_mul,← sum_const]
    exact sum_congr rfl fun x hx => congrArg f (mem_filter.mp hx).2
  simp only [atD,sum_range_succ,sum_range_zero,zero_add,(counts l).1,(counts l).2.1,
    (counts l).2.2,one_mul]

def joint (a b i j : ℕ) :=
  slot 96 (PWS.zTs ((2 ^ 96) ^ 32) (2 ^ 96) a b) (32*i+j)
def allHits (a b i j : ℕ) :=
  7 * slot 96 (((2 ^ 96) ^ 32 + 2 ^ 96 + 6) ^ (a+b)) (32*i+j) * 255^a

def cell {M : Finset Z} (l m : Leaf) (p : Draws (Z := Z) M) := (hi p.1 l,hi p.1 m)

theorem joint_eq (M : Finset Z) (l : Leaf) (ha : M.card = a)
    (hs : Fintype.card Z = a+b) (lim : a+b ≤ 6) (hij : i+j ≤ a+b) :
    joint a b i j = ∑ x ∈ choices, ∑ p : Draws M,
      if cell l (l+x) p = (i,j) then tw M l p.1 p.2 * tw M (l+x) p.1 p.2 else 0 := by
  rw [joint,PWS.sl7 (by decide) widths lim (by omega) hij,
    ← seven l (fun d => slot 96 (PWS.zd 96 d a b) (32*i+j))]
  apply sum_congr rfl
  intro x hx
  have ne : l ≠ l+x := fun e => (mem_erase.mp hx).1 (add_eq_left.mp e.symm)
  have e := PWS.zd_eq 96 M ne
  rw [ha,hs,Nat.add_sub_cancel_left] at e
  rw [e,PWS.pk_slot (by decide) widths M (by omega) (by omega) ne (by omega)]
  simp only [cell,Prod.mk.injEq]

theorem allHits_eq (M : Finset Z) (l : Leaf) (ha : M.card = a)
    (hs : Fintype.card Z = a+b) (lim : a+b ≤ 6) (hij : i+j ≤ a+b) :
    allHits a b i j = ∑ x ∈ choices, ∑ p : Draws M,
      if cell l (l+x) p = (i,j) then 1 else 0 := by
  have card : choices.card = 7 := by decide
  rw [allHits,mul_assoc,← card,← smul_eq_mul,← sum_const]
  apply sum_congr rfl
  intro x hx
  have ne : l ≠ l+x := fun e => (mem_erase.mp hx).1 (add_eq_left.mp e.symm)
  have h : ∑ _r : Z → Leaf, 1 < 2^96 := by
    rw [sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,hs,smul_eq_mul,mul_one]
    exact (Nat.pow_le_pow_right (by decide) lim).trans_lt (by decide)
  rw [full hs ne,slot2 (fun _ : Z → Leaf => 1) (fun r => hi r l) (fun r => hi r (l+x))
    (by omega) (fun r => P512S.hi_le r ne hs) h hij,sum_mul,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro r _
  simp only [cell,Prod.mk.injEq,sum_const,card_univ,Fintype.card_fun,Fintype.card_coe,
    ha, Fintype.card_fin,smul_eq_mul]
  exact Nat.mul_comm _ _

abbrev Pair := ℕ × ℕ
def populationSize (a b : ℕ) := 8^(a+b)*255^a
def slope (a b : ℕ) (u : Pair) : ℚ :=
  joint a b u.1 u.2 * (End15.r1 u.1 * End15.r1 u.2 / 255^2) / populationSize a b
def prob (a b : ℕ) (u : Pair) : ℚ := (allHits a b u.1 u.2 : ℚ) / populationSize a b

def masked (M : Finset Z) (l m : Leaf) (u : Pair) (c t : ℚ) (p : Draws M) :=
  if cell l m p = u then pay M l m c t p else 0

theorem single (M : Finset Z) (l : Leaf) (ha : M.card = a)
    (hs : Fintype.card Z = a+b) (lim : a+b ≤ 6) (u : Pair) (hu : u.1+u.2 ≤ a+b) (c t : ℚ) :
    c * slope a b u - t^2 * prob a b u ≤
      ∑ x ∈ choices, umean (Draws M) (masked M l (l+x) u c t) := by
  have D : Fintype.card (Draws M) = populationSize a b := by
    rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fun,Fintype.card_coe,ha,hs,
      Fintype.card_fin,Fintype.card_fin]
    rfl
  rcases u with ⟨i,j⟩
  simp only [slope,prob,umean,D,← sum_div,← mul_div_assoc,← sub_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [joint_eq M l ha hs lim hu,allHits_eq M l ha hs lim hu]
  simp only [Nat.cast_sum,sum_div,sum_mul,mul_sum,← sum_sub_distrib]
  refine sum_le_sum fun x _ => sum_le_sum fun p _ => ?_
  unfold masked
  split
  next h =>
    obtain ⟨e,g⟩ := Prod.mk.inj h
    change hi p.1 l = i at e
    change hi p.1 (l+x) = j at g
    simp only [Nat.cast_mul,Nat.cast_one,mul_one,pay,arm,e,g]
    refine le_trans (le_of_eq ?_) (le_max_right _ _)
    ring
  · simp

def selected (a b : ℕ) (S : Finset Pair) : ℚ × ℚ :=
  (∑ u ∈ S, slope a b u, ∑ u ∈ S, prob a b u)

theorem selected_le (M : Finset Z) (l : Leaf) (ha : M.card = a)
    (hs : Fintype.card Z = a+b) (lim : a+b ≤ 6) (S : Finset Pair)
    (sub : ∀ u ∈ S, u.1+u.2 ≤ a+b) (c t : ℚ) :
    c * (selected a b S).1 - t^2 * (selected a b S).2 ≤ total M l c t := by
  simp only [selected,mul_sum,← sum_sub_distrib]
  refine le_trans (sum_le_sum fun u hu => single M l ha hs lim u (sub u hu) c t) ?_
  rw [sum_comm]
  apply sum_le_sum
  intro x _
  rw [← umean_sum]
  apply umean_mono
  intro p
  simp only [masked,sum_ite_eq]
  split
  · exact le_rfl
  · exact le_max_left _ _

def choose (S : ℕ → ℕ → ℕ → Finset Pair) (a b j : ℕ) : ℚ × ℚ :=
  if 0 < a ∧ a+b ≤ 6 then selected a b ((S a b j).filter fun u => u.1+u.2 ≤ a+b)
  else (0,0)

def base (S : ℕ → ℕ → ℕ → Finset Pair) (p : Pop) (j : ℕ) :=
  choose S (p 0) (p 1) j

theorem base_le (U : ℕ) [NeZero U] (s : Bool) (κ : State q) (S : ℕ → ℕ → ℕ → Finset Pair)
    (j : ℕ) (c t : ℚ) :
    c * (base S (population κ) j).1 - t^2 * (base S (population κ) j).2 ≤
      ∑ x ∈ univ.erase (0 : Fin 8), lastTwo U s x κ c t := by
  unfold base choose
  split
  next h =>
    rw [reduce U s κ h.1,← umean_const Leaf (c * _ - _)]
    apply umean_mono
    intro l
    exact selected_le (ownSet κ) l (owner_count κ)
      ((Fintype.card_coe (group κ)).trans (group_size κ)) h.2 _
      (fun _ hu => (mem_filter.mp hu).2) c t
  · simp only [mul_zero,sub_zero]
    exact sum_nonneg fun _ _ => umean_nonneg fun _ => le_max_left _ _

/- Pack the 21 group configurations separately by owner count. A single
grid of 800 threshold triples supplies all 16 lists in each check. -/
def table : List (List (List (List ℕ))) :=
  [[[], [[1894814]],
   [[71995956, 2842221], [2842221]],
   [[1362423528, 142599864, 3789628], [142599864, 5684442], [3789628]],
   [[23493705008, 3466757400, 236274392, 4737035], [3466757400, 354411588, 9474070], [236274392, 9474070], [4737035]],
   [[345038050400, 70885297320, 7014446240, 353019540, 5684442], [70885297320, 10521669360, 706039080, 14211105], [7014446240, 706039080, 18948140], [353019540, 14211105], [5684442]]],
   [[[6567330134]],
   [[113916225724, 7608980921], [7608980921]],
   [[1647111801640, 214419983376, 8650631708], [214419983376, 15217961842], [8650631708]],
   [[20571756889048, 4075384845300, 333699207528, 9692282495], [4075384845300, 546696146412, 23868593550], [333699207528, 23868593550], [9692282495]],
   [[235061654223552, 62282597475888, 7885220236544, 471753898180, 10733933282], [62282597475888, 12486317099184, 1066567356680, 33560876045], [7885220236544, 1066567356680, 47737187100], [471753898180, 33560876045], [10733933282]]],
   [[[73643579373324, 4307001174513], [4307001174513]],
   [[843228794330352, 122192528037552, 4729794313312], [122192528037552, 8614002349026], [4729794313312]],
   [[9233212163448128, 2033271691134828, 177998454689768, 5152587452111], [2033271691134828, 305708167099140, 13343796662338], [177998454689768, 13343796662338], [5152587452111]],
   [[94750192256348256, 27934560288091032, 3819114201590484, 241061359329972, 5575380590910], [27934560288091032, 6265345959050904, 579319777318956, 18496384114449], [3819114201590484, 579319777318956, 26687593324676], [241061359329972, 18496384114449], [5575380590910]]],
   [[[342217060587348672, 49641306067848792, 1877595581148844], [49641306067848792, 3426893285167986], [1877595581148844]],
   [[3348736268628308784, 781373274788321400, 69971122366926872, 2014754897828791], [781373274788321400, 122404855725926988, 5304488866316830], [69971122366926872, 5304488866316830], [2014754897828791]],
   [[31945939805535654712, 9999906326701894560, 1428308616374131440, 92607878258133452, 2151914214508738], [9999906326701894560, 2391713091818024088, 228572854487743480, 7319243764145621], [1428308616374131440, 228572854487743480, 10608977732633660], [92607878258133452, 7319243764145621], [2151914214508738]]],
   [[[1110379273563637153360, 260644357162095547080, 24170790706959408280, 691085398843951575], [260644357162095547080, 40732994787498125580, 1796387569700778990], [24170790706959408280, 1796387569700778990], [691085398843951575]],
   [[9957931427234750813720, 3207719804599528977200, 470475853760468832320, 31490920146169305620, 731652461174544262], [3207719804599528977200, 787881267020854504320, 76771951833892423640, 2487472968544730565], [470475853760468832320, 76771951833892423640, 3592775139401557980], [31490920146169305620, 2487472968544730565], [731652461174544262]]],
   [[[2983382615853483533530680, 963173356302841229447520, 145171272457881976382160, 10016909097576171874860, 232294412870178478242], [963173356302841229447520, 235737834203371858842960, 23506280485251890517960, 776530548264831938925], [145171272457881976382160, 23506280485251890517960, 1110407852466419920220], [10016909097576171874860, 776530548264831938925], [232294412870178478242]]]]
open PD0 (fn fn1 fn2 fn3 fn_eq)
open P512S (fn1_eq fn2_eq fn3_eq)
open PWT (ot gl)
open P512T (ob CFP CFN zb)
open ShrincsGolfCandidate.M167_2832.SplitLocal (tab)
set_option maxRecDepth 8000
set_option exponentiation.threshold 10000

def count (a b i j : ℕ) :=
  ((((table.getD (a-1) []).getD b []).getD (i-1) []).getD (j-1) 0)

open ShrincsGolfCandidate.M167_2832.SplitLocal (fo get)
def pts (k : ℕ) := PWT.gp (Nat.div k 80) (Nat.mod (Nat.div k 8) 10) (Nat.mod k 8)
def choice (i S : ℕ) (e : List ℕ) (r : List (List ℕ)) :=
  cond (Nat.beq (get 0 e 0) S) (cond (Nat.beq (get 0 e i) 0) r (e :: r)) r

theorem gather_eq (i S : ℕ) :
    fo (choice i S) ([]) (tab 800 pts) = gl i S := by
  unfold gl tab
  generalize List.range 800 = l
  induction l with
  | nil => rfl
  | cons k ks ih =>
    change choice i S (pts k) (fo (choice i S) [] (ShrincsGolfCandidate.M167_2832.SplitLocal.mp pts ks)) = fn1 _ _
    rw [ih,fn1_eq]
    rfl

def testRow (a : ℕ) : Bool :=
  fn (Nat.pow 2 96) fun V => fn (Nat.pow V 32) fun Y =>
  fn2 (tab 800 pts) fun L =>
  fn3 (tab 8 fun S => fo (choice 1 S) [] L) fun P =>
  fn3 (tab 8 fun S => fo (choice 2 S) [] L) fun N =>
  fn2 (ot Y V a 1 2 P N P N) fun OP => fn2 (ot Y V a 2 1 P N N P) fun ON =>
  fn1 (ob CFP CFN OP ON) fun A => fn1 (ob CFP CFN ON OP) fun B =>
  (List.range (7-a)).all fun b =>
    fn (Nat.sub (zb Y V b A) (zb Y V b B)) fun z =>
      (List.range (a+b-1)).all fun x => (List.range (a+b-1-x)).all fun y =>
        Nat.beq (slot 96 z (32*(x+1)+(y+1))) (count a b (x+1) (y+1))

theorem testRow_eq (h : testRow a = true) (lim : a+b ≤ 6)
    (hi : 0 < i) (hj : 0 < j) (sub : i+j ≤ a+b) :
    joint a b i j = count a b i j := by
  unfold testRow at h
  rw [fn_eq,fn_eq,fn2_eq,fn3_eq,fn3_eq,fn2_eq,fn2_eq,fn1_eq,fn1_eq] at h
  simp only [gather_eq] at h
  have e := List.all_eq_true.mp h b (List.mem_range.mpr (by omega))
  rw [fn_eq] at e
  obtain ⟨x,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hi)
  obtain ⟨y,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hj)
  have f := List.all_eq_true.mp e x (List.mem_range.mpr (by omega))
  exact Nat.eq_of_beq_eq_true (List.all_eq_true.mp f y (List.mem_range.mpr (by omega)))
theorem group1 : testRow 1 = true := by decide +kernel
theorem group2 : testRow 2 = true := by decide +kernel
theorem group3 : testRow 3 = true := by decide +kernel
theorem group4 : testRow 4 = true := by decide +kernel
theorem group5 : testRow 5 = true := by decide +kernel
theorem group6 : testRow 6 = true := by decide +kernel

theorem lookup (ha : 0 < a) (lim : a+b ≤ 6) (hi : 0 < i) (hj : 0 < j) (sub : i+j ≤ a+b) :
    joint a b i j = count a b i j := by
  refine testRow_eq ?_ lim hi hj sub
  have : a ≤ 6 := by omega
  interval_cases a
  · exact group1
  · exact group2
  · exact group3
  · exact group4
  · exact group5
  · exact group6

/- Exact terminal means for both nonempty children. -/

open P512L (sw3 tb3 ps3 ng3 bx_nat)
open End15 (S1 np NP tN cA sA_ok eA_eq r1)
def numerator (i : ℕ) :=
  [0,586,23072022,57028129456,87907211086986,114760811513221576].getD i 0

def checkMean (i : ℕ) := P512L.fn4 (tb3 (PWL.eA NP) 11 14 21) fun T =>
  Nat.beq (sw3 0 4 i T) (Nat.add (sw3 1 4 i T) (numerator i))

theorem mean_of_check (h : checkMean i = true) :
    r1 i = (numerator i : ℚ) / (255 * 1020^i) := by
  unfold checkMean at h
  rw [P512L.fn4_eq] at h
  have E := Nat.eq_of_beq_eq_true h
  rw [sA_ok np (g := ps3 tN) (fun i j k a b c => by rw [eA_eq np a b c]; rfl),
    sA_ok np (g := ng3 tN) (fun i j k a b c => by rw [eA_eq np a b c]; rfl)] at E
  have e : S1 i = _ := bx_nat tN cA 10 13 20 i
  rw [r1,e,E,Nat.add_eq,Nat.cast_add,add_sub_cancel_left]

theorem mean (lo : 0 < i) (up : i ≤ 5) :
    r1 i = (numerator i : ℚ) / (255 * 1020^i) := by
  apply mean_of_check
  interval_cases i <;> decide +kernel

def productAt (a b : ℕ) (u : Pair) : ℚ :=
  (count a b u.1 u.2 * (numerator u.1 * (numerator u.2 : ℚ))) /
    (populationSize a b * (255^4 * 1020^(u.1+u.2)))

theorem slope_eq (ha : 0 < a) (lim : a+b ≤ 6) {u : Pair} (hi : 0 < u.1) (hj : 0 < u.2)
    (sub : u.1+u.2 ≤ a+b) : slope a b u = productAt a b u := by
  rw [slope,lookup ha lim hi hj sub,mean hi (by omega),mean hj (by omega),productAt,pow_add]
  rw [populationSize]
  push_cast
  field_simp

end
end Pair54.Row.Live.Pairs.Fork
