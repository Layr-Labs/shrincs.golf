-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.S54W.Grid15
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 30000
namespace Pair54.Local11
open P512S (Owner Leaf shift clA nx1 L16 Own1)
open P512L (ownT ownT_inj lastO)
open PWS (Wd frc frZ dig valP pairRound)
open ShrincsGolfCandidate.CodeW Finset Row
noncomputable section
variable {U q n : ℕ}

set_option maxHeartbeats 600000
open PWS (ownRound)
theorem ownStep15 (Φ : PairFn13 q) (Ψ : OwnFn13 q) (p : Fin q → Owner) (t : Owner) :
    ownRound Φ Ψ p t = cost (fun r l m =>
      draw15 p t t r l m * if m = l then Ψ (fun i => shift (p i) (r i)) (shift t l)
      else Φ (fun i => shift (p i) (r i)) (shift t l) (shift t m)) := by
  refine umean_congr fun r => ?_
  change umean (Fin q → Wd) (fun b => umean Leaf fun l => ∑ m : Leaf,
    frc p t l r b * frc p t m r b * if m = l then Ψ (fun i => shift (p i) (r i)) (shift t l)
    else Φ (fun i => shift (p i) (r i)) (shift t l) (shift t m)) = _
  rw [switch]
  simp only [umean_sum,umean_mul_right,draw15]

def omit15 (k : ℕ) (stop : k+n = 14) (v : Fin q → Road15 n → Pth U)
    (x : Road15 n → Pth U) (b : Fin q → Road15 n) (l m : Road15 n) :=
  if m = l then 0 else bill15 k stop v x x b l m

theorem cutTravel15 (mom : EndMoments14 q) (k : ℕ) (lo : 2 ≤ k) (stop : k+n = 14)
    {v : Fin q → Road15 n → Pth U} {x : Road15 n → Pth U}
    {p : Fin q → Owner} {t : Owner} (hv : ∀ i, Travels15 k (v i) (p i))
    (hx : Travels15 k x t) :
    cost (omit15 k stop v x) ≤ (valP last14 lastO n).2 p t := by
  induction n generalizing k p t with
  | zero =>
    rw [valP]
    change cost _ ≤ 0
    simp [cost,omit15,umean]
  | succ n ih =>
    have hi : k < 14 := by omega
    have st : k+1+n = 14 := by omega
    rw [valP]
    change cost _ ≤ ownRound (valP last14 lastO n).1 (valP last14 lastO n).2 p t
    rw [ownStep15,disintegrate (Fin.consEquiv (fun _ : Fin (n+1) => Leaf))]
    apply costMono15
    intro r l m
    let V := fun i => follow15 (v i) (r i)
    let X := follow15 x l
    let Y := follow15 x m
    have nn : 0 ≤ draw15 p t t r l m := umean_nonneg fun b =>
      mul_nonneg (PWS.frZ_nonneg _ _ _ _) (PWS.frZ_nonneg _ _ _ _)
    have factor (b : Fin q → Road15 n) (a c : Road15 n) :
        bill15 k stop v x x (fun i => Fin.cons (r i) (b i)) (Fin.cons l a) (Fin.cons m c) =
          draw15 p t t r l m * bill15 (k+1) st V X Y b a c := by
      rw [bill15, Fin.prod_univ_succ]
      refine congrArg₂ (· * ·) ?_ ?_
      · have h := joint15 ⟨k,by omega⟩ lo hi (fun i => V i (b i)) (X a) (Y c) r l m
          (fun i => (hv i).leaves (Fin.cons (r i) (b i)) 0)
          (hx.leaves (Fin.cons l a) 0) (hx.leaves (Fin.cons m c) 0)
        change exactLaw _ _ _ _ = draw15
          (fun i => ownT (own (v i (Fin.cons (r i) (b i))) k))
          (ownT (own (x (Fin.cons l a)) k)) (ownT (own (x (Fin.cons m c)) k)) _ _ _ at h
        simp only [fun i => (hv i).tag,hx.tag] at h
        exact h
      · unfold bill15
        refine prod_congr rfl fun i _ => ?_
        apply congrArg (exactLaw (fun j => V j (b j)) (X a) (Y c))
        apply Fin.ext
        simp only [Fin.val_succ]; omega
    have eq (a c : Road15 n) :
        (Fin.consEquiv (fun _ : Fin (n+1) => Leaf)) (m,c) =
        (Fin.consEquiv (fun _ : Fin (n+1) => Leaf)) (l,a) ↔ m = l ∧ c = a := by
      rw [Equiv.apply_eq_iff_eq,Prod.mk.injEq]
    by_cases e : m = l
    · rw [if_pos e]
      subst m
      have bound := ih (k+1) (by omega) st (v := V) (x := X)
        (fun i => advance15 lo hi (hv i) (r i)) (advance15 lo hi hx l)
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left bound nn)
      rw [← pull]
      apply cost_congr
      intro b a c
      simp only [omit15,eq,true_and]
      split
      · rw [mul_zero]
      · exact factor b a c
    · rw [if_neg e]
      have bound := travel15 mom (k+1) (by omega) st (v := V) (x := X) (y := Y)
        (fun i => advance15 lo hi (hv i) (r i)) (advance15 lo hi hx l) (advance15 lo hi hx m)
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left bound nn)
      rw [← pull]
      apply cost_congr
      intro b a c
      simp only [omit15,eq,e,false_and,if_false]
      exact factor b a c
variable {go g : ℕ}
def mark15 (d : Layout go g) (e : g * (go * 2) = U) (t : Own1 (go * 2)) :=
  stamp e t ⟨0,d.pos⟩
def path15 (d : Layout go g) (e : g * (go * 2) = U) (t : Own1 (go * 2)) (l : L16)
    (a : Road15 12) := make (mark15 d e t) l (roads15 a)
theorem visits15 (d : Layout go g) (e : g * (go * 2) = U) (t : Own1 (go * 2)) (l : L16) :
    Travels15 2 (path15 d e t l) (nx1 t l) := by
  constructor
  · intro a
    change ownT (((owner1 (mark15 d e t))*16+l.val)%512) = _
    rw [show owner1 (mark15 d e t) = code1 t from stamp1 d e t _]
    simp only [ownT,nx1,code1,Prod.mk.injEq, Fin.mk.injEq]
    have := t.2.isLt
    have := l.isLt
    omega
  · intro a i
    rw [show 2 + i.val = i.succ.succ.val by simp only [Fin.val_succ]; omega]
    unfold lf
    rw [dif_pos i.succ.succ.isLt]
    rfl

def fee15 (d : Layout go g) (e : g * (go * 2) = U)
    (p : Fin q → Own1 (go * 2)) (t u : Own1 (go * 2)) (r : Fin q → L16) (l m : L16) :=
  mid (fun i => mark15 d e (p i)) (mark15 d e t) (mark15 d e u) r l m

def upper15 (d : Layout go g) (e : g * (go * 2) = U) (drop : Bool)
    (p : Fin q → Own1 (go * 2)) (t u : Own1 (go * 2)) :=
  cost (fun r l m =>
    let P := fun i => nx1 (p i) (r i)
    fee15 d e p t u r l m *
    if drop = true ∧ m = l then (valP last14 lastO 12).2 P (nx1 t l)
    else (valP last14 lastO 12).1 P (nx1 t l) (nx1 u m))

theorem futureLe15 (mom : EndMoments14 q) (d : Layout go g) (e : g * (go * 2) = U)
    (drop : Bool) (p : Fin q → Own1 (go * 2)) (t u : Own1 (go * 2))
    (same : drop = true → u = t) :
    future d e drop p t u ≤ upper15 d e drop p t u := by
  apply costMono15
  intro r l m
  have nn : 0 ≤ fee15 d e p t u r l m := by
    unfold fee15 mid
    dsimp only
    split
    · rw [← localPair]
      refine umean_nonneg fun b => mul_nonneg ?_ ?_ <;> unfold localTest probAt <;>
        refine umean_nonneg fun a => ?_ <;> unfold P512G.ind <;> split <;> norm_num
    · rw [← localSingle,← localSingle]
      refine mul_nonneg ?_ ?_ <;> refine umean_nonneg fun b => ?_ <;> unfold localTest probAt <;>
        refine umean_nonneg fun a => ?_ <;> unfold P512G.ind <;> split <;> norm_num
  apply mul_le_mul_of_nonneg_left _ nn
  let V := fun i => path15 d e (p i) (r i)
  let X := path15 d e t l
  let Y := path15 d e u m
  have h : cost (fun (b : Fin q → Back) a c =>
      if drop = true ∧ m = l ∧ c = a then 0 else
        ∏ j : Fin 13, exactLaw (fun i => make (mark15 d e (p i)) (r i) (b i))
          (make (mark15 d e t) l a) (make (mark15 d e u) m c) j.succ.succ) =
      cost (fun b a c => if drop = true ∧ m = l ∧ c = a then 0
        else bill15 2 (n := 12) rfl V X Y b a c) := by
    unfold cost
    rw [← umean_equiv (Equiv.arrowCongr (Equiv.refl _) roads15)]
    apply umean_congr
    intro w
    rw [← umean_equiv roads15]
    apply umean_congr
    intro a
    rw [← roads15.sum_comp]
    refine sum_congr rfl fun c _ => ?_
    simp only [Equiv.apply_eq_iff_eq]
    split
    · rfl
    unfold bill15
    refine prod_congr rfl fun i _ => ?_
    have h : i.succ.succ = (⟨2+i.val,by omega⟩ : Fin 15) := by
      apply Fin.ext
      simp only [Fin.val_succ]; omega
    rw [h]
    rfl
  refine h.trans_le ?_
  by_cases a : drop = true ∧ m = l
  · obtain ⟨hd,hm⟩ := a
    have he := same hd
    subst u m
    simp only [hd,true_and,if_true,and_self]
    exact cutTravel15 mom 2 le_rfl rfl (fun i => visits15 d e (p i) (r i)) (visits15 d e t l)
  · simp only [← and_assoc,a,false_and,if_false]
    exact travel15 mom 2 le_rfl rfl (fun i => visits15 d e (p i) (r i))
      (visits15 d e t l) (visits15 d e u m)

theorem suffix15 (mom : EndMoments14 q) (d : Layout go g) (e : g * (go * 2) = U)
    (X : P512S.R1T)
    (v : P512S.Val1 (I := Fin q) q X (upper15 d e false) (fun p t => upper15 d e true p t t)) :
    SuffixLaw q d e X where
  o p t := (futureLe15 mom d e true p t t (fun _ => rfl)).trans (v.o p t)
  m p t := (futureLe15 mom d e false p t t (fun _ => rfl)).trans (v.m p t)
  u p t u h ne := (futureLe15 mom d e false p t u (by simp)).trans (v.u p t u h ne)
  h p t u h ne := (futureLe15 mom d e false p t u (by simp)).trans (v.h p t u h ne)
  d p t u ne := (futureLe15 mom d e false p t u (by simp)).trans (v.d p t u ne)
open P512S (c1G own1)
open P512G (c1 cn2)

def digits15 (U : ℕ) (s : Bool) := digits (book U s 1)
def one15 (U : ℕ) (s : Bool) (p : Fin q → Own1 (go * 2)) (t : Own1 (go * 2))
    (l : L16) (r : Fin q → L16) :=
  (c1 (digits15 U s) (own1 p t) l (fun i => r i.val) : ℚ) / 512 ^ ((own1 p t).card + 1)
def two15 (U : ℕ) (s : Bool) (p : Fin q → Own1 (go * 2)) (t : Own1 (go * 2))
    (l m : L16) (r : Fin q → L16) :=
  (cn2 (digits15 U s) (own1 p t) l m (fun i => r i.val) : ℚ) / 512 ^ ((own1 p t).card + 2)

theorem oneEq15 (p : Fin q → Own1 (go * 2)) (t : Own1 (go * 2)) (l : L16)
    (r : Fin q → L16) (s : Bool) :
    firstMoment (book U s 1) (fun i => code1 (p i)) (code1 t) l r = one15 U s p t l r := by
  unfold firstMoment withinOwner
  dsimp only
  erw [atGroup p t]
  have eq : (univ.filter fun i : c1G p t => code1 (p i.val) = code1 t) = own1 p t := by
    ext; simp only [own1,mem_filter,code_inj]
  erw [eq]
  unfold one15 digits15
  rw [Fintype.card_fin]; norm_num
theorem twoEq15 (p : Fin q → Own1 (go * 2)) (t : Own1 (go * 2)) (l m : L16)
    (r : Fin q → L16) (s : Bool) :
    pairMoment (book U s 1) (fun i => code1 (p i)) (code1 t) l m r = two15 U s p t l m r := by
  unfold pairMoment withinOwner
  dsimp only
  erw [atGroup p t]
  have eq : (univ.filter fun i : c1G p t => code1 (p i.val) = code1 t) = own1 p t := by
    ext; simp only [own1,mem_filter,code_inj]
  erw [eq]
  unfold two15 digits15
  rw [Fintype.card_fin]; norm_num
theorem feeEq15 (d : Layout go g) (e : g * (go * 2) = U)
    (p : Fin q → Own1 (go * 2)) (t u : Own1 (go * 2)) (r : Fin q → L16) (l m : L16) :
    fee15 d e p t u r l m =
      if t = u then two15 U (label (mark15 d e t)) p t l m r
      else one15 U (label (mark15 d e t)) p t l r * one15 U (label (mark15 d e u)) p u m r := by
  have sc (x : Own1 (go * 2)) : owner1 (mark15 d e x) = code1 x := stamp1 d e x _
  simp only [fee15,mid,sc,code_inj,oneEq15,twoEq15]

open P512S Row Window
open Loss (units)
structure Four15 (q : ℕ) (X : R1T) : Prop where
  o : ∀ (p : Fin q → Own1 16) t, upper15 (U := 16) layout16 rfl true p t t ≤ X.MO (s1A p t) (s1B p t) (s1H p t)
  m : ∀ (p : Fin q → Own1 16) t, upper15 (U := 16) layout16 rfl false p t t ≤ X.MT (s1A p t) (s1B p t) (s1H p t)
  h : ∀ (p : Fin q → Own1 16) (t t' : Own1 16), t.2.val % 4 = t'.2.val % 4 → ¬ (t.1.val % 2 = t'.1.val % 2 ∧ t.2 = t'.2) → upper15 (U := 16) layout16 rfl false p t t' ≤
    (X.fH.map fun f => f.V (s1A p t) (s1B p t) (s1A p t') (s1B p t') * f.t ^ ((c1L p t).card - (c1G p t).card - (c1G p t').card) * f.v ^ (q - (c1L p t).card)).sum +
      X.PH (s1A p t) (s1B p t) ((c1L p t).card - (c1G p t).card - (c1G p t').card) * X.PH (s1A p t') (s1B p t') ((c1L p t).card - (c1G p t).card - (c1G p t').card)
  d : ∀ (p : Fin q → Own1 16) (t t' : Own1 16), t.2.val % 4 ≠ t'.2.val % 4 → upper15 (U := 16) layout16 rfl false p t t' ≤
    (X.fD.map fun f => f.V (s1A p t) (s1B p t) (s1A p t') (s1B p t') * f.t ^ (s1H p t + s1H p t') * f.v ^ (q - (c1L p t).card - (c1L p t').card)).sum +
      X.PD (s1A p t) (s1B p t) (s1H p t) * X.PD (s1A p t') (s1B p t') (s1H p t')


theorem four15 (hi : q ≤ 28) (X : R1T) (c : Four15 q X) : Four13 q X where
  o p t := (futureLe15 (End15.moments hi) layout16 rfl true p t t (fun _ => rfl)).trans (c.o p t)
  m p t := (futureLe15 (End15.moments hi) layout16 rfl false p t t (fun _ => rfl)).trans (c.m p t)
  h p t u h ne := (futureLe15 (End15.moments hi) layout16 rfl false p t u (by simp)).trans (c.h p t u h ne)
  d p t u ne := (futureLe15 (End15.moments hi) layout16 rfl false p t u (by simp)).trans (c.d p t u ne)

def localWide15 (q i : ℕ) (lo : 2 ≤ q) (hi : q ≤ 28) (route : i < 3) :=
  let d := layout lo hi route
  let e := shape lo hi route
  Val1 (I := Fin q) q (hand q (selected q i)).X
    (upper15 d e false) (fun p t => upper15 d e true p t t)

def LocalGoals15 : Prop :=
  ∀ i, ∀ hi : i < 3, ∀ j, ∀ hj : j < 28,
    let U := owners i
    let s := source7 i (j+1)
    marginal U (j+1) 1 ≤ units 200 s.mean ∧ marginal U (j+1) 2 ≤ units 232 s.sec ∧
    Marginal.Bins (coverage (U := U) (q := j+1)) s.bins (Marginal.uniform _) ∧
    (∀ lo : 2 ≤ j+1, if i = 0 then Four15 (j+1) (hand (j+1) (selected (j+1) 0)).X
      else localWide15 (j+1) i lo hj hi) ∧
    Counts s.fork (forkShare : Cost U (j+1)) ∧
    Counts s.next2 (earlyShare : Cost U (j+1)) ∧
    Counts s.next3 (lateShare : Cost U (j+1))


theorem fromLocal15 (h : LocalGoals15) : Gates := by
  apply gates15
  intro i hi j hj
  obtain ⟨m,v,b,s,f,e,t⟩ := h i hi j hj
  refine ⟨m,v,b,fun lo => ?_,f,e,t⟩
  have a := s lo
  by_cases eq : i = 0
  · rw [if_pos eq] at a ⊢
    exact four15 hj _ a
  · rw [if_neg eq] at a ⊢
    exact suffix15 (End15.moments hj) (layout lo hj hi) (shape lo hj hi) _ a
open P512K P512P P512V P512S
open P512G (Lf T4 P64 Q40 Q40_pos grT CdOk wY wX chO chT gTB gTC fin1 fin2 tg2
  o8 o8_nonneg o8_prod o8_le sg_aut s1_0 s1_8 cn2_mx t3 t4 rA lv dxc e8 sA_aut
  oX oX_prod oX_le oX_nonneg sA_0 sA_e)
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 1000000

variable {Z : Type} [Fintype Z] [DecidableEq Z] {s : Bool}
def both16 (U : ℕ) (s : Bool) (M : Finset Z) (l m : Lf) (r : Z → Lf) : ℚ :=
  (cn2 (digits15 U s) M l m r : ℚ) / (Fintype.card Rank : ℚ) ^ (M.card + 2)

def EqLeaf16 (U : ℕ) (s : Bool) (κ : ℚ) (K : Tb3) : Prop :=
  ∀ (Z : Type) [Fintype Z] [DecidableEq Z] (M : Finset Z) (l : Lf) (x : ℕ),
    Fintype.card Z ≤ 28 → x ≤ Fintype.card Z →
    (ShrincsGolfCandidate.M167_2832.OccFirewall.umean (Z → Lf) fun r => if hs univ {l} r = x then
      both16 U s M l l r * κ ^ hs univ {l+8} r else 0) ≤ K M.card (Fintype.card Z - M.card) x

theorem eqLeaf16 {cp : List ℕ} {NT : T4} {G : List (List (List ℕ))} {B k : ℕ} {T : T2}
    (hc : CdOk (digits15 U s) cp NT) (hG : grT NT cp 2 = G)
    (ck : chO 8 29 28 512 2 B P64 Q40 (wY k 1024) G T = true) :
    EqLeaf16 U s (k/1024) (t3 8 T) := by
  intro Z _ _ M l x hq hx
  rw [← card0] at ck
  have v := fin1 hc (tg2 hc) hG le_rfl (by rw [Fintype.card_prod,pow_two]) (by norm_num)
    (by norm_num) Q40_pos ck M hq (fun _ => by omega) hx (sg_aut id (fun _ _ => rfl) l)
    (o8 l (k/1024) 1) (o8_nonneg l (by positivity) zero_le_one)
    (o8_le le_rfl (by norm_num)) (both16 U s M l l) fun r => by
      rw [s1_0,← cn2_mx]; exact le_rfl
  rw [s1_0] at v
  simp only [o8_prod, one_pow, mul_one] at v
  exact v

structure Equal16 (U : ℕ) (L : Lc) : Prop where
  del : ∃ K, Rw1 L.KO K ∧ ∀ s, EqLeaf16 U s (1536/1024) K
  all : ∃ K, Rw1 L.KV K ∧ ∀ s, EqLeaf16 U s (1382/1024) K

theorem equalSplit16 : Equal16 16 Split.Lcr := by
  constructor
  · refine ⟨t3 8 Split.uK2O, ?_, ?_⟩
    · change Rw1 Split.KOr _
      rw [← Split.KOr_eq]; exact r3_ok _
    intro s
    cases s
    · exact eqLeaf16 cdRaw Split.sq0 Split.uK2Ok0
    · exact eqLeaf16 cdSynth Split.sq1 Split.uK2Ok1
  · refine ⟨t3 8 Split.uK2V, ?_, ?_⟩
    · change Rw1 Split.KVr _
      rw [← Split.KVr_eq]; exact r3_ok _
    intro s
    cases s
    · exact eqLeaf16 cdRaw Split.sq0 Split.uK2Vk0
    · exact eqLeaf16 cdSynth Split.sq1 Split.uK2Vk1

theorem wideO16 : r3 Head1.uK2O = Wide.KOr :=
  P512G.eqL_eq (P512G.eqL_eq fun _ _ => Nat.eq_of_beq_eq_true) _ _ (by decide +kernel)
theorem wideV16 : r3 Head1.uK2V = Wide.KVr :=
  P512G.eqL_eq (P512G.eqL_eq fun _ _ => Nat.eq_of_beq_eq_true) _ _ (by decide +kernel)

theorem equalWide16 (ne : U ≠ 16) : Equal16 U Wide.Lcr := by
  have h (s : Bool) : CdOk (digits15 U s) [7,7,6,3] Head1.ranks := by
    simpa only [digits15,book,ne,if_false,if_true,Nat.one_ne_zero] using cd1
  constructor
  · refine ⟨t3 8 Head1.uK2O, ?_, fun s => eqLeaf16 (h s) Head1.grid2 Head1.uK2O_ok⟩
    change Rw1 Wide.KOr _
    rw [← wideO16]; exact r3_ok _
  · refine ⟨t3 8 Head1.uK2V, ?_, fun s => eqLeaf16 (h s) Head1.grid2 Head1.uK2V_ok⟩
    change Rw1 Wide.KVr _
    rw [← wideV16]; exact r3_ok _

-- These checks are per book. The two labels may share the same upper tables.
structure Tri16 (U : ℕ) (s : Bool) (L : Lc) (T : ℕ → T2) : Prop where
  grid : ∃ cp NT, CdOk (digits15 U s) cp NT ∧
    (∀ e : Lf, e ≠ 0 → e ≠ 8 → ∃ d G C, lv 0 (rA e) = d ∧
      gTB NT cp d = G ∧ gTC NT cp d = C ∧ chT 8 29 28 512 Split.big P64 Q40
        (wX (rA e).val 1229 1024) (rA e).val d G C (farBook13 T (rA e)) = true) ∧
    ∃ G C, gTB NT cp 0 = G ∧ gTC NT cp 0 = C ∧
      chT 8 29 28 512 Split.big P64 Q40 (wY 1024 1058) 8 0 G C (T 8) = true
  total : ∀ i, i ≤ 8 → check14 (farNat14 T) L.T i = true
  opp : ∀ i, i ≤ 8 → check14 (P512G.rd 8 P64 (T 8)) L.T8 i = true

variable {L : Lc} {T : ℕ → T2}
theorem farTerm16 (h : Tri16 U s L T) (M : Finset Z) (l m : Lf) (x z : ℕ)
    (h1 : m ≠ l) (h2 : m ≠ l+8) (hq : Fintype.card Z ≤ 28) (hx : x+z ≤ Fintype.card Z) :
    ShrincsGolfCandidate.M167_2832.OccFirewall.umean (Z → Lf) (fun r => if hs univ {l} r = x ∧ hs univ {m} r = z then
      both16 U s M l m r * (1229/1024) ^ (hs univ {l+8} r + hs univ {m+8} r) else 0) ≤
      t4 8 (farBook13 T (rA (dx l m))) M.card (Fintype.card Z - M.card) x z := by
  obtain ⟨cp,NT,hc,f,-⟩ := h.grid
  have e0 : dx l m ≠ 0 := fun h => h1 ((dxc l m).2.2.2.1.mp h)
  have e1 : dx l m ≠ 8 := fun h => h2 ((dxc l m).2.2.2.2.mp h)
  obtain ⟨d,G,C,hd,hG,hC,ck⟩ := f (dx l m) e0 e1
  rw [← card0] at ck
  have v := fin2 hc (e8 (dx l m) 0 e0 e1).2.2.2.1 hd hG hC (by norm_num) (by norm_num)
    (by norm_num) Q40_pos ck M hq (fun _ => by omega) hx (sA_aut (dx l m) l)
    (oX l m (1229/1024) 1) (oX_nonneg l m (by norm_num) zero_le_one)
    (oX_le h1 h2 (by norm_num) (by norm_num)) (both16 U s M l m)
    fun r => by rw [sA_0,sA_e,(dxc l m).1]; exact le_rfl
  rw [sA_0,sA_e,(dxc l m).1] at v
  simp only [oX_prod,one_pow,mul_one] at v
  exact v

theorem farSum16 (h : Tri16 U s L T) (M : Finset Z) (l : Lf) (x z : ℕ)
    (hq : Fintype.card Z ≤ 28) (hx : x+z ≤ Fintype.card Z) :
    ∑ m ∈ M14 l, ShrincsGolfCandidate.M167_2832.OccFirewall.umean (Z → Lf) (fun r => if hs univ {l} r = x ∧ hs univ {m} r = z then
      both16 U s M l m r * (1229/1024) ^ (hs univ {l+8} r + hs univ {m+8} r) else 0) ≤
      rate13 L.T M.card (Fintype.card Z - M.card) x z := by
  have cm := card_le_univ M
  refine le_trans ?_ (total14 h.total _ _ _ _ (by omega) (by omega))
  rw [← sum14 l fun e => t4 8 (farBook13 T (rA e)) M.card (Fintype.card Z-M.card) x z]
  exact sum_le_sum fun m hm => farTerm16 h M l m x z (mem14 hm).1 (mem14 hm).2 hq hx

theorem nearTerm16 (h : Tri16 U s L T) (M : Finset Z) (l : Lf) (x z : ℕ)
    (hq : Fintype.card Z ≤ 28) (hx : x+z ≤ Fintype.card Z) {e : ℚ}
    (e0 : 0 ≤ e) (he : e ≤ 1058/1024) :
    ShrincsGolfCandidate.M167_2832.OccFirewall.umean (Z → Lf) (fun r => if hs univ {l} r = x ∧ hs univ {l+8} r = z then
      both16 U s M l (l+8) r * e ^ (Fintype.card Z-x-z) else 0) ≤
      rate13 L.T8 M.card (Fintype.card Z - M.card) x z := by
  obtain ⟨cp,NT,hc,-,G,C,hG,hC,ck⟩ := h.grid
  rw [← card0] at ck
  have v := fin2 hc (e := 8) (by decide) (by decide) hG hC (by norm_num) (by norm_num)
    (by norm_num) Q40_pos ck M hq (fun _ => by omega) hx (sg_aut id (fun _ _ => rfl) l)
    (o8 l 1 e) (o8_nonneg l zero_le_one e0)
    (o8_le (by norm_num) (by norm_num at he ⊢; exact he)) (both16 U s M l (l+8))
    fun r => by rw [s1_0,s1_8]; exact le_rfl
  rw [s1_0,s1_8] at v
  have cm := card_le_univ M
  refine le_trans ?_ (opp14 h.opp _ _ _ _ (by omega) (by omega))
  refine Eq.trans_le (umean_congr fun r => ?_) v
  split_ifs with c
  · rw [o8_prod,c.1,c.2,one_pow,one_mul]
  · rfl

open P512G (fN_eq fLL_eq fL3_eq cnd)
variable {S : St} {c : Ck}
theorem m16 (V : ℕ → Tb4) (hq : q ≤ 28) (ke : L.K1 = Split.Lcr.K1) (h : StOk q S L c) {T : T2} {K : Tb4} (hT : Rw2 (14 * 2 ^ 64) T K) {a b H : ℕ} (hs : a + b + H ≤ q) :
    sT (a + b) (K a b) (fun x z => d1V (k1Q PDW.KT) (mkD S c V).W (mkD S c V).G [F1 S, F2 S] ((mkD S c V).u S) (a + b) x z H (q - (a + b) - H)) ≤ (d14 T c.d (min a 8) (a + b - min a 8) H : ℚ) / 2 ^ (eDq S + 40) := by
  obtain ⟨_, _, hf⟩ := hT a b (by omega)
  exact (sT_mono (fun x z hx => (hf x z hx).2.1) fun x z hx => PWK.d1_ok hq (by rw [ke]; exact kRows) h.dk rfl rfl hx hs).trans (d14_ok hq h.dk hT le_rfl hs)
/-- One target. -/
theorem rounded16 (V : ℕ → Tb4) (hq : q ≤ 28) (ke : L.K1 = Split.Lcr.K1) (h : StOk q S L c) {e κ : ℕ} {X b M : P512K.T3} {R : T2} {K : Tb3} (fr : Rw2 (14 * 2^64) L.T (rate13 L.T)) (nr : Rw2 (2^64) L.T8 (rate13 L.T8)) (hM : stM q S e κ c.DT b R M = true) (hR : Rw1 R K) (hV : bd3 (2 ^ 64) X = true) (hb : stB 272 1 14 16 q X b = true) {a b' H : ℕ} (hs : a + b' + H ≤ q) :
    ∑ x ∈ range (a + b' + 1), K a b' x * b16 (14 / 16) (tabQ X e) x H (q - a - b' - H) + PWP.Dt1.m (mkD S c V) S (rate13 L.T a b') (rate13 L.T8 a b') (a + b') H (q - a - b' - H) ≤ tabQ M (e + 40) a b' H := by
  have t := h.t
  have pB : 2 ^ 64 * 8 ^ 28 * 16 ^ 28 < 2 ^ 272 := by norm_num
  have d1 := dr_ok (γ := 14 / 16) (e := e) hq hR (by norm_num) (fun x H O hx => stB_ok hb hV hq (by norm_num) (by norm_num) (by norm_num) (by norm_num) pB hx) hs
  have d2 := g2' (m16 V hq ke h fr hs) (k8v_ok hq t nr hs)
  rw [← t.dt hs] at d2
  unfold P512K.stM at hM
  rw [fN_eq, fLL_eq, fL3_eq] at hM
  have g := ckG_ok (cnd hM).1 hs
  rw [t3b_rd _ hs] at g
  rw [cm', PWK.dm_eq, tabQ_rd]
  refine le_trans ?_ (dv2 _ ((Nat.cast_le (α := ℚ)).mpr g))
  rw [add_assoc (sT _ _ _), add_comm]
  refine (add_le_add (d2.trans (rs_ok _ _ e)) d1).trans (le_of_eq ?_)
  rw [rd3, mn_eq, ← add_div, ← Nat.cast_add]; rfl

abbrev nextPair16 (q : ℕ) : PairFn13 q := (valP last14 lastO 12).1
abbrev nextOwn16 (q : ℕ) : OwnFn13 q := (valP last14 lastO 12).2
def keep16 (drop : Bool) (p : Fin q → Owner) (t : Owner) :=
  if drop then nextOwn16 q p t else nextPair16 q p t t

theorem same16 {D : Dt1} {drop : Bool} {V : Tab} {κ : ℚ} {K : Tb3}
    (hi : q ≤ 28) (d : Layout go g) (e : g * (go * 2) = U)
    (p : Fin q → Own1 (go * 2)) (t : Own1 (go * 2))
    (h : In2 q (1229/1024) (k1Q PDW.KT) D.W D.G [F1 S,F2 S] (D.u S) [G1 S,G2 S] (nextPair16 q))
    (he : ∀ g ∈ [G1 S,G2 S], g.e0 ≤ 1058/1024)
    (hV : HClo q κ V) (hm : OwnOK (keep16 (q := q) drop) V)
    (eq : ∀ s, EqLeaf16 U s κ K) (tr : ∀ s, Tri16 U s L T) :
    upper15 d e drop p t t ≤
      ∑ x ∈ range (s1A p t + s1B p t + 1), K (s1A p t) (s1B p t) x *
        b16 (14/16) V x (s1H p t) (q-s1A p t-s1B p t-s1H p t) +
      PWP.Dt1.m D S (rate13 L.T (s1A p t) (s1B p t)) (rate13 L.T8 (s1A p t) (s1B p t))
        (s1A p t+s1B p t) (s1H p t) (q-s1A p t-s1B p t-s1H p t) := by
  have P := part1 (Fintype.card_fin q) p t
  have cH : (c1L p t \ c1G p t).card = s1H p t := card_sdiff_of_subset (c1G_sub p t)
  have c := P.card
  have cO : (c1L p t)ᶜ.card = q-s1A p t-s1B p t-s1H p t := by rw [card1G,cH] at c; omega
  have cq : Fintype.card (c1G p t) ≤ 28 := by rw [P512S.cG]; omega
  let s := label (mark15 d e t)
  have nn (l m : Lf) (r : Fin q → Lf) : 0 ≤ two15 U s p t l m r :=
    div_nonneg (by norm_cast; exact P512G.cn2_nonneg _ _ _ _) (by positivity)
  have dep (l m : Lf) : Dep (c1G p t) (two15 U s p t l m) := by
    intro r r' f
    unfold two15
    rw [funext (fun i : c1G p t => f i.val i.property)]
  unfold upper15 cost
  rw [switch]
  refine (umean_mono fun l => ?_).trans_eq (umean_const L16 _)
  simp only [umean_sum, feeEq15, if_true]
  rw [← add_sum_erase _ _ (mem_univ l),← cO,← card1G,← cH]
  refine add_le_add ?_ (le_trans ?_ (sameG (Fintype.card_fin q) h p t l (nn l) (dep l) ?_ ?_))
  · refine le_trans (umean_mono fun r => ?_) ((diagZ P hV l (f := two15 U s p t l l)
      (nn l l) (dep l l)).trans (sum_le_sum fun x hx => ?_))
    · have v := hm (fun i => nx1 (p i) (r i)) (nx1 t l)
      obtain ⟨a1,a2,a3,_⟩ := state1 p t l r
      rw [a1,a2,a3] at v
      simp only [and_true]
      exact mul_le_mul_of_nonneg_left v (nn l l r)
    · have hx' := mem_range.mp hx
      refine mul_le_mul_of_nonneg_right ?_ (b16_nn (by norm_num) hV.nn (by omega))
      have v := eq s (c1G p t) (own1 p t) l x cq (by rw [P512S.cG]; omega)
      simp only [← toG,card_own1,P512S.cG,cGB,hs_in] at v
      exact v
  · refine sum_le_sum fun m h => umean_mono fun r => ?_
    simp only [(mem_erase.mp h).1, and_false,if_false]
    exact le_rfl
  · intro x z hx
    have v := farSum16 (tr s) (own1 p t) l x z cq (by rwa [P512S.cG])
    simp only [← toG,card_own1,P512S.cG,cGB,hs_in] at v
    exact v
  · intro g hg x z hx
    have v := nearTerm16 (tr s) (own1 p t) l x z cq (by rwa [P512S.cG]) (h.hg g hg).e00.le (he g hg)
    simp only [← toG,card_own1,P512S.cG,cGB,hs_in] at v
    exact v

structure Rates16 (L : Lc) : Prop where
  k : L.K1 = Split.Lcr.K1
  f : Rw2 (14 * 2^64) L.T (rate13 L.T)
  n : Rw2 (2^64) L.T8 (rate13 L.T8)

def Own16 (q : ℕ) (d : Layout go g) (e : g * (go * 2) = U) (X : R1T) : Prop :=
  ∀ (p : Fin q → Own1 (go * 2)) t,
    upper15 d e true p t t ≤ X.MO (s1A p t) (s1B p t) (s1H p t) ∧
    upper15 d e false p t t ≤ X.MT (s1A p t) (s1B p t) (s1H p t)

theorem attach16 (V : ℕ → Tb4) (hi : q ≤ 28) (h : StOk q S L c) (wt : WtOk S)
    (inv : InvP q PDW.KT S (nextPair16 q) (nextOwn16 q))
    (d : Layout go g) (e : g * (go * 2) = U)
    (ra : Rates16 L) (eq : Equal16 U L) (tr : ∀ s, Tri16 U s L T) :
    Own16 q d e (mkD S c V).X := by
  let D := mkD S c V
  have hI := Fintype.card_fin q
  obtain ⟨⟨-,-,b3,b4,-⟩,⟨g1,g2,g3,g4,-⟩,m1,m2,-,-,k1,k2,k3,k4,-⟩ := h.a
  have cv : HClo q (1382/1024) D.VX := ckH_ok k3 (by norm_num) (by norm_num) _
  have mv : MOK (nextPair16 q) D.VX := fun w y =>
    (inv.mV w y).trans (ckG_q g3 _ _ _ _ (st_le hI w y))
  have co : HClo q (1536/1024) D.VO := ckH_ok k4 (by norm_num) (by norm_num) _
  have mo : OwnOK (nextOwn16 q) D.VO := fun w y =>
    (inv.mO w y).trans (ckG_q g4 _ _ _ _ (st_le hI w y))
  have i2 : In2 q (1229/1024) (k1Q PDW.KT) D.W D.G [F1 S,F2 S] (D.u S) [G1 S,G2 S] (nextPair16 q) := by
    refine PWL.in2_of hI inv (ckG_q g1 _) (ckG_q g2 _) (ckM_ok m1 _) (ckM_ok m2 _)
      (ckH_ok k1 (by norm_num) (by norm_num) _) (ckH_ok k2 (by norm_num) (by norm_num) _) wt.p ?_
    intro f hf
    obtain ⟨u1,u2⟩ := u_eq D S rfl rfl
    rcases List.mem_pair.mp hf with rfl|rfl
    · change (F1 S).u ≤ D.u S (F1 S) ∧ (F1 S).v ≤ _ * D.u S (F1 S)
      rw [u1]; exact fU_ok _ _
    · change (F2 S).u ≤ D.u S (F2 S) ∧ (F2 S).v ≤ _ * D.u S (F2 S)
      rw [u2]; exact fU_ok _ _
  have ez : ∀ g ∈ [G1 S,G2 S], g.e0 ≤ 67664/65536 := by
    intro g hg
    rcases List.mem_pair.mp hg with rfl|rfl
    · change (S.n1.e0 : ℚ) / 2^16 ≤ _
      exact div_le_div_of_nonneg_right (by exact_mod_cast wt.o1) (by norm_num)
    · change (S.n2.e0 : ℚ) / 2^16 ≤ _
      have h2 : S.n2.e0 ≤ 67664 := wt.o2.trans (by decide)
      exact div_le_div_of_nonneg_right (by exact_mod_cast h2) (by norm_num)
  have eg : ∀ g ∈ [G1 S,G2 S], g.e0 ≤ 1058/1024 := fun g hg =>
    (ez g hg).trans (by norm_num)
  intro p t
  have hs : s1A p t + s1B p t + s1H p t ≤ q := by
    have z := (part1 hI p t).card
    rw [card1G,card_sdiff_of_subset (c1G_sub p t)] at z
    unfold s1H
    omega
  obtain ⟨O,ro,ko⟩ := eq.del
  obtain ⟨M,rm,km⟩ := eq.all
  constructor
  · exact (same16 (drop := true) hi d e p t i2 eg co mo ko tr).trans
      (rounded16 V hi ra.k h ra.f ra.n h.O ro b4 h.bO hs)
  · exact (same16 (drop := false) hi d e p t i2 eg cv mv km tr).trans
      (rounded16 V hi ra.k h ra.f ra.n h.M rm b3 h.bX hs)

section FastRates13
open P512G P512K P512V
noncomputable section

private def fN13 {β : Type} (n : ℕ) (k : ℕ → β) : β :=
  Bool.rec (motive := fun _ => β) (k n) (k 0) (Nat.beq n 0)

private theorem fN13_eq {β : Type} (n : ℕ) (k : ℕ → β) : fN13 n k = k n := by
  unfold fN13; cases n <;> rfl

private theorem bool_rec_eq13 {α : Type} (f t : α) (b : Bool) :
    Bool.rec (motive := fun _ => α) f t b = if b = true then t else f := by
  cases b <;> rfl

private theorem bool_rec_ble13 {α : Type} (f t : α) (a b : ℕ) :
    Bool.rec (motive := fun _ => α) f t (Nat.ble a b) = if a ≤ b then t else f := by
  by_cases h : a ≤ b <;> simp [bool_rec_eq13, h]

private theorem land_mask_pow13 (a k : ℕ) :
    Nat.land a (Nat.sub (Nat.shiftLeft 1 k) 1) = a % 2 ^ k := by
  change a &&& (1 <<< k - 1) = a % 2 ^ k
  rw [Nat.shiftLeft_eq, one_mul, Nat.and_two_pow_sub_one_eq_mod]

private theorem shr_eq_div13 (a k : ℕ) : Nat.shiftRight a k = a / 2 ^ k :=
  Nat.shiftRight_eq_div_pow a k

private theorem div_mod_of_mod_pow13 {a b c d : ℕ} (h : b + c ≤ d) :
    (a % 2 ^ d) / 2 ^ b % 2 ^ c = a / 2 ^ b % 2 ^ c := by
  have hd : 2 ^ d = 2 ^ b * (2 ^ c * 2 ^ (d - b - c)) := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  conv_rhs => rw [← Nat.div_add_mod a (2 ^ d), hd, mul_assoc]
  rw [Nat.mul_add_div (by positivity), mul_assoc, Nat.mul_add_mod, ← hd]

private def chk13Z (m m144 : ℕ) (k : ℕ) : ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => true)
    (fun _ ih nc =>
      Bool.rec (motive := fun _ => Bool) false
        (ih (Nat.shiftRight nc 144))
        (Nat.ble (Nat.land nc m144) m)) k

private def chk13X (m m144 nRow : ℕ) (rem : ℕ) : ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → Bool) (fun n => Nat.beq n 0)
    (fun r ih n =>
      fN13 (Nat.land n nRow) fun nc =>
      Bool.rec (motive := fun _ => Bool) false
        (ih (Nat.shiftRight n (Nat.mul 144 (Nat.succ r))))
        (chk13Z m m144 (Nat.succ r) nc)) rem

private def test13Fast (m : ℕ) (R : T2) (i : ℕ) : Bool :=
  fN13 m fun m =>
  fN13 (Nat.sub (Nat.shiftLeft 1 144) 1) fun m144 =>
  fN13 (Nat.sub (Nat.shiftLeft 1 4176) 1) fun nRow =>
  let Ri := P512G.get [] R i
  al (fun j => chk13X m m144 nRow (Nat.succ (Nat.add i j)) (P512G.get 0 Ri j)) (List.range (Nat.sub 29 i))

private theorem chk13Z_ok {m k nc : ℕ}
    (h : chk13Z m (Nat.sub (Nat.shiftLeft 1 144) 1) k nc = true) :
    ∀ z < k, (nc / 2 ^ (144 * z)) % 2 ^ 144 ≤ m := by
  induction k generalizing nc with
  | zero => intro z hz; omega
  | succ k ih =>
    have h1 : chk13Z m (Nat.sub (Nat.shiftLeft 1 144) 1) (k + 1) nc =
        Bool.rec (motive := fun _ => Bool) false
          (chk13Z m (Nat.sub (Nat.shiftLeft 1 144) 1) k (Nat.shiftRight nc 144))
          (Nat.ble (Nat.land nc (Nat.sub (Nat.shiftLeft 1 144) 1)) m) := rfl
    rw [h1, bool_rec_ble13] at h
    split_ifs at h with hle
    rw [land_mask_pow13] at hle
    intro z hz
    cases z with
    | zero => simpa using hle
    | succ z =>
      have hih := ih h z (by omega)
      rw [shr_eq_div13, Nat.div_div_eq_div_mul, ← pow_add] at hih
      simpa [Nat.mul_succ, Nat.add_comm] using hih

private theorem tri_succ13 (r : ℕ) :
    (r + 1) * (r + 2) / 2 = (r + 1) + r * (r + 1) / 2 := by
  have : (r + 1) * (r + 2) = r * (r + 1) + 2 * (r + 1) := by ring
  rw [this, Nat.add_mul_div_left _ _ (by norm_num)]; omega

private theorem chk13X_ok {m rem n : ℕ} (hrem : rem ≤ 29)
    (h : chk13X m (Nat.sub (Nat.shiftLeft 1 144) 1) (Nat.sub (Nat.shiftLeft 1 4176) 1) rem n = true) :
    n < B7 ^ (rem * (rem + 1) / 2) ∧ ∀ k < rem * (rem + 1) / 2, (n / B7 ^ k) % B7 ≤ m := by
  have hB7 : B7 = 2 ^ 144 := rfl
  induction rem generalizing n with
  | zero =>
    have h0 : Nat.beq n 0 = true := h
    have hn : n = 0 := Nat.eq_of_beq_eq_true h0
    subst hn
    exact ⟨by simp, fun k hk => by simp at hk⟩
  | succ r ih =>
    have h1 : chk13X m (Nat.sub (Nat.shiftLeft 1 144) 1) (Nat.sub (Nat.shiftLeft 1 4176) 1) (r + 1) n =
        fN13 (Nat.land n (Nat.sub (Nat.shiftLeft 1 4176) 1)) fun nc =>
        Bool.rec (motive := fun _ => Bool) false
          (chk13X m (Nat.sub (Nat.shiftLeft 1 144) 1) (Nat.sub (Nat.shiftLeft 1 4176) 1) r
            (Nat.shiftRight n (Nat.mul 144 (Nat.succ r))))
          (chk13Z m (Nat.sub (Nat.shiftLeft 1 144) 1) (Nat.succ r) nc) := rfl
    rw [h1, fN13_eq, bool_rec_eq13] at h
    split_ifs at h with hz
    have ⟨hlt, hbnd⟩ := ih (by omega) h
    have hshr : Nat.shiftRight n (Nat.mul 144 (Nat.succ r)) = n / B7 ^ (r + 1) := by
      rw [shr_eq_div13, hB7, ← pow_mul]; rfl
    rw [hshr] at hlt hbnd
    rw [tri_succ13]
    constructor
    · rw [pow_add]
      have hpos : 0 < B7 ^ (r + 1) := by rw [hB7]; positivity
      have := Nat.div_add_mod n (B7 ^ (r + 1))
      have := Nat.mod_lt n hpos
      nlinarith
    · intro k hk
      by_cases hkr : k < r + 1
      · have h0 := chk13Z_ok hz k hkr
        rw [land_mask_pow13, div_mod_of_mod_pow13 (by omega : 144 * k + 144 ≤ 4176)] at h0
        rw [hB7, ← pow_mul]
        exact h0
      · have hk' : k - (r + 1) < r * (r + 1) / 2 := by omega
        have h0 := hbnd (k - (r + 1)) hk'
        rw [Nat.div_div_eq_div_mul, ← pow_add, show r + 1 + (k - (r + 1)) = k by omega] at h0
        exact h0

private theorem pk_digits13 (B : ℕ) (hB : 0 < B) (K N : ℕ) :
    P512K.pk B ((List.range K).map fun k => (N / B ^ k) % B) = N % B ^ K := by
  induction K generalizing N with
  | zero => change 0 = N % 1; exact (Nat.mod_one N).symm
  | succ K ih =>
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    change (N / 1) % B + B * P512K.pk B ((List.range K).map fun k => (N / B ^ (k + 1)) % B) = N % B ^ (K + 1)
    have hmap : ((List.range K).map fun k => (N / B ^ (k + 1)) % B) =
        (List.range K).map fun k => ((N / B) / B ^ k) % B := by
      refine List.map_congr_left fun k _ => ?_
      rw [Nat.div_div_eq_div_mul, pow_succ']
    rw [hmap, ih (N / B), Nat.div_one, pow_succ']
    have hlt : N % B + B * (N / B % B ^ K) < B * B ^ K := by
      have h1 := Nat.mod_lt N hB
      have h2 := Nat.mod_lt (N / B) (pow_pos hB K)
      nlinarith
    have heq : N = (B * B ^ K) * (N / B / B ^ K) + (N % B + B * (N / B % B ^ K)) := by
      have h1 := Nat.div_add_mod N B
      have h2 := Nat.div_add_mod (N / B) (B ^ K)
      nlinarith
    conv_rhs => rw [heq]
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]

private def off13 (s x : ℕ) : ℕ := x * (s + 1) - x * (x - 1) / 2

private theorem off13_succ {s n : ℕ} (hn : n ≤ s) :
    off13 s n + (s + 1 - n) = off13 s (n + 1) := by
  unfold off13
  cases n with
  | zero => simp
  | succ n =>
    have h1 : (n + 1 + 1) * (n + 1) / 2 = (n + 1) * n / 2 + (n + 1) := by
      have : (n + 1 + 1) * (n + 1) = (n + 1) * n + 2 * (n + 1) := by ring
      rw [this, Nat.add_mul_div_left _ _ (by norm_num)]
    have h2 : (n + 1) * n / 2 ≤ (n + 1) * (s + 1) := by
      have : (n + 1) * n ≤ 2 * ((n + 1) * (s + 1)) := by nlinarith
      omega
    have h3 : (n + 1 + 1) * (s + 1) = (n + 1) * (s + 1) + (s + 1) := by ring
    simp only [Nat.add_sub_cancel] at *
    omega

private theorem off13_top (s : ℕ) : off13 s (s + 1) = (s + 1) * (s + 2) / 2 := by
  induction s with
  | zero => rfl
  | succ s ih =>
    have h1 : off13 (s + 1) (s + 1) = off13 s (s + 1) + (s + 1) := by
      unfold off13
      have hle : (s + 1) * s / 2 ≤ (s + 1) * (s + 1) := by
        have : (s + 1) * s ≤ 2 * ((s + 1) * (s + 1)) := by nlinarith
        omega
      simp only [Nat.add_sub_cancel]
      have : (s + 1) * (s + 1 + 1) = (s + 1) * (s + 1) + (s + 1) := by ring
      omega
    rw [← off13_succ le_rfl, h1, ih]
    have h2 : (s + 1 + 1) * (s + 1 + 2) / 2 = (s + 1 + 1) + (s + 1) * (s + 2) / 2 := by
      simpa only [show s + 1 + 1 = s + 2 by omega] using tri_succ13 (s + 1)
    omega

private theorem ix_indices13 (s : ℕ) :
    ∀ n ≤ s + 1,
      ((List.range n).flatMap fun x => (List.range (s + 1 - x)).map fun z => off13 s x + z) =
      List.range (off13 s n) := by
  intro n
  induction n with
  | zero => intro _; simp [off13]
  | succ n ih =>
    intro hn
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, ih (by omega),
        ← off13_succ (by omega : n ≤ s), List.range_add]

private theorem mp_unpack_ix13 (s N : ℕ) :
    P512G.mp (unpack13 s N) (ix s) =
      (List.range ((s + 1) * (s + 2) / 2)).map (fun k => (N / B7 ^ k) % B7) := by
  have hix : ix s = (List.range (s + 1)).flatMap fun x => (List.range (s + 1 - x)).map fun z => (x, z) := by
    unfold ix
    rw [P512G.fm_eq]
    refine List.flatMap_congr fun x hx => ?_
    have hx' : x < s + 1 := List.mem_range.mp hx
    rw [P512G.mp_eq, show (s -. x).succ = s + 1 - x by simp only [Nat.sub_eq, Nat.succ_eq_add_one]; omega]
  rw [P512G.mp_eq, hix, List.map_flatMap]
  have hstep : ((List.range (s + 1)).flatMap fun x =>
      ((List.range (s + 1 - x)).map fun z => (x, z)).map (unpack13 s N)) =
      (((List.range (s + 1)).flatMap fun x =>
        (List.range (s + 1 - x)).map fun z => off13 s x + z)).map (fun k => (N / B7 ^ k) % B7) := by
    rw [List.map_flatMap]
    refine List.flatMap_congr fun x _ => ?_
    rw [List.map_map, List.map_map]
    refine List.map_congr_left fun z _ => ?_
    simp only [Function.comp_def, unpack13, off13, Nat.shiftRight_eq_div_pow]
    have hB7 : B7 = 2 ^ 144 := rfl
    rw [hB7, ← pow_mul]
  rw [hstep, ix_indices13 s (s + 1) le_rfl, off13_top]

private theorem rows13_of_fast {m : ℕ} {R : P512K.T2}
    (h : al (fun i => test13Fast m R i) (List.range 9) = true) :
    Rw2 m R (rate13 R) := by
  intro a b hab
  have hi : min a 8 < 9 := by omega
  have hr := al_ok h (min a 8) (List.mem_range.mpr hi)
  unfold test13Fast at hr
  rw [fN13_eq, fN13_eq, fN13_eq] at hr
  have hj := al_ok hr (a + b - min a 8) (List.mem_range.mpr (by simp only [Nat.sub_eq]; omega))
  rw [show Nat.add (min a 8) (a + b - min a 8) = a + b by simp only [Nat.add_eq]; omega] at hj
  have ⟨hlt, hbnd⟩ := chk13X_ok (by omega : Nat.succ (a + b) ≤ 29) hj
  set N := P512G.get 0 (P512G.get [] R (min a 8)) (a + b - min a 8)
  refine ⟨unpack13 (a + b) N, ?_, fun x z hx => ?_⟩
  · rw [mp_unpack_ix13, pk_digits13 B7 (by decide), Nat.mod_eq_of_lt hlt]
  · refine ⟨?_, ?_, ?_⟩
    · have hmem : unpack13 (a + b) N (x, z) ∈ P512G.mp (unpack13 (a + b) N) (ix (a + b)) := by
        rw [P512G.mp_eq]; exact List.mem_map_of_mem (ix_mem.mpr hx)
      rw [mp_unpack_ix13, List.mem_map] at hmem
      obtain ⟨k, hk, heq⟩ := hmem
      rw [← heq]
      exact hbnd k (List.mem_range.mp hk)
    · unfold rate13; positivity
    · unfold rate13; rw [div_mul_cancel₀ _ (by positivity)]; exact le_rfl

end
end FastRates13

theorem splitRates16 : Rates16 Split.Lcr :=
  ⟨rfl, rows13_of_fast (by decide +kernel), rows13_of_fast (by decide +kernel)⟩

theorem wideRates16 : Rates16 Wide.Lcr :=
  ⟨rfl, rows13_of_fast (by decide +kernel), rows13_of_fast (by decide +kernel)⟩

theorem current16 (lo : 2 ≤ q) (hi : q ≤ 28) :
    InvP q PDW.KT (selected q 0).S (nextPair16 q) (nextOwn16 q) :=
  tower13 lo hi last14 lastO (start14 le_rfl hi (starts14 lo hi) PDW.KT (Fintype.card_fin q))

theorem splitOwn16 (lo : 2 ≤ q) (hi : q ≤ 28) (tr : ∀ s, Tri16 16 s Split.Lcr T) :
    Own16 (U := 16) q layout16 rfl (hand q (selected q 0)).X := by
  have st := (cuts (i := 0) lo hi (by decide)).1
  rw [split13 lo hi] at st
  exact attach16 _ hi st (weights13 lo hi) (current16 lo hi) layout16 rfl splitRates16 equalSplit16 tr

theorem wideOwn16 {i : ℕ} (lo : 2 ≤ q) (hi : q ≤ 28) (route : i < 3) (ne : i ≠ 0)
    (tr : ∀ s, Tri16 (owners i) s Wide.Lcr T) :
    Own16 q (layout lo hi route) (shape lo hi route) (hand q (selected q i)).X := by
  have hw : owners i ≠ 16 := by interval_cases i <;> first | contradiction | decide
  have eq : (selected q i).S = (selected q 0).S ∧ (selected q i).B = Wide.Lcr := by
    interval_cases i
    · contradiction
    all_goals interval_cases q <;> exact ⟨rfl,rfl⟩
  have st := (cuts lo hi route).1
  rw [eq.2] at st
  refine attach16 _ hi st ?_ ?_ _ _ wideRates16 (equalWide16 hw) tr
  · rw [eq.1]; exact weights13 lo hi
  · rw [eq.1]; exact current16 lo hi

-- Split route uses both labels. The wide book does not depend on the label.
def splitCap16 (s : Bool) : List ℕ := if s then [5,6,7,5] else [6,6,7,5]
def splitRank16 (s : Bool) := if s then Split.ranks1 else Split.ranks0

def Far16 (T : ℕ → T2) : Prop :=
  (∀ (s : Bool) (e : Lf), e ≠ 0 → e ≠ 8 → ∃ d G C, lv 0 (rA e) = d ∧
    gTB (splitRank16 s) (splitCap16 s) d = G ∧ gTC (splitRank16 s) (splitCap16 s) d = C ∧
    chT 8 29 28 512 Split.big P64 Q40 (wX (rA e).val 1229 1024) (rA e).val d G C
      (farBook13 T (rA e)) = true) ∧
  ∀ i, i ≤ 8 → check14 (farNat14 T) Split.Lcr.T i = true

def Opp16 (R : T2) : Prop :=
  (∀ s, ∃ G C, gTB (splitRank16 s) (splitCap16 s) 0 = G ∧
    gTC (splitRank16 s) (splitCap16 s) 0 = C ∧
    chT 8 29 28 512 Split.big P64 Q40 (wY 1024 1058) 8 0 G C R = true) ∧
  ∀ i, i ≤ 8 → check14 (P512G.rd 8 P64 R) Split.Lcr.T8 i = true

theorem link16 {R : T2} (fr : Far16 T) (op : Opp16 R) (s : Bool) :
    Tri16 16 s Split.Lcr (fun j => if j = 8 then R else T j) := by
  have hc : CdOk (digits15 16 s) (splitCap16 s) (splitRank16 s) := by
    cases s
    · exact cdRaw
    · exact cdSynth
  exact ⟨⟨_,_,hc,fr.1 s,op.1 s⟩,fr.2,op.2⟩

theorem broad16 (ne : U ≠ 16) (tr : Tri16 32 false Wide.Lcr T) (s : Bool) :
    Tri16 U s Wide.Lcr T := by
  obtain ⟨cp,NT,h,far,opp⟩ := tr.grid
  have eq : digits15 U s = digits15 32 false := by simp [digits15,book,ne]
  exact ⟨⟨cp,NT,eq.symm ▸ h,far,opp⟩,tr.total,tr.opp⟩

structure HD16 (q : ℕ) (lay : Layout go g) (e : g * (go * 2) = U) (X : R1T) : Prop where
  h : ∀ (p : Fin q → Own1 (go * 2)) (t t' : Own1 (go * 2)), t.2.val % 4 = t'.2.val % 4 → ¬ (t.1.val % 2 = t'.1.val % 2 ∧ t.2 = t'.2) → upper15 lay e false p t t' ≤
    (X.fH.map fun f => f.V (s1A p t) (s1B p t) (s1A p t') (s1B p t') * f.t ^ ((c1L p t).card - (c1G p t).card - (c1G p t').card) * f.v ^ (q - (c1L p t).card)).sum +
      X.PH (s1A p t) (s1B p t) ((c1L p t).card - (c1G p t).card - (c1G p t').card) * X.PH (s1A p t') (s1B p t') ((c1L p t).card - (c1G p t).card - (c1G p t').card)
  d : ∀ (p : Fin q → Own1 (go * 2)) (t t' : Own1 (go * 2)), t.2.val % 4 ≠ t'.2.val % 4 → upper15 lay e false p t t' ≤
    (X.fD.map fun f => f.V (s1A p t) (s1B p t) (s1A p t') (s1B p t') * f.t ^ (s1H p t + s1H p t') * f.v ^ (q - (c1L p t).card - (c1L p t').card)).sum +
      X.PD (s1A p t) (s1B p t) (s1H p t) * X.PD (s1A p t') (s1B p t') (s1H p t')


structure UHD16 (q : ℕ) (lay : Layout go g) (e : g * (go * 2) = U) (X : R1T) : Prop
    extends HD16 q lay e X where
  u : ∀ (p : Fin q → Own1 (go * 2)) t t', t.1.val % 2 = t'.1.val % 2 ∧ t.2 = t'.2 → t ≠ t' → upper15 lay e false p t t' ≤ X.U (s1A p t) (s1A p t') ((c1G p t).card - s1A p t - s1A p t') (s1H p t)

def LocalGoals16 : Prop :=
  ∀ i, ∀ hi : i < 3, ∀ j, ∀ hj : j < 28,
    let U := owners i
    let s := source7 i (j+1)
    marginal U (j+1) 1 ≤ units 200 s.mean ∧ marginal U (j+1) 2 ≤ units 232 s.sec ∧
    Marginal.Bins (coverage (U := U) (q := j+1)) s.bins (Marginal.uniform _) ∧
    (∀ lo : 2 ≤ j+1, if i = 0 then HD16 (U := 16) (j+1) layout16 rfl (hand (j+1) (selected (j+1) 0)).X
      else UHD16 (j+1) (layout lo hj hi) (shape lo hj hi) (hand (j+1) (selected (j+1) i)).X) ∧
    Counts s.fork (forkShare : Cost U (j+1)) ∧
    Counts s.next2 (earlyShare : Cost U (j+1)) ∧
    Counts s.next3 (lateShare : Cost U (j+1))



theorem combine16 {R : T2} {W : ℕ → T2} (fr : Far16 T) (op : Opp16 R)
    (wt : Tri16 32 false Wide.Lcr W) (h : LocalGoals16) : Gates := by
  apply fromLocal15
  intro i hi j hj
  obtain ⟨m,v,b,s,f,e,t⟩ := h i hi j hj
  refine ⟨m,v,b,fun lo => ?_,f,e,t⟩
  have a := s lo
  by_cases eq : i = 0
  · rw [if_pos eq] at a ⊢
    have r := splitOwn16 lo hj (link16 fr op)
    exact ⟨fun p t => (r p t).1,fun p t => (r p t).2,a.h,a.d⟩
  · rw [if_neg eq] at a ⊢
    have ne : owners i ≠ 16 := by interval_cases i <;> first | contradiction | decide
    have r := wideOwn16 lo hj hi eq (broad16 ne wt)
    exact ⟨fun p t => (r p t).1,fun p t => (r p t).2,a.u,a.h,a.d⟩

end
end Pair54.Local11

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 1000000
namespace Pair54.Local11
open P512G

open Fan

clit gB0 := gTBComp Split.ranks0 [6,6,7,5] 0
clit gC0 := gTCComp Split.ranks0 [6,6,7,5] 0
clit hB0 := gTBComp Split.ranks1 [5,6,7,5] 0
clit hC0 := gTCComp Split.ranks1 [5,6,7,5] 0
clit pair8 := max13 (gnTComp sw8 8 0 gB0 gC0) (gnTComp sw8 8 0 hB0 hC0)

private theorem allPairs16 {f : ℕ → Bool} {xs : List ℕ}
    (h : ∀ a ∈ xs, f a = true) : al f xs = true := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    change cond (f a) (al f xs) false = true
    rw [h a List.mem_cons_self, ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]
    rfl



theorem slices16 {e d : ℕ} (W : List ℕ) (G : List T4) (C : List (List T4)) (T : P512K.T2)
    (base : ok0 8 512 28 Split.big e W = true)
    (small : ∀ a, a ≤ 7 →
      (let B := Split.big
       let R := Nat.pow B 29
       let S := Nat.pow P64 29
       let W' := mk W e R B
       let U := mk W e 0 0
       fL3 (kyU 8 29 W' U e d G C) fun K => fL (msW W' e) fun ms =>
         fL (rowT (cc 29 28 a) a ms K) fun l => al (fun b =>
           fN (Nat.mul (Nat.pow 512 (Nat.add a 2)) (Nat.pow 16384 (Nat.add a b))) fun den =>
           fN (get 0 l b) fun N => ck2 B P64 den R S (Nat.add a b) Q40 N (get 0 (get [] T a) b)) (cols 29 28 a)) = true)
    (large : (let B := Split.big
              let R := Nat.pow B 29
              let S := Nat.pow P64 29
              let W' := mk W e R B
              al (fun s => fN (Nat.pow 16384 s) fun den => fN (Nat.pow (sm W') s) fun N =>
                ck2 B P64 den R S s Q40 N (get 0 (get [] T 8) s)) (List.range 29)) = true) :
    chT 8 29 28 512 Split.big P64 Q40 W e d G C T = true := by
  unfold chT
  rw [fN_eq,fN_eq,fL_eq,base,cond_true,fL3_eq,fL_eq]
  refine cond13 ?_ large
  apply allPairs16
  intro a ha
  have v := small a (by simp at ha; omega)
  dsimp only at v
  rw [fL3_eq,fL_eq] at v
  exact v



private theorem hcp_raw0 : (V4.ofList [6,6,7,5]).le 7 := by
  change 6 ≤ 7 ∧ 6 ≤ 7 ∧ 7 ≤ 7 ∧ 5 ≤ 7; decide

private theorem hcp_syn0 : (V4.ofList [5,6,7,5]).le 7 := by
  change 5 ≤ 7 ∧ 6 ≤ 7 ∧ 7 ≤ 7 ∧ 5 ≤ 7; decide

theorem gB0_eq : gTB Split.ranks0 [6,6,7,5] 0 = gB0 :=
  (gTBA_eq Split.ranks0 [6,6,7,5] hcp_raw0 (by norm_num)).symm.trans (e5_eq _ _ (by decide +kernel))

theorem gC0_eq : gTC Split.ranks0 [6,6,7,5] 0 = gC0 :=
  (gTCA_eq Split.ranks0 [6,6,7,5] hcp_raw0 (by norm_num)).symm.trans (e6_eq _ _ (by decide +kernel))

theorem hB0_eq : gTB Split.ranks1 [5,6,7,5] 0 = hB0 :=
  (gTBA_eq Split.ranks1 [5,6,7,5] hcp_syn0 (by norm_num)).symm.trans (e5_eq _ _ (by decide +kernel))

theorem hC0_eq : gTC Split.ranks1 [5,6,7,5] 0 = hC0 :=
  (gTCA_eq Split.ranks1 [5,6,7,5] hcp_syn0 (by norm_num)).symm.trans (e6_eq _ _ (by decide +kernel))

theorem rawPair8 : chT 8 29 28 512 Split.big P64 Q40 sw8 8 0 gB0 gC0 pair8 = true :=
  chT_of_fast3 (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

theorem synPair8 : chT 8 29 28 512 Split.big P64 Q40 sw8 8 0 hB0 hC0 pair8 = true :=
  chT_of_fast3 (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

private theorem oppRate16_all :
    al (fun i => check14OppFast pair8 Split.Lcr.T8 i) (List.range 9) = true := by
  decide +kernel

theorem oppRate16 (i : ℕ) (hi : i ≤ 8) : check14 (rd 8 P64 pair8) Split.Lcr.T8 i = true :=
  check14_of_oppFast hi (al_ok oppRate16_all i (List.mem_range.mpr (by omega)))

theorem opp16 : Opp16 pair8 := by
  refine ⟨?_,oppRate16⟩
  intro s
  rw [← wt8_eq14]
  cases s
  · exact ⟨_,_,gB0_eq,gC0_eq,rawPair8⟩
  · exact ⟨_,_,hB0_eq,hC0_eq,synPair8⟩

theorem gates16 {T W : ℕ → P512K.T2} (fr : Far16 T)
    (wt : Tri16 32 false Wide.Lcr W) (h : LocalGoals16) : Row.Gates :=
  combine16 fr opp16 wt h
end Pair54.Local11
