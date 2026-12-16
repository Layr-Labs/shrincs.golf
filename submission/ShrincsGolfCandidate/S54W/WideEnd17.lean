-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.S54W.CrossGroup17
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 1000000
namespace Pair54.Joint17
open P512G Split
run_cmd Split.projectionTable `y0 (mp (prJ 8 PI) (KJ 8 Head1.local1 (mk wt 16 big 1)))
theorem proj0 : mp (prJ 8 PI) (KJ 8 Head1.local1 (mk wt 16 big 1)) = y0 := by
  apply Pair54.Split.projectionBlocks (by decide +kernel) (by decide +kernel)
  intro i hi
  interval_cases i <;> decide +kernel
run_cmd Split.proofTable `uJ (gnJ 8 29 28 512 big P64 Q40 wt PI Head1.local1)
run_cmd Split.proofTable `uJb (gnO 8 29 28 512 1 big P64 Q40 wt Head1.local1)
private theorem allRows {f : ℕ → Bool} {xs : List ℕ}
    (h : ∀ a ∈ xs, f a = true) : al f xs = true := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    change cond (f a) (al f xs) false = true
    rw [h a List.mem_cons_self, ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]
    rfl


abbrev Grid := List (List (List Nat))
def stitch (x y : Grid) : Grid :=
  List.zipWith (fun a b => a.take 17 ++ b.drop 17) x y
def project (g : Grid) := mp (prJ 8 PI) (KJ 8 g (mk wt 16 big 1))
def rowsOK (Y : Grid) : Prop :=
  ∀ a, a ≤ 7 → ∀ a' ≤ a,
      (fLL (lF 8 (GPJ Y) a a' 0) fun l0 => fLL (lF 8 (GPJ Y) a a' 1) fun l1 =>
        al (fun b => fN (Nat.sub (vJ l0 b) (vJ l1 b)) fun N =>
          fN (Nat.mul (Nat.pow 512 (Nat.add (Nat.add a a') 2)) (Nat.pow 16384 (Nat.add (Nat.add a a') b))) fun D =>
          ck1 big P64 D (Nat.succ (Nat.add (Nat.add a a') b)) Q40 N (get 0 (get [] (get [] uJ a) a') b))
          (cols 29 28 (Nat.add a a'))) = true


/-- Group the column checks by first owner. The projection is fixed
throughout the row and the second owner runs from zero through a. -/
private theorem rowsByOwner (Y : Grid)
    (check : ∀ a, a ≤ 7 →
      al (fun a' => fLL (lF 8 (GPJ Y) a a' 0) fun l0 => fLL (lF 8 (GPJ Y) a a' 1) fun l1 =>
        al (fun b => fN (Nat.sub (vJ l0 b) (vJ l1 b)) fun N =>
          fN (Nat.mul (Nat.pow 512 (Nat.add (Nat.add a a') 2)) (Nat.pow 16384 (Nat.add (Nat.add a a') b))) fun D =>
          ck1 big P64 D (Nat.succ (Nat.add (Nat.add a a') b)) Q40 N (get 0 (get [] (get [] uJ a) a') b))
          (cols 29 28 (Nat.add a a'))) (List.range (a+1)) = true) : rowsOK Y := by
  intro a ha a' ha'
  exact al_ok (check a ha) a' (List.mem_range.mpr (by omega))

private theorem hom {g : Grid} (h : rowsOK (project g)) :
    chJ [0,1,2,3,4,5,6,7] 8 29 28 512 big P64 Q40 wt PI g uJ = true := by
  unfold chJ
  rw [fL_eq, show ok0 (Nat.mul 2 8) 512 28 big 0 wt = true by decide +kernel,
    cond_true, fL3_eq, fL3_eq, f4_eq]
  exact allRows fun a ha => allRows fun a' ha' =>
    h a (by simp at ha; omega) a' (Nat.le_of_lt_succ (List.mem_range.mp ha'))
theorem fallback0 : chO 8 29 28 512 1 big P64 Q40 wt Head1.local1 uJb = true := by decide +kernel
theorem ordered00 : rowsOK (project Head1.local1) := by
  unfold project
  rw [proj0]
  apply rowsByOwner
  intro a ha
  interval_cases a <;> decide +kernel
theorem same00 : chJ [0,1,2,3,4,5,6,7] 8 29 28 512 big P64 Q40 wt PI Head1.local1 uJ = true := hom ordered00
theorem packed : P512K.rJ uJ uJb = Wide.Jr := e3_eq _ _ (by decide +kernel)
end Pair54.Joint17
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 1000000
namespace Pair54.Local11
open P512G P512K
-- Check the square envelopes used by Loc1 against the full radix and grid.
run_cmd Split.proofTable `DWide17 (DLg 8 PR Head1.local1)
noncomputable def wS8 := Pair54.Wide.squareBook8
noncomputable def wS4 := Pair54.Wide.squareBook4
noncomputable def wS2 := Pair54.Wide.squareBook2
noncomputable def wS1 := Pair54.Wide.squareBook1
noncomputable def wS12 := Pair54.Wide.squareBook12
noncomputable def wS10 := Pair54.Wide.squareBook10
noncomputable def wS9 := Pair54.Wide.squareBook9

/-- Share the owner projections across 4 successive rows. Each row still
uses its own denominator, column range and entry of the square envelope. -/
theorem blocks13 {e d : ℕ} (W : List ℕ) (D : T4) (T : P512K.T2)
    (base : (cond (al (fun x => Nat.ble 1 (get 0 W x)) (List.range 16))
        (ok0 16 512 28 Split.big e W) false) = true)
    (small : ∀ i, i < 2 →
      (let B := Split.big
       let R := Nat.pow B 29
       let S := Nat.pow P64 29
       let W' := mk W e R B
       let U := mk W e 0 0
       fL3 (kyS 8 29 W' U d D) fun K => fL (msW W' e) fun ms =>
         al (fun a => fL (rowT (cc 29 28 a) a ms K) fun l => al (fun b =>
           fN (Nat.mul (Nat.pow 512 (Nat.add (Nat.mul 2 a) 2)) (Nat.pow 16384 (Nat.add a b))) fun den =>
           fN (get 0 l b) fun N => ck2 B P64 den R S (Nat.add a b) Q40 N (get 0 (get [] T a) b)) (cols 29 28 a))
           ((List.range 4).map fun j => 4*i+j)) = true)
    (large : (let B := Split.big
              let R := Nat.pow B 29
              let S := Nat.pow P64 29
              let W' := mk W e R B
              al (fun s => fN (Nat.pow 16384 s) fun den => fN (Nat.pow (sm W') s) fun N =>
                ck2 B P64 den R S s Q40 N (get 0 (get [] T 8) s)) (List.range 29)) = true) :
    chS 8 29 28 512 Split.big P64 Q40 W e d D T = true := by
  apply slices13 W D T base _ large
  intro a ha
  have v := small (a / 4) (by omega)
  dsimp only at v ⊢
  rw [fL3_eq, fL_eq] at v ⊢
  exact al_ok v a (List.mem_map.mpr ⟨a % 4, List.mem_range.mpr (by omega), Nat.div_add_mod _ _⟩)

theorem wide_grid17 : DLg 8 PRg (grT Head1.ranks [7,7,6,3] 1) = DWide17 := by
  rw [PR_eq, Head1.grid1]
  apply byOwner13 _ _ (by decide +kernel)
  intro i hi
  interval_cases i <;> decide +kernel
theorem wSquare8 : chS 8 29 28 512 Split.big P64 Q40 sw8 8 0 DWide17 wS8 = true :=
  chS_of_fast (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
theorem wSquare4 : chS 8 29 28 512 Split.big P64 Q40 sw4 4 1 DWide17 wS4 = true :=
  chS_of_fast (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
theorem wSquare2 : chS 8 29 28 512 Split.big P64 Q40 sw2 2 2 DWide17 wS2 = true :=
  chS_of_fast (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
theorem wSquare1 : chS 8 29 28 512 Split.big P64 Q40 sw1 1 3 DWide17 wS1 = true :=
  chS_of_fast (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
theorem wSquare12 : chS 8 29 28 512 Split.big P64 Q40 sw12 12 0 DWide17 wS12 = true :=
  chS_of_fast (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
theorem wSquare10 : chS 8 29 28 512 Split.big P64 Q40 sw10 10 0 DWide17 wS10 = true :=
  chS_of_fast (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
theorem wSquare9 : chS 8 29 28 512 Split.big P64 Q40 sw9 9 0 DWide17 wS9 = true :=
  chS_of_fast (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
noncomputable def wideSq17 : ℕ → T2
  | 8 => wS8
  | 4 => wS4
  | 2 => wS2
  | 1 => wS1
  | 12 => wS12
  | 10 => wS10
  | 9 => wS9
  | _ => []
private theorem wTotal17_all :
    al (fun i => check14FarFast wS4 wS2 wS1 wS12 wS10 wS9 Wide.Lcr.S i) (List.range 9) = true := by
  decide +kernel

theorem wTotal17 (i : ℕ) (hi : i ≤ 8) :
    check14 (farNat14 wideSq17) Wide.Lcr.S i = true :=
  check14_of_farFast (T := wideSq17) hi (al_ok wTotal17_all i (List.mem_range.mpr (by omega)))

private theorem wOpp17_all :
    al (fun i => check14OppFast wS8 Wide.Lcr.S8 i) (List.range 9) = true := by
  decide +kernel

theorem wOpp17 (i : ℕ) (hi : i ≤ 8) :
    check14 (rd 8 P64 (wideSq17 8)) Wide.Lcr.S8 i = true :=
  check14_of_oppFast hi (al_ok wOpp17_all i (List.mem_range.mpr (by omega)))
end Pair54.Local11
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 100000
namespace Pair54.Local11.Broad17
open P512S Finset P512P P512V P512K Row
open P512G (get al al_ok cnd mp)
open ShrincsGolfCandidate.M167_2832.OccFirewall (umean umean_mono umean_congr)
noncomputable section
variable {q : ℕ}


open ShrincsGolfCandidate.M167_2832.OccFirewall (umean_const)
open P512G (Lf T4 P64 Q40 chJ chO PI s1_0 sg_aut o8 o8_nonneg o8_le o8_prod lawJ finJ)
variable {go : ℕ}
def mass {Z : Type} [Fintype Z] [DecidableEq Z] (M : Finset Z) (l : Lf) (r : Z → Lf) : ℚ :=
  (P512G.c1 (digits Row.wide) M l r : ℚ) / (Fintype.card Rank : ℚ) ^ (M.card+1)
theorem nn {Z : Type} [Fintype Z] [DecidableEq Z] (M : Finset Z) (l : Lf) (r : Z → Lf) : 0 ≤ mass M l r :=
  div_nonneg (by norm_cast; exact P512G.c1_nonneg _ _ _) (by positivity)
def mass16 (p : Fin q → Own1 (go * 2)) (t : Own1 (go * 2)) (l : L16) (r : Fin q → L16) :=
  mass (own1 p t) l (fun i => r i.val)
def middle16 (p : Fin q → Own1 (go * 2)) (t u : Own1 (go * 2)) (r : Fin q → L16) (l m : L16) :=
  mass16 p t l r * mass16 p u m r
def back16 (p : Fin q → Own1 (go * 2)) (t u : Own1 (go * 2)) (r : Fin q → L16) (l m : L16) :=
  nextPair16 q (fun i => nx1 (p i) (r i)) (nx1 t l) (nx1 u m)
theorem fee {U g : ℕ} (d : Layout go g) (e : g * (go * 2) = U) (w : U ≠ 16)
    (p : Fin q → Own1 (go * 2)) (t u : Own1 (go * 2)) (ne : t ≠ u) :
    upper15 d e false p t u =
      cost (fun r l m => middle16 p t u r l m * back16 p t u r l m) := by
  refine cost_congr fun r l m => ?_
  simp only [feeEq15, if_neg ne, Bool.false_eq_true,false_and,if_false, one15,
    digits15,book,w,Nat.one_ne_zero,if_true]
  rfl
structure Diagonal (J : P512K.T3) (Jb : T2) : Prop where
  pack : rJ J Jb = Wide.Jr
  joint : chJ [0,1,2,3,4,5,6,7] 8 29 28 512 Split.big P64 Q40 Split.wt PI Head1.local1 J = true
  fallback : chO 8 29 28 512 1 Split.big P64 Q40 Split.wt Head1.local1 Jb = true
variable {J : P512K.T3} {Jb : T2}
theorem mixed (h : Diagonal J Jb) {Z : Type} [Fintype Z] [DecidableEq Z]
    {M M' : Finset Z} (dj : Disjoint M M') (hq : Fintype.card Z ≤ 28)
    {x : ℕ} (hx : x ≤ Fintype.card Z) (l : L16) :
    umean (Z → L16) (fun r => if hs univ {l} r = x then
      mass M l r * mass M' l r * (1382/1024)^hs univ {l+8} r else 0) ≤
    P512G.jT 8 29 J Jb M.card M'.card (Fintype.card Z - M.card - M'.card) x := by
  have ck := h.joint
  have cb := h.fallback
  rw [← Mix11.cardRank,Split.wt_eq] at ck cb
  have v := finJ cd1 (n := 29) (T := J) Head1.grid1 (by norm_num) (by norm_num)
    (fun {M M'} dj ha ha' hn x hx => by
      exact P512G.lawJ cd1 P512G.PI_eq Head1.grid1 ck dj hq (by interval_cases M.card <;> simp) ha ha' hn hx)
    cb dj hq hx (sg_aut id (fun _ _ => rfl) l)
    (o8 l (1382/1024) 1) (o8_nonneg l (by norm_num) zero_le_one)
    (o8_le (by norm_num) (by norm_num)) (fun M r => mass M l r) (fun M r => nn M l r)
    fun M r => by rw [s1_0]; exact le_rfl
  rw [s1_0] at v
  simp only [o8_prod, one_pow, mul_one] at v
  exact v
theorem mixed_group (hd : Diagonal J Jb) (p : Fin q → Own1 (go * 2)) {t u : Own1 (go * 2)} (ne : t ≠ u)
    (eG : c1G p u = c1G p t) (l : L16) {x : ℕ}
    (hi : q ≤ 28) (hx : x ≤ (c1G p t).card) :
    umean (Fin q → L16) (fun r => if hs (c1G p t) {l} r = x then
      middle16 p t u r l l * (1382/1024)^hs (c1G p t) {l+8} r else 0) ≤
      P512G.jT 8 29 J Jb (s1A p t) (s1A p u) ((c1G p t).card - s1A p t - s1A p u) x := by
  have gen : ∀ S : Finset (Fin q), S = c1G p u → ∃ M : Finset S,
      M.card = s1A p u ∧ (∀ i, i ∈ M ↔ p i.val = u) ∧ ∀ r : Fin q → L16,
      mass16 p u l r =
        mass M l (fun i : S => r i.val) := by
    rintro S rfl
    exact ⟨own1 p u,card_own1 p u,fun i => by simp [own1],fun _ => rfl⟩
  obtain ⟨M,cm,mm,em⟩ := gen _ eG.symm
  have dm : Disjoint (own1 p t) M := by
    refine disjoint_left.mpr fun i a b => ne ((mem_filter.mp a).2.symm.trans ((mm i).mp b))
  have cq := card_le_univ (c1G p t)
  rw [Fintype.card_fin] at cq
  have v := mixed hd dm
    (by rw [cG]; omega) (x := x) (by rw [cG]; omega) l
  rw [← toG,card_own1,cG,cm] at v
  simp only [middle16,em]
  simp only [hs_in] at v
  exact v

theorem diag16 (hd : Diagonal J Jb) (p : Fin q → Own1 (go * 2)) {t u : Own1 (go * 2)} (ne : t ≠ u)
    (hg : t.1.val % 2 = u.1.val % 2 ∧ t.2 = u.2) (l : L16) (hi : q ≤ 28)
    {V : Tab} (hV : HClo q (1382/1024) V) :
    let G := c1G p t
    let H := c1L p t \ G
    let O := (c1L p t)ᶜ
    umean (Fin q → L16) (fun r => middle16 p t u r l l *
      V (hs G {l} r) (hs H {l} r) (hs O {l} r + hs univ {l+8} r)) ≤
      ∑ x ∈ range (G.card + 1), P512G.jT 8 29 J Jb (s1A p t) (s1A p u)
        (G.card - s1A p t - s1A p u) x * b16 (14 / 16) V x H.card O.card := by
  have eG : c1G p u = c1G p t := by ext i; rw [m1G,m1G,hg.1,hg.2]
  have dep : Dep (c1G p t) (fun r => middle16 p t u r l l) := by
    intro r r' e
    have hu : ∀ i ∈ c1G p u, r i = r' i := eG.symm ▸ e
    simp only [middle16,mass16,funext (fun i : c1G p t => e i.val i.property),
      funext (fun i : c1G p u => hu i.val i.property)]
  have nn (r : Fin q → L16) : 0 ≤ middle16 p t u r l l := by
    unfold middle16
    exact mul_nonneg (nn _ _ _) (nn _ _ _)
  have part := part1 (Fintype.card_fin q) p t
  have pc := part.card
  refine (diagZ part hV l nn dep).trans (sum_le_sum fun x hx => ?_)
  have := mem_range.mp hx
  exact mul_le_mul_of_nonneg_right (mixed_group hd p ne eG l hi (by omega))
    (b16_nn (by norm_num) hV.nn (by omega))
def other16 (p : Fin q → Own1 (go * 2)) (t u : Own1 (go * 2)) (l : L16) :=
  ∑ m ∈ univ.erase l, umean (Fin q → L16) (fun r => middle16 p t u r l m * back16 p t u r l m)

def paid16 (J : P512K.T3) (Jb : T2) (p : Fin q → Own1 (go * 2)) (t u : Own1 (go * 2)) (V : Tab) :=
  let G := c1G p t
  let H := c1L p t \ G
  let O := (c1L p t)ᶜ
  ∑ x ∈ range (G.card + 1), P512G.jT 8 29 J Jb (s1A p t) (s1A p u)
    (G.card - s1A p t - s1A p u) x * b16 (14 / 16) V x H.card O.card

-- The two original starts differ. The suffix keeps its diagonal after a merger.
theorem merger16 (hd : Diagonal J Jb) {U g : ℕ} (d : Layout go g) (e : g * (go * 2) = U) (w : U ≠ 16) (p : Fin q → Own1 (go * 2)) {t u : Own1 (go * 2)} (ne : t ≠ u)
    (hg : t.1.val % 2 = u.1.val % 2 ∧ t.2 = u.2) (hi : q ≤ 28)
    {V : Tab} (hV : HClo q (1382/1024) V)
    (laterBound : ∀ l r, back16 p t u r l l ≤
      V (hs (c1G p t) {l} r) (hs (c1L p t \ c1G p t) {l} r)
        (hs (c1L p t)ᶜ {l} r + hs univ {l+8} r))
    {B : ℚ} (rest : ∀ l, paid16 J Jb p t u V + other16 p t u l ≤ B) :
    upper15 d e false p t u ≤ B := by
  have eq := fee d e w p t u ne
  rw [eq,cost,switch]
  refine (umean_mono fun l => ?_).trans_eq (umean_const L16 B)
  rw [ShrincsGolfCandidate.CodeW.umean_sum,← add_sum_erase _ _ (mem_univ l)]
  refine (add_le_add_left ?_ _).trans (rest l)
  refine (umean_mono fun r => ?_).trans (diag16 hd p ne hg l hi hV)
  apply mul_le_mul_of_nonneg_left (laterBound l r)
  unfold middle16
  exact mul_nonneg (nn _ _ _) (nn _ _ _)

noncomputable def far13 := rate13 Wide.Lcr.S
noncomputable def near13 := rate13 Wide.Lcr.S8
theorem farRows : Rw2 (14 * 2^64) Wide.Lcr.S far13 := by
  apply rows13
  intro i hi
  interval_cases i <;> decide +kernel
theorem nearRows : Rw2 (2^64) Wide.Lcr.S8 near13 := by
  apply rows13
  intro i hi
  interval_cases i <;> decide +kernel

def joint13 (J : P512K.T3) (Jb : T2) := P512G.jT 8 29 J Jb
theorem jRows (hd : Diagonal J Jb) (a a' d : ℕ) (h : a + a' + d ≤ 28) :
    ∃ f : ℕ → ℕ, get 0 (get [] (get [] Wide.Lcr.J (min a 8)) (min a' 8))
      (a+a'+d-min a 8-min a' 8) = P512K.pk B7 (P512G.tab (a+a'+d+1) f) ∧
      ∀ x ≤ a+a'+d, f x ≤ 2^64 ∧ 0 ≤ joint13 J Jb a a' d x ∧ joint13 J Jb a a' d x * 2^40 ≤ f x := by
  change ∃ f : ℕ → ℕ, get 0 (get [] (get [] Wide.Jr _) _) _ = _ ∧ _
  rw [← hd.pack]
  exact ⟨_,rJ_ok _ _ h,fun x _ => ⟨(jI_s _ _ _ _ _ _).1,(jI_s _ _ _ _ _ _).2.1,(jI_s _ _ _ _ _ _).2.2.le⟩⟩

theorem kRows (a b x : ℕ) (h : a + b ≤ 28) (hx : x ≤ a + b) :
    k1Q PDW.KT a b x ≤ rd3 Wide.Lcr.K1 a b x / (2^40 : ℚ) := by
  change _ ≤ (rd3 PWK.K1r a b x : ℚ) / _
  rw [← PWK.K1r_eq]
  exact (rK_ok _ h hx).le

open P512G (get_tab)
-- Specialize the stU proof to the two decoded arrays and the mixed joint law.
theorem rounded13 (hd : Diagonal J Jb) {S : St} {c : Ck} (V : ℕ → Tb4) (hq : q ≤ 28)
    (h : StOk q S Wide.Lcr c) (e1 : ckS q S.n1.E = true) (e2 : ckS q S.n2.E = true)
    (a a' d H : ℕ) (hs : a + a' + d + H ≤ q) :
    ∑ x ∈ range (a+a'+d+1), joint13 J Jb a a' d x *
      b16 (14/16) (mkD S c V).VX x H (q-(a+a'+d)-H) +
    PWP.Dt1.m (mkD S c V) S (wR c.DS far13 a a' d) (wR c.D8 near13 a a' d)
      (a+a'+d) H (q-(a+a'+d)-H) ≤ (mkD S c V).X.U a a' d H := by
  have b3 := h.a.1.2.2.1
  have t := h.t
  have pB : 2 ^ 64 * 8 ^ 28 * 16 ^ 28 < 2 ^ 272 := by norm_num
  obtain ⟨u, hu, -, h1⟩ := stU_ok h.U hs
  change _ ≤ P512Z.uQ c.o.U (S.eV + 40) a a' d H
  rw [hu, PWK.dm_eq]
  refine le_trans ?_ (dv2 _ ((Nat.cast_le (α := ℚ)).mpr h1))
  have q1 : a + (a' + d) = a + a' + d := by ring
  have q2 : a' + (a + d) = a + a' + d := by ring
  -- own rows
  obtain ⟨f, r, hf⟩ := jRows hd a a' d (by omega)
  have j1 : ∑ x ∈ range (a + a' + d + 1), joint13 J Jb a a' d x * b16 (14 / 16) (tabQ c.VX S.eV) x H (q - (a + a' + d) - H) ≤
      ((dt 144 (a + a' + d) (get 0 (get [] (get [] Wide.Lcr.J (min a 8)) (min a' 8)) (a + a' + d - min a 8 - min a' 8)) (get 0 (get [] (rb q c.bX) (a + a' + d)) H) : ℕ) : ℚ) / 2 ^ (S.eV + 40) := by
    have hb : ∀ x H O, x + O + H ≤ q → b16 (14 / 16) (tabQ c.VX S.eV) x H O ≤ (g3 c.bX x O H : ℚ) / 2 ^ S.eV ∧ g3 c.bX x O H ≤ 2 ^ 74 := fun x H O hx => stB_ok h.bX b3 hq (by norm_num) (by norm_num) (by norm_num) (by norm_num) pB hx
    have v : dt 144 (a + a' + d) (get 0 (get [] (get [] Wide.Lcr.J (min a 8)) (min a' 8)) (a + a' + d - min a 8 - min a' 8)) (get 0 (get [] (rb q c.bX) (a + a' + d)) H) = ∑ x ∈ range (a + a' + d + 1), f x * g3 c.bX x (q - (a + a' + d) - H) H := by
      unfold rb P512K.sH
      nrm
      rw [r, get_tab _ _ (by omega), get_tab _ _ (by omega)]
      exact dt_tab B7e (fun x hx => (hf x hx).1) (fun x hx => (hb x H (q - (a + a' + d) - H) (by omega)).2) (by rw [B7e]; calc (a + a' + d + 1) * (2 ^ 64 * 2 ^ 74) ≤ 29 * (2 ^ 64 * 2 ^ 74) := by gcongr; omega
                                                                                                                            _ < 2 ^ 144 := by norm_num)
    rw [v, Nat.cast_sum, sum_div]
    refine sum_le_sum fun x hx => ?_
    have hx := Nat.lt_succ_iff.mp (mem_range.mp hx)
    obtain ⟨-, k0, k1⟩ := hf x hx
    have k1 : joint13 J Jb a a' d x ≤ f x / 2 ^ 40 := by rwa [le_div_iff₀ (by positivity)]
    refine (mul_le_mul k1 (hb x H _ (by omega)).1 (b16_nn (by norm_num) _ _ _ _ _) (by positivity)).trans (le_of_eq ?_)
    push_cast; rw [pow_add]; field_simp
  -- far leaves
  have w0 : ∀ {T : P512K.T3} {m : ℕ} {R : T2} {K : Tb4}, Rw2 m R K → ∀ x z, x + z ≤ a + a' + d → 0 ≤ wR T K a a' d x z := fun hR x z hx => (wR_ok hq _ hR a a' d x z (by omega) hx).1
  have f1 := d14_ok hq h.dk farRows le_rfl (show a + (a' + d) + H ≤ q by omega)
  have f2 := d14_ok hq h.dk farRows le_rfl (show a' + (a + d) + H ≤ q by omega)
  rw [← t.ds (by omega), q1] at f1
  rw [← t.ds (by omega), q2] at f2
  have j2 : sT (a + a' + d) (wR c.DS far13 a a' d) (fun x z => d1V (k1Q PDW.KT) (mkD S c V).W (mkD S c V).G [F1 S, F2 S] ((mkD S c V).u S) (a + a' + d) x z H (q - (a + a' + d) - H)) ≤
      (hm (rd3 c.DS a (a' + d) 0) (rd3 c.DS a' (a + d) 0) (rd3 c.DS a (a' + d) H) (rd3 c.DS a' (a + d) H) (eDq S) S.eV : ℚ) / 2 ^ (S.eV + 40) := by
    refine (sT_mono (w0 farRows) fun x z hx => PWK.d1_ok hq kRows h.dk rfl rfl hx (by omega)).trans ?_
    refine le_trans (le_of_eq (sT_mix fun x z hx => by rw [dv_sym h.dk (by omega) hx])) (le_trans ?_ (hm_ok _ _ _ _ _ _))
    have t0 := th_pos c.DS a a' d
    exact div_le_div_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_left f1 t0.le) (mul_le_mul_of_nonneg_left f2 (inv_pos.mpr t0).le)) (by norm_num)
  -- the leaf `l + 8`
  have f1 := k8v_ok hq t nearRows (show a + (a' + d) + H ≤ q by omega)
  have f2 := k8v_ok hq t nearRows (show a' + (a + d) + H ≤ q by omega)
  rw [← t.d8 (by omega), q1] at f1
  rw [← t.d8 (by omega), q2] at f2
  have j3 : sT (a + a' + d) (wR c.D8 near13 a a' d) (fun x z => m81 (G1 S) x z H (q - (a + a' + d) - H)) + sT (a + a' + d) (wR c.D8 near13 a a' d) (fun x z => m81 (G2 S) x z H (q - (a + a' + d) - H)) ≤
      (hm (rd3 c.D8 a (a' + d) 0) (rd3 c.D8 a' (a + d) 0) (rd3 c.D8 a (a' + d) H) (rd3 c.D8 a' (a + d) H) (eDq S) S.eV : ℚ) / 2 ^ (S.eV + 40) := by
    refine le_trans (le_of_eq (congrArg₂ (· + ·) (sT_mix fun x z hx => m81_sym e1 _ _ _ (by omega)) (sT_mix fun x z hx => m81_sym e2 _ _ _ (by omega)))) (le_trans ?_ (show (th c.D8 a a' d * _ + (th c.D8 a a' d)⁻¹ * _) / 2 ≤ _ from hm_ok _ _ _ _ _ _))
    have t0 := th_pos c.D8 a a' d
    refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_left f1 t0.le) (mul_le_mul_of_nonneg_left f2 (inv_pos.mpr t0).le)) (by norm_num))
    ring
  rw [add_assoc (sT _ _ _), ← add_assoc]
  exact g2' (g2' j1 j2) j3

def square14 {Z : Type} [Fintype Z] [DecidableEq Z] (rev : Bool)
    (M : Finset Z) (l : L16) (x z : ℕ) :=
  ∑ m ∈ M14 l, umean (Z → L16) fun r =>
    (if hs univ {l} r = x ∧ hs univ {m} r = z then
      (1229/1024 : ℚ) ^ (hs univ {l+8} r + hs univ {m+8} r) else 0) *
        mass M (if rev then m else l) r ^ 2

def square8 {Z : Type} [Fintype Z] [DecidableEq Z] 
    (M : Finset Z) (l : L16) (x z : ℕ) :=
  umean (Z → L16) fun r =>
    (if hs univ {l} r = x ∧ hs univ {l+8} r = z then
      (67664/65536 : ℚ) ^ (Fintype.card Z - x - z) else 0) * mass M l r ^ 2

structure Squares13 : Prop where
  far : ∀ (Z : Type) [Fintype Z] [DecidableEq Z] (rev : Bool) (M : Finset Z)
    (l : L16) (x z : ℕ), Fintype.card Z ≤ 28 → x + z ≤ Fintype.card Z →
    square14 rev M l x z ≤ far13 M.card (Fintype.card Z - M.card)
      (if rev then z else x) (if rev then x else z)
  near : ∀ (Z : Type) [Fintype Z] [DecidableEq Z]  (M : Finset Z)
    (l : L16) (x z : ℕ), Fintype.card Z ≤ 28 → x + z ≤ Fintype.card Z →
    square8 M l x z ≤ near13 M.card (Fintype.card Z - M.card) x z

theorem far16 (sq : Squares13) (hi : q ≤ 28) (p : Fin q → Own1 (go * 2))
    (t : Own1 (go * 2)) (rev : Bool) (l : L16) (x z : ℕ) (hx : x + z ≤ (c1G p t).card) :
    ∑ m ∈ M14 l, umean (Fin q → L16) (fun r => weigh14 (c1G p t) l x z m r *
      mass16 p t (if rev then m else l) r ^ 2) ≤
        far13 (s1A p t) (s1B p t) (if rev then z else x) (if rev then x else z) := by
  have cq := card_le_univ (c1G p t)
  rw [Fintype.card_fin] at cq
  have v := sq.far (c1G p t) rev (own1 p t) l x z
    (by rw [cG]; omega) (by rwa [cG])
  unfold square14 at v
  simp only [← toG,card_own1,cG,cGB,hs_in] at v
  exact v

theorem near16 (sq : Squares13) (hi : q ≤ 28) (p : Fin q → Own1 (go * 2))
    (t : Own1 (go * 2)) (l : L16) (x z : ℕ) (hx : x + z ≤ (c1G p t).card)
    {e : ℚ} (he : e ≤ 67664/65536) (h0 : 0 ≤ e) :
    umean (Fin q → L16) (fun r => weigh8 (c1G p t) l x z e r * mass16 p t l r ^ 2) ≤
      near13 (s1A p t) (s1B p t) x z := by
  have cq := card_le_univ (c1G p t)
  rw [Fintype.card_fin] at cq
  have v := sq.near (c1G p t) (own1 p t) l x z
    (by rw [cG]; omega) (by rwa [cG])
  unfold square8 at v
  rw [← toG,card_own1,cG,cGB] at v
  simp only [hs_in] at v
  refine le_trans (umean_mono fun r => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) v
  unfold weigh8
  split_ifs
  · exact pow_le_pow_left₀ h0 he _
  · exact le_rfl


open Finset P512S
open P512G
structure Grid13 (D : T4) (SS : ℕ → P512K.T2) : Prop where
  far : ∀ (e : Lf), e ≠ 0 → e ≠ 8 →
    ∃ d, lv 0 (rA e) = d ∧ chS 8 29 28 512 Split.big P64 Q40
      (wX (rA e).val 1229 1024) (rA e).val d D (farBook13 SS (rA e)) = true
  near : chS 8 29 28 512 Split.big P64 Q40 (wY 1024 1058) 8 0 D (SS 8) = true
  total : ∀ a b x z : ℕ, a+b ≤ 28 → x+z ≤ a+b →
    ∑ e ∈ E14, t4 8 (farBook13 SS (rA e)) a b x z ≤ far13 a b x z
  opp : ∀ a b x z : ℕ, a+b ≤ 28 → x+z ≤ a+b →
    t4 8 (SS 8) a b x z ≤ near13 a b x z

  grid : DLg 8 PRg (grT Head1.ranks [7,7,6,3] 1) = D
variable {D : T4} {SS : ℕ → P512K.T2}
open ShrincsGolfCandidate.M167_2832.OccFirewall (umean umean_congr)
variable {Z : Type} [Fintype Z] [DecidableEq Z]
theorem oneFar13 (w : Grid13 D SS) (M : Finset Z) (l m : L16) (x z : ℕ)
    (h1 : m ≠ l) (h2 : m ≠ l+8) (hq : Fintype.card Z ≤ 28) (hx : x+z ≤ Fintype.card Z) :
    umean (Z → L16) (fun r => if hs univ {l} r = x ∧ hs univ {m} r = z then
      mass M l r ^ 2 * (1229/1024) ^ (hs univ {l+8} r + hs univ {m+8} r) else 0) ≤
      t4 8 (farBook13 SS (rA (dx l m))) M.card (Fintype.card Z - M.card) x z := by
  have hc := cd1; have hD := w.grid
  have e0 : dx l m ≠ 0 := fun h => h1 ((dxc l m).2.2.2.1.mp h)
  have e1 : dx l m ≠ 8 := fun h => h2 ((dxc l m).2.2.2.2.mp h)
  obtain ⟨d,hd,ck⟩ := w.far (dx l m) e0 e1
  rw [← Mix11.cardRank] at ck
  have := fin3 hc (e8 (dx l m) 0 e0 e1).2.2.2.1 hd hD (by norm_num) (by norm_num)
    (by norm_num) Q40_pos ck M hq (fun _ => by omega) hx (sA_aut (dx l m) l)
    (oX l m (1229/1024) 1) (oX_nonneg l m (by norm_num) zero_le_one)
    (oX_le h1 h2 (by norm_num) (by norm_num)) (mass M l)
    (nn M l) fun r => by rw [sA_0]; exact le_rfl
  rw [sA_0,sA_e,(dxc l m).1] at this
  simp only [oX_prod,one_pow,mul_one] at this
  exact this

theorem squares13 (w : Grid13 D SS) : Squares13 where
  far Z _ _ rev M l x z hq hx := by
    have cm := card_le_univ M
    refine le_trans ?_ (w.total _ _ _ _ (by omega) (by split_ifs <;> omega))
    rw [← sum14 l fun e => t4 8 (farBook13 SS (rA e)) M.card (Fintype.card Z-M.card)
      (if rev then z else x) (if rev then x else z)]
    refine sum_le_sum fun m hm => ?_
    cases rev
    · obtain ⟨a,b⟩ := mem14 hm
      refine le_trans (le_of_eq (umean_congr fun r => ?_)) (oneFar13 w M l m x z a b hq hx)
      simp only [Bool.false_eq_true,if_false]
      split_ifs <;> ring
    · obtain ⟨a,b⟩ := mem14 ((sym14 l m).mp hm)
      rw [dx_comm l m]
      refine le_trans (le_of_eq (umean_congr fun r => ?_)) (oneFar13 w M m l z x a b hq (by omega))
      simp only [if_true]
      rw [if_congr and_comm rfl rfl,add_comm (hs univ {l+8} r)]
      split_ifs <;> ring
  near Z _ _ M l x y hq hx := by
    have hc := cd1; have hD := w.grid
    have ck := w.near
    rw [← Mix11.cardRank] at ck
    have := fin3 hc (e := 8) (by decide) (by decide) hD (by norm_num) (by norm_num)
      (by norm_num) Q40_pos ck M hq (fun _ => by omega) hx (sg_aut id (fun _ _ => rfl) l)
      (o8 l 1 (67664/65536)) (o8_nonneg l zero_le_one (by norm_num))
      (o8_le (by norm_num) (by norm_num)) (mass M l) (nn M l)
      fun r => by rw [s1_0]; exact le_rfl
    rw [s1_0,s1_8] at this
    have cm := card_le_univ M
    refine le_trans ?_ (w.opp _ _ _ _ (by omega) (by omega))
    unfold square8
    refine le_trans (le_of_eq (umean_congr fun r => ?_)) this
    split_ifs with c
    · rw [o8_prod,c.1,c.2,one_pow,one_mul,mul_comm]
    · ring


theorem massDep (p : Fin q → Own1 (go * 2)) (t : Own1 (go * 2)) (l : L16) :
    Dep (c1G p t) (mass16 p t l) := by
  intro r r' e
  unfold mass16
  rw [funext (fun i : c1G p t => e i.val i.property)]

theorem rest13 {S : St} {c : Ck} {D : Dt1}
    (hi : q ≤ 28) (sq : Squares13) 
    (h : In2 q (1229/1024) (k1Q PDW.KT) D.W D.G [F1 S,F2 S] (D.u S) [G1 S,G2 S] (nextPair16 q))
    (he : ∀ g ∈ [G1 S,G2 S], g.e0 ≤ 67664/65536)
    (p : Fin q → Own1 (go * 2)) (t u : Own1 (go * 2)) (l : L16)
    (hg : t.1.val % 2 = u.1.val % 2 ∧ t.2 = u.2) (ne : t ≠ u)
    {b : ℕ} (hb : s1A p t + s1A p u + b = (c1G p t).card) :
    other16 p t u l ≤ PWP.Dt1.m D S
      (wR c.DS far13 (s1A p t) (s1A p u) b) (wR c.D8 near13 (s1A p t) (s1A p u) b)
      (c1G p t).card (c1L p t \ c1G p t).card (c1L p t)ᶜ.card := by
  have eG : c1G p u = c1G p t := by ext i; rw [m1G,m1G,hg.1,hg.2]
  have cq := card_le_univ (c1G p t)
  rw [Fintype.card_fin] at cq
  have b1 : s1B p t = s1A p u + b := by have := card1G p t; omega
  have b2 : s1B p u = s1A p t + b := by have := card1G p u; rw [eG] at this; omega
  have en : ∀ m, nx1 u m = nx1 t m := fun m => (nx_eq u t m m).mpr ⟨⟨hg.1.symm,hg.2.symm⟩,rfl⟩
  have dep : ∀ m, Dep (c1G p t) fun r => mass16 p t l r * mass16 p u m r := fun m => by
    have d := massDep p u m
    rw [eG] at d
    have := (massDep p t l).mul d
    rwa [union_self] at this
  have nn : ∀ m r, 0 ≤ mass16 p t l r * mass16 p u m r :=
    fun m r => mul_nonneg (nn _ _ _) (nn _ _ _)
  refine le_trans ?_ (sameG (Fintype.card_fin q) h p t l nn dep ?_ ?_)
  · refine sum_le_sum fun m _ => umean_mono fun r => ?_
    unfold middle16 back16
    rw [← en m]
    
  · intro x z hx
    obtain ⟨w0,w1⟩ := wR_ok hi c.DS farRows (s1A p t) (s1A p u) b x z (by omega) (by omega)
    have f := far16 sq hi p t false l x z hx
    have g := far16 sq hi p u true l x z (by rw [eG]; exact hx)
    rw [b1] at f
    rw [b2,eG] at g
    have R := roots (M14 l) (c := weigh14 (c1G p t) l x z)
      (F := fun _ => mass16 p t l) (F' := fun m => mass16 p u m)
      (fun m r => by unfold weigh14; split_ifs <;> positivity) w0 f g w1
    refine le_trans (le_of_eq (sum_congr rfl fun m _ => umean_congr fun r => ?_)) R
    unfold weigh14
    split_ifs <;> ring
  · intro g hg x z hx
    obtain ⟨w0,w1⟩ := wR_ok hi c.D8 nearRows (s1A p t) (s1A p u) b x z (by omega) (by omega)
    have e0 := (h.hg g hg).e00
    have f := near16 sq hi p t l x z hx (he g hg) e0.le
    have v := near16 sq hi p u (l+8) z x (by rw [eG]; omega) (he g hg) e0.le
    rw [b1] at f
    rw [b2,eG] at v
    have R := roots (Ω := Fin q → L16) {l+8} (c := fun _ => weigh8 (c1G p t) l x z g.e0)
      (F := fun _ => mass16 p t l) (F' := fun m => mass16 p u m)
      (fun _ r => by unfold weigh8; split_ifs <;> positivity) w0
      (P := near13 (s1A p t) (s1A p u + b) x z)
      (P' := near13 (s1A p u) (s1A p t + b) z x) ?_ ?_ w1
    · rw [sum_singleton] at R
      refine le_trans (le_of_eq (umean_congr fun r => ?_)) R
      unfold weigh8
      split_ifs <;> ring
    · rwa [sum_singleton]
    · rw [sum_singleton]
      refine le_trans (le_of_eq (umean_congr fun r => ?_)) v
      unfold weigh8
      rw [p88,if_congr and_comm rfl rfl,show (c1G p t).card - x - z = (c1G p t).card - z - x by omega]

theorem mergeU13 (hd : Diagonal J Jb) {U g : ℕ} {S : St} {c : Ck} (V : ℕ → Tb4)
    (hi : q ≤ 28) (sq : Squares13) (h : StOk q S Wide.Lcr c)
    (sym : ckS q S.n1.E = true ∧ ckS q S.n2.E = true) (wt : WtOk S)
    {Ψ : (Fin q → Owner) → Owner → ℚ}
    (inv : InvP q PDW.KT S (nextPair16 q) Ψ) 
    (d : Layout go g) (eq : g * (go * 2) = U) (w : U ≠ 16) (p : Fin q → Own1 (go * 2)) (t u : Own1 (go * 2))
    (hg : t.1.val % 2 = u.1.val % 2 ∧ t.2 = u.2) (ne : t ≠ u) :
    upper15 d eq false p t u ≤ (mkD S c V).X.U (s1A p t) (s1A p u)
      ((c1G p t).card - s1A p t - s1A p u) (s1H p t) := by
  let D := mkD S c V
  have hI := Fintype.card_fin q
  obtain ⟨-,⟨g1,g2,g3,-⟩,m1,m2,-,-,k1,k2,k3,-⟩ := h.a
  have cv : HClo q (1382/1024) D.VX := ckH_ok k3 (by norm_num) (by norm_num) _
  have mv : MOK (nextPair16 q) D.VX := fun w y =>
    (inv.mV w y).trans (ckG_q g3 _ _ _ _ (st_le hI w y))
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
  have e : ∀ g ∈ [G1 S,G2 S], g.e0 ≤ 67664/65536 := by
    intro g hg
    rcases List.mem_pair.mp hg with rfl|rfl
    · change (S.n1.e0 : ℚ) / 2^16 ≤ _
      exact div_le_div_of_nonneg_right (by exact_mod_cast wt.o1) (by norm_num)
    · change (S.n2.e0 : ℚ) / 2^16 ≤ _
      have h2 : S.n2.e0 ≤ 67664 := wt.o2.trans (by decide)
      exact div_le_div_of_nonneg_right (by exact_mod_cast h2) (by norm_num)
  refine merger16 hd d eq w p ne hg hi cv ?_ ?_
  · intro l r
    unfold back16
    rw [(nx_eq u t l l).mpr ⟨⟨hg.1.symm,hg.2.symm⟩,rfl⟩]
    have v := mv (fun i => nx1 (p i) (r i)) (nx1 t l)
    obtain ⟨a,b,c',-⟩ := state1 p t l r
    rw [a,b,c'] at v
    exact v
  · intro l
    have eG : c1G p u = c1G p t := by ext i; rw [m1G,m1G,hg.1,hg.2]
    have aa : s1A p t + s1A p u ≤ (c1G p t).card := by
      unfold s1A
      rw [← card_union_of_disjoint]
      · exact card_le_card (union_subset (c1A_sub p t) (eG ▸ c1A_sub p u))
      · rw [disjoint_left]; intro i; rw [m1A,m1A]; intro x y; exact ne (x.symm.trans y)
    have cH : (c1L p t \ c1G p t).card = s1H p t := card_sdiff_of_subset (c1G_sub p t)
    have pc := (part1 hI p t).card
    rw [cH] at pc
    have cO : (c1L p t)ᶜ.card = q - (c1G p t).card - s1H p t := by omega
    let b := (c1G p t).card - s1A p t - s1A p u
    have hb : s1A p t + s1A p u + b = (c1G p t).card := by omega
    have v := rounded13 hd V hi h sym.1 sym.2 (s1A p t) (s1A p u) b (s1H p t) (by omega)
    rw [hb,← cO,← cH] at v
    rw [← cH]
    exact (add_le_add le_rfl (rest13 (c := c) hi sq i2 e p t u l hg ne hb)).trans v

-- Leave the terminal values as parameters. ChkL describes exactly one middle step.
abbrev OwnFn13 (q : ℕ) := (Fin q → Owner) → Owner → ℚ

theorem wideMerge17 {D : T4} {SS : ℕ → T2} (joint : Diagonal J Jb) (grid : Grid13 D SS)
    {i : ℕ} (lo : 2 ≤ q) (hi : q ≤ 28) (route : i < 3) (ne : i ≠ 0) :
    ∀ (p : Fin q → Own1 ((selected q i).groups * 2)) t u,
    t.1.val % 2 = u.1.val % 2 ∧ t.2 = u.2 → t ≠ u →
    upper15 (layout lo hi route) (shape lo hi route) false p t u ≤
      (hand q (selected q i)).X.U (s1A p t) (s1A p u) ((c1G p t).card - s1A p t - s1A p u) (s1H p t) := by
  have hw : owners i ≠ 16 := by interval_cases i <;> first | contradiction | decide
  have eq : (selected q i).S = (selected q 0).S ∧ (selected q i).B = Wide.Lcr := by
    interval_cases i
    · contradiction
    all_goals interval_cases q <;> exact ⟨rfl,rfl⟩
  have hc := cuts lo hi route
  have st := hc.1
  rw [eq.2] at st
  refine mergeU13 joint _ hi (squares13 grid) st (ck12 hc.2.2.1) ?_ (Ψ := nextOwn16 q) ?_ _ _ hw
  · rw [eq.1]; exact weights13 lo hi
  · rw [eq.1]; exact current16 lo hi
end
end Pair54.Local11.Broad17

namespace Pair54.Local11
open P512G P512S Row Window
theorem wideSqOk17 : Broad17.Grid13 DWide17 wideSq17 where
  far e h0 h8 := by
    rcases rA_cs e h0 h8 with h|h|h|h|h|h <;> rw [h]
    · refine ⟨1, by decide +kernel, ?_⟩
      change chS 8 29 28 512 Split.big P64 Q40 (wX 4 1229 1024) 4 1 DWide17 wS4 = true
      rw [← wt4_eq14]
      exact wSquare4
    · refine ⟨2, by decide +kernel, ?_⟩
      change chS 8 29 28 512 Split.big P64 Q40 (wX 2 1229 1024) 2 2 DWide17 wS2 = true
      rw [← wt2_eq14]
      exact wSquare2
    · refine ⟨3, by decide +kernel, ?_⟩
      change chS 8 29 28 512 Split.big P64 Q40 (wX 1 1229 1024) 1 3 DWide17 wS1 = true
      rw [← wt1_eq14]
      exact wSquare1
    · refine ⟨0, by decide +kernel, ?_⟩
      change chS 8 29 28 512 Split.big P64 Q40 (wX 12 1229 1024) 12 0 DWide17 wS12 = true
      rw [← wt12_eq14]
      exact wSquare12
    · refine ⟨0, by decide +kernel, ?_⟩
      change chS 8 29 28 512 Split.big P64 Q40 (wX 10 1229 1024) 10 0 DWide17 wS10 = true
      rw [← wt10_eq14]
      exact wSquare10
    · refine ⟨0, by decide +kernel, ?_⟩
      change chS 8 29 28 512 Split.big P64 Q40 (wX 9 1229 1024) 9 0 DWide17 wS9 = true
      rw [← wt9_eq14]
      exact wSquare9
  near := by
    rw [← wt8_eq14]
    exact wSquare8
  total := total14 wTotal17
  opp := opp14 wOpp17
  grid := wide_grid17

theorem wideDiagOk17 : Broad17.Diagonal Joint17.uJ Joint17.uJb :=
  ⟨Joint17.packed,Joint17.same00,Joint17.fallback0⟩

theorem wideUOk17 {q i : ℕ} (lo : 2 ≤ q) (hi : q ≤ 28) (route : i < 3) (ne : i ≠ 0) :
    WideU17 q i lo hi route :=
  Broad17.wideMerge17 wideDiagOk17 wideSqOk17 lo hi route ne

open Loss (units)
theorem rawAll17 {q i : ℕ} (lo : 2 ≤ q) (hi : q ≤ 28) (route : i < 3) :
    PairLe (owners i) q (units 320 (source7 i q).raw) := by
  by_cases ne : i = 0
  · subst i; exact splitRaw17 lo hi
  · exact wideRaw17 lo hi route ne (wideUOk17 lo hi route ne)
def Marginals17 : Prop :=
  ∀ i, ∀ hi : i < 3, ∀ j, ∀ hj : j < 28,
    let U := owners i
    let s := source7 i (j+1)
    marginal U (j+1) 1 ≤ units 200 s.mean ∧ marginal U (j+1) 2 ≤ units 232 s.sec ∧
    Marginal.Bins (coverage (U := U) (q := j+1)) s.bins (Marginal.uniform _) ∧
    Counts s.fork (forkShare : Cost U (j+1)) ∧
    Counts s.next2 (earlyShare : Cost U (j+1)) ∧
    Counts s.next3 (lateShare : Cost U (j+1))



theorem fromMarginals17 (h : Marginals17) : Row.Gates := by
  apply remaining17
  intro i hi j hj
  obtain ⟨m,v,b,f,e,t⟩ := h i hi j hj
  exact ⟨m,v,b,fun lo ne => wideUOk17 lo hj hi ne,f,e,t⟩
end Pair54.Local11
